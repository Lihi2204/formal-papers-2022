module

/- Source paper attribution (adapted work):
Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald,
"E-statistics, group invariance and anytime valid testing",
arXiv:2208.07610 (https://arxiv.org/abs/2208.07610, DOI: https://doi.org/10.1214/24-aos2394).
Copyright © 2022–2024 the authors. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranty (CC BY 4.0 Section 5). Adapted as an AI-generated Lean 4 formalization;
no endorsement by the authors is implied. -/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2208_07610.CompositeInvariant
public import Papers.arxiv_2208_07610.KummerMGF
public import Papers.arxiv_2208_07610.MatrixActions
public import Papers.arxiv_2208_07610.TriangularLikelihoodRatio

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Section 8 Discussion: Hotelling's $T^2$ ($d = 2, n = 3$) and Multi-Group GROW Uniqueness

Formalizes Section 8 (`sec:discussion`) of Pérez-Ortiz, Lardy, de Heide, and Grünwald
(`arXiv:2208.07610`):
1. **Hotelling's $T^2$ geometry (Section 8.1)**: `hotellingT2`, `hotellingT2_gl_invariant`,
   `triangularMaxInvVec`, `hotellingT2_eq_norm_sq_triangularMaxInv`, `hotellingT2LikelihoodRatio`.
2. **Exact $d = 2, n = 3$ `LT⁺(2)` formulas, Giri-prior refutation, and structural GROW**:
   `kummerM_three_halves_half`, `choleskyOneAddOuter_axis0`, `choleskyOneAddOuter_axis1`,
   `lt2SampleLR`, `lt2_n3_lr_symm_axis0`, `lt2_n3_lr_symm_axis1`,
   `lt2_n3_lr_axis0_sphere_mixture_eq`, `not_exists_sphere_prior_eq_hotellingT2_lr_d2_n3`, and
   `coarser_invariant_grow_of_kl_eq`.
3. **Essential uniqueness of GROW across multiple group representations (Section 8.2)**:
   `CompositeInvariantData`, `isCompositeEStatistic_congr_range`, `isGrowEStatistic_congr_range`,
   `grow_of_one_group_representation`, `ae_eq_of_midpoint_log_integral_le`,
   `growEStatistic_ae_eq_mixtureMeasure`, `growEStatistic_ae_eq_of_attaining`,
   `two_group_representations_grow_ae_eq_on_attaining`,
   `two_group_representations_grow_ae_eq_of_subsingleton`, and the non-degenerate two-group
   instantiation witness `exists_nonisomorphic_two_group_representations_grow_ae_eq` on
   `Multiplicative (ZMod 4)` vs. `Multiplicative (ZMod 2 × ZMod 2)`.

-/

@[expose] public section
noncomputable section

open Filter Function Set MeasureTheory InformationTheory ProbabilityTheory Polynomial
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix Nat Topology

namespace Papers.arxiv_2208_07610

/-! ### Part 1: Hotelling's $T^2$ Statistic, `GL(d, ℝ)` Invariance, and Cholesky Identity -/

section HotellingGeometry

/-- Hotelling's `T²` statistic `n * Xbarᵀ * Vbar⁻¹ * Xbar`. -/
def hotellingT2 (d : ℕ) (n : ℝ) (Xbar : Fin d → ℝ) (Vbar : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  n * dotProduct Xbar (Vbar⁻¹ *ᵥ Xbar)

theorem hotellingT2_def (d : ℕ) (n : ℝ) (Xbar : Fin d → ℝ) (Vbar : Matrix (Fin d) (Fin d) ℝ) :
    hotellingT2 d n Xbar Vbar = n * dotProduct Xbar (Vbar⁻¹ *ᵥ Xbar) := rfl

/-- Left `GL(d, ℝ)` invariance of Hotelling's `T²` statistic. -/
theorem hotellingT2_gl_invariant {d : ℕ} (n : ℝ) (g : GL (Fin d) ℝ)
    (Xbar : Fin d → ℝ) (Vbar : Matrix (Fin d) (Fin d) ℝ) :
    hotellingT2 d n ((g : Matrix (Fin d) (Fin d) ℝ) *ᵥ Xbar)
      ((g : Matrix (Fin d) (Fin d) ℝ) * Vbar * (g : Matrix (Fin d) (Fin d) ℝ)ᵀ) =
      hotellingT2 d n Xbar Vbar := by
  set G : Matrix (Fin d) (Fin d) ℝ := (g : Matrix (Fin d) (Fin d) ℝ)
  have hG : IsUnit G.det := Matrix.isUnit_det_of_invertible G
  have hGt : IsUnit Gᵀ.det := by simpa [Matrix.det_transpose] using hG
  have hinv : (G * Vbar * Gᵀ)⁻¹ = Gᵀ⁻¹ * Vbar⁻¹ * G⁻¹ := by
    rw [Matrix.mul_inv_rev (G * Vbar) Gᵀ, Matrix.mul_inv_rev G Vbar, Matrix.mul_assoc]
  rw [hotellingT2_def, hotellingT2_def, hinv]; congr 1
  calc dotProduct (G *ᵥ Xbar) ((Gᵀ⁻¹ * Vbar⁻¹ * G⁻¹) *ᵥ (G *ᵥ Xbar))
      = dotProduct (G *ᵥ Xbar) ((Gᵀ⁻¹ * Vbar⁻¹) *ᵥ Xbar) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG, Matrix.mul_one]
    _ = dotProduct (Xbar ᵥ* (Gᵀ * (Gᵀ⁻¹ * Vbar⁻¹))) Xbar := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul]
    _ = dotProduct Xbar (Vbar⁻¹ *ᵥ Xbar) := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Gᵀ hGt, Matrix.one_mul,
            Matrix.dotProduct_mulVec]

/-- The `LT⁺(d)` maximal-invariant statistic `M = √(n / (n - 1)) * L⁻¹ *ᵥ Xbar`. -/
def triangularMaxInvVec {d : ℕ} (n : ℝ) (L : PosDiagLowerTriangular d) (Xbar : Fin d → ℝ) :
    Fin d → ℝ := Real.sqrt (n / (n - 1)) • (L⁻¹.1 *ᵥ Xbar)

theorem triangularMaxInvVec_def {d : ℕ} (n : ℝ) (L : PosDiagLowerTriangular d) (Xbar : Fin d → ℝ) :
    triangularMaxInvVec n L Xbar = Real.sqrt (n / (n - 1)) • (L⁻¹.1 *ᵥ Xbar) := rfl

/-- For `1 < n` and `Vbar = L * Lᵀ`, `hotellingT2 d n Xbar Vbar = (n - 1) * ∑ i, M i ^ 2`. -/
theorem hotellingT2_eq_norm_sq_triangularMaxInv {d : ℕ} {n : ℝ} (hn : 1 < n)
    (L : PosDiagLowerTriangular d) (Xbar : Fin d → ℝ) {Vbar : Matrix (Fin d) (Fin d) ℝ}
    (hV : Vbar = L.1 * L.1ᵀ) :
    hotellingT2 d n Xbar Vbar = (n - 1) * ∑ i : Fin d, (triangularMaxInvVec n L Xbar i) ^ 2 := by
  have hnm1 : 0 < n - 1 := sub_pos.2 hn
  have hsq : Real.sqrt (n / (n - 1)) ^ 2 = n / (n - 1) :=
    Real.sq_sqrt (div_nonneg (by linarith) hnm1.le)
  have hdot : dotProduct Xbar (Vbar⁻¹ *ᵥ Xbar) = ∑ i : Fin d, (L⁻¹.1 *ᵥ Xbar) i ^ 2 := by
    rw [hV, Matrix.mul_inv_rev L.1 L.1ᵀ, ← Matrix.mulVec_mulVec, ← Matrix.transpose_nonsing_inv,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, coe_inv_ltPos]; simp [dotProduct, sq]
  simp only [hotellingT2_def, hdot, triangularMaxInvVec_def, Pi.smul_apply, smul_eq_mul, mul_pow,
    hsq, ← Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ n hnm1.ne']

/-- Noncentral-`F` / Hotelling `T²` likelihood ratio for `(d, n, rsq)` evaluated at `M`. -/
def hotellingT2LikelihoodRatio (d : ℕ) (n rsq : ℝ) (M : Fin d → ℝ) : ℝ :=
  Real.exp (-(n / 2) * rsq) * (Complex.kummerM ((n / 2 : ℝ) : ℂ) (((d : ℝ) / 2 : ℝ) : ℂ)
    (((n / 2) * rsq * ((∑ i : Fin d, M i ^ 2) / (1 + ∑ i : Fin d, M i ^ 2)) : ℝ) : ℂ)).re

theorem hotellingT2LikelihoodRatio_def (d : ℕ) (n rsq : ℝ) (M : Fin d → ℝ) :
    hotellingT2LikelihoodRatio d n rsq M = Real.exp (-(n / 2) * rsq) *
      (Complex.kummerM ((n / 2 : ℝ) : ℂ) (((d : ℝ) / 2 : ℝ) : ℂ)
        (((n / 2) * rsq * ((∑ i : Fin d, M i ^ 2) / (1 + ∑ i : Fin d, M i ^ 2)) : ℝ) : ℂ)).re :=
  rfl

end HotellingGeometry

/-! ### Part 2: Exact $d = 2, n = 3$ `LT⁺(2)` Formulas, Giri Refutation, and Structural GROW -/

section DimensionTwoHotelling

/-- Exact confluent evaluation `₁F₁(3 / 2; 1 / 2; z) = (1 + 2 * z) * exp z`. -/
theorem kummerM_three_halves_half (z : ℂ) :
    Complex.kummerM (3 / 2 : ℂ) (1 / 2 : ℂ) z = (1 + 2 * z) * Complex.exp z := by
  have hb : ∀ n : ℕ, (1 / 2 : ℂ) + n ≠ 0 := fun n h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  rw [Complex.kummerM_kummer_transform (3 / 2 : ℂ) hb z,
    show (1 / 2 : ℂ) - 3 / 2 = -1 by ring, Complex.kummerM_def, tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [ascPochhammer_one]; ring
  · intro n hn
    have hge : 2 ≤ n := Nat.not_lt.1 (by simpa [Finset.mem_range] using hn)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge
    have hz : (ascPochhammer ℂ (k + 2)).eval (-1 : ℂ) = 0 := by
      rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨1, by omega, by norm_num⟩
    simp [hz]

/-- Explicit Cholesky factor of `I + ![m₁, 0] ![m₁, 0]ᵀ`: `diag(√(1 + m₁²), 1)`. -/
theorem choleskyOneAddOuter_axis0 (m₁ : ℝ) :
    (choleskyOneAddOuter ![m₁, 0]).1 = Matrix.of ![![Real.sqrt (1 + m₁ ^ 2), 0], ![0, 1]] := by
  have hpos : 0 < 1 + m₁ ^ 2 := by positivity
  let L : PosDiagLowerTriangular 2 := ⟨Matrix.of ![![Real.sqrt (1 + m₁ ^ 2), 0], ![0, 1]],
    fun i j (hij : i < j) ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i; exacts [Real.sqrt_pos.2 hpos, zero_lt_one]⟩
  have hL : L.1 * L.1ᵀ = 1 + Matrix.vecMulVec ![m₁, 0] ![m₁, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_two, ← sq, Real.sq_sqrt hpos.le]
  exact (choleskyOneAddOuter ![m₁, 0]).2.1.eq_of_mul_transpose_self_eq L.2.1
    (choleskyOneAddOuter ![m₁, 0]).2.2 L.2.2
    ((choleskyOneAddOuter_mul_transpose ![m₁, 0]).trans hL.symm)

/-- Explicit Cholesky factor of `I + ![0, m₂] ![0, m₂]ᵀ`: `diag(1, √(1 + m₂²))`. -/
theorem choleskyOneAddOuter_axis1 (m₂ : ℝ) :
    (choleskyOneAddOuter ![0, m₂]).1 = Matrix.of ![![1, 0], ![0, Real.sqrt (1 + m₂ ^ 2)]] := by
  have hpos : 0 < 1 + m₂ ^ 2 := by positivity
  let L : PosDiagLowerTriangular 2 := ⟨Matrix.of ![![1, 0], ![0, Real.sqrt (1 + m₂ ^ 2)]],
    fun i j (hij : i < j) ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i; exacts [zero_lt_one, Real.sqrt_pos.2 hpos]⟩
  have hL : L.1 * L.1ᵀ = 1 + Matrix.vecMulVec ![0, m₂] ![0, m₂] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_two, ← sq, Real.sq_sqrt hpos.le]
  exact (choleskyOneAddOuter ![0, m₂]).2.1.eq_of_mul_transpose_self_eq L.2.1
    (choleskyOneAddOuter ![0, m₂]).2.2 L.2.2
    ((choleskyOneAddOuter_mul_transpose ![0, m₂]).trans hL.symm)

private lemma choleskyOneAddOuter_inv_mulVec_axis0 (m₁ : ℝ) :
    (choleskyOneAddOuter ![m₁, 0])⁻¹.1 *ᵥ ![m₁, 0] = ![m₁ / Real.sqrt (1 + m₁ ^ 2), 0] := by
  set A := choleskyOneAddOuter ![m₁, 0]
  have hs : Real.sqrt (1 + m₁ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [← (show A.1 *ᵥ ![m₁ / Real.sqrt (1 + m₁ ^ 2), 0] = ![m₁, 0] by
      ext i; fin_cases i <;> simp [A, choleskyOneAddOuter_axis0, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, mul_div_cancel₀ _ hs]),
    Matrix.mulVec_mulVec, coe_inv_ltPos, Matrix.nonsing_inv_mul A.1 (isUnit_det_ltPos A),
    Matrix.one_mulVec]

private lemma choleskyOneAddOuter_inv_mulVec_axis1 (m₂ : ℝ) :
    (choleskyOneAddOuter ![0, m₂])⁻¹.1 *ᵥ ![0, m₂] = ![0, m₂ / Real.sqrt (1 + m₂ ^ 2)] := by
  set A := choleskyOneAddOuter ![0, m₂]
  have hs : Real.sqrt (1 + m₂ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [← (show A.1 *ᵥ ![0, m₂ / Real.sqrt (1 + m₂ ^ 2)] = ![0, m₂] by
      ext i; fin_cases i <;> simp [A, choleskyOneAddOuter_axis1, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, mul_div_cancel₀ _ hs]),
    Matrix.mulVec_mulVec, coe_inv_ltPos, Matrix.nonsing_inv_mul A.1 (isUnit_det_ltPos A),
    Matrix.one_mulVec]

/-- The `LT⁺(2)` sample maximal-invariant likelihood ratio for `d = 2, n = 3` at `δ, M ∈ ℝ²`. -/
def lt2SampleLR (δ M : Fin 2 → ℝ) : ℝ :=
  triangularMaxInvDensity (Real.sqrt 3 • δ) ((3 : ℝ) - 1) M /
    triangularMaxInvDensity 0 ((3 : ℝ) - 1) M

theorem lt2SampleLR_def (δ M : Fin 2 → ℝ) :
    lt2SampleLR δ M = triangularMaxInvDensity (Real.sqrt 3 • δ) ((3 : ℝ) - 1) M /
      triangularMaxInvDensity 0 ((3 : ℝ) - 1) M := rfl

private lemma lt2SampleLR_nonneg (δ M : Fin 2 → ℝ) : 0 ≤ lt2SampleLR δ M := by
  rw [lt2SampleLR_def, triangularMaxInvDensity_apply, triangularMaxInvDensity_apply]
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma bartlettCoord_prob_real_univ (ij : lowerTriangle 2) :
    (bartlettCoordinateMeasure (p := 2) 3 ij).real Set.univ = 1 :=
  @probReal_univ _ _ _ (isProbabilityMeasure_bartlettCoordinateMeasure (by norm_num) ij)

private lemma lt2SampleLR_eq_bartlett_prod (δ M : Fin 2 → ℝ) :
    lt2SampleLR δ M = Real.exp (-(3 / 2 : ℝ) * (δ 0 ^ 2 + δ 1 ^ 2)) *
      ((∫ s, Real.exp (Real.sqrt 3 * δ 0 * ((choleskyOneAddOuter M)⁻¹.1 *ᵥ M) 0 * s)
          ∂bartlettCoordinateMeasure (p := 2) 3 ⟨(0, 0), le_rfl⟩) *
       (∫ s, Real.exp (Real.sqrt 3 * δ 1 * ((choleskyOneAddOuter M)⁻¹.1 *ᵥ M) 0 * s)
          ∂bartlettCoordinateMeasure (p := 2) 3 ⟨(1, 0), by decide⟩) *
       (∫ s, Real.exp (Real.sqrt 3 * δ 1 * ((choleskyOneAddOuter M)⁻¹.1 *ᵥ M) 1 * s)
          ∂bartlettCoordinateMeasure (p := 2) 3 ⟨(1, 1), le_rfl⟩)) := by
  rw [lt2SampleLR_def, triangularMaxInv_likelihoodRatio (Real.sqrt 3 • δ) (m := (3 : ℝ) - 1)
    (by norm_num) M, show (3 : ℝ) - 1 + 1 = 3 by norm_num, bartlett_exp_inner_eq_prod]
  have hnorm : -(∑ i : Fin 2, (Real.sqrt 3 • δ) i ^ 2) / 2 =
      -(3 / 2 : ℝ) * (δ 0 ^ 2 + δ 1 ^ 2) := by
    simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have huniv : (Finset.univ : Finset (lowerTriangle 2)) =
      {⟨(0, 0), le_rfl⟩, ⟨(1, 0), by decide⟩, ⟨(1, 1), le_rfl⟩} := by
    ext ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
  rw [hnorm, huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma bartlettDiag_mgf_symm {d : ℕ} {n : ℝ} {i : Fin d} (hi : (i : ℝ) < n) (a : ℝ) :
    ((∫ s, Real.exp (a * s) ∂bartlettCoordinateMeasure (p := d) n ⟨(i, i), le_rfl⟩) +
      (∫ s, Real.exp ((-a) * s) ∂bartlettCoordinateMeasure (p := d) n ⟨(i, i), le_rfl⟩)) / 2 =
      (Complex.kummerM (((n - i) / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) ((a ^ 2 / 2 : ℝ) : ℂ)).re := by
  rw [bartlettDiag_mgf_eq_kummerM hi a, bartlettDiag_mgf_eq_kummerM hi (-a), neg_sq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]; ring

/-- Symmetrized `LT⁺(2)` likelihood ratio for `d = 2, n = 3` along the first axis `![±m₁, 0]`. -/
theorem lt2_n3_lr_symm_axis0 (δ : Fin 2 → ℝ) (m₁ : ℝ) :
    (lt2SampleLR δ ![m₁, 0] + lt2SampleLR δ ![-m₁, 0]) / 2 =
      Real.exp (-(3 / 2 : ℝ) * (δ 0 ^ 2 + δ 1 ^ 2) * (1 - m₁ ^ 2 / (1 + m₁ ^ 2))) *
        (1 + 3 * δ 0 ^ 2 * (m₁ ^ 2 / (1 + m₁ ^ 2))) := by
  set s := Real.sqrt (1 + m₁ ^ 2)
  have hs2 : s ^ 2 = 1 + m₁ ^ 2 := Real.sq_sqrt (by positivity)
  rw [lt2SampleLR_eq_bartlett_prod, lt2SampleLR_eq_bartlett_prod,
    choleskyOneAddOuter_inv_mulVec_axis0 m₁, choleskyOneAddOuter_inv_mulVec_axis0 (-m₁)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
    Real.exp_zero, integral_const, bartlettCoord_prob_real_univ, smul_eq_mul, mul_one, neg_sq]
  rw [bartlettCoordinateMeasure_mgf_of_ne 3 (ij := ⟨(1, 0), by decide⟩) (by decide),
    bartlettCoordinateMeasure_mgf_of_ne 3 (ij := ⟨(1, 0), by decide⟩) (by decide)]
  set a := Real.sqrt 3 * δ 0 * (m₁ / s)
  rw [show Real.sqrt 3 * δ 0 * (-m₁ / s) = -a by simp only [a]; ring,
    show (Real.sqrt 3 * δ 1 * (-m₁ / s)) ^ 2 / 2 = (Real.sqrt 3 * δ 1 * (m₁ / s)) ^ 2 / 2 by ring]
  have hsym := bartlettDiag_mgf_symm (d := 2) (n := 3) (i := 0) (by norm_num) a
  have ha2 : a ^ 2 / 2 = (3 / 2 : ℝ) * δ 0 ^ 2 * (m₁ ^ 2 / (1 + m₁ ^ 2)) := by
    simp only [a, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hs2]; ring
  have hb2 : (Real.sqrt 3 * δ 1 * (m₁ / s)) ^ 2 / 2 =
      (3 / 2 : ℝ) * δ 1 ^ 2 * (m₁ ^ 2 / (1 + m₁ ^ 2)) := by
    simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hs2]; ring
  rw [show (((3 - (((0 : Fin 2) : ℕ) : ℝ)) / 2 : ℝ) : ℂ) = 3 / 2 by norm_num,
    show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num, kummerM_three_halves_half, ← Complex.ofReal_exp,
    show (1 + 2 * ((a ^ 2 / 2 : ℝ) : ℂ)) = ((1 + 2 * (a ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hsym
  set E0 := Real.exp (-(3 / 2 : ℝ) * (δ 0 ^ 2 + δ 1 ^ 2))
  set E1 := Real.exp ((Real.sqrt 3 * δ 1 * (m₁ / s)) ^ 2 / 2)
  set Ipos := ∫ t, Real.exp (a * t) ∂bartlettCoordinateMeasure (p := 2) 3 ⟨(0, 0), le_rfl⟩
  set Ineg := ∫ t, Real.exp (-a * t) ∂bartlettCoordinateMeasure (p := 2) 3 ⟨(0, 0), le_rfl⟩
  rw [show (E0 * (Ipos * E1) + E0 * (Ineg * E1)) / 2 = E0 * E1 * ((Ipos + Ineg) / 2) by ring,
    hsym, ha2, show E1 = Real.exp ((3 / 2 : ℝ) * δ 1 ^ 2 * (m₁ ^ 2 / (1 + m₁ ^ 2))) by rw [← hb2],
    ← show E0 * Real.exp ((3 / 2 : ℝ) * δ 1 ^ 2 * (m₁ ^ 2 / (1 + m₁ ^ 2))) *
      Real.exp ((3 / 2 : ℝ) * δ 0 ^ 2 * (m₁ ^ 2 / (1 + m₁ ^ 2))) =
    Real.exp (-(3 / 2 : ℝ) * (δ 0 ^ 2 + δ 1 ^ 2) * (1 - m₁ ^ 2 / (1 + m₁ ^ 2))) by
      simp only [E0]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]; ring

/-- Symmetrized `LT⁺(2)` likelihood ratio for `d = 2, n = 3` along the second axis `![0, ±m₂]`. -/
theorem lt2_n3_lr_symm_axis1 (δ : Fin 2 → ℝ) (m₂ : ℝ) :
    (lt2SampleLR δ ![0, m₂] + lt2SampleLR δ ![0, -m₂]) / 2 =
      Real.exp (-(3 / 2 : ℝ) * (δ 0 ^ 2 + δ 1 ^ 2)) *
        (Complex.kummerM (1 : ℂ) (1 / 2 : ℂ)
          (((3 / 2 : ℝ) * δ 1 ^ 2 * (m₂ ^ 2 / (1 + m₂ ^ 2)) : ℝ) : ℂ)).re := by
  set s := Real.sqrt (1 + m₂ ^ 2)
  have hs2 : s ^ 2 = 1 + m₂ ^ 2 := Real.sq_sqrt (by positivity)
  rw [lt2SampleLR_eq_bartlett_prod, lt2SampleLR_eq_bartlett_prod,
    choleskyOneAddOuter_inv_mulVec_axis1 m₂, choleskyOneAddOuter_inv_mulVec_axis1 (-m₂)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
    Real.exp_zero, integral_const, bartlettCoord_prob_real_univ, smul_eq_mul, one_mul, neg_sq]
  set a := Real.sqrt 3 * δ 1 * (m₂ / s)
  rw [show Real.sqrt 3 * δ 1 * (-m₂ / s) = -a by simp only [a]; ring]
  have hsym := bartlettDiag_mgf_symm (d := 2) (n := 3) (i := 1) (by norm_num) a
  rw [show (((3 - (((1 : Fin 2) : ℕ) : ℝ)) / 2 : ℝ) : ℂ) = 1 by norm_num,
    show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num,
    show a ^ 2 / 2 = (3 / 2 : ℝ) * δ 1 ^ 2 * (m₂ ^ 2 / (1 + m₂ ^ 2)) by
      simp only [a, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hs2]; ring] at hsym
  rw [← hsym]; ring

/-- Sphere-prior mixture formula along the first axis `M = ![±m₁, 0]`. -/
theorem lt2_n3_lr_axis0_sphere_mixture_eq {r : ℝ} (ν : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure ν] (hsupp : ∀ᵐ δ ∂ν, δ 0 ^ 2 + δ 1 ^ 2 = r ^ 2) (m₁ : ℝ) :
    ∫ δ, (lt2SampleLR δ ![m₁, 0] + lt2SampleLR δ ![-m₁, 0]) / 2 ∂ν =
      Real.exp (-(3 / 2 : ℝ) * r ^ 2 * (1 - m₁ ^ 2 / (1 + m₁ ^ 2))) *
        (1 + 3 * (∫ δ, δ 0 ^ 2 ∂ν) * (m₁ ^ 2 / (1 + m₁ ^ 2))) := by
  set y := m₁ ^ 2 / (1 + m₁ ^ 2); set c := Real.exp (-(3 / 2 : ℝ) * r ^ 2 * (1 - y))
  have hint_d0 : Integrable (fun δ : Fin 2 → ℝ ↦ δ 0 ^ 2) ν :=
    (integrable_const (r ^ 2)).mono' ((continuous_apply (0 : Fin 2)).pow 2).aestronglyMeasurable
      (hsupp.mono fun δ hδ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (δ 1)])
  have hcongr : (fun δ ↦ (lt2SampleLR δ ![m₁, 0] + lt2SampleLR δ ![-m₁, 0]) / 2) =ᵐ[ν]
      fun δ ↦ c * (1 + (3 * y) * δ 0 ^ 2) :=
    hsupp.mono fun δ hδ ↦ by dsimp only; rw [lt2_n3_lr_symm_axis0, hδ]; ring
  rw [integral_congr_ae hcongr, integral_const_mul,
    integral_add (integrable_const 1) (hint_d0.const_mul (3 * y)),
    integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul]; ring

private lemma hasDerivAt_kummerM_neg_real {a b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Complex.kummerM a b (-(t : ℂ))).re)
      ((-(a / b) * Complex.kummerM (a + 1) (b + 1) (-(x : ℂ))).re) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t : ℂ)) (-1 : ℂ) x := (-Complex.ofRealCLM).hasDerivAt
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    ((Complex.hasDerivAt_kummerM a hb (-(x : ℂ))).comp x h1)).congr_deriv ?_
  rw [Complex.reCLM_apply]; congr 1; ring

private lemma integrable_lt2SampleLR_axis0 {r : ℝ} {ν : Measure (Fin 2 → ℝ)}
    [IsProbabilityMeasure ν] (hsupp : ∀ᵐ δ ∂ν, δ 0 ^ 2 + δ 1 ^ 2 = r ^ 2) (u : ℝ) :
    Integrable (fun δ : Fin 2 → ℝ ↦ lt2SampleLR δ ![u, 0]) ν := by
  have h12 : ∀ n : ℕ, ((1 / 2 : ℝ) : ℂ) + n ≠ 0 := fun n h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have h32 : ∀ n : ℕ, ((3 / 2 : ℝ) : ℂ) + n ≠ 0 := fun n h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hc0 : Continuous (fun δ : Fin 2 → ℝ ↦ δ 0) := continuous_apply 0
  have hc1 : Continuous (fun δ : Fin 2 → ℝ ↦ δ 1) := continuous_apply 1
  set q := u / Real.sqrt (1 + u ^ 2)
  set a₁ : ℂ := (((3 - (((0 : Fin 2) : ℕ) : ℝ)) / 2 : ℝ) : ℂ)
  set a₂ : ℂ := (((3 - (((0 : Fin 2) : ℕ) : ℝ) + 1) / 2 : ℝ) : ℂ)
  set κ := Real.Gamma ((3 - (((0 : Fin 2) : ℕ) : ℝ) + 1) / 2) /
    Real.Gamma ((3 - (((0 : Fin 2) : ℕ) : ℝ)) / 2)
  have hform : (fun δ : Fin 2 → ℝ ↦ lt2SampleLR δ ![u, 0]) = fun δ ↦
      Real.exp (-(3 / 2 : ℝ) * (δ 0 ^ 2 + δ 1 ^ 2)) *
        ((Complex.kummerM a₁ ((1 / 2 : ℝ) : ℂ) (((Real.sqrt 3 * δ 0 * q) ^ 2 / 2 : ℝ) : ℂ) +
          ((Real.sqrt 2 * (Real.sqrt 3 * δ 0 * q) * κ : ℝ) : ℂ) *
            Complex.kummerM a₂ ((3 / 2 : ℝ) : ℂ) (((Real.sqrt 3 * δ 0 * q) ^ 2 / 2 : ℝ) : ℂ)).re *
          Real.exp ((Real.sqrt 3 * δ 1 * q) ^ 2 / 2)) := by
    ext δ; rw [lt2SampleLR_eq_bartlett_prod, choleskyOneAddOuter_inv_mulVec_axis0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
      zero_mul, Real.exp_zero, integral_const, bartlettCoord_prob_real_univ, smul_eq_mul, mul_one]
    rw [bartlettDiag_mgf_eq_kummerM (d := 2) (n := 3) (i := 0) (by norm_num),
      bartlettCoordinateMeasure_mgf_of_ne 3 (ij := ⟨(1, 0), by decide⟩) (by decide)]
  have harg : Continuous (fun δ : Fin 2 → ℝ ↦ (((Real.sqrt 3 * δ 0 * q) ^ 2 / 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((((continuous_const.mul hc0).mul continuous_const).pow 2).div_const 2)
  have hlin : Continuous (fun δ : Fin 2 → ℝ ↦
      ((Real.sqrt 2 * (Real.sqrt 3 * δ 0 * q) * κ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (((continuous_const.mul ((continuous_const.mul hc0).mul continuous_const))).mul
        continuous_const)
  have hcont : Continuous (fun δ : Fin 2 → ℝ ↦ lt2SampleLR δ ![u, 0]) := by
    rw [hform]
    have hk1 := (continuousOn_univ.1 (Complex.analyticOnNhd_kummerM a₁ h12).continuousOn).comp harg
    have hk2 := (continuousOn_univ.1 (Complex.analyticOnNhd_kummerM a₂ h32).continuousOn).comp harg
    exact (Real.continuous_exp.comp (continuous_const.mul ((hc0.pow 2).add (hc1.pow 2)))).mul
      ((Complex.continuous_re.comp (hk1.add (hlin.mul hk2))).mul
        (Real.continuous_exp.comp
          ((((continuous_const.mul hc1).mul continuous_const).pow 2).div_const 2)))
  refine (integrable_const (2 * (Real.exp (-(3 / 2 : ℝ) * r ^ 2 *
      (1 - u ^ 2 / (1 + u ^ 2))) * (1 + 3 * r ^ 2 * (u ^ 2 / (1 + u ^ 2)))))).mono'
    hcont.aestronglyMeasurable (hsupp.mono fun δ hδ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (lt2SampleLR_nonneg δ ![u, 0])]
  have hstep : lt2SampleLR δ ![u, 0] ≤
      2 * ((lt2SampleLR δ ![u, 0] + lt2SampleLR δ ![-u, 0]) / 2) := by
    linarith [lt2SampleLR_nonneg δ ![-u, 0]]
  rw [lt2_n3_lr_symm_axis0, hδ] at hstep
  have hd0_le : δ 0 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (δ 1)]
  exact hstep.trans (by gcongr)

/-- **Refutation of the global Giri-prior claim (`HaarPaper.tex`, Section 8.1, lines 1823–1827)**:
for `d = 2, n = 3, r ≠ 0`, no sphere prior integrates `lt2SampleLR` to
`hotellingT2LikelihoodRatio 2 3 (r ^ 2)`. -/
theorem not_exists_sphere_prior_eq_hotellingT2_lr_d2_n3 {r : ℝ} (hr : r ≠ 0) :
    ¬ ∃ (ν : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure ν),
      (∀ᵐ δ ∂ν, δ 0 ^ 2 + δ 1 ^ 2 = r ^ 2) ∧
      ∀ M : Fin 2 → ℝ,
        (∫ δ, lt2SampleLR δ M ∂ν) = hotellingT2LikelihoodRatio 2 3 (r ^ 2) M := by
  rintro ⟨ν, hν, hsupp, heq⟩
  set c := ∫ δ, δ 0 ^ 2 ∂ν; set α := 2 * c / r ^ 2
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr; have hlam : 0 < (3 / 2 : ℝ) * r ^ 2 := by positivity
  have hb1 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hb2 : ∀ n : ℕ, (2 : ℂ) + n ≠ 0 := fun n h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hb3 : ∀ n : ℕ, (3 : ℂ) + n ≠ 0 := fun n h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have haff : ∀ x ∈ Ico (0 : ℝ) ((3 / 2 : ℝ) * r ^ 2),
      (Complex.kummerM (-1 / 2 : ℂ) 1 (-(x : ℂ))).re = 1 + α * x := fun x ⟨hx0, hxl⟩ ↦ by
    set y := x / ((3 / 2 : ℝ) * r ^ 2); have hy0 : 0 ≤ y := div_nonneg hx0 hlam.le
    have hy1 : y < 1 := (div_lt_one hlam).2 hxl; set m₁ := Real.sqrt (y / (1 - y))
    have hy_eq : m₁ ^ 2 / (1 + m₁ ^ 2) = y := by
      rw [Real.sq_sqrt (div_nonneg hy0 (sub_pos.2 hy1).le)]; field_simp [(sub_pos.2 hy1).ne']; ring
    have hmid : (∫ δ, (lt2SampleLR δ ![m₁, 0] + lt2SampleLR δ ![-m₁, 0]) / 2 ∂ν) =
        hotellingT2LikelihoodRatio 2 3 (r ^ 2) ![m₁, 0] := by
      rw [integral_div, integral_add (integrable_lt2SampleLR_axis0 hsupp m₁)
        (integrable_lt2SampleLR_axis0 hsupp (-m₁)), heq ![m₁, 0], heq ![-m₁, 0],
        show hotellingT2LikelihoodRatio 2 3 (r ^ 2) ![-m₁, 0] =
          hotellingT2LikelihoodRatio 2 3 (r ^ 2) ![m₁, 0] by
            simp [hotellingT2LikelihoodRatio, Fin.sum_univ_two]]; ring
    rw [lt2_n3_lr_axis0_sphere_mixture_eq ν hsupp m₁, hotellingT2LikelihoodRatio_def,
      show ∑ i : Fin 2, (![m₁, 0] : Fin 2 → ℝ) i ^ 2 = m₁ ^ 2 by simp [Fin.sum_univ_two], hy_eq,
      show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
      show (3 / 2 : ℝ) * r ^ 2 * y = x from mul_div_cancel₀ x hlam.ne'] at hmid
    have hk_tr := Complex.kummerM_kummer_transform (3 / 2 : ℂ) hb1 (x : ℂ)
    rw [show (1 : ℂ) - 3 / 2 = -1 / 2 by ring, ← Complex.ofReal_exp] at hk_tr
    rw [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by norm_num, show ((1 : ℝ) : ℂ) = 1 by norm_num,
      hk_tr, Complex.re_ofReal_mul, ← mul_assoc, ← Real.exp_add,
      show -(3 / 2 : ℝ) * r ^ 2 + x = -(3 / 2 : ℝ) * r ^ 2 * (1 - y) by
        rw [← mul_div_cancel₀ x hlam.ne']; ring] at hmid
    have hcancel := mul_left_cancel₀ (Real.exp_pos _).ne' hmid
    have hcy : 3 * c * y = α * x := by simp only [α, y]; field_simp [hr2.ne']
    linarith
  have h1 : ∀ t ∈ Ioo (0 : ℝ) ((3 / 2 : ℝ) * r ^ 2),
      (1 / 2 : ℝ) * (Complex.kummerM (1 / 2 : ℂ) 2 (-(t : ℂ))).re = α := fun t ht ↦ by
    have hnb := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht)
      fun s hs ↦ (haff s ⟨hs.1.le, hs.2⟩).symm
    have hval := ((hasDerivAt_kummerM_neg_real (a := (-1 / 2 : ℂ)) hb1 t).congr_of_eventuallyEq
      hnb).unique (by simpa using ((hasDerivAt_id t).const_mul α).const_add 1)
    rwa [show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring, show (1 : ℂ) + 1 = 2 by ring,
      show -((-1 / 2 : ℂ) / 1) * Complex.kummerM (1 / 2) 2 (-(t : ℂ)) =
        ((1 / 2 : ℝ) : ℂ) * Complex.kummerM (1 / 2) 2 (-(t : ℂ)) by push_cast; ring,
      Complex.re_ofReal_mul] at hval
  have h2 : ∀ t ∈ Ioo (0 : ℝ) ((3 / 2 : ℝ) * r ^ 2),
      -(1 / 8 : ℝ) * (Complex.kummerM (3 / 2 : ℂ) 3 (-(t : ℂ))).re = 0 := fun t ht ↦ by
    have hnb := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (h1 s hs).symm
    have hval := (((hasDerivAt_kummerM_neg_real (a := (1 / 2 : ℂ)) hb2 t).const_mul
      (1 / 2 : ℝ)).congr_of_eventuallyEq hnb).unique (hasDerivAt_const t α)
    rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by ring, show (2 : ℂ) + 1 = 3 by ring,
      show -((1 / 2 : ℂ) / 2) * Complex.kummerM (3 / 2) 3 (-(t : ℂ)) =
        ((-(1 / 4 : ℝ) : ℝ) : ℂ) * Complex.kummerM (3 / 2) 3 (-(t : ℂ)) by push_cast; ring,
      Complex.re_ofReal_mul] at hval; linarith
  have hcont3 : Continuous fun t : ℝ ↦
      -(1 / 8 : ℝ) * (Complex.kummerM (3 / 2 : ℂ) 3 (-(t : ℂ))).re :=
    continuous_const.mul (Complex.continuous_re.comp
      ((continuousOn_univ.1 (Complex.analyticOnNhd_kummerM (3 / 2 : ℂ) hb3).continuousOn).comp
        Complex.continuous_ofReal.neg))
  have hzero := tendsto_nhds_unique
    (hcont3.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto
    (tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hlam) fun t ht ↦
      (h2 t ht).symm))
  rw [Complex.ofReal_zero, neg_zero, Complex.kummerM_zero_right, Complex.one_re] at hzero
  norm_num at hzero

/-- **Conditional structural GROW reduction (`HaarPaper.tex`, Section 8.1)**: zero KL loss along a
coarser invariant `psi ∘ m` implies `T*(x) = ((QsM.rnDeriv PsM) (m x)).toReal` is GROW. -/
theorem coarser_invariant_grow_of_kl_eq
    {G Δ₀ Δ₁ Ω ℳ 𝒯 : Type*} [MeasurableSpace G] [MeasurableSpace Δ₀] [MeasurableSpace Δ₁]
    [MeasurableSpace Ω] [MeasurableSpace ℳ] [MeasurableSpace 𝒯]
    (κ₀ : Kernel (G × Δ₀) Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel (G × Δ₁) Ω) [IsMarkovKernel κ₁]
    (m : Ω → ℳ) (hm : Measurable m) (psi : ℳ → 𝒯) (hpsi : Measurable psi)
    (κ₀_M : Kernel Δ₀ ℳ) [IsMarkovKernel κ₀_M] (κ₁_M : Kernel Δ₁ ℳ) [IsMarkovKernel κ₁_M]
    (hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀) (hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁)
    (P₀_T Q₁_T : Measure 𝒯)
    (hpsi₀ : ∀ δ₀, (κ₀_M δ₀).map psi = P₀_T) (hpsi₁ : ∀ δ₁, (κ₁_M δ₁).map psi = Q₁_T)
    (π₀s : Measure Δ₀) [IsProbabilityMeasure π₀s] (π₁s : Measure Δ₁) [IsProbabilityMeasure π₁s]
    (hkl_eq : klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) = klDiv Q₁_T P₀_T)
    (hfin : klDiv Q₁_T P₀_T ≠ ⊤) (hac₀ : ∀ δ₀, κ₀_M δ₀ ≪ mixtureMeasure κ₀_M π₀s)
    (hfin₁ : ∀ δ₁, klDiv (κ₁_M δ₁) (mixtureMeasure κ₀_M π₀s) ≠ ⊤)
    (hmain : (⨅ (ρ₀ : Measure G) (_ : IsProbabilityMeasure ρ₀) (ρ₁ : Measure G)
        (_ : IsProbabilityMeasure ρ₁), klDiv (mixtureMeasure (priorMixedKernel κ₁ π₁s) ρ₁)
          (mixtureMeasure (priorMixedKernel κ₀ π₀s) ρ₀)) =
      klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s)) :
    let PsM := mixtureMeasure κ₀_M π₀s; let QsM := mixtureMeasure κ₁_M π₁s
    let Tstar : Ω → ℝ := fun x ↦ (QsM.rnDeriv PsM (m x)).toReal
    IsGrowEStatistic κ₀ κ₁ Tstar ∧ growObjective κ₁ Tstar = (klDiv Q₁_T P₀_T).toReal := by
  intro PsM QsM Tstar
  have hmap₀ : ∀ (π : Measure Δ₀) [IsProbabilityMeasure π],
      (mixtureMeasure κ₀_M π).map psi = P₀_T := fun π _ ↦ by
    ext s hs; rw [mixtureMeasure_map κ₀_M π hpsi, mixtureMeasure_apply _ _ hs]
    have hc : ∀ δ, (κ₀_M.map psi) δ s = P₀_T s := fun δ ↦ by rw [Kernel.map_apply _ hpsi, hpsi₀ δ]
    simp [hc]
  have hmap₁ : ∀ (π : Measure Δ₁) [IsProbabilityMeasure π],
      (mixtureMeasure κ₁_M π).map psi = Q₁_T := fun π _ ↦ by
    ext s hs; rw [mixtureMeasure_map κ₁_M π hpsi, mixtureMeasure_apply _ _ hs]
    have hc : ∀ δ, (κ₁_M.map psi) δ s = Q₁_T s := fun δ ↦ by rw [Kernel.map_apply _ hpsi, hpsi₁ δ]
    simp [hc]
  have hmin : ∀ (π₀ : Measure Δ₀) (π₁ : Measure Δ₁), IsProbabilityMeasure π₀ →
      IsProbabilityMeasure π₁ → klDiv QsM PsM ≤
        klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀) := fun π₀ π₁ _ _ ↦ by
    rw [hkl_eq, ← hmap₁ π₁, ← hmap₀ π₀]; exact klDiv_map_le _ _ hpsi
  obtain ⟨hgrow, hobj, -⟩ := composite_invariant_grow κ₀ κ₁ m hm κ₀_M κ₁_M hm₀ hm₁ π₀s π₁s
    (hkl_eq ▸ hfin) hac₀ hfin₁ hmin hmain
  exact ⟨hgrow, hobj.trans (congrArg ENNReal.toReal hkl_eq)⟩

end DimensionTwoHotelling

/-! ### Part 3: Multi-Group Representations and Essential Uniqueness of GROW (Section 8.2) -/

section MultiGroupUniqueness

variable {Θ₀ Θ₁ Θ₀' Θ₁' Ω : Type*} [MeasurableSpace Ω]

/-- `IsCompositeEStatistic` depends only on `Set.range P`. -/
theorem isCompositeEStatistic_congr_range {P : Θ₀ → Measure Ω} {P' : Θ₀' → Measure Ω}
    (hP : range P = range P') (T : Ω → ℝ) :
    IsCompositeEStatistic P T ↔ IsCompositeEStatistic P' T := by
  constructor <;> intro h θ
  · obtain ⟨θ₀, hθ₀⟩ := hP.symm ▸ mem_range_self θ; exact hθ₀ ▸ h θ₀
  · obtain ⟨θ₀', hθ₀'⟩ := hP ▸ mem_range_self θ; exact hθ₀' ▸ h θ₀'

private lemma iInf_ereal_congr_range {Q : Θ₁ → Measure Ω} {Q' : Θ₁' → Measure Ω}
    (hQ : range Q = range Q') (f : Measure Ω → EReal) :
    (⨅ θ₁, f (Q θ₁)) = ⨅ θ₁', f (Q' θ₁') :=
  le_antisymm
    (le_iInf fun θ₁' ↦ by obtain ⟨θ₁, h⟩ := hQ.symm ▸ mem_range_self θ₁'; exact h ▸ iInf_le _ θ₁)
    (le_iInf fun θ₁ ↦ by obtain ⟨θ₁', h⟩ := hQ ▸ mem_range_self θ₁; exact h ▸ iInf_le _ θ₁')

/-- `IsGrowEStatistic` depends only on `Set.range P` and `Set.range Q`. -/
theorem isGrowEStatistic_congr_range {P : Θ₀ → Measure Ω} {P' : Θ₀' → Measure Ω}
    {Q : Θ₁ → Measure Ω} {Q' : Θ₁' → Measure Ω}
    (hP : range P = range P') (hQ : range Q = range Q') (T : Ω → ℝ) :
    IsGrowEStatistic P Q T ↔ IsGrowEStatistic P' Q' T := by
  have hlog : ∀ S : Ω → ℝ, (∀ θ₁, HasLogGrowth (Q θ₁) S) ↔ ∀ θ₁', HasLogGrowth (Q' θ₁') S :=
    fun S ↦ ⟨fun h θ ↦ by obtain ⟨θ₁, hθ⟩ := hQ.symm ▸ mem_range_self θ; exact hθ ▸ h θ₁,
      fun h θ ↦ by obtain ⟨θ₁', hθ⟩ := hQ ▸ mem_range_self θ; exact hθ ▸ h θ₁'⟩
  simp only [isGrowEStatistic_iff, isCompositeEStatistic_congr_range hP, hlog]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₄_congr fun T' _ _ _ ↦ ?_
  rw [iInf_ereal_congr_range hQ (fun μ ↦ ((∫ x, Real.log (T' x) ∂μ : ℝ) : EReal)),
    iInf_ereal_congr_range hQ (fun μ ↦ ((∫ x, Real.log (T x) ∂μ : ℝ) : EReal))]

/-- **Strict concavity of `Real.log` midpoint lemma**: if `∫ log ((T₁ + T₂) / 2) ∂μ` does not
exceed `(∫ log T₁ ∂μ + ∫ log T₂ ∂μ) / 2`, then `T₁ =ᵐ[μ] T₂`. -/
theorem ae_eq_of_midpoint_log_integral_le {μ : Measure Ω} {T₁ T₂ : Ω → ℝ}
    (h1 : HasLogGrowth μ T₁) (h2 : HasLogGrowth μ T₂)
    (hm : Integrable (fun x ↦ Real.log ((T₁ x + T₂ x) / 2)) μ)
    (hle : ∫ x, Real.log ((T₁ x + T₂ x) / 2) ∂μ ≤
      (∫ x, Real.log (T₁ x) ∂μ + ∫ x, Real.log (T₂ x) ∂μ) / 2) :
    T₁ =ᵐ[μ] T₂ := by
  let gap : Ω → ℝ := fun x ↦
    Real.log ((T₁ x + T₂ x) / 2) - (Real.log (T₁ x) + Real.log (T₂ x)) / 2
  have havg_int : Integrable (fun x ↦ (Real.log (T₁ x) + Real.log (T₂ x)) / 2) μ :=
    (h1.integrable_log.add h2.integrable_log).div_const 2
  have hgap_nn : 0 ≤ᵐ[μ] gap := by
    filter_upwards [h1.ae_pos, h2.ae_pos] with x hx1 hx2
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 hx1 hx2
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconc
    have h1x : (1 / 2 : ℝ) * T₁ x + (1 / 2 : ℝ) * T₂ x = (T₁ x + T₂ x) / 2 := by ring
    rw [h1x] at hconc; change (0 : ℝ) ≤ _; dsimp only [gap]; linarith
  have hgap_ae : gap =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hgap_nn (hm.sub havg_int)).1
      (le_antisymm (by rw [integral_sub hm havg_int, integral_div,
          integral_add h1.integrable_log h2.integrable_log]; linarith)
        (integral_nonneg_of_ae hgap_nn))
  filter_upwards [h1.ae_pos, h2.ae_pos, hgap_ae] with x hx1 hx2 hgx
  by_contra hne
  have hlt := strictConcaveOn_log_Ioi.2 hx1 hx2 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have h1x : (1 / 2 : ℝ) * T₁ x + (1 / 2 : ℝ) * T₂ x = (T₁ x + T₂ x) / 2 := by ring
  rw [h1x] at hlt; have : gap x = 0 := hgx; dsimp only [gap] at this; linarith

private lemma isCompositeEStatistic_midpoint {P : Θ₀ → Measure Ω} {T₁ T₂ : Ω → ℝ}
    (h1 : IsCompositeEStatistic P T₁) (h2 : IsCompositeEStatistic P T₂) :
    IsCompositeEStatistic P (fun x ↦ (T₁ x + T₂ x) / 2) := fun θ₀ ↦
  ⟨((h1 θ₀).integrable.add (h2 θ₀).integrable).div_const 2,
    by filter_upwards [(h1 θ₀).ae_nonneg, (h2 θ₀).ae_nonneg] with x hx1 hx2; linarith,
    by rw [integral_div, integral_add (h1 θ₀).integrable (h2 θ₀).integrable]
       linarith [(h1 θ₀).integral_le_one, (h2 θ₀).integral_le_one]⟩

private lemma hasLogGrowth_midpoint {μ : Measure Ω} {T₁ T₂ : Ω → ℝ}
    (h1_meas : Measurable T₁) (h2_meas : Measurable T₂)
    (h1 : HasLogGrowth μ T₁) (h2 : HasLogGrowth μ T₂) :
    HasLogGrowth μ (fun x ↦ (T₁ x + T₂ x) / 2) := by
  refine ⟨by filter_upwards [h1.ae_pos, h2.ae_pos] with x hx1 hx2; linarith,
    (h1.integrable_log.abs.add h2.integrable_log.abs).mono'
      ((h1_meas.add h2_meas).div_const 2).log.aestronglyMeasurable ?_⟩
  filter_upwards [h1.ae_pos, h2.ae_pos] with x hx1 hx2
  rw [Real.norm_eq_abs, abs_le]
  change -(|Real.log (T₁ x)| + |Real.log (T₂ x)|) ≤ Real.log ((T₁ x + T₂ x) / 2) ∧
    Real.log ((T₁ x + T₂ x) / 2) ≤ |Real.log (T₁ x)| + |Real.log (T₂ x)|
  rcases le_total (T₁ x) (T₂ x) with h | h
  · have hlo := Real.log_le_log hx1 (show T₁ x ≤ (T₁ x + T₂ x) / 2 by linarith)
    have hhi := Real.log_le_log (show 0 < (T₁ x + T₂ x) / 2 by linarith)
      (show (T₁ x + T₂ x) / 2 ≤ T₂ x by linarith)
    exact ⟨by linarith [neg_abs_le (Real.log (T₁ x)), abs_nonneg (Real.log (T₂ x))],
      by linarith [le_abs_self (Real.log (T₂ x)), abs_nonneg (Real.log (T₁ x))]⟩
  · have hlo := Real.log_le_log hx2 (show T₂ x ≤ (T₁ x + T₂ x) / 2 by linarith)
    have hhi := Real.log_le_log (show 0 < (T₁ x + T₂ x) / 2 by linarith)
      (show (T₁ x + T₂ x) / 2 ≤ T₁ x by linarith)
    exact ⟨by linarith [neg_abs_le (Real.log (T₂ x)), abs_nonneg (Real.log (T₁ x))],
      by linarith [le_abs_self (Real.log (T₁ x)), abs_nonneg (Real.log (T₂ x))]⟩

/-- **Essential uniqueness under an optimal Bayes mixture (`HaarPaper.tex`, Section 8.2)**. -/
theorem growEStatistic_ae_eq_mixtureMeasure
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    {κ₀ : Kernel Θ₀ Ω} [IsMarkovKernel κ₀] {κ₁ : Kernel Θ₁ Ω} [IsMarkovKernel κ₁]
    {ν₀ : Measure Θ₀} [IsProbabilityMeasure ν₀] {ν₁ : Measure Θ₁} [IsProbabilityMeasure ν₁]
    {T₁ T₂ : Ω → ℝ} (hT₁ : IsGrowEStatistic κ₀ κ₁ T₁) (hT₂ : IsGrowEStatistic κ₀ κ₁ T₂)
    (hfin : klDiv (mixtureMeasure κ₁ ν₁) (mixtureMeasure κ₀ ν₀) ≠ ⊤)
    (hopt₁ : (⨅ θ₁, ((∫ x, Real.log (T₁ x) ∂(κ₁ θ₁) : ℝ) : EReal)) =
      ((klDiv (mixtureMeasure κ₁ ν₁) (mixtureMeasure κ₀ ν₀)).toReal : EReal))
    (hlog₁ : HasLogGrowth (mixtureMeasure κ₁ ν₁) T₁)
    (hlog₂ : HasLogGrowth (mixtureMeasure κ₁ ν₁) T₂) :
    T₁ =ᵐ[mixtureMeasure κ₁ ν₁] T₂ := by
  set Pν := mixtureMeasure κ₀ ν₀; set Qν := mixtureMeasure κ₁ ν₁; set c := (klDiv Qν Pν).toReal
  have hopt₂ : (⨅ θ₁, ((∫ x, Real.log (T₂ x) ∂(κ₁ θ₁) : ℝ) : EReal)) = (c : EReal) :=
    le_antisymm (hopt₁ ▸ hT₁.2.2.2 T₂ hT₂.1 hT₂.2.1 hT₂.2.2.1)
      (hopt₁ ▸ hT₂.2.2.2 T₁ hT₁.1 hT₁.2.1 hT₁.2.2.1)
  have hge_mix : ∀ {T : Ω → ℝ}, (⨅ θ₁, ((∫ x, Real.log (T x) ∂(κ₁ θ₁) : ℝ) : EReal)) = (c : EReal) →
      HasLogGrowth Qν T → c ≤ ∫ x, Real.log (T x) ∂Qν := fun {T} hopt hlog ↦ by
    have hQν_eq : Qν = (κ₁ ∘ₖ Kernel.const Unit ν₁) () := by
      rw [show Qν = κ₁ ∘ₘ ν₁ from rfl, Measure.comp_eq_comp_const_apply]
    have hlog_comp : Integrable (fun x ↦ Real.log (T x)) ((κ₁ ∘ₖ Kernel.const Unit ν₁) ()) :=
      hQν_eq ▸ hlog.integrable_log
    rw [hQν_eq, Kernel.integral_comp hlog_comp, Kernel.const_apply]
    calc c = ∫ _θ₁, c ∂ν₁ := by simp
      _ ≤ ∫ θ₁, ∫ x, Real.log (T x) ∂(κ₁ θ₁) ∂ν₁ := integral_mono (integrable_const c)
          (by simpa only [Kernel.const_apply] using hlog_comp.integral_comp)
          fun θ₁ ↦ EReal.coe_le_coe_iff.1 (hopt ▸ iInf_le _ θ₁)
  have hmid_log := hasLogGrowth_midpoint hT₁.1 hT₂.1 hlog₁ hlog₂
  have hmid_le : ∫ x, Real.log ((T₁ x + T₂ x) / 2) ∂Qν ≤ c :=
    integral_log_le_toReal_klDiv
      ((isCompositeEStatistic_midpoint hT₁.2.1 hT₂.2.1).isEVariable_mixtureMeasure
        ((hT₁.1.add hT₂.1).div_const 2).aestronglyMeasurable) hmid_log hfin
  exact ae_eq_of_midpoint_log_integral_le hlog₁ hlog₂ hmid_log.integrable_log
    (by linarith [hge_mix hopt₁ hlog₁, hge_mix hopt₂ hlog₂])

/-- **Essential uniqueness at any attaining alternative (`HaarPaper.tex`, Section 8.2)**. -/
theorem growEStatistic_ae_eq_of_attaining
    [MeasurableSpace Θ₀] {κ₀ : Kernel Θ₀ Ω} [IsMarkovKernel κ₀] {κ₁ : Θ₁ → Measure Ω}
    [∀ θ₁, IsProbabilityMeasure (κ₁ θ₁)]
    {T₁ T₂ : Ω → ℝ} (hT₁ : IsGrowEStatistic κ₀ κ₁ T₁) (hT₂ : IsGrowEStatistic κ₀ κ₁ T₂)
    {kl : ℝ≥0∞} (hfin : kl ≠ ⊤)
    (hopt₁ : (⨅ θ₁, ((∫ x, Real.log (T₁ x) ∂(κ₁ θ₁) : ℝ) : EReal)) = (kl.toReal : EReal))
    (θ₁ : Θ₁)
    (hatt : (⨅ (ν₀ : Measure Θ₀) (_ : IsProbabilityMeasure ν₀),
        klDiv (κ₁ θ₁) (mixtureMeasure κ₀ ν₀)) = kl) :
    T₁ =ᵐ[κ₁ θ₁] T₂ := by
  have hopt₂ : (⨅ q, ((∫ x, Real.log (T₂ x) ∂(κ₁ q) : ℝ) : EReal)) = (kl.toReal : EReal) :=
    le_antisymm (hopt₁ ▸ hT₁.2.2.2 T₂ hT₂.1 hT₂.2.1 hT₂.2.2.1)
      (hopt₁ ▸ hT₂.2.2.2 T₁ hT₁.1 hT₁.2.1 hT₁.2.2.1)
  have hmid := hasLogGrowth_midpoint hT₁.1 hT₂.1 (hT₁.2.2.1 θ₁) (hT₂.2.2.1 θ₁)
  have hof : ENNReal.ofReal (∫ x, Real.log ((T₁ x + T₂ x) / 2) ∂(κ₁ θ₁)) ≤ kl := by
    rw [← hatt]; exact le_iInf₂ fun ν₀ _ ↦ ofReal_integral_log_le_klDiv
      ((isCompositeEStatistic_midpoint hT₁.2.1 hT₂.2.1).isEVariable_mixtureMeasure
        ((hT₁.1.add hT₂.1).div_const 2).aestronglyMeasurable) hmid
  have hmid_le : ∫ x, Real.log ((T₁ x + T₂ x) / 2) ∂(κ₁ θ₁) ≤ kl.toReal := by
    by_cases hnn : 0 ≤ ∫ x, Real.log ((T₁ x + T₂ x) / 2) ∂(κ₁ θ₁)
    · rw [← ENNReal.toReal_ofReal hnn]; exact ENNReal.toReal_mono hfin hof
    · exact (not_le.1 hnn).le.trans ENNReal.toReal_nonneg
  exact ae_eq_of_midpoint_log_integral_le (hT₁.2.2.1 θ₁) (hT₂.2.2.1 θ₁) hmid.integrable_log
    (by linarith [EReal.coe_le_coe_iff.1 (hopt₁ ▸ iInf_le _ θ₁),
      EReal.coe_le_coe_iff.1 (hopt₂ ▸ iInf_le _ θ₁)])

end MultiGroupUniqueness

/-- Data of a composite group-invariant representation `(G, Δ₀, Δ₁, π₀★, π₁★)` satisfying the
hypotheses of Proposition `prop:composite_invariant_grow` (`HaarPaper.tex`, Section 8.2). -/
structure CompositeInvariantData (G Δ₀ Δ₁ Ω ℳ : Type*) [MeasurableSpace G] [MeasurableSpace Δ₀]
    [MeasurableSpace Δ₁] [MeasurableSpace Ω] [MeasurableSpace ℳ] where
  /-- Null Markov kernel indexed by `(G, Δ₀)`. -/
  κ₀ : Kernel (G × Δ₀) Ω
  /-- Alternative Markov kernel indexed by `(G, Δ₁)`. -/
  κ₁ : Kernel (G × Δ₁) Ω
  [markov₀ : IsMarkovKernel κ₀]
  [markov₁ : IsMarkovKernel κ₁]
  /-- Measurable invariant statistic `m : Ω → ℳ`. -/
  m : Ω → ℳ
  hm : Measurable m
  /-- Induced null marginal kernel on `ℳ` indexed by `Δ₀`. -/
  κ₀_M : Kernel Δ₀ ℳ
  /-- Induced alternative marginal kernel on `ℳ` indexed by `Δ₁`. -/
  κ₁_M : Kernel Δ₁ ℳ
  hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀
  hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁
  /-- Optimal null prior `π₀★` on `Δ₀`. -/
  π₀s : Measure Δ₀
  /-- Optimal alternative prior `π₁★` on `Δ₁`. -/
  π₁s : Measure Δ₁
  [prob₀ : IsProbabilityMeasure π₀s]
  [prob₁ : IsProbabilityMeasure π₁s]
  hfin : klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≠ ⊤
  hac₀ : ∀ δ₀, κ₀_M δ₀ ≪ mixtureMeasure κ₀_M π₀s
  hfin₁ : ∀ δ₁, klDiv (κ₁_M δ₁) (mixtureMeasure κ₀_M π₀s) ≠ ⊤
  hmin : ∀ (π₀ : Measure Δ₀) (π₁ : Measure Δ₁), IsProbabilityMeasure π₀ →
    IsProbabilityMeasure π₁ → klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≤
      klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀)

attribute [local instance] CompositeInvariantData.markov₀ CompositeInvariantData.markov₁
  CompositeInvariantData.prob₀ CompositeInvariantData.prob₁

section MultiGroupComparison

variable {Θ₀' Θ₁' Ω : Type*} [MeasurableSpace Ω]

/-- Optimal invariant Bayes-marginal likelihood ratio `T*(x) = dQ★_M/dP★_M (m x)`. -/
def CompositeInvariantData.eStat {G Δ₀ Δ₁ ℳ : Type*} [MeasurableSpace G] [MeasurableSpace Δ₀]
    [MeasurableSpace Δ₁] [MeasurableSpace ℳ] (D : CompositeInvariantData G Δ₀ Δ₁ Ω ℳ) (x : Ω) : ℝ :=
  ((mixtureMeasure D.κ₁_M D.π₁s).rnDeriv (mixtureMeasure D.κ₀_M D.π₀s) (D.m x)).toReal

/-- The `Theorem 2` mixture-KL identity for a `CompositeInvariantData` tuple. -/
def CompositeInvariantData.MainIdentity {G Δ₀ Δ₁ ℳ : Type*} [MeasurableSpace G]
    [MeasurableSpace Δ₀] [MeasurableSpace Δ₁] [MeasurableSpace ℳ]
    (D : CompositeInvariantData G Δ₀ Δ₁ Ω ℳ) : Prop :=
  (⨅ (ρ₀ : Measure G) (_ : IsProbabilityMeasure ρ₀) (ρ₁ : Measure G)
      (_ : IsProbabilityMeasure ρ₁), klDiv (mixtureMeasure (priorMixedKernel D.κ₁ D.π₁s) ρ₁)
        (mixtureMeasure (priorMixedKernel D.κ₀ D.π₀s) ρ₀)) =
    klDiv (mixtureMeasure D.κ₁_M D.π₁s) (mixtureMeasure D.κ₀_M D.π₀s)

/-- **Transfer across group representations (`HaarPaper.tex`, Section 8.2, lines 1834–1835)**. -/
theorem grow_of_one_group_representation {Gₐ Δₐ₀ Δₐ₁ ℳₐ : Type*} [MeasurableSpace Gₐ]
    [MeasurableSpace Δₐ₀] [MeasurableSpace Δₐ₁] [MeasurableSpace ℳₐ]
    (Dₐ : CompositeInvariantData Gₐ Δₐ₀ Δₐ₁ Ω ℳₐ) (hmainₐ : Dₐ.MainIdentity)
    (P_b : Θ₀' → Measure Ω) (Q_b : Θ₁' → Measure Ω)
    (hP : range Dₐ.κ₀ = range P_b) (hQ : range Dₐ.κ₁ = range Q_b) :
    IsGrowEStatistic P_b Q_b Dₐ.eStat :=
  (isGrowEStatistic_congr_range hP hQ _).1
    (composite_invariant_grow Dₐ.κ₀ Dₐ.κ₁ Dₐ.m Dₐ.hm Dₐ.κ₀_M Dₐ.κ₁_M Dₐ.hm₀ Dₐ.hm₁
      Dₐ.π₀s Dₐ.π₁s Dₐ.hfin Dₐ.hac₀ Dₐ.hfin₁ Dₐ.hmin hmainₐ).1

/-- **Two group representations agree on attaining alternatives (`HaarPaper.tex`, Section 8.2)**. -/
theorem two_group_representations_grow_ae_eq_on_attaining
    {Gₐ Δₐ₀ Δₐ₁ G_b Δ_b0 Δ_b1 ℳₐ ℳ_b : Type*}
    [MeasurableSpace Gₐ] [MeasurableSpace Δₐ₀] [MeasurableSpace Δₐ₁]
    [MeasurableSpace G_b] [MeasurableSpace Δ_b0] [MeasurableSpace Δ_b1]
    [MeasurableSpace ℳₐ] [MeasurableSpace ℳ_b]
    (Dₐ : CompositeInvariantData Gₐ Δₐ₀ Δₐ₁ Ω ℳₐ) (hmainₐ : Dₐ.MainIdentity)
    (D_b : CompositeInvariantData G_b Δ_b0 Δ_b1 Ω ℳ_b) (hmain_b : D_b.MainIdentity)
    (hP : range Dₐ.κ₀ = range D_b.κ₀) (hQ : range Dₐ.κ₁ = range D_b.κ₁) (p : Gₐ × Δₐ₁)
    (hatt : (⨅ (ν₀ : Measure (Gₐ × Δₐ₀)) (_ : IsProbabilityMeasure ν₀),
        klDiv (Dₐ.κ₁ p) (mixtureMeasure Dₐ.κ₀ ν₀)) =
      klDiv (mixtureMeasure Dₐ.κ₁_M Dₐ.π₁s) (mixtureMeasure Dₐ.κ₀_M Dₐ.π₀s)) :
    Dₐ.eStat =ᵐ[Dₐ.κ₁ p] D_b.eStat := by
  obtain ⟨hgrowₐ, -, hdualₐ⟩ := composite_invariant_grow Dₐ.κ₀ Dₐ.κ₁ Dₐ.m Dₐ.hm Dₐ.κ₀_M Dₐ.κ₁_M
    Dₐ.hm₀ Dₐ.hm₁ Dₐ.π₀s Dₐ.π₁s Dₐ.hfin Dₐ.hac₀ Dₐ.hfin₁ Dₐ.hmin hmainₐ
  have hgrow_b := grow_of_one_group_representation D_b hmain_b Dₐ.κ₀ Dₐ.κ₁ hP.symm hQ.symm
  have hopt_a : (⨅ q, ((∫ x, Real.log (Dₐ.eStat x) ∂(Dₐ.κ₁ q) : ℝ) : EReal)) =
      ((klDiv (mixtureMeasure Dₐ.κ₁_M Dₐ.π₁s) (mixtureMeasure Dₐ.κ₀_M Dₐ.π₀s)).toReal : EReal) :=
    le_antisymm (hdualₐ ▸ le_iSup_of_le Dₐ.eStat (le_iSup_of_le hgrowₐ.1
        (le_iSup_of_le hgrowₐ.2.1 (le_iSup_of_le hgrowₐ.2.2.1 le_rfl))))
      (hdualₐ ▸ iSup_le fun T ↦ iSup_le fun hTm ↦ iSup_le fun hTe ↦ iSup_le fun hTlog ↦
        hgrowₐ.2.2.2 T hTm hTe hTlog)
  exact growEStatistic_ae_eq_of_attaining hgrowₐ hgrow_b Dₐ.hfin hopt_a p hatt

/-- **Two group representations agree on all simple-after-reduction alternatives (`HaarPaper.tex`,
Section 8.2, lines 1831–1839)**. -/
theorem two_group_representations_grow_ae_eq_of_subsingleton
    {Gₐ Δₐ₀ Δₐ₁ G_b Δ_b0 Δ_b1 ℳₐ ℳ_b : Type*} [Group Gₐ] [MeasurableSpace Gₐ] [MeasurableMul₂ Gₐ]
    [MulAction Gₐ Ω] [MeasurableConstSMul Gₐ Ω] [MeasurableSpace Δₐ₀] [MeasurableSpace Δₐ₁]
    [Subsingleton Δₐ₁] [MeasurableSpace G_b] [MeasurableSpace Δ_b0] [MeasurableSpace Δ_b1]
    [MeasurableSpace ℳₐ] [MeasurableSpace ℳ_b]
    (Dₐ : CompositeInvariantData Gₐ Δₐ₀ Δₐ₁ Ω ℳₐ)
    (hinvₐ₀ : ∀ g h δ₀, (Dₐ.κ₀ (h, δ₀)).map (g • ·) = Dₐ.κ₀ (g * h, δ₀))
    (hinvₐ₁ : ∀ g h δ₁, (Dₐ.κ₁ (h, δ₁)).map (g • ·) = Dₐ.κ₁ (g * h, δ₁))
    (hsingleₐ : (⨅ (ρ₀ : Measure Gₐ) (_ : IsProbabilityMeasure ρ₀),
        klDiv (priorMixedKernel Dₐ.κ₁ Dₐ.π₁s 1)
          (mixtureMeasure (priorMixedKernel Dₐ.κ₀ Dₐ.π₀s) ρ₀)) =
      klDiv (mixtureMeasure Dₐ.κ₁_M Dₐ.π₁s) (mixtureMeasure Dₐ.κ₀_M Dₐ.π₀s))
    (D_b : CompositeInvariantData G_b Δ_b0 Δ_b1 Ω ℳ_b) (hmain_b : D_b.MainIdentity)
    (hP : range Dₐ.κ₀ = range D_b.κ₀) (hQ : range Dₐ.κ₁ = range D_b.κ₁) :
    ∀ Q ∈ range Dₐ.κ₁, Dₐ.eStat =ᵐ[Q] D_b.eStat := by
  rintro _ ⟨⟨g, δ₁⟩, rfl⟩
  have hprior_eq : ∀ h : Gₐ, priorMixedKernel Dₐ.κ₁ Dₐ.π₁s h = Dₐ.κ₁ (h, δ₁) := fun h ↦ by
    ext s hs; rw [priorMixedKernel_apply Dₐ.κ₁ Dₐ.π₁s h hs]
    have hc : ∀ δ' : Δₐ₁, Dₐ.κ₁ (h, δ') s = Dₐ.κ₁ (h, δ₁) s := fun δ' ↦ by
      rw [Subsingleton.elim δ' δ₁]
    simp [hc]
  have hmainₐ : Dₐ.MainIdentity :=
    le_antisymm (hsingleₐ ▸ le_iInf₂ fun ρ₀ hρ₀ ↦ iInf₂_le_of_le ρ₀ hρ₀
        (iInf₂_le_of_le (Measure.dirac 1) inferInstance (by rw [mixtureMeasure_dirac])))
      (le_iInf₂ fun ρ₀ _ ↦ le_iInf₂ fun ρ₁ _ ↦
        (by rw [mixtureMeasure_priorMixedKernel Dₐ.κ₁ Dₐ.π₁s ρ₁,
              mixtureMeasure_priorMixedKernel Dₐ.κ₀ Dₐ.π₀s ρ₀,
              map_mixtureMeasure_prod_eq Dₐ.hm Dₐ.hm₁, map_mixtureMeasure_prod_eq Dₐ.hm Dₐ.hm₀,
              Measure.map_snd_prod, Measure.map_snd_prod, measure_univ, measure_univ,
              one_smul, one_smul] :
          klDiv (mixtureMeasure Dₐ.κ₁_M Dₐ.π₁s) (mixtureMeasure Dₐ.κ₀_M Dₐ.π₀s) =
            klDiv ((mixtureMeasure (priorMixedKernel Dₐ.κ₁ Dₐ.π₁s) ρ₁).map Dₐ.m)
              ((mixtureMeasure (priorMixedKernel Dₐ.κ₀ Dₐ.π₀s) ρ₀).map Dₐ.m)) ▸
          klDiv_map_le _ _ Dₐ.hm)
  have hatt : (⨅ (ν₀ : Measure (Gₐ × Δₐ₀)) (_ : IsProbabilityMeasure ν₀),
      klDiv (Dₐ.κ₁ (g, δ₁)) (mixtureMeasure Dₐ.κ₀ ν₀)) =
      klDiv (mixtureMeasure Dₐ.κ₁_M Dₐ.π₁s) (mixtureMeasure Dₐ.κ₀_M Dₐ.π₀s) :=
    le_antisymm (by
        have hshift := iInf_klDiv_mixtureMeasure_eq_of_isGroupInvariantKernel
          (isGroupInvariantKernel_priorMixedKernel hinvₐ₀ Dₐ.π₀s)
          (isGroupInvariantKernel_priorMixedKernel hinvₐ₁ Dₐ.π₁s) g 1
        rw [hsingleₐ] at hshift; rw [← hshift]; refine le_iInf₂ fun ρ₀ _ ↦ ?_
        rw [hprior_eq g, mixtureMeasure_priorMixedKernel Dₐ.κ₀ Dₐ.π₀s ρ₀]
        exact iInf₂_le (ρ₀.prod Dₐ.π₀s) (inferInstance : IsProbabilityMeasure (ρ₀.prod Dₐ.π₀s)))
      (le_iInf₂ fun ν₀ _ ↦ by
        have hprob_snd : IsProbabilityMeasure (ν₀.map Prod.snd) :=
          ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; simp⟩
        exact (Dₐ.hmin _ _ hprob_snd inferInstance).trans <|
          (by rw [Dₐ.hm₁ g δ₁, mixtureMeasure_dirac, map_mixtureMeasure_prod_eq Dₐ.hm Dₐ.hm₀ ν₀] :
            klDiv (mixtureMeasure Dₐ.κ₁_M (Measure.dirac δ₁))
              (mixtureMeasure Dₐ.κ₀_M (ν₀.map Prod.snd)) =
              klDiv ((Dₐ.κ₁ (g, δ₁)).map Dₐ.m) ((mixtureMeasure Dₐ.κ₀ ν₀).map Dₐ.m)) ▸
            klDiv_map_le _ _ Dₐ.hm)
  exact two_group_representations_grow_ae_eq_on_attaining Dₐ hmainₐ D_b hmain_b hP hQ (g, δ₁) hatt

end MultiGroupComparison

/-! ### Part 4: Non-Degenerate Two-Group Instantiation Witness ($C_4$ vs. $V_4$) -/

section NonIsomorphicTwoGroupWitness

private def finiteWeightMeasure {α : Type*} [MeasurableSpace α] (w : α → ℝ) : Measure α :=
  Measure.count.withDensity fun x ↦ ENNReal.ofReal (w x)

private lemma finiteWeightMeasure_singleton {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (w : α → ℝ) (x : α) :
    finiteWeightMeasure w {x} = ENNReal.ofReal (w x) := by
  rw [finiteWeightMeasure, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
    Measure.count_singleton, mul_one]

private lemma isProbabilityMeasure_finiteWeightMeasure {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {w : α → ℝ} (hnn : ∀ x, 0 ≤ w x)
    (hsum : ∑ x : α, w x = 1) : IsProbabilityMeasure (finiteWeightMeasure w) := ⟨by
  rw [finiteWeightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x), hsum,
    ENNReal.ofReal_one]⟩

private lemma measure_eq_of_singleton_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ ν : Measure α} (h : ∀ x, μ {x} = ν {x}) : μ = ν := by
  have _ := Fintype.ofFinite α; ext s _; classical
  have hs : s = ⋃ x ∈ s.toFinset, ({x} : Set α) := by ext x; simp
  rw [hs, measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.2 hxy)
      (fun _ _ ↦ MeasurableSet.of_discrete),
    measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.2 hxy)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma prod_singleton_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (a : α) (b : β) :
    (μ.prod ν) {(a, b)} = μ {a} * ν {b} := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]

private lemma sum_zMod4_ite (a b : ℝ) (x : ZMod 4) :
    ∑ k : ZMod 4, (if k = x then a else b) = a + 3 * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    Finset.filter_eq', Finset.filter_ne']; simp [Finset.card_erase_of_mem]

private def zMod4EquivKlein : ZMod 4 ≃ ZMod 2 × ZMod 2 :=
  ⟨fun | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (1, 1),
   fun | (0, 0) => 0 | (1, 0) => 1 | (0, 1) => 2 | (1, 1) => 3, by decide, by decide⟩

private def zMod4Spike (a b : ℝ) (k : ZMod 4) : Measure (ZMod 4) :=
  finiteWeightMeasure fun x ↦ if x = k then a else b

private def bernBool (p : ℝ) : Measure Bool :=
  finiteWeightMeasure fun b ↦ if b then p else 1 - p

private lemma isProb_zMod4Spike {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + 3 * b = 1)
    (k : ZMod 4) : IsProbabilityMeasure (zMod4Spike a b k) :=
  isProbabilityMeasure_finiteWeightMeasure (fun _ ↦ by split_ifs <;> assumption)
    (by rw [sum_zMod4_ite, hs])

private lemma isProb_bernBool {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernBool p) :=
  isProbabilityMeasure_finiteWeightMeasure (fun b ↦ by cases b <;> simp <;> linarith)
    (by rw [Fintype.sum_bool]; simp)

private def spikeKernel {G : Type*} [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (a b : ℝ) (f : G → ZMod 4) (ν : Measure Bool) : Kernel (G × Unit) (ZMod 4 × Bool) :=
  ⟨fun p ↦ (zMod4Spike a b (f p.1)).prod ν,
    (Measurable.of_discrete (f := fun g ↦ (zMod4Spike a b (f g)).prod ν)).comp measurable_fst⟩

private lemma isMarkov_spikeKernel {G : Type*} [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + 3 * b = 1) (f : G → ZMod 4)
    (ν : Measure Bool) [IsProbabilityMeasure ν] : IsMarkovKernel (spikeKernel a b f ν) :=
  ⟨fun p ↦ by
    have _ := isProb_zMod4Spike ha hb hs (f p.1)
    change IsProbabilityMeasure ((zMod4Spike a b (f p.1)).prod ν); infer_instance⟩

private lemma map_snd_spikeKernel {G : Type*} [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + 3 * b = 1) (f : G → ZMod 4)
    (ν : Measure Bool) [SFinite ν] (g : G) (u : Unit) :
    (spikeKernel a b f ν (g, u)).map Prod.snd = Kernel.const Unit ν u := by
  have _ := isProb_zMod4Spike ha hb hs (f g)
  change ((zMod4Spike a b (f g)).prod ν).map Prod.snd = ν
  rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma mixtureMeasure_spikeKernel {G : Type*} [Fintype G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + 3 * b = 1)
    (f : G → ZMod 4) (ν : Measure Bool) [SFinite ν] {w : G → ℝ} (hw : ∀ g, 0 ≤ w g)
    {μ : Measure (ZMod 4)}
    (hpt : ∀ x, μ {x} = ENNReal.ofReal (∑ g : G, (if x = f g then a else b) * w g)) :
    mixtureMeasure (priorMixedKernel (spikeKernel a b f ν) (Measure.dirac ()))
      (finiteWeightMeasure w) = μ.prod ν := by
  refine measure_eq_of_singleton_eq fun ⟨x, c⟩ ↦ ?_
  rw [mixtureMeasure_apply _ _ (measurableSet_singleton _), lintegral_fintype, prod_singleton_eq,
    hpt x]
  have hterm : ∀ g : G, priorMixedKernel (spikeKernel a b f ν) (Measure.dirac ()) g {(x, c)} *
      finiteWeightMeasure w {g} = ENNReal.ofReal ((if x = f g then a else b) * w g) * ν {c} :=
    fun g ↦ by
      have _ := isProb_zMod4Spike ha hb hs (f g)
      rw [priorMixedKernel_apply _ _ _ (measurableSet_singleton _), lintegral_dirac,
        show spikeKernel a b f ν (g, ()) = (zMod4Spike a b (f g)).prod ν from rfl,
        prod_singleton_eq, zMod4Spike, finiteWeightMeasure_singleton, finiteWeightMeasure_singleton,
        mul_right_comm, ← ENNReal.ofReal_mul (by split_ifs <;> assumption)]
  simp_rw [hterm, ← Finset.sum_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ ↦ mul_nonneg (by split_ifs <;> assumption) (hw g))]

private lemma klDiv_reduced_le_priorMixed {G Δ₀ Δ₁ Ω ℳ : Type*}
    [MeasurableSpace G] [MeasurableSpace Δ₀] [MeasurableSpace Δ₁] [MeasurableSpace Ω]
    [MeasurableSpace ℳ] (D : CompositeInvariantData G Δ₀ Δ₁ Ω ℳ)
    (ρ₀ ρ₁ : Measure G) [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ₁] :
    klDiv (mixtureMeasure D.κ₁_M D.π₁s) (mixtureMeasure D.κ₀_M D.π₀s) ≤
      klDiv (mixtureMeasure (priorMixedKernel D.κ₁ D.π₁s) ρ₁)
        (mixtureMeasure (priorMixedKernel D.κ₀ D.π₀s) ρ₀) := by
  have _ := D.markov₀; have _ := D.markov₁; have _ := D.prob₀; have _ := D.prob₁
  exact (by rw [mixtureMeasure_priorMixedKernel D.κ₁ D.π₁s ρ₁,
      mixtureMeasure_priorMixedKernel D.κ₀ D.π₀s ρ₀,
      map_mixtureMeasure_prod_eq D.hm D.hm₁, map_mixtureMeasure_prod_eq D.hm D.hm₀,
      Measure.map_snd_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul] :
    klDiv (mixtureMeasure D.κ₁_M D.π₁s) (mixtureMeasure D.κ₀_M D.π₀s) =
      klDiv ((mixtureMeasure (priorMixedKernel D.κ₁ D.π₁s) ρ₁).map D.m)
        ((mixtureMeasure (priorMixedKernel D.κ₀ D.π₀s) ρ₀).map D.m)) ▸
    klDiv_map_le _ _ D.hm

private lemma zMod4Spike_prod_map_equiv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + 3 * b = 1)
    (ν : Measure Bool) [SFinite ν] (k : ZMod 4) (σ : ZMod 4 ≃ ZMod 4) :
    ((zMod4Spike a b k).prod ν).map (fun p : ZMod 4 × Bool ↦ (σ p.1, p.2)) =
      (zMod4Spike a b (σ k)).prod ν := by
  have _ := isProb_zMod4Spike ha hb hs k; have _ := isProb_zMod4Spike ha hb hs (σ k)
  refine measure_eq_of_singleton_eq fun ⟨x, c⟩ ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    show (fun p : ZMod 4 × Bool ↦ (σ p.1, p.2)) ⁻¹' {(x, c)} = {(σ.symm x, c)} by
      ext ⟨y, d⟩; simp [← Equiv.eq_symm_apply],
    prod_singleton_eq, prod_singleton_eq, zMod4Spike, zMod4Spike,
    finiteWeightMeasure_singleton, finiteWeightMeasure_singleton]
  simp [Equiv.symm_apply_eq]

private lemma unit_prob_eq_dirac (π : Measure Unit) [IsProbabilityMeasure π] :
    π = Measure.dirac () :=
  measure_eq_of_singleton_eq fun _ ↦ by
    rw [show ({()} : Set Unit) = Set.univ from Set.eq_univ_of_forall fun _ ↦ rfl,
      measure_univ, measure_univ]

private lemma not_nonempty_mulEquiv_zmod4_klein4 :
    ¬ Nonempty (Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  rintro ⟨e⟩
  have hsq : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y * y = 1 := by decide
  let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd (1 : ZMod 4)
  exact (by decide : g * g ≠ 1) (e.injective (by rw [map_mul, hsq (e g), map_one]))

/-- **Non-degenerate two-group instantiation witness (`HaarPaper.tex`, Section 8.2)**: constructs
two `CompositeInvariantData` representations of the *same* 4-element composite null and alternative
hypotheses on `Ω = ZMod 4 × Bool` with maximal invariant `m = Prod.snd : ZMod 4 × Bool → Bool`,
using the two non-isomorphic groups of order `4` (`C₄ = Multiplicative (ZMod 4)` and
`V₄ = Multiplicative (ZMod 2 × ZMod 2)`). The reduced KL divergence is strictly positive and
strictly smaller than the unmixed KL at the identity, all hypotheses of both
`two_group_representations_grow_ae_eq_of_subsingleton` and
`two_group_representations_grow_ae_eq_on_attaining` hold jointly, and both representations yield
the same GROW e-statistic `Q`-a.e. for every `Q ∈ range Dₐ.κ₁`. -/
theorem exists_nonisomorphic_two_group_representations_grow_ae_eq :
    let _ : MeasurableSpace (Multiplicative (ZMod 4)) := ⊤
    let _ : MeasurableSpace (Multiplicative (ZMod 2 × ZMod 2)) := ⊤
    ∃ (_ : MulAction (Multiplicative (ZMod 4)) (ZMod 4 × Bool))
      (_ : MeasurableConstSMul (Multiplicative (ZMod 4)) (ZMod 4 × Bool))
      (_ : MulAction (Multiplicative (ZMod 2 × ZMod 2)) (ZMod 4 × Bool))
      (_ : MeasurableConstSMul (Multiplicative (ZMod 2 × ZMod 2)) (ZMod 4 × Bool))
      (Dₐ : CompositeInvariantData (Multiplicative (ZMod 4)) Unit Unit (ZMod 4 × Bool) Bool)
      (D_b : CompositeInvariantData (Multiplicative (ZMod 2 × ZMod 2)) Unit Unit
        (ZMod 4 × Bool) Bool),
      ¬ Nonempty (Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
      range Dₐ.κ₀ = range D_b.κ₀ ∧ range Dₐ.κ₁ = range D_b.κ₁ ∧
      (∀ g h : Multiplicative (ZMod 4), g ≠ h → Dₐ.κ₀ (g, ()) ≠ Dₐ.κ₀ (h, ())) ∧
      0 < klDiv (mixtureMeasure Dₐ.κ₁_M Dₐ.π₁s) (mixtureMeasure Dₐ.κ₀_M Dₐ.π₀s) ∧
      klDiv (mixtureMeasure Dₐ.κ₁_M Dₐ.π₁s) (mixtureMeasure Dₐ.κ₀_M Dₐ.π₀s) <
        klDiv (Dₐ.κ₁ (1, ())) (Dₐ.κ₀ (1, ())) ∧
      (∀ g h δ₀, (Dₐ.κ₀ (h, δ₀)).map (g • ·) = Dₐ.κ₀ (g * h, δ₀)) ∧
      (∀ g h δ₁, (Dₐ.κ₁ (h, δ₁)).map (g • ·) = Dₐ.κ₁ (g * h, δ₁)) ∧
      (∀ g h δ₀, (D_b.κ₀ (h, δ₀)).map (g • ·) = D_b.κ₀ (g * h, δ₀)) ∧
      (∀ g h δ₁, (D_b.κ₁ (h, δ₁)).map (g • ·) = D_b.κ₁ (g * h, δ₁)) ∧
      ((⨅ (ρ₀ : Measure (Multiplicative (ZMod 4))) (_ : IsProbabilityMeasure ρ₀),
          klDiv (priorMixedKernel Dₐ.κ₁ Dₐ.π₁s 1)
            (mixtureMeasure (priorMixedKernel Dₐ.κ₀ Dₐ.π₀s) ρ₀)) =
        klDiv (mixtureMeasure Dₐ.κ₁_M Dₐ.π₁s) (mixtureMeasure Dₐ.κ₀_M Dₐ.π₀s)) ∧
      Dₐ.MainIdentity ∧ D_b.MainIdentity ∧
      (∀ p : Multiplicative (ZMod 4) × Unit,
        (⨅ (ν₀ : Measure (Multiplicative (ZMod 4) × Unit)) (_ : IsProbabilityMeasure ν₀),
            klDiv (Dₐ.κ₁ p) (mixtureMeasure Dₐ.κ₀ ν₀)) =
          klDiv (mixtureMeasure Dₐ.κ₁_M Dₐ.π₁s) (mixtureMeasure Dₐ.κ₀_M Dₐ.π₀s)) ∧
      (∀ Q ∈ range Dₐ.κ₁, Dₐ.eStat =ᵐ[Q] D_b.eStat) := by
  let _ : MeasurableSpace (Multiplicative (ZMod 4)) := ⊤
  let _ : MeasurableSpace (Multiplicative (ZMod 2 × ZMod 2)) := ⊤
  have _ : DiscreteMeasurableSpace (Multiplicative (ZMod 4)) := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Multiplicative (ZMod 2 × ZMod 2)) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableMul₂ (Multiplicative (ZMod 4)) := ⟨measurable_of_countable _⟩
  let actₐ : MulAction (Multiplicative (ZMod 4)) (ZMod 4 × Bool) :=
    { smul := fun g p ↦ (Multiplicative.toAdd g + p.1, p.2)
      one_smul := fun ⟨x, _⟩ ↦ Prod.ext (zero_add x) rfl
      mul_smul := fun _ _ ⟨_, _⟩ ↦ Prod.ext (add_assoc _ _ _) rfl }
  let act_b : MulAction (Multiplicative (ZMod 2 × ZMod 2)) (ZMod 4 × Bool) :=
    { smul := fun g p ↦ (zMod4EquivKlein.symm (Multiplicative.toAdd g + zMod4EquivKlein p.1), p.2)
      one_smul := fun ⟨x, _⟩ ↦ Prod.ext (by change zMod4EquivKlein.symm (0 + _) = _; simp) rfl
      mul_smul := fun g h ⟨x, _⟩ ↦ Prod.ext (by
        change zMod4EquivKlein.symm (Multiplicative.toAdd g + Multiplicative.toAdd h +
          zMod4EquivKlein x) = zMod4EquivKlein.symm (Multiplicative.toAdd g +
          zMod4EquivKlein (zMod4EquivKlein.symm (Multiplicative.toAdd h + zMod4EquivKlein x)))
        simp [add_assoc]) rfl }
  have hmcₐ : MeasurableConstSMul (Multiplicative (ZMod 4)) (ZMod 4 × Bool) :=
    ⟨fun _ ↦ measurable_of_countable _⟩
  have hmc_b : MeasurableConstSMul (Multiplicative (ZMod 2 × ZMod 2)) (ZMod 4 × Bool) :=
    ⟨fun _ ↦ measurable_of_countable _⟩
  let PM : Measure Bool := bernBool (1 / 3); let QM : Measure Bool := bernBool (2 / 3)
  have _ : IsProbabilityMeasure PM := isProb_bernBool (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure QM := isProb_bernBool (by norm_num) (by norm_num)
  have hμp := isProb_zMod4Spike (a := 5 / 8) (b := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
  have hνp := isProb_zMod4Spike (a := 1 / 2) (b := 1 / 6) (by norm_num) (by norm_num) (by norm_num)
  let unif4 : Measure (ZMod 4) := zMod4Spike (1 / 4) (1 / 4) 0
  have _ : IsProbabilityMeasure unif4 :=
    isProb_zMod4Spike (by norm_num) (by norm_num) (by norm_num) 0
  have hQacP : QM ≪ PM := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [Set.eq_empty_iff_forall_notMem.2 fun b hb ↦ (by
      cases b <;> simp [PM, bernBool, finiteWeightMeasure_singleton]; norm_num : PM {b} ≠ 0)
      (measure_mono_null (Set.singleton_subset_iff.2 hb) hs), measure_empty]
  have hkl_fin : klDiv QM PM ≠ ⊤ := klDiv_ne_top hQacP Integrable.of_finite
  have hkl_pos : 0 < klDiv QM PM := pos_iff_ne_zero.2 fun h0 ↦ by
    have hr := congrArg (fun μ : Measure Bool ↦ (μ {true}).toReal) ((klDiv_eq_zero_iff).1 h0)
    simp only [QM, PM, bernBool, finiteWeightMeasure_singleton, ite_true] at hr; norm_num at hr
  let mkData : ∀ {G : Type} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
      (f : G → ZMod 4), CompositeInvariantData G Unit Unit (ZMod 4 × Bool) Bool := fun f ↦
    { κ₀ := spikeKernel (5 / 8) (1 / 8) f PM, κ₁ := spikeKernel (1 / 2) (1 / 6) f QM,
      markov₀ := isMarkov_spikeKernel (by norm_num) (by norm_num) (by norm_num) f PM,
      markov₁ := isMarkov_spikeKernel (by norm_num) (by norm_num) (by norm_num) f QM,
      m := Prod.snd, hm := measurable_snd,
      κ₀_M := Kernel.const Unit PM, κ₁_M := Kernel.const Unit QM,
      hm₀ := map_snd_spikeKernel (by norm_num) (by norm_num) (by norm_num) f PM,
      hm₁ := map_snd_spikeKernel (by norm_num) (by norm_num) (by norm_num) f QM,
      π₀s := Measure.dirac (), π₁s := Measure.dirac (),
      hfin := by simpa [mixtureMeasure_dirac] using hkl_fin,
      hac₀ := fun _ ↦ by rw [mixtureMeasure_dirac],
      hfin₁ := fun _ ↦ by simpa [mixtureMeasure_dirac] using hkl_fin,
      hmin := fun π₀ π₁ _ _ ↦ by rw [unit_prob_eq_dirac π₀, unit_prob_eq_dirac π₁] }
  let Dₐ := mkData (G := Multiplicative (ZMod 4)) Multiplicative.toAdd
  let D_b := mkData (G := Multiplicative (ZMod 2 × ZMod 2))
    (zMod4EquivKlein.symm ∘ Multiplicative.toAdd)
  have _ : IsMarkovKernel Dₐ.κ₀ := Dₐ.markov₀; have _ : IsMarkovKernel Dₐ.κ₁ := Dₐ.markov₁
  have _ : IsMarkovKernel D_b.κ₀ := D_b.markov₀; have _ : IsMarkovKernel D_b.κ₁ := D_b.markov₁
  have hrange : ∀ (f : ZMod 4 → Measure (ZMod 4 × Bool)),
      range (fun p : Multiplicative (ZMod 4) × Unit ↦ f (Multiplicative.toAdd p.1)) =
      range (fun p : Multiplicative (ZMod 2 × ZMod 2) × Unit ↦
        f (zMod4EquivKlein.symm (Multiplicative.toAdd p.1))) := fun f ↦ by
    ext μ; exact ⟨fun ⟨⟨g, _⟩, h⟩ ↦ ⟨(Multiplicative.ofAdd (zMod4EquivKlein
        (Multiplicative.toAdd g)), ()), by simpa using h⟩,
      fun ⟨⟨g, _⟩, h⟩ ↦ ⟨(Multiplicative.ofAdd (zMod4EquivKlein.symm
        (Multiplicative.toAdd g)), ()), by simpa using h⟩⟩
  have hP : range Dₐ.κ₀ = range D_b.κ₀ := hrange fun k ↦ (zMod4Spike (5 / 8) (1 / 8) k).prod PM
  have hQ : range Dₐ.κ₁ = range D_b.κ₁ := hrange fun k ↦ (zMod4Spike (1 / 2) (1 / 6) k).prod QM
  have hinj₀ : ∀ g h : Multiplicative (ZMod 4), g ≠ h → Dₐ.κ₀ (g, ()) ≠ Dₐ.κ₀ (h, ()) := by
    intro g h hne heq
    have hpt := congrArg (fun μ : Measure (ZMod 4 × Bool) ↦
      (μ {(Multiplicative.toAdd g, true)}).toReal) heq
    have hne' : Multiplicative.toAdd g ≠ Multiplicative.toAdd h :=
      fun he ↦ hne (Multiplicative.toAdd.injective he)
    change (((zMod4Spike (5 / 8) (1 / 8) (Multiplicative.toAdd g)).prod PM) _).toReal =
      (((zMod4Spike (5 / 8) (1 / 8) (Multiplicative.toAdd h)).prod PM) _).toReal at hpt
    simp only [prod_singleton_eq, zMod4Spike, PM, bernBool, finiteWeightMeasure_singleton,
      ite_true, hne', ite_false, ENNReal.toReal_mul] at hpt; norm_num at hpt
  have hinvₐ₀ : ∀ g h δ₀, (Dₐ.κ₀ (h, δ₀)).map (g • ·) = Dₐ.κ₀ (g * h, δ₀) := fun g h _ ↦
    zMod4Spike_prod_map_equiv (by norm_num) (by norm_num) (by norm_num) PM
      (Multiplicative.toAdd h) (Equiv.addLeft (Multiplicative.toAdd g))
  have hinvₐ₁ : ∀ g h δ₁, (Dₐ.κ₁ (h, δ₁)).map (g • ·) = Dₐ.κ₁ (g * h, δ₁) := fun g h _ ↦
    zMod4Spike_prod_map_equiv (by norm_num) (by norm_num) (by norm_num) QM
      (Multiplicative.toAdd h) (Equiv.addLeft (Multiplicative.toAdd g))
  have hinv_b : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + 3 * b = 1 → ∀ (ν : Measure Bool)
      [IsProbabilityMeasure ν] (g h : Multiplicative (ZMod 2 × ZMod 2)),
      ((zMod4Spike a b (zMod4EquivKlein.symm (Multiplicative.toAdd h))).prod ν).map (g • ·) =
        (zMod4Spike a b (zMod4EquivKlein.symm (Multiplicative.toAdd (g * h)))).prod ν :=
    fun ha hb hab ν _ g h ↦ (zMod4Spike_prod_map_equiv ha hb hab ν _
      ((zMod4EquivKlein.trans (Equiv.addLeft (Multiplicative.toAdd g))).trans
        zMod4EquivKlein.symm)).trans (by simp)
  have hinv_b0 : ∀ g h δ₀, (D_b.κ₀ (h, δ₀)).map (g • ·) = D_b.κ₀ (g * h, δ₀) := fun g h _ ↦
    hinv_b (by norm_num) (by norm_num) (by norm_num) PM g h
  have hinv_b1 : ∀ g h δ₁, (D_b.κ₁ (h, δ₁)).map (g • ·) = D_b.κ₁ (g * h, δ₁) := fun g h _ ↦
    hinv_b (by norm_num) (by norm_num) (by norm_num) QM g h
  have hstrict : klDiv (mixtureMeasure Dₐ.κ₁_M Dₐ.π₁s) (mixtureMeasure Dₐ.κ₀_M Dₐ.π₀s) <
      klDiv (Dₐ.κ₁ (1, ())) (Dₐ.κ₀ (1, ())) := by
    have _ := hμp 0; have _ := hνp 0
    have hpos_fst : 0 < klDiv (zMod4Spike (1 / 2) (1 / 6) 0) (zMod4Spike (5 / 8) (1 / 8) 0) :=
      pos_iff_ne_zero.2 fun h0 ↦ by
        have h := congrArg (fun μ : Measure (ZMod 4) ↦ (μ {0}).toReal) ((klDiv_eq_zero_iff).1 h0)
        simp only [zMod4Spike, finiteWeightMeasure_singleton, ite_true] at h; norm_num at h
    change klDiv (mixtureMeasure (Kernel.const Unit QM) (Measure.dirac ()))
      (mixtureMeasure (Kernel.const Unit PM) (Measure.dirac ())) <
      klDiv ((zMod4Spike (1 / 2) (1 / 6) 0).prod QM) ((zMod4Spike (5 / 8) (1 / 8) 0).prod PM)
    rw [mixtureMeasure_dirac, mixtureMeasure_dirac, Kernel.const_apply, Kernel.const_apply,
      TauCeti.klDiv_prod_prod, add_comm]
    exact ENNReal.lt_add_right hkl_fin hpos_fst.ne'
  have htoAdd_one : ∀ g : Multiplicative (ZMod 4), (g = 1) ↔ (Multiplicative.toAdd g = 0) :=
    fun g ↦ ⟨fun h ↦ by simp [h], fun h ↦ Multiplicative.toAdd.injective (by simp [h])⟩
  have hsingleₐ : (⨅ (ρ₀ : Measure (Multiplicative (ZMod 4))) (_ : IsProbabilityMeasure ρ₀),
      klDiv (priorMixedKernel Dₐ.κ₁ Dₐ.π₁s 1)
        (mixtureMeasure (priorMixedKernel Dₐ.κ₀ Dₐ.π₀s) ρ₀)) =
      klDiv (mixtureMeasure Dₐ.κ₁_M Dₐ.π₁s) (mixtureMeasure Dₐ.κ₀_M Dₐ.π₀s) := by
    let ρ₀ : Measure (Multiplicative (ZMod 4)) :=
      finiteWeightMeasure fun g ↦ if g = 1 then (3 / 4 : ℝ) else 1 / 12
    have hρ₀_prob : IsProbabilityMeasure ρ₀ :=
      isProbabilityMeasure_finiteWeightMeasure (fun _ ↦ by split_ifs <;> norm_num) (by
        rw [Fintype.sum_equiv Multiplicative.toAdd _
          (fun z : ZMod 4 ↦ if z = 0 then (3 / 4 : ℝ) else 1 / 12)
          (fun g ↦ by simp only [htoAdd_one g]), sum_zMod4_ite]; norm_num)
    have hprior₁ : priorMixedKernel Dₐ.κ₁ Dₐ.π₁s 1 = (zMod4Spike (1 / 2) (1 / 6) 0).prod QM :=
      measure_eq_of_singleton_eq fun p ↦ by
        rw [priorMixedKernel_apply _ _ _ (measurableSet_singleton p)]
        simp [Dₐ, mkData, spikeKernel]
    have hmix₀ : mixtureMeasure (priorMixedKernel Dₐ.κ₀ Dₐ.π₀s) ρ₀ =
        (zMod4Spike (1 / 2) (1 / 6) 0).prod PM := by
      have _ := hνp 0
      refine mixtureMeasure_spikeKernel (by norm_num) (by norm_num) (by norm_num)
        Multiplicative.toAdd PM (fun _ ↦ by split_ifs <;> norm_num) fun x ↦ ?_
      rw [zMod4Spike, finiteWeightMeasure_singleton, Fintype.sum_equiv Multiplicative.toAdd _
        (fun z : ZMod 4 ↦ (if x = z then (5 / 8 : ℝ) else 1 / 8) *
          (if z = 0 then (3 / 4 : ℝ) else 1 / 12)) (fun g ↦ by simp only [htoAdd_one g])]
      congr 1; by_cases hx : x = 0
      · subst hx; simp_rw [show ∀ z : ZMod 4, (if (0 : ZMod 4) = z then (5 / 8 : ℝ) else 1 / 8) *
            (if z = 0 then (3 / 4 : ℝ) else 1 / 12) = if z = 0 then 15 / 32 else 1 / 96 from
          fun z ↦ by
            by_cases hz : z = 0
            · subst hz; simp; norm_num
            · simp [hz, Ne.symm hz]; norm_num]
        rw [sum_zMod4_ite]; norm_num
      · simp_rw [show ∀ z : ZMod 4, (if x = z then (5 / 8 : ℝ) else 1 / 8) *
            (if z = 0 then (3 / 4 : ℝ) else 1 / 12) =
            (if z = x then (5 / 96 : ℝ) else 1 / 96) + (if z = 0 then 1 / 12 else 0) from
          fun z ↦ by
            by_cases hzx : z = x
            · subst hzx; simp [hx]; norm_num
            · by_cases hz0 : z = 0
              · subst hz0; simp [hx, hzx]; norm_num
              · simp [hzx, Ne.symm hzx, hz0]; norm_num]
        rw [Finset.sum_add_distrib, sum_zMod4_ite, sum_zMod4_ite]; simp [hx]; norm_num
    refine le_antisymm (iInf₂_le_of_le ρ₀ hρ₀_prob (by
        have _ := hνp 0; rw [hprior₁, hmix₀, Measure.klDiv_prod_right, measure_univ, one_mul]
        simp [Dₐ, mkData, mixtureMeasure_dirac]))
      (le_iInf₂ fun ρ _ ↦ by
        simpa [mixtureMeasure_dirac] using klDiv_reduced_le_priorMixed Dₐ ρ (Measure.dirac 1))
  have hmain_b : D_b.MainIdentity := by
    let ρU : Measure (Multiplicative (ZMod 2 × ZMod 2)) := finiteWeightMeasure fun _ ↦ (1 / 4 : ℝ)
    have hρU_prob : IsProbabilityMeasure ρU :=
      isProbabilityMeasure_finiteWeightMeasure (fun _ ↦ by norm_num) (by
        simp [Finset.sum_const, (by decide : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4)])
    have hmix_unif : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + 3 * b = 1 → ∀ (ν : Measure Bool)
        [IsProbabilityMeasure ν], mixtureMeasure (priorMixedKernel (spikeKernel a b
          (zMod4EquivKlein.symm ∘ Multiplicative.toAdd) ν) (Measure.dirac ())) ρU = unif4.prod ν :=
      fun {a b} ha hb hab ν _ ↦
        mixtureMeasure_spikeKernel ha hb hab _ ν (fun _ ↦ by norm_num) fun x ↦ by
          rw [Fintype.sum_equiv (Multiplicative.toAdd.trans zMod4EquivKlein.symm) _
            (fun k : ZMod 4 ↦ (if k = x then a else b) * (1 / 4 : ℝ))
            (fun _ ↦ by simp only [Function.comp_apply, Equiv.trans_apply, eq_comm]),
            ← Finset.sum_mul, sum_zMod4_ite, hab, one_mul]
          simp [unif4, zMod4Spike, finiteWeightMeasure_singleton]
    exact le_antisymm (iInf₂_le_of_le ρU hρU_prob (iInf₂_le_of_le ρU hρU_prob (by
        rw [show mixtureMeasure (priorMixedKernel D_b.κ₁ D_b.π₁s) ρU = unif4.prod QM from
            hmix_unif (by norm_num) (by norm_num) (by norm_num) QM,
          show mixtureMeasure (priorMixedKernel D_b.κ₀ D_b.π₀s) ρU = unif4.prod PM from
            hmix_unif (by norm_num) (by norm_num) (by norm_num) PM,
          Measure.klDiv_prod_right, measure_univ, one_mul]
        simp [D_b, mkData, mixtureMeasure_dirac])))
      (le_iInf₂ fun ρ₀ _ ↦ le_iInf₂ fun ρ₁ _ ↦ klDiv_reduced_le_priorMixed D_b ρ₀ ρ₁)
  have hmainₐ : Dₐ.MainIdentity :=
    le_antisymm (hsingleₐ ▸ le_iInf₂ fun ρ₀ hρ₀ ↦ iInf₂_le_of_le ρ₀ hρ₀
        (iInf₂_le_of_le (Measure.dirac 1) inferInstance (by rw [mixtureMeasure_dirac])))
      (le_iInf₂ fun ρ₀ _ ↦ le_iInf₂ fun ρ₁ _ ↦ klDiv_reduced_le_priorMixed Dₐ ρ₀ ρ₁)
  have hatt : ∀ p : Multiplicative (ZMod 4) × Unit,
      (⨅ (ν₀ : Measure (Multiplicative (ZMod 4) × Unit)) (_ : IsProbabilityMeasure ν₀),
          klDiv (Dₐ.κ₁ p) (mixtureMeasure Dₐ.κ₀ ν₀)) =
        klDiv (mixtureMeasure Dₐ.κ₁_M Dₐ.π₁s) (mixtureMeasure Dₐ.κ₀_M Dₐ.π₀s) := fun ⟨g, ()⟩ ↦ by
    refine le_antisymm ?_ (le_iInf₂ fun ν₀ _ ↦ (Dₐ.hmin _ _
        ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; simp⟩ inferInstance).trans <|
      (by rw [Dₐ.hm₁ g (), mixtureMeasure_dirac, map_mixtureMeasure_prod_eq Dₐ.hm Dₐ.hm₀ ν₀] :
        klDiv (mixtureMeasure Dₐ.κ₁_M (Measure.dirac ()))
          (mixtureMeasure Dₐ.κ₀_M (ν₀.map Prod.snd)) =
          klDiv ((Dₐ.κ₁ (g, ())).map Dₐ.m) ((mixtureMeasure Dₐ.κ₀ ν₀).map Dₐ.m)) ▸
        klDiv_map_le _ _ Dₐ.hm)
    have hshift := iInf_klDiv_mixtureMeasure_eq_of_isGroupInvariantKernel
      (isGroupInvariantKernel_priorMixedKernel hinvₐ₀ Dₐ.π₀s)
      (isGroupInvariantKernel_priorMixedKernel hinvₐ₁ Dₐ.π₁s) g 1
    rw [hsingleₐ] at hshift; rw [← hshift]; refine le_iInf₂ fun ρ₀ _ ↦ ?_
    rw [show priorMixedKernel Dₐ.κ₁ Dₐ.π₁s g = Dₐ.κ₁ (g, ()) from measure_eq_of_singleton_eq
        fun x ↦ by rw [priorMixedKernel_apply _ _ _ (measurableSet_singleton x)]; simp [Dₐ, mkData],
      mixtureMeasure_priorMixedKernel Dₐ.κ₀ Dₐ.π₀s ρ₀]
    exact iInf₂_le (ρ₀.prod Dₐ.π₀s) (inferInstance : IsProbabilityMeasure (ρ₀.prod Dₐ.π₀s))
  have hae : ∀ Q ∈ range Dₐ.κ₁, Dₐ.eStat =ᵐ[Q] D_b.eStat :=
    two_group_representations_grow_ae_eq_of_subsingleton Dₐ hinvₐ₀ hinvₐ₁ hsingleₐ D_b hmain_b hP hQ
  have _ : ∀ p, Dₐ.eStat =ᵐ[Dₐ.κ₁ p] D_b.eStat := fun p ↦
    two_group_representations_grow_ae_eq_on_attaining Dₐ hmainₐ D_b hmain_b hP hQ p (hatt p)
  exact ⟨actₐ, hmcₐ, act_b, hmc_b, Dₐ, D_b, not_nonempty_mulEquiv_zmod4_klein4, hP, hQ, hinj₀,
    by simpa [Dₐ, mkData, mixtureMeasure_dirac] using hkl_pos, hstrict, hinvₐ₀, hinvₐ₁, hinv_b0,
    hinv_b1, hsingleₐ, hmainₐ, hmain_b, hatt, hae⟩

end NonIsomorphicTwoGroupWitness

end Papers.arxiv_2208_07610
