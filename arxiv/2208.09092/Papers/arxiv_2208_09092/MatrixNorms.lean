module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman and Alexandra Rodkina, "On Target-Oriented Control of Hénon and Lozi maps",
arXiv:2208.09092 (v1), https://arxiv.org/abs/2208.09092 (DOI: 10.1080/10236198.2022.2088286).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Matrix Spectral Stability and Operator-Norm Bounds for Target-Oriented Control

This module formalizes the finite-dimensional matrix spectral-stability criteria, operator-norm
formulas, and diagonal-matrix norm-equivalence bounds used in Sections 2.2, 2.3, and 3.2 of
Braverman and Rodkina, *On Target-Oriented Control of Hénon and Lozi maps* (`arXiv:2208.09092v1`):

1. **`2 × 2` Schur–Cohn / Elaydi stability and adapted contraction**:
   the trace-determinant unit-disk eigenvalue criterion `abs_eigenvalue_lt_one_iff_trace_det` and
   adapted-norm contraction existence `exists_adapted_contraction_of_trace_det` (together with
   `norm_toEuclideanLin_comp_le_iff_conj` and `exists_adapted_norm_contraction_of_trace_det`).
2. **Operator norms of `ctrlMatrix c₁ c₂ d₁`**:
   exact `ℓ_∞` (`Matrix.Norms.Operator`) norm formula `linfty_opNorm_ctrlMatrix` and vector bound
   `linfty_mulVec_ctrlMatrix_le`, `ℓ_1` (`PiLp 1`) vector bound `l1_mulVec_ctrlMatrix_le`, and
   `ℓ_2` (`Matrix.Norms.L2Operator`, `EuclideanSpace ℝ (Fin 2)`) Gram trace/determinant identities
   (`trace_transpose_mul_ctrlMatrix`, `det_transpose_mul_ctrlMatrix`), spectral-norm criteria
   (`l2_mulVec_ctrlMatrix_le_iff`, `l2_opNorm_ctrlMatrix_le_iff`), and strict `< 1` bounds
   (`exists_l2_opNorm_ctrlMatrix_lt_one`, `exists_l2_opNorm_ctrlMatrix_neg_lt_one`).
3. **Basis-uniform diagonal operator bound on arbitrary finite-dimensional normed spaces**:
   `exists_pos_norm_toLin_diagonal_le`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2208_09092`:
- `abs_eigenvalue_lt_one_iff_trace_det`, `exists_adapted_contraction_of_trace_det`,
  `norm_toEuclideanLin_comp_le_iff_conj`, `exists_adapted_norm_contraction_of_trace_det`.
- `ctrlMatrix`, `ctrlMatrix_def`, `ctrlMatrix_apply`, `ctrlMatrix_00`, `ctrlMatrix_01`,
  `ctrlMatrix_10`, `ctrlMatrix_11`, `ctrlMatrix_trace`, `ctrlMatrix_det`, `ctrlMatrix_mulVec`.
- `linfty_mulVec_ctrlMatrix_le`, `linfty_opNorm_ctrlMatrix`, `l1_mulVec_ctrlMatrix_le`,
  `trace_transpose_mul_ctrlMatrix`, `det_transpose_mul_ctrlMatrix`,
  `l2_mulVec_ctrlMatrix_le_iff`, `l2_opNorm_ctrlMatrix_le_iff`,
  `exists_l2_opNorm_ctrlMatrix_lt_one`, `exists_l2_opNorm_ctrlMatrix_neg_lt_one`.
- `exists_pos_norm_toLin_diagonal_le`.

## Source correspondence

- Section 2.2 (, , lines 450–456):
  `abs_eigenvalue_lt_one_iff_trace_det`, `exists_adapted_contraction_of_trace_det`,
  `exists_adapted_norm_contraction_of_trace_det`.
- Sections 2.3.1–2.3.2 (, ,
  , , lines 589–713) and Section 3.2:
  `ctrlMatrix`, `linfty_mulVec_ctrlMatrix_le`, `linfty_opNorm_ctrlMatrix`,
  `l1_mulVec_ctrlMatrix_le`, `trace_transpose_mul_ctrlMatrix`, `det_transpose_mul_ctrlMatrix`,
  `l2_mulVec_ctrlMatrix_le_iff`, `l2_opNorm_ctrlMatrix_le_iff`,
  `exists_l2_opNorm_ctrlMatrix_lt_one`, `exists_l2_opNorm_ctrlMatrix_neg_lt_one`.
- Sections 2.1 and 2.3.1–2.3.2 (, ,
  , lines 361–375, 653–662): `exists_pos_norm_toLin_diagonal_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09092

open scoped Matrix NNReal

noncomputable section MatrixNorms

/-! ### 1. Planar Schur–Cohn Criterion and Adapted Contraction Norm -/

section PlanarStability

private lemma aeval_charpoly_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    Polynomial.aeval μ (M.map (algebraMap ℝ ℂ)).charpoly =
      μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) := by
  rw [Matrix.charpoly_fin_two]
  have htr : (M.map (algebraMap ℝ ℂ)).trace = (M.trace : ℂ) := by
    simp [Matrix.trace_fin_two]
  have hdet : (M.map (algebraMap ℝ ℂ)).det = (M.det : ℂ) := by
    simp [Matrix.det_fin_two]
  simp only [htr, hdet, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

/-- **2×2 Schur–Cohn / Elaydi stability criterion**: every complex eigenvalue `μ` of a `2 × 2`
real matrix `M` lies strictly inside the open unit disk (`‖μ‖ < 1`) if and only if
`|M.trace| < 1 + M.det` and `1 + M.det < 2`. -/
theorem abs_eigenvalue_lt_one_iff_trace_det (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ μ : ℂ, Polynomial.aeval μ (M.map (algebraMap ℝ ℂ)).charpoly = 0 → ‖μ‖ < 1) ↔
      |M.trace| < 1 + M.det ∧ 1 + M.det < 2 := by
  simp_rw [aeval_charpoly_fin_two_eq]
  set t : ℝ := M.trace
  set d : ℝ := M.det
  rcases lt_or_ge (t ^ 2 - 4 * d) 0 with hΔ | hΔ
  · set ω : ℝ := Real.sqrt (4 * d - t ^ 2) / 2
    have hω_sq : ω ^ 2 = d - t ^ 2 / 4 := by
      dsimp only [ω]
      rw [div_pow, Real.sq_sqrt (by linarith)]
      ring
    set μ₁ : ℂ := ⟨t / 2, ω⟩
    set μ₂ : ℂ := ⟨t / 2, -ω⟩
    have hsum : μ₁ + μ₂ = (t : ℂ) := by
      apply Complex.ext <;> simp [μ₁, μ₂]
    have hprod : μ₁ * μ₂ = (d : ℂ) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, μ₁, μ₂]
        linarith [hω_sq]
      · simp only [Complex.mul_im, Complex.ofReal_im, μ₁, μ₂]
        ring
    have hfac (μ : ℂ) : μ ^ 2 - (t : ℂ) * μ + (d : ℂ) = (μ - μ₁) * (μ - μ₂) := by
      rw [← hsum, ← hprod]
      ring
    have hnorm₁ : ‖μ₁‖ ^ 2 = d := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [μ₁]
      linarith [hω_sq]
    have hnorm₂ : ‖μ₂‖ ^ 2 = d := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [μ₂]
      linarith [hω_sq]
    simp_rw [hfac, mul_eq_zero, sub_eq_zero]
    constructor
    · intro h
      have hμ₁_lt : ‖μ₁‖ < 1 := h μ₁ (Or.inl rfl)
      have hd_lt : d < 1 := by
        rw [← hnorm₁]
        nlinarith [norm_nonneg μ₁]
      have hd_pos : 0 < d := by nlinarith [sq_nonneg t]
      have ht_sq : t ^ 2 < (1 + d) ^ 2 := by nlinarith [sq_nonneg (1 - d)]
      exact ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, by linarith⟩
    · rintro ⟨_, hd⟩ μ (rfl | rfl)
      · have hsq : ‖μ₁‖ ^ 2 < 1 := by rw [hnorm₁]; linarith
        nlinarith [norm_nonneg μ₁]
      · have hsq : ‖μ₂‖ ^ 2 < 1 := by rw [hnorm₂]; linarith
        nlinarith [norm_nonneg μ₂]
  · set s : ℝ := Real.sqrt (t ^ 2 - 4 * d)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt hΔ
    set r₁ : ℝ := (t + s) / 2
    set r₂ : ℝ := (t - s) / 2
    have hfac (μ : ℂ) :
        μ ^ 2 - (t : ℂ) * μ + (d : ℂ) = (μ - (r₁ : ℂ)) * (μ - (r₂ : ℂ)) := by
      have hr_sum : r₁ + r₂ = t := by dsimp only [r₁, r₂]; ring
      have hr_prod : r₁ * r₂ = d := by
        dsimp only [r₁, r₂]
        linear_combination -(1 / 4 : ℝ) * hs_sq
      have hr_sumC : (r₁ : ℂ) + (r₂ : ℂ) = (t : ℂ) := by exact_mod_cast hr_sum
      have hr_prodC : (r₁ : ℂ) * (r₂ : ℂ) = (d : ℂ) := by exact_mod_cast hr_prod
      rw [← hr_sumC, ← hr_prodC]
      ring
    simp_rw [hfac, mul_eq_zero, sub_eq_zero]
    constructor
    · intro h
      have hr₁_lt : |r₁| < 1 := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using h (r₁ : ℂ) (Or.inl rfl)
      have hr₂_lt : |r₂| < 1 := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using h (r₂ : ℂ) (Or.inr rfl)
      have h1u : r₁ < 1 := (abs_lt.mp hr₁_lt).2
      have h2l : -1 < r₂ := (abs_lt.mp hr₂_lt).1
      have hs_lt_pos : s < 2 - t := by dsimp only [r₁] at h1u; linarith
      have hs_lt_neg : s < 2 + t := by dsimp only [r₂] at h2l; linarith
      have ht_lt_2 : |t| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hd_lt_1 : d < 1 := by
        have ht2 : t ^ 2 < 4 := by nlinarith [abs_lt.mp ht_lt_2]
        linarith
      have ht_bd : |t| < 1 + d := by
        rcases le_or_gt 0 t with ht0 | ht0
        · have hsq : s ^ 2 < (2 - t) ^ 2 := by nlinarith
          have hup : t < 1 + d := by linarith
          exact abs_lt.mpr ⟨by linarith, hup⟩
        · have hsq : s ^ 2 < (2 + t) ^ 2 := by nlinarith
          have hlo : -(1 + d) < t := by linarith
          exact abs_lt.mpr ⟨hlo, by linarith⟩
      exact ⟨ht_bd, by linarith⟩
    · rintro ⟨ht_bd, hd_bd⟩ μ hμ
      have ht_abs := abs_lt.mp ht_bd
      have ht_lt_2 : |t| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hs_lt : s < 2 - |t| := by
        rcases le_or_gt 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0]
          have hsq : s ^ 2 < (2 - t) ^ 2 := by linarith
          nlinarith [abs_lt.mp ht_lt_2]
        · rw [abs_of_neg ht0]
          have hsq : s ^ 2 < (2 + t) ^ 2 := by linarith
          nlinarith [abs_lt.mp ht_lt_2]
      have habs_lt (r : ℝ) (hr : r = r₁ ∨ r = r₂) : |r| < 1 := by
        have := abs_lt.mp ht_lt_2
        rw [abs_lt]
        rcases hr with rfl | rfl <;>
          [dsimp only [r₁]; dsimp only [r₂]] <;>
          constructor <;> linarith [abs_nonneg t, le_abs_self t, neg_abs_le t]
      rcases hμ with rfl | rfl
      · simpa only [Complex.norm_real, Real.norm_eq_abs] using habs_lt r₁ (Or.inl rfl)
      · simpa only [Complex.norm_real, Real.norm_eq_abs] using habs_lt r₂ (Or.inr rfl)

private lemma norm_toEuclideanLin_le_of_sq {B : Matrix (Fin 2) (Fin 2) ℝ} {ν : ℝ} (hν : 0 ≤ ν)
    (hsq : ∀ v : EuclideanSpace ℝ (Fin 2),
      (B.toEuclideanLin v 0) ^ 2 + (B.toEuclideanLin v 1) ^ 2 ≤ ν ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖B.toEuclideanLin v‖ ≤ ν * ‖v‖ := by
  have hnorm_sq : ‖B.toEuclideanLin v‖ ^ 2 ≤ (ν * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simpa only [Real.norm_eq_abs, sq_abs, PiLp.toLp_apply] using hsq v
  have hnonneg : 0 ≤ ν * ‖v‖ := mul_nonneg hν (norm_nonneg v)
  nlinarith [norm_nonneg (B.toEuclideanLin v)]

private lemma exists_adapted_contraction_of_mul_eq {M V B : Matrix (Fin 2) (Fin 2) ℝ}
    (hV : IsUnit V.det) (hMV : M * V = V * B) {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (hB : ∀ v : EuclideanSpace ℝ (Fin 2), ‖B.toEuclideanLin v‖ ≤ ν * ‖v‖) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P.det ∧
      ∃ μ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ v : EuclideanSpace ℝ (Fin 2), ‖(P * M * P⁻¹).toEuclideanLin v‖ ≤ μ * ‖v‖ := by
  refine ⟨V⁻¹, ?_, ν, hν, fun v ↦ ?_⟩
  · rw [Matrix.det_nonsing_inv]
    exact hV.ringInverse
  · rw [Matrix.nonsing_inv_nonsing_inv V hV, Matrix.mul_assoc, hMV, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul V hV, Matrix.one_mul]
    exact hB v

private lemma exists_adapted_contraction_complex {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 1 + M.det < 2) (h01 : M 0 1 ≠ 0) (hΔ : M.trace ^ 2 - 4 * M.det < 0) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P.det ∧
      ∃ ν ∈ Set.Ioo (0 : ℝ) 1,
        ∀ v : EuclideanSpace ℝ (Fin 2), ‖(P * M * P⁻¹).toEuclideanLin v‖ ≤ ν * ‖v‖ := by
  set t : ℝ := M.trace
  set d : ℝ := M.det
  have ht_eq : M 0 0 + M 1 1 = t := (Matrix.trace_fin_two M).symm
  have hd_eq : M 0 0 * M 1 1 - M 0 1 * M 1 0 = d := (Matrix.det_fin_two M).symm
  set α : ℝ := t / 2
  set ω : ℝ := Real.sqrt (4 * d - t ^ 2) / 2
  have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr (by linarith)) zero_lt_two
  have hαω_sq : α ^ 2 + ω ^ 2 = d := by
    have hω_sq : ω ^ 2 = (4 * d - t ^ 2) / 4 := by
      dsimp only [ω]
      rw [div_pow, Real.sq_sqrt (by linarith)]
      norm_num
    rw [hω_sq]
    dsimp only [α]
    ring
  have hd_pos : 0 < d := by nlinarith [sq_nonneg α, hω_pos]
  have hd_lt : d < 1 := by linarith
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => M 0 1
    | 0, 1 => 0
    | 1, 0 => α - M 0 0
    | 1, 1 => ω
  have hV_det : V.det = M 0 1 * ω := by simp [V, Matrix.det_fin_two]
  have hV_unit : IsUnit V.det := isUnit_iff_ne_zero.mpr (hV_det ▸ mul_ne_zero h01 hω_pos.ne')
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => α
    | 0, 1 => ω
    | 1, 0 => -ω
    | 1, 1 => α
  have h11 : M 1 1 = 2 * α - M 0 0 := by dsimp only [α]; linarith [ht_eq]
  have h10 : M 1 0 * M 0 1 = M 0 0 * (2 * α - M 0 0) - (α ^ 2 + ω ^ 2) := by
    linear_combination -hd_eq + M 0 0 * h11 + hαω_sq
  have hMV : M * V = V * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, V, B, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one]
    · ring
    · ring
    · rw [h10, h11]; ring
    · rw [h11]; ring
  set ν : ℝ := Real.sqrt d
  have hν_mem : ν ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hd_pos, Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)⟩
  refine exists_adapted_contraction_of_mul_eq hV_unit hMV hν_mem
    (norm_toEuclideanLin_le_of_sq hν_mem.1.le fun w ↦ ?_)
  have hw0 : B.toEuclideanLin w 0 = α * w 0 + ω * w 1 := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, B]
  have hw1 : B.toEuclideanLin w 1 = -ω * w 0 + α * w 1 := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, B]
  have hν_sq : ν ^ 2 = d := Real.sq_sqrt hd_pos.le
  rw [hw0, hw1, hν_sq]
  linear_combination ((w 0) ^ 2 + (w 1) ^ 2) * hαω_sq

private lemma exists_adapted_contraction_repeated {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : |M.trace| < 1 + M.det) (hdet : 1 + M.det < 2) (h01 : M 0 1 ≠ 0)
    (hΔ : M.trace ^ 2 - 4 * M.det = 0) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P.det ∧
      ∃ ν ∈ Set.Ioo (0 : ℝ) 1,
        ∀ v : EuclideanSpace ℝ (Fin 2), ‖(P * M * P⁻¹).toEuclideanLin v‖ ≤ ν * ‖v‖ := by
  have heig := (abs_eigenvalue_lt_one_iff_trace_det M).mpr ⟨htr, hdet⟩
  set t : ℝ := M.trace
  set d : ℝ := M.det
  have ht_eq : M 0 0 + M 1 1 = t := (Matrix.trace_fin_two M).symm
  have hd_eq : M 0 0 * M 1 1 - M 0 1 * M 1 0 = d := (Matrix.det_fin_two M).symm
  set α : ℝ := t / 2
  have hα_sq : α ^ 2 - t * α + d = 0 := by dsimp only [α]; linarith
  have hα_root : Polynomial.aeval (α : ℂ) (M.map (algebraMap ℝ ℂ)).charpoly = 0 := by
    rw [aeval_charpoly_fin_two_eq]
    exact_mod_cast hα_sq
  have hα_abs : |α| < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using heig (α : ℂ) hα_root
  set ε : ℝ := (1 - |α|) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith [hα_abs]
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => ε⁻¹ * M 0 1
    | 0, 1 => 0
    | 1, 0 => ε⁻¹ * (α - M 0 0)
    | 1, 1 => 1
  have hV_det : V.det = ε⁻¹ * M 0 1 := by simp [V, Matrix.det_fin_two]
  have hV_unit : IsUnit V.det :=
    isUnit_iff_ne_zero.mpr (hV_det ▸ mul_ne_zero (inv_ne_zero hε_pos.ne') h01)
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => α
    | 0, 1 => ε
    | 1, 0 => 0
    | 1, 1 => α
  have hd_sq : d = α ^ 2 := by dsimp only [α]; linarith [hΔ]
  have h11 : M 1 1 = 2 * α - M 0 0 := by dsimp only [α]; linarith [ht_eq]
  have h10 : M 1 0 * M 0 1 = M 0 0 * (2 * α - M 0 0) - α ^ 2 := by
    linear_combination -hd_eq + M 0 0 * h11 - hd_sq
  have hMV : M * V = V * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, V, B, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one]
    · ring
    · field_simp [hε_pos.ne']; ring
    · calc M 1 0 * (ε⁻¹ * M 0 1) + M 1 1 * (ε⁻¹ * (α - M 0 0))
          = ε⁻¹ * (M 1 0 * M 0 1) + ε⁻¹ * (M 1 1 * (α - M 0 0)) := by ring
        _ = ε⁻¹ * (M 0 0 * (2 * α - M 0 0) - α ^ 2) +
              ε⁻¹ * ((2 * α - M 0 0) * (α - M 0 0)) := by rw [h10, h11]
        _ = ε⁻¹ * (α - M 0 0) * α + 1 * 0 := by ring
    · rw [h11]; field_simp [hε_pos.ne']; ring
  set ν : ℝ := |α| + ε
  have hν_mem : ν ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [ν, ε]
    exact ⟨by linarith [abs_nonneg α], by linarith [hα_abs]⟩
  refine exists_adapted_contraction_of_mul_eq hV_unit hMV hν_mem
    (norm_toEuclideanLin_le_of_sq hν_mem.1.le fun w ↦ ?_)
  have hw0 : B.toEuclideanLin w 0 = α * w 0 + ε * w 1 := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, B]
  have hw1 : B.toEuclideanLin w 1 = α * w 1 := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, B]
  rw [hw0, hw1]
  have htri : |α * w 0 + ε * w 1| ^ 2 ≤ (|α| * |w 0| + ε * |w 1|) ^ 2 := by
    have h1 : |α * w 0 + ε * w 1| ≤ |α| * |w 0| + ε * |w 1| := by
      calc |α * w 0 + ε * w 1|
          ≤ |α * w 0| + |ε * w 1| := abs_add_le _ _
        _ = |α| * |w 0| + ε * |w 1| := by rw [abs_mul, abs_mul, abs_of_pos hε_pos]
    nlinarith [abs_nonneg (α * w 0 + ε * w 1)]
  have hsq1 : (α * w 0 + ε * w 1) ^ 2 = |α * w 0 + ε * w 1| ^ 2 := (sq_abs _).symm
  have hsq2 : (α * w 1) ^ 2 = (|α| * |w 1|) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
  have hgap :
      (|α| + ε) ^ 2 * ((w 0) ^ 2 + (w 1) ^ 2) -
        ((|α| * |w 0| + ε * |w 1|) ^ 2 + (|α| * |w 1|) ^ 2) =
      |α| * ε * (|w 0| - |w 1|) ^ 2 + |α| * ε * (w 0) ^ 2 + |α| * ε * (w 1) ^ 2 +
        ε ^ 2 * (w 0) ^ 2 := by
    rw [← sq_abs (w 0), ← sq_abs (w 1)]
    ring
  have hpos :
      0 ≤ |α| * ε * (|w 0| - |w 1|) ^ 2 + |α| * ε * (w 0) ^ 2 + |α| * ε * (w 1) ^ 2 +
        ε ^ 2 * (w 0) ^ 2 := by
    positivity
  linarith [hsq1, htri, hsq2, hgap, hpos]

private lemma exists_adapted_contraction_distinct {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : |M.trace| < 1 + M.det) (hdet : 1 + M.det < 2) (h01 : M 0 1 ≠ 0)
    (hΔ : 0 < M.trace ^ 2 - 4 * M.det) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P.det ∧
      ∃ ν ∈ Set.Ioo (0 : ℝ) 1,
        ∀ v : EuclideanSpace ℝ (Fin 2), ‖(P * M * P⁻¹).toEuclideanLin v‖ ≤ ν * ‖v‖ := by
  have heig := (abs_eigenvalue_lt_one_iff_trace_det M).mpr ⟨htr, hdet⟩
  set t : ℝ := M.trace
  set d : ℝ := M.det
  have ht_eq : M 0 0 + M 1 1 = t := (Matrix.trace_fin_two M).symm
  have hd_eq : M 0 0 * M 1 1 - M 0 1 * M 1 0 = d := (Matrix.det_fin_two M).symm
  set s : ℝ := Real.sqrt (t ^ 2 - 4 * d)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
  have hs_sq : s ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt hΔ.le
  set r₁ : ℝ := (t + s) / 2
  set r₂ : ℝ := (t - s) / 2
  have hr₁_sq : r₁ ^ 2 - t * r₁ + d = 0 := by
    dsimp only [r₁]; linear_combination (1 / 4 : ℝ) * hs_sq
  have hr₂_sq : r₂ ^ 2 - t * r₂ + d = 0 := by
    dsimp only [r₂]; linear_combination (1 / 4 : ℝ) * hs_sq
  have hr₁_abs : |r₁| < 1 := by
    have hroot : Polynomial.aeval (r₁ : ℂ) (M.map (algebraMap ℝ ℂ)).charpoly = 0 := by
      rw [aeval_charpoly_fin_two_eq]; exact_mod_cast hr₁_sq
    simpa only [Complex.norm_real, Real.norm_eq_abs] using heig (r₁ : ℂ) hroot
  have hr₂_abs : |r₂| < 1 := by
    have hroot : Polynomial.aeval (r₂ : ℂ) (M.map (algebraMap ℝ ℂ)).charpoly = 0 := by
      rw [aeval_charpoly_fin_two_eq]; exact_mod_cast hr₂_sq
    simpa only [Complex.norm_real, Real.norm_eq_abs] using heig (r₂ : ℂ) hroot
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => M 0 1
    | 0, 1 => M 0 1
    | 1, 0 => r₁ - M 0 0
    | 1, 1 => r₂ - M 0 0
  have hV_det : V.det = -(M 0 1 * s) := by
    simp only [V, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue]
    dsimp only [r₁, r₂]
    ring
  have hV_unit : IsUnit V.det :=
    isUnit_iff_ne_zero.mpr (hV_det ▸ neg_ne_zero.mpr (mul_ne_zero h01 hs_pos.ne'))
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![r₁, r₂]
  have h11 : M 1 1 = t - M 0 0 := by linarith [ht_eq]
  have h10_1 : M 1 0 * M 0 1 = M 0 0 * (t - M 0 0) - (t * r₁ - r₁ ^ 2) := by
    linear_combination -hd_eq + M 0 0 * h11 - hr₁_sq
  have h10_2 : M 1 0 * M 0 1 = M 0 0 * (t - M 0 0) - (t * r₂ - r₂ ^ 2) := by
    linear_combination -hd_eq + M 0 0 * h11 - hr₂_sq
  have hMV : M * V = V * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, V, B, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero]
    · ring
    · ring
    · rw [h10_1, h11]; ring
    · rw [h10_2, h11]; ring
  set ν : ℝ := (1 + max |r₁| |r₂|) / 2
  have hm_nn : 0 ≤ max |r₁| |r₂| := le_max_of_le_left (abs_nonneg r₁)
  have hm_lt : max |r₁| |r₂| < 1 := max_lt hr₁_abs hr₂_abs
  have hν_mem : ν ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp only [ν]; linarith, by dsimp only [ν]; linarith⟩
  refine exists_adapted_contraction_of_mul_eq hV_unit hMV hν_mem
    (norm_toEuclideanLin_le_of_sq hν_mem.1.le fun w ↦ ?_)
  have hw0 : B.toEuclideanLin w 0 = r₁ * w 0 := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, B]
  have hw1 : B.toEuclideanLin w 1 = r₂ * w 1 := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, B]
  rw [hw0, hw1]
  have hr₁_le : r₁ ^ 2 ≤ ν ^ 2 := by
    have h1 : |r₁| ≤ ν := by dsimp only [ν]; linarith [le_max_left |r₁| |r₂|]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg r₁) h1 2
  have hr₂_le : r₂ ^ 2 ≤ ν ^ 2 := by
    have h1 : |r₂| ≤ ν := by dsimp only [ν]; linarith [le_max_right |r₁| |r₂|]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg r₂) h1 2
  calc (r₁ * w 0) ^ 2 + (r₂ * w 1) ^ 2
      = r₁ ^ 2 * (w 0) ^ 2 + r₂ ^ 2 * (w 1) ^ 2 := by ring
    _ ≤ ν ^ 2 * (w 0) ^ 2 + ν ^ 2 * (w 1) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hr₁_le (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hr₂_le (sq_nonneg _))
    _ = ν ^ 2 * ((w 0) ^ 2 + (w 1) ^ 2) := by ring

private lemma exists_adapted_contraction_of_topRight_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : |M.trace| < 1 + M.det) (hdet : 1 + M.det < 2) (h01 : M 0 1 ≠ 0) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P.det ∧
      ∃ ν ∈ Set.Ioo (0 : ℝ) 1,
        ∀ v : EuclideanSpace ℝ (Fin 2), ‖(P * M * P⁻¹).toEuclideanLin v‖ ≤ ν * ‖v‖ := by
  rcases lt_trichotomy (M.trace ^ 2 - 4 * M.det) 0 with hΔ | hΔ | hΔ
  · exact exists_adapted_contraction_complex hdet h01 hΔ
  · exact exists_adapted_contraction_repeated htr hdet h01 hΔ
  · exact exists_adapted_contraction_distinct htr hdet h01 hΔ

private def swapFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma swapFinTwo_mul_self : swapFinTwo * swapFinTwo = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapFinTwo, Matrix.mul_apply, Fin.sum_univ_two]

private lemma swapFinTwo_det : swapFinTwo.det = -1 := by
  simp [swapFinTwo, Matrix.det_fin_two]

/-- **Adapted contraction norm from Schur–Cohn conditions**: if `|M.trace| < 1 + M.det` and
`1 + M.det < 2`, then there exist an invertible real matrix `P` (`IsUnit P.det`) and
`ν ∈ Set.Ioo (0 : ℝ) 1` such that `‖(P * M * P⁻¹).toEuclideanLin v‖ ≤ ν * ‖v‖` for all
`v : EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_adapted_contraction_of_trace_det {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : |M.trace| < 1 + M.det) (hdet : 1 + M.det < 2) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P.det ∧
      ∃ ν ∈ Set.Ioo (0 : ℝ) 1,
        ∀ v : EuclideanSpace ℝ (Fin 2), ‖(P * M * P⁻¹).toEuclideanLin v‖ ≤ ν * ‖v‖ := by
  by_cases h01 : M 0 1 ≠ 0
  · exact exists_adapted_contraction_of_topRight_ne_zero htr hdet h01
  · push Not at h01
    by_cases h10 : M 1 0 ≠ 0
    · let M' : Matrix (Fin 2) (Fin 2) ℝ := swapFinTwo * M * swapFinTwo
      have hJ_unit : IsUnit swapFinTwo.det := by
        rw [swapFinTwo_det]
        exact isUnit_iff_ne_zero.mpr (by norm_num)
      have hJ_inv : swapFinTwo⁻¹ = swapFinTwo :=
        Matrix.inv_eq_right_inv swapFinTwo_mul_self
      have hM'_tr : M'.trace = M.trace := by
        dsimp only [M']
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, swapFinTwo_mul_self, Matrix.one_mul]
      have hM'_det : M'.det = M.det := by
        dsimp only [M']
        rw [Matrix.det_mul, Matrix.det_mul, swapFinTwo_det]
        ring
      have hM'_01 : M' 0 1 ≠ 0 := by
        have hval : M' 0 1 = M 1 0 := by
          simp [M', swapFinTwo, Matrix.mul_apply, Fin.sum_univ_two]
        rwa [hval]
      obtain ⟨P', hP'_unit, ν, hν, hcontr⟩ := exists_adapted_contraction_of_topRight_ne_zero
        (hM'_tr.symm ▸ hM'_det.symm ▸ htr) (hM'_det.symm ▸ hdet) hM'_01
      refine ⟨P' * swapFinTwo, ?_, ν, hν, fun v ↦ ?_⟩
      · rw [Matrix.det_mul]
        exact hP'_unit.mul hJ_unit
      · have hPinv : (P' * swapFinTwo)⁻¹ = swapFinTwo * P'⁻¹ := by
          rw [Matrix.mul_inv_rev, hJ_inv]
        have hconj_eq : (P' * swapFinTwo) * M * (P' * swapFinTwo)⁻¹ = P' * M' * P'⁻¹ := by
          rw [hPinv]
          dsimp only [M']
          simp only [Matrix.mul_assoc]
        rw [hconj_eq]
        exact hcontr v
    · push Not at h10
      have heig := (abs_eigenvalue_lt_one_iff_trace_det M).mpr ⟨htr, hdet⟩
      have hchar_root (i : Fin 2) :
          Polynomial.aeval (M i i : ℂ) (M.map (algebraMap ℝ ℂ)).charpoly = 0 := by
        rw [aeval_charpoly_fin_two_eq]
        push_cast [Matrix.trace_fin_two, Matrix.det_fin_two]
        have hzero : M 0 1 * M 1 0 = 0 := by rw [h01, zero_mul]
        have hsq :
            (M i i) ^ 2 - (M 0 0 + M 1 1) * M i i + (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 := by
          rw [hzero]
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> ring
        exact_mod_cast hsq
      have h00_abs : |M 0 0| < 1 := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using heig (M 0 0 : ℂ) (hchar_root 0)
      have h11_abs : |M 1 1| < 1 := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using heig (M 1 1 : ℂ) (hchar_root 1)
      set ν : ℝ := (1 + max |M 0 0| |M 1 1|) / 2
      have hm_nn : 0 ≤ max |M 0 0| |M 1 1| := le_max_of_le_left (abs_nonneg (M 0 0))
      have hm_lt : max |M 0 0| |M 1 1| < 1 := max_lt h00_abs h11_abs
      have hν_mem : ν ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by dsimp only [ν]; linarith, by dsimp only [ν]; linarith⟩
      refine ⟨1, by simp, ν, hν_mem, fun v ↦ ?_⟩
      rw [Matrix.one_mul, inv_one, Matrix.mul_one]
      refine norm_toEuclideanLin_le_of_sq hν_mem.1.le (fun w ↦ ?_) v
      have hw0 : M.toEuclideanLin w 0 = M 0 0 * w 0 := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]
      have hw1 : M.toEuclideanLin w 1 = M 1 1 * w 1 := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]
      rw [hw0, hw1]
      have h00_le : (M 0 0) ^ 2 ≤ ν ^ 2 := by
        have h1 : |M 0 0| ≤ ν := by dsimp only [ν]; linarith [le_max_left |M 0 0| |M 1 1|]
        have h2 : |M 0 0| ^ 2 ≤ ν ^ 2 := pow_le_pow_left₀ (abs_nonneg (M 0 0)) h1 2
        simpa only [sq_abs] using h2
      have h11_le : (M 1 1) ^ 2 ≤ ν ^ 2 := by
        have h1 : |M 1 1| ≤ ν := by dsimp only [ν]; linarith [le_max_right |M 0 0| |M 1 1|]
        have h2 : |M 1 1| ^ 2 ≤ ν ^ 2 := pow_le_pow_left₀ (abs_nonneg (M 1 1)) h1 2
        simpa only [sq_abs] using h2
      calc (M 0 0 * w 0) ^ 2 + (M 1 1 * w 1) ^ 2
          = (M 0 0) ^ 2 * (w 0) ^ 2 + (M 1 1) ^ 2 * (w 1) ^ 2 := by ring
        _ ≤ ν ^ 2 * (w 0) ^ 2 + ν ^ 2 * (w 1) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right h00_le (sq_nonneg _))
              (mul_le_mul_of_nonneg_right h11_le (sq_nonneg _))
        _ = ν ^ 2 * ((w 0) ^ 2 + (w 1) ^ 2) := by ring

/-- Conjugation equivalence for adapted Euclidean contractions: when `IsUnit P.det`,
`‖P.toEuclideanLin (M.toEuclideanLin v)‖ ≤ ν * ‖P.toEuclideanLin v‖` for all `v` if and only if
`‖(P * M * P⁻¹).toEuclideanLin v‖ ≤ ν * ‖v‖` for all `v`. -/
theorem norm_toEuclideanLin_comp_le_iff_conj {P M : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsUnit P.det) {ν : ℝ} :
    (∀ v : EuclideanSpace ℝ (Fin 2),
      ‖P.toEuclideanLin (M.toEuclideanLin v)‖ ≤ ν * ‖P.toEuclideanLin v‖) ↔
    (∀ v : EuclideanSpace ℝ (Fin 2), ‖(P * M * P⁻¹).toEuclideanLin v‖ ≤ ν * ‖v‖) := by
  have hmul (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
      (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  constructor
  · intro h v
    have hv := h (P⁻¹.toEuclideanLin v)
    have hPPinv : P.toEuclideanLin (P⁻¹.toEuclideanLin v) = v := by
      rw [← hmul, Matrix.mul_nonsing_inv P hP, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply]
    have hPMP : (P * M * P⁻¹).toEuclideanLin v =
        P.toEuclideanLin (M.toEuclideanLin (P⁻¹.toEuclideanLin v)) := by
      rw [hmul, hmul]
    rwa [hPPinv, ← hPMP] at hv
  · intro h v
    have hv := h (P.toEuclideanLin v)
    have hPMP : (P * M * P⁻¹).toEuclideanLin (P.toEuclideanLin v) =
        P.toEuclideanLin (M.toEuclideanLin v) := by
      rw [← hmul, Matrix.mul_assoc (P * M) P⁻¹ P, Matrix.nonsing_inv_mul P hP,
        Matrix.mul_one, hmul]
    rwa [hPMP] at hv

/-- Adapted-norm contraction in direct `‖P (M v)‖ ≤ ν * ‖P v‖` form under `|M.trace| < 1 + M.det`
and `1 + M.det < 2`. -/
theorem exists_adapted_norm_contraction_of_trace_det {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : |M.trace| < 1 + M.det) (hdet : 1 + M.det < 2) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P.det ∧
      ∃ ν ∈ Set.Ioo (0 : ℝ) 1,
        ∀ v : EuclideanSpace ℝ (Fin 2),
          ‖P.toEuclideanLin (M.toEuclideanLin v)‖ ≤ ν * ‖P.toEuclideanLin v‖ := by
  obtain ⟨P, hP, ν, hν, hcontr⟩ := exists_adapted_contraction_of_trace_det htr hdet
  exact ⟨P, hP, ν, hν, (norm_toEuclideanLin_comp_le_iff_conj hP).mpr hcontr⟩

end PlanarStability

/-! ### 2. The Controlled `2 × 2` Matrix `ctrlMatrix` and Operator-Norm Bounds -/

section CtrlMatrix

/-- The `2 × 2` controlled linearization matrix
`[[c₁, c₂], [d₁, 0]]` arising in target-oriented control of the Hénon and Lozi maps. -/
def ctrlMatrix (c₁ c₂ d₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => c₁
    | 0, 1 => c₂
    | 1, 0 => d₁
    | 1, 1 => 0

/-- Definitional expansion of `ctrlMatrix`. -/
theorem ctrlMatrix_def (c₁ c₂ d₁ : ℝ) :
    ctrlMatrix c₁ c₂ d₁ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => c₁
        | 0, 1 => c₂
        | 1, 0 => d₁
        | 1, 1 => 0 := rfl

/-- Entrywise evaluation of `ctrlMatrix`. -/
theorem ctrlMatrix_apply (c₁ c₂ d₁ : ℝ) (i j : Fin 2) :
    ctrlMatrix c₁ c₂ d₁ i j =
      match i, j with
      | 0, 0 => c₁
      | 0, 1 => c₂
      | 1, 0 => d₁
      | 1, 1 => 0 := rfl

@[simp] theorem ctrlMatrix_00 (c₁ c₂ d₁ : ℝ) : ctrlMatrix c₁ c₂ d₁ 0 0 = c₁ := rfl
@[simp] theorem ctrlMatrix_01 (c₁ c₂ d₁ : ℝ) : ctrlMatrix c₁ c₂ d₁ 0 1 = c₂ := rfl
@[simp] theorem ctrlMatrix_10 (c₁ c₂ d₁ : ℝ) : ctrlMatrix c₁ c₂ d₁ 1 0 = d₁ := rfl
@[simp] theorem ctrlMatrix_11 (c₁ c₂ d₁ : ℝ) : ctrlMatrix c₁ c₂ d₁ 1 1 = 0 := rfl

@[simp]
theorem ctrlMatrix_trace (c₁ c₂ d₁ : ℝ) : (ctrlMatrix c₁ c₂ d₁).trace = c₁ := by
  rw [Matrix.trace_fin_two, ctrlMatrix_00, ctrlMatrix_11, add_zero]

@[simp]
theorem ctrlMatrix_det (c₁ c₂ d₁ : ℝ) : (ctrlMatrix c₁ c₂ d₁).det = -(c₂ * d₁) := by
  rw [Matrix.det_fin_two, ctrlMatrix_00, ctrlMatrix_11, ctrlMatrix_01, ctrlMatrix_10]
  ring

@[simp]
theorem ctrlMatrix_mulVec (c₁ c₂ d₁ : ℝ) (v : Fin 2 → ℝ) :
    ctrlMatrix c₁ c₂ d₁ *ᵥ v = ![c₁ * v 0 + c₂ * v 1, d₁ * v 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Vector `ℓ_∞` contraction bound for `ctrlMatrix c₁ c₂ d₁` on `Fin 2 → ℝ`. -/
theorem linfty_mulVec_ctrlMatrix_le (c₁ c₂ d₁ : ℝ) (v : Fin 2 → ℝ) :
    ‖ctrlMatrix c₁ c₂ d₁ *ᵥ v‖ ≤ max (|c₁| + |c₂|) |d₁| * ‖v‖ := by
  have hmax : 0 ≤ max (|c₁| + |c₂|) |d₁| := le_max_of_le_right (abs_nonneg d₁)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hmax (norm_nonneg v))]
  intro i
  have hv0 : |v 0| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v 0
  have hv1 : |v 1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v 1
  fin_cases i
  · simp only [ctrlMatrix_mulVec, Real.norm_eq_abs]
    calc |c₁ * v 0 + c₂ * v 1|
        ≤ |c₁ * v 0| + |c₂ * v 1| := abs_add_le _ _
      _ = |c₁| * |v 0| + |c₂| * |v 1| := by rw [abs_mul, abs_mul]
      _ ≤ |c₁| * ‖v‖ + |c₂| * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hv0 (abs_nonneg c₁))
            (mul_le_mul_of_nonneg_left hv1 (abs_nonneg c₂))
      _ = (|c₁| + |c₂|) * ‖v‖ := by ring
      _ ≤ max (|c₁| + |c₂|) |d₁| * ‖v‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)
  · simp only [ctrlMatrix_mulVec, Real.norm_eq_abs]
    calc |d₁ * v 0|
        = |d₁| * |v 0| := abs_mul _ _
      _ ≤ |d₁| * ‖v‖ := mul_le_mul_of_nonneg_left hv0 (abs_nonneg d₁)
      _ ≤ max (|c₁| + |c₂|) |d₁| * ‖v‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)

open scoped Matrix.Norms.Operator in
/-- Exact `ℓ_∞` matrix operator norm (`Matrix.Norms.Operator`) of `ctrlMatrix c₁ c₂ d₁`:
`‖ctrlMatrix c₁ c₂ d₁‖ = max (|c₁| + |c₂|) |d₁|`. -/
theorem linfty_opNorm_ctrlMatrix (c₁ c₂ d₁ : ℝ) :
    ‖ctrlMatrix c₁ c₂ d₁‖ = max (|c₁| + |c₂|) |d₁| := by
  rw [Matrix.linfty_opNorm_def]
  let rowSum : Fin 2 → ℝ≥0 := fun i ↦ ∑ j : Fin 2, ‖ctrlMatrix c₁ c₂ d₁ i j‖₊
  have h0 : (rowSum 0 : ℝ) = |c₁| + |c₂| := by simp [rowSum, Fin.sum_univ_two]
  have h1 : (rowSum 1 : ℝ) = |d₁| := by simp [rowSum, Fin.sum_univ_two]
  refine le_antisymm ?_ ?_
  · have hsup : Finset.univ.sup rowSum ≤
        ⟨max (|c₁| + |c₂|) |d₁|, le_max_of_le_right (abs_nonneg d₁)⟩ := by
      refine Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp ?_
      fin_cases i
      · change (rowSum 0 : ℝ) ≤ max (|c₁| + |c₂|) |d₁|; rw [h0]; exact le_max_left _ _
      · change (rowSum 1 : ℝ) ≤ max (|c₁| + |c₂|) |d₁|; rw [h1]; exact le_max_right _ _
    exact NNReal.coe_le_coe.mpr hsup
  · refine max_le ?_ ?_
    · rw [← h0]
      exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := rowSum) (Finset.mem_univ (0 : Fin 2)))
    · rw [← h1]
      exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := rowSum) (Finset.mem_univ (1 : Fin 2)))

/-- Vector `ℓ_1` contraction bound for `ctrlMatrix c₁ c₂ d₁` on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`. -/
theorem l1_mulVec_ctrlMatrix_le (c₁ c₂ d₁ : ℝ) (v : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    ‖WithLp.toLp 1 (ctrlMatrix c₁ c₂ d₁ *ᵥ v.ofLp)‖ ≤ max (|c₁| + |d₁|) |c₂| * ‖v‖ := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [ctrlMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs]
  calc |c₁ * v.ofLp 0 + c₂ * v.ofLp 1| + |d₁ * v.ofLp 0|
      ≤ (|c₁ * v.ofLp 0| + |c₂ * v.ofLp 1|) + |d₁ * v.ofLp 0| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ = (|c₁| + |d₁|) * |v.ofLp 0| + |c₂| * |v.ofLp 1| := by
        rw [abs_mul, abs_mul, abs_mul]; ring
    _ ≤ max (|c₁| + |d₁|) |c₂| * |v.ofLp 0| + max (|c₁| + |d₁|) |c₂| * |v.ofLp 1| :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    _ = max (|c₁| + |d₁|) |c₂| * (|v.ofLp 0| + |v.ofLp 1|) := by ring

/-- Trace of the Gram matrix `(ctrlMatrix c₁ c₂ d₁)ᵀ * ctrlMatrix c₁ c₂ d₁`. -/
theorem trace_transpose_mul_ctrlMatrix (c₁ c₂ d₁ : ℝ) :
    ((ctrlMatrix c₁ c₂ d₁)ᵀ * ctrlMatrix c₁ c₂ d₁).trace = c₁ ^ 2 + d₁ ^ 2 + c₂ ^ 2 := by
  rw [Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Determinant of the Gram matrix `(ctrlMatrix c₁ c₂ d₁)ᵀ * ctrlMatrix c₁ c₂ d₁`. -/
theorem det_transpose_mul_ctrlMatrix (c₁ c₂ d₁ : ℝ) :
    ((ctrlMatrix c₁ c₂ d₁)ᵀ * ctrlMatrix c₁ c₂ d₁).det = d₁ ^ 2 * c₂ ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_transpose, ctrlMatrix_det]
  ring

private lemma quad_form_nonneg_iff (A K C : ℝ) :
    (∀ x y : ℝ, 0 ≤ A * x ^ 2 - 2 * K * x * y + C * y ^ 2) ↔
      0 ≤ A + C ∧ 0 ≤ A * C - K ^ 2 := by
  constructor
  · intro h
    have hA : 0 ≤ A := by simpa using h 1 0
    have hC : 0 ≤ C := by simpa using h 0 1
    refine ⟨add_nonneg hA hC, ?_⟩
    rcases eq_or_lt_of_le hA with rfl | hA_pos
    · have hK0 : K = 0 := by
        by_contra hK
        have hbad := h ((C + 1) / (2 * K)) 1
        have hcancel : 2 * K * ((C + 1) / (2 * K)) * 1 = C + 1 := by
          field_simp [hK]
        linarith
      simp [hK0]
    · have hpt := h K A
      have heq : A * K ^ 2 - 2 * K * K * A + C * A ^ 2 = A * (A * C - K ^ 2) := by ring
      rw [heq] at hpt
      exact nonneg_of_mul_nonneg_right hpt hA_pos
  · rintro ⟨hsum, hdet⟩ x y
    have hprod : 0 ≤ A * C := by linarith [sq_nonneg K]
    have hA : 0 ≤ A := by
      by_contra hA_neg
      push Not at hA_neg
      have hC_pos : 0 < C := by linarith
      nlinarith
    rcases eq_or_lt_of_le hA with rfl | hA_pos
    · have hK0 : K = 0 := by nlinarith [sq_nonneg K]
      have hC : 0 ≤ C := by linarith
      simp only [zero_mul, hK0, mul_zero, sub_zero, zero_add]
      exact mul_nonneg hC (sq_nonneg y)
    · have hid :
          A * (A * x ^ 2 - 2 * K * x * y + C * y ^ 2) =
            (A * x - K * y) ^ 2 + (A * C - K ^ 2) * y ^ 2 := by ring
      have hrhs : 0 ≤ (A * x - K * y) ^ 2 + (A * C - K ^ 2) * y ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg y))
      rw [← hid] at hrhs
      exact nonneg_of_mul_nonneg_right hrhs hA_pos

/-- Direct Euclidean `mulVec` characterization of `‖ctrlMatrix c₁ c₂ d₁‖ ≤ ν` (for `ν > 0`) in
terms of the trace and determinant of `Bᵀ * B`. -/
theorem l2_mulVec_ctrlMatrix_le_iff (c₁ c₂ d₁ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    (∀ v : EuclideanSpace ℝ (Fin 2),
      ‖(ctrlMatrix c₁ c₂ d₁).toEuclideanLin v‖ ≤ ν * ‖v‖) ↔
      ((ctrlMatrix c₁ c₂ d₁)ᵀ * ctrlMatrix c₁ c₂ d₁).trace ≤ 2 * ν ^ 2 ∧
        ((ctrlMatrix c₁ c₂ d₁)ᵀ * ctrlMatrix c₁ c₂ d₁).trace ≤
          ν ^ 2 + ((ctrlMatrix c₁ c₂ d₁)ᵀ * ctrlMatrix c₁ c₂ d₁).det / ν ^ 2 := by
  rw [trace_transpose_mul_ctrlMatrix, det_transpose_mul_ctrlMatrix]
  set A : ℝ := ν ^ 2 - c₁ ^ 2 - d₁ ^ 2
  set K : ℝ := c₁ * c₂
  set C : ℝ := ν ^ 2 - c₂ ^ 2
  have hvec :
      (∀ v : EuclideanSpace ℝ (Fin 2), ‖(ctrlMatrix c₁ c₂ d₁).toEuclideanLin v‖ ≤ ν * ‖v‖) ↔
        ∀ x y : ℝ, 0 ≤ A * x ^ 2 - 2 * K * x * y + C * y ^ 2 := by
    constructor
    · intro h x y
      let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
      have hv := h v
      have hsq : ‖(ctrlMatrix c₁ c₂ d₁).toEuclideanLin v‖ ^ 2 ≤ (ν * ‖v‖) ^ 2 := by
        nlinarith [norm_nonneg ((ctrlMatrix c₁ c₂ d₁).toEuclideanLin v), norm_nonneg v]
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two] at hsq
      have hv0 : (ctrlMatrix c₁ c₂ d₁).toEuclideanLin v 0 = c₁ * x + c₂ * y := by
        simp [v, Matrix.toLpLin_apply]
      have hv1 : (ctrlMatrix c₁ c₂ d₁).toEuclideanLin v 1 = d₁ * x := by
        simp [v, Matrix.toLpLin_apply]
      have hx0 : v.ofLp 0 = x := rfl
      have hy1 : v.ofLp 1 = y := rfl
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      rw [hv0, hv1, hx0, hy1] at hsq
      dsimp only [A, K, C]
      linarith
    · intro h v
      refine norm_toEuclideanLin_le_of_sq hν.le (fun w ↦ ?_) v
      have hxy := h (w 0) (w 1)
      have hw0 : (ctrlMatrix c₁ c₂ d₁).toEuclideanLin w 0 = c₁ * w 0 + c₂ * w 1 := by
        simp [Matrix.toLpLin_apply]
      have hw1 : (ctrlMatrix c₁ c₂ d₁).toEuclideanLin w 1 = d₁ * w 0 := by
        simp [Matrix.toLpLin_apply]
      rw [hw0, hw1]
      dsimp only [A, K, C] at hxy
      linarith
  rw [hvec, quad_form_nonneg_iff A K C]
  have hsum_iff : 0 ≤ A + C ↔ c₁ ^ 2 + d₁ ^ 2 + c₂ ^ 2 ≤ 2 * ν ^ 2 := by
    dsimp only [A, C]
    constructor <;> intro h <;> linarith
  have hν_sq : 0 < ν ^ 2 := sq_pos_of_pos hν
  have hdet_id :
      A * C - K ^ 2 = ν ^ 2 * (ν ^ 2 + (d₁ ^ 2 * c₂ ^ 2) / ν ^ 2 - (c₁ ^ 2 + d₁ ^ 2 + c₂ ^ 2)) := by
    dsimp only [A, K, C]
    field_simp [hν_sq.ne']
    ring
  have hdet_iff : 0 ≤ A * C - K ^ 2 ↔
      c₁ ^ 2 + d₁ ^ 2 + c₂ ^ 2 ≤ ν ^ 2 + d₁ ^ 2 * c₂ ^ 2 / ν ^ 2 := by
    rw [hdet_id]
    constructor
    · intro h
      have h0 := nonneg_of_mul_nonneg_right h hν_sq
      linarith
    · intro h
      exact mul_nonneg hν_sq.le (by linarith)
  rw [hsum_iff, hdet_iff]

open scoped Matrix.Norms.L2Operator in
/-- **Spectral-norm criterion**: for `ν > 0`, the `ℓ_2` operator norm of `B = ctrlMatrix c₁ c₂ d₁`
satisfies `‖B‖ ≤ ν` if and only if `(Bᵀ * B).trace ≤ 2 * ν ^ 2` and
`(Bᵀ * B).trace ≤ ν ^ 2 + (Bᵀ * B).det / ν ^ 2`. -/
theorem l2_opNorm_ctrlMatrix_le_iff (c₁ c₂ d₁ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ‖ctrlMatrix c₁ c₂ d₁‖ ≤ ν ↔
      ((ctrlMatrix c₁ c₂ d₁)ᵀ * ctrlMatrix c₁ c₂ d₁).trace ≤ 2 * ν ^ 2 ∧
        ((ctrlMatrix c₁ c₂ d₁)ᵀ * ctrlMatrix c₁ c₂ d₁).trace ≤
          ν ^ 2 + ((ctrlMatrix c₁ c₂ d₁)ᵀ * ctrlMatrix c₁ c₂ d₁).det / ν ^ 2 := by
  rw [← l2_mulVec_ctrlMatrix_le_iff c₁ c₂ d₁ hν]
  constructor
  · intro h v
    exact (Matrix.l2_opNorm_mulVec _ v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  · intro h
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ hν.le h

open scoped Matrix.Norms.L2Operator in
/-- **Strict `< 1` spectral contraction criterion**: if `((1 - β) * b) ^ 2 < 1` and
`(1 - α) ^ 2 * (c ^ 2 + 1 - ((1 - β) * b) ^ 2) < 1 - ((1 - β) * b) ^ 2`, then there exists
`ν ∈ Set.Ioo (0 : ℝ) 1` with `‖ctrlMatrix (c * (1 - α)) (1 - α) ((1 - β) * b)‖ ≤ ν`. -/
theorem exists_l2_opNorm_ctrlMatrix_lt_one {c α β b : ℝ}
    (hb : ((1 - β) * b) ^ 2 < 1)
    (hα : (1 - α) ^ 2 * (c ^ 2 + 1 - ((1 - β) * b) ^ 2) < 1 - ((1 - β) * b) ^ 2) :
    ∃ ν ∈ Set.Ioo (0 : ℝ) 1,
      ‖ctrlMatrix (c * (1 - α)) (1 - α) ((1 - β) * b)‖ ≤ ν := by
  set p : ℝ := 1 - α
  set q : ℝ := (1 - β) * b
  set B : Matrix (Fin 2) (Fin 2) ℝ := ctrlMatrix (c * p) p q
  have hq_nn : 0 ≤ q ^ 2 := sq_nonneg q
  have h1mq : 0 < 1 - q ^ 2 := sub_pos.mpr hb
  have hp_sq_lt : p ^ 2 < 1 := by
    have hcoeff : 1 - q ^ 2 ≤ c ^ 2 + 1 - q ^ 2 := by linarith [sq_nonneg c]
    have hprod : p ^ 2 * (1 - q ^ 2) < 1 - q ^ 2 := by
      nlinarith [sq_nonneg p]
    nlinarith
  have htr_eq : (Bᵀ * B).trace = (c * p) ^ 2 + q ^ 2 + p ^ 2 :=
    trace_transpose_mul_ctrlMatrix (c * p) p q
  have hdet_eq : (Bᵀ * B).det = q ^ 2 * p ^ 2 :=
    det_transpose_mul_ctrlMatrix (c * p) p q
  have hgap1 : 0 < 1 + (Bᵀ * B).det - (Bᵀ * B).trace := by
    rw [htr_eq, hdet_eq]
    have hexp :
        1 + q ^ 2 * p ^ 2 - ((c * p) ^ 2 + q ^ 2 + p ^ 2) =
          (1 - q ^ 2) - p ^ 2 * (c ^ 2 + 1 - q ^ 2) := by ring
    linarith
  have hgap2 : 0 < 2 - (Bᵀ * B).trace := by
    have hpq : q ^ 2 * p ^ 2 < 1 := by nlinarith [sq_nonneg p, sq_nonneg q]
    linarith
  set g : ℝ := min (2 - (Bᵀ * B).trace) (1 + (Bᵀ * B).det - (Bᵀ * B).trace)
  have hg_pos : 0 < g := lt_min hgap2 hgap1
  set ε : ℝ := min (1 / 2) (g / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_g4 : ε ≤ g / 4 := min_le_right _ _
  set s : ℝ := 1 - ε
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_lt : s < 1 := by dsimp only [s]; linarith
  have htr_nn : 0 ≤ (Bᵀ * B).trace := by
    rw [htr_eq]
    positivity
  have h2s : (Bᵀ * B).trace ≤ 2 * s := by
    have hg_le : g ≤ 2 - (Bᵀ * B).trace := min_le_left _ _
    dsimp only [s]
    linarith
  have hs_quad : (Bᵀ * B).trace ≤ s + (Bᵀ * B).det / s := by
    have hg_le1 : g ≤ 1 + (Bᵀ * B).det - (Bᵀ * B).trace := min_le_right _ _
    have hg_le2 : g ≤ 2 - (Bᵀ * B).trace := min_le_left _ _
    have h2mtr : 2 - (Bᵀ * B).trace ≤ 2 := by linarith
    have hmul_ε : ε * (2 - (Bᵀ * B).trace) ≤ 2 * ε := by
      nlinarith
    have hquad_pos : 0 ≤ s ^ 2 - (Bᵀ * B).trace * s + (Bᵀ * B).det := by
      have hid :
          s ^ 2 - (Bᵀ * B).trace * s + (Bᵀ * B).det =
            (1 + (Bᵀ * B).det - (Bᵀ * B).trace) - ε * (2 - (Bᵀ * B).trace) + ε ^ 2 := by
        dsimp only [s]
        ring
      rw [hid]
      nlinarith [sq_nonneg ε]
    have hdiv : 0 ≤ s + (Bᵀ * B).det / s - (Bᵀ * B).trace := by
      have hid :
          s + (Bᵀ * B).det / s - (Bᵀ * B).trace =
            (s ^ 2 - (Bᵀ * B).trace * s + (Bᵀ * B).det) / s := by
        field_simp [hs_pos.ne']
        ring
      rw [hid]
      exact div_nonneg hquad_pos hs_pos.le
    linarith
  set ν : ℝ := Real.sqrt s
  have hν_pos : 0 < ν := Real.sqrt_pos.mpr hs_pos
  have hν_lt : ν < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hs_lt])
  have hν_sq : ν ^ 2 = s := Real.sq_sqrt hs_pos.le
  refine ⟨ν, ⟨hν_pos, hν_lt⟩, ?_⟩
  rw [l2_opNorm_ctrlMatrix_le_iff (c * p) p q hν_pos, hν_sq]
  exact ⟨h2s, hs_quad⟩

open scoped Matrix.Norms.L2Operator in
/-- Negated first-parameter variant of `exists_l2_opNorm_ctrlMatrix_lt_one` for
`ctrlMatrix (-c * (1 - α)) (1 - α) ((1 - β) * b)`. -/
theorem exists_l2_opNorm_ctrlMatrix_neg_lt_one {c α β b : ℝ}
    (hb : ((1 - β) * b) ^ 2 < 1)
    (hα : (1 - α) ^ 2 * (c ^ 2 + 1 - ((1 - β) * b) ^ 2) < 1 - ((1 - β) * b) ^ 2) :
    ∃ ν ∈ Set.Ioo (0 : ℝ) 1,
      ‖ctrlMatrix (-c * (1 - α)) (1 - α) ((1 - β) * b)‖ ≤ ν := by
  simpa only [neg_sq] using exists_l2_opNorm_ctrlMatrix_lt_one (c := -c) hb (by simpa using hα)

end CtrlMatrix

/-! ### 3. Basis-Uniform Diagonal Matrix Norm Equivalence Bound -/

section DiagonalNormBound

/-- **Basis-uniform norm bound for diagonal matrices**: on any real normed space `E` equipped with
a finite basis `b : Module.Basis (Fin m) ℝ E`, there exists `C > 0` depending only on `b` and
the norm of `E` such that every diagonal matrix `Matrix.diagonal d` with `∀ i, |d i| ≤ M` (`0 ≤ M`)
satisfies `‖Matrix.toLin b b (Matrix.diagonal d) x‖ ≤ C * M * ‖x‖` for all `x : E`. -/
theorem exists_pos_norm_toLin_diagonal_le {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : Module.Basis (Fin m) ℝ E) :
    ∃ C > 0, ∀ (d : Fin m → ℝ) (M : ℝ), 0 ≤ M → (∀ i, |d i| ≤ M) →
      ∀ x : E, ‖Matrix.toLin b b (Matrix.diagonal d) x‖ ≤ C * M * ‖x‖ := by
  obtain ⟨C₀, hC₀, hle⟩ := b.exists_opNorm_le (F := E)
  let B : ℝ := ∑ i : Fin m, ‖b i‖ + 1
  have hB_pos : 0 < B := by
    have hsum : 0 ≤ ∑ i : Fin m, ‖b i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (b i)
    dsimp only [B]
    linarith
  refine ⟨C₀ * B, mul_pos hC₀ hB_pos, fun d M hM hd x ↦ ?_⟩
  have hfin : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let u : E →L[ℝ] E := (Matrix.toLin b b (Matrix.diagonal d)).toContinuousLinearMap
  have hu_basis : ∀ i : Fin m, ‖u (b i)‖ ≤ M * B := fun i ↦ by
    have hact : u (b i) = d i • b i := by
      simp [u, Matrix.toLin_self, Matrix.diagonal_apply]
    have hbi_le : ‖b i‖ ≤ B := by
      have hsum : ‖b i‖ ≤ ∑ j : Fin m, ‖b j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j)) (Finset.mem_univ i)
      linarith
    rw [hact, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hd i) hbi_le (norm_nonneg _) hM
  have hu_op : ‖u‖ ≤ C₀ * (M * B) := hle (mul_nonneg hM hB_pos.le) hu_basis
  calc ‖Matrix.toLin b b (Matrix.diagonal d) x‖
      = ‖u x‖ := rfl
    _ ≤ ‖u‖ * ‖x‖ := u.le_opNorm x
    _ ≤ (C₀ * (M * B)) * ‖x‖ := mul_le_mul_of_nonneg_right hu_op (norm_nonneg x)
    _ = C₀ * B * M * ‖x‖ := by ring

end DiagonalNormBound

end MatrixNorms

end Papers.arxiv_2208_09092
