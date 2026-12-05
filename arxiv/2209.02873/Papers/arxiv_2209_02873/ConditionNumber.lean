module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Goswami, Kuldip Singh Patel,
   Pradeep Kumar Sahu, "A novel difference equation approach for the stability and robustness of
   compact schemes for variable coefficient PDEs", arXiv:2209.02873 (v1),
   https://arxiv.org/abs/2209.02873. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2209_02873.Defs
public import Papers.arxiv_2209_02873.SpecialPDEs
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Probability.SpikedSampleCovariance.OperatorNormBounds
import Papers.arxiv_2209_02873.ConstantCoeffSpectrum
import Papers.arxiv_2209_02873.ConstantCoeffStability
import Papers.arxiv_2209_02873.SchemeMatrixEquiv
import Papers.arxiv_2209_02873.StepNormBounds
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Condition Number Bounds for `I + W` and Congruence Repair

Formalization of Theorem 14 and Remark 15 (Section 4,
lines 974–984) of `arXiv:2209.02873v1`:

1. **Symmetric-part congruence repair**: `W + Wᵀ = X⁻¹ * (Y * Xᵀ + X * Yᵀ) * (X⁻¹)ᵀ`. Whenever
   `IsUnit X` and `(Y * Xᵀ + X * Yᵀ).PosDef`, every complex eigenvalue `μ` of `W = X⁻¹ * Y` has
   positive real part, `1 + W` is invertible with `‖(1 + W)⁻¹‖ < 1`, and
   `(1 + W).l2CondNumber ≤ 1 + ‖W‖` (`l2CondNumber_one_add_le_of_posDef_symmPart`), yielding
   the `O(dv / dz²)` bound `exists_stepBound_l2CondNumber_one_add_le` for sufficiently small `dz`.
2. **Non-normal counterexamples**: compiling counterexamples for
   both variable coefficients (`dz = 1`, `|dz * γᵢ| ≤ 1`) and constant coefficients (`dz = 28`,
   `N = 3`, `dv = 1 / 1000`) in which every eigenvalue of `W` has strictly positive real part yet
   `1 < ‖(1 + W)⁻¹‖` (and `1 + ‖W‖ < (1 + W).l2CondNumber`).

## Main declarations (in `Papers.arxiv_2209_02873`)

* `symmPart_compactMatW_eq_congruence`, `posDef_add_transpose_of_posDef_symmPart`,
  `re_pos_of_mem_spectrum_of_posDef_add_transpose`,
  `isUnit_one_add_and_l2_opNorm_inv_lt_one_of_posDef_add_transpose`,
  `l2CondNumber_one_add_le_of_posDef_symmPart`,
  `l2CondNumber_one_add_compactMatWTilde_le_of_posDef_symmPart`,
  `exists_stepBound_l2CondNumber_one_add_le`.
* `theo_condition_num_variable_counterexample`,
  `theo_condition_num_constCoeff_counterexample`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v1`), Section 4:
  - Theorem 14 -> `l2CondNumber_one_add_le_of_posDef_symmPart`,
    `exists_stepBound_l2CondNumber_one_add_le`,
    `theo_condition_num_variable_counterexample`, `theo_condition_num_constCoeff_counterexample`
  - Remark 15 (line 981) -> `l2CondNumber_one_add_compactMatWTilde_le_of_posDef_symmPart`

## Formalization Notes

* Line 975 (Theorem 14) claims positive eigenvalue real parts of `W`
  imply `‖(I + W)⁻¹‖ < 1` and `κ(I + W) ≤ 1 + ‖W‖`, which fails for non-normal `W`
  (`theo_condition_num_variable_counterexample`, `theo_condition_num_constCoeff_counterexample`);
  the symmetric-part coercivity hypothesis `(Y * Xᵀ + X * Yᵀ).PosDef` repairs both bounds.
-/

public section

namespace Papers.arxiv_2209_02873

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### 4. Condition Number of `I + W` and Congruence Repair -/

section SymmPartConditioning

/-- Congruence identity: when `IsUnit X` and `W = X⁻¹ * Y`,
`W + Wᵀ = X⁻¹ * (Y * Xᵀ + X * Yᵀ) * (X⁻¹)ᵀ`. -/
theorem symmPart_compactMatW_eq_congruence {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ)
    (hX : IsUnit X) :
    let W := X⁻¹ * Y
    W + Wᵀ = X⁻¹ * (Y * Xᵀ + X * Yᵀ) * (X⁻¹)ᵀ := by
  intro W
  have hdetX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det _).mp hX
  have hdetXt : IsUnit (Xᵀ).det := by rwa [Matrix.det_transpose]
  calc
    W + Wᵀ
        = W * 1 + 1 * Wᵀ := by rw [Matrix.mul_one, Matrix.one_mul]
    _ = (X⁻¹ * Y) * (Xᵀ * (Xᵀ)⁻¹) + (X⁻¹ * X) * (Yᵀ * (X⁻¹)ᵀ) := by
          rw [Matrix.mul_nonsing_inv _ hdetXt, Matrix.nonsing_inv_mul _ hdetX]
          simp only [W, Matrix.transpose_mul]
    _ = X⁻¹ * (Y * Xᵀ + X * Yᵀ) * (X⁻¹)ᵀ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_nonsing_inv]
          simp only [Matrix.mul_assoc]

/-- If `IsUnit X` and `(Y * Xᵀ + X * Yᵀ).PosDef`, then `(W + Wᵀ).PosDef` where `W = X⁻¹ * Y`. -/
theorem posDef_add_transpose_of_posDef_symmPart {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ)
    (hX : IsUnit X) (hM : (Y * Xᵀ + X * Yᵀ).PosDef) :
    (X⁻¹ * Y + (X⁻¹ * Y)ᵀ).PosDef := by
  rw [symmPart_compactMatW_eq_congruence X Y hX]
  have hA : IsUnit (X⁻¹) := Matrix.isUnit_nonsing_inv_iff.mpr hX
  have hAt : IsUnit ((X⁻¹)ᵀ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hA
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hMh : (Y * Xᵀ + X * Yᵀ)ᵀ = Y * Xᵀ + X * Yᵀ := by
      simpa [Matrix.IsHermitian] using hM.isHermitian.eq
    rw [hMh, Matrix.mul_assoc]
  · have hAx : (X⁻¹)ᵀ *ᵥ x ≠ 0 := fun h0 ↦
      hx (Matrix.mulVec_injective_iff_isUnit.mpr hAt (h0.trans (Matrix.mulVec_zero _).symm))
    have hquad : dotProduct (star x) ((X⁻¹ * (Y * Xᵀ + X * Yᵀ) * (X⁻¹)ᵀ) *ᵥ x) =
        dotProduct (star ((X⁻¹)ᵀ *ᵥ x)) ((Y * Xᵀ + X * Yᵀ) *ᵥ ((X⁻¹)ᵀ *ᵥ x)) := by
      simp only [star_trivial, Matrix.mul_assoc]
      calc
        dotProduct x ((X⁻¹ * ((Y * Xᵀ + X * Yᵀ) * (X⁻¹)ᵀ)) *ᵥ x)
            = dotProduct x (X⁻¹ *ᵥ (((Y * Xᵀ + X * Yᵀ) * (X⁻¹)ᵀ) *ᵥ x)) := by
              rw [Matrix.mulVec_mulVec]
        _ = dotProduct (x ᵥ* X⁻¹) (((Y * Xᵀ + X * Yᵀ) * (X⁻¹)ᵀ) *ᵥ x) :=
              Matrix.dotProduct_mulVec x X⁻¹ _
        _ = dotProduct ((X⁻¹)ᵀ *ᵥ x) ((Y * Xᵀ + X * Yᵀ) *ᵥ ((X⁻¹)ᵀ *ᵥ x)) := by
              rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    rw [hquad]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hAx

/-- If `(W + Wᵀ).PosDef`, every complex eigenvalue `μ` of `W` satisfies `0 < μ.re`. -/
theorem re_pos_of_mem_spectrum_of_posDef_add_transpose {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : (W + Wᵀ).PosDef) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (W.map Complex.ofRealHom)) :
    0 < μ.re := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨v, hv0, hv⟩ := hμ
  let x : Fin n → ℝ := fun i ↦ (v i).re
  let y : Fin n → ℝ := fun i ↦ (v i).im
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hv0
    funext i
    exact Complex.ext (congr_fun h.1 i) (congr_fun h.2 i)
  have hpos_sum : 0 < dotProduct x ((W + Wᵀ) *ᵥ x) + dotProduct y ((W + Wᵀ) *ᵥ y) := by
    have hpd := Matrix.posDef_iff_dotProduct_mulVec.mp hW
    have hpsd := hW.posSemidef
    have hx_nn : 0 ≤ dotProduct x ((W + Wᵀ) *ᵥ x) := by
      simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg x
    have hy_nn : 0 ≤ dotProduct y ((W + Wᵀ) *ᵥ y) := by
      simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg y
    rcases hxy_ne with hx | hy
    · have hx_pos : 0 < dotProduct x ((W + Wᵀ) *ᵥ x) := by
        simpa [star_trivial] using hpd.2 hx
      exact add_pos_of_pos_of_nonneg hx_pos hy_nn
    · have hy_pos : 0 < dotProduct y ((W + Wᵀ) *ᵥ y) := by
        simpa [star_trivial] using hpd.2 hy
      exact add_pos_of_nonneg_of_pos hx_nn hy_pos
  have hnorm_pos : 0 < ∑ i : Fin n, (x i ^ 2 + y i ^ 2) := by
    rcases hxy_ne with hx | hy
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun j _ ↦ by positivity)
        ⟨i, Finset.mem_univ i, add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi) (sq_nonneg _)⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      exact Finset.sum_pos' (fun j _ ↦ by positivity)
        ⟨i, Finset.mem_univ i, add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)⟩
  have hquad_eq : dotProduct x ((W + Wᵀ) *ᵥ x) + dotProduct y ((W + Wᵀ) *ᵥ y) =
      2 * μ.re * ∑ i : Fin n, (x i ^ 2 + y i ^ 2) := by
    have hre_mul : ∀ i : Fin n,
        (∑ j : Fin n, W i j * x j) = μ.re * x i - μ.im * y i := fun i ↦ by
      have hvi := congr_arg Complex.re (congr_fun hv i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
        Pi.smul_apply, smul_eq_mul] at hvi
      simpa [x, y] using hvi
    have him_mul : ∀ i : Fin n,
        (∑ j : Fin n, W i j * y j) = μ.re * y i + μ.im * x i := fun i ↦ by
      have hvi := congr_arg Complex.im (congr_fun hv i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
        Pi.smul_apply, smul_eq_mul] at hvi
      simpa [x, y] using hvi
    have hWx : dotProduct x (W *ᵥ x) = μ.re * ∑ i, x i ^ 2 - μ.im * ∑ i, x i * y i := by
      simp only [dotProduct, Matrix.mulVec, hre_mul, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hWy : dotProduct y (W *ᵥ y) = μ.re * ∑ i, y i ^ 2 + μ.im * ∑ i, y i * x i := by
      simp only [dotProduct, Matrix.mulVec, him_mul, mul_add, Finset.sum_add_distrib]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hWtx : dotProduct x (Wᵀ *ᵥ x) = dotProduct x (W *ᵥ x) := by
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
    have hWty : dotProduct y (Wᵀ *ᵥ y) = dotProduct y (W *ᵥ y) := by
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.add_mulVec, dotProduct_add, hWtx, hWty, hWx, hWy]
    have hxy_comm : ∑ i : Fin n, x i * y i = ∑ i : Fin n, y i * x i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hxy_comm, Finset.sum_add_distrib]
    ring
  rw [hquad_eq] at hpos_sum
  nlinarith

/-- If `1 ≤ n` and `(W + Wᵀ).PosDef`, then `IsUnit (1 + W)` and `‖(1 + W)⁻¹‖ < 1`. -/
theorem isUnit_one_add_and_l2_opNorm_inv_lt_one_of_posDef_add_transpose
    {n : ℕ} (hn : 1 ≤ n) (W : Matrix (Fin n) (Fin n) ℝ) (hW : (W + Wᵀ).PosDef) :
    IsUnit (1 + W) ∧ ‖(1 + W)⁻¹‖ < 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let S := W + Wᵀ
  let lamMin := Finset.univ.inf' Finset.univ_nonempty hW.isHermitian.eigenvalues
  obtain ⟨i_min, -, hi_min⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty hW.isHermitian.eigenvalues
  have hlam_pos : 0 < lamMin := by
    change 0 < Finset.univ.inf' Finset.univ_nonempty hW.isHermitian.eigenvalues
    rw [hi_min]
    exact hW.eigenvalues_pos i_min
  have hcoerc : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lamMin * ‖ξ‖ ^ 2 ≤ dotProduct ξ.ofLp (S *ᵥ ξ.ofLp) := by
    intro ξ
    let b := hW.isHermitian.eigenvectorBasis
    let lam := hW.isHermitian.eigenvalues
    have hSeig : ∀ i : Fin n, Matrix.toEuclideanCLM (𝕜 := ℝ) S (b i) = lam i • b i := fun i ↦ by
      ext j
      exact congr_fun (hW.isHermitian.mulVec_eigenvectorBasis i) j
    have hSξ : Matrix.toEuclideanCLM (𝕜 := ℝ) S ξ =
        ∑ i, (lam i * ⟪b i, ξ⟫_ℝ) • b i := by
      conv_lhs => rw [← b.sum_repr' ξ]
      simp [map_sum, map_smul, hSeig, smul_smul, mul_comm]
    have hinner : ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) S ξ⟫_ℝ =
        ∑ i, lam i * ⟪b i, ξ⟫_ℝ ^ 2 := by
      calc ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) S ξ⟫_ℝ
          = ⟪∑ i, ⟪b i, ξ⟫_ℝ • b i, ∑ j, (lam j * ⟪b j, ξ⟫_ℝ) • b j⟫_ℝ := by
            nth_rw 1 [← b.sum_repr' ξ]; rw [hSξ]
        _ = ∑ i, ∑ j, ⟪b i, ξ⟫_ℝ * (lam j * ⟪b j, ξ⟫_ℝ) * ⟪b i, b j⟫_ℝ := by
            simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]; ring_nf
        _ = ∑ i, lam i * ⟪b i, ξ⟫_ℝ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · rw [b.inner_eq_one, mul_one]; ring
            · intro j _ hji; rw [b.inner_eq_zero hji.symm, mul_zero]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hnorm : ‖ξ‖ ^ 2 = ∑ i, ⟪b i, ξ⟫_ℝ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right ξ).symm
    have hquad : dotProduct ξ.ofLp (S *ᵥ ξ.ofLp) =
        ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) S ξ⟫_ℝ :=
      (Matrix.inner_toEuclideanCLM S ξ ξ).symm
    rw [hquad, hinner, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ i)) (sq_nonneg _)
  have hstep : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (1 + lamMin) * ‖ξ‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 + W) ξ‖ ^ 2 := by
    intro ξ
    have hnorm_sq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 + W) ξ‖ ^ 2 =
        ‖ξ‖ ^ 2 + dotProduct ξ.ofLp (S *ᵥ ξ.ofLp) +
          ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) W ξ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      have hcoord : ∀ i : Fin n,
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 + W) ξ).ofLp i =
            ξ.ofLp i + (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) W ξ).ofLp i := fun i ↦ by
        rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.add_mulVec,
          Matrix.one_mulVec, Pi.add_apply]
      have hdot_sym : 2 * ∑ i : Fin n, ξ.ofLp i * (W *ᵥ ξ.ofLp) i =
          dotProduct ξ.ofLp (S *ᵥ ξ.ofLp) := by
        have hWt : dotProduct ξ.ofLp (Wᵀ *ᵥ ξ.ofLp) = dotProduct ξ.ofLp (W *ᵥ ξ.ofLp) := by
          rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
        rw [Matrix.add_mulVec, dotProduct_add, hWt]
        change 2 * dotProduct ξ.ofLp (W *ᵥ ξ.ofLp) = _
        ring
      have hsum_eq : (∑ i : Fin n,
          ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 + W) ξ) i) ^ 2) =
          (∑ i : Fin n, ξ.ofLp i ^ 2) +
            2 * ∑ i : Fin n, ξ.ofLp i * (W *ᵥ ξ.ofLp) i +
            ∑ i : Fin n, (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) W ξ i) ^ 2 := by
        calc (∑ i : Fin n, ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 + W) ξ) i) ^ 2)
            = ∑ i : Fin n, (ξ.ofLp i ^ 2 + 2 * (ξ.ofLp i * (W *ᵥ ξ.ofLp) i) +
                (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) W ξ i) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 + W) ξ).ofLp i ^ 2 = _
              rw [hcoord i]
              have hw : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) W ξ).ofLp i =
                  (W *ᵥ ξ.ofLp) i := Matrix.ofLp_toEuclideanCLM W ξ ▸ rfl
              change _ = ξ.ofLp i ^ 2 + 2 * (ξ.ofLp i * (W *ᵥ ξ.ofLp) i) +
                (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) W ξ).ofLp i ^ 2
              rw [hw]; ring
          _ = (∑ i : Fin n, ξ.ofLp i ^ 2) +
                (∑ i : Fin n, 2 * (ξ.ofLp i * (W *ᵥ ξ.ofLp) i)) +
                ∑ i : Fin n, (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) W ξ i) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ = _ := by rw [← Finset.mul_sum]
      change _ = (∑ i : Fin n, ξ.ofLp i ^ 2) + dotProduct ξ.ofLp (S *ᵥ ξ.ofLp) +
        ∑ i : Fin n, (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) W ξ i) ^ 2
      rw [hsum_eq, hdot_sym]
    rw [hnorm_sq]
    nlinarith [hcoerc ξ, sq_nonneg ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) W ξ‖]
  have h1W : IsUnit (1 + W) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x₁ x₂ h12
    have h0 : (1 + W) *ᵥ (x₁ - x₂) = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
    let d : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (x₁ - x₂)
    have hξ := hstep d
    have hzero : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 + W) d = 0 := by
      apply WithLp.ofLp_injective 2
      change (1 + W) *ᵥ (x₁ - x₂) = 0
      exact h0
    rw [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hξ
    have hnorm0 : ‖d‖ = 0 := by
      by_contra hne
      have : 0 < (1 + lamMin) * ‖d‖ ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hne)
      linarith
    have hx0 : x₁ - x₂ = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hnorm0)
    exact sub_eq_zero.mp hx0
  have hinv_le : ‖(1 + W)⁻¹‖ ≤ (Real.sqrt (1 + lamMin))⁻¹ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    let ξ : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 + W)⁻¹ y
    have hAξ : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 + W) ξ = y := by
      apply WithLp.ofLp_injective 2
      change (1 + W) *ᵥ ((1 + W)⁻¹ *ᵥ y.ofLp) = y.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1W),
        Matrix.one_mulVec]
    have hsq := hstep ξ
    rw [hAξ] at hsq
    have hsq' : ‖ξ‖ ^ 2 ≤ ((Real.sqrt (1 + lamMin))⁻¹ * ‖y‖) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by linarith)]
      have hpos : 0 < 1 + lamMin := by linarith
      nlinarith [inv_mul_cancel₀ hpos.ne']
    exact le_of_sq_le_sq hsq' (by positivity)
  have hsqrt_lt : (Real.sqrt (1 + lamMin))⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  exact ⟨h1W, hinv_le.trans_lt hsqrt_lt⟩

/-- If `IsUnit (P.compactMatX N dv)` and
`(P.compactMatY N dv * (P.compactMatX N dv)ᵀ + P.compactMatX N dv * (P.compactMatY N dv)ᵀ).PosDef`
for `2 ≤ N`, then every eigenvalue of `W = P.compactMatW N dv` has positive real part,
`1 + W` is a unit, `‖(1 + W)⁻¹‖ < 1`, and `(1 + W).l2CondNumber ≤ 1 + ‖W‖`. -/
theorem l2CondNumber_one_add_le_of_posDef_symmPart (P : CompactConvDiffPDE)
    {N : ℕ} (hN : 2 ≤ N) (dv : ℝ) (hX : IsUnit (P.compactMatX N dv))
    (hM : (P.compactMatY N dv * (P.compactMatX N dv)ᵀ +
      P.compactMatX N dv * (P.compactMatY N dv)ᵀ).PosDef) :
    let W := P.compactMatW N dv
    (∀ μ ∈ spectrum ℂ (W.map Complex.ofRealHom), 0 < μ.re) ∧
      IsUnit (1 + W) ∧ ‖(1 + W)⁻¹‖ < 1 ∧ (1 + W).l2CondNumber ≤ 1 + ‖W‖ := by
  intro W
  have hW_posDef : (W + Wᵀ).PosDef :=
    posDef_add_transpose_of_posDef_symmPart (P.compactMatX N dv) (P.compactMatY N dv) hX hM
  have hspec : ∀ μ ∈ spectrum ℂ (W.map Complex.ofRealHom), 0 < μ.re :=
    fun μ hμ ↦ re_pos_of_mem_spectrum_of_posDef_add_transpose W hW_posDef hμ
  obtain ⟨h1W, hinv_lt⟩ :=
    isUnit_one_add_and_l2_opNorm_inv_lt_one_of_posDef_add_transpose (by omega : 1 ≤ N - 1) W
      hW_posDef
  have hcond : (1 + W).l2CondNumber ≤ 1 + ‖W‖ := by
    rw [Matrix.l2CondNumber_def]
    have hone : ‖(1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    have h1 : ‖(1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) + W‖ ≤ 1 + ‖W‖ :=
      (norm_add_le (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) W).trans (add_le_add hone le_rfl)
    calc
      ‖1 + W‖ * ‖(1 + W)⁻¹‖ ≤ ‖1 + W‖ * 1 :=
        mul_le_mul_of_nonneg_left hinv_lt.le (norm_nonneg _)
      _ = ‖1 + W‖ := mul_one _
      _ ≤ 1 + ‖W‖ := h1
  exact ⟨hspec, h1W, hinv_lt, hcond⟩

/-- Crank–Nicolson condition-number bound: under `IsUnit (P.compactMatX N dv)` and
`(Y * Xᵀ + X * Yᵀ).PosDef` for `2 ≤ N`, every eigenvalue of
`W̃ = P.compactMatWTilde N dv = (1 / 2) • W` has positive real part, `IsUnit (1 + W̃)`,
`‖(1 + W̃)⁻¹‖ < 1`, and `(1 + W̃).l2CondNumber ≤ 1 + (1 / 2) * ‖W‖`. -/
theorem l2CondNumber_one_add_compactMatWTilde_le_of_posDef_symmPart (P : CompactConvDiffPDE)
    {N : ℕ} (hN : 2 ≤ N) (dv : ℝ) (hX : IsUnit (P.compactMatX N dv))
    (hM : (P.compactMatY N dv * (P.compactMatX N dv)ᵀ +
      P.compactMatX N dv * (P.compactMatY N dv)ᵀ).PosDef) :
    let W := P.compactMatW N dv
    let WTilde := P.compactMatWTilde N dv
    (∀ μ ∈ spectrum ℂ (WTilde.map Complex.ofRealHom), 0 < μ.re) ∧
      IsUnit (1 + WTilde) ∧ ‖(1 + WTilde)⁻¹‖ < 1 ∧
      (1 + WTilde).l2CondNumber ≤ 1 + (1 / 2 : ℝ) * ‖W‖ := by
  intro W WTilde
  have hWT_eq : WTilde = (1 / 2 : ℝ) • W := P.compactMatWTilde_eq_half_mul N dv
  have hW_posDef : (W + Wᵀ).PosDef :=
    posDef_add_transpose_of_posDef_symmPart (P.compactMatX N dv) (P.compactMatY N dv) hX hM
  have hWT_posDef : (WTilde + WTildeᵀ).PosDef := by
    rw [hWT_eq, Matrix.transpose_smul, ← smul_add]
    exact hW_posDef.smul (by norm_num)
  have hspec : ∀ μ ∈ spectrum ℂ (WTilde.map Complex.ofRealHom), 0 < μ.re :=
    fun μ hμ ↦ re_pos_of_mem_spectrum_of_posDef_add_transpose WTilde hWT_posDef hμ
  obtain ⟨h1WT, hinv_lt⟩ :=
    isUnit_one_add_and_l2_opNorm_inv_lt_one_of_posDef_add_transpose (by omega : 1 ≤ N - 1) WTilde
      hWT_posDef
  have hnorm_WT : ‖WTilde‖ = (1 / 2 : ℝ) * ‖W‖ := by
    rw [hWT_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hcond : (1 + WTilde).l2CondNumber ≤ 1 + (1 / 2 : ℝ) * ‖W‖ := by
    rw [Matrix.l2CondNumber_def]
    have hone : ‖(1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    have h1 : ‖(1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) + WTilde‖ ≤ 1 + ‖WTilde‖ :=
      (norm_add_le (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ) WTilde).trans
        (add_le_add hone le_rfl)
    calc
      ‖1 + WTilde‖ * ‖(1 + WTilde)⁻¹‖ ≤ ‖1 + WTilde‖ * 1 :=
        mul_le_mul_of_nonneg_left hinv_lt.le (norm_nonneg _)
      _ = ‖1 + WTilde‖ := mul_one _
      _ ≤ 1 + ‖WTilde‖ := h1
      _ = 1 + (1 / 2 : ℝ) * ‖W‖ := by rw [hnorm_WT]
  exact ⟨hspec, h1WT, hinv_lt, hcond⟩

/-- Variable-coefficient non-normal counterexample on `[0, 3]` with `N = 3` (`dz = 1 < 2`),
`dv = 1 / 2`, `a(z) = -30 + 65 z - (93/2) z² + (21/2) z³`, and
`b(z) = 1 + (37/6) z - (11/2) z² + (4/3) z³`: we have `|dz * γᵢ| ≤ 1`, `IsUnit X`, and every
eigenvalue of `W` has `0 < μ.re` (`tr W = 87/316`, `det W = 5/316`), yet `1 < ‖(1 + W)⁻¹‖` and
`1 + ‖W‖ < (1 + W).l2CondNumber`. -/
theorem theo_condition_num_variable_counterexample :
    let P_pde : CompactConvDiffPDE :=
      { a := fun z ↦ -30 + 65 * z - (93 / 2) * z ^ 2 + (21 / 2) * z ^ 3
        b := fun z ↦ 1 + (37 / 6) * z - (11 / 2) * z ^ 2 + (4 / 3) * z ^ 3
        zLeft := 0
        zRight := 3
        eps := 1 / 2
        hz := by norm_num
        heps := by norm_num
        hb_pos := fun z hz ↦ by
          have hid : (1 + (37 / 6) * z - (11 / 2) * z ^ 2 + (4 / 3) * z ^ 3) - 1 / 2 =
              (1 / 6) * (z * (8 * (z - 2) ^ 2 - (z - 2) + 3) + 3) := by ring
          have hq : 0 < 8 * (z - 2) ^ 2 - (z - 2) + 3 := by
            nlinarith [sq_nonneg (8 * (z - 2) - 1 / 2)]
          have hz0 : 0 ≤ z := hz.1
          have hpos : 0 < (1 / 6 : ℝ) * (z * (8 * (z - 2) ^ 2 - (z - 2) + 3) + 3) := by positivity
          linarith [hid, hpos]
        ha_c2 := ((((contDiff_const.add (contDiff_const.mul contDiff_id)).sub
          (contDiff_const.mul (contDiff_id.pow 2))).add
          (contDiff_const.mul (contDiff_id.pow 3)))).contDiffOn
        hb_c2 := ((((contDiff_const.add (contDiff_const.mul contDiff_id)).sub
          (contDiff_const.mul (contDiff_id.pow 2))).add
          (contDiff_const.mul (contDiff_id.pow 3)))).contDiffOn }
    let W := P_pde.compactMatW 3 (1 / 2)
    P_pde.dz 3 = 1 ∧ (∀ k : Fin 2, |P_pde.dz 3 * P_pde.gammaCoeff 3 (k.1 + 1)| ≤ 1) ∧
      IsUnit (P_pde.compactMatX 3 (1 / 2)) ∧
      (∀ μ ∈ spectrum ℂ (W.map Complex.ofRealHom), 0 < μ.re) ∧
      1 < ‖(1 + W)⁻¹‖ ∧ 1 + ‖W‖ < (1 + W).l2CondNumber := by
  intro P_pde W
  have ha : P_pde.a = fun z ↦ -30 + 65 * z - (93 / 2) * z ^ 2 + (21 / 2) * z ^ 3 := rfl
  have hb : P_pde.b = fun z ↦ 1 + (37 / 6) * z - (11 / 2) * z ^ 2 + (4 / 3) * z ^ 3 := rfl
  have hL : P_pde.zLeft = 0 := rfl
  have hR : P_pde.zRight = 3 := rfl
  have hdz : P_pde.dz 3 = 1 := by rw [CompactConvDiffPDE.dz_def, hL, hR]; norm_num
  have hγ1 : P_pde.gammaCoeff 3 1 = 0 := by
    simp only [CompactConvDiffPDE.gammaCoeff_def, centralDiff1_apply,
      CompactConvDiffPDE.gridPoint_def, hdz, hL, ha, hb]; norm_num
  have hγ2 : P_pde.gammaCoeff 3 2 = 1 / 2 := by
    simp only [CompactConvDiffPDE.gammaCoeff_def, centralDiff1_apply,
      CompactConvDiffPDE.gridPoint_def, hdz, hL, ha, hb]; norm_num
  have hγ_le : ∀ k : Fin 2, |P_pde.dz 3 * P_pde.gammaCoeff 3 (k.1 + 1)| ≤ 1 := fun k ↦ by
    fin_cases k <;> [rw [hdz, hγ1]; rw [hdz, hγ2]] <;> norm_num
  have hX : IsUnit (P_pde.compactMatX 3 (1 / 2)) :=
    P_pde.compactMatX_isUnit_of_abs_mul_gamma_lt_two (by norm_num)
      fun k ↦ (hγ_le k).trans_lt (by norm_num)
  have hζ1 : P_pde.zetaCoeff 3 1 = -7 / 2 := by
    simp only [CompactConvDiffPDE.zetaCoeff_def, centralDiff1_apply, centralDiff2_apply,
      CompactConvDiffPDE.gridPoint_def, hdz, hL, ha, hb]; norm_num
  have hα1 : P_pde.alphaCoeff 3 1 = 5 / 12 := by
    simp only [CompactConvDiffPDE.alphaCoeff_def, centralDiff1_apply, centralDiff2_apply,
      CompactConvDiffPDE.gridPoint_def, hdz, hL, ha, hb]; norm_num
  have hζ2 : P_pde.zetaCoeff 3 2 = 5 / 48 := by
    simp only [CompactConvDiffPDE.zetaCoeff_def, centralDiff1_apply, centralDiff2_apply,
      CompactConvDiffPDE.gridPoint_def, hdz, hL, ha, hb]; norm_num
  have hα2 : P_pde.alphaCoeff 3 2 = -5 / 16 := by
    simp only [CompactConvDiffPDE.alphaCoeff_def, centralDiff1_apply, centralDiff2_apply,
      CompactConvDiffPDE.gridPoint_def, hdz, hL, ha, hb]; norm_num
  let X := P_pde.compactMatX 3 (1 / 2)
  let Y := P_pde.compactMatY 3 (1 / 2)
  have hX00 : X 0 0 = 5 / 3 := by
    dsimp [X]; rw [CompactConvDiffPDE.compactMatX_apply]; simp [CompactConvDiffPDE.qCoeff_def]
    norm_num
  have hX01 : X 0 1 = 1 / 6 := by
    dsimp [X]; rw [CompactConvDiffPDE.compactMatX_apply]
    simp [CompactConvDiffPDE.rCoeff_def, hdz, hγ1]; norm_num
  have hX10 : X 1 0 = 5 / 24 := by
    dsimp [X]; rw [CompactConvDiffPDE.compactMatX_apply]
    simp [CompactConvDiffPDE.pCoeff_def, hdz, hγ2]; norm_num
  have hX11 : X 1 1 = 5 / 3 := by
    dsimp [X]; rw [CompactConvDiffPDE.compactMatX_apply]; simp [CompactConvDiffPDE.qCoeff_def]
    norm_num
  have hY00 : Y 0 0 = 5 / 6 := by
    dsimp [Y]; rw [CompactConvDiffPDE.compactMatY_apply]
    simp [CompactConvDiffPDE.mCoeff_def, hdz, hα1]; norm_num
  have hY01 : Y 0 1 = -13 / 6 := by
    dsimp [Y]; rw [CompactConvDiffPDE.compactMatY_apply]
    simp [CompactConvDiffPDE.nCoeff_def, hdz, hζ1, hα1]; norm_num
  have hY10 : Y 1 0 = 25 / 96 := by
    dsimp [Y]; rw [CompactConvDiffPDE.compactMatY_apply]
    simp [CompactConvDiffPDE.lCoeff_def, hdz, hζ2, hα2]; norm_num
  have hY11 : Y 1 1 = -5 / 8 := by
    dsimp [Y]; rw [CompactConvDiffPDE.compactMatY_apply]
    simp [CompactConvDiffPDE.mCoeff_def, hdz, hα2]; norm_num
  have hW_entries : W 0 0 = 155 / 316 ∧ W 0 1 = -101 / 79 ∧
      W 1 0 = 15 / 158 ∧ W 1 1 = -17 / 79 := by
    have hXW : X * W = Y := by
      change X * (X⁻¹ * Y) = Y
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX),
        Matrix.one_mul]
    have h00 : (∑ j : Fin 2, X 0 j * W j 0) = Y 0 0 := congr_fun (congr_fun hXW 0) 0
    have h01 : (∑ j : Fin 2, X 0 j * W j 1) = Y 0 1 := congr_fun (congr_fun hXW 0) 1
    have h10 : (∑ j : Fin 2, X 1 j * W j 0) = Y 1 0 := congr_fun (congr_fun hXW 1) 0
    have h11 : (∑ j : Fin 2, X 1 j * W j 1) = Y 1 1 := congr_fun (congr_fun hXW 1) 1
    rw [Fin.sum_univ_two, hX00, hX01, hY00] at h00
    rw [Fin.sum_univ_two, hX00, hX01, hY01] at h01
    rw [Fin.sum_univ_two, hX10, hX11, hY10] at h10
    rw [Fin.sum_univ_two, hX10, hX11, hY11] at h11
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  rcases hW_entries with ⟨hW00, hW01, hW10, hW11⟩
  have hspec : ∀ μ ∈ spectrum ℂ (W.map Complex.ofRealHom), 0 < μ.re := by
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    obtain ⟨v, hv0, hv⟩ := hμ
    have hdet0 : ((μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - W.map Complex.ofRealHom)).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨v, hv0, ?_⟩
      change (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - W.map Complex.ofRealHom) *ᵥ v = 0
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_self]
    rw [Matrix.det_fin_two] at hdet0
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.map_apply, hW00, hW01, hW10, hW11] at hdet0
    norm_num at hdet0
    have hquad : (316 : ℂ) * μ ^ 2 - 87 * μ + 5 = 0 := by linear_combination 316 * hdet0
    have hre := congrArg Complex.re hquad
    have him := congrArg Complex.im hquad
    simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, Complex.zero_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, add_zero, Complex.zero_im] at hre him
    by_cases him0 : μ.im = 0
    · rw [him0, mul_zero, sub_zero] at hre; by_contra! hle; nlinarith
    · have hfac : (316 * (2 * μ.re) - 87) * μ.im = 0 := by linarith [him]
      have hre_eq : 316 * (2 * μ.re) - 87 = 0 := (mul_eq_zero.mp hfac).resolve_right him0
      linarith
  have hW_norm_lt : ‖W‖ < Real.sqrt 2 := by
    have hfro := Matrix.l2_opNorm_le_frobenius W
    have hf_sq : (∑ i : Fin 2, ∑ j : Fin 2, (W i j) ^ 2) = 192765 / 99856 := by
      rw [Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, hW00, hW01, hW10, hW11]
      norm_num
    have hfro_lt : Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (W i j) ^ 2) < Real.sqrt 2 := by
      rw [hf_sq]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    exact hfro.trans_lt hfro_lt
  have h1W : IsUnit (1 + W) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply, hW00, hW01, hW10, hW11]
    norm_num
  have hinv_gt_sqrt2 : Real.sqrt 2 < ‖(1 + W)⁻¹‖ := by
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let w : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 + W) v
    have hv_sq : ‖v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hv0 : v 0 = 1 := rfl
      have hv1 : v 1 = 1 := rfl
      rw [hv0, hv1]; norm_num
    have hw_sq : ‖w‖ ^ 2 = 81773 / 99856 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change ((1 + W) *ᵥ v.ofLp) 0 ^ 2 + ((1 + W) *ᵥ v.ofLp) 1 ^ 2 = _
      simp only [Matrix.mulVec, dotProduct]
      change (∑ j : Fin 2, (1 + W) 0 j * v.ofLp j) ^ 2 +
        (∑ j : Fin 2, (1 + W) 1 j * v.ofLp j) ^ 2 = _
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have hv0 : v.ofLp 0 = 1 := rfl
      have hv1 : v.ofLp 1 = 1 := rfl
      simp only [Matrix.add_apply, Matrix.one_apply, hv0, hv1, hW00, hW01, hW10, hW11]
      norm_num
    have hinv_w : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 + W)⁻¹ w = v := by
      apply WithLp.ofLp_injective 2
      change (1 + W)⁻¹ *ᵥ ((1 + W) *ᵥ v.ofLp) = v.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1W),
        Matrix.one_mulVec]
    have hbound : ‖v‖ ≤ ‖(1 + W)⁻¹‖ * ‖w‖ := by
      have h1 := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 + W)⁻¹).le_opNorm w
      rwa [Matrix.l2_opNorm_toEuclideanCLM, hinv_w] at h1
    have hsq_lt : (Real.sqrt 2 * ‖w‖) ^ 2 < ‖v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hv_sq, hw_sq]; norm_num
    have hlt : Real.sqrt 2 * ‖w‖ < ‖v‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg v) hsq_lt
    exact lt_of_mul_lt_mul_right (hlt.trans_le hbound) (norm_nonneg w)
  have hnorm_gt_2 : 2 < ‖1 + W‖ := by
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    have hu_sq : ‖u‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hu0 : u 0 = -1 := rfl
      have hu1 : u 1 = 1 := rfl
      rw [hu0, hu1]; norm_num
    have hAu_sq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 + W) u‖ ^ 2 = 813149 / 99856 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change ((1 + W) *ᵥ u.ofLp) 0 ^ 2 + ((1 + W) *ᵥ u.ofLp) 1 ^ 2 = _
      simp only [Matrix.mulVec, dotProduct]
      change (∑ j : Fin 2, (1 + W) 0 j * u.ofLp j) ^ 2 +
        (∑ j : Fin 2, (1 + W) 1 j * u.ofLp j) ^ 2 = _
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have hu0 : u.ofLp 0 = -1 := rfl
      have hu1 : u.ofLp 1 = 1 := rfl
      simp only [Matrix.add_apply, Matrix.one_apply, hu0, hu1, hW00, hW01, hW10, hW11]
      norm_num
    have hbound : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 + W) u‖ ≤ ‖1 + W‖ * ‖u‖ := by
      have h1 := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 + W)).le_opNorm u
      rwa [Matrix.l2_opNorm_toEuclideanCLM] at h1
    have hsq_gt : (2 * ‖u‖) ^ 2 <
        ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 + W) u‖ ^ 2 := by
      rw [mul_pow, hu_sq, hAu_sq]; norm_num
    have hlt : 2 * ‖u‖ < ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 + W) u‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_gt
    exact lt_of_mul_lt_mul_right (hlt.trans_le hbound) (norm_nonneg u)
  have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcond_gt : 1 + ‖W‖ < (1 + W).l2CondNumber := by
    rw [Matrix.l2CondNumber_def]
    have h2sq : 1 + Real.sqrt 2 < 2 * Real.sqrt 2 := by linarith
    have hprod : 2 * Real.sqrt 2 < ‖1 + W‖ * ‖(1 + W)⁻¹‖ := by
      nlinarith [Real.sqrt_nonneg 2, norm_nonneg (1 + W), norm_nonneg (1 + W)⁻¹]
    linarith
  exact ⟨hdz, hγ_le, hX, hspec, h1_lt_sqrt2.trans hinv_gt_sqrt2, hcond_gt⟩

/-- Constant-coefficient non-normal counterexample: for `constCoeffPDE 1 one_pos 0 84` with
`N = 3` (`dz = 28`) and `dv = 1 / 1000`, every eigenvalue of `W` has positive real part, yet at
`v = (3, 1)` we have `‖(1 + W) *ᵥ v‖₂ < ‖v‖₂`, hence `1 < ‖(1 + W)⁻¹‖`. -/
theorem theo_condition_num_constCoeff_counterexample :
    let P_pde := constCoeffPDE 1 one_pos 0 84 (by norm_num)
    let W := P_pde.compactMatW 3 (1 / 1000)
    (∀ μ ∈ spectrum ℂ (W.map Complex.ofRealHom), 0 < μ.re) ∧ 1 < ‖(1 + W)⁻¹‖ := by
  intro P_pde W
  have hdz : P_pde.dz 3 = 28 := by rw [constCoeffPDE_dz]; norm_num
  have hW_eq : W = constMatW1 1 28 (1 / 1000) 3 := by
    dsimp [W]; rw [constCoeffPDE_compactMatW, hdz]
  have hspec : ∀ μ ∈ spectrum ℂ (W.map Complex.ofRealHom), 0 < μ.re := by
    rw [hW_eq]
    exact fun μ hμ ↦ re_pos_of_mem_spectrum_constMatW1 one_pos (by norm_num) (by norm_num)
      (by decide) hμ
  have h1W : IsUnit (1 + W) := by
    rw [hW_eq]
    exact isUnit_one_add_constMatW1 one_pos (by norm_num) (by norm_num) (by decide)
  let X := P_pde.compactMatX 3 (1 / 1000)
  let Y := P_pde.compactMatY 3 (1 / 1000)
  have hX : IsUnit X := by
    dsimp [X]; rw [constCoeffPDE_compactMatX, hdz]; exact isUnit_constMatX1 (by norm_num) 3
  have hX00 : X 0 0 = 5000 / 6 := by
    dsimp [X]; rw [CompactConvDiffPDE.compactMatX_apply]
    simp only [↓reduceIte, Fin.val_zero]
    rw [constCoeffPDE_qCoeff, constC2_def]; norm_num
  have hX01 : X 0 1 = -6500 / 6 := by
    dsimp [X]; rw [CompactConvDiffPDE.compactMatX_apply]
    rw [constCoeffPDE_rCoeff, hdz, constC3_def]; norm_num
  have hX10 : X 1 0 = 7500 / 6 := by
    dsimp [X]; rw [CompactConvDiffPDE.compactMatX_apply]
    rw [constCoeffPDE_pCoeff, hdz, constC1_def]; norm_num
  have hX11 : X 1 1 = 5000 / 6 := by
    dsimp [X]; rw [CompactConvDiffPDE.compactMatX_apply]
    simp only [↓reduceIte, Fin.val_one]
    rw [constCoeffPDE_qCoeff, constC2_def]; norm_num
  have hY00 : Y 0 0 = 199 / 1176 := by
    dsimp [Y]; rw [CompactConvDiffPDE.compactMatY_apply]
    simp only [↓reduceIte, Fin.val_zero]
    rw [constCoeffPDE_mCoeff, hdz, constY2_def]; norm_num
  have hY01 : Y 0 1 = -157 / 2352 := by
    dsimp [Y]; rw [CompactConvDiffPDE.compactMatY_apply]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_ne_one, ↓reduceIte]
    rw [constCoeffPDE_nCoeff, hdz, constY3_def]; norm_num
  have hY10 : Y 1 0 = -241 / 2352 := by
    dsimp [Y]; rw [CompactConvDiffPDE.compactMatY_apply]
    simp only [Fin.val_one, Fin.val_zero, ↓reduceIte, Nat.reduceAdd, Nat.add_one_ne_zero]
    rw [constCoeffPDE_lCoeff, hdz, constY1_def]; norm_num
  have hY11 : Y 1 1 = 199 / 1176 := by
    dsimp [Y]; rw [CompactConvDiffPDE.compactMatY_apply]
    simp only [↓reduceIte, Fin.val_one]
    rw [constCoeffPDE_mCoeff, hdz, constY2_def]; norm_num
  have hW_entries : W 0 0 = 121 / 8260000 ∧ W 0 1 = 901 / 14455000 ∧
      W 1 0 = -419 / 2891000 ∧ W 1 1 = 181 / 1652000 := by
    have hXW : X * W = Y := by
      change X * (X⁻¹ * Y) = Y
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX),
        Matrix.one_mul]
    have h00 : (∑ j : Fin 2, X 0 j * W j 0) = Y 0 0 := congr_fun (congr_fun hXW 0) 0
    have h01 : (∑ j : Fin 2, X 0 j * W j 1) = Y 0 1 := congr_fun (congr_fun hXW 0) 1
    have h10 : (∑ j : Fin 2, X 1 j * W j 0) = Y 1 0 := congr_fun (congr_fun hXW 1) 0
    have h11 : (∑ j : Fin 2, X 1 j * W j 1) = Y 1 1 := congr_fun (congr_fun hXW 1) 1
    rw [Fin.sum_univ_two, hX00, hX01, hY00] at h00
    rw [Fin.sum_univ_two, hX00, hX01, hY01] at h01
    rw [Fin.sum_univ_two, hX10, hX11, hY10] at h10
    rw [Fin.sum_univ_two, hX10, hX11, hY11] at h11
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  rcases hW_entries with ⟨hW00, hW01, hW10, hW11⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
  let w : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 + W) v
  have hv_sq : ‖v‖ ^ 2 = 10 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hv0 : v 0 = 3 := rfl
    have hv1 : v 1 = 1 := rfl
    rw [hv0, hv1]; norm_num
  have hw_sq : ‖w‖ ^ 2 = 668629632091781 / 66863048000000 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change ((1 + W) *ᵥ v.ofLp) 0 ^ 2 + ((1 + W) *ᵥ v.ofLp) 1 ^ 2 = _
    simp only [Matrix.mulVec, dotProduct]
    change (∑ j : Fin 2, (1 + W) 0 j * v.ofLp j) ^ 2 +
      (∑ j : Fin 2, (1 + W) 1 j * v.ofLp j) ^ 2 = _
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have hv0 : v.ofLp 0 = 3 := rfl
    have hv1 : v.ofLp 1 = 1 := rfl
    simp only [Matrix.add_apply, Matrix.one_apply, hv0, hv1, hW00, hW01, hW10, hW11]
    norm_num
  have hw_lt_v : ‖w‖ < ‖v‖ := by
    have hsq_lt : ‖w‖ ^ 2 < ‖v‖ ^ 2 := by rw [hw_sq, hv_sq]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg v) hsq_lt
  have hinv_w : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 + W)⁻¹ w = v := by
    apply WithLp.ofLp_injective 2
    change (1 + W)⁻¹ *ᵥ ((1 + W) *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1W),
      Matrix.one_mulVec]
  have hbound : ‖v‖ ≤ ‖(1 + W)⁻¹‖ * ‖w‖ := by
    have h1 := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 + W)⁻¹).le_opNorm w
    rwa [Matrix.l2_opNorm_toEuclideanCLM, hinv_w] at h1
  refine ⟨hspec, ?_⟩
  by_contra! hle
  have hmul_le : ‖(1 + W)⁻¹‖ * ‖w‖ ≤ 1 * ‖w‖ :=
    mul_le_mul_of_nonneg_right hle (norm_nonneg w)
  linarith


/-- Asymptotic `1 + O(dv / dz²)` condition-number rate: for every `P : CompactConvDiffPDE`,
there exist `dz₀ > 0` and `C > 0` such that whenever `2 ≤ N`, `P.dz N ≤ dz₀`, `0 < dv`, and
`(Y * Xᵀ + X * Yᵀ).PosDef`, both `(1 + W).l2CondNumber ≤ 1 + C * (dv / (P.dz N) ^ 2)` and
`(1 + W̃).l2CondNumber ≤ 1 + (C / 2) * (dv / (P.dz N) ^ 2)`. -/
theorem exists_stepBound_l2CondNumber_one_add_le (P : CompactConvDiffPDE) :
    ∃ dz₀ > 0, ∃ C > 0, ∀ {N : ℕ}, 2 ≤ N → P.dz N ≤ dz₀ → ∀ {dv : ℝ}, 0 < dv →
      (P.compactMatY N dv * (P.compactMatX N dv)ᵀ +
        P.compactMatX N dv * (P.compactMatY N dv)ᵀ).PosDef →
      IsUnit (1 + P.compactMatW N dv) ∧
        (1 + P.compactMatW N dv).l2CondNumber ≤ 1 + C * (dv / (P.dz N) ^ 2) ∧
        IsUnit (1 + P.compactMatWTilde N dv) ∧
        (1 + P.compactMatWTilde N dv).l2CondNumber ≤ 1 + (C / 2) * (dv / (P.dz N) ^ 2) := by
  obtain ⟨dz₀, hdz₀, C, hC, hW⟩ := exists_stepBound_l2_opNorm_compactMatW_le P
  refine ⟨dz₀, hdz₀, C, hC, fun {N} hN hdz {dv} hdv hM ↦ ?_⟩
  obtain ⟨hX, hW_le⟩ := hW hN hdz hdv
  have hc1 := l2CondNumber_one_add_le_of_posDef_symmPart P hN dv hX hM
  have hc2 := l2CondNumber_one_add_compactMatWTilde_le_of_posDef_symmPart P hN dv hX hM
  dsimp only at hc1 hc2
  refine ⟨hc1.2.1, hc1.2.2.2.trans (by linarith), hc2.2.1, hc2.2.2.2.trans ?_⟩
  have heq : (1 / 2 : ℝ) * ‖P.compactMatW N dv‖ ≤ (C / 2) * (dv / (P.dz N) ^ 2) := by linarith
  linarith

end SymmPartConditioning

end Papers.arxiv_2209_02873
