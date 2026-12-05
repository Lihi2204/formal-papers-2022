module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Volker
   Mehrmann, "Hypocoercivity and hypocontractivity concepts for linear dynamical systems",
   arXiv:2204.13033 (v2), https://arxiv.org/abs/2204.13033, DOI:
   https://doi.org/10.13001/ela.2023.7531. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13033.CayleyTransform

import Papers.arxiv_2204_13033.ContinuousTransformations
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Cayley Examples, Lyapunov Equation Equivalence, and Scaled Cayley Bounds

Explicit `4 × 4` and `3 × 3` Cayley examples, equivalence between continuous-time and
discrete-time Lyapunov equations, and transient power-norm bounds for the scaled Cayley
transformation from Section 4 of `arXiv:2204.13033v2` (`AAM-2022-HCIndex_rev.tex`), proved under
standard Lean axioms:

1. **Concrete Cayley examples separating scaled and shifted indices**: `4 × 4` semi-dissipative
   generator with hypocoercivity and hypocontractivity index `2` (`exampleCayleyHC2Matrix`,
   `example_ode_hc2`), and `3 × 3` Jordan shift counterexample (`exampleJordanNilpotent3`,
   `exampleScaledShiftMatrix`, `example_not_shift`) showing
   `scaledHypocontractivityIndex Ad = 2 ≠ 1 = shiftedHypocoercivityIndex (-Ac)`.
2. **Lyapunov equation equivalence and scaled Cayley power-norm bounds**: congruence equivalence
   between continuous-time and discrete-time Lyapunov equations (`lem_lyapdc`), and transient
   power-norm plateau and strict contraction for `scaledCayleyTransformMatrix Ac t` (`t > 0`,
   `cor_sc_cayley`).

## Main declarations

- Concrete Cayley examples:
  `exampleCayleyHC2Matrix`, `isSemiDissipative_exampleCayleyHC2Matrix`,
  `isNegHypocoercive_exampleCayleyHC2Matrix`, `hypocoercivityIndex_neg_exampleCayleyHC2Matrix`,
  `cayleyTransformMatrix_exampleCayleyHC2Matrix`,
  `hypocontractivityIndex_cayleyTransformMatrix_exampleCayleyHC2Matrix`, `example_ode_hc2`,
  `exampleJordanNilpotent3`, `exampleScaledShiftMatrix`,
  `isSemiContractive_exampleJordanNilpotent3`, `isHypocontractive_exampleJordanNilpotent3`,
  `hypocontractivityIndex_exampleJordanNilpotent3`,
  `not_isSemiContractive_exampleScaledShiftMatrix`,
  `scaledHypocontractivityIndex_exampleScaledShiftMatrix`,
  `invCayleyTransformMatrix_exampleScaledShiftMatrix`,
  `shiftedHypocoercivityIndex_neg_invCayley_exampleScaledShiftMatrix`,
  `shiftedHypocoercivityIndex_invCayley_exampleScaledShiftMatrix`,
  `scaledHypocontractivityIndex_ne_shiftedHypocoercivityIndex_example`, `example_not_shift`.
- Lyapunov equation equivalence and scaled Cayley corollary:
  `lem_lyapdc`, `cor_sc_cayley`.

## Source correspondence

- `arXiv:2204.13033v2`, `\label{ex:notshift}`:
  `exampleCayleyHC2Matrix`, `example_ode_hc2`, `exampleJordanNilpotent3`,
  `exampleScaledShiftMatrix`, `example_not_shift`.
- `\label{lem:lyapdc}`, `\eqref{sc-cayley}`, `\label{cor-sc-cayley}`:
  `lem_lyapdc`, `cor_sc_cayley`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2204_13033

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Topology MatrixOrder

/-! ### 1. Concrete Cayley Examples Separating Scaled and Shifted Indices -/

section CayleyExamples

private lemma nonsing_inv_eq_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {B C : Matrix n n ℂ} (h : B * C = 1) : IsUnit B ∧ B⁻¹ = C := by
  have hdet : IsUnit B.det :=
    isUnit_of_mul_isUnit_left (by rw [← det_mul, h, det_one]; exact isUnit_one)
  refine ⟨(isUnit_iff_isUnit_det B).mpr hdet, ?_⟩
  calc B⁻¹ = B⁻¹ * (B * C) := by rw [h, Matrix.mul_one]
    _ = (B⁻¹ * B) * C := (Matrix.mul_assoc _ _ _).symm
    _ = C := by rw [nonsing_inv_mul B hdet, Matrix.one_mul]

private lemma minEigenvalue_eq_of_re_inner_and_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M : Matrix n n ℂ} (hH : M.IsHermitian) {lam : ℝ} {u : EuclideanSpace ℂ n}
    (hu : 0 < ‖u‖ ^ 2) (hre : RCLike.re ⟪u, M.toEuclideanLin u⟫_ℂ = lam * ‖u‖ ^ 2)
    (hpsd : (M - (lam : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) :
    hH.minEigenvalue = lam := by
  refine le_antisymm ?_ ?_
  · have hle := hH.minEigenvalue_mul_norm_sq_le_re_inner u
    rw [hre] at hle; exact le_of_mul_le_mul_right hle hu
  · obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    let e := hH.eigenvectorBasis i
    have he_norm : ‖e‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
    have hacc : (M - (lam : ℂ) • (1 : Matrix n n ℂ)).IsAccretive := by
      have hsa : IsSelfAdjoint (M - (lam : ℂ) • (1 : Matrix n n ℂ)) := by
        rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, conjTranspose_sub, hH.eq,
          conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
      rw [isAccretive_iff_posSemidef_selfAdjointPart, hsa.coe_selfAdjointPart_apply ℝ]
      exact hpsd
    have hge := isAccretive_iff.mp hacc e
    have hcalc : RCLike.re ⟪e, (M - (lam : ℂ) • (1 : Matrix n n ℂ)).toEuclideanLin e⟫_ℂ =
        hH.minEigenvalue - lam := by
      rw [map_sub, map_smul, toEuclideanLin, toLpLin_one, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, ← toEuclideanLin,
        hH.toEuclideanLin_eigenvectorBasis i, hi, inner_sub_right, inner_smul_right,
        inner_smul_right, inner_self_eq_norm_sq_to_K, he_norm]; simp
    linarith

/-- Concrete `4 × 4` semi-dissipative generator with hypocoercivity index `2` whose Cayley
transform has hypocontractivity index `2`. -/
def exampleCayleyHC2Matrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![0, -1, 0, 0], ![1, 0, -1, 0], ![0, 1, -1, 0], ![0, 0, 0, -1]]

private lemma selfAdjointPart_neg_exampleCayleyHC2Matrix :
    (selfAdjointPart ℝ (-exampleCayleyHC2Matrix) : Matrix (Fin 4) (Fin 4) ℂ) =
      diagonal ![0, 0, 1, 1] := by
  rw [selfAdjointPart_eq_half_smul_add_conjTranspose, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleCayleyHC2Matrix, diagonal] <;> norm_num

private lemma skewAdjointPart_neg_exampleCayleyHC2Matrix :
    (skewAdjointPart ℝ (-exampleCayleyHC2Matrix) : Matrix (Fin 4) (Fin 4) ℂ) =
      Matrix.of ![![0, 1, 0, 0], ![-1, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 0]] := by
  rw [skewAdjointPart_eq_half_smul_sub_conjTranspose, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleCayleyHC2Matrix] <;> norm_num

/-- `exampleCayleyHC2Matrix` is semi-dissipative. -/
theorem isSemiDissipative_exampleCayleyHC2Matrix :
    IsSemiDissipative exampleCayleyHC2Matrix := by
  rw [isSemiDissipative_iff_neg_isAccretive, isAccretive_iff_posSemidef_selfAdjointPart,
    selfAdjointPart_neg_exampleCayleyHC2Matrix]
  refine PosSemidef.diagonal fun i ↦ ?_; fin_cases i <;> simp

private lemma posDef_hypocoercivityGram_neg_exampleCayleyHC2Matrix_two :
    (hypocoercivityGram (-exampleCayleyHC2Matrix) 2).PosDef := by
  have hacc : (-exampleCayleyHC2Matrix).IsAccretive :=
    isSemiDissipative_iff_neg_isAccretive.mp isSemiDissipative_exampleCayleyHC2Matrix
  rw [posDef_hypocoercivityGram_iff_forall_skewAdjointPart hacc,
    selfAdjointPart_neg_exampleCayleyHC2Matrix, skewAdjointPart_neg_exampleCayleyHC2Matrix]
  intro v hv
  have hv2 : v 2 = 0 := by simpa [mulVec_diagonal] using congrFun (hv 0 (by omega)) 2
  have hv3 : v 3 = 0 := by simpa [mulVec_diagonal] using congrFun (hv 0 (by omega)) 3
  have hv1 : v 1 = 0 := by
    simpa [pow_one, mulVec, dotProduct, Fin.sum_univ_four, hv2, hv3] using
      congrFun (hv 1 (by omega)) 2
  have hv0 : v 0 = 0 := by
    have c2 := congrFun (hv 2 (by omega)) 2
    rw [sq, ← mulVec_mulVec] at c2
    simpa [mulVec, dotProduct, Fin.sum_univ_four, hv1, hv2, hv3] using c2
  ext i; fin_cases i <;> assumption

/-- `exampleCayleyHC2Matrix` is negative hypocoercive. -/
theorem isNegHypocoercive_exampleCayleyHC2Matrix :
    IsNegHypocoercive exampleCayleyHC2Matrix := by
  rw [isNegHypocoercive_iff_neg_isHypocoercive]
  have hacc : (-exampleCayleyHC2Matrix).IsAccretive :=
    isSemiDissipative_iff_neg_isAccretive.mp isSemiDissipative_exampleCayleyHC2Matrix
  have hpd := posDef_hypocoercivityGram_neg_exampleCayleyHC2Matrix_two
  intro μ hμ
  obtain ⟨v, hv, hBv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  obtain ⟨x, hx, hnum⟩ := mem_numericalRange_iff.mp (mem_numericalRange_of_mulVec_eq_smul hBv hv)
  have hnonneg : 0 ≤ μ.re := by rw [← hnum]; exact isAccretive_iff.mp hacc x
  refine lt_of_le_of_ne hnonneg fun hre0 ↦ hv ?_
  let y : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 v
  have hre_y : Complex.re ⟪y,
      (selfAdjointPart ℝ (-exampleCayleyHC2Matrix) :
        Matrix (Fin 4) (Fin 4) ℂ).toEuclideanLin y⟫_ℂ = 0 := by
    rw [re_inner_selfAdjointPart]
    have hBy : (-exampleCayleyHC2Matrix).toEuclideanLin y = μ • y := WithLp.ofLp_injective 2 hBv
    rw [hBy, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [sq, Complex.mul_re, ← hre0]
  rw [selfAdjointPart_neg_exampleCayleyHC2Matrix] at hre_y
  simp [y, EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin, toLpLin_apply,
    mulVec_diagonal, dotProduct, Fin.sum_univ_four] at hre_y
  have hv2 : v 2 = 0 := Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  have hv3 : v 3 = 0 := Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  have hBHv :
      (selfAdjointPart ℝ (-exampleCayleyHC2Matrix) : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ v = 0 := by
    rw [selfAdjointPart_neg_exampleCayleyHC2Matrix]
    ext i; fin_cases i <;> simp [mulVec_diagonal, hv2, hv3]
  have hpow (k : ℕ) : ((-exampleCayleyHC2Matrix) ^ k) *ᵥ v = (μ ^ k) • v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hBv, smul_smul, pow_succ]
  refine (posDef_hypocoercivityGram_iff_forall_pow hacc 2).mp hpd v fun j _ ↦ ?_
  rw [hpow j, mulVec_smul, hBHv, smul_zero]

/-- `hypocoercivityIndex (-exampleCayleyHC2Matrix) = 2`. -/
theorem hypocoercivityIndex_neg_exampleCayleyHC2Matrix :
    hypocoercivityIndex (-exampleCayleyHC2Matrix) = 2 := by
  have hacc : (-exampleCayleyHC2Matrix).IsAccretive :=
    isSemiDissipative_iff_neg_isAccretive.mp isSemiDissipative_exampleCayleyHC2Matrix
  have hpd := posDef_hypocoercivityGram_neg_exampleCayleyHC2Matrix_two
  rw [hypocoercivityIndex_eq_iff ⟨2, hpd⟩]
  refine ⟨hpd, fun j hj hpos ↦ ?_⟩
  have hv_ker : ∀ k ≤ 1,
      (selfAdjointPart ℝ (-exampleCayleyHC2Matrix) : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ
        ((((skewAdjointPart ℝ (-exampleCayleyHC2Matrix) : Matrix (Fin 4) (Fin 4) ℂ) ^ k)) *ᵥ
          (![1, 0, 0, 0] : Fin 4 → ℂ)) = 0 := by
    rw [selfAdjointPart_neg_exampleCayleyHC2Matrix, skewAdjointPart_neg_exampleCayleyHC2Matrix]
    intro k hk; interval_cases k
    · ext i; fin_cases i <;> simp [mulVec_diagonal]
    · ext i; fin_cases i <;> simp [pow_one, mulVec, dotProduct, Fin.sum_univ_four]
  have h0 := (posDef_hypocoercivityGram_iff_forall_skewAdjointPart hacc j).mp hpos
    ![1, 0, 0, 0] fun k hk ↦ hv_ker k (by omega)
  exact one_ne_zero (congrFun h0 0)

/-- Explicit Cayley transform formula for `exampleCayleyHC2Matrix`. -/
theorem cayleyTransformMatrix_exampleCayleyHC2Matrix :
    cayleyTransformMatrix exampleCayleyHC2Matrix =
      (5⁻¹ : ℂ) • Matrix.of
        ![![1, -4, 2, 0], ![4, -1, -2, 0], ![2, 2, -1, 0], ![0, 0, 0, 0]] := by
  let N : Matrix (Fin 4) (Fin 4) ℂ :=
    (10⁻¹ : ℂ) • Matrix.of ![![6, -4, 2, 0], ![4, 4, -2, 0], ![2, 2, 4, 0], ![0, 0, 0, 5]]
  have hinv : (1 - exampleCayleyHC2Matrix)⁻¹ = N := (nonsing_inv_eq_of_mul_eq_one <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, exampleCayleyHC2Matrix, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num).2
  rw [cayleyTransformMatrix_def, hinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [N, exampleCayleyHC2Matrix, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- `hypocontractivityIndex (cayleyTransformMatrix exampleCayleyHC2Matrix) = 2`. -/
theorem hypocontractivityIndex_cayleyTransformMatrix_exampleCayleyHC2Matrix :
    hypocontractivityIndex (cayleyTransformMatrix exampleCayleyHC2Matrix) = 2 := by
  rw [(thm_cayley_i isSemiDissipative_exampleCayleyHC2Matrix
    isNegHypocoercive_exampleCayleyHC2Matrix).2.2, hypocoercivityIndex_neg_exampleCayleyHC2Matrix]

/-- Summary of the `4 × 4` Cayley example with hypocoercivity and hypocontractivity index `2`. -/
theorem example_ode_hc2 :
    IsSemiDissipative exampleCayleyHC2Matrix ∧
      IsNegHypocoercive exampleCayleyHC2Matrix ∧
      hypocoercivityIndex (-exampleCayleyHC2Matrix) = 2 ∧
      cayleyTransformMatrix exampleCayleyHC2Matrix =
        (5⁻¹ : ℂ) • Matrix.of
          ![![1, -4, 2, 0], ![4, -1, -2, 0], ![2, 2, -1, 0], ![0, 0, 0, 0]] ∧
      IsSemiContractive (cayleyTransformMatrix exampleCayleyHC2Matrix) ∧
      hypocontractivityIndex (cayleyTransformMatrix exampleCayleyHC2Matrix) = 2 :=
  ⟨isSemiDissipative_exampleCayleyHC2Matrix, isNegHypocoercive_exampleCayleyHC2Matrix,
   hypocoercivityIndex_neg_exampleCayleyHC2Matrix, cayleyTransformMatrix_exampleCayleyHC2Matrix,
   isSemiDissipative_exampleCayleyHC2Matrix.isSemiContractive_cayleyTransformMatrix,
   hypocontractivityIndex_cayleyTransformMatrix_exampleCayleyHC2Matrix⟩

/-- The `3 × 3` nilpotent Jordan shift matrix `![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]`. -/
def exampleJordanNilpotent3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]

/-- The scaled `3 × 3` Jordan shift matrix `(2 : ℂ) • exampleJordanNilpotent3` separating scaled
hypocontractivity from shifted hypocoercivity under the inverse Cayley transformation. -/
def exampleScaledShiftMatrix : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ) • exampleJordanNilpotent3

private lemma one_sub_conjTranspose_mul_exampleJordanNilpotent3 :
    1 - exampleJordanNilpotent3ᴴ * exampleJordanNilpotent3 = diagonal ![1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [exampleJordanNilpotent3, Matrix.mul_apply, Fin.sum_univ_three, diagonal]

/-- `exampleJordanNilpotent3` is semi-contractive. -/
theorem isSemiContractive_exampleJordanNilpotent3 :
    IsSemiContractive exampleJordanNilpotent3 := by
  rw [isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self,
    one_sub_conjTranspose_mul_exampleJordanNilpotent3]
  refine PosSemidef.diagonal fun i ↦ ?_; fin_cases i <;> simp

private lemma norm_exampleJordanNilpotent3 : ‖exampleJordanNilpotent3‖ = 1 := by
  refine le_antisymm
    (isSemiContractive_iff_l2_opNorm_le_one.mp isSemiContractive_exampleJordanNilpotent3) ?_
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hAe₁ : toEuclideanCLM (𝕜 := ℂ) exampleJordanNilpotent3 e₁ = EuclideanSpace.single 0 1 := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [e₁, exampleJordanNilpotent3, EuclideanSpace.single, Pi.single_apply, mulVec, dotProduct]
  have hle := (toEuclideanCLM (𝕜 := ℂ) exampleJordanNilpotent3).le_opNorm e₁
  rw [l2_opNorm_toEuclideanCLM, he₁, mul_one, hAe₁] at hle; simpa using hle

private lemma exampleJordanNilpotent3_pow_three : exampleJordanNilpotent3 ^ 3 = 0 := by
  have h3 : exampleJordanNilpotent3 ^ 3 =
      exampleJordanNilpotent3 * (exampleJordanNilpotent3 * exampleJordanNilpotent3) := by
    simp [pow_succ, Matrix.mul_assoc]
  rw [h3]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [exampleJordanNilpotent3, Matrix.mul_apply, Fin.sum_univ_three]

/-- `exampleJordanNilpotent3` is hypocontractive. -/
theorem isHypocontractive_exampleJordanNilpotent3 :
    IsHypocontractive exampleJordanNilpotent3 := by
  have hcontr : IsContractive (exampleJordanNilpotent3 ^ 3) := by
    rw [isContractive_iff_l2_opNorm_lt_one, exampleJordanNilpotent3_pow_three, norm_zero]
    exact zero_lt_one
  exact (isHypocontractive_and_index_le_of_isContractive_pow
    isSemiContractive_exampleJordanNilpotent3 (by omega) hcontr).1

/-- `hypocontractivityIndex exampleJordanNilpotent3 = 2`. -/
theorem hypocontractivityIndex_exampleJordanNilpotent3 :
    hypocontractivityIndex exampleJordanNilpotent3 = 2 := by
  have hpd2 : (hypocontractivityGram exampleJordanNilpotent3 2).PosDef := by
    rw [posDef_hypocontractivityGram_iff_isContractive_pow, isContractive_iff_l2_opNorm_lt_one,
      exampleJordanNilpotent3_pow_three, norm_zero]; exact zero_lt_one
  rw [hypocontractivityIndex_eq_iff ⟨2, hpd2⟩]
  refine ⟨hpd2, fun j hj hpos ↦ ?_⟩
  have hv : ∀ k ≤ 1, (1 - exampleJordanNilpotent3ᴴ * exampleJordanNilpotent3) *ᵥ
      ((exampleJordanNilpotent3 ^ k) *ᵥ (![0, 0, 1] : Fin 3 → ℂ)) = 0 := by
    rw [one_sub_conjTranspose_mul_exampleJordanNilpotent3]; intro k hk; interval_cases k
    · ext i; fin_cases i <;> simp [mulVec_diagonal]
    · ext i; fin_cases i <;>
        simp [pow_one, exampleJordanNilpotent3, mulVec, dotProduct, Fin.sum_univ_three]
  have h0 := (posDef_hypocontractivityGram_iff_forall_pow
    isSemiContractive_exampleJordanNilpotent3 j).mp hpos ![0, 0, 1] fun k hk ↦ hv k (by omega)
  exact one_ne_zero (congrFun h0 2)

/-- `exampleScaledShiftMatrix = (2 : ℂ) • exampleJordanNilpotent3` is not semi-contractive. -/
theorem not_isSemiContractive_exampleScaledShiftMatrix :
    ¬ IsSemiContractive exampleScaledShiftMatrix := by
  rw [isSemiContractive_iff_l2_opNorm_le_one, exampleScaledShiftMatrix, norm_smul,
    norm_exampleJordanNilpotent3]; norm_num

/-- `scaledHypocontractivityIndex exampleScaledShiftMatrix = 2`. -/
theorem scaledHypocontractivityIndex_exampleScaledShiftMatrix :
    scaledHypocontractivityIndex exampleScaledShiftMatrix = 2 := by
  have hmax : maxSingularValue exampleScaledShiftMatrix = 2 := by
    rw [maxSingularValue_eq_l2_opNorm, exampleScaledShiftMatrix, norm_smul,
      norm_exampleJordanNilpotent3]; norm_num
  have hsc : scaledMatrix exampleScaledShiftMatrix = exampleJordanNilpotent3 := by
    rw [scaledMatrix_def, hmax, exampleScaledShiftMatrix, smul_smul]; norm_num
  rw [scaledHypocontractivityIndex_def, hsc, hypocontractivityIndex_exampleJordanNilpotent3]

/-- Explicit inverse Cayley transform of `exampleScaledShiftMatrix`. -/
theorem invCayleyTransformMatrix_exampleScaledShiftMatrix :
    invCayleyTransformMatrix exampleScaledShiftMatrix =
      Matrix.of ![![-1, 4, -8], ![0, -1, 4], ![0, 0, -1]] := by
  let N : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, -2, 4], ![0, 1, -2], ![0, 0, 1]]
  have hinv : (exampleScaledShiftMatrix + 1)⁻¹ = N := (nonsing_inv_eq_of_mul_eq_one <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, exampleScaledShiftMatrix, exampleJordanNilpotent3, Matrix.mul_apply,
        Fin.sum_univ_three]; norm_num).2
  rw [invCayleyTransformMatrix_def, hinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [N, exampleScaledShiftMatrix, exampleJordanNilpotent3, Matrix.mul_apply,
      Fin.sum_univ_three] <;> norm_num

private lemma selfAdjointPart_invCayley_example :
    (selfAdjointPart ℝ (invCayleyTransformMatrix exampleScaledShiftMatrix) :
      Matrix (Fin 3) (Fin 3) ℂ) = Matrix.of ![![-1, 2, -4], ![2, -1, 2], ![-4, 2, -1]] := by
  rw [invCayleyTransformMatrix_exampleScaledShiftMatrix,
    selfAdjointPart_eq_half_smul_add_conjTranspose, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma selfAdjointPart_neg_invCayley_example :
    (selfAdjointPart ℝ (-invCayleyTransformMatrix exampleScaledShiftMatrix) :
      Matrix (Fin 3) (Fin 3) ℂ) = Matrix.of ![![1, -2, 4], ![-2, 1, -2], ![4, -2, 1]] := by
  rw [map_neg, AddSubgroup.coe_neg, selfAdjointPart_invCayley_example]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma minEigenvalue_selfAdjointPart_neg_invCayley_example :
    (isHermitian_selfAdjointPart (-invCayleyTransformMatrix exampleScaledShiftMatrix)).minEigenvalue
      = -3 := by
  let B := -invCayleyTransformMatrix exampleScaledShiftMatrix
  let u : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 0, -1]
  have hu_sq : ‖u‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [u, Fin.sum_univ_three]; norm_num
  have hre : RCLike.re ⟪u, (selfAdjointPart ℝ B : Matrix (Fin 3) (Fin 3) ℂ).toEuclideanLin u⟫_ℂ =
      (-3) * ‖u‖ ^ 2 := by
    rw [show B = -invCayleyTransformMatrix exampleScaledShiftMatrix from rfl,
      selfAdjointPart_neg_invCayley_example, hu_sq]
    change Complex.re ⟪u, _⟫_ℂ = _
    simp [u, EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin, toLpLin_apply, dotProduct,
      Fin.sum_univ_three]; norm_num
  refine minEigenvalue_eq_of_re_inner_and_posSemidef (isHermitian_selfAdjointPart B)
    (by rw [hu_sq]; positivity) hre ?_
  have hM_eq : (selfAdjointPart ℝ B : Matrix (Fin 3) (Fin 3) ℂ) -
      ((-3 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
        Matrix.of ![![4, -2, 4], ![-2, 4, -2], ![4, -2, 4]] := by
    rw [show B = -invCayleyTransformMatrix exampleScaledShiftMatrix from rfl,
      selfAdjointPart_neg_invCayley_example]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [hM_eq, posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ (Matrix.of ![![4, -2, 4], ![-2, 4, -2], ![4, -2, 4]] *ᵥ x) =
      (((‖(2 : ℂ) * (x 0 + x 2) - x 1‖ ^ 2 + 3 * ‖x 1‖ ^ 2 : ℝ) : ℂ)) := by
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_norm_sq]
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  rw [hquad]
  exact RCLike.ofReal_nonneg.mpr
    (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))

/-- `shiftedHypocoercivityIndex (-invCayleyTransformMatrix exampleScaledShiftMatrix) = 1`. -/
theorem shiftedHypocoercivityIndex_neg_invCayley_exampleScaledShiftMatrix :
    shiftedHypocoercivityIndex (-invCayleyTransformMatrix exampleScaledShiftMatrix) = 1 := by
  let B := -invCayleyTransformMatrix exampleScaledShiftMatrix
  have hacc := isAccretive_shiftedMatrix B
  have hSH : (selfAdjointPart ℝ (shiftedMatrix B) : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.of ![![4, -2, 4], ![-2, 4, -2], ![4, -2, 4]] := by
    rw [selfAdjointPart_shiftedMatrix, minEigenvalue_selfAdjointPart_neg_invCayley_example,
      show B = -invCayleyTransformMatrix exampleScaledShiftMatrix from rfl,
      selfAdjointPart_neg_invCayley_example]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hSS : (skewAdjointPart ℝ (shiftedMatrix B) : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.of ![![0, -2, 4], ![2, 0, -2], ![-4, 2, 0]] := by
    rw [skewAdjointPart_shiftedMatrix,
      show B = -invCayleyTransformMatrix exampleScaledShiftMatrix from rfl,
      invCayleyTransformMatrix_exampleScaledShiftMatrix,
      skewAdjointPart_eq_half_smul_sub_conjTranspose, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hker_M (x : Fin 3 → ℂ)
      (hx : Matrix.of ![![4, -2, 4], ![-2, 4, -2], ![4, -2, 4]] *ᵥ x = 0) :
      x 1 = 0 ∧ x 2 = -x 0 := by
    have c0 := congrFun hx 0; have c1 := congrFun hx 1
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at c0 c1
    have hx1 : x 1 = 0 := by linear_combination (1 / 6 : ℂ) * c0 + (2 / 6 : ℂ) * c1
    exact ⟨hx1, by rw [hx1] at c0; linear_combination (1 / 4 : ℂ) * c0⟩
  have hpd1 : (hypocoercivityGram (shiftedMatrix B) 1).PosDef := by
    rw [posDef_hypocoercivityGram_iff_forall_skewAdjointPart hacc, hSH, hSS]
    intro v hv
    have hv0_ker := hv 0 (by omega); rw [pow_zero, one_mulVec] at hv0_ker
    have hv1_ker := hv 1 (by omega); rw [pow_one] at hv1_ker
    obtain ⟨hv1, hv2⟩ := hker_M v hv0_ker
    obtain ⟨hw1, _⟩ := hker_M _ hv1_ker
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hv1, hv2] at hw1
    have hv0 : v 0 = 0 := by linear_combination (1 / 4 : ℂ) * hw1
    ext i; fin_cases i <;> simp [hv0, hv1, hv2]
  rw [shiftedHypocoercivityIndex_def, hypocoercivityIndex_eq_iff ⟨1, hpd1⟩]
  refine ⟨hpd1, fun j hj hpos ↦ ?_⟩; interval_cases j
  have h0 := (posDef_hypocoercivityGram_iff_forall_skewAdjointPart hacc 0).mp hpos ![1, 0, -1]
    fun k hk ↦ by
      interval_cases k; rw [hSH]
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  exact one_ne_zero (congrFun h0 0)

private lemma minEigenvalue_selfAdjointPart_invCayley_example :
    (isHermitian_selfAdjointPart (invCayleyTransformMatrix exampleScaledShiftMatrix)).minEigenvalue
      = -3 - 2 * Real.sqrt 3 := by
  let Ac := invCayleyTransformMatrix exampleScaledShiftMatrix
  let s3 : ℝ := Real.sqrt 3
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  let u : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, ((1 - s3 : ℝ) : ℂ), 1]
  have hu_sq : ‖u‖ ^ 2 = 6 - 2 * s3 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [u, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      norm_one, one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [hs3_sq]
  have hu_pos : 0 < ‖u‖ ^ 2 := by
    have hs3_lt : s3 < 2 := by nlinarith [hs3_sq, Real.sqrt_nonneg 3]
    linarith [hu_sq]
  have hre : RCLike.re ⟪u, (selfAdjointPart ℝ Ac : Matrix (Fin 3) (Fin 3) ℂ).toEuclideanLin u⟫_ℂ =
      (-3 - 2 * s3) * ‖u‖ ^ 2 := by
    rw [show Ac = invCayleyTransformMatrix exampleScaledShiftMatrix from rfl,
      selfAdjointPart_invCayley_example, hu_sq]
    change Complex.re ⟪u, _⟫_ℂ = _
    simp [u, EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin, toLpLin_apply, dotProduct,
      Fin.sum_univ_three]; nlinarith [hs3_sq]
  refine minEigenvalue_eq_of_re_inner_and_posSemidef (isHermitian_selfAdjointPart Ac) hu_pos hre ?_
  let d : ℂ := ((2 + 2 * s3 : ℝ) : ℂ)
  have hM_eq : (selfAdjointPart ℝ Ac : Matrix (Fin 3) (Fin 3) ℂ) -
      ((-3 - 2 * s3 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
        Matrix.of ![![d, 2, -4], ![2, d, 2], ![-4, 2, d]] := by
    rw [show Ac = invCayleyTransformMatrix exampleScaledShiftMatrix from rfl,
      selfAdjointPart_invCayley_example]
    ext i j; fin_cases i <;> fin_cases j <;> simp [d] <;> ring
  rw [hM_eq, posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [d], fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ (Matrix.of ![![d, 2, -4], ![2, d, 2], ![-4, 2, d]] *ᵥ x) =
      ((((3 + s3) * ‖x 0 - x 2‖ ^ 2 +
        (s3 - 1) * ‖x 0 + x 2 + ((1 + s3 : ℝ) : ℂ) * x 1‖ ^ 2 : ℝ) : ℂ)) := by
    simp only [d, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.star_apply,
      Complex.star_def, ← Complex.normSq_eq_norm_sq]
    apply Complex.ext
    · simp [Complex.normSq_apply]
      ring_nf; rw [show s3 ^ 3 = s3 * s3 ^ 2 by ring, hs3_sq]; ring
    · simp; ring
  have hs3_gt : 1 < s3 := by nlinarith [hs3_sq, Real.sqrt_nonneg 3]
  have hw1 : 0 ≤ 3 + s3 := by linarith
  have hw2 : 0 ≤ s3 - 1 := by linarith
  rw [hquad]
  exact RCLike.ofReal_nonneg.mpr
    (add_nonneg (mul_nonneg hw1 (sq_nonneg _)) (mul_nonneg hw2 (sq_nonneg _)))

/-- `shiftedHypocoercivityIndex (invCayleyTransformMatrix exampleScaledShiftMatrix) = 1`. -/
theorem shiftedHypocoercivityIndex_invCayley_exampleScaledShiftMatrix :
    shiftedHypocoercivityIndex (invCayleyTransformMatrix exampleScaledShiftMatrix) = 1 := by
  let Ac := invCayleyTransformMatrix exampleScaledShiftMatrix
  let s3 : ℝ := Real.sqrt 3
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hs3_gt : 1 < s3 := by nlinarith [hs3_sq, Real.sqrt_nonneg 3]
  let d : ℂ := ((2 + 2 * s3 : ℝ) : ℂ)
  have hacc := isAccretive_shiftedMatrix Ac
  have hSH : (selfAdjointPart ℝ (shiftedMatrix Ac) : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.of ![![d, 2, -4], ![2, d, 2], ![-4, 2, d]] := by
    rw [selfAdjointPart_shiftedMatrix, minEigenvalue_selfAdjointPart_invCayley_example,
      show Ac = invCayleyTransformMatrix exampleScaledShiftMatrix from rfl,
      selfAdjointPart_invCayley_example]
    ext i j; fin_cases i <;> fin_cases j <;> simp [d, s3] <;> ring
  have hSS : (skewAdjointPart ℝ (shiftedMatrix Ac) : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.of ![![0, 2, -4], ![-2, 0, 2], ![4, -2, 0]] := by
    rw [skewAdjointPart_shiftedMatrix,
      show Ac = invCayleyTransformMatrix exampleScaledShiftMatrix from rfl,
      invCayleyTransformMatrix_exampleScaledShiftMatrix,
      skewAdjointPart_eq_half_smul_sub_conjTranspose, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hker_M (x : Fin 3 → ℂ) (hx : Matrix.of ![![d, 2, -4], ![2, d, 2], ![-4, 2, d]] *ᵥ x = 0) :
      x 2 = x 0 ∧ (d - 4) * x 0 + 2 * x 1 = 0 := by
    have c0 := congrFun hx 0; have c2 := congrFun hx 2
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at c0 c2
    have hdiff : (d + 4) * (x 0 - x 2) = 0 := by linear_combination c0 - c2
    have hd4_ne : d + 4 ≠ 0 := by
      rw [show d + 4 = ((6 + 2 * s3 : ℝ) : ℂ) by simp [d]; ring, Complex.ofReal_ne_zero]; linarith
    have hx02 : x 2 = x 0 := (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hd4_ne)).symm
    exact ⟨hx02, by rw [hx02] at c0; linear_combination c0⟩
  have hpd1 : (hypocoercivityGram (shiftedMatrix Ac) 1).PosDef := by
    rw [posDef_hypocoercivityGram_iff_forall_skewAdjointPart hacc, hSH, hSS]
    intro v hv
    have hv0_ker := hv 0 (by omega); rw [pow_zero, one_mulVec] at hv0_ker
    have hv1_ker := hv 1 (by omega); rw [pow_one] at hv1_ker
    obtain ⟨hv2, hv01⟩ := hker_M v hv0_ker
    obtain ⟨hw2, _⟩ := hker_M _ hv1_ker
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hv2] at hw2
    have hv1_eq : v 1 = 2 * v 0 := by linear_combination -(1 / 4 : ℂ) * hw2
    rw [hv1_eq] at hv01
    have hd_v0 : d * v 0 = 0 := by linear_combination hv01
    have hv0 : v 0 = 0 :=
      (mul_eq_zero.mp hd_v0).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith))
    ext i; fin_cases i <;> simp [hv0, hv1_eq, hv2]
  rw [shiftedHypocoercivityIndex_def, hypocoercivityIndex_eq_iff ⟨1, hpd1⟩]
  refine ⟨hpd1, fun j hj hpos ↦ ?_⟩; interval_cases j
  let u_neg : Fin 3 → ℂ := ![1, ((1 - s3 : ℝ) : ℂ), 1]
  have hs3_c : ((s3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast hs3_sq
  have h0 := (posDef_hypocoercivityGram_iff_forall_skewAdjointPart hacc 0).mp hpos u_neg
    fun k hk ↦ by
      interval_cases k; rw [hSH]; ext i
      fin_cases i <;> simp [u_neg, d, mulVec, dotProduct, Fin.sum_univ_three]
      · ring
      · linear_combination -2 * hs3_c
      · ring
  exact one_ne_zero (congrFun h0 0)

/-- Separation between `scaledHypocontractivityIndex` and `shiftedHypocoercivityIndex` under the
inverse Cayley transformation on `exampleScaledShiftMatrix`. -/
theorem scaledHypocontractivityIndex_ne_shiftedHypocoercivityIndex_example :
    scaledHypocontractivityIndex exampleScaledShiftMatrix ≠
      shiftedHypocoercivityIndex (-invCayleyTransformMatrix exampleScaledShiftMatrix) := by
  rw [scaledHypocontractivityIndex_exampleScaledShiftMatrix,
    shiftedHypocoercivityIndex_neg_invCayley_exampleScaledShiftMatrix]; decide

/-- Full summary of the `3 × 3` Jordan shift counterexample showing that the inverse Cayley
transformation does not equate `scaledHypocontractivityIndex` with `shiftedHypocoercivityIndex`. -/
theorem example_not_shift :
    IsSemiContractive exampleJordanNilpotent3 ∧
      IsHypocontractive exampleJordanNilpotent3 ∧
      hypocontractivityIndex exampleJordanNilpotent3 = 2 ∧
      ¬ IsSemiContractive exampleScaledShiftMatrix ∧
      scaledHypocontractivityIndex exampleScaledShiftMatrix = 2 ∧
      invCayleyTransformMatrix exampleScaledShiftMatrix =
        Matrix.of ![![-1, 4, -8], ![0, -1, 4], ![0, 0, -1]] ∧
      shiftedHypocoercivityIndex (-invCayleyTransformMatrix exampleScaledShiftMatrix) = 1 ∧
      shiftedHypocoercivityIndex (invCayleyTransformMatrix exampleScaledShiftMatrix) = 1 ∧
      scaledHypocontractivityIndex exampleScaledShiftMatrix ≠
        shiftedHypocoercivityIndex (-invCayleyTransformMatrix exampleScaledShiftMatrix) :=
  ⟨isSemiContractive_exampleJordanNilpotent3, isHypocontractive_exampleJordanNilpotent3,
   hypocontractivityIndex_exampleJordanNilpotent3, not_isSemiContractive_exampleScaledShiftMatrix,
   scaledHypocontractivityIndex_exampleScaledShiftMatrix,
   invCayleyTransformMatrix_exampleScaledShiftMatrix,
   shiftedHypocoercivityIndex_neg_invCayley_exampleScaledShiftMatrix,
   shiftedHypocoercivityIndex_invCayley_exampleScaledShiftMatrix,
   scaledHypocontractivityIndex_ne_shiftedHypocoercivityIndex_example⟩

end CayleyExamples

/-! ### 2. Lyapunov Equation Equivalence and Scaled Cayley Power-Norm Bounds -/

section LyapunovAndScaledCayley
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Equivalence between continuous-time and discrete-time Lyapunov equations under the Cayley
transformation `Ad = cayleyTransformMatrix Ac` for Lyapunov-stable `Ac`: with
`Qd = (2 : ℂ) • ((1 - Acᴴ)⁻¹ * Qc * (1 - Ac)⁻¹)`, `Qc` is positive semidefinite iff `Qd` is
positive semidefinite, and `P` is a positive-definite solution of `Acᴴ * P + P * Ac = -Qc` with
`Qc.PosSemidef` iff `P` is a positive-definite solution of `Adᴴ * P * Ad - P = -Qd` with
`Qd.PosSemidef`. -/
theorem lem_lyapdc {Ac : Matrix n n ℂ} (hStab : IsLyapunovStableODE Ac)
    (P Qc : Matrix n n ℂ) :
    let Ad := cayleyTransformMatrix Ac
    let Qd := (2 : ℂ) • ((1 - Acᴴ)⁻¹ * Qc * (1 - Ac)⁻¹)
    (Qc.PosSemidef ↔ Qd.PosSemidef) ∧
      ((P.PosDef ∧ Qc.PosSemidef ∧ Acᴴ * P + P * Ac = -Qc) ↔
        (P.PosDef ∧ Qd.PosSemidef ∧ Adᴴ * P * Ad - P = -Qd)) := by
  intro Ad Qd
  have hU : IsUnit (1 - Ac) := isUnit_one_sub_of_isLyapunovStableODE hStab
  have hd : IsUnit (1 - Ac).det := (isUnit_iff_isUnit_det _).mp hU
  have hdH : IsUnit (1 - Acᴴ).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_sub_conjTranspose_of_isLyapunovStableODE hStab)
  have hHc : (1 - Ac)ᴴ = 1 - Acᴴ := by rw [conjTranspose_sub, conjTranspose_one]
  have hinvHc : ((1 - Ac)⁻¹)ᴴ = (1 - Acᴴ)⁻¹ := by rw [conjTranspose_nonsing_inv, hHc]
  have hQc_recover : Qc = (2⁻¹ : ℝ) • ((1 - Ac)ᴴ * Qd * (1 - Ac)) := by
    dsimp only [Qd]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), hHc, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← Matrix.mul_assoc (1 - Acᴴ), ← Matrix.mul_assoc (1 - Acᴴ), mul_nonsing_inv _ hdH,
      Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one]; norm_num
  have hpsd_iff : Qc.PosSemidef ↔ Qd.PosSemidef := by
    refine ⟨fun hQc ↦ ?_, fun hQd ↦ ?_⟩
    · have hQd_real : Qd = (2 : ℝ) • (((1 - Ac)⁻¹)ᴴ * Qc * (1 - Ac)⁻¹) := by
        dsimp only [Qd]; rw [RCLike.real_smul_eq_coe_smul (K := ℂ), hinvHc]; rfl
      rw [hQd_real]
      exact (hQc.conjTranspose_mul_mul_same (1 - Ac)⁻¹).smul (zero_le_two : (0 : ℝ) ≤ 2)
    · rw [hQc_recover]
      exact (hQd.conjTranspose_mul_mul_same (1 - Ac)).smul (by positivity : (0 : ℝ) ≤ 2⁻¹)
  have hlyap_alg : Adᴴ * P * Ad - P =
      (2 : ℂ) • ((1 - Acᴴ)⁻¹ * (Acᴴ * P + P * Ac) * (1 - Ac)⁻¹) := by
    have hAdP : Adᴴ * P * Ad =
        (1 - Acᴴ)⁻¹ * ((1 + Acᴴ) * P * (1 + Ac)) * (1 - Ac)⁻¹ := by
      dsimp only [Ad]
      rw [cayleyTransformMatrix_def, conjTranspose_mul, conjTranspose_nonsing_inv, hHc,
        conjTranspose_add, conjTranspose_one]; simp only [Matrix.mul_assoc]
    have hP_wrap : P = (1 - Acᴴ)⁻¹ * ((1 - Acᴴ) * P * (1 - Ac)) * (1 - Ac)⁻¹ := by
      calc P = ((1 - Acᴴ)⁻¹ * (1 - Acᴴ)) * P * ((1 - Ac) * (1 - Ac)⁻¹) := by
              rw [nonsing_inv_mul _ hdH, mul_nonsing_inv _ hd, Matrix.one_mul, Matrix.mul_one]
        _ = (1 - Acᴴ)⁻¹ * ((1 - Acᴴ) * P * (1 - Ac)) * (1 - Ac)⁻¹ := by simp only [Matrix.mul_assoc]
    have hmid : (1 + Acᴴ) * P * (1 + Ac) - (1 - Acᴴ) * P * (1 - Ac) =
        (2 : ℂ) • (Acᴴ * P + P * Ac) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, smul_add, two_smul]; abel
    calc Adᴴ * P * Ad - P
        = (1 - Acᴴ)⁻¹ * ((1 + Acᴴ) * P * (1 + Ac)) * (1 - Ac)⁻¹ -
            (1 - Acᴴ)⁻¹ * ((1 - Acᴴ) * P * (1 - Ac)) * (1 - Ac)⁻¹ := by
              rw [hAdP]; conv_lhs => rhs; rw [hP_wrap]
      _ = (2 : ℂ) • ((1 - Acᴴ)⁻¹ * (Acᴴ * P + P * Ac) * (1 - Ac)⁻¹) := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub, hmid, Matrix.mul_smul, Matrix.smul_mul]
  have heq_iff : Acᴴ * P + P * Ac = -Qc ↔ Adᴴ * P * Ad - P = -Qd := by
    refine ⟨fun h ↦ by rw [hlyap_alg, h, Matrix.mul_neg, Matrix.neg_mul, smul_neg], fun h ↦ ?_⟩
    rw [hlyap_alg] at h
    have hunwrap (X : Matrix n n ℂ) :
        (2⁻¹ : ℂ) • ((1 - Acᴴ) * ((2 : ℂ) • ((1 - Acᴴ)⁻¹ * X * (1 - Ac)⁻¹)) * (1 - Ac)) = X := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Matrix.mul_assoc (1 - Acᴴ),
        ← Matrix.mul_assoc (1 - Acᴴ), mul_nonsing_inv _ hdH, Matrix.one_mul, Matrix.mul_assoc,
        nonsing_inv_mul _ hd, Matrix.mul_one]; norm_num
    have hQd_neg : -Qd = (2 : ℂ) • ((1 - Acᴴ)⁻¹ * (-Qc) * (1 - Ac)⁻¹) := by
      dsimp only [Qd]; rw [Matrix.mul_neg, Matrix.neg_mul, smul_neg]
    rw [hQd_neg] at h
    have hcongr := congrArg (fun M ↦ (2⁻¹ : ℂ) • ((1 - Acᴴ) * M * (1 - Ac))) h
    simpa only [hunwrap] using hcongr
  exact ⟨hpsd_iff, and_congr_right fun _ ↦ and_congr hpsd_iff heq_iff⟩

/-- Scaled Cayley transformation properties: for semi-dissipative and negative hypocoercive `Ac` and
every `t > 0`, `scaledCayleyTransformMatrix Ac t` is semi-contractive and hypocontractive with
`hypocontractivityIndex (scaledCayleyTransformMatrix Ac t) = hypocoercivityIndex (-Ac)`, unit
operator norm on powers `1, ..., hypocoercivityIndex (-Ac)`, and strictly contractive `(m + 1)`-st
power. -/
theorem cor_sc_cayley {Ac : Matrix n n ℂ} (hSD : IsSemiDissipative Ac)
    (hNHC : IsNegHypocoercive Ac) {t : ℝ} (ht : 0 < t) :
    let Ad_t := scaledCayleyTransformMatrix Ac t
    let mDHC := hypocoercivityIndex (-Ac)
    IsSemiContractive Ad_t ∧
      IsHypocontractive Ad_t ∧
      hypocontractivityIndex Ad_t = mDHC ∧
      (∀ j ∈ Finset.Icc 1 mDHC, ‖Ad_t ^ j‖ = 1) ∧
      ‖Ad_t ^ (mDHC + 1)‖ < 1 := by
  intro Ad_t mDHC
  have hs : 0 < t / 2 := half_pos ht
  have hsmul : (((t / 2 : ℝ) : ℂ) • Ac) = (t / 2) • Ac :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) (t / 2) Ac).symm
  have hinv_Ac := pos_smul_invariance hs Ac
  have hinv_neg := pos_smul_invariance hs (-Ac)
  have hSD_s : IsSemiDissipative (((t / 2 : ℝ) : ℂ) • Ac) := hsmul ▸ hinv_Ac.2.1.mpr hSD
  have hNHC_s : IsNegHypocoercive (((t / 2 : ℝ) : ℂ) • Ac) := by
    rw [hsmul, isNegHypocoercive_iff_neg_isHypocoercive, ← smul_neg]
    exact hinv_neg.2.2.1.mpr (isNegHypocoercive_iff_neg_isHypocoercive.mp hNHC)
  have hSC : IsSemiContractive Ad_t := hSD_s.isSemiContractive_cayleyTransformMatrix
  have hHC : IsHypocontractive Ad_t := hNHC_s.isHypocontractive_cayleyTransformMatrix
  have hIdx : hypocontractivityIndex Ad_t = mDHC := by
    rw [show Ad_t = cayleyTransformMatrix (((t / 2 : ℝ) : ℂ) • Ac) from rfl,
      (thm_cayley_i hSD_s hNHC_s).2.2, hsmul, ← smul_neg,
      hinv_neg.2.2.2.2 (isSemiDissipative_iff_neg_isAccretive.mp hSD)]
  obtain ⟨hpow1, hpow_lt⟩ := (ds_a_semi_contractive_power_bounds hSC hHC mDHC).mp hIdx
  exact ⟨hSC, hHC, hIdx, hpow1, hpow_lt⟩

end LyapunovAndScaledCayley

end Papers.arxiv_2204_13033

end
