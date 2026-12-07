module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Halil Gümüş, Hamid Reza Moradi, and
   Mohammad Sababheh, "Operator inequalities via accretive transforms", arXiv:2204.07618 (v2),
   https://arxiv.org/abs/2204.07618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.Basic
public import PaperLib.Analysis.InnerProductSpace.CowenDouglas
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Papers.arxiv_2204_07618.OperatorInequalities

import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

/-!
# Numerical Radius Inequalities via Accretive Transforms

This module formalizes Section 3 of Gümüş, Moradi, and Sababheh,
*Operator inequalities via accretive transforms* (`arXiv:2204.07618v2`):
numerical radius bounds derived from the accretivity of $C_{M,m}$, including refinements of the
equivalence $\frac{1}{2}\|A\| \le \omega(A) \le \|A\|$, Cartesian real/imaginary part geometric
mean bounds, Kittaneh's $|A|^2 + |A^*|^2$ lower bound, submultiplicative numerical radius bounds,
and Fong–Holbrook commutator/anti-commutator refinements.

## Main declarations

- `Papers.arxiv_2204_07618.opNorm_le_kantorovich_opNorm_realPart`,
  `Papers.arxiv_2204_07618.opNorm_sub_opNorm_realPart_le`,
  `Papers.arxiv_2204_07618.numericalRadius_le_kantorovich_opNorm_realPart`,
  `Papers.arxiv_2204_07618.numericalRadius_sub_opNorm_realPart_le`,
  `Papers.arxiv_2204_07618.opNorm_le_kantorovich_numericalRadius`,
  `Papers.arxiv_2204_07618.opNorm_sub_numericalRadius_le`,
  `Papers.arxiv_2204_07618.remark_3_1_improvement`: Remark 3.1 inequalities and $2 \times 2$
  numerical witness.
- `Papers.arxiv_2204_07618.norm_inner_apply_self_le_sqrt_modulus`: Halmos's mixed Schwarz
  inequality $|\langle Ax, x \rangle| \le \sqrt{\langle |A|x, x \rangle \langle |A^*|x, x \rangle}$.
- `Papers.arxiv_2204_07618.numericalRadius_le_kantorovich_sqrt_realPart_imaginaryPart`:
  Theorem 3.1.
- `Papers.arxiv_2204_07618.kantorovich_norm_modulus_sq_add_le_numericalRadius_sq`,
  `Papers.arxiv_2204_07618.remark_3_2_improvement_iff`,
  `Papers.arxiv_2204_07618.remark_3_2_improvement_iff_ratio`,
  `Papers.arxiv_2204_07618.remark_3_2_func_properties`: Theorem 3.2 and Remark 3.2.
- `Papers.arxiv_2204_07618.numericalRadius_comp_le`,
  `Papers.arxiv_2204_07618.remark_3_3_improvement_iff`: Corollary 3.1 and Remark 3.3.
- `Papers.arxiv_2204_07618.numericalRadius_comp_sub_comp_adjoint_le`: Fong–Holbrook inequality
  $\omega(XB - BX^*) \le 2\|X\|\omega(B)$.
- `Papers.arxiv_2204_07618.numericalRadius_sub_comp_adjoint_le`,
  `Papers.arxiv_2204_07618.numericalRadius_add_comp_adjoint_le`: Theorem 3.3(i)–(ii).
- `Papers.arxiv_2204_07618.example_3_1_improvement`: concrete $2 \times 2$ witness for
  Example 3.1.
- `Papers.arxiv_2204_07618.numericalRadius_comp_add_half_abs_diff_le`: Corollary 3.2.

## Source correspondence

- `main.tex` (Section 3):
  - Remark 3.1:
    `opNorm_le_kantorovich_opNorm_realPart`, `opNorm_sub_opNorm_realPart_le`,
    `numericalRadius_le_kantorovich_opNorm_realPart`, `numericalRadius_sub_opNorm_realPart_le`,
    `opNorm_le_kantorovich_numericalRadius`, `opNorm_sub_numericalRadius_le`,
    `remark_3_1_ratio_gt_half`, `remark3_1Matrix`, `remark_3_1_improvement`.
  - Theorem 3.1: `norm_inner_apply_self_le_sqrt_modulus`,
    `numericalRadius_le_kantorovich_sqrt_realPart_imaginaryPart`.
  -  (Theorem 3.2) and  (Remark 3.2):
    `kantorovich_norm_modulus_sq_add_le_numericalRadius_sq`, `remark_3_2_improvement_iff`,
    `remark_3_2_improvement_iff_ratio`, `remark_3_2_func_properties`.
  -  (Corollary 3.1) and Remark 3.3: `numericalRadius_comp_le`,
    `remark_3_3_improvement_iff`.
  -  (Theorem 3.3): `numericalRadius_comp_sub_comp_adjoint_le`,
    `numericalRadius_sub_comp_adjoint_le`, `numericalRadius_add_comp_adjoint_le`.
  - Example 3.1: `example3_1Matrix`, `example_3_1_improvement`.
  - Corollary 3.2: `numericalRadius_comp_add_half_abs_diff_le`.

## Formalization Notes

- In Theorem 3.3(ii) and Corollary 3.2, the paper prints `B^* A` instead of `B A^*`
  (substituting `i A` for `A` in `A B - B A^*` produces `(i A) B - B (i A)^* = i (A B + B A^*)`).
  Replacing `B^* A` with `B A^*` restores validity in full generality (see
  `## Formalization Notes` in `Papers/arxiv_2204_07618/README.md` and
  `Papers/arxiv_2204_07618/Counterexamples.lean`).
-/

public section

open scoped InnerProduct InnerProductSpace ComplexStarModule

namespace Papers.arxiv_2204_07618

open ContinuousLinearMap

section Remark3_1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Remark 3.1, norm bound 1**: for `m, M > 0`, if `C_{M,m}(A)` is accretive, then
`‖A‖ ≤ ((M + m) / (2 * √(M * m))) * ‖ℜ A‖`. -/
theorem opNorm_le_kantorovich_opNorm_realPart {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m A)) :
    ‖A‖ ≤ ((M + m) / (2 * √(M * m))) * ‖(ℜ A : H →L[ℂ] H)‖ := by
  have h1 : A.modulus ≤ ((M + m) / (2 * √(M * m))) • (ℜ A : H →L[ℂ] H) :=
    modulus_le_kantorovich_realPart hm hM hC
  have hc_nn : 0 ≤ (M + m) / (2 * √(M * m)) := by positivity
  have hnorm := norm_le_norm_of_nonneg_le A.modulus_nonneg h1
  rwa [A.norm_modulus, norm_smul, Real.norm_of_nonneg hc_nn] at hnorm

/-- **Remark 3.1, norm difference bound**: for `m, M > 0`, if `C_{M,m}(A)` is accretive, then
`‖A‖ - ‖ℜ A‖ ≤ ((√M - √m)^2 / (M + m)) * ‖A‖`. -/
theorem opNorm_sub_opNorm_realPart_le {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m A)) :
    ‖A‖ - ‖(ℜ A : H →L[ℂ] H)‖ ≤ ((√M - √m) ^ 2 / (M + m)) * ‖A‖ := by
  have h1 := opNorm_le_kantorovich_opNorm_realPart hm hM hC
  have hα_pos : 0 < (M + m) / (2 * √(M * m)) := by positivity
  have hre_ge : (2 * √(M * m) / (M + m)) * ‖A‖ ≤ ‖(ℜ A : H →L[ℂ] H)‖ := by
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul, inv_div] at hmul
    exact hmul
  have hcoeff_eq : 1 - 2 * √(M * m) / (M + m) = (√M - √m) ^ 2 / (M + m) := by
    have hne : M + m ≠ 0 := by positivity
    rw [Real.sqrt_mul hM.le]
    field_simp
    nlinarith [Real.sq_sqrt hM.le, Real.sq_sqrt hm.le]
  calc ‖A‖ - ‖(ℜ A : H →L[ℂ] H)‖
      ≤ ‖A‖ - (2 * √(M * m) / (M + m)) * ‖A‖ := by linarith
    _ = (1 - 2 * √(M * m) / (M + m)) * ‖A‖ := by ring
    _ = ((√M - √m) ^ 2 / (M + m)) * ‖A‖ := by rw [hcoeff_eq]

/-- **Equation (3.3), part 1**: for `m, M > 0`, if `C_{M,m}(A)` is accretive,
then `ω(A) ≤ ((M + m) / (2 * √(M * m))) * ‖ℜ A‖`. -/
theorem numericalRadius_le_kantorovich_opNorm_realPart {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m A)) :
    A.numericalRadius ≤ ((M + m) / (2 * √(M * m))) * ‖(ℜ A : H →L[ℂ] H)‖ :=
  A.numericalRadius_le_opNorm.trans (opNorm_le_kantorovich_opNorm_realPart hm hM hC)

/-- **Equation (3.3), part 2**: for `m, M > 0`, if `C_{M,m}(A)` is accretive,
then `ω(A) - ‖ℜ A‖ ≤ ((√M - √m)^2 / (M + m)) * ω(A)`. -/
theorem numericalRadius_sub_opNorm_realPart_le {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m A)) :
    A.numericalRadius - ‖(ℜ A : H →L[ℂ] H)‖ ≤ ((√M - √m) ^ 2 / (M + m)) * A.numericalRadius := by
  have h1 := numericalRadius_le_kantorovich_opNorm_realPart hm hM hC
  have hα_pos : 0 < (M + m) / (2 * √(M * m)) := by positivity
  have hre_ge : (2 * √(M * m) / (M + m)) * A.numericalRadius ≤ ‖(ℜ A : H →L[ℂ] H)‖ := by
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul, inv_div] at hmul
    exact hmul
  have hcoeff_eq : 1 - 2 * √(M * m) / (M + m) = (√M - √m) ^ 2 / (M + m) := by
    have hne : M + m ≠ 0 := by positivity
    rw [Real.sqrt_mul hM.le]
    field_simp
    nlinarith [Real.sq_sqrt hM.le, Real.sq_sqrt hm.le]
  calc A.numericalRadius - ‖(ℜ A : H →L[ℂ] H)‖
      ≤ A.numericalRadius - (2 * √(M * m) / (M + m)) * A.numericalRadius := by linarith
    _ = (1 - 2 * √(M * m) / (M + m)) * A.numericalRadius := by ring
    _ = ((√M - √m) ^ 2 / (M + m)) * A.numericalRadius := by rw [hcoeff_eq]

/-- **Equation (3.4), part 1**: for `m, M > 0`, if `C_{M,m}(A)` is accretive,
then `‖A‖ ≤ ((M + m) / (2 * √(M * m))) * ω(A)`. -/
theorem opNorm_le_kantorovich_numericalRadius {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m A)) :
    ‖A‖ ≤ ((M + m) / (2 * √(M * m))) * A.numericalRadius := by
  have hre_le : ‖(ℜ A : H →L[ℂ] H)‖ ≤ A.numericalRadius := by
    simpa [PaperLib.ContinuousLinearMap.cartesianSlice_def] using
      PaperLib.ContinuousLinearMap.norm_cartesianSlice_le_numericalRadius A 0
  have hc_nn : 0 ≤ (M + m) / (2 * √(M * m)) := by positivity
  exact (opNorm_le_kantorovich_opNorm_realPart hm hM hC).trans
    (mul_le_mul_of_nonneg_left hre_le hc_nn)

/-- **Equation (3.4), part 2**: for `m, M > 0`, if `C_{M,m}(A)` is accretive,
then `‖A‖ - ω(A) ≤ ((√M - √m)^2 / (M + m)) * ‖A‖`. -/
theorem opNorm_sub_numericalRadius_le {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m A)) :
    ‖A‖ - A.numericalRadius ≤ ((√M - √m) ^ 2 / (M + m)) * ‖A‖ := by
  have hre_le : ‖(ℜ A : H →L[ℂ] H)‖ ≤ A.numericalRadius := by
    simpa [PaperLib.ContinuousLinearMap.cartesianSlice_def] using
      PaperLib.ContinuousLinearMap.norm_cartesianSlice_le_numericalRadius A 0
  exact (sub_le_sub_left hre_le ‖A‖).trans (opNorm_sub_opNorm_realPart_le hm hM hC)

/-- **Remark 3.1 improvement ratio**: for `m = 4` and `M = 50`, the lower bound factor
`2 * √(M * m) / (M + m)` strictly exceeds `1 / 2`. -/
theorem remark_3_1_ratio_gt_half :
    (1 / 2 : ℝ) < 2 * √(50 * 4) / (50 + 4) := by
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  have hsq : (54 : ℝ) ^ 2 < (4 * √(50 * 4)) ^ 2 := by
    have h1 : (4 * √(50 * 4)) ^ 2 = 16 * (√(50 * 4)) ^ 2 := by ring
    rw [h1, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg (50 * 4)]

/-- The `2 × 2` matrix operator `[[5 - 4i, 2i], [1 + i, 6]]` on `WithLp 2 (ℂ × ℂ)` from
Remark 3.1. -/
private noncomputable def remark3_1Matrix :
    WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  blockOp ((5 - 4 * Complex.I) • (1 : ℂ →L[ℂ] ℂ))
    ((2 * Complex.I) • (1 : ℂ →L[ℂ] ℂ))
    ((1 + Complex.I) • (1 : ℂ →L[ℂ] ℂ))
    ((6 : ℂ) • (1 : ℂ →L[ℂ] ℂ))

/-- **Remark 3.1 numerical witness**: there exists an operator `A` on `WithLp 2 (ℂ × ℂ)` (namely
`[[5 - 4i, 2i], [1 + i, 6]]`) such that for `m = 4` and `M = 50`, `C_{50,4}(A)` has pointwise
strictly positive real part (hence is accretive), and
`‖A‖ / 2 < (2 * √(50 * 4) / (50 + 4)) * ‖A‖ ≤ ω(A)`. -/
theorem remark_3_1_improvement :
    ∃ A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ),
      (ℜ (accretiveTransform 50 4 A) :
          WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).IsStrictPositiveForm ∧
        IsAccretive (accretiveTransform 50 4 A) ∧
        ‖A‖ / 2 < (2 * √(50 * 4) / (50 + 4)) * ‖A‖ ∧
        (2 * √(50 * 4) / (50 + 4)) * ‖A‖ ≤ A.numericalRadius := by
  refine ⟨remark3_1Matrix, ?_⟩
  have hpos : (ℜ (accretiveTransform 50 4 remark3_1Matrix) :
      WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).IsStrictPositiveForm := by
    refine ⟨isSelfAdjoint_iff_isSymmetric.mp (ℜ _).2, fun x hx ↦ ?_⟩
    rw [realPart_apply_coe, smul_apply, add_apply, ← Complex.coe_smul (2 : ℝ)⁻¹,
      inner_smul_left, inner_add_left, Complex.conj_ofReal]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.add_re]
    change 0 < (2 : ℝ)⁻¹ * (RCLike.re ⟪accretiveTransform 50 4 remark3_1Matrix x, x⟫_ℂ +
        RCLike.re ⟪(star (accretiveTransform 50 4 remark3_1Matrix)) x, x⟫_ℂ)
    rw [star_eq_adjoint, adjoint_inner_left, inner_re_symm (x := x) (y := _)]
    have hadj : remark3_1Matrix† =
        blockOp ((5 + 4 * Complex.I) • (1 : ℂ →L[ℂ] ℂ))
          ((1 - Complex.I) • (1 : ℂ →L[ℂ] ℂ))
          ((-2 * Complex.I) • (1 : ℂ →L[ℂ] ℂ))
          ((6 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) := by
      dsimp only [remark3_1Matrix]
      rw [adjoint_blockOp]
      simp [← star_eq_adjoint, star_smul, Complex.conj_I, sub_eq_add_neg]
    have hre : RCLike.re ⟪((50 : ℝ) : ℂ) • (remark3_1Matrix x - ((4 : ℝ) : ℂ) • x) -
        (remark3_1Matrix†) (remark3_1Matrix x - ((4 : ℝ) : ℂ) • x), x⟫_ℂ =
        27 * (x.fst.re ^ 2 + x.fst.im ^ 2) +
          (58 * x.fst.re * x.snd.re - 46 * x.fst.re * x.snd.im +
            46 * x.fst.im * x.snd.re + 58 * x.fst.im * x.snd.im) +
          84 * (x.snd.re ^ 2 + x.snd.im ^ 2) := by
      rw [hadj]
      simp [remark3_1Matrix, blockOp_apply, WithLp.prod_inner_apply, RCLike.inner_apply,
        Complex.conj_I]
      ring
    have hre_eq : (2 : ℝ)⁻¹ * (RCLike.re ⟪accretiveTransform 50 4 remark3_1Matrix x, x⟫_ℂ +
        RCLike.re ⟪accretiveTransform 50 4 remark3_1Matrix x, x⟫_ℂ) =
        RCLike.re ⟪accretiveTransform 50 4 remark3_1Matrix x, x⟫_ℂ := by ring
    change 0 < (2 : ℝ)⁻¹ * (RCLike.re ⟪accretiveTransform 50 4 remark3_1Matrix x, x⟫_ℂ +
        RCLike.re ⟪accretiveTransform 50 4 remark3_1Matrix x, x⟫_ℂ)
    rw [hre_eq, accretiveTransform_apply, hre]
    have hsq_id : 27 * (x.fst.re ^ 2 + x.fst.im ^ 2) +
        (58 * x.fst.re * x.snd.re - 46 * x.fst.re * x.snd.im +
          46 * x.fst.im * x.snd.re + 58 * x.fst.im * x.snd.im) +
        84 * (x.snd.re ^ 2 + x.snd.im ^ 2) =
        27 * (x.fst.re + (29 / 27) * x.snd.re - (23 / 27) * x.snd.im) ^ 2 +
          27 * (x.fst.im + (23 / 27) * x.snd.re + (29 / 27) * x.snd.im) ^ 2 +
          (898 / 27) * (x.snd.re ^ 2 + x.snd.im ^ 2) := by ring
    rw [hsq_id]
    have h0 : (x.fst.re ≠ 0 ∨ x.fst.im ≠ 0) ∨ (x.snd.re ≠ 0 ∨ x.snd.im ≠ 0) := by
      by_contra hall
      push Not at hall
      apply hx
      exact WithLp.ofLp_injective 2 (Prod.ext
        (Complex.ext hall.1.1 hall.1.2) (Complex.ext hall.2.1 hall.2.2))
    by_cases hsnd : x.snd.re = 0 ∧ x.snd.im = 0
    · rw [hsnd.1, hsnd.2]
      simp only [mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      rcases h0 with (hf | hf) | (hs | hs)
      · have hp : 0 < x.fst.re ^ 2 := sq_pos_of_ne_zero hf
        positivity
      · have hp : 0 < x.fst.im ^ 2 := sq_pos_of_ne_zero hf
        positivity
      · exact False.elim (hs hsnd.1)
      · exact False.elim (hs hsnd.2)
    · push Not at hsnd
      have hpos2 : 0 < x.snd.re ^ 2 + x.snd.im ^ 2 := by
        by_cases hr : x.snd.re = 0
        · have hi : 0 < x.snd.im ^ 2 := sq_pos_of_ne_zero (hsnd hr)
          positivity
        · have hr2 : 0 < x.snd.re ^ 2 := sq_pos_of_ne_zero hr
          positivity
      positivity
  have hacc : IsAccretive (accretiveTransform 50 4 remark3_1Matrix) := by
    have h : (ℜ (accretiveTransform 50 4 remark3_1Matrix) :
        WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).IsAccretive :=
      PaperLib.ContinuousLinearMap.IsPositive.isAccretive hpos.isPositive
    rw [isAccretive_iff_realPart_nonneg, realPart_idem] at h
    exact (isAccretive_iff_realPart_nonneg _).mpr h
  have hnorm_pos : 0 < ‖remark3_1Matrix‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hv := DFunLike.congr_fun h0 (WithLp.toLp 2 (0, 1))
    simp [remark3_1Matrix, blockOp_apply] at hv
  have hlt : ‖remark3_1Matrix‖ / 2 < (2 * √(50 * 4) / (50 + 4)) * ‖remark3_1Matrix‖ := by
    rw [div_eq_mul_inv, mul_comm ‖remark3_1Matrix‖, ← one_div]
    exact mul_lt_mul_of_pos_right remark_3_1_ratio_gt_half hnorm_pos
  have hle : (2 * √(50 * 4) / (50 + 4)) * ‖remark3_1Matrix‖ ≤ remark3_1Matrix.numericalRadius := by
    have h1 := opNorm_le_kantorovich_numericalRadius (by norm_num : (0 : ℝ) < 4)
      (by norm_num : (0 : ℝ) < 50) hacc
    have hα_pos : 0 < (50 + 4) / (2 * √(50 * 4)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul, inv_div] at hmul
  exact ⟨hpos, hacc, hlt, hle⟩

end Remark3_1

section Theorem3_1_Theorem3_2_Cor3_1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Halmos's mixed Schwarz inequality** (`\cite[pp. 75-76]{10}`):
for every `A : H →L[ℂ] H` and `x : H`,
`‖⟪x, A x⟫_ℂ‖ ≤ √(RCLike.re ⟪x, A.modulus x⟫_ℂ * RCLike.re ⟪x, (A†).modulus x⟫_ℂ)`. -/
theorem norm_inner_apply_self_le_sqrt_modulus (A : H →L[ℂ] H) (x : H) :
    ‖⟪x, A x⟫_ℂ‖ ≤ √(RCLike.re ⟪x, A.modulus x⟫_ℂ * RCLike.re ⟪x, (A†).modulus x⟫_ℂ) := by
  set U : H →L[ℂ] H := A.polarFactor
  set S : H →L[ℂ] H := CFC.sqrt (A†).modulus
  have hSsa : IsSelfAdjoint S := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hSS : S ∘L S = (A†).modulus := CFC.sqrt_mul_sqrt_self _ (A†).modulus_nonneg
  have hA_fac : S ∘L S ∘L U = A := by
    rw [← comp_assoc, hSS]
    exact A.modulus_adjoint_comp_polarFactor
  have hinner : ⟪x, A x⟫_ℂ = ⟪S x, S (U x)⟫_ℂ := by
    conv_lhs => rw [← hA_fac, comp_apply, comp_apply, ← hSsa.adjoint_eq, adjoint_inner_right,
      hSsa.adjoint_eq]
  have hnorm1 : ‖S x‖ ^ 2 = RCLike.re ⟪x, (A†).modulus x⟫_ℂ := by
    have h1 : ⟪S x, S x⟫_ℂ = ⟪x, (S ∘L S) x⟫_ℂ := by
      calc ⟪S x, S x⟫_ℂ
          = ⟪x, (S†) (S x)⟫_ℂ := (adjoint_inner_right S x (S x)).symm
        _ = ⟪x, (S ∘L S) x⟫_ℂ := by rw [hSsa.adjoint_eq, comp_apply]
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (S x), h1, hSS, inner_re_symm]
  have hnorm2 : ‖S (U x)‖ ^ 2 = RCLike.re ⟪x, A.modulus x⟫_ℂ := by
    have h1 : ⟪S (U x), S (U x)⟫_ℂ = ⟪U x, (S ∘L S) (U x)⟫_ℂ := by
      calc ⟪S (U x), S (U x)⟫_ℂ
          = ⟪U x, (S†) (S (U x))⟫_ℂ := (adjoint_inner_right S (U x) (S (U x))).symm
        _ = ⟪U x, (S ∘L S) (U x)⟫_ℂ := by rw [hSsa.adjoint_eq, comp_apply]
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (S (U x)), h1, hSS,
      ← adjoint_inner_right, ← comp_apply, ← comp_apply, comp_assoc (U†) (A†).modulus U,
      A.modulus_adjoint_comp_polarFactor, A.adjoint_polarFactor_comp, inner_re_symm]
  have h1_nn : 0 ≤ RCLike.re ⟪x, (A†).modulus x⟫_ℂ :=
    (A†).isPositive_modulus.re_inner_nonneg_right x
  have h2_nn : 0 ≤ RCLike.re ⟪x, A.modulus x⟫_ℂ :=
    A.isPositive_modulus.re_inner_nonneg_right x
  calc ‖⟪x, A x⟫_ℂ‖ = ‖⟪S x, S (U x)⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖S x‖ * ‖S (U x)‖ := norm_inner_le_norm _ _
    _ = √(RCLike.re ⟪x, (A†).modulus x⟫_ℂ) * √(RCLike.re ⟪x, A.modulus x⟫_ℂ) := by
        rw [← Real.sqrt_sq (norm_nonneg (S x)), hnorm1,
          ← Real.sqrt_sq (norm_nonneg (S (U x))), hnorm2]
    _ = √(RCLike.re ⟪x, A.modulus x⟫_ℂ * RCLike.re ⟪x, (A†).modulus x⟫_ℂ) := by
        rw [mul_comm, ← Real.sqrt_mul h2_nn]

/-- **Theorem 3.1**: for `m, M > 0`, if `C_{M,m}(A)` and `C_{M,m}(Complex.I • A†)` are accretive,
then `ω(A) ≤ ((M + m) / (2 * √(M * m))) * √(‖ℜ A‖ * ‖ℑ A‖)`. -/
theorem numericalRadius_le_kantorovich_sqrt_realPart_imaginaryPart {M m : ℝ} (hm : 0 < m)
    (hM : 0 < M) {A : H →L[ℂ] H}
    (hC1 : IsAccretive (accretiveTransform M m A))
    (hC2 : IsAccretive (accretiveTransform M m (Complex.I • A†))) :
    A.numericalRadius ≤
      ((M + m) / (2 * √(M * m))) * √(‖(ℜ A : H →L[ℂ] H)‖ * ‖(ℑ A : H →L[ℂ] H)‖) := by
  have h1 : A.modulus ≤ ((M + m) / (2 * √(M * m))) • (ℜ A : H →L[ℂ] H) :=
    modulus_le_kantorovich_realPart hm hM hC1
  have h2 : (A†).modulus ≤ ((M + m) / (2 * √(M * m))) • (ℑ A : H →L[ℂ] H) :=
    adjoint_modulus_le_kantorovich_imaginaryPart hm hM hC2
  have hα_nn : 0 ≤ (M + m) / (2 * √(M * m)) := by positivity
  rw [numericalRadius_le_iff (by positivity)]
  intro x hx
  have hmod1 : RCLike.re ⟪x, A.modulus x⟫_ℂ ≤
      ((M + m) / (2 * √(M * m))) * ‖(ℜ A : H →L[ℂ] H)‖ := by
    have hle := re_inner_right_le_of_le h1 x
    rw [smul_apply, ← Complex.coe_smul, inner_smul_right] at hle
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at hle
    have hre_le : RCLike.re ⟪x, (ℜ A : H →L[ℂ] H) x⟫_ℂ ≤ ‖(ℜ A : H →L[ℂ] H)‖ :=
      (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
        simpa [hx] using mul_le_mul_of_nonneg_left ((ℜ A : H →L[ℂ] H).le_opNorm x) (norm_nonneg x)
    exact hle.trans (mul_le_mul_of_nonneg_left hre_le hα_nn)
  have hmod2 : RCLike.re ⟪x, (A†).modulus x⟫_ℂ ≤
      ((M + m) / (2 * √(M * m))) * ‖(ℑ A : H →L[ℂ] H)‖ := by
    have hle := re_inner_right_le_of_le h2 x
    rw [smul_apply, ← Complex.coe_smul, inner_smul_right] at hle
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at hle
    have him_le : RCLike.re ⟪x, (ℑ A : H →L[ℂ] H) x⟫_ℂ ≤ ‖(ℑ A : H →L[ℂ] H)‖ :=
      (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
        simpa [hx] using mul_le_mul_of_nonneg_left ((ℑ A : H →L[ℂ] H).le_opNorm x) (norm_nonneg x)
    exact hle.trans (mul_le_mul_of_nonneg_left him_le hα_nn)
  calc ‖⟪x, A x⟫_ℂ‖
      ≤ √(RCLike.re ⟪x, A.modulus x⟫_ℂ * RCLike.re ⟪x, (A†).modulus x⟫_ℂ) :=
        norm_inner_apply_self_le_sqrt_modulus A x
    _ ≤ √((((M + m) / (2 * √(M * m))) * ‖(ℜ A : H →L[ℂ] H)‖) *
          (((M + m) / (2 * √(M * m))) * ‖(ℑ A : H →L[ℂ] H)‖)) :=
        Real.sqrt_le_sqrt (mul_le_mul hmod1 hmod2
          ((A†).isPositive_modulus.re_inner_nonneg_right x) (by positivity))
    _ = √(((M + m) / (2 * √(M * m))) ^ 2 *
          (‖(ℜ A : H →L[ℂ] H)‖ * ‖(ℑ A : H →L[ℂ] H)‖)) := by ring_nf
    _ = ((M + m) / (2 * √(M * m))) * √(‖(ℜ A : H →L[ℂ] H)‖ * ‖(ℑ A : H →L[ℂ] H)‖) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα_nn]

/-- **Theorem 3.2**: for `m, M > 0`, if `C_{M,m}(A)` is accretive, then
`(2 * M * m / (M + m)^2) * ‖|A|^2 + |A†|^2‖ ≤ ω(A)^2`. -/
theorem kantorovich_norm_modulus_sq_add_le_numericalRadius_sq {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m A)) :
    (2 * M * m / (M + m) ^ 2) * ‖A.modulus ^ 2 + (A†).modulus ^ 2‖ ≤ A.numericalRadius ^ 2 := by
  have hn1 : ‖A.modulus ^ 2‖ = ‖A‖ ^ 2 := by
    rw [sq, mul_def, modulus_comp_modulus, ← mul_def, ← star_eq_adjoint,
      CStarRing.norm_star_mul_self, sq]
  have hn2 : ‖(A†).modulus ^ 2‖ = ‖A‖ ^ 2 := by
    rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint, ← mul_def, ← star_eq_adjoint,
      CStarRing.norm_self_mul_star, sq]
  have hsum_le : ‖A.modulus ^ 2 + (A†).modulus ^ 2‖ ≤ 2 * ‖A‖ ^ 2 := by
    calc ‖A.modulus ^ 2 + (A†).modulus ^ 2‖
        ≤ ‖A.modulus ^ 2‖ + ‖(A†).modulus ^ 2‖ := norm_add_le _ _
      _ = 2 * ‖A‖ ^ 2 := by
            rw [hn1, hn2]
            ring
  have hnorm_le := opNorm_le_kantorovich_numericalRadius hm hM hC
  have hnorm_sq : ‖A‖ ^ 2 ≤ ((M + m) / (2 * √(M * m))) ^ 2 * A.numericalRadius ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg A) hnorm_le 2
  have hsq_eq : ((M + m) / (2 * √(M * m))) ^ 2 = (M + m) ^ 2 / (4 * M * m) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hM hm).le]
    ring
  rw [hsq_eq] at hnorm_sq
  have hden_pos : 0 < (M + m) ^ 2 := by positivity
  have hprod_pos : 0 < 2 * M * m := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  calc 2 * M * m * ‖A.modulus ^ 2 + (A†).modulus ^ 2‖
      ≤ 2 * M * m * (2 * ‖A‖ ^ 2) := mul_le_mul_of_nonneg_left hsum_le hprod_pos.le
    _ = 4 * M * m * ‖A‖ ^ 2 := by ring
    _ ≤ 4 * M * m * ((M + m) ^ 2 / (4 * M * m) * A.numericalRadius ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
    _ = A.numericalRadius ^ 2 * (M + m) ^ 2 := by
        have hne : 4 * M * m ≠ 0 := by positivity
        field_simp

/-- **Remark 3.2, part 1**: for `0 < m < M`, the coefficient
`2 * M * m / (M + m)^2` is at least `1 / 4` if and only if `M * m ≥ (1 / 4) * (M - m)^2`. -/
theorem remark_3_2_improvement_iff {M m : ℝ} (hm : 0 < m) (hmM : m < M) :
    (1 / 4 : ℝ) ≤ 2 * M * m / (M + m) ^ 2 ↔ M * m ≥ (1 / 4 : ℝ) * (M - m) ^ 2 := by
  have hden : 0 < (M + m) ^ 2 := sq_pos_of_pos (add_pos (hm.trans hmM) hm)
  rw [div_le_div_iff₀ (by norm_num) hden]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- **Remark 3.2, part 2**: for `0 < m < M`,
`M * m ≥ (1 / 4) * (M - m)^2` if and only if `M / m ≤ 3 + 2 * √2`. -/
theorem remark_3_2_improvement_iff_ratio {M m : ℝ} (hm : 0 < m) (hmM : m < M) :
    M * m ≥ (1 / 4 : ℝ) * (M - m) ^ 2 ↔ M / m ≤ 3 + 2 * √2 := by
  have hrt2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt1 : 1 < M / m := (one_lt_div hm).mpr hmM
  have hfactor : ∀ x : ℝ, x - (x - 1) ^ 2 / 4 =
      ((3 + 2 * √2 - x) * (x - (3 - 2 * √2))) / 4 := by
    intro x
    nlinarith [hrt2]
  have hdiv_iff : M * m ≥ (1 / 4 : ℝ) * (M - m) ^ 2 ↔ 0 ≤ M / m - (M / m - 1) ^ 2 / 4 := by
    have heq : M / m - (M / m - 1) ^ 2 / 4 =
        (M * m - (1 / 4 : ℝ) * (M - m) ^ 2) / m ^ 2 := by
      have hm_ne : m ≠ 0 := hm.ne'
      field_simp
    rw [heq, div_nonneg_iff]
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
    exact ⟨fun h ↦ Or.inl ⟨by linarith, hm2.le⟩, fun h ↦ by
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith⟩
  rw [hdiv_iff, hfactor]
  have hlow : 0 < M / m - (3 - 2 * √2) := by
    have hgt : 1 < √2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hneg : (3 + 2 * √2 - M / m) * (M / m - (3 - 2 * √2)) / 4 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hlow) (by norm_num)
    linarith
  · intro hle
    exact div_nonneg (mul_nonneg (by linarith) hlow.le) (by norm_num)

/-- **Remark 3.2, part 3**: analysis of `f(x) = x - (x - 1)^2 / 4` on
`[1, ∞)`: `f` is strictly increasing on `Set.Icc 1 3`, strictly decreasing on `Set.Ici 3`,
vanishes at `x = 3 + 2 * √2`, is nonnegative on `Set.Icc 1 (3 + 2 * √2)`, and is strictly
negative on `Set.Ioi (3 + 2 * √2)`. -/
theorem remark_3_2_func_properties :
    let f : ℝ → ℝ := fun x ↦ x - (x - 1) ^ 2 / 4
    StrictMonoOn f (Set.Icc 1 3) ∧
      StrictAntiOn f (Set.Ici 3) ∧
      f (3 + 2 * √2) = 0 ∧
      (∀ x ∈ Set.Icc 1 (3 + 2 * √2), 0 ≤ f x) ∧
      (∀ x ∈ Set.Ioi (3 + 2 * √2), f x < 0) := by
  intro f
  have hrt2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiff : ∀ x y : ℝ, f y - f x = (y - x) * (6 - (x + y)) / 4 := by
    intro x y
    dsimp only [f]
    ring
  have hfactor : ∀ x : ℝ, f x = ((3 + 2 * √2 - x) * (x - (3 - 2 * √2))) / 4 := by
    intro x
    dsimp only [f]
    nlinarith [hrt2]
  have hgt1 : 1 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have h6 : 0 < 6 - (x + y) := by linarith [hx.2, hy.2]
    have hp : 0 < f y - f x := by
      rw [hdiff]
      exact div_pos (mul_pos (sub_pos.mpr hxy) h6) (by norm_num)
    linarith
  · intro x hx y hy hxy
    have h6 : 6 - (x + y) < 0 := by linarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]
    have hn : f y - f x < 0 := by
      rw [hdiff]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hxy) h6) (by norm_num)
    linarith
  · rw [hfactor]
    ring
  · intro x hx
    rw [hfactor]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1])) (by norm_num)
  · intro x hx
    rw [hfactor]
    have hx' : 3 + 2 * √2 < x := Set.mem_Ioi.mp hx
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by norm_num)

/-- **Corollary 3.1**: for `m, M, n, N > 0`, if `C_{M,m}(A)` and `C_{N,n}(B)` are
accretive, then `ω(A ∘L B) ≤ ((M + m) * (N + n) / (4 * √(M * N * m * n))) * ω(A) * ω(B)`. -/
theorem numericalRadius_comp_le {M m N n : ℝ} (hm : 0 < m) (hM : 0 < M) (hn : 0 < n) (hN : 0 < N)
    {A B : H →L[ℂ] H}
    (hCA : IsAccretive (accretiveTransform M m A))
    (hCB : IsAccretive (accretiveTransform N n B)) :
    (A ∘L B).numericalRadius ≤
      ((M + m) * (N + n) / (4 * √(M * N * m * n))) * A.numericalRadius * B.numericalRadius := by
  have hA := opNorm_le_kantorovich_numericalRadius hm hM hCA
  have hB := opNorm_le_kantorovich_numericalRadius hn hN hCB
  have hsqrt : √(M * m) * √(N * n) = √(M * N * m * n) := by
    rw [← Real.sqrt_mul (mul_pos hM hm).le]
    congr 1
    ring
  calc (A ∘L B).numericalRadius
      ≤ ‖A ∘L B‖ := (A ∘L B).numericalRadius_le_opNorm
    _ ≤ ‖A‖ * ‖B‖ := opNorm_comp_le A B
    _ ≤ (((M + m) / (2 * √(M * m))) * A.numericalRadius) *
          (((N + n) / (2 * √(N * n))) * B.numericalRadius) :=
        mul_le_mul hA hB (norm_nonneg B) (mul_nonneg (by positivity) A.numericalRadius_nonneg)
    _ = ((M + m) * (N + n) / (4 * (√(M * m) * √(N * n)))) *
          A.numericalRadius * B.numericalRadius := by ring
    _ = ((M + m) * (N + n) / (4 * √(M * N * m * n))) *
          A.numericalRadius * B.numericalRadius := by rw [hsqrt]

/-- **Remark 3.3**: for `m, M, n, N > 0`, `(M + m) * (N + n) / (4 * √(M * N * m * n)) ≤ 4` if
and only if `(√(M * N) - √(m * n))^2 + (√(M * n) - √(N * m))^2 ≤ 12 * √(M * N * m * n)`. -/
theorem remark_3_3_improvement_iff {M m N n : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hn : 0 < n) (hN : 0 < N) :
    (M + m) * (N + n) / (4 * √(M * N * m * n)) ≤ 4 ↔
      (√(M * N) - √(m * n)) ^ 2 + (√(M * n) - √(N * m)) ^ 2 ≤ 12 * √(M * N * m * n) := by
  have hden : 0 < 4 * √(M * N * m * n) := by positivity
  rw [div_le_iff₀ hden]
  have hsq1 : √(M * N) ^ 2 = M * N := Real.sq_sqrt (mul_pos hM hN).le
  have hsq2 : √(m * n) ^ 2 = m * n := Real.sq_sqrt (mul_pos hm hn).le
  have hsq3 : √(M * n) ^ 2 = M * n := Real.sq_sqrt (mul_pos hM hn).le
  have hsq4 : √(N * m) ^ 2 = N * m := Real.sq_sqrt (mul_pos hN hm).le
  have hp1 : √(M * N) * √(m * n) = √(M * N * m * n) := by
    rw [← Real.sqrt_mul (mul_pos hM hN).le]
    congr 1
    ring
  have hp2 : √(M * n) * √(N * m) = √(M * N * m * n) := by
    rw [← Real.sqrt_mul (mul_pos hM hn).le]
    congr 1
    ring
  have hid : (√(M * N) - √(m * n)) ^ 2 + (√(M * n) - √(N * m)) ^ 2 =
      (M + m) * (N + n) - 4 * √(M * N * m * n) := by
    calc (√(M * N) - √(m * n)) ^ 2 + (√(M * n) - √(N * m)) ^ 2
        = (√(M * N) ^ 2 - 2 * (√(M * N) * √(m * n)) + √(m * n) ^ 2) +
            (√(M * n) ^ 2 - 2 * (√(M * n) * √(N * m)) + √(N * m) ^ 2) := by ring
      _ = (M + m) * (N + n) - 4 * √(M * N * m * n) := by
            rw [hsq1, hsq2, hsq3, hsq4, hp1, hp2]
            ring
  rw [hid]
  constructor
  · intro h
    linarith
  · intro h
    linarith

end Theorem3_1_Theorem3_2_Cor3_1

section Theorem3_3_Example3_1_Cor3_2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Fong–Holbrook inequality** (`\cite{11}`): for all `X, B : H →L[ℂ] H`,
`ω(X ∘L B - B ∘L X†) ≤ 2 * ‖X‖ * ω(B)`. -/
theorem numericalRadius_comp_sub_comp_adjoint_le (X B : H →L[ℂ] H) :
    (X ∘L B - B ∘L X†).numericalRadius ≤ 2 * ‖X‖ * B.numericalRadius := by
  set T : H →L[ℂ] H := X ∘L B - B ∘L X†
  rw [PaperLib.ContinuousLinearMap.numericalRadius_eq_sSup_norm_cartesianSlice T]
  refine Real.sSup_le ?_ (mul_nonneg (by positivity) B.numericalRadius_nonneg)
  rintro _ ⟨θ, rfl⟩
  set z : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
  have hslice_eq :
      PaperLib.ContinuousLinearMap.cartesianSlice T θ = (ℜ (z • T) : H →L[ℂ] H) :=
    (PaperLib.ContinuousLinearMap.realPart_exp_neg_mul_I_smul T θ).symm
  let Y : H →L[ℂ] H := z • B - star z • B†
  have h2slice :
      (2 : ℂ) • PaperLib.ContinuousLinearMap.cartesianSlice T θ = X ∘L Y - Y ∘L X† := by
    rw [hslice_eq, realPart_apply_coe, ← Complex.coe_smul, smul_smul]
    have h2 : (2 : ℂ) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by norm_num
    rw [h2, one_smul]
    dsimp only [T, Y]
    rw [smul_sub, ← mul_def, ← mul_def, ← mul_def, ← mul_def, star_sub, star_smul, star_smul,
      star_mul, star_mul, star_eq_adjoint, star_eq_adjoint, star_eq_adjoint, adjoint_adjoint,
      mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    abel
  have hY_eq : Y = (2 * Complex.I) • (ℑ (z • B) : H →L[ℂ] H) := by
    dsimp only [Y]
    rw [imaginaryPart_apply_coe, star_smul, star_eq_adjoint, ← Complex.coe_smul,
      smul_smul, smul_smul]
    have h2 : (2 * Complex.I) * (-Complex.I) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
      calc (2 * Complex.I) * (-Complex.I) * (((2 : ℝ)⁻¹ : ℝ) : ℂ)
          = -(Complex.I * Complex.I) * ((2 : ℂ) * (((2 : ℝ)⁻¹ : ℝ) : ℂ)) := by ring
        _ = -(-1) * 1 := by
            rw [Complex.I_mul_I]
            norm_num
        _ = 1 := by norm_num
    rw [h2, one_smul]
  have him_slice : (ℑ (z • B) : H →L[ℂ] H) =
      PaperLib.ContinuousLinearMap.cartesianSlice B (θ + Real.pi / 2) := by
    have h1 : ℑ (z • B) = ℜ (-Complex.I • (z • B)) := by simp
    rw [h1, smul_smul,
      ← PaperLib.ContinuousLinearMap.realPart_exp_neg_mul_I_smul B (θ + Real.pi / 2)]
    congr 2
    have hexp : Complex.exp (-(((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -Complex.I * z := by
      have harg : -(((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          -((θ : ℂ) * Complex.I) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg,
        Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      dsimp only [z]
      push_cast
      ring
    rw [hexp]
  have hnorm_Y : ‖Y‖ ≤ 2 * B.numericalRadius := by
    rw [hY_eq, him_slice, norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    exact mul_le_mul_of_nonneg_left
      (PaperLib.ContinuousLinearMap.norm_cartesianSlice_le_numericalRadius B _) zero_le_two
  have h2norm : 2 * ‖PaperLib.ContinuousLinearMap.cartesianSlice T θ‖ ≤
      4 * ‖X‖ * B.numericalRadius := by
    have hn : ‖(2 : ℂ) • PaperLib.ContinuousLinearMap.cartesianSlice T θ‖ =
        ‖X ∘L Y - Y ∘L X†‖ := congrArg norm h2slice
    rw [norm_smul, Complex.norm_ofNat] at hn
    calc 2 * ‖PaperLib.ContinuousLinearMap.cartesianSlice T θ‖
        = ‖X ∘L Y - Y ∘L X†‖ := hn
      _ ≤ ‖X ∘L Y‖ + ‖Y ∘L X†‖ := norm_sub_le _ _
      _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X†‖ := add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
      _ = 2 * ‖X‖ * ‖Y‖ := by
            rw [adjoint.norm_map]
            ring
      _ ≤ 2 * ‖X‖ * (2 * B.numericalRadius) :=
          mul_le_mul_of_nonneg_left hnorm_Y (by positivity)
      _ = 4 * ‖X‖ * B.numericalRadius := by ring
  linarith

/-- **Theorem 3.3(i)**: for `m < M`, if `C_{M,m}(A)` is accretive, then
`ω(A ∘L B - B ∘L A†) ≤ (M - m) * ω(B)`. -/
theorem numericalRadius_sub_comp_adjoint_le {M m : ℝ} (hmM : m < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m A)) (B : H →L[ℂ] H) :
    (A ∘L B - B ∘L A†).numericalRadius ≤ (M - m) * B.numericalRadius := by
  set c : ℝ := (M + m) / 2
  set X : H →L[ℂ] H := A - (c : ℂ) • (1 : H →L[ℂ] H)
  have hX_comm : X ∘L B - B ∘L X† = A ∘L B - B ∘L A† := by
    dsimp only [X]
    rw [map_sub, map_smulₛₗ, adjoint_one, Complex.conj_ofReal,
      sub_comp, comp_sub, smul_comp, comp_smul]
    simp only [← mul_def, one_mul, mul_one]
    abel
  have hX_sq : X.modulus ^ 2 ≤ ((((M - m) / 2) ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    have hid := realPart_accretiveTransform_add_modulus_sq M m A
    refine sub_nonneg.mp ?_
    have hdiff : ((((M - m) / 2) ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - X.modulus ^ 2 =
        (ℜ (accretiveTransform M m A) : H →L[ℂ] H) := by
      rw [← hid]
      dsimp only [X, c]
      abel
    rw [hdiff]
    exact (isAccretive_iff_realPart_nonneg _).mp hC
  have hX_norm : ‖X‖ ≤ (M - m) / 2 := by
    have hr_nn : 0 ≤ (M - m) / 2 := by linarith
    refine (sq_le_sq₀ (norm_nonneg X) hr_nn).mp ?_
    have hn := norm_le_norm_of_nonneg_le (isSelfAdjoint_sq_nonneg X.isSelfAdjoint_modulus) hX_sq
    rw [sq, mul_def, modulus_comp_modulus, ← mul_def, ← star_eq_adjoint,
      CStarRing.norm_star_mul_self, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), ← sq] at hn
    have h1_le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by simp
    exact hn.trans (mul_le_of_le_one_right (sq_nonneg _) h1_le)
  rw [← hX_comm]
  calc (X ∘L B - B ∘L X†).numericalRadius
      ≤ 2 * ‖X‖ * B.numericalRadius := numericalRadius_comp_sub_comp_adjoint_le X B
    _ ≤ 2 * ((M - m) / 2) * B.numericalRadius :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX_norm zero_le_two)
          B.numericalRadius_nonneg
    _ = (M - m) * B.numericalRadius := by ring

/-- **Theorem 3.3(ii)** (, repaired with `B ∘L A†`): for `m < M`, if
`C_{M,m}(Complex.I • A)` is accretive, then `ω(A ∘L B + B ∘L A†) ≤ (M - m) * ω(B)`. -/
theorem numericalRadius_add_comp_adjoint_le {M m : ℝ} (hmM : m < M)
    {A : H →L[ℂ] H} (hC : IsAccretive (accretiveTransform M m (Complex.I • A))) (B : H →L[ℂ] H) :
    (A ∘L B + B ∘L A†).numericalRadius ≤ (M - m) * B.numericalRadius := by
  have h := numericalRadius_sub_comp_adjoint_le hmM hC B
  have hid : (Complex.I • A) ∘L B - B ∘L (Complex.I • A)† =
      Complex.I • (A ∘L B + B ∘L A†) := by
    rw [← star_eq_adjoint, star_smul, Complex.star_def, Complex.conj_I, smul_comp, comp_smul,
      smul_add, neg_smul, sub_neg_eq_add, star_eq_adjoint]
  rw [hid, numericalRadius_smul, Complex.norm_I, one_mul] at h
  exact h

/-- The `2 × 2` matrix operator `[[2, 0], [-1, 4]]` on `WithLp 2 (ℂ × ℂ)` from
Example 3.1. -/
private noncomputable def example3_1Matrix :
    WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  blockOp ((2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 0 ((-1 : ℂ) • (1 : ℂ →L[ℂ] ℂ))
    ((4 : ℂ) • (1 : ℂ →L[ℂ] ℂ))

/-- **Example 3.1**: there exists an operator `A` on `WithLp 2 (ℂ × ℂ)` (namely
`[[2, 0], [-1, 4]]`) such that for `M = 8` and `m = 1 / 100`, `C_{M,m}(A)` has pointwise
strictly positive real part (hence is accretive) and `M - m < 2 * ‖A‖`, strictly improving
`ω(A ∘L B - B ∘L A†) ≤ 2 * ‖A‖ * ω(B)`. -/
theorem example_3_1_improvement :
    ∃ A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ),
      (ℜ (accretiveTransform 8 (1 / 100) A) :
          WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).IsStrictPositiveForm ∧
        IsAccretive (accretiveTransform 8 (1 / 100) A) ∧
        (8 - (1 / 100 : ℝ)) < 2 * ‖A‖ := by
  refine ⟨example3_1Matrix, ?_⟩
  have hpos : (ℜ (accretiveTransform 8 (1 / 100) example3_1Matrix) :
      WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).IsStrictPositiveForm := by
    refine ⟨isSelfAdjoint_iff_isSymmetric.mp (ℜ _).2, fun x hx ↦ ?_⟩
    rw [realPart_apply_coe, smul_apply, add_apply, ← Complex.coe_smul (2 : ℝ)⁻¹,
      inner_smul_left, inner_add_left, Complex.conj_ofReal]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, zero_mul, sub_zero]
    change 0 < (2 : ℝ)⁻¹ * (RCLike.re ⟪accretiveTransform 8 (1 / 100) example3_1Matrix x, x⟫_ℂ +
        RCLike.re ⟪(star (accretiveTransform 8 (1 / 100) example3_1Matrix)) x, x⟫_ℂ)
    rw [star_eq_adjoint, adjoint_inner_left, inner_re_symm (x := x) (y := _)]
    have h0 : x.fst ≠ 0 ∨ x.snd ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hx
      exact WithLp.ofLp_injective 2 (Prod.ext hboth.1 hboth.2)
    have hquad : RCLike.re ⟪((8 : ℝ) : ℂ) • (example3_1Matrix x - ((1 / 100 : ℝ) : ℂ) • x) -
        (example3_1Matrix†) (example3_1Matrix x - ((1 / 100 : ℝ) : ℂ) • x), x⟫_ℂ =
        (547 / 50 : ℝ) * ‖x.fst‖ ^ 2 - (1 / 100 : ℝ) * RCLike.re ⟪x.fst, x.snd⟫_ℂ +
          (399 / 25 : ℝ) * ‖x.snd‖ ^ 2 := by
      have hadj : example3_1Matrix† =
          blockOp ((2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) ((-1 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 0
            ((4 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) := by
        dsimp only [example3_1Matrix]
        rw [adjoint_blockOp]
        simp [← star_eq_adjoint, star_smul, neg_smul]
      rw [hadj]
      simp [example3_1Matrix, blockOp_apply, WithLp.prod_inner_apply, RCLike.inner_apply,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hre_eq : (2 : ℝ)⁻¹ * (RCLike.re ⟪accretiveTransform 8 (1 / 100) example3_1Matrix x, x⟫_ℂ +
        RCLike.re ⟪accretiveTransform 8 (1 / 100) example3_1Matrix x, x⟫_ℂ) =
        RCLike.re ⟪accretiveTransform 8 (1 / 100) example3_1Matrix x, x⟫_ℂ := by ring
    rw [hre_eq, accretiveTransform_apply, hquad]
    have hcs : |RCLike.re ⟪x.fst, x.snd⟫_ℂ| ≤ ‖x.fst‖ * ‖x.snd‖ :=
      (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have habs := abs_le.mp hcs
    rcases h0 with hf | hs
    · have hf_pos : 0 < ‖x.fst‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
      nlinarith [sq_nonneg (‖x.fst‖ - ‖x.snd‖)]
    · have hs_pos : 0 < ‖x.snd‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
      nlinarith [sq_nonneg (‖x.fst‖ - ‖x.snd‖)]
  have hacc : IsAccretive (accretiveTransform 8 (1 / 100) example3_1Matrix) := by
    have h : (ℜ (accretiveTransform 8 (1 / 100) example3_1Matrix) :
        WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).IsAccretive :=
      PaperLib.ContinuousLinearMap.IsPositive.isAccretive hpos.isPositive
    rw [isAccretive_iff_realPart_nonneg, realPart_idem] at h
    exact (isAccretive_iff_realPart_nonneg _).mpr h
  have hnorm_gt : (8 - (1 / 100 : ℝ)) < 2 * ‖example3_1Matrix‖ := by
    let v : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (0, 1)
    have hv_norm : ‖v‖ = 1 := by simp [v]
    have hMv : ‖example3_1Matrix v‖ = 4 := by
      simp [example3_1Matrix, v, blockOp_apply]
    have hge4 : (4 : ℝ) ≤ ‖example3_1Matrix‖ := by
      simpa [hv_norm, hMv] using example3_1Matrix.le_opNorm v
    linarith
  exact ⟨hpos, hacc, hnorm_gt⟩

/-- **Corollary 3.2** (repaired with `B ∘L A†`): for `m < M`, if `C_{M,m}(A)` and
`C_{M,m}(Complex.I • A)` are accretive, then
`ω(A ∘L B) + (1 / 2) * |ω(A ∘L B + B ∘L A†) - ω(A ∘L B - B ∘L A†)| ≤ (M - m) * ω(B)`. -/
theorem numericalRadius_comp_add_half_abs_diff_le {M m : ℝ} (hmM : m < M)
    {A : H →L[ℂ] H}
    (hC1 : IsAccretive (accretiveTransform M m A))
    (hC2 : IsAccretive (accretiveTransform M m (Complex.I • A)))
    (B : H →L[ℂ] H) :
    (A ∘L B).numericalRadius +
        (1 / 2 : ℝ) *
          |(A ∘L B + B ∘L A†).numericalRadius - (A ∘L B - B ∘L A†).numericalRadius| ≤
      (M - m) * B.numericalRadius := by
  have h1 := numericalRadius_add_comp_adjoint_le hmM hC2 B
  have h2 := numericalRadius_sub_comp_adjoint_le hmM hC1 B
  have h2AB : A ∘L B = ((2 : ℝ)⁻¹ : ℂ) • ((A ∘L B + B ∘L A†) + (A ∘L B - B ∘L A†)) := by
    have h2 : ((2 : ℝ) : ℂ)⁻¹ * (2 : ℂ) = 1 := by norm_num
    calc A ∘L B = ((2 : ℝ)⁻¹ : ℂ) • ((2 : ℂ) • (A ∘L B)) := by
          rw [smul_smul, h2, one_smul]
      _ = ((2 : ℝ)⁻¹ : ℂ) • ((A ∘L B + B ∘L A†) + (A ∘L B - B ∘L A†)) := by
          congr 1
          rw [two_smul]
          abel
  have hwAB : (A ∘L B).numericalRadius ≤
      (1 / 2 : ℝ) * ((A ∘L B + B ∘L A†).numericalRadius + (A ∘L B - B ∘L A†).numericalRadius) := by
    conv_lhs => rw [h2AB]
    rw [numericalRadius_smul, norm_inv, Complex.norm_real, Real.norm_ofNat, one_div]
    have htri := numericalRadius_add_le (A ∘L B + B ∘L A†) (A ∘L B - B ∘L A†)
    linarith
  set u : ℝ := (A ∘L B + B ∘L A†).numericalRadius
  set v : ℝ := (A ∘L B - B ∘L A†).numericalRadius
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr huv)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    linarith

end Theorem3_3_Example3_1_Cor3_2

end Papers.arxiv_2204_07618
