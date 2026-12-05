module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Hamza, Hassan Issa, "Generalized
   Numerical Radius Inequalities for Schatten p-Norms", arXiv:2204.02469,
   https://arxiv.org/abs/2204.02469. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_02469.BlockDiagonal

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Source-Errata Counterexamples and Disproofs

This module records explicit finite-dimensional counterexamples and formal disproofs for
three literal or intermediate claims from arXiv:2204.02469 that fail as stated, while the
repaired inequalities are proved in the companion modules.
-/

public section

noncomputable section

open Complex Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexStarModule

namespace Papers.arxiv_2204_02469

private lemma one_div_sqrt_two_mul_self :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma unitary_pos_hadamard (n : Type*) [Fintype n] [DecidableEq n] :
    (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) 1 (-1) 1) ∈
      Matrix.unitaryGroup (n ⊕ n) ℂ := by
  let U : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) 1 (-1) 1
  have hU_conj : Uᴴ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) (-1) 1 1 := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_one]
  have hmul : Uᴴ * U = 1 := by
    rw [hU_conj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div_sqrt_two_mul_self,
      Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> ring
  have hmul' : U * Uᴴ = 1 := by
    rw [hU_conj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div_sqrt_two_mul_self,
      Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> ring
  exact ⟨hmul, hmul'⟩

/-- Counterexample to the literal scaling factor in the block Schatten numerical radius bound. -/
theorem thm_2_3_literal_bound_counterexample :
    let I2 : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks I2 0 0 0
    Matrix.pNumericalRadius 4 A ^ (4 : ℝ) = 2 ∧
      (1 / (2 : ℝ) ^ ((4 : ℝ) - 2)) *
        (Matrix.pNumericalRadius 4 I2 ^ (4 : ℝ) +
          Matrix.pNumericalRadius 4
            ((((2 : ℝ) ^ (-1 / (4 : ℝ)) : ℝ) : ℂ) •
              Matrix.fromBlocks 0 (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ^ (4 : ℝ) +
          Matrix.pNumericalRadius 4
            ((((2 : ℝ) ^ (-1 / (4 : ℝ)) : ℝ) : ℂ) •
              Matrix.fromBlocks 0 (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ^ (4 : ℝ) +
          Matrix.pNumericalRadius 4 (0 : Matrix (Fin 2) (Fin 2) ℂ) ^ (4 : ℝ)) = 1 / 2 ∧
      (1 / 2 : ℝ) < 2 := by
  intro I2 A
  have hp0 : (0 : ℝ) < 4 := by norm_num
  have hI2 : Matrix.pNumericalRadius 4 I2 ^ (4 : ℝ) = 2 := by
    rw [Matrix.pNumericalRadius_one_fin_two hp0,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      show I2ᴴ = I2 from Matrix.conjTranspose_one]
  have hA : Matrix.pNumericalRadius 4 A ^ (4 : ℝ) = 2 := by
    have hI2_herm : I2.IsHermitian := Matrix.conjTranspose_one
    rw [hA_herm.pNumericalRadius_eq_schattenNorm hp0,
      Matrix.schattenNorm_rpow_fromBlocks_diag hp0, Matrix.schattenNorm_zero hp0,
      Real.zero_rpow hp0.ne', add_zero, ← hI2_herm.pNumericalRadius_eq_schattenNorm hp0, hI2]
  have hzero_blk :
      Matrix.fromBlocks 0 (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
        (0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
    ext (i | i) (j | j) <;> simp
  refine ⟨hA, ?_, by norm_num⟩
  rw [hI2, hzero_blk, smul_zero, Matrix.pNumericalRadius_zero hp0, Real.zero_rpow hp0.ne']
  norm_num

/-- Formal refutation of the literal scaling factor in the block Schatten numerical radius
bound. -/
theorem thm_2_3_literal_bound_disproof :
    ¬ (∀ (p : ℝ), 2 ≤ p → ∀ (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.pNumericalRadius p (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) ^ p ≤
        (1 / (2 : ℝ) ^ (p - 2)) *
          (Matrix.pNumericalRadius p A₁₁ ^ p +
            Matrix.pNumericalRadius p
              ((((2 : ℝ) ^ (-1 / p) : ℝ) : ℂ) • Matrix.fromBlocks 0 A₁₂ A₂₁ 0) ^ p +
            Matrix.pNumericalRadius p
              ((((2 : ℝ) ^ (-1 / p) : ℝ) : ℂ) • Matrix.fromBlocks 0 A₂₁ A₁₂ 0) ^ p +
            Matrix.pNumericalRadius p A₂₂ ^ p)) := by
  intro h
  obtain ⟨hA, hsum, hlt⟩ := thm_2_3_literal_bound_counterexample
  have h4 := h 4 (by norm_num) 1 0 0 0
  rw [hA, hsum] at h4
  linarith

/-- Counterexample to the unscaled imaginary-part intermediate identity for skew-symmetric
block matrices. -/
theorem rk2_intermediate_eq_counterexample :
    let I2 : Matrix (Fin 2) (Fin 2) ℂ := 1
    let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks I2 I2 (-I2) (-I2)
    Matrix.pNumericalRadius 4 M = (4 : ℝ) ^ (1 / 4 : ℝ) ∧
      Matrix.pNumericalRadius 4 M <
        sSup { Matrix.schattenNorm 4
            (Matrix.fromBlocks
              (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ)
              (ℑ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ)
              (-(ℑ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ))
              (-(ℜ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ))) |
          θ : ℝ } := by
  intro I2 M
  have hp0 : (0 : ℝ) < 4 := by norm_num
  have hI4 : Matrix.schattenNorm 4 (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      (4 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) = Matrix.fromBlocks I2 0 0 I2 by
        ext (i | i) (j | j) <;> simp [I2, Matrix.one_apply],
      Matrix.schattenNorm_fromBlocks_diag_self hp0, Matrix.schattenNorm_one_fin_two,
      show (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) = (4 : ℝ) ^ (1 / 4 : ℝ) by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num]
  have hconst (c : ℂ) (hc : ‖c‖ = 1) :
      Matrix.schattenNorm 4 ((1 / 2 : ℂ) • (c • M + (c • M)ᴴ)) = (4 : ℝ) ^ (1 / 4 : ℝ) := by
    let H := (1 / 2 : ℂ) • (c • M + (c • M)ᴴ)
    have hre_c : (2⁻¹ : ℂ) * (c + starRingEnd ℂ c) = (c.re : ℂ) := by
      rw [Complex.add_conj]
      push_cast
      ring
    have him_c : (2⁻¹ : ℂ) * (c + -starRingEnd ℂ c) = Complex.I * (c.im : ℂ) := by
      rw [← sub_eq_add_neg, Complex.sub_conj]
      push_cast
      ring
    have hH_blocks : H =
        Matrix.fromBlocks ((c.re : ℂ) • I2) ((Complex.I * c.im : ℂ) • I2)
          (-(Complex.I * c.im : ℂ) • I2) ((-(c.re : ℂ)) • I2) := by
      dsimp [H, M]
      rw [Matrix.conjTranspose_smul, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg,
        show I2ᴴ = I2 from Matrix.conjTranspose_one]
      ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp only [one_div, RCLike.star_def, hij,
        Matrix.smul_apply, Matrix.add_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, not_false_eq_true, smul_eq_mul, mul_one, mul_zero, add_zero,
        Matrix.neg_apply, neg_zero, mul_neg, neg_smul, Complex.coe_smul, Complex.real_smul,
        smul_zero, I2]
      · exact hre_c
      · exact him_c
      · linear_combination -him_c
      · linear_combination -hre_c
    have hnormsq : (c.re : ℂ) * (c.re : ℂ) + (c.im : ℂ) * (c.im : ℂ) = 1 := by
      have hsq : c.re * c.re + c.im * c.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc, one_pow]
      have hcast := congrArg ((↑) : ℝ → ℂ) hsq
      push_cast at hcast
      exact hcast
    have hH_sq : Hᴴ * H =
        (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
          (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
      rw [hH_blocks, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        show I2ᴴ = I2 from Matrix.conjTranspose_one, Matrix.fromBlocks_multiply]
      ext (i | i) (j | j) <;> by_cases hij : i = j <;>
        simp [I2, hij, Complex.conj_ofReal]
      · linear_combination hnormsq - (c.im : ℂ) ^ 2 * Complex.I_mul_I
      · ring
      · ring
      · linear_combination hnormsq - (c.im : ℂ) ^ 2 * Complex.I_mul_I
    have habs : CFC.abs H = 1 := by
      rw [CFC.abs, star_eq_conjTranspose, hH_sq]
      exact CFC.sqrt_mul_self 1 (Matrix.PosSemidef.one (n := Fin 2 ⊕ Fin 2) (R := ℂ)).nonneg
    have hnorm_abs : Matrix.schattenNorm 4 H = Matrix.schattenNorm 4 (CFC.abs H) := by
      rw [Matrix.schattenNorm_eq_re_trace_rpow, Matrix.schattenNorm_eq_re_trace_rpow,
        CFC.cfcAbs_cfcAbs]
    rw [show (1 / 2 : ℂ) • (c • M + (c • M)ᴴ) = H from rfl, hnorm_abs, habs, hI4]
  have hω : Matrix.pNumericalRadius 4 M = (4 : ℝ) ^ (1 / 4 : ℝ) :=
    le_antisymm ((Matrix.pNumericalRadius_le_iff hp0).mpr fun c hc ↦ (hconst c hc).le)
      ((hconst 1 norm_one).symm.trans_le
        (Matrix.schattenNorm_realPart_le_pNumericalRadius hp0 M norm_one))
  refine ⟨hω, ?_⟩
  let f : ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fun θ ↦
    Matrix.fromBlocks
      (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ)
      (ℑ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ)
      (-(ℑ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ))
      (-(ℜ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ))
  have hbdd : BddAbove { Matrix.schattenNorm 4 (f θ) | θ : ℝ } := by
    refine ⟨4 * (2 : ℝ) ^ (1 / 4 : ℝ), ?_⟩
    rintro _ ⟨θ, rfl⟩
    have hf_split : f θ =
        Matrix.fromBlocks
            (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ)
            0 0 (-(ℜ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ)) +
          Matrix.fromBlocks 0
            (ℑ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ)
            (-(ℑ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ)) 0 := by
      ext (i | i) (j | j) <;> simp [f]
    have hre_le : Matrix.schattenNorm 4
        (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ) ≤
        (2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Matrix.coe_realPart_eq_half_add_conjTranspose, ← Matrix.pNumericalRadius_one_fin_two hp0]
      exact Matrix.schattenNorm_realPart_le_pNumericalRadius hp0 I2
        (Complex.norm_exp_ofReal_mul_I θ)
    have him_le : Matrix.schattenNorm 4
        (ℑ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ) ≤
        (2 : ℝ) ^ (1 / 4 : ℝ) := by
      calc Matrix.schattenNorm 4
            (ℑ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ)
          ≤ Matrix.pNumericalRadius 4 (Complex.exp ((θ : ℂ) * Complex.I) • I2) :=
            Matrix.schattenNorm_imaginaryPart_le_pNumericalRadius hp0 _
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Matrix.pNumericalRadius_smul hp0, Complex.norm_exp_ofReal_mul_I, one_mul,
              Matrix.pNumericalRadius_one_fin_two hp0]
    calc Matrix.schattenNorm 4 (f θ)
        ≤ Matrix.schattenNorm 4
            (Matrix.fromBlocks
              (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ)
              0 0 (-(ℜ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ))) +
          Matrix.schattenNorm 4
            (Matrix.fromBlocks 0
              (ℑ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ)
              (-(ℑ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ)) 0) := by
          rw [hf_split]
          exact Matrix.schattenNorm_add_le (by norm_num) _ _
      _ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) +
            (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Matrix.schattenNorm_fromBlocks_offDiag, Matrix.schattenNorm_fromBlocks_diag hp0,
            Matrix.schattenNorm_fromBlocks_diag hp0]
          have hneg1 : Matrix.schattenNorm 4
              (-(ℜ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ)) =
              Matrix.schattenNorm 4
                (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [← neg_one_smul ℂ, Matrix.schattenNorm_smul hp0, norm_neg, norm_one, one_mul]
          have hneg2 : Matrix.schattenNorm 4
              (-(ℑ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ)) =
              Matrix.schattenNorm 4
                (ℑ (Complex.exp ((θ : ℂ) * Complex.I) • I2) : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [← neg_one_smul ℂ, Matrix.schattenNorm_smul hp0, norm_neg, norm_one, one_mul]
          rw [hneg1, hneg2, ← two_mul, ← two_mul,
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg (Matrix.schattenNorm_nonneg 4 _) _),
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg (Matrix.schattenNorm_nonneg 4 _) _),
            ← Real.rpow_mul (Matrix.schattenNorm_nonneg 4 _),
            ← Real.rpow_mul (Matrix.schattenNorm_nonneg 4 _),
            mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one]
          gcongr
      _ ≤ 4 * (2 : ℝ) ^ (1 / 4 : ℝ) := by
          have hle2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
            calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 4 : ℝ)]
  let s : ℝ := 1 / Real.sqrt 2
  have hexp4 :
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = (s : ℂ) + Complex.I * (s : ℂ) := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
      simp [s, one_div]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]
      simp [s, one_div]
  have hpi4 : f (Real.pi / 4) = (s : ℂ) • M := by
    have hre : (ℜ (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) • I2) :
        Matrix (Fin 2) (Fin 2) ℂ) = (s : ℂ) • I2 := by
      rw [Matrix.coe_realPart_eq_half_add_conjTranspose, hexp4, Matrix.conjTranspose_smul,
        show I2ᴴ = I2 from Matrix.conjTranspose_one]
      ext i j
      simp [Complex.conj_ofReal]
      ring
    have him : (ℑ (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) • I2) :
        Matrix (Fin 2) (Fin 2) ℂ) = (s : ℂ) • I2 := by
      rw [Matrix.coe_imaginaryPart_eq, hexp4, Matrix.conjTranspose_smul,
        show I2ᴴ = I2 from Matrix.conjTranspose_one]
      ext i j
      simp only [star_add, RCLike.star_def, Complex.conj_ofReal, star_mul', Complex.conj_I,
        neg_mul, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      calc (-Complex.I / 2) * (((s : ℂ) + Complex.I * s) * I2 i j -
            ((s : ℂ) - Complex.I * s) * I2 i j)
          = -(Complex.I * Complex.I) * s * I2 i j := by ring
        _ = s * I2 i j := by rw [Complex.I_mul_I]; ring
    dsimp [f, M]
    rw [hre, him]
    ext (i | i) (j | j) <;> simp
  let U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
    (s : ℂ) • Matrix.fromBlocks I2 I2 (-I2) I2
  have hU : U ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ := unitary_pos_hadamard (Fin 2)
  have hconj : U * f (Real.pi / 4) * Uᴴ = Matrix.fromBlocks 0 0 ((-Real.sqrt 2 : ℂ) • I2) 0 := by
    have hU_conj : Uᴴ = (s : ℂ) • Matrix.fromBlocks I2 (-I2) I2 I2 := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg,
        show I2ᴴ = I2 from Matrix.conjTranspose_one]
    have hmat : Matrix.fromBlocks I2 I2 (-I2) I2 * M * Matrix.fromBlocks I2 (-I2) I2 I2 =
        Matrix.fromBlocks 0 0 ((-4 : ℂ) • I2) 0 := by
      dsimp [M, I2]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij]; ring
    have hcoeff : (s : ℂ) * ((s : ℂ) * (s : ℂ)) * (-4 : ℂ) = (-Real.sqrt 2 : ℂ) := by
      have hs2 : (s : ℂ) * (s : ℂ) = (1 / 2 : ℂ) := by
        rw [← Complex.ofReal_mul]
        dsimp [s]
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
        norm_num
      have hs_sqrt : (s : ℂ) * Real.sqrt 2 = 1 := by
        dsimp [s]
        rw [← Complex.ofReal_mul, one_div_mul_cancel (by positivity), Complex.ofReal_one]
      calc (s : ℂ) * ((s : ℂ) * (s : ℂ)) * (-4 : ℂ)
          = ((s : ℂ) * (s : ℂ)) * (s : ℂ) * (-4 : ℂ) := by ring
        _ = (1 / 2 : ℂ) * (s : ℂ) * (-4 : ℂ) := by rw [hs2]
        _ = -(2 : ℂ) * (s : ℂ) := by ring
        _ = -(Real.sqrt 2 * Real.sqrt 2 : ℂ) * (s : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
            norm_num
        _ = -Real.sqrt 2 * ((s : ℂ) * Real.sqrt 2) := by ring
        _ = (-Real.sqrt 2 : ℂ) := by rw [hs_sqrt, mul_one]
    rw [hpi4, hU_conj]
    dsimp [U]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, smul_smul, hmat, Matrix.fromBlocks_smul, smul_zero]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [I2, hij, Complex.real_smul]
    linear_combination -hcoeff
  have hval : Matrix.schattenNorm 4 (f (Real.pi / 4)) = (8 : ℝ) ^ (1 / 4 : ℝ) := by
    have hsch_conj : Matrix.schattenNorm 4 (U * f (Real.pi / 4) * Uᴴ) =
        Matrix.schattenNorm 4 (f (Real.pi / 4)) := by
      have hUinv : Uᴴ = ((⟨U, hU⟩⁻¹ : Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := rfl
      rw [hUinv, Matrix.mul_assoc,
        Matrix.schattenNorm_unitary_mul 4 ⟨U, hU⟩,
        Matrix.schattenNorm_mul_unitary 4 _ ⟨U, hU⟩⁻¹]
    rw [← hsch_conj, hconj, Matrix.schattenNorm_fromBlocks_offDiag,
      Matrix.schattenNorm_fromBlocks_diag hp0, Matrix.schattenNorm_zero hp0,
      Real.zero_rpow hp0.ne', zero_add,
      ← Real.rpow_mul (Matrix.schattenNorm_nonneg 4 _), mul_one_div_cancel hp0.ne',
      Real.rpow_one, Matrix.schattenNorm_smul hp0, Matrix.schattenNorm_one_fin_two,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Real.sqrt_eq_rpow]
    calc (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)
        = (2 : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          norm_num
      _ = ((2 : ℝ) ^ (3 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
      _ = (8 : ℝ) ^ (1 / 4 : ℝ) := by norm_num
  have hlt : (4 : ℝ) ^ (1 / 4 : ℝ) < (8 : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  exact hω.symm ▸ hlt.trans_le (hval ▸ le_csSup hbdd ⟨Real.pi / 4, rfl⟩)

/-- Formal refutation of the unscaled imaginary-part intermediate identity for skew-symmetric
block matrices. -/
theorem rk2_intermediate_eq_disproof :
    ¬ (∀ (p : ℝ), 2 ≤ p → ∀ (X : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.pNumericalRadius p (Matrix.fromBlocks X X (-X) (-X)) =
        sSup { Matrix.schattenNorm p
            (Matrix.fromBlocks
              (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • X) : Matrix (Fin 2) (Fin 2) ℂ)
              (ℑ (Complex.exp ((θ : ℂ) * Complex.I) • X) : Matrix (Fin 2) (Fin 2) ℂ)
              (-(ℑ (Complex.exp ((θ : ℂ) * Complex.I) • X) : Matrix (Fin 2) (Fin 2) ℂ))
              (-(ℜ (Complex.exp ((θ : ℂ) * Complex.I) • X) : Matrix (Fin 2) (Fin 2) ℂ))) |
          θ : ℝ }) := by
  intro h
  obtain ⟨_, hlt⟩ := rk2_intermediate_eq_counterexample
  exact hlt.ne (h 4 (by norm_num) 1)

/-- Counterexample to the missing half-factor in the trigonometric intermediate identity for
the Schatten numerical radius. -/
theorem rk3_intermediate_eq_counterexample :
    let I2 : Matrix (Fin 2) (Fin 2) ℂ := 1
    Matrix.pNumericalRadius 2 I2 = Real.sqrt 2 ∧
      sSup { Matrix.schattenNorm 2
          ((Real.cos θ : ℂ) • I2 + (Complex.I * (Real.sin θ : ℂ)) • I2 +
            (Real.cos θ : ℂ) • I2ᴴ - (Complex.I * (Real.sin θ : ℂ)) • I2ᴴ) | θ : ℝ } =
        2 * Real.sqrt 2 ∧
      Matrix.pNumericalRadius 2 I2 <
        sSup { Matrix.schattenNorm 2
            ((Real.cos θ : ℂ) • I2 + (Complex.I * (Real.sin θ : ℂ)) • I2 +
              (Real.cos θ : ℂ) • I2ᴴ - (Complex.I * (Real.sin θ : ℂ)) • I2ᴴ) | θ : ℝ } := by
  intro I2
  have hp0 : (0 : ℝ) < 2 := by norm_num
  have hω : Matrix.pNumericalRadius 2 I2 = Real.sqrt 2 := by
    rw [Matrix.pNumericalRadius_one_fin_two hp0, ← Real.sqrt_eq_rpow]
  have hpt (θ : ℝ) :
      Matrix.schattenNorm 2 ((Real.cos θ : ℂ) • I2 + (Complex.I * (Real.sin θ : ℂ)) • I2 +
        (Real.cos θ : ℂ) • I2ᴴ - (Complex.I * (Real.sin θ : ℂ)) • I2ᴴ) =
        |2 * Real.cos θ| * Real.sqrt 2 := by
    have hsimp : (Real.cos θ : ℂ) • I2 + (Complex.I * (Real.sin θ : ℂ)) • I2 +
        (Real.cos θ : ℂ) • I2ᴴ - (Complex.I * (Real.sin θ : ℂ)) • I2ᴴ =
        ((2 * Real.cos θ : ℝ) : ℂ) • I2 := by
      rw [show I2ᴴ = I2 from Matrix.conjTranspose_one]
      ext i j
      simp
      ring
    rw [hsimp, Matrix.schattenNorm_smul hp0, Matrix.schattenNorm_one_fin_two,
      Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_eq_rpow]
  have hsSup : sSup { Matrix.schattenNorm 2
      ((Real.cos θ : ℂ) • I2 + (Complex.I * (Real.sin θ : ℂ)) • I2 +
        (Real.cos θ : ℂ) • I2ᴴ - (Complex.I * (Real.sin θ : ℂ)) • I2ᴴ) | θ : ℝ } =
      2 * Real.sqrt 2 := by
    refine le_antisymm (csSup_le ⟨_, 0, rfl⟩ ?_) ?_
    · rintro _ ⟨θ, rfl⟩
      rw [hpt θ]
      have hcos : |2 * Real.cos θ| ≤ 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [Real.abs_cos_le_one θ]
      exact mul_le_mul_of_nonneg_right hcos (Real.sqrt_nonneg 2)
    · have hbdd : BddAbove { Matrix.schattenNorm 2
          ((Real.cos θ : ℂ) • I2 + (Complex.I * (Real.sin θ : ℂ)) • I2 +
            (Real.cos θ : ℂ) • I2ᴴ - (Complex.I * (Real.sin θ : ℂ)) • I2ᴴ) | θ : ℝ } := by
        refine ⟨2 * Real.sqrt 2, ?_⟩
        rintro _ ⟨θ, rfl⟩
        rw [hpt θ]
        have hcos : |2 * Real.cos θ| ≤ 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [Real.abs_cos_le_one θ]
        exact mul_le_mul_of_nonneg_right hcos (Real.sqrt_nonneg 2)
      have h0 : Matrix.schattenNorm 2
          ((Real.cos 0 : ℂ) • I2 + (Complex.I * (Real.sin 0 : ℂ)) • I2 +
            (Real.cos 0 : ℂ) • I2ᴴ - (Complex.I * (Real.sin 0 : ℂ)) • I2ᴴ) =
          2 * Real.sqrt 2 := by
        rw [hpt 0, Real.cos_zero]
        norm_num
      exact h0 ▸ le_csSup hbdd ⟨0, rfl⟩
  refine ⟨hω, hsSup, ?_⟩
  rw [hω, hsSup]
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  linarith

/-- Formal refutation of the missing half-factor in the trigonometric intermediate identity
for the Schatten numerical radius. -/
theorem rk3_intermediate_eq_disproof :
    ¬ (∀ (p : ℝ), 0 < p → ∀ (T : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.pNumericalRadius p T =
        sSup { Matrix.schattenNorm p
            ((Real.cos θ : ℂ) • T + (Complex.I * (Real.sin θ : ℂ)) • T +
              (Real.cos θ : ℂ) • Tᴴ - (Complex.I * (Real.sin θ : ℂ)) • Tᴴ) |
          θ : ℝ }) := by
  intro h
  obtain ⟨_, _, hlt⟩ := rk3_intermediate_eq_counterexample
  exact hlt.ne (h 2 (by norm_num) 1)

end Papers.arxiv_2204_02469
