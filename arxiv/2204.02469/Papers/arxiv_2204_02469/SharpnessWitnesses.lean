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

public import Papers.arxiv_2204_02469.OffDiagonal

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Sharpness Counterexamples and Non-Commuting Witnesses (`arXiv:2204.02469`)

Sharpness counterexamples for the `1 ≤ p` norm assumption in the off-diagonal sum–difference
bounds and triangle-inequality refinement (`0 < p < 1`), together with an explicit non-Hermitian,
non-commuting `Fin 2` witness certifying joint satisfiability and non-degeneracy of the
off-diagonal inequalities (`p = 2`), inside `Papers.arxiv_2204_02469`.

## Main declarations

- `theorem_3_2_lt_one_counterexamples`: explicit `Fin 2` counterexamples at `p = 1 / 2` showing
  that both the lower and upper bounds in `pNumericalRadius_fromBlocks_offDiag_bounds` fail for
  `0 < p < 1`.
- `thm_4_2_lt_one_counterexample`: explicit `Fin 2` counterexample for every `0 < p < 1` showing
  that the upper bound in `schattenNorm_add_refine_triangle` fails without `1 ≤ p`.
- `offDiagonal_nontrivial_witness`: non-Hermitian, non-commuting `Fin 2` witness at `p = 2`
  jointly satisfying `pNumericalRadius_fromBlocks_offDiag_bounds`,
  `pNumericalRadius_fromBlocks_offDiag_le_min`, and `schattenNorm_add_refine_triangle`.

## Axioms

Proved in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexStarModule

namespace Papers.arxiv_2204_02469

private lemma schattenNorm_one_fin_one (p : ℝ) :
    Matrix.schattenNorm p (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef := Matrix.PosSemidef.one
  rw [Matrix.schattenNorm_eq_re_trace_rpow, Matrix.abs_of_posSemidef h1, CFC.one_rpow]
  simp

private lemma schattenNorm_reindex {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (p : ℝ) (A : Matrix m₁ n₁ ℂ) :
    Matrix.schattenNorm p (Matrix.reindex e₁ e₂ A) = Matrix.schattenNorm p A := by
  let L₁ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e₁
  let L₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e₂
  have hsv : (Matrix.reindex e₁ e₂ A).toEuclideanLin.singularValues =
      A.toEuclideanLin.singularValues := by
    rw [show (Matrix.reindex e₁ e₂ A).toEuclideanLin =
        (L₁ : _ →ₗ[ℂ] _) ∘ₗ A.toEuclideanLin ∘ₗ (L₂.symm : _ →ₗ[ℂ] _) from by
      ext x i
      simp only [L₁, L₂, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearIsometryEquiv.piLpCongrLeft_symm, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
      change (∑ j, A (e₁.symm i) (e₂.symm j) * x.ofLp j) =
        ∑ j, A (e₁.symm i) j * x.ofLp (e₂ j)
      simpa using Equiv.sum_comp e₂.symm fun j ↦ A (e₁.symm i) j * x.ofLp (e₂ j),
      LinearMap.singularValues_linearIsometryEquiv_comp,
      LinearMap.singularValues_comp_linearIsometryEquiv]
  rw [Matrix.schattenNorm_def, Matrix.schattenNorm_def, hsv]
  congr 1
  exact Fintype.sum_equiv (finCongr (Fintype.card_congr e₂).symm) _ _ fun i ↦ by simp

private lemma schattenNorm_diagonal_fin_two {p : ℝ} (hp : 0 < p) (a b : ℂ) :
    Matrix.schattenNorm p (Matrix.diagonal ![a, b]) = (‖a‖ ^ p + ‖b‖ ^ p) ^ (1 / p) := by
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv (m := 1) (n := 1)
  have hre := schattenNorm_reindex e.symm e.symm p (Matrix.diagonal ![a, b])
  have heq : Matrix.reindex e.symm e.symm (Matrix.diagonal ![a, b]) =
      Matrix.fromBlocks (a • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0
        (b • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [e, finSumFinEquiv]
  rw [← hre, heq, Matrix.schattenNorm_fromBlocks_diag hp, Matrix.schattenNorm_smul hp,
    Matrix.schattenNorm_smul hp, schattenNorm_one_fin_one, mul_one, mul_one]

/-- **Counterexamples showing the `1 ≤ p` norm assumption is sharp in the off-diagonal
sum–difference bounds**: at `p = 1 / 2`, `(A₁, B₁) = (E_{0,0}, E_{0,1})` violates the lower
bound while `(A₂, B₂) = (I₂, diag(1, -1))` violates the upper bound. -/
theorem theorem_3_2_lt_one_counterexamples :
    let p : ℝ := 1 / 2
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    let B₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
    Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A₁ B₁ 0) <
        max (Matrix.pNumericalRadius p (A₁ + B₁)) (Matrix.pNumericalRadius p (A₁ - B₁)) /
          (2 : ℝ) ^ (1 - 1 / p) ∧
      (Matrix.pNumericalRadius p (A₂ + B₂) + Matrix.pNumericalRadius p (A₂ - B₂)) /
          (2 : ℝ) ^ (1 - 1 / p) <
        Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A₂ B₂ 0) := by
  intro p A₁ B₁ A₂ B₂
  have hp0 : 0 < p := by norm_num [p]
  have htwo_eq : (2 : ℝ) ^ (1 - 1 / p) = 1 / 2 := by
    norm_num [p]
  -- Part 1: lower bound fails for (A₁, B₁) at p = 1/2
  have hpoint₁ (θ : ℝ) :
      Matrix.schattenNorm p (Complex.exp ((θ : ℂ) * Complex.I) • A₁ +
        Complex.exp (-(θ : ℂ) * Complex.I) • B₁ᴴ) = Real.sqrt 2 := by
    let M := Complex.exp ((θ : ℂ) * Complex.I) • A₁ +
      Complex.exp (-(θ : ℂ) * Complex.I) • B₁ᴴ
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Real.sqrt 2, 0]
    have hP_psd : P.PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp [Real.sqrt_nonneg]
    have hM_sq : Mᴴ * M = P * P := by
      have hn1 : starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
        rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
      have hn2 : starRingEnd ℂ (Complex.exp (-((θ : ℂ) * Complex.I))) *
          Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
        rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.conj_mul', Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
      have hrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, P, A₁, B₁, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination hn1 + hn2 - hrt2
    have habs : CFC.abs M = P := by
      rw [CFC.abs, star_eq_conjTranspose, hM_sq]
      exact CFC.sqrt_mul_self P hP_psd.nonneg
    have hnorm_abs : Matrix.schattenNorm p M = Matrix.schattenNorm p P := by
      rw [Matrix.schattenNorm_eq_re_trace_rpow, Matrix.schattenNorm_eq_re_trace_rpow,
        ← habs, CFC.cfcAbs_cfcAbs]
    rw [show Complex.exp ((θ : ℂ) * Complex.I) • A₁ +
        Complex.exp (-(θ : ℂ) * Complex.I) • B₁ᴴ = M from rfl, hnorm_abs,
      schattenNorm_diagonal_fin_two hp0, norm_zero, Real.zero_rpow hp0.ne', add_zero,
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hω₁ : Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A₁ B₁ 0) = 2 * Real.sqrt 2 := by
    rw [pNumericalRadius_fromBlocks_offDiag_eq_sSup hp0]
    have hS : { Matrix.schattenNorm p (Complex.exp ((θ : ℂ) * Complex.I) • A₁ +
        Complex.exp (-(θ : ℂ) * Complex.I) • B₁ᴴ) | θ : ℝ } = {Real.sqrt 2} := by
      ext r
      constructor
      · rintro ⟨θ, rfl⟩
        exact hpoint₁ θ
      · rintro rfl
        exact ⟨0, hpoint₁ 0⟩
    rw [hS, csSup_singleton]
    norm_num [p]
  let H : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • ((1 : ℂ) • (A₁ + B₁) + ((1 : ℂ) • (A₁ + B₁))ᴴ)
  have hH_val : Matrix.schattenNorm p H = Real.sqrt 2 + 1 := by
    let c8 : ℝ := Real.cos (Real.pi / 8)
    let s8 : ℝ := Real.sin (Real.pi / 8)
    let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (c8 : ℂ)
      | 0, 1 => (s8 : ℂ)
      | 1, 0 => -(s8 : ℂ)
      | 1, 1 => (c8 : ℂ)
    have hsqrt2_inv : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      rw [div_eq_div_iff (by norm_num) (by positivity)]
      linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hcs : c8 * c8 + s8 * s8 = 1 := by
      simpa only [c8, s8, sq] using Real.cos_sq_add_sin_sq (Real.pi / 8)
    have h2cs : 2 * c8 * s8 = 1 / Real.sqrt 2 := by
      calc 2 * c8 * s8 = 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) := by
            dsimp [c8, s8]; ring
        _ = Real.sin (2 * (Real.pi / 8)) := (Real.sin_two_mul _).symm
        _ = 1 / Real.sqrt 2 := by
            rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four, hsqrt2_inv]
    have hcs_sub : c8 * c8 - s8 * s8 = 1 / Real.sqrt 2 := by
      calc c8 * c8 - s8 * s8 = Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 := by
            dsimp [c8, s8]; ring
        _ = Real.cos (2 * (Real.pi / 8)) := (Real.cos_two_mul' _).symm
        _ = 1 / Real.sqrt 2 := by
            rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four, hsqrt2_inv]
    have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      have hcsc : (c8 : ℂ) * (c8 : ℂ) + (s8 : ℂ) * (s8 : ℂ) = 1 := by
        have h := congrArg ((↑) : ℝ → ℂ) hcs
        push_cast at h
        exact h
      refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal]
      · linear_combination hcsc
      · ring
      · ring
      · linear_combination hcsc
      · linear_combination hcsc
      · ring
      · ring
      · linear_combination hcsc
    let lam1 : ℝ := (1 + Real.sqrt 2) / 2
    let lam2 : ℝ := (1 - Real.sqrt 2) / 2
    have hconj : U * H * Uᴴ = Matrix.diagonal ![(lam1 : ℂ), (lam2 : ℂ)] := by
      have hc2 : c8 * c8 = (1 + 1 / Real.sqrt 2) / 2 := by linarith
      have hs2 : s8 * s8 = (1 - 1 / Real.sqrt 2) / 2 := by linarith
      have hcs' : c8 * s8 = 1 / (2 * Real.sqrt 2) := by
        calc c8 * s8 = (2 * c8 * s8) / 2 := by ring
          _ = (1 / Real.sqrt 2) / 2 := by rw [h2cs]
          _ = 1 / (2 * Real.sqrt 2) := by ring
      have hs_inv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := hsqrt2_inv.symm
      have h00r : c8 * (c8 + s8 * (1 / 2 : ℝ)) + s8 * (c8 * (1 / 2 : ℝ)) = lam1 := by
        dsimp [lam1]; linarith
      have h01r : c8 * (-s8 + c8 * (1 / 2 : ℝ)) + s8 * (-s8 * (1 / 2 : ℝ)) = 0 := by linarith
      have h10r : -s8 * (c8 + s8 * (1 / 2 : ℝ)) + c8 * (c8 * (1 / 2 : ℝ)) = 0 := by linarith
      have h11r : -s8 * (-s8 + c8 * (1 / 2 : ℝ)) + c8 * (-s8 * (1 / 2 : ℝ)) = lam2 := by
        dsimp [lam2]; linarith
      have h00c : (c8 : ℂ) * ((c8 : ℂ) + (s8 : ℂ) * (1 / 2 : ℂ)) +
          (s8 : ℂ) * ((c8 : ℂ) * (1 / 2 : ℂ)) = (lam1 : ℂ) := by
        have h := congrArg ((↑) : ℝ → ℂ) h00r
        push_cast at h
        exact h
      have h01c : (c8 : ℂ) * (-(s8 : ℂ) + (c8 : ℂ) * (1 / 2 : ℂ)) +
          (s8 : ℂ) * (-(s8 : ℂ) * (1 / 2 : ℂ)) = 0 := by
        have h := congrArg ((↑) : ℝ → ℂ) h01r
        push_cast at h
        exact h
      have h10c : (-(s8 : ℂ)) * ((c8 : ℂ) + (s8 : ℂ) * (1 / 2 : ℂ)) +
          (c8 : ℂ) * ((c8 : ℂ) * (1 / 2 : ℂ)) = 0 := by
        have h := congrArg ((↑) : ℝ → ℂ) h10r
        push_cast at h
        exact h
      have h11c : (-(s8 : ℂ)) * (-(s8 : ℂ) + (c8 : ℂ) * (1 / 2 : ℂ)) +
          (c8 : ℂ) * (-(s8 : ℂ) * (1 / 2 : ℂ)) = (lam2 : ℂ) := by
        have h := congrArg ((↑) : ℝ → ℂ) h11r
        push_cast at h
        exact h
      have hH_mat : H = Matrix.of fun i j ↦ match i, j with
          | 0, 0 => (1 : ℂ)
          | 0, 1 => (1 / 2 : ℂ)
          | 1, 0 => (1 / 2 : ℂ)
          | 1, 1 => 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [H, A₁, B₁]; norm_num
      rw [hH_mat]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal]
      · linear_combination h00c
      · linear_combination h01c
      · linear_combination h10c
      · linear_combination h11c
    have hsch_conj : Matrix.schattenNorm p (U * H * Uᴴ) = Matrix.schattenNorm p H := by
      have hUinv : Uᴴ = ((⟨U, hU⟩⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) :=
        rfl
      rw [hUinv, Matrix.mul_assoc,
        Matrix.schattenNorm_unitary_mul p ⟨U, hU⟩,
        Matrix.schattenNorm_mul_unitary p _ ⟨U, hU⟩⁻¹]
    rw [← hsch_conj, hconj, schattenNorm_diagonal_fin_two hp0]
    have hlam1 : 0 ≤ lam1 := by positivity
    have hlam2 : lam2 ≤ 0 := by
      have h1lt : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      dsimp [lam2]
      linarith
    have hn1 : ‖(lam1 : ℂ)‖ = lam1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlam1]
    have hn2 : ‖(lam2 : ℂ)‖ = -lam2 := by
      rw [Complex.norm_real, Real.norm_of_nonpos hlam2]
    rw [hn1, hn2]
    have hsqrt_pow : ∀ x : ℝ, 0 ≤ x → x ^ p = Real.sqrt x := fun x hx ↦ by
      dsimp [p]
      rw [Real.sqrt_eq_rpow]
    rw [hsqrt_pow lam1 hlam1, hsqrt_pow (-lam2) (neg_nonneg.mpr hlam2)]
    have hprod : Real.sqrt lam1 * Real.sqrt (-lam2) = 1 / 2 := by
      rw [← Real.sqrt_mul hlam1]
      have hmul : lam1 * (-lam2) = 1 / 4 := by
        dsimp [lam1, lam2]
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        nlinarith
      rw [hmul, show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, Real.sqrt_mul_self (by norm_num)]
    have hsum_sq : Real.sqrt lam1 ^ 2 + Real.sqrt (-lam2) ^ 2 = Real.sqrt 2 := by
      rw [Real.sq_sqrt hlam1, Real.sq_sqrt (neg_nonneg.mpr hlam2)]
      dsimp [lam1, lam2]
      ring
    have hrhs : (Real.sqrt lam1 + Real.sqrt (-lam2)) ^ (1 / p) = Real.sqrt 2 + 1 := by
      rw [show (1 / p : ℝ) = (2 : ℕ) by norm_num [p], Real.rpow_natCast]
      linarith [add_sq (Real.sqrt lam1) (Real.sqrt (-lam2))]
    exact hrhs
  have hω_A1B1 : Real.sqrt 2 + 1 ≤ Matrix.pNumericalRadius p (A₁ + B₁) :=
    hH_val ▸ Matrix.schattenNorm_realPart_le_pNumericalRadius hp0 (A₁ + B₁) norm_one
  have hpart1 : Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A₁ B₁ 0) <
      max (Matrix.pNumericalRadius p (A₁ + B₁)) (Matrix.pNumericalRadius p (A₁ - B₁)) /
        (2 : ℝ) ^ (1 - 1 / p) := by
    rw [hω₁, htwo_eq]
    have hle_max : 2 * (Real.sqrt 2 + 1) ≤
        max (Matrix.pNumericalRadius p (A₁ + B₁))
          (Matrix.pNumericalRadius p (A₁ - B₁)) / (1 / 2) := by
      rw [div_div_eq_mul_div, div_one]
      have hmax := le_max_left
        (Matrix.pNumericalRadius p (A₁ + B₁)) (Matrix.pNumericalRadius p (A₁ - B₁))
      linarith
    linarith
  -- Part 2: upper bound fails for (A₂, B₂) at p = 1/2
  have hadd2 : A₂ + B₂ = Matrix.diagonal ![2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₂, B₂]; norm_num
  have hsub2 : A₂ - B₂ = Matrix.diagonal ![0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₂, B₂]; norm_num
  have hω_add2 : Matrix.pNumericalRadius p (A₂ + B₂) = 2 := by
    have hH : (A₂ + B₂).IsHermitian := by
      rw [hadd2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hH.pNumericalRadius_eq_schattenNorm hp0, hadd2, schattenNorm_diagonal_fin_two hp0,
      show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, norm_zero, Real.zero_rpow hp0.ne', add_zero,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hω_sub2 : Matrix.pNumericalRadius p (A₂ - B₂) = 2 := by
    have hH : (A₂ - B₂).IsHermitian := by
      rw [hsub2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hH.pNumericalRadius_eq_schattenNorm hp0, hsub2, schattenNorm_diagonal_fin_two hp0,
      norm_zero, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Real.zero_rpow hp0.ne', zero_add,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hrhs2 : (Matrix.pNumericalRadius p (A₂ + B₂) + Matrix.pNumericalRadius p (A₂ - B₂)) /
      (2 : ℝ) ^ (1 - 1 / p) = 8 := by
    rw [hω_add2, hω_sub2, htwo_eq]
    norm_num
  let S₂ := { Matrix.schattenNorm p (Complex.exp ((θ : ℂ) * Complex.I) • A₂ +
    Complex.exp (-(θ : ℂ) * Complex.I) • B₂ᴴ) | θ : ℝ }
  have hbdd2 : BddAbove S₂ := by
    refine ⟨(Fintype.card (Fin 2) : ℝ) ^ (1 / p) * (‖A₂‖ + ‖B₂ᴴ‖), ?_⟩
    rintro _ ⟨θ, rfl⟩
    calc Matrix.schattenNorm p (Complex.exp ((θ : ℂ) * Complex.I) • A₂ +
          Complex.exp (-(θ : ℂ) * Complex.I) • B₂ᴴ)
        ≤ (Fintype.card (Fin 2) : ℝ) ^ (1 / p) *
            ‖Complex.exp ((θ : ℂ) * Complex.I) • A₂ +
              Complex.exp (-(θ : ℂ) * Complex.I) • B₂ᴴ‖ :=
          Matrix.schattenNorm_le_card_rpow_mul_l2_opNorm hp0 _
      _ ≤ (Fintype.card (Fin 2) : ℝ) ^ (1 / p) * (‖A₂‖ + ‖B₂ᴴ‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I,
            show Complex.exp (-(θ : ℂ) * Complex.I) =
              Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) by simp,
            Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
  have hpi4_val : Matrix.schattenNorm p
      (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) • A₂ +
        Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) • B₂ᴴ) = 4 * Real.sqrt 2 := by
    have hdiag_mat : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) • A₂ +
        Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) • B₂ᴴ =
        Matrix.diagonal ![(Real.sqrt 2 : ℂ), Complex.I * Real.sqrt 2] := by
      have hexp_p : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]; simp [one_div]
        · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]; simp [one_div]
      have hexp_n : Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) - Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        rw [show -((Real.pi / 4 : ℝ) : ℂ) * Complex.I =
            (((-Real.pi / 4 : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        apply Complex.ext
        · rw [Complex.exp_ofReal_mul_I_re, show -Real.pi / 4 = -(Real.pi / 4) by ring,
            Real.cos_neg, Real.cos_pi_div_four]
          simp [one_div]
        · rw [Complex.exp_ofReal_mul_I_im, show -Real.pi / 4 = -(Real.pi / 4) by ring,
            Real.sin_neg, Real.sin_pi_div_four]
          simp [one_div]
      have h2s : (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
        congr 1
        rw [mul_inv_eq_iff_eq_mul₀ (by positivity), Real.mul_self_sqrt (by norm_num)]
      ext i j
      fin_cases i <;> fin_cases j
      · rw [hexp_p, hexp_n]
        simp [A₂, B₂]
        linear_combination h2s
      · simp [A₂, B₂]
      · simp [A₂, B₂]
      · rw [hexp_p, hexp_n]
        simp [A₂, B₂]
        linear_combination Complex.I * h2s
    rw [hdiag_mat, schattenNorm_diagonal_fin_two hp0]
    have hn1 : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have hn2 : ‖Complex.I * (Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, hn1]
    rw [hn1, hn2, show (Real.sqrt 2) ^ p = (2 : ℝ) ^ (1 / 4 : ℝ) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [p],
      ← two_mul, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (1 / p : ℝ) = 2 by norm_num [p],
      show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    norm_num
  have hlow_off2 : 8 * Real.sqrt 2 ≤ Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A₂ B₂ 0) := by
    rw [pNumericalRadius_fromBlocks_offDiag_eq_sSup hp0, show (2 : ℝ) ^ (1 / p - 1) = 2 by
      norm_num [p]]
    have hsup := hpi4_val ▸ le_csSup hbdd2 ⟨Real.pi / 4, rfl⟩
    linarith
  have h1lt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hpart1, hrhs2 ▸ by linarith⟩

/-- **Counterexample showing the `1 ≤ p` norm assumption is sharp in the triangle-refinement
upper bound**: for every `0 < p < 1`, `(A, B) = (E_{0,0}, E_{1,1})` on `Fin 2` gives
`‖A‖_p + ‖B‖_p = 2 < 2^(1 / p) ≤ 2^(1 - 1 / p) * ω_p [[0, A], [Bᴴ, 0]]`. -/
theorem thm_4_2_lt_one_counterexample {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
    Matrix.schattenNorm p A + Matrix.schattenNorm p B <
      (2 : ℝ) ^ (1 - 1 / p) * Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A Bᴴ 0) := by
  intro A B
  have hA_diag : A = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB_diag : B = Matrix.diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hA_norm : Matrix.schattenNorm p A = 1 := by
    rw [hA_diag, schattenNorm_diagonal_fin_two hp0]
    simp [hp0.ne']
  have hB_norm : Matrix.schattenNorm p B = 1 := by
    rw [hB_diag, schattenNorm_diagonal_fin_two hp0]
    simp [hp0.ne']
  have hlow : (2 : ℝ) ^ (1 / p) ≤
      (2 : ℝ) ^ (1 - 1 / p) * Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A Bᴴ 0) := by
    have hAB : A + B = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
    have hnorm1 : Matrix.schattenNorm p (A + B) = (2 : ℝ) ^ (1 / p) := by
      rw [hAB, Matrix.schattenNorm_one_fin_two]
    exact hnorm1 ▸ schattenNorm_add_le_pNumericalRadius_offDiag hp0 A B
  have hlt : (2 : ℝ) < (2 : ℝ) ^ (1 / p) := by
    have hpow : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ (1 / p) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ((one_lt_div hp0).mpr hp1)
    rwa [Real.rpow_one] at hpow
  linarith

/-- **Non-Hermitian, non-commuting `Fin 2` witness** certifying joint satisfiability and
non-degeneracy of the off-diagonal block numerical radius and triangle-refinement inequalities
(`p = 2`). -/
theorem offDiagonal_nontrivial_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, Complex.I]
    ¬ A.IsHermitian ∧ ¬ B.IsHermitian ∧ A * B ≠ B * A ∧
      max (Matrix.pNumericalRadius 2 (A + B)) (Matrix.pNumericalRadius 2 (A - B)) /
          (2 : ℝ) ^ (1 - 1 / (2 : ℝ)) ≤
        Matrix.pNumericalRadius 2 (Matrix.fromBlocks 0 A B 0) ∧
      Matrix.pNumericalRadius 2 (Matrix.fromBlocks 0 A B 0) ≤
        (2 : ℝ) ^ (1 / (2 : ℝ)) *
            min (Matrix.pNumericalRadius 2 A) (Matrix.pNumericalRadius 2 B) +
          min (Matrix.pNumericalRadius 2 (A + B)) (Matrix.pNumericalRadius 2 (A - B)) ∧
      Matrix.schattenNorm 2 (A + B) ≤
        (2 : ℝ) ^ (1 - 1 / (2 : ℝ)) * Matrix.pNumericalRadius 2 (Matrix.fromBlocks 0 A Bᴴ 0) ∧
      (2 : ℝ) ^ (1 - 1 / (2 : ℝ)) * Matrix.pNumericalRadius 2 (Matrix.fromBlocks 0 A Bᴴ 0) ≤
        Matrix.schattenNorm 2 A + Matrix.schattenNorm 2 B := by
  intro A B
  refine ⟨?_, ?_, ?_, (pNumericalRadius_fromBlocks_offDiag_bounds (by norm_num) A B).1,
    pNumericalRadius_fromBlocks_offDiag_le_min (by norm_num) A B,
    (schattenNorm_add_refine_triangle (by norm_num) A B).1,
    (schattenNorm_add_refine_triangle (by norm_num) A B).2⟩
  · intro h
    have h10 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 1 0) h.eq
    simp [A] at h10
  · intro h
    have h11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (X 1 1).im) h.eq
    simp [B] at h11
    linarith
  · intro h
    have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 0 1) h
    have hval : (A * B) 0 1 = Complex.I := by
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    have hval' : (B * A) 0 1 = 1 := by
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hval, hval'] at h01
    have him := congrArg Complex.im h01
    norm_num at him

end Papers.arxiv_2204_02469
