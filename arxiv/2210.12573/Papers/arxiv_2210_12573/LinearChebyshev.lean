module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan He, Shifan Zhao, Ziyuan Tang, Joyce C
   Ho, Yousef Saad, Yuanzhe Xi, "An Efficient Nonlinear Acceleration method that Exploits
   Symmetry of the Hessian", arXiv:2210.12573 (v1), https://arxiv.org/abs/2210.12573. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2210_12573.LinearTGCR

import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.RingTheory.Polynomial.Chebyshev
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Residual Polynomials and Chebyshev Convergence Bounds for `TGCR(m)` (`arXiv:2210.12573v1`)

Residual-polynomial characterization, symmetric positive-definite Chebyshev convergence rate, and
symmetric indefinite two-interval Chebyshev convergence rate (together with stagnation and
unequal-length spectral-interval counterexamples) from Section 3.1 (`method.tex`) and Appendix B.1
(`supplement.tex`) of `arXiv:2210.12573v1`, formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.12573».tgcrR_residualPoly_isLeast_of_le`,
  `Papers.«arxiv-2210.12573».tgcrR_residualPoly_isLeast_of_posDef`
- `Papers.«arxiv-2210.12573».norm_tgcrR_le_chebyshev_l2CondNumber_of_posDef`
- `Papers.«arxiv-2210.12573».norm_linearResidual_gmresIterate_le_chebyshev_indefinite`,
  `Papers.«arxiv-2210.12573».norm_tgcrR_le_chebyshev_indefinite`,
  `Papers.«arxiv-2210.12573».norm_tgcrR_le_chebyshev_indefinite_of_alpha_ne_zero`
- `Papers.«arxiv-2210.12573».tgcr_indefinite_stagnation_counterexample`,
  `Papers.«arxiv-2210.12573».gmres_indefinite_unequal_length_counterexample`

## Source correspondence

- `method.tex`, lines 141–152 (`\label{thm:m1}`, `\label{eq:convCR}`) and `supplement.tex`,
  lines 296–337 (`\label{thm:appendTGCR}`): `norm_tgcrR_le_chebyshev_l2CondNumber_of_posDef`.
- `supplement.tex`, lines 356–370 (`\label{thm:residual}`): `tgcrR_residualPoly_isLeast_of_le`,
  `tgcrR_residualPoly_isLeast_of_posDef`.
- `supplement.tex`, lines 467–495 (two-interval symmetric indefinite Chebyshev bound):
  `norm_linearResidual_gmresIterate_le_chebyshev_indefinite`, `norm_tgcrR_le_chebyshev_indefinite`,
  `norm_tgcrR_le_chebyshev_indefinite_of_alpha_ne_zero`.

## Formalization notes

- In `supplement.tex` lines 467–495 (`arXiv:2210.12573v1`), the symmetric indefinite Chebyshev bound
  requires both a non-breakdown hypothesis (`tgcrV A b 0 k i ≠ 0` for `i < m`, or GMRES residual
  minimization) and equal interval lengths `bNeg - aNeg = bPos - aPos` (matching Saad, *Iterative
  Methods for Sparse Linear Systems*, §6.11.4); `tgcr_indefinite_stagnation_counterexample` and
  `gmres_indefinite_unequal_length_counterexample` witness both hypotheses on `Fin 3` and `Fin 4`.
-/

public section

namespace Papers.arxiv_2210_12573

open Polynomial
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Residual-Polynomial Optimality and Positive-Definite Chebyshev Bound -/

section ResidualPolyAndPosDefChebyshev

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma residualPoly_of_eq_gmresIterate {A : Matrix I I ℝ} (hA : IsUnit A)
    (b x₀ : EuclideanSpace ℝ I) (m t : ℕ) (hxeq : tgcrX A b x₀ m t = A.gmresIterate b x₀ t) :
    (∃ f ∈ Polynomial.residualPolySet ℝ t,
      tgcrR A b x₀ m t = (aeval A.toEuclideanLin f) (tgcrR A b x₀ m 0)) ∧
    IsLeast ((fun f : ℝ[X] ↦ ‖(aeval A.toEuclideanLin f) (tgcrR A b x₀ m 0)‖) ''
      Polynomial.residualPolySet ℝ t) ‖tgcrR A b x₀ m t‖ := by
  let r₀ := tgcrR A b x₀ m 0
  have hr₀_eq : r₀ = b - A.toEuclideanLin x₀ := Matrix.linearResidual_def A b x₀
  have hx_mem : tgcrX A b x₀ m t - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ t := by
    rw [hxeq, hr₀_eq]; exact Matrix.gmresIterate_sub_mem_krylovSubspace hA b x₀ t
  obtain ⟨q, hq, hqx⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hx_mem
  have hf_eq : tgcrR A b x₀ m t = (aeval A.toEuclideanLin (1 - X * q)) r₀ := by
    rw [show aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (1 - X * q) =
        1 - A.toEuclideanLin * aeval A.toEuclideanLin q by rw [map_sub, map_one, map_mul, aeval_X],
      LinearMap.sub_apply, one_apply_eq_self, Module.End.mul_eq_comp, LinearMap.comp_apply,
      hqx, tgcrR_eq_linearResidual, Matrix.linearResidual_def, hr₀_eq, map_sub]; abel
  refine ⟨⟨1 - X * q, Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr ⟨q, hq, rfl⟩,
    hf_eq⟩, ?_⟩
  have hrt : tgcrR A b x₀ m t = b - A.toEuclideanLin (A.gmresIterate b x₀ t) := by
    rw [tgcrR_eq_linearResidual, Matrix.linearResidual_def, hxeq]
  rw [hrt]
  have hleast := Matrix.isLeast_residualPolySet_norm_sub_gmresIterate hA b x₀ t
  simpa only [← hr₀_eq] using hleast

/-- Residual-polynomial representation and minimal-residual optimality for `TGCR(m)` at step
`t ≤ m` under non-breakdown, without requiring invertibility of `A`. -/
theorem tgcrR_residualPoly_isLeast_of_le (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    {m t : ℕ} (htm : t ≤ m) (hnb : ∀ i < t, tgcrV A b x₀ m i ≠ 0) :
    (∃ f ∈ Polynomial.residualPolySet ℝ t,
      tgcrR A b x₀ m t = (aeval A.toEuclideanLin f) (tgcrR A b x₀ m 0)) ∧
    IsLeast ((fun f : ℝ[X] ↦ ‖(aeval A.toEuclideanLin f) (tgcrR A b x₀ m 0)‖) ''
      Polynomial.residualPolySet ℝ t) ‖tgcrR A b x₀ m t‖ := by
  let r₀ := tgcrR A b x₀ m 0
  have hr₀_lin : A.linearResidual b x₀ = r₀ := rfl
  have hr₀_eq : r₀ = b - A.toEuclideanLin x₀ := Matrix.linearResidual_def A b x₀
  have hsum_x : ∀ s : ℕ, tgcrX A b x₀ m s = x₀ + ∑ i ∈ Finset.range s,
      tgcrAlpha A b x₀ m i • tgcrP A b x₀ m i := by
    intro s; induction s with
    | zero => simp
    | succ s ih => rw [tgcrX_succ, ih, Finset.sum_range_succ, add_assoc]
  have hspan := span_tgcrP_eq_krylovSubspace A b x₀ htm hnb
  have hx_mem : tgcrX A b x₀ m t - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ t := by
    rw [← hr₀_lin, ← hspan, hsum_x t, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, Finset.mem_range.mp hi, rfl⟩)
  obtain ⟨q, hq, hqx⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hx_mem
  have hf_eq : tgcrR A b x₀ m t = (aeval A.toEuclideanLin (1 - X * q)) r₀ := by
    rw [show aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (1 - X * q) =
        1 - A.toEuclideanLin * aeval A.toEuclideanLin q by rw [map_sub, map_one, map_mul, aeval_X],
      LinearMap.sub_apply, one_apply_eq_self, Module.End.mul_eq_comp, LinearMap.comp_apply,
      hqx, tgcrR_eq_linearResidual, Matrix.linearResidual_def, hr₀_eq, map_sub]; abel
  have hf_mem : 1 - X * q ∈ Polynomial.residualPolySet ℝ t :=
    Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr ⟨q, hq, rfl⟩
  have hsum_r : ∀ s ≤ t, tgcrR A b x₀ m s = r₀ - ∑ i ∈ Finset.range s,
      tgcrAlpha A b x₀ m i • tgcrV A b x₀ m i := by
    intro s; induction s with
    | zero => intro _; simp [r₀]
    | succ s ih =>
      intro hs; rw [tgcrR_succ, ih (by omega), Finset.sum_range_succ, sub_add_eq_sub_sub]
  have hα_eq : ∀ i < t, tgcrAlpha A b x₀ m i = ⟪r₀, tgcrV A b x₀ m i⟫_ℝ := fun i hi ↦ by
    rw [tgcrAlpha_def, hsum_r i (by omega), inner_sub_left, sum_inner,
      Finset.sum_eq_zero fun l hl ↦ by
        rw [Finset.mem_range] at hl
        rw [inner_smul_left, RCLike.conj_to_real, tgcrV_eq_toEuclideanLin_tgcrP,
          tgcrV_eq_toEuclideanLin_tgcrP, inner_toEuclideanLin_tgcrP_eq_zero_of_dist_le A b x₀ m
            (by omega) (by simp only [Nat.dist]; omega), mul_zero], sub_zero]
  have hr_orth_v : ∀ i < t, ⟪tgcrR A b x₀ m t, tgcrV A b x₀ m i⟫_ℝ = 0 := fun i hi ↦ by
    rw [hsum_r t le_rfl, inner_sub_left, sum_inner, Finset.sum_eq_single i]
    · rw [inner_smul_left, RCLike.conj_to_real, hα_eq i hi, real_inner_self_eq_norm_sq,
        norm_tgcrV_eq_one_of_ne_zero A b x₀ m i (hnb i hi), one_pow, mul_one, sub_self]
    · intro l hl hli; rw [Finset.mem_range] at hl
      rw [inner_smul_left, RCLike.conj_to_real, tgcrV_eq_toEuclideanLin_tgcrP,
        tgcrV_eq_toEuclideanLin_tgcrP, inner_toEuclideanLin_tgcrP_eq_zero_of_dist_le A b x₀ m hli
          (by simp only [Nat.dist]; omega), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hi))
  have hr_orth_K : ∀ u ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ t,
      ⟪tgcrR A b x₀ m t, A.toEuclideanLin u⟫_ℝ = 0 := by
    intro u hu
    rw [← hr₀_lin, ← hspan] at hu
    induction hu using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨i, hi, rfl⟩
      rw [← tgcrV_eq_toEuclideanLin_tgcrP]
      exact hr_orth_v i hi
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add, inner_add_right, h1, h2, add_zero]
    | smul _ _ _ h1 => rw [map_smul, inner_smul_right, h1, mul_zero]
  refine ⟨⟨1 - X * q, hf_mem, hf_eq⟩, ⟨⟨1 - X * q, hf_mem, hf_eq.symm ▸ rfl⟩, ?_⟩⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨p, hp, rfl⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hf
  have hw_mem : (aeval A.toEuclideanLin p) r₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin r₀ t :=
    Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨p, hp, rfl⟩
  have hsplit : (aeval A.toEuclideanLin (1 - X * p)) r₀ =
      tgcrR A b x₀ m t + A.toEuclideanLin ((tgcrX A b x₀ m t - x₀) -
        (aeval A.toEuclideanLin p) r₀) := by
    rw [show aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (1 - X * p) =
        1 - A.toEuclideanLin * aeval A.toEuclideanLin p by rw [map_sub, map_one, map_mul, aeval_X],
      LinearMap.sub_apply, one_apply_eq_self, Module.End.mul_eq_comp, LinearMap.comp_apply,
      tgcrR_eq_linearResidual, Matrix.linearResidual_def, hr₀_eq]
    simp only [map_sub]; abel
  have horth := hr_orth_K _ (Submodule.sub_mem _ hx_mem hw_mem)
  have hpyth : ‖(aeval A.toEuclideanLin (1 - X * p)) r₀‖ ^ 2 =
      ‖tgcrR A b x₀ m t‖ ^ 2 +
        ‖A.toEuclideanLin ((tgcrX A b x₀ m t - x₀) - (aeval A.toEuclideanLin p) r₀)‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  nlinarith [norm_nonneg ((aeval A.toEuclideanLin (1 - X * p)) r₀),
    sq_nonneg ‖A.toEuclideanLin ((tgcrX A b x₀ m t - x₀) - (aeval A.toEuclideanLin p) r₀)‖]

/-- Unconditional residual-polynomial representation and minimal-residual optimality for `TGCR(m)`
with positive definite `A` and `0 < m` at every step `t : ℕ`. -/
theorem tgcrR_residualPoly_isLeast_of_posDef {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) (t : ℕ) :
    (∃ f ∈ Polynomial.residualPolySet ℝ t,
      tgcrR A b x₀ m t = (aeval A.toEuclideanLin f) (tgcrR A b x₀ m 0)) ∧
    IsLeast ((fun f : ℝ[X] ↦ ‖(aeval A.toEuclideanLin f) (tgcrR A b x₀ m 0)‖) ''
      Polynomial.residualPolySet ℝ t) ‖tgcrR A b x₀ m t‖ :=
  residualPoly_of_eq_gmresIterate hA.isUnit b x₀ m t (tgcrX_eq_gmresIterate_of_posDef hA b x₀ hm t)

private lemma norm_toEuclideanLin_le_l2_opNorm_mul (M : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  M.l2_opNorm_mulVec v

private lemma norm_sub_gmresIterate_le_of_residualPoly {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (hAu : IsUnit A) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) {p : ℝ[X]}
    (hp : p ∈ Polynomial.residualPolySet ℝ k) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i : I, |p.eval (hA.eigenvalues i)| ≤ M) :
    ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ ≤ M * ‖b - A.toEuclideanLin x₀‖ := by
  let U := hA.eigenvectorUnitary
  have hU_inv : (U : Matrix I I ℝ)⁻¹ = ((star U : Matrix.unitaryGroup I ℝ) : Matrix I I ℝ) :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self U)
  have hspec : A = (U : Matrix I I ℝ) * Matrix.diagonal hA.eigenvalues * (U : Matrix I I ℝ)⁻¹ := by
    rw [hU_inv]; exact hA.spectral_theorem.trans rfl
  have hop : ‖aeval A p‖ ≤ M := by
    rw [Matrix.aeval_conj_diagonal Unitary.isUnit_coe _ hspec p, hU_inv,
      CStarRing.norm_mul_coe_unitary _ (star U), CStarRing.norm_coe_unitary_mul U,
      Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hM0).mpr fun i ↦ by simpa [Real.norm_eq_abs] using hM i
  have hmin : ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ ≤
      ‖(aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) p)
        (b - A.toEuclideanLin x₀)‖ :=
    (Matrix.isLeast_residualPolySet_norm_sub_gmresIterate hAu b x₀ k).2 ⟨p, hp, rfl⟩
  rw [Matrix.aeval_toEuclideanLin_eq] at hmin
  exact hmin.trans ((norm_toEuclideanLin_le_l2_opNorm_mul (aeval A p) _).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg _)))

private lemma chebyshev_T_eval_half_add_inv {z : ℝ} (hz : z ≠ 0) :
    ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).eval ((z + z⁻¹) / 2) = (z ^ k + (z⁻¹) ^ k) / 2
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
    have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
        2 * X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.T ℝ k := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc] using
        Polynomial.Chebyshev.T_add_two ℝ k
    rw [hrec]; simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    rw [chebyshev_T_eval_half_add_inv hz (k + 1), chebyshev_T_eval_half_add_inv hz k]
    have h3 : z * (z⁻¹) ^ (k + 1) = (z⁻¹) ^ k := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    have h4 : z⁻¹ * z ^ (k + 1) = z ^ k := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    linear_combination h3 / 2 + h4 / 2

private lemma exists_chebyshev_residualPoly {κ : ℝ} (hκ : 1 < κ) {q : ℝ[X]} {d l m : ℕ}
    (hq_deg : q.natDegree ≤ d) (hdl : l * d ≤ m) (hq0 : q.eval 0 = (κ + 1) / (κ - 1)) :
    ∃ p ∈ Polynomial.residualPolySet ℝ m, ∀ t : ℝ, |q.eval t| ≤ 1 →
      |p.eval t| ≤ 2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ l := by
  have hsqrt_gt : 1 < Real.sqrt κ := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  set γ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
  have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hsqrt_gt) (by positivity)
  have hq0_γ : q.eval 0 = (γ⁻¹ + (γ⁻¹)⁻¹) / 2 := by
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (by positivity)
    have hdiff_sq : (Real.sqrt κ + 1) * (Real.sqrt κ - 1) = κ - 1 := by linear_combination hsq
    rw [hq0, inv_inv]; simp only [γ, inv_div]
    field_simp [show Real.sqrt κ + 1 ≠ 0 by positivity, sub_ne_zero.mpr hsqrt_gt.ne',
      sub_ne_zero.mpr hκ.ne']
    linear_combination 2 * (κ + 1) * hdiff_sq - 2 * (κ - 1) * hsq
  let Q : ℝ[X] := (Polynomial.Chebyshev.T ℝ l).comp q
  have hQ0_ge : (γ⁻¹) ^ l / 2 ≤ Q.eval 0 := by
    rw [show Q.eval 0 = ((γ⁻¹) ^ l + γ ^ l) / 2 by
      rw [eval_comp, hq0_γ, chebyshev_T_eval_half_add_inv (inv_ne_zero hγ_pos.ne') l, inv_inv]]
    linarith [pow_nonneg hγ_pos.le l]
  have hQ0_pos : 0 < Q.eval 0 := lt_of_lt_of_le (by positivity) hQ0_ge
  let p : ℝ[X] := C (Q.eval 0)⁻¹ * Q
  refine ⟨p, Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans
      (by rw [natDegree_comp, Polynomial.Chebyshev.natDegree_T ℝ l, Int.natAbs_natCast]
          exact (Nat.mul_le_mul_left l hq_deg).trans hdl))),
      by simp [p, inv_mul_cancel₀ hQ0_pos.ne']⟩, fun t hqt ↦ ?_⟩
  rw [show p.eval t = (Q.eval 0)⁻¹ * (Polynomial.Chebyshev.T ℝ l).eval (q.eval t) by simp [p, Q],
    abs_mul, abs_of_pos (inv_pos.mpr hQ0_pos)]
  calc
    (Q.eval 0)⁻¹ * |(Polynomial.Chebyshev.T ℝ l).eval (q.eval t)|
        ≤ (Q.eval 0)⁻¹ * 1 := mul_le_mul_of_nonneg_left
            (Polynomial.Chebyshev.abs_eval_T_real_le_one l hqt) (inv_nonneg.mpr hQ0_pos.le)
    _ ≤ ((γ⁻¹) ^ l / 2)⁻¹ := by rw [mul_one]; exact inv_anti₀ (by positivity) hQ0_ge
    _ = 2 * γ ^ l := by rw [inv_div, div_eq_mul_inv, inv_pow, inv_inv]

/-- Chebyshev residual convergence bound for `TGCR(m)` on positive definite matrices:
`‖r_k‖ ≤ 2 * ((√κ - 1) / (√κ + 1)) ^ k * ‖r_0‖` where `κ = A.l2CondNumber`. -/
theorem norm_tgcrR_le_chebyshev_l2CondNumber_of_posDef [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ I) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ‖tgcrR A b x₀ m k‖ ≤
      2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ k *
        ‖tgcrR A b x₀ m 0‖ := by
  rw [tgcrR_eq_linearResidual, Matrix.linearResidual_def,
    tgcrX_eq_gmresIterate_of_posDef hA b x₀ hm k, tgcrR_zero, Matrix.linearResidual_def]
  let lam := hA.isHermitian.eigenvalues
  let eigs := Set.range lam
  have hfin : eigs.Finite := Set.finite_range _
  have hmem_μ : sInf eigs ∈ eigs := IsCompact.sInf_mem hfin.isCompact (Set.range_nonempty _)
  have hμ_pos : 0 < sInf eigs := by rcases hmem_μ with ⟨i, hi⟩; exact hi ▸ hA.eigenvalues_pos i
  have hIcc : ∀ i : I, lam i ∈ Set.Icc (sInf eigs) (sSup eigs) := fun i ↦
    ⟨csInf_le hfin.bddBelow ⟨i, rfl⟩, le_csSup hfin.bddAbove ⟨i, rfl⟩⟩
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hμL : sInf eigs ≤ sSup eigs := (hIcc i₀).1.trans (hIcc i₀).2
  have hmin : IsLeast (spectrum ℝ A) (sInf eigs) := by
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact ⟨hmem_μ, fun _ ⟨i, hi⟩ ↦ hi ▸ (hIcc i).1⟩
  have hmax : IsGreatest (spectrum ℝ A) (sSup eigs) := by
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact ⟨IsCompact.sSup_mem hfin.isCompact (Set.range_nonempty _),
      fun _ ⟨i, hi⟩ ↦ hi ▸ (hIcc i).2⟩
  rw [hA.l2CondNumber_eq_div_of_isLeast_isGreatest hmin hmax]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Matrix.gmresIterate_zero, pow_zero, mul_one]
    linarith [norm_nonneg (b - A.toEuclideanLin x₀)]
  rcases eq_or_lt_of_le hμL with heq | hlt
  · rw [heq, div_self (heq ▸ hμ_pos.ne'), Real.sqrt_one, sub_self, zero_div, zero_pow hk0,
      mul_zero, zero_mul]
    let p : ℝ[X] := 1 - C (sSup eigs)⁻¹ * X
    have hp_mem : p ∈ Polynomial.residualPolySet ℝ k :=
      Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr ⟨C (sSup eigs)⁻¹,
        Polynomial.mem_degreeLT.mpr (degree_C_le.trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hk0))), by simp only [p, mul_comm X]⟩
    have hbound := norm_sub_gmresIterate_le_of_residualPoly hA.isHermitian hA.isUnit b x₀ k hp_mem
      le_rfl fun i ↦ by
        have hli : hA.isHermitian.eigenvalues i = sSup eigs :=
          le_antisymm (hIcc i).2 (heq ▸ (hIcc i).1)
        simp [p, hli, inv_mul_cancel₀ (heq ▸ hμ_pos.ne')]
    rwa [zero_mul] at hbound
  · set μ := sInf eigs; set L := sSup eigs; set κ := L / μ
    have hκ_gt : 1 < κ := (one_lt_div hμ_pos).mpr hlt
    have hsub_pos : 0 < L - μ := sub_pos.mpr hlt
    let ψ : ℝ[X] := C ((L + μ) / (L - μ)) - C (2 / (L - μ)) * X
    have hψ_deg : ψ.natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    have hψ0 : ψ.eval 0 = (κ + 1) / (κ - 1) := by
      have hL : L = κ * μ := (div_mul_cancel₀ L hμ_pos.ne').symm
      simp only [ψ, eval_sub, eval_C, eval_mul, eval_X, mul_zero, sub_zero]
      rw [hL]; field_simp [hμ_pos.ne', sub_ne_zero.mpr hκ_gt.ne']
    obtain ⟨p, hp_mem, hp_bd⟩ := exists_chebyshev_residualPoly (d := 1) (l := k) (m := k)
      hκ_gt hψ_deg (by omega) hψ0
    have hsqrt_gt : 1 < Real.sqrt κ := by rwa [Real.lt_sqrt zero_le_one, one_pow]
    have hM0 : 0 ≤ 2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k :=
      mul_nonneg zero_le_two
        (pow_nonneg (div_nonneg (sub_nonneg.mpr hsqrt_gt.le) (by positivity)) k)
    refine norm_sub_gmresIterate_le_of_residualPoly hA.isHermitian hA.isUnit b x₀ k hp_mem
      (M := 2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k) hM0 fun i ↦ hp_bd (lam i) ?_
    rw [show ψ.eval (lam i) = (L + μ - 2 * lam i) / (L - μ) by
        simp only [ψ, eval_sub, eval_C, eval_mul, eval_X]; ring,
      abs_div, abs_of_pos hsub_pos, div_le_one hsub_pos, abs_le]
    rcases hIcc i with ⟨h1, h2⟩; constructor <;> linarith

end ResidualPolyAndPosDefChebyshev

/-! ### 2. Symmetric Indefinite Chebyshev Bound and Counterexamples -/

section SymmetricIndefinite

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Repaired Chebyshev convergence bound for GMRES on symmetric indefinite matrices whose spectrum
lies in two equal-length intervals `[-bNeg, -aNeg] ∪ [aPos, bPos]` excluding `0`. -/
theorem norm_linearResidual_gmresIterate_le_chebyshev_indefinite {A : Matrix I I ℝ}
    (hA : A.IsSymm) (hAu : IsUnit A) {aNeg bNeg aPos bPos : ℝ}
    (haNeg : 0 < aNeg) (hNeg : aNeg ≤ bNeg) (haPos : 0 < aPos) (hPos : aPos ≤ bPos)
    (hlen : bNeg - aNeg = bPos - aPos)
    (heig : ∀ i : I, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i ∈
      Set.Icc (-bNeg) (-aNeg) ∪ Set.Icc aPos bPos)
    (b : EuclideanSpace ℝ I) (m : ℕ) :
    let κPos := bPos / aPos
    let κNeg := bNeg / aNeg
    ‖A.linearResidual b (A.gmresIterate b 0 m)‖ ≤
      2 * ((Real.sqrt (κPos * κNeg) - 1) / (Real.sqrt (κPos * κNeg) + 1)) ^ (m / 2) * ‖b‖ := by
  intro κPos κNeg
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [Matrix.linearResidual_def]
  have hr0 : b - A.toEuclideanLin 0 = b := by simp
  rcases eq_or_ne (m / 2) 0 with hm0 | hm_pos
  · rw [hm0, pow_zero, mul_one]
    have h1 := norm_sub_gmresIterate_le_of_residualPoly hHerm hAu b 0 m
      (Polynomial.one_mem_residualPolySet (R := ℝ) m) zero_le_one (fun _ ↦ by simp)
    rw [hr0, one_mul] at h1; linarith [norm_nonneg b]
  have hm_ge2 : 2 ≤ m := by omega
  rcases eq_or_lt_of_le hPos with hPosEq | hPosLt
  · have hNegEq : aNeg = bNeg := by linarith
    have hκ : κPos * κNeg = 1 := by
      simp only [κPos, κNeg, ← hPosEq, ← hNegEq, div_self haPos.ne', div_self haNeg.ne', mul_one]
    rw [hκ, Real.sqrt_one, sub_self, zero_div, zero_pow hm_pos, mul_zero, zero_mul]
    let p : ℝ[X] := (1 + C aNeg⁻¹ * X) * (1 - C aPos⁻¹ * X)
    have hp_deg : p.natDegree ≤ 2 := by
      have h1 : (1 + C aNeg⁻¹ * X).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
      have h2 : (1 - C aPos⁻¹ * X).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
      exact natDegree_mul_le.trans (by omega)
    have hp_mem : p ∈ Polynomial.residualPolySet ℝ m := Polynomial.mem_residualPolySet_iff.mpr
      ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le (hp_deg.trans hm_ge2)), by simp [p]⟩
    have hbound := norm_sub_gmresIterate_le_of_residualPoly hHerm hAu b 0 m hp_mem le_rfl fun i ↦ by
      rcases heig i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [p, show hHerm.eigenvalues i = -aNeg by linarith, inv_mul_cancel₀ haNeg.ne']
      · simp [p, show hHerm.eigenvalues i = aPos by linarith, inv_mul_cancel₀ haPos.ne']
    rwa [zero_mul] at hbound
  · have hNegLt : aNeg < bNeg := by linarith
    set s := (aPos - aNeg) / 2; set α := (aPos + aNeg) / 2; set β := (bPos + bNeg) / 2
    have hα_pos : 0 < α := by dsimp [α]; linarith
    have hαβ : α < β := by dsimp [α, β]; linarith
    have hden_pos : 0 < β ^ 2 - α ^ 2 := by nlinarith
    have hκ_gt : 1 < κPos * κNeg := by
      have h1 : 1 < κPos := (one_lt_div haPos).mpr hPosLt
      have h2 : 1 < κNeg := (one_lt_div haNeg).mpr hNegLt
      nlinarith
    let q : ℝ[X] := C ((β ^ 2 + α ^ 2) / (β ^ 2 - α ^ 2)) -
      C (2 / (β ^ 2 - α ^ 2)) * (X - C s) ^ 2
    have hq_deg : q.natDegree ≤ 2 := by
      have hlin : (X - C s).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      exact (natDegree_sub_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))))
    have hq0 : q.eval 0 = (κPos * κNeg + 1) / (κPos * κNeg - 1) := by
      have hαs : α ^ 2 - s ^ 2 = aPos * aNeg := by dsimp [α, s]; ring
      have hβs : β ^ 2 - s ^ 2 = bPos * bNeg := by
        have h1 : β + s = bPos := by dsimp [β, s]; linarith
        have h2 : β - s = bNeg := by dsimp [β, s]; linarith
        linear_combination (β - s) * h1 + bPos * h2
      have hnum : β ^ 2 + α ^ 2 - 2 * s ^ 2 = bPos * bNeg + aPos * aNeg := by
        linear_combination hβs + hαs
      have hden : β ^ 2 - α ^ 2 = bPos * bNeg - aPos * aNeg := by linear_combination hβs - hαs
      rw [show q.eval 0 = (β ^ 2 + α ^ 2 - 2 * s ^ 2) / (β ^ 2 - α ^ 2) by
        simp only [q, eval_sub, eval_C, eval_mul, eval_pow, eval_X]; ring, hnum, hden]
      dsimp [κPos, κNeg]
      field_simp [haPos.ne', haNeg.ne', sub_ne_zero.mpr hκ_gt.ne',
        show bPos * bNeg - aPos * aNeg ≠ 0 by rw [← hden]; exact hden_pos.ne']
    obtain ⟨p, hp_mem, hp_bd⟩ := exists_chebyshev_residualPoly (d := 2) (l := m / 2) (m := m)
      hκ_gt hq_deg (by omega) hq0
    have hsqrt_gt : 1 < Real.sqrt (κPos * κNeg) := by rwa [Real.lt_sqrt zero_le_one, one_pow]
    have hM0 : 0 ≤ 2 * ((Real.sqrt (κPos * κNeg) - 1) / (Real.sqrt (κPos * κNeg) + 1)) ^ (m / 2) :=
      mul_nonneg zero_le_two
        (pow_nonneg (div_nonneg (sub_nonneg.mpr hsqrt_gt.le) (by positivity)) _)
    have hbound := norm_sub_gmresIterate_le_of_residualPoly hHerm hAu b 0 m hp_mem
      (M := 2 * ((Real.sqrt (κPos * κNeg) - 1) / (Real.sqrt (κPos * κNeg) + 1)) ^ (m / 2)) hM0
      fun i ↦ hp_bd (hHerm.eigenvalues i) ?_
    · rwa [hr0] at hbound
    · rw [show q.eval (hHerm.eigenvalues i) =
            (β ^ 2 + α ^ 2 - 2 * (hHerm.eigenvalues i - s) ^ 2) / (β ^ 2 - α ^ 2) by
            simp only [q, eval_sub, eval_C, eval_mul, eval_pow, eval_X]; ring,
        abs_div, abs_of_pos hden_pos, div_le_one hden_pos, abs_le]
      have hsq : α ^ 2 ≤ (hHerm.eigenvalues i - s) ^ 2 ∧ (hHerm.eigenvalues i - s) ^ 2 ≤ β ^ 2 := by
        rcases heig i with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : α ≤ s - hHerm.eigenvalues i := by dsimp [α, s]; linarith
          have : s - hHerm.eigenvalues i ≤ β := by dsimp [β, s]; linarith
          exact ⟨by nlinarith, by nlinarith⟩
        · have : α ≤ hHerm.eigenvalues i - s := by dsimp [α, s]; linarith
          have : hHerm.eigenvalues i - s ≤ β := by dsimp [β, s]; linarith
          exact ⟨by nlinarith, by nlinarith⟩
      constructor <;> linarith

/-- Repaired indefinite Chebyshev bound for `TGCR(k)` at step `m ≤ k` under non-breakdown. -/
theorem norm_tgcrR_le_chebyshev_indefinite {A : Matrix I I ℝ} (hA : A.IsSymm) (hAu : IsUnit A)
    {aNeg bNeg aPos bPos : ℝ} (haNeg : 0 < aNeg) (hNeg : aNeg ≤ bNeg) (haPos : 0 < aPos)
    (hPos : aPos ≤ bPos) (hlen : bNeg - aNeg = bPos - aPos)
    (heig : ∀ i : I, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i ∈
      Set.Icc (-bNeg) (-aNeg) ∪ Set.Icc aPos bPos)
    (b : EuclideanSpace ℝ I) {k m : ℕ} (hmk : m ≤ k)
    (hnb : ∀ i < m, tgcrV A b 0 k i ≠ 0) :
    let κPos := bPos / aPos
    let κNeg := bNeg / aNeg
    ‖tgcrR A b 0 k m‖ ≤
      2 * ((Real.sqrt (κPos * κNeg) - 1) / (Real.sqrt (κPos * κNeg) + 1)) ^ (m / 2) * ‖b‖ := by
  have hleast : IsLeast ((fun f : ℝ[X] ↦ ‖(aeval A.toEuclideanLin f) (tgcrR A b 0 k 0)‖) ''
      Polynomial.residualPolySet ℝ m) ‖b - A.toEuclideanLin (A.gmresIterate b 0 m)‖ := by
    simpa only [tgcrR_zero, Matrix.linearResidual_def] using
      Matrix.isLeast_residualPolySet_norm_sub_gmresIterate hAu b 0 m
  have hnorm_eq : ‖tgcrR A b 0 k m‖ = ‖A.linearResidual b (A.gmresIterate b 0 m)‖ := by
    rw [Matrix.linearResidual_def]
    exact (tgcrR_residualPoly_isLeast_of_le A b 0 hmk hnb).2.unique hleast
  rw [hnorm_eq]
  exact norm_linearResidual_gmresIterate_le_chebyshev_indefinite hA hAu haNeg hNeg haPos hPos
    hlen heig b m

/-- Repaired indefinite Chebyshev bound for `TGCR(k)` at any step `m : ℕ` (`0 < k`, including
`m > k`) under non-breakdown of `TGCR(1)`. -/
theorem norm_tgcrR_le_chebyshev_indefinite_of_alpha_ne_zero {A : Matrix I I ℝ}
    (hA : A.IsSymm) (hAu : IsUnit A) {aNeg bNeg aPos bPos : ℝ}
    (haNeg : 0 < aNeg) (hNeg : aNeg ≤ bNeg) (haPos : 0 < aPos) (hPos : aPos ≤ bPos)
    (hlen : bNeg - aNeg = bPos - aPos)
    (heig : ∀ i : I, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i ∈
      Set.Icc (-bNeg) (-aNeg) ∪ Set.Icc aPos bPos)
    (b : EuclideanSpace ℝ I) {k : ℕ} (hk : 0 < k) (m : ℕ)
    (hnb : ∀ i < m, tgcrAlpha A b 0 1 i ≠ 0) :
    let κPos := bPos / aPos
    let κNeg := bNeg / aNeg
    ‖tgcrR A b 0 k m‖ ≤
      2 * ((Real.sqrt (κPos * κNeg) - 1) / (Real.sqrt (κPos * κNeg) + 1)) ^ (m / 2) * ‖b‖ := by
  let M := max m 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right m 1)
  have hr_eq : tgcrR A b 0 k m = tgcrR A b 0 M m :=
    (tgcrX_eq_tgcrX_one_and_tgcrR_eq_tgcrR_one_of_isSymm hA b 0 hk m).2.trans
      (tgcrX_eq_tgcrX_one_and_tgcrR_eq_tgcrR_one_of_isSymm hA b 0 hM_pos m).2.symm
  rw [hr_eq]
  exact norm_tgcrR_le_chebyshev_indefinite hA hAu haNeg hNeg haPos hPos hlen heig b
    (le_max_left m 1) fun i hi ↦
      tgcrV_ne_zero_of_tgcrAlpha_one_ne_zero hA b 0 hM_pos
        (fun j hj ↦ hnb j (lt_of_le_of_lt hj hi))

private lemma inner_inv_norm_smul_smul_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r w u : E) :
    ⟪r, ‖w‖⁻¹ • w⟫_ℝ • (‖w‖⁻¹ • u) = (⟪r, w⟫_ℝ / ⟪w, w⟫_ℝ) • u := by
  rw [inner_smul_right, smul_smul, real_inner_self_eq_norm_sq, div_eq_mul_inv, sq, mul_inv]
  congr 1; ring

/-- Counterexample showing that symmetric indefinite `TGCR` can stagnate after `α₁ = 0` (`r₁ ≠ 0`,
`⟪r₁, A r₁⟫ = 0`), violating the indefinite Chebyshev bound without a non-breakdown hypothesis. -/
theorem tgcr_indefinite_stagnation_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 3]
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![36, 9, -6]
    A.IsSymm ∧ IsUnit A ∧
      tgcrR A b 0 4 4 = WithLp.toLp 2 ![8, 16, 8] ∧
      ‖tgcrR A b 0 4 4‖ / ‖b‖ >
        2 * ((Real.sqrt (3 * 1) - 1) / (Real.sqrt (3 * 1) + 1)) ^ (4 / 2) := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 3]
  set b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![36, 9, -6]
  have hsymm : A.IsSymm := Matrix.isSymm_diagonal _
  have hA : IsUnit A :=
    A.isUnit_iff_isUnit_det.mpr (by simp [A, Matrix.det_diagonal, Fin.prod_univ_three])
  have hact (x y z : ℝ) : A.toEuclideanLin (WithLp.toLp 2 ![x, y, z]) =
      WithLp.toLp 2 ![x, -y, 3 * z] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [A, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hinner3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
      ⟪(WithLp.toLp 2 ![x₁, y₁, z₁] : EuclideanSpace ℝ (Fin 3)),
        WithLp.toLp 2 ![x₂, y₂, z₂]⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hnorm3 (x y z : ℝ) :
      ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ =
        Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  have hr1 : tgcrR A b 0 1 1 = WithLp.toLp 2 ![8, 16, 8] := by
    rw [tgcrR_succ, tgcrAlpha_def, tgcrR_zero, tgcrV_zero, Matrix.linearResidual_zero_right,
      inner_inv_norm_smul_smul_aux, hact, hinner3, hinner3]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [b] <;> norm_num
  have hα0_ne : tgcrAlpha A b 0 1 0 ≠ 0 := fun h0 ↦ by
    have h1 : tgcrR A b 0 1 1 = b := by rw [tgcrR_succ, h0, zero_smul, sub_zero]; simp
    have hc := congrFun (congrArg WithLp.ofLp (hr1.symm.trans h1)) 0; norm_num [b] at hc
  have hα1 : tgcrAlpha A b 0 1 1 = 0 := by
    have hAr1_orth : ⟪A.toEuclideanLin (tgcrR A b 0 1 1), tgcrV A b 0 1 0⟫_ℝ = 0 := by
      rw [hr1, tgcrV_zero, Matrix.linearResidual_zero_right, inner_smul_right, hact, hact, hinner3]
      norm_num
    have hpre0 : (tgcrPreVec A b 0 1 0).2 = A.toEuclideanLin (tgcrR A b 0 1 1) := by
      rw [tgcrPreVec_eq_mgs_v]
      simp only [tgcrMGSLoop_succ, tgcrMGSLoop_zero, add_zero, hAr1_orth, zero_smul, sub_zero]
    rw [tgcrAlpha_def, tgcrV_succ, hpre0, inner_smul_right, hr1, hact, hinner3]; norm_num
  have hr4 : tgcrR A b 0 4 4 = WithLp.toLp 2 ![8, 16, 8] :=
    ((tgcr_symm_stagnation_of_tgcrAlpha_eq_zero hsymm b 0 (by omega : 0 < 4)
      (fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        exact hα0_ne) hα1).2 4 (by omega)).2.1.trans hr1
  refine ⟨hsymm, hA, hr4, ?_⟩
  rw [hr4, hnorm3, hnorm3]
  have hs3_lt : Real.sqrt 3 < 18 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hrat_lt : (Real.sqrt (3 * 1) - 1) / (Real.sqrt (3 * 1) + 1) < 3 / 10 := by
    rw [mul_one, div_lt_iff₀ (by positivity)]; linarith
  have hrat_nn : 0 ≤ (Real.sqrt (3 * 1) - 1) / (Real.sqrt (3 * 1) + 1) :=
    div_nonneg (sub_nonneg.mpr (by rw [mul_one, Real.le_sqrt zero_le_one (by norm_num)]; norm_num))
      (by positivity)
  have hrhs_lt : 2 * ((Real.sqrt (3 * 1) - 1) / (Real.sqrt (3 * 1) + 1)) ^ (4 / 2) < 1 / 5 := by
    have hsq : ((Real.sqrt (3 * 1) - 1) / (Real.sqrt (3 * 1) + 1)) ^ 2 < (3 / 10) ^ 2 := by
      nlinarith
    norm_num at hsq ⊢; linarith
  have hlhs_gt : (1 : ℝ) / 5 < Real.sqrt (8 ^ 2 + 16 ^ 2 + 8 ^ 2) /
      Real.sqrt (36 ^ 2 + 9 ^ 2 + (-6) ^ 2) := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) <| by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  linarith

/-- Counterexample showing that even minimal-residual GMRES violates the indefinite Chebyshev
formula when the positive and negative spectral intervals have unequal lengths. -/
theorem gmres_indefinite_unequal_length_counterexample :
    let d : Fin 4 → ℝ := ![-101 / 100, -1, 1 / 1000, 101 / 100000]
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d
    let b : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
    A.IsSymm ∧ IsUnit A ∧
      ‖A.linearResidual b (A.gmresIterate b 0 2)‖ / ‖b‖ >
        2 * ((Real.sqrt ((101 / 100) * (101 / 100)) - 1) /
          (Real.sqrt ((101 / 100) * (101 / 100)) + 1)) ^ (2 / 2) := by
  dsimp only
  set d : Fin 4 → ℝ := ![-101 / 100, -1, 1 / 1000, 101 / 100000]
  set A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d
  set b : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
  have hsymm : A.IsSymm := Matrix.isSymm_diagonal d
  have hA : IsUnit A := A.isUnit_iff_isUnit_det.mpr (by
    simp only [A, d, Matrix.det_diagonal, Fin.prod_univ_four]; norm_num)
  have hnorm_b : ‖b‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show ‖(1 : ℝ)‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hpoly_lb : ∀ p ∈ Polynomial.residualPolySet ℝ 2,
      (1 : ℝ) / 2 ≤ ‖(aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 4))) p) b‖ := by
    intro p hp
    rcases Polynomial.mem_residualPolySet_iff.mp hp with ⟨hdeg, hp0⟩
    have hnat : p.natDegree ≤ 2 :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hdeg)
    have hquad : ∀ x : ℝ, p.eval x = 1 + p.coeff 1 * x + p.coeff 2 * x ^ 2 := fun x ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hnat)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        mul_one, pow_one, Polynomial.coeff_zero_eq_eval_zero, hp0]
    have hcomp : ∀ i : Fin 4,
        |p.eval (d i)| ≤
          ‖(aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 4))) p) b‖ := fun i ↦ by
      have haev : aeval A p = Matrix.diagonal (fun j : Fin 4 ↦ p.eval (d j)) := by
        simpa using Matrix.aeval_conj_diagonal (V := (1 : Matrix (Fin 4) (Fin 4) ℝ))
          isUnit_one d (by simp [A]) p
      rw [Matrix.aeval_toEuclideanLin_eq, haev]
      have hle := PiLp.norm_apply_le
        ((Matrix.diagonal (fun j : Fin 4 ↦ p.eval (d j))).toEuclideanLin b) i
      have hcoord : ((Matrix.diagonal (fun j : Fin 4 ↦ p.eval (d j))).toEuclideanLin b).ofLp i =
          p.eval (d i) := by
        change (Matrix.diagonal (fun j : Fin 4 ↦ p.eval (d j)) *ᵥ b.ofLp) i = p.eval (d i)
        rw [Matrix.mulVec_diagonal]; fin_cases i <;> simp [b]
      simpa [hcoord, Real.norm_eq_abs] using hle
    have h0 := hcomp 0; have h1 := hcomp 1; have h2 := hcomp 2
    have hlin : (-100 / 1011 : ℝ) * p.eval (d 0) + (101 / 1001 : ℝ) * p.eval (d 1) +
        (1010000 / (1011 * 1001) : ℝ) * p.eval (d 2) = 1 := by
      rw [hquad (d 0), hquad (d 1), hquad (d 2)]
      simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have htri : (1 : ℝ) ≤ (100 / 1011 : ℝ) * |p.eval (d 0)| + (101 / 1001 : ℝ) * |p.eval (d 1)| +
        (1010000 / (1011 * 1001) : ℝ) * |p.eval (d 2)| := by
      have habs : ∀ x : ℝ, x ≤ |x| ∧ -x ≤ |x| := fun x ↦ ⟨le_abs_self x, neg_le_abs x⟩
      have := habs (p.eval (d 0)); have := habs (p.eval (d 1)); have := habs (p.eval (d 2))
      nlinarith
    nlinarith
  rcases (Matrix.isLeast_residualPolySet_norm_sub_gmresIterate hA b 0 2).1 with ⟨p, hp, hp_eq⟩
  have hres_ge : (1 : ℝ) / 2 ≤ ‖A.linearResidual b (A.gmresIterate b 0 2)‖ := by
    rw [Matrix.linearResidual_def, ← hp_eq]; simpa using hpoly_lb p hp
  refine ⟨hsymm, hA, ?_⟩
  rw [hnorm_b, show Real.sqrt ((101 / 100 : ℝ) * (101 / 100)) = 101 / 100 by
    rw [← sq, Real.sqrt_sq (by norm_num)]]
  norm_num; linarith

end SymmetricIndefinite

end Papers.arxiv_2210_12573
