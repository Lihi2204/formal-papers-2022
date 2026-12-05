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

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.Probability.SpikedSampleCovariance.OperatorNormBounds
public import Papers.arxiv_2209_02873.ConstantCoeffSpectrum
public import Papers.arxiv_2209_02873.Defs
public import Papers.arxiv_2209_02873.GramMatrix
public import Papers.arxiv_2209_02873.SpecialPDEs

import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Papers.arxiv_2209_02873.SchemeMatrixEquiv
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral Norm of `X⁻¹`, Gershgorin Lower Bounds, and Schur's Test for `Y`

Formalization of the singular-value/minimum-eigenvalue formula, the
Gershgorin inverse-norm upper bound, equality counterexamples for strict `<`
in line 942, explicit `O(dv)` bounds `‖X⁻¹‖ ≤ (12/7) dv` and `‖X₁⁻¹‖ ≤ √(12/5) dv`, and
Schur's-test bound `\label{eq:normy}` for `Y` from Section 4 of `arXiv:2209.02873v1`.

## Main declarations (in `Papers.arxiv_2209_02873`)

* `posDef_l2_opNorm_inv_eq_inv_minEigenvalue`,
  `l2_opNorm_inv_sq_eq_l2_opNorm_inv_mul_transpose`,
  `l2_opNorm_inv_compactMatX_eq_inv_sqrt_minEigenvalue`.
* `le_minEigenvalue_of_forall_le_rowDomMargin`,
  `l2_opNorm_inv_compactMatX_le_of_pos_le_rowDomMargin`.
* `eq_normx_equality_benchmark_two`, `eq_normx_equality_pure_diffusion_three`.
* `rowDomMargin_gramMatX_ge_of_abs_mul_gamma_le_one`,
  `l2_opNorm_inv_compactMatX_le_twelve_div_seven`,
  `l2_opNorm_inv_constMatX1_le`,
  `l2_opNorm_compactMatY_le_of_row_col_bounds`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v1`), Section 4:
  - `\label{eq:xinvnorm}` -> `l2_opNorm_inv_compactMatX_eq_inv_sqrt_minEigenvalue`
  - `\label{eq:normx}` -> `l2_opNorm_inv_compactMatX_le_of_pos_le_rowDomMargin`
  - `\label{eq:normy}` -> `l2_opNorm_compactMatY_le_of_row_col_bounds`

## Formalization Notes

* `\label{eq:normx}` (line 942) prints strict `<`, whereas equality holds both at `N = 2`
  (`eq_normx_equality_benchmark_two`) and at `N = 3` for pure diffusion
  (`eq_normx_equality_pure_diffusion_three`).
-/

public section

namespace Papers.arxiv_2209_02873

open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### 1. Spectral Norm of `X⁻¹`, Gershgorin Lower Bound, and `\label{eq:normx}` -/

section InverseNormAndGershgorin

/-- For any nonempty finite real positive-definite matrix `A`, `‖A⁻¹‖` equals the reciprocal of
its minimum eigenvalue. -/
theorem posDef_l2_opNorm_inv_eq_inv_minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ‖A⁻¹‖ = (Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues)⁻¹ := by
  let μ := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
  obtain ⟨i_min, -, hi_min⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
  have hμ_pos : 0 < μ := by
    change 0 < Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
    rw [hi_min]
    exact hA.eigenvalues_pos i_min
  let U := hA.isHermitian.eigenvectorUnitary
  let dinv : ι → ℝ := fun i ↦ (hA.isHermitian.eigenvalues i)⁻¹
  have hAinv_eq : A⁻¹ = (U : Matrix ι ι ℝ) * Matrix.diagonal dinv * star (U : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    have hd_mul :
        Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) *
          Matrix.diagonal dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, dinv, Function.comp_apply,
          RCLike.ofReal_real_eq_id, id_eq]
        exact mul_inv_cancel₀ (hA.eigenvalues_pos i).ne'
      · simp [hij]
    conv_lhs => rw [hA.isHermitian.spectral_theorem]
    simp only [U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Matrix ι ι ℝ)) (U : Matrix ι ι ℝ),
      Unitary.star_mul_self_of_mem U.prop, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal dinv), hd_mul, Matrix.one_mul,
      Unitary.mul_star_self_of_mem U.prop]
  rw [hAinv_eq, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hμ_pos.le)).mpr fun i ↦ ?_) ?_
  · change ‖(hA.isHermitian.eigenvalues i)⁻¹‖ ≤ μ⁻¹
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (hA.eigenvalues_pos i)]
    exact inv_anti₀ hμ_pos (Finset.inf'_le _ (Finset.mem_univ i))
  · have hle := norm_le_pi_norm dinv i_min
    change ‖(hA.isHermitian.eigenvalues i_min)⁻¹‖ ≤ ‖dinv‖ at hle
    rwa [← hi_min, Real.norm_eq_abs, abs_inv, abs_of_pos hμ_pos] at hle

/-- For any real square matrix `X`, `‖X⁻¹‖ ^ 2 = ‖(X * Xᵀ)⁻¹‖`. -/
theorem l2_opNorm_inv_sq_eq_l2_opNorm_inv_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) :
    ‖X⁻¹‖ ^ 2 = ‖(X * Xᵀ)⁻¹‖ := by
  have hsq : ‖X⁻¹‖ ^ 2 = ‖(X⁻¹)ᴴ * X⁻¹‖ := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self X⁻¹]
  have hinv : (X⁻¹)ᴴ * X⁻¹ = (X * Xᵀ)⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv,
      Matrix.mul_inv_rev]
  rw [hsq, hinv]

/-- Exact singular-value / minimum-eigenvalue formula: for `N ≥ 2` and
`IsUnit (P.compactMatX N dv)`, `‖(P.compactMatX N dv)⁻¹‖` equals the reciprocal square root of
the minimum eigenvalue of `gramMatX P N dv`. -/
theorem l2_opNorm_inv_compactMatX_eq_inv_sqrt_minEigenvalue (P : CompactConvDiffPDE)
    {N : ℕ} (hN : 2 ≤ N) {dv : ℝ} (hX : IsUnit (P.compactMatX N dv)) :
    have : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
    let hP := gramMatX_posDef_of_isUnit P hX
    ‖(P.compactMatX N dv)⁻¹‖ =
      (Real.sqrt (Finset.univ.inf' Finset.univ_nonempty hP.isHermitian.eigenvalues))⁻¹ := by
  have : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
  set hP := gramMatX_posDef_of_isUnit P hX
  have hsq : ‖(P.compactMatX N dv)⁻¹‖ ^ 2 =
      ((Finset.univ.inf' Finset.univ_nonempty hP.isHermitian.eigenvalues)⁻¹) := by
    rw [l2_opNorm_inv_sq_eq_l2_opNorm_inv_mul_transpose, ← gramMatX_def P N dv]
    exact posDef_l2_opNorm_inv_eq_inv_minEigenvalue hP
  have hsqrt := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_inv] at hsqrt
  exact hsqrt

/-- Gershgorin lower bound on the minimum eigenvalue of a positive-definite real matrix `A`:
if `δ ≤ A.rowDomMargin l` for all `l`, then `δ ≤ minEigenvalue A`. -/
theorem le_minEigenvalue_of_forall_le_rowDomMargin {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) {δ : ℝ}
    (hδ : ∀ l : ι, δ ≤ A.rowDomMargin l) :
    δ ≤ Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues := by
  rw [Finset.le_inf'_iff]
  intro i _
  let lam := hA.isHermitian.eigenvalues i
  have heig : Module.End.HasEigenvalue (Matrix.toLin' A) lam := by
    let b := hA.isHermitian.eigenvectorBasis
    have hv0 : (b i).ofLp ≠ 0 := by
      intro h0
      have h1 : ‖b i‖ = 1 := hA.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one i
      have hn : ‖b i‖ = 0 := norm_eq_zero.mpr (WithLp.ofLp_injective 2 h0)
      linarith
    have hv : Matrix.toLin' A (b i).ofLp = lam • (b i).ofLp := by
      ext j
      exact congr_fun (hA.isHermitian.mulVec_eigenvectorBasis i) j
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    have hker : (b i).ofLp ∈ Module.End.eigenspace (Matrix.toLin' A) lam :=
      Module.End.mem_eigenspace_iff.mpr hv
    rw [hbot, Submodule.mem_bot] at hker
    exact hv0 hker
  obtain ⟨l, hl⟩ := eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm, ← Matrix.offDiagRowSum_def] at hl
  have hdiag_nn : 0 ≤ A l l := (hA.diag_pos (i := l)).le
  have hmar : A.rowDomMargin l = A l l - A.offDiagRowSum l := by
    rw [Matrix.rowDomMargin_def, Real.norm_eq_abs, abs_of_nonneg hdiag_nn]
  have hle : A l l - lam ≤ A.offDiagRowSum l := (le_abs_self _).trans hl
  linarith [hδ l, hmar]

/-- Non-strict Gershgorin inverse-norm upper bound: if `0 < δ ≤ (gramMatX P N dv).rowDomMargin l`
for every `l`, then `‖(P.compactMatX N dv)⁻¹‖ ≤ (Real.sqrt δ)⁻¹`. -/
theorem l2_opNorm_inv_compactMatX_le_of_pos_le_rowDomMargin (P : CompactConvDiffPDE)
    {N : ℕ} (hN : 2 ≤ N) {dv : ℝ} (hX : IsUnit (P.compactMatX N dv)) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ : ∀ l : Fin (N - 1), δ ≤ (gramMatX P N dv).rowDomMargin l) :
    ‖(P.compactMatX N dv)⁻¹‖ ≤ (Real.sqrt δ)⁻¹ := by
  have : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
  set hP := gramMatX_posDef_of_isUnit P hX
  rw [l2_opNorm_inv_compactMatX_eq_inv_sqrt_minEigenvalue P hN hX]
  exact inv_anti₀ (Real.sqrt_pos.mpr hδ_pos)
    (Real.sqrt_le_sqrt (le_minEigenvalue_of_forall_le_rowDomMargin hP hδ))

/-- Equality in the Gershgorin inverse-norm bound at `N = 2`: for `paperBenchmarkPDE` and `dv > 0`,
`X = [5 / (6 dv)]` is `1 × 1`, so its off-diagonal row sum vanishes and
`‖X⁻¹‖ = (Real.sqrt ((gramMatX paperBenchmarkPDE 2 dv).rowDomMargin 0))⁻¹`. -/
theorem eq_normx_equality_benchmark_two {dv : ℝ} (hdv : 0 < dv) :
    let P_mat := gramMatX paperBenchmarkPDE 2 dv
    ‖(paperBenchmarkPDE.compactMatX 2 dv)⁻¹‖ = (Real.sqrt (P_mat.rowDomMargin 0))⁻¹ := by
  intro P_mat
  have hX : IsUnit (paperBenchmarkPDE.compactMatX 2 dv) :=
    (paperBenchmarkPDE_compactMatX_isStrictlyRowDiagDominant (by decide) hdv).2
  have h1 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  rw [l2_opNorm_inv_compactMatX_eq_inv_sqrt_minEigenvalue paperBenchmarkPDE (by decide) hX]
  congr 1
  set hP := gramMatX_posDef_of_isUnit paperBenchmarkPDE hX
  have hmin_eq : Finset.univ.inf' Finset.univ_nonempty hP.isHermitian.eigenvalues = P_mat 0 0 := by
    have heig0 : hP.isHermitian.eigenvalues 0 = P_mat 0 0 := by
      have hspec : (Finset.univ : Finset (Fin 1)).sum hP.isHermitian.eigenvalues =
          Matrix.trace P_mat := hP.isHermitian.trace_eq_sum_eigenvalues.symm
      rw [h1, Finset.sum_singleton] at hspec
      simpa [Matrix.trace] using hspec
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq heig0) ?_
    rw [Finset.le_inf'_iff]
    intro j _
    fin_cases j
    exact heig0.ge
  have hoff0 : P_mat.offDiagRowSum 0 = 0 := by
    rw [Matrix.offDiagRowSum_def, h1, Finset.erase_singleton, Finset.sum_empty]
  have hmar : P_mat.rowDomMargin 0 = P_mat 0 0 := by
    rw [Matrix.rowDomMargin_def, hoff0, sub_zero, Real.norm_eq_abs,
      abs_of_pos (hP.diag_pos (i := 0))]
  rw [hmin_eq, hmar]

/-- Equality in the Gershgorin inverse-norm bound at `N = 3`: for pure diffusion `a(z) = 0`,
`b(z) = 1` on `[0, 1]` and `dv > 0`, `X` is symmetric `2 × 2` with `q = 5/(6 dv)` and
`p = r = 1/(12 dv)`. Every row of `gramMatX` has margin `9 / (16 dv²)`, and `(1, -1)` is an
eigenvector with eigenvalue `9 / (16 dv²)`, so `‖X⁻¹‖ = (Real.sqrt (9 / (16 * dv ^ 2)))⁻¹`. -/
theorem eq_normx_equality_pure_diffusion_three {dv : ℝ} (hdv : 0 < dv) :
    let P_pde : CompactConvDiffPDE :=
      { a := fun _ ↦ 0
        b := fun _ ↦ 1
        zLeft := 0
        zRight := 1
        eps := 1 / 2
        hz := by norm_num
        heps := by norm_num
        hb_pos := fun _ _ ↦ by norm_num
        ha_c2 := contDiffOn_const
        hb_c2 := contDiffOn_const }
    let P_mat := gramMatX P_pde 3 dv
    (∀ l : Fin 2, P_mat.rowDomMargin l = 9 / (16 * dv ^ 2)) ∧
      ‖(P_pde.compactMatX 3 dv)⁻¹‖ = (Real.sqrt (9 / (16 * dv ^ 2)))⁻¹ := by
  intro P_pde P_mat
  have ha : P_pde.a = fun _ ↦ 0 := rfl
  have hb : P_pde.b = fun _ ↦ 1 := rfl
  have hγ : ∀ k : Fin 2, |P_pde.dz 3 * P_pde.gammaCoeff 3 (k.1 + 1)| < 2 := fun k ↦ by
    rw [CompactConvDiffPDE.gammaCoeff_def, ha, hb, centralDiff1_apply]
    simp
  have hX : IsUnit (P_pde.compactMatX 3 dv) :=
    P_pde.compactMatX_isUnit_of_abs_mul_gamma_lt_two hdv hγ
  have hp_eq : ∀ i : ℕ, P_pde.pCoeff 3 dv i = 1 / (12 * dv) := fun i ↦ by
    rw [CompactConvDiffPDE.pCoeff_def, CompactConvDiffPDE.gammaCoeff_def, ha, hb,
      centralDiff1_apply]
    simp; ring
  have hq_eq : ∀ i : ℕ, P_pde.qCoeff 3 dv i = 5 / (6 * dv) := fun i ↦ by
    rw [CompactConvDiffPDE.qCoeff_def]
  have hr_eq : ∀ i : ℕ, P_pde.rCoeff 3 dv i = 1 / (12 * dv) := fun i ↦ by
    rw [CompactConvDiffPDE.rCoeff_def, CompactConvDiffPDE.gammaCoeff_def, ha, hb,
      centralDiff1_apply]
    simp; ring
  have hP00 : P_mat 0 0 = 101 / (144 * dv ^ 2) := by
    change gramMatX P_pde 3 dv 0 0 = _
    rw [gramMatX_apply]
    simp only [Fin.isValue, ↓reduceIte, Fin.val_zero, lt_self_iff_false, zero_add, Nat.reduceSub,
      Nat.one_lt_ofNat, hq_eq, hr_eq]
    ring
  have hP11 : P_mat 1 1 = 101 / (144 * dv ^ 2) := by
    change gramMatX P_pde 3 dv 1 1 = _
    rw [gramMatX_apply]
    simp only [Fin.isValue, ↓reduceIte, Fin.val_one, Nat.zero_lt_succ, Nat.reduceAdd,
      Nat.reduceSub, lt_self_iff_false, hp_eq, hq_eq]
    ring
  have hP01 : P_mat 0 1 = 20 / (144 * dv ^ 2) := by
    change gramMatX P_pde 3 dv 0 1 = _
    rw [gramMatX_apply]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, zero_add, Fin.val_one,
      hq_eq, hp_eq, hr_eq]
    ring
  have hP10 : P_mat 1 0 = 20 / (144 * dv ^ 2) := by
    change gramMatX P_pde 3 dv 1 0 = _
    rw [gramMatX_apply]
    have c0 : (1 : Fin 2) ≠ 0 := by decide
    have c1 : ¬ ((1 : ℕ) + 1 = 0) := by decide
    simp only [Fin.isValue, c0, ↓reduceIte, Fin.val_one, Fin.val_zero, c1, zero_add,
      hq_eq, hp_eq, hr_eq]
    ring
  have hmar : ∀ l : Fin 2, P_mat.rowDomMargin l = 9 / (16 * dv ^ 2) := fun l ↦ by
    fin_cases l
    · change P_mat.rowDomMargin 0 = _
      rw [Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def]
      have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      rw [he0, Finset.sum_singleton, Real.norm_eq_abs, Real.norm_eq_abs, hP00, hP01,
        abs_of_pos (by positivity), abs_of_pos (by positivity)]
      ring
    · change P_mat.rowDomMargin 1 = _
      rw [Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def]
      have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      rw [he1, Finset.sum_singleton, Real.norm_eq_abs, Real.norm_eq_abs, hP11, hP10,
        abs_of_pos (by positivity), abs_of_pos (by positivity)]
      ring
  refine ⟨hmar, ?_⟩
  have hle : ‖(P_pde.compactMatX 3 dv)⁻¹‖ ≤ (Real.sqrt (9 / (16 * dv ^ 2)))⁻¹ :=
    l2_opNorm_inv_compactMatX_le_of_pos_le_rowDomMargin P_pde (by decide) hX (by positivity)
      (fun l ↦ (hmar l).ge)
  have hge : (Real.sqrt (9 / (16 * dv ^ 2)))⁻¹ ≤ ‖(P_pde.compactMatX 3 dv)⁻¹‖ := by
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hv_sq : ‖v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hv0 : v 0 = 1 := rfl
      have hv1 : v 1 = -1 := rfl
      rw [hv0, hv1]; norm_num
    have hv_pos : 0 < ‖v‖ := by
      by_contra! hle0
      have : ‖v‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg v]
      linarith
    have hXv : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (P_pde.compactMatX 3 dv) v =
        (3 / (4 * dv) : ℝ) • v := by
      apply WithLp.ofLp_injective 2
      ext k
      change (P_pde.compactMatX 3 dv *ᵥ v.ofLp) k = (3 / (4 * dv)) * v.ofLp k
      rw [Matrix.mulVec, dotProduct]
      change (∑ j : Fin 2, P_pde.compactMatX 3 dv k j * v.ofLp j) = _
      rw [Fin.sum_univ_two]
      fin_cases k
      · simp [v, CompactConvDiffPDE.compactMatX_apply, hq_eq, hr_eq]; ring
      · simp [v, CompactConvDiffPDE.compactMatX_apply, hp_eq, hq_eq]; ring
    have hv_eq : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (P_pde.compactMatX 3 dv)⁻¹
        ((3 / (4 * dv) : ℝ) • v) = v := by
      rw [← hXv]
      apply WithLp.ofLp_injective 2
      change (P_pde.compactMatX 3 dv)⁻¹ *ᵥ (P_pde.compactMatX 3 dv *ᵥ v.ofLp) = v.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hX),
        Matrix.one_mulVec]
    have hbound : ‖v‖ ≤ ‖(P_pde.compactMatX 3 dv)⁻¹‖ * ‖((3 / (4 * dv) : ℝ) • v)‖ := by
      have h1 := ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (P_pde.compactMatX 3 dv)⁻¹).le_opNorm ((3 / (4 * dv) : ℝ) • v))
      rw [Matrix.l2_opNorm_toEuclideanCLM, hv_eq] at h1
      exact h1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hbound
    have hsqrt_eq : Real.sqrt (9 / (16 * dv ^ 2)) = 3 / (4 * dv) := by
      rw [show (9 : ℝ) / (16 * dv ^ 2) = (3 / (4 * dv)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h34_pos : 0 < 3 / (4 * dv) := by positivity
    have h1_mul : 1 * ‖v‖ ≤ (‖(P_pde.compactMatX 3 dv)⁻¹‖ * (3 / (4 * dv))) * ‖v‖ := by
      linarith [hbound]
    have h1le : 1 ≤ ‖(P_pde.compactMatX 3 dv)⁻¹‖ * (3 / (4 * dv)) :=
      le_of_mul_le_mul_right h1_mul hv_pos
    rw [hsqrt_eq, inv_eq_one_div, div_le_iff₀ h34_pos]
    exact h1le
  exact le_antisymm hle hge

end InverseNormAndGershgorin

/-! ### 2. Uniform Bounds on `‖X⁻¹‖`, `‖Y‖`, and `‖W‖` -/

section UniformNormBounds

private lemma mul_dite_zero (c : ℝ) (p : Prop) [Decidable p] (f : p → ℝ) :
    c * (if h : p then f h else 0) = if h : p then c * f h else 0 := by
  split_ifs <;> ring

/-- Under `0 < dv` and `∀ k, |dz * γ_{k+1}| ≤ 1`, every row dominance margin of
`gramMatX P N dv` is at least `196 / (24 * dv) ^ 2`. -/
theorem rowDomMargin_gramMatX_ge_of_abs_mul_gamma_le_one (P : CompactConvDiffPDE)
    {N : ℕ} {dv : ℝ} (hdv : 0 < dv)
    (hγ : ∀ k : Fin (N - 1), |P.dz N * P.gammaCoeff N (k.1 + 1)| ≤ 1)
    (l : Fin (N - 1)) :
    196 / (24 * dv) ^ 2 ≤ (gramMatX P N dv).rowDomMargin l := by
  let S : ℝ := 24 * dv
  have hS : 0 < S := by positivity
  have hγ2 : ∀ k : Fin (N - 1), |P.dz N * P.gammaCoeff N (k.1 + 1)| ≤ 2 := fun k ↦
    (hγ k).trans (by norm_num)
  have hPnn : ∀ i j : Fin (N - 1), 0 ≤ gramMatX P N dv i j :=
    gramMatX_nonneg_of_abs_mul_gamma_le_two P hdv hγ2
  let p_s : Fin (N - 1) → ℝ := fun k ↦ S * P.pCoeff N dv (k.1 + 1)
  let q_s : Fin (N - 1) → ℝ := fun k ↦ S * P.qCoeff N dv (k.1 + 1)
  let r_s : Fin (N - 1) → ℝ := fun k ↦ S * P.rCoeff N dv (k.1 + 1)
  have hp_bd : ∀ k : Fin (N - 1), 1 ≤ p_s k ∧ p_s k ≤ 3 := fun k ↦ by
    have hk := abs_le.mp (hγ k)
    have heq : p_s k = 2 + P.dz N * P.gammaCoeff N (k.1 + 1) := by
      dsimp [p_s, S]; rw [CompactConvDiffPDE.pCoeff_def]; field_simp
    rw [heq]; constructor <;> linarith
  have hq_eq : ∀ k : Fin (N - 1), q_s k = 20 := fun k ↦ by
    dsimp [q_s, S]; rw [CompactConvDiffPDE.qCoeff_def]; field_simp; norm_num
  have hr_bd : ∀ k : Fin (N - 1), 1 ≤ r_s k ∧ r_s k ≤ 3 := fun k ↦ by
    have hk := abs_le.mp (hγ k)
    have heq : r_s k = 2 - P.dz N * P.gammaCoeff N (k.1 + 1) := by
      dsimp [r_s, S]; rw [CompactConvDiffPDE.rCoeff_def]; field_simp
    rw [heq]; constructor <;> linarith
  have hpr_sum : ∀ k : Fin (N - 1), p_s k + r_s k = 4 := fun k ↦ by
    dsimp [p_s, r_s, S]
    rw [CompactConvDiffPDE.pCoeff_def, CompactConvDiffPDE.rCoeff_def]
    field_simp; ring
  have hp_sq_add_r_sq : ∀ k : Fin (N - 1), 8 ≤ p_s k ^ 2 + r_s k ^ 2 := fun k ↦ by
    have hsum := hpr_sum k
    nlinarith [sq_nonneg (p_s k - r_s k)]
  have hdiag : S ^ 2 * gramMatX P N dv l l =
      (if 0 < l.1 then p_s l ^ 2 else 0) + q_s l ^ 2 +
        (if l.1 + 1 < N - 1 then r_s l ^ 2 else 0) := by
    rw [gramMatX_apply]; simp only [↓reduceIte, p_s, q_s, r_s]
    split_ifs <;> ring
  have hoff_eq := gramMatX_offDiagRowSum_of_nonneg P hPnn l
  have ht1_eq : (if h : 2 ≤ l.1 then S ^ 2 * gramMatX P N dv l ⟨l.1 - 2, by omega⟩ else 0) =
      if h : 2 ≤ l.1 then p_s l * r_s ⟨l.1 - 2, by omega⟩ else 0 := by
    split_ifs with h2
    · rw [gramMatX_apply]
      have hne : l ≠ ⟨l.1 - 2, by omega⟩ := fun h ↦
        absurd (congrArg Fin.val h) (by dsimp only; omega)
      simp only [hne, ↓reduceIte, show ¬ (l.1 + 1 = l.1 - 2) by omega,
        show ¬ (l.1 - 2 + 1 = l.1) by omega, show ¬ (l.1 + 2 = l.1 - 2) by omega,
        show l.1 - 2 + 2 = l.1 by omega, p_s, r_s]
      rw [show l.1 - 2 + 3 = l.1 + 1 by omega]; ring
    · rfl
  have ht2_eq : (if h : 1 ≤ l.1 then S ^ 2 * gramMatX P N dv l ⟨l.1 - 1, by omega⟩ else 0) =
      if h : 1 ≤ l.1 then p_s l * 20 + 20 * r_s ⟨l.1 - 1, by omega⟩ else 0 := by
    split_ifs with h1
    · rw [gramMatX_apply]
      have hne : l ≠ ⟨l.1 - 1, by omega⟩ := fun h ↦
        absurd (congrArg Fin.val h) (by dsimp only; omega)
      have c1 : ¬ (l.1 + 1 = l.1 - 1) := by omega
      have c2 : l.1 - 1 + 1 = l.1 := by omega
      simp only [hne, c1, ↓reduceIte, eq_true c2]
      have heq : S ^ 2 * (P.qCoeff N dv (l.1 - 1 + 1) * P.pCoeff N dv (l.1 - 1 + 2) +
            P.rCoeff N dv (l.1 - 1 + 1) * P.qCoeff N dv (l.1 - 1 + 2)) =
            p_s l * q_s ⟨l.1 - 1, by omega⟩ + q_s l * r_s ⟨l.1 - 1, by omega⟩ := by
        dsimp [p_s, q_s, r_s]
        rw [show l.1 - 1 + 1 = l.1 by omega, show l.1 - 1 + 2 = l.1 + 1 by omega]
        ring
      rw [heq, hq_eq, hq_eq]
    · rfl
  have ht3_eq : (if h : l.1 + 1 < N - 1 then S ^ 2 * gramMatX P N dv l ⟨l.1 + 1, h⟩ else 0) =
      if h : l.1 + 1 < N - 1 then 20 * p_s ⟨l.1 + 1, h⟩ + r_s l * 20 else 0 := by
    split_ifs with h1
    · rw [gramMatX_apply]
      have hne : l ≠ ⟨l.1 + 1, h1⟩ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp only; omega)
      simp only [hne, ↓reduceIte]
      have heq : S ^ 2 * (P.qCoeff N dv (l.1 + 1) * P.pCoeff N dv (l.1 + 2) +
          P.rCoeff N dv (l.1 + 1) * P.qCoeff N dv (l.1 + 2)) =
          q_s l * p_s ⟨l.1 + 1, h1⟩ + r_s l * q_s ⟨l.1 + 1, h1⟩ := by
        dsimp [p_s, q_s, r_s]; rw [show l.1 + 1 + 1 = l.1 + 2 by omega]; ring
      rw [heq, hq_eq, hq_eq]
    · rfl
  have ht4_eq : (if h : l.1 + 2 < N - 1 then S ^ 2 * gramMatX P N dv l ⟨l.1 + 2, h⟩ else 0) =
      if h : l.1 + 2 < N - 1 then r_s l * p_s ⟨l.1 + 2, h⟩ else 0 := by
    split_ifs with h2
    · rw [gramMatX_apply]
      have hne : l ≠ ⟨l.1 + 2, h2⟩ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp only; omega)
      simp only [hne, ↓reduceIte, show ¬ (l.1 + 1 = l.1 + 2) by omega,
        show ¬ (l.1 + 2 + 1 = l.1) by omega, p_s, r_s]
      rw [show l.1 + 2 + 1 = l.1 + 3 by omega]; ring
    · rfl
  have hoff_scaled : S ^ 2 * (gramMatX P N dv).offDiagRowSum l =
      (if h : 2 ≤ l.1 then p_s l * r_s ⟨l.1 - 2, by omega⟩ else 0) +
      (if h : 1 ≤ l.1 then p_s l * 20 + 20 * r_s ⟨l.1 - 1, by omega⟩ else 0) +
      (if h : l.1 + 1 < N - 1 then 20 * p_s ⟨l.1 + 1, h⟩ + r_s l * 20 else 0) +
      (if h : l.1 + 2 < N - 1 then r_s l * p_s ⟨l.1 + 2, h⟩ else 0) := by
    rw [hoff_eq, mul_add, mul_add, mul_add, mul_dite_zero, mul_dite_zero, mul_dite_zero,
      mul_dite_zero, ht1_eq, ht2_eq, ht3_eq, ht4_eq]
  have ht1_bd : (if h : 2 ≤ l.1 then p_s l * r_s ⟨l.1 - 2, by omega⟩ else 0) ≤
      if 0 < l.1 then p_s l * 3 else 0 := by
    by_cases h2 : 2 ≤ l.1 <;> by_cases h0 : 0 < l.1 <;> simp only [h2, h0, ↓reduceDIte, ↓reduceIte]
    · exact mul_le_mul_of_nonneg_left (hr_bd ⟨l.1 - 2, by omega⟩).2 (by linarith [(hp_bd l).1])
    · omega
    · exact mul_nonneg (by linarith [(hp_bd l).1]) (by norm_num)
    · exact le_rfl
  have ht4_bd : (if h : l.1 + 2 < N - 1 then r_s l * p_s ⟨l.1 + 2, h⟩ else 0) ≤
      if l.1 + 1 < N - 1 then r_s l * 3 else 0 := by
    by_cases h2 : l.1 + 2 < N - 1 <;> by_cases h1 : l.1 + 1 < N - 1 <;>
      simp only [h2, h1, ↓reduceDIte, ↓reduceIte]
    · exact mul_le_mul_of_nonneg_left (hp_bd ⟨l.1 + 2, h2⟩).2 (by linarith [(hr_bd l).1])
    · omega
    · exact mul_nonneg (by linarith [(hr_bd l).1]) (by norm_num)
    · exact le_rfl
  have hmar_scaled : 196 ≤ S ^ 2 * (gramMatX P N dv).rowDomMargin l := by
    rw [Matrix.rowDomMargin_def, Real.norm_of_nonneg (hPnn l l), mul_sub]
    by_cases h0 : 0 < l.1 <;> by_cases h1 : l.1 + 1 < N - 1
    · have ht1' : (if h : 2 ≤ l.1 then p_s l * r_s ⟨l.1 - 2, by omega⟩ else 0) ≤ p_s l * 3 := by
        have := ht1_bd; simpa only [h0, ↓reduceIte] using this
      have ht4' : (if h : l.1 + 2 < N - 1 then r_s l * p_s ⟨l.1 + 2, h⟩ else 0) ≤ r_s l * 3 := by
        have := ht4_bd; simpa only [h1, ↓reduceIte] using this
      have h1l : 1 ≤ l.1 := h0
      have hrp := (hr_bd ⟨l.1 - 1, by omega⟩).2
      have hpn := (hp_bd ⟨l.1 + 1, h1⟩).2
      rw [hoff_scaled, hdiag]
      simp only [h0, h1l, h1, ↓reduceDIte, ↓reduceIte, hq_eq]
      linarith [hp_sq_add_r_sq l, hpr_sum l]
    · have h1l : 1 ≤ l.1 := h0
      have ht1' : (if h : 2 ≤ l.1 then p_s l * r_s ⟨l.1 - 2, by omega⟩ else 0) ≤ p_s l * 3 := by
        have := ht1_bd; simpa only [h0, ↓reduceIte] using this
      have h2f : ¬ (l.1 + 2 < N - 1) := by omega
      rw [hoff_scaled, hdiag]
      simp only [h0, h1l, h1, h2f, ↓reduceDIte, ↓reduceIte, hq_eq, add_zero]
      have hp1 : 1 ≤ p_s l := (hp_bd l).1
      have hp3 : p_s l ≤ 3 := (hp_bd l).2
      have hrp : r_s ⟨l.1 - 1, by omega⟩ ≤ 3 := (hr_bd ⟨l.1 - 1, by omega⟩).2
      nlinarith
    · have h1f : ¬ (1 ≤ l.1) := by omega
      have h2f : ¬ (2 ≤ l.1) := by omega
      have ht4' : (if h : l.1 + 2 < N - 1 then r_s l * p_s ⟨l.1 + 2, h⟩ else 0) ≤ r_s l * 3 := by
        have := ht4_bd; simpa only [h1, ↓reduceIte] using this
      rw [hoff_scaled, hdiag]
      simp only [h0, h1f, h2f, h1, ↓reduceDIte, ↓reduceIte, hq_eq, zero_add]
      have hr1 : 1 ≤ r_s l := (hr_bd l).1
      have hr3 : r_s l ≤ 3 := (hr_bd l).2
      have hpn : p_s ⟨l.1 + 1, h1⟩ ≤ 3 := (hp_bd ⟨l.1 + 1, h1⟩).2
      nlinarith
    · have h1f : ¬ (1 ≤ l.1) := by omega
      have h2f : ¬ (2 ≤ l.1) := by omega
      have h2p : ¬ (l.1 + 2 < N - 1) := by omega
      rw [hoff_scaled, hdiag]
      simp only [h0, h1f, h2f, h1, h2p, ↓reduceDIte, ↓reduceIte, hq_eq, zero_add, add_zero]
      norm_num
  exact (div_le_iff₀' (pow_pos hS 2)).mpr hmar_scaled

/-- Uniform `‖X⁻¹‖ ≤ (12 / 7) * dv` whenever `∀ k, |P.dz N * P.gammaCoeff N (k.1 + 1)| ≤ 1`. -/
theorem l2_opNorm_inv_compactMatX_le_twelve_div_seven (P : CompactConvDiffPDE)
    {N : ℕ} (hN : 2 ≤ N) {dv : ℝ} (hdv : 0 < dv)
    (hγ : ∀ k : Fin (N - 1), |P.dz N * P.gammaCoeff N (k.1 + 1)| ≤ 1) :
    ‖(P.compactMatX N dv)⁻¹‖ ≤ (12 / 7) * dv := by
  have hγ2 : ∀ k : Fin (N - 1), |P.dz N * P.gammaCoeff N (k.1 + 1)| < 2 := fun k ↦
    (hγ k).trans_lt (by norm_num)
  have hX : IsUnit (P.compactMatX N dv) :=
    P.compactMatX_isUnit_of_abs_mul_gamma_lt_two hdv hγ2
  have hle := l2_opNorm_inv_compactMatX_le_of_pos_le_rowDomMargin P hN hX
    (by positivity : (0 : ℝ) < 196 / (24 * dv) ^ 2)
    (rowDomMargin_gramMatX_ge_of_abs_mul_gamma_le_one P hdv hγ)
  have hsqrt : Real.sqrt (196 / (24 * dv) ^ 2) = 7 / (12 * dv) := by
    rw [show (196 : ℝ) / (24 * dv) ^ 2 = (7 / (12 * dv)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsqrt, inv_div] at hle
  exact hle.trans_eq (by ring)

/-- Constant-coefficient inverse norm bound: for `0 < dz ≤ 2`, `0 < dv`, `2 ≤ N`,
`‖(constMatX1 dz dv N)⁻¹‖ ≤ Real.sqrt (12 / 5) * dv`. -/
theorem l2_opNorm_inv_constMatX1_le {dz dv : ℝ} (hdz0 : 0 < dz) (hdz2 : dz ≤ 2)
    (hdv : 0 < dv) {N : ℕ} (hN : 2 ≤ N) :
    ‖(constMatX1 dz dv N)⁻¹‖ ≤ Real.sqrt (12 / 5) * dv := by
  let P_pde := constCoeffPDE 1 one_pos 0 (N * dz) (by positivity)
  have hdz_eq : P_pde.dz N = dz := by
    rw [constCoeffPDE_dz]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; ring
  have hX_eq : constMatX1 dz dv N = P_pde.compactMatX N dv := by
    rw [constCoeffPDE_compactMatX, hdz_eq]
  rw [hX_eq]
  have hX : IsUnit (P_pde.compactMatX N dv) := by rw [← hX_eq]; exact isUnit_constMatX1 hdv N
  have hp_eq : ∀ i, P_pde.pCoeff N dv i = (2 + dz) / (24 * dv) := fun i ↦ by
    rw [constCoeffPDE_pCoeff, hdz_eq, constC1_def]
  have hq_eq : ∀ i, P_pde.qCoeff N dv i = 5 / (6 * dv) := fun i ↦ by
    rw [constCoeffPDE_qCoeff, constC2_def]
  have hr_eq : ∀ i, P_pde.rCoeff N dv i = (2 - dz) / (24 * dv) := fun i ↦ by
    rw [constCoeffPDE_rCoeff, hdz_eq, constC3_def]
  have hγ : ∀ k : Fin (N - 1), |P_pde.dz N * P_pde.gammaCoeff N (k.1 + 1)| ≤ 2 := fun k ↦ by
    rw [constCoeffPDE_gammaCoeff, hdz_eq, mul_one, abs_of_pos hdz0]; exact hdz2
  have hPnn : ∀ i j : Fin (N - 1), 0 ≤ gramMatX P_pde N dv i j :=
    gramMatX_nonneg_of_abs_mul_gamma_le_two P_pde hdv hγ
  let S : ℝ := 12 * dv
  have hS : 0 < S := by positivity
  have hmar : ∀ l : Fin (N - 1), 60 / S ^ 2 ≤ (gramMatX P_pde N dv).rowDomMargin l := fun l ↦ by
    rw [Matrix.rowDomMargin_def, Real.norm_of_nonneg (hPnn l l)]
    refine (div_le_iff₀' (pow_pos hS 2)).mpr ?_
    rw [mul_sub]
    have hdiag_val : S ^ 2 * gramMatX P_pde N dv l l =
        (if 0 < l.1 then (2 + dz) ^ 2 / 4 else 0) + 100 +
          (if l.1 + 1 < N - 1 then (2 - dz) ^ 2 / 4 else 0) := by
      rw [gramMatX_apply]
      simp only [↓reduceIte, hp_eq, hq_eq, hr_eq, S]
      split_ifs <;> · field_simp; ring
    have hoff_eq := gramMatX_offDiagRowSum_of_nonneg P_pde hPnn l
    have hv1 : (if h : 2 ≤ l.1 then S ^ 2 * gramMatX P_pde N dv l ⟨l.1 - 2, by omega⟩ else 0) =
        if 2 ≤ l.1 then (2 - dz) * (2 + dz) / 4 else 0 := by
      split_ifs with h2
      · rw [gramMatX_apply]
        have hne : l ≠ ⟨l.1 - 2, by omega⟩ := fun h ↦
          absurd (congrArg Fin.val h) (by dsimp only; omega)
        simp only [hne, ↓reduceIte, show ¬ (l.1 + 1 = l.1 - 2) by omega,
          show ¬ (l.1 - 2 + 1 = l.1) by omega, show ¬ (l.1 + 2 = l.1 - 2) by omega,
          show l.1 - 2 + 2 = l.1 by omega, hr_eq, hp_eq, S]
        field_simp; ring
      · rfl
    have hv2 : (if h : 1 ≤ l.1 then S ^ 2 * gramMatX P_pde N dv l ⟨l.1 - 1, by omega⟩ else 0) =
        if 1 ≤ l.1 then (20 * (2 + dz) + 20 * (2 - dz)) / 4 else 0 := by
      split_ifs with h1
      · rw [gramMatX_apply]
        have hne : l ≠ ⟨l.1 - 1, by omega⟩ := fun h ↦
          absurd (congrArg Fin.val h) (by dsimp only; omega)
        simp only [hne, ↓reduceIte, show ¬ (l.1 + 1 = l.1 - 1) by omega,
          show l.1 - 1 + 1 = l.1 by omega, hq_eq, hp_eq, hr_eq, S]
        field_simp; ring
      · rfl
    have hv3 : (if h : l.1 + 1 < N - 1 then S ^ 2 * gramMatX P_pde N dv l ⟨l.1 + 1, h⟩ else 0) =
        if l.1 + 1 < N - 1 then (20 * (2 + dz) + 20 * (2 - dz)) / 4 else 0 := by
      split_ifs with h1
      · rw [gramMatX_apply]
        have hne : l ≠ ⟨l.1 + 1, h1⟩ := fun h ↦
          absurd (congrArg Fin.val h) (by dsimp only; omega)
        simp only [hne, ↓reduceIte, hq_eq, hp_eq, hr_eq, S]
        field_simp; ring
      · rfl
    have hv4 : (if h : l.1 + 2 < N - 1 then S ^ 2 * gramMatX P_pde N dv l ⟨l.1 + 2, h⟩ else 0) =
        if l.1 + 2 < N - 1 then (2 - dz) * (2 + dz) / 4 else 0 := by
      split_ifs with h2
      · rw [gramMatX_apply]
        have hne : l ≠ ⟨l.1 + 2, h2⟩ := fun h ↦
          absurd (congrArg Fin.val h) (by dsimp only; omega)
        simp only [hne, ↓reduceIte, show ¬ (l.1 + 1 = l.1 + 2) by omega,
          show ¬ (l.1 + 2 + 1 = l.1) by omega, hr_eq, hp_eq, S]
        field_simp; ring
      · rfl
    have hoff_le : S ^ 2 * (gramMatX P_pde N dv).offDiagRowSum l ≤
        (if 0 < l.1 then (2 - dz) * (2 + dz) / 4 + 20 else 0) +
          (if l.1 + 1 < N - 1 then 20 + (2 - dz) * (2 + dz) / 4 else 0) := by
      rw [hoff_eq, mul_add, mul_add, mul_add, mul_dite_zero, mul_dite_zero, mul_dite_zero,
        mul_dite_zero, hv1, hv2, hv3, hv4]
      have hb1 : (if 2 ≤ l.1 then (2 - dz) * (2 + dz) / 4 else 0) ≤
          if 0 < l.1 then (2 - dz) * (2 + dz) / 4 else 0 := by
        by_cases h2 : 2 ≤ l.1 <;> by_cases h0 : 0 < l.1 <;>
          simp only [h2, h0, ↓reduceIte] <;> first | exact le_rfl | omega | nlinarith
      have hb4 : (if l.1 + 2 < N - 1 then (2 - dz) * (2 + dz) / 4 else 0) ≤
          if l.1 + 1 < N - 1 then (2 - dz) * (2 + dz) / 4 else 0 := by
        by_cases h2 : l.1 + 2 < N - 1 <;> by_cases h1 : l.1 + 1 < N - 1 <;>
          simp only [h2, h1, ↓reduceIte] <;> first | exact le_rfl | omega | nlinarith
      have hrhs : (if 0 < l.1 then (2 - dz) * (2 + dz) / 4 else 0) +
          (if 1 ≤ l.1 then (20 * (2 + dz) + 20 * (2 - dz)) / 4 else 0) +
          (if l.1 + 1 < N - 1 then (20 * (2 + dz) + 20 * (2 - dz)) / 4 else 0) +
          (if l.1 + 1 < N - 1 then (2 - dz) * (2 + dz) / 4 else 0) =
          (if 0 < l.1 then (2 - dz) * (2 + dz) / 4 + 20 else 0) +
          (if l.1 + 1 < N - 1 then 20 + (2 - dz) * (2 + dz) / 4 else 0) := by
        by_cases h0 : 0 < l.1
        · have h1l : 1 ≤ l.1 := h0
          by_cases h1 : l.1 + 1 < N - 1 <;> simp only [h0, h1l, h1, ↓reduceIte] <;> ring
        · have hn1 : ¬ (1 ≤ l.1) := by omega
          by_cases h1 : l.1 + 1 < N - 1 <;> simp only [h0, hn1, h1, ↓reduceIte] <;> ring
      linarith
    rw [hdiag_val]
    by_cases h0 : 0 < l.1 <;> by_cases h1 : l.1 + 1 < N - 1 <;>
      simp only [h0, h1, ↓reduceIte] at hoff_le ⊢ <;> nlinarith
  have hle := l2_opNorm_inv_compactMatX_le_of_pos_le_rowDomMargin P_pde hN hX
    (by positivity : 0 < 60 / S ^ 2) hmar
  have hsqrt : (Real.sqrt (60 / S ^ 2))⁻¹ = Real.sqrt (12 / 5) * dv := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hS.le, inv_div]
    dsimp [S]
    have h60 : Real.sqrt 60 = 2 * Real.sqrt 15 := by
      rw [show (60 : ℝ) = 2 ^ 2 * 15 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have h125 : Real.sqrt (12 / 5) = 2 * Real.sqrt 15 / 5 := by
      rw [show (12 : ℝ) / 5 = (2 / 5) ^ 2 * 15 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      ring
    rw [h60, h125]
    have h15 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [hsq15]
    norm_num
  exact hle.trans_eq hsqrt

/-- Schur's-test Euclidean operator norm bound on `Y = P.compactMatY N dv` from uniform upper
bounds on the row and column `ℓ¹`-sums of `l, m, n`. -/
theorem l2_opNorm_compactMatY_le_of_row_col_bounds (P : CompactConvDiffPDE)
    {N : ℕ} {dv R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ i : Fin (N - 1),
      (if 0 < i.1 then |P.lCoeff N (i.1 + 1)| else 0) + |P.mCoeff N (i.1 + 1)| +
        (if i.1 + 1 < N - 1 then |P.nCoeff N (i.1 + 1)| else 0) ≤ R)
    (hcol : ∀ j : Fin (N - 1),
      (if 0 < j.1 then |P.nCoeff N j.1| else 0) + |P.mCoeff N (j.1 + 1)| +
        (if j.1 + 1 < N - 1 then |P.lCoeff N (j.1 + 2)| else 0) ≤ C) :
    ‖P.compactMatY N dv‖ ≤ Real.sqrt (R * C) :=
  Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum (P.compactMatY N dv) hR hC
    (fun i ↦ (compactMatY_rowAbsSum P N dv i).le.trans (hrow i))
    (fun j ↦ (compactMatY_colAbsSum P N dv j).le.trans (hcol j))


end UniformNormBounds

end Papers.arxiv_2209_02873
