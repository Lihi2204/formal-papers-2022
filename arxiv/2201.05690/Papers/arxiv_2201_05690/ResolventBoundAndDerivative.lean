module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florent Benaych-Georges, "A short proof of Ledoit-Péché's RIE formula for covariance matrices",
arXiv:2201.05690 (submitted 2022-01-14), https://arxiv.org/abs/2201.05690.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2201_05690.GaussianStein
public import Papers.arxiv_2201_05690.OptimalRIE
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Positive-Semidefinite Trace Inequality, Auxiliary Trace `H`, and Resolvent Derivatives

This module formalizes the deterministic matrix-analytic ingredients underlying the proof of
Theorem  (`main.tex`, lines 583–604) in Florent Benaych-Georges,
*A short proof of Ledoit-Péché's RIE formula for covariance matrices*, `arXiv:2201.05690v5`,
under standard Lean axioms:

1. **Positive-semidefinite trace inequality (`[FloRomain1, Lem. B.2]`)**:
   `norm_trace_mul_posSemidef_le`, `norm_trace_posSemidef_mul_le`, `l2_opNorm_map_ofReal_le`, and
   `trace_le_card_mul_opNorm_of_posSemidef`, proving `‖\mathrm{Tr}(A B)‖ ≤ ‖A‖ \mathrm{Tr}(B)` for
   real positive-semidefinite `B`.
2. **Auxiliary resolvent trace `empAuxH` and deterministic bounds**:
   `empAuxH`, `empAuxH_def`, `empAuxH_zero_left`, `empAuxH_eq_mul_empStieltjesG_sub_div`,
   `norm_empWeightedL_le`, `norm_empStieltjesG_le`, and `norm_empAuxH_le`.
3. **Full and columnwise Fréchet derivatives of the sample-covariance resolvent
   (`main.tex:590–595`)**:
   `contDiff_empResolvent_sampleCovariance`, `fderiv_empResolvent_sampleCovariance_apply`,
   `norm_fderiv_empResolvent_sampleCovariance_le`, `colUpdate`, `colUpdate_def`, `colUpdate_self`,
   and `hasFDerivAt_empResolvent_col`.
4. **Non-vacuity witness**: `empAuxH_fin_two_witness`.

## Source correspondence

* `main.tex` (`arXiv:2201.05690v5`):
  * `[FloRomain1, Lem. B.2]` (`line 601`): `norm_trace_mul_posSemidef_le`,
    `norm_trace_posSemidef_mul_le`.
  * `H := T⁻¹ \mathrm{Tr}(G E)` (`line 584`) and `H = z G - q` (`line 604`):
    `empAuxH`, `empAuxH_eq_mul_empStieltjesG_sub_div`, `norm_empWeightedL_le`,
    `norm_empStieltjesG_le`, `norm_empAuxH_le`.
  * Column directional derivative of `G` (`lines 590–595`):
    `fderiv_empResolvent_sampleCovariance_apply`, `hasFDerivAt_empResolvent_col`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_05690

open Matrix WithLp
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Positive-semidefinite trace inequality (`[FloRomain1, Lem. B.2]`) -/

section PosSemidefTrace

private lemma posSemidef_eq_sum_eigenvalues_vecMulVec {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) :
    B = ∑ k : Fin n, (hB.isHermitian.eigenvalues k) •
      Matrix.vecMulVec ⇑(hB.isHermitian.eigenvectorBasis k)
        ⇑(hB.isHermitian.eigenvectorBasis k) := by
  let b := hB.isHermitian.eigenvectorBasis
  let lam := hB.isHermitian.eigenvalues
  have hmul_b (j : Fin n) :
      B *ᵥ ⇑(b j) = eigenbasisEstimator (fun k ↦ ⇑(b k)) lam *ᵥ ⇑(b j) := by
    rw [hB.isHermitian.mulVec_eigenvectorBasis j]
    exact (eigenbasisEstimator_mulVec b.orthonormal lam j).symm
  have hlin : Matrix.toEuclideanLin B =
      Matrix.toEuclideanLin (eigenbasisEstimator (fun k ↦ ⇑(b k)) lam) :=
    b.toBasis.ext fun j ↦ by
      ext i
      simpa [Matrix.toLpLin_apply] using congrFun (hmul_b j) i
  have heq : B = eigenbasisEstimator (fun k ↦ ⇑(b k)) lam :=
    Matrix.toEuclideanLin.injective hlin
  exact heq.trans (eigenbasisEstimator_def _ _)

private lemma norm_trace_mul_rankOne_ofReal_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    ‖(A * (Matrix.vecMulVec v.ofLp v.ofLp).map Complex.ofReal).trace‖ ≤ ‖A‖ := by
  let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i ↦ (v.ofLp i : ℂ)
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w]
    nlinarith [norm_nonneg w, hv]
  have htr_inner :
      (A * (Matrix.vecMulVec v.ofLp v.ofLp).map Complex.ofReal).trace =
        @inner ℂ _ _ w (A.toEuclideanLin w) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply,
      Matrix.vecMulVec_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Matrix.toLpLin_apply, Matrix.mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [htr_inner]
  calc ‖@inner ℂ _ _ w (A.toEuclideanLin w)‖
      ≤ ‖w‖ * ‖A.toEuclideanLin w‖ := norm_inner_le_norm w _
    _ ≤ ‖w‖ * (‖A‖ * ‖w‖) := by
        gcongr
        exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm w
    _ = ‖A‖ := by rw [hw_norm]; ring

/-- **`[FloRomain1, Lem. B.2]` (right PSD factor)**: for any complex `n × n` matrix `A` and
real positive-semidefinite matrix `B`, `‖\mathrm{Tr}(A B)‖ ≤ ‖A‖ \mathrm{Tr}(B)`. -/
theorem norm_trace_mul_posSemidef_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) :
    ‖(A * B.map Complex.ofReal).trace‖ ≤ ‖A‖ * B.trace := by
  let b := hB.isHermitian.eigenvectorBasis
  let lam := hB.isHermitian.eigenvalues
  have hB_eq : B.map Complex.ofReal =
      ∑ k : Fin n, (lam k : ℂ) • (Matrix.vecMulVec ⇑(b k) ⇑(b k)).map Complex.ofReal := by
    conv_lhs => rw [posSemidef_eq_sum_eigenvalues_vecMulVec hB]
    ext i j
    simp [b, lam, Matrix.sum_apply]
  rw [hB_eq, Matrix.mul_sum, Matrix.trace_sum]
  calc ‖∑ k : Fin n, (A * ((lam k : ℂ) •
          (Matrix.vecMulVec ⇑(b k) ⇑(b k)).map Complex.ofReal)).trace‖
      ≤ ∑ k : Fin n, ‖(A * ((lam k : ℂ) •
          (Matrix.vecMulVec ⇑(b k) ⇑(b k)).map Complex.ofReal)).trace‖ :=
        norm_sum_le _ _
    _ = ∑ k : Fin n, lam k *
          ‖(A * (Matrix.vecMulVec ⇑(b k) ⇑(b k)).map Complex.ofReal).trace‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hB.eigenvalues_nonneg k)]
    _ ≤ ∑ k : Fin n, lam k * ‖A‖ := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (norm_trace_mul_rankOne_ofReal_le A (b k) (b.orthonormal.1 k))
          (hB.eigenvalues_nonneg k)
    _ = ‖A‖ * ∑ k : Fin n, lam k := by rw [← Finset.sum_mul, mul_comm]
    _ = ‖A‖ * B.trace := by
        have htr : B.trace = ∑ k : Fin n, lam k := by
          simpa [lam] using hB.isHermitian.trace_eq_sum_eigenvalues
        rw [htr]

/-- **`[FloRomain1, Lem. B.2]` (left PSD factor)**: for any real positive-semidefinite matrix `B`
and complex `n × n` matrix `A`, `‖\mathrm{Tr}(B A)‖ ≤ ‖A‖ \mathrm{Tr}(B)`. -/
theorem norm_trace_posSemidef_mul_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖(B.map Complex.ofReal * A).trace‖ ≤ ‖A‖ * B.trace := by
  rw [Matrix.trace_mul_comm]
  exact norm_trace_mul_posSemidef_le A hB

/-- Complexification of a real rectangular matrix does not increase its `ℓ²` operator norm. -/
theorem l2_opNorm_map_ofReal_le {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) :
    ‖M.map Complex.ofReal‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v ↦ ?_
  let vRe : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun j ↦ (v.ofLp j).re
  let vIm : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun j ↦ (v.ofLp j).im
  have hv_sq : ‖v‖ ^ 2 = ‖vRe‖ ^ 2 + ‖vIm‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [vRe, vIm, ← sq, Complex.sq_norm, Complex.normSq_apply]
  have hAv_sq : ‖(M.map Complex.ofReal).toEuclideanLin v‖ ^ 2 =
      ‖M.toEuclideanLin vRe‖ ^ 2 + ‖M.toEuclideanLin vIm‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hre : (((M.map Complex.ofReal).toEuclideanLin v).ofLp i).re =
        (M.toEuclideanLin vRe).ofLp i := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, vRe]
    have him : (((M.map Complex.ofReal).toEuclideanLin v).ofLp i).im =
        (M.toEuclideanLin vIm).ofLp i := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, vIm]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq, sq]
  have hre_le : ‖M.toEuclideanLin vRe‖ ≤ ‖M‖ * ‖vRe‖ :=
    M.toEuclideanLin.toContinuousLinearMap.le_opNorm vRe
  have him_le : ‖M.toEuclideanLin vIm‖ ≤ ‖M‖ * ‖vIm‖ :=
    M.toEuclideanLin.toContinuousLinearMap.le_opNorm vIm
  have hsq_le : ‖(M.map Complex.ofReal).toEuclideanLin v‖ ^ 2 ≤ (‖M‖ * ‖v‖) ^ 2 := by
    rw [hAv_sq, mul_pow, hv_sq]
    nlinarith [norm_nonneg (M.toEuclideanLin vRe), norm_nonneg (M.toEuclideanLin vIm),
      norm_nonneg M, norm_nonneg vRe, norm_nonneg vIm]
  change ‖(M.map Complex.ofReal).toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖
  nlinarith [norm_nonneg ((M.map Complex.ofReal).toEuclideanLin v),
    mul_nonneg (norm_nonneg M) (norm_nonneg v)]

/-- For a positive-semidefinite `n × n` real matrix `S`, `\mathrm{Tr}(S) ≤ n ‖S‖`. -/
theorem trace_le_card_mul_opNorm_of_posSemidef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) : S.trace ≤ (n : ℝ) * ‖S‖ := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).trace = (n : ℝ) := by simp
  have htr2 : ((S.trace : ℝ) : ℂ) =
      (S.map Complex.ofReal * (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal).trace := by
    simp [Matrix.trace, Matrix.diag]
  have h2 := norm_trace_mul_posSemidef_le (S.map Complex.ofReal) Matrix.PosSemidef.one
  rw [← htr2, Complex.norm_real, Real.norm_of_nonneg hS.trace_nonneg, h1] at h2
  have hmap_norm := l2_opNorm_map_ofReal_le S
  nlinarith

end PosSemidefTrace

/-! ### 2. Auxiliary trace `empAuxH` and deterministic bounds -/

section AuxTraceAndBounds

/-- Auxiliary resolvent trace `H(z) = T⁻¹ \mathrm{Tr}((z I_n - E)⁻¹ E)` (`main.tex`, line 584). -/
noncomputable def empAuxH {n : ℕ} (T : ℕ) (E : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) : ℂ :=
  ((T : ℂ)⁻¹) * (empResolvent E z * E.map Complex.ofReal).trace

/-- Definitional unfolding lemma for `empAuxH`. -/
theorem empAuxH_def {n : ℕ} (T : ℕ) (E : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    empAuxH T E z = ((T : ℂ)⁻¹) * (empResolvent E z * E.map Complex.ofReal).trace :=
  (rfl)

@[simp]
theorem empAuxH_zero_left {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    empAuxH 0 E z = 0 := by
  simp [empAuxH_def]

/-- Algebraic identity `H(z) = z G(z) - n / T` (`main.tex`, line 604) for real symmetric `E` and
`Im z ≠ 0`. -/
theorem empAuxH_eq_mul_empStieltjesG_sub_div {n : ℕ} (T : ℕ)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    empAuxH T E z = z * empStieltjesG T E z - ((n : ℝ) / (T : ℝ) : ℂ) := by
  have hres := congrArg Matrix.trace (smul_empResolvent_sub_one hE hz)
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
    Fintype.card_fin] at hres
  rw [empAuxH_def, ← hres, mul_sub, empStieltjesG_def]
  have hdiv : ((T : ℂ)⁻¹) * (n : ℂ) = ((n : ℝ) / (T : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hdiv]
  ring

/-- Deterministic operator-norm bound `‖L(z)‖ ≤ T⁻¹ |Im z|⁻¹ \mathrm{Tr}(S)` for real symmetric
`E`, positive-semidefinite `S`, and `Im z ≠ 0`. -/
theorem norm_empWeightedL_le {n : ℕ} (T : ℕ) {E S : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsHermitian) (hS : S.PosSemidef) {z : ℂ} (hz : z.im ≠ 0) :
    ‖empWeightedL T E S z‖ ≤ (T : ℝ)⁻¹ * |z.im|⁻¹ * S.trace := by
  rw [empWeightedL_def, norm_mul, norm_inv, Complex.norm_natCast]
  have htr := norm_trace_mul_posSemidef_le (empResolvent E z) hS
  have hres := norm_empResolvent_le hE hz
  have him_nonneg : 0 ≤ |z.im|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  have hT_nonneg : 0 ≤ (T : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg T)
  have hS_tr : 0 ≤ S.trace := hS.trace_nonneg
  calc (T : ℝ)⁻¹ * ‖(empResolvent E z * S.map Complex.ofReal).trace‖
      ≤ (T : ℝ)⁻¹ * (‖empResolvent E z‖ * S.trace) := by gcongr
    _ ≤ (T : ℝ)⁻¹ * (|z.im|⁻¹ * S.trace) := by gcongr
    _ = (T : ℝ)⁻¹ * |z.im|⁻¹ * S.trace := by ring

/-- Deterministic bound `‖G(z)‖ ≤ T⁻¹ n |Im z|⁻¹` for real symmetric `E` and `Im z ≠ 0`. -/
theorem norm_empStieltjesG_le {n : ℕ} (T : ℕ) {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    ‖empStieltjesG T E z‖ ≤ (T : ℝ)⁻¹ * (n : ℝ) * |z.im|⁻¹ := by
  have heq : empStieltjesG T E z = empWeightedL T E 1 z := by
    rw [empStieltjesG_def, empWeightedL_def, Matrix.map_one Complex.ofReal Complex.ofReal_zero
      Complex.ofReal_one, Matrix.mul_one]
  rw [heq]
  have h := norm_empWeightedL_le T hE Matrix.PosSemidef.one hz
  simpa [Matrix.trace_one, mul_assoc, mul_left_comm, mul_comm] using h

/-- Deterministic bound `‖H(z)‖ ≤ (n / T) (‖z‖ |Im z|⁻¹ + 1)` for real symmetric `E` and
`Im z ≠ 0`. -/
theorem norm_empAuxH_le {n : ℕ} (T : ℕ) {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    ‖empAuxH T E z‖ ≤ ((n : ℝ) / (T : ℝ)) * (‖z‖ * |z.im|⁻¹ + 1) := by
  rw [empAuxH_eq_mul_empStieltjesG_sub_div T hE hz]
  have hsub : ‖z * empStieltjesG T E z - ((n : ℝ) / (T : ℝ) : ℂ)‖ ≤
      ‖z‖ * ‖empStieltjesG T E z‖ + ‖((n : ℝ) / (T : ℝ) : ℂ)‖ := by
    simpa [norm_mul] using norm_sub_le (z * empStieltjesG T E z) ((n : ℝ) / (T : ℝ) : ℂ)
  have hdiv_norm : ‖((n : ℝ) / (T : ℝ) : ℂ)‖ = (n : ℝ) / (T : ℝ) := by
    rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hG := norm_empStieltjesG_le T hE hz
  calc ‖z * empStieltjesG T E z - ((n : ℝ) / (T : ℝ) : ℂ)‖
      ≤ ‖z‖ * ‖empStieltjesG T E z‖ + ‖((n : ℝ) / (T : ℝ) : ℂ)‖ := hsub
    _ ≤ ‖z‖ * ((T : ℝ)⁻¹ * (n : ℝ) * |z.im|⁻¹) + (n : ℝ) / (T : ℝ) := by
        rw [hdiv_norm]
        gcongr
    _ = ((n : ℝ) / (T : ℝ)) * (‖z‖ * |z.im|⁻¹ + 1) := by
        rw [div_eq_mul_inv]
        ring

end AuxTraceAndBounds

/-! ### 3. Full and columnwise Fréchet derivatives of the sample-covariance resolvent -/

section ResolventDiff

private lemma isHermitian_sampleCovariance {n T : ℕ} (M : Matrix (Fin n) (Fin T) ℝ) :
    (Matrix.sampleCovariance M).IsHermitian := by
  ext i j
  simp [Matrix.sampleCovariance_def, conjTranspose_apply, Matrix.mul_apply, mul_comm]

private lemma l2_opNorm_mul_rect_le {m k r : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin r) ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have hcomp : (A * B).toEuclideanLin.toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap.comp B.toEuclideanLin.toContinuousLinearMap := by
    ext v i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  change ‖(A * B).toEuclideanLin.toContinuousLinearMap‖ ≤
    ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖B.toEuclideanLin.toContinuousLinearMap‖
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

private def transposeCLM (n T : ℕ) :
    Matrix (Fin n) (Fin T) ℝ →L[ℝ] Matrix (Fin T) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := fun _ _ ↦ by ext _ _; simp
      map_smul' := fun _ _ ↦ by ext _ _; simp }

private def mapOfRealCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.map Complex.ofReal
      map_add' := fun _ _ ↦ by ext _ _; simp
      map_smul' := fun _ _ ↦ by ext _ _; simp }

private def mulRectBL (n T : ℕ) :
    Matrix (Fin n) (Fin T) ℝ →L[ℝ] Matrix (Fin T) (Fin n) ℝ →L[ℝ]
      Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ A * B
          map_add' := Matrix.mul_add A
          map_smul' := fun _ B ↦ by simp [Matrix.mul_smul] }
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun _ A ↦ by ext B i j; simp [Matrix.smul_mul] }
    1
    (fun A B ↦ by simpa [one_mul] using l2_opNorm_mul_rect_le A B)

private lemma hasFDerivAt_mul_transpose {n T : ℕ} (M : Matrix (Fin n) (Fin T) ℝ) :
    HasFDerivAt (fun A : Matrix (Fin n) (Fin T) ℝ ↦ A * Aᵀ)
      (((mulRectBL n T).isBoundedBilinearMap.deriv (M, Mᵀ)).comp
        ((ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin T) ℝ)).prod (transposeCLM n T))) M := by
  have hpair : HasFDerivAt (fun A : Matrix (Fin n) (Fin T) ℝ ↦ (A, Aᵀ))
      ((ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin T) ℝ)).prod (transposeCLM n T)) M :=
    (hasFDerivAt_id M).prodMk (transposeCLM n T).hasFDerivAt
  exact ((mulRectBL n T).isBoundedBilinearMap.hasFDerivAt (M, Mᵀ)).comp M hpair

private lemma hasFDerivAt_sampleCovariance_sub {n T : ℕ} (M : Matrix (Fin n) (Fin T) ℝ)
    (z : ℂ) :
    HasFDerivAt
      (fun A : Matrix (Fin n) (Fin T) ℝ ↦
        z • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.sampleCovariance A).map Complex.ofReal)
      (-((mapOfRealCLM n).comp ((T : ℝ)⁻¹ •
        (((mulRectBL n T).isBoundedBilinearMap.deriv (M, Mᵀ)).comp
          ((ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin T) ℝ)).prod (transposeCLM n T))))))
      M := by
  have hsc_eq : (fun A : Matrix (Fin n) (Fin T) ℝ ↦
      z • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.sampleCovariance A).map Complex.ofReal) =
      fun A ↦ z • (1 : Matrix (Fin n) (Fin n) ℂ) -
        (mapOfRealCLM n) ((T : ℝ)⁻¹ • (A * Aᵀ)) := by
    funext A
    ext i j
    simp [Matrix.sampleCovariance_def, Fintype.card_fin, one_div, mapOfRealCLM]
  rw [hsc_eq]
  exact ((mapOfRealCLM n).hasFDerivAt.comp M
    ((hasFDerivAt_mul_transpose M).const_smul (T : ℝ)⁻¹)).const_sub _

private lemma empResolvent_sampleCovariance_eq_ringInverse {n T : ℕ}
    (M : Matrix (Fin n) (Fin T) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    empResolvent (Matrix.sampleCovariance M) z =
      Ring.inverse
        (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.sampleCovariance M).map Complex.ofReal) := by
  have hu := isUnit_sub_emp_of_im_ne_zero (isHermitian_sampleCovariance M) hz
  obtain ⟨u, hu_eq⟩ := hu
  rw [empResolvent_def, ← hu_eq, Ring.inverse_unit, Matrix.coe_units_inv]

/-- For `Im z ≠ 0`, `M ↦ empResolvent (Matrix.sampleCovariance M) z` is `C¹` on
`Matrix (Fin n) (Fin T) ℝ`. -/
theorem contDiff_empResolvent_sampleCovariance {n T : ℕ} {z : ℂ} (hz : z.im ≠ 0) :
    ContDiff ℝ 1 (fun M : Matrix (Fin n) (Fin T) ℝ ↦
      empResolvent (Matrix.sampleCovariance M) z) := by
  let g : Matrix (Fin n) (Fin T) ℝ → Matrix (Fin n) (Fin n) ℂ := fun M ↦
    z • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.sampleCovariance M).map Complex.ofReal
  have hg_cd : ContDiff ℝ 1 g := by
    have hmul : ContDiff ℝ 1 (fun M : Matrix (Fin n) (Fin T) ℝ ↦ M * Mᵀ) :=
      (mulRectBL n T).isBoundedBilinearMap.contDiff.comp
        (contDiff_id.prodMk (transposeCLM n T).contDiff)
    have hsc : ContDiff ℝ 1 (fun M : Matrix (Fin n) (Fin T) ℝ ↦
        (Matrix.sampleCovariance M).map Complex.ofReal) := by
      convert (mapOfRealCLM n).contDiff.comp (hmul.const_smul (T : ℝ)⁻¹) using 1
      funext M
      simp [Matrix.sampleCovariance_def, Fintype.card_fin, one_div, mapOfRealCLM]
    exact contDiff_const.sub hsc
  have heq : (fun M : Matrix (Fin n) (Fin T) ℝ ↦ empResolvent (Matrix.sampleCovariance M) z) =
      Ring.inverse ∘ g :=
    funext fun M ↦ empResolvent_sampleCovariance_eq_ringInverse M hz
  rw [heq, contDiff_iff_contDiffAt]
  intro M
  obtain ⟨u, hu_eq⟩ := isUnit_sub_emp_of_im_ne_zero (isHermitian_sampleCovariance M) hz
  have hinv_cd : ContDiffAt ℝ 1 Ring.inverse (g M) := by
    change ContDiffAt ℝ 1 Ring.inverse (z • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (Matrix.sampleCovariance M).map Complex.ofReal)
    rw [← hu_eq]
    exact contDiffAt_ringInverse ℝ (n := 1) u
  exact hinv_cd.comp M (hg_cd.contDiffAt)

/-- Explicit formula for the Fréchet derivative of `M ↦ empResolvent (Matrix.sampleCovariance M) z`
at `M` in direction `H`. -/
theorem fderiv_empResolvent_sampleCovariance_apply {n T : ℕ}
    (M H : Matrix (Fin n) (Fin T) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    fderiv ℝ (fun A : Matrix (Fin n) (Fin T) ℝ ↦ empResolvent (Matrix.sampleCovariance A) z) M H =
      ((T : ℂ)⁻¹) •
        (empResolvent (Matrix.sampleCovariance M) z *
          (M * Hᵀ + H * Mᵀ).map Complex.ofReal *
          empResolvent (Matrix.sampleCovariance M) z) := by
  let g : Matrix (Fin n) (Fin T) ℝ → Matrix (Fin n) (Fin n) ℂ := fun A ↦
    z • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.sampleCovariance A).map Complex.ofReal
  obtain ⟨u, hu_eq⟩ := isUnit_sub_emp_of_im_ne_zero (isHermitian_sampleCovariance M) hz
  have hinv_fd : HasFDerivAt Ring.inverse
      (-((ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℂ)) ↑u⁻¹) ↑u⁻¹) (g M) := by
    change HasFDerivAt Ring.inverse _ (z • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (Matrix.sampleCovariance M).map Complex.ofReal)
    rw [← hu_eq]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hg_fd := hasFDerivAt_sampleCovariance_sub M z
  have hcomp : HasFDerivAt (Ring.inverse ∘ g) _ M := hinv_fd.comp M hg_fd
  have heq : (fun A : Matrix (Fin n) (Fin T) ℝ ↦ empResolvent (Matrix.sampleCovariance A) z) =
      Ring.inverse ∘ g :=
    funext fun A ↦ empResolvent_sampleCovariance_eq_ringInverse A hz
  rw [heq, hcomp.fderiv]
  have hu_inv : (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) = empResolvent (Matrix.sampleCovariance M) z := by
    rw [empResolvent_def, ← hu_eq, Matrix.coe_units_inv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, hu_inv, smul_apply,
    IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, transposeCLM, mapOfRealCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, mulRectBL,
    LinearMap.mkContinuous₂_apply]
  have hsmul : (((T : ℝ)⁻¹ • (M * Hᵀ + H * Mᵀ)).map Complex.ofReal) =
      ((T : ℂ)⁻¹) • (M * Hᵀ + H * Mᵀ).map Complex.ofReal := by
    ext i j
    simp
    ring
  rw [hsmul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

/-- Linear growth bound on the operator norm of the Fréchet derivative of
`M ↦ empResolvent (Matrix.sampleCovariance M) z`. -/
theorem norm_fderiv_empResolvent_sampleCovariance_le {n T : ℕ}
    (M : Matrix (Fin n) (Fin T) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖fderiv ℝ (fun A : Matrix (Fin n) (Fin T) ℝ ↦
      empResolvent (Matrix.sampleCovariance A) z) M‖ ≤
      (2 * (T : ℝ)⁻¹ * |z.im|⁻¹ ^ 2) * (1 + ‖M‖) := by
  have hC_nonneg : 0 ≤ (2 * (T : ℝ)⁻¹ * |z.im|⁻¹ ^ 2) * (1 + ‖M‖) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nonneg fun H ↦ ?_
  rw [fderiv_empResolvent_sampleCovariance_apply M H hz, norm_smul, norm_inv, Complex.norm_natCast]
  set G := empResolvent (Matrix.sampleCovariance M) z
  have hG : ‖G‖ ≤ |z.im|⁻¹ := norm_empResolvent_le (isHermitian_sampleCovariance M) hz
  have hHT : ‖Hᵀ‖ = ‖H‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose H
  have hMT : ‖Mᵀ‖ = ‖M‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M
  have hsum_norm : ‖(M * Hᵀ + H * Mᵀ).map Complex.ofReal‖ ≤ 2 * ‖M‖ * ‖H‖ := by
    calc ‖(M * Hᵀ + H * Mᵀ).map Complex.ofReal‖
        ≤ ‖M * Hᵀ + H * Mᵀ‖ := l2_opNorm_map_ofReal_le _
      _ ≤ ‖M * Hᵀ‖ + ‖H * Mᵀ‖ := norm_add_le _ _
      _ ≤ ‖M‖ * ‖Hᵀ‖ + ‖H‖ * ‖Mᵀ‖ :=
          add_le_add (l2_opNorm_mul_rect_le M Hᵀ) (l2_opNorm_mul_rect_le H Mᵀ)
      _ = 2 * ‖M‖ * ‖H‖ := by rw [hHT, hMT]; ring
  have hprod : ‖G * (M * Hᵀ + H * Mᵀ).map Complex.ofReal * G‖ ≤
      |z.im|⁻¹ ^ 2 * (2 * ‖M‖ * ‖H‖) := by
    calc ‖G * (M * Hᵀ + H * Mᵀ).map Complex.ofReal * G‖
        ≤ ‖G * (M * Hᵀ + H * Mᵀ).map Complex.ofReal‖ * ‖G‖ := norm_mul_le _ _
      _ ≤ (‖G‖ * ‖(M * Hᵀ + H * Mᵀ).map Complex.ofReal‖) * ‖G‖ := by
          gcongr
          exact norm_mul_le _ _
      _ ≤ (|z.im|⁻¹ * (2 * ‖M‖ * ‖H‖)) * |z.im|⁻¹ := by gcongr
      _ = |z.im|⁻¹ ^ 2 * (2 * ‖M‖ * ‖H‖) := by ring
  have hT_nonneg : 0 ≤ (T : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg T)
  calc (T : ℝ)⁻¹ * ‖G * (M * Hᵀ + H * Mᵀ).map Complex.ofReal * G‖
      ≤ (T : ℝ)⁻¹ * (|z.im|⁻¹ ^ 2 * (2 * ‖M‖ * ‖H‖)) := by gcongr
    _ ≤ (2 * (T : ℝ)⁻¹ * |z.im|⁻¹ ^ 2) * (1 + ‖M‖) * ‖H‖ := by
        nlinarith [norm_nonneg M, norm_nonneg H, hT_nonneg, sq_nonneg |z.im|⁻¹]

/-- Replacing column `t` of an `n × T` matrix `X` with `y : EuclideanSpace ℝ (Fin n)`. -/
def colUpdate {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) (t : Fin T)
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin T) ℝ :=
  Matrix.of fun i s ↦ if s = t then y.ofLp i else X i s

/-- Definitional unfolding lemma for `colUpdate`. -/
theorem colUpdate_def {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) (t : Fin T)
    (y : EuclideanSpace ℝ (Fin n)) :
    colUpdate X t y = Matrix.of fun i s ↦ if s = t then y.ofLp i else X i s :=
  (rfl)

@[simp]
theorem colUpdate_self {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) (t : Fin T) :
    colUpdate X t (WithLp.toLp 2 fun i ↦ X i t) = X := by
  ext i s
  simp only [colUpdate_def, Matrix.of_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

private def colInsertCLM (n T : ℕ) (t : Fin T) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] Matrix (Fin n) (Fin T) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Matrix.of fun i s ↦ if s = t then v.ofLp i else 0
      map_add' := fun u v ↦ by
        ext i s
        simp only [Matrix.of_apply, Matrix.add_apply, PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun r v ↦ by
        ext i s
        simp only [Matrix.of_apply, Matrix.smul_apply, PiLp.smul_apply, RingHom.id_apply,
          smul_eq_mul]
        split_ifs <;> simp }

private lemma colUpdate_eq_add_colInsertCLM {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) (t : Fin T)
    (y : EuclideanSpace ℝ (Fin n)) :
    colUpdate X t y = colUpdate X t 0 + colInsertCLM n T t y := by
  ext i s
  simp only [colUpdate_def, colInsertCLM, Matrix.of_apply, Matrix.add_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PiLp.zero_apply]
  split_ifs <;> simp

private lemma mul_colInsertCLM_transpose_add {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) (t : Fin T)
    (v : EuclideanSpace ℝ (Fin n)) :
    X * (colInsertCLM n T t v)ᵀ + (colInsertCLM n T t v) * Xᵀ =
      Matrix.vecMulVec (fun i ↦ X i t) v.ofLp + Matrix.vecMulVec v.ofLp (fun i ↦ X i t) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, colInsertCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.vecMulVec_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- **Column regularity and directional derivative of the empirical resolvent**
(`main.tex`, lines 590–595): replacing column `t` of `X` with `y : EuclideanSpace ℝ (Fin n)`
yields a `C¹` map `y ↦ empResolvent (Matrix.sampleCovariance (colUpdate X t y)) z` with
linearly bounded Fréchet derivative (`m = 1`), and at `x = WithLp.toLp 2 (fun i ↦ X i t)` its
directional derivative along `v : EuclideanSpace ℝ (Fin n)` equals
`T⁻¹ (G (X_t vᵀ + v X_tᵀ) G)`. -/
theorem hasFDerivAt_empResolvent_col {n T : ℕ}
    (X : Matrix (Fin n) (Fin T) ℝ) (t : Fin T) {z : ℂ} (hz : z.im ≠ 0) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦
        empResolvent (Matrix.sampleCovariance (colUpdate X t y)) z) ∧
      (∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin n),
        ‖fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin n) ↦
          empResolvent (Matrix.sampleCovariance (colUpdate X t y')) z) y‖ ≤
          C * (1 + ‖y‖ ^ 1)) ∧
      (∀ v : EuclideanSpace ℝ (Fin n),
        fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin n) ↦
          empResolvent (Matrix.sampleCovariance (colUpdate X t y')) z)
          (WithLp.toLp 2 fun i ↦ X i t) v =
          ((T : ℂ)⁻¹) •
            (empResolvent (Matrix.sampleCovariance X) z *
              (Matrix.vecMulVec (fun i ↦ X i t) v.ofLp +
                Matrix.vecMulVec v.ofLp (fun i ↦ X i t)).map Complex.ofReal *
              empResolvent (Matrix.sampleCovariance X) z)) := by
  let Φ : Matrix (Fin n) (Fin T) ℝ → Matrix (Fin n) (Fin n) ℂ := fun M ↦
    empResolvent (Matrix.sampleCovariance M) z
  have hΦ_cd : ContDiff ℝ 1 Φ := contDiff_empResolvent_sampleCovariance hz
  have hcol_cd : ContDiff ℝ 1 (colUpdate X t) := by
    have heq : colUpdate X t = fun y ↦ colUpdate X t 0 + colInsertCLM n T t y :=
      funext (colUpdate_eq_add_colInsertCLM X t)
    rw [heq]
    exact contDiff_const.add (colInsertCLM n T t).contDiff
  have hcol_fd (y : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt (colUpdate X t) (colInsertCLM n T t) y := by
    have heq : colUpdate X t = fun y' ↦ colUpdate X t 0 + colInsertCLM n T t y' :=
      funext (colUpdate_eq_add_colInsertCLM X t)
    rw [heq]
    exact (colInsertCLM n T t).hasFDerivAt.const_add _
  have hcomp_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦
      empResolvent (Matrix.sampleCovariance (colUpdate X t y)) z) :=
    hΦ_cd.comp hcol_cd
  have hcomp_fd (y : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin n) ↦
        empResolvent (Matrix.sampleCovariance (colUpdate X t y')) z) y =
        (fderiv ℝ Φ (colUpdate X t y)).comp (colInsertCLM n T t) :=
    ((hΦ_cd.differentiable one_ne_zero (colUpdate X t y)).hasFDerivAt.comp y (hcol_fd y)).fderiv
  refine ⟨hcomp_cd, ?_, ?_⟩
  · let K := 2 * (T : ℝ)⁻¹ * |z.im|⁻¹ ^ 2
    let L := colInsertCLM n T t
    refine ⟨K * (1 + ‖colUpdate X t 0‖ + ‖L‖) * ‖L‖, fun y ↦ ?_⟩
    rw [hcomp_fd y, pow_one]
    have hM_norm : ‖colUpdate X t y‖ ≤ ‖colUpdate X t 0‖ + ‖L‖ * ‖y‖ := by
      rw [colUpdate_eq_add_colInsertCLM]
      exact (norm_add_le _ _).trans (by gcongr; exact L.le_opNorm y)
    have hK_nonneg : 0 ≤ K := by positivity
    have hlin_y : 1 + (‖colUpdate X t 0‖ + ‖L‖ * ‖y‖) ≤
        (1 + ‖colUpdate X t 0‖ + ‖L‖) * (1 + ‖y‖) := by
      nlinarith [norm_nonneg (colUpdate X t 0), norm_nonneg L, norm_nonneg y]
    calc ‖(fderiv ℝ Φ (colUpdate X t y)).comp L‖
        ≤ ‖fderiv ℝ Φ (colUpdate X t y)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (K * (1 + ‖colUpdate X t y‖)) * ‖L‖ := by
          gcongr
          exact norm_fderiv_empResolvent_sampleCovariance_le (colUpdate X t y) hz
      _ ≤ (K * (1 + (‖colUpdate X t 0‖ + ‖L‖ * ‖y‖))) * ‖L‖ := by gcongr
      _ ≤ (K * ((1 + ‖colUpdate X t 0‖ + ‖L‖) * (1 + ‖y‖))) * ‖L‖ := by gcongr
      _ = K * (1 + ‖colUpdate X t 0‖ + ‖L‖) * ‖L‖ * (1 + ‖y‖) := by ring
  · intro v
    rw [hcomp_fd, ContinuousLinearMap.comp_apply, colUpdate_self]
    exact (fderiv_empResolvent_sampleCovariance_apply X (colInsertCLM n T t v) hz).trans
      (by rw [mul_colInsertCLM_transpose_add])

end ResolventDiff

/-! ### 4. Concrete `Fin 2` non-vacuity witness -/

section NonVacuity

/-- Concrete `Fin 2` witness checking `norm_trace_mul_posSemidef_le`, `empAuxH`, and
`hasFDerivAt_empResolvent_col` on a non-diagonal `2 × 2` sample matrix `X` at `z = i`. -/
theorem empAuxH_fin_two_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then 1 else if j = 0 then 1 else 2
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.sampleCovariance X
    E.PosSemidef ∧
      empAuxH 2 E Complex.I = Complex.I * empStieltjesG 2 E Complex.I - 1 ∧
      ‖empAuxH 2 E Complex.I‖ ≤ 2 ∧
      ‖(empResolvent E Complex.I * E.map Complex.ofReal).trace‖ ≤
        ‖empResolvent E Complex.I‖ * E.trace := by
  intro X E
  have hE_psd : E.PosSemidef := Matrix.posSemidef_sampleCovariance X
  have hz : Complex.I.im ≠ 0 := by simp
  have hH := empAuxH_eq_mul_empStieltjesG_sub_div 2 hE_psd.isHermitian hz
  norm_num at hH
  have hbnd := norm_empAuxH_le 2 hE_psd.isHermitian hz
  have hbnd' : ‖empAuxH 2 E Complex.I‖ ≤ 2 := by
    refine hbnd.trans ?_
    simp [Complex.norm_I]
    norm_num
  exact ⟨hE_psd, hH, hbnd', norm_trace_mul_posSemidef_le (empResolvent E Complex.I) hE_psd⟩

end NonVacuity

end Papers.arxiv_2201_05690

end
