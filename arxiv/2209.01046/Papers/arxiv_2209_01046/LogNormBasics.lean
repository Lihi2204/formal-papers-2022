module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omri Dalin, Ron Ofir, Eyal Bar Shalom,
   Alexander Ovseevich, Francesco Bullo, Michael Margaliot, "Verifying $k$-Contraction without
   Computing $k$-Compounds", arXiv:2209.01046, https://arxiv.org/abs/2209.01046. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01046.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Logarithmic Norm Identities, Duality, Invariance, and Quadratic Bounds

This module develops the logarithmic-norm (matrix measure) identities used throughout the
formalization of *Verifying $k$-Contraction without Computing $k$-Compounds* (`arXiv:2209.01046`),
all proved under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main results

* `inducedLogNorm` and its shift, convexity, scaling, and eigenvalue real-part bounds
  (`inducedLogNorm_add_smul_one`, `re_eigenvalue_le_inducedLogNorm`,
  `re_root_charpoly_le_inducedLogNorm`), together with specializations to `Matrix.lpLogNorm` and
  `scaledLpLogNorm`.
* `IsSignedPermMatrix`, `norm_toLpCLM_signedPerm_isometry`, and
  `scaledLpLogNorm_of_isSignedPermMatrix`: invariance of induced $\ell^p$ operator norms and
  logarithmic norms under conjugation by signed permutation matrices, specialized to
  `dualityMatrix`.
* `norm_toLpCLM_eq_transpose`, `lpLogNorm_eq_transpose`, and `lpLogNorm_one_eq_sup'`: Hölder
  duality $\|A\|_p = \|A^\top\|_q$ and $\mu_p(A) = \mu_q(A^\top)$ for conjugate exponents, yielding
  the closed-form column-sum formula for $\mu_1(A)$.
* `exists_posDef_sq_eq`, `scaledLpLogNorm_two_le_iff_posSemidef`,
  `scaledLpLogNorm_two_neg_le_of_posSemidef_lyapunov`, and `lemma_smith_thetabo`: Smith's quadratic
  Lyapunov bound for scaled Euclidean logarithmic norms.
-/

public section

namespace Papers.arxiv_2209_01046

open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace

/-! ### General induced logarithmic norms and shift/scaling properties -/

section InducedLogNorm

variable {m : Type*} [Fintype m]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous linear endomorphism of `E` induced by a matrix `A` via a topological linear
equivalence `e : (m → ℝ) ≃L[ℝ] E`. -/
private noncomputable def inducedCLM (e : (m → ℝ) ≃L[ℝ] E) (A : Matrix m m ℝ) : E →L[ℝ] E :=
  e.toContinuousLinearMap ∘L A.mulVecLin.toContinuousLinearMap ∘L e.symm.toContinuousLinearMap

private lemma inducedCLM_apply (e : (m → ℝ) ≃L[ℝ] E) (A : Matrix m m ℝ) (x : E) :
    inducedCLM e A x = e (A *ᵥ e.symm x) := rfl

private lemma inducedCLM_zero (e : (m → ℝ) ≃L[ℝ] E) :
    inducedCLM e (0 : Matrix m m ℝ) = 0 := by
  ext x
  simp [inducedCLM_apply]

private lemma inducedCLM_one [DecidableEq m] (e : (m → ℝ) ≃L[ℝ] E) :
    inducedCLM e (1 : Matrix m m ℝ) = 1 := by
  ext x
  simp [inducedCLM_apply]

private lemma inducedCLM_add (e : (m → ℝ) ≃L[ℝ] E) (A B : Matrix m m ℝ) :
    inducedCLM e (A + B) = inducedCLM e A + inducedCLM e B := by
  ext x
  simp [inducedCLM_apply, Matrix.add_mulVec, map_add]

private lemma inducedCLM_smul (e : (m → ℝ) ≃L[ℝ] E) (c : ℝ) (A : Matrix m m ℝ) :
    inducedCLM e (c • A) = c • inducedCLM e A := by
  ext x
  simp [inducedCLM_apply, Matrix.smul_mulVec]

private lemma nontrivial_of_equiv_nonempty {ι : Type*} [Nonempty ι] (e : (ι → ℝ) ≃L[ℝ] E) :
    Nontrivial E := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨e 0, e (fun _ ↦ 1), fun h ↦ ?_⟩
  have h0 : (0 : ι → ℝ) = fun _ ↦ 1 := e.injective h
  exact zero_ne_one (congrFun h0 i₀)

/-- Matrix logarithmic norm induced by an arbitrary norm on `m → ℝ`, represented via a continuous
linear equivalence `e : (m → ℝ) ≃L[ℝ] E` onto a real normed space `E`. -/
noncomputable def inducedLogNorm (e : (m → ℝ) ≃L[ℝ] E) (A : Matrix m m ℝ) : ℝ :=
  (e.toContinuousLinearMap ∘L A.mulVecLin.toContinuousLinearMap ∘L
    e.symm.toContinuousLinearMap).logNorm

/-- Definitional equation for `inducedLogNorm`. -/
theorem inducedLogNorm_def (e : (m → ℝ) ≃L[ℝ] E) (A : Matrix m m ℝ) :
    inducedLogNorm e A =
      (e.toContinuousLinearMap ∘L A.mulVecLin.toContinuousLinearMap ∘L
        e.symm.toContinuousLinearMap).logNorm := by rfl

/-- The induced logarithmic norm of the zero matrix is zero. -/
@[simp]
theorem inducedLogNorm_zero (e : (m → ℝ) ≃L[ℝ] E) :
    inducedLogNorm e (0 : Matrix m m ℝ) = 0 := by
  change (inducedCLM e 0).logNorm = 0
  rw [inducedCLM_zero, ContinuousLinearMap.logNorm_zero]

/-- The induced logarithmic norm of the identity matrix on a nonempty index set is `1`. -/
@[simp]
theorem inducedLogNorm_one [DecidableEq m] [Nonempty m] (e : (m → ℝ) ≃L[ℝ] E) :
    inducedLogNorm e (1 : Matrix m m ℝ) = 1 := by
  have : Nontrivial E := nontrivial_of_equiv_nonempty e
  change (inducedCLM e 1).logNorm = 1
  rw [inducedCLM_one, ContinuousLinearMap.logNorm_one]

/-- Subadditivity of any induced matrix logarithmic norm. -/
theorem inducedLogNorm_add_le (e : (m → ℝ) ≃L[ℝ] E) (A B : Matrix m m ℝ) :
    inducedLogNorm e (A + B) ≤ inducedLogNorm e A + inducedLogNorm e B := by
  change (inducedCLM e (A + B)).logNorm ≤ (inducedCLM e A).logNorm + (inducedCLM e B).logNorm
  rw [inducedCLM_add]
  exact ContinuousLinearMap.logNorm_add_le _ _

/-- Positive homogeneity of any induced matrix logarithmic norm. -/
theorem inducedLogNorm_smul_of_nonneg (e : (m → ℝ) ≃L[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix m m ℝ) :
    inducedLogNorm e (c • A) = c * inducedLogNorm e A := by
  change (inducedCLM e (c • A)).logNorm = c * (inducedCLM e A).logNorm
  rw [inducedCLM_smul, ContinuousLinearMap.logNorm_smul_of_nonneg hc]

/-- Scalar shift property of any induced matrix logarithmic norm:
`μ(A + c • I) = μ(A) + c`. -/
theorem inducedLogNorm_add_smul_one [DecidableEq m] [Nonempty m] (e : (m → ℝ) ≃L[ℝ] E)
    (A : Matrix m m ℝ) (c : ℝ) :
    inducedLogNorm e (A + c • (1 : Matrix m m ℝ)) = inducedLogNorm e A + c := by
  have : Nontrivial E := nontrivial_of_equiv_nonempty e
  change (inducedCLM e (A + c • 1)).logNorm = (inducedCLM e A).logNorm + c
  rw [inducedCLM_add, inducedCLM_smul, inducedCLM_one, ContinuousLinearMap.logNorm_add_smul_one]

/-- Commuted scalar shift property of any induced matrix logarithmic norm:
`μ(c • I + A) = c + μ(A)`. -/
theorem inducedLogNorm_smul_one_add [DecidableEq m] [Nonempty m] (e : (m → ℝ) ≃L[ℝ] E)
    (c : ℝ) (A : Matrix m m ℝ) :
    inducedLogNorm e (c • (1 : Matrix m m ℝ) + A) = c + inducedLogNorm e A := by
  rw [add_comm, inducedLogNorm_add_smul_one, add_comm]

/-- Any induced matrix logarithmic norm of a scalar multiple of the identity equals the scalar. -/
theorem inducedLogNorm_smul_one [DecidableEq m] [Nonempty m] (e : (m → ℝ) ≃L[ℝ] E) (c : ℝ) :
    inducedLogNorm e (c • (1 : Matrix m m ℝ)) = c := by
  have : Nontrivial E := nontrivial_of_equiv_nonempty e
  change (inducedCLM e (c • 1)).logNorm = c
  rw [inducedCLM_smul, inducedCLM_one, ContinuousLinearMap.logNorm_smul_one]

/-- Convexity of any induced matrix logarithmic norm. -/
theorem inducedLogNorm_convex_combo_le (e : (m → ℝ) ≃L[ℝ] E) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (A B : Matrix m m ℝ) :
    inducedLogNorm e (c • A + (1 - c) • B) ≤
      c * inducedLogNorm e A + (1 - c) * inducedLogNorm e B := by
  change (inducedCLM e (c • A + (1 - c) • B)).logNorm ≤ _
  rw [inducedCLM_add, inducedCLM_smul, inducedCLM_smul]
  exact ContinuousLinearMap.logNorm_convex_combo_le hc _ _

/-- `Matrix.lpLogNorm p` coincides with `inducedLogNorm` for the canonical `WithLp` equivalence. -/
theorem inducedLogNorm_withLp [DecidableEq m] (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix m m ℝ) :
    inducedLogNorm (WithLp.linearEquiv p ℝ (m → ℝ)).symm.toContinuousLinearEquiv A =
      Matrix.lpLogNorm p A := by
  rw [inducedLogNorm_def, Matrix.lpLogNorm_def]
  congr 1
  ext x
  simp [Matrix.toLpCLM_apply]

/-- Scaling an induced logarithmic norm by an invertible matrix `H` produces the logarithmic norm
induced by the composite equivalence `H.mulVecLin` followed by `e`. -/
theorem scaledLogNorm_inducedLogNorm [DecidableEq m] (e : (m → ℝ) ≃L[ℝ] E) {H : Matrix m m ℝ}
    (hH : IsUnit H.det) (A : Matrix m m ℝ) :
    scaledLogNorm (inducedLogNorm e) H A =
      inducedLogNorm
        (((Matrix.toLin' H).equivOfDetNeZero
          (show LinearMap.det (Matrix.toLin' H) ≠ 0 by
            rw [LinearMap.det_toLin']; exact hH.ne_zero)).toContinuousLinearEquiv.trans e) A := by
  rw [scaledLogNorm_def, inducedLogNorm_def, inducedLogNorm_def]
  congr 1
  ext x
  have hdet : LinearMap.det (Matrix.toLin' H) ≠ 0 := by
    rw [LinearMap.det_toLin']; exact hH.ne_zero
  set eH : (m → ℝ) ≃ₗ[ℝ] (m → ℝ) := (Matrix.toLin' H).equivOfDetNeZero hdet
  have hinv : ∀ v : m → ℝ, eH.symm v = H⁻¹ *ᵥ v := fun v ↦ by
    apply eH.injective
    simp only [LinearEquiv.apply_symm_apply]
    symm
    change H *ᵥ (H⁻¹ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hH, Matrix.one_mulVec]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_trans_apply,
    LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_toContinuousLinearEquiv_symm',
    LinearMap.coe_toContinuousLinearMap']
  change e ((H * A * H⁻¹) *ᵥ e.symm x) = e (H *ᵥ (A *ᵥ eH.symm (e.symm x)))
  rw [hinv (e.symm x), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

end InducedLogNorm

/-! ### Shift and scaling properties of `Matrix.lpLogNorm` and `scaledLpLogNorm` -/

section LpAndScaledLogNorm

variable {m : Type*} [Fintype m] [DecidableEq m]
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Scalar shift property for `Matrix.lpLogNorm`: `μ_p(A + c • I) = μ_p(A) + c`. -/
theorem lpLogNorm_add_smul_one [Nonempty m] (A : Matrix m m ℝ) (c : ℝ) :
    Matrix.lpLogNorm p (A + c • (1 : Matrix m m ℝ)) = Matrix.lpLogNorm p A + c := by
  rw [← inducedLogNorm_withLp p, ← inducedLogNorm_withLp p, inducedLogNorm_add_smul_one]

/-- Commuted scalar shift property for `Matrix.lpLogNorm`: `μ_p(c • I + A) = c + μ_p(A)`. -/
theorem lpLogNorm_smul_one_add [Nonempty m] (c : ℝ) (A : Matrix m m ℝ) :
    Matrix.lpLogNorm p (c • (1 : Matrix m m ℝ) + A) = c + Matrix.lpLogNorm p A := by
  rw [add_comm, lpLogNorm_add_smul_one, add_comm]

/-- The `ℓ^p` logarithmic norm of `c • I` equals `c` on a nonempty index set. -/
theorem lpLogNorm_smul_one [Nonempty m] (c : ℝ) :
    Matrix.lpLogNorm p (c • (1 : Matrix m m ℝ)) = c := by
  rw [← inducedLogNorm_withLp p, inducedLogNorm_smul_one]

/-- Scalar shift property for `scaledLpLogNorm`: `μ_{p,H}(A + c • I) = μ_{p,H}(A) + c`. -/
theorem scaledLpLogNorm_add_smul_one [Nonempty m] {H : Matrix m m ℝ} (hH : IsUnit H.det)
    (A : Matrix m m ℝ) (c : ℝ) :
    scaledLpLogNorm p H (A + c • (1 : Matrix m m ℝ)) = scaledLpLogNorm p H A + c := by
  rw [scaledLpLogNorm_def, scaledLpLogNorm_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_nonsing_inv H hH,
    lpLogNorm_add_smul_one]

/-- Commuted scalar shift property for `scaledLpLogNorm`: `μ_{p,H}(c • I + A) = c + μ_{p,H}(A)`. -/
theorem scaledLpLogNorm_smul_one_add [Nonempty m] {H : Matrix m m ℝ} (hH : IsUnit H.det)
    (c : ℝ) (A : Matrix m m ℝ) :
    scaledLpLogNorm p H (c • (1 : Matrix m m ℝ) + A) = c + scaledLpLogNorm p H A := by
  rw [add_comm, scaledLpLogNorm_add_smul_one p hH, add_comm]

/-- The scaled `ℓ^p` logarithmic norm of `0` is `0`. -/
@[simp]
theorem scaledLpLogNorm_zero (H : Matrix m m ℝ) :
    scaledLpLogNorm p H (0 : Matrix m m ℝ) = 0 := by
  rw [scaledLpLogNorm_def, Matrix.mul_zero, Matrix.zero_mul, Matrix.lpLogNorm_zero]

/-- The scaled `ℓ^p` logarithmic norm of the identity matrix is `1` for invertible `H`. -/
theorem scaledLpLogNorm_one_mat [Nonempty m] {H : Matrix m m ℝ} (hH : IsUnit H.det) :
    scaledLpLogNorm p H (1 : Matrix m m ℝ) = 1 := by
  rw [scaledLpLogNorm_def, Matrix.mul_one, Matrix.mul_nonsing_inv H hH, Matrix.lpLogNorm_one]

/-- Subadditivity of `scaledLpLogNorm`. -/
theorem scaledLpLogNorm_add_le (H A B : Matrix m m ℝ) :
    scaledLpLogNorm p H (A + B) ≤ scaledLpLogNorm p H A + scaledLpLogNorm p H B := by
  rw [scaledLpLogNorm_def, scaledLpLogNorm_def, scaledLpLogNorm_def, Matrix.mul_add,
    Matrix.add_mul]
  exact Matrix.lpLogNorm_add_le p _ _

/-- Positive homogeneity of `scaledLpLogNorm`. -/
theorem scaledLpLogNorm_smul_of_nonneg (H : Matrix m m ℝ) {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix m m ℝ) :
    scaledLpLogNorm p H (c • A) = c * scaledLpLogNorm p H A := by
  rw [scaledLpLogNorm_def, scaledLpLogNorm_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.lpLogNorm_smul_of_nonneg p hc]

/-- Lipschitz bound for `scaledLpLogNorm` with respect to `scaledLpOpNorm`. -/
theorem abs_scaledLpLogNorm_sub_le (H A B : Matrix m m ℝ) :
    |scaledLpLogNorm p H A - scaledLpLogNorm p H B| ≤ scaledLpOpNorm p H (A - B) := by
  rw [scaledLpLogNorm_def, scaledLpLogNorm_def, scaledLpOpNorm_def, Matrix.mul_sub,
    Matrix.sub_mul]
  exact Matrix.abs_lpLogNorm_sub_le p _ _

/-- Lower bound `-μ_{p,H}(-A) ≤ μ_{p,H}(A)`. -/
theorem neg_scaledLpLogNorm_neg_le (H A : Matrix m m ℝ) :
    -scaledLpLogNorm p H (-A) ≤ scaledLpLogNorm p H A := by
  rw [scaledLpLogNorm_def, scaledLpLogNorm_def, Matrix.mul_neg, Matrix.neg_mul]
  exact Matrix.neg_lpLogNorm_neg_le p _

/-- Bound `|μ_{p,H}(A)| ≤ ‖A‖_{p,H}`. -/
theorem abs_scaledLpLogNorm_le (H A : Matrix m m ℝ) :
    |scaledLpLogNorm p H A| ≤ scaledLpOpNorm p H A := by
  rw [scaledLpLogNorm_def, scaledLpOpNorm_def]
  exact Matrix.abs_lpLogNorm_le_norm p _

/-- Convexity of `scaledLpLogNorm`. -/
theorem scaledLpLogNorm_convex_combo_le (H : Matrix m m ℝ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (A B : Matrix m m ℝ) :
    scaledLpLogNorm p H (c • A + (1 - c) • B) ≤
      c * scaledLpLogNorm p H A + (1 - c) * scaledLpLogNorm p H B := by
  have hc0 : 0 ≤ c := hc.1
  have hc1 : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
  calc scaledLpLogNorm p H (c • A + (1 - c) • B)
      ≤ scaledLpLogNorm p H (c • A) + scaledLpLogNorm p H ((1 - c) • B) :=
        scaledLpLogNorm_add_le p H _ _
    _ = c * scaledLpLogNorm p H A + (1 - c) * scaledLpLogNorm p H B := by
        rw [scaledLpLogNorm_smul_of_nonneg p H hc0, scaledLpLogNorm_smul_of_nonneg p H hc1]

end LpAndScaledLogNorm

/-! ### Eigenvalue real-part bound -/

section EigenvalueBound

variable {m : Type*} [Fintype m]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma re_eigenvalue_le_inducedLogNorm_of_re_ne_zero (e : (m → ℝ) ≃L[ℝ] E)
    {A : Matrix m m ℝ} {z : ℂ} {v : m → ℂ}
    (hv : A.map Complex.ofReal *ᵥ v = z • v) (hu_ne : (fun i ↦ (v i).re) ≠ 0) :
    z.re ≤ inducedLogNorm e A := by
  have hfin : FiniteDimensional ℝ E := e.toLinearEquiv.finiteDimensional
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set a : ℝ := z.re
  set b : ℝ := z.im
  set u : m → ℝ := fun i ↦ (v i).re
  set w : m → ℝ := fun i ↦ (v i).im
  have hAu : A *ᵥ u = a • u - b • w := by
    ext i
    have hi := congrArg Complex.re (congrFun hv i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Pi.sub_apply] at hi ⊢
    exact hi
  have hAw : A *ᵥ w = b • u + a • w := by
    ext i
    have hi := congrArg Complex.im (congrFun hv i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Pi.add_apply] at hi ⊢
    rw [add_comm] at hi
    exact hi
  set L : E →L[ℝ] E := inducedCLM e A
  let x : ℝ → m → ℝ := fun t ↦ Real.exp (a * t) • (Real.cos (b * t) • u - Real.sin (b * t) • w)
  let y : ℝ → E := fun t ↦ e (x t)
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t) t := fun t ↦ by
    have he_d : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      simpa [mul_comm] using h1.exp
    have hc_d : HasDerivAt (fun s : ℝ ↦ Real.cos (b * s)) (-(b * Real.sin (b * t))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ b * s) b t := by
        simpa using (hasDerivAt_id t).const_mul b
      simpa [mul_comm, neg_mul] using h1.cos
    have hs_d : HasDerivAt (fun s : ℝ ↦ Real.sin (b * s)) (b * Real.cos (b * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ b * s) b t := by
        simpa using (hasDerivAt_id t).const_mul b
      simpa [mul_comm] using h1.sin
    have hcomb : HasDerivAt (fun s : ℝ ↦ Real.cos (b * s) • u - Real.sin (b * s) • w)
        ((-(b * Real.sin (b * t))) • u - (b * Real.cos (b * t)) • w) t :=
      (hc_d.smul_const u).sub (hs_d.smul_const w)
    have hprod := he_d.smul hcomb
    refine hprod.congr_deriv ?_
    ext i
    have hAui := congrFun hAu i
    have hAwi := congrFun hAw i
    simp only [x, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul] at hAui hAwi ⊢
    rw [hAui, hAwi]
    ring
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (L (y t)) t := fun t ↦ by
    have hd := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hx_deriv t)
    have hLy : L (y t) = e (A *ᵥ x t) := by
      simp [L, y, inducedCLM_apply]
    rw [hLy]
    exact hd
  set T : ℝ := if b = 0 then 1 else 2 * Real.pi / |b|
  have hT_pos : 0 < T := by
    dsimp only [T]
    split_ifs with hb
    · norm_num
    · exact div_pos (by positivity) (abs_pos.mpr hb)
  have hcos_T : Real.cos (b * T) = 1 := by
    dsimp only [T]
    split_ifs with hb
    · simp [hb]
    · rcases lt_or_gt_of_ne hb with hneg | hpos
      · have : b * (2 * Real.pi / |b|) = -(2 * Real.pi) := by
          rw [abs_of_neg hneg]; field_simp [hneg.ne]
        rw [this, Real.cos_neg, Real.cos_two_pi]
      · have : b * (2 * Real.pi / |b|) = 2 * Real.pi := by
          rw [abs_of_pos hpos]; field_simp [hpos.ne']
        rw [this, Real.cos_two_pi]
  have hsin_T : Real.sin (b * T) = 0 := by
    dsimp only [T]
    split_ifs with hb
    · simp [hb]
    · rcases lt_or_gt_of_ne hb with hneg | hpos
      · have : b * (2 * Real.pi / |b|) = -(2 * Real.pi) := by
          rw [abs_of_neg hneg]; field_simp [hneg.ne]
        rw [this, Real.sin_neg, Real.sin_two_pi, neg_zero]
      · have : b * (2 * Real.pi / |b|) = 2 * Real.pi := by
          rw [abs_of_pos hpos]; field_simp [hpos.ne']
        rw [this, Real.sin_two_pi]
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy_deriv t).continuousAt
  have hLy_cont : Continuous (fun s ↦ L (y s)) := L.continuous.comp hy_cont
  have hLy_int : MeasureTheory.IntegrableOn (fun s ↦ L (y s)) (Set.Icc 0 T) :=
    hLy_cont.continuousOn.integrableOn_Icc
  have hy_eq_int : ∀ t ∈ Set.Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, L (y s) := fun t _ ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := y) (f' := fun s ↦ L (y s)) (fun s _ ↦ hy_deriv s) (hLy_cont.intervalIntegrable 0 t)
    exact eq_add_of_sub_eq' hftc.symm
  have ⟨hy_ac, hy_ae⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT_pos.le hLy_int).mpr hy_eq_int
  have hbound := ODE.norm_le_mul_exp_integral_logNorm (A := fun _ ↦ L) hT_pos.le
    MeasureTheory.aestronglyMeasurable_const
    (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne))
    hy_ac hy_ae T (Set.right_mem_Icc.mpr hT_pos.le)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hbound
  have hy0 : y 0 = e u := by simp [y, x]
  have hyT : y T = Real.exp (a * T) • e u := by
    simp [y, x, hcos_T, hsin_T, map_smul]
  rw [hy0, hyT, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)] at hbound
  have heu_pos : 0 < ‖e u‖ := norm_pos_iff.mpr fun h ↦ hu_ne (e.injective (by simpa using h))
  have hexp : Real.exp (a * T) ≤ Real.exp (T * L.logNorm) := by nlinarith
  have hmul : a * T ≤ T * L.logNorm := Real.exp_le_exp.mp hexp
  have ha_le : a ≤ L.logNorm := by nlinarith
  exact ha_le

/-- For any complex eigenpair `(z, v)` of a real matrix `A`, the real part of `z` is bounded above
by every induced logarithmic norm of `A`. -/
theorem re_eigenvalue_le_inducedLogNorm (e : (m → ℝ) ≃L[ℝ] E) {A : Matrix m m ℝ}
    {z : ℂ} {v : m → ℂ} (hv_ne : v ≠ 0) (hv : A.map Complex.ofReal *ᵥ v = z • v) :
    z.re ≤ inducedLogNorm e A := by
  by_cases hu : (fun i ↦ (v i).re) = 0
  · have hw : (fun i ↦ (v i).im) ≠ 0 := by
      intro hw
      apply hv_ne
      ext i
      apply Complex.ext
      · simpa using congrFun hu i
      · simpa using congrFun hw i
    have hvI : A.map Complex.ofReal *ᵥ (Complex.I • v) = z • (Complex.I • v) := by
      rw [Matrix.mulVec_smul, hv, smul_comm]
    have huI : (fun i ↦ ((Complex.I • v) i).re) ≠ 0 := by
      intro h0
      apply hw
      ext i
      have hi := congrFun h0 i
      simpa using hi
    exact re_eigenvalue_le_inducedLogNorm_of_re_ne_zero e hvI huI
  · exact re_eigenvalue_le_inducedLogNorm_of_re_ne_zero e hv hu

/-- Every complex root of the characteristic polynomial of a real matrix `A` has real part bounded
above by every induced logarithmic norm of `A`. -/
theorem re_root_charpoly_le_inducedLogNorm [DecidableEq m] (e : (m → ℝ) ≃L[ℝ] E)
    {A : Matrix m m ℝ} {z : ℂ} (hz : Polynomial.aeval z A.charpoly = 0) :
    z.re ≤ inducedLogNorm e A := by
  have hdet : (Matrix.scalar m z - A.map Complex.ofReal).det = 0 := by
    have hmap : A.map Complex.ofReal = A.map Complex.ofRealHom := rfl
    rw [hmap, ← Matrix.eval_charpoly, Matrix.charpoly_map]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hz
    exact hz
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv : A.map Complex.ofReal *ᵥ v = z • v := by
    have hsub : Matrix.scalar m z *ᵥ v - A.map Complex.ofReal *ᵥ v = 0 := by
      rwa [← Matrix.sub_mulVec]
    have hsc : Matrix.scalar m z *ᵥ v = z • v := by
      ext i
      simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [hsc, sub_eq_zero] at hsub
    exact hsub.symm
  exact re_eigenvalue_le_inducedLogNorm e hv_ne hv

/-- Every complex eigenvalue of `A` satisfies `Re(z) ≤ μ_p(A)`. -/
theorem re_eigenvalue_le_lpLogNorm [DecidableEq m] (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : Matrix m m ℝ}
    {z : ℂ} {v : m → ℂ} (hv_ne : v ≠ 0) (hv : A.map Complex.ofReal *ᵥ v = z • v) :
    z.re ≤ Matrix.lpLogNorm p A := by
  rw [← inducedLogNorm_withLp p]
  exact re_eigenvalue_le_inducedLogNorm _ hv_ne hv

/-- Every complex root of `A.charpoly` satisfies `Re(z) ≤ μ_p(A)`. -/
theorem re_root_charpoly_le_lpLogNorm [DecidableEq m] (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : Matrix m m ℝ}
    {z : ℂ} (hz : Polynomial.aeval z A.charpoly = 0) :
    z.re ≤ Matrix.lpLogNorm p A := by
  rw [← inducedLogNorm_withLp p]
  exact re_root_charpoly_le_inducedLogNorm _ hz

/-- Every complex eigenvalue of `A` satisfies `Re(z) ≤ μ_{p,H}(A)` for any invertible `H`. -/
theorem re_eigenvalue_le_scaledLpLogNorm [DecidableEq m] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H A : Matrix m m ℝ} (hH : IsUnit H.det) {z : ℂ} {v : m → ℂ} (hv_ne : v ≠ 0)
    (hv : A.map Complex.ofReal *ᵥ v = z • v) :
    z.re ≤ scaledLpLogNorm p H A := by
  have hHC : IsUnit (H.map Complex.ofReal).det := by
    have hdet : (H.map Complex.ofReal).det = Complex.ofRealHom H.det :=
      (RingHom.map_det Complex.ofRealHom H).symm
    rw [hdet]
    exact hH.map Complex.ofRealHom
  let w : m → ℂ := H.map Complex.ofReal *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv_ne
    have : (H.map Complex.ofReal)⁻¹ *ᵥ w = 0 := by simp [hw0]
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hHC, Matrix.one_mulVec] at this
  have hmap_mul : ∀ X Y : Matrix m m ℝ,
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := fun _ _ ↦
    Matrix.map_mul (f := Complex.ofRealHom)
  have hmap_inv : H⁻¹.map Complex.ofReal = (H.map Complex.ofReal)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hmap_mul, Matrix.mul_nonsing_inv H hH]
    exact Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)
  have hw : (H * A * H⁻¹).map Complex.ofReal *ᵥ w = z • w := by
    rw [hmap_mul, hmap_mul, hmap_inv]
    simp only [w, Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHC, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rw [scaledLpLogNorm_def]
  exact re_eigenvalue_le_lpLogNorm p hw_ne hw

/-- Every complex root of `A.charpoly` satisfies `Re(z) ≤ μ_{p,H}(A)` for any invertible `H`. -/
theorem re_root_charpoly_le_scaledLpLogNorm [DecidableEq m] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H A : Matrix m m ℝ} (hH : IsUnit H.det) {z : ℂ} (hz : Polynomial.aeval z A.charpoly = 0) :
    z.re ≤ scaledLpLogNorm p H A := by
  let e : (m → ℝ) ≃L[ℝ] WithLp p (m → ℝ) :=
    (WithLp.linearEquiv p ℝ (m → ℝ)).symm.toContinuousLinearEquiv
  rw [scaledLpLogNorm_def, ← inducedLogNorm_withLp p, ← scaledLogNorm_def (inducedLogNorm e) H A,
    scaledLogNorm_inducedLogNorm e hH]
  exact re_root_charpoly_le_inducedLogNorm _ hz

end EigenvalueBound

/-! ### Invariance under signed permutation matrices -/

section SignedPermInvariance

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A real matrix `U` is a signed permutation matrix if it is the product of a permutation matrix
and a diagonal signature matrix with entries in `{-1, 1}`. -/
def IsSignedPermMatrix (U : Matrix m m ℝ) : Prop :=
  ∃ (σ : Equiv.Perm m) (s : m → ℝ), (∀ i, |s i| = 1) ∧ U = permMatrix σ ℝ * Matrix.diagonal s

/-- Definitional equation for `IsSignedPermMatrix`. -/
theorem isSignedPermMatrix_def (U : Matrix m m ℝ) :
    IsSignedPermMatrix U =
      ∃ (σ : Equiv.Perm m) (s : m → ℝ),
        (∀ i, |s i| = 1) ∧ U = permMatrix σ ℝ * Matrix.diagonal s := by rfl

/-- Characterization of `IsSignedPermMatrix`. -/
theorem isSignedPermMatrix_iff {U : Matrix m m ℝ} :
    IsSignedPermMatrix U ↔
      ∃ (σ : Equiv.Perm m) (s : m → ℝ),
        (∀ i, |s i| = 1) ∧ U = permMatrix σ ℝ * Matrix.diagonal s := by rfl

private lemma signedPerm_mulVec_apply (σ : Equiv.Perm m) (s v : m → ℝ) (i : m) :
    ((permMatrix σ ℝ * Matrix.diagonal s) *ᵥ v) i = s (σ.symm i) * v (σ.symm i) := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp [Matrix.mul_diagonal]
  · intro j _ hj
    have hne : i ≠ σ j := fun h ↦ hj (by rw [h, Equiv.symm_apply_apply])
    simp [Matrix.mul_diagonal, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every signed permutation matrix is orthogonal: `U * Uᵀ = 1`. -/
theorem IsSignedPermMatrix.mul_transpose {U : Matrix m m ℝ} (hU : IsSignedPermMatrix U) :
    U * Uᵀ = 1 := by
  rcases hU with ⟨σ, s, hs, rfl⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, Matrix.mul_diagonal, permMatrix_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, one_mul]
      have hsq : s (σ.symm i) * s (σ.symm i) = |s (σ.symm i)| ^ 2 := by
        rw [sq, ← abs_mul_abs_self]
      rw [hsq, hs (σ.symm i), one_pow]
    · have hne : j ≠ i := Ne.symm hij
      simp [hne, hij]
  · intro k _ hk
    have hne : i ≠ σ k := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every signed permutation matrix is orthogonal: `Uᵀ * U = 1`. -/
theorem IsSignedPermMatrix.transpose_mul {U : Matrix m m ℝ} (hU : IsSignedPermMatrix U) :
    Uᵀ * U = 1 := by
  rcases hU with ⟨σ, s, hs, rfl⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, Matrix.mul_diagonal, permMatrix_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, one_mul]
      have hsq : s i * s i = |s i| ^ 2 := by rw [sq, ← abs_mul_abs_self]
      rw [hsq, hs i, one_pow]
    · have hne : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
      simp [hne, hij]
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The transpose of a signed permutation matrix is a signed permutation matrix. -/
theorem IsSignedPermMatrix.transpose {U : Matrix m m ℝ} (hU : IsSignedPermMatrix U) :
    IsSignedPermMatrix Uᵀ := by
  rcases hU with ⟨σ, s, hs, rfl⟩
  refine ⟨σ.symm, fun j ↦ s (σ.symm j), fun j ↦ hs (σ.symm j), ?_⟩
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_diagonal, permMatrix_apply]
  by_cases h : i = σ.symm j
  · subst h
    simp
  · have hne : j ≠ σ i := fun heq ↦ h (by rw [heq, Equiv.symm_apply_apply])
    simp [h, hne]

/-- Every signed permutation matrix has unit determinant. -/
theorem IsSignedPermMatrix.isUnit_det {U : Matrix m m ℝ} (hU : IsSignedPermMatrix U) :
    IsUnit U.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_exists.mpr ⟨Uᵀ, hU.mul_transpose, hU.transpose_mul⟩

/-- The inverse of a signed permutation matrix equals its transpose. -/
theorem IsSignedPermMatrix.inv_eq_transpose {U : Matrix m m ℝ} (hU : IsSignedPermMatrix U) :
    U⁻¹ = Uᵀ :=
  Matrix.inv_eq_right_inv hU.mul_transpose

/-- The duality matrix `dualityMatrix k n ℝ` is a signed permutation matrix. -/
theorem isSignedPermMatrix_dualityMatrix (k n : ℕ) :
    IsSignedPermMatrix (dualityMatrix k n ℝ) := by
  refine ⟨revPerm (n.choose k), fun j ↦ (idxSign (lexEmbEquiv k n j) : ℝ), fun j ↦ ?_,
    dualityMatrix_eq_perm_mul_diagonal k n ℝ⟩
  dsimp only
  rw [idxSign_def]
  simp

/-- The transpose `(dualityMatrix k n ℝ)ᵀ` is a signed permutation matrix. -/
theorem isSignedPermMatrix_dualityMatrix_transpose (k n : ℕ) :
    IsSignedPermMatrix (dualityMatrix k n ℝ)ᵀ :=
  (isSignedPermMatrix_dualityMatrix k n).transpose

/-- Any signed permutation matrix acts as an isometry on `WithLp p (m → ℝ)` for every `p ≥ 1`. -/
theorem norm_toLpCLM_signedPerm_isometry (p : ℝ≥0∞) [Fact (1 ≤ p)] {U : Matrix m m ℝ}
    (hU : IsSignedPermMatrix U) (x : WithLp p (m → ℝ)) :
    ‖Matrix.toLpCLM p U x‖ = ‖x‖ := by
  rcases hU with ⟨σ, s, hs, rfl⟩
  have hcomp : ∀ i : m, ‖(Matrix.toLpCLM p (permMatrix σ ℝ * Matrix.diagonal s) x).ofLp i‖ =
      ‖x.ofLp (σ.symm i)‖ := fun i ↦ by
    rw [Matrix.toLpCLM_apply, WithLp.ofLp_toLp, signedPerm_mulVec_apply, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, hs (σ.symm i), one_mul]
  by_cases htop : p = ∞
  · subst htop
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    simp_rw [hcomp]
    exact Equiv.iSup_comp (g := fun j ↦ ‖x.ofLp j‖) σ.symm
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' htop
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    congr 1
    simp_rw [hcomp]
    exact Equiv.sum_comp σ.symm (fun j ↦ ‖x.ofLp j‖ ^ p.toReal)

/-- Conjugation by a signed permutation matrix preserves the induced `ℓ^p` operator norm. -/
theorem scaledLpOpNorm_of_isSignedPermMatrix (p : ℝ≥0∞) [Fact (1 ≤ p)] {U : Matrix m m ℝ}
    (hU : IsSignedPermMatrix U) (A : Matrix m m ℝ) :
    scaledLpOpNorm p U A = ‖Matrix.toLpCLM p A‖ := by
  have hle : ∀ {V : Matrix m m ℝ} (hV : IsSignedPermMatrix V) (B : Matrix m m ℝ),
      ‖Matrix.toLpCLM p (V * B * V⁻¹)‖ ≤ ‖Matrix.toLpCLM p B‖ := fun {V} hV B ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [Matrix.toLpCLM_mul, Matrix.toLpCLM_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, norm_toLpCLM_signedPerm_isometry p hV]
    have hVinv : IsSignedPermMatrix V⁻¹ := by
      rw [hV.inv_eq_transpose]; exact hV.transpose
    calc ‖Matrix.toLpCLM p B (Matrix.toLpCLM p V⁻¹ x)‖
        ≤ ‖Matrix.toLpCLM p B‖ * ‖Matrix.toLpCLM p V⁻¹ x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖Matrix.toLpCLM p B‖ * ‖x‖ := by
          rw [norm_toLpCLM_signedPerm_isometry p hVinv]
  rw [scaledLpOpNorm_def]
  refine le_antisymm (hle hU A) ?_
  have hUinv : IsSignedPermMatrix U⁻¹ := by
    rw [hU.inv_eq_transpose]; exact hU.transpose
  have hback := hle hUinv (U * A * U⁻¹)
  have hsimp : U⁻¹ * (U * A * U⁻¹) * (U⁻¹)⁻¹ = A := by
    rw [hU.inv_eq_transpose, hU.transpose.inv_eq_transpose, Matrix.transpose_transpose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU.transpose_mul, Matrix.one_mul,
      Matrix.mul_assoc, hU.transpose_mul, Matrix.mul_one]
  rwa [hsimp] at hback

/-- Conjugation by a signed permutation matrix leaves every `ℓ^p` logarithmic norm invariant. -/
theorem scaledLpLogNorm_of_isSignedPermMatrix (p : ℝ≥0∞) [Fact (1 ≤ p)] {U : Matrix m m ℝ}
    (hU : IsSignedPermMatrix U) (A : Matrix m m ℝ) :
    scaledLpLogNorm p U A = Matrix.lpLogNorm p A := by
  rw [scaledLpLogNorm_def, Matrix.lpLogNorm_def, Matrix.lpLogNorm_def,
    ContinuousLinearMap.logNorm_eq_sInf, ContinuousLinearMap.logNorm_eq_sInf]
  have hnorm : ∀ h : ℝ,
      ‖(1 : WithLp p (m → ℝ) →L[ℝ] WithLp p (m → ℝ)) + h • Matrix.toLpCLM p (U * A * U⁻¹)‖ =
        ‖(1 : WithLp p (m → ℝ) →L[ℝ] WithLp p (m → ℝ)) + h • Matrix.toLpCLM p A‖ := fun h ↦ by
    have h1 : (1 : WithLp p (m → ℝ) →L[ℝ] WithLp p (m → ℝ)) +
        h • Matrix.toLpCLM p (U * A * U⁻¹) = Matrix.toLpCLM p (U * (1 + h • A) * U⁻¹) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_nonsing_inv U hU.isUnit_det,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.toLpCLM_add, Matrix.toLpCLM_one,
        Matrix.toLpCLM_smul]
    have h2 : (1 : WithLp p (m → ℝ) →L[ℝ] WithLp p (m → ℝ)) + h • Matrix.toLpCLM p A =
        Matrix.toLpCLM p (1 + h • A) := by
      rw [Matrix.toLpCLM_add, Matrix.toLpCLM_one, Matrix.toLpCLM_smul]
    rw [h1, h2, ← scaledLpOpNorm_def, scaledLpOpNorm_of_isSignedPermMatrix p hU]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor <;> rintro ⟨h, hh, rfl⟩ <;> exact ⟨h, hh, by rw [hnorm h]⟩

/-- Scaling by `dualityMatrix k n ℝ` leaves every `ℓ^p` logarithmic norm invariant. -/
theorem scaledLpLogNorm_dualityMatrix (p : ℝ≥0∞) [Fact (1 ≤ p)] (k n : ℕ)
    (A : Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℝ) :
    scaledLpLogNorm p (dualityMatrix k n ℝ) A = Matrix.lpLogNorm p A :=
  scaledLpLogNorm_of_isSignedPermMatrix p (isSignedPermMatrix_dualityMatrix k n) A

/-- Scaling by `(dualityMatrix k n ℝ)ᵀ` leaves every `ℓ^p` logarithmic norm invariant. -/
theorem scaledLpLogNorm_dualityMatrix_transpose (p : ℝ≥0∞) [Fact (1 ≤ p)] (k n : ℕ)
    (A : Matrix (Fin (n.choose k)) (Fin (n.choose k)) ℝ) :
    scaledLpLogNorm p (dualityMatrix k n ℝ)ᵀ A = Matrix.lpLogNorm p A :=
  scaledLpLogNorm_of_isSignedPermMatrix p (isSignedPermMatrix_dualityMatrix_transpose k n) A

end SignedPermInvariance

/-! ### Hölder duality for matrix norms and logarithmic norms -/

section HolderDuality

variable {m : Type*} [Fintype m]

/-- Explicit Hölder conjugacy of `p` and `p / (p - 1)` for `1 < p < ∞`. -/
theorem holderConjugate_div_sub_one {p : ℝ≥0∞} (hp : 1 ≤ p) (hp1 : p ≠ 1) (hptop : p ≠ ∞) :
    p.HolderConjugate (p / (p - 1)) := by
  rw [ENNReal.holderConjugate_iff]
  have hp_ne0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hsub_ne0 : p - 1 ≠ 0 := by
    intro h0
    exact hp1 (le_antisymm (tsub_eq_zero_iff_le.mp h0) hp)
  have hinv_div : (p / (p - 1))⁻¹ = (p - 1) / p :=
    ENNReal.inv_div (Or.inr hptop) (Or.inl hsub_ne0)
  rw [hinv_div, div_eq_mul_inv]
  nth_rw 1 [← one_mul p⁻¹]
  rw [← add_mul, add_comm (1 : ℝ≥0∞), tsub_add_cancel_of_le hp, ENNReal.mul_inv_cancel hp_ne0 hptop]

/-- Hölder conjugacy of `2` with itself in `ℝ≥0∞`. -/
theorem holderConjugate_two_two : (2 : ℝ≥0∞).HolderConjugate 2 := by
  have h := holderConjugate_div_sub_one (p := 2) (by norm_num) (by norm_num) (by simp)
  have hsub : (2 : ℝ≥0∞) - 1 = 1 := by
    rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
  simpa [hsub] using h

/-- For every `p ≥ 1`, `p` and `conjExp p` are Hölder conjugate exponents. -/
theorem holderConjugate_conjExp {p : ℝ≥0∞} (hp : 1 ≤ p) : p.HolderConjugate (conjExp p) := by
  rw [conjExp_def]
  by_cases hp1 : p = 1
  · subst hp1
    simp [ENNReal.holderConjugate_iff]
  · by_cases hptop : p = ∞
    · subst hptop
      simp [ENNReal.holderConjugate_iff]
    · simp only [hp1, hptop, ↓reduceIte]
      exact holderConjugate_div_sub_one hp hp1 hptop

private lemma real_holderConjugate_of_ennreal {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (hp1 : p ≠ 1) (hptop : p ≠ ∞) : p.toReal.HolderConjugate q.toReal := by
  have hp_gt : 1 < p.toReal := by
    have hlt : (1 : ℝ≥0∞) < p := lt_of_le_of_ne hpq.one_le (Ne.symm hp1)
    simpa using ENNReal.toReal_strict_mono hptop hlt
  refine Real.holderConjugate_iff.mpr ⟨hp_gt, ?_⟩
  have hinv := hpq.inv_add_inv_eq_one
  have hp_inv_top : p⁻¹ ≠ ∞ := by simp [hpq.ne_zero]
  have hq_inv_top : q⁻¹ ≠ ∞ := by simp [hpq.symm.ne_zero]
  have hto := congrArg ENNReal.toReal hinv
  rw [ENNReal.toReal_add hp_inv_top hq_inv_top, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_one] at hto
  simpa [one_div] using hto

private lemma abs_dotProduct_le_mul_lpNorm {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (x : WithLp p (m → ℝ)) (y : WithLp q (m → ℝ)) :
    |x.ofLp ⬝ᵥ y.ofLp| ≤ ‖x‖ * ‖y‖ := by
  have htri : |x.ofLp ⬝ᵥ y.ofLp| ≤ ∑ i : m, |x.ofLp i| * |y.ofLp i| := by
    calc |x.ofLp ⬝ᵥ y.ofLp|
        = |∑ i : m, x.ofLp i * y.ofLp i| := rfl
      _ ≤ ∑ i : m, |x.ofLp i * y.ofLp i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : m, |x.ofLp i| * |y.ofLp i| := by simp [abs_mul]
  refine htri.trans ?_
  by_cases hp1 : p = 1
  · subst hp1
    have hqtop : q = ∞ := hpq.symm.eq_top_iff_eq_one.mpr rfl
    subst hqtop
    rw [PiLp.norm_eq_of_L1, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hyi : |y.ofLp i| ≤ ‖y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    exact mul_le_mul_of_nonneg_left hyi (abs_nonneg _)
  · by_cases hptop : p = ∞
    · subst hptop
      have hq1 : q = 1 := hpq.eq_top_iff_eq_one.mp rfl
      subst hq1
      rw [PiLp.norm_eq_of_L1, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hxi : |x.ofLp i| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      exact mul_le_mul_of_nonneg_right hxi (abs_nonneg _)
    · have hr := real_holderConjugate_of_ennreal hpq hp1 hptop
      have hp_pos : 0 < p.toReal := hr.pos
      have hq_pos : 0 < q.toReal := hr.symm.pos
      rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hq_pos]
      simpa [Real.norm_eq_abs] using
        Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := fun i ↦ |x.ofLp i|)
          (g := fun i ↦ |y.ofLp i|) hr (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)

private lemma exists_dual_norming_vector {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {y : WithLp p (m → ℝ)} (hy : y ≠ 0) :
    ∃ z : WithLp q (m → ℝ), 0 < ‖z‖ ∧ y.ofLp ⬝ᵥ z.ofLp = ‖y‖ * ‖z‖ := by
  classical
  have hm : Nonempty m := by
    by_contra h
    rw [not_nonempty_iff] at h
    apply hy
    ext i
    exact IsEmpty.elim h i
  by_cases hp1 : p = 1
  · subst hp1
    have hqtop : q = ∞ := hpq.symm.eq_top_iff_eq_one.mpr rfl
    subst hqtop
    let z : WithLp ∞ (m → ℝ) := WithLp.toLp ∞ fun i ↦ if 0 ≤ y.ofLp i then (1 : ℝ) else -1
    have hz_norm : ‖z‖ = 1 := by
      rw [PiLp.norm_eq_ciSup]
      have h1 : ∀ i : m, ‖z.ofLp i‖ = 1 := fun i ↦ by
        simp only [z, Real.norm_eq_abs]
        split_ifs <;> norm_num
      simp [h1]
    refine ⟨z, by rw [hz_norm]; exact zero_lt_one, ?_⟩
    rw [hz_norm, mul_one, PiLp.norm_eq_of_L1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [z, Real.norm_eq_abs]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
  · by_cases hptop : p = ∞
    · subst hptop
      have hq1 : q = 1 := hpq.eq_top_iff_eq_one.mp rfl
      subst hq1
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : m ↦ |y.ofLp i|)
        Finset.univ_nonempty
      let s₀ : ℝ := if 0 ≤ y.ofLp i₀ then 1 else -1
      let z : WithLp 1 (m → ℝ) := WithLp.toLp 1 (Pi.single i₀ s₀)
      have hs₀_abs : |s₀| = 1 := by dsimp [s₀]; split_ifs <;> norm_num
      have hz_norm : ‖z‖ = 1 := by
        rw [PiLp.norm_eq_of_L1]
        rw [Finset.sum_eq_single i₀]
        · simpa [z, Real.norm_eq_abs] using hs₀_abs
        · intro j _ hj
          simp [z, Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hy_norm : ‖y‖ = |y.ofLp i₀| := by
        rw [PiLp.norm_eq_ciSup]
        refine le_antisymm ?_ ?_
        · exact ciSup_le fun i ↦ by simpa [Real.norm_eq_abs] using hi₀ i (Finset.mem_univ i)
        · exact le_ciSup (Finite.bddAbove_range (fun i : m ↦ ‖y.ofLp i‖)) i₀
      refine ⟨z, by rw [hz_norm]; exact zero_lt_one, ?_⟩
      rw [hz_norm, mul_one, hy_norm, dotProduct]
      rw [Finset.sum_eq_single i₀]
      · simp only [z, Pi.single_eq_same, s₀]
        split_ifs with h
        · rw [mul_one, abs_of_nonneg h]
        · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
      · intro j _ hj
        simp [z, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hr := real_holderConjugate_of_ennreal hpq hp1 hptop
      set pr : ℝ := p.toReal
      set qr : ℝ := q.toReal
      have hp_pos : 0 < pr := hr.pos
      have hq_pos : 0 < qr := hr.symm.pos
      have hpm1_pos : 0 < pr - 1 := sub_pos.mpr hr.lt
      let z : WithLp q (m → ℝ) :=
        WithLp.toLp q fun i ↦ (if 0 ≤ y.ofLp i then (1 : ℝ) else -1) * |y.ofLp i| ^ (pr - 1)
      set S : ℝ := ∑ i : m, |y.ofLp i| ^ pr
      have hS_pos : 0 < S := by
        have hne : ∃ i : m, y.ofLp i ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hy
          ext i
          exact hall i
        rcases hne with ⟨i₀, hi₀⟩
        refine lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hi₀) pr) ?_
        exact Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) pr)
          (Finset.mem_univ i₀)
      have hz_norm : ‖z‖ = S ^ (1 / qr) := by
        rw [PiLp.norm_eq_sum hq_pos]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have habs_z : ‖z.ofLp i‖ = |y.ofLp i| ^ (pr - 1) := by
          simp only [z, Real.norm_eq_abs, abs_mul]
          have hsign : |(if 0 ≤ y.ofLp i then (1 : ℝ) else -1)| = 1 := by
            split_ifs <;> norm_num
          rw [hsign, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        rw [habs_z, ← Real.rpow_mul (abs_nonneg _), hr.sub_one_mul_conj]
      have hy_norm : ‖y‖ = S ^ (1 / pr) := by
        rw [PiLp.norm_eq_sum hp_pos]
        simp only [S, pr, Real.norm_eq_abs]
      have hdot : y.ofLp ⬝ᵥ z.ofLp = S := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [z]
        have hsign_mul : y.ofLp i * (if 0 ≤ y.ofLp i then (1 : ℝ) else -1) = |y.ofLp i| := by
          split_ifs with h
          · rw [mul_one, abs_of_nonneg h]
          · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
        rw [← mul_assoc, hsign_mul]
        by_cases hyi : y.ofLp i = 0
        · simp [hyi, Real.zero_rpow hp_pos.ne', Real.zero_rpow hpm1_pos.ne']
        · have hpos : 0 < |y.ofLp i| := abs_pos.mpr hyi
          calc |y.ofLp i| * |y.ofLp i| ^ (pr - 1)
              = |y.ofLp i| ^ (1 : ℝ) * |y.ofLp i| ^ (pr - 1) := by rw [Real.rpow_one]
            _ = |y.ofLp i| ^ (1 + (pr - 1)) := (Real.rpow_add hpos 1 (pr - 1)).symm
            _ = |y.ofLp i| ^ pr := by rw [add_sub_cancel]
      refine ⟨z, by rw [hz_norm]; exact Real.rpow_pos_of_pos hS_pos _, ?_⟩
      rw [hdot, hy_norm, hz_norm, ← Real.rpow_add hS_pos]
      simp only [one_div]
      rw [hr.inv_add_inv_eq_one, Real.rpow_one]

private lemma norm_toLpCLM_le_transpose [DecidableEq m] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (A : Matrix m m ℝ) :
    ‖Matrix.toLpCLM p A‖ ≤ ‖Matrix.toLpCLM q Aᵀ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  by_cases hAx : Matrix.toLpCLM p A x = 0
  · rw [hAx, norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · obtain ⟨z, hz_pos, hz_eq⟩ := exists_dual_norming_vector hpq hAx
    have hmul : ‖Matrix.toLpCLM p A x‖ * ‖z‖ ≤ (‖Matrix.toLpCLM q Aᵀ‖ * ‖x‖) * ‖z‖ := by
      calc ‖Matrix.toLpCLM p A x‖ * ‖z‖
          = (Matrix.toLpCLM p A x).ofLp ⬝ᵥ z.ofLp := hz_eq.symm
        _ = (A *ᵥ x.ofLp) ⬝ᵥ z.ofLp := by rw [Matrix.toLpCLM_apply, WithLp.ofLp_toLp]
        _ = x.ofLp ⬝ᵥ (Aᵀ *ᵥ z.ofLp) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm,
              Matrix.mulVec_transpose]
        _ ≤ |x.ofLp ⬝ᵥ (Matrix.toLpCLM q Aᵀ z).ofLp| := by
            rw [Matrix.toLpCLM_apply, WithLp.ofLp_toLp]
            exact le_abs_self _
        _ ≤ ‖x‖ * ‖Matrix.toLpCLM q Aᵀ z‖ := abs_dotProduct_le_mul_lpNorm hpq x _
        _ ≤ ‖x‖ * (‖Matrix.toLpCLM q Aᵀ‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = (‖Matrix.toLpCLM q Aᵀ‖ * ‖x‖) * ‖z‖ := by ring
    exact le_of_mul_le_mul_right hmul hz_pos

/-- Hölder duality for induced `ℓ^p` operator norms: `‖A‖_p = ‖Aᵀ‖_q` for conjugate exponents. -/
theorem norm_toLpCLM_eq_transpose [DecidableEq m] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (A : Matrix m m ℝ) :
    ‖Matrix.toLpCLM p A‖ = ‖Matrix.toLpCLM q Aᵀ‖ := by
  refine le_antisymm (norm_toLpCLM_le_transpose hpq A) ?_
  simpa using norm_toLpCLM_le_transpose hpq.symm Aᵀ

/-- Hölder duality for `ℓ^p` matrix logarithmic norms: `μ_p(A) = μ_q(Aᵀ)` for conjugate
exponents `p, q ∈ [1, ∞]` satisfying `p⁻¹ + q⁻¹ = 1`. -/
theorem lpLogNorm_eq_transpose [DecidableEq m] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (A : Matrix m m ℝ) :
    Matrix.lpLogNorm p A = Matrix.lpLogNorm q Aᵀ := by
  rw [Matrix.lpLogNorm_def, Matrix.lpLogNorm_def,
    ContinuousLinearMap.logNorm_eq_sInf, ContinuousLinearMap.logNorm_eq_sInf]
  have hone : ‖(1 : WithLp p (m → ℝ) →L[ℝ] WithLp p (m → ℝ))‖ =
      ‖(1 : WithLp q (m → ℝ) →L[ℝ] WithLp q (m → ℝ))‖ := by
    rw [← Matrix.toLpCLM_one (p := p), ← Matrix.toLpCLM_one (p := q),
      norm_toLpCLM_eq_transpose hpq, Matrix.transpose_one]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_Ioi]
  have hnorm : ∀ h : ℝ,
      ‖(1 : WithLp p (m → ℝ) →L[ℝ] WithLp p (m → ℝ)) + h • Matrix.toLpCLM p A‖ =
        ‖(1 : WithLp q (m → ℝ) →L[ℝ] WithLp q (m → ℝ)) + h • Matrix.toLpCLM q Aᵀ‖ := fun h ↦ by
    rw [← Matrix.toLpCLM_one, ← Matrix.toLpCLM_smul, ← Matrix.toLpCLM_add,
      norm_toLpCLM_eq_transpose hpq, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.toLpCLM_add, Matrix.toLpCLM_one, Matrix.toLpCLM_smul]
  constructor <;> rintro ⟨h, hh, rfl⟩ <;> refine ⟨h, hh, ?_⟩ <;> rw [hnorm h, hone]

/-- Closed-form column-sum formula for the `ℓ^1` matrix logarithmic norm:
`μ_1(A) = max_j (A j j + ∑_{i ≠ j} |A i j|)`. -/
theorem lpLogNorm_one_eq_sup' [DecidableEq m] [Nonempty m] (A : Matrix m m ℝ) :
    Matrix.lpLogNorm 1 A =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ A j j + ∑ i ∈ Finset.univ.erase j, |A i j|) := by
  have hpq : (1 : ℝ≥0∞).HolderConjugate ∞ := by
    rw [ENNReal.holderConjugate_iff]; simp
  rw [lpLogNorm_eq_transpose hpq, Matrix.lpLogNorm_top_eq_sup']
  simp [Matrix.transpose_apply]

/-- The Euclidean (`ℓ^2`) logarithmic norm is invariant under transposition. -/
theorem lpLogNorm_two_transpose [DecidableEq m] (A : Matrix m m ℝ) :
    Matrix.lpLogNorm 2 Aᵀ = Matrix.lpLogNorm 2 A :=
  (lpLogNorm_eq_transpose holderConjugate_two_two A).symm

end HolderDuality

/-! ### Quadratic Lyapunov characterization and Smith's bound for `μ_{2,P}(-A)` -/

section SmithLyapunovBound

variable {m : Type*} [Fintype m]

/-- Every symmetric positive definite real matrix `Q` admits a symmetric positive definite square
root `P` satisfying `P * P = Q`. -/
theorem exists_posDef_sq_eq {Q : Matrix m m ℝ} (hQ : Q.PosDef) :
    ∃ P : Matrix m m ℝ, P.PosDef ∧ P * P = Q := by
  classical
  let P : Matrix m m ℝ := CFC.sqrt Q
  have hP_psd : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  have hP_herm : P.IsHermitian := hP_psd.isHermitian
  have hP_symm : Pᵀ = P := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP_herm
  have hP_sq : P * P = Q := by
    simpa [P, hP_symm] using hQ.posSemidef.sqrt_mul_transpose_sqrt
  refine ⟨P, ?_, hP_sq⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hP_herm, fun x hx ↦ ?_⟩
  have hnn : 0 ≤ star x ⬝ᵥ P *ᵥ x :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP_psd).2 x
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  have hPx : P *ᵥ x = 0 := hP_psd.dotProduct_mulVec_zero_iff.mp hzero.symm
  have hQx : Q *ᵥ x = 0 := by
    rw [← hP_sq, ← Matrix.mulVec_mulVec, hPx, Matrix.mulVec_zero]
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hx
  simp [hQx] at hpos

/-- Quadratic-form characterization of the Euclidean logarithmic norm:
`μ_2(B) ≤ θ` if and only if `v ⬝ᵥ (B *ᵥ v) ≤ θ * (v ⬝ᵥ v)` for every vector `v`. -/
theorem lpLogNorm_two_le_iff [DecidableEq m] [Nonempty m] (B : Matrix m m ℝ) (θ : ℝ) :
    Matrix.lpLogNorm 2 B ≤ θ ↔ ∀ v : m → ℝ, v ⬝ᵥ (B *ᵥ v) ≤ θ * (v ⬝ᵥ v) := by
  have hNontriv : Nontrivial (EuclideanSpace ℝ m) := by
    obtain ⟨i₀⟩ := ‹Nonempty m›
    exact ⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦
      zero_ne_one (congrFun (congrArg WithLp.ofLp h) i₀)⟩
  have hinner : ∀ x : EuclideanSpace ℝ m,
      ⟪x, Matrix.toLpCLM 2 B x⟫ = x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) := fun x ↦ by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toLpCLM_apply, mul_comm]
  have hnorm_sq : ∀ x : EuclideanSpace ℝ m, ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  constructor
  · intro hle v
    let x : EuclideanSpace ℝ m := WithLp.toLp 2 v
    have h1 := ContinuousLinearMap.inner_le_logNorm_mul_norm_sq (Matrix.toLpCLM 2 B) x
    rw [← Matrix.lpLogNorm_def, hinner x, hnorm_sq x] at h1
    have hnn : 0 ≤ v ⬝ᵥ v := by
      rw [← hnorm_sq x]; positivity
    exact h1.trans (mul_le_mul_of_nonneg_right hle hnn)
  · intro hquad
    rw [Matrix.lpLogNorm_def, ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
    obtain ⟨u, hu⟩ : (Metric.sphere (0 : EuclideanSpace ℝ m) 1).Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ m)
      refine ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr ?_⟩
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    refine csSup_le ⟨_, u, hu, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [hinner x]
    have hx1 : x.ofLp ⬝ᵥ x.ofLp = 1 := by
      rw [← hnorm_sq x, mem_sphere_zero_iff_norm.mp hx, one_pow]
    simpa [hx1] using hquad x.ofLp

/-- Linear matrix inequality characterization of the scaled Euclidean logarithmic norm:
for `P ≻ 0` with `P² = Q`, `μ_{2,P}(B) ≤ θ` if and only if `(2 θ) Q - (Bᵀ Q + Q B) ⪰ 0`. -/
theorem scaledLpLogNorm_two_le_iff_posSemidef [DecidableEq m] [Nonempty m] {P Q : Matrix m m ℝ}
    (hP : P.PosDef) (hPQ : P * P = Q) (B : Matrix m m ℝ) (θ : ℝ) :
    scaledLpLogNorm 2 P B ≤ θ ↔ ((2 * θ) • Q - (Bᵀ * Q + Q * B)).PosSemidef := by
  have hP_symm : Pᵀ = P := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian
  have hQ_symm : Qᵀ = Q := by
    rw [← hPQ, Matrix.transpose_mul, hP_symm]
  have hP_unit : IsUnit P.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact hP.isUnit
  have hM_herm : ((2 * θ) • Q - (Bᵀ * Q + Q * B)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQ_symm,
      add_comm (Q * B)]
  have hquad_id : ∀ u : m → ℝ,
      u ⬝ᵥ (((2 * θ) • Q - (Bᵀ * Q + Q * B)) *ᵥ u) =
        2 * (θ * ((P *ᵥ u) ⬝ᵥ (P *ᵥ u)) - (P *ᵥ u) ⬝ᵥ ((P * B * P⁻¹) *ᵥ (P *ᵥ u))) := fun u ↦ by
    have h1 : u ⬝ᵥ (Q *ᵥ u) = (P *ᵥ u) ⬝ᵥ (P *ᵥ u) := by
      rw [← hPQ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hP_symm]
    have h2 : u ⬝ᵥ ((Q * B) *ᵥ u) = (P *ᵥ u) ⬝ᵥ ((P * B * P⁻¹) *ᵥ (P *ᵥ u)) := by
      have hPB : (P * B * P⁻¹) *ᵥ (P *ᵥ u) = P *ᵥ (B *ᵥ u) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul P hP_unit, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      rw [hPB, ← hPQ, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hP_symm, Matrix.mulVec_mulVec]
    have h3 : u ⬝ᵥ ((Bᵀ * Q) *ᵥ u) = u ⬝ᵥ ((Q * B) *ᵥ u) := by
      calc u ⬝ᵥ ((Bᵀ * Q) *ᵥ u)
          = ((Bᵀ * Q) *ᵥ u) ⬝ᵥ u := dotProduct_comm _ _
        _ = (u ᵥ* (Bᵀ * Q)ᵀ) ⬝ᵥ u := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = u ⬝ᵥ ((Bᵀ * Q)ᵀ *ᵥ u) := by rw [← Matrix.dotProduct_mulVec]
        _ = u ⬝ᵥ ((Q * B) *ᵥ u) := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, hQ_symm]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h3, h2]
    ring
  rw [scaledLpLogNorm_def, lpLogNorm_two_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hle
    refine ⟨hM_herm, fun u ↦ ?_⟩
    simp only [star_trivial]
    rw [hquad_id u]
    linarith [hle (P *ᵥ u)]
  · intro hpsd v
    have hPu : P *ᵥ (P⁻¹ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mulVec]
    have h0 := hpsd.2 (P⁻¹ *ᵥ v)
    simp only [star_trivial] at h0
    rw [hquad_id (P⁻¹ *ᵥ v), hPu] at h0
    linarith

/-- Pointwise quadratic Lyapunov bound (Smith): if `P ≻ 0`, `P * P = Q`, and
`Aᵀ Q + Q A + 2 θ Q ⪰ 0`, then `μ_{2,P}(-A) ≤ θ`. -/
theorem scaledLpLogNorm_two_neg_le_of_posSemidef_lyapunov [DecidableEq m] [Nonempty m]
    {A Q P : Matrix m m ℝ} {θ : ℝ} (hP : P.PosDef) (hPQ : P * P = Q)
    (hLMI : (Aᵀ * Q + Q * A + (2 * θ) • Q).PosSemidef) :
    scaledLpLogNorm 2 P (-A) ≤ θ := by
  rw [scaledLpLogNorm_two_le_iff_posSemidef hP hPQ]
  have heq : (2 * θ) • Q - ((-A)ᵀ * Q + Q * (-A)) = Aᵀ * Q + Q * A + (2 * θ) • Q := by
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg]
    abel
  rwa [heq]

/-- Time-varying quadratic Lyapunov bound (Smith) for linear time-varying systems:
if `P ≻ 0`, `P * P = Q`, and `A(t)ᵀ Q + Q A(t) + 2 θ(t) Q ⪰ 0` for all `t ≥ 0`, then
`μ_{2,P}(-A(t)) ≤ θ(t)` for all `t ≥ 0`. -/
theorem lemma_smith_thetabo {n : ℕ} [NeZero n]
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (θ : ℝ → ℝ)
    (Q P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef) (hPQ : P * P = Q)
    (hLMI : ∀ t : ℝ, 0 ≤ t → ((A t)ᵀ * Q + Q * A t + (2 * θ t) • Q).PosSemidef) :
    ∀ t : ℝ, 0 ≤ t → scaledLpLogNorm 2 P (-A t) ≤ θ t :=
  fun t ht ↦ scaledLpLogNorm_two_neg_le_of_posSemidef_lyapunov hP hPQ (hLMI t ht)

end SmithLyapunovBound

end Papers.arxiv_2209_01046
