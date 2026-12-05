module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2204_04436.ConcentrationTools

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Weighted Least Squares Definitions, Spectral Identities, and Sampling Regimes

This module formalizes the foundational definitions and deterministic algebraic and analytic
identities for weighted least squares approximation from Section 1 (lines 85–208) and Section 3
(lines 364–404, 548–564) of Felix Bartel, *Error Guarantees for Least Squares Approximation with
Noisy Samples in Domain Adaptation* (`arXiv:2204.04436v1`), under standard Lean axioms:

- **Christoffel function and leverage ratios**: `christoffel`, `christoffelSup`, `invDensitySup`,
  `leverageRatioSup`, `integral_christoffel_eq_card`.
- **Approximation subspaces and projections**: `evalSpan`, `bestL2Coeffs`, `bestL2Approx`
  (Pythagorean identity, optimality, idempotence, Parseval norm identity), `bestL2Error`,
  `bestL2LInfError`, `IsBestLInfApprox`, `bestLInfError`, and `exists_isBestLInfApprox`.
- **Weighted least squares operator `S_m` (`\eqref{eq:lsqrmatrix}`)**: `sampleMatrix`,
  `sqrtWeightMatrix`, `weightMatrix`, `weightedDesignMatrix`, `gramSampleMatrix`,
  `weightedLSSolveMatrix`, `weightedLSHat`, `weightedLSApprox`, `weightedLSApproxLp`, normal
  equations, `V_m`-reproduction, SVD factorization (`\eqref{eq:svd}`), and spectral norm identity
  `‖(Lᴴ W L)⁻¹ Lᴴ W^{1/2}‖² = λ_min(Lᴴ W L)⁻¹`.
- **Remark 3.3 (`\eqref{eq:L2Linfty}`), error splitting, and extremal regimes (i)–(ii)**:
  Christoffel–`L_2` bounds, error splitting, `christoffelDensity`, and `uniformDensity`.

## Source correspondence

* `paper_expand.tex`: Section 1 (lines 85–208) and Section 3
  (`\eqref{eq:lsqrmatrix}`, `\eqref{eq:svd}`, Remark `\ref{r:L2wo}` / `\eqref{eq:L2Linfty}`).

## Formalization Notes

* Line 205: for a bounded orthonormal system (`‖η_k‖_∞ ≤ B`) under uniform sampling
  `ϱ = 1 / μ(D)`, `N(V_m) ≤ m B²` yields `10 μ(D) B² m (log(m) + t) ≤ n`; the source paper omits
  the exponent `2` on `B`.
* Line 400 (`\eqref{eq:svd}`): the displayed SVD formula prints `V (Σᴴ Σ)⁻¹ Σ Uᴴ`, which is
  dimensionally incompatible when `n ≠ m`; the right-hand factor must be `Σᴴ`, i.e.
  `V (Σᴴ Σ)⁻¹ Σᴴ Uᴴ` (`weightedLSSolve_svd_identity`).
-/

public section

namespace Papers.arxiv_2204_04436

open Filter MeasureTheory Real Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

/-! ### Christoffel Function, Suprema, and Leverage Ratio -/

section Christoffel

variable {m : ℕ} {D 𝕜 : Type*}

/-- The Christoffel function `N(V_m, x) = ∑ k, ‖η_k(x)‖²` for a system `η : Fin m → D → 𝕜`. -/
noncomputable def christoffel [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜) (x : D) : ℝ :=
  ∑ k : Fin m, ‖η k x‖ ^ 2

theorem christoffel_def [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜) (x : D) :
    christoffel η x = ∑ k : Fin m, ‖η k x‖ ^ 2 := by
  change (∑ k : Fin m, ‖η k x‖ ^ 2) = _; rfl

@[simp]
theorem christoffel_apply [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜) (x : D) :
    christoffel η x = ∑ k : Fin m, ‖η k x‖ ^ 2 := christoffel_def η x

theorem christoffel_nonneg [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜) (x : D) :
    0 ≤ christoffel η x :=
  (christoffel_apply η x).symm ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Uniform pointwise bound `N(V_m, x) ≤ m B²` for a system bounded by `B ≥ 0`. -/
theorem christoffel_le_mul_sq [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ k x, ‖η k x‖ ≤ B) (x : D) : christoffel η x ≤ (m : ℝ) * B ^ 2 := by
  rw [christoffel_apply]
  exact (Finset.sum_le_sum fun k _ ↦
    sq_le_sq' (by linarith [norm_nonneg (η k x)]) (hbdd k x)).trans_eq (by simp)

/-- For an `L₂(μ)`-orthonormal system `η`, `∫ x, N(V_m, x) ∂μ = m`. -/
theorem integral_christoffel_eq_card [MeasurableSpace D] {μ : Measure D} [RCLike 𝕜]
    (η : Fin m → D → 𝕜) (ηLp : Fin m → Lp 𝕜 2 μ) (hη : Orthonormal 𝕜 ηLp)
    (hae : ∀ k, (ηLp k : D → 𝕜) =ᵐ[μ] η k) : ∫ x, christoffel η x ∂μ = (m : ℝ) := by
  have hinner_sq : ∀ (k : Fin m) (x : D),
      RCLike.re (inner 𝕜 ((ηLp k : D → 𝕜) x) ((ηLp k : D → 𝕜) x)) = ‖(ηLp k : D → 𝕜) x‖ ^ 2 :=
    fun k x ↦ by rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hint : ∀ k : Fin m, Integrable (fun x ↦ ‖η k x‖ ^ 2) μ := fun k ↦
    ((RCLike.reCLM.integrable_comp (L2.integrable_inner (𝕜 := 𝕜) (ηLp k) (ηLp k))).congr
      (Filter.Eventually.of_forall (hinner_sq k))).congr
      (by filter_upwards [hae k] with x hx; simp [hx])
  have heq : ∀ k : Fin m, ∫ x, ‖η k x‖ ^ 2 ∂μ = 1 := fun k ↦ by
    have hae_sq : (fun x ↦ ‖η k x‖ ^ 2) =ᵐ[μ] fun x ↦ ‖(ηLp k : D → 𝕜) x‖ ^ 2 := by
      filter_upwards [hae k] with x hx; simp [hx]
    rw [integral_congr_ae hae_sq]
    have hi := L2.integrable_inner (𝕜 := 𝕜) (ηLp k) (ηLp k)
    have hre_int : RCLike.re (∫ x, inner 𝕜 ((ηLp k : D → 𝕜) x) ((ηLp k : D → 𝕜) x) ∂μ) =
        ∫ x, RCLike.re (inner 𝕜 ((ηLp k : D → 𝕜) x) ((ηLp k : D → 𝕜) x)) ∂μ :=
      (RCLike.reCLM.integral_comp_comm hi).symm
    have hre_fun : (fun x ↦ RCLike.re (inner 𝕜 ((ηLp k : D → 𝕜) x) ((ηLp k : D → 𝕜) x))) =
        fun x ↦ ‖(ηLp k : D → 𝕜) x‖ ^ 2 := funext (hinner_sq k)
    have hon : ⟪ηLp k, ηLp k⟫_𝕜 = 1 := by
      rw [orthonormal_iff_ite.mp hη k k, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    rw [← hre_fun, ← hre_int, ← L2.inner_def, hon, RCLike.one_re]
  simp_rw [christoffel_apply]
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hint k]
  simp [heq]

/-- `MemLp` convenience version of `integral_christoffel_eq_card`. -/
theorem integral_christoffel_eq_card_of_memLp [MeasurableSpace D] {μ : Measure D} [RCLike 𝕜]
    (η : Fin m → D → 𝕜) (hmem : ∀ k, MemLp (η k) 2 μ)
    (hη : Orthonormal 𝕜 (fun k ↦ (hmem k).toLp (η k))) :
    ∫ x, christoffel η x ∂μ = (m : ℝ) :=
  integral_christoffel_eq_card η (fun k ↦ (hmem k).toLp (η k)) hη fun k ↦ (hmem k).coeFn_toLp

/-- The supremum `N(V_m) = ⨆ x, N(V_m, x)` of the Christoffel function over `D`. -/
noncomputable def christoffelSup [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜) : ℝ :=
  ⨆ x : D, christoffel η x

theorem christoffelSup_def [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜) :
    christoffelSup η = ⨆ x : D, christoffel η x := by change (⨆ x : D, christoffel η x) = _; rfl

theorem christoffelSup_nonneg [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜) :
    0 ≤ christoffelSup η :=
  (christoffelSup_def η).symm ▸ Real.iSup_nonneg fun x ↦ christoffel_nonneg η x

theorem christoffel_le_christoffelSup [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜)
    (hbdd : BddAbove (Set.range (christoffel η))) (x : D) :
    christoffel η x ≤ christoffelSup η :=
  (christoffelSup_def η).symm ▸ le_ciSup hbdd x

theorem bddAbove_christoffel_of_bound [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜) {B : ℝ}
    (hB : 0 ≤ B) (hbdd : ∀ k x, ‖η k x‖ ≤ B) : BddAbove (Set.range (christoffel η)) :=
  ⟨(m : ℝ) * B ^ 2, by rintro _ ⟨x, rfl⟩; exact christoffel_le_mul_sq η hB hbdd x⟩

theorem christoffelSup_le_mul_sq [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜) {B : ℝ}
    (hB : 0 ≤ B) (hbdd : ∀ k x, ‖η k x‖ ≤ B) : christoffelSup η ≤ (m : ℝ) * B ^ 2 :=
  (christoffelSup_def η).symm ▸
    Real.iSup_le (fun x ↦ christoffel_le_mul_sq η hB hbdd x) (by positivity)

/-- The supremum `‖1 / ϱ‖_∞ = ⨆ x, 1 / ϱ x` of the reciprocal sampling density. -/
noncomputable def invDensitySup (ϱ : D → ℝ) : ℝ := ⨆ x : D, 1 / ϱ x

theorem invDensitySup_def (ϱ : D → ℝ) : invDensitySup ϱ = ⨆ x : D, 1 / ϱ x := by
  change (⨆ x : D, 1 / ϱ x) = _; rfl

theorem invDensitySup_nonneg (ϱ : D → ℝ) (hϱ : ∀ x, 0 ≤ ϱ x) : 0 ≤ invDensitySup ϱ :=
  (invDensitySup_def ϱ).symm ▸ Real.iSup_nonneg fun x ↦ one_div_nonneg.mpr (hϱ x)

theorem one_div_le_invDensitySup (ϱ : D → ℝ)
    (hbdd : BddAbove (Set.range fun x ↦ 1 / ϱ x)) (x : D) : 1 / ϱ x ≤ invDensitySup ϱ :=
  (invDensitySup_def ϱ).symm ▸ le_ciSup hbdd x

/-- The supremum leverage ratio `‖N(V_m, ⋅) / ϱ(⋅)‖_∞ = ⨆ x, N(V_m, x) / ϱ(x)`. -/
noncomputable def leverageRatioSup [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜)
    (ϱ : D → ℝ) : ℝ := ⨆ x : D, christoffel η x / ϱ x

theorem leverageRatioSup_def [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜) (ϱ : D → ℝ) :
    leverageRatioSup η ϱ = ⨆ x : D, christoffel η x / ϱ x := by
  change (⨆ x : D, christoffel η x / ϱ x) = _; rfl

theorem leverageRatioSup_nonneg [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜) (ϱ : D → ℝ)
    (hϱ : ∀ x, 0 ≤ ϱ x) : 0 ≤ leverageRatioSup η ϱ :=
  (leverageRatioSup_def η ϱ).symm ▸
    Real.iSup_nonneg fun x ↦ div_nonneg (christoffel_nonneg η x) (hϱ x)

theorem christoffel_div_le_leverageRatioSup [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜)
    (ϱ : D → ℝ) (hbdd : BddAbove (Set.range fun x ↦ christoffel η x / ϱ x)) (x : D) :
    christoffel η x / ϱ x ≤ leverageRatioSup η ϱ :=
  (leverageRatioSup_def η ϱ).symm ▸ le_ciSup hbdd x

end Christoffel

/-! ### Finite-Dimensional Span `V_m` and Best `L₂` / `L_∞` Approximations -/

section BestApproximation

variable {m : ℕ} {D 𝕜 : Type*}

/-- Pointwise evaluation `∑ k, c_k η_k(x)` of a linear combination in `V_m`. -/
def evalSpan [Semiring 𝕜] (η : Fin m → D → 𝕜) (c : Fin m → 𝕜) (x : D) : 𝕜 :=
  ∑ k : Fin m, c k * η k x

theorem evalSpan_def [Semiring 𝕜] (η : Fin m → D → 𝕜) (c : Fin m → 𝕜) (x : D) :
    evalSpan η c x = ∑ k : Fin m, c k * η k x := by
  change (∑ k : Fin m, c k * η k x) = _; rfl

@[simp]
theorem evalSpan_apply [Semiring 𝕜] (η : Fin m → D → 𝕜) (c : Fin m → 𝕜) (x : D) :
    evalSpan η c x = ∑ k : Fin m, c k * η k x := evalSpan_def η c x

theorem evalSpan_zero [Semiring 𝕜] (η : Fin m → D → 𝕜) (x : D) : evalSpan η 0 x = 0 := by simp

theorem evalSpan_add [Semiring 𝕜] (η : Fin m → D → 𝕜) (a b : Fin m → 𝕜) (x : D) :
    evalSpan η (a + b) x = evalSpan η a x + evalSpan η b x := by
  simp [add_mul, Finset.sum_add_distrib]

theorem evalSpan_sub [Ring 𝕜] (η : Fin m → D → 𝕜) (a b : Fin m → 𝕜) (x : D) :
    evalSpan η (a - b) x = evalSpan η a x - evalSpan η b x := by
  simp [sub_mul, Finset.sum_sub_distrib]

theorem evalSpan_smul [CommSemiring 𝕜] (η : Fin m → D → 𝕜) (r : 𝕜) (a : Fin m → 𝕜) (x : D) :
    evalSpan η (r • a) x = r * evalSpan η a x := by simp [mul_assoc, Finset.mul_sum]

section L2Approx

variable [MeasurableSpace D] {μ : Measure D} [RCLike 𝕜]

/-- The `L₂(μ)` inner-product expansion coefficients `k ↦ ⟪η_k, f⟫` of `f` along `ηLp`. -/
noncomputable def bestL2Coeffs (ηLp : Fin m → Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ) (k : Fin m) : 𝕜 :=
  ⟪ηLp k, f⟫_𝕜

theorem bestL2Coeffs_def (ηLp : Fin m → Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ) (k : Fin m) :
    bestL2Coeffs ηLp f k = ⟪ηLp k, f⟫_𝕜 := by change ⟪ηLp k, f⟫_𝕜 = _; rfl

@[simp]
theorem bestL2Coeffs_apply (ηLp : Fin m → Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ) (k : Fin m) :
    bestL2Coeffs ηLp f k = ⟪ηLp k, f⟫_𝕜 := bestL2Coeffs_def ηLp f k

theorem bestL2Coeffs_add (ηLp : Fin m → Lp 𝕜 2 μ) (f g : Lp 𝕜 2 μ) (k : Fin m) :
    bestL2Coeffs ηLp (f + g) k = bestL2Coeffs ηLp f k + bestL2Coeffs ηLp g k := by
  simp [inner_add_right]

theorem bestL2Coeffs_sub (ηLp : Fin m → Lp 𝕜 2 μ) (f g : Lp 𝕜 2 μ) (k : Fin m) :
    bestL2Coeffs ηLp (f - g) k = bestL2Coeffs ηLp f k - bestL2Coeffs ηLp g k := by
  simp [inner_sub_right]

theorem bestL2Coeffs_smul (ηLp : Fin m → Lp 𝕜 2 μ) (c : 𝕜) (f : Lp 𝕜 2 μ) (k : Fin m) :
    bestL2Coeffs ηLp (c • f) k = c * bestL2Coeffs ηLp f k := by simp [inner_smul_right]

/-- The `L₂(μ)` orthogonal projection `P(f, V_m, L₂) = ∑ k, ⟪η_k, f⟫ • η_k`. -/
noncomputable def bestL2Approx (ηLp : Fin m → Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ) : Lp 𝕜 2 μ :=
  ∑ k : Fin m, ⟪ηLp k, f⟫_𝕜 • ηLp k

theorem bestL2Approx_def (ηLp : Fin m → Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ) :
    bestL2Approx ηLp f = ∑ k : Fin m, ⟪ηLp k, f⟫_𝕜 • ηLp k := by
  change (∑ k : Fin m, ⟪ηLp k, f⟫_𝕜 • ηLp k) = _; rfl

theorem bestL2Approx_eq_sum_coeffs (ηLp : Fin m → Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ) :
    bestL2Approx ηLp f = ∑ k : Fin m, bestL2Coeffs ηLp f k • ηLp k := by
  rw [bestL2Approx_def]; simp only [bestL2Coeffs_apply]

theorem bestL2Approx_mem_span (ηLp : Fin m → Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ) :
    bestL2Approx ηLp f ∈ Submodule.span 𝕜 (Set.range ηLp) := by
  rw [bestL2Approx_def]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem inner_sub_bestL2Approx_eq_zero {ηLp : Fin m → Lp 𝕜 2 μ} (hη : Orthonormal 𝕜 ηLp)
    (f : Lp 𝕜 2 μ) {g : Lp 𝕜 2 μ} (hg : g ∈ Submodule.span 𝕜 (Set.range ηLp)) :
    ⟪g, f - bestL2Approx ηLp f⟫_𝕜 = 0 := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩
    rw [inner_sub_right, bestL2Approx_def, inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, orthonormal_iff_ite.mp hη j j,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one, sub_self]
    · intro k _ hkj
      rw [inner_smul_right, orthonormal_iff_ite.mp hη j k,
        ite_eq_right_iff.mpr fun h ↦ (hkj h.symm).elim, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, zero_add]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- Pythagorean identity: `‖f - g‖² = ‖f - P(f, V_m, L₂)‖² + ‖P(f, V_m, L₂) - g‖²`. -/
theorem bestL2Approx_pythagorean {ηLp : Fin m → Lp 𝕜 2 μ} (hη : Orthonormal 𝕜 ηLp)
    (f : Lp 𝕜 2 μ) {g : Lp 𝕜 2 μ} (hg : g ∈ Submodule.span 𝕜 (Set.range ηLp)) :
    ‖f - g‖ ^ 2 = ‖f - bestL2Approx ηLp f‖ ^ 2 + ‖bestL2Approx ηLp f - g‖ ^ 2 := by
  have horth : ⟪f - bestL2Approx ηLp f, bestL2Approx ηLp f - g⟫_𝕜 = 0 := by
    rw [← inner_conj_symm, inner_sub_bestL2Approx_eq_zero hη f
      (Submodule.sub_mem _ (bestL2Approx_mem_span ηLp f) hg), map_zero]
  rw [show f - g = (f - bestL2Approx ηLp f) + (bestL2Approx ηLp f - g) by abel, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]

/-- Optimality of `bestL2Approx`: `‖f - P(f, V_m, L₂)‖ ≤ ‖f - g‖` for every `g ∈ V_m`. -/
theorem bestL2Approx_norm_sub_le {ηLp : Fin m → Lp 𝕜 2 μ} (hη : Orthonormal 𝕜 ηLp)
    (f : Lp 𝕜 2 μ) {g : Lp 𝕜 2 μ} (hg : g ∈ Submodule.span 𝕜 (Set.range ηLp)) :
    ‖f - bestL2Approx ηLp f‖ ≤ ‖f - g‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((bestL2Approx_pythagorean hη f hg).symm ▸ le_add_of_nonneg_right (sq_nonneg _))

/-- `bestL2Approx` acts as the identity on `V_m`. -/
theorem bestL2Approx_eq_self_of_mem {ηLp : Fin m → Lp 𝕜 2 μ} (hη : Orthonormal 𝕜 ηLp)
    {g : Lp 𝕜 2 μ} (hg : g ∈ Submodule.span 𝕜 (Set.range ηLp)) : bestL2Approx ηLp g = g := by
  have hpyth := bestL2Approx_pythagorean hη g hg
  rw [sub_self, norm_zero, zero_pow two_ne_zero] at hpyth
  have hzero : ‖g - bestL2Approx ηLp g‖ = 0 := by
    nlinarith [sq_nonneg ‖g - bestL2Approx ηLp g‖, sq_nonneg ‖bestL2Approx ηLp g - g‖]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- Parseval identity on `V_m`: `‖∑ k, c_k • η_k‖² = ∑ k, ‖c_k‖²`. -/
theorem norm_sq_sum_smul_orthonormal {ηLp : Fin m → Lp 𝕜 2 μ} (hη : Orthonormal 𝕜 ηLp)
    (c : Fin m → 𝕜) : ‖∑ k : Fin m, c k • ηLp k‖ ^ 2 = ∑ k : Fin m, ‖c k‖ ^ 2 := by
  have him : RCLike.re (inner 𝕜 (∑ k : Fin m, c k • ηLp k) (∑ k : Fin m, c k • ηLp k)) =
      ‖∑ k : Fin m, c k • ηLp k‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hterm : ∀ k : Fin m,
      ⟪c k • ηLp k, ∑ l : Fin m, c l • ηLp l⟫_𝕜 = ((‖c k‖ ^ 2 : ℝ) : 𝕜) := fun k ↦ by
    rw [inner_smul_left, inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_right, orthonormal_iff_ite.mp hη k k,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one, mul_comm, RCLike.mul_conj,
        ← RCLike.ofReal_pow]
    · intro l _ hlk
      rw [inner_smul_right, orthonormal_iff_ite.mp hη k l,
        ite_eq_right_iff.mpr fun h ↦ (hlk h.symm).elim, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [← him, sum_inner]
  simp_rw [hterm, map_sum, RCLike.ofReal_re]

private lemma sum_smul_lp_coeFn_ae_gen {p : ℝ≥0∞} (η : Fin m → D → 𝕜) (ηLp : Fin m → Lp 𝕜 p μ)
    (hae : ∀ k, (ηLp k : D → 𝕜) =ᵐ[μ] η k) (c : Fin m → 𝕜) :
    (⇑(∑ k : Fin m, c k • ηLp k) : D → 𝕜) =ᵐ[μ] evalSpan η c := by
  have hsum : (⇑(∑ k : Fin m, c k • ηLp k) : D → 𝕜) =ᵐ[μ]
      fun x ↦ ∑ k : Fin m, c k * (ηLp k : D → 𝕜) x := by
    classical
    induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero 𝕜 p μ] with x hx; rw [hx, Pi.zero_apply]
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk]
      filter_upwards [Lp.coeFn_add (c k • ηLp k) (∑ l ∈ s, c l • ηLp l),
        Lp.coeFn_smul (c k) (ηLp k), ih] with x hadd hsmul hih
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih, Finset.sum_insert hk]
  filter_upwards [hsum, ae_all_iff.mpr hae] with x hx haex
  rw [hx, evalSpan_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [haex k]

theorem sum_smul_lp_coeFn_ae (η : Fin m → D → 𝕜) (ηLp : Fin m → Lp 𝕜 2 μ)
    (hae : ∀ k, (ηLp k : D → 𝕜) =ᵐ[μ] η k) (c : Fin m → 𝕜) :
    (⇑(∑ k : Fin m, c k • ηLp k) : D → 𝕜) =ᵐ[μ] evalSpan η c :=
  sum_smul_lp_coeFn_ae_gen η ηLp hae c

theorem bestL2Approx_coeFn_ae (η : Fin m → D → 𝕜) (ηLp : Fin m → Lp 𝕜 2 μ)
    (hae : ∀ k, (ηLp k : D → 𝕜) =ᵐ[μ] η k) (f : Lp 𝕜 2 μ) :
    (⇑(bestL2Approx ηLp f) : D → 𝕜) =ᵐ[μ] evalSpan η (bestL2Coeffs ηLp f) :=
  (bestL2Approx_eq_sum_coeffs ηLp f).symm ▸ sum_smul_lp_coeFn_ae η ηLp hae (bestL2Coeffs ηLp f)

/-- The best `L₂` approximation error `e(f, V_m, L₂)_{L₂} = ‖f - P(f, V_m, L₂)‖_{L₂}`. -/
noncomputable def bestL2Error (ηLp : Fin m → Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ) : ℝ :=
  ‖f - bestL2Approx ηLp f‖

theorem bestL2Error_def (ηLp : Fin m → Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ) :
    bestL2Error ηLp f = ‖f - bestL2Approx ηLp f‖ := by
  change ‖f - bestL2Approx ηLp f‖ = _; rfl

@[simp]
theorem bestL2Error_apply (ηLp : Fin m → Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ) :
    bestL2Error ηLp f = ‖f - bestL2Approx ηLp f‖ := bestL2Error_def ηLp f

theorem bestL2Error_nonneg (ηLp : Fin m → Lp 𝕜 2 μ) (f : Lp 𝕜 2 μ) :
    0 ≤ bestL2Error ηLp f := norm_nonneg _

theorem bestL2Error_le_norm_sub {ηLp : Fin m → Lp 𝕜 2 μ} (hη : Orthonormal 𝕜 ηLp)
    (f : Lp 𝕜 2 μ) {g : Lp 𝕜 2 μ} (hg : g ∈ Submodule.span 𝕜 (Set.range ηLp)) :
    bestL2Error ηLp f ≤ ‖f - g‖ := bestL2Approx_norm_sub_le hη f hg

/-- The `L_∞` error `e(f, V_m, L₂)_{L_∞} = ‖f - P(f, V_m, L₂)‖_{L_∞}` of the `L₂`-projection. -/
noncomputable def bestL2LInfError (η : Fin m → D → 𝕜) (ηLp : Fin m → Lp 𝕜 2 μ)
    (f : D → 𝕜) (fLp : Lp 𝕜 2 μ) : ℝ :=
  (eLpNorm (fun x ↦ f x - evalSpan η (bestL2Coeffs ηLp fLp) x) ∞ μ).toReal

theorem bestL2LInfError_def (η : Fin m → D → 𝕜) (ηLp : Fin m → Lp 𝕜 2 μ)
    (f : D → 𝕜) (fLp : Lp 𝕜 2 μ) :
    bestL2LInfError η ηLp f fLp =
      (eLpNorm (fun x ↦ f x - evalSpan η (bestL2Coeffs ηLp fLp) x) ∞ μ).toReal := by
  change (eLpNorm _ ∞ μ).toReal = _; rfl

theorem bestL2LInfError_nonneg (η : Fin m → D → 𝕜) (ηLp : Fin m → Lp 𝕜 2 μ)
    (f : D → 𝕜) (fLp : Lp 𝕜 2 μ) : 0 ≤ bestL2LInfError η ηLp f fLp := ENNReal.toReal_nonneg

theorem bestL2LInfError_eq_eLpNormEssSup (η : Fin m → D → 𝕜) (ηLp : Fin m → Lp 𝕜 2 μ)
    (f : D → 𝕜) (fLp : Lp 𝕜 2 μ)
    (hm : AEStronglyMeasurable (fun x ↦ f x - evalSpan η (bestL2Coeffs ηLp fLp) x) μ) :
    bestL2LInfError η ηLp f fLp =
      (eLpNormEssSup (fun x ↦ f x - evalSpan η (bestL2Coeffs ηLp fLp) x) μ).toReal :=
  (bestL2LInfError_def η ηLp f fLp).symm ▸ (eLpNorm_exponent_top hm) ▸ rfl

end L2Approx

section LInfApprox

variable [MeasurableSpace D] {μ : Measure D}

/-- Predicate stating that `c : Fin m → 𝕜` yields a best `L_∞(μ)` approximation to `f`
in the span of `η`. -/
def IsBestLInfApprox [SeminormedRing 𝕜] (η : Fin m → D → 𝕜) (μ : Measure D)
    (f : D → 𝕜) (c : Fin m → 𝕜) : Prop :=
  ∀ a : Fin m → 𝕜,
    eLpNorm (fun x ↦ f x - evalSpan η c x) ∞ μ ≤ eLpNorm (fun x ↦ f x - evalSpan η a x) ∞ μ

theorem isBestLInfApprox_def [SeminormedRing 𝕜] (η : Fin m → D → 𝕜)
    (μ : Measure D) (f : D → 𝕜) (c : Fin m → 𝕜) :
    IsBestLInfApprox η μ f c ↔
      ∀ a : Fin m → 𝕜,
        eLpNorm (fun x ↦ f x - evalSpan η c x) ∞ μ ≤
          eLpNorm (fun x ↦ f x - evalSpan η a x) ∞ μ := Iff.rfl

@[simp]
theorem isBestLInfApprox_iff [SeminormedRing 𝕜] (η : Fin m → D → 𝕜)
    (μ : Measure D) (f : D → 𝕜) (c : Fin m → 𝕜) :
    IsBestLInfApprox η μ f c ↔
      ∀ a : Fin m → 𝕜,
        eLpNorm (fun x ↦ f x - evalSpan η c x) ∞ μ ≤
          eLpNorm (fun x ↦ f x - evalSpan η a x) ∞ μ := Iff.rfl

private lemma memLp_evalSpan [RCLike 𝕜] {η : Fin m → D → 𝕜} (hη : ∀ k, MemLp (η k) ∞ μ)
    (a : Fin m → 𝕜) : MemLp (evalSpan η a) ∞ μ := by
  have heq : evalSpan η a = fun x ↦ ∑ k : Fin m, (a k • η k) x := by
    ext x; simp [evalSpan_apply, smul_eq_mul]
  exact heq ▸ MeasureTheory.memLp_finsetSum Finset.univ fun k _ ↦ (hη k).const_smul (a k)

theorem isBestLInfApprox_iff_toReal [RCLike 𝕜] {η : Fin m → D → 𝕜} {f : D → 𝕜}
    (hf : MemLp f ∞ μ) (hη : ∀ k, MemLp (η k) ∞ μ) (c : Fin m → 𝕜) :
    IsBestLInfApprox η μ f c ↔
      ∀ a : Fin m → 𝕜,
        (eLpNorm (fun x ↦ f x - evalSpan η c x) ∞ μ).toReal ≤
          (eLpNorm (fun x ↦ f x - evalSpan η a x) ∞ μ).toReal := by
  rw [isBestLInfApprox_iff]
  exact ⟨fun hc a ↦ ENNReal.toReal_mono (hf.sub (memLp_evalSpan hη a)).eLpNorm_lt_top.ne (hc a),
    fun hc a ↦ (ENNReal.toReal_le_toReal (hf.sub (memLp_evalSpan hη c)).eLpNorm_lt_top.ne
      (hf.sub (memLp_evalSpan hη a)).eLpNorm_lt_top.ne).mp (hc a)⟩

/-- The best `L_∞` approximation error `e(f, V_m, L_∞)_{L_∞}`. -/
noncomputable def bestLInfError [SeminormedRing 𝕜] (η : Fin m → D → 𝕜)
    (μ : Measure D) (f : D → 𝕜) : ℝ :=
  ⨅ a : Fin m → 𝕜, (eLpNorm (fun x ↦ f x - evalSpan η a x) ∞ μ).toReal

theorem bestLInfError_def [SeminormedRing 𝕜] (η : Fin m → D → 𝕜)
    (μ : Measure D) (f : D → 𝕜) :
    bestLInfError η μ f =
      ⨅ a : Fin m → 𝕜, (eLpNorm (fun x ↦ f x - evalSpan η a x) ∞ μ).toReal := by
  change (⨅ a : Fin m → 𝕜, (eLpNorm (fun x ↦ f x - evalSpan η a x) ∞ μ).toReal) = _; rfl

theorem bestLInfError_nonneg [SeminormedRing 𝕜] (η : Fin m → D → 𝕜)
    (μ : Measure D) (f : D → 𝕜) : 0 ≤ bestLInfError η μ f :=
  (bestLInfError_def η μ f).symm ▸ Real.iInf_nonneg fun _ ↦ ENNReal.toReal_nonneg

theorem IsBestLInfApprox.bestLInfError_eq [RCLike 𝕜] {η : Fin m → D → 𝕜} {f : D → 𝕜}
    (hf : MemLp f ∞ μ) (hη : ∀ k, MemLp (η k) ∞ μ) {c : Fin m → 𝕜}
    (hc : IsBestLInfApprox η μ f c) :
    bestLInfError η μ f = (eLpNorm (fun x ↦ f x - evalSpan η c x) ∞ μ).toReal := by
  rw [bestLInfError_def]
  exact ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    (fun a ↦ (isBestLInfApprox_iff_toReal hf hη c).mp hc a) fun w hw ↦ ⟨c, hw⟩

/-- Attainment of best `L_∞` approximation in the finite-dimensional span `V_m`. -/
theorem exists_isBestLInfApprox [RCLike 𝕜] {η : Fin m → D → 𝕜} {f : D → 𝕜}
    (hη : ∀ k, MemLp (η k) ∞ μ) : ∃ c : Fin m → 𝕜, IsBestLInfApprox η μ f c := by
  by_cases hmem : MemLp f ∞ μ
  · let ηInf : Fin m → Lp 𝕜 ∞ μ := fun k ↦ (hη k).toLp (η k)
    let W : Submodule 𝕜 (Lp 𝕜 ∞ μ) := Submodule.span 𝕜 (Set.range ηInf)
    have _ : ProperSpace W := @FiniteDimensional.proper 𝕜 _ W _ _ _
      (FiniteDimensional.span_of_finite 𝕜 (Set.finite_range ηInf))
    let fInf : Lp 𝕜 ∞ μ := hmem.toLp f
    let S : Set W := {w : W | ‖fInf - (w : Lp 𝕜 ∞ μ)‖ ≤ ‖fInf‖}
    have hS_sub : S ⊆ Metric.closedBall (0 : W) (2 * ‖fInf‖) := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖(w : Lp 𝕜 ∞ μ)‖ ≤ ‖fInf‖ + ‖fInf - (w : Lp 𝕜 ∞ μ)‖ := by
        simpa [sub_sub_cancel] using norm_sub_le fInf (fInf - (w : Lp 𝕜 ∞ μ))
      change ‖(w : Lp 𝕜 ∞ μ)‖ ≤ 2 * ‖fInf‖
      linarith [show ‖fInf - (w : Lp 𝕜 ∞ μ)‖ ≤ ‖fInf‖ from hw]
    have hS_cpt : IsCompact S := (isCompact_closedBall (0 : W) (2 * ‖fInf‖)).of_isClosed_subset
      (isClosed_le (continuous_const.sub continuous_subtype_val).norm continuous_const) hS_sub
    obtain ⟨w₀, hw₀_S, hw₀_min⟩ := hS_cpt.exists_isMinOn ⟨0, by simp [S]⟩
      (continuous_const.sub continuous_subtype_val).norm.continuousOn
    have hw₀_all : ∀ w : W, ‖fInf - (w₀ : Lp 𝕜 ∞ μ)‖ ≤ ‖fInf - (w : Lp 𝕜 ∞ μ)‖ := fun w ↦ by
      by_cases hw : w ∈ S
      · exact hw₀_min hw
      · have hgt : ‖fInf‖ < ‖fInf - (w : Lp 𝕜 ∞ μ)‖ := not_le.mp hw
        have hw₀_le : ‖fInf - (w₀ : Lp 𝕜 ∞ μ)‖ ≤ ‖fInf‖ := hw₀_S
        linarith
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp w₀.2
    have hnorm_eq : ∀ b : Fin m → 𝕜,
        (eLpNorm (fun x ↦ f x - evalSpan η b x) ∞ μ).toReal =
          ‖fInf - ∑ k : Fin m, b k • ηInf k‖ := fun b ↦ by
      have hae_b : (fun x ↦ f x - evalSpan η b x) =ᵐ[μ] ⇑(fInf - ∑ k : Fin m, b k • ηInf k) := by
        have hsum_ae := sum_smul_lp_coeFn_ae_gen η ηInf (fun k ↦ (hη k).coeFn_toLp) b
        filter_upwards [hmem.coeFn_toLp, Lp.coeFn_sub fInf (∑ k : Fin m, b k • ηInf k),
          hsum_ae] with x hfx hsub hxsum
        rw [hsub, Pi.sub_apply, hfx, hxsum]
      rw [Lp.norm_def, eLpNorm_congr_ae hae_b]
    refine ⟨c, (isBestLInfApprox_iff_toReal hmem hη c).mpr fun a ↦ ?_⟩
    rw [hnorm_eq c, hnorm_eq a, hc]
    exact hw₀_all ⟨∑ k : Fin m, a k • ηInf k,
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)⟩
  · refine ⟨0, fun a ↦ ?_⟩
    have htop : eLpNorm (fun x ↦ f x - evalSpan η a x) ∞ μ = ∞ := by
      by_contra hne
      have hsub_mem : MemLp (fun x ↦ f x - evalSpan η a x) ∞ μ := lt_top_iff_ne_top.mpr hne
      have heq : f = (fun x ↦ f x - evalSpan η a x) + evalSpan η a := by ext x; simp
      exact hmem (heq ▸ hsub_mem.add (memLp_evalSpan hη a))
    rw [htop]
    exact le_top

end LInfApprox

end BestApproximation

/-! ### Weighted Least Squares Operator `S_m` (`\eqref{eq:lsqrmatrix}`) and Spectral Identities -/

section WeightedLeastSquares

variable {m n : ℕ} {D 𝕜 : Type*}

/-- The sample matrix `L ∈ 𝕜^{n × m}` with entries `L_{i,k} = η_k(x^i)`. -/
def sampleMatrix (η : Fin m → D → 𝕜) (xs : Fin n → D) : Matrix (Fin n) (Fin m) 𝕜 :=
  Matrix.of fun i k ↦ η k (xs i)

theorem sampleMatrix_def (η : Fin m → D → 𝕜) (xs : Fin n → D) :
    sampleMatrix η xs = Matrix.of fun i k ↦ η k (xs i) := by
  change (Matrix.of fun i k ↦ η k (xs i)) = _; rfl

@[simp]
theorem sampleMatrix_apply (η : Fin m → D → 𝕜) (xs : Fin n → D) (i : Fin n) (k : Fin m) :
    sampleMatrix η xs i k = η k (xs i) := by rw [sampleMatrix_def]; rfl

/-- Diagonal matrix `W = diag(ω_1, ..., ω_n)` over `𝕜` for real weights `w : Fin n → ℝ`. -/
def weightMatrix [Semiring 𝕜] [Algebra ℝ 𝕜] (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.diagonal fun i ↦ algebraMap ℝ 𝕜 (w i)

theorem weightMatrix_def [Semiring 𝕜] [Algebra ℝ 𝕜] (w : Fin n → ℝ) :
    (weightMatrix w : Matrix (Fin n) (Fin n) 𝕜) =
      Matrix.diagonal fun i ↦ algebraMap ℝ 𝕜 (w i) := by change Matrix.diagonal _ = _; rfl

@[simp]
theorem weightMatrix_apply_eq [Semiring 𝕜] [Algebra ℝ 𝕜] (w : Fin n → ℝ) (i : Fin n) :
    (weightMatrix w : Matrix (Fin n) (Fin n) 𝕜) i i = algebraMap ℝ 𝕜 (w i) := by
  rw [weightMatrix_def, Matrix.diagonal_apply_eq]

@[simp]
theorem weightMatrix_apply_ne [Semiring 𝕜] [Algebra ℝ 𝕜] (w : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) : (weightMatrix w : Matrix (Fin n) (Fin n) 𝕜) i j = 0 := by
  rw [weightMatrix_def, Matrix.diagonal_apply_ne _ hij]

/-- Diagonal square-root weight matrix `W^{1/2} = diag(√(ω_1), ..., √(ω_n))` over `𝕜`. -/
noncomputable def sqrtWeightMatrix [Semiring 𝕜] [Algebra ℝ 𝕜] (w : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.diagonal fun i ↦ algebraMap ℝ 𝕜 (Real.sqrt (w i))

theorem sqrtWeightMatrix_def [Semiring 𝕜] [Algebra ℝ 𝕜] (w : Fin n → ℝ) :
    (sqrtWeightMatrix w : Matrix (Fin n) (Fin n) 𝕜) =
      Matrix.diagonal fun i ↦ algebraMap ℝ 𝕜 (Real.sqrt (w i)) := by
  change Matrix.diagonal _ = _; rfl

@[simp]
theorem sqrtWeightMatrix_apply_eq [Semiring 𝕜] [Algebra ℝ 𝕜] (w : Fin n → ℝ) (i : Fin n) :
    (sqrtWeightMatrix w : Matrix (Fin n) (Fin n) 𝕜) i i = algebraMap ℝ 𝕜 (Real.sqrt (w i)) := by
  rw [sqrtWeightMatrix_def, Matrix.diagonal_apply_eq]

@[simp]
theorem sqrtWeightMatrix_apply_ne [Semiring 𝕜] [Algebra ℝ 𝕜] (w : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) : (sqrtWeightMatrix w : Matrix (Fin n) (Fin n) 𝕜) i j = 0 := by
  rw [sqrtWeightMatrix_def, Matrix.diagonal_apply_ne _ hij]

theorem sqrtWeightMatrix_conjTranspose [RCLike 𝕜] (w : Fin n → ℝ) :
    (sqrtWeightMatrix w : Matrix (Fin n) (Fin n) 𝕜)ᴴ = sqrtWeightMatrix w := by
  rw [sqrtWeightMatrix_def, Matrix.diagonal_conjTranspose]
  congr 1; ext i; simp [RCLike.star_def]

theorem sqrtWeightMatrix_mul_self [RCLike 𝕜] {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (sqrtWeightMatrix w : Matrix (Fin n) (Fin n) 𝕜) * sqrtWeightMatrix w = weightMatrix w := by
  rw [sqrtWeightMatrix_def, weightMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; rw [← map_mul, Real.mul_self_sqrt (hw i)]

theorem sqrtWeightMatrix_conjTranspose_mul_self [RCLike 𝕜] {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (sqrtWeightMatrix w : Matrix (Fin n) (Fin n) 𝕜)ᴴ * sqrtWeightMatrix w = weightMatrix w := by
  rw [sqrtWeightMatrix_conjTranspose, sqrtWeightMatrix_mul_self hw]

/-- The weighted design matrix `W^{1/2} L ∈ 𝕜^{n × m}`. -/
noncomputable def weightedDesignMatrix [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) : Matrix (Fin n) (Fin m) 𝕜 :=
  sqrtWeightMatrix w * sampleMatrix η xs

theorem weightedDesignMatrix_def [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) : weightedDesignMatrix η xs w = sqrtWeightMatrix w * sampleMatrix η xs := by
  change sqrtWeightMatrix w * sampleMatrix η xs = _; rfl

@[simp]
theorem weightedDesignMatrix_apply [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) (i : Fin n) (k : Fin m) :
    weightedDesignMatrix η xs w i k = (Real.sqrt (w i) : 𝕜) * η k (xs i) := by
  rw [weightedDesignMatrix_def, sqrtWeightMatrix_def, Matrix.diagonal_mul, sampleMatrix_apply]

/-- The weighted Gram matrix `Lᴴ W L ∈ 𝕜^{m × m}`. -/
def gramSampleMatrix [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D) (w : Fin n → ℝ) :
    Matrix (Fin m) (Fin m) 𝕜 :=
  (sampleMatrix η xs)ᴴ * weightMatrix w * sampleMatrix η xs

theorem gramSampleMatrix_def [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D) (w : Fin n → ℝ) :
    gramSampleMatrix η xs w = (sampleMatrix η xs)ᴴ * weightMatrix w * sampleMatrix η xs := by
  change (sampleMatrix η xs)ᴴ * weightMatrix w * sampleMatrix η xs = _; rfl

theorem gramSampleMatrix_eq_conjTranspose_mul_weightedDesign [RCLike 𝕜] (η : Fin m → D → 𝕜)
    (xs : Fin n → D) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    gramSampleMatrix η xs w = (weightedDesignMatrix η xs w)ᴴ * weightedDesignMatrix η xs w := by
  rw [gramSampleMatrix_def, weightedDesignMatrix_def, Matrix.conjTranspose_mul,
    ← sqrtWeightMatrix_conjTranspose_mul_self (𝕜 := 𝕜) hw]
  simp only [Matrix.mul_assoc]

theorem gramSampleMatrix_isHermitian [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) : (gramSampleMatrix η xs w).IsHermitian :=
  (gramSampleMatrix_eq_conjTranspose_mul_weightedDesign η xs hw).symm ▸
    Matrix.isHermitian_conjTranspose_mul_self _

theorem gramSampleMatrix_posSemidef [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) : (gramSampleMatrix η xs w).PosSemidef :=
  (gramSampleMatrix_eq_conjTranspose_mul_weightedDesign η xs hw).symm ▸
    Matrix.posSemidef_conjTranspose_mul_self _

theorem gramSampleMatrix_apply [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) (k l : Fin m) :
    gramSampleMatrix η xs w k l = ∑ i : Fin n, (w i : 𝕜) * star (η k (xs i)) * η l (xs i) := by
  rw [gramSampleMatrix_def, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sampleMatrix_apply]
  have hrow : ∀ j : Fin n,
      (∑ x : Fin n, star (η k (xs x)) * (weightMatrix w : Matrix (Fin n) (Fin n) 𝕜) x j) =
        star (η k (xs j)) * (w j : 𝕜) := fun j ↦ by
    rw [Finset.sum_eq_single j]
    · rw [weightMatrix_apply_eq]
    · intro x _ hxj; rw [weightMatrix_apply_ne _ hxj, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hrow]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The weighted least squares solver matrix `(Lᴴ W L)⁻¹ Lᴴ W ∈ 𝕜^{m × n}`. -/
noncomputable def weightedLSSolveMatrix [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) : Matrix (Fin m) (Fin n) 𝕜 :=
  (gramSampleMatrix η xs w)⁻¹ * (sampleMatrix η xs)ᴴ * weightMatrix w

theorem weightedLSSolveMatrix_def [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) :
    weightedLSSolveMatrix η xs w =
      (gramSampleMatrix η xs w)⁻¹ * (sampleMatrix η xs)ᴴ * weightMatrix w := by
  change (gramSampleMatrix η xs w)⁻¹ * (sampleMatrix η xs)ᴴ * weightMatrix w = _; rfl

/-- The weighted least squares coefficient vector `ĝ = (Lᴴ W L)⁻¹ Lᴴ W y ∈ 𝕜^m`. -/
noncomputable def weightedLSHat [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) (y : Fin n → 𝕜) : Fin m → 𝕜 :=
  weightedLSSolveMatrix η xs w *ᵥ y

theorem weightedLSHat_def [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) (y : Fin n → 𝕜) :
    weightedLSHat η xs w y = weightedLSSolveMatrix η xs w *ᵥ y := by
  change weightedLSSolveMatrix η xs w *ᵥ y = _; rfl

@[simp]
theorem weightedLSHat_zero [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D) (w : Fin n → ℝ) :
    weightedLSHat η xs w 0 = 0 := by rw [weightedLSHat_def, Matrix.mulVec_zero]

@[simp]
theorem weightedLSHat_add [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D) (w : Fin n → ℝ)
    (y₁ y₂ : Fin n → 𝕜) :
    weightedLSHat η xs w (y₁ + y₂) = weightedLSHat η xs w y₁ + weightedLSHat η xs w y₂ := by
  simp only [weightedLSHat_def, Matrix.mulVec_add]

@[simp]
theorem weightedLSHat_sub [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D) (w : Fin n → ℝ)
    (y₁ y₂ : Fin n → 𝕜) :
    weightedLSHat η xs w (y₁ - y₂) = weightedLSHat η xs w y₁ - weightedLSHat η xs w y₂ := by
  simp only [weightedLSHat_def, Matrix.mulVec_sub]

@[simp]
theorem weightedLSHat_smul [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D) (w : Fin n → ℝ)
    (c : 𝕜) (y : Fin n → 𝕜) :
    weightedLSHat η xs w (c • y) = c • weightedLSHat η xs w y := by
  simp only [weightedLSHat_def, Matrix.mulVec_smul]

/-- The weighted least squares approximation `(S_m y)(x) = ∑ k, ĝ_k η_k(x)`. -/
noncomputable def weightedLSApprox [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) (y : Fin n → 𝕜) (x : D) : 𝕜 :=
  evalSpan η (weightedLSHat η xs w y) x

theorem weightedLSApprox_def [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) (y : Fin n → 𝕜) (x : D) :
    weightedLSApprox η xs w y x = evalSpan η (weightedLSHat η xs w y) x := by
  change evalSpan η (weightedLSHat η xs w y) x = _; rfl

@[simp]
theorem weightedLSApprox_apply [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) (y : Fin n → 𝕜) (x : D) :
    weightedLSApprox η xs w y x = ∑ k : Fin m, weightedLSHat η xs w y k * η k x := by
  rw [weightedLSApprox_def, evalSpan_apply]

theorem weightedLSApprox_zero [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) (x : D) : weightedLSApprox η xs w 0 x = 0 := by simp

theorem weightedLSApprox_add [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) (y₁ y₂ : Fin n → 𝕜) (x : D) :
    weightedLSApprox η xs w (y₁ + y₂) x =
      weightedLSApprox η xs w y₁ x + weightedLSApprox η xs w y₂ x := by
  rw [weightedLSApprox_def, weightedLSHat_add, evalSpan_add, ← weightedLSApprox_def,
    ← weightedLSApprox_def]

theorem weightedLSApprox_sub [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) (y₁ y₂ : Fin n → 𝕜) (x : D) :
    weightedLSApprox η xs w (y₁ - y₂) x =
      weightedLSApprox η xs w y₁ x - weightedLSApprox η xs w y₂ x := by
  rw [weightedLSApprox_def, weightedLSHat_sub, evalSpan_sub, ← weightedLSApprox_def,
    ← weightedLSApprox_def]

theorem weightedLSApprox_smul [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) (c : 𝕜) (y : Fin n → 𝕜) (x : D) :
    weightedLSApprox η xs w (c • y) x = c * weightedLSApprox η xs w y x := by
  rw [weightedLSApprox_def, weightedLSHat_smul, evalSpan_smul, ← weightedLSApprox_def]

/-- `L₂(μ)` element representing the weighted least squares approximation `S_m y`. -/
noncomputable def weightedLSApproxLp [MeasurableSpace D] {μ : Measure D} [RCLike 𝕜]
    (η : Fin m → D → 𝕜) (ηLp : Fin m → Lp 𝕜 2 μ) (xs : Fin n → D) (w : Fin n → ℝ)
    (y : Fin n → 𝕜) : Lp 𝕜 2 μ :=
  ∑ k : Fin m, weightedLSHat η xs w y k • ηLp k

theorem weightedLSApproxLp_def [MeasurableSpace D] {μ : Measure D} [RCLike 𝕜]
    (η : Fin m → D → 𝕜) (ηLp : Fin m → Lp 𝕜 2 μ) (xs : Fin n → D) (w : Fin n → ℝ)
    (y : Fin n → 𝕜) :
    weightedLSApproxLp η ηLp xs w y = ∑ k : Fin m, weightedLSHat η xs w y k • ηLp k := by
  change (∑ k : Fin m, weightedLSHat η xs w y k • ηLp k) = _; rfl

theorem weightedLSApproxLp_mem_span [MeasurableSpace D] {μ : Measure D} [RCLike 𝕜]
    (η : Fin m → D → 𝕜) (ηLp : Fin m → Lp 𝕜 2 μ) (xs : Fin n → D) (w : Fin n → ℝ)
    (y : Fin n → 𝕜) : weightedLSApproxLp η ηLp xs w y ∈ Submodule.span 𝕜 (Set.range ηLp) := by
  rw [weightedLSApproxLp_def]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem weightedLSApproxLp_coeFn_ae [MeasurableSpace D] {μ : Measure D} [RCLike 𝕜]
    (η : Fin m → D → 𝕜) (ηLp : Fin m → Lp 𝕜 2 μ) (hae : ∀ k, (ηLp k : D → 𝕜) =ᵐ[μ] η k)
    (xs : Fin n → D) (w : Fin n → ℝ) (y : Fin n → 𝕜) :
    (⇑(weightedLSApproxLp η ηLp xs w y) : D → 𝕜) =ᵐ[μ] weightedLSApprox η xs w y := by
  rw [weightedLSApproxLp_def]
  filter_upwards [sum_smul_lp_coeFn_ae η ηLp hae (weightedLSHat η xs w y)] with x hx
  rw [hx, weightedLSApprox_def]

theorem norm_sq_weightedLSApproxLp [MeasurableSpace D] {μ : Measure D} [RCLike 𝕜]
    {ηLp : Fin m → Lp 𝕜 2 μ} (hη : Orthonormal 𝕜 ηLp) (η : Fin m → D → 𝕜)
    (xs : Fin n → D) (w : Fin n → ℝ) (y : Fin n → 𝕜) :
    ‖weightedLSApproxLp η ηLp xs w y‖ ^ 2 = ∑ k : Fin m, ‖weightedLSHat η xs w y k‖ ^ 2 :=
  (weightedLSApproxLp_def η ηLp xs w y).symm ▸ norm_sq_sum_smul_orthonormal hη _

/-- Normal equations: `(Lᴴ W L) ĝ = Lᴴ W y` when `Lᴴ W L` is positive definite. -/
theorem weightedLSHat_normal_eq [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) (hpd : (gramSampleMatrix η xs w).PosDef)
    (y : Fin n → 𝕜) :
    gramSampleMatrix η xs w *ᵥ weightedLSHat η xs w y =
      (sampleMatrix η xs)ᴴ *ᵥ (weightMatrix w *ᵥ y) := by
  rw [weightedLSHat_def, weightedLSSolveMatrix_def, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc (gramSampleMatrix η xs w), ← Matrix.mul_assoc (gramSampleMatrix η xs w),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit),
    Matrix.one_mul, Matrix.mulVec_mulVec]

theorem weightedLSHat_isLeastSquaresSol [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hpd : (gramSampleMatrix η xs w).PosDef)
    (y : Fin n → 𝕜) :
    (weightedDesignMatrix η xs w).IsLeastSquaresSol
      (WithLp.toLp 2 (sqrtWeightMatrix w *ᵥ y))
      (WithLp.toLp 2 (weightedLSHat η xs w y)) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
  change ((weightedDesignMatrix η xs w)ᴴ * weightedDesignMatrix η xs w) *ᵥ
      weightedLSHat η xs w y = (weightedDesignMatrix η xs w)ᴴ *ᵥ (sqrtWeightMatrix w *ᵥ y)
  rw [← gramSampleMatrix_eq_conjTranspose_mul_weightedDesign η xs hw,
    weightedLSHat_normal_eq η xs w hpd y, weightedDesignMatrix_def, Matrix.conjTranspose_mul,
    Matrix.mulVec_mulVec, ← sqrtWeightMatrix_conjTranspose_mul_self (𝕜 := 𝕜) hw,
    ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]

theorem weightedLSHat_eq_pinv_mulVec [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hpd : (gramSampleMatrix η xs w).PosDef)
    (y : Fin n → 𝕜) :
    weightedLSHat η xs w y = ((weightedDesignMatrix η xs w).pinv *ᵥ (sqrtWeightMatrix w *ᵥ y)) := by
  have hB : Function.Injective (weightedDesignMatrix η xs w).mulVec := fun u v huv ↦ by
    rw [← sub_eq_zero]
    have hgram_uv : (gramSampleMatrix η xs w) *ᵥ (u - v) = 0 := by
      rw [gramSampleMatrix_eq_conjTranspose_mul_weightedDesign η xs hw, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_sub, huv, sub_self, Matrix.mulVec_zero]
    calc
      u - v = ((gramSampleMatrix η xs w)⁻¹ * gramSampleMatrix η xs w) *ᵥ (u - v) := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit),
          Matrix.one_mulVec]
      _ = (gramSampleMatrix η xs w)⁻¹ *ᵥ ((gramSampleMatrix η xs w) *ᵥ (u - v)) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hgram_uv, Matrix.mulVec_zero]
  have h1 := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
    (weightedLSHat_isLeastSquaresSol η xs hw hpd y)
  have h2 := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
    (Matrix.isLeastSquaresSol_pinv (weightedDesignMatrix η xs w)
      (WithLp.toLp 2 (sqrtWeightMatrix w *ᵥ y)))
  exact hB (congrArg WithLp.ofLp (h1.trans h2.symm))

/-- Exact reproduction on `V_m`: if `Lᴴ W L` is invertible and `g x = ∑ k, a_k η_k(x)`, then
`weightedLSHat` recovers `a` and `weightedLSApprox` reproduces `g` everywhere on `D`. -/
theorem weightedLSHat_reproduces [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) (hunit : IsUnit (gramSampleMatrix η xs w)) (a : Fin m → 𝕜) :
    weightedLSHat η xs w (fun i ↦ evalSpan η a (xs i)) = a := by
  have hL : (fun i ↦ evalSpan η a (xs i)) = sampleMatrix η xs *ᵥ a := by
    ext i; simp [evalSpan_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [weightedLSHat_def, weightedLSSolveMatrix_def, hL, Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (sampleMatrix η xs)ᴴ, ← gramSampleMatrix_def,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

theorem weightedLSApprox_reproduces [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    (w : Fin n → ℝ) (hunit : IsUnit (gramSampleMatrix η xs w)) (a : Fin m → 𝕜) (x : D) :
    weightedLSApprox η xs w (fun i ↦ evalSpan η a (xs i)) x = evalSpan η a x := by
  rw [weightedLSApprox_def, weightedLSHat_reproduces η xs w hunit a]

/-- Exact SVD formula (`\eqref{eq:svd}`, corrected with `Σᴴ`): if `W^{1/2} L = U * Σ * Vᴴ` with
`U` and `V` unitary and `Σᴴ * Σ` invertible, then
`(Lᴴ W L)⁻¹ Lᴴ W^{1/2} = V * (Σᴴ * Σ)⁻¹ * Σᴴ * Uᴴ`. -/
theorem weightedLSSolve_svd_identity [RCLike 𝕜] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (U : Matrix.unitaryGroup (Fin n) 𝕜) (V : Matrix.unitaryGroup (Fin m) 𝕜)
    (Sigma : Matrix (Fin n) (Fin m) 𝕜)
    (hsvd : weightedDesignMatrix η xs w = (U : Matrix (Fin n) (Fin n) 𝕜) * Sigma *
      (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ) (hSig : IsUnit (Sigmaᴴ * Sigma)) :
    (gramSampleMatrix η xs w)⁻¹ * (sampleMatrix η xs)ᴴ * sqrtWeightMatrix w =
      (V : Matrix (Fin m) (Fin m) 𝕜) * (Sigmaᴴ * Sigma)⁻¹ * Sigmaᴴ *
        (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  have hU : (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (U : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
    Unitary.coe_star_mul_self U
  have hV : (V : Matrix (Fin m) (Fin m) 𝕜) * (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ = 1 :=
    Unitary.coe_mul_star_self V
  have hVh : (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (V : Matrix (Fin m) (Fin m) 𝕜) = 1 :=
    Unitary.coe_star_mul_self V
  have hGram : gramSampleMatrix η xs w =
      (V : Matrix (Fin m) (Fin m) 𝕜) * (Sigmaᴴ * Sigma) * (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ := by
    rw [gramSampleMatrix_eq_conjTranspose_mul_weightedDesign η xs hw, hsvd,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      ((V : Matrix (Fin m) (Fin m) 𝕜) * (Sigmaᴴ * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ)) *
          ((U : Matrix (Fin n) (Fin n) 𝕜) * Sigma * (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ)
        = (V : Matrix (Fin m) (Fin m) 𝕜) *
            (Sigmaᴴ * ((U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (U : Matrix (Fin n) (Fin n) 𝕜)) *
              Sigma) * (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]
  have hInv : (gramSampleMatrix η xs w)⁻¹ =
      (V : Matrix (Fin m) (Fin m) 𝕜) * (Sigmaᴴ * Sigma)⁻¹ *
        (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ := by
    rw [hGram]
    refine Matrix.inv_eq_right_inv ?_
    calc
      ((V : Matrix (Fin m) (Fin m) 𝕜) * (Sigmaᴴ * Sigma) * (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ) *
          ((V : Matrix (Fin m) (Fin m) 𝕜) * (Sigmaᴴ * Sigma)⁻¹ * (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ)
        = (V : Matrix (Fin m) (Fin m) 𝕜) * ((Sigmaᴴ * Sigma) *
            (((V : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (V : Matrix (Fin m) (Fin m) 𝕜)) *
              (Sigmaᴴ * Sigma)⁻¹)) * (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (V : Matrix (Fin m) (Fin m) 𝕜) * (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ := by
          rw [hVh, Matrix.one_mul, Matrix.mul_nonsing_inv _
            ((Matrix.isUnit_iff_isUnit_det _).mp hSig), Matrix.mul_one]
      _ = 1 := hV
  have hRHS : (sampleMatrix η xs)ᴴ * sqrtWeightMatrix w =
      (V : Matrix (Fin m) (Fin m) 𝕜) * Sigmaᴴ * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    have hconj := congrArg Matrix.conjTranspose hsvd
    rw [weightedDesignMatrix_def, Matrix.conjTranspose_mul,
      sqrtWeightMatrix_conjTranspose] at hconj
    rw [hconj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.mul_assoc, hInv, hRHS]
  calc
    ((V : Matrix (Fin m) (Fin m) 𝕜) * (Sigmaᴴ * Sigma)⁻¹ * (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ) *
        ((V : Matrix (Fin m) (Fin m) 𝕜) * Sigmaᴴ * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ)
      = (V : Matrix (Fin m) (Fin m) 𝕜) * (Sigmaᴴ * Sigma)⁻¹ *
          (((V : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (V : Matrix (Fin m) (Fin m) 𝕜)) * Sigmaᴴ) *
          (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hVh, Matrix.one_mul]

/-- Exact spectral-norm identity: `‖(Lᴴ W L)⁻¹ Lᴴ W^{1/2}‖² = λ_min(Lᴴ W L)⁻¹`. -/
theorem sq_l2_opNorm_inv_gram_mul_sqrt [RCLike 𝕜] [NeZero m] (η : Fin m → D → 𝕜) (xs : Fin n → D)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hpd : (gramSampleMatrix η xs w).PosDef) :
    ‖(gramSampleMatrix η xs w)⁻¹ * (sampleMatrix η xs)ᴴ * sqrtWeightMatrix w‖ ^ 2 =
      hpd.isHermitian.minEigenvalue⁻¹ := by
  set G := gramSampleMatrix η xs w
  set B := weightedDesignMatrix η xs w
  set M := G⁻¹ * (sampleMatrix η xs)ᴴ * sqrtWeightMatrix w
  have hM_eq : M = G⁻¹ * Bᴴ := by
    simp only [M, B, weightedDesignMatrix_def, Matrix.conjTranspose_mul,
      sqrtWeightMatrix_conjTranspose, Matrix.mul_assoc]
  have hMMh : M * Mᴴ = G⁻¹ := by
    rw [hM_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_nonsing_inv, hpd.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc Bᴴ B, ← gramSampleMatrix_eq_conjTranspose_mul_weightedDesign η xs hw,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit), Matrix.mul_one]
  calc
    ‖M‖ ^ 2 = ‖Mᴴ‖ * ‖Mᴴ‖ := by rw [sq, Matrix.l2_opNorm_conjTranspose]
    _ = ‖Mᴴᴴ * Mᴴ‖ := (Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ).symm
    _ = ‖G⁻¹‖ := by rw [Matrix.conjTranspose_conjTranspose, hMMh]
    _ = hpd.isHermitian.minEigenvalue⁻¹ := hpd.l2_opNorm_inv_eq_inv_minEigenvalue

theorem l2_opNorm_inv_gram_mul_sqrt_sq_le [RCLike 𝕜] [NeZero m] (η : Fin m → D → 𝕜)
    (xs : Fin n → D) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hpd : (gramSampleMatrix η xs w).PosDef) {r : ℝ} (hr : 0 < r)
    (hmin : r ≤ hpd.isHermitian.minEigenvalue) :
    ‖(gramSampleMatrix η xs w)⁻¹ * (sampleMatrix η xs)ᴴ * sqrtWeightMatrix w‖ ^ 2 ≤ r⁻¹ :=
  (sq_l2_opNorm_inv_gram_mul_sqrt η xs hw hpd).symm ▸ inv_anti₀ hr hmin

end WeightedLeastSquares

/-! ### Remark 3.3 (`\eqref{eq:L2Linfty}`), Error Splitting, and Sampling Regimes (i)–(ii) -/

section RemarkAndRegimes

variable {m : ℕ} {D 𝕜 : Type*}

/-- Pointwise Remark 3.3 (`\eqref{eq:L2Linfty}`):
`‖∑ k, c_k η_k(x)‖ ≤ √(N(V_m, x)) * √(∑ k, ‖c_k‖²)`. -/
theorem norm_evalSpan_le_sqrt_christoffel_mul [RCLike 𝕜] (η : Fin m → D → 𝕜) (c : Fin m → 𝕜)
    (x : D) :
    ‖evalSpan η c x‖ ≤ Real.sqrt (christoffel η x) * Real.sqrt (∑ k : Fin m, ‖c k‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖c k‖) (fun k ↦ ‖η k x‖)
  have htri : ‖evalSpan η c x‖ ≤ ∑ k : Fin m, ‖c k‖ * ‖η k x‖ := by
    rw [evalSpan_apply]
    exact (norm_sum_le Finset.univ fun k ↦ c k * η k x).trans_eq
      (Finset.sum_congr rfl fun k _ ↦ norm_mul (c k) (η k x))
  have hsq_le : ‖evalSpan η c x‖ ^ 2 ≤ (∑ k : Fin m, ‖η k x‖ ^ 2) * ∑ k : Fin m, ‖c k‖ ^ 2 := by
    have h1 := sq_le_sq' (by linarith [norm_nonneg (evalSpan η c x)]) htri
    linarith [hcs, mul_comm (∑ k : Fin m, ‖c k‖ ^ 2) (∑ k : Fin m, ‖η k x‖ ^ 2)]
  calc
    ‖evalSpan η c x‖ = Real.sqrt (‖evalSpan η c x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((∑ k : Fin m, ‖η k x‖ ^ 2) * ∑ k : Fin m, ‖c k‖ ^ 2) :=
      Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (christoffel η x) * Real.sqrt (∑ k : Fin m, ‖c k‖ ^ 2) := by
      rw [christoffel_apply, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Remark 3.3 (`\eqref{eq:L2Linfty}`), pointwise:
`‖∑ k, c_k η_k(x)‖ ≤ √(N(V_m)) * ‖∑ k, c_k • η_k‖_{L₂}`. -/
theorem norm_evalSpan_le_sqrt_christoffelSup_mul_norm [MeasurableSpace D] {μ : Measure D}
    [RCLike 𝕜] (η : Fin m → D → 𝕜) {ηLp : Fin m → Lp 𝕜 2 μ} (hη : Orthonormal 𝕜 ηLp)
    (hbdd : BddAbove (Set.range (christoffel η))) (c : Fin m → 𝕜) (x : D) :
    ‖evalSpan η c x‖ ≤ Real.sqrt (christoffelSup η) * ‖∑ k : Fin m, c k • ηLp k‖ := by
  have hparseval : Real.sqrt (∑ k : Fin m, ‖c k‖ ^ 2) = ‖∑ k : Fin m, c k • ηLp k‖ := by
    rw [← norm_sq_sum_smul_orthonormal hη c, Real.sqrt_sq (norm_nonneg _)]
  exact (norm_evalSpan_le_sqrt_christoffel_mul η c x).trans
    ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (christoffel_le_christoffelSup η hbdd x))
      (Real.sqrt_nonneg _)).trans_eq (by rw [hparseval]))

/-- Remark 3.3 (`\eqref{eq:L2Linfty}`), `L_∞`:
`‖∑ k, c_k η_k‖_{L_∞} ≤ √(N(V_m)) * ‖∑ k, c_k • η_k‖_{L₂}`. -/
theorem eLpNorm_evalSpan_top_le [MeasurableSpace D] {μ : Measure D} [RCLike 𝕜]
    (η : Fin m → D → 𝕜) {ηLp : Fin m → Lp 𝕜 2 μ} (hη : Orthonormal 𝕜 ηLp)
    (hbdd : BddAbove (Set.range (christoffel η)))
    (hm : ∀ k, AEStronglyMeasurable (η k) μ) (c : Fin m → 𝕜) :
    (eLpNorm (evalSpan η c) ∞ μ).toReal ≤
      Real.sqrt (christoffelSup η) * ‖∑ k : Fin m, c k • ηLp k‖ := by
  have haesm : AEStronglyMeasurable (evalSpan η c) μ := by
    have heq : evalSpan η c = fun x ↦ ∑ k : Fin m, c k * η k x := rfl
    exact heq ▸ Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hm k).const_smul (c k)
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
  rw [eLpNorm_exponent_top haesm]
  exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall
    fun x ↦ norm_evalSpan_le_sqrt_christoffelSup_mul_norm η hη hbdd c x)

/-- Error splitting (Section 1, lines 99–111) in `L₂(μ)`:
`‖f - S_m(f + ε)‖² ≤ e(f, V_m, L₂)² + 2 ‖P(f, V_m, L₂) - S_m f‖² + 2 ‖S_m ε‖²`. -/
theorem l2_error_splitting [MeasurableSpace D] {μ : Measure D} [RCLike 𝕜]
    (η : Fin m → D → 𝕜) {ηLp : Fin m → Lp 𝕜 2 μ} (hη : Orthonormal 𝕜 ηLp)
    {n : ℕ} (xs : Fin n → D) (w : Fin n → ℝ) (fLp : Lp 𝕜 2 μ) (fVec epsVec : Fin n → 𝕜) :
    ‖fLp - weightedLSApproxLp η ηLp xs w (fVec + epsVec)‖ ^ 2 ≤
      bestL2Error ηLp fLp ^ 2 +
        2 * ‖bestL2Approx ηLp fLp - weightedLSApproxLp η ηLp xs w fVec‖ ^ 2 +
        2 * ‖weightedLSApproxLp η ηLp xs w epsVec‖ ^ 2 := by
  have hadd : weightedLSApproxLp η ηLp xs w (fVec + epsVec) =
      weightedLSApproxLp η ηLp xs w fVec + weightedLSApproxLp η ηLp xs w epsVec := by
    simp only [weightedLSApproxLp_def, weightedLSHat_add, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  have hpyth := bestL2Approx_pythagorean hη fLp
    (weightedLSApproxLp_mem_span η ηLp xs w (fVec + epsVec))
  have htri : ‖bestL2Approx ηLp fLp - weightedLSApproxLp η ηLp xs w (fVec + epsVec)‖ ≤
      ‖bestL2Approx ηLp fLp - weightedLSApproxLp η ηLp xs w fVec‖ +
        ‖weightedLSApproxLp η ηLp xs w epsVec‖ := by
    rw [show bestL2Approx ηLp fLp - weightedLSApproxLp η ηLp xs w (fVec + epsVec) =
      (bestL2Approx ηLp fLp - weightedLSApproxLp η ηLp xs w fVec) -
        weightedLSApproxLp η ηLp xs w epsVec by rw [hadd]; abel]
    exact norm_sub_le _ _
  have hsq := sq_le_sq' (by linarith [norm_nonneg (bestL2Approx ηLp fLp -
    weightedLSApproxLp η ηLp xs w (fVec + epsVec))]) htri
  have hquad : (‖bestL2Approx ηLp fLp - weightedLSApproxLp η ηLp xs w fVec‖ +
      ‖weightedLSApproxLp η ηLp xs w epsVec‖) ^ 2 ≤
      2 * ‖bestL2Approx ηLp fLp - weightedLSApproxLp η ηLp xs w fVec‖ ^ 2 +
      2 * ‖weightedLSApproxLp η ηLp xs w epsVec‖ ^ 2 := by
    nlinarith [sq_nonneg (‖bestL2Approx ηLp fLp - weightedLSApproxLp η ηLp xs w fVec‖ -
      ‖weightedLSApproxLp η ηLp xs w epsVec‖)]
  rw [hpyth, bestL2Error_apply]
  linarith

/-- Extremal regime (i): Christoffel importance sampling density `ϱ(x) = N(V_m, x) / m`. -/
noncomputable def christoffelDensity [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜) (x : D) : ℝ :=
  christoffel η x / (m : ℝ)

theorem christoffelDensity_def [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜) (x : D) :
    christoffelDensity η x = christoffel η x / (m : ℝ) := by
  change christoffel η x / (m : ℝ) = _; rfl

theorem christoffelDensity_nonneg [SeminormedAddCommGroup 𝕜] (η : Fin m → D → 𝕜) (x : D) :
    0 ≤ christoffelDensity η x :=
  (christoffelDensity_def η x).symm ▸ div_nonneg (christoffel_nonneg η x) (Nat.cast_nonneg m)

theorem integral_christoffelDensity_eq_one [MeasurableSpace D] {μ : Measure D} [RCLike 𝕜]
    (hm : 0 < m) (η : Fin m → D → 𝕜) (ηLp : Fin m → Lp 𝕜 2 μ) (hη : Orthonormal 𝕜 ηLp)
    (hae : ∀ k, (ηLp k : D → 𝕜) =ᵐ[μ] η k) : ∫ x, christoffelDensity η x ∂μ = 1 := by
  simp_rw [christoffelDensity_def]
  rw [MeasureTheory.integral_div, integral_christoffel_eq_card η ηLp hη hae,
    div_self (Nat.cast_ne_zero.mpr hm.ne')]

theorem leverageRatioSup_christoffelDensity [SeminormedAddCommGroup 𝕜] [Nonempty D]
    (hm : 0 < m) (η : Fin m → D → 𝕜) (hpos : ∀ x, 0 < christoffel η x) :
    leverageRatioSup η (christoffelDensity η) = (m : ℝ) := by
  have hconst : (fun x : D ↦ christoffel η x / christoffelDensity η x) = fun _ ↦ (m : ℝ) := by
    ext x
    rw [christoffelDensity_def]
    have hcx : christoffel η x ≠ 0 := (hpos x).ne'
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hcx, hm0]
  rw [leverageRatioSup_def, hconst, ciSup_const]

theorem importance_sampling_oversampling_iff [SeminormedAddCommGroup 𝕜] [Nonempty D]
    (hm : 0 < m) (η : Fin m → D → 𝕜) (hpos : ∀ x, 0 < christoffel η x) (t : ℝ) (n : ℕ) :
    10 * leverageRatioSup η (christoffelDensity η) * (Real.log m + t) ≤ n ↔
      10 * (m : ℝ) * (Real.log m + t) ≤ n := by
  rw [leverageRatioSup_christoffelDensity hm η hpos]

/-- Extremal regime (ii): uniform density `ϱ(x) = 1 / μ(D)` on a finite positive measure space. -/
noncomputable def uniformDensity [MeasurableSpace D] (μ : Measure D) (_x : D) : ℝ :=
  1 / μ.real Set.univ

theorem uniformDensity_def [MeasurableSpace D] (μ : Measure D) (x : D) :
    uniformDensity μ x = 1 / μ.real Set.univ := by change 1 / μ.real Set.univ = _; rfl

theorem integral_uniformDensity_eq_one [MeasurableSpace D] (μ : Measure D)
    (hμ : 0 < μ.real Set.univ) : ∫ x, uniformDensity μ x ∂μ = 1 := by
  simp_rw [uniformDensity_def]
  rw [MeasureTheory.integral_const, smul_eq_mul, one_div, mul_inv_cancel₀ hμ.ne']

theorem leverageRatioSup_uniformDensity_le [MeasurableSpace D] [SeminormedAddCommGroup 𝕜]
    (μ : Measure D) (η : Fin m → D → 𝕜) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ k x, ‖η k x‖ ≤ B) :
    leverageRatioSup η (uniformDensity μ) ≤ μ.real Set.univ * (m : ℝ) * B ^ 2 := by
  rw [leverageRatioSup_def]
  refine Real.iSup_le (fun x ↦ ?_) (by positivity)
  rw [uniformDensity_def, one_div, div_inv_eq_mul]
  calc
    christoffel η x * μ.real Set.univ ≤ ((m : ℝ) * B ^ 2) * μ.real Set.univ :=
      mul_le_mul_of_nonneg_right (christoffel_le_mul_sq η hB hbdd x) ENNReal.toReal_nonneg
    _ = μ.real Set.univ * (m : ℝ) * B ^ 2 := by ring

theorem uniform_bos_oversampling_bound [MeasurableSpace D] [SeminormedAddCommGroup 𝕜]
    (μ : Measure D) (η : Fin m → D → 𝕜) {B t : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ k x, ‖η k x‖ ≤ B) (hlog : 0 ≤ Real.log m + t) :
    10 * leverageRatioSup η (uniformDensity μ) * (Real.log m + t) ≤
      10 * μ.real Set.univ * B ^ 2 * (m : ℝ) * (Real.log m + t) := by
  have h1 := mul_le_mul_of_nonneg_left (leverageRatioSup_uniformDensity_le μ η hB hbdd)
    (by positivity : (0 : ℝ) ≤ 10)
  have h2 := mul_le_mul_of_nonneg_right h1 hlog
  linarith

end RemarkAndRegimes

end Papers.arxiv_2204_04436
