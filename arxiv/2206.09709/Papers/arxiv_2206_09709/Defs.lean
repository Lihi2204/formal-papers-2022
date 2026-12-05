module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lukang Sun, Peter Richtárik, "A Note on the Convergence of Mirrored Stein Variational Gradient
Descent under (L_0,L_1)-Smoothness Condition", arXiv:2206.09709 (v1),
https://arxiv.org/abs/2206.09709v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Convex.Strong

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Ambient Euclidean Jacobians, Hilbert–Schmidt Norm, and Mirror Maps

Core matrix and mirror-map regularity definitions and lemmas on a convex domain `Ω ⊆ ℝ^d`,
following Lukang Sun and Peter Richtárik, *A Note on the Convergence of Mirrored Stein Variational
Gradient Descent under `(L₀, L₁)`-Smoothness Condition* (`arXiv:2206.09709v1`).

## Main declarations

* Ambient Euclidean matrix norms & Jacobians: `jacobianMatrix`, `hilbertSchmidtNorm`,
  `hilbertSchmidtNorm_sq_eq_sum`, `opNorm_toEuclideanCLM_le_hilbertSchmidtNorm`,
  `hilbertSchmidtNorm_mul_le`, `trace_sq_le_hilbertSchmidtNorm_sq`,
  `hilbertSchmidtNorm_le_sqrt_card_mul_opNorm`.
* Mirror map regularity & KL invariance: `IsMirrorMap`, `IsMirrorMap.hessian_coercive`,
  `IsMirrorMap.hessian_comp_hessianStar`, `IsMirrorMap.hessianStar_comp_hessian`,
  `IsMirrorMap.opNorm_hessianStar_le`, `IsMirrorMap.hessianStar_isSymm`,
  `IsMirrorMap.det_hessian_pos`, `IsMirrorMap.det_hessianStar_eq_inv`,
  `IsMirrorMap.det_hessianStar_pos`, `IsMirrorMap.klDiv_map_eq`,
  `IsMirrorMap.map_gradient_psiStar_compl_interior_eq_zero`,
  `IsMirrorMap.map_gradient_psi_map_gradient_psiStar`.

## Source correspondence

* `\label{sec:prelimi}` (`arxiv.tex`): `jacobianMatrix`,
  `hilbertSchmidtNorm`, `IsMirrorMap.klDiv_map_eq`.
* `\label{asp:mirrormap}` (`arxiv.tex`): `IsMirrorMap`.

## Formalization Notes

* In the appendix proof of `\label{propl-descent-lemma}`, the paper writes
  `\mathrm{tr}((J g(x) (J φ_t(x))⁻¹)²) = ‖J g(x) (J φ_t(x))⁻¹‖_HS²`. For general non-symmetric real
  matrices `A`, `\mathrm{tr}(A²) = \mathrm{tr}(Aᵀ A)` does not hold identically; what holds
  unconditionally by Cauchy–Schwarz is `\mathrm{tr}(A²) ≤ ‖A‖_HS²`
  (`trace_sq_le_hilbertSchmidtNorm_sq`), which suffices for the upper bound in the descent lemma.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09709

open MeasureTheory Set Filter Topology InnerProductSpace InformationTheory
open scoped Matrix Gradient ENNReal BigOperators

/-! ## Section 1: Ambient Euclidean Space, Jacobians, and Hilbert–Schmidt Norm -/

section MatrixNorms

variable {d : ℕ}

/-- The Jacobian matrix of a map `h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` at `x`,
expressed in the standard orthonormal basis `EuclideanSpace.basisFun (Fin d) ℝ`. -/
def jacobianMatrix (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (fderiv ℝ h x).toLinearMap

theorem jacobianMatrix_def (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    jacobianMatrix h x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (fderiv ℝ h x).toLinearMap := by rfl

@[simp, grind =]
theorem jacobianMatrix_apply (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    jacobianMatrix h x i j = fderiv ℝ h x (EuclideanSpace.basisFun (Fin d) ℝ j) i := by
  simp [jacobianMatrix, LinearMap.toMatrix_apply]

/-- Applying `toEuclideanCLM` to `jacobianMatrix h x` recovers `fderiv ℝ h x`. -/
@[simp, grind =]
theorem toEuclideanCLM_jacobianMatrix (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix h x) = fderiv ℝ h x := by
  ext v i
  rw [Matrix.toEuclideanCLM_apply_apply]
  have hv : v = ∑ j : Fin d, v j • EuclideanSpace.basisFun (Fin d) ℝ j := by
    ext k; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, jacobianMatrix_apply, mul_comm]

/-- The Hilbert–Schmidt (Frobenius) norm `√(\mathrm{tr}(Aᵀ A))` of a real `d × d` matrix. -/
def hilbertSchmidtNorm (A : Matrix (Fin d) (Fin d) ℝ) : ℝ := Real.sqrt (Aᵀ * A).trace

theorem hilbertSchmidtNorm_def (A : Matrix (Fin d) (Fin d) ℝ) :
    hilbertSchmidtNorm A = Real.sqrt (Aᵀ * A).trace := by rfl

/-- The Hilbert–Schmidt norm is nonnegative. -/
theorem hilbertSchmidtNorm_nonneg (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ hilbertSchmidtNorm A :=
  Real.sqrt_nonneg _

/-- The squared Hilbert–Schmidt norm equals the sum of squared entries `∑ i, ∑ j, (A i j) ^ 2`. -/
theorem hilbertSchmidtNorm_sq_eq_sum (A : Matrix (Fin d) (Fin d) ℝ) :
    hilbertSchmidtNorm A ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
  have htr : (Aᵀ * A).trace = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  rw [hilbertSchmidtNorm, Real.sq_sqrt]
  · exact htr
  · rw [htr]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Hilbert–Schmidt norm coincides with Mathlib's scoped Frobenius norm. -/
theorem hilbertSchmidtNorm_eq_frobenius_norm (A : Matrix (Fin d) (Fin d) ℝ) :
    @norm (Matrix (Fin d) (Fin d) ℝ)
      (Matrix.frobeniusNormedAddCommGroup (m := Fin d) (n := Fin d) (α := ℝ)).toNorm A =
      hilbertSchmidtNorm A := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin d) (n := Fin d) (α := ℝ)
  have hsq : hilbertSchmidtNorm A ^ 2 = ‖A‖ ^ 2 := by
    rw [hilbertSchmidtNorm_sq_eq_sum, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp
  nlinarith [hilbertSchmidtNorm_nonneg A, norm_nonneg A]

/-- The Euclidean operator norm of `A.toEuclideanCLM` is bounded by the Hilbert–Schmidt norm. -/
theorem opNorm_toEuclideanCLM_le_hilbertSchmidtNorm (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ hilbertSchmidtNorm A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (hilbertSchmidtNorm_nonneg A) fun v ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ ^ 2 ≤ (hilbertSchmidtNorm A * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, hilbertSchmidtNorm_sq_eq_sum,
      EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Matrix.toEuclideanCLM_apply_apply, Real.norm_eq_abs, sq_abs]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin d ↦ A i j) (fun j : Fin d ↦ v j)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A v),
    mul_nonneg (hilbertSchmidtNorm_nonneg A) (norm_nonneg v)]

/-- Submultiplicativity of the Hilbert–Schmidt norm with the Euclidean operator norm:
`‖A * B‖_HS ≤ ‖A‖_HS * ‖B‖_op`. -/
theorem hilbertSchmidtNorm_mul_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    hilbertSchmidtNorm (A * B) ≤ hilbertSchmidtNorm A * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ := by
  have hBnonneg : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ := norm_nonneg _
  have hsq : hilbertSchmidtNorm (A * B) ^ 2 ≤
      (hilbertSchmidtNorm A * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖) ^ 2 := by
    rw [hilbertSchmidtNorm_sq_eq_sum, mul_pow, hilbertSchmidtNorm_sq_eq_sum, Finset.sum_mul]
    have hBt_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ := by
      open scoped Matrix.Norms.L2Operator in
      simpa only [Matrix.l2_opNorm_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial]
        using Matrix.l2_opNorm_conjTranspose (𝕜 := ℝ) B
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let row : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ A i j)
    have hrow_norm : ‖row‖ ^ 2 = ∑ j : Fin d, (A i j) ^ 2 := by
      simp [row, EuclideanSpace.norm_sq_eq]
    have hmul_row : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ row‖ ^ 2 =
        ∑ k : Fin d, ((A * B) i k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.toEuclideanCLM_apply_apply, Real.norm_eq_abs, sq_abs, Matrix.mul_apply]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by simp [row, mul_comm]
    rw [← hmul_row, ← hrow_norm, ← hBt_norm]
    have hsq' := pow_le_pow_left₀ (norm_nonneg _)
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ).le_opNorm row) 2
    linarith [mul_pow ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ‖ ‖row‖ 2]
  nlinarith [hilbertSchmidtNorm_nonneg (A * B), mul_nonneg (hilbertSchmidtNorm_nonneg A) hBnonneg]

/-- For every real square matrix `A`, `\mathrm{tr}(A²) ≤ ‖A‖_HS²`. -/
theorem trace_sq_le_hilbertSchmidtNorm_sq (A : Matrix (Fin d) (Fin d) ℝ) :
    (A * A).trace ≤ hilbertSchmidtNorm A ^ 2 := by
  rw [hilbertSchmidtNorm_sq_eq_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have h1 : ∑ i : Fin d, ∑ j : Fin d, A i j * A j i ≤
      ∑ i : Fin d, ∑ j : Fin d, ((A i j) ^ 2 + (A j i) ^ 2) / 2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg (A i j - A j i)]
  have h2 : ∑ i : Fin d, ∑ j : Fin d, ((A i j) ^ 2 + (A j i) ^ 2) / 2 =
      ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
    simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (f := fun i j ↦ (A j i) ^ 2)]; ring
  linarith

/-- The Hilbert–Schmidt norm is at most `√d` times the Euclidean operator norm. -/
theorem hilbertSchmidtNorm_le_sqrt_card_mul_opNorm (A : Matrix (Fin d) (Fin d) ℝ) :
    hilbertSchmidtNorm A ≤ Real.sqrt d * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  have hsq : hilbertSchmidtNorm A ^ 2 ≤
      (Real.sqrt d * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖) ^ 2 := by
    rw [hilbertSchmidtNorm_sq_eq_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), Finset.sum_comm]
    have hcol : ∀ j : Fin d, ∑ i : Fin d, (A i j) ^ 2 ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 := fun j ↦ by
      let ej := EuclideanSpace.basisFun (Fin d) ℝ j
      have hej : ‖ej‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 j
      have hAj : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ej‖ ^ 2 = ∑ i : Fin d, (A i j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.toEuclideanCLM_apply_apply, Real.norm_eq_abs, sq_abs]
        simp [ej, EuclideanSpace.basisFun_apply]
      rw [← hAj]
      have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm ej
      rw [hej, mul_one] at hle; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    calc ∑ j : Fin d, ∑ i : Fin d, (A i j) ^ 2
        ≤ ∑ _j : Fin d, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (d : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 := by simp
  nlinarith [hilbertSchmidtNorm_nonneg A,
    mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A))]

end MatrixNorms

/-! ## Section 2: Mirror Map Assumption and Derived Properties -/

section MirrorMap

variable {d : ℕ}

/-- A mirror map pair `(Ψ, ΨStar)` on a convex domain `Ω ⊆ ℝ^d` with strong convexity parameter
`K > 0`: `Ψ` is `K`-strongly convex and `C²` on `interior Ω`, `ΨStar` is `C²` on all of `ℝ^d`, and
`∇Ψ` and `∇ΨStar` are mutual inverses between `interior Ω` and `ℝ^d`. -/
def IsMirrorMap (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ) : Prop :=
  Convex ℝ Ω ∧ (interior Ω).Nonempty ∧ 0 < K ∧ StrongConvexOn (interior Ω) K Ψ ∧
  ContDiffOn ℝ 2 Ψ (interior Ω) ∧ ContDiff ℝ 2 ΨStar ∧
  (∀ θ ∈ interior Ω, gradient ΨStar (gradient Ψ θ) = θ) ∧
  (∀ x, gradient ΨStar x ∈ interior Ω ∧ gradient Ψ (gradient ΨStar x) = x)

theorem isMirrorMap_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ) :
    IsMirrorMap Ω Ψ ΨStar K =
      (Convex ℝ Ω ∧ (interior Ω).Nonempty ∧ 0 < K ∧ StrongConvexOn (interior Ω) K Ψ ∧
      ContDiffOn ℝ 2 Ψ (interior Ω) ∧ ContDiff ℝ 2 ΨStar ∧
      (∀ θ ∈ interior Ω, gradient ΨStar (gradient Ψ θ) = θ) ∧
      (∀ x, gradient ΨStar x ∈ interior Ω ∧ gradient Ψ (gradient ΨStar x) = x)) := by rfl

@[simp, grind =]
theorem isMirrorMap_iff (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ) :
    IsMirrorMap Ω Ψ ΨStar K ↔
      Convex ℝ Ω ∧ (interior Ω).Nonempty ∧ 0 < K ∧ StrongConvexOn (interior Ω) K Ψ ∧
      ContDiffOn ℝ 2 Ψ (interior Ω) ∧ ContDiff ℝ 2 ΨStar ∧
      (∀ θ ∈ interior Ω, gradient ΨStar (gradient Ψ θ) = θ) ∧
      (∀ x, gradient ΨStar x ∈ interior Ω ∧ gradient Ψ (gradient ΨStar x) = x) := by rfl

namespace IsMirrorMap

variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}

/-- Convexity of the primal domain `Ω`. -/
theorem convex (h : IsMirrorMap Ω Ψ ΨStar K) : Convex ℝ Ω := h.1

/-- Nonemptiness of `interior Ω`. -/
theorem interior_nonempty (h : IsMirrorMap Ω Ψ ΨStar K) : (interior Ω).Nonempty := h.2.1

/-- Strict positivity of the strong convexity modulus `K > 0`. -/
theorem pos_K (h : IsMirrorMap Ω Ψ ΨStar K) : 0 < K := h.2.2.1

/-- `K`-strong convexity of `Ψ` on `interior Ω`. -/
theorem strongConvexOn (h : IsMirrorMap Ω Ψ ΨStar K) : StrongConvexOn (interior Ω) K Ψ :=
  h.2.2.2.1

/-- `C²` regularity of `Ψ` on `interior Ω`. -/
theorem contDiffOn_psi (h : IsMirrorMap Ω Ψ ΨStar K) : ContDiffOn ℝ 2 Ψ (interior Ω) :=
  h.2.2.2.2.1

/-- Global `C²` regularity of `ΨStar` on `ℝ^d`. -/
theorem contDiff_psiStar (h : IsMirrorMap Ω Ψ ΨStar K) : ContDiff ℝ 2 ΨStar :=
  h.2.2.2.2.2.1

/-- Left-inverse identity `∇Ψ*(∇Ψ(θ)) = θ` for every `θ ∈ interior Ω`. -/
theorem gradient_psiStar_gradient_psi (h : IsMirrorMap Ω Ψ ΨStar K)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ interior Ω) :
    gradient ΨStar (gradient Ψ θ) = θ :=
  h.2.2.2.2.2.2.1 θ hθ

/-- Image membership `∇Ψ*(x) ∈ interior Ω` for every `x ∈ ℝ^d`. -/
theorem gradient_psiStar_mem_interior (h : IsMirrorMap Ω Ψ ΨStar K)
    (x : EuclideanSpace ℝ (Fin d)) : gradient ΨStar x ∈ interior Ω :=
  (h.2.2.2.2.2.2.2 x).1

/-- Right-inverse identity `∇Ψ(∇Ψ*(x)) = x` for every `x ∈ ℝ^d`. -/
theorem gradient_psi_gradient_psiStar (h : IsMirrorMap Ω Ψ ΨStar K)
    (x : EuclideanSpace ℝ (Fin d)) : gradient Ψ (gradient ΨStar x) = x :=
  (h.2.2.2.2.2.2.2 x).2

/-- The mirror potential `Ψ` is `C²` at every interior point `θ ∈ interior Ω`. -/
theorem contDiffAt_psi (h : IsMirrorMap Ω Ψ ΨStar K) {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ interior Ω) : ContDiffAt ℝ 2 Ψ θ :=
  h.2.2.2.2.1.contDiffAt (isOpen_interior.mem_nhds hθ)

/-- The conjugate mirror potential `ΨStar` is `C²` at every `x ∈ ℝ^d`. -/
theorem contDiffAt_psiStar (h : IsMirrorMap Ω Ψ ΨStar K) (x : EuclideanSpace ℝ (Fin d)) :
    ContDiffAt ℝ 2 ΨStar x :=
  h.2.2.2.2.2.1.contDiffAt

/-- Monotonicity of the gradient of a `K`-strongly convex `C²` function on `interior Ω`:
`K * ‖θ₁ - θ₂‖² ≤ ⟪∇Ψ(θ₁) - ∇Ψ(θ₂), θ₁ - θ₂⟫`. -/
theorem strong_monotone_gradient (h : IsMirrorMap Ω Ψ ΨStar K)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin d)} (h₁ : θ₁ ∈ interior Ω) (h₂ : θ₂ ∈ interior Ω) :
    K * ‖θ₁ - θ₂‖ ^ 2 ≤ ⟪gradient Ψ θ₁ - gradient Ψ θ₂, θ₁ - θ₂⟫_ℝ := by
  have hd₁ : HasFDerivWithinAt Ψ (fderiv ℝ Ψ θ₁) (interior Ω) θ₁ :=
    ((h.contDiffAt_psi h₁).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have hd₂ : HasFDerivWithinAt Ψ (fderiv ℝ Ψ θ₂) (interior Ω) θ₂ :=
    ((h.contDiffAt_psi h₂).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have hle₁ := StrongConvexOn.add_add_le_of_hasFDerivWithinAt h.2.2.2.1 h₁ h₂ hd₁
  have hle₂ := StrongConvexOn.add_add_le_of_hasFDerivWithinAt h.2.2.2.1 h₂ h₁ hd₂
  rw [← toDual_gradient, toDual_apply_apply] at hle₁ hle₂
  have hsub : θ₂ - θ₁ = -(θ₁ - θ₂) := by abel
  rw [hsub, inner_neg_right, norm_neg] at hle₁
  rw [inner_sub_left]; linarith

/-- Coercivity of the Hessian `∇²Ψ(θ)` at every interior point `θ ∈ interior Ω`:
`K * ‖v‖² ≤ ⟪∇²Ψ(θ) v, v⟫`. -/
theorem hessian_coercive (h : IsMirrorMap Ω Ψ ΨStar K)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ interior Ω) (v : EuclideanSpace ℝ (Fin d)) :
    K * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient Ψ) θ v, v⟫_ℝ := by
  have hgrad_diff : HasFDerivAt (gradient Ψ) (fderiv ℝ (gradient Ψ) θ) θ := by
    have h' := (h.contDiffAt_psi hθ).hasFDerivAt_gradient; rwa [← TauCeti.fderiv_gradient] at h'
  have h1 : HasDerivAt (fun t : ℝ ↦ θ + t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add θ
  have hcurve : HasDerivAt (fun t : ℝ ↦ gradient Ψ (θ + t • v)) (fderiv ℝ (gradient Ψ) θ v) 0 :=
    hgrad_diff.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have hinner : HasDerivAt (fun t : ℝ ↦ ⟪gradient Ψ (θ + t • v), v⟫_ℝ)
      ⟪fderiv ℝ (gradient Ψ) θ v, v⟫_ℝ 0 := by
    simpa using hcurve.inner ℝ (hasDerivAt_const (0 : ℝ) v)
  have hslope : Tendsto (slope (fun t : ℝ ↦ ⟪gradient Ψ (θ + t • v), v⟫_ℝ) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪fderiv ℝ (gradient Ψ) θ v, v⟫_ℝ) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hinner.hasDerivWithinAt
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, θ + t • v ∈ interior Ω := by
    have hcont : ContinuousAt (fun t : ℝ ↦ θ + t • v) 0 := by fun_prop
    exact nhdsWithin_le_nhds
      (hcont.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa using hθ)))
  have hge : ∀ᶠ t : ℝ in 𝓝[>] 0,
      K * ‖v‖ ^ 2 ≤ slope (fun s : ℝ ↦ ⟪gradient Ψ (θ + s • v), v⟫_ℝ) 0 t := by
    filter_upwards [self_mem_nhdsWithin, hmem] with t ht htv
    have htpos : (0 : ℝ) < t := ht
    have hmono := h.strong_monotone_gradient htv hθ
    have hdiff : θ + t • v - θ = t • v := by abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg htpos.le, mul_pow, inner_smul_right] at hmono
    rw [slope_def_field, zero_smul, add_zero, sub_zero, ← inner_sub_left, le_div_iff₀ htpos]
    have hmul : K * (t * ‖v‖ ^ 2) ≤ ⟪gradient Ψ (θ + t • v) - gradient Ψ θ, v⟫_ℝ :=
      le_of_mul_le_mul_left (by linarith) htpos
    linarith
  exact ge_of_tendsto hslope hge

/-- Chain rule identity `∇²Ψ(∇Ψ*(x)) ∘ ∇²Ψ*(x) = id`. -/
theorem hessian_comp_hessianStar (h : IsMirrorMap Ω Ψ ΨStar K) (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (gradient Ψ) (gradient ΨStar x)).comp (fderiv ℝ (gradient ΨStar) x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hx : gradient ΨStar x ∈ interior Ω := (h.2.2.2.2.2.2.2 x).1
  have h1 : HasFDerivAt (gradient Ψ) (fderiv ℝ (gradient Ψ) (gradient ΨStar x))
      (gradient ΨStar x) := by
    have h' := (h.contDiffAt_psi hx).hasFDerivAt_gradient; rwa [← TauCeti.fderiv_gradient] at h'
  have h2 : HasFDerivAt (gradient ΨStar) (fderiv ℝ (gradient ΨStar) x) x := by
    have h' := (h.contDiffAt_psiStar x).hasFDerivAt_gradient; rwa [← TauCeti.fderiv_gradient] at h'
  have hcomp := h1.comp x h2
  have hfun : gradient Ψ ∘ gradient ΨStar = id := funext fun y ↦ (h.2.2.2.2.2.2.2 y).2
  rw [hfun] at hcomp; exact hcomp.unique (hasFDerivAt_id x)

/-- Chain rule identity `∇²Ψ*(∇Ψ(θ)) ∘ ∇²Ψ(θ) = id` for `θ ∈ interior Ω`. -/
theorem hessianStar_comp_hessian (h : IsMirrorMap Ω Ψ ΨStar K)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ interior Ω) :
    (fderiv ℝ (gradient ΨStar) (gradient Ψ θ)).comp (fderiv ℝ (gradient Ψ) θ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have h1 : HasFDerivAt (gradient ΨStar) (fderiv ℝ (gradient ΨStar) (gradient Ψ θ))
      (gradient Ψ θ) := by
    have h' := (h.contDiffAt_psiStar (gradient Ψ θ)).hasFDerivAt_gradient
    rwa [← TauCeti.fderiv_gradient] at h'
  have h2 : HasFDerivAt (gradient Ψ) (fderiv ℝ (gradient Ψ) θ) θ := by
    have h' := (h.contDiffAt_psi hθ).hasFDerivAt_gradient; rwa [← TauCeti.fderiv_gradient] at h'
  have hcomp := h1.comp θ h2
  have hev : (gradient ΨStar ∘ gradient Ψ) =ᶠ[𝓝 θ] id := by
    filter_upwards [isOpen_interior.mem_nhds hθ] with y hy; exact h.2.2.2.2.2.2.1 y hy
  exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id θ)

/-- Operator norm bound on the inverse Hessian: `‖∇²Ψ*(x)‖_op ≤ K⁻¹`. -/
theorem opNorm_hessianStar_le (h : IsMirrorMap Ω Ψ ΨStar K) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gradient ΨStar) x‖ ≤ K⁻¹ := by
  have hK : 0 < K := h.2.2.1
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hK.le) fun v ↦ ?_
  set w := fderiv ℝ (gradient ΨStar) x v
  have hcoerc := h.hessian_coercive (h.2.2.2.2.2.2.2 x).1 w
  have hinv : fderiv ℝ (gradient Ψ) (gradient ΨStar x) w = v := by
    simpa [w] using congrArg
      (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ L v)
      (h.hessian_comp_hessianStar x)
  rw [hinv] at hcoerc
  have hKw : K * ‖w‖ ^ 2 ≤ ‖v‖ * ‖w‖ := hcoerc.trans (real_inner_le_norm v w)
  by_cases hw : ‖w‖ = 0
  · rw [hw]; exact mul_nonneg (inv_nonneg.mpr hK.le) (norm_nonneg v)
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have hle : K * ‖w‖ ≤ ‖v‖ := by nlinarith
    calc ‖w‖ = K⁻¹ * (K * ‖w‖) := by field_simp [hK.ne']
      _ ≤ K⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hK.le)

/-- The Hessian matrix `jacobianMatrix (gradient ΨStar) x` is symmetric. -/
theorem hessianStar_isSymm (h : IsMirrorMap Ω Ψ ΨStar K) (x : EuclideanSpace ℝ (Fin d)) :
    (jacobianMatrix (gradient ΨStar) x).IsSymm := by
  have hsym := (h.contDiffAt_psiStar x).isSelfAdjoint_hessianOperator.isSymmetric
  ext i j
  simp only [Matrix.transpose_apply, jacobianMatrix_apply]
  have hij := hsym (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ i)
  rw [← TauCeti.fderiv_gradient] at hij
  simpa [EuclideanSpace.basisFun_apply, PiLp.inner_apply, Pi.single_apply] using hij.symm

/-- The Hessian `∇²Ψ(θ)` at every interior point `θ ∈ interior Ω` has strictly positive
determinant. -/
theorem det_hessian_pos (h : IsMirrorMap Ω Ψ ΨStar K) {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ interior Ω) : 0 < (fderiv ℝ (gradient Ψ) θ).det := by
  have hK : 0 < K := h.2.2.1
  let M : Matrix (Fin d) (Fin d) ℝ := jacobianMatrix (gradient Ψ) θ
  have hM_symm : M.IsHermitian := by
    have hsym := (h.contDiffAt_psi hθ).isSelfAdjoint_hessianOperator.isSymmetric
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, M, jacobianMatrix_apply]
    have hij := hsym (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ i)
    rw [← TauCeti.fderiv_gradient] at hij
    simpa [EuclideanSpace.basisFun_apply, PiLp.inner_apply, Pi.single_apply] using hij.symm
  have hM_posDef : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM_symm fun x hx ↦ ?_
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hv : v ≠ 0 := by
      intro hv0; apply hx; ext i
      simpa [v] using congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) hv0
    have hdot : star x ⬝ᵥ M *ᵥ x = ⟪v, fderiv ℝ (gradient Ψ) θ v⟫_ℝ := by
      have h1 := Matrix.inner_toEuclideanCLM M v v
      rw [toEuclideanCLM_jacobianMatrix] at h1; simpa [v] using h1.symm
    rw [hdot, real_inner_comm]
    exact lt_of_lt_of_le (mul_pos hK (sq_pos_of_pos (norm_pos_iff.mpr hv)))
      (h.hessian_coercive hθ v)
  rw [← toEuclideanCLM_jacobianMatrix (gradient Ψ) θ, Matrix.det_toEuclideanCLM]
  exact hM_posDef.det_pos

/-- The determinant of `∇²Ψ*(x)` equals the reciprocal of the determinant of `∇²Ψ(∇Ψ*(x))`. -/
theorem det_hessianStar_eq_inv (h : IsMirrorMap Ω Ψ ΨStar K) (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (gradient ΨStar) x).det =
      ((fderiv ℝ (gradient Ψ) (gradient ΨStar x)).det)⁻¹ := by
  have hmul : (fderiv ℝ (gradient Ψ) (gradient ΨStar x)).det *
      (fderiv ℝ (gradient ΨStar) x).det = 1 := by
    have hd := congrArg ContinuousLinearMap.det (h.hessian_comp_hessianStar x)
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at hd
    exact hd
  exact eq_inv_of_mul_eq_one_right hmul

/-- The conjugate Hessian `∇²Ψ*(x)` has strictly positive determinant everywhere on `ℝ^d`. -/
theorem det_hessianStar_pos (h : IsMirrorMap Ω Ψ ΨStar K) (x : EuclideanSpace ℝ (Fin d)) :
    0 < (fderiv ℝ (gradient ΨStar) x).det := by
  rw [h.det_hessianStar_eq_inv x]
  exact inv_pos.mpr (h.det_hessian_pos (h.2.2.2.2.2.2.2 x).1)

/-- Pushing any measure on `ℝ^d` forward along `∇Ψ*` concentrates full mass on `interior Ω`. -/
theorem map_gradient_psiStar_compl_interior_eq_zero (h : IsMirrorMap Ω Ψ ΨStar K)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    (μ.map (gradient ΨStar)) (interior Ω)ᶜ = 0 := by
  rw [Measure.map_apply (TauCeti.measurable_gradient ΨStar) isOpen_interior.measurableSet.compl]
  have hemp : gradient ΨStar ⁻¹' (interior Ω)ᶜ = ∅ := by ext x; simp [(h.2.2.2.2.2.2.2 x).1]
  simp [hemp]

/-- Pushing forward along `∇Ψ*` and then along `∇Ψ` recovers the original measure on `ℝ^d`. -/
theorem map_gradient_psi_map_gradient_psiStar (h : IsMirrorMap Ω Ψ ΨStar K)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    (μ.map (gradient ΨStar)).map (gradient Ψ) = μ := by
  rw [Measure.map_map (TauCeti.measurable_gradient Ψ) (TauCeti.measurable_gradient ΨStar)]
  have hfun : gradient Ψ ∘ gradient ΨStar = id := funext fun x ↦ (h.2.2.2.2.2.2.2 x).2
  rw [hfun, Measure.map_id]

/-- KL divergence invariance under the mirror map `∇Ψ`: for finite measures `μ, π` supported on
`interior Ω`, `klDiv (μ.map (∇Ψ)) (π.map (∇Ψ)) = klDiv μ π`. -/
theorem klDiv_map_eq (h : IsMirrorMap Ω Ψ ΨStar K)
    {μ π : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure π]
    (hμ : μ (interior Ω)ᶜ = 0) (hπ : π (interior Ω)ᶜ = 0) :
    klDiv (μ.map (gradient Ψ)) (π.map (gradient Ψ)) = klDiv μ π := by
  have hmeasΨ := TauCeti.measurable_gradient Ψ
  have hmeasΨs := TauCeti.measurable_gradient ΨStar
  have hinv : ∀ {ν : Measure (EuclideanSpace ℝ (Fin d))}, ν (interior Ω)ᶜ = 0 →
      (ν.map (gradient Ψ)).map (gradient ΨStar) = ν := fun {ν} hν ↦ by
    rw [Measure.map_map hmeasΨs hmeasΨ]
    have hae : (gradient ΨStar ∘ gradient Ψ) =ᵐ[ν] id := by
      filter_upwards [ae_iff.mpr hν] with θ hθ; exact h.2.2.2.2.2.2.1 θ (by simpa using hθ)
    rw [Measure.map_congr hae, Measure.map_id]
  have : IsFiniteMeasure (μ.map (gradient Ψ)) := Measure.isFiniteMeasure_map μ (gradient Ψ)
  have : IsFiniteMeasure (π.map (gradient Ψ)) := Measure.isFiniteMeasure_map π (gradient Ψ)
  refine le_antisymm (klDiv_map_le μ π hmeasΨ) ?_
  calc klDiv μ π
      = klDiv ((μ.map (gradient Ψ)).map (gradient ΨStar))
          ((π.map (gradient Ψ)).map (gradient ΨStar)) := by rw [hinv hμ, hinv hπ]
    _ ≤ klDiv (μ.map (gradient Ψ)) (π.map (gradient Ψ)) :=
        klDiv_map_le (μ.map (gradient Ψ)) (π.map (gradient Ψ)) hmeasΨs

end IsMirrorMap

end MirrorMap

end Papers.arxiv_2206_09709

end
