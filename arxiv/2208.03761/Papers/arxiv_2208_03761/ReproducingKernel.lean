module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronaldas Paulius Lencevičius, "An Empirical
   Analysis of the Laplace and Neural Tangent Kernels", arXiv:2208.03761 (v2),
   https://arxiv.org/abs/2208.03761. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.Analysis.PositiveDefinite.MercerSequence
public import PaperLib.Analysis.PositiveDefinite.MercerTrace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Spectrum

import PaperLib.Analysis.IntegralEquation.Compact
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Reproducing Kernel Hilbert Spaces, Mercer Representation, and Representer Theory

This module formalizes the reproducing kernel Hilbert space (RKHS) theory of
R. P. Lencevičius, *An Empirical Analysis of the Laplace and Neural Tangent Kernels*,
arXiv:2208.03761v2 (Chapter 3 and Section 4.3), under standard Lean axioms.

## Main declarations

* **Reproducing Kernels and Moore–Aronszajn Theorem**:
  - `Papers.«arxiv-2208.03761».scalarReproducingKernel`,
    `Papers.«arxiv-2208.03761».scalarKernelSection`: scalar reproducing kernel
    $k(\mathbf{x}, \mathbf{z})$ and feature section $k(\cdot, \mathbf{x}) \in \mathcal{H}_k$.
  - `Papers.«arxiv-2208.03761».scalarKernelSection_apply`,
    `Papers.«arxiv-2208.03761».inner_scalarKernelSection`,
    `Papers.«arxiv-2208.03761».inner_scalarKernelSection_self`,
    `Papers.«arxiv-2208.03761».scalarReproducingKernel_symm`,
    `Papers.«arxiv-2208.03761».posSemidef_scalarReproducingKernel`: evaluation, reproducing
    property $\langle f, k(\cdot, \mathbf{x}) \rangle_{\mathcal{H}_k} = f(\mathbf{x})$, symmetry,
    and positive semidefiniteness.
  - `Papers.«arxiv-2208.03761».mooreAronszajn_exists_rkhs`,
    `Papers.«arxiv-2208.03761».mooreAronszajn_unique_rkhs`,
    `Papers.«arxiv-2208.03761».mooreAronszajn_function_set_and_norm_eq`: Moore–Aronszajn existence
    and uniqueness theorem for scalar reproducing kernel Hilbert spaces.
  - `Papers.«arxiv-2208.03761».kernelFiniteSum`,
    `Papers.«arxiv-2208.03761».preHilbertSubmodule`,
    `Papers.«arxiv-2208.03761».inner_kernelFiniteSum`,
    `Papers.«arxiv-2208.03761».norm_sq_kernelFiniteSum`,
    `Papers.«arxiv-2208.03761».norm_sq_kernelFiniteSum_eq_dotProduct`,
    `Papers.«arxiv-2208.03761».topologicalClosure_preHilbertSubmodule`: pre-Hilbert space
    $\mathcal{H}_0 = \mathrm{span}\{k(\cdot, \mathbf{x}) : \mathbf{x} \in \mathcal{X}\}$,
    bilinear inner product and Gram quadratic norm formulas, and density $\overline{\mathcal{H}_0}
    = \mathcal{H}_k$.
* **Mercer Representation**:
  - `Papers.«arxiv-2208.03761».mercerIntegralOperator`,
    `Papers.«arxiv-2208.03761».isCompactOperator_mercerIntegralOperator`,
    `Papers.«arxiv-2208.03761».isSelfAdjoint_mercerIntegralOperator`,
    `Papers.«arxiv-2208.03761».isPositive_mercerIntegralOperator`,
    `Papers.«arxiv-2208.03761».mercerIntegralOperator_spectral_expansion`: integral operator
    $T_k : L^2(\mathcal{X}, \mu) \to L^2(\mathcal{X}, \mu)$ and its Hilbert–Schmidt spectral
    decomposition.
  - `Papers.«arxiv-2208.03761».mercerSeriesEval`,
    `Papers.«arxiv-2208.03761».summable_abs_mercerSeriesEval`,
    `Papers.«arxiv-2208.03761».posSemidef_of_mercer_series`: absolute convergence and positive
    semidefiniteness of general Mercer series expansions.
  - `Papers.«arxiv-2208.03761».mercer_theorem`,
    `Papers.«arxiv-2208.03761».mercer_rkhs_representation`: Mercer's theorem (pointwise, absolute,
    and uniform series expansion $k(\mathbf{x}, \mathbf{z}) = \sum_{i \in I} \lambda_i
    \phi_i(\mathbf{x}) \phi_i(\mathbf{z})$) and the Mercer representation of $\mathcal{H}_k$ with
    orthonormal basis $(\sqrt{\lambda_i}\phi_i)_{i \in I}$.
* **Representer Theorem, Kernel Ridge Regression, and GP Equivalence**:
  - `Papers.«arxiv-2208.03761».ermObjective`,
    `Papers.«arxiv-2208.03761».ermObjective_sampleProj_le`,
    `Papers.«arxiv-2208.03761».representer_theorem_minimizer`: regularized empirical risk
    minimization and the finite-sample representer theorem.
  - `Papers.«arxiv-2208.03761».scalarKrrObjective`,
    `Papers.«arxiv-2208.03761».kernelGramMatrix`,
    `Papers.«arxiv-2208.03761».krrAlpha`,
    `Papers.«arxiv-2208.03761».krrSolution`,
    `Papers.«arxiv-2208.03761».krr_unique_minimizer_eq_krrSolution`: closed-form kernel ridge
    regression solution $K_{\mathbf{x} X}(K_{XX} + n\lambda I_n)^{-1}\mathbf{y}$.
  - `Papers.«arxiv-2208.03761».gpPosteriorMeanPredictor`,
    `Papers.«arxiv-2208.03761».gpPosteriorMeanPredictor_eq_krrSolution_of_eq`,
    `Papers.«arxiv-2208.03761».gpPosteriorMeanPredictor_eq_krr_minimizer`: equivalence of the
    Gaussian process posterior mean and kernel ridge regression when $\sigma^2 = n\lambda$.
* **RKHS Subset Inclusion**:
  - `Papers.«arxiv-2208.03761».rkhs_subset_inclusion_iff_exists_posSemidef`,
    `Papers.«arxiv-2208.03761».rkhs_function_subset_iff_exists_posSemidef`: Aronszajn's subset
    inclusion criterion $\mathcal{H}_{k_1} \subseteq \mathcal{H}_{k_2} \iff \exists B,\,
    B^2 k_2 - k_1 \succeq 0$.

## Source correspondence

* `thesis.tex`:
  - Chapter 3, Section 3.1 (`\label{sec:reproducingkernels}`, lines 490–544):
    Definition 3.1.2, Theorem 3.1.1 (`\label{thm:moorearon}`), and Equations (3.2)–(3.5)
    (`\label{eq:fullRKHS}`).
  - Chapter 3, Section 3.2 (lines 545–581):
    Equations (3.6)–(3.7), Theorem 3.2.1 (`\label{thm:mercer}`), and Theorem 3.2.2
    (`\label{thm:mercerrepresentation}`, `\label{eq:mercerRKHS}`).
  - Chapter 3, Section 3.3 (lines 582–620):
    Theorem 3.3.1 (`\label{thm:represent}`, `\label{eq:minimizer}`), Equations (3.13)–(3.15),
    and Proposition 1 (lines 615–617).
  - Chapter 4, Section 4.3 (`\label{sec:inclusion}`, lines 725–731):
    Theorem 4.3.1 (`\label{thm:subset}`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Submodule Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2208_03761

/-! ### Section 3.1: Reproducing Kernels and Moore–Aronszajn Theorem -/

section ReproducingKernels

variable {X : Type*}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Scalar reproducing kernel $k(\mathbf{x}, \mathbf{z}) \in \mathbb{R}$ of a real scalar
reproducing kernel Hilbert space `H` on `X`, defined by evaluating the operator-valued kernel
`RKHS.kernel H x z : ℝ →L[ℝ] ℝ` at `1`. -/
def scalarReproducingKernel (x z : X) : ℝ :=
  RKHS.kernel H x z 1

/-- Definitional formula for `scalarReproducingKernel`. -/
theorem scalarReproducingKernel_def (x z : X) :
    scalarReproducingKernel H x z = RKHS.kernel H x z 1 := by rfl

/-- Evaluation of `RKHS.kernel H x z` at `1` equals `scalarReproducingKernel H x z`. -/
theorem kernel_apply_one_eq_scalarReproducingKernel (x z : X) :
    RKHS.kernel H x z 1 = scalarReproducingKernel H x z := by rfl

/-- Canonical reproducing kernel section $k(\cdot, \mathbf{x}) \in \mathcal{H}_k$ centered at
`x : X`. -/
def scalarKernelSection (x : X) : H :=
  RKHS.kerFun H x 1

/-- Definitional formula for `scalarKernelSection`. -/
theorem scalarKernelSection_def (x : X) :
    scalarKernelSection H x = RKHS.kerFun H x 1 := by rfl

/-- In any real scalar RKHS, the operator-valued kernel `RKHS.kernel H x z : ℝ →L[ℝ] ℝ` is
scalar multiplication by `scalarReproducingKernel H x z`. -/
theorem isScalarIdKernel_scalarReproducingKernel :
    RKHS.IsScalarIdKernel H (scalarReproducingKernel H) := by
  rw [RKHS.isScalarIdKernel_iff]
  intro x z
  ext
  simp [scalarReproducingKernel_def]

/-- Action of `RKHS.kerFun H x` on `v : ℝ` in terms of `scalarKernelSection H x`. -/
theorem kerFun_eq_smul_scalarKernelSection (x : X) (v : ℝ) :
    RKHS.kerFun H x v = v • scalarKernelSection H x := by
  rw [scalarKernelSection_def, ← map_smul, smul_eq_mul, mul_one]

/-- Pointwise evaluation of a kernel section: $k(\cdot, \mathbf{z})(\mathbf{x}) =
k(\mathbf{x}, \mathbf{z})$. -/
@[simp, grind =]
theorem scalarKernelSection_apply (x z : X) :
    scalarKernelSection H z x = scalarReproducingKernel H x z :=
  RKHS.kerFun_apply H z 1 x

/-- **Reproducing property** (right): $\langle f, k(\cdot, \mathbf{x}) \rangle_{\mathcal{H}_k} =
f(\mathbf{x})$ for all $f \in \mathcal{H}_k$ and $\mathbf{x} \in \mathcal{X}$. -/
@[simp, grind =]
theorem inner_scalarKernelSection (f : H) (x : X) :
    ⟪f, scalarKernelSection H x⟫_ℝ = f x := by
  rw [scalarKernelSection_def, RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]

/-- **Reproducing property** (left): $\langle k(\cdot, \mathbf{x}), f \rangle_{\mathcal{H}_k} =
f(\mathbf{x})$ for all $f \in \mathcal{H}_k$ and $\mathbf{x} \in \mathcal{X}$. -/
@[simp, grind =]
theorem scalarKernelSection_inner (x : X) (f : H) :
    ⟪scalarKernelSection H x, f⟫_ℝ = f x := by
  rw [real_inner_comm, inner_scalarKernelSection]

/-- Inner product of two kernel sections:
$\langle k(\cdot, \mathbf{x}), k(\cdot, \mathbf{z}) \rangle_{\mathcal{H}_k} =
k(\mathbf{z}, \mathbf{x})$. -/
theorem inner_scalarKernelSection_self (x z : X) :
    ⟪scalarKernelSection H x, scalarKernelSection H z⟫_ℝ = scalarReproducingKernel H z x := by
  rw [inner_scalarKernelSection, scalarKernelSection_apply]

/-- Symmetry of the scalar reproducing kernel:
$k(\mathbf{x}, \mathbf{z}) = k(\mathbf{z}, \mathbf{x})$. -/
theorem scalarReproducingKernel_symm (x z : X) :
    scalarReproducingKernel H x z = scalarReproducingKernel H z x :=
  (isScalarIdKernel_scalarReproducingKernel H).symm x z

/-- Inner product of two kernel sections in symmetric order:
$\langle k(\cdot, \mathbf{x}), k(\cdot, \mathbf{z}) \rangle_{\mathcal{H}_k} =
k(\mathbf{x}, \mathbf{z})$. -/
theorem inner_scalarKernelSection_eq (x z : X) :
    ⟪scalarKernelSection H x, scalarKernelSection H z⟫_ℝ = scalarReproducingKernel H x z := by
  rw [inner_scalarKernelSection_self, scalarReproducingKernel_symm]

/-- Squared norm of a kernel section: $\|k(\cdot, \mathbf{x})\|_{\mathcal{H}_k}^2 =
k(\mathbf{x}, \mathbf{x})$. -/
@[simp, grind =]
theorem norm_scalarKernelSection_sq (x : X) :
    ‖scalarKernelSection H x‖ ^ 2 = scalarReproducingKernel H x x := by
  rw [← real_inner_self_eq_norm_sq, inner_scalarKernelSection_self]

/-- Nonnegativity of the diagonal of a scalar reproducing kernel:
$0 \le k(\mathbf{x}, \mathbf{x})$. -/
theorem scalarReproducingKernel_diag_nonneg (x : X) :
    0 ≤ scalarReproducingKernel H x x := by
  rw [← norm_scalarKernelSection_sq]
  exact sq_nonneg _

/-- The scalar reproducing kernel of any real scalar RKHS is positive semidefinite. -/
theorem posSemidef_scalarReproducingKernel :
    Matrix.PosSemidef (scalarReproducingKernel H) :=
  (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := H) (fun _ _ ↦ rfl)).1

/-- Pointwise Cauchy–Schwarz evaluation bound in a scalar RKHS:
$|f(\mathbf{x})| \le \sqrt{k(\mathbf{x}, \mathbf{x})} \, \|f\|_{\mathcal{H}_k}$. -/
theorem abs_apply_le_sqrt_scalarReproducingKernel_mul_norm (f : H) (x : X) :
    |f x| ≤ Real.sqrt (scalarReproducingKernel H x x) * ‖f‖ := by
  simpa only [Real.norm_eq_abs] using
    (isScalarIdKernel_scalarReproducingKernel H).norm_apply_le f x

end ReproducingKernels

section MooreAronszajn

universe u
variable {X : Type u}

/-- **Moore–Aronszajn Theorem (Existence)**: for any positive semidefinite kernel
$k : \mathcal{X} \times \mathcal{X} \to \mathbb{R}$, there exists a complete real reproducing
kernel Hilbert space $\mathcal{H}_k$ on $\mathcal{X}$ whose reproducing kernel is $k$. -/
theorem mooreAronszajn_exists_rkhs {k : X → X → ℝ} (hk : Matrix.PosSemidef k) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H X ℝ),
      ∀ x z : X, scalarReproducingKernel H x z = k x z := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
  refine ⟨RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator k),
    inferInstance, inferInstance, inferInstance, inferInstance, fun x z ↦ ?_⟩
  rw [scalarReproducingKernel_def, RKHS.OfKernel.kernel_ofKernel]
  simp

private lemma kernel_eq_of_scalarReproducingKernel_eq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [RKHS ℝ H₁ X ℝ] [RKHS ℝ H₂ X ℝ]
    (hker : ∀ x z : X, scalarReproducingKernel H₁ x z = scalarReproducingKernel H₂ x z) :
    RKHS.kernel H₁ = RKHS.kernel H₂ := by
  ext x z
  exact hker x z

/-- **Moore–Aronszajn Theorem (Uniqueness up to unique function-preserving linear isometry)**:
any two real scalar reproducing kernel Hilbert spaces `H₁` and `H₂` on `X` with the same
reproducing kernel admit a unique function-preserving linear isometric equivalence
`U : H₁ ≃ₗᵢ[ℝ] H₂` satisfying `∀ f x, U f x = f x`. -/
theorem mooreAronszajn_unique_rkhs
    (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [RKHS ℝ H₁ X ℝ] [RKHS ℝ H₂ X ℝ]
    (hker : ∀ x z : X, scalarReproducingKernel H₁ x z = scalarReproducingKernel H₂ x z) :
    ∃! U : H₁ ≃ₗᵢ[ℝ] H₂, ∀ (f : H₁) (x : X), U f x = f x := by
  have hK : RKHS.kernel H₁ = RKHS.kernel H₂ := kernel_eq_of_scalarReproducingKernel_eq hker
  refine ⟨RKHS.equiv hK, fun f x ↦ congrFun (RKHS.coe_equiv hK f) x, fun U hU ↦ ?_⟩
  ext f x
  rw [hU f x, congrFun (RKHS.coe_equiv hK f) x]

/-- **Moore–Aronszajn Theorem (Equality of underlying function spaces and norms)**:
if two real scalar reproducing kernel Hilbert spaces `H₁` and `H₂` on `X` have the same
reproducing kernel, then they represent the exact same set of functions `X → ℝ` and assign
identical norms to every common function. -/
theorem mooreAronszajn_function_set_and_norm_eq
    (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [RKHS ℝ H₁ X ℝ] [RKHS ℝ H₂ X ℝ]
    (hker : ∀ x z : X, scalarReproducingKernel H₁ x z = scalarReproducingKernel H₂ x z) :
    {f : X → ℝ | ∃ h₁ : H₁, ⇑h₁ = f} = {f : X → ℝ | ∃ h₂ : H₂, ⇑h₂ = f} ∧
      ∀ (h₁ : H₁) (h₂ : H₂), ⇑h₁ = ⇑h₂ → ‖h₁‖ = ‖h₂‖ := by
  have hK : RKHS.kernel H₁ = RKHS.kernel H₂ := kernel_eq_of_scalarReproducingKernel_eq hker
  let U : H₁ ≃ₗᵢ[ℝ] H₂ := RKHS.equiv hK
  refine ⟨?_, fun h₁ h₂ h12 ↦ ?_⟩
  · ext f
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨h₁, hh₁⟩ ↦ ⟨U h₁, (RKHS.coe_equiv hK h₁).trans hh₁⟩,
      fun ⟨h₂, hh₂⟩ ↦ ⟨U.symm h₂, ?_⟩⟩
    ext x
    have hU := congrFun (RKHS.coe_equiv hK (U.symm h₂)) x
    rw [U.apply_symm_apply] at hU
    exact hU.symm.trans (congrFun hh₂ x)
  · have hU : U h₁ = h₂ := RKHS.ext fun x ↦ by
      rw [congrFun (RKHS.coe_equiv hK h₁) x, congrFun h12 x]
    rw [← hU, U.norm_map]

end MooreAronszajn

section PreHilbertSpace

variable {X : Type*}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Finite linear combination of kernel sections
$f(\cdot) = \sum_{i=1}^n c_i k(\cdot, \mathbf{x}_i) \in \mathcal{H}_k$. -/
def kernelFiniteSum {n : Type*} [Fintype n] (c : n → ℝ) (x : n → X) : H :=
  ∑ i : n, c i • scalarKernelSection H (x i)

/-- Definitional formula for `kernelFiniteSum`. -/
theorem kernelFiniteSum_def {n : Type*} [Fintype n] (c : n → ℝ) (x : n → X) :
    kernelFiniteSum H c x = ∑ i : n, c i • scalarKernelSection H (x i) := by rfl

/-- Pointwise evaluation of a finite kernel linear combination:
$(\sum_{i=1}^n c_i k(\cdot, \mathbf{x}_i))(\mathbf{z}) =
\sum_{i=1}^n c_i k(\mathbf{z}, \mathbf{x}_i)$. -/
@[simp, grind =]
theorem kernelFiniteSum_apply {n : Type*} [Fintype n] (c : n → ℝ) (x : n → X) (z : X) :
    kernelFiniteSum H c x z = ∑ i : n, c i * scalarReproducingKernel H z (x i) := by
  rw [← RKHS.eval_apply (H := H) z, kernelFiniteSum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, RKHS.eval_apply, scalarKernelSection_apply, smul_eq_mul]

/-- The pre-Hilbert subspace
$\mathcal{H}_0 := \mathrm{span}\{k(\cdot, \mathbf{x}) : \mathbf{x} \in \mathcal{X}\}
\subseteq \mathcal{H}_k$. -/
def preHilbertSubmodule : Submodule ℝ H :=
  Submodule.span ℝ (Set.range (scalarKernelSection H))

/-- Definitional formula for `preHilbertSubmodule`. -/
theorem preHilbertSubmodule_def :
    preHilbertSubmodule H = Submodule.span ℝ (Set.range (scalarKernelSection H)) := by rfl

/-- Every kernel section $k(\cdot, \mathbf{x})$ belongs to $\mathcal{H}_0$. -/
theorem scalarKernelSection_mem_preHilbertSubmodule (x : X) :
    scalarKernelSection H x ∈ preHilbertSubmodule H :=
  Submodule.subset_span ⟨x, rfl⟩

/-- Every finite kernel linear combination $\sum_{i=1}^n c_i k(\cdot, \mathbf{x}_i)$ belongs to
$\mathcal{H}_0$. -/
theorem kernelFiniteSum_mem_preHilbertSubmodule {n : Type*} [Fintype n]
    (c : n → ℝ) (x : n → X) :
    kernelFiniteSum H c x ∈ preHilbertSubmodule H :=
  Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (scalarKernelSection_mem_preHilbertSubmodule H (x i))

/-- **Pre-Hilbert inner product formula** (Equation (3.3)): for
$f = \sum_{i=1}^n a_i k(\cdot, \mathbf{x}_i)$ and $g = \sum_{j=1}^m b_j k(\cdot, \mathbf{z}_j)$,
$\langle f, g \rangle_{\mathcal{H}_k} = \sum_{i=1}^n \sum_{j=1}^m a_i b_j
k(\mathbf{x}_i, \mathbf{z}_j)$. -/
theorem inner_kernelFiniteSum {n m : Type*} [Fintype n] [Fintype m]
    (a : n → ℝ) (x : n → X) (b : m → ℝ) (z : m → X) :
    ⟪kernelFiniteSum H a x, kernelFiniteSum H b z⟫_ℝ =
      ∑ i : n, ∑ j : m, a i * b j * scalarReproducingKernel H (x i) (z j) := by
  rw [kernelFiniteSum_def, kernelFiniteSum_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, inner_scalarKernelSection_eq, mul_assoc]

/-- **Pre-Hilbert squared norm formula** (Equation (3.4), double-sum form):
$\|\sum_{i=1}^n a_i k(\cdot, \mathbf{x}_i)\|_{\mathcal{H}_k}^2 =
\sum_{i=1}^n \sum_{j=1}^n a_i a_j k(\mathbf{x}_i, \mathbf{x}_j)$. -/
theorem norm_sq_kernelFiniteSum {n : Type*} [Fintype n] (a : n → ℝ) (x : n → X) :
    ‖kernelFiniteSum H a x‖ ^ 2 =
      ∑ i : n, ∑ j : n, a i * a j * scalarReproducingKernel H (x i) (x j) := by
  rw [← real_inner_self_eq_norm_sq, inner_kernelFiniteSum]

/-- **Pre-Hilbert squared norm formula** (Equation (3.4), quadratic-form $\mathbf{a}^\top K
\mathbf{a}$ form):
$\|\sum_{i=1}^n a_i k(\cdot, \mathbf{x}_i)\|_{\mathcal{H}_k}^2 = \mathbf{a}^\top K \mathbf{a}$. -/
theorem norm_sq_kernelFiniteSum_eq_dotProduct {n : Type*} [Fintype n]
    (a : n → ℝ) (x : n → X) :
    ‖kernelFiniteSum H a x‖ ^ 2 =
      dotProduct a ((Matrix.of fun i j ↦ scalarReproducingKernel H (x i) (x j)) *ᵥ a) := by
  rw [norm_sq_kernelFiniteSum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.of_apply]
  ring

/-- **Density of the pre-Hilbert space $\mathcal{H}_0$ in $\mathcal{H}_k$** (Equation (3.5)):
the topological closure of $\mathcal{H}_0 = \mathrm{span}\{k(\cdot, \mathbf{x}) :
\mathbf{x} \in \mathcal{X}\}$ in $\mathcal{H}_k$ is the entire space $\mathcal{H}_k$. -/
theorem topologicalClosure_preHilbertSubmodule :
    (preHilbertSubmodule H).topologicalClosure = ⊤ := by
  have hspan :
      Submodule.span ℝ {y : H | ∃ (x : X) (v : ℝ), RKHS.kerFun H x v = y} =
        preHilbertSubmodule H := by
    rw [preHilbertSubmodule_def]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro y ⟨x, v, rfl⟩
      rw [kerFun_eq_smul_scalarKernelSection]
      exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro y ⟨x, rfl⟩
      exact Submodule.subset_span ⟨x, 1, rfl⟩
  rw [← hspan]
  exact RKHS.kerFun_dense H

end PreHilbertSpace

/-! ### Section 3.2: Mercer Representation -/

section MercerOperator

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Integral operator $T_k : L^2(\mathcal{X}, \mu) \to L^2(\mathcal{X}, \mu)$ associated to a
continuous kernel $K \in C(\mathcal{X} \times \mathcal{X}, \mathbb{R})$ and finite Borel measure
$\mu$ (Equation (3.6)): $(T_k f)(\mathbf{z}) = \int_{\mathcal{X}} K(\mathbf{z}, \mathbf{x})
f(\mathbf{x})\,d\mu(\mathbf{x})$. -/
def mercerIntegralOperator (μ : Measure X) [IsFiniteMeasure μ] (K : C(X × X, ℝ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)

/-- Definitional formula for `mercerIntegralOperator`. -/
theorem mercerIntegralOperator_def (μ : Measure X) [IsFiniteMeasure μ] (K : C(X × X, ℝ)) :
    mercerIntegralOperator μ K = hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) := by rfl

/-- Almost-everywhere integral action of `mercerIntegralOperator`. -/
theorem coeFn_mercerIntegralOperator (μ : Measure X) [IsFiniteMeasure μ] (K : C(X × X, ℝ))
    (f : Lp ℝ 2 μ) :
    mercerIntegralOperator μ K f =ᵐ[μ] fun z : X ↦ ∫ x : X, K (z, x) * f x ∂μ := by
  rw [mercerIntegralOperator_def]
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) f,
    Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))] with z hz hKz
  rw [hz]
  refine integral_congr_ae ?_
  filter_upwards [hKz] with x hx
  rw [hx]

/-- `mercerIntegralOperator μ K` is a compact operator on $L^2(\mathcal{X}, \mu)$. -/
theorem isCompactOperator_mercerIntegralOperator (μ : Measure X) [IsFiniteMeasure μ]
    (K : C(X × X, ℝ)) :
    IsCompactOperator (mercerIntegralOperator μ K) :=
  isCompactOperator_hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)

/-- When $K$ is symmetric ($K(\mathbf{x}, \mathbf{z}) = K(\mathbf{z}, \mathbf{x})$),
`mercerIntegralOperator μ K` is self-adjoint on $L^2(\mathcal{X}, \mu)$. -/
theorem isSelfAdjoint_mercerIntegralOperator (μ : Measure X) [IsFiniteMeasure μ]
    {K : C(X × X, ℝ)} (hK_symm : ∀ x z : X, K (x, z) = K (z, x)) :
    IsSelfAdjoint (mercerIntegralOperator μ K) := by
  refine isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq
    (adjointKernelL2_eq_iff.2 ?_)
  filter_upwards [K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ),
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
      (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))] with p hp hpswap
  change starRingEnd ℝ ((K.toLp 2 (μ.prod μ) ℝ) p.swap) = (K.toLp 2 (μ.prod μ) ℝ) p
  have hpswap' : (K.toLp 2 (μ.prod μ) ℝ) p.swap = K p.swap := hpswap
  rw [hpswap', hp, conj_trivial, Prod.swap, hK_symm]

/-- When $K$ is positive semidefinite, `mercerIntegralOperator μ K` is a positive operator on
$L^2(\mathcal{X}, \mu)$. -/
theorem isPositive_mercerIntegralOperator (μ : Measure X) [IsFiniteMeasure μ]
    {K : C(X × X, ℝ)} (hK : Matrix.PosSemidef (fun x z : X ↦ K (x, z))) :
    (mercerIntegralOperator μ K).IsPositive :=
  isPositive_hilbertSchmidtIntegralCLM_of_posSemidef fun _ x ↦ hK.submatrix x

/-- On a compact metric space with a finite open-positive Borel measure $\mu$, a continuous
symmetric kernel $K$ is positive semidefinite if and only if `mercerIntegralOperator μ K` is a
positive operator on $L^2(\mathcal{X}, \mu)$. -/
theorem posSemidef_iff_isPositive_mercerIntegralOperator (μ : Measure X) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)} (hK_symm : ∀ x z : X, K (x, z) = K (z, x)) :
    Matrix.PosSemidef (fun x z : X ↦ K (x, z)) ↔ (mercerIntegralOperator μ K).IsPositive := by
  rw [mercerIntegralOperator_def,
    ← forall_posSemidef_iff_isPositive_hilbertSchmidtIntegralCLM hK_symm]
  refine ⟨fun hK m x ↦ hK.submatrix x, fun hfin ↦ ?_⟩
  refine TauCeti.posSemidef_of_support_posSemidef (fun x z : X ↦ K (x, z))
    (Matrix.IsHermitian.ext fun x z ↦ hK_symm z x) fun c ↦ ?_
  let e : c.support ≃ Fin (Fintype.card c.support) := Fintype.equivFin c.support
  exact (Matrix.posSemidef_submatrix_equiv e.symm).mp
    (hfin (Fintype.card c.support) (fun i ↦ (e.symm i : X)))

/-- **Spectral expansion of the Mercer integral operator $T_k$** (Equation (3.7)):
for a continuous positive semidefinite kernel $K \in C(\mathcal{X} \times \mathcal{X}, \mathbb{R})$
on a compact metric space with finite open-positive Borel measure $\mu$, there exist a Hilbert
basis `e : HilbertBasis s ℝ (Lp ℝ 2 μ)` and nonnegative summable eigenvalues `lam : s → ℝ`
with trace $\sum_{i \in s} \lambda_i = \int_{\mathcal{X}} K(\mathbf{x}, \mathbf{x})\,d\mu$ such
that for every $f \in L^2(\mathcal{X}, \mu)$,
$T_k f = \sum_{i \in s} \lambda_i \langle e_i, f \rangle_{L^2} e_i =
\sum_{\lambda_i > 0} \lambda_i \langle e_i, f \rangle_{L^2} e_i$. -/
theorem mercerIntegralOperator_spectral_expansion (μ : Measure X) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK : Matrix.PosSemidef (fun x z : X ↦ K (x, z))) :
    ∃ (s : Set (Lp ℝ 2 μ)) (e : HilbertBasis s ℝ (Lp ℝ 2 μ)) (lam : s → ℝ),
      (∀ i : s, 0 ≤ lam i) ∧
      (∀ i : s, mercerIntegralOperator μ K (e i) = lam i • e i) ∧
      Summable lam ∧
      (∑' i : s, lam i = ∫ x : X, K (x, x) ∂μ) ∧
      (∀ f : Lp ℝ 2 μ,
        HasSum (fun i : s ↦ (lam i * ⟪e i, f⟫_ℝ) • e i) (mercerIntegralOperator μ K f)) ∧
      (∀ f : Lp ℝ 2 μ,
        HasSum (fun i : {i : s // 0 < lam i} ↦ (lam i.1 * ⟪e i.1, f⟫_ℝ) • e i.1)
          (mercerIntegralOperator μ K f)) := by
  set T_K := mercerIntegralOperator μ K
  have hTK_pos : T_K.IsPositive := isPositive_mercerIntegralOperator μ hK
  have hTK_comp : IsCompactOperator T_K := isCompactOperator_mercerIntegralOperator μ K
  obtain ⟨s, e, lam, he_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hTK_comp hTK_pos.isSymmetric
  have hTe (i : s) : T_K (e i) = lam i • e i := by rw [he_coe]; exact (hev i).apply_eq_smul
  have hlam_nn (i : s) : 0 ≤ lam i := by
    have hpos := hTK_pos.inner_nonneg_right (e i)
    rwa [hTe, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
      at hpos
  have hTK_fin : T_K.nuclearENorm < ⊤ :=
    nuclearENorm_hilbertSchmidtIntegralCLM_lt_top_of_posSemidef fun _ x ↦ hK.submatrix x
  have hTK_mem : T_K ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      (Lp ℝ 2 μ) (Lp ℝ 2 μ)).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  have hinner_eq : (fun i : s ↦ ⟪e i, T_K (e i)⟫_ℝ) = lam := by
    ext i
    rw [hTe i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
  have hlam_sum : Summable lam := by
    rw [← hinner_eq]
    exact (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hTK_mem e).of_norm
  have htrace : ∑' i : s, lam i = ∫ x : X, K (x, x) ∂μ := by
    rw [← hinner_eq,
      ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hTK_mem e]
    exact operatorTrace_hilbertSchmidtIntegralCLM_eq_integral_diag fun _ x ↦ hK.submatrix x
  have hhasSum (f : Lp ℝ 2 μ) :
      HasSum (fun i : s ↦ (lam i * ⟪e i, f⟫_ℝ) • e i) (T_K f) := by
    simpa only [e.repr_apply_apply, smul_smul] using
      ContinuousLinearMap.hasSum_smul_repr_of_apply_eq_smul T_K e lam hTe f
  refine ⟨s, e, lam, hlam_nn, hTe, hlam_sum, htrace, hhasSum, fun f ↦ ?_⟩
  refine (Subtype.val_injective.hasSum_iff (f := fun i : s ↦ (lam i * ⟪e i, f⟫_ℝ) • e i) ?_).mpr
    (hhasSum f)
  intro i hi
  have hnot : ¬ 0 < lam i := fun hpos ↦ hi ⟨⟨i, hpos⟩, rfl⟩
  have hzero : lam i = 0 := le_antisymm (not_lt.mp hnot) (hlam_nn i)
  simp [hzero]

end MercerOperator

section MercerSeries

variable {I X : Type*}

/-- Pointwise evaluation of a Mercer eigenfunction expansion
$f(\mathbf{x}) = \sum_{i \in I} a_i \sqrt{\lambda_i} \phi_i(\mathbf{x})$ for
$a \in \ell^2(I)$ (Equation (3.9)). -/
def mercerSeriesEval (lam : I → ℝ) (φ : I → X → ℝ) (a : lp (fun _ : I ↦ ℝ) 2) (x : X) : ℝ :=
  ∑' i : I, a i * Real.sqrt (lam i) * φ i x

/-- Definitional formula for `mercerSeriesEval`. -/
theorem mercerSeriesEval_def (lam : I → ℝ) (φ : I → X → ℝ)
    (a : lp (fun _ : I ↦ ℝ) 2) (x : X) :
    mercerSeriesEval lam φ a x = ∑' i : I, a i * Real.sqrt (lam i) * φ i x := by rfl

/-- Under nonnegativity $\lambda_i \ge 0$ and pointwise square-summability
$\sum_{i \in I} \lambda_i \phi_i(\mathbf{x})^2 < \infty$, the series
$\sum_{i \in I} a_i \sqrt{\lambda_i} \phi_i(\mathbf{x})$ converges absolutely for every
$a \in \ell^2(I)$ and $\mathbf{x} \in \mathcal{X}$. -/
theorem summable_abs_mercerSeriesEval {lam : I → ℝ} {φ : I → X → ℝ}
    (hlam : ∀ i : I, 0 ≤ lam i)
    (hsum : ∀ x : X, Summable (fun i : I ↦ lam i * (φ i x) ^ 2))
    (a : lp (fun _ : I ↦ ℝ) 2) (x : X) :
    Summable (fun i : I ↦ |a i * Real.sqrt (lam i) * φ i x|) := by
  have ha : Summable (fun i : I ↦ (a i) ^ 2) := by
    simpa [Real.rpow_two] using (lp.memℓp a).summable zero_lt_two
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_)
    ((ha.add (hsum x)).div_const 2)
  have hsq : (Real.sqrt (lam i) * φ i x) ^ 2 = lam i * (φ i x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hlam i)]
  have hamgm : 2 * (|a i| * |Real.sqrt (lam i) * φ i x|) ≤
      (a i) ^ 2 + (Real.sqrt (lam i) * φ i x) ^ 2 := by
    nlinarith [sq_nonneg (|a i| - |Real.sqrt (lam i) * φ i x|), sq_abs (a i),
      sq_abs (Real.sqrt (lam i) * φ i x)]
  rw [mul_assoc, abs_mul, ← hsq]
  linarith

/-- Any kernel $k : \mathcal{X} \times \mathcal{X} \to \mathbb{R}$ admitting a pointwise expansion
$k(\mathbf{x}, \mathbf{z}) = \sum_{i \in I} \lambda_i \phi_i(\mathbf{x}) \phi_i(\mathbf{z})$ with
$\lambda_i \ge 0$ and $\sum_{i \in I} \lambda_i \phi_i(\mathbf{x})^2 < \infty$ is symmetric and
positive semidefinite, with $\ell^2(I)$ feature map
$\mathbf{x} \mapsto (\sqrt{\lambda_i}\phi_i(\mathbf{x}))_{i \in I}$. -/
theorem posSemidef_of_mercer_series {lam : I → ℝ} {φ : I → X → ℝ} {k : X → X → ℝ}
    (hlam : ∀ i : I, 0 ≤ lam i)
    (hsum : ∀ x : X, Summable (fun i : I ↦ lam i * (φ i x) ^ 2))
    (hk : ∀ x z : X, k x z = ∑' i : I, lam i * φ i x * φ i z) :
    Matrix.PosSemidef k := by
  let ψ : X → lp (fun _ : I ↦ ℝ) 2 := fun x ↦
    ⟨fun i ↦ Real.sqrt (lam i) * φ i x, by
      change Memℓp (fun i ↦ Real.sqrt (lam i) * φ i x) 2
      rw [memℓp_gen_iff zero_lt_two]
      refine (hsum x).congr fun i ↦ ?_
      rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, mul_pow,
        Real.sq_sqrt (hlam i)]⟩
  refine TauCeti.posSemidef_of_inner_eq (Φ₀ := ψ) fun x z ↦ ?_
  rw [lp.inner_eq_tsum, hk x z]
  refine tsum_congr fun i ↦ ?_
  dsimp only [ψ]
  rw [RCLike.inner_apply, conj_trivial]
  calc (Real.sqrt (lam i) * φ i z) * (Real.sqrt (lam i) * φ i x)
      = (Real.sqrt (lam i) * Real.sqrt (lam i)) * φ i x * φ i z := by ring
    _ = lam i * φ i x * φ i z := by rw [Real.mul_self_sqrt (hlam i)]

end MercerSeries

section MercerTheorem

universe u v
variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma continuous_rkhs_fun_of_scalarReproducingKernel_eq
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (K : C(X × X, ℝ)) (hK : ∀ x z : X, scalarReproducingKernel H x z = K (x, z)) (f : H) :
    Continuous f := by
  refine RKHS.continuous_of_continuous_kernel ?_ f
  have hfun : (fun p : X × X ↦ RKHS.kernel H p.1 p.2) =
      fun p : X × X ↦ K p • ContinuousLinearMap.id ℝ ℝ := by
    ext p
    have h1 := (RKHS.isScalarIdKernel_iff H (scalarReproducingKernel H)).mp
      (isScalarIdKernel_scalarReproducingKernel H) p.1 p.2
    rw [h1, hK p.1 p.2]
  rw [hfun]
  exact K.continuous.smul continuous_const

private def rkhsToContinuousMapCLM
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (K : C(X × X, ℝ)) (hK : ∀ x z : X, scalarReproducingKernel H x z = K (x, z)) :
    H →L[ℝ] C(X, ℝ) :=
  let diagK : C(X, ℝ) :=
    ⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f, continuous_rkhs_fun_of_scalarReproducingKernel_eq K hK f⟩
      map_add' := fun f g ↦ by ext x; simp
      map_smul' := fun c f ↦ by ext x; simp }
    (Real.sqrt ‖diagK‖)
    fun f ↦ by
      refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))).mpr
        fun x ↦ ?_
      change ‖f x‖ ≤ Real.sqrt ‖diagK‖ * ‖f‖
      rw [Real.norm_eq_abs]
      refine (abs_apply_le_sqrt_scalarReproducingKernel_mul_norm H f x).trans ?_
      rw [hK x x]
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg f)
      exact (le_abs_self (diagK x)).trans (by
        simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm diagK x)

omit [MeasurableSpace X] [BorelSpace X] in
@[simp]
private lemma rkhsToContinuousMapCLM_apply
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (K : C(X × X, ℝ)) (hK : ∀ x z : X, scalarReproducingKernel H x z = K (x, z))
    (f : H) (x : X) :
    rkhsToContinuousMapCLM H K hK f x = f x := rfl

private def rkhsToLpCLM
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : C(X × X, ℝ)) (hK : ∀ x z : X, scalarReproducingKernel H x z = K (x, z)) :
    H →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).comp (rkhsToContinuousMapCLM H K hK)

private lemma rkhsToLpCLM_injective
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (K : C(X × X, ℝ)) (hK : ∀ x z : X, scalarReproducingKernel H x z = K (x, z)) :
    Function.Injective (rkhsToLpCLM H μ K hK) := by
  intro f g hfg
  have hC : rkhsToContinuousMapCLM H K hK f = rkhsToContinuousMapCLM H K hK g :=
    ContinuousMap.toLp_injective μ hfg
  exact RKHS.ext fun x ↦ congrArg (fun φ : C(X, ℝ) ↦ φ x) hC

private lemma adjoint_rkhsToLpCLM_apply
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : C(X × X, ℝ)) (hK : ∀ x z : X, scalarReproducingKernel H x z = K (x, z))
    (u : Lp ℝ 2 μ) (x : X) :
    (rkhsToLpCLM H μ K hK).adjoint u x = ∫ y : X, K (x, y) * u y ∂μ := by
  rw [← scalarKernelSection_inner H x ((rkhsToLpCLM H μ K hK).adjoint u),
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪(ContinuousMap.toLp 2 μ ℝ)
    (rkhsToContinuousMapCLM H K hK (scalarKernelSection H x)), u⟫_ℝ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(rkhsToContinuousMapCLM H K hK (scalarKernelSection H x)).coeFn_toLp
    (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial, rkhsToContinuousMapCLM_apply,
    scalarKernelSection_apply, scalarReproducingKernel_symm, hK x y, mul_comm]

private lemma rkhsToLpCLM_comp_adjoint_eq_mercerIntegralOperator
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : C(X × X, ℝ)) (hK : ∀ x z : X, scalarReproducingKernel H x z = K (x, z))
    (u : Lp ℝ 2 μ) :
    rkhsToLpCLM H μ K hK ((rkhsToLpCLM H μ K hK).adjoint u) = mercerIntegralOperator μ K u := by
  symm
  rw [mercerIntegralOperator_def, hilbertSchmidtIntegralCLM_eq_iff]
  change (fun x ↦ ∫ y, (K.toLp 2 (μ.prod μ) ℝ) (x, y) * u y ∂μ) =ᵐ[μ]
    (ContinuousMap.toLp 2 μ ℝ)
      (rkhsToContinuousMapCLM H K hK ((rkhsToLpCLM H μ K hK).adjoint u))
  filter_upwards [Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)),
    (rkhsToContinuousMapCLM H K hK ((rkhsToLpCLM H μ K hK).adjoint u)).coeFn_toLp
      (p := 2) (μ := μ) (𝕜 := ℝ)] with x hKx hSx
  rw [hSx, rkhsToContinuousMapCLM_apply, adjoint_rkhsToLpCLM_apply H μ K hK u x]
  refine integral_congr_ae ?_
  filter_upwards [hKx] with y hy
  rw [hy]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma tendstoUniformly_finsetSum_of_nonneg
    {I : Type*} (g : I → C(X, ℝ)) (D : C(X, ℝ))
    (hg_nn : ∀ (i : I) (x : X), 0 ≤ g i x)
    (hsum : ∀ x : X, HasSum (fun i : I ↦ g i x) (D x)) :
    TendstoUniformly (fun (F : Finset I) (x : X) ↦ ∑ i ∈ F, g i x) D atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hpt (x : X) : ∃ F_x : Finset I, D x - ∑ i ∈ F_x, g i x < ε := by
    have h1 : ∀ᶠ F : Finset I in atTop, dist (∑ i ∈ F, g i x) (D x) < ε :=
      Metric.tendsto_nhds.mp (hsum x) ε hε
    obtain ⟨F_x, hdist⟩ := h1.exists
    rw [Real.dist_eq] at hdist
    exact ⟨F_x, by linarith [(abs_lt.mp hdist).1]⟩
  choose F_pt hF_pt using hpt
  let U (x : X) : Set X := {y : X | D y - ∑ i ∈ F_pt x, g i y < ε}
  have hU_open (x : X) : IsOpen (U x) := by
    have hcont : Continuous (fun y : X ↦ D y - ∑ i ∈ F_pt x, g i y) := by fun_prop
    exact isOpen_lt hcont continuous_const
  have hU_mem (x : X) : x ∈ U x := hF_pt x
  obtain ⟨t, ht_univ⟩ := CompactSpace.elim_nhds_subcover U
    fun x ↦ (hU_open x).mem_nhds (hU_mem x)
  classical
  let F₀ : Finset I := t.biUnion F_pt
  rw [Filter.eventually_atTop]
  refine ⟨F₀, fun F hF x ↦ ?_⟩
  have hx_top : x ∈ (⊤ : Set X) := trivial
  rw [← ht_univ, Set.mem_iUnion₂] at hx_top
  obtain ⟨c, hct, hxc⟩ := hx_top
  have hFc : F_pt c ⊆ F := (Finset.subset_biUnion_of_mem F_pt hct).trans hF
  have hle_D : ∑ i ∈ F, g i x ≤ D x :=
    ((hsum x).summable.sum_le_tsum F (fun i _ ↦ hg_nn i x)).trans_eq (hsum x).tsum_eq
  have hmono : ∑ i ∈ F_pt c, g i x ≤ ∑ i ∈ F, g i x :=
    Finset.sum_le_sum_of_subset_of_nonneg hFc fun i _ _ ↦ hg_nn i x
  have hlt : D x - ∑ i ∈ F, g i x < ε := by
    have hxc' : D x - ∑ i ∈ F_pt c, g i x < ε := hxc
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_D)]
  exact hlt

/-- **Mercer Representation of RKHSs and Mercer's Theorem (Unified Form)**:
for any real scalar reproducing kernel Hilbert space `H` on a compact metric space `X` with
continuous reproducing kernel `K : C(X × X, ℝ)` and finite open-positive Borel measure `μ`,
there exist an index type `I`, strictly positive eigenvalues `lam : I → ℝ`, continuous
eigenfunctions `φ : I → C(X, ℝ)`, and a Hilbert basis `bH : HilbertBasis I ℝ H` of `H` such that:
1. `{ (φ i).toLp 2 μ ℝ | i : I }` is an $L^2(\mathcal{X}, \mu)$-orthonormal system of
   eigenfunctions of `mercerIntegralOperator μ K` with `(∫ y, K (x, y) * φ i y ∂μ) = lam i * φ i x`,
2. For every `i : I` and `x : X`, `bH i x = Real.sqrt (lam i) * φ i x` (so
   $(\sqrt{\lambda_i}\phi_i)_{i \in I}$ is an orthonormal basis of $\mathcal{H}_k$),
3. For every `x z : X`, `HasSum (fun i : I ↦ lam i * φ i x * φ i z) (K (x, z))`,
   `K (x, z) = ∑' i : I, lam i * φ i x * φ i z`, and the series converges absolutely and
   uniformly over `(x, z) ∈ X × X`,
4. For every `f g : H`, `f x = mercerSeriesEval lam (fun i y ↦ φ i y) (bH.repr f) x`,
   `⟪f, g⟫_ℝ = ∑' i : I, (bH.repr f i) * (bH.repr g i)`, and
   `‖f‖ ^ 2 = ∑' i : I, (bH.repr f i) ^ 2`. -/
theorem mercer_rkhs_representation
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (K : C(X × X, ℝ)) (hK : ∀ x z : X, scalarReproducingKernel H x z = K (x, z)) :
    ∃ (I : Type u) (lam : I → ℝ) (φ : I → C(X, ℝ)) (bH : HilbertBasis I ℝ H),
      (∀ i : I, 0 < lam i) ∧
      Summable lam ∧
      (∑' i : I, lam i = ∫ x : X, K (x, x) ∂μ) ∧
      Orthonormal ℝ (fun i : I ↦ (φ i).toLp 2 μ ℝ) ∧
      (∀ i : I, mercerIntegralOperator μ K ((φ i).toLp 2 μ ℝ) = lam i • (φ i).toLp 2 μ ℝ) ∧
      (∀ (i : I) (x : X), ∫ y : X, K (x, y) * φ i y ∂μ = lam i * φ i x) ∧
      (∀ (i : I) (x : X), bH i x = Real.sqrt (lam i) * φ i x) ∧
      (∀ x z : X, HasSum (fun i : I ↦ lam i * φ i x * φ i z) (K (x, z))) ∧
      (∀ x z : X, K (x, z) = ∑' i : I, lam i * φ i x * φ i z) ∧
      (∀ x z : X, Summable (fun i : I ↦ |lam i * φ i x * φ i z|)) ∧
      TendstoUniformly
        (fun (F : Finset I) (p : X × X) ↦ ∑ i ∈ F, lam i * φ i p.1 * φ i p.2) K atTop ∧
      (∀ (f : H) (x : X),
        HasSum (fun i : I ↦ (bH.repr f i) * Real.sqrt (lam i) * φ i x) (f x) ∧
          f x = mercerSeriesEval lam (fun i y ↦ φ i y) (bH.repr f) x) ∧
      ({f : X → ℝ | ∃ h : H, ⇑h = f} =
        {f : X → ℝ | ∃ a : lp (fun _ : I ↦ ℝ) 2,
          f = mercerSeriesEval lam (fun i y ↦ φ i y) a}) ∧
      (∀ f g : H, ⟪f, g⟫_ℝ = ∑' i : I, (bH.repr f i) * (bH.repr g i)) ∧
      (∀ f : H, ‖f‖ ^ 2 = ∑' i : I, (bH.repr f i) ^ 2) := by
  have hK_psd : Matrix.PosSemidef (fun x z : X ↦ K (x, z)) := by
    have hfun : (fun x z : X ↦ K (x, z)) = scalarReproducingKernel H := by
      ext x z; exact (hK x z).symm
    rw [hfun]
    exact posSemidef_scalarReproducingKernel H
  obtain ⟨s, e, nu, hnu_nn, hTe, hnu_sum, hnu_trace, _, _⟩ :=
    mercerIntegralOperator_spectral_expansion μ hK_psd
  let I : Type u := {i : s // 0 < nu i}
  let lam : I → ℝ := fun i ↦ nu i.1
  let J : H →L[ℝ] Lp ℝ 2 μ := rkhsToLpCLM H μ K hK
  let S : Lp ℝ 2 μ →L[ℝ] H := J.adjoint
  have hJS (u : Lp ℝ 2 μ) : J (S u) = mercerIntegralOperator μ K u :=
    rkhsToLpCLM_comp_adjoint_eq_mercerIntegralOperator H μ K hK u
  have hS_inner (i j : s) : ⟪S (e i), S (e j)⟫_ℝ = nu j * ⟪e i, e j⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, hJS, hTe j, inner_smul_right]
  let φ : I → C(X, ℝ) := fun i ↦ (lam i)⁻¹ • rkhsToContinuousMapCLM H K hK (S (e i.1))
  have hφ_toLp (i : I) : (φ i).toLp 2 μ ℝ = e i.1 := by
    change (ContinuousMap.toLp 2 μ ℝ)
      ((lam i)⁻¹ • rkhsToContinuousMapCLM H K hK (S (e i.1))) = e i.1
    rw [map_smul]
    change (lam i)⁻¹ • J (S (e i.1)) = e i.1
    rw [hJS, hTe i.1, smul_smul, inv_mul_cancel₀ i.2.ne', one_smul]
  have hφ_int (i : I) (x : X) : ∫ y : X, K (x, y) * φ i y ∂μ = lam i * φ i x := by
    have h1 : ∫ y : X, K (x, y) * φ i y ∂μ = ∫ y : X, K (x, y) * (e i.1) y ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_toLp i ▸ (φ i).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
      rw [hy]
    rw [h1, ← adjoint_rkhsToLpCLM_apply H μ K hK (e i.1) x]
    change S (e i.1) x = lam i * ((lam i)⁻¹ * S (e i.1) x)
    rw [← mul_assoc, mul_inv_cancel₀ i.2.ne', one_mul]
  let v : I → H := fun i ↦ (Real.sqrt (lam i))⁻¹ • S (e i.1)
  have hv_apply (i : I) (x : X) : v i x = Real.sqrt (lam i) * φ i x := by
    dsimp only [v, φ]
    rw [RKHS.coe_smul, Pi.smul_apply, ContinuousMap.smul_apply, rkhsToContinuousMapCLM_apply,
      smul_eq_mul, smul_eq_mul]
    have hpos : 0 < lam i := i.2
    have hsq : Real.sqrt (lam i) * (lam i)⁻¹ = (Real.sqrt (lam i))⁻¹ := by
      refine mul_right_cancel₀ (Real.sqrt_ne_zero'.mpr hpos) ?_
      rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos), mul_right_comm,
        Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']
    rw [← mul_assoc, hsq]
  have hv_orth : Orthonormal ℝ v := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [v]
    rw [real_inner_smul_left, real_inner_smul_right, hS_inner]
    split_ifs with hij
    · subst hij
      have hpos : 0 < lam i := i.2
      rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i.1, one_pow, mul_one]
      change (Real.sqrt (lam i))⁻¹ * ((Real.sqrt (lam i))⁻¹ * lam i) = 1
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      rw [e.orthonormal.inner_eq_zero hij', mul_zero, mul_zero, mul_zero]
  have hv_span : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonal] at hf
    apply rkhsToLpCLM_injective H μ K hK
    rw [map_zero]
    refine e.repr.injective (lp.ext (funext fun j ↦ ?_))
    rw [e.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
    by_cases hj : 0 < nu j
    · let i : I := ⟨j, hj⟩
      have hvf : ⟪v i, f⟫_ℝ = 0 := hf _ (Submodule.subset_span ⟨i, rfl⟩)
      dsimp only [v] at hvf
      rw [real_inner_smul_left, mul_eq_zero] at hvf
      have hSf : ⟪S (e j), f⟫_ℝ = 0 :=
        hvf.resolve_left (inv_ne_zero (Real.sqrt_ne_zero'.mpr hj))
      rwa [ContinuousLinearMap.adjoint_inner_left] at hSf
    · have hnu0 : nu j = 0 := le_antisymm (not_lt.mp hj) (hnu_nn j)
      have hSj0 : S (e j) = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, hS_inner, hnu0,
          zero_mul]
      rw [← ContinuousLinearMap.adjoint_inner_left, hSj0, inner_zero_left]
  let bH : HilbertBasis I ℝ H := HilbertBasis.mkOfOrthogonalEqBot hv_orth hv_span
  have hbH_coe (i : I) : bH i = v i := by
    dsimp only [bH]
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hbH_apply (i : I) (x : X) : bH i x = Real.sqrt (lam i) * φ i x := by
    rw [hbH_coe, hv_apply]
  have hK_hasSum (x z : X) :
      HasSum (fun i : I ↦ lam i * φ i x * φ i z) (K (x, z)) := by
    have hparseval :=
      bH.hasSum_inner_mul_inner (scalarKernelSection H x) (scalarKernelSection H z)
    rw [inner_scalarKernelSection_eq, hK x z] at hparseval
    refine hparseval.congr_fun fun i ↦ ?_
    rw [scalarKernelSection_inner, inner_scalarKernelSection, hbH_apply, hbH_apply]
    calc lam i * φ i x * φ i z
        = (Real.sqrt (lam i) * Real.sqrt (lam i)) * φ i x * φ i z := by
          rw [Real.mul_self_sqrt i.2.le]
      _ = (Real.sqrt (lam i) * φ i x) * (Real.sqrt (lam i) * φ i z) := by ring
  have hdiag_hasSum (x : X) :
      HasSum (fun i : I ↦ lam i * (φ i x) ^ 2) (K (x, x)) := by
    simpa only [sq, mul_assoc] using hK_hasSum x x
  have habs_sum (x z : X) :
      Summable (fun i : I ↦ |lam i * φ i x * φ i z|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_)
      (((hdiag_hasSum x).summable.add (hdiag_hasSum z).summable).div_const 2)
    have hpos : 0 ≤ lam i := i.2.le
    have hamgm : 2 * (|φ i x| * |φ i z|) ≤ (φ i x) ^ 2 + (φ i z) ^ 2 := by
      nlinarith [sq_nonneg (|φ i x| - |φ i z|), sq_abs (φ i x), sq_abs (φ i z)]
    rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg hpos]
    nlinarith
  have hunif :
      TendstoUniformly
        (fun (F : Finset I) (p : X × X) ↦ ∑ i ∈ F, lam i * φ i p.1 * φ i p.2) K atTop := by
    let g (i : I) : C(X, ℝ) :=
      ⟨fun x ↦ lam i * (φ i x) ^ 2, continuous_const.mul ((φ i).continuous.pow 2)⟩
    let D : C(X, ℝ) :=
      ⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩
    have hunif_diag :
        TendstoUniformly (fun (F : Finset I) (x : X) ↦ ∑ i ∈ F, g i x) D atTop :=
      tendstoUniformly_finsetSum_of_nonneg g D
        (fun i x ↦ mul_nonneg i.2.le (sq_nonneg _)) hdiag_hasSum
    rw [Metric.tendstoUniformly_iff] at hunif_diag ⊢
    intro ε hε
    classical
    filter_upwards [hunif_diag ε hε] with F hF ⟨x, z⟩
    let r (y : X) : H :=
      scalarKernelSection H y - ∑ i ∈ F, ⟪bH i, scalarKernelSection H y⟫_ℝ • bH i
    have hr_inner (y₁ y₂ : X) :
        ⟪r y₁, r y₂⟫_ℝ = K (y₁, y₂) - ∑ i ∈ F, lam i * φ i y₁ * φ i y₂ := by
      have horth (i : I) (hi : i ∈ F) : ⟪bH i, r y₂⟫_ℝ = 0 := by
        simp only [r, inner_sub_right, inner_sum, real_inner_smul_right]
        have hterm (j : I) :
            ⟪bH j, scalarKernelSection H y₂⟫_ℝ * ⟪bH i, bH j⟫_ℝ =
              if j = i then ⟪bH i, scalarKernelSection H y₂⟫_ℝ else 0 := by
          split_ifs with hji
          · subst hji
            rw [real_inner_self_eq_norm_sq, bH.orthonormal.1, one_pow, mul_one]
          · rw [bH.orthonormal.inner_eq_zero (Ne.symm hji), mul_zero]
        simp_rw [hterm, Finset.sum_ite_eq' F i, ite_eq_left_iff.mpr fun h ↦ (h hi).elim, sub_self]
      have hproj_orth :
          ⟪∑ i ∈ F, ⟪bH i, scalarKernelSection H y₁⟫_ℝ • bH i, r y₂⟫_ℝ = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun i hi ↦ by
          rw [real_inner_smul_left, horth i hi, mul_zero]
      have h1 : ⟪r y₁, r y₂⟫_ℝ = ⟪scalarKernelSection H y₁, r y₂⟫_ℝ := by
        dsimp only [r]
        rw [inner_sub_left, hproj_orth, sub_zero]
      rw [h1]
      dsimp only [r]
      rw [inner_sub_right, inner_scalarKernelSection_eq, hK y₁ y₂, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, inner_scalarKernelSection, scalarKernelSection_inner,
        hbH_apply, hbH_apply]
      calc (Real.sqrt (lam i) * φ i y₂) * (Real.sqrt (lam i) * φ i y₁)
          = (Real.sqrt (lam i) * Real.sqrt (lam i)) * φ i y₁ * φ i y₂ := by ring
        _ = lam i * φ i y₁ * φ i y₂ := by rw [Real.mul_self_sqrt i.2.le]
    have hr_norm_lt (y : X) : ‖r y‖ < Real.sqrt ε := by
      have hsq : ‖r y‖ ^ 2 < ε := by
        rw [← real_inner_self_eq_norm_sq, hr_inner y y]
        have hy := hF y
        rw [Real.dist_eq] at hy
        have h1 : D y - ∑ i ∈ F, g i y < ε := (abs_lt.mp hy).2
        change K (y, y) - ∑ i ∈ F, lam i * (φ i y) ^ 2 < ε at h1
        have hsum_sq : (∑ i ∈ F, lam i * φ i y * φ i y) = ∑ i ∈ F, lam i * (φ i y) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      rw [← Real.sqrt_sq (norm_nonneg (r y))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rw [Real.dist_eq, ← hr_inner x z]
    calc |⟪r x, r z⟫_ℝ| ≤ ‖r x‖ * ‖r z‖ := abs_real_inner_le_norm (r x) (r z)
      _ < Real.sqrt ε * Real.sqrt ε :=
          mul_lt_mul'' (hr_norm_lt x) (hr_norm_lt z) (norm_nonneg _) (norm_nonneg _)
      _ = ε := Real.mul_self_sqrt hε.le
  have hlam_sum : Summable lam := hnu_sum.subtype _
  have hlam_trace : ∑' i : I, lam i = ∫ x : X, K (x, x) ∂μ := by
    rw [← hnu_trace]
    refine Subtype.val_injective.tsum_eq (f := nu) fun i hi ↦ ?_
    rw [Function.mem_support] at hi
    exact ⟨⟨i, lt_of_le_of_ne (hnu_nn i) (Ne.symm hi)⟩, rfl⟩
  have hφ_orth : Orthonormal ℝ (fun i : I ↦ (φ i).toLp 2 μ ℝ) := by
    have hfun : (fun i : I ↦ (φ i).toLp 2 μ ℝ) = e ∘ Subtype.val := funext hφ_toLp
    rw [hfun]
    exact e.orthonormal.comp _ Subtype.val_injective
  have hf_series (f : H) (x : X) :
      HasSum (fun i : I ↦ (bH.repr f i) * Real.sqrt (lam i) * φ i x) (f x) ∧
        f x = mercerSeriesEval lam (fun i y ↦ φ i y) (bH.repr f) x := by
    have hsum_f := (RKHS.eval H x).hasSum (bH.hasSum_repr f)
    have hcongr :
        (fun i : I ↦ (RKHS.eval H x) (bH.repr f i • bH i)) =
          fun i : I ↦ (bH.repr f i) * Real.sqrt (lam i) * φ i x := by
      ext i
      rw [map_smul, RKHS.eval_apply, hbH_apply, smul_eq_mul, mul_assoc]
    rw [hcongr, RKHS.eval_apply] at hsum_f
    exact ⟨hsum_f, hsum_f.tsum_eq.symm⟩
  refine ⟨I, lam, φ, bH, fun i ↦ i.2, hlam_sum, hlam_trace, hφ_orth,
    fun i ↦ by rw [hφ_toLp]; exact hTe i.1, hφ_int, hbH_apply, hK_hasSum,
    fun x z ↦ (hK_hasSum x z).tsum_eq.symm, habs_sum, hunif,
    hf_series, ?_, fun f g ↦ ?_, fun f ↦ ?_⟩
  · ext f
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨h, hh⟩ ↦ ⟨bH.repr h, funext fun x ↦ by rw [← hh, (hf_series h x).2]⟩,
      fun ⟨a, ha⟩ ↦ ⟨bH.repr.symm a, funext fun x ↦ ?_⟩⟩
    rw [ha, (hf_series (bH.repr.symm a) x).2, bH.repr.apply_symm_apply]
  · rw [← bH.repr.inner_map_map f g, lp.inner_eq_tsum]
    exact tsum_congr fun i ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  · rw [← real_inner_self_eq_norm_sq, ← bH.repr.inner_map_map f f, lp.inner_eq_tsum]
    exact tsum_congr fun i ↦ by rw [RCLike.inner_apply, conj_trivial, sq]

/-- **Mercer's Theorem**:
let $\mathcal{X}$ be a compact metric space, $\mu$ be a finite open-positive Borel measure on
$\mathcal{X}$, and $K \in C(\mathcal{X} \times \mathcal{X}, \mathbb{R})$ be a continuous positive
semidefinite kernel. Then there exist an index type $I$, strictly positive summable eigenvalues
$(\lambda_i)_{i \in I}$ with $\sum_{i \in I} \lambda_i = \int_{\mathcal{X}} K(\mathbf{x},
\mathbf{x})\,d\mu(\mathbf{x})$, and continuous $L^2(\mathcal{X}, \mu)$-orthonormal eigenfunctions
$(\phi_i)_{i \in I}$ of $T_K$ such that for all $\mathbf{x}, \mathbf{z} \in \mathcal{X}$,
$K(\mathbf{x}, \mathbf{z}) = \sum_{i \in I} \lambda_i \phi_i(\mathbf{x}) \phi_i(\mathbf{z})$,
where the series converges absolutely at every point and uniformly on
$\mathcal{X} \times \mathcal{X}$. -/
theorem mercer_theorem (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)} (hK : Matrix.PosSemidef (fun x z : X ↦ K (x, z))) :
    ∃ (I : Type u) (lam : I → ℝ) (φ : I → C(X, ℝ)),
      (∀ i : I, 0 < lam i) ∧
      Summable lam ∧
      (∑' i : I, lam i = ∫ x : X, K (x, x) ∂μ) ∧
      Orthonormal ℝ (fun i : I ↦ (φ i).toLp 2 μ ℝ) ∧
      (∀ i : I, mercerIntegralOperator μ K ((φ i).toLp 2 μ ℝ) = lam i • (φ i).toLp 2 μ ℝ) ∧
      (∀ (i : I) (x : X), ∫ y : X, K (x, y) * φ i y ∂μ = lam i * φ i x) ∧
      (∀ x z : X, HasSum (fun i : I ↦ lam i * φ i x * φ i z) (K (x, z))) ∧
      (∀ x z : X, K (x, z) = ∑' i : I, lam i * φ i x * φ i z) ∧
      (∀ x z : X, Summable (fun i : I ↦ |lam i * φ i x * φ i z|)) ∧
      TendstoUniformly
        (fun (F : Finset I) (p : X × X) ↦ ∑ i ∈ F, lam i * φ i p.1 * φ i p.2) K atTop := by
  obtain ⟨H, _, _, _, _, hker⟩ := mooreAronszajn_exists_rkhs hK
  obtain ⟨I, lam, φ, _, hpos, hsum, htr, horth, hTe, hint, _, hhasSum, htsum, habs, hunif,
    _, _, _, _⟩ := mercer_rkhs_representation H μ K hker
  exact ⟨I, lam, φ, hpos, hsum, htr, horth, hTe, hint, hhasSum, htsum, habs, hunif⟩

end MercerTheorem

/-! ### Section 3.3: Representer Theorem, Kernel Ridge Regression, and GP Equivalence -/

section RepresenterTheorem

variable {X : Type*}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Regularized empirical risk minimization objective (Equation (3.11)):
$J(f) = \sum_{i=1}^n L(y_i, f(\mathbf{x}_i)) + \lambda \|f\|_{\mathcal{H}_k}^2$. -/
def ermObjective {n : Type*} [Fintype n] (L : ℝ → ℝ → ℝ) (x : n → X) (y : n → ℝ)
    (lam : ℝ) (f : H) : ℝ :=
  (∑ i : n, L (y i) (f (x i))) + lam * ‖f‖ ^ 2

omit [CompleteSpace H] in
/-- Definitional formula for `ermObjective`. -/
theorem ermObjective_def {n : Type*} [Fintype n] (L : ℝ → ℝ → ℝ) (x : n → X) (y : n → ℝ)
    (lam : ℝ) (f : H) :
    ermObjective H L x y lam f = (∑ i : n, L (y i) (f (x i))) + lam * ‖f‖ ^ 2 := by rfl

omit [CompleteSpace H] in
/-- Evaluation formula for `ermObjective`. -/
@[simp, grind =]
theorem ermObjective_apply {n : Type*} [Fintype n] (L : ℝ → ℝ → ℝ) (x : n → X) (y : n → ℝ)
    (lam : ℝ) (f : H) :
    ermObjective H L x y lam f = (∑ i : n, L (y i) (f (x i))) + lam * ‖f‖ ^ 2 := by rfl

omit [CompleteSpace H] in
/-- `ermObjective` is a specialization of `RKHS.regObjective` with loss
$v \mapsto \sum_{i=1}^n L(y_i, v_i)$ and quadratic regularizer $r \mapsto \lambda r^2$. -/
theorem ermObjective_eq_regObjective {n : Type*} [Fintype n] (L : ℝ → ℝ → ℝ)
    (x : n → X) (y : n → ℝ) (lam : ℝ) (f : H) :
    ermObjective H L x y lam f =
      RKHS.regObjective (fun v : n → ℝ ↦ ∑ i : n, L (y i) (v i))
        (fun r : ℝ ↦ lam * r ^ 2) x f := by
  rw [ermObjective_def, RKHS.regObjective_apply]

/-- `RKHS.kernelLinComb H x α` agrees with `kernelFiniteSum H α x`. -/
theorem kernelLinComb_eq_kernelFiniteSum {n : Type*} [Fintype n] (x : n → X) (α : n → ℝ) :
    RKHS.kernelLinComb H x α = kernelFiniteSum H α x := by
  rw [RKHS.kernelLinComb_def, kernelFiniteSum_def]; rfl

/-- **Representer Theorem (Orthogonal Projection Monotonicity)**: for any $\lambda \ge 0$ and
$f \in \mathcal{H}_k$, the orthogonal projection `RKHS.sampleProj H x f` onto the finite sample
span $\mathrm{span}\{k(\cdot, \mathbf{x}_i)\}_{i=1}^n$ never increases `ermObjective` and admits
a finite kernel expansion $\sum_{i=1}^n \alpha_i k(\cdot, \mathbf{x}_i)$. -/
theorem ermObjective_sampleProj_le {n : Type*} [Fintype n] (L : ℝ → ℝ → ℝ)
    (x : n → X) (y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (f : H) :
    ermObjective H L x y lam (RKHS.sampleProj H x f) ≤ ermObjective H L x y lam f ∧
      ∃ α : n → ℝ, RKHS.sampleProj H x f = kernelFiniteSum H α x ∧
        ∀ z : X, RKHS.sampleProj H x f z = ∑ i : n, α i * scalarReproducingKernel H z (x i) := by
  have hmono : MonotoneOn (fun r : ℝ ↦ lam * r ^ 2) (Set.Ici 0) :=
    fun a ha b _ hab ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hlam
  refine ⟨?_, ?_⟩
  · rw [ermObjective_eq_regObjective, ermObjective_eq_regObjective]
    exact RKHS.regObjective_sampleProj_le hmono x f
  · obtain ⟨α, hα⟩ :=
      RKHS.mem_sampleSubspace_iff_exists_kernelLinComb.mp (RKHS.sampleProj_mem x f)
    rw [kernelLinComb_eq_kernelFiniteSum] at hα
    exact ⟨α, hα.symm, fun z ↦ by rw [← hα, kernelFiniteSum_apply]⟩

/-- **Representer Theorem (Global Minimizers, Equation (3.12))**: for $\lambda > 0$, every global
minimizer $f_{\mathrm{opt}} \in \mathcal{H}_k$ of `ermObjective H L x y lam` lies in
$\mathrm{span}\{k(\cdot, \mathbf{x}_i)\}_{i=1}^n$ and is represented pointwise as
$f_{\mathrm{opt}}(\mathbf{z}) = \sum_{i=1}^n \alpha_i k(\mathbf{z}, \mathbf{x}_i)$. -/
theorem representer_theorem_minimizer {n : Type*} [Fintype n] (L : ℝ → ℝ → ℝ)
    (x : n → X) (y : n → ℝ) {lam : ℝ} (hlam : 0 < lam) {f_opt : H}
    (hmin : IsMinOn (ermObjective H L x y lam) Set.univ f_opt) :
    f_opt ∈ RKHS.sampleSubspace H x ∧
      ∃ α : n → ℝ, f_opt = kernelFiniteSum H α x ∧
        ∀ z : X, f_opt z = ∑ i : n, α i * scalarReproducingKernel H z (x i) := by
  have hstrict : StrictMonoOn (fun r : ℝ ↦ lam * r ^ 2) (Set.Ici 0) :=
    fun a ha b _ hab ↦ mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha two_ne_zero) hlam
  have hmin' : IsMinOn (RKHS.regObjective (fun v : n → ℝ ↦ ∑ i : n, L (y i) (v i))
      (fun r : ℝ ↦ lam * r ^ 2) x) Set.univ f_opt := by
    intro f hf
    change RKHS.regObjective _ _ x f_opt ≤ RKHS.regObjective _ _ x f
    rw [← ermObjective_eq_regObjective, ← ermObjective_eq_regObjective]
    exact hmin hf
  have hmem : f_opt ∈ RKHS.sampleSubspace H x :=
    RKHS.mem_sampleSubspace_of_isMinOn_regObjective hstrict hmin'
  obtain ⟨α, hα⟩ := RKHS.mem_sampleSubspace_iff_exists_kernelLinComb.mp hmem
  rw [kernelLinComb_eq_kernelFiniteSum] at hα
  exact ⟨hmem, α, hα.symm, fun z ↦ by rw [← hα, kernelFiniteSum_apply]⟩

end RepresenterTheorem

section KernelRidgeAndGP

variable {X : Type*}

/-- Empirical Gram matrix $K_{XX} = [k(\mathbf{x}_i, \mathbf{x}_j)]_{i,j=1}^n$ of a kernel
$k : \mathcal{X} \times \mathcal{X} \to \mathbb{R}$ on a sample $x : n \to \mathcal{X}$. -/
def kernelGramMatrix {n : Type*} (k : X → X → ℝ) (x : n → X) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ k (x i) (x j)

/-- Definitional formula for `kernelGramMatrix`. -/
theorem kernelGramMatrix_def {n : Type*} (k : X → X → ℝ) (x : n → X) :
    kernelGramMatrix k x = Matrix.of fun i j ↦ k (x i) (x j) := by rfl

/-- Entry evaluation of `kernelGramMatrix`. -/
@[simp, grind =]
theorem kernelGramMatrix_apply {n : Type*} (k : X → X → ℝ) (x : n → X) (i j : n) :
    kernelGramMatrix k x i j = k (x i) (x j) := by rfl

/-- Closed-form kernel ridge regression coefficient vector
$\bm{\alpha} = (K_{XX} + n\lambda I_n)^{-1}\mathbf{y}$ (Section 3.3, line 595). -/
def krrAlpha {n : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (lam : ℝ) (y : n → ℝ) : n → ℝ :=
  (kernelGramMatrix k x + ((Fintype.card n : ℝ) * lam) • (1 : Matrix n n ℝ))⁻¹ *ᵥ y

/-- Definitional formula for `krrAlpha`. -/
theorem krrAlpha_def {n : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (lam : ℝ) (y : n → ℝ) :
    krrAlpha k x lam y =
      (kernelGramMatrix k x + ((Fintype.card n : ℝ) * lam) • (1 : Matrix n n ℝ))⁻¹ *ᵥ y := by rfl

/-- Closed-form kernel ridge regression predictor
$f_{\mathrm{KRR}}(\mathbf{z}) = K_{\mathbf{z} X}(K_{XX} + n\lambda I_n)^{-1}\mathbf{y}$
(Equation (3.14)). -/
def krrSolution {n : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (lam : ℝ) (y : n → ℝ) (z : X) : ℝ :=
  ∑ i : n, k z (x i) * krrAlpha k x lam y i

/-- Definitional formula for `krrSolution`. -/
theorem krrSolution_def {n : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (lam : ℝ) (y : n → ℝ) (z : X) :
    krrSolution k x lam y z = ∑ i : n, k z (x i) * krrAlpha k x lam y i := by rfl

/-- Evaluation formula for `krrSolution`. -/
@[simp, grind =]
theorem krrSolution_apply {n : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (lam : ℝ) (y : n → ℝ) (z : X) :
    krrSolution k x lam y z = ∑ i : n, k z (x i) * krrAlpha k x lam y i := by rfl

/-- Gaussian process posterior mean predictor
$\bar{f}_{\mathrm{GP}}(\mathbf{z}) = K_{\mathbf{z} X}(K_{XX} + \sigma^2 I_n)^{-1}\mathbf{y}$
(Equation (3.15)). -/
def gpPosteriorMeanPredictor {n : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (σSq : ℝ) (y : n → ℝ) (z : X) : ℝ :=
  ∑ i : n, k z (x i) * (((kernelGramMatrix k x + σSq • (1 : Matrix n n ℝ))⁻¹ *ᵥ y) i)

/-- Definitional formula for `gpPosteriorMeanPredictor`. -/
theorem gpPosteriorMeanPredictor_def {n : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (σSq : ℝ) (y : n → ℝ) (z : X) :
    gpPosteriorMeanPredictor k x σSq y z =
      ∑ i : n, k z (x i) * (((kernelGramMatrix k x + σSq • (1 : Matrix n n ℝ))⁻¹ *ᵥ y) i) := by
  rfl

/-- Evaluation formula for `gpPosteriorMeanPredictor`. -/
@[simp, grind =]
theorem gpPosteriorMeanPredictor_apply {n : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (σSq : ℝ) (y : n → ℝ) (z : X) :
    gpPosteriorMeanPredictor k x σSq y z =
      ∑ i : n, k z (x i) * (((kernelGramMatrix k x + σSq • (1 : Matrix n n ℝ))⁻¹ *ᵥ y) i) := by
  rfl

/-- **Equivalence of Gaussian Process Posterior Mean and Kernel Ridge Regression**:
if $\sigma^2 = n\lambda$, then the Gaussian process posterior mean predictor
$K_{\mathbf{x} X}(K_{XX} + \sigma^2 I_n)^{-1}\mathbf{y}$ and the kernel ridge regression
predictor $K_{\mathbf{x} X}(K_{XX} + n\lambda I_n)^{-1}\mathbf{y}$ coincide identically. -/
theorem gpPosteriorMeanPredictor_eq_krrSolution_of_eq {n : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) {σSq lam : ℝ} (hσ : σSq = (Fintype.card n : ℝ) * lam)
    (y : n → ℝ) :
    gpPosteriorMeanPredictor k x σSq y = krrSolution k x lam y := by
  ext z; rw [gpPosteriorMeanPredictor_def, krrSolution_def, krrAlpha_def, hσ]

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Normalized scalar kernel ridge regression objective (Equation (3.13)):
$J_{\mathrm{KRR}}(f) = \frac{1}{n}\sum_{i=1}^n (y_i - f(\mathbf{x}_i))^2 +
\lambda \|f\|_{\mathcal{H}_k}^2$. -/
def scalarKrrObjective {n : Type*} [Fintype n] (x : n → X) (y : n → ℝ) (lam : ℝ) (f : H) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * (∑ i : n, (y i - f (x i)) ^ 2) + lam * ‖f‖ ^ 2

omit [CompleteSpace H] in
/-- Definitional formula for `scalarKrrObjective`. -/
theorem scalarKrrObjective_def {n : Type*} [Fintype n] (x : n → X) (y : n → ℝ)
    (lam : ℝ) (f : H) :
    scalarKrrObjective H x y lam f =
      (Fintype.card n : ℝ)⁻¹ * (∑ i : n, (y i - f (x i)) ^ 2) + lam * ‖f‖ ^ 2 := by rfl

omit [CompleteSpace H] in
/-- On `Fin m`, `scalarKrrObjective` agrees with `RKHS.krrObjective`. -/
theorem scalarKrrObjective_fin_eq_krrObjective {m : ℕ} (x : Fin m → X) (y : Fin m → ℝ)
    (lam : ℝ) (f : H) :
    scalarKrrObjective H x y lam f = RKHS.krrObjective H x y lam f := by
  rw [scalarKrrObjective_def, RKHS.krrObjective_def, Fintype.card_fin]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]; ring

/-- For a nonempty sample index type `n` and $\lambda > 0$, the regularized Gram matrix
$K_{XX} + n\lambda I_n$ of any real scalar RKHS is strictly positive definite. -/
theorem posDef_kernelGramMatrix_add_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (x : n → X) {lam : ℝ} (hlam : 0 < lam) :
    (kernelGramMatrix (scalarReproducingKernel H) x +
      ((Fintype.card n : ℝ) * lam) • (1 : Matrix n n ℝ)).PosDef := by
  have hK_psd : (kernelGramMatrix (scalarReproducingKernel H) x).PosSemidef :=
    (posSemidef_scalarReproducingKernel H).submatrix x
  exact Matrix.PosDef.posSemidef_add hK_psd
    (Matrix.PosDef.one.smul (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hlam))

/-- For a nonempty sample index type `n` and $\lambda > 0$, the KRR coefficient vector
`krrAlpha (scalarReproducingKernel H) x lam y` satisfies the linear system
$(K_{XX} + n\lambda I_n)\bm{\alpha} = \mathbf{y}$. -/
theorem mulVec_krrAlpha_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (x : n → X) {lam : ℝ} (hlam : 0 < lam) (y : n → ℝ) :
    (kernelGramMatrix (scalarReproducingKernel H) x +
        ((Fintype.card n : ℝ) * lam) • (1 : Matrix n n ℝ)) *ᵥ
      krrAlpha (scalarReproducingKernel H) x lam y = y := by
  set A := kernelGramMatrix (scalarReproducingKernel H) x +
    ((Fintype.card n : ℝ) * lam) • (1 : Matrix n n ℝ)
  have hA : A.PosDef := posDef_kernelGramMatrix_add_smul_one H x hlam
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  rw [krrAlpha_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- Exact quadratic decomposition of the KRR objective around
$f_{\mathrm{opt}} = \sum_{i=1}^n \alpha_i k(\cdot, \mathbf{x}_i)$ with
$\bm{\alpha} = (K_{XX} + n\lambda I_n)^{-1}\mathbf{y}$:
for every $f \in \mathcal{H}_k$,
$J_{\mathrm{KRR}}(f) = J_{\mathrm{KRR}}(f_{\mathrm{opt}}) +
\frac{1}{n}\sum_{i=1}^n (f(\mathbf{x}_i) - f_{\mathrm{opt}}(\mathbf{x}_i))^2 +
\lambda \|f - f_{\mathrm{opt}}\|_{\mathcal{H}_k}^2$. -/
theorem scalarKrrObjective_eq_add_sq_sub {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (x : n → X) (y : n → ℝ) {lam : ℝ} (hlam : 0 < lam) (f : H) :
    let α := krrAlpha (scalarReproducingKernel H) x lam y
    let f_opt := kernelFiniteSum H α x
    scalarKrrObjective H x y lam f =
      scalarKrrObjective H x y lam f_opt +
        ((Fintype.card n : ℝ)⁻¹ * (∑ i : n, (f (x i) - f_opt (x i)) ^ 2) +
          lam * ‖f - f_opt‖ ^ 2) := by
  intro α f_opt
  set N : ℝ := (Fintype.card n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hres (i : n) : y i - f_opt (x i) = N * lam * α i := by
    have hsys := congrFun (mulVec_krrAlpha_eq H x hlam y) i
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hsys
    have hKα : (kernelGramMatrix (scalarReproducingKernel H) x *ᵥ α) i = f_opt (x i) := by
      simp only [f_opt, kernelFiniteSum_apply, Matrix.mulVec, dotProduct, kernelGramMatrix_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith
  have hinner : ⟪f_opt, f - f_opt⟫_ℝ = ∑ i : n, α i * (f (x i) - f_opt (x i)) := by
    dsimp only [f_opt]
    rw [kernelFiniteSum_def, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, scalarKernelSection_inner, RKHS.coe_sub, Pi.sub_apply]
  have hnorm_split :
      ‖f‖ ^ 2 = ‖f_opt‖ ^ 2 + 2 * ⟪f_opt, f - f_opt⟫_ℝ + ‖f - f_opt‖ ^ 2 := by
    have hf : f = f_opt + (f - f_opt) := (add_sub_cancel f_opt f).symm
    conv_lhs => rw [hf]
    rw [norm_add_sq_real]
  have hloss_split :
      ∑ i : n, (y i - f (x i)) ^ 2 =
        (∑ i : n, (y i - f_opt (x i)) ^ 2) -
          (2 * N * lam) * (∑ i : n, α i * (f (x i) - f_opt (x i))) +
          ∑ i : n, (f (x i) - f_opt (x i)) ^ 2 := by
    have hterm (i : n) :
        (y i - f (x i)) ^ 2 =
          (y i - f_opt (x i)) ^ 2 -
            (2 * N * lam) * (α i * (f (x i) - f_opt (x i))) +
            (f (x i) - f_opt (x i)) ^ 2 := by
      calc (y i - f (x i)) ^ 2
          = ((y i - f_opt (x i)) - (f (x i) - f_opt (x i))) ^ 2 := by ring
        _ = (y i - f_opt (x i)) ^ 2 -
              2 * (y i - f_opt (x i)) * (f (x i) - f_opt (x i)) +
              (f (x i) - f_opt (x i)) ^ 2 := by ring
        _ = (y i - f_opt (x i)) ^ 2 -
              (2 * N * lam) * (α i * (f (x i) - f_opt (x i))) +
              (f (x i) - f_opt (x i)) ^ 2 := by rw [hres i]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [scalarKrrObjective_def, scalarKrrObjective_def]
  change N⁻¹ * (∑ i : n, (y i - f (x i)) ^ 2) + lam * ‖f‖ ^ 2 =
    (N⁻¹ * (∑ i : n, (y i - f_opt (x i)) ^ 2) + lam * ‖f_opt‖ ^ 2) +
      (N⁻¹ * (∑ i : n, (f (x i) - f_opt (x i)) ^ 2) + lam * ‖f - f_opt‖ ^ 2)
  rw [hloss_split, hnorm_split, hinner]
  have hN_ne : N ≠ 0 := hN_pos.ne'
  field_simp [hN_ne]; ring

/-- **Closed-Form Kernel Ridge Regression Theorem (Equations (3.13)–(3.14))**:
for a nonempty sample index type `n` and $\lambda > 0$, the function
$f_{\mathrm{opt}} = \sum_{i=1}^n \alpha_i k(\cdot, \mathbf{x}_i) \in \mathcal{H}_k$ with
$\bm{\alpha} = (K_{XX} + n\lambda I_n)^{-1}\mathbf{y}$ is the unique global minimizer of
`scalarKrrObjective H x y lam` over $\mathcal{H}_k$, and evaluates pointwise to
$f_{\mathrm{opt}}(\mathbf{z}) = K_{\mathbf{z} X}(K_{XX} + n\lambda I_n)^{-1}\mathbf{y}$. -/
theorem krr_unique_minimizer_eq_krrSolution {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (x : n → X) (y : n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let α := krrAlpha (scalarReproducingKernel H) x lam y
    let f_opt := kernelFiniteSum H α x
    IsMinOn (scalarKrrObjective H x y lam) Set.univ f_opt ∧
      (∀ f : H, IsMinOn (scalarKrrObjective H x y lam) Set.univ f → f = f_opt) ∧
      (∀ z : X, f_opt z = krrSolution (scalarReproducingKernel H) x lam y z) := by
  intro α f_opt
  have hN_nn : 0 ≤ (Fintype.card n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hmin : IsMinOn (scalarKrrObjective H x y lam) Set.univ f_opt := by
    intro f _
    change scalarKrrObjective H x y lam f_opt ≤ scalarKrrObjective H x y lam f
    rw [scalarKrrObjective_eq_add_sq_sub H x y hlam f]
    have hrem :
        0 ≤ (Fintype.card n : ℝ)⁻¹ * (∑ i : n, (f (x i) - f_opt (x i)) ^ 2) +
          lam * ‖f - f_opt‖ ^ 2 :=
      add_nonneg (mul_nonneg hN_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_nonneg hlam.le (sq_nonneg _))
    linarith
  refine ⟨hmin, fun f hf ↦ ?_, fun z ↦ ?_⟩
  · have hle : scalarKrrObjective H x y lam f ≤ scalarKrrObjective H x y lam f_opt :=
      hf (Set.mem_univ f_opt)
    rw [scalarKrrObjective_eq_add_sq_sub H x y hlam f] at hle
    have hloss_nn : 0 ≤ (Fintype.card n : ℝ)⁻¹ * (∑ i : n, (f (x i) - f_opt (x i)) ^ 2) :=
      mul_nonneg hN_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hnorm_sq : ‖f - f_opt‖ ^ 2 ≤ 0 := by nlinarith
    have hzero : ‖f - f_opt‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · simp only [f_opt, kernelFiniteSum_apply, krrSolution_def]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Bridge to `RKHS.krrEstimator`: on `Fin m` with `[NeZero m]` and $\lambda > 0$,
`RKHS.krrEstimator H x y hlam` equals `kernelFiniteSum H (krrAlpha ...) x` and evaluates pointwise
to `krrSolution (scalarReproducingKernel H) x lam y`. -/
theorem krrEstimator_eq_krrSolution {m : ℕ} [NeZero m]
    (x : Fin m → X) (y : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    RKHS.krrEstimator H x y hlam =
        kernelFiniteSum H (krrAlpha (scalarReproducingKernel H) x lam y) x ∧
      ∀ z : X,
        RKHS.krrEstimator H x y hlam z =
          krrSolution (scalarReproducingKernel H) x lam y z := by
  obtain ⟨_, huniq, heval⟩ := krr_unique_minimizer_eq_krrSolution H x y hlam
  have hmin_est : IsMinOn (scalarKrrObjective H x y lam) Set.univ
      (RKHS.krrEstimator H x y hlam) := by
    intro f _
    change scalarKrrObjective H x y lam (RKHS.krrEstimator H x y hlam) ≤
      scalarKrrObjective H x y lam f
    rw [scalarKrrObjective_fin_eq_krrObjective, scalarKrrObjective_fin_eq_krrObjective]
    exact (RKHS.isLeast_krrObjective H x y hlam).2 ⟨f, rfl⟩
  have heq := huniq (RKHS.krrEstimator H x y hlam) hmin_est
  exact ⟨heq, fun z ↦ by rw [heq, heval z]⟩

/-- **GP Posterior Mean as Unique RKHS KRR Minimizer**:
when $\sigma^2 = n\lambda$ with $\lambda > 0$ on a nonempty finite dataset, the unique global
minimizer $f_{\mathrm{opt}} \in \mathcal{H}_k$ of `scalarKrrObjective H x y lam` agrees
pointwise with the Gaussian process posterior mean predictor
`gpPosteriorMeanPredictor (scalarReproducingKernel H) x σSq y`. -/
theorem gpPosteriorMeanPredictor_eq_krr_minimizer {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (x : n → X) (y : n → ℝ) {σSq lam : ℝ} (hlam : 0 < lam)
    (hσ : σSq = (Fintype.card n : ℝ) * lam) :
    ∃! f_opt : H,
      IsMinOn (scalarKrrObjective H x y lam) Set.univ f_opt ∧
      ∀ z : X, f_opt z = gpPosteriorMeanPredictor (scalarReproducingKernel H) x σSq y z := by
  obtain ⟨hmin, huniq, heval⟩ := krr_unique_minimizer_eq_krrSolution H x y hlam
  let f_opt := kernelFiniteSum H (krrAlpha (scalarReproducingKernel H) x lam y) x
  have hgp (z : X) :
      f_opt z = gpPosteriorMeanPredictor (scalarReproducingKernel H) x σSq y z := by
    rw [heval z, gpPosteriorMeanPredictor_eq_krrSolution_of_eq _ x hσ y]
  exact ⟨f_opt, ⟨hmin, hgp⟩, fun f ⟨hf_min, _⟩ ↦ huniq f hf_min⟩

end KernelRidgeAndGP

/-! ### Section 4.3: RKHS Subset Inclusion -/

section SubsetInclusion

variable {X : Type*}

private lemma posSemidef_smul_kernel_sub_iff_scalar
    (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [RKHS ℝ H₁ X ℝ] [RKHS ℝ H₂ X ℝ] (B : ℝ) :
    ((B : ℝ) ^ 2 • RKHS.kernel H₂ - RKHS.kernel H₁).PosSemidef ↔
      Matrix.PosSemidef
        (fun x z : X ↦
          B ^ 2 * scalarReproducingKernel H₂ x z - scalarReproducingKernel H₁ x z) := by
  let d : X → X → ℝ :=
    fun x z ↦ B ^ 2 * scalarReproducingKernel H₂ x z - scalarReproducingKernel H₁ x z
  have hsym (x z : X) : d z x = d x z := by
    simp only [d, scalarReproducingKernel_symm H₂ z x, scalarReproducingKernel_symm H₁ z x]
  have h_op : (B : ℝ) ^ 2 • RKHS.kernel H₂ - RKHS.kernel H₁ =
      TauCeti.positiveDefiniteKernelOperator d := by
    ext x z; simp [scalarReproducingKernel_def, d]
  rw [h_op]
  refine ⟨fun hpsd ↦ ?_, TauCeti.posSemidef_positiveDefiniteKernelOperator⟩
  refine ⟨Matrix.IsHermitian.ext fun x z ↦ hsym x z, fun c ↦ ?_⟩
  have hre := hpsd.re_sum_kernel' c
  have hsum :
      (c.sum fun x w ↦ c.sum fun x' w' ↦
        ⟪TauCeti.positiveDefiniteKernelOperator d x' x w, w'⟫_ℝ) =
      c.sum fun x w ↦ c.sum fun x' w' ↦ star w * d x x' * w' := by
    refine Finsupp.sum_congr fun x w ↦ Finsupp.sum_congr fun x' w' ↦ ?_
    simp only [TauCeti.positiveDefiniteKernelOperator_apply, RCLike.inner_apply, conj_trivial,
      star_trivial, hsym x x']
    ring
  simpa only [RCLike.re_to_real, hsum] using hre

/-- **RKHS Subset Inclusion Theorem**: for any two real scalar reproducing kernel Hilbert spaces
`H₁` and `H₂` on `X`, every function in `H₁` belongs to `H₂` if and only if there exists a
constant `B : ℝ` such that $B^2 k_2 - k_1$ is a positive semidefinite kernel. -/
theorem rkhs_subset_inclusion_iff_exists_posSemidef
    (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [RKHS ℝ H₁ X ℝ] [RKHS ℝ H₂ X ℝ] :
    (∀ f₁ : H₁, ∃ f₂ : H₂, ⇑f₂ = ⇑f₁) ↔
      ∃ B : ℝ, Matrix.PosSemidef
        (fun x z : X ↦
          B ^ 2 * scalarReproducingKernel H₂ x z - scalarReproducingKernel H₁ x z) := by
  rw [RKHS.forall_exists_coe_eq_iff_exists_posSemidef]
  refine ⟨fun ⟨B, _, hpsd⟩ ↦ ⟨B, (posSemidef_smul_kernel_sub_iff_scalar H₁ H₂ B).mp hpsd⟩,
    fun ⟨B, hpsd⟩ ↦ ⟨|B|, abs_nonneg B, ?_⟩⟩
  refine (posSemidef_smul_kernel_sub_iff_scalar H₁ H₂ |B|).mpr ?_
  simpa only [sq_abs] using hpsd

/-- Set-theoretic formulation of the RKHS Subset Inclusion Theorem:
$\mathcal{H}_{k_1} \subseteq \mathcal{H}_{k_2}$ as subsets of $\mathbb{R}^{\mathcal{X}}$ if and
only if there exists $B \in \mathbb{R}$ such that $B^2 k_2 - k_1$ is positive semidefinite. -/
theorem rkhs_function_subset_iff_exists_posSemidef
    (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [RKHS ℝ H₁ X ℝ] [RKHS ℝ H₂ X ℝ] :
    ({f : X → ℝ | ∃ h₁ : H₁, ⇑h₁ = f} ⊆ {f : X → ℝ | ∃ h₂ : H₂, ⇑h₂ = f}) ↔
      ∃ B : ℝ, Matrix.PosSemidef
        (fun x z : X ↦
          B ^ 2 * scalarReproducingKernel H₂ x z - scalarReproducingKernel H₁ x z) := by
  rw [← rkhs_subset_inclusion_iff_exists_posSemidef]
  refine ⟨fun hsub f₁ ↦ hsub ⟨f₁, rfl⟩, fun h f ⟨f₁, hf₁⟩ ↦ ?_⟩
  obtain ⟨f₂, hf₂⟩ := h f₁
  exact ⟨f₂, hf₂.trans hf₁⟩

end SubsetInclusion

end Papers.arxiv_2208_03761
