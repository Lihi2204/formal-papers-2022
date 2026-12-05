module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "Conserved currents from
   nonlocal constants in relativistic scalar field theories", arXiv:2208.04442 (v1),
   https://arxiv.org/abs/2208.04442. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SmoothBoundary.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import PaperLib.Geometry.GeometricStructures.AffineStructures
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Flat Minkowski Spacetime, Differential Operators, and Scalar Field Lagrangians

Foundational definitions and calculus API on flat `D`-dimensional Minkowski spacetime
`EuclideanSpace ℝ (Fin D)` for relativistic scalar field theories.

## Main declarations

* `Papers.arxiv_2208_04442.minkowskiSign`, `Papers.arxiv_2208_04442.minkowskiMetric`,
  `Papers.arxiv_2208_04442.minkowskiInner`, `Papers.arxiv_2208_04442.raiseIndex`
* `Papers.arxiv_2208_04442.partialCoord`, `Papers.arxiv_2208_04442.spacetimeGrad`,
  `Papers.arxiv_2208_04442.dalembertian`
* `Papers.arxiv_2208_04442.Lagrangian`, `Papers.arxiv_2208_04442.lagrangianFieldDeriv`,
  `Papers.arxiv_2208_04442.lagrangianGradDeriv`,
  `Papers.arxiv_2208_04442.lagrangianCoordDeriv`,
  `Papers.arxiv_2208_04442.lagrangianEval`, `Papers.arxiv_2208_04442.momentumDensity`
* `Papers.arxiv_2208_04442.eulerLagrangeOp`, `Papers.arxiv_2208_04442.IsEulerLagrangeSolOn`,
  `Papers.arxiv_2208_04442.IsConservedCurrentOn`
* `Papers.arxiv_2208_04442.scalingDim`, `Papers.arxiv_2208_04442.IsPosHomogeneous`,
  `Papers.arxiv_2208_04442.mul_deriv_eq_of_isPosHomogeneous`

## Source correspondence

* `manuscript.tex` (`arXiv:2208.04442v1`):
  - Section 1: Minkowski metric `\eta_{\mu\nu}`, Lagrangian density
    eq. (1), Euler-Lagrange field equation eq. (2), conserved current
    eq. (3)
  - Subsection 3.4: scaling dimension `\Delta_D = (D - 2) / 2`, homogeneity
    eq. (22), Euler's homogeneous function theorem
-/

public section

noncomputable section

open scoped ContDiff InnerProductSpace Real Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2208_04442

/-! ### Minkowski Metric on Flat `D`-Dimensional Spacetime -/

section Minkowski

variable {D : ℕ}

/-- Diagonal entry `η_{μμ}` of the `D`-dimensional Minkowski metric in mostly-minus signature
`(+1, -1, ..., -1)`. For `D = 1` this reduces to `+1`. -/
def minkowskiSign (μ : Fin D) : ℝ :=
  if μ.val = 0 then 1 else -1

theorem minkowskiSign_def (μ : Fin D) :
    minkowskiSign μ = if μ.val = 0 then 1 else -1 := by
  rw [minkowskiSign]

@[simp]
theorem minkowskiSign_mul_self (μ : Fin D) : minkowskiSign μ * minkowskiSign μ = 1 := by
  rw [minkowskiSign_def]
  split_ifs <;> norm_num

@[simp]
theorem minkowskiSign_sq (μ : Fin D) : minkowskiSign μ ^ 2 = 1 := by
  rw [sq, minkowskiSign_mul_self]

@[simp]
theorem minkowskiSign_ne_zero (μ : Fin D) : minkowskiSign μ ≠ 0 := by
  rw [minkowskiSign_def]
  split_ifs <;> norm_num

theorem minkowskiSign_zero (h : 0 < D) : minkowskiSign (⟨0, h⟩ : Fin D) = 1 := by
  simp [minkowskiSign_def]

theorem minkowskiSign_of_ne_zero {μ : Fin D} (h : μ.val ≠ 0) : minkowskiSign μ = -1 := by
  simp [minkowskiSign_def, h]

/-- Generalized `D`-dimensional Minkowski metric matrix `η_{μν} = diag(+1, -1, ..., -1)`. -/
def minkowskiMetric (D : ℕ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal (minkowskiSign (D := D))

theorem minkowskiMetric_def (D : ℕ) :
    minkowskiMetric D = Matrix.diagonal (minkowskiSign (D := D)) := by
  rw [minkowskiMetric]

@[simp]
theorem minkowskiMetric_apply (μ ν : Fin D) :
    minkowskiMetric D μ ν = if μ = ν then minkowskiSign μ else 0 := by
  simp [minkowskiMetric_def, Matrix.diagonal_apply]

theorem minkowskiMetric_symm (μ ν : Fin D) :
    minkowskiMetric D μ ν = minkowskiMetric D ν μ := by
  simp only [minkowskiMetric_apply]
  split_ifs with h1 h2
  · subst h1; rfl
  · exact (h2 h1.symm).elim
  · exact (h1 (Eq.symm ‹ν = μ›)).elim
  · rfl

@[simp]
theorem minkowskiMetric_transpose (D : ℕ) : (minkowskiMetric D).transpose = minkowskiMetric D := by
  ext μ ν
  exact minkowskiMetric_symm ν μ

@[simp]
theorem minkowskiMetric_mul_self (D : ℕ) : minkowskiMetric D * minkowskiMetric D = 1 := by
  ext μ ν
  simp only [Matrix.mul_apply, minkowskiMetric_apply, Matrix.one_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs with h
  · simp
  · simp

theorem sum_minkowskiMetric_mul_right (μ : Fin D) (v : Fin D → ℝ) :
    ∑ ν : Fin D, minkowskiMetric D μ ν * v ν = minkowskiSign μ * v μ := by
  simp [minkowskiMetric_apply]

theorem sum_minkowskiMetric_mul_left (ν : Fin D) (v : Fin D → ℝ) :
    ∑ μ : Fin D, v μ * minkowskiMetric D μ ν = v ν * minkowskiSign ν := by
  simp [minkowskiMetric_apply]

theorem sum_minkowskiMetric_diag_mul_self (D : ℕ) :
    ∑ μ : Fin D, ∑ ν : Fin D, minkowskiMetric D μ ν * minkowskiMetric D ν μ = (D : ℝ) := by
  simp [minkowskiMetric_apply]

/-- Minkowski bilinear pairing `η(u, v) = ∑_μ η_{μμ} u^μ v^μ` on `EuclideanSpace ℝ (Fin D)`. -/
def minkowskiInner (u v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ μ : Fin D, minkowskiSign μ * u μ * v μ

theorem minkowskiInner_def (u v : EuclideanSpace ℝ (Fin D)) :
    minkowskiInner u v = ∑ μ : Fin D, minkowskiSign μ * u μ * v μ := by
  rw [minkowskiInner]

theorem minkowskiInner_comm (u v : EuclideanSpace ℝ (Fin D)) :
    minkowskiInner u v = minkowskiInner v u := by
  simp only [minkowskiInner_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

@[simp]
theorem minkowskiInner_zero_left (v : EuclideanSpace ℝ (Fin D)) : minkowskiInner 0 v = 0 := by
  simp [minkowskiInner_def]

@[simp]
theorem minkowskiInner_zero_right (u : EuclideanSpace ℝ (Fin D)) : minkowskiInner u 0 = 0 := by
  simp [minkowskiInner_def]

theorem minkowskiInner_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin D)) :
    minkowskiInner (u₁ + u₂) v = minkowskiInner u₁ v + minkowskiInner u₂ v := by
  simp only [minkowskiInner_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

theorem minkowskiInner_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin D)) :
    minkowskiInner (c • u) v = c * minkowskiInner u v := by
  simp only [minkowskiInner_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- Index raising (equivalently lowering, since `η⁻¹ = η`) via the Minkowski metric:
`(raiseIndex v)^μ = η^{μν} v_ν = η_{μμ} v_μ`. -/
def raiseIndex (v : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm (fun μ ↦ minkowskiSign μ * v μ)

theorem raiseIndex_def (v : EuclideanSpace ℝ (Fin D)) :
    raiseIndex v = (EuclideanSpace.equiv (Fin D) ℝ).symm (fun μ ↦ minkowskiSign μ * v μ) := by
  rw [raiseIndex]

@[simp]
theorem raiseIndex_apply (v : EuclideanSpace ℝ (Fin D)) (μ : Fin D) :
    raiseIndex v μ = minkowskiSign μ * v μ := by
  rw [raiseIndex_def]
  rfl

@[simp]
theorem raiseIndex_raiseIndex (v : EuclideanSpace ℝ (Fin D)) :
    raiseIndex (raiseIndex v) = v := by
  ext μ
  simp only [raiseIndex_apply, ← mul_assoc, minkowskiSign_mul_self, one_mul]

/-- `raiseIndex` as a continuous linear map on `EuclideanSpace ℝ (Fin D)`. -/
def raiseIndexCLM (D : ℕ) : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  LinearMap.toContinuousLinearMap
    { toFun := raiseIndex
      map_add' := fun u v ↦ by
        ext μ
        simp only [raiseIndex_apply, PiLp.add_apply, mul_add]
      map_smul' := fun c v ↦ by
        ext μ
        simp only [raiseIndex_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

@[simp]
theorem raiseIndexCLM_apply (v : EuclideanSpace ℝ (Fin D)) :
    raiseIndexCLM D v = raiseIndex v := by
  rw [raiseIndexCLM]
  rfl

theorem contDiff_raiseIndex {n : WithTop ℕ∞} :
    ContDiff ℝ n (raiseIndex (D := D)) := by
  have heq : (raiseIndex (D := D)) = (raiseIndexCLM D : _ → _) := by
    funext v; simp
  rw [heq]
  exact (raiseIndexCLM D).contDiff

theorem differentiable_raiseIndex : Differentiable ℝ (raiseIndex (D := D)) :=
  (contDiff_raiseIndex (n := 1)).differentiable (by simp)

theorem inner_raiseIndex_eq_minkowskiInner (u v : EuclideanSpace ℝ (Fin D)) :
    ⟪raiseIndex u, v⟫_ℝ = minkowskiInner u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, minkowskiInner_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [star_trivial, raiseIndex_apply]
  ring

theorem inner_eq_sum_mul (u v : EuclideanSpace ℝ (Fin D)) :
    ⟪u, v⟫_ℝ = ∑ μ : Fin D, u μ * v μ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp [mul_comm]

theorem contDiff_minkowskiInner_self {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin D) ↦ minkowskiInner x x) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin D) ↦ minkowskiInner x x) =
      fun x ↦ ∑ μ : Fin D, minkowskiSign μ * x μ * x μ := by
    funext x; exact minkowskiInner_def x x
  rw [heq]
  refine ContDiff.sum fun μ _ ↦ ?_
  have hproj : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin D) ↦ x μ) :=
    (EuclideanSpace.proj μ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).contDiff
  exact (contDiff_const.mul hproj).mul hproj

end Minkowski

/-! ### Coordinate Partial Derivatives, Spacetime Gradient, and d'Alembertian -/

section PartialCalculus

variable {D : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate partial derivative `∂_μ f(x)` along the `μ`-th standard basis vector of
`EuclideanSpace ℝ (Fin D)`. -/
def partialCoord (μ : Fin D) (f : EuclideanSpace ℝ (Fin D) → E)
    (x : EuclideanSpace ℝ (Fin D)) : E :=
  fderiv ℝ f x (EuclideanSpace.single μ 1)

theorem partialCoord_def (μ : Fin D) (f : EuclideanSpace ℝ (Fin D) → E)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialCoord μ f x = fderiv ℝ f x (EuclideanSpace.single μ 1) := by
  rw [partialCoord]

theorem partialCoord_congr_eventuallyEq {f g : EuclideanSpace ℝ (Fin D) → E}
    {x : EuclideanSpace ℝ (Fin D)} (μ : Fin D) (h : f =ᶠ[𝓝 x] g) :
    partialCoord μ f x = partialCoord μ g x := by
  simp only [partialCoord_def, h.fderiv_eq]

@[simp]
theorem partialCoord_const (μ : Fin D) (c : E) (x : EuclideanSpace ℝ (Fin D)) :
    partialCoord μ (fun _ ↦ c) x = 0 := by
  simp [partialCoord_def]

theorem partialCoord_add {f g : EuclideanSpace ℝ (Fin D) → E} {x : EuclideanSpace ℝ (Fin D)}
    (μ : Fin D) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialCoord μ (fun y ↦ f y + g y) x = partialCoord μ f x + partialCoord μ g x := by
  simp [partialCoord_def, fderiv_fun_add hf hg]

theorem partialCoord_sub {f g : EuclideanSpace ℝ (Fin D) → E} {x : EuclideanSpace ℝ (Fin D)}
    (μ : Fin D) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialCoord μ (fun y ↦ f y - g y) x = partialCoord μ f x - partialCoord μ g x := by
  simp [partialCoord_def, fderiv_fun_sub hf hg]

theorem partialCoord_neg (μ : Fin D) (f : EuclideanSpace ℝ (Fin D) → E)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialCoord μ (fun y ↦ -f y) x = -partialCoord μ f x := by
  simp [partialCoord_def, fderiv_fun_neg]

theorem partialCoord_const_smul (μ : Fin D) (c : ℝ) (f : EuclideanSpace ℝ (Fin D) → E)
    {x : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f x) :
    partialCoord μ (fun y ↦ c • f y) x = c • partialCoord μ f x := by
  have h : HasFDerivAt (fun y ↦ c • f y) (c • fderiv ℝ f x) x := hf.hasFDerivAt.const_smul c
  rw [partialCoord_def, h.fderiv, partialCoord_def]
  rfl

theorem partialCoord_const_mul (μ : Fin D) (c : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    {x : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f x) :
    partialCoord μ (fun y ↦ c * f y) x = c * partialCoord μ f x := by
  simpa [smul_eq_mul] using partialCoord_const_smul μ c f hf

theorem partialCoord_mul {f g : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (μ : Fin D) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialCoord μ (fun y ↦ f y * g y) x =
      partialCoord μ f x * g x + f x * partialCoord μ g x := by
  simp only [partialCoord_def, fderiv_fun_mul hf hg, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem partialCoord_smul {f : EuclideanSpace ℝ (Fin D) → ℝ} {g : EuclideanSpace ℝ (Fin D) → E}
    {x : EuclideanSpace ℝ (Fin D)} (μ : Fin D)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialCoord μ (fun y ↦ f y • g y) x =
      partialCoord μ f x • g x + f x • partialCoord μ g x := by
  simp [partialCoord_def, fderiv_fun_smul hf hg, add_comm]

theorem partialCoord_comp_real {g : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (μ : Fin D)
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    partialCoord μ (fun y ↦ g (f y)) x = deriv g (f x) * partialCoord μ f x := by
  have hcomp : HasFDerivAt (fun y ↦ g (f y))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g (f x))).comp (fderiv ℝ f x)) x :=
    (hg.hasDerivAt.hasFDerivAt).comp x hf.hasFDerivAt
  rw [partialCoord_def, hcomp.fderiv]
  simp [partialCoord_def, smul_eq_mul, mul_comm]

theorem partialCoord_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin D) → E} {x : EuclideanSpace ℝ (Fin D)} (μ : Fin D)
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    partialCoord μ (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialCoord μ (f k) x := by
  simp [partialCoord_def, fderiv_fun_sum hf]

@[simp]
theorem partialCoord_coord_self (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    partialCoord μ (fun y : EuclideanSpace ℝ (Fin D) ↦ y μ) x = 1 := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ y μ)
      (EuclideanSpace.proj μ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj μ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).hasFDerivAt
  rw [partialCoord_def, h.fderiv]
  simp

theorem partialCoord_coord_of_ne {μ ν : Fin D} (h : μ ≠ ν) (x : EuclideanSpace ℝ (Fin D)) :
    partialCoord μ (fun y : EuclideanSpace ℝ (Fin D) ↦ y ν) x = 0 := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ y ν)
      (EuclideanSpace.proj ν : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj ν : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).hasFDerivAt
  rw [partialCoord_def, hd.fderiv]
  simp [h.symm]

theorem partialCoord_coord (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    partialCoord μ (fun y : EuclideanSpace ℝ (Fin D) ↦ y ν) x = if μ = ν then 1 else 0 := by
  split_ifs with h
  · subst h; exact partialCoord_coord_self μ x
  · exact partialCoord_coord_of_ne h x

theorem partialCoord_minkowskiInner_self (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    partialCoord μ (fun y : EuclideanSpace ℝ (Fin D) ↦ minkowskiInner y y) x =
      2 * minkowskiSign μ * x μ := by
  have heq : (fun y : EuclideanSpace ℝ (Fin D) ↦ minkowskiInner y y) =
      fun y ↦ ∑ ν : Fin D, minkowskiSign ν * y ν * y ν := by
    funext y; exact minkowskiInner_def y y
  rw [heq, partialCoord_finset_sum]
  · have hterm : ∀ ν : Fin D,
        partialCoord μ (fun y : EuclideanSpace ℝ (Fin D) ↦ minkowskiSign ν * y ν * y ν) x =
          if μ = ν then 2 * minkowskiSign μ * x μ else 0 := fun ν ↦ by
      have hp : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ y ν) x :=
        (EuclideanSpace.proj ν : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt
      rw [partialCoord_mul μ (hp.const_mul _) hp, partialCoord_const_mul μ _ _ hp,
        partialCoord_coord μ ν x]
      split_ifs with h
      · subst h; ring
      · ring
    simp [hterm]
  · intro ν _
    have hp : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ y ν) x :=
      (EuclideanSpace.proj ν : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt
    exact (hp.const_mul _).mul hp

theorem fderiv_apply_eq_sum_partialCoord {f : EuclideanSpace ℝ (Fin D) → E}
    (x v : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ f x v = ∑ μ : Fin D, v μ • partialCoord μ f x := by
  have hv : v = ∑ μ : Fin D, v μ • EuclideanSpace.single μ (1 : ℝ) := by
    ext ν
    simp [WithLp.ofLp_sum, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, partialCoord_def]

theorem contDiffAt_partialCoord {n : ℕ∞} {f : EuclideanSpace ℝ (Fin D) → E}
    {x : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ (n + 1) f x) (μ : Fin D) :
    ContDiffAt ℝ n (partialCoord μ f) x := by
  have h1 : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv_right (by norm_cast)
  exact h1.clm_apply contDiffAt_const

theorem differentiableAt_partialCoord {f : EuclideanSpace ℝ (Fin D) → E}
    {x : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 2 f x) (μ : Fin D) :
    DifferentiableAt ℝ (partialCoord μ f) x :=
  (contDiffAt_partialCoord (n := 1) hf μ).differentiableAt (by simp)

theorem partialCoord_comm {f : EuclideanSpace ℝ (Fin D) → E}
    {x : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 2 f x) (μ ν : Fin D) :
    partialCoord μ (partialCoord ν f) x = partialCoord ν (partialCoord μ f) x := by
  have hsym := hf.isSymmSndFDerivAt (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hfunν : partialCoord ν f =
      (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single ν 1)) ∘ fderiv ℝ f := by
    funext y; exact partialCoord_def ν f y
  have hfunμ : partialCoord μ f =
      (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single μ 1)) ∘ fderiv ℝ f := by
    funext y; exact partialCoord_def μ f y
  have h1 : HasFDerivAt (partialCoord ν f)
      ((ContinuousLinearMap.apply ℝ E (EuclideanSpace.single ν 1)).comp
        (fderiv ℝ (fderiv ℝ f) x)) x := by
    rw [hfunν]
    exact (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single ν 1)).hasFDerivAt.comp x
      hfd.hasFDerivAt
  have h2 : HasFDerivAt (partialCoord μ f)
      ((ContinuousLinearMap.apply ℝ E (EuclideanSpace.single μ 1)).comp
        (fderiv ℝ (fderiv ℝ f) x)) x := by
    rw [hfunμ]
    exact (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single μ 1)).hasFDerivAt.comp x
      hfd.hasFDerivAt
  rw [partialCoord_def, h1.fderiv, partialCoord_def, h2.fderiv]
  exact hsym.eq (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1)

theorem divVec_eq_sum_partialCoord
    {F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (hF : DifferentiableAt ℝ F x) :
    TauCeti.PDE.divVec F x = ∑ μ : Fin D, partialCoord μ (fun y ↦ F y μ) x := by
  simpa only [partialCoord_def] using TauCeti.PDE.divVec_eq_sum_single hF

/-- Covariant spacetime gradient `∂φ(x) = (∂_0 φ(x), ..., ∂_{D-1} φ(x))` of a real scalar field
`φ : EuclideanSpace ℝ (Fin D) → ℝ`. -/
def spacetimeGrad (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm (fun μ ↦ partialCoord μ φ x)

theorem spacetimeGrad_def (φ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeGrad φ x =
      (EuclideanSpace.equiv (Fin D) ℝ).symm (fun μ ↦ partialCoord μ φ x) := by
  rw [spacetimeGrad]

@[simp]
theorem spacetimeGrad_apply (φ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D))
    (μ : Fin D) : spacetimeGrad φ x μ = partialCoord μ φ x := by
  rw [spacetimeGrad_def]
  rfl

theorem spacetimeGrad_congr_eventuallyEq {φ ψ : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (h : φ =ᶠ[𝓝 x] ψ) :
    spacetimeGrad φ x = spacetimeGrad ψ x := by
  ext μ
  exact partialCoord_congr_eventuallyEq μ h

theorem contDiffAt_spacetimeGrad {n : ℕ∞} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hφ : ContDiffAt ℝ (n + 1) φ x) :
    ContDiffAt ℝ n (spacetimeGrad φ) x := by
  have hpi : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin D) ↦ fun μ : Fin D ↦
      partialCoord μ φ y) x :=
    contDiffAt_pi.mpr fun μ ↦ contDiffAt_partialCoord hφ μ
  exact (EuclideanSpace.equiv (Fin D) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
    x hpi

theorem differentiableAt_spacetimeGrad {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (spacetimeGrad φ) x :=
  (contDiffAt_spacetimeGrad (n := 1) hφ).differentiableAt (by simp)

/-- d'Alembertian operator `□ φ(x) = ∂^μ ∂_μ φ(x) = ∑_μ η_{μμ} ∂_μ ∂_μ φ(x)`. -/
def dalembertian (φ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ μ : Fin D, minkowskiSign μ * partialCoord μ (partialCoord μ φ) x

theorem dalembertian_def (φ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    dalembertian φ x = ∑ μ : Fin D, minkowskiSign μ * partialCoord μ (partialCoord μ φ) x := by
  rw [dalembertian]

theorem dalembertian_eq_divVec_raiseIndex_spacetimeGrad {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hφ : ContDiffAt ℝ 2 φ x) :
    dalembertian φ x = TauCeti.PDE.divVec (fun y ↦ raiseIndex (spacetimeGrad φ y)) x := by
  have hdiff : DifferentiableAt ℝ (fun y ↦ raiseIndex (spacetimeGrad φ y)) x :=
    differentiable_raiseIndex.differentiableAt.comp x (differentiableAt_spacetimeGrad hφ)
  rw [divVec_eq_sum_partialCoord hdiff, dalembertian_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [raiseIndex_apply, spacetimeGrad_apply]
  exact (partialCoord_const_mul μ (minkowskiSign μ) (partialCoord μ φ)
    (differentiableAt_partialCoord hφ μ)).symm

end PartialCalculus

/-! ### First-Order Scalar Field Lagrangians and Euler-Lagrange Equations -/

section LagrangianTheory

variable {D : ℕ}

/-- First-order scalar field Lagrangian density `L(x, u, p)` depending on spacetime position
`x ∈ ℝ^D`, field value `u = φ(x) ∈ ℝ`, and covariant spacetime gradient `p = ∂φ(x) ∈ ℝ^D`. -/
abbrev Lagrangian (D : ℕ) : Type :=
  EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) → ℝ

/-- Partial derivative `δL/δφ(x, u, p)` with respect to the field value slot `u`. -/
def lagrangianFieldDeriv (L : Lagrangian D) (x : EuclideanSpace ℝ (Fin D)) (u : ℝ)
    (p : EuclideanSpace ℝ (Fin D)) : ℝ :=
  deriv (fun v ↦ L (x, v, p)) u

theorem lagrangianFieldDeriv_def (L : Lagrangian D) (x : EuclideanSpace ℝ (Fin D)) (u : ℝ)
    (p : EuclideanSpace ℝ (Fin D)) :
    lagrangianFieldDeriv L x u p = deriv (fun v ↦ L (x, v, p)) u := by
  rw [lagrangianFieldDeriv]

/-- Partial derivative `δL/δ(∂_μ φ)(x, u, p)` with respect to the `μ`-th gradient slot `p_μ`. -/
def lagrangianGradDeriv (L : Lagrangian D) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) (u : ℝ)
    (p : EuclideanSpace ℝ (Fin D)) : ℝ :=
  fderiv ℝ (fun q ↦ L (x, u, q)) p (EuclideanSpace.single μ 1)

theorem lagrangianGradDeriv_def (L : Lagrangian D) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D))
    (u : ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    lagrangianGradDeriv L μ x u p =
      fderiv ℝ (fun q ↦ L (x, u, q)) p (EuclideanSpace.single μ 1) := by
  rw [lagrangianGradDeriv]

/-- Explicit spacetime partial derivative `δL/δx^μ(x, u, p)` holding `u` and `p` fixed. -/
def lagrangianCoordDeriv (L : Lagrangian D) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) (u : ℝ)
    (p : EuclideanSpace ℝ (Fin D)) : ℝ :=
  fderiv ℝ (fun y ↦ L (y, u, p)) x (EuclideanSpace.single μ 1)

theorem lagrangianCoordDeriv_def (L : Lagrangian D) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D))
    (u : ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    lagrangianCoordDeriv L μ x u p =
      fderiv ℝ (fun y ↦ L (y, u, p)) x (EuclideanSpace.single μ 1) := by
  rw [lagrangianCoordDeriv]

/-- Evaluation of `L` along a field `φ`: `x ↦ L(x, φ(x), ∂φ(x))`. -/
def lagrangianEval (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  L (x, φ x, spacetimeGrad φ x)

theorem lagrangianEval_def (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    lagrangianEval L φ x = L (x, φ x, spacetimeGrad φ x) := by
  rw [lagrangianEval]

/-- Canonical momentum vector field `(δL/δ(∂_μ φ))(x, φ(x), ∂φ(x))`. -/
def momentumDensity (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm
    (fun μ ↦ lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x))

theorem momentumDensity_def (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    momentumDensity L φ x = (EuclideanSpace.equiv (Fin D) ℝ).symm
      (fun μ ↦ lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x)) := by
  rw [momentumDensity]

@[simp]
theorem momentumDensity_apply (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (μ : Fin D) :
    momentumDensity L φ x μ = lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) := by
  rw [momentumDensity_def]
  rfl

/-- Euler-Lagrange variational operator `δL/δφ - ∂_μ(δL/δ(∂_μ φ))`. -/
def eulerLagrangeOp (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  lagrangianFieldDeriv L x (φ x) (spacetimeGrad φ x) -
    TauCeti.PDE.divVec (momentumDensity L φ) x

theorem eulerLagrangeOp_def (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    eulerLagrangeOp L φ x =
      lagrangianFieldDeriv L x (φ x) (spacetimeGrad φ x) -
        TauCeti.PDE.divVec (momentumDensity L φ) x := by
  rw [eulerLagrangeOp]

/-- A field `φ` solves the Euler-Lagrange field equation for `L` on `Ω` if
`δL/δφ - ∂_μ(δL/δ(∂_μ φ)) = 0` at every `x ∈ Ω`. -/
def IsEulerLagrangeSolOn (L : Lagrangian D) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  ∀ x ∈ Ω, eulerLagrangeOp L φ x = 0

theorem isEulerLagrangeSolOn_def (L : Lagrangian D) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) :
    IsEulerLagrangeSolOn L Ω φ = ∀ x ∈ Ω, eulerLagrangeOp L φ x = 0 := by
  rw [IsEulerLagrangeSolOn]

@[simp]
theorem isEulerLagrangeSolOn_iff (L : Lagrangian D) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) :
    IsEulerLagrangeSolOn L Ω φ ↔ ∀ x ∈ Ω, eulerLagrangeOp L φ x = 0 := by
  rw [isEulerLagrangeSolOn_def]

/-- A spacetime `D`-vector field `j` is a conserved current on `Ω` if its divergence vanishes at
every `x ∈ Ω`. -/
def IsConservedCurrentOn (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (j : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) : Prop :=
  ∀ x ∈ Ω, TauCeti.PDE.divVec j x = 0

theorem isConservedCurrentOn_def (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (j : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) :
    IsConservedCurrentOn Ω j = ∀ x ∈ Ω, TauCeti.PDE.divVec j x = 0 := by
  rw [IsConservedCurrentOn]

@[simp]
theorem isConservedCurrentOn_iff (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (j : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) :
    IsConservedCurrentOn Ω j ↔ ∀ x ∈ Ω, TauCeti.PDE.divVec j x = 0 := by
  rw [isConservedCurrentOn_def]

/-- Partial derivatives of `L` recover the Fréchet derivative of `L` on product tangent vectors. -/
theorem fderiv_lagrangian_apply {L : Lagrangian D}
    {x : EuclideanSpace ℝ (Fin D)} {u : ℝ} {p : EuclideanSpace ℝ (Fin D)}
    (hL : DifferentiableAt ℝ L (x, u, p))
    (dx : EuclideanSpace ℝ (Fin D)) (du : ℝ) (dp : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ L (x, u, p) (dx, du, dp) =
      (∑ μ : Fin D, lagrangianCoordDeriv L μ x u p * dx μ) +
        lagrangianFieldDeriv L x u p * du +
        ∑ μ : Fin D, lagrangianGradDeriv L μ x u p * dp μ := by
  let F := fderiv ℝ L (x, u, p)
  have hcoord : ∀ μ : Fin D,
      lagrangianCoordDeriv L μ x u p = F (EuclideanSpace.single μ 1, 0, 0) := fun μ ↦ by
    have hinj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ (y, u, p))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))).prod
          ((0 : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).prod
            (0 : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)))) x :=
      (hasFDerivAt_id x).prodMk ((hasFDerivAt_const u x).prodMk (hasFDerivAt_const p x))
    have hcomp : HasFDerivAt (fun y ↦ L (y, u, p))
        (F.comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))).prod
          ((0 : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).prod
            (0 : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D))))) x :=
      hL.hasFDerivAt.comp x hinj
    rw [lagrangianCoordDeriv_def, hcomp.fderiv]
    rfl
  have hfield : lagrangianFieldDeriv L x u p = F (0, 1, 0) := by
    have hinj : HasDerivAt (fun v : ℝ ↦ (x, v, p)) ((0 : EuclideanSpace ℝ (Fin D)), 1,
        (0 : EuclideanSpace ℝ (Fin D))) u :=
      (hasDerivAt_const u x).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u p))
    have hcomp : HasDerivAt (fun v : ℝ ↦ L (x, v, p)) (F (0, 1, 0)) u :=
      hL.hasFDerivAt.comp_hasDerivAt u hinj
    rw [lagrangianFieldDeriv_def, hcomp.deriv]
  have hgrad : ∀ μ : Fin D,
      lagrangianGradDeriv L μ x u p = F (0, 0, EuclideanSpace.single μ 1) := fun μ ↦ by
    have hinj : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin D) ↦ (x, u, q))
        ((0 : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)).prod
          ((0 : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))))) p :=
      (hasFDerivAt_const x p).prodMk ((hasFDerivAt_const u p).prodMk (hasFDerivAt_id p))
    have hcomp : HasFDerivAt (fun q ↦ L (x, u, q))
        (F.comp ((0 : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)).prod
          ((0 : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D)))))) p :=
      hL.hasFDerivAt.comp p hinj
    rw [lagrangianGradDeriv_def, hcomp.fderiv]
    rfl
  have hdx : dx = ∑ μ : Fin D, dx μ • EuclideanSpace.single μ (1 : ℝ) := by
    ext ν; simp [WithLp.ofLp_sum, Pi.single_apply]
  have hdp : dp = ∑ μ : Fin D, dp μ • EuclideanSpace.single μ (1 : ℝ) := by
    ext ν; simp [WithLp.ofLp_sum, Pi.single_apply]
  have hsplit : (dx, du, dp) =
      (∑ μ : Fin D, dx μ • (EuclideanSpace.single μ (1 : ℝ), (0 : ℝ),
        (0 : EuclideanSpace ℝ (Fin D)))) +
      du • ((0 : EuclideanSpace ℝ (Fin D)), (1 : ℝ), (0 : EuclideanSpace ℝ (Fin D))) +
      (∑ μ : Fin D, dp μ • ((0 : EuclideanSpace ℝ (Fin D)), (0 : ℝ),
        EuclideanSpace.single μ (1 : ℝ))) := by
    ext μ
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, PiLp.add_apply, WithLp.ofLp_sum,
        Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_zero, add_zero]
      conv_lhs => rw [hdx]
      simp [WithLp.ofLp_sum, Pi.single_apply]
    · simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd,
        Prod.smul_fst, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add, mul_one, add_zero]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, PiLp.add_apply, WithLp.ofLp_sum,
        Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_zero]
      conv_lhs => rw [hdp]
      simp [WithLp.ofLp_sum, Pi.single_apply]
  change F (dx, du, dp) = _
  conv_lhs => rw [hsplit]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, hcoord, hfield, hgrad]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _
    · exact mul_comm _ _
  · refine Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _

/-- Chain rule for `t ↦ L(γx t, γu t, γp t)`. -/
theorem hasDerivAt_lagrangian_comp {L : Lagrangian D}
    {γx : ℝ → EuclideanSpace ℝ (Fin D)} {γu : ℝ → ℝ} {γp : ℝ → EuclideanSpace ℝ (Fin D)}
    {vx : EuclideanSpace ℝ (Fin D)} {vu : ℝ} {vp : EuclideanSpace ℝ (Fin D)} {t : ℝ}
    (hL : DifferentiableAt ℝ L (γx t, γu t, γp t))
    (hx : HasDerivAt γx vx t) (hu : HasDerivAt γu vu t) (hp : HasDerivAt γp vp t) :
    HasDerivAt (fun s ↦ L (γx s, γu s, γp s))
      ((∑ μ : Fin D, lagrangianCoordDeriv L μ (γx t) (γu t) (γp t) * vx μ) +
        lagrangianFieldDeriv L (γx t) (γu t) (γp t) * vu +
        ∑ μ : Fin D, lagrangianGradDeriv L μ (γx t) (γu t) (γp t) * vp μ) t := by
  have hγ := hx.hasFDerivAt.prodMk (hu.hasFDerivAt.prodMk hp.hasFDerivAt)
  have hcomp : HasDerivAt (fun s ↦ L (γx s, γu s, γp s))
      (fderiv ℝ L (γx t, γu t, γp t) (vx, vu, vp)) t := by
    simpa [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
      (hL.hasFDerivAt.comp t hγ).hasDerivAt
  rwa [fderiv_lagrangian_apply hL vx vu vp] at hcomp

/-- Total coordinate partial derivative of `x ↦ L(x, φ(x), ∂φ(x))`. -/
theorem partialCoord_lagrangianEval {L : Lagrangian D} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (μ : Fin D)
    (hL : DifferentiableAt ℝ L (x, φ x, spacetimeGrad φ x)) (hφ : ContDiffAt ℝ 2 φ x) :
    partialCoord μ (lagrangianEval L φ) x =
      lagrangianCoordDeriv L μ x (φ x) (spacetimeGrad φ x) +
        lagrangianFieldDeriv L x (φ x) (spacetimeGrad φ x) * partialCoord μ φ x +
        ∑ α : Fin D, lagrangianGradDeriv L α x (φ x) (spacetimeGrad φ x) *
          partialCoord μ (partialCoord α φ) x := by
  have hφ1 : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have hgrad : DifferentiableAt ℝ (spacetimeGrad φ) x := differentiableAt_spacetimeGrad hφ
  have harg : DifferentiableAt ℝ (fun y ↦ (y, φ y, spacetimeGrad φ y)) x :=
    differentiableAt_id.prodMk (hφ1.prodMk hgrad)
  have hcomp : HasFDerivAt (lagrangianEval L φ)
      ((fderiv ℝ L (x, φ x, spacetimeGrad φ x)).comp
        (fderiv ℝ (fun y ↦ (y, φ y, spacetimeGrad φ y)) x)) x :=
    hL.hasFDerivAt.comp x harg.hasFDerivAt
  rw [partialCoord_def, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hprod : fderiv ℝ (fun y ↦ (y, φ y, spacetimeGrad φ y)) x (EuclideanSpace.single μ 1) =
      (EuclideanSpace.single μ 1, partialCoord μ φ x,
        fderiv ℝ (spacetimeGrad φ) x (EuclideanSpace.single μ 1)) := by
    have h1 : HasFDerivAt (fun y ↦ (y, φ y, spacetimeGrad φ y))
        ((ContinuousLinearMap.id ℝ _).prod
          ((fderiv ℝ φ x).prod (fderiv ℝ (spacetimeGrad φ) x))) x :=
      (hasFDerivAt_id x).prodMk (hφ1.hasFDerivAt.prodMk hgrad.hasFDerivAt)
    rw [h1.fderiv]
    rfl
  rw [hprod, fderiv_lagrangian_apply hL]
  congr 1
  · congr 1
    · rw [Finset.sum_eq_single μ]
      · simp
      · intro ν _ hν
        simp [hν]
      · intro h; exact (h (Finset.mem_univ μ)).elim
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    have hproj : HasFDerivAt (partialCoord α φ)
        ((EuclideanSpace.proj α).comp (fderiv ℝ (spacetimeGrad φ) x)) x :=
      (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).hasFDerivAt.comp x
        hgrad.hasFDerivAt
    rw [partialCoord_def, hproj.fderiv]
    rfl

theorem contDiffAt_lagrangianFieldDeriv {n : ℕ∞} {L : Lagrangian D}
    {z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D)}
    (hL : ContDiffAt ℝ (n + 1) L z) :
    ContDiffAt ℝ n (fun w : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
      lagrangianFieldDeriv L w.1 w.2.1 w.2.2) z := by
  have hL1 : ContDiffAt ℝ 1 L z := hL.of_le (le_add_of_nonneg_left (OrderBot.bot_le _))
  have heq : (fun w : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
      lagrangianFieldDeriv L w.1 w.2.1 w.2.2) =ᶠ[𝓝 z]
      (fun w ↦ fderiv ℝ L w (0, 1, 0)) := by
    filter_upwards [hL1.eventually (by simp)] with w hw
    have hLw : DifferentiableAt ℝ L w := hw.differentiableAt (by simp)
    have h := fderiv_lagrangian_apply hLw 0 1 0
    simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, mul_one, add_zero] at h
    exact h.symm
  exact ((hL.fderiv_right (by norm_cast)).clm_apply contDiffAt_const).congr_of_eventuallyEq heq

theorem contDiffAt_lagrangianGradDeriv {n : ℕ∞} {L : Lagrangian D} (μ : Fin D)
    {z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D)}
    (hL : ContDiffAt ℝ (n + 1) L z) :
    ContDiffAt ℝ n (fun w : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
      lagrangianGradDeriv L μ w.1 w.2.1 w.2.2) z := by
  have hL1 : ContDiffAt ℝ 1 L z := hL.of_le (le_add_of_nonneg_left (OrderBot.bot_le _))
  have heq : (fun w : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
      lagrangianGradDeriv L μ w.1 w.2.1 w.2.2) =ᶠ[𝓝 z]
      (fun w ↦ fderiv ℝ L w (0, 0, EuclideanSpace.single μ 1)) := by
    filter_upwards [hL1.eventually (by simp)] with w hw
    have hLw : DifferentiableAt ℝ L w := hw.differentiableAt (by simp)
    have h := fderiv_lagrangian_apply hLw 0 0 (EuclideanSpace.single μ 1)
    simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add] at h
    rw [Finset.sum_eq_single μ] at h
    · have hsingle : (EuclideanSpace.single μ (1 : ℝ)) μ = 1 := by simp
      rw [hsingle, mul_one] at h
      exact h.symm
    · intro ν _ hν
      have hsingle : (EuclideanSpace.single μ (1 : ℝ)) ν = 0 := by simp [hν]
      rw [hsingle, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ μ)).elim
  exact ((hL.fderiv_right (by norm_cast)).clm_apply contDiffAt_const).congr_of_eventuallyEq heq

theorem contDiffAt_momentumDensity {n : ℕ∞} {L : Lagrangian D}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hL : ContDiffAt ℝ (n + 1) L (x, φ x, spacetimeGrad φ x))
    (hφ : ContDiffAt ℝ (n + 1) φ x) :
    ContDiffAt ℝ n (momentumDensity L φ) x := by
  have harg : ContDiffAt ℝ n (fun y ↦ (y, φ y, spacetimeGrad φ y)) x :=
    contDiffAt_id.prodMk ((hφ.of_le le_self_add).prodMk (contDiffAt_spacetimeGrad hφ))
  have hpi : ContDiffAt ℝ n (fun y ↦ fun μ : Fin D ↦
      lagrangianGradDeriv L μ y (φ y) (spacetimeGrad φ y)) x := by
    refine contDiffAt_pi.mpr fun μ ↦ ?_
    change ContDiffAt ℝ n
      ((fun w : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
        lagrangianGradDeriv L μ w.1 w.2.1 w.2.2) ∘
        fun y ↦ (y, φ y, spacetimeGrad φ y)) x
    exact (contDiffAt_lagrangianGradDeriv μ hL).comp x harg
  exact (EuclideanSpace.equiv (Fin D) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
    x hpi

theorem differentiableAt_momentumDensity {L : Lagrangian D}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hL : ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (momentumDensity L φ) x :=
  (contDiffAt_momentumDensity (n := 1) hL hφ).differentiableAt (by simp)

end LagrangianTheory

/-! ### Scaling Dimension and Euler's Homogeneous Function Theorem -/

section Homogeneity

/-- Canonical scalar-field scaling dimension `Δ_D = (D - 2) / 2` in `D` spacetime dimensions. -/
def scalingDim (D : ℕ) : ℝ :=
  ((D : ℝ) - 2) / 2

theorem scalingDim_def (D : ℕ) : scalingDim D = ((D : ℝ) - 2) / 2 := by
  rw [scalingDim]

theorem scalingDim_ne_zero {D : ℕ} (hD : D ≠ 2) : scalingDim D ≠ 0 := by
  rw [scalingDim_def]
  have h : (D : ℝ) ≠ 2 := by exact_mod_cast hD
  intro h0
  apply h
  linarith

@[simp]
theorem scalingDim_one : scalingDim 1 = -(1 / 2 : ℝ) := by
  norm_num [scalingDim_def]

@[simp]
theorem scalingDim_four : scalingDim 4 = 1 := by
  norm_num [scalingDim_def]

/-- Positive homogeneity of degree `k`: `U (s * u) = s ^ k * U u` for all `u ∈ ℝ` and `s > 0`.
Using `s > 0` avoids real-power branch pathologies for fractional or negative degrees `k`. -/
def IsPosHomogeneous (k : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ (u : ℝ) (s : ℝ), 0 < s → U (s * u) = s ^ k * U u

theorem isPosHomogeneous_def (k : ℝ) (U : ℝ → ℝ) :
    IsPosHomogeneous k U = ∀ (u : ℝ) (s : ℝ), 0 < s → U (s * u) = s ^ k * U u := by
  rw [IsPosHomogeneous]

@[simp]
theorem isPosHomogeneous_iff (k : ℝ) (U : ℝ → ℝ) :
    IsPosHomogeneous k U ↔ ∀ (u : ℝ) (s : ℝ), 0 < s → U (s * u) = s ^ k * U u := by
  rw [isPosHomogeneous_def]

/-- Local Euler identity for positively homogeneous functions: if `U` is positively homogeneous of
degree `k` and differentiable at `u`, then `u * U'(u) = k * U(u)`. Holds even when `U` has a
singularity at `0` (such as `U(u) = c / u²` of degree `-2` in `D = 1`). -/
theorem mul_deriv_eq_of_isPosHomogeneous {k : ℝ} {U : ℝ → ℝ} {u : ℝ}
    (hU : IsPosHomogeneous k U) (hdiff : DifferentiableAt ℝ U u) :
    u * deriv U u = k * U u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ U (s * u)) (deriv U u * u) 1 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s * u) u 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const u
    have hU1 : HasDerivAt U (deriv U u) ((1 : ℝ) * u) := by
      simpa only [one_mul] using hdiff.hasDerivAt
    exact hU1.comp (1 : ℝ) hlin
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ k * U u) (k * U u) 1 := by
    have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ k) (k * (1 : ℝ) ^ (k - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    simpa using hrpow.mul_const (U u)
  have heq : (fun s : ℝ ↦ U (s * u)) =ᶠ[𝓝 (1 : ℝ)] (fun s : ℝ ↦ s ^ k * U u) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
    exact hU u s hs
  have hderiv := (h1.congr_of_eventuallyEq heq.symm).unique h2
  linarith

/-- Equivalence with the global `Manifold.euler_homogeneous_iff` characterization on `C¹` potentials
`U : ℝ → ℝ`. -/
theorem isPosHomogeneous_iff_euler {k : ℝ} {U : ℝ → ℝ} (hU : ContDiff ℝ 1 U) :
    IsPosHomogeneous k U ↔ ∀ u : ℝ, u * deriv U u = k * U u := by
  have h := Manifold.euler_homogeneous_iff k U hU
  simp only [isPosHomogeneous_iff, smul_eq_mul] at h ⊢
  rw [h]
  refine forall_congr' fun u ↦ ?_
  rw [Manifold.radDeriv_def]
  have hd : HasDerivAt U (deriv U u) u := (hU.differentiable (by simp) u).hasDerivAt
  rw [hd.hasFDerivAt.fderiv]
  simp [smul_eq_mul]

end Homogeneity

end Papers.arxiv_2208_04442
