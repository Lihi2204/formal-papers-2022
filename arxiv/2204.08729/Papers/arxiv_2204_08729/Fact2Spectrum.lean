module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kapica, Radosław Zawiski,
   "Conditions for asymptotic stability of first order scalar differential-difference equation
   with complex coefficients", arXiv:2204.08729, https://arxiv.org/abs/2204.08729, DOI:
   https://doi.org/10.24425/acs.2023.146962. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08729.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Linearization, Resolvent Estimates, Spectral Gaps, and Eigenmodes for Delay Systems

Supporting finite-dimensional linear and nonlinear delay-differential-equation machinery for
Fact 2 (Eq. (5)) of Kapica and Zawiski,
*Conditions for asymptotic stability of first order scalar differential-difference equation with
complex coefficients*, `arXiv:2204.08729` (2022-10-24).

## Main declarations

* `toComplexMatrix`, `jacobianFst`, `jacobianSnd`, `jacobianFstC`, `jacobianSndC`,
  `nonlinearRemainder`, `hasFDerivAt_uncurry_split`, `exists_ball_lipschitz_remainder`,
  `exists_ball_norm_remainder`: partial Jacobian matrices at an equilibrium and local `C¹`
  Lipschitz/norm remainder bounds.
* `norm_charMatrix_mulVec_max_ge`, `norm_charMatrix_inv_entry_le`,
  `exists_large_norm_charMatrix_inv_bound`: elementary infinity-norm resolvent estimates for
  `characteristicMatrix A B τ s` in any right half-plane.
* `differentiable_characteristicDet`, `differentiableAt_charMatrix_inv_entry`,
  `characteristicMatrix_conj`, `characteristicDet_conj`, `exists_stable_resolvent_bound`,
  `exists_unstable_strip_resolvent_bound`: holomorphicity, conjugation symmetry, and compactness
  spectral-gap resolvent bounds on shifted half-planes and vertical strips.
* `exists_characteristicDet_eq_zero`, `exists_real_linear_mode`: existence of a characteristic
  root for every nonempty system `[NeZero n]` with `0 ≤ τ`, and construction of a nontrivial real
  exponential eigenmode for `0 < n`.

## Source correspondence

* `Kapica_Zawiski_roots_2022.10.24_arxiv.tex` (`arXiv:2204.08729`):
  - L127-134: partial Jacobians `A = J_1 f(x_0, x_0)`, `B = J_2 f(x_0, x_0)`, and linearization
    remainder.
  - Eq. (5) (L142-152): characteristic equation
    $\det[sI - A - B e^{-s\tau}] = 0$ and spectral/resolvent tools for stability and instability.
-/

public section

open Filter Metric Set Bornology Asymptotics
open scoped ComplexConjugate Topology Interval

namespace Papers.arxiv_2204_08729

/-! ### 1. Partial Jacobians and `C¹` Remainder Bounds -/

section PartialJacobians

/-- Embed a real `n × n` matrix into `Matrix (Fin n) (Fin n) ℂ` entrywise. -/
@[nolint defsWithUnderscore]
def toComplexMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  M.map Complex.ofReal

/-- Definitional unfolding of `toComplexMatrix`. -/
theorem toComplexMatrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    toComplexMatrix M = M.map Complex.ofReal := by
  unfold toComplexMatrix; rfl

/-- Entrywise evaluation of `toComplexMatrix`. -/
@[simp, grind =]
theorem toComplexMatrix_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    toComplexMatrix M i j = (M i j : ℂ) := by
  unfold toComplexMatrix; rfl

/-- First partial Jacobian matrix $A = J_1 f(x_0, x_0)$ of $f$ at $(x_0, x_0)$. -/
@[nolint defsWithUnderscore]
noncomputable def jacobianFst {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ (fun u ↦ f u x₀) x₀).toLinearMap

/-- Definitional unfolding of `jacobianFst`. -/
theorem jacobianFst_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    jacobianFst f x₀ = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ (fun u ↦ f u x₀) x₀).toLinearMap := by
  unfold jacobianFst; rfl

/-- Action of `Matrix.toEuclideanLin (jacobianFst f x₀)` recovers the first partial Fréchet
derivative. -/
theorem toEuclideanLin_jacobianFst {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (jacobianFst f x₀) = (fderiv ℝ (fun u ↦ f u x₀) x₀).toLinearMap := by
  rw [jacobianFst_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_toMatrix _ _ _

/-- Second partial Jacobian matrix $B = J_2 f(x_0, x_0)$ of $f$ at $(x_0, x_0)$. -/
@[nolint defsWithUnderscore]
noncomputable def jacobianSnd {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ (fun v ↦ f x₀ v) x₀).toLinearMap

/-- Definitional unfolding of `jacobianSnd`. -/
theorem jacobianSnd_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    jacobianSnd f x₀ = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ (fun v ↦ f x₀ v) x₀).toLinearMap := by
  unfold jacobianSnd; rfl

/-- Action of `Matrix.toEuclideanLin (jacobianSnd f x₀)` recovers the second partial Fréchet
derivative. -/
theorem toEuclideanLin_jacobianSnd {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (jacobianSnd f x₀) = (fderiv ℝ (fun v ↦ f x₀ v) x₀).toLinearMap := by
  rw [jacobianSnd_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_toMatrix _ _ _

/-- Complexification of the first partial Jacobian matrix `jacobianFst`. -/
@[nolint defsWithUnderscore]
noncomputable def jacobianFstC {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  toComplexMatrix (jacobianFst f x₀)

/-- Definitional unfolding of `jacobianFstC`. -/
theorem jacobianFstC_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    jacobianFstC f x₀ = toComplexMatrix (jacobianFst f x₀) := by
  unfold jacobianFstC; rfl

/-- Entrywise evaluation of `jacobianFstC`. -/
@[simp, grind =]
theorem jacobianFstC_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    jacobianFstC f x₀ i j = (jacobianFst f x₀ i j : ℂ) := by
  rw [jacobianFstC_def, toComplexMatrix_apply]

/-- Complexification of the second partial Jacobian matrix `jacobianSnd`. -/
@[nolint defsWithUnderscore]
noncomputable def jacobianSndC {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  toComplexMatrix (jacobianSnd f x₀)

/-- Definitional unfolding of `jacobianSndC`. -/
theorem jacobianSndC_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    jacobianSndC f x₀ = toComplexMatrix (jacobianSnd f x₀) := by
  unfold jacobianSndC; rfl

/-- Entrywise evaluation of `jacobianSndC`. -/
@[simp, grind =]
theorem jacobianSndC_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    jacobianSndC f x₀ i j = (jacobianSnd f x₀ i j : ℂ) := by
  rw [jacobianSndC_def, toComplexMatrix_apply]

/-- Nonlinear linearization remainder $g(u, v) = f(x_0 + u, x_0 + v) - A u - B v$ around an
equilibrium $x_0$. -/
@[nolint defsWithUnderscore]
noncomputable def nonlinearRemainder {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ u v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  f (x₀ + u) (x₀ + v) - Matrix.toEuclideanLin (jacobianFst f x₀) u -
    Matrix.toEuclideanLin (jacobianSnd f x₀) v

/-- Definitional unfolding of `nonlinearRemainder`. -/
theorem nonlinearRemainder_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ u v : EuclideanSpace ℝ (Fin n)) :
    nonlinearRemainder f x₀ u v = f (x₀ + u) (x₀ + v) -
      Matrix.toEuclideanLin (jacobianFst f x₀) u -
      Matrix.toEuclideanLin (jacobianSnd f x₀) v := by
  unfold nonlinearRemainder; rfl

/-- Pointwise evaluation of `nonlinearRemainder`. -/
@[simp, grind =]
theorem nonlinearRemainder_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ u v : EuclideanSpace ℝ (Fin n)) :
    nonlinearRemainder f x₀ u v = f (x₀ + u) (x₀ + v) -
      Matrix.toEuclideanLin (jacobianFst f x₀) u -
      Matrix.toEuclideanLin (jacobianSnd f x₀) v := by
  unfold nonlinearRemainder; rfl

/-- At an equilibrium `IsEquilibrium f x₀`, the linearization remainder vanishes at `(0, 0)`. -/
theorem nonlinearRemainder_zero_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : IsEquilibrium f x₀) :
    nonlinearRemainder f x₀ 0 0 = 0 := by
  rw [isEquilibrium_iff] at hx₀
  simp [nonlinearRemainder_apply, hx₀]

/-- Splitting of the total Fréchet derivative of `Function.uncurry f` at `(x₀, x₀)` into its
partial Jacobian actions `jacobianFst f x₀` and `jacobianSnd f x₀`. -/
theorem fderiv_uncurry_apply {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x₀, x₀))
    (u v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (Function.uncurry f) (x₀, x₀) (u, v) =
      Matrix.toEuclideanLin (jacobianFst f x₀) u + Matrix.toEuclideanLin (jacobianSnd f x₀) v := by
  set L := fderiv ℝ (Function.uncurry f) (x₀, x₀)
  have hL : HasFDerivAt (Function.uncurry f) L (x₀, x₀) := hf.hasFDerivAt
  have hfst : HasFDerivAt (fun x ↦ f x x₀)
      (L.comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0)) x₀ := by
    have hcomp : HasFDerivAt (Function.uncurry f ∘ fun x ↦ (x, x₀))
        (L.comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0)) x₀ :=
      HasFDerivAt.comp x₀ hL ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const x₀ x₀))
    simpa [Function.comp_def] using hcomp
  have hsnd : HasFDerivAt (fun y ↦ f x₀ y)
      (L.comp ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) x₀ := by
    have hcomp : HasFDerivAt (Function.uncurry f ∘ fun y ↦ (x₀, y))
        (L.comp ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) x₀ :=
      HasFDerivAt.comp x₀ hL ((hasFDerivAt_const x₀ x₀).prodMk (hasFDerivAt_id x₀))
    simpa [Function.comp_def] using hcomp
  have h1 : Matrix.toEuclideanLin (jacobianFst f x₀) u = L (u, 0) := by
    rw [toEuclideanLin_jacobianFst]
    change (fderiv ℝ (fun x ↦ f x x₀) x₀) u = L (u, 0)
    rw [hfst.fderiv]
    simp
  have h2 : Matrix.toEuclideanLin (jacobianSnd f x₀) v = L (0, v) := by
    rw [toEuclideanLin_jacobianSnd]
    change (fderiv ℝ (fun y ↦ f x₀ y) x₀) v = L (0, v)
    rw [hsnd.fderiv]
    simp
  rw [h1, h2, ← map_add]
  congr 1
  ext <;> simp

/-- If `Function.uncurry f` is `C¹` at `(x₀, x₀)`, then `Function.uncurry (nonlinearRemainder f x₀)`
is `C¹` at `(0, 0)` with vanishing total derivative at `(0, 0)`. -/
theorem hasFDerivAt_uncurry_split {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (x₀, x₀)) :
    ContDiffAt ℝ 1 (Function.uncurry (nonlinearRemainder f x₀)) (0, 0) ∧
      fderiv ℝ (Function.uncurry (nonlinearRemainder f x₀)) (0, 0) = 0 := by
  let shift : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun p ↦ (x₀ + p.1, x₀ + p.2)
  have hshift_cd : ContDiff ℝ 1 shift :=
    (contDiff_const.add contDiff_fst).prodMk (contDiff_const.add contDiff_snd)
  have h0 : shift (0, 0) = (x₀, x₀) := by simp [shift]
  have hcomp_cd : ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f (x₀ + p.1) (x₀ + p.2)) (0, 0) := by
    change ContDiffAt ℝ 1 (Function.uncurry f ∘ shift) (0, 0)
    exact (h0 ▸ hf).comp (0, 0) hshift_cd.contDiffAt
  let L₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fderiv ℝ (fun u ↦ f u x₀) x₀
  let L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fderiv ℝ (fun v ↦ f x₀ v) x₀
  let M₁ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    L₁.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
  let M₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    L₂.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
  have hfun : Function.uncurry (nonlinearRemainder f x₀) =
      fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        f (x₀ + p.1) (x₀ + p.2) - M₁ p - M₂ p := by
    funext p
    simp only [M₁, M₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', L₁, L₂]
    change nonlinearRemainder f x₀ p.1 p.2 =
      f (x₀ + p.1) (x₀ + p.2) - (fderiv ℝ (fun u ↦ f u x₀) x₀) p.1 -
        (fderiv ℝ (fun v ↦ f x₀ v) x₀) p.2
    rw [nonlinearRemainder_apply]
    have hL₁ : Matrix.toEuclideanLin (jacobianFst f x₀) p.1 =
        (fderiv ℝ (fun u ↦ f u x₀) x₀) p.1 := by
      rw [toEuclideanLin_jacobianFst]; rfl
    have hL₂ : Matrix.toEuclideanLin (jacobianSnd f x₀) p.2 =
        (fderiv ℝ (fun v ↦ f x₀ v) x₀) p.2 := by
      rw [toEuclideanLin_jacobianSnd]; rfl
    rw [hL₁, hL₂]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (hcomp_cd.sub M₁.contDiff.contDiffAt).sub M₂.contDiff.contDiffAt
  · have hdiff : DifferentiableAt ℝ (Function.uncurry f) (x₀, x₀) := hf.differentiableAt one_ne_zero
    have hshift1 : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ x₀ + p.1)
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
        (0, 0) := by
      have ha := (hasFDerivAt_const x₀
        ((0, 0) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).add
        (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
          (F := EuclideanSpace ℝ (Fin n)))
      convert ha using 1
      simp
    have hshift2 : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ x₀ + p.2)
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
        (0, 0) := by
      have ha := (hasFDerivAt_const x₀
        ((0, 0) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).add
        (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
          (F := EuclideanSpace ℝ (Fin n)))
      convert ha using 1
      simp
    have hshift_deriv : HasFDerivAt shift
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
        (0, 0) := by
      have hid : ContinuousLinearMap.id ℝ
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).prod
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) := by
        refine ContinuousLinearMap.ext fun p ↦ ?_
        rfl
      rw [hid]
      exact hshift1.prodMk hshift2
    have hdiff0 : HasFDerivAt (Function.uncurry f)
        (fderiv ℝ (Function.uncurry f) (x₀, x₀)) (shift (0, 0)) := by
      rw [h0]
      exact hdiff.hasFDerivAt
    have hcomp_deriv : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          f (x₀ + p.1) (x₀ + p.2))
        (fderiv ℝ (Function.uncurry f) (x₀, x₀)) (0, 0) := by
      have hc := hdiff0.comp (0, 0) hshift_deriv
      rw [ContinuousLinearMap.comp_id] at hc
      exact hc
    have hrem_deriv : HasFDerivAt (Function.uncurry (nonlinearRemainder f x₀))
        ((fderiv ℝ (Function.uncurry f) (x₀, x₀) - M₁) - M₂) (0, 0) := by
      rw [hfun]
      exact (hcomp_deriv.sub M₁.hasFDerivAt).sub M₂.hasFDerivAt
    rw [hrem_deriv.fderiv]
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp only [sub_apply, zero_apply, M₁, M₂, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', L₁, L₂]
    have hsplit := fderiv_uncurry_apply hdiff p.1 p.2
    have hL₁ : Matrix.toEuclideanLin (jacobianFst f x₀) p.1 =
        (fderiv ℝ (fun u ↦ f u x₀) x₀) p.1 := by
      rw [toEuclideanLin_jacobianFst]; rfl
    have hL₂ : Matrix.toEuclideanLin (jacobianSnd f x₀) p.2 =
        (fderiv ℝ (fun v ↦ f x₀ v) x₀) p.2 := by
      rw [toEuclideanLin_jacobianSnd]; rfl
    rw [hL₁, hL₂] at hsplit
    change fderiv ℝ (Function.uncurry f) (x₀, x₀) (p.1, p.2) -
      fderiv ℝ (fun u ↦ f u x₀) x₀ p.1 - fderiv ℝ (fun v ↦ f x₀ v) x₀ p.2 = 0
    rw [hsplit]
    abel

/-- Local Lipschitz bound with arbitrary small constant `ε > 0` for the `C¹` remainder
`nonlinearRemainder f x₀` on a ball around `(0, 0)`. -/
theorem exists_ball_lipschitz_remainder {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (x₀, x₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin n),
      ‖u₁‖ < r → ‖v₁‖ < r → ‖u₂‖ < r → ‖v₂‖ < r →
      ‖nonlinearRemainder f x₀ u₁ v₁ - nonlinearRemainder f x₀ u₂ v₂‖ ≤
        ε * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    Function.uncurry (nonlinearRemainder f x₀)
  obtain ⟨hG_cd, hG_fderiv0⟩ := hasFDerivAt_uncurry_split hf
  have hG_ev : ∀ᶠ p in 𝓝 ((0, 0) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      ContDiffAt ℝ 1 G p :=
    hG_cd.eventually (by simp)
  have hG_cont : ContinuousAt (fderiv ℝ G) (0, 0) := hG_cd.continuousAt_fderiv one_ne_zero
  have hG_bound : ∀ᶠ p in 𝓝 ((0, 0) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      ‖fderiv ℝ G p‖ < ε := by
    have hlim : Tendsto (fun p ↦ ‖fderiv ℝ G p‖) (𝓝 (0, 0)) (𝓝 ‖fderiv ℝ G (0, 0)‖) :=
      hG_cont.norm.tendsto
    rw [hG_fderiv0, norm_zero] at hlim
    exact hlim.eventually (gt_mem_nhds hε)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp (hG_ev.and hG_bound)
  refine ⟨r, hr_pos, fun u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ ↦ ?_⟩
  have hp₁ : (u₁, v₁) ∈ ball ((0, 0) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) r := by
    simp only [mem_ball_iff_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero]
    exact max_lt hu₁ hv₁
  have hp₂ : (u₂, v₂) ∈ ball ((0, 0) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) r := by
    simp only [mem_ball_iff_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero]
    exact max_lt hu₂ hv₂
  have hderiv : ∀ p ∈ ball ((0, 0) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) r,
      HasFDerivWithinAt G (fderiv ℝ G p) (ball (0, 0) r) p :=
    fun p hp ↦ ((hr_sub p hp).1.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hnorm : ∀ p ∈ ball ((0, 0) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) r,
      ‖fderiv ℝ G p‖ ≤ ε :=
    fun p hp ↦ (hr_sub p hp).2.le
  have hmv := (convex_ball ((0, 0) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    r).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hnorm hp₂ hp₁
  have hprod : ‖(u₁, v₁) - (u₂, v₂)‖ ≤ ‖u₁ - u₂‖ + ‖v₁ - v₂‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  exact hmv.trans (mul_le_mul_of_nonneg_left hprod hε.le)

/-- Local norm bound `‖nonlinearRemainder f x₀ u v‖ ≤ ε * (‖u‖ + ‖v‖)` near an equilibrium
`x₀`. -/
theorem exists_ball_norm_remainder {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : IsEquilibrium f x₀)
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (x₀, x₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ u v : EuclideanSpace ℝ (Fin n),
      ‖u‖ < r → ‖v‖ < r → ‖nonlinearRemainder f x₀ u v‖ ≤ ε * (‖u‖ + ‖v‖) := by
  obtain ⟨r, hr_pos, hlip⟩ := exists_ball_lipschitz_remainder hf hε
  refine ⟨r, hr_pos, fun u v hu hv ↦ ?_⟩
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin n))‖ < r := by simpa using hr_pos
  have hrem := hlip u v 0 0 hu hv h0 h0
  simp only [nonlinearRemainder_zero_zero hx₀, sub_zero] at hrem
  exact hrem

end PartialJacobians

/-! ### 2. Infinity-Norm Matrix Resolvent Bounds -/

section ResolventBounds

/-- Infinity-norm diagonal dominance lower bound for
`Matrix.mulVec (characteristicMatrix A B τ s) v` at a maximizing coordinate `i₀`. -/
theorem norm_charMatrix_mulVec_max_ge {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (s : ℂ) (hdom : ∀ i, ∑ j, ‖A i j‖ + Real.exp (-s.re * τ) * ∑ j, ‖B i j‖ ≤ ‖s‖ / 2)
    (v : Fin n → ℂ) {i₀ : Fin n} (hmax : ∀ i, ‖v i‖ ≤ ‖v i₀‖) :
    (‖s‖ / 2) * ‖v i₀‖ ≤ ‖(Matrix.mulVec (characteristicMatrix A B τ s) v) i₀‖ := by
  have hexp_norm : ‖Complex.exp (-s * (τ : ℂ))‖ = Real.exp (-s.re * τ) := by
    rw [Complex.norm_exp]
    simp
  have hsplit : (Matrix.mulVec (characteristicMatrix A B τ s) v) i₀ =
      s * v i₀ -
        ((Matrix.mulVec A v) i₀ + Complex.exp (-s * (τ : ℂ)) * (Matrix.mulVec B v) i₀) := by
    rw [characteristicMatrix_apply, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec]
    simp [Pi.sub_apply, sub_sub]
  have htail : ‖(Matrix.mulVec A v) i₀ +
        Complex.exp (-s * (τ : ℂ)) * (Matrix.mulVec B v) i₀‖ ≤
      (‖s‖ / 2) * ‖v i₀‖ := by
    have hA : ‖(Matrix.mulVec A v) i₀‖ ≤ (∑ j, ‖A i₀ j‖) * ‖v i₀‖ := by
      calc ‖(Matrix.mulVec A v) i₀‖ = ‖∑ j, A i₀ j * v j‖ := by rfl
        _ ≤ ∑ j, ‖A i₀ j * v j‖ := norm_sum_le _ _
        _ = ∑ j, ‖A i₀ j‖ * ‖v j‖ := by simp
        _ ≤ ∑ j, ‖A i₀ j‖ * ‖v i₀‖ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hmax j) (norm_nonneg _)
        _ = (∑ j, ‖A i₀ j‖) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
    have hB : ‖(Matrix.mulVec B v) i₀‖ ≤ (∑ j, ‖B i₀ j‖) * ‖v i₀‖ := by
      calc ‖(Matrix.mulVec B v) i₀‖ = ‖∑ j, B i₀ j * v j‖ := by rfl
        _ ≤ ∑ j, ‖B i₀ j * v j‖ := norm_sum_le _ _
        _ = ∑ j, ‖B i₀ j‖ * ‖v j‖ := by simp
        _ ≤ ∑ j, ‖B i₀ j‖ * ‖v i₀‖ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hmax j) (norm_nonneg _)
        _ = (∑ j, ‖B i₀ j‖) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
    calc ‖(Matrix.mulVec A v) i₀ + Complex.exp (-s * (τ : ℂ)) * (Matrix.mulVec B v) i₀‖
        ≤ ‖(Matrix.mulVec A v) i₀‖ +
            ‖Complex.exp (-s * (τ : ℂ)) * (Matrix.mulVec B v) i₀‖ := norm_add_le _ _
      _ = ‖(Matrix.mulVec A v) i₀‖ +
            ‖Complex.exp (-s * (τ : ℂ))‖ * ‖(Matrix.mulVec B v) i₀‖ := by rw [norm_mul]
      _ ≤ (∑ j, ‖A i₀ j‖) * ‖v i₀‖ + Real.exp (-s.re * τ) * ((∑ j, ‖B i₀ j‖) * ‖v i₀‖) := by
          rw [hexp_norm]
          gcongr
      _ = (∑ j, ‖A i₀ j‖ + Real.exp (-s.re * τ) * ∑ j, ‖B i₀ j‖) * ‖v i₀‖ := by ring
      _ ≤ (‖s‖ / 2) * ‖v i₀‖ := mul_le_mul_of_nonneg_right (hdom i₀) (norm_nonneg _)
  rw [hsplit]
  have hrev := norm_sub_norm_le (s * v i₀)
    ((Matrix.mulVec A v) i₀ + Complex.exp (-s * (τ : ℂ)) * (Matrix.mulVec B v) i₀)
  rw [norm_mul] at hrev
  linarith

/-- Under the diagonal-dominance condition `∑ j, ‖A i j‖ + exp (-s.re * τ) * ∑ j, ‖B i j‖ ≤ ‖s‖ / 2`
with `s ≠ 0`, `characteristicMatrix A B τ s` is invertible and each inverse entry is bounded by
`2 / ‖s‖`. -/
theorem norm_charMatrix_inv_entry_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    {s : ℂ} (hs : s ≠ 0)
    (hdom : ∀ i, ∑ j, ‖A i j‖ + Real.exp (-s.re * τ) * ∑ j, ‖B i j‖ ≤ ‖s‖ / 2) :
    characteristicDet A B τ s ≠ 0 ∧
      ∀ i j, ‖((characteristicMatrix A B τ s)⁻¹) i j‖ ≤ 2 / ‖s‖ := by
  have hdet : characteristicDet A B τ s ≠ 0 := by
    rw [characteristicDet_apply]
    intro hdet0
    obtain ⟨v, hv_ne, hv_eq⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet0
    have hv_nz : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    obtain ⟨i₁, hi₁⟩ := hv_nz
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₁, Finset.mem_univ i₁⟩
    obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun i ↦ ‖v i‖) hne
    have hge := norm_charMatrix_mulVec_max_ge A B τ s hdom v (fun i ↦ hmax i (Finset.mem_univ i))
    have hpos : 0 < ‖v i₀‖ :=
      lt_of_lt_of_le (norm_pos_iff.mpr hi₁) (hmax i₁ (Finset.mem_univ i₁))
    have hs_pos : 0 < ‖s‖ / 2 := half_pos (norm_pos_iff.mpr hs)
    have hmul_pos : 0 < (‖s‖ / 2) * ‖v i₀‖ := mul_pos hs_pos hpos
    have hzero : (Matrix.mulVec (characteristicMatrix A B τ s) v) i₀ = 0 := congrFun hv_eq i₀
    rw [hzero, norm_zero] at hge
    linarith
  refine ⟨hdet, fun i j ↦ ?_⟩
  let M := characteristicMatrix A B τ s
  let v : Fin n → ℂ := Matrix.mulVec M⁻¹ (Pi.single j 1)
  have hMv : Matrix.mulVec M v = Pi.single j 1 := by
    have hdetM : M.det ≠ 0 := by
      dsimp [M]
      rw [← characteristicDet_apply]
      exact hdet
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdetM
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun k ↦ ‖v k‖) hne
  have hge := norm_charMatrix_mulVec_max_ge A B τ s hdom v (fun k ↦ hmax k (Finset.mem_univ k))
  have hMv_le : ‖(Matrix.mulVec M v) i₀‖ ≤ 1 := by
    rw [hMv, Pi.single_apply]
    split_ifs <;> simp
  have hv_le : ‖v i₀‖ ≤ 2 / ‖s‖ := by
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
    have hmul : (‖s‖ / 2) * ‖v i₀‖ ≤ 1 := hge.trans hMv_le
    rw [le_div_iff₀ hs_pos]
    linarith
  have hv_i : v i = (M⁻¹) i j := by
    simp [v]
  change ‖(M⁻¹) i j‖ ≤ 2 / ‖s‖
  rw [← hv_i]
  exact (hmax i (Finset.mem_univ i)).trans hv_le

/-- Uniform large-`‖s‖` resolvent bound on any right half-plane `σ₁ ≤ s.re` when `0 ≤ τ`. -/
theorem exists_large_norm_charMatrix_inv_bound {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    {τ : ℝ} (hτ : 0 ≤ τ) (σ₁ : ℝ) :
    ∃ R₀ > (0 : ℝ), ∀ s : ℂ, σ₁ ≤ s.re → R₀ ≤ ‖s‖ →
      characteristicDet A B τ s ≠ 0 ∧
        ∀ i j, ‖((characteristicMatrix A B τ s)⁻¹) i j‖ ≤ 2 / ‖s‖ := by
  let S₀ : ℝ := ∑ i : Fin n, (∑ j : Fin n, ‖A i j‖ + Real.exp (-σ₁ * τ) * ∑ j : Fin n, ‖B i j‖)
  refine ⟨max 1 (2 * S₀), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s hs_re hs_norm ↦ ?_⟩
  have hs_ne : s ≠ 0 := by
    rw [← norm_pos_iff]
    exact lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs_norm)
  refine norm_charMatrix_inv_entry_le A B τ hs_ne (fun i ↦ ?_)
  have hexp_le : Real.exp (-s.re * τ) ≤ Real.exp (-σ₁ * τ) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hi_le : ∑ j, ‖A i j‖ + Real.exp (-σ₁ * τ) * ∑ j, ‖B i j‖ ≤ S₀ :=
    Finset.single_le_sum (f := fun k ↦ ∑ j, ‖A k j‖ + Real.exp (-σ₁ * τ) * ∑ j, ‖B k j‖)
      (fun k _ ↦ by positivity) (Finset.mem_univ i)
  have hS₀_le : S₀ ≤ ‖s‖ / 2 := by
    have h2 : 2 * S₀ ≤ ‖s‖ := (le_max_right _ _).trans hs_norm
    linarith
  calc ∑ j, ‖A i j‖ + Real.exp (-s.re * τ) * ∑ j, ‖B i j‖
      ≤ ∑ j, ‖A i j‖ + Real.exp (-σ₁ * τ) * ∑ j, ‖B i j‖ := by gcongr
    _ ≤ S₀ := hi_le
    _ ≤ ‖s‖ / 2 := hS₀_le

end ResolventBounds

/-! ### 3. Holomorphicity, Conjugation Symmetry, and Compactness Spectral Gaps -/

section SpectralGaps

private theorem differentiable_charMatrix_entry {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (i j : Fin n) :
    Differentiable ℂ (fun s ↦ characteristicMatrix A B τ s i j) := by
  have hfn : (fun s ↦ characteristicMatrix A B τ s i j) =
      fun s ↦ s * (1 : Matrix (Fin n) (Fin n) ℂ) i j - A i j -
        Complex.exp (-s * (τ : ℂ)) * B i j := by
    funext s
    simp [characteristicMatrix_apply]
  rw [hfn]
  have hexp : Differentiable ℂ (fun s : ℂ ↦ Complex.exp (-s * (τ : ℂ))) :=
    (differentiable_id.neg.mul_const (τ : ℂ)).cexp
  exact ((differentiable_id.mul_const _).sub_const _).sub (hexp.mul_const _)

private theorem differentiable_det_of_entry {n : ℕ}
    (M : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, Differentiable ℂ (fun s ↦ M s i j)) :
    Differentiable ℂ (fun s ↦ (M s).det) := by
  have hfn : (fun s ↦ (M s).det) =
      fun s ↦ ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M s (σ i) i := by
    funext s
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  refine Differentiable.fun_sum fun σ _ ↦ ?_
  have hprod : ∀ t : Finset (Fin n), Differentiable ℂ (fun s ↦ ∏ i ∈ t, M s (σ i) i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp [differentiable_const]
    | @insert a t ha ih =>
      have heq : (fun s ↦ ∏ i ∈ insert a t, M s (σ i) i) =
          fun s ↦ M s (σ a) a * ∏ i ∈ t, M s (σ i) i := by
        funext s
        exact Finset.prod_insert ha
      rw [heq]
      exact (hM (σ a) a).mul ih
  exact (hprod Finset.univ).const_mul _

/-- The characteristic determinant `characteristicDet A B τ` is entire on `ℂ`. -/
theorem differentiable_characteristicDet {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) :
    Differentiable ℂ (characteristicDet A B τ) := by
  have hfn : characteristicDet A B τ = fun s ↦ (characteristicMatrix A B τ s).det := by
    funext s; exact characteristicDet_apply A B τ s
  rw [hfn]
  exact differentiable_det_of_entry (characteristicMatrix A B τ)
    (differentiable_charMatrix_entry A B τ)

/-- Each entry of `(characteristicMatrix A B τ z)⁻¹` is complex-differentiable at every `s` where
`characteristicDet A B τ s ≠ 0`. -/
theorem differentiableAt_charMatrix_inv_entry {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    {s : ℂ} (hs : characteristicDet A B τ s ≠ 0) (i j : Fin n) :
    DifferentiableAt ℂ (fun z ↦ ((characteristicMatrix A B τ z)⁻¹) i j) s := by
  have hfn : (fun z ↦ ((characteristicMatrix A B τ z)⁻¹) i j) =
      fun z ↦ (characteristicDet A B τ z)⁻¹ * (characteristicMatrix A B τ z).adjugate i j := by
    funext z
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
      characteristicDet_apply]
  rw [hfn]
  have hinv : DifferentiableAt ℂ (fun z ↦ (characteristicDet A B τ z)⁻¹) s :=
    (differentiableAt_inv hs).comp s (differentiable_characteristicDet A B τ s)
  have hadj : Differentiable ℂ (fun z ↦ (characteristicMatrix A B τ z).adjugate i j) := by
    have hfn_adj : (fun z ↦ (characteristicMatrix A B τ z).adjugate i j) =
        fun z ↦ ((characteristicMatrix A B τ z).updateRow j (Pi.single i 1)).det := by
      funext z; exact Matrix.adjugate_apply _ i j
    rw [hfn_adj]
    refine differentiable_det_of_entry _ fun a b ↦ ?_
    by_cases ha : a = j
    · subst ha
      simp only [Matrix.updateRow_self]
      exact differentiable_const _
    · simp only [Matrix.updateRow_ne ha]
      exact differentiable_charMatrix_entry A B τ a b
  exact hinv.mul (hadj s)

/-- Conjugation symmetry of the characteristic matrix with real matrix coefficients. -/
theorem characteristicMatrix_conj {n : ℕ} (Aℝ Bℝ : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (z : ℂ) :
    characteristicMatrix (toComplexMatrix Aℝ) (toComplexMatrix Bℝ) τ (star z) =
      (characteristicMatrix (toComplexMatrix Aℝ) (toComplexMatrix Bℝ) τ z).map star := by
  ext i j
  simp only [characteristicMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, toComplexMatrix_apply]
  have h1 : star ((1 : Matrix (Fin n) (Fin n) ℂ) i j) = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hA : star (Aℝ i j : ℂ) = (Aℝ i j : ℂ) := by simp
  have hB : star (Bℝ i j : ℂ) = (Bℝ i j : ℂ) := by simp
  have hexp : Complex.exp (-(star z) * (τ : ℂ)) = star (Complex.exp (-z * (τ : ℂ))) := by
    change Complex.exp (-(starRingEnd ℂ z) * (τ : ℂ)) =
      starRingEnd ℂ (Complex.exp (-z * (τ : ℂ)))
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]
  simp only [star_sub, star_mul, h1, hA, hB, hexp]
  ring

/-- Conjugation symmetry of the characteristic determinant with real matrix coefficients. -/
theorem characteristicDet_conj {n : ℕ} (Aℝ Bℝ : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (z : ℂ) :
    characteristicDet (toComplexMatrix Aℝ) (toComplexMatrix Bℝ) τ (star z) =
      star (characteristicDet (toComplexMatrix Aℝ) (toComplexMatrix Bℝ) τ z) := by
  rw [characteristicDet_apply, characteristicMatrix_conj, characteristicDet_apply]
  change ((characteristicMatrix (toComplexMatrix Aℝ) (toComplexMatrix Bℝ) τ z).map
    (starRingEnd ℂ)).det = starRingEnd ℂ _
  exact (RingHom.map_det (starRingEnd ℂ) _).symm

private theorem exists_resolvent_bound_on_closed_subset {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) {τ : ℝ} (hτ : 0 ≤ τ)
    {S : Set ℂ} (hS_closed : IsClosed S) (hS_re : ∀ s ∈ S, -1 ≤ s.re)
    (hS_ne : ∀ s ∈ S, characteristicDet A B τ s ≠ 0) :
    ∃ C > (0 : ℝ), ∀ s ∈ S, ∀ i j, ‖((characteristicMatrix A B τ s)⁻¹) i j‖ ≤ C / (1 + ‖s‖) := by
  obtain ⟨R₀, hR₀_pos, htail⟩ := exists_large_norm_charMatrix_inv_bound A B hτ (-1)
  let K : Set ℂ := S ∩ closedBall (0 : ℂ) R₀
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R₀).of_isClosed_subset
      (hS_closed.inter isClosed_closedBall) Set.inter_subset_right
  have hcont_entry : ∀ i j : Fin n,
      ContinuousOn (fun s ↦ ‖((characteristicMatrix A B τ s)⁻¹) i j‖) K := by
    intro i j s hs
    have hd := differentiableAt_charMatrix_inv_entry A B τ (hS_ne s hs.1) i j
    exact hd.continuousAt.norm.continuousWithinAt
  have hex_bound : ∀ i j : Fin n, ∃ M : ℝ, ∀ s ∈ K,
      ‖((characteristicMatrix A B τ s)⁻¹) i j‖ ≤ M := by
    intro i j
    rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
    · exact ⟨0, fun s hs ↦ by simp [hK_emp] at hs⟩
    · obtain ⟨sₘ, _, hsₘ_max⟩ := hK_compact.exists_isMaxOn hK_ne (hcont_entry i j)
      exact ⟨‖((characteristicMatrix A B τ sₘ)⁻¹) i j‖, fun s hs ↦ hsₘ_max hs⟩
  choose M_fn hM_fn using hex_bound
  let M₀ : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, max 0 (M_fn i j)
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, max 0 (M_fn i j) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ le_max_left _ _
    linarith
  let C : ℝ := max (M₀ * (1 + R₀)) (2 * (1 + R₀) / R₀)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun s hs i j ↦ ?_⟩
  by_cases hsR : ‖s‖ ≤ R₀
  · have hsK : s ∈ K := ⟨hs, mem_closedBall_zero_iff.mpr hsR⟩
    have hle_M₀ : ‖((characteristicMatrix A B τ s)⁻¹) i j‖ ≤ M₀ := by
      have h1 : M_fn i j ≤ max 0 (M_fn i j) := le_max_right _ _
      have h2 : max 0 (M_fn i j) ≤ ∑ a : Fin n, ∑ b : Fin n, max 0 (M_fn a b) :=
        (Finset.single_le_sum (fun b _ ↦ le_max_left _ _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun a _ ↦
            Finset.sum_nonneg fun b _ ↦ le_max_left _ _) (Finset.mem_univ i))
      exact (hM_fn i j s hsK).trans (by linarith)
    have hdenom : 0 < 1 + ‖s‖ := by positivity
    rw [le_div_iff₀ hdenom]
    calc ‖((characteristicMatrix A B τ s)⁻¹) i j‖ * (1 + ‖s‖)
        ≤ M₀ * (1 + R₀) := by gcongr
      _ ≤ C := le_max_left _ _
  · push Not at hsR
    have hbound := (htail s (hS_re s hs) hsR.le).2 i j
    have h1 : 1 + ‖s‖ ≤ ((1 + R₀) / R₀) * ‖s‖ := by
      have hdiv : 1 ≤ ‖s‖ / R₀ := (one_le_div hR₀_pos).mpr hsR.le
      calc 1 + ‖s‖ ≤ ‖s‖ / R₀ + ‖s‖ := by linarith
        _ = ((1 + R₀) / R₀) * ‖s‖ := by field_simp [hR₀_pos.ne']
    have h2 : 2 / ‖s‖ ≤ (2 * (1 + R₀) / R₀) / (1 + ‖s‖) := by
      have hpos1 : 0 < ‖s‖ := hR₀_pos.trans hsR
      have hpos2 : 0 < 1 + ‖s‖ := by positivity
      rw [div_le_div_iff₀ hpos1 hpos2]
      calc 2 * (1 + ‖s‖) ≤ 2 * (((1 + R₀) / R₀) * ‖s‖) := by gcongr
        _ = 2 * (1 + R₀) / R₀ * ‖s‖ := by ring
    exact hbound.trans (h2.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- **Stable spectral-gap resolvent bound**: if all roots of `characteristicDet A B τ` lie in the
open left half-plane (`s.re < 0`), then `characteristicDet A B τ` is zero-free on a shifted right
half-plane `s.re ≥ -α₁` (`α₁ ∈ (0, 1)`) with uniform `O(1 / (1 + ‖s‖))` resolvent decay. -/
theorem exists_stable_resolvent_bound {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    {τ : ℝ} (hτ : 0 < τ) (hroots : ∀ s : ℂ, characteristicDet A B τ s = 0 → s.re < 0) :
    ∃ α₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      (∀ s : ℂ, -α₁ ≤ s.re → characteristicDet A B τ s ≠ 0) ∧
      (∀ s : ℂ, -α₁ ≤ s.re → ∀ i j,
        ‖((characteristicMatrix A B τ s)⁻¹) i j‖ ≤ C / (1 + ‖s‖)) := by
  obtain ⟨R₀, _, htail⟩ := exists_large_norm_charMatrix_inv_bound A B hτ.le (-1)
  let Z : Set ℂ :=
    {s : ℂ | -1 ≤ s.re ∧ s.re ≤ 0 ∧ ‖s‖ ≤ R₀ ∧ characteristicDet A B τ s = 0}
  have hZ_closed : IsClosed Z :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_norm continuous_const).inter
          (isClosed_eq (differentiable_characteristicDet A B τ).continuous continuous_const)))
  have hZ_compact : IsCompact Z :=
    (isCompact_closedBall (0 : ℂ) R₀).of_isClosed_subset hZ_closed
      (fun _ hs ↦ mem_closedBall_zero_iff.mpr hs.2.2.1)
  obtain ⟨α₁, hα₁_mem, hα₁_ne⟩ :
      ∃ α₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ s : ℂ, -α₁ ≤ s.re → characteristicDet A B τ s ≠ 0 := by
    rcases Z.eq_empty_or_nonempty with hZ_emp | hZ_ne
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun s hs hdet ↦ ?_⟩
      have hs_re : s.re < 0 := hroots s hdet
      have hs_m1 : -1 ≤ s.re := by linarith
      have hs_norm : ‖s‖ ≤ R₀ := by
        by_contra hgt
        push Not at hgt
        exact (htail s hs_m1 hgt.le).1 hdet
      have hsZ : s ∈ Z := ⟨hs_m1, hs_re.le, hs_norm, hdet⟩
      simp [hZ_emp] at hsZ
    · obtain ⟨sₘ, hsₘZ, hsₘ_max⟩ :=
        hZ_compact.exists_isMaxOn hZ_ne Complex.continuous_re.continuousOn
      have hsₘ_re_lt : sₘ.re < 0 := hroots sₘ hsₘZ.2.2.2
      have hsₘ_re_ge : -1 ≤ sₘ.re := hsₘZ.1
      refine ⟨(-sₘ.re) / 2, ⟨by linarith, by linarith⟩, fun s hs hdet ↦ ?_⟩
      have hs_gt : sₘ.re < s.re := by linarith
      have hs_m1 : -1 ≤ s.re := hsₘ_re_ge.trans hs_gt.le
      have hs_lt0 : s.re < 0 := hroots s hdet
      have hs_norm : ‖s‖ ≤ R₀ := by
        by_contra hgt
        push Not at hgt
        exact (htail s hs_m1 hgt.le).1 hdet
      have hsZ : s ∈ Z := ⟨hs_m1, hs_lt0.le, hs_norm, hdet⟩
      have hle : s.re ≤ sₘ.re := hsₘ_max hsZ
      linarith
  obtain ⟨C, hC_pos, hC_bound⟩ := exists_resolvent_bound_on_closed_subset A B hτ.le
    (isClosed_le continuous_const Complex.continuous_re)
    (fun s hs ↦ by rw [mem_ofPred_eq] at hs; linarith [hα₁_mem.2]) hα₁_ne
  exact ⟨α₁, hα₁_mem, C, hC_pos, hα₁_ne, hC_bound⟩

/-- **Unstable strip spectral-gap resolvent bound**: if all roots of `characteristicDet A B τ`
lie in the open right half-plane (`0 < s.re`), then there is a vertical strip
`-δ₀ ≤ s.re ≤ α₂` (`δ₀ ∈ (0, 1/2)`, `α₂ ∈ (0, 1)`) on which `characteristicDet A B τ` is
zero-free with uniform `O(1 / (1 + ‖s‖))` resolvent decay. -/
theorem exists_unstable_strip_resolvent_bound {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    {τ : ℝ} (hτ : 0 < τ) (hroots : ∀ s : ℂ, characteristicDet A B τ s = 0 → 0 < s.re) :
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ α₂ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      (∀ s : ℂ, -δ₀ ≤ s.re → s.re ≤ α₂ → characteristicDet A B τ s ≠ 0) ∧
      (∀ s : ℂ, -δ₀ ≤ s.re → s.re ≤ α₂ → ∀ i j,
        ‖((characteristicMatrix A B τ s)⁻¹) i j‖ ≤ C / (1 + ‖s‖)) := by
  obtain ⟨R₀, _, htail⟩ := exists_large_norm_charMatrix_inv_bound A B hτ.le (-1)
  let Z : Set ℂ :=
    {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ ‖s‖ ≤ R₀ ∧ characteristicDet A B τ s = 0}
  have hZ_closed : IsClosed Z :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_norm continuous_const).inter
          (isClosed_eq (differentiable_characteristicDet A B τ).continuous continuous_const)))
  have hZ_compact : IsCompact Z :=
    (isCompact_closedBall (0 : ℂ) R₀).of_isClosed_subset hZ_closed
      (fun _ hs ↦ mem_closedBall_zero_iff.mpr hs.2.2.1)
  let δ₀ : ℝ := 1 / 4
  have hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  obtain ⟨α₂, hα₂_mem, hα₂_ne⟩ :
      ∃ α₂ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ s : ℂ, -δ₀ ≤ s.re → s.re ≤ α₂ → characteristicDet A B τ s ≠ 0 := by
    rcases Z.eq_empty_or_nonempty with hZ_emp | hZ_ne
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun s hs_lo hs_hi hdet ↦ ?_⟩
      have hs_pos : 0 < s.re := hroots s hdet
      have hs_m1 : -1 ≤ s.re := by dsimp [δ₀] at hs_lo; linarith
      have hs_norm : ‖s‖ ≤ R₀ := by
        by_contra hgt
        push Not at hgt
        exact (htail s hs_m1 hgt.le).1 hdet
      have hsZ : s ∈ Z := ⟨hs_pos.le, by linarith, hs_norm, hdet⟩
      simp [hZ_emp] at hsZ
    · obtain ⟨sₘ, hsₘZ, hsₘ_min⟩ :=
        hZ_compact.exists_isMinOn hZ_ne Complex.continuous_re.continuousOn
      have hsₘ_pos : 0 < sₘ.re := hroots sₘ hsₘZ.2.2.2
      have hsₘ_le1 : sₘ.re ≤ 1 := hsₘZ.2.1
      refine ⟨sₘ.re / 2, ⟨by linarith, by linarith⟩, fun s hs_lo hs_hi hdet ↦ ?_⟩
      have hs_pos : 0 < s.re := hroots s hdet
      have hs_lt : s.re < sₘ.re := by linarith
      have hs_m1 : -1 ≤ s.re := by dsimp [δ₀] at hs_lo; linarith
      have hs_norm : ‖s‖ ≤ R₀ := by
        by_contra hgt
        push Not at hgt
        exact (htail s hs_m1 hgt.le).1 hdet
      have hsZ : s ∈ Z := ⟨hs_pos.le, hs_lt.le.trans hsₘ_le1, hs_norm, hdet⟩
      have hge : sₘ.re ≤ s.re := hsₘ_min hsZ
      linarith
  have hS_closed : IsClosed {s : ℂ | -δ₀ ≤ s.re ∧ s.re ≤ α₂} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)
  obtain ⟨C, hC_pos, hC_bound⟩ := exists_resolvent_bound_on_closed_subset A B hτ.le hS_closed
    (fun s hs ↦ by rw [mem_ofPred_eq] at hs; dsimp [δ₀] at hs; linarith [hs.1])
    (fun s hs ↦ hα₂_ne s hs.1 hs.2)
  exact ⟨δ₀, hδ₀, α₂, hα₂_mem, C, hC_pos, hα₂_ne, fun s hs1 hs2 ↦ hC_bound s ⟨hs1, hs2⟩⟩

end SpectralGaps

/-! ### 4. Characteristic Root Existence and Real Linear Eigenmode -/

section RootAndMode

/-- Every nonempty delay system (`[NeZero n]`) with `0 ≤ τ` admits at least one characteristic root
`s₀ : ℂ` with `characteristicDet A B τ s₀ = 0`. -/
theorem exists_characteristicDet_eq_zero {n : ℕ} [NeZero n]
    (A B : Matrix (Fin n) (Fin n) ℂ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ s₀ : ℂ, characteristicDet A B τ s₀ = 0 := by
  by_contra hno
  push Not at hno
  let P : ℂ → ℂ := characteristicDet A B τ
  have hP_diff : Differentiable ℂ P := differentiable_characteristicDet A B τ
  have hP'_diff : Differentiable ℂ (deriv P) := hP_diff.deriv
  let Q : ℂ → ℂ := fun z ↦ deriv P z / P z
  have hQ_diff : Differentiable ℂ Q := hP'_diff.div hP_diff hno
  have hQ'_diff : Differentiable ℂ (deriv Q) := hQ_diff.deriv
  let g : ℂ → ℂ := fun z ↦ Complex.log (P 0) + ∫ t in (0 : ℝ)..1, z * Q ((t : ℂ) * z)
  have hg_deriv : ∀ z : ℂ, HasDerivAt g (Q z) z := by
    intro z
    let F : ℂ → ℝ → ℂ := fun w t ↦ w * Q ((t : ℂ) * w)
    let F' : ℂ → ℝ → ℂ := fun w t ↦ Q ((t : ℂ) * w) + (t : ℂ) * w * deriv Q ((t : ℂ) * w)
    have hF_deriv : ∀ t : ℝ, ∀ w : ℂ, HasDerivAt (fun u ↦ F u t) (F' w t) w := by
      intro t w
      have harg : HasDerivAt (fun u : ℂ ↦ (t : ℂ) * u) (t : ℂ) w := by
        simpa using (hasDerivAt_id w).const_mul (t : ℂ)
      have hQcomp : HasDerivAt (fun u : ℂ ↦ Q ((t : ℂ) * u))
          (deriv Q ((t : ℂ) * w) * (t : ℂ)) w :=
        (hQ_diff ((t : ℂ) * w)).hasDerivAt.comp w harg
      have hprod : HasDerivAt (fun u : ℂ ↦ F u t)
          (1 * Q ((t : ℂ) * w) + w * (deriv Q ((t : ℂ) * w) * (t : ℂ))) w :=
        (hasDerivAt_id w).mul hQcomp
      have hF'_eq : 1 * Q ((t : ℂ) * w) + w * (deriv Q ((t : ℂ) * w) * (t : ℂ)) = F' w t := by
        dsimp [F']
        ring
      rwa [hF'_eq] at hprod
    have hF'_cont : Continuous (fun p : ℂ × ℝ ↦ F' p.1 p.2) := by
      have hmul : Continuous (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) :=
        (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
      exact (hQ_diff.continuous.comp hmul).add
        (hmul.mul (hQ'_diff.continuous.comp hmul))
    have hF_cont : Continuous (fun p : ℂ × ℝ ↦ F p.1 p.2) := by
      have hmul : Continuous (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) :=
        (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
      exact continuous_fst.mul (hQ_diff.continuous.comp hmul)
    have hK_cpt : IsCompact (closedBall z 1 ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall z 1).prod isCompact_Icc
    obtain ⟨B₀, hB₀⟩ := hK_cpt.exists_bound_of_continuousOn hF'_cont.continuousOn
    have hbound : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Ι (0 : ℝ) 1 →
        ∀ w ∈ ball z 1, ‖F' w t‖ ≤ B₀ := by
      refine Filter.Eventually.of_forall fun t ht w hw ↦ ?_
      have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := by
        simpa [Set.uIoc_of_le zero_le_one] using ht
      exact hB₀ (w, t) ⟨mem_closedBall.mpr (mem_ball.mp hw).le, ht'.1.le, ht'.2⟩
    have hint := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℂ) (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume) (bound := fun _ ↦ B₀)
      (Metric.ball_mem_nhds z one_pos)
      (Filter.Eventually.of_forall fun w ↦
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      hbound
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun t _ w _ ↦ hF_deriv t w)
    have hftc : ∫ t in (0 : ℝ)..1, F' z t = Q z := by
      let G : ℝ → ℂ := fun t ↦ (t : ℂ) * Q ((t : ℂ) * z)
      have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (F' z t) t := by
        intro t _
        have hc : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) (1 : ℂ) t :=
          (hasDerivAt_id (t : ℂ)).comp_ofReal
        have harg : HasDerivAt (fun w : ℂ ↦ w * z) z (t : ℂ) := by
          simpa using (hasDerivAt_id (t : ℂ)).mul_const z
        have hQcomp_c : HasDerivAt (fun w : ℂ ↦ Q (w * z))
            (deriv Q ((t : ℂ) * z) * z) (t : ℂ) := by
          have hQc := HasDerivAt.comp (t : ℂ) (hQ_diff ((t : ℂ) * z)).hasDerivAt harg
          exact hQc
        have hQcomp : HasDerivAt (fun r : ℝ ↦ Q ((r : ℂ) * z))
            (deriv Q ((t : ℂ) * z) * z) t :=
          hQcomp_c.comp_ofReal
        convert hc.mul hQcomp using 1
        simp only [F']
        ring
      have hF'_int : IntervalIntegrable (F' z) MeasureTheory.volume 0 1 :=
        (hF'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hF'_int]
      simp [G]
    have hg_add := (hasDerivAt_const z (Complex.log (P 0))).add hint.2
    rw [zero_add, hftc] at hg_add
    exact hg_add
  have hprod_deriv : ∀ z : ℂ, HasDerivAt (fun w ↦ P w * Complex.exp (-g w)) 0 z := by
    intro z
    have hP_at := (hP_diff z).hasDerivAt
    have hexp_at : HasDerivAt (fun w ↦ Complex.exp (-g w))
        (Complex.exp (-g z) * (-Q z)) z :=
      (Complex.hasDerivAt_exp (-g z)).comp z (hg_deriv z).neg
    convert hP_at.mul hexp_at using 1
    simp only [Q]
    have hPz : P z ≠ 0 := hno z
    field_simp [hPz]
    ring
  have hprod_diff : Differentiable ℂ (fun w ↦ P w * Complex.exp (-g w)) :=
    fun w ↦ (hprod_deriv w).differentiableAt
  have hconst : ∀ z : ℂ, P z * Complex.exp (-g z) = P 0 * Complex.exp (-g 0) :=
    fun z ↦ is_const_of_deriv_eq_zero hprod_diff (fun w ↦ (hprod_deriv w).deriv) z 0
  have hg0 : g 0 = Complex.log (P 0) := by
    simp [g]
  have hP0_eq : P 0 * Complex.exp (-g 0) = 1 := by
    rw [hg0, Complex.exp_neg, Complex.exp_log (hno 0), mul_inv_cancel₀ (hno 0)]
  have hexp_eq : ∀ z : ℂ, Complex.exp (g z) = P z := by
    intro z
    have hz := hconst z
    rw [hP0_eq, Complex.exp_neg] at hz
    have hinv : (Complex.exp (g z))⁻¹ * Complex.exp (g z) = 1 :=
      inv_mul_cancel₀ (Complex.exp_ne_zero _)
    calc Complex.exp (g z) = 1 * Complex.exp (g z) := (one_mul _).symm
      _ = (P z * (Complex.exp (g z))⁻¹) * Complex.exp (g z) := by rw [hz]
      _ = P z * ((Complex.exp (g z))⁻¹ * Complex.exp (g z)) := by rw [mul_assoc]
      _ = P z := by rw [hinv, mul_one]
  let K_mat : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, (‖A i j‖ + ‖B i j‖)
  have hK_mat_ge1 : 1 ≤ K_mat := by
    have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (‖A i j‖ + ‖B i j‖) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    linarith
  have hP_entry_le : ∀ z : ℂ, ∀ i j : Fin n,
      ‖characteristicMatrix A B τ z i j‖ ≤ K_mat * Real.exp ((τ + 1) * ‖z‖) := by
    intro z i j
    have hz_exp : ‖z‖ ≤ Real.exp ((τ + 1) * ‖z‖) := by
      have h1 : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
      have h2 : Real.exp ‖z‖ ≤ Real.exp ((τ + 1) * ‖z‖) :=
        Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z])
      exact h1.trans h2
    have h1_exp : (1 : ℝ) ≤ Real.exp ((τ + 1) * ‖z‖) :=
      Real.one_le_exp (by positivity)
    have hexp_tau : ‖Complex.exp (-z * (τ : ℂ))‖ ≤ Real.exp ((τ + 1) * ‖z‖) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (-z * (τ : ℂ)).re = -z.re * τ := by simp
      rw [hre]
      have habs : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
      nlinarith [norm_nonneg z]
    have hA_le : ‖A i j‖ ≤ ∑ a : Fin n, ∑ b : Fin n, (‖A a b‖ + ‖B a b‖) :=
      (le_add_of_nonneg_right (norm_nonneg (B i j))).trans
        ((Finset.single_le_sum (f := fun b ↦ ‖A i b‖ + ‖B i b‖)
          (fun b _ ↦ by positivity) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun a ↦ ∑ b, (‖A a b‖ + ‖B a b‖))
            (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by positivity) (Finset.mem_univ i)))
    have hB_le : ‖B i j‖ ≤ ∑ a : Fin n, ∑ b : Fin n, (‖A a b‖ + ‖B a b‖) :=
      (le_add_of_nonneg_left (norm_nonneg (A i j))).trans
        ((Finset.single_le_sum (f := fun b ↦ ‖A i b‖ + ‖B i b‖)
          (fun b _ ↦ by positivity) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun a ↦ ∑ b, (‖A a b‖ + ‖B a b‖))
            (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by positivity) (Finset.mem_univ i)))
    have h1ij : ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ 1 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [characteristicMatrix_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    calc ‖z * (1 : Matrix (Fin n) (Fin n) ℂ) i j - A i j - Complex.exp (-z * (τ : ℂ)) * B i j‖
        ≤ ‖z * (1 : Matrix (Fin n) (Fin n) ℂ) i j - A i j‖ +
            ‖Complex.exp (-z * (τ : ℂ)) * B i j‖ := norm_sub_le _ _
      _ ≤ (‖z‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖ + ‖A i j‖) +
            ‖Complex.exp (-z * (τ : ℂ))‖ * ‖B i j‖ := by
          rw [norm_mul]
          gcongr
          simpa [norm_mul] using norm_sub_le (z * (1 : Matrix (Fin n) (Fin n) ℂ) i j) (A i j)
      _ ≤ ‖z‖ * 1 + ‖A i j‖ + Real.exp ((τ + 1) * ‖z‖) * ‖B i j‖ := by gcongr
      _ ≤ Real.exp ((τ + 1) * ‖z‖) + ‖A i j‖ * Real.exp ((τ + 1) * ‖z‖) +
            ‖B i j‖ * Real.exp ((τ + 1) * ‖z‖) := by
          have hA1 : ‖A i j‖ ≤ ‖A i j‖ * Real.exp ((τ + 1) * ‖z‖) :=
            le_mul_of_one_le_right (norm_nonneg _) h1_exp
          linarith [mul_comm (Real.exp ((τ + 1) * ‖z‖)) ‖B i j‖]
      _ = (1 + ‖A i j‖ + ‖B i j‖) * Real.exp ((τ + 1) * ‖z‖) := by ring
      _ ≤ K_mat * Real.exp ((τ + 1) * ‖z‖) := by
          gcongr
          have hAB : ‖A i j‖ + ‖B i j‖ ≤ ∑ a : Fin n, ∑ b : Fin n, (‖A a b‖ + ‖B a b‖) :=
            (Finset.single_le_sum (f := fun b ↦ ‖A i b‖ + ‖B i b‖)
              (fun b _ ↦ by positivity) (Finset.mem_univ j)).trans
              (Finset.single_le_sum (f := fun a ↦ ∑ b, (‖A a b‖ + ‖B a b‖))
                (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by positivity) (Finset.mem_univ i))
          dsimp [K_mat]
          linarith
  let C₀ : ℝ := (Nat.factorial n : ℝ) * K_mat ^ n
  have hC₀_pos : 0 < C₀ := by positivity
  let B₂ : ℝ := (n : ℝ) * (τ + 1)
  have hB₂_nonneg : 0 ≤ B₂ := by positivity
  have hP_le : ∀ z : ℂ, ‖P z‖ ≤ C₀ * Real.exp (B₂ * ‖z‖) := by
    intro z
    rw [show P z = (characteristicMatrix A B τ z).det from characteristicDet_apply A B τ z,
      Matrix.det_apply]
    calc ‖∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ • ∏ i : Fin n, characteristicMatrix A B τ z (σ i) i‖
        ≤ ∑ σ : Equiv.Perm (Fin n),
            ‖Equiv.Perm.sign σ • ∏ i : Fin n, characteristicMatrix A B τ z (σ i) i‖ :=
          norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin n), ‖∏ i : Fin n, characteristicMatrix A B τ z (σ i) i‖ := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Units.smul_def, zsmul_eq_mul, norm_mul]
          have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, one_mul]
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), (K_mat * Real.exp ((τ + 1) * ‖z‖)) ^ n := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          calc ‖∏ i : Fin n, characteristicMatrix A B τ z (σ i) i‖
              = ∏ i : Fin n, ‖characteristicMatrix A B τ z (σ i) i‖ := norm_prod _ _
            _ ≤ ∏ _i : Fin n, (K_mat * Real.exp ((τ + 1) * ‖z‖)) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hP_entry_le z (σ i) i)
            _ = (K_mat * Real.exp ((τ + 1) * ‖z‖)) ^ n := by simp
      _ = C₀ * Real.exp (B₂ * ‖z‖) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, mul_pow, ← Real.exp_nat_mul]
          simp [C₀, B₂, mul_assoc]
  have hre_le : ∀ z : ℂ, (g z).re ≤ Real.log C₀ + B₂ * ‖z‖ := by
    intro z
    rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hC₀_pos, ← Complex.norm_exp, hexp_eq z]
    exact hP_le z
  let B₁ : ℝ := |Real.log C₀| + 1
  have hg_diff : Differentiable ℂ g := fun z ↦ (hg_deriv z).differentiableAt
  have hg_bound : ∀ z : ℂ, ‖g z‖ ≤ 2 * B₁ + 4 * B₂ + 3 * ‖g 0‖ + (4 * B₂) * ‖z‖ := by
    intro z
    let R : ℝ := 2 * (‖z‖ + 1)
    let M : ℝ := B₁ + B₂ * R
    have hR : 0 < R := by positivity
    have hM : 0 < M := by
      have : 0 < B₁ := by positivity
      have : 0 ≤ B₂ * R := mul_nonneg hB₂_nonneg hR.le
      linarith
    have hmaps : Set.MapsTo g (ball 0 R) {w : ℂ | w.re ≤ M} := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      have hw_re := hre_le w
      have hlog : Real.log C₀ ≤ B₁ := (le_abs_self _).trans (by linarith)
      have hbw : B₂ * ‖w‖ ≤ B₂ * R := mul_le_mul_of_nonneg_left hw.le hB₂_nonneg
      dsimp [M]
      linarith
    have hball : z ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]
      dsimp [R]
      linarith [norm_nonneg z]
    have hbc := Complex.borelCaratheodory hM hg_diff.differentiableOn hmaps hR hball
    have hden : R - ‖z‖ = ‖z‖ + 2 := by dsimp [R]; ring
    have hden_pos : 0 < R - ‖z‖ := by linarith [norm_nonneg z]
    have h1 : 2 * M * ‖z‖ / (R - ‖z‖) ≤ 2 * M := by
      rw [div_le_iff₀ hden_pos]
      have : ‖z‖ ≤ R - ‖z‖ := by linarith [norm_nonneg z]
      nlinarith
    have h2 : ‖g 0‖ * (R + ‖z‖) / (R - ‖z‖) ≤ 3 * ‖g 0‖ := by
      rw [div_le_iff₀ hden_pos]
      have hnum : R + ‖z‖ ≤ 3 * (R - ‖z‖) := by dsimp [R]; linarith [norm_nonneg z]
      nlinarith [norm_nonneg (g 0)]
    have hM_eq : 2 * M = 2 * B₁ + 4 * B₂ + (4 * B₂) * ‖z‖ := by
      dsimp [M, R]
      ring
    linarith
  have hg_bigO : g =O[cobounded ℂ] (· ^ (1 : ℕ)) := by
    let Cg : ℝ := 2 * B₁ + 8 * B₂ + 3 * ‖g 0‖
    refine Asymptotics.IsBigO.of_bound Cg ?_
    filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with z hz
    have hgz := hg_bound z
    have hconst_le : 2 * B₁ + 4 * B₂ + 3 * ‖g 0‖ ≤ (2 * B₁ + 4 * B₂ + 3 * ‖g 0‖) * ‖z‖ :=
      le_mul_of_one_le_right (by positivity) hz
    simp only [pow_one]
    calc ‖g z‖ ≤ (2 * B₁ + 4 * B₂ + 3 * ‖g 0‖) + (4 * B₂) * ‖z‖ := hgz
      _ ≤ (2 * B₁ + 4 * B₂ + 3 * ‖g 0‖) * ‖z‖ + (4 * B₂) * ‖z‖ := by linarith
      _ = Cg * ‖z‖ := by dsimp [Cg]; ring
  obtain ⟨p, hp_deg, hp_eq⟩ := hg_diff.exists_eq_polynomial_eval_of_isBigO_pow hg_bigO
  have hp_lin : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hp_deg
  let a₁ : ℂ := p.coeff 1
  let a₀ : ℂ := p.coeff 0
  have hP_exp : ∀ z : ℂ, P z = Complex.exp a₀ * Complex.exp (a₁ * z) := by
    intro z
    have hgz : g z = a₀ + a₁ * z := by
      have := congrFun hp_eq z
      rw [this, hp_lin]
      simp [a₀, a₁, add_comm]
    rw [← hexp_eq z, hgz, Complex.exp_add]
  let U : ℝ → Matrix (Fin n) (Fin n) ℂ := fun x ↦
    1 - ((x : ℂ)⁻¹) • A - (Complex.exp (-(x : ℂ) * (τ : ℂ)) * (x : ℂ)⁻¹) • B
  have hP_real : ∀ x : ℝ, 1 ≤ x → P (x : ℂ) = (x : ℂ) ^ n * (U x).det := by
    intro x hx
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hmat : characteristicMatrix A B τ (x : ℂ) = (x : ℂ) • U x := by
      ext i j
      simp only [U, characteristicMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hx_ne]
    rw [show P (x : ℂ) = (characteristicMatrix A B τ (x : ℂ)).det from
        characteristicDet_apply A B τ (x : ℂ),
      hmat, Matrix.det_smul, Fintype.card_fin]
  have hU_entry : ∀ i j : Fin n,
      Tendsto (fun x : ℝ ↦ U x i j) atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) ℂ) i j)) := by
    intro i j
    have hinv_t : Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
      simpa [Function.comp_def] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    have hexp_inv_t : Tendsto (fun x : ℝ ↦ Complex.exp (-(x : ℂ) * (τ : ℂ)) * (x : ℂ)⁻¹)
        atTop (𝓝 (0 : ℂ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ tendsto_inv_atTop_zero
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      rw [norm_mul, Complex.norm_exp, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
      have hre : (-(x : ℂ) * (τ : ℂ)).re = -x * τ := by simp
      rw [hre]
      have hexp1 : Real.exp (-x * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      simpa using mul_le_mul_of_nonneg_right hexp1 (inv_nonneg.mpr hx_pos.le)
    have ht1 : Tendsto (fun x : ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j - (x : ℂ)⁻¹ * A i j -
        (Complex.exp (-(x : ℂ) * (τ : ℂ)) * (x : ℂ)⁻¹) * B i j)
        atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) ℂ) i j - 0 * A i j - 0 * B i j)) :=
      (tendsto_const_nhds.sub (hinv_t.mul_const (A i j))).sub
        (hexp_inv_t.mul_const (B i j))
    simpa [U] using ht1
  have hU_det : Tendsto (fun x : ℝ ↦ (U x).det) atTop (𝓝 (1 : ℂ)) := by
    have hdet_eq : (fun x : ℝ ↦ (U x).det) = fun x : ℝ ↦
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, U x (σ i) i := by
      funext x
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq, ← Matrix.det_one (n := Fin n) (R := ℂ), Matrix.det_apply]
    have hsum_t : Tendsto (fun x : ℝ ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, U x (σ i) i)
        atTop (𝓝 (∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i)) := by
      refine tendsto_finsetSum Finset.univ fun σ _ ↦ ?_
      exact (tendsto_finsetProd Finset.univ fun i _ ↦ hU_entry (σ i) i).const_mul _
    convert hsum_t using 2
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  have hP_asymp : Tendsto (fun x : ℝ ↦ ‖P (x : ℂ)‖ / x ^ n) atTop (𝓝 1) := by
    have hU_norm : Tendsto (fun x : ℝ ↦ ‖(U x).det‖) atTop (𝓝 1) := by
      simpa using hU_det.norm
    refine hU_norm.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    rw [hP_real x hx, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    exact (mul_div_cancel_left₀ _ (pow_pos hx_pos n).ne').symm
  have hP_norm : ∀ x : ℝ, ‖P (x : ℂ)‖ = ‖Complex.exp a₀‖ * Real.exp (a₁.re * x) := by
    intro x
    rw [hP_exp (x : ℂ), norm_mul, Complex.norm_exp (a₁ * (x : ℂ))]
    simp
  have hn_ge1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n))
  rcases le_or_gt a₁.re 0 with ha₁_le | ha₁_gt
  · have hzero : Tendsto (fun x : ℝ ↦ ‖P (x : ℂ)‖ / x ^ n) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_
        (by simpa using (tendsto_const_nhds (x := ‖Complex.exp a₀‖)).mul tendsto_inv_atTop_zero)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        positivity
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [hP_norm x]
      have hexp1 : Real.exp (a₁.re * x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha₁_le (by linarith))
      have hxn : x ≤ x ^ n := le_self_pow₀ hx (Nat.pos_of_ne_zero (NeZero.ne n)).ne'
      have hnum : ‖Complex.exp a₀‖ * Real.exp (a₁.re * x) ≤ ‖Complex.exp a₀‖ := by
        simpa using mul_le_mul_of_nonneg_left hexp1 (norm_nonneg (Complex.exp a₀))
      calc ‖Complex.exp a₀‖ * Real.exp (a₁.re * x) / x ^ n
          ≤ ‖Complex.exp a₀‖ / x ^ n := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ‖Complex.exp a₀‖ / x :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hxn
        _ = ‖Complex.exp a₀‖ * x⁻¹ := div_eq_mul_inv _ _
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hzero hP_asymp
    exact zero_ne_one h01
  · have ht_exp : Tendsto (fun x : ℝ ↦ Real.exp (a₁.re * x) / (a₁.re * x) ^ n) atTop atTop :=
      (Real.tendsto_exp_div_pow_atTop n).comp (tendsto_id.const_mul_atTop ha₁_gt)
    have hc_pos : 0 < ‖Complex.exp a₀‖ * a₁.re ^ n :=
      mul_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) (pow_pos ha₁_gt n)
    have ht_top : Tendsto (fun x : ℝ ↦ ‖P (x : ℂ)‖ / x ^ n) atTop atTop := by
      have hmul := ht_exp.const_mul_atTop hc_pos
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [hP_norm x, mul_pow]
      field_simp [ha₁_gt.ne']
    exact not_tendsto_nhds_of_tendsto_atTop ht_top 1 hP_asymp

/-- Given `0 < n`, `τ : ℝ`, real matrices `Aℝ Bℝ`, and a characteristic root `s₀` of
`characteristicDet (toComplexMatrix Aℝ) (toComplexMatrix Bℝ) τ s₀ = 0`, there exists a nontrivial
real solution `φ` of the linearized delay equation `φ'(t) = Aℝ φ(t) + Bℝ φ(t - τ)` on `ℝ` with
`φ (-1) ≠ 0` and exponential bound `‖φ t‖ ≤ Mφ * Real.exp (s₀.re * t)` for `t ≤ 0`. -/
theorem exists_real_linear_mode {n : ℕ} (hn : 0 < n) {τ : ℝ}
    (Aℝ Bℝ : Matrix (Fin n) (Fin n) ℝ) {s₀ : ℂ}
    (hs₀ : characteristicDet (toComplexMatrix Aℝ) (toComplexMatrix Bℝ) τ s₀ = 0) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
      φ (-1) ≠ 0 ∧
      (∀ t : ℝ, HasDerivAt φ
        (Matrix.toEuclideanLin Aℝ (φ t) + Matrix.toEuclideanLin Bℝ (φ (t - τ))) t) ∧
      (∃ Mφ > (0 : ℝ), ∀ t ≤ (0 : ℝ), ‖φ t‖ ≤ Mφ * Real.exp (s₀.re * t)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [characteristicDet_apply] at hs₀
  obtain ⟨v, hv_ne, hv_eq⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hs₀
  have hv_nz : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv_ne (funext h)
  obtain ⟨i₀, hi₀⟩ := hv_nz
  let c : ℂ := if (v i₀).re ≠ 0 then 1 else -Complex.I
  let w : Fin n → ℂ := fun i ↦ c * v i
  have hw_re_ne : (w i₀).re ≠ 0 := by
    by_cases hre : (v i₀).re = 0
    · have hc : c = -Complex.I := ite_eq_right_iff.mpr fun h ↦ absurd hre h
      intro him
      apply hi₀
      apply Complex.ext
      · exact hre
      · simp only [w, hc, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at him
        exact him
    · have hc : c = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hre h
      simpa [w, hc] using hre
  have hw_eq : Matrix.mulVec (characteristicMatrix (toComplexMatrix Aℝ) (toComplexMatrix Bℝ) τ s₀)
      w = 0 := by
    have hw_smul : w = c • v := funext fun _ ↦ rfl
    rw [hw_smul, Matrix.mulVec_smul, hv_eq, smul_zero]
  let φ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ WithLp.toLp 2 (fun i ↦ (Complex.exp (s₀ * ((t + 1 : ℝ) : ℂ)) * w i).re)
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro hzero
    have hcomp := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₀) hzero
    simp only [φ] at hcomp
    have hexp0 : ((Complex.exp (s₀ * ((-1 + 1 : ℝ) : ℂ))) * w i₀).re = (w i₀).re := by
      simp
    rw [hexp0] at hcomp
    exact hw_re_ne (by simpa using hcomp)
  · intro t
    have hcoord : ∀ i : Fin n, HasDerivAt
        (fun r : ℝ ↦ (Complex.exp (s₀ * ((r + 1 : ℝ) : ℂ)) * w i).re)
        ((Matrix.toEuclideanLin Aℝ (φ t) + Matrix.toEuclideanLin Bℝ (φ (t - τ))) i) t := by
      intro i
      have harg : HasDerivAt (fun x : ℂ ↦ s₀ * (x + 1)) s₀ (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).add_const 1).const_mul s₀
      have hexp_c : HasDerivAt (fun x : ℂ ↦ Complex.exp (s₀ * (x + 1)) * w i)
          ((Complex.exp (s₀ * ((t : ℂ) + 1)) * s₀) * w i) (t : ℂ) :=
        ((Complex.hasDerivAt_exp _).comp (t : ℂ) harg).mul_const (w i)
      have hre_deriv : HasDerivAt
          (fun r : ℝ ↦ (Complex.exp (s₀ * ((r + 1 : ℝ) : ℂ)) * w i).re)
          (((Complex.exp (s₀ * ((t : ℂ) + 1)) * s₀) * w i).re) t := by
        have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hexp_c.comp_ofReal
        convert hc using 1
        · funext r
          simp [Complex.ofReal_add, Complex.ofReal_one]
        · rfl
      have hker : s₀ * w i =
          (Matrix.mulVec (toComplexMatrix Aℝ) w) i +
            Complex.exp (-s₀ * (τ : ℂ)) * (Matrix.mulVec (toComplexMatrix Bℝ) w) i := by
        have hi := congrFun hw_eq i
        rw [characteristicMatrix_apply, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, Matrix.smul_mulVec] at hi
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        linear_combination hi
      have hker_mul : (Complex.exp (s₀ * ((t : ℂ) + 1)) * s₀) * w i =
          ∑ j : Fin n, (Aℝ i j : ℂ) * (Complex.exp (s₀ * (((t + 1 : ℝ) : ℂ))) * w j) +
            ∑ j : Fin n, (Bℝ i j : ℂ) *
              (Complex.exp (s₀ * (((t - τ + 1 : ℝ) : ℂ))) * w j) := by
        have hexp_shift : Complex.exp (s₀ * ((t : ℂ) + 1)) * Complex.exp (-s₀ * (τ : ℂ)) =
            Complex.exp (s₀ * (((t - τ + 1 : ℝ) : ℂ))) := by
          rw [← Complex.exp_add]
          congr 1
          simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
          ring
        calc (Complex.exp (s₀ * ((t : ℂ) + 1)) * s₀) * w i
            = Complex.exp (s₀ * ((t : ℂ) + 1)) * (s₀ * w i) := by ring
          _ = Complex.exp (s₀ * ((t : ℂ) + 1)) *
                ((Matrix.mulVec (toComplexMatrix Aℝ) w) i +
                  Complex.exp (-s₀ * (τ : ℂ)) * (Matrix.mulVec (toComplexMatrix Bℝ) w) i) := by
              rw [hker]
          _ = Complex.exp (s₀ * ((t : ℂ) + 1)) *
                (∑ j : Fin n, (Aℝ i j : ℂ) * w j) +
              (Complex.exp (s₀ * ((t : ℂ) + 1)) * Complex.exp (-s₀ * (τ : ℂ))) *
                (∑ j : Fin n, (Bℝ i j : ℂ) * w j) := by
              simp [Matrix.mulVec, dotProduct]
              ring
          _ = ∑ j : Fin n, (Aℝ i j : ℂ) * (Complex.exp (s₀ * ((t + 1 : ℝ) : ℂ)) * w j) +
              ∑ j : Fin n, (Bℝ i j : ℂ) *
                (Complex.exp (s₀ * ((t - τ + 1 : ℝ) : ℂ)) * w j) := by
              rw [hexp_shift, Finset.mul_sum, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [Complex.ofReal_add, Complex.ofReal_one]
                ring
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                ring
      have hre_eq : ((Complex.exp (s₀ * ((t : ℂ) + 1)) * s₀) * w i).re =
          (Matrix.toEuclideanLin Aℝ (φ t) + Matrix.toEuclideanLin Bℝ (φ (t - τ))) i := by
        rw [hker_mul, Complex.add_re, Complex.re_sum, Complex.re_sum]
        have hA_sum : ∑ j : Fin n, ((Aℝ i j : ℂ) *
              (Complex.exp (s₀ * ((t + 1 : ℝ) : ℂ)) * w j)).re =
            (Matrix.toEuclideanLin Aℝ (φ t)) i := by
          rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          simp only [Matrix.mulVec, dotProduct, φ]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp
        have hB_sum : ∑ j : Fin n, ((Bℝ i j : ℂ) *
              (Complex.exp (s₀ * ((t - τ + 1 : ℝ) : ℂ)) * w j)).re =
            (Matrix.toEuclideanLin Bℝ (φ (t - τ))) i := by
          rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          simp only [Matrix.mulVec, dotProduct, φ]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp
        rw [hA_sum, hB_sum]
        rfl
      rw [hre_eq] at hre_deriv
      exact hre_deriv
    have hpi : HasDerivAt (fun r : ℝ ↦ fun i : Fin n ↦
          (Complex.exp (s₀ * ((r + 1 : ℝ) : ℂ)) * w i).re)
        (fun i : Fin n ↦
          (Matrix.toEuclideanLin Aℝ (φ t) + Matrix.toEuclideanLin Bℝ (φ (t - τ))) i) t :=
      hasDerivAt_pi.mpr hcoord
    have hcomp :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        t hpi
    convert hcomp using 1
    · funext r
      ext i
      rfl
    · ext i
      rfl
  · let W : ℝ := Real.sqrt (∑ i : Fin n, ‖w i‖ ^ 2)
    let Mφ : ℝ := Real.exp s₀.re * W + 1
    have hMφ_pos : 0 < Mφ := by
      have : 0 ≤ Real.exp s₀.re * W := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
      linarith
    refine ⟨Mφ, hMφ_pos, fun t _ ↦ ?_⟩
    have hsq : ‖φ t‖ ^ 2 ≤ (Real.exp s₀.re * W * Real.exp (s₀.re * t)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖φ t i‖ ^ 2
          = ∑ i : Fin n, (φ t i) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ i : Fin n, (Real.exp (s₀.re * (t + 1)) * ‖w i‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle : |φ t i| ≤ Real.exp (s₀.re * (t + 1)) * ‖w i‖ := by
              have h1 := Complex.abs_re_le_norm (Complex.exp (s₀ * ((t + 1 : ℝ) : ℂ)) * w i)
              rw [norm_mul, Complex.norm_exp] at h1
              simpa [φ, mul_comm, Real.norm_eq_abs] using h1
            rw [← sq_abs (φ t i)]
            exact sq_le_sq' (by linarith [abs_nonneg (φ t i)]) hle
        _ = (Real.exp (s₀.re * (t + 1))) ^ 2 * ∑ i : Fin n, ‖w i‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
        _ = (Real.exp s₀.re * Real.exp (s₀.re * t)) ^ 2 * W ^ 2 := by
            rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
              show s₀.re * (t + 1) = s₀.re + s₀.re * t by ring, Real.exp_add]
        _ = (Real.exp s₀.re * W * Real.exp (s₀.re * t)) ^ 2 := by ring
    have hnorm_le : ‖φ t‖ ≤ Real.exp s₀.re * W * Real.exp (s₀.re * t) := by
      have hr : 0 ≤ Real.exp s₀.re * W * Real.exp (s₀.re * t) := by positivity
      exact (sq_le_sq₀ (norm_nonneg _) hr).mp hsq
    have hexp_pos : 0 ≤ Real.exp (s₀.re * t) := (Real.exp_pos _).le
    calc ‖φ t‖ ≤ Real.exp s₀.re * W * Real.exp (s₀.re * t) := hnorm_le
      _ ≤ Mφ * Real.exp (s₀.re * t) := by
          gcongr
          dsimp [Mφ]
          linarith

/-- Every nonempty real linear delay system (`[NeZero n]`, `0 ≤ τ`) admits a nontrivial global
solution `IsDDESolution` with `x (-1) ≠ 0`. -/
theorem exists_nontrivial_linear_DDESolution {n : ℕ} [NeZero n]
    (Aℝ Bℝ : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      x (-1) ≠ 0 ∧
      IsDDESolution (fun u v ↦ Matrix.toEuclideanLin Aℝ u + Matrix.toEuclideanLin Bℝ v) τ x := by
  obtain ⟨s₀, hs₀⟩ :=
    exists_characteristicDet_eq_zero (toComplexMatrix Aℝ) (toComplexMatrix Bℝ) hτ
  obtain ⟨φ, hφ_ne, hφ_deriv, _⟩ :=
    exists_real_linear_mode (Nat.pos_of_ne_zero (NeZero.ne n)) Aℝ Bℝ hs₀
  refine ⟨φ, hφ_ne, ?_⟩
  rw [isDDESolution_iff]
  exact ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt).continuousOn,
    fun t _ ↦ (hφ_deriv t).hasDerivWithinAt⟩

end RootAndMode

end Papers.arxiv_2204_08729

