module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Johannes Diwold, Conrad
   Gstöttner, Markus Schöberl, "Discrete-time Flatness and Linearization along Trajectories",
   arXiv:2210.09247 (v1), https://arxiv.org/abs/2210.09247, DOI:
   https://doi.org/10.1016/j.ifacol.2023.10.1405. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Discrete-Time Nonlinear Systems, Regular Extensions, and Shift Operators

This module develops the differential-geometric foundations for time-varying discrete-time
nonlinear control systems `x(k + 1) = f(k, x(k), u(k))`: Jacobian matrices, submersivity,
regular system extensions and smooth local inverses, finite-window shift coordinates, and the
forward and backward shift operators `δ`, `δ^α`, and `δ⁻¹`.

## Main declarations

* `Papers.arxiv_2210_09247.jacobianMatrix`, `Papers.arxiv_2210_09247.jacobianStateMatrix`,
  `Papers.arxiv_2210_09247.jacobianInputMatrix`, `Papers.arxiv_2210_09247.jacobianSplitMatrix`,
  `Papers.arxiv_2210_09247.jacobianExtMatrix`: Jacobian matrices of smooth maps and extended
  systems.
* `Papers.arxiv_2210_09247.surjective_fderiv_iff_rank_eq`,
  `Papers.arxiv_2210_09247.surjective_fderiv_prod_iff_rank_eq`,
  `Papers.arxiv_2210_09247.isInvertible_fderiv_prod_iff_det_ne_zero`: rank and determinant
  criteria for submersivity and regular extensions.
* `Papers.arxiv_2210_09247.IsDiscreteTrajectory`, `Papers.arxiv_2210_09247.IsSubmersiveAt`,
  `Papers.arxiv_2210_09247.IsSubmersiveAlong`, `Papers.arxiv_2210_09247.IsRegularExtensionAt`,
  `Papers.arxiv_2210_09247.IsSystemExtensionAlong`: trajectories, submersivity, and extensions.
* `Papers.arxiv_2210_09247.exists_extension_of_isSubmersiveAt`,
  `Papers.arxiv_2210_09247.IsRegularExtensionAt.exists_localInverse`,
  `Papers.arxiv_2210_09247.IsSubmersiveAlong.exists_extension_and_inverse`,
  `Papers.arxiv_2210_09247.IsRegularExtensionAt.isSubmersiveAt`,
  `Papers.arxiv_2210_09247.IsSystemExtensionAlong.isSubmersiveAlong`,
  `Papers.arxiv_2210_09247.exists_localStateInverse_of_rank_jacobianStateMatrix_eq`,
  `Papers.arxiv_2210_09247.exists_stateInverse_along_of_rank_jacobianStateMatrix_eq`:
  existence of regular extensions, submersivity projections, and smooth local inverses.
* `Papers.arxiv_2210_09247.ShiftCoord`, `Papers.arxiv_2210_09247.shiftCoordCast`,
  `Papers.arxiv_2210_09247.truncateShift`, `Papers.arxiv_2210_09247.trajJet`: finite-window
  shift coordinates and trajectory jets.
* `Papers.arxiv_2210_09247.forwardShiftCoord`, `Papers.arxiv_2210_09247.shiftOp`,
  `Papers.arxiv_2210_09247.iterForwardShiftCoord`, `Papers.arxiv_2210_09247.iterShiftOp`,
  `Papers.arxiv_2210_09247.backwardShiftCoord`, `Papers.arxiv_2210_09247.backwardShiftOp`:
  forward and backward shift operators `δ`, `δ^α`, and `δ⁻¹`.

## Source correspondence

Formalizes Section 2 of `arXiv:2210.09247v1` (`IFAC_2023.tex`,
, , ,
, , ,
, , lines 138–289).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2210_09247

/-! ### 1. Jacobian matrices and rank / determinant criteria -/

private theorem sumArrow_single_inl (n m : ℕ) (j : Fin n) :
    LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ (Pi.single (Sum.inl j) 1) =
      (Pi.single j 1, 0) :=
  Prod.ext (funext fun a ↦ by simp [Pi.single_apply]) (funext fun b ↦ by simp)

private theorem sumArrow_single_inr (n m : ℕ) (j : Fin m) :
    LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ (Pi.single (Sum.inr j) 1) =
      (0, Pi.single j 1) :=
  Prod.ext (funext fun a ↦ by simp) (funext fun b ↦ by simp [Pi.single_apply])

/-- The Jacobian matrix of `h : (Fin d → ℝ) → (Fin n → ℝ)` at `z`. -/
def jacobianMatrix {d n : ℕ} (h : (Fin d → ℝ) → (Fin n → ℝ)) (z : Fin d → ℝ) :
    Matrix (Fin n) (Fin d) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ h z : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ))

theorem jacobianMatrix_def {d n : ℕ} (h : (Fin d → ℝ) → (Fin n → ℝ)) (z : Fin d → ℝ) :
    jacobianMatrix h z = LinearMap.toMatrix' (fderiv ℝ h z : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :=
  rfl

@[simp, grind =]
theorem jacobianMatrix_apply {d n : ℕ} (h : (Fin d → ℝ) → (Fin n → ℝ)) (z : Fin d → ℝ)
    (i : Fin n) (j : Fin d) :
    jacobianMatrix h z i j = fderiv ℝ h z (Pi.single j 1) i :=
  rfl

theorem jacobianMatrix_mulVec {d n : ℕ} (h : (Fin d → ℝ) → (Fin n → ℝ)) (z : Fin d → ℝ)
    (v : Fin d → ℝ) : jacobianMatrix h z *ᵥ v = fderiv ℝ h z v :=
  LinearMap.toMatrix'_mulVec _ v

section ProdJacobians

variable {n m : ℕ} (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
  (g : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)) (p : (Fin n → ℝ) × (Fin m → ℝ))

/-- The state Jacobian matrix `\partial_x f(p)` of `f` at `p`. -/
def jacobianStateMatrix : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix'
    (((fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ))).toLinearMap)

theorem jacobianStateMatrix_def :
    jacobianStateMatrix f p = LinearMap.toMatrix'
      (((fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ))).toLinearMap) :=
  rfl

@[simp, grind =]
theorem jacobianStateMatrix_apply (i j : Fin n) :
    jacobianStateMatrix f p i j = fderiv ℝ f p (Pi.single j 1, 0) i := rfl

theorem jacobianStateMatrix_mulVec (v : Fin n → ℝ) :
    jacobianStateMatrix f p *ᵥ v = fderiv ℝ f p (v, 0) :=
  LinearMap.toMatrix'_mulVec _ v

/-- The input Jacobian matrix `\partial_u f(p)` of `f` at `p`. -/
def jacobianInputMatrix : Matrix (Fin n) (Fin m) ℝ :=
  LinearMap.toMatrix'
    (((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ))).toLinearMap)

theorem jacobianInputMatrix_def :
    jacobianInputMatrix f p = LinearMap.toMatrix'
      (((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ))).toLinearMap) :=
  rfl

@[simp, grind =]
theorem jacobianInputMatrix_apply (i : Fin n) (j : Fin m) :
    jacobianInputMatrix f p i j = fderiv ℝ f p (0, Pi.single j 1) i := rfl

theorem jacobianInputMatrix_mulVec (w : Fin m → ℝ) :
    jacobianInputMatrix f p *ᵥ w = fderiv ℝ f p (0, w) :=
  LinearMap.toMatrix'_mulVec _ w

/-- The `(n + m) × (n + m)` block Jacobian matrix of an extended system `(f, g)` at `p`. -/
def jacobianExtMatrix : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (jacobianStateMatrix f p) (jacobianInputMatrix f p)
    (LinearMap.toMatrix'
      (((fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ))).toLinearMap))
    (LinearMap.toMatrix'
      (((fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ))).toLinearMap))

theorem jacobianExtMatrix_def :
    jacobianExtMatrix f g p = Matrix.fromBlocks (jacobianStateMatrix f p)
      (jacobianInputMatrix f p)
      (LinearMap.toMatrix'
        (((fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ))).toLinearMap))
      (LinearMap.toMatrix'
        (((fderiv ℝ g p).comp
          (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ))).toLinearMap)) := rfl

@[simp, grind =]
theorem jacobianExtMatrix_toBlocks₁₁ :
    (jacobianExtMatrix f g p).toBlocks₁₁ = jacobianStateMatrix f p := rfl

@[simp, grind =]
theorem jacobianExtMatrix_toBlocks₁₂ :
    (jacobianExtMatrix f g p).toBlocks₁₂ = jacobianInputMatrix f p := rfl

@[simp, grind =]
theorem jacobianExtMatrix_apply₁₁ (i j : Fin n) :
    jacobianExtMatrix f g p (Sum.inl i) (Sum.inl j) = fderiv ℝ f p (Pi.single j 1, 0) i := rfl

@[simp, grind =]
theorem jacobianExtMatrix_apply₁₂ (i : Fin n) (j : Fin m) :
    jacobianExtMatrix f g p (Sum.inl i) (Sum.inr j) = fderiv ℝ f p (0, Pi.single j 1) i := rfl

@[simp, grind =]
theorem jacobianExtMatrix_apply₂₁ (i : Fin m) (j : Fin n) :
    jacobianExtMatrix f g p (Sum.inr i) (Sum.inl j) = fderiv ℝ g p (Pi.single j 1, 0) i := rfl

@[simp, grind =]
theorem jacobianExtMatrix_apply₂₂ (i j : Fin m) :
    jacobianExtMatrix f g p (Sum.inr i) (Sum.inr j) = fderiv ℝ g p (0, Pi.single j 1) i := rfl

end ProdJacobians

/-- When `f` is differentiable at `p`, `jacobianStateMatrix f p` equals the Jacobian matrix of
`x ↦ f (x, p.2)` at `p.1`. -/
theorem DifferentiableAt.jacobianStateMatrix_eq_jacobianMatrix {n m : ℕ}
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)} {p : (Fin n → ℝ) × (Fin m → ℝ)}
    (hf : DifferentiableAt ℝ f p) :
    jacobianStateMatrix f p = jacobianMatrix (fun x ↦ f (x, p.2)) p.1 := by
  have hcomp : fderiv ℝ (fun x ↦ f (x, p.2)) p.1 =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ)) :=
    (hf.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv
  rw [jacobianStateMatrix_def, jacobianMatrix_def, hcomp]

/-- When `f` is differentiable at `p`, `jacobianInputMatrix f p` equals the Jacobian matrix of
`u ↦ f (p.1, u)` at `p.2`. -/
theorem DifferentiableAt.jacobianInputMatrix_eq_jacobianMatrix {n m : ℕ}
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)} {p : (Fin n → ℝ) × (Fin m → ℝ)}
    (hf : DifferentiableAt ℝ f p) :
    jacobianInputMatrix f p = jacobianMatrix (fun u ↦ f (p.1, u)) p.2 := by
  have hcomp : fderiv ℝ (fun u ↦ f (p.1, u)) p.2 =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)) :=
    (hf.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  rw [jacobianInputMatrix_def, jacobianMatrix_def, hcomp]

/-- The combined `(x, u)`-Jacobian matrix `\partial_{(x, u)} f(p)` with `Fin n ⊕ Fin m` columns. -/
def jacobianSplitMatrix {n m k : ℕ} (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin k → ℝ))
    (p : (Fin n → ℝ) × (Fin m → ℝ)) : Matrix (Fin k) (Fin n ⊕ Fin m) ℝ :=
  LinearMap.toMatrix' ((fderiv ℝ f p).toLinearMap.comp
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).toLinearMap)

theorem jacobianSplitMatrix_def {n m k : ℕ} (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin k → ℝ))
    (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    jacobianSplitMatrix f p = LinearMap.toMatrix' ((fderiv ℝ f p).toLinearMap.comp
      (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).toLinearMap) := rfl

@[simp, grind =]
theorem jacobianSplitMatrix_apply_inl {n m k : ℕ}
    (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin k → ℝ)) (p : (Fin n → ℝ) × (Fin m → ℝ))
    (i : Fin k) (j : Fin n) :
    jacobianSplitMatrix f p i (Sum.inl j) = fderiv ℝ f p (Pi.single j 1, 0) i := by
  rw [jacobianSplitMatrix_def, LinearMap.toMatrix'_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, sumArrow_single_inl]; rfl

@[simp, grind =]
theorem jacobianSplitMatrix_apply_inr {n m k : ℕ}
    (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin k → ℝ)) (p : (Fin n → ℝ) × (Fin m → ℝ))
    (i : Fin k) (j : Fin m) :
    jacobianSplitMatrix f p i (Sum.inr j) = fderiv ℝ f p (0, Pi.single j 1) i := by
  rw [jacobianSplitMatrix_def, LinearMap.toMatrix'_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, sumArrow_single_inr]; rfl

theorem jacobianSplitMatrix_mulVec {n m k : ℕ} (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin k → ℝ))
    (p : (Fin n → ℝ) × (Fin m → ℝ)) (v : Fin n ⊕ Fin m → ℝ) :
    jacobianSplitMatrix f p *ᵥ v = fderiv ℝ f p (v ∘ Sum.inl, v ∘ Sum.inr) := by
  rw [jacobianSplitMatrix_def, LinearMap.toMatrix'_mulVec]; rfl

/-- The Fréchet derivative of `h : (Fin d → ℝ) → (Fin n → ℝ)` at `z` is surjective if and only
if its Jacobian matrix has full row rank `n`. -/
theorem surjective_fderiv_iff_rank_eq {d n : ℕ} (h : (Fin d → ℝ) → (Fin n → ℝ)) (z : Fin d → ℝ) :
    Function.Surjective (fderiv ℝ h z) ↔ (jacobianMatrix h z).rank = n := by
  have hmul : (jacobianMatrix h z).mulVec = ⇑(fderiv ℝ h z) :=
    funext (jacobianMatrix_mulVec h z)
  rw [← hmul, Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]

/-- The Fréchet derivative of `f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)` at `p` is surjective
if and only if its split Jacobian matrix has full row rank `n`. -/
theorem surjective_fderiv_prod_iff_rank_eq {n m : ℕ}
    (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    Function.Surjective (fderiv ℝ f p) ↔ (jacobianSplitMatrix f p).rank = n := by
  let e : (Fin n ⊕ Fin m → ℝ) ≃ (Fin n → ℝ) × (Fin m → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).toEquiv
  have hmul : (jacobianSplitMatrix f p).mulVec = ⇑(fderiv ℝ f p) ∘ e :=
    funext (jacobianSplitMatrix_mulVec f p)
  rw [← (e.surjective_comp (fderiv ℝ f p)), ← hmul,
    Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]

private theorem isInvertible_iff_det_toMatrix'_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : (ι → ℝ) →L[ℝ] (ι → ℝ)) :
    S.IsInvertible ↔ (LinearMap.toMatrix' S.toLinearMap).det ≠ 0 := by
  let M : Matrix ι ι ℝ := LinearMap.toMatrix' S.toLinearMap
  constructor
  · rintro ⟨e, he⟩
    let N : Matrix ι ι ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    have hMN : M * N = 1 := by
      rw [← Matrix.toLin'.injective.eq_iff, Matrix.toLin'_mul, Matrix.toLin'_one]
      apply LinearMap.ext; intro v
      simpa [M, N] using (DFunLike.congr_fun he (e.symm v)).symm
    exact Matrix.det_ne_zero_of_right_inverse hMN
  · intro hdet
    obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hdet)
    let fInv : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.toLin' (U⁻¹ : (Matrix ι ι ℝ)ˣ).val
    have hL : fInv.comp S.toLinearMap = LinearMap.id := by
      have hmul : (U⁻¹ : (Matrix ι ι ℝ)ˣ).val * M = 1 := by rw [← hU, Units.inv_mul]
      simpa [fInv, M] using congrArg Matrix.toLin' hmul
    have hR : S.toLinearMap.comp fInv = LinearMap.id := by
      have hmul : M * (U⁻¹ : (Matrix ι ι ℝ)ˣ).val = 1 := by rw [← hU, Units.mul_inv]
      simpa [fInv, M] using congrArg Matrix.toLin' hmul
    exact ⟨(LinearEquiv.ofLinearMap S.toLinearMap fInv hR hL).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- When `f` and `g` are differentiable at `p`, the Fréchet derivative of `q ↦ (f q, g q)` at `p`
is invertible if and only if the extended Jacobian matrix has nonzero determinant. -/
theorem isInvertible_fderiv_prod_iff_det_ne_zero {n m : ℕ}
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {p : (Fin n → ℝ) × (Fin m → ℝ)}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    (fderiv ℝ (fun q ↦ (f q, g q)) p).IsInvertible ↔ (jacobianExtMatrix f g p).det ≠ 0 := by
  rw [hf.fderiv_prodMk hg]
  let e : (Fin n ⊕ Fin m → ℝ) ≃L[ℝ] (Fin n → ℝ) × (Fin m → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).toContinuousLinearEquiv
  let T : (Fin n ⊕ Fin m → ℝ) →L[ℝ] (Fin n ⊕ Fin m → ℝ) :=
    e.symm.toContinuousLinearMap ∘L ((fderiv ℝ f p).prod (fderiv ℝ g p)) ∘L
      e.toContinuousLinearMap
  have hinv : ((fderiv ℝ f p).prod (fderiv ℝ g p)).IsInvertible ↔ T.IsInvertible := by simp [T]
  rw [hinv, isInvertible_iff_det_toMatrix'_ne_zero]
  have hmat : LinearMap.toMatrix' T.toLinearMap = jacobianExtMatrix f g p := by
    ext (i | i) (j | j) <;> simp [T, e, sumArrow_single_inl, sumArrow_single_inr]
  rw [hmat]

/-! ### 2. Discrete trajectories, submersivity, and system extensions -/

section Systems

variable {n m : ℕ}

/-- A pair `(x, u)` is a trajectory of `f` if `x (k + 1) = f k (x k, u k)` for all `k : ℤ`. -/
def IsDiscreteTrajectory (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) : Prop :=
  ∀ k : ℤ, x (k + 1) = f k (x k, u k)

theorem isDiscreteTrajectory_def (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) :
    IsDiscreteTrajectory f x u ↔ ∀ k : ℤ, x (k + 1) = f k (x k, u k) := Iff.rfl

@[simp, grind =]
theorem isDiscreteTrajectory_iff (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) :
    IsDiscreteTrajectory f x u ↔ ∀ k : ℤ, x (k + 1) = f k (x k, u k) := Iff.rfl

/-- A map `f` is submersive at `p` if it is smooth at `p` with surjective derivative. -/
def IsSubmersiveAt (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (p : (Fin n → ℝ) × (Fin m → ℝ)) : Prop :=
  ContDiffAt ℝ ⊤ f p ∧ Function.Surjective (fderiv ℝ f p)

theorem isSubmersiveAt_def (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    IsSubmersiveAt f p ↔ ContDiffAt ℝ ⊤ f p ∧ Function.Surjective (fderiv ℝ f p) := Iff.rfl

@[simp, grind =]
theorem isSubmersiveAt_iff (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    IsSubmersiveAt f p ↔ ContDiffAt ℝ ⊤ f p ∧ Function.Surjective (fderiv ℝ f p) := Iff.rfl

/-- Submersivity at `p` in terms of the full-rank condition on `jacobianSplitMatrix f p`. -/
theorem isSubmersiveAt_iff_rank_eq (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    IsSubmersiveAt f p ↔ ContDiffAt ℝ ⊤ f p ∧ (jacobianSplitMatrix f p).rank = n := by
  rw [isSubmersiveAt_iff, surjective_fderiv_prod_iff_rank_eq]

/-- A time-varying system `f` is submersive along `(x, u)` if `f k` is submersive at
`(x k, u k)` for every `k : ℤ`. -/
def IsSubmersiveAlong (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) : Prop :=
  ∀ k : ℤ, IsSubmersiveAt (f k) (x k, u k)

theorem isSubmersiveAlong_def (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) :
    IsSubmersiveAlong f x u ↔ ∀ k : ℤ, IsSubmersiveAt (f k) (x k, u k) := Iff.rfl

@[simp, grind =]
theorem isSubmersiveAlong_iff (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) :
    IsSubmersiveAlong f x u ↔ ∀ k : ℤ, IsSubmersiveAt (f k) (x k, u k) := Iff.rfl

/-- A map `g` forms a regular extension of `f` at `p` when both are smooth at `p` and
`q ↦ (f q, g q)` has an invertible Fréchet derivative at `p`. -/
def IsRegularExtensionAt (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)) (p : (Fin n → ℝ) × (Fin m → ℝ)) : Prop :=
  ContDiffAt ℝ ⊤ f p ∧ ContDiffAt ℝ ⊤ g p ∧ (fderiv ℝ (fun q ↦ (f q, g q)) p).IsInvertible

theorem isRegularExtensionAt_def (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    IsRegularExtensionAt f g p ↔
      ContDiffAt ℝ ⊤ f p ∧ ContDiffAt ℝ ⊤ g p ∧ (fderiv ℝ (fun q ↦ (f q, g q)) p).IsInvertible :=
  Iff.rfl

@[simp, grind =]
theorem isRegularExtensionAt_iff (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    IsRegularExtensionAt f g p ↔
      ContDiffAt ℝ ⊤ f p ∧ ContDiffAt ℝ ⊤ g p ∧ (fderiv ℝ (fun q ↦ (f q, g q)) p).IsInvertible :=
  Iff.rfl

/-- Regular extension at `p` in terms of the nonvanishing determinant of `jacobianExtMatrix`. -/
theorem isRegularExtensionAt_iff_det_ne_zero (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    IsRegularExtensionAt f g p ↔
      ContDiffAt ℝ ⊤ f p ∧ ContDiffAt ℝ ⊤ g p ∧ (jacobianExtMatrix f g p).det ≠ 0 :=
  ⟨fun ⟨hf, hg, h⟩ ↦ ⟨hf, hg, (isInvertible_fderiv_prod_iff_det_ne_zero
    (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))).1 h⟩,
   fun ⟨hf, hg, h⟩ ↦ ⟨hf, hg, (isInvertible_fderiv_prod_iff_det_ne_zero
    (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))).2 h⟩⟩

/-- A time-varying map `g` is a regular system extension of `f` along `(x, u)` if `g k` is a
regular extension of `f k` at `(x k, u k)` for every `k : ℤ`. -/
def IsSystemExtensionAlong (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) : Prop :=
  ∀ k : ℤ, IsRegularExtensionAt (f k) (g k) (x k, u k)

theorem isSystemExtensionAlong_def (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) :
    IsSystemExtensionAlong f g x u ↔ ∀ k : ℤ, IsRegularExtensionAt (f k) (g k) (x k, u k) :=
  Iff.rfl

@[simp, grind =]
theorem isSystemExtensionAlong_iff (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) :
    IsSystemExtensionAlong f g x u ↔ ∀ k : ℤ, IsRegularExtensionAt (f k) (g k) (x k, u k) :=
  Iff.rfl

/-- Every map `f` that is submersive at `p` admits a continuous linear extension
`g : (Fin n → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)` forming a regular extension at `p`. -/
theorem exists_extension_of_isSubmersiveAt {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {p : (Fin n → ℝ) × (Fin m → ℝ)} (hf : IsSubmersiveAt f p) :
    ∃ g : (Fin n → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin m → ℝ), IsRegularExtensionAt f g p := by
  let L := fderiv ℝ f p
  have hLrange : L.range = ⊤ := LinearMap.range_eq_top.2 hf.2
  obtain ⟨P, hP⟩ := ContinuousLinearMap.ker_closedComplemented_of_finiteDimensional_range L
  have hdim_sum := L.toLinearMap.finrank_range_add_finrank_ker
  have hdim_E : Module.finrank ℝ ((Fin n → ℝ) × (Fin m → ℝ)) = n + m := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hdim_range : Module.finrank ℝ L.range = n := by
    rw [hLrange, finrank_top, Module.finrank_fin_fun]
  have hdim_ker : Module.finrank ℝ L.ker = Module.finrank ℝ (Fin m → ℝ) := by
    rw [Module.finrank_fin_fun]; omega
  let e : L.ker ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.ofFinrankEq hdim_ker
  let g : (Fin n → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := e.toContinuousLinearMap.comp P
  refine ⟨g, hf.1, g.contDiff.contDiffAt, ?_⟩
  rw [(hf.1.differentiableAt (by simp)).fderiv_prodMk g.differentiableAt, g.fderiv]
  let Φ₀ := L.equivProdOfSurjectiveOfIsCompl P hLrange
    (LinearMap.range_eq_of_proj hP) (LinearMap.isCompl_of_proj hP)
  exact ⟨Φ₀.trans ((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).prodCongr e),
    ContinuousLinearMap.ext fun _ ↦ Prod.ext rfl rfl⟩

/-- A regular extension `(f, g)` at `p` admits a smooth local inverse `ψ` around `(f p, g p)`. -/
theorem IsRegularExtensionAt.exists_localInverse
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {p : (Fin n → ℝ) × (Fin m → ℝ)}
    (hfg : IsRegularExtensionAt f g p) :
    ∃ ψ : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ),
      ContDiffAt ℝ ⊤ ψ (f p, g p) ∧ ψ (f p, g p) = p ∧
      (∀ᶠ q in 𝓝 p, ψ (f q, g q) = q) ∧
      (∀ᶠ y in 𝓝 (f p, g p), (f (ψ y), g (ψ y)) = y) := by
  obtain ⟨hf, hg, ⟨e, he⟩⟩ := hfg
  have hF : ContDiffAt ℝ ⊤ (fun q ↦ (f q, g q)) p := hf.prodMk hg
  have hF' : HasFDerivAt (fun q ↦ (f q, g q)) (e : _ →L[ℝ] _) p :=
    he ▸ (hF.differentiableAt (by simp)).hasFDerivAt
  have hstrict := hF.hasStrictFDerivAt hF' (by simp)
  refine ⟨hF.localInverse hF' (by simp), hF.to_localInverse hF' (by simp),
    hF.localInverse_apply_image hF' (by simp), hstrict.eventually_left_inverse,
    hstrict.eventually_right_inverse⟩

/-- Along a trajectory where `f` is submersive at every time step `k : ℤ`, there exist an
extended system map `g` and smooth local inverses `ψ` at all time steps `k : ℤ`. -/
theorem IsSubmersiveAlong.exists_extension_and_inverse
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ} (hf : IsSubmersiveAlong f x u) :
    ∃ (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
      (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)),
      IsSystemExtensionAlong f g x u ∧ ∀ k : ℤ,
        ContDiffAt ℝ ⊤ (ψ k) (f k (x k, u k), g k (x k, u k)) ∧
        ψ k (f k (x k, u k), g k (x k, u k)) = (x k, u k) ∧
        (∀ᶠ q in 𝓝 (x k, u k), ψ k (f k q, g k q) = q) ∧
        (∀ᶠ y in 𝓝 (f k (x k, u k), g k (x k, u k)), (f k (ψ k y), g k (ψ k y)) = y) := by
  have hstep : ∀ k : ℤ, ∃ g_k ψ_k, IsRegularExtensionAt (f k) g_k (x k, u k) ∧
      ContDiffAt ℝ ⊤ ψ_k (f k (x k, u k), g_k (x k, u k)) ∧
      ψ_k (f k (x k, u k), g_k (x k, u k)) = (x k, u k) ∧
      (∀ᶠ q in 𝓝 (x k, u k), ψ_k (f k q, g_k q) = q) ∧
      (∀ᶠ y in 𝓝 (f k (x k, u k), g_k (x k, u k)), (f k (ψ_k y), g_k (ψ_k y)) = y) := by
    intro k
    obtain ⟨g_k, hg_k⟩ := exists_extension_of_isSubmersiveAt (hf k)
    obtain ⟨ψ_k, h1, h2, h3, h4⟩ := hg_k.exists_localInverse
    exact ⟨g_k, ψ_k, hg_k, h1, h2, h3, h4⟩
  choose g ψ hreg h1 h2 h3 h4 using hstep
  exact ⟨g, ψ, hreg, fun k ↦ ⟨h1 k, h2 k, h3 k, h4 k⟩⟩

/-- Every regular extension `(f, g)` at `p` implies submersivity of `f` at `p`. -/
theorem IsRegularExtensionAt.isSubmersiveAt
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {p : (Fin n → ℝ) × (Fin m → ℝ)}
    (hfg : IsRegularExtensionAt f g p) : IsSubmersiveAt f p := by
  obtain ⟨hf, hg, ⟨e, he⟩⟩ := hfg
  refine ⟨hf, fun v ↦ ?_⟩
  have hprod : fderiv ℝ (fun q ↦ (f q, g q)) p = (fderiv ℝ f p).prod (fderiv ℝ g p) :=
    (hf.differentiableAt (by simp)).fderiv_prodMk (hg.differentiableAt (by simp))
  refine ⟨e.symm (v, 0), ?_⟩
  have hval : (fderiv ℝ (fun q ↦ (f q, g q)) p) (e.symm (v, 0)) = (v, 0) := by
    rw [← he]; exact e.apply_symm_apply (v, 0)
  rw [hprod] at hval
  exact congrArg Prod.fst hval

/-- Every regular system extension along `(x, u)` implies submersivity of `f` along `(x, u)`. -/
theorem IsSystemExtensionAlong.isSubmersiveAlong
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hfg : IsSystemExtensionAlong f g x u) : IsSubmersiveAlong f x u :=
  fun k ↦ (hfg k).isSubmersiveAt

/-- When `\mathrm{rank}(\partial_x f(p)) = n`, the input projection `Prod.snd` forms a regular
extension of `f` at `p`, yielding a smooth local state inverse `ψ_x` with respect to `x` for
fixed input `u`. -/
theorem exists_localStateInverse_of_rank_jacobianStateMatrix_eq
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)} {p : (Fin n → ℝ) × (Fin m → ℝ)}
    (hf : ContDiffAt ℝ ⊤ f p) (hrank : (jacobianStateMatrix f p).rank = n) :
    IsRegularExtensionAt f Prod.snd p ∧
      ∃ ψ_x : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ),
        ContDiffAt ℝ ⊤ ψ_x (f p, p.2) ∧ ψ_x (f p, p.2) = p.1 ∧
        (∀ᶠ q in 𝓝 p, ψ_x (f q, q.2) = q.1) ∧
        (∀ᶠ y in 𝓝 (f p, p.2), f (ψ_x y, y.2) = y.1) := by
  let M := jacobianStateMatrix f p
  have hsurj : Function.Surjective (Matrix.toLin' M) := by
    change Function.Surjective M.mulVec
    rwa [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective (Matrix.toLin' M)
    (LinearMap.range_eq_top.2 hsurj)
  have hMN : M * LinearMap.toMatrix' R = 1 := by
    rw [← Matrix.toLin'.injective.eq_iff, Matrix.toLin'_mul, Matrix.toLin'_toMatrix',
      Matrix.toLin'_one]
    exact hR
  have hdetM : M.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse hMN
  have hsnd : (Prod.snd : (Fin n → ℝ) × (Fin m → ℝ) → Fin m → ℝ) =
      ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ) := rfl
  have hExtEq : jacobianExtMatrix f Prod.snd p =
      Matrix.fromBlocks M (jacobianInputMatrix f p) 0 1 := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · rw [jacobianExtMatrix_apply₂₁, hsnd, ContinuousLinearMap.fderiv]; rfl
    · rw [jacobianExtMatrix_apply₂₂, hsnd, ContinuousLinearMap.fderiv]
      simp [Matrix.one_apply, Pi.single_apply]
  have hdetExt : (jacobianExtMatrix f Prod.snd p).det ≠ 0 := by
    rw [hExtEq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact hdetM
  have hreg : IsRegularExtensionAt f Prod.snd p :=
    (isRegularExtensionAt_iff_det_ne_zero f Prod.snd p).2 ⟨hf, contDiffAt_snd, hdetExt⟩
  obtain ⟨ψ, hψ_sm, hψ_pt, hψ_L, hψ_R⟩ := hreg.exists_localInverse
  refine ⟨hreg, fun y ↦ (ψ y).1, contDiffAt_fst.comp _ hψ_sm, congrArg Prod.fst hψ_pt, ?_, ?_⟩
  · filter_upwards [hψ_L] with q hq
    exact congrArg Prod.fst hq
  · filter_upwards [hψ_R] with y hy
    obtain ⟨hy1, hy2⟩ := Prod.ext_iff.1 hy
    have hpair : ((ψ y).1, y.2) = ψ y := Prod.ext rfl hy2.symm
    rw [hpair]; exact hy1

/-- Along a trajectory `(x, u)` where `f k` is smooth at `(x k, u k)` and the state Jacobian
`\partial_x f(k, x(k), u(k))` has full rank `n` for all `k : ℤ`, the input projection `Prod.snd`
forms a regular system extension along `(x, u)` and there exist smooth local state inverses
`ψ_x k` recovering `x k` from `(x (k + 1), u k)` locally around `(x (k + 1), u k)`. -/
theorem exists_stateInverse_along_of_rank_jacobianStateMatrix_eq
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u)
    (hf : ∀ k : ℤ, ContDiffAt ℝ ⊤ (f k) (x k, u k))
    (hrank : ∀ k : ℤ, (jacobianStateMatrix (f k) (x k, u k)).rank = n) :
    IsSystemExtensionAlong f (fun _ q ↦ q.2) x u ∧
      ∃ ψ_x : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ),
        ∀ k : ℤ,
          ContDiffAt ℝ ⊤ (ψ_x k) (x (k + 1), u k) ∧
          ψ_x k (x (k + 1), u k) = x k ∧
          (∀ᶠ q in 𝓝 (x k, u k), ψ_x k (f k q, q.2) = q.1) ∧
          (∀ᶠ y in 𝓝 (x (k + 1), u k), f k (ψ_x k y, y.2) = y.1) := by
  have hstep : ∀ k : ℤ, IsRegularExtensionAt (f k) Prod.snd (x k, u k) ∧
      ∃ ψ_k : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ),
        ContDiffAt ℝ ⊤ ψ_k (x (k + 1), u k) ∧
        ψ_k (x (k + 1), u k) = x k ∧
        (∀ᶠ q in 𝓝 (x k, u k), ψ_k (f k q, q.2) = q.1) ∧
        (∀ᶠ y in 𝓝 (x (k + 1), u k), f k (ψ_k y, y.2) = y.1) := by
    intro k
    have hloc := exists_localStateInverse_of_rank_jacobianStateMatrix_eq (hf k) (hrank k)
    rw [← hx k] at hloc
    exact hloc
  refine ⟨fun k ↦ (hstep k).1, ?_⟩
  choose ψ_x h1 h2 h3 h4 using fun k ↦ (hstep k).2
  exact ⟨ψ_x, fun k ↦ ⟨h1 k, h2 k, h3 k, h4 k⟩⟩

end Systems

/-! ### 3. Shift coordinates and forward / backward shift operators -/

private lemma int_add_one_add (k : ℤ) (j : ℕ) :
    (k + 1) + (j : ℤ) = k + ((j + 1 : ℕ) : ℤ) := by omega

/-- Finite-window shift coordinates `(ζ_{[-1]}, ..., ζ_{[-l₁]}, x, u_{[0]}, ..., u_{[l₂]})`
for an `n`-state, `m`-input discrete-time system. -/
abbrev ShiftCoord (n m l₁ l₂ : ℕ) : Type :=
  (Fin l₁ → Fin m → ℝ) × (Fin n → ℝ) × (Fin (l₂ + 1) → Fin m → ℝ)

section CoordMaps

variable {n m : ℕ}

/-- Re-indexing map on `ShiftCoord` induced by equalities of window lengths. -/
def shiftCoordCast {l₁ l₁' l₂ l₂' : ℕ} (h₁ : l₁ = l₁') (h₂ : l₂ = l₂') :
    ShiftCoord n m l₁ l₂ →L[ℝ] ShiftCoord n m l₁' l₂' where
  toFun p := (fun b ↦ p.1 (Fin.cast h₁.symm b), p.2.1,
    fun a ↦ p.2.2 (Fin.cast (congrArg (· + 1) h₂.symm) a))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

theorem shiftCoordCast_def {l₁ l₁' l₂ l₂' : ℕ} (h₁ : l₁ = l₁') (h₂ : l₂ = l₂')
    (p : ShiftCoord n m l₁ l₂) :
    shiftCoordCast h₁ h₂ p = (fun b ↦ p.1 (Fin.cast h₁.symm b), p.2.1,
      fun a ↦ p.2.2 (Fin.cast (congrArg (· + 1) h₂.symm) a)) := rfl

@[simp, grind =]
theorem shiftCoordCast_apply_fst {l₁ l₁' l₂ l₂' : ℕ} (h₁ : l₁ = l₁') (h₂ : l₂ = l₂')
    (p : ShiftCoord n m l₁ l₂) (b : Fin l₁') :
    (shiftCoordCast h₁ h₂ p).1 b = p.1 (Fin.cast h₁.symm b) := rfl

@[simp, grind =]
theorem shiftCoordCast_apply_snd_fst {l₁ l₁' l₂ l₂' : ℕ} (h₁ : l₁ = l₁') (h₂ : l₂ = l₂')
    (p : ShiftCoord n m l₁ l₂) : (shiftCoordCast h₁ h₂ p).2.1 = p.2.1 := rfl

@[simp, grind =]
theorem shiftCoordCast_apply_snd_snd {l₁ l₁' l₂ l₂' : ℕ} (h₁ : l₁ = l₁') (h₂ : l₂ = l₂')
    (p : ShiftCoord n m l₁ l₂) (a : Fin (l₂' + 1)) :
    (shiftCoordCast h₁ h₂ p).2.2 a = p.2.2 (Fin.cast (congrArg (· + 1) h₂.symm) a) := rfl

@[simp]
theorem shiftCoordCast_rfl {l₁ l₂ : ℕ} (p : ShiftCoord n m l₁ l₂) :
    shiftCoordCast (n := n) (m := m) (l₁ := l₁) (l₂ := l₂) rfl rfl p = p := rfl

theorem shiftCoordCast_comp {l₁ l₁' l₁'' l₂ l₂' l₂'' : ℕ}
    (h₁ : l₁ = l₁') (h₁' : l₁' = l₁'') (h₂ : l₂ = l₂') (h₂' : l₂' = l₂'')
    (p : ShiftCoord n m l₁ l₂) :
    shiftCoordCast h₁' h₂' (shiftCoordCast h₁ h₂ p) =
      shiftCoordCast (h₁.trans h₁') (h₂.trans h₂') p := rfl

/-- Projection truncating a larger shift window `(l₁', l₂')` down to `(l₁, l₂)`. -/
def truncateShift {l₁ l₁' l₂ l₂' : ℕ} (h₁ : l₁ ≤ l₁') (h₂ : l₂ ≤ l₂') :
    ShiftCoord n m l₁' l₂' →L[ℝ] ShiftCoord n m l₁ l₂ where
  toFun p := (fun b ↦ p.1 (Fin.castLE h₁ b), p.2.1,
    fun a ↦ p.2.2 (Fin.castLE (Nat.add_le_add_right h₂ 1) a))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

theorem truncateShift_def {l₁ l₁' l₂ l₂' : ℕ} (h₁ : l₁ ≤ l₁') (h₂ : l₂ ≤ l₂')
    (p : ShiftCoord n m l₁' l₂') :
    truncateShift h₁ h₂ p = (fun b ↦ p.1 (Fin.castLE h₁ b), p.2.1,
      fun a ↦ p.2.2 (Fin.castLE (Nat.add_le_add_right h₂ 1) a)) := rfl

@[simp, grind =]
theorem truncateShift_apply_fst {l₁ l₁' l₂ l₂' : ℕ} (h₁ : l₁ ≤ l₁') (h₂ : l₂ ≤ l₂')
    (p : ShiftCoord n m l₁' l₂') (b : Fin l₁) :
    (truncateShift h₁ h₂ p).1 b = p.1 (Fin.castLE h₁ b) := rfl

@[simp, grind =]
theorem truncateShift_apply_snd_fst {l₁ l₁' l₂ l₂' : ℕ} (h₁ : l₁ ≤ l₁') (h₂ : l₂ ≤ l₂')
    (p : ShiftCoord n m l₁' l₂') : (truncateShift h₁ h₂ p).2.1 = p.2.1 := rfl

@[simp, grind =]
theorem truncateShift_apply_snd_snd {l₁ l₁' l₂ l₂' : ℕ} (h₁ : l₁ ≤ l₁') (h₂ : l₂ ≤ l₂')
    (p : ShiftCoord n m l₁' l₂') (a : Fin (l₂ + 1)) :
    (truncateShift h₁ h₂ p).2.2 a = p.2.2 (Fin.castLE (Nat.add_le_add_right h₂ 1) a) := rfl

@[simp]
theorem truncateShift_refl {l₁ l₂ : ℕ} (p : ShiftCoord n m l₁ l₂) :
    truncateShift (n := n) (m := m) (l₁ := l₁) (l₂ := l₂) le_rfl le_rfl p = p := rfl

theorem truncateShift_comp {l₁ l₁' l₁'' l₂ l₂' l₂'' : ℕ}
    (h₁ : l₁ ≤ l₁') (h₁' : l₁' ≤ l₁'') (h₂ : l₂ ≤ l₂') (h₂' : l₂' ≤ l₂'')
    (p : ShiftCoord n m l₁'' l₂'') :
    truncateShift h₁ h₂ (truncateShift h₁' h₂' p) =
      truncateShift (h₁.trans h₁') (h₂.trans h₂') p := rfl

/-- Finite-window evaluation of trajectories `(ζ, x, u)` at time `k` in `ShiftCoord n m l₁ l₂`. -/
def trajJet (ζ : ℤ → Fin m → ℝ) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (l₁ l₂ : ℕ) (k : ℤ) : ShiftCoord n m l₁ l₂ :=
  (fun b ↦ ζ (k - (b.1 + 1 : ℤ)), x k, fun a ↦ u (k + (a.1 : ℤ)))

theorem trajJet_def (ζ : ℤ → Fin m → ℝ) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (l₁ l₂ : ℕ) (k : ℤ) :
    trajJet ζ x u l₁ l₂ k =
      (fun b ↦ ζ (k - (b.1 + 1 : ℤ)), x k, fun a ↦ u (k + (a.1 : ℤ))) := rfl

@[simp, grind =]
theorem trajJet_fst (ζ : ℤ → Fin m → ℝ) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (l₁ l₂ : ℕ) (k : ℤ) (b : Fin l₁) : (trajJet ζ x u l₁ l₂ k).1 b = ζ (k - (b.1 + 1 : ℤ)) := rfl

@[simp, grind =]
theorem trajJet_snd_fst (ζ : ℤ → Fin m → ℝ) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (l₁ l₂ : ℕ) (k : ℤ) : (trajJet ζ x u l₁ l₂ k).2.1 = x k := rfl

@[simp, grind =]
theorem trajJet_snd_snd (ζ : ℤ → Fin m → ℝ) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (l₁ l₂ : ℕ) (k : ℤ) (a : Fin (l₂ + 1)) :
    (trajJet ζ x u l₁ l₂ k).2.2 a = u (k + (a.1 : ℤ)) := rfl

@[simp]
theorem shiftCoordCast_trajJet {l₁ l₁' l₂ l₂' : ℕ} (h₁ : l₁ = l₁') (h₂ : l₂ = l₂')
    (ζ : ℤ → Fin m → ℝ) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    shiftCoordCast h₁ h₂ (trajJet ζ x u l₁ l₂ k) = trajJet ζ x u l₁' l₂' k := rfl

@[simp]
theorem truncateShift_trajJet {l₁ l₁' l₂ l₂' : ℕ} (h₁ : l₁ ≤ l₁') (h₂ : l₂ ≤ l₂')
    (ζ : ℤ → Fin m → ℝ) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    truncateShift h₁ h₂ (trajJet ζ x u l₁' l₂' k) = trajJet ζ x u l₁ l₂ k := rfl

end CoordMaps

section ForwardShift

variable {n m : ℕ} (f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
  (g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))

/-- Coordinate forward-shift map at time step `k` induced by the extended system `(f, g)`. -/
def forwardShiftCoord (k : ℤ) (l₁ l₂ : ℕ) :
    ShiftCoord n m (l₁ - 1) (l₂ + 1) → ShiftCoord n m l₁ l₂ :=
  fun p ↦ (fun b ↦ if hb : b.1 = 0 then g k (p.2.1, p.2.2 0) else p.1 ⟨b.1 - 1, by omega⟩,
    f k (p.2.1, p.2.2 0), fun a ↦ p.2.2 a.succ)

theorem forwardShiftCoord_def (k : ℤ) (l₁ l₂ : ℕ) (p : ShiftCoord n m (l₁ - 1) (l₂ + 1)) :
    forwardShiftCoord f g k l₁ l₂ p =
      (fun b ↦ if hb : b.1 = 0 then g k (p.2.1, p.2.2 0) else p.1 ⟨b.1 - 1, by omega⟩,
        f k (p.2.1, p.2.2 0), fun a ↦ p.2.2 a.succ) := rfl

theorem forwardShiftCoord_fst_apply (k : ℤ) (l₁ l₂ : ℕ) (p : ShiftCoord n m (l₁ - 1) (l₂ + 1))
    (b : Fin l₁) :
    (forwardShiftCoord f g k l₁ l₂ p).1 b =
      if hb : b.1 = 0 then g k (p.2.1, p.2.2 0) else p.1 ⟨b.1 - 1, by omega⟩ := rfl

@[simp, grind =]
theorem forwardShiftCoord_fst_zero (k : ℤ) {l₁ : ℕ} (l₂ : ℕ) (h₁ : 0 < l₁)
    (p : ShiftCoord n m (l₁ - 1) (l₂ + 1)) :
    (forwardShiftCoord f g k l₁ l₂ p).1 ⟨0, h₁⟩ = g k (p.2.1, p.2.2 0) := by
  simp [forwardShiftCoord_def]

@[simp, grind =]
theorem forwardShiftCoord_fst_succ (k : ℤ) (l₁ l₂ : ℕ) (p : ShiftCoord n m (l₁ - 1) (l₂ + 1))
    (b : Fin (l₁ - 1)) :
    (forwardShiftCoord f g k l₁ l₂ p).1 ⟨b.1 + 1, by omega⟩ = p.1 b := by
  simp [forwardShiftCoord_def]

@[simp, grind =]
theorem forwardShiftCoord_snd_fst (k : ℤ) (l₁ l₂ : ℕ) (p : ShiftCoord n m (l₁ - 1) (l₂ + 1)) :
    (forwardShiftCoord f g k l₁ l₂ p).2.1 = f k (p.2.1, p.2.2 0) := rfl

@[simp, grind =]
theorem forwardShiftCoord_snd_snd (k : ℤ) (l₁ l₂ : ℕ) (p : ShiftCoord n m (l₁ - 1) (l₂ + 1))
    (a : Fin (l₂ + 1)) : (forwardShiftCoord f g k l₁ l₂ p).2.2 a = p.2.2 a.succ := rfl

theorem forwardShiftCoord_cast {l₁ l₁' l₂ l₂' : ℕ} (k : ℤ) (h₁ : l₁ = l₁') (h₂ : l₂ = l₂')
    (p : ShiftCoord n m (l₁ - 1) (l₂ + 1)) :
    shiftCoordCast h₁ h₂ (forwardShiftCoord f g k l₁ l₂ p) =
      forwardShiftCoord f g k l₁' l₂'
        (shiftCoordCast (congrArg (· - 1) h₁) (congrArg (· + 1) h₂) p) := by
  subst h₁ h₂; rfl

/-- The forward-shift operator `δ` acting on time-dependent functions `h` of shift coordinates. -/
def shiftOp {E : Type*} {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E) :
    ℤ → ShiftCoord n m (l₁ - 1) (l₂ + 1) → E :=
  fun k p ↦ h (k + 1) (forwardShiftCoord f g k l₁ l₂ p)

theorem shiftOp_def {E : Type*} {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E) :
    shiftOp f g h = fun k p ↦ h (k + 1) (forwardShiftCoord f g k l₁ l₂ p) := rfl

@[simp, grind =]
theorem shiftOp_apply {E : Type*} {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ)
    (p : ShiftCoord n m (l₁ - 1) (l₂ + 1)) :
    shiftOp f g h k p = h (k + 1) (forwardShiftCoord f g k l₁ l₂ p) := rfl

/-- State trajectory propagated forward `j` steps from shift coordinates `p` at time `k`. -/
def iterForwardState (k : ℤ) {l₁ l₂ : ℕ} (p : ShiftCoord n m l₁ l₂) : ℕ → Fin n → ℝ
  | 0 => p.2.1
  | j + 1 =>
      if hj : j < l₂ + 1 then f (k + j) (iterForwardState k p j, p.2.2 ⟨j, hj⟩) else 0

@[simp, grind =]
theorem iterForwardState_zero (k : ℤ) {l₁ l₂ : ℕ} (p : ShiftCoord n m l₁ l₂) :
    iterForwardState f k p 0 = p.2.1 := rfl

theorem iterForwardState_succ (k : ℤ) {l₁ l₂ : ℕ} (p : ShiftCoord n m l₁ l₂) {j : ℕ}
    (hj : j < l₂ + 1) :
    iterForwardState f k p (j + 1) = f (k + j) (iterForwardState f k p j, p.2.2 ⟨j, hj⟩) := by
  simp [iterForwardState, hj]

theorem iterForwardState_forwardShiftCoord (k : ℤ) (l₁ l₂ : ℕ)
    (p : ShiftCoord n m (l₁ - 1) (l₂ + 1)) :
    ∀ j ≤ l₂, iterForwardState f (k + 1) (forwardShiftCoord f g k l₁ l₂ p) j =
      iterForwardState f k p (j + 1) := by
  intro j hj
  induction j with
  | zero => simp [iterForwardState]
  | succ j ih =>
      have hj' : j < l₂ + 1 := by omega
      have hj1 : j + 1 < l₂ + 1 + 1 := by omega
      rw [iterForwardState_succ f (k + 1) _ hj', ih (by omega),
        iterForwardState_succ f k p hj1, int_add_one_add]
      rfl

/-- Iterated `α`-fold coordinate forward-shift map at time `k`. -/
def iterForwardShiftCoord (k : ℤ) (l₁ l₂ : ℕ) :
    (α : ℕ) → ShiftCoord n m (l₁ - α) (l₂ + α) → ShiftCoord n m l₁ l₂
  | 0, p => p
  | α + 1, p =>
      iterForwardShiftCoord (k + 1) l₁ l₂ α (forwardShiftCoord f g k (l₁ - α) (l₂ + α) p)

@[simp, grind =]
theorem iterForwardShiftCoord_zero (k : ℤ) (l₁ l₂ : ℕ) (p : ShiftCoord n m l₁ l₂) :
    iterForwardShiftCoord f g k l₁ l₂ 0 p = p := rfl

theorem iterForwardShiftCoord_succ (k : ℤ) (l₁ l₂ α : ℕ)
    (p : ShiftCoord n m (l₁ - (α + 1)) (l₂ + (α + 1))) :
    iterForwardShiftCoord f g k l₁ l₂ (α + 1) p =
      iterForwardShiftCoord f g (k + 1) l₁ l₂ α
        (forwardShiftCoord f g k (l₁ - α) (l₂ + α) p) := rfl

theorem iterForwardShiftCoord_succ_right (k : ℤ) (l₁ l₂ α : ℕ)
    (p : ShiftCoord n m (l₁ - (α + 1)) (l₂ + (α + 1))) :
    iterForwardShiftCoord f g k l₁ l₂ (α + 1) p =
      forwardShiftCoord f g (k + α) l₁ l₂
        (iterForwardShiftCoord f g k (l₁ - 1) (l₂ + 1) α
          (shiftCoordCast (Nat.sub_right_comm l₁ 1 α).symm (by omega) p)) := by
  induction α generalizing k l₁ l₂ with
  | zero => simp [iterForwardShiftCoord_succ]
  | succ α ih =>
      have h₁' : l₁ - (α + 1) = (l₁ - 1) - α := (Nat.sub_right_comm l₁ 1 α).symm
      have hcast := forwardShiftCoord_cast f g k h₁' (by omega : l₂ + (α + 1) = (l₂ + 1) + α) p
      rw [iterForwardShiftCoord_succ, ih (k + 1) l₁ l₂ (forwardShiftCoord f g k _ _ p)]
      simp only [int_add_one_add, hcast]
      rfl

/-- The iterated forward-shift operator `δ^α` acting on time-dependent shift-coordinate
functions. -/
def iterShiftOp {E : Type*} (α : ℕ) {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E) :
    ℤ → ShiftCoord n m (l₁ - α) (l₂ + α) → E :=
  fun k p ↦ h (k + α) (iterForwardShiftCoord f g k l₁ l₂ α p)

theorem iterShiftOp_def {E : Type*} (α : ℕ) {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E) :
    iterShiftOp f g α h = fun k p ↦ h (k + α) (iterForwardShiftCoord f g k l₁ l₂ α p) := rfl

theorem iterShiftOp_apply {E : Type*} (α : ℕ) {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E)
    (k : ℤ) (p : ShiftCoord n m (l₁ - α) (l₂ + α)) :
    iterShiftOp f g α h k p = h (k + α) (iterForwardShiftCoord f g k l₁ l₂ α p) := rfl

@[simp, grind =]
theorem iterShiftOp_zero {E : Type*} {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E) :
    iterShiftOp f g 0 h = h := by ext k p; simp [iterShiftOp_apply]

theorem iterShiftOp_succ_left {E : Type*} (α : ℕ) {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E) :
    iterShiftOp f g (α + 1) h = shiftOp f g (iterShiftOp f g α h) := by
  ext k p
  simp only [iterShiftOp_apply, shiftOp_apply, iterForwardShiftCoord_succ, int_add_one_add]

theorem iterShiftOp_succ_right {E : Type*} (α : ℕ) {l₁ l₂ : ℕ}
    (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ)
    (p : ShiftCoord n m (l₁ - (α + 1)) (l₂ + (α + 1))) :
    iterShiftOp f g (α + 1) h k p = iterShiftOp f g α (shiftOp f g h) k
      (shiftCoordCast (Nat.sub_right_comm l₁ 1 α).symm (by omega) p) := by
  simp only [iterShiftOp_apply, shiftOp_apply, iterForwardShiftCoord_succ_right]
  rw [show (k + (α : ℤ)) + 1 = k + ((α + 1 : ℕ) : ℤ) by omega]

end ForwardShift

section ForwardShiftProps

variable {n m : ℕ} {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
  {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}

/-- Smoothness of `forwardShiftCoord f g k l₁ l₂` at `p` from smoothness of `f k` and `g k` at
`(p.2.1, p.2.2 0)`. -/
theorem contDiffAt_forwardShiftCoord {k : ℤ} {l₁ l₂ : ℕ}
    {p : ShiftCoord n m (l₁ - 1) (l₂ + 1)}
    (hf : ContDiffAt ℝ ⊤ (f k) (p.2.1, p.2.2 0))
    (hg : ContDiffAt ℝ ⊤ (g k) (p.2.1, p.2.2 0)) :
    ContDiffAt ℝ ⊤ (forwardShiftCoord f g k l₁ l₂) p := by
  have hL : ContDiffAt ℝ ⊤ (fun q : ShiftCoord n m (l₁ - 1) (l₂ + 1) ↦ (q.2.1, q.2.2 0)) p :=
    (contDiffAt_snd.comp p contDiffAt_id).fst.prodMk
      ((contDiffAt_apply ℝ (fun _ : Fin (l₂ + 2) ↦ Fin m → ℝ) 0 p.2.2).comp p
        (contDiffAt_snd.comp p (contDiffAt_snd.comp p contDiffAt_id)))
  refine ContDiffAt.prodMk (contDiffAt_pi.2 fun b ↦ ?_)
    (ContDiffAt.prodMk (hf.fun_comp p hL) (contDiffAt_pi.2 fun a ↦ ?_))
  · by_cases hb : b.1 = 0
    · simpa [forwardShiftCoord_def, hb] using hg.fun_comp p hL
    · simpa [forwardShiftCoord_def, hb] using
        (contDiffAt_apply ℝ (fun _ : Fin (l₁ - 1) ↦ Fin m → ℝ) ⟨b.1 - 1, by omega⟩ p.1).fun_comp
          p contDiffAt_fst
  · simpa [forwardShiftCoord_def] using
      (contDiffAt_apply ℝ (fun _ : Fin (l₂ + 2) ↦ Fin m → ℝ) a.succ p.2.2).fun_comp p
        (contDiffAt_snd.fun_comp p (contDiffAt_snd.fun_comp p contDiffAt_id))

/-- Smoothness of `iterForwardShiftCoord f g k l₁ l₂ α` at `p` from smoothness of `f` and `g`
along the `α` forward-shifted trajectory states starting from `p`. -/
theorem contDiffAt_iterForwardShiftCoord {k : ℤ} {l₁ l₂ : ℕ} (α : ℕ)
    {p : ShiftCoord n m (l₁ - α) (l₂ + α)}
    (hf : ∀ (j : ℕ) (hj : j < α),
      ContDiffAt ℝ ⊤ (f (k + j)) (iterForwardState f k p j, p.2.2 ⟨j, by omega⟩))
    (hg : ∀ (j : ℕ) (hj : j < α),
      ContDiffAt ℝ ⊤ (g (k + j)) (iterForwardState f k p j, p.2.2 ⟨j, by omega⟩)) :
    ContDiffAt ℝ ⊤ (iterForwardShiftCoord f g k l₁ l₂ α) p := by
  induction α generalizing k with
  | zero => exact contDiffAt_id
  | succ α ih =>
      have hf0 : ContDiffAt ℝ ⊤ (f k) (p.2.1, p.2.2 0) := by simpa using hf 0 (Nat.zero_lt_succ α)
      have hg0 : ContDiffAt ℝ ⊤ (g k) (p.2.1, p.2.2 0) := by simpa using hg 0 (Nat.zero_lt_succ α)
      have h1 := contDiffAt_forwardShiftCoord hf0 hg0
      have h2 : ContDiffAt ℝ ⊤ (iterForwardShiftCoord f g (k + 1) l₁ l₂ α)
          (forwardShiftCoord f g k (l₁ - α) (l₂ + α) p) := by
        refine ih (fun j hj ↦ ?_) (fun j hj ↦ ?_)
        · rw [iterForwardState_forwardShiftCoord f g k (l₁ - α) (l₂ + α) p j (by omega)]
          simpa [int_add_one_add] using hf (j + 1) (Nat.succ_lt_succ hj)
        · rw [iterForwardState_forwardShiftCoord f g k (l₁ - α) (l₂ + α) p j (by omega)]
          simpa [int_add_one_add] using hg (j + 1) (Nat.succ_lt_succ hj)
      exact h2.comp p h1

/-- Along a trajectory satisfying `IsDiscreteTrajectory f x u`, `iterForwardState` matches `x`. -/
theorem iterForwardState_trajJet {ζ : ℤ → Fin m → ℝ} {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ}
    (hx : IsDiscreteTrajectory f x u) (l₁ l₂ : ℕ) (k : ℤ) :
    ∀ j ≤ l₂, iterForwardState f k (trajJet ζ x u l₁ l₂ k) j = x (k + j) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
      have hj' : j < l₂ + 1 := by omega
      rw [iterForwardState_succ f k _ hj', ih (by omega), trajJet_snd_snd, ← hx (k + j)]
      congr 1; omega

/-- Along a trajectory satisfying `x (k + 1) = f k (x k, u k)` and `ζ k = g k (x k, u k)`,
`forwardShiftCoord` sends the trajectory jet at time `k` to the trajectory jet at `k + 1`. -/
theorem trajJet_succ_eq_forwardShiftCoord {ζ : ℤ → Fin m → ℝ} {x : ℤ → Fin n → ℝ}
    {u : ℤ → Fin m → ℝ} (hx : IsDiscreteTrajectory f x u)
    (hζ : ∀ k : ℤ, ζ k = g k (x k, u k)) (l₁ l₂ : ℕ) (k : ℤ) :
    trajJet ζ x u l₁ l₂ (k + 1) =
      forwardShiftCoord f g k l₁ l₂ (trajJet ζ x u (l₁ - 1) (l₂ + 1) k) := by
  refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun a ↦ ?_))
  · by_cases hb : b.1 = 0
    · simp [trajJet_def, forwardShiftCoord_fst_apply, hb, hζ k]
    · simp only [trajJet_fst, forwardShiftCoord_fst_apply, hb, ↓reduceDIte]; congr 1; omega
  · simp [trajJet_snd_fst, forwardShiftCoord_snd_fst, hx k]
  · simp only [trajJet_snd_snd, forwardShiftCoord_snd_snd, Fin.val_succ]; congr 1; omega

/-- Along a trajectory satisfying `IsDiscreteTrajectory f x u` and `ζ k = g k (x k, u k)`,
`iterForwardShiftCoord` advances `trajJet` by `α` steps. -/
theorem iterForwardShiftCoord_trajJet {ζ : ℤ → Fin m → ℝ} {x : ℤ → Fin n → ℝ}
    {u : ℤ → Fin m → ℝ} (hx : IsDiscreteTrajectory f x u)
    (hζ : ∀ k : ℤ, ζ k = g k (x k, u k)) (l₁ l₂ α : ℕ) (k : ℤ) :
    iterForwardShiftCoord f g k l₁ l₂ α (trajJet ζ x u (l₁ - α) (l₂ + α) k) =
      trajJet ζ x u l₁ l₂ (k + α) := by
  induction α generalizing k with
  | zero => simp
  | succ α ih =>
      have hstep := trajJet_succ_eq_forwardShiftCoord hx hζ (l₁ - α) (l₂ + α) k
      rw [iterForwardShiftCoord_succ]
      change iterForwardShiftCoord f g (k + 1) l₁ l₂ α
        (forwardShiftCoord f g k (l₁ - α) (l₂ + α)
          (trajJet ζ x u ((l₁ - α) - 1) ((l₂ + α) + 1) k)) = trajJet ζ x u l₁ l₂ (k + ↑(α + 1))
      rw [← hstep, ih (k + 1), int_add_one_add]

/-- Evaluating `iterShiftOp f g α h` on a trajectory jet at time `k` equals `h` evaluated on the
trajectory jet at time `k + α`. -/
theorem iterShiftOp_trajJet {E : Type*} {ζ : ℤ → Fin m → ℝ} {x : ℤ → Fin n → ℝ}
    {u : ℤ → Fin m → ℝ} (hx : IsDiscreteTrajectory f x u)
    (hζ : ∀ k : ℤ, ζ k = g k (x k, u k)) (α : ℕ) {l₁ l₂ : ℕ}
    (h : ℤ → ShiftCoord n m l₁ l₂ → E) (k : ℤ) :
    iterShiftOp f g α h k (trajJet ζ x u (l₁ - α) (l₂ + α) k) =
      h (k + α) (trajJet ζ x u l₁ l₂ (k + α)) := by
  rw [iterShiftOp_apply, iterForwardShiftCoord_trajJet hx hζ]

end ForwardShiftProps

section BackwardShift

variable {n m : ℕ} (ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))

/-- Coordinate backward-shift map at time `k` induced by the inverse extended system `ψ`. -/
def backwardShiftCoord (k : ℤ) (l₁ l₂ : ℕ) :
    ShiftCoord n m (l₁ + 1) (l₂ - 1) → ShiftCoord n m l₁ l₂ :=
  fun q ↦ (fun b ↦ q.1 b.succ, (ψ (k - 1) (q.2.1, q.1 0)).1,
    fun a ↦ if ha : a.1 = 0 then (ψ (k - 1) (q.2.1, q.1 0)).2 else q.2.2 ⟨a.1 - 1, by omega⟩)

theorem backwardShiftCoord_def (k : ℤ) (l₁ l₂ : ℕ) (q : ShiftCoord n m (l₁ + 1) (l₂ - 1)) :
    backwardShiftCoord ψ k l₁ l₂ q = (fun b ↦ q.1 b.succ, (ψ (k - 1) (q.2.1, q.1 0)).1,
      fun a ↦ if ha : a.1 = 0 then (ψ (k - 1) (q.2.1, q.1 0)).2 else q.2.2 ⟨a.1 - 1, by omega⟩) :=
  rfl

@[simp, grind =]
theorem backwardShiftCoord_fst (k : ℤ) (l₁ l₂ : ℕ) (q : ShiftCoord n m (l₁ + 1) (l₂ - 1))
    (b : Fin l₁) : (backwardShiftCoord ψ k l₁ l₂ q).1 b = q.1 b.succ := rfl

@[simp, grind =]
theorem backwardShiftCoord_snd_fst (k : ℤ) (l₁ l₂ : ℕ) (q : ShiftCoord n m (l₁ + 1) (l₂ - 1)) :
    (backwardShiftCoord ψ k l₁ l₂ q).2.1 = (ψ (k - 1) (q.2.1, q.1 0)).1 := rfl

@[simp, grind =]
theorem backwardShiftCoord_snd_snd_zero (k : ℤ) (l₁ l₂ : ℕ)
    (q : ShiftCoord n m (l₁ + 1) (l₂ - 1)) :
    (backwardShiftCoord ψ k l₁ l₂ q).2.2 0 = (ψ (k - 1) (q.2.1, q.1 0)).2 := by
  simp [backwardShiftCoord_def]

@[simp, grind =]
theorem backwardShiftCoord_snd_snd_succ (k : ℤ) (l₁ l₂ : ℕ)
    (q : ShiftCoord n m (l₁ + 1) (l₂ - 1)) (a : Fin l₂) :
    (backwardShiftCoord ψ k l₁ l₂ q).2.2 ⟨a.1 + 1, by omega⟩ = q.2.2 ⟨a.1, by omega⟩ := by
  simp [backwardShiftCoord_def]

/-- The backward-shift operator `δ⁻¹` acting on time-dependent shift-coordinate functions. -/
def backwardShiftOp {E : Type*} {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E) :
    ℤ → ShiftCoord n m (l₁ + 1) (l₂ - 1) → E :=
  fun k q ↦ h (k - 1) (backwardShiftCoord ψ k l₁ l₂ q)

theorem backwardShiftOp_def {E : Type*} {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E) :
    backwardShiftOp ψ h = fun k q ↦ h (k - 1) (backwardShiftCoord ψ k l₁ l₂ q) := rfl

@[simp, grind =]
theorem backwardShiftOp_apply {E : Type*} {l₁ l₂ : ℕ} (h : ℤ → ShiftCoord n m l₁ l₂ → E)
    (k : ℤ) (q : ShiftCoord n m (l₁ + 1) (l₂ - 1)) :
    backwardShiftOp ψ h k q = h (k - 1) (backwardShiftCoord ψ k l₁ l₂ q) := rfl

end BackwardShift

section BackwardShiftProps

variable {n m : ℕ} {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
  {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
  {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}

/-- Along a trajectory satisfying `(x (k - 1), u (k - 1)) = ψ (k - 1) (x k, ζ (k - 1))`,
`backwardShiftCoord` sends the trajectory jet at `k` to the trajectory jet at `k - 1`. -/
theorem trajJet_pred_eq_backwardShiftCoord {ζ : ℤ → Fin m → ℝ} {x : ℤ → Fin n → ℝ}
    {u : ℤ → Fin m → ℝ} (hψ : ∀ k : ℤ, (x (k - 1), u (k - 1)) = ψ (k - 1) (x k, ζ (k - 1)))
    (l₁ l₂ : ℕ) (k : ℤ) :
    trajJet ζ x u l₁ l₂ (k - 1) =
      backwardShiftCoord ψ k l₁ l₂ (trajJet ζ x u (l₁ + 1) (l₂ - 1) k) := by
  refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun a ↦ ?_))
  · simp only [trajJet_fst, backwardShiftCoord_fst, Fin.val_succ]; congr 1; omega
  · simp [trajJet_snd_fst, backwardShiftCoord_snd_fst, ← hψ k]
  · by_cases ha : a.1 = 0
    · obtain rfl : a = 0 := Fin.ext ha
      simp [trajJet_snd_snd, backwardShiftCoord_snd_snd_zero, ← hψ k]
    · simp only [trajJet_snd_snd, backwardShiftCoord_def, ha, ↓reduceDIte]; congr 1; omega

/-- Local right-inverse property of `forwardShiftCoord` and `backwardShiftCoord` near `q₀`. -/
theorem forwardShiftCoord_backwardShiftCoord_eventuallyEq {l₁ l₂ : ℕ} {k : ℤ}
    {q₀ : ShiftCoord n m (l₁ + 1) l₂}
    (hinv : ∀ᶠ y in 𝓝 (q₀.2.1, q₀.1 0), (f k (ψ k y), g k (ψ k y)) = y) :
    ∀ᶠ q in 𝓝 q₀,
      forwardShiftCoord f g k (l₁ + 1) l₂ (backwardShiftCoord ψ (k + 1) l₁ (l₂ + 1) q) = q := by
  have hcont : Continuous (fun q : ShiftCoord n m (l₁ + 1) l₂ ↦ (q.2.1, q.1 0)) :=
    (continuous_fst.comp continuous_snd).prodMk ((continuous_apply 0).comp continuous_fst)
  filter_upwards [hcont.continuousAt.eventually hinv] with q hq
  have hq1 : f k (ψ k (q.2.1, q.1 0)) = q.2.1 := congrArg Prod.fst hq
  have hq2 : g k (ψ k (q.2.1, q.1 0)) = q.1 0 := congrArg Prod.snd hq
  refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun a ↦ ?_))
  · refine Fin.cases ?_ (fun b' ↦ ?_) b
    · change (forwardShiftCoord f g k (l₁ + 1) l₂
        (backwardShiftCoord ψ (k + 1) l₁ (l₂ + 1) q)).1 ⟨0, Nat.zero_lt_succ l₁⟩ = q.1 0
      rw [forwardShiftCoord_fst_zero]; simpa [add_sub_cancel_right] using hq2
    · change (forwardShiftCoord f g k (l₁ + 1) l₂
        (backwardShiftCoord ψ (k + 1) l₁ (l₂ + 1) q)).1 ⟨b'.1 + 1, by omega⟩ = q.1 b'.succ
      rw [forwardShiftCoord_fst_succ, backwardShiftCoord_fst]
  · rw [forwardShiftCoord_snd_fst]; simpa [add_sub_cancel_right] using hq1
  · rw [forwardShiftCoord_snd_snd]
    change (backwardShiftCoord ψ (k + 1) l₁ (l₂ + 1) q).2.2 ⟨a.1 + 1, by omega⟩ = q.2.2 a
    rw [backwardShiftCoord_snd_snd_succ]; rfl

/-- Local left-inverse property of `backwardShiftCoord` and `forwardShiftCoord` near `p₀`. -/
theorem backwardShiftCoord_forwardShiftCoord_eventuallyEq {l₁ l₂ : ℕ} {k : ℤ}
    {p₀ : ShiftCoord n m l₁ (l₂ + 1)}
    (hinv : ∀ᶠ q in 𝓝 (p₀.2.1, p₀.2.2 0), ψ k (f k q, g k q) = q) :
    ∀ᶠ p in 𝓝 p₀,
      backwardShiftCoord ψ (k + 1) l₁ (l₂ + 1) (forwardShiftCoord f g k (l₁ + 1) l₂ p) = p := by
  have hcont : Continuous (fun p : ShiftCoord n m l₁ (l₂ + 1) ↦ (p.2.1, p.2.2 0)) :=
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_apply 0).comp (continuous_snd.comp continuous_snd))
  filter_upwards [hcont.continuousAt.eventually hinv] with p hp
  have hp1 : (ψ k (f k (p.2.1, p.2.2 0), g k (p.2.1, p.2.2 0))).1 = p.2.1 :=
    congrArg Prod.fst hp
  have hp2 : (ψ k (f k (p.2.1, p.2.2 0), g k (p.2.1, p.2.2 0))).2 = p.2.2 0 :=
    congrArg Prod.snd hp
  have hf0 : (forwardShiftCoord f g k (l₁ + 1) l₂ p).1 0 = g k (p.2.1, p.2.2 0) :=
    forwardShiftCoord_fst_zero f g k l₂ (Nat.zero_lt_succ l₁) p
  refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun a ↦ ?_))
  · rw [backwardShiftCoord_fst]
    change (forwardShiftCoord f g k (l₁ + 1) l₂ p).1 ⟨b.1 + 1, by omega⟩ = p.1 b
    rw [forwardShiftCoord_fst_succ]
  · rw [backwardShiftCoord_snd_fst, forwardShiftCoord_snd_fst, hf0]
    simpa [add_sub_cancel_right] using hp1
  · refine Fin.cases ?_ (fun a' ↦ ?_) a
    · rw [backwardShiftCoord_snd_snd_zero, forwardShiftCoord_snd_fst, hf0]
      simpa [add_sub_cancel_right] using hp2
    · change (backwardShiftCoord ψ (k + 1) l₁ (l₂ + 1)
        (forwardShiftCoord f g k (l₁ + 1) l₂ p)).2.2 ⟨a'.1 + 1, by omega⟩ = p.2.2 a'.succ
      rw [backwardShiftCoord_snd_snd_succ, forwardShiftCoord_snd_snd]; rfl

end BackwardShiftProps

end Papers.arxiv_2210_09247

end
