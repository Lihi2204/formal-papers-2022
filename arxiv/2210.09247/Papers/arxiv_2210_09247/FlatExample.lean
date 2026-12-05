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

public import Papers.arxiv_2210_09247.LinearizationTheorem
public import Papers.arxiv_2210_09247.TwoSidedReductions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Flat Nonlinear Discrete-Time System Example and Trajectory Linearization

Formalizes the three-state, two-input discrete-time system with bilinear input coupling, its exact
zero-order-hold continuous-time origin (`T = 1`), its regular extension and global inverse, its
one-step-past flat output and rational parameterization, equilibrium non-flatness, local flatness
and 3-step reachability along a polynomial reference trajectory, and the agreement of its
Fréchet-linearized flat output and parameterizations with the explicit LTV maps.

## Main declarations

* `Papers.arxiv_2210_09247.productSys`, `Papers.arxiv_2210_09247.productContFlow_one`,
  `Papers.arxiv_2210_09247.isSubmersiveAt_productSys`,
  `Papers.arxiv_2210_09247.isRegularExtensionAt_productSys`.
* `Papers.arxiv_2210_09247.productFlatOutput`, `Papers.arxiv_2210_09247.productParamState`,
  `Papers.arxiv_2210_09247.productParamInput`,
  `Papers.arxiv_2210_09247.productSys_not_isLocallyFlatAroundEquilibrium`.
* `Papers.arxiv_2210_09247.productSys_isLocallyFlatOutputAlong`,
  `Papers.arxiv_2210_09247.productSys_isLocallyReachableWithHorizon`,
  `Papers.arxiv_2210_09247.linFlatOutput_productRef_eq`,
  `Papers.arxiv_2210_09247.linParamState_productRef_eq`,
  `Papers.arxiv_2210_09247.linParamInput_productRef_eq`,
  `Papers.arxiv_2210_09247.productLinSys_isLinearFlatOutput`.
* `Papers.arxiv_2210_09247.productFlatOutputXU`,
  `Papers.arxiv_2210_09247.productSys_isTwoSidedFlatOutputAlong_ofXU`,
  `Papers.arxiv_2210_09247.productSys_isGeneralTwoSidedFlatOutputAlong`,
  `Papers.arxiv_2210_09247.productSys_isTwoSidedFlatOutputAlong_toForward`.

## Source correspondence

Section 4.1 ("A Flat System") of `arXiv:2210.09247v1` (`IFAC_2023.tex`, lines 632–727):
* ,  (lines 640–656): `productSys`,
  `productContVecField`, `productContFlow`, `hasDerivAt_productContFlow`, `productContFlow_one`,
  `jacobianStateMatrix_productSys`, `rank_jacobianSplitMatrix_productSys`,
  `isSubmersiveAt_productSys`.
* Regular extension (lines 656–657): `productExt`, `productExtInv`,
  `isRegularExtensionAt_productSys`, `isSystemExtensionAlong_productSys`.
* , , Footnote 4
  (lines 658–674): `productOrder`, `productFlatOutput`, `productDenom₀`, `productDenom₁`,
  `productInputDenomExpanded`, `productParamState`, `productParamInput`,
  `isEquilibrium_productSys_iff`, `productSys_not_isLocallyFlatAroundEquilibrium`.
* ,
  (lines 675–690): `productRefState`, `productRefInput`, `productRefFlatTraj`,
  `isDiscreteTrajectory_productRef`, `flatOutputTraj_productRef`,
  `productSys_isLocallyFlatOutputAlong`, `productSys_isLocallyFlatAlong`,
  `productSys_isLocallyReachableWithHorizon`.
*  and linearized parameterization
  (lines 690–726): `linStateMat_productSys_ref`, `linInputMat_productSys_ref`,
  `productLinFlatOutputExplicit`, `productLinParamStateExplicit`, `productLinParamInputExplicit`,
  `linFlatOutput_productRef_eq`, `linParamState_productRef_eq`, `linParamInput_productRef_eq`,
  `productSys_isLinearFlatOutput_explicit`, `productLinSys_isLinearFlatOutput`,
  `productLinSys_isLinearFlat`, `productLinSys_isUniformlyLinearReachable`.
* Two-sided / `(x, u)`-window flatness witnesses on `productSys` (`r₁ = (1, 0)`, `r₂ = (2, 2)`):
  `productTwoSidedR1`, `productTwoSidedR2`, `productFlatOutputXU`, `productRefTwoSidedFlatTraj`,
  `productTwoSidedParamState`, `productTwoSidedParamInput`, `productGeneralTwoSidedParamState`,
  `productSys_isTwoSidedFlatOutputAlong_ofXU`, `productSys_isGeneralTwoSidedFlatOutputAlong`,
  `productSys_isTwoSidedFlatOutputAlong_toForward`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2210_09247

private lemma hasFDerivAt_fin_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {F : E → Fin m → ℝ} {L : E →L[ℝ] (Fin m → ℝ)} {x₀ : E}
    (h : ∀ i : Fin m, HasFDerivAt (fun x ↦ F x i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp L) x₀) :
    HasFDerivAt F L x₀ :=
  (hasFDerivAt_pi.2 h).congr_fderiv (by ext v i; rfl)

/-! ### 1. Nonlinear discrete-time bilinear system and continuous-time discretization -/

/-- Three-state, two-input discrete-time system `(x¹ + u¹, x² + u², x³ + u¹ u²)`. -/
def productSys (_k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) : Fin 3 → ℝ
  | 0 => p.1 0 + p.2 0 | 1 => p.1 1 + p.2 1 | 2 => p.1 2 + p.2 0 * p.2 1

/-- Definitional expansion of `productSys`. -/
theorem productSys_def (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    productSys k p = fun i ↦ match i with
      | 0 => p.1 0 + p.2 0 | 1 => p.1 1 + p.2 1 | 2 => p.1 2 + p.2 0 * p.2 1 := rfl
/-- First state component of `productSys`. -/
@[simp, grind =] theorem productSys_zero (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    productSys k p 0 = p.1 0 + p.2 0 := rfl
/-- Second state component of `productSys`. -/
@[simp, grind =] theorem productSys_one (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    productSys k p 1 = p.1 1 + p.2 1 := rfl
/-- Third state component of `productSys`. -/
@[simp, grind =] theorem productSys_two (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    productSys k p 2 = p.1 2 + p.2 0 * p.2 1 := rfl

/-- Continuous-time drift-free vector field `(u¹, u², u¹ u²)` under constant control `u`. -/
def productContVecField (u : Fin 2 → ℝ) : Fin 3 → ℝ | 0 => u 0 | 1 => u 1 | 2 => u 0 * u 1

/-- Continuous-time zero-order-hold trajectory `t ↦ x + t • (u¹, u², u¹ u²)`. -/
def productContFlow (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun i ↦ x i + t * productContVecField u i

/-- Coordinatewise evaluation of `productContFlow`. -/
@[simp, grind =] theorem productContFlow_apply (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) (t : ℝ) (i : Fin 3) :
    productContFlow x u t i = x i + t * productContVecField u i := rfl
/-- Initial-value identity `productContFlow x u 0 = x`. -/
@[simp] theorem productContFlow_zero (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    productContFlow x u 0 = x := by ext i; simp
/-- Coordinatewise ODE satisfaction `(d/dt)(productContFlow x u t i) = productContVecField u i`. -/
theorem hasDerivAt_productContFlow_coord (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s ↦ productContFlow x u s i) (productContVecField u i) t :=
  (((hasDerivAt_id t).mul_const (productContVecField u i)).const_add (x i)).congr_deriv (one_mul _)
/-- Vector-valued ODE satisfaction `(d/dt)(productContFlow x u) = productContVecField u`. -/
theorem hasDerivAt_productContFlow (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (productContFlow x u) (productContVecField u) t :=
  hasDerivAt_pi.2 (hasDerivAt_productContFlow_coord x u t)
/-- Exact zero-order-hold discretization at sampling time `T = 1`. -/
theorem productContFlow_one (k : ℤ) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    productContFlow x u 1 = productSys k (x, u) := by
  ext i; fin_cases i <;> simp [productContVecField]

/-- Smoothness (`C^∞`) of `productSys k` on `ℝ³ × ℝ²`. -/
theorem contDiff_productSys (k : ℤ) : ContDiff ℝ ⊤ (productSys k) :=
  contDiff_pi.2 fun i ↦ by fin_cases i <;> dsimp [productSys] <;> fun_prop

private def productSysDerivCLM (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    ((Fin 3 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] (Fin 3 → ℝ) where
  toFun dq i := match i with
    | 0 => dq.1 0 + dq.2 0 | 1 => dq.1 1 + dq.2 1 | 2 => dq.1 2 + (dq.2 0 * p.2 1 + p.2 0 * dq.2 1)
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring
  cont := continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop

private theorem hasFDerivAt_productSys (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    HasFDerivAt (productSys k) (productSysDerivCLM p) p := by
  let lx (j : Fin 3) : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
  let lu (j : Fin 2) : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
  refine hasFDerivAt_fin_pi fun i ↦ ?_
  fin_cases i
  · exact (lx 0 + lu 0).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  · exact (lx 1 + lu 1).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  · refine ((lx 2).hasFDerivAt.add ((lu 0).hasFDerivAt.mul (lu 1).hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun dq ↦ by simp [lx, lu, productSysDerivCLM]; ring)

/-- The state Jacobian matrix `∂_x f` of `productSys k` is the `3 × 3` identity matrix. -/
@[simp] theorem jacobianStateMatrix_productSys (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    jacobianStateMatrix (productSys k) p = 1 := by
  ext i j; rw [jacobianStateMatrix_apply, (hasFDerivAt_productSys k p).fderiv]
  fin_cases i <;> fin_cases j <;> simp [productSysDerivCLM]

/-- Explicit entries of the input Jacobian matrix `∂_u f` of `productSys k` at `p = (x, u)`. -/
theorem jacobianInputMatrix_productSys (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ))
    (i : Fin 3) (j : Fin 2) :
    jacobianInputMatrix (productSys k) p i j = match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 | 2, 0 => p.2 1 | 2, 1 => p.2 0 := by
  rw [jacobianInputMatrix_apply, (hasFDerivAt_productSys k p).fderiv]
  fin_cases i <;> fin_cases j <;> simp [productSysDerivCLM]

/-- Global submersivity of `productSys k` at every state-input pair `p`. -/
theorem isSubmersiveAt_productSys (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    IsSubmersiveAt (productSys k) p := by
  refine ⟨(contDiff_productSys k).contDiffAt, fun v ↦ ⟨(v, 0), ?_⟩⟩
  rw [(hasFDerivAt_productSys k p).fderiv]; ext i; fin_cases i <;> simp [productSysDerivCLM]

/-- Full row rank `3` of the combined `(x, u)`-Jacobian matrix of `productSys k` everywhere. -/
@[simp] theorem rank_jacobianSplitMatrix_productSys (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    (jacobianSplitMatrix (productSys k) p).rank = 3 :=
  (surjective_fderiv_prod_iff_rank_eq (productSys k) p).1 (isSubmersiveAt_productSys k p).2

/-! ### 2. Regular system extension `g` and global smooth inverse `ψ` -/

/-- System extension `g(k, x, u) = (x¹, x²)` projecting onto the first two state coordinates. -/
def productExt (_k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ | 0 => p.1 0 | 1 => p.1 1

/-- First coordinate of `productExt`. -/
@[simp, grind =] theorem productExt_zero (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    productExt k p 0 = p.1 0 := rfl
/-- Second coordinate of `productExt`. -/
@[simp, grind =] theorem productExt_one (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    productExt k p 1 = p.1 1 := rfl

/-- Global inverse map `ψ(k, x⁺, ζ)` recovering `(x, u)` from `(productSys, productExt)`. -/
def productExtInv (_k : ℤ) (q : (Fin 3 → ℝ) × (Fin 2 → ℝ)) : (Fin 3 → ℝ) × (Fin 2 → ℝ) :=
  (fun i ↦ match i with
    | 0 => q.2 0 | 1 => q.2 1 | 2 => q.1 2 - (q.1 0 - q.2 0) * (q.1 1 - q.2 1),
   fun j ↦ match j with | 0 => q.1 0 - q.2 0 | 1 => q.1 1 - q.2 1)

private def productExtCLM : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] (Fin 2 → ℝ) where
  toFun p j := productExt 0 p j
  map_add' _ _ := by ext j; fin_cases j <;> rfl
  map_smul' _ _ := by ext j; fin_cases j <;> rfl
  cont := continuous_pi fun j ↦ by fin_cases j <;> dsimp [productExt] <;> fun_prop

/-- Smoothness (`C^∞`) of `productExt k`. -/
theorem contDiff_productExt (k : ℤ) : ContDiff ℝ ⊤ (productExt k) := productExtCLM.contDiff
/-- Smoothness (`C^∞`) of `productExtInv k`. -/
theorem contDiff_productExtInv (k : ℤ) : ContDiff ℝ ⊤ (productExtInv k) :=
  (contDiff_pi.2 fun i ↦ by fin_cases i <;> dsimp [productExtInv] <;> fun_prop).prodMk
    (contDiff_pi.2 fun j ↦ by fin_cases j <;> dsimp [productExtInv] <;> fun_prop)

/-- Global left-inverse identity `productExtInv k (productSys k p, productExt k p) = p`. -/
@[simp] theorem productExtInv_left_inv (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    productExtInv k (productSys k p, productExt k p) = p :=
  Prod.ext (funext fun i ↦ by fin_cases i <;> simp [productExtInv])
    (funext fun j ↦ by fin_cases j <;> simp [productExtInv])
/-- Global right-inverse identity `(productSys k (productExtInv k q), productExt k ...) = q`. -/
@[simp] theorem productExtInv_right_inv (k : ℤ) (q : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    (productSys k (productExtInv k q), productExt k (productExtInv k q)) = q :=
  Prod.ext (funext fun i ↦ by fin_cases i <;> simp [productExtInv])
    (funext fun j ↦ by fin_cases j <;> simp [productExtInv])

/-- `productExt k` forms a regular extension of `productSys k` at every `p ∈ ℝ³ × ℝ²`. -/
theorem isRegularExtensionAt_productSys (k : ℤ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    IsRegularExtensionAt (productSys k) (productExt k) p := by
  let E := (Fin 3 → ℝ) × (Fin 2 → ℝ)
  let F : E → E := fun q ↦ (productSys k q, productExt k q)
  let G : E → E := productExtInv k
  have hF : DifferentiableAt ℝ F p :=
    ((contDiff_productSys k).prodMk (contDiff_productExt k)).contDiffAt.differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G (F p) :=
    (contDiff_productExtInv k).contDiffAt.differentiableAt (by simp)
  have hGF := (hG.hasFDerivAt.comp p hF.hasFDerivAt).unique
    ((ContinuousLinearMap.id ℝ E).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall (productExtInv_left_inv k)))
  have hp : G (F p) = p := productExtInv_left_inv k p
  have hc := (hp.symm ▸ hF : DifferentiableAt ℝ F (G (F p))).hasFDerivAt.comp (F p) hG.hasFDerivAt
  rw [hp] at hc
  have hFG := hc.unique ((ContinuousLinearMap.id ℝ E).hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall (productExtInv_right_inv k)))
  exact ⟨(contDiff_productSys k).contDiffAt, (contDiff_productExt k).contDiffAt,
    { toLinearEquiv := LinearEquiv.ofLinearMap (fderiv ℝ F p).toLinearMap
        (fderiv ℝ G (F p)).toLinearMap (LinearMap.ext fun v ↦ congrArg (· v) hFG)
        (LinearMap.ext fun v ↦ congrArg (· v) hGF)
      continuous_toFun := (fderiv ℝ F p).cont, continuous_invFun := (fderiv ℝ G (F p)).cont }, rfl⟩

/-- `productExt` is a regular system extension of `productSys` along any state/input sequences. -/
theorem isSystemExtensionAlong_productSys (x : ℤ → Fin 3 → ℝ) (u : ℤ → Fin 2 → ℝ) :
    IsSystemExtensionAlong productSys productExt x u :=
  fun k ↦ isRegularExtensionAt_productSys k (x k, u k)

/-- Constant state-projection matrix `C_g = [[1, 0, 0], [0, 1, 0]]` of `productExt`. -/
def productExtStateMat : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0

/-- The extension state Jacobian matrix `extStateMat productExt x u k` equals `productExtStateMat`.
-/
@[simp] theorem extStateMat_productExt (x : ℤ → Fin 3 → ℝ) (u : ℤ → Fin 2 → ℝ) (k : ℤ) :
    extStateMat productExt x u k = productExtStateMat := by
  have heq : productExt k = productExtCLM := rfl
  ext i j; rw [extStateMat_apply, heq, productExtCLM.fderiv]
  fin_cases i <;> fin_cases j <;> simp [productExtCLM, productExtStateMat]
/-- The extension input Jacobian matrix `extInputMat productExt x u k` vanishes identically. -/
@[simp] theorem extInputMat_productExt (x : ℤ → Fin 3 → ℝ) (u : ℤ → Fin 2 → ℝ) (k : ℤ) :
    extInputMat productExt x u k = 0 := by
  have heq : productExt k = productExtCLM := rfl
  ext i j; rw [extInputMat_apply, heq, productExtCLM.fderiv]
  fin_cases i <;> fin_cases j <;> simp [productExtCLM]

/-! ### 3. Flat output, rational parameterization, and equilibrium non-flatness -/

/-- Forward-shift multi-index `r = (3, 2)` for the two flat-output components of `productSys`. -/
abbrev productOrder (j : Fin 2) : ℕ := (2 - j.1) + 1
/-- Explicit pattern-match characterization of `productOrder`. -/
theorem productOrder_def : productOrder = fun j ↦ match j with | 0 => 3 | 1 => 2 := by
  funext j; fin_cases j <;> rfl
/-- Maximum shift order `max_j productOrder j = 3`. -/
@[simp] theorem sup_productOrder : Finset.univ.sup productOrder = 3 := by decide

/-- One-step-past flat output `y = (ζ_{[-1]}¹, x³ - x² (x¹ - ζ_{[-1]}¹))` on `ShiftCoord 3 2 1 0`.
-/
def productFlatOutput (_k : ℤ) (p : ShiftCoord 3 2 1 0) : Fin 2 → ℝ
  | 0 => p.1 0 0 | 1 => p.2.1 2 - p.2.1 1 * (p.2.1 0 - p.1 0 0)
/-- Smoothness (`C^∞`) of `productFlatOutput k`. -/
theorem contDiff_productFlatOutput (k : ℤ) : ContDiff ℝ ⊤ (productFlatOutput k) :=
  contDiff_pi.2 fun j ↦ by fin_cases j <;> dsimp [productFlatOutput] <;> fun_prop

/-- Second forward difference `y¹ - 2 y_{[1]}¹ + y_{[2]}¹` for state parameterization. -/
def productDenom₀ (z : FlatStateJet 2 productOrder) : ℝ := z 0 0 - 2 * z 0 1 + z 0 2
/-- Shifted second forward difference `y_{[1]}¹ - 2 y_{[2]}¹ + y_{[3]}¹`. -/
def productDenom₁ (y : FlatJet 2 productOrder) : ℝ := y 0 1 - 2 * y 0 2 + y 0 3
/-- Expanded quadratic denominator of the second input parameterization `u²`. -/
def productInputDenomExpanded (y : FlatJet 2 productOrder) : ℝ :=
  y 0 0 * (y 0 1 - 2 * y 0 2 + y 0 3) + y 0 1 * (-2 * y 0 1 + 5 * y 0 2 - 2 * y 0 3) +
    y 0 2 * (-2 * y 0 2 + y 0 3)
/-- Factorization of `productInputDenomExpanded` into `productDenom₀` times `productDenom₁`. -/
theorem productInputDenomExpanded_eq_mul (y : FlatJet 2 productOrder) :
    productInputDenomExpanded y = productDenom₀ (flatJetToStateJet y) * productDenom₁ y := by
  dsimp [productInputDenomExpanded, productDenom₀, productDenom₁, flatJetToStateJet_apply]; ring

/-- Nonlinear state parameterization `F_x` of `productSys` on `FlatStateJet 2 productOrder`. -/
def productParamState (_k : ℤ) (z : FlatStateJet 2 productOrder) : Fin 3 → ℝ
  | 0 => z 0 1 | 1 => (z 1 0 - z 1 1) / productDenom₀ z
  | 2 => (z 0 0 * z 1 1 - z 0 1 * (z 1 0 + z 1 1) + z 0 2 * z 1 0) / productDenom₀ z

/-- Nonlinear input parameterization `F_u` of `productSys` on `FlatJet 2 productOrder`. -/
def productParamInput (_k : ℤ) (y : FlatJet 2 productOrder) : Fin 2 → ℝ
  | 0 => y 0 2 - y 0 1
  | 1 => (y 0 0 * (y 1 1 - y 1 2) + y 0 1 * (-y 1 0 - y 1 1 + 2 * y 1 2)) /
      productInputDenomExpanded y +
      (y 0 2 * (2 * y 1 0 - y 1 1 - y 1 2) + y 0 3 * (-y 1 0 + y 1 1)) /
      productInputDenomExpanded y

/-- A state-input pair `(x₀, u₀)` is an equilibrium of `productSys` if and only if `u₀ = 0`. -/
theorem isEquilibrium_productSys_iff (x₀ : Fin 3 → ℝ) (u₀ : Fin 2 → ℝ) :
    IsEquilibrium productSys x₀ u₀ ↔ u₀ = 0 := by
  refine ⟨fun h ↦ ?_, fun hu k ↦ by subst hu; ext i; fin_cases i <;> simp⟩
  have h0 := congr_fun (h 0) 0; have h1 := congr_fun (h 0) 1
  simp only [productSys_zero, productSys_one] at h0 h1
  ext j; fin_cases j <;> simp <;> linarith

/-- Along any stationary state/input pair `(x₀, u₀)`, `productFlatOutput` equals `(x₀ 0, x₀ 2)`. -/
theorem flatOutputTraj_productSys_const (x₀ : Fin 3 → ℝ) (u₀ : Fin 2 → ℝ) (k : ℤ) :
    flatOutputTraj productExt (fun _ ↦ x₀) (fun _ ↦ u₀) productFlatOutput k =
      fun j ↦ match j with | 0 => x₀ 0 | 1 => x₀ 2 := by
  ext j; fin_cases j <;> simp [flatOutputTraj_def, productFlatOutput]
/-- The denominator `productDenom₀` vanishes along every stationary pair `(x₀, u₀)`. -/
theorem productDenom₀_flatStateJetTraj_const (x₀ : Fin 3 → ℝ) (u₀ : Fin 2 → ℝ) (k : ℤ) :
    productDenom₀ (flatStateJetTraj productOrder
      (flatOutputTraj productExt (fun _ ↦ x₀) (fun _ ↦ u₀) productFlatOutput) k) = 0 := by
  simp only [productDenom₀, flatStateJetTraj_apply, flatOutputTraj_productSys_const]; ring
/-- The denominator `productInputDenomExpanded` vanishes along every stationary pair `(x₀, u₀)`. -/
theorem productInputDenomExpanded_flatJetTraj_const (x₀ : Fin 3 → ℝ) (u₀ : Fin 2 → ℝ) (k : ℤ) :
    productInputDenomExpanded (flatJetTraj productOrder
      (flatOutputTraj productExt (fun _ ↦ x₀) (fun _ ↦ u₀) productFlatOutput) k) = 0 := by
  rw [productInputDenomExpanded_eq_mul, flatJetToStateJet_flatJetTraj,
    productDenom₀_flatStateJetTraj_const, zero_mul]

/-- `productSys` is not locally flat around any equilibrium point `(x₀, u₀)`: at `u₀ = 0`, the
third row of the linearized input matrix vanishes while the linearized state matrix is `1`. -/
theorem productSys_not_isLocallyFlatAroundEquilibrium (x₀ : Fin 3 → ℝ) (u₀ : Fin 2 → ℝ) :
    ¬ IsLocallyFlatAroundEquilibrium productSys x₀ u₀ := by
  rintro ⟨heq, hflat⟩; obtain rfl := (isEquilibrium_productSys_iff x₀ u₀).1 heq
  let A := linStateMat productSys (fun _ : ℤ ↦ x₀) (fun _ : ℤ ↦ (0 : Fin 2 → ℝ))
  let B := linInputMat productSys (fun _ : ℤ ↦ x₀) (fun _ : ℤ ↦ (0 : Fin 2 → ℝ))
  have hA (t : ℤ) : A t = 1 := jacobianStateMatrix_productSys t _
  have hB (t : ℤ) (j : Fin 2) : B t 2 j = 0 := by
    fin_cases j <;> simpa [B, linInputMat_def] using jacobianInputMatrix_productSys t (x₀, 0) 2 _
  have hzero (N : ℕ) (Δu : ℤ → Fin 2 → ℝ) : ltvRollout A B 0 0 Δu N 2 = 0 := by
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [ltvRollout_succ, hA, Matrix.one_mulVec]; simp [Matrix.mulVec, dotProduct, ih, hB]
  obtain ⟨N, Δu, hN⟩ := hflat.isLinearReachable 0 0 (Pi.single 2 (1 : ℝ))
  have h2 : ltvRollout A B 0 0 Δu N 2 = 1 := by simpa [A, B] using congr_fun hN 2
  exact zero_ne_one (hzero N Δu ▸ h2)

/-! ### 4. Reference trajectory and nonlinear local flatness certificate -/

/-- Reference state trajectory `x(k) = (1/2 k(k - 1), -1/2 k(k - 1), -1/6 k(k - 1)(2k - 1))`. -/
def productRefState (k : ℤ) : Fin 3 → ℝ
  | 0 => (1 / 2 : ℝ) * k * (k - 1) | 1 => -(1 / 2 : ℝ) * k * (k - 1)
  | 2 => -(1 / 6 : ℝ) * k * (k - 1) * (2 * k - 1)
/-- Reference input trajectory `u(k) = (k, -k)`. -/
def productRefInput (k : ℤ) : Fin 2 → ℝ | 0 => k | 1 => -(k : ℝ)
/-- Reference flat-output trajectory `y(k) = (1/2 (k - 1)(k - 2), 1/6 k(k - 1)(k - 2))`. -/
def productRefFlatTraj (k : ℤ) : Fin 2 → ℝ
  | 0 => (1 / 2 : ℝ) * (k - 1) * (k - 2) | 1 => (1 / 6 : ℝ) * k * (k - 1) * (k - 2)

/-- `(productRefState, productRefInput)` is a discrete-time trajectory of `productSys`. -/
theorem isDiscreteTrajectory_productRef :
    IsDiscreteTrajectory productSys productRefState productRefInput := by
  intro k; ext i; fin_cases i <;>
    dsimp [productSys, productRefState, productRefInput] <;> push_cast <;> ring

/-- Along `(productRefState, productRefInput)`, `productFlatOutput` generates `productRefFlatTraj`.
-/
theorem flatOutputTraj_productRef :
    flatOutputTraj productExt productRefState productRefInput productFlatOutput =
      productRefFlatTraj := by
  ext k j; fin_cases j <;> simp only [flatOutputTraj_def] <;>
    dsimp [productFlatOutput, productExt, productRefState, productRefFlatTraj] <;>
    push_cast <;> ring

/-- Along `productRefFlatTraj`, the state-parameterization denominator `productDenom₀` equals `1`.
-/
@[simp] theorem productDenom₀_productRef (k : ℤ) :
    productDenom₀ (flatStateJetTraj productOrder productRefFlatTraj k) = 1 := by
  simp only [productDenom₀, flatStateJetTraj_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  dsimp [productRefFlatTraj]; push_cast; ring
/-- Along `productRefFlatTraj`, the shifted denominator `productDenom₁` equals `1`. -/
@[simp] theorem productDenom₁_productRef (k : ℤ) :
    productDenom₁ (flatJetTraj productOrder productRefFlatTraj k) = 1 := by
  have h3 : ((3 : Fin 4).1 : ℤ) = 3 := rfl
  simp only [productDenom₁, flatJetTraj_apply, Fin.val_one, Fin.val_two, h3]
  dsimp [productRefFlatTraj]; push_cast; ring
/-- Along `productRefFlatTraj`, `productInputDenomExpanded` equals `1`. -/
@[simp] theorem productInputDenomExpanded_productRef (k : ℤ) :
    productInputDenomExpanded (flatJetTraj productOrder productRefFlatTraj k) = 1 := by
  rw [productInputDenomExpanded_eq_mul, flatJetToStateJet_flatJetTraj, productDenom₀_productRef,
    productDenom₁_productRef, mul_one]

private theorem shiftFlatOutputJet_productSys_eval (k : ℤ)
    (p : ShiftCoord 3 2 1 (0 + Finset.univ.sup productOrder)) :
    let y := shiftFlatOutputJet productSys productExt productOrder productFlatOutput k p
    y 0 0 = p.1 0 0 ∧ y 0 1 = p.2.1 0 ∧ y 0 2 = p.2.1 0 + p.2.2 ⟨0, by simp⟩ 0 ∧
      y 0 3 = p.2.1 0 + p.2.2 ⟨0, by simp⟩ 0 + p.2.2 ⟨1, by simp⟩ 0 ∧
      y 1 0 = p.2.1 2 - p.2.1 1 * (p.2.1 0 - p.1 0 0) ∧
      y 1 1 = p.2.1 2 - p.2.1 1 * p.2.2 ⟨0, by simp⟩ 0 ∧
      y 1 2 = p.2.1 2 + p.2.2 ⟨0, by simp⟩ 0 * p.2.2 ⟨0, by simp⟩ 1 -
        (p.2.1 1 + p.2.2 ⟨0, by simp⟩ 1) * p.2.2 ⟨1, by simp⟩ 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change (p.2.1 2 + p.2.2 ⟨0, _⟩ 0 * p.2.2 ⟨0, _⟩ 1) -
      (p.2.1 1 + p.2.2 ⟨0, _⟩ 1) * (p.2.1 0 + p.2.2 ⟨0, _⟩ 0 - p.2.1 0) = _; ring
  · change (p.2.1 2 + p.2.2 ⟨0, _⟩ 0 * p.2.2 ⟨0, _⟩ 1 + p.2.2 ⟨1, _⟩ 0 * p.2.2 ⟨1, _⟩ 1) -
      (p.2.1 1 + p.2.2 ⟨0, _⟩ 1 + p.2.2 ⟨1, _⟩ 1) *
        (p.2.1 0 + p.2.2 ⟨0, _⟩ 0 + p.2.2 ⟨1, _⟩ 0 - (p.2.1 0 + p.2.2 ⟨0, _⟩ 0)) = _; ring

private theorem contDiffAt_productParamState (k : ℤ) {z₀ : FlatStateJet 2 productOrder}
    (hz : productDenom₀ z₀ ≠ 0) : ContDiffAt ℝ ⊤ (productParamState k) z₀ := by
  unfold productDenom₀ at hz; unfold productParamState productDenom₀
  exact contDiffAt_pi.2 fun i ↦ by fin_cases i <;> dsimp <;> fun_prop (disch := exact hz)

private theorem contDiffAt_productParamInput (k : ℤ) {y₀ : FlatJet 2 productOrder}
    (hy : productInputDenomExpanded y₀ ≠ 0) : ContDiffAt ℝ ⊤ (productParamInput k) y₀ := by
  unfold productInputDenomExpanded at hy; unfold productParamInput productInputDenomExpanded
  exact contDiffAt_pi.2 fun j ↦ by fin_cases j <;> dsimp <;> fun_prop (disch := exact hy)

/-- `(productExt, productFlatOutput, productParamState, productParamInput)` witnesses local
discrete-time flatness of `productSys` along `(productRefState, productRefInput)` with orders
`q₁ = 1`, `q₂ = 0`, and multi-index `productOrder = (3, 2)`. -/
theorem productSys_isLocallyFlatOutputAlong :
    IsLocallyFlatOutputAlong productSys productExt productRefState productRefInput
      1 0 productOrder productFlatOutput productParamState productParamInput where
  is_trajectory := isDiscreteTrajectory_productRef
  is_extension := isSystemExtensionAlong_productSys productRefState productRefInput
  phi_smooth k := (contDiff_productFlatOutput k).contDiffAt
  fx_smooth k := flatOutputTraj_productRef.symm ▸ contDiffAt_productParamState k
    (by rw [productDenom₀_productRef]; exact one_ne_zero)
  fu_smooth k := flatOutputTraj_productRef.symm ▸ contDiffAt_productParamInput k
    (by rw [productInputDenomExpanded_productRef]; exact one_ne_zero)
  identity_state k := by
    let p₀ := trajJet (fun t ↦ productExt t (productRefState t, productRefInput t))
      productRefState productRefInput 1 (0 + Finset.univ.sup productOrder) k
    let S := shiftFlatOutputState productSys productExt productOrder productFlatOutput k
    have hd : Continuous productDenom₀ := by unfold productDenom₀; fun_prop
    have hS_cont : ContinuousAt (fun p ↦ productDenom₀ (S p)) p₀ :=
      hd.continuousAt.comp ((contDiffAt_shiftFlatOutputState isDiscreteTrajectory_productRef
        (isSystemExtensionAlong_productSys _ _) productOrder
        (fun t ↦ (contDiff_productFlatOutput t).contDiffAt) k).continuousAt)
    have hS_pt : productDenom₀ (S p₀) ≠ 0 := by
      dsimp only [S, p₀]; rw [shiftFlatOutputState_trajJet isDiscreteTrajectory_productRef,
        flatOutputTraj_productRef, productDenom₀_productRef]; exact one_ne_zero
    filter_upwards [hS_cont.eventually_ne hS_pt] with p hden
    obtain ⟨hy00, hy01, hy02, -, hy10, hy11, -⟩ := shiftFlatOutputJet_productSys_eval k p
    have h00 : S p 0 0 = _ := hy00; have h01 : S p 0 1 = _ := hy01; have h02 : S p 0 2 = _ := hy02
    have h10 : S p 1 0 = _ := hy10; have h11 : S p 1 1 = _ := hy11
    have hd_eq : productDenom₀ (S p) = p.1 0 0 - 2 * p.2.1 0 + (p.2.1 0 + p.2.2 ⟨0, by simp⟩ 0) :=
      by unfold productDenom₀; rw [h00, h01, h02]
    change productParamState k (S p) = p.2.1
    ext i; fin_cases i
    · exact h01
    · dsimp [productParamState]; rw [h10, h11, div_eq_iff hden, hd_eq]; ring
    · dsimp [productParamState]; rw [h00, h01, h02, h10, h11, div_eq_iff hden, hd_eq]; ring
  identity_input k := by
    let p₀ := trajJet (fun t ↦ productExt t (productRefState t, productRefInput t))
      productRefState productRefInput 1 (0 + Finset.univ.sup productOrder) k
    let J := shiftFlatOutputJet productSys productExt productOrder productFlatOutput k
    have hd : Continuous productInputDenomExpanded := by unfold productInputDenomExpanded; fun_prop
    have hJ_cont : ContinuousAt (fun p ↦ productInputDenomExpanded (J p)) p₀ :=
      hd.continuousAt.comp ((contDiffAt_shiftFlatOutputJet isDiscreteTrajectory_productRef
        (isSystemExtensionAlong_productSys _ _) productOrder
        (fun t ↦ (contDiff_productFlatOutput t).contDiffAt) k).continuousAt)
    have hJ_pt : productInputDenomExpanded (J p₀) ≠ 0 := by
      dsimp only [J, p₀]; rw [shiftFlatOutputJet_trajJet isDiscreteTrajectory_productRef,
        flatOutputTraj_productRef, productInputDenomExpanded_productRef]; exact one_ne_zero
    filter_upwards [hJ_cont.eventually_ne hJ_pt] with p hden
    obtain ⟨hy00, hy01, hy02, hy03, hy10, hy11, hy12⟩ := shiftFlatOutputJet_productSys_eval k p
    have hz : (⟨0, by simp⟩ : Fin (0 + Finset.univ.sup productOrder + 1)) = 0 := rfl
    ext j; fin_cases j
    · dsimp [productParamInput]; rw [hy02, hy01, hz]; ring
    · dsimp [productParamInput]; rw [← add_div, div_eq_iff hden]
      dsimp only [J, productInputDenomExpanded]
      rw [hy00, hy01, hy02, hy03, hy10, hy11, hy12, hz]; ring
  param_identity k := by
    rw [flatOutputTraj_productRef]
    let y₀ := flatJetTraj productOrder productRefFlatTraj k
    have hc0 : Continuous (fun y : FlatJet 2 productOrder ↦ productDenom₀ (flatJetToStateJet y)) :=
      by unfold productDenom₀; fun_prop
    have hc1 : Continuous productDenom₁ := by unfold productDenom₁; fun_prop
    have hp0 : productDenom₀ (flatJetToStateJet y₀) ≠ 0 := by
      rw [flatJetToStateJet_flatJetTraj, productDenom₀_productRef]; exact one_ne_zero
    have hp1 : productDenom₁ y₀ ≠ 0 := by rw [productDenom₁_productRef]; exact one_ne_zero
    filter_upwards [hc0.continuousAt.eventually_ne hp0,
      hc1.continuousAt.eventually_ne hp1] with y hd0 hd1
    have hsh : productDenom₀ (shiftFlatStateJet y) = productDenom₁ y := rfl
    ext i; fin_cases i
    · dsimp [productParamState, productParamInput, productSys]; ring
    all_goals
      dsimp [productParamState, productParamInput, productSys]
      rw [hsh, productInputDenomExpanded_eq_mul]
      field_simp [hd0, hd1]; dsimp [productDenom₀, productDenom₁]; ring
  inverse_identity k := by
    rw [flatOutputTraj_productRef]
    let L := flatWindowToStateJet 1 (0 + Finset.univ.sup productOrder) productOrder 1 (by simp)
    let w₀ := flatWindowTraj 1 (0 + Finset.univ.sup productOrder) productRefFlatTraj k
    have hc : Continuous (fun w ↦ productDenom₀ (L w)) :=
      (by unfold productDenom₀; fun_prop : Continuous productDenom₀).comp L.continuous
    have hp : productDenom₀ (L w₀) ≠ 0 := by
      have hLw : L w₀ = flatStateJetTraj productOrder productRefFlatTraj k := by simp [L, w₀]
      rw [hLw, productDenom₀_productRef]; exact one_ne_zero
    filter_upwards [hc.continuousAt.eventually_ne hp] with w hden
    have hz0 : (paramShiftCoord productExt productOrder productParamState productParamInput k w).1
        0 0 = w ⟨1, by omega⟩ 0 := rfl
    ext j; fin_cases j
    · exact hz0
    · simp only [Fin.mk_one, productFlatOutput, hz0, flatWindowCenter_apply]
      change productParamState k (L w) 2 -
        productParamState k (L w) 1 * (productParamState k (L w) 0 - w ⟨1, by omega⟩ 0) =
        w ⟨1, by omega⟩ 1
      have hw00 : L w 0 0 = w ⟨1, by omega⟩ 0 := rfl
      have hw10 : L w 1 0 = w ⟨1, by omega⟩ 1 := rfl
      dsimp [productParamState]; rw [← hw00, ← hw10]
      field_simp [hden]; dsimp only [productDenom₀]; ring

/-- `productSys` is locally flat along `(productRefState, productRefInput)`. -/
theorem productSys_isLocallyFlatAlong :
    IsLocallyFlatAlong productSys productRefState productRefInput :=
  ⟨productExt, 1, 0, productOrder, productFlatOutput, productParamState, productParamInput,
    productSys_isLocallyFlatOutputAlong⟩
/-- `productSys` is locally finite-horizon reachable along `productRefState` with horizon `3`. -/
theorem productSys_isLocallyReachableWithHorizon :
    IsLocallyReachableWithHorizon productSys productRefState 3 := by
  simpa only [sup_productOrder] using
    productSys_isLocallyFlatOutputAlong.isLocallyReachableWithHorizon

/-! ### 5. Linearized LTV matrices, linearized flat output, and linearized parameterization -/

/-- Explicit time-varying input matrix `B(k) = [[1, 0], [0, 1], [-k, k]]` along the reference
trajectory `(productRefState, productRefInput)`. -/
def productLinInputMat (k : ℤ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 | 2, 0 => -(k : ℝ) | 2, 1 => (k : ℝ)

/-- Along `(productRefState, productRefInput)`, the linearized state matrix `A(k)` equals `1`. -/
@[simp] theorem linStateMat_productSys_ref (k : ℤ) :
    linStateMat productSys productRefState productRefInput k = 1 :=
  jacobianStateMatrix_productSys k _
/-- Along `(productRefState, productRefInput)`, the linearized input matrix `B(k)` equals
`productLinInputMat k`. -/
@[simp] theorem linInputMat_productSys_ref (k : ℤ) :
    linInputMat productSys productRefState productRefInput k = productLinInputMat k := by
  ext i j; rw [linInputMat_def, jacobianInputMatrix_productSys]
  fin_cases i <;> fin_cases j <;> simp [productLinInputMat, productRefInput]

/-- Explicit continuous linear map for the linearized flat output
`Δy = (Δζ_{[-1]}¹, Δx³ - (k - 1) Δx² + 1/2 k(k - 1) (Δx¹ - Δζ_{[-1]}¹))`. -/
def productLinFlatOutputExplicit (k : ℤ) : ShiftCoord 3 2 1 0 →L[ℝ] (Fin 2 → ℝ) where
  toFun Δp j := match j with
    | 0 => Δp.1 0 0
    | 1 => Δp.2.1 2 - ((k : ℝ) - 1) * Δp.2.1 1 + (1 / 2 : ℝ) * k * (k - 1) * (Δp.2.1 0 - Δp.1 0 0)
  map_add' _ _ := by ext j; fin_cases j <;> dsimp; ring
  map_smul' _ _ := by ext j; fin_cases j <;> dsimp [smul_eq_mul]; ring
  cont := continuous_pi fun j ↦ by fin_cases j <;> dsimp <;> fun_prop

/-- Explicit continuous linear map for the linearized state parameterization `(Δx¹, Δx², Δx³)` on
`FlatStateJet 2 productOrder`. -/
def productLinParamStateExplicit (k : ℤ) : FlatStateJet 2 productOrder →L[ℝ] (Fin 3 → ℝ) where
  toFun Δz i := match i with
    | 0 => Δz 0 1
    | 1 => (1 / 2 : ℝ) * k * (k - 1) * (Δz 0 0 - 2 * Δz 0 1 + Δz 0 2) + Δz 1 0 - Δz 1 1
    | 2 => (1 / 2 : ℝ) * k * (k - 1) *
        ((k : ℝ) * Δz 0 0 - (2 * (k : ℝ) - 1) * Δz 0 1 + ((k : ℝ) - 1) * Δz 0 2) +
        (k : ℝ) * Δz 1 0 + (1 - (k : ℝ)) * Δz 1 1
  map_add' _ _ := by ext i; fin_cases i <;> dsimp; all_goals ring
  map_smul' _ _ := by ext i; fin_cases i <;> dsimp [smul_eq_mul]; all_goals ring
  cont := continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop

/-- Explicit continuous linear map for the linearized input parameterization `(Δu¹, Δu²)` on
`FlatJet 2 productOrder`. -/
def productLinParamInputExplicit (k : ℤ) : FlatJet 2 productOrder →L[ℝ] (Fin 2 → ℝ) where
  toFun Δy j := match j with
    | 0 => -Δy 0 1 + Δy 0 2
    | 1 => (1 / 2 : ℝ) * k * ((1 - (k : ℝ)) * Δy 0 0 + (3 * (k : ℝ) - 1) * Δy 0 1 -
        (3 * (k : ℝ) + 1) * Δy 0 2) + (1 / 2 : ℝ) * k * ((k : ℝ) + 1) * Δy 0 3 -
        Δy 1 0 + 2 * Δy 1 1 - Δy 1 2
  map_add' _ _ := by ext j; fin_cases j <;> dsimp <;> ring
  map_smul' _ _ := by ext j; fin_cases j <;> dsimp [smul_eq_mul] <;> ring
  cont := continuous_pi fun j ↦ by fin_cases j <;> dsimp <;> fun_prop

private abbrev jetEv {r : Fin 2 → ℕ} (j : Fin 2) (a : Fin (r j)) :
    (∀ j', Fin (r j') → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r j) ↦ ℝ) a).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun j' : Fin 2 ↦ Fin (r j') → ℝ) j)

private lemma hasFDerivAt_div_of_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N D : E → ℝ} {dN dD : E →L[ℝ] ℝ} {z₀ : E}
    (hN : HasFDerivAt N dN z₀) (hD : HasFDerivAt D dD z₀) (hD0 : D z₀ = 1) :
    HasFDerivAt (fun z ↦ N z / D z) (dN - N z₀ • dD) z₀ := by
  have hinv1 : HasFDerivAt Inv.inv (-ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) :=
    (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun r ↦ by simp)
  have hinvD : HasFDerivAt (fun z ↦ (D z)⁻¹) (-dD) z₀ :=
    ((hD0 ▸ hinv1).comp z₀ hD).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hmul : HasFDerivAt (fun z ↦ N z * (D z)⁻¹) (dN - N z₀ • dD) z₀ :=
    (hN.mul hinvD).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [hD0]; ring)
  simpa only [div_eq_mul_inv] using hmul

/-- The Fréchet-linearized flat output `linFlatOutput` along `(productRefState, productRefInput)`
coincides with `productLinFlatOutputExplicit`. -/
theorem linFlatOutput_productRef_eq (k : ℤ) :
    linFlatOutput productExt productRefState productRefInput productFlatOutput k =
      productLinFlatOutputExplicit k := by
  let p₀ := trajJet (fun t ↦ productExt t (productRefState t, productRefInput t))
    productRefState productRefInput 1 0 k
  let lz : ShiftCoord 3 2 1 0 →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin 2 → ℝ) 0)).comp
      (ContinuousLinearMap.fst ℝ _ _)
  let lx (i : Fin 3) : ShiftCoord 3 2 1 0 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _).comp (ContinuousLinearMap.snd ℝ _ _))
  refine (hasFDerivAt_fin_pi (x₀ := p₀) fun j ↦ ?_).fderiv
  fin_cases j
  · exact lz.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  · refine ((lx 2).hasFDerivAt.sub
      ((lx 1).hasFDerivAt.mul ((lx 0).hasFDerivAt.sub lz.hasFDerivAt))).congr_fderiv
      (ContinuousLinearMap.ext fun Δp ↦ ?_)
    change Δp.2.1 2 - (p₀.2.1 1 * (Δp.2.1 0 - Δp.1 0 0) + (p₀.2.1 0 - p₀.1 0 0) * Δp.2.1 1) =
      Δp.2.1 2 - ((k : ℝ) - 1) * Δp.2.1 1 + (1 / 2 : ℝ) * k * (k - 1) * (Δp.2.1 0 - Δp.1 0 0)
    dsimp only [p₀, trajJet_fst, trajJet_snd_fst, Fin.val_zero, CharP.cast_eq_zero, zero_add,
      productExt_zero, productRefState]; push_cast; ring

/-- The Fréchet-linearized state parameterization `linParamState` along
`(productRefState, productRefInput)` coincides with `productLinParamStateExplicit`. -/
theorem linParamState_productRef_eq (k : ℤ) :
    linParamState productExt productRefState productRefInput productOrder
      productFlatOutput productParamState k = productLinParamStateExplicit k := by
  rw [linParamState_def, flatOutputTraj_productRef]
  let z₀ := flatStateJetTraj productOrder productRefFlatTraj k
  let ev := @jetEv productOrder
  let evd (j : Fin 2) (a : Fin (productOrder j)) := (ev j a).hasFDerivAt (x := z₀)
  have hden : HasFDerivAt productDenom₀ (ev 0 0 - (2 : ℝ) • ev 0 1 + ev 0 2) z₀ :=
    (ev 0 0 - (2 : ℝ) • ev 0 1 + ev 0 2).hasFDerivAt
  refine (hasFDerivAt_fin_pi (x₀ := z₀) fun i ↦ ?_).fderiv
  fin_cases i
  · exact (ev 0 1).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  · refine (hasFDerivAt_div_of_eq_one ((evd 1 0).sub (evd 1 1)) hden
      (productDenom₀_productRef k)).congr_fderiv (ContinuousLinearMap.ext fun Δz ↦ ?_)
    change (Δz 1 0 - Δz 1 1) - (productRefFlatTraj (k + 0) 1 - productRefFlatTraj (k + 1) 1) *
        (Δz 0 0 - 2 * Δz 0 1 + Δz 0 2) =
      (1 / 2 : ℝ) * k * (k - 1) * (Δz 0 0 - 2 * Δz 0 1 + Δz 0 2) + Δz 1 0 - Δz 1 1
    dsimp only [productRefFlatTraj]; push_cast; ring
  · have hN := (((evd 0 0).mul (evd 1 1)).sub ((evd 0 1).mul ((evd 1 0).add (evd 1 1)))).add
      ((evd 0 2).mul (evd 1 0))
    refine (hasFDerivAt_div_of_eq_one hN hden (productDenom₀_productRef k)).congr_fderiv
      (ContinuousLinearMap.ext fun Δz ↦ ?_)
    simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, ev, jetEv, z₀, flatStateJetTraj_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    change _ = (1 / 2 : ℝ) * k * (k - 1) *
        ((k : ℝ) * Δz 0 0 - (2 * (k : ℝ) - 1) * Δz 0 1 + ((k : ℝ) - 1) * Δz 0 2) +
        (k : ℝ) * Δz 1 0 + (1 - (k : ℝ)) * Δz 1 1
    dsimp only [productRefFlatTraj]; push_cast; ring

/-- The Fréchet-linearized input parameterization `linParamInput` along
`(productRefState, productRefInput)` coincides with `productLinParamInputExplicit`. -/
theorem linParamInput_productRef_eq (k : ℤ) :
    linParamInput productExt productRefState productRefInput productOrder
      productFlatOutput productParamInput k = productLinParamInputExplicit k := by
  rw [linParamInput_def, flatOutputTraj_productRef]
  let y₀ := flatJetTraj productOrder productRefFlatTraj k
  let ev := @jetEv (fun j ↦ productOrder j + 1)
  let evd (j : Fin 2) (a : Fin (productOrder j + 1)) := (ev j a).hasFDerivAt (x := y₀)
  have hd0 : HasFDerivAt (fun y ↦ productDenom₀ (flatJetToStateJet y))
      (ev 0 0 - (2 : ℝ) • ev 0 1 + ev 0 2) y₀ := (ev 0 0 - (2 : ℝ) • ev 0 1 + ev 0 2).hasFDerivAt
  have hd1 : HasFDerivAt productDenom₁ (ev 0 1 - (2 : ℝ) • ev 0 2 + ev 0 3) y₀ :=
    (ev 0 1 - (2 : ℝ) • ev 0 2 + ev 0 3).hasFDerivAt
  have hden : HasFDerivAt productInputDenomExpanded
      (productDenom₀ (flatJetToStateJet y₀) • (ev 0 1 - (2 : ℝ) • ev 0 2 + ev 0 3) +
        productDenom₁ y₀ • (ev 0 0 - (2 : ℝ) • ev 0 1 + ev 0 2)) y₀ :=
    (funext productInputDenomExpanded_eq_mul : productInputDenomExpanded = _) ▸ hd0.mul hd1
  refine (hasFDerivAt_fin_pi (x₀ := y₀) fun j ↦ ?_).fderiv
  fin_cases j
  · refine ((evd 0 2).sub (evd 0 1)).congr_fderiv (ContinuousLinearMap.ext fun Δy ↦ ?_)
    change Δy 0 2 - Δy 0 1 = -Δy 0 1 + Δy 0 2; ring
  · have hN1 := ((evd 0 0).mul ((evd 1 1).sub (evd 1 2))).add
      ((evd 0 1).mul (((evd 1 0).neg.sub (evd 1 1)).add ((evd 1 2).const_mul 2)))
    have hN2 := ((evd 0 2).mul ((((evd 1 0).const_mul 2).sub (evd 1 1)).sub (evd 1 2))).add
      ((evd 0 3).mul ((evd 1 0).neg.add (evd 1 1)))
    have hdiv := (hasFDerivAt_div_of_eq_one hN1 hden (productInputDenomExpanded_productRef k)).add
      (hasFDerivAt_div_of_eq_one hN2 hden (productInputDenomExpanded_productRef k))
    refine hdiv.congr_fderiv (ContinuousLinearMap.ext fun Δy ↦ ?_)
    have h3 : ((3 : Fin 4).1 : ℤ) = 3 := rfl
    simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_neg, FunLike.coe_smul,
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.proj_apply,
      Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, ev, jetEv, y₀, flatJetTraj_apply,
      flatJetToStateJet_apply, productDenom₀, productDenom₁,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_castSucc, h3]
    change _ = (1 / 2 : ℝ) * k * ((1 - (k : ℝ)) * Δy 0 0 + (3 * (k : ℝ) - 1) * Δy 0 1 -
      (3 * (k : ℝ) + 1) * Δy 0 2) + (1 / 2 : ℝ) * k * ((k : ℝ) + 1) * Δy 0 3 -
      Δy 1 0 + 2 * Δy 1 1 - Δy 1 2
    dsimp only [productRefFlatTraj]; push_cast; ring

/-- The explicit maps `(productLinFlatOutputExplicit, productLinParamStateExplicit,
productLinParamInputExplicit)` witness global linear flatness of the Jacobian linearization of
`productSys` along `(productRefState, productRefInput)`. -/
theorem productSys_isLinearFlatOutput_explicit :
    IsLinearFlatOutput
      (linStateMat productSys productRefState productRefInput)
      (linInputMat productSys productRefState productRefInput)
      (extStateMat productExt productRefState productRefInput)
      (extInputMat productExt productRefState productRefInput)
      1 0 productOrder productLinFlatOutputExplicit productLinParamStateExplicit
      productLinParamInputExplicit := by
  have hlin := productSys_isLocallyFlatOutputAlong.isLinearFlatOutput
  rwa [funext linFlatOutput_productRef_eq, funext linParamState_productRef_eq,
    funext linParamInput_productRef_eq] at hlin

/-- Global linear flatness certificate `IsLinearFlatOutput` for the explicit LTV matrices
`A(k) = I₃`, `B(k) = productLinInputMat k`, `C_g = productExtStateMat`, and `D_g = 0`. -/
theorem productLinSys_isLinearFlatOutput :
    IsLinearFlatOutput (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) productLinInputMat
      (fun _ ↦ productExtStateMat) (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
      1 0 productOrder productLinFlatOutputExplicit productLinParamStateExplicit
      productLinParamInputExplicit := by
  have h := productSys_isLinearFlatOutput_explicit
  rwa [funext linStateMat_productSys_ref, funext linInputMat_productSys_ref,
    funext (extStateMat_productExt productRefState productRefInput),
    funext (extInputMat_productExt productRefState productRefInput)] at h

/-- Global linear flatness `IsLinearFlat` of `(I₃, productLinInputMat)`. -/
theorem productLinSys_isLinearFlat :
    IsLinearFlat (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) productLinInputMat :=
  ⟨_, _, 1, 0, productOrder, productLinFlatOutputExplicit, productLinParamStateExplicit,
    productLinParamInputExplicit, productLinSys_isLinearFlatOutput⟩
/-- Uniform finite-horizon linear reachability of `(I₃, productLinInputMat)`. -/
theorem productLinSys_isUniformlyLinearReachable :
    IsUniformlyLinearReachable (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) productLinInputMat :=
  productLinSys_isLinearFlatOutput.isUniformlyLinearReachable

/-! ### 6. Two-sided and `(x, u)`-window flatness witnesses on `productSys` -/

/-- Two-sided backward-shift multi-index `r₁ = (1, 0)` for `productSys`. -/
abbrev productTwoSidedR1 (j : Fin 2) : ℕ := match j with | 0 => 1 | 1 => 0
/-- Two-sided forward-shift multi-index `r₂ = (2, 2)` for `productSys`, satisfying
`r₁ + r₂ = productOrder = (3, 2)`. -/
abbrev productTwoSidedR2 (_j : Fin 2) : ℕ := 2

private lemma sup_productTwoSidedR1 : Finset.univ.sup productTwoSidedR1 = 1 := by decide
private lemma sup_productTwoSidedR2 : Finset.univ.sup productTwoSidedR2 = 2 := by decide

private def twoSidedStateJetToProductOrder :
    FlatTwoSidedStateJet 2 productTwoSidedR1 productTwoSidedR2 →L[ℝ]
      FlatStateJet 2 productOrder where
  toFun z j a := z j ⟨a.1, by fin_cases j <;> exact a.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_pi fun a ↦
    (continuous_apply _).comp (continuous_apply j)

private def twoSidedJetToProductOrder :
    FlatTwoSidedJet 2 productTwoSidedR1 productTwoSidedR2 →L[ℝ]
      FlatJet 2 productOrder where
  toFun y j a := y j ⟨a.1, by fin_cases j <;> exact a.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_pi fun a ↦
    (continuous_apply _).comp (continuous_apply j)

/-- State-input window flat output `Φ(k, w) = (x¹(k), x³(k) - x²(k)(x¹(k) - x¹(k - 1)))`
corresponding to `(x(k - 1), u(k - 1), x(k), u(k))` (`q₁ = 1`, `q₂ = 0`). -/
def productFlatOutputXU (_k : ℤ) (w : StateInputWindow 3 2 1 0) : Fin 2 → ℝ
  | 0 => (w 1).1 0
  | 1 => (w 1).1 2 - (w 1).1 1 * ((w 1).1 0 - (w 0).1 0)

/-- Backward-shifted two-sided trajectory `ỹ(k) = (x¹(k), y²(k))`
matching `productFlatOutputXU`. -/
def productRefTwoSidedFlatTraj (k : ℤ) : Fin 2 → ℝ
  | 0 => (1 / 2 : ℝ) * k * (k - 1)
  | 1 => (1 / 6 : ℝ) * k * (k - 1) * (k - 2)

/-- Two-sided state parameterization `F_x(k, y)` on `FlatTwoSidedStateJet 2 (1, 0) (2, 2)`. -/
def productTwoSidedParamState (_k : ℤ)
    (z : FlatTwoSidedStateJet 2 productTwoSidedR1 productTwoSidedR2) : Fin 3 → ℝ :=
  productParamState 0 fun j a ↦ z j ⟨a.1, by fin_cases j <;> exact a.2⟩

/-- Two-sided input parameterization `F_u(k, y)` on `FlatTwoSidedJet 2 (1, 0) (2, 2)`. -/
def productTwoSidedParamInput (_k : ℤ)
    (y : FlatTwoSidedJet 2 productTwoSidedR1 productTwoSidedR2) : Fin 2 → ℝ :=
  productParamInput 0 fun j a ↦ y j ⟨a.1, by fin_cases j <;> exact a.2⟩

/-- General two-sided state parameterization `F_x` whose domain includes the top shift slot
`y_{[R₂]}` of `FlatTwoSidedJet`. -/
def productGeneralTwoSidedParamState (k : ℤ)
    (y : FlatTwoSidedJet 2 productTwoSidedR1 productTwoSidedR2) : Fin 3 → ℝ :=
  productTwoSidedParamState k (flatTwoSidedJetToStateJet y)

private lemma productTwoSidedParamState_eq (k : ℤ)
    (z : FlatTwoSidedStateJet 2 productTwoSidedR1 productTwoSidedR2) :
    productTwoSidedParamState k z = productParamState 0 (twoSidedStateJetToProductOrder z) := rfl

private lemma productTwoSidedParamInput_eq (k : ℤ)
    (y : FlatTwoSidedJet 2 productTwoSidedR1 productTwoSidedR2) :
    productTwoSidedParamInput k y = productParamInput 0 (twoSidedJetToProductOrder y) := rfl

private lemma productTwoSided_psi_traj (t : ℤ) :
    (productRefState (t - 1), productRefInput (t - 1)) =
      productExtInv (t - 1) (productRefState t,
        productExt (t - 1) (productRefState (t - 1), productRefInput (t - 1))) := by
  have hx := isDiscreteTrajectory_productRef (t - 1)
  rw [show t - 1 + 1 = t by ring] at hx
  rw [hx]
  exact (productExtInv_left_inv (t - 1) _).symm

private lemma productRefTwoSidedFlatTraj_eq_xu (k : ℤ) :
    productFlatOutputXU k (stateInputWindowTraj 1 0 productRefState productRefInput k) =
      productRefTwoSidedFlatTraj k := by
  ext j; fin_cases j <;> simp only [productFlatOutputXU, stateInputWindowTraj_apply] <;>
    dsimp [productRefState, productRefTwoSidedFlatTraj] <;> push_cast <;> ring

private lemma twoSidedStateJetTraj_productRef_eq (k : ℤ) :
    twoSidedStateJetToProductOrder
        (flatTwoSidedStateJetTraj productTwoSidedR1 productTwoSidedR2
          productRefTwoSidedFlatTraj k) =
      flatStateJetTraj productOrder productRefFlatTraj k := by
  ext j a; fin_cases j <;>
    (simp only [twoSidedStateJetToProductOrder, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, flatTwoSidedStateJetTraj_apply, flatStateJetTraj_apply,
      productTwoSidedR1, productRefTwoSidedFlatTraj, productRefFlatTraj];
     push_cast; ring)

private lemma twoSidedJetTraj_productRef_eq (k : ℤ) :
    twoSidedJetToProductOrder
        (flatTwoSidedJetTraj productTwoSidedR1 productTwoSidedR2 productRefTwoSidedFlatTraj k) =
      flatJetTraj productOrder productRefFlatTraj k := by
  ext j a; fin_cases j <;>
    (simp only [twoSidedJetToProductOrder, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, flatTwoSidedJetTraj_apply, flatJetTraj_apply,
      productTwoSidedR1, productRefTwoSidedFlatTraj, productRefFlatTraj];
     push_cast; ring)

private lemma productTwoSided_flatOutputOfXU_eval (k : ℤ) (p : ShiftCoord 3 2 1 0) :
    flatOutputOfXU productSys productExtInv productFlatOutputXU k p 0 = p.2.1 0 ∧
      flatOutputOfXU productSys productExtInv productFlatOutputXU k p 1 =
        p.2.1 2 - p.2.1 1 * (p.2.1 0 - p.1 0 0) := by
  constructor <;>
    simp [flatOutputOfXU_def, productFlatOutputXU, shiftCoordToStateInputWindow_def,
      iterBackwardState_succ, iterBackwardState_zero, pastZetaSeq_def, productExtInv]

private lemma shiftTwoSidedFlatOutputJet_productXU_eval (k : ℤ)
    (p : ShiftCoord 3 2 (1 + Finset.univ.sup productTwoSidedR1)
      (0 + Finset.univ.sup productTwoSidedR2)) :
    let J := shiftTwoSidedFlatOutputJet productSys productExt productExtInv
      productTwoSidedR1 productTwoSidedR2
      (flatOutputOfXU productSys productExtInv productFlatOutputXU) k p
    J 0 0 = p.1 ⟨0, by simp [sup_productTwoSidedR1]⟩ 0 ∧
      J 0 1 = p.2.1 0 ∧
      J 0 2 = p.2.1 0 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 ∧
      J 0 3 = p.2.1 0 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 +
        p.2.2 ⟨1, by simp [sup_productTwoSidedR2]⟩ 0 ∧
      J 1 0 = p.2.1 2 - p.2.1 1 * (p.2.1 0 - p.1 ⟨0, by simp [sup_productTwoSidedR1]⟩ 0) ∧
      J 1 1 = p.2.1 2 - p.2.1 1 * p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 ∧
      J 1 2 = p.2.1 2 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 *
          p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 1 -
        (p.2.1 1 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 1) *
          p.2.2 ⟨1, by simp [sup_productTwoSidedR2]⟩ 0 := by
  have h00 : shiftTwoSidedFlatOutputJet productSys productExt productExtInv
      productTwoSidedR1 productTwoSidedR2
      (flatOutputOfXU productSys productExtInv productFlatOutputXU) k p 0 0 =
      p.1 ⟨0, by simp [sup_productTwoSidedR1]⟩ 0 := by
    rw [shiftTwoSidedFlatOutputJet_def, dite_eq_left (by decide), iterBackwardShiftOp_apply]
    change flatOutputOfXU productSys productExtInv productFlatOutputXU (k - 1)
      (backwardShiftCoord productExtInv k 1 0
        (truncateShift (by simp [sup_productTwoSidedR1])
          (by simp [sup_productTwoSidedR2]) p)) 0 = _
    rw [(productTwoSided_flatOutputOfXU_eval _ _).1]; rfl
  have h01 : shiftTwoSidedFlatOutputJet productSys productExt productExtInv
      productTwoSidedR1 productTwoSidedR2
      (flatOutputOfXU productSys productExtInv productFlatOutputXU) k p 0 1 =
      p.2.1 0 := by
    rw [shiftTwoSidedFlatOutputJet_def, dite_eq_right (by decide), iterShiftOp_apply]
    change flatOutputOfXU productSys productExtInv productFlatOutputXU (k + 0)
      (truncateShift (by simp [sup_productTwoSidedR1])
        (by simp [sup_productTwoSidedR2]) p) 0 = _
    rw [(productTwoSided_flatOutputOfXU_eval _ _).1]; rfl
  have h02 : shiftTwoSidedFlatOutputJet productSys productExt productExtInv
      productTwoSidedR1 productTwoSidedR2
      (flatOutputOfXU productSys productExtInv productFlatOutputXU) k p 0 2 =
      p.2.1 0 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 := by
    rw [shiftTwoSidedFlatOutputJet_def, dite_eq_right (by decide), iterShiftOp_apply]
    change flatOutputOfXU productSys productExtInv productFlatOutputXU (k + 1)
      (forwardShiftCoord productSys productExt k 1 0
        (truncateShift (by simp [sup_productTwoSidedR1])
          (by simp [sup_productTwoSidedR2]) p)) 0 = _
    rw [(productTwoSided_flatOutputOfXU_eval _ _).1]; rfl
  have h03 : shiftTwoSidedFlatOutputJet productSys productExt productExtInv
      productTwoSidedR1 productTwoSidedR2
      (flatOutputOfXU productSys productExtInv productFlatOutputXU) k p 0 3 =
      p.2.1 0 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 +
        p.2.2 ⟨1, by simp [sup_productTwoSidedR2]⟩ 0 := by
    rw [shiftTwoSidedFlatOutputJet_def, dite_eq_right (by decide), iterShiftOp_apply]
    change flatOutputOfXU productSys productExtInv productFlatOutputXU (k + 2)
      (forwardShiftCoord productSys productExt (k + 1) 1 0
        (forwardShiftCoord productSys productExt k 0 1
          (truncateShift (by simp [sup_productTwoSidedR1])
            (by simp [sup_productTwoSidedR2]) p))) 0 = _
    rw [(productTwoSided_flatOutputOfXU_eval _ _).1]; rfl
  have h10 : shiftTwoSidedFlatOutputJet productSys productExt productExtInv
      productTwoSidedR1 productTwoSidedR2
      (flatOutputOfXU productSys productExtInv productFlatOutputXU) k p 1 0 =
      p.2.1 2 - p.2.1 1 * (p.2.1 0 - p.1 ⟨0, by simp [sup_productTwoSidedR1]⟩ 0) := by
    rw [shiftTwoSidedFlatOutputJet_def, dite_eq_right (by decide), iterShiftOp_apply]
    change flatOutputOfXU productSys productExtInv productFlatOutputXU (k + 0)
      (truncateShift (by simp [sup_productTwoSidedR1])
        (by simp [sup_productTwoSidedR2]) p) 1 = _
    rw [(productTwoSided_flatOutputOfXU_eval _ _).2]; rfl
  have h11 : shiftTwoSidedFlatOutputJet productSys productExt productExtInv
      productTwoSidedR1 productTwoSidedR2
      (flatOutputOfXU productSys productExtInv productFlatOutputXU) k p 1 1 =
      p.2.1 2 - p.2.1 1 * p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 := by
    rw [shiftTwoSidedFlatOutputJet_def, dite_eq_right (by decide), iterShiftOp_apply]
    change flatOutputOfXU productSys productExtInv productFlatOutputXU (k + 1)
      (forwardShiftCoord productSys productExt k 1 0
        (truncateShift (by simp [sup_productTwoSidedR1])
          (by simp [sup_productTwoSidedR2]) p)) 1 = _
    rw [(productTwoSided_flatOutputOfXU_eval _ _).2]
    change (p.2.1 2 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 *
        p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 1) -
      (p.2.1 1 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 1) *
        (p.2.1 0 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 - p.2.1 0) = _
    ring
  have h12 : shiftTwoSidedFlatOutputJet productSys productExt productExtInv
      productTwoSidedR1 productTwoSidedR2
      (flatOutputOfXU productSys productExtInv productFlatOutputXU) k p 1 2 =
      p.2.1 2 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 *
          p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 1 -
        (p.2.1 1 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 1) *
          p.2.2 ⟨1, by simp [sup_productTwoSidedR2]⟩ 0 := by
    rw [shiftTwoSidedFlatOutputJet_def, dite_eq_right (by decide), iterShiftOp_apply]
    change flatOutputOfXU productSys productExtInv productFlatOutputXU (k + 2)
      (forwardShiftCoord productSys productExt (k + 1) 1 0
        (forwardShiftCoord productSys productExt k 0 1
          (truncateShift (by simp [sup_productTwoSidedR1])
            (by simp [sup_productTwoSidedR2]) p))) 1 = _
    rw [(productTwoSided_flatOutputOfXU_eval _ _).2]
    change (p.2.1 2 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 *
          p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 1 +
        p.2.2 ⟨1, by simp [sup_productTwoSidedR2]⟩ 0 *
          p.2.2 ⟨1, by simp [sup_productTwoSidedR2]⟩ 1) -
      (p.2.1 1 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 1 +
        p.2.2 ⟨1, by simp [sup_productTwoSidedR2]⟩ 1) *
        (p.2.1 0 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 +
          p.2.2 ⟨1, by simp [sup_productTwoSidedR2]⟩ 0 -
          (p.2.1 0 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0)) = _
    ring
  exact ⟨h00, h01, h02, h03, h10, h11, h12⟩

private lemma productTwoSided_param_identity_core (k : ℤ) :
    ∀ᶠ y in 𝓝 (flatTwoSidedJetTraj productTwoSidedR1 productTwoSidedR2
        productRefTwoSidedFlatTraj k),
      productTwoSidedParamState (k + 1) (shiftFlatTwoSidedStateJet y) =
        productSys k
          (productTwoSidedParamState k (flatTwoSidedJetToStateJet y),
            productTwoSidedParamInput k y) := by
  have hpar := productSys_isLocallyFlatOutputAlong.param_identity k
  rw [flatOutputTraj_productRef, ← twoSidedJetTraj_productRef_eq k] at hpar
  have hcont : ContinuousAt twoSidedJetToProductOrder
      (flatTwoSidedJetTraj productTwoSidedR1 productTwoSidedR2 productRefTwoSidedFlatTraj k) :=
    twoSidedJetToProductOrder.continuous.continuousAt
  filter_upwards [hcont.eventually hpar] with y hy
  have hst : twoSidedStateJetToProductOrder (shiftFlatTwoSidedStateJet y) =
      shiftFlatStateJet (twoSidedJetToProductOrder y) := rfl
  have hjt : twoSidedStateJetToProductOrder (flatTwoSidedJetToStateJet y) =
      flatJetToStateJet (twoSidedJetToProductOrder y) := rfl
  rw [productTwoSidedParamState_eq, productTwoSidedParamState_eq, productTwoSidedParamInput_eq,
    hst, hjt]
  exact hy

/-- Non-degenerate two-sided flatness certificate `IsTwoSidedFlatOutputAlong` for `productSys`
along `(productRefState, productRefInput)` with `r₁ = (1, 0)` and `r₂ = (2, 2)`, constructed from
the state-input window flat output `productFlatOutputXU` via `IsTwoSidedFlatOutputAlong.ofXU`. -/
theorem productSys_isTwoSidedFlatOutputAlong_ofXU :
    IsTwoSidedFlatOutputAlong productSys productExt productExtInv productRefState productRefInput
      1 0 productTwoSidedR1 productTwoSidedR2
      (flatOutputOfXU productSys productExtInv productFlatOutputXU)
      productTwoSidedParamState productTwoSidedParamInput := by
  let φ := flatOutputOfXU productSys productExtInv productFlatOutputXU
  have hy_eq : (fun t ↦ productFlatOutputXU t (stateInputWindowTraj 1 0 productRefState
      productRefInput t)) = productRefTwoSidedFlatTraj :=
    funext productRefTwoSidedFlatTraj_eq_xu
  have hy_flat : flatOutputTraj productExt productRefState productRefInput φ =
      productRefTwoSidedFlatTraj := by
    ext t j
    exact (congr_fun (flatOutputTraj_flatOutputOfXU t isDiscreteTrajectory_productRef
      (fun β _ ↦ by simpa [sub_sub, add_comm (1 : ℤ)] using
        productTwoSided_psi_traj (t - (β : ℤ)))
      productFlatOutputXU) j).trans (congr_fun (productRefTwoSidedFlatTraj_eq_xu t) j)
  refine IsTwoSidedFlatOutputAlong.ofXU isDiscreteTrajectory_productRef
    (isSystemExtensionAlong_productSys _ _)
    (fun k ↦ (contDiff_productExtInv k).contDiffAt)
    productTwoSided_psi_traj
    (fun t ↦ Eventually.of_forall (productExtInv_left_inv t))
    (fun t ↦ Eventually.of_forall (productExtInv_right_inv t)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k; refine contDiffAt_pi.2 fun j ↦ ?_
    fin_cases j <;> dsimp [productFlatOutputXU] <;> fun_prop
  · intro k; rw [hy_eq]
    have hsm := contDiffAt_productParamState 0 (z₀ := flatStateJetTraj productOrder
      productRefFlatTraj k) (by rw [productDenom₀_productRef]; exact one_ne_zero)
    rw [← twoSidedStateJetTraj_productRef_eq k] at hsm
    have hcomp := hsm.comp _ twoSidedStateJetToProductOrder.contDiff.contDiffAt
    change ContDiffAt ℝ ⊤ (fun z ↦ productParamState 0 (twoSidedStateJetToProductOrder z)) _
    exact hcomp
  · intro k; rw [hy_eq]
    have hsm := contDiffAt_productParamInput 0 (y₀ := flatJetTraj productOrder
      productRefFlatTraj k) (by rw [productInputDenomExpanded_productRef]; exact one_ne_zero)
    rw [← twoSidedJetTraj_productRef_eq k] at hsm
    have hcomp := hsm.comp _ twoSidedJetToProductOrder.contDiff.contDiffAt
    change ContDiffAt ℝ ⊤ (fun y ↦ productParamInput 0 (twoSidedJetToProductOrder y)) _
    exact hcomp
  · intro k
    let p₀ := trajJet (fun t ↦ productExt t (productRefState t, productRefInput t))
      productRefState productRefInput
      (1 + Finset.univ.sup productTwoSidedR1) (0 + Finset.univ.sup productTwoSidedR2) k
    let S := fun p ↦ twoSidedStateJetToProductOrder
      (shiftTwoSidedFlatOutputState productSys productExt productExtInv
        productTwoSidedR1 productTwoSidedR2 φ k p)
    have hS_cont : Continuous S := by
      refine continuous_pi fun j ↦ continuous_pi fun a ↦ ?_
      have heq : (fun p ↦ S p j a) = match j, a with
          | 0, 0 => fun p ↦ p.1 ⟨0, by simp [sup_productTwoSidedR1]⟩ 0
          | 0, 1 => fun p ↦ p.2.1 0
          | 0, 2 => fun p ↦ p.2.1 0 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0
          | 1, 0 => fun p ↦
              p.2.1 2 - p.2.1 1 * (p.2.1 0 - p.1 ⟨0, by simp [sup_productTwoSidedR1]⟩ 0)
          | 1, 1 => fun p ↦ p.2.1 2 - p.2.1 1 * p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 := by
        funext p
        obtain ⟨h00, h01, h02, -, h10, h11, -⟩ := shiftTwoSidedFlatOutputJet_productXU_eval k p
        fin_cases j <;> fin_cases a
        · exact h00
        · exact h01
        · exact h02
        · exact h10
        · exact h11
      fin_cases j <;> fin_cases a <;> (rw [heq]; fun_prop)
    have hS_pt : productDenom₀ (S p₀) ≠ 0 := by
      have hpt : S p₀ = flatStateJetTraj productOrder productRefFlatTraj k := by
        dsimp only [S, p₀]
        rw [shiftTwoSidedFlatOutputState_def, shiftTwoSidedFlatOutputJet_trajJet
          isDiscreteTrajectory_productRef productTwoSided_psi_traj,
          hy_flat, flatTwoSidedJetToStateJet_traj, twoSidedStateJetTraj_productRef_eq]
      rw [hpt, productDenom₀_productRef]; exact one_ne_zero
    have hd : Continuous productDenom₀ := by unfold productDenom₀; fun_prop
    filter_upwards [(hd.comp hS_cont).continuousAt.eventually_ne hS_pt] with p hden
    have hden' : productDenom₀ (S p) ≠ 0 := hden
    obtain ⟨h00, h01, h02, -, h10, h11, -⟩ := shiftTwoSidedFlatOutputJet_productXU_eval k p
    have hs00 : S p 0 0 = _ := h00
    have hs01 : S p 0 1 = _ := h01
    have hs02 : S p 0 2 = _ := h02
    have hs10 : S p 1 0 = _ := h10
    have hs11 : S p 1 1 = _ := h11
    have hd_eq : productDenom₀ (S p) = p.1 ⟨0, by simp [sup_productTwoSidedR1]⟩ 0 -
        p.2.1 0 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 := by
      change S p 0 0 - 2 * S p 0 1 + S p 0 2 = _; rw [hs00, hs01, hs02]; ring
    rw [productTwoSidedParamState_eq]
    change productParamState 0 (S p) = p.2.1
    ext i; fin_cases i
    · exact hs01
    · dsimp [productParamState]; change (S p 1 0 - S p 1 1) / productDenom₀ (S p) = p.2.1 1
      rw [hs10, hs11, div_eq_iff hden', hd_eq]; ring
    · dsimp [productParamState]
      change (S p 0 0 * S p 1 1 - S p 0 1 * (S p 1 0 + S p 1 1) + S p 0 2 * S p 1 0) /
        productDenom₀ (S p) = p.2.1 2
      rw [hs00, hs01, hs02, hs10, hs11, div_eq_iff hden', hd_eq]; ring
  · intro k
    let p₀ := trajJet (fun t ↦ productExt t (productRefState t, productRefInput t))
      productRefState productRefInput
      (1 + Finset.univ.sup productTwoSidedR1) (0 + Finset.univ.sup productTwoSidedR2) k
    let J := fun p ↦ twoSidedJetToProductOrder
      (shiftTwoSidedFlatOutputJet productSys productExt productExtInv
        productTwoSidedR1 productTwoSidedR2 φ k p)
    have hJ_cont : Continuous J := by
      refine continuous_pi fun j ↦ continuous_pi fun a ↦ ?_
      have heq : (fun p ↦ J p j a) = match j, a with
          | 0, 0 => fun p ↦ p.1 ⟨0, by simp [sup_productTwoSidedR1]⟩ 0
          | 0, 1 => fun p ↦ p.2.1 0
          | 0, 2 => fun p ↦ p.2.1 0 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0
          | 0, 3 => fun p ↦ p.2.1 0 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 +
              p.2.2 ⟨1, by simp [sup_productTwoSidedR2]⟩ 0
          | 1, 0 => fun p ↦
              p.2.1 2 - p.2.1 1 * (p.2.1 0 - p.1 ⟨0, by simp [sup_productTwoSidedR1]⟩ 0)
          | 1, 1 => fun p ↦ p.2.1 2 - p.2.1 1 * p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0
          | 1, 2 => fun p ↦ p.2.1 2 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 0 *
              p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 1 -
            (p.2.1 1 + p.2.2 ⟨0, by simp [sup_productTwoSidedR2]⟩ 1) *
              p.2.2 ⟨1, by simp [sup_productTwoSidedR2]⟩ 0 := by
        funext p
        obtain ⟨h00, h01, h02, h03, h10, h11, h12⟩ := shiftTwoSidedFlatOutputJet_productXU_eval k p
        fin_cases j <;> fin_cases a
        · exact h00
        · exact h01
        · exact h02
        · exact h03
        · exact h10
        · exact h11
        · exact h12
      fin_cases j <;> fin_cases a <;> (rw [heq]; fun_prop)
    have hJ_pt : productInputDenomExpanded (J p₀) ≠ 0 := by
      have hpt : J p₀ = flatJetTraj productOrder productRefFlatTraj k := by
        dsimp only [J, p₀]
        rw [shiftTwoSidedFlatOutputJet_trajJet isDiscreteTrajectory_productRef
          productTwoSided_psi_traj, hy_flat, twoSidedJetTraj_productRef_eq]
      rw [hpt, productInputDenomExpanded_productRef]; exact one_ne_zero
    have hd : Continuous productInputDenomExpanded := by unfold productInputDenomExpanded; fun_prop
    filter_upwards [(hd.comp hJ_cont).continuousAt.eventually_ne hJ_pt] with p hden
    have hden' : productInputDenomExpanded (J p) ≠ 0 := hden
    obtain ⟨h00, h01, h02, h03, h10, h11, h12⟩ := shiftTwoSidedFlatOutputJet_productXU_eval k p
    have hz : (⟨0, by simp [sup_productTwoSidedR2]⟩ :
        Fin (0 + Finset.univ.sup productTwoSidedR2 + 1)) = 0 := rfl
    rw [productTwoSidedParamInput_eq]
    change productParamInput 0 (J p) = p.2.2 0
    ext j; fin_cases j
    · dsimp [productParamInput]
      have hj01 : J p 0 1 = _ := h01; have hj02 : J p 0 2 = _ := h02
      rw [hj02, hj01, hz]; ring
    · dsimp [productParamInput]; rw [← add_div, div_eq_iff hden']
      have hj00 : J p 0 0 = _ := h00; have hj01 : J p 0 1 = _ := h01
      have hj02 : J p 0 2 = _ := h02; have hj03 : J p 0 3 = _ := h03
      have hj10 : J p 1 0 = _ := h10; have hj11 : J p 1 1 = _ := h11; have hj12 : J p 1 2 = _ := h12
      dsimp only [productInputDenomExpanded]
      rw [hj00, hj01, hj02, hj03, hj10, hj11, hj12, hz]; ring
  · intro k; rw [hy_eq]; exact productTwoSided_param_identity_core k
  · intro k; rw [hy_eq]
    let w₀ := flatWindowTraj (1 + Finset.univ.sup productTwoSidedR1)
      (0 + Finset.univ.sup productTwoSidedR2) productRefTwoSidedFlatTraj k
    let hd_fn : FlatWindow 2 (1 + Finset.univ.sup productTwoSidedR1)
        (0 + Finset.univ.sup productTwoSidedR2) → ℝ := fun w ↦
      productDenom₀ (twoSidedStateJetToProductOrder
        (fun j a ↦ w ⟨1 + 1 - productTwoSidedR1 j + a.1, by
          have := Finset.le_sup (f := productTwoSidedR1) (Finset.mem_univ j)
          have := Finset.le_sup (f := productTwoSidedR2) (Finset.mem_univ j); omega⟩ j))
    let idx1 : Fin (1 + Finset.univ.sup productTwoSidedR1 +
        (0 + Finset.univ.sup productTwoSidedR2) + 1) :=
      ⟨1, by simp [sup_productTwoSidedR1, sup_productTwoSidedR2]⟩
    let idx2 : Fin (1 + Finset.univ.sup productTwoSidedR1 +
        (0 + Finset.univ.sup productTwoSidedR2) + 1) :=
      ⟨2, by simp [sup_productTwoSidedR1, sup_productTwoSidedR2]⟩
    let idx3 : Fin (1 + Finset.univ.sup productTwoSidedR1 +
        (0 + Finset.univ.sup productTwoSidedR2) + 1) :=
      ⟨3, by simp [sup_productTwoSidedR1, sup_productTwoSidedR2]⟩
    have hfn_eval : ∀ w, hd_fn w = w idx1 0 - 2 * w idx2 0 + w idx3 0 := fun _ ↦ rfl
    have hc : Continuous hd_fn := by unfold hd_fn productDenom₀; fun_prop
    have hp : hd_fn w₀ ≠ 0 := by
      have heq1 : w₀ idx1 0 - 2 * w₀ idx2 0 + w₀ idx3 0 = 1 := by
        dsimp only [w₀]; simp only [flatWindowTraj_apply, sup_productTwoSidedR1,
          productRefTwoSidedFlatTraj, idx1, idx2, idx3]
        push_cast; ring
      rw [hfn_eval, heq1]; exact one_ne_zero
    filter_upwards [hc.continuousAt.eventually_ne hp] with w hden
    have hden' : w idx1 0 - 2 * w idx2 0 + w idx3 0 ≠ 0 := hfn_eval w ▸ hden
    let p := twoSidedParamShiftCoord productExt productTwoSidedR1 productTwoSidedR2
      productTwoSidedParamState productTwoSidedParamInput k w
    have hp0 : p.2.1 0 = w idx2 0 := by
      dsimp only [p]
      rw [twoSidedParamShiftCoord_def]
      dsimp only [productTwoSidedParamState, productParamState]
      exact congrArg (fun idx ↦ w idx 0) (Fin.ext (by
        dsimp [idx2]
        simp only [sup_productTwoSidedR1, productTwoSidedR1, Fin.isValue, add_tsub_cancel_left]
        decide))
    have hp1 : p.2.1 1 = (w idx2 1 - w idx3 1) / (w idx1 0 - 2 * w idx2 0 + w idx3 0) := rfl
    have hp2 : p.2.1 2 = (w idx1 0 * w idx3 1 - w idx2 0 * (w idx2 1 + w idx3 1) +
          w idx3 0 * w idx2 1) / (w idx1 0 - 2 * w idx2 0 + w idx3 0) := rfl
    have hzeta : p.1 0 0 = w idx1 0 := rfl
    have hxup1 : (shiftCoordToStateInputWindow productSys productExtInv k 1 0 p 1).1 = p.2.1 := by
      simp [shiftCoordToStateInputWindow_def]
    have hxup0 : (shiftCoordToStateInputWindow productSys productExtInv k 1 0 p 0).1 0 =
        p.1 0 0 := by
      simp [shiftCoordToStateInputWindow_def, iterBackwardState_succ, iterBackwardState_zero,
        pastZetaSeq_def, productExtInv]
    have hctr : flatWindowCenter (1 + Finset.univ.sup productTwoSidedR1)
        (0 + Finset.univ.sup productTwoSidedR2) w = w idx2 := by
      rw [flatWindowCenter_apply]
      funext j
      exact congrArg (fun idx ↦ w idx j)
        (Fin.ext (by dsimp [idx2]; simp only [sup_productTwoSidedR1]))
    rw [hctr]
    have h0 : productFlatOutputXU k
        (shiftCoordToStateInputWindow productSys productExtInv k 1 0 p) 0 = w idx2 0 := by
      dsimp [productFlatOutputXU]; rw [hxup1, hp0]
    have h1 : productFlatOutputXU k
        (shiftCoordToStateInputWindow productSys productExtInv k 1 0 p) 1 = w idx2 1 := by
      dsimp [productFlatOutputXU]; rw [hxup1, hxup0, hp0, hp1, hp2, hzeta]
      rw [div_mul_comm, div_mul_eq_mul_div, ← sub_div, div_eq_iff hden']; ring
    ext j; fin_cases j
    · exact h0
    · exact h1

/-- General two-sided flatness certificate `IsGeneralTwoSidedFlatOutputAlong` for `productSys`
along `(productRefState, productRefInput)` with `r₁ = (1, 0)` and `r₂ = (2, 2)`. -/
theorem productSys_isGeneralTwoSidedFlatOutputAlong :
    IsGeneralTwoSidedFlatOutputAlong productSys productExt productExtInv productRefState
      productRefInput 1 0 productTwoSidedR1 productTwoSidedR2
      (flatOutputOfXU productSys productExtInv productFlatOutputXU)
      productGeneralTwoSidedParamState productTwoSidedParamInput := by
  have h := productSys_isTwoSidedFlatOutputAlong_ofXU
  refine ⟨h.is_trajectory, h.is_extension, h.psi_smooth, h.psi_traj, h.psi_left_inv,
    h.psi_right_inv, h.phi_smooth, ?_, h.fu_smooth, h.identity_state, h.identity_input, ?_, ?_⟩
  · intro k
    have hsm := h.fx_smooth k
    rw [← flatTwoSidedJetToStateJet_traj] at hsm
    exact hsm.comp _ flatTwoSidedJetToStateJet.contDiff.contDiffAt
  · intro k
    have hev := flatTwoSidedJetSuccToJet.continuous.continuousAt.eventually
      (by rw [flatTwoSidedJetSuccToJet_traj]; exact h.param_identity k)
    filter_upwards [hev] with y hy
    have h1 : flatTwoSidedJetToStateJet (shiftFlatTwoSidedJetSucc y) =
        shiftFlatTwoSidedStateJet (flatTwoSidedJetSuccToJet y) := by
      ext j a
      simp only [flatTwoSidedJetToStateJet_apply, shiftFlatTwoSidedJetSucc_apply,
        shiftFlatTwoSidedStateJet_apply, flatTwoSidedJetSuccToJet_apply]
      rfl
    dsimp only [productGeneralTwoSidedParamState]
    rw [h1]
    exact hy
  · intro k
    filter_upwards [h.inverse_identity k] with w hw
    have hcut : (fun t s ↦ productGeneralTwoSidedParamState t fun j a ↦
        if ha : a.1 < productTwoSidedR1 j + productTwoSidedR2 j then s j ⟨a.1, ha⟩
        else flatOutputTraj productExt productRefState productRefInput
          (flatOutputOfXU productSys productExtInv productFlatOutputXU)
          (t + (productTwoSidedR2 j : ℤ)) j) = productTwoSidedParamState := by
      funext t s
      dsimp [productGeneralTwoSidedParamState]
      congr 1
      funext j a
      have ha : a.1 < productTwoSidedR1 j + productTwoSidedR2 j := a.2
      change (if ha' : a.1 < productTwoSidedR1 j + productTwoSidedR2 j then s j ⟨a.1, ha'⟩
        else _) = s j a
      rw [dite_eq_left ha]
    rw [hcut]; exact hw

/-- Forward-shift reduction of `productSys_isTwoSidedFlatOutputAlong_ofXU` via
`IsTwoSidedFlatOutputAlong.toForward`. -/
theorem productSys_isTwoSidedFlatOutputAlong_toForward :
    IsLocallyFlatOutputAlong productSys productExt productRefState productRefInput
      (1 + Finset.univ.sup productTwoSidedR1) 0 (productTwoSidedR1 + productTwoSidedR2)
      (shiftFlatOutputBackward productExtInv productTwoSidedR1
        (flatOutputOfXU productSys productExtInv productFlatOutputXU))
      (fun t z ↦ productTwoSidedParamState t
        ((flatTwoSidedStateJetEquiv 2 productTwoSidedR1 productTwoSidedR2).symm z))
      (fun t z ↦ productTwoSidedParamInput t
        ((flatTwoSidedJetEquiv 2 productTwoSidedR1 productTwoSidedR2).symm z)) :=
  productSys_isTwoSidedFlatOutputAlong_ofXU.toForward

end Papers.arxiv_2210_09247
end
