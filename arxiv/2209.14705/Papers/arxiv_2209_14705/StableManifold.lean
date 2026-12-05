module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Vassena, "Structural conditions for
   saddle-node bifurcations in chemical reaction networks", arXiv:2209.14705,
   https://arxiv.org/abs/2209.14705v2, DOI: https://doi.org/10.1137/22M1527933. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.ODE.LyapunovPerron.Embedding
import TauCeti.Analysis.ODE.LyapunovPerron.Local
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Local Stable Manifold Dimension at Hyperbolic Equilibria

This module defines the local stable set `localStableSet`, the spatial Jacobian matrix
`spatialJacobian`, and the hyperbolic stable-dimension predicate `HasHyperbolicStableDim`, and
proves `exists_localStableManifold_dim`: at any hyperbolic equilibrium of a `C¹` vector field in
`M → ℝ`, the local stable set on every sufficiently small closed ball around the equilibrium is
homeomorphic to the closed unit ball of dimension equal to the number of eigenvalues with negative
real part.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2209.14705».localStableSet`: local stable set of an equilibrium
  (`‖P (x - x_eq)‖ ≤ ρ` with forward integral curve confined to `closedBall x_eq r` and converging
  to `x_eq`).
- `Papers.«arxiv-2209.14705».spatialJacobian`: Jacobian matrix $D_x g(x_0, \lambda_0)$ in the
  standard basis.
- `Papers.«arxiv-2209.14705».HasHyperbolicStableDim`: hyperbolicity paired with a $d$-dimensional
  local stable manifold homeomorphic to a closed unit ball for all sufficiently small radii.
- `Papers.«arxiv-2209.14705».exists_localStableManifold_dim`: Lyapunov–Perron stable manifold
  dimension theorem at a hyperbolic equilibrium.
-/

public section

open Filter Metric NormedSpace Polynomial Set Topology
open scoped ContDiff Matrix NNReal

namespace Papers.arxiv_2209_14705

section Definitions

section NoDec

variable {M : Type*} [Fintype M]

/-- Local stable set of an equilibrium `x_eq` of `x' = f(x)`, consisting of initial states `x`
with `‖P (x - x_eq)‖ ≤ ρ` whose forward solution stays in `closedBall x_eq r` and converges to
`x_eq` as `t → +∞`. -/
@[expose] def localStableSet (f : (M → ℝ) → (M → ℝ)) (x_eq : M → ℝ)
    (P : (M → ℝ) →L[ℝ] (M → ℝ)) (r ρ : ℝ) : Set (M → ℝ) :=
  {x | (∃ y : ℝ → (M → ℝ), IsIntegralCurveOn y (fun _ w ↦ f w) (Ici 0) ∧
      y 0 = x ∧ MapsTo y (Ici 0) (closedBall x_eq r) ∧ Tendsto y atTop (𝓝 x_eq)) ∧
    ‖P (x - x_eq)‖ ≤ ρ}

/-- Definitional unfolding of `localStableSet`. -/
theorem localStableSet_def (f : (M → ℝ) → (M → ℝ)) (x_eq : M → ℝ)
    (P : (M → ℝ) →L[ℝ] (M → ℝ)) (r ρ : ℝ) :
    localStableSet f x_eq P r ρ =
      {x | (∃ y : ℝ → (M → ℝ), IsIntegralCurveOn y (fun _ w ↦ f w) (Ici 0) ∧
        y 0 = x ∧ MapsTo y (Ici 0) (closedBall x_eq r) ∧ Tendsto y atTop (𝓝 x_eq)) ∧
        ‖P (x - x_eq)‖ ≤ ρ} := rfl

/-- Membership characterization for `localStableSet`. -/
@[simp, grind =] theorem mem_localStableSet_iff {f : (M → ℝ) → (M → ℝ)} {x_eq : M → ℝ}
    {P : (M → ℝ) →L[ℝ] (M → ℝ)} {r ρ : ℝ} {x : M → ℝ} :
    x ∈ localStableSet f x_eq P r ρ ↔
      (∃ y : ℝ → (M → ℝ), IsIntegralCurveOn y (fun _ w ↦ f w) (Ici 0) ∧
        y 0 = x ∧ MapsTo y (Ici 0) (closedBall x_eq r) ∧ Tendsto y atTop (𝓝 x_eq)) ∧
      ‖P (x - x_eq)‖ ≤ ρ := Iff.rfl

end NoDec

section Dec

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The spatial Jacobian matrix $D_x g(x_0, \lambda_0)$ of $x \mapsto g(x, \lambda_0)$ at $x_0$
with respect to the standard basis of $M \to \mathbb{R}$. -/
@[expose] noncomputable def spatialJacobian (g : (M → ℝ) → ℝ → (M → ℝ)) (x₀ : M → ℝ)
    (lam₀ : ℝ) : Matrix M M ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M)
    (fderiv ℝ (fun x ↦ g x lam₀) x₀).toLinearMap

/-- Definitional unfolding of `spatialJacobian`. -/
theorem spatialJacobian_def (g : (M → ℝ) → ℝ → (M → ℝ)) (x₀ : M → ℝ) (lam₀ : ℝ) :
    spatialJacobian g x₀ lam₀ = LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M)
      (fderiv ℝ (fun x ↦ g x lam₀) x₀).toLinearMap := rfl

/-- Coordinate entry formula for `spatialJacobian`. -/
@[simp] theorem spatialJacobian_apply (g : (M → ℝ) → ℝ → (M → ℝ)) (x₀ : M → ℝ) (lam₀ : ℝ)
    (i j : M) :
    spatialJacobian g x₀ lam₀ i j = fderiv ℝ (fun x ↦ g x lam₀) x₀ (Pi.single j 1) i := by
  simp [spatialJacobian]

/-- Matrix-vector action of `spatialJacobian` agrees with `fderiv`. -/
theorem spatialJacobian_mulVec (g : (M → ℝ) → ℝ → (M → ℝ)) (x₀ : M → ℝ) (lam₀ : ℝ)
    (u : M → ℝ) :
    spatialJacobian g x₀ lam₀ *ᵥ u = fderiv ℝ (fun x ↦ g x lam₀) x₀ u := by
  change Matrix.mulVecLin (LinearMap.toMatrix' (fderiv ℝ (fun x ↦ g x lam₀) x₀).toLinearMap) u = _
  rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  rfl

/-- Predicate stating that `x_eq` is a hyperbolic equilibrium of `x ↦ g x lam` whose local stable
set on every sufficiently small neighborhood `closedBall x_eq r` is homeomorphic to a
`d`-dimensional closed unit ball. -/
@[expose] def HasHyperbolicStableDim (g : (M → ℝ) → ℝ → (M → ℝ)) (lam : ℝ)
    (x_eq : M → ℝ) (d : ℕ) : Prop :=
  (spatialJacobian g x_eq lam).IsSpectrallyHyperbolic ∧
    ∃ (P : (M → ℝ) →L[ℝ] (M → ℝ)) (r₀ : ℝ),
      IsIdempotentElem P ∧ 0 < r₀ ∧
      Module.finrank ℝ (LinearMap.range P.toLinearMap) = d ∧
      ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ ρ > 0,
        Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ
          localStableSet (fun x ↦ g x lam) x_eq P r ρ)

/-- Definitional unfolding of `HasHyperbolicStableDim`. -/
theorem hasHyperbolicStableDim_def (g : (M → ℝ) → ℝ → (M → ℝ)) (lam : ℝ)
    (x_eq : M → ℝ) (d : ℕ) :
    HasHyperbolicStableDim g lam x_eq d =
      ((spatialJacobian g x_eq lam).IsSpectrallyHyperbolic ∧
        ∃ (P : (M → ℝ) →L[ℝ] (M → ℝ)) (r₀ : ℝ),
          IsIdempotentElem P ∧ 0 < r₀ ∧
          Module.finrank ℝ (LinearMap.range P.toLinearMap) = d ∧
          ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ ρ > 0,
            Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ
              localStableSet (fun x ↦ g x lam) x_eq P r ρ)) := rfl

/-- Characterization of `HasHyperbolicStableDim`. -/
theorem hasHyperbolicStableDim_iff {g : (M → ℝ) → ℝ → (M → ℝ)} {lam : ℝ}
    {x_eq : M → ℝ} {d : ℕ} :
    HasHyperbolicStableDim g lam x_eq d ↔
      (spatialJacobian g x_eq lam).IsSpectrallyHyperbolic ∧
        ∃ (P : (M → ℝ) →L[ℝ] (M → ℝ)) (r₀ : ℝ),
          IsIdempotentElem P ∧ 0 < r₀ ∧
          Module.finrank ℝ (LinearMap.range P.toLinearMap) = d ∧
          ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ ρ > 0,
            Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ
              localStableSet (fun x ↦ g x lam) x_eq P r ρ) := Iff.rfl

end Dec

end Definitions

section LocalStableManifoldDim

private lemma isHurwitzStable_of_forward_exp_decay {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {K α : ℝ} (hK : 0 ≤ K) (hα : 0 < α)
    (hdecay : ∀ t : ℝ, 0 ≤ t → ∀ y : ℝ → (Fin d → ℝ),
      (∀ s, HasDerivAt y (M *ᵥ y s) s) → ‖y t‖ ≤ K * Real.exp (-α * t) * ‖y 0‖) :
    M.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  let u : Fin d → ℝ := fun i ↦ (v i).re
  let w : Fin d → ℝ := fun i ↦ (v i).im
  have hMu : M *ᵥ u = z.re • u - z.im • w := by
    ext i
    simpa [u, w, Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun hmv i)
  have hMw : M *ᵥ w = z.im • u + z.re • w := by
    ext i
    simpa [u, w, Matrix.mulVec, dotProduct, add_comm] using congrArg Complex.im (congrFun hmv i)
  let sol (a b : Fin d → ℝ) : ℝ → Fin d → ℝ := fun t ↦
    Real.exp (z.re * t) • (Real.cos (z.im * t) • a - Real.sin (z.im * t) • b)
  have hsol (a b : Fin d → ℝ) (ha : M *ᵥ a = z.re • a - z.im • b)
      (hb : M *ᵥ b = z.im • a + z.re • b) (s : ℝ) : HasDerivAt (sol a b) (M *ᵥ sol a b s) s := by
    have de := (Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul z.re)
    have dc := (Real.hasDerivAt_cos _).comp s ((hasDerivAt_id s).const_mul z.im)
    have ds := (Real.hasDerivAt_sin _).comp s ((hasDerivAt_id s).const_mul z.im)
    refine (de.smul ((dc.smul_const a).sub (ds.smul_const b))).congr_deriv ?_
    dsimp only [sol]
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, ha, hb]
    ext i
    simp only [Function.comp_def, id_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have huw_pos : 0 < ‖u‖ + ‖w‖ := by
    by_contra hle
    push Not at hle
    have hu0 : u = 0 := norm_eq_zero.1 (le_antisymm (by linarith [norm_nonneg w]) (norm_nonneg u))
    have hw0 : w = 0 := norm_eq_zero.1 (le_antisymm (by linarith [norm_nonneg u]) (norm_nonneg w))
    exact hv (funext fun i ↦ Complex.ext (congrFun hu0 i) (congrFun hw0 i))
  by_contra hge
  push Not at hge
  have hpos : 0 < z.re + α := by linarith
  set t : ℝ := (2 * K) / (z.re + α)
  have ht : 0 ≤ t := div_nonneg (by linarith) hpos.le
  have h1 : ‖sol u w t‖ ≤ K * Real.exp (-α * t) * ‖u‖ := by
    simpa [sol] using hdecay t ht (sol u w) (hsol u w hMu hMw)
  have h2 : ‖sol w (-u) t‖ ≤ K * Real.exp (-α * t) * ‖w‖ := by
    simpa [sol] using hdecay t ht (sol w (-u))
      (hsol w (-u) (by simp [hMw, sub_neg_eq_add, add_comm])
        (by rw [Matrix.mulVec_neg, hMu, smul_neg]; abel))
  have hcomb (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x : Fin d → ℝ)
      (hx : a • sol u w t + b • sol w (-u) t = Real.exp (z.re * t) • x) :
      Real.exp (z.re * t) * ‖x‖ ≤ K * Real.exp (-α * t) * (‖u‖ + ‖w‖) := by
    calc Real.exp (z.re * t) * ‖x‖ = ‖a • sol u w t + b • sol w (-u) t‖ := by
          rw [hx, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ |a| * ‖sol u w t‖ + |b| * ‖sol w (-u) t‖ := by
          simpa only [norm_smul, Real.norm_eq_abs] using
            norm_add_le (a • sol u w t) (b • sol w (-u) t)
      _ ≤ 1 * ‖sol u w t‖ + 1 * ‖sol w (-u) t‖ := by gcongr
      _ ≤ K * Real.exp (-α * t) * (‖u‖ + ‖w‖) := by linarith
  have hnu := hcomb (Real.cos (z.im * t)) (Real.sin (z.im * t))
    (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) u (by
      ext i; simp only [sol, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination Real.exp (z.re * t) * u i * Real.cos_sq_add_sin_sq (z.im * t))
  have hnw := hcomb (-Real.sin (z.im * t)) (Real.cos (z.im * t))
    (by simpa using Real.abs_sin_le_one _) (Real.abs_cos_le_one _) w (by
      ext i; simp only [sol, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination Real.exp (z.re * t) * w i * Real.cos_sq_add_sin_sq (z.im * t))
  have hdiv : Real.exp (z.re * t) ≤ 2 * K * Real.exp (-α * t) :=
    le_of_mul_le_mul_right (by linarith : Real.exp (z.re * t) * (‖u‖ + ‖w‖) ≤
      2 * K * Real.exp (-α * t) * (‖u‖ + ‖w‖)) huw_pos
  have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (α * t)).le
  rw [← Real.exp_add, show z.re * t + α * t = (z.re + α) * t by ring, mul_div_cancel₀ _ hpos.ne',
    mul_assoc, ← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero, mul_one] at hmul
  linarith [Real.add_one_le_exp (2 * K)]

private lemma isHurwitzStable_toMatrix_of_subspace_decay {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {d : ℕ} {T : E →L[ℝ] E} {W : Submodule ℝ E}
    (hW : ∀ x ∈ W, (T : E →ₗ[ℝ] E) x ∈ W) (bW : Module.Basis (Fin d) ℝ W)
    {K α : ℝ} (hK : 0 ≤ K) (hα : 0 < α)
    (hdecay : ∀ t : ℝ, 0 ≤ t → ∀ w : W,
      ‖exp (t • T) (w : E)‖ ≤ K * Real.exp (-α * t) * ‖(w : E)‖) :
    (LinearMap.toMatrix bW bW ((T : E →ₗ[ℝ] E).restrict hW)).IsHurwitzStable := by
  have : FiniteDimensional ℝ W := Module.Finite.of_basis bW
  let M := LinearMap.toMatrix bW bW ((T : E →ₗ[ℝ] E).restrict hW)
  let eW : (Fin d → ℝ) ≃L[ℝ] W := bW.equivFun.symm.toContinuousLinearEquiv
  let C : ℝ := ‖(eW : (Fin d → ℝ) →L[ℝ] W)‖
  let C' : ℝ := ‖(eW.symm : W →L[ℝ] (Fin d → ℝ))‖
  refine isHurwitzStable_of_forward_exp_decay (K := C' * K * C) (α := α) (by positivity) hα
    fun t ht y hy ↦ ?_
  have hT_eW (v : Fin d → ℝ) : T (eW v : E) = (eW (M *ᵥ v) : E) := by
    have hev (w : Fin d → ℝ) : bW.equivFun (eW w) = w := bW.equivFun.apply_symm_apply w
    change ((T : E →ₗ[ℝ] E).restrict hW (eW v) : E) = (eW (M *ᵥ v) : E)
    refine congrArg Subtype.val (bW.equivFun.injective ?_)
    have hrepr := LinearMap.toMatrix_mulVec_repr bW bW ((T : E →ₗ[ℝ] E).restrict hW) (eW v)
    change M *ᵥ bW.equivFun (eW v) = bW.equivFun (((T : E →ₗ[ℝ] E).restrict hW) (eW v)) at hrepr
    rw [hev (M *ᵥ v), ← hrepr, hev v]
  have hx_sol : ODE.IsLinearSol T 0 (fun s ↦ (eW (y s) : E)) := ODE.isLinearSol_iff.mpr fun s ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, ContinuousLinearEquiv.coe_coe, Pi.zero_apply, add_zero, hT_eW] using
      (W.subtypeL.comp (eW : (Fin d → ℝ) →L[ℝ] W)).hasFDerivAt.comp_hasDerivAt s (hy s)
  calc ‖y t‖ ≤ C' * ‖(eW (y t) : E)‖ := by
        change ‖y t‖ ≤ C' * ‖eW (y t)‖
        simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
          ContinuousLinearMap.le_opNorm (eW.symm : W →L[ℝ] (Fin d → ℝ)) (eW (y t))
    _ ≤ C' * (K * Real.exp (-α * t) * ‖(eW (y 0) : E)‖) := by
        rw [show (eW (y t) : E) = exp (t • T) (eW (y 0) : E) by
          simpa only [sub_zero] using ODE.eq_exp_smul_of_isLinearSol_zero hx_sol t 0]
        exact mul_le_mul_of_nonneg_left (hdecay t ht (eW (y 0))) (norm_nonneg _)
    _ ≤ C' * (K * Real.exp (-α * t) * (C * ‖y 0‖)) := by
        gcongr; exact ContinuousLinearMap.le_opNorm (eW : (Fin d → ℝ) →L[ℝ] W) (y 0)
    _ = C' * K * C * Real.exp (-α * t) * ‖y 0‖ := by ring

private lemma finrank_range_eq_countP_re_neg {M : Type*} [Fintype M]
    {A P : (M → ℝ) →L[ℝ] (M → ℝ)} (hP : IsIdempotentElem P) (hAP : Commute A P)
    {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : M → ℝ, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : M → ℝ, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    Module.finrank ℝ (LinearMap.range P.toLinearMap) =
      ((A.toLinearMap.charpoly).map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) := by
  classical
  let S := LinearMap.range P.toLinearMap
  let U := LinearMap.ker P.toLinearMap
  have hP_idem (x : M → ℝ) : P (P x) = P x := by
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun hP.eq x
  have hAP_apply (x : M → ℝ) : A (P x) = P (A x) := by
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun hAP.eq x
  have hcompl : IsCompl S U := by
    refine isCompl_iff.2 ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ ↦ ?_)⟩
    · rintro _ ⟨y, rfl⟩ hxU; change P (P y) = 0 at hxU; rwa [hP_idem] at hxU
    · rw [← add_sub_cancel (P x) x]
      exact Submodule.add_mem_sup ⟨x, rfl⟩
        (show P (x - P x) = 0 by rw [map_sub, hP_idem, sub_self])
  have hS_inv : ∀ x ∈ S, A.toLinearMap x ∈ S := by
    rintro _ ⟨y, rfl⟩; exact ⟨A y, (hAP_apply y).symm⟩
  have hU_inv : ∀ x ∈ U, A.toLinearMap x ∈ U := fun x hx ↦
    show P (A x) = 0 by rw [← hAP_apply, show P x = 0 from hx, map_zero]
  let bS := Module.finBasis ℝ S
  let bU := Module.finBasis ℝ U
  let eSU := Submodule.prodEquivOfIsCompl S U hcompl
  let b := (bS.prod bU).map eSU
  let B₁ := LinearMap.toMatrix bS bS (A.toLinearMap.restrict hS_inv)
  let B₂ := LinearMap.toMatrix bU bU (A.toLinearMap.restrict hU_inv)
  have hmat : LinearMap.toMatrix b b A.toLinearMap = Matrix.fromBlocks B₁ 0 0 B₂ := by
    ext i j
    cases j with
    | inl j =>
      rw [LinearMap.toMatrix_apply, show A.toLinearMap (b (Sum.inl j)) =
        eSU (A.toLinearMap.restrict hS_inv (bS j), 0) by
          simp [b, eSU, Submodule.coe_prodEquivOfIsCompl']]
      cases i <;> simp [b, B₁, Matrix.fromBlocks, LinearMap.toMatrix_apply]
    | inr j =>
      rw [LinearMap.toMatrix_apply, show A.toLinearMap (b (Sum.inr j)) =
        eSU (0, A.toLinearMap.restrict hU_inv (bU j)) by
          simp [b, eSU, Submodule.coe_prodEquivOfIsCompl']]
      cases i <;> simp [b, B₂, Matrix.fromBlocks, LinearMap.toMatrix_apply]
  have hchar : A.toLinearMap.charpoly = B₁.charpoly * B₂.charpoly := by
    rw [← LinearMap.charpoly_toMatrix A.toLinearMap b, hmat, Matrix.charpoly_fromBlocks_zero₁₂]
  have hB₁ : B₁.IsHurwitzStable :=
    isHurwitzStable_toMatrix_of_subspace_decay hS_inv bS K.coe_nonneg (NNReal.coe_pos.2 hα)
      fun t ht w ↦ by
        obtain ⟨y, hy⟩ := w.2
        simpa [show P (w : M → ℝ) = w by rw [← hy]; exact hP_idem y] using hs t ht (w : M → ℝ)
  have hU_neg : ∀ x ∈ U, (-A).toLinearMap x ∈ U := fun x hx ↦ U.neg_mem (hU_inv x hx)
  have hB₂ : (-B₂).IsHurwitzStable := by
    rw [show -B₂ = LinearMap.toMatrix bU bU ((-A).toLinearMap.restrict hU_neg) by
      rw [← map_neg (LinearMap.toMatrix bU bU)]
      exact congrArg (LinearMap.toMatrix bU bU) (LinearMap.ext fun _ ↦ Subtype.ext (by simp))]
    refine isHurwitzStable_toMatrix_of_subspace_decay hU_neg bU K.coe_nonneg (NNReal.coe_pos.2 hα)
      fun t ht w ↦ ?_
    simpa only [show (w : M → ℝ) - P (w : M → ℝ) = w by
      rw [show P (w : M → ℝ) = 0 from w.2, sub_zero],
      smul_neg, neg_smul, mul_neg, neg_mul] using hu (-t) (by linarith) (w : M → ℝ)
  have hmul : (A.toLinearMap.charpoly.map (algebraMap ℝ ℂ)).roots =
      (B₁.charpoly.map (algebraMap ℝ ℂ)).roots +
        (B₂.charpoly.map (algebraMap ℝ ℂ)).roots := by
    rw [hchar, Polynomial.map_mul]
    exact Polynomial.roots_mul (mul_ne_zero ((Matrix.charpoly_monic B₁).map _).ne_zero
      ((Matrix.charpoly_monic B₂).map _).ne_zero)
  have hc1 : (B₁.charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) =
      Module.finrank ℝ S := by
    have hall : ∀ z ∈ (B₁.charpoly.map (algebraMap ℝ ℂ)).roots, z.re < 0 := by
      intro z hz
      rw [Polynomial.mem_roots ((Matrix.charpoly_monic B₁).map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map] at hz
      exact Matrix.isHurwitzStable_iff.mp hB₁ z hz
    rw [Multiset.countP_eq_card.mpr hall]
    have hs1 : (B₁.charpoly.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
    rw [hs1.natDegree_eq_card_roots.symm, (Matrix.charpoly_monic B₁).natDegree_map,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hc2 : (B₂.charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = 0 := by
    rw [Multiset.countP_eq_zero]
    intro z hz hlt
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic B₂).map _).ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map] at hz
    have hz' : Polynomial.aeval z B₂.charpoly = 0 := hz
    have hneg : Polynomial.aeval (-z) (-B₂).charpoly = 0 := by
      rw [Matrix.charpoly_neg, map_mul, Polynomial.aeval_comp, map_neg, Polynomial.aeval_X,
        neg_neg, hz', mul_zero]
    have hlt' := Matrix.isHurwitzStable_iff.mp hB₂ (-z) hneg
    simp only [Complex.neg_re] at hlt'
    linarith
  rw [hmul, Multiset.countP_add, hc1, hc2, add_zero]

/-- Every point `x` in `localStableSet f x_eq P r ρ` admits a forward solution remaining in
`closedBall x_eq r` and converging to `x_eq` as `t → +∞`. -/
theorem tendsto_of_mem_localStableSet {M : Type*} [Fintype M]
    {f : (M → ℝ) → (M → ℝ)} {x_eq : M → ℝ} {P : (M → ℝ) →L[ℝ] (M → ℝ)} {r ρ : ℝ}
    {x : M → ℝ} (hx : x ∈ localStableSet f x_eq P r ρ) :
    ∃ y : ℝ → (M → ℝ), IsIntegralCurveOn y (fun _ w ↦ f w) (Ici 0) ∧
      y 0 = x ∧ MapsTo y (Ici 0) (closedBall x_eq r) ∧ Tendsto y atTop (𝓝 x_eq) :=
  hx.1

/-- **Local stable manifold dimension at a hyperbolic equilibrium**: for a `C¹` vector field `f`
on an open neighborhood `U` of an equilibrium `x_eq` whose Jacobian `G` is spectrally hyperbolic
with `d` eigenvalues having negative real part, there exist a projection `P` of rank `d` and a
radius threshold `r₀ > 0` such that for every `r ∈ Ioo 0 r₀`, there exists `ρ > 0` with
`localStableSet f x_eq P r ρ` homeomorphic to the `d`-dimensional closed unit ball. -/
theorem exists_localStableManifold_dim {M : Type*} [Fintype M] [DecidableEq M]
    {f : (M → ℝ) → (M → ℝ)} {U : Set (M → ℝ)} {x_eq : M → ℝ}
    (hU : IsOpen U) (hx : x_eq ∈ U) (hf : ContDiffOn ℝ 1 f U) (hf0 : f x_eq = 0)
    (hG : (LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M)
      (fderiv ℝ f x_eq).toLinearMap).IsSpectrallyHyperbolic) :
    let d := (((LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M)
      (fderiv ℝ f x_eq).toLinearMap).charpoly.map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ z.re < 0))
    ∃ (P : (M → ℝ) →L[ℝ] (M → ℝ)) (r₀ : ℝ),
      IsIdempotentElem P ∧ 0 < r₀ ∧
      Module.finrank ℝ (LinearMap.range P.toLinearMap) = d ∧
      ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ ρ > 0,
        Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ localStableSet f x_eq P r ρ) := by
  intro d
  let A : (M → ℝ) →L[ℝ] (M → ℝ) := fderiv ℝ f x_eq
  have hchar : A.toLinearMap.charpoly = (LinearMap.toMatrix (Pi.basisFun ℝ M) (Pi.basisFun ℝ M)
      A.toLinearMap).charpoly :=
    (LinearMap.charpoly_toMatrix A.toLinearMap (Pi.basisFun ℝ M)).symm
  have hA_hyp : ∀ z : ℂ, Polynomial.aeval z A.toLinearMap.charpoly = 0 → z.re ≠ 0 := by
    intro z hz
    rw [hchar] at hz
    exact Matrix.isSpectrallyHyperbolic_iff.mp hG z hz
  obtain ⟨P, hP, hAP, K, α, hK, hα, hs, hu⟩ :=
    A.exists_projection_exponential_bounds_of_charpoly hA_hyp
  have hdim : Module.finrank ℝ (LinearMap.range P.toLinearMap) = d := by
    dsimp only [d]
    rw [LinearMap.charpoly_toMatrix (fderiv ℝ f x_eq).toLinearMap (Pi.basisFun ℝ M)]
    exact finrank_range_eq_countP_re_neg hP hAP hα hs hu
  let N : (M → ℝ) → (M → ℝ) := fun z ↦ f (x_eq + z) - f x_eq - A z
  have hN0 : N 0 = 0 := by simp [N]
  have hfAt : ContDiffAt ℝ 1 f x_eq := hf.contDiffAt (hU.mem_nhds hx)
  have hNAt : ContDiffAt ℝ 1 N 0 :=
    (((add_zero x_eq).symm ▸ hfAt).comp 0 (contDiffAt_const.add contDiffAt_id) |>.sub
      contDiffAt_const).sub A.contDiff.contDiffAt
  have hfderivN0 : fderiv ℝ N 0 = 0 := by
    have hf' : HasFDerivAt f A x_eq := (hfAt.differentiableAt one_ne_zero).hasFDerivAt
    have hcomp : HasFDerivAt (fun z ↦ f (x_eq + z)) A 0 :=
      (((add_zero x_eq).symm ▸ hf').comp 0
        ((hasFDerivAt_id (0 : M → ℝ)).const_add x_eq)).congr_fderiv (ContinuousLinearMap.comp_id A)
    exact ((hcomp.sub_const (f x_eq)).sub A.hasFDerivAt).congr_fderiv (sub_self A) |>.fderiv
  let ε : ℝ≥0 := ⟨(α : ℝ) / (8 * (K : ℝ)), by positivity⟩
  have hε_pos : 0 < ε := by
    change (0 : ℝ) < (α : ℝ) / (8 * (K : ℝ))
    have hK' : (0 : ℝ) < K := hK
    have hα' : (0 : ℝ) < α := hα
    positivity
  have hsmall : 2 * K * (ε * 2) < α := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    change 2 * (K : ℝ) * (((α : ℝ) / (8 * (K : ℝ))) * 2) < (α : ℝ)
    have hK' : (0 : ℝ) < K := hK
    have hα' : (0 : ℝ) < α := hα
    field_simp
    linarith
  obtain ⟨t, ht_nhds, hNt⟩ := hNAt.exists_lipschitzOnWith_of_nnNorm_lt ε
    (by simpa [hfderivN0] using hε_pos)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp ht_nhds
  have he_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) =
      Module.finrank ℝ (LinearMap.range P.toLinearMap) := by
    rw [finrank_euclideanSpace_fin, hdim]
  let e_ball : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ
      closedBall (0 : LinearMap.range P.toLinearMap) 1 :=
    TauCeti.closedBallHomeomorphOfFinrankEq he_fin
  have hAN (w : M → ℝ) : A w + N w = f (x_eq + w) := by
    simp only [N, hf0, sub_zero]
    abel
  have hcurve (y : ℝ → (M → ℝ)) :
      IsIntegralCurveOn y (fun _ w ↦ A w + N w) (Ici 0) ↔
        IsIntegralCurveOn (fun t ↦ x_eq + y t) (fun _ w ↦ f w) (Ici 0) := by
    simp only [hAN]
    constructor
    · intro hy t ht
      exact ((hasDerivWithinAt_const t (Ici 0) x_eq).add (hy t ht)).congr_deriv (zero_add _)
    · intro hy t ht
      exact (((hy t ht).sub (hasDerivWithinAt_const t (Ici 0) x_eq)).congr_deriv
        (sub_zero _)).congr (f₁ := y) (fun _ _ ↦ by simp) (by simp)
  refine ⟨P, r₀, hP, hr₀, hdim, fun r ⟨hr_pos, hr_lt⟩ ↦ ?_⟩
  have hN_lip : LipschitzOnWith ε N (closedBall 0 r) :=
    hNt.mono fun z hz ↦
      hr₀_sub (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr_lt))
  obtain ⟨ρ, hρ_pos, ⟨e₀⟩⟩ :=
    A.exists_localStableSetHomeomorph P N r hs hu hN_lip hsmall hN0 hP hAP hr_pos
  have hto_mem (v : closedBall (0 : LinearMap.range P.toLinearMap) 1) :
      ρ • v.1 ∈ {w : LinearMap.range P.toLinearMap | ‖(w : M → ℝ)‖ ≤ ρ} := by
    simp only [mem_ofPred_eq, Submodule.coe_smul, norm_smul, Real.norm_of_nonneg hρ_pos.le]
    exact mul_le_of_le_one_right hρ_pos.le (mem_closedBall_zero_iff.mp v.2)
  have hinv_mem (v : {w : LinearMap.range P.toLinearMap | ‖(w : M → ℝ)‖ ≤ ρ}) :
      ρ⁻¹ • v.1 ∈ closedBall (0 : LinearMap.range P.toLinearMap) 1 := by
    simp only [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
    change ρ⁻¹ * ‖(v.1 : M → ℝ)‖ ≤ 1
    rw [inv_mul_le_iff₀ hρ_pos, mul_one]
    exact v.2
  let e_scale : closedBall (0 : LinearMap.range P.toLinearMap) 1 ≃ₜ
      {v : LinearMap.range P.toLinearMap | ‖(v : M → ℝ)‖ ≤ ρ} :=
    { toFun := fun v ↦ ⟨ρ • v.1, hto_mem v⟩
      invFun := fun v ↦ ⟨ρ⁻¹ • v.1, hinv_mem v⟩
      left_inv := fun v ↦ Subtype.ext (inv_smul_smul₀ hρ_pos.ne' v.1)
      right_inv := fun v ↦ Subtype.ext (smul_inv_smul₀ hρ_pos.ne' v.1)
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.const_smul ρ) hto_mem
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.const_smul ρ⁻¹) hinv_mem }
  have hmaps (y : ℝ → (M → ℝ)) :
      MapsTo y (Ici 0) (closedBall 0 r) ↔
        MapsTo (fun t ↦ x_eq + y t) (Ici 0) (closedBall x_eq r) := by
    simp [MapsTo, dist_eq_norm]
  have htrans_mem (z : {z : M → ℝ | (∃ y : ℝ → (M → ℝ),
      IsIntegralCurveOn y (fun _ w ↦ A w + N w) (Ici 0) ∧
        y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ}) :
      x_eq + z.1 ∈ localStableSet f x_eq P r ρ := by
    rcases z.2 with ⟨⟨y, hy, hy0, hym⟩, hzP⟩
    have hten : Tendsto y atTop (𝓝 0) :=
      ContinuousLinearMap.tendsto_of_isIntegralCurveOn_mapsTo_closedBall
        hs hu hN_lip hsmall hN0 hP hAP hy hym
    refine ⟨⟨fun t ↦ x_eq + y t, (hcurve y).mp hy, by simp [hy0], (hmaps y).mp hym, ?_⟩, ?_⟩
    · simpa using tendsto_const_nhds.add hten
    · simpa using hzP
  have hinv_trans_mem (x : localStableSet f x_eq P r ρ) :
      x.1 - x_eq ∈ {z : M → ℝ | (∃ y : ℝ → (M → ℝ),
        IsIntegralCurveOn y (fun _ w ↦ A w + N w) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} := by
    rcases x.2 with ⟨⟨y, hy, hy0, hym, _⟩, hxP⟩
    refine ⟨⟨fun t ↦ y t - x_eq, ?_, by simp [hy0], ?_⟩, hxP⟩
    · rw [hcurve]
      simpa using hy
    · rw [hmaps]
      simpa using hym
  let e_trans : {z : M → ℝ | (∃ y : ℝ → (M → ℝ), IsIntegralCurveOn y (fun _ w ↦ A w + N w) (Ici 0) ∧
      y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} ≃ₜ
      localStableSet f x_eq P r ρ :=
    { toFun := fun z ↦ ⟨x_eq + z.1, htrans_mem z⟩
      invFun := fun x ↦ ⟨x.1 - x_eq, hinv_trans_mem x⟩
      left_inv := fun z ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp)
      continuous_toFun := (continuous_const.add continuous_subtype_val).subtype_mk htrans_mem
      continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk hinv_trans_mem }
  exact ⟨ρ, hρ_pos, ⟨e_ball.trans (e_scale.trans (e₀.trans e_trans))⟩⟩

end LocalStableManifoldDim

end Papers.arxiv_2209_14705
