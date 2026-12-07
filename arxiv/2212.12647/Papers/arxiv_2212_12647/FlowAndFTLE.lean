module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai Ming Chau, Shingyu Leung, "Within-Cluster
   Variability Exponent for Identifying Coherent Structures in Dynamical Systems", arXiv:2212.12647
   (v1), https://arxiv.org/abs/2212.12647. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Analysis.ODE.NonautonomousFlow

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Flow Maps, Cauchy–Green Tensors, and the Finite-Time Lyapunov Exponent

Formalization of the ray-tracing ODE flow map, deformation gradient, Cauchy–Green deformation
tensor, leading-order infinitesimal perturbation norm, eigenvector attainment of maximum
stretching, the finite-time Lyapunov exponent (FTLE), and the intermediate-trajectory blindness and
horizon-sensitivity properties from Sections 1 and 2 of Chau and Leung,
*Within-Cluster Variability Exponent for Identifying Coherent Structures in Dynamical Systems*
(`arXiv:2212.12647v1`, `chaleu22_NonFormat.tex`).

## Main declarations

- **Flow maps (, Section 2)**:
  `flowMap`, `flowMap_init`, `hasDerivAt_flowMap`, `hasDerivWithinAt_flowMap`,
  `flowMap_comp`, `flowMap_inv`, `contDiff_flowMap`, `contDiff_one_flowMap`,
  `norm_fderiv_flowMap_le`, `flowMapGlobal`, `flowMapGlobal_init`,
  `flowMapGlobal_eq_flowMap`, `hasDerivAt_flowMapGlobal`, `flowMapGlobal_comp`,
  `flowMapGlobal_inv`, `contDiff_flowMapGlobal`, `norm_fderiv_flowMapGlobal_le`.
- **Deformation matrix, Cauchy–Green tensor, and infinitesimal stretching**:
  `flowDeformationMatrix`, `cauchyGreenTensor`, `isSymm_cauchyGreenTensor`,
  `posSemidef_cauchyGreenTensor`, `isUnit_flowDeformationMatrix`,
  `posDef_cauchyGreenTensor`, `eigenvalues₀_zero_cauchyGreenTensor_pos`,
  `flowMap_isLittleO_nhds_zero`, `flowDeformationMatrix_isLittleO_nhds_zero`,
  `exists_norm_flowMap_taylor_le`, `exists_norm_flowDeformationMatrix_taylor_le`,
  `flowDeformationMatrix_isBigO_sq`,
  `norm_flowDeformationMatrix_toEuclideanLin_eq_sqrt_inner`,
  `norm_flowDeformationMatrix_toEuclideanLin_le_sqrt_eigenvalues₀`,
  `exists_unit_eigenvector_cauchyGreenTensor`.
- **Finite-Time Lyapunov Exponent**:
  `ftleFlow`, `ftleFlow_eq_div_mul_log`, `ftleFlow_init`,
  `sqrt_eigenvalues₀_zero_eq_exp_ftleFlow`,
  `norm_flowDeformationMatrix_toEuclideanLin_le_exp_ftleFlow`,
  `exists_unit_eigenvector_exp_ftleFlow`, `ftleFlow_le_of_lipschitz`.
- **Intermediate-trajectory blindness and horizon sensitivity**:
  `flowDeformationMatrix_eq_of_terminal_eventuallyEq`,
  `cauchyGreenTensor_eq_of_terminal_eventuallyEq`, `ftleFlow_eq_of_terminal_eqOn`,
  `ftle_intermediate_blindness_witness`.

## Source correspondence

Corresponds to `chaleu22_NonFormat.tex`:
- Section 1 (, lines 76–103), equation :
  `flowMap`, `flowMapGlobal`, `hasDerivAt_flowMap`, `hasDerivAt_flowMapGlobal`.
- Section 2 (, lines 105–130), perturbation expansion and Cauchy–Green
  tensor `\Delta^T_0(x)`: `flowDeformationMatrix`, `cauchyGreenTensor`,
  `flowDeformationMatrix_isLittleO_nhds_zero`, `flowDeformationMatrix_isBigO_sq`,
  `norm_flowDeformationMatrix_toEuclideanLin_eq_sqrt_inner`,
  `norm_flowDeformationMatrix_toEuclideanLin_le_sqrt_eigenvalues₀`,
  `exists_unit_eigenvector_cauchyGreenTensor`.
- Equation  (line 123): `ftleFlow`, `ftleFlow_eq_div_mul_log`,
  `sqrt_eigenvalues₀_zero_eq_exp_ftleFlow`, `exists_unit_eigenvector_exp_ftleFlow`,
  `ftleFlow_le_of_lipschitz`.
- Figure  and trajectory-blindness / time-period sensitivity discussion (lines
  86–96, 129): `ftleFlow_eq_of_terminal_eqOn`, `ftle_intermediate_blindness_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_12647

open Filter Function Metric Real Set Topology
open scoped ContDiff InnerProductSpace Matrix RealInnerProductSpace

/-! ### 1. Ray-Tracing ODE Flow Maps -/

section FlowMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical nonautonomous flow map `\Phi_{t_0}^t(x_0)` on `[a, b]` solving the ray-tracing ODE
`\dot{x}(t) = u(t, x(t))` with `x(t_0) = x_0`. -/
@[expose] noncomputable def flowMap (u : ℝ → E → E) (a b t₀ : ℝ) (x₀ : E) (t : ℝ) : E :=
  ODE.nonautFlow u a b t₀ x₀ t

/-- Unfolded definition of `flowMap`. -/
theorem flowMap_def (u : ℝ → E → E) (a b t₀ : ℝ) (x₀ : E) :
    flowMap u a b t₀ x₀ = ODE.nonautFlow u a b t₀ x₀ := rfl

@[simp, grind =]
theorem flowMap_apply (u : ℝ → E → E) (a b t₀ : ℝ) (x₀ : E) (t : ℝ) :
    flowMap u a b t₀ x₀ t = ODE.nonautFlow u a b t₀ x₀ t := rfl

/-- Initial condition `flowMap u a b t₀ x₀ t₀ = x₀` for `t₀ ∈ [a, b]`. -/
theorem flowMap_init (u : ℝ → E → E) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : E) :
    flowMap u a b t₀ x₀ t₀ = x₀ :=
  ODE.nonautFlow_init u ht₀ x₀

/-- Continuity of `t ↦ flowMap u a b t₀ x₀ t` on `[a, b]`. -/
theorem continuousOn_flowMap [CompleteSpace E] {u : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) (x₀ : E) :
    ContinuousOn (flowMap u a b t₀ x₀) (Icc a b) :=
  ODE.continuousOn_nonautFlow ht₀ hu_cont hu_lip x₀

/-- Picard integral equation satisfied by `flowMap` on `[a, b]`. -/
theorem flowMap_eq_integral [CompleteSpace E] {u : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) (x₀ : E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    flowMap u a b t₀ x₀ t = x₀ + ∫ s in t₀..t, u s (flowMap u a b t₀ x₀ s) :=
  ODE.nonautFlow_eq_integral ht₀ hu_cont hu_lip x₀ ht

/-- Within-interval time derivative of `flowMap` on `[a, b]`. -/
theorem hasDerivWithinAt_flowMap [CompleteSpace E] {u : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) (x₀ : E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (flowMap u a b t₀ x₀) (u t (flowMap u a b t₀ x₀ t)) (Icc a b) t :=
  ODE.hasDerivWithinAt_nonautFlow ht₀ hu_cont hu_lip x₀ ht

/-- Interior time derivative of `flowMap` on `(a, b)`, solving `\dot{x}(t) = u(t, x(t))`. -/
theorem hasDerivAt_flowMap [CompleteSpace E] {u : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) (x₀ : E)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (flowMap u a b t₀ x₀) (u t (flowMap u a b t₀ x₀ t)) t :=
  ODE.hasDerivAt_nonautFlow ht₀ hu_cont hu_lip x₀ ht

/-- Grönwall uniqueness of solutions to `\dot{x}(t) = u(t, x(t))` on `[a, b]`. -/
theorem eq_flowMap_of_hasDerivAt [CompleteSpace E] {u : ℝ → E → E} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) {x₀ : E} {γ : ℝ → E}
    (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_init : γ t₀ = x₀)
    (hγ_deriv : ∀ t ∈ Ioo a b, HasDerivAt γ (u t (γ t)) t) :
    EqOn γ (flowMap u a b t₀ x₀) (Icc a b) :=
  ODE.eq_nonautFlow_of_hasDerivAt ht₀ hu_cont hu_lip hγ_cont hγ_init hγ_deriv

/-- Flow cocycle composition law: `flowMap u a b s (flowMap u a b t₀ x₀ s) t =
flowMap u a b t₀ x₀ t` for `t₀, s, t ∈ [a, b]`. -/
theorem flowMap_comp [CompleteSpace E] {u : ℝ → E → E} {a b K t₀ s t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) (x₀ : E) :
    flowMap u a b s (flowMap u a b t₀ x₀ s) t = flowMap u a b t₀ x₀ t :=
  ODE.nonautFlow_comp ht₀ hs ht hu_cont hu_lip x₀

/-- Inverse flow law: `flowMap u a b s (flowMap u a b t₀ x₀ s) t₀ = x₀` for `t₀, s ∈ [a, b]`. -/
theorem flowMap_inv [CompleteSpace E] {u : ℝ → E → E} {a b K t₀ s : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hs : s ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) (x₀ : E) :
    flowMap u a b s (flowMap u a b t₀ x₀ s) t₀ = x₀ :=
  ODE.nonautFlow_inv ht₀ hs hu_cont hu_lip x₀

/-- `C^(n+1)` smooth dependence of `x ↦ flowMap u a b t₀ x t` on initial condition. -/
theorem contDiff_flowMap [CompleteSpace E] {n : ℕ∞} {u : ℝ → E → E} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ (n + 1) (u τ))
    (hu_iter : ∀ k : ℕ, (k : ℕ∞) ≤ n + 1 →
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (u p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) :
    ContDiff ℝ (n + 1) (fun x : E ↦ flowMap u a b t₀ x t) :=
  ODE.contDiff_nonautFlow ht₀ ht hu_smooth hu_iter hu_lip

/-- `C^1` smooth dependence of `x ↦ flowMap u a b t₀ x t` from spatial differentiability and
joint continuity of `u` and `fderiv ℝ (u τ) x` on `[a, b] × univ`. -/
theorem contDiff_one_flowMap [CompleteSpace E] {u : ℝ → E → E} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖)
    (hu_diff : ∀ τ ∈ Icc a b, Differentiable ℝ (u τ))
    (hu_fderiv : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (u p.1) p.2) (Icc a b ×ˢ univ)) :
    ContDiff ℝ 1 (fun x : E ↦ flowMap u a b t₀ x t) := by
  have hu_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ ((0 : ℕ∞) + 1) (u τ) := fun τ hτ ↦ by
    rw [show ((0 : ℕ∞) : ℕ∞ω) + 1 = 1 by norm_num, contDiff_one_iff_fderiv]
    refine ⟨hu_diff τ hτ, hu_fderiv.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨hτ, mem_univ y⟩⟩
  have hu_iter : ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (u p.1) p.2) (Icc a b ×ˢ univ) := by
    intro k hk
    rw [zero_add] at hk
    have hk1 : k ≤ 1 := by exact_mod_cast hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
    · have hfun : (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (u p.1) p.2) =
          (continuousMultilinearCurryFin0 ℝ E E).symm ∘ uncurry u := by
        ext p v
        simp [continuousMultilinearCurryFin0_symm_apply, uncurry]
      rw [hfun]
      exact (continuousMultilinearCurryFin0 ℝ E E).symm.continuous.comp_continuousOn hu_cont
    · have hfun : (fun p : ℝ × E ↦ iteratedFDeriv ℝ 1 (u p.1) p.2) =
          (continuousMultilinearCurryFin1 ℝ E E).symm ∘
            (fun p : ℝ × E ↦ fderiv ℝ (u p.1) p.2) := by
        ext p v
        simp [continuousMultilinearCurryFin1_symm_apply]
      rw [hfun]
      exact (continuousMultilinearCurryFin1 ℝ E E).symm.continuous.comp_continuousOn hu_fderiv
  simpa using contDiff_flowMap (n := 0) ht₀ ht hu_smooth hu_iter hu_lip

/-- Exponential Grönwall bound on the spatial Fréchet derivative of `flowMap`. -/
theorem norm_fderiv_flowMap_le [CompleteSpace E] {u : ℝ → E → E} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) (x : E) :
    ‖fderiv ℝ (fun y : E ↦ flowMap u a b t₀ y t) x‖ ≤ Real.exp (K * |t - t₀|) :=
  ODE.norm_fderiv_nonautFlow_le ht₀ ht hu_cont hu_lip x

/-- Global-in-time nonautonomous flow map `\Phi_{t_0}^t(x_0)` on `ℝ`. -/
@[expose] noncomputable def flowMapGlobal (u : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (t : ℝ) : E :=
  ODE.nonautFlowGlobal u t₀ x₀ t

/-- Unfolded definition of `flowMapGlobal`. -/
theorem flowMapGlobal_def (u : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    flowMapGlobal u t₀ x₀ t = ODE.nonautFlowGlobal u t₀ x₀ t := rfl

@[simp, grind =]
theorem flowMapGlobal_apply (u : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    flowMapGlobal u t₀ x₀ t = ODE.nonautFlowGlobal u t₀ x₀ t := rfl

/-- Initial condition `flowMapGlobal u t₀ x₀ t₀ = x₀`. -/
theorem flowMapGlobal_init (u : ℝ → E → E) (t₀ : ℝ) (x₀ : E) :
    flowMapGlobal u t₀ x₀ t₀ = x₀ :=
  ODE.nonautFlowGlobal_init u t₀ x₀

/-- Agreement of `flowMapGlobal` with `flowMap` on any compact interval `[a, b]`
containing `t₀` and `t`. -/
theorem flowMapGlobal_eq_flowMap [CompleteSpace E] {u : ℝ → E → E} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) (x₀ : E) :
    flowMapGlobal u t₀ x₀ t = flowMap u a b t₀ x₀ t :=
  ODE.nonautFlowGlobal_eq_nonautFlow ht₀ ht hu_cont hu_lip x₀

/-- Global ODE derivative identity `(d/dt) flowMapGlobal u t₀ x₀ t = u t (flowMapGlobal u t₀ x₀ t)`.
-/
theorem hasDerivAt_flowMapGlobal [CompleteSpace E] {u : ℝ → E → E} {K : ℝ}
    (hu_cont : Continuous (uncurry u))
    (hu_lip : ∀ τ : ℝ, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    HasDerivAt (flowMapGlobal u t₀ x₀) (u t (flowMapGlobal u t₀ x₀ t)) t :=
  ODE.hasDerivAt_nonautFlowGlobal hu_cont hu_lip t₀ x₀ t

/-- Global uniqueness on `ℝ` for `flowMapGlobal`. -/
theorem eq_flowMapGlobal_of_hasDerivAt [CompleteSpace E] {u : ℝ → E → E} {K : ℝ}
    (hu_cont : Continuous (uncurry u))
    (hu_lip : ∀ τ : ℝ, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) {t₀ : ℝ} {x₀ : E} {γ : ℝ → E}
    (hγ_init : γ t₀ = x₀) (hγ_deriv : ∀ t : ℝ, HasDerivAt γ (u t (γ t)) t) (t : ℝ) :
    γ t = flowMapGlobal u t₀ x₀ t :=
  ODE.eq_nonautFlowGlobal_of_hasDerivAt hu_cont hu_lip hγ_init hγ_deriv t

/-- Global cocycle composition law for `flowMapGlobal`. -/
theorem flowMapGlobal_comp [CompleteSpace E] {u : ℝ → E → E} {K : ℝ}
    (hu_cont : Continuous (uncurry u))
    (hu_lip : ∀ τ : ℝ, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) (t₀ s t : ℝ) (x₀ : E) :
    flowMapGlobal u s (flowMapGlobal u t₀ x₀ s) t = flowMapGlobal u t₀ x₀ t := by
  let a := min (min t₀ s) t
  let b := max (max t₀ s) t
  have ht₀ : t₀ ∈ Icc a b := ⟨(min_le_left _ _).trans (min_le_left _ _),
    (le_max_left _ _).trans (le_max_left _ _)⟩
  have hs : s ∈ Icc a b := ⟨(min_le_left _ _).trans (min_le_right _ _),
    (le_max_right _ _).trans (le_max_left _ _)⟩
  have ht : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  rw [flowMapGlobal_eq_flowMap ht₀ hs hu_cont.continuousOn (fun τ _ ↦ hu_lip τ),
    flowMapGlobal_eq_flowMap hs ht hu_cont.continuousOn (fun τ _ ↦ hu_lip τ),
    flowMapGlobal_eq_flowMap ht₀ ht hu_cont.continuousOn (fun τ _ ↦ hu_lip τ)]
  exact flowMap_comp ht₀ hs ht hu_cont.continuousOn (fun τ _ ↦ hu_lip τ) x₀

/-- Global inverse flow law for `flowMapGlobal`. -/
theorem flowMapGlobal_inv [CompleteSpace E] {u : ℝ → E → E} {K : ℝ}
    (hu_cont : Continuous (uncurry u))
    (hu_lip : ∀ τ : ℝ, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) (t₀ s : ℝ) (x₀ : E) :
    flowMapGlobal u s (flowMapGlobal u t₀ x₀ s) t₀ = x₀ := by
  rw [flowMapGlobal_comp hu_cont hu_lip t₀ s t₀ x₀, flowMapGlobal_init]

/-- `C^(n+1)` smooth dependence of `x ↦ flowMapGlobal u t₀ x t` on initial condition. -/
theorem contDiff_flowMapGlobal [CompleteSpace E] {n : ℕ∞} {u : ℝ → E → E} {K : ℝ}
    (hu_smooth : ∀ τ : ℝ, ContDiff ℝ (n + 1) (u τ))
    (hu_iter : ∀ k : ℕ, (k : ℕ∞) ≤ n + 1 →
      Continuous (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (u p.1) p.2))
    (hu_lip : ∀ τ : ℝ, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) (t₀ t : ℝ) :
    ContDiff ℝ (n + 1) (fun x : E ↦ flowMapGlobal u t₀ x t) := by
  have hu_cont : Continuous (uncurry u) := by
    have hfun : uncurry u = (continuousMultilinearCurryFin0 ℝ E E) ∘
        (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (u p.1) p.2) := by
      ext p
      simp [uncurry, continuousMultilinearCurryFin0_apply]
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ E E).continuous.comp (hu_iter 0 (by simp))
  have heq : (fun x : E ↦ flowMapGlobal u t₀ x t) =
      fun x : E ↦ flowMap u (min t₀ t) (max t₀ t) t₀ x t := by
    funext x
    exact flowMapGlobal_eq_flowMap ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩ hu_cont.continuousOn (fun τ _ ↦ hu_lip τ) x
  rw [heq]
  exact contDiff_flowMap ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    (fun τ _ ↦ hu_smooth τ) (fun k hk ↦ (hu_iter k hk).continuousOn) (fun τ _ ↦ hu_lip τ)

/-- Exponential Grönwall bound on the spatial Fréchet derivative of `flowMapGlobal`. -/
theorem norm_fderiv_flowMapGlobal_le [CompleteSpace E] {u : ℝ → E → E} {K : ℝ}
    (hu_cont : Continuous (uncurry u))
    (hu_lip : ∀ τ : ℝ, ∀ x y, ‖u τ x - u τ y‖ ≤ K * ‖x - y‖) (t₀ t : ℝ) (x : E) :
    ‖fderiv ℝ (fun y : E ↦ flowMapGlobal u t₀ y t) x‖ ≤ Real.exp (K * |t - t₀|) := by
  have heq : (fun y : E ↦ flowMapGlobal u t₀ y t) =
      fun y : E ↦ flowMap u (min t₀ t) (max t₀ t) t₀ y t := by
    funext y
    exact flowMapGlobal_eq_flowMap ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩ hu_cont.continuousOn (fun τ _ ↦ hu_lip τ) y
  rw [heq]
  exact norm_fderiv_flowMap_le ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩ hu_cont.continuousOn (fun τ _ ↦ hu_lip τ) x

end FlowMap

/-! ### 2. Deformation Matrix, Cauchy–Green Tensor, Taylor Bounds, and Max Stretching -/

section DeformationAndCauchyGreen

/-- Matrix representation `\nabla \Phi_{t_0}^t(x)` of the spatial Jacobian of `flowMap` on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def flowDeformationMatrix {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.deformationMatrix (fun y ↦ flowMap u a b t₀ y t) x

/-- Unfolded definition of `flowDeformationMatrix`. -/
theorem flowDeformationMatrix_def {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    flowDeformationMatrix u a b t₀ t x =
      Matrix.deformationMatrix (fun y ↦ flowMap u a b t₀ y t) x := rfl

@[simp, grind =]
theorem flowDeformationMatrix_toEuclideanLin {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    (flowDeformationMatrix u a b t₀ t x).toEuclideanLin v =
      fderiv ℝ (fun y ↦ flowMap u a b t₀ y t) x v := by
  rw [flowDeformationMatrix_def, Matrix.deformationMatrix_mulVec]

/-- At initial time `t₀ ∈ [a, b]`, the deformation matrix is the identity matrix `1`. -/
theorem flowDeformationMatrix_init {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x : EuclideanSpace ℝ (Fin d)) :
    flowDeformationMatrix u a b t₀ t₀ x = 1 := by
  have hid : (fun y ↦ flowMap u a b t₀ y t₀) = id := by
    funext y
    exact flowMap_init u ht₀ y
  rw [flowDeformationMatrix_def, hid, Matrix.deformationMatrix_id]

/-- Right Cauchy–Green deformation tensor `\Delta^t_{t_0}(x) =
[\nabla \Phi_{t_0}^t(x)]^\top \nabla \Phi_{t_0}^t(x)`. -/
@[expose] noncomputable def cauchyGreenTensor {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.rightCauchyGreen (flowDeformationMatrix u a b t₀ t x)

/-- Unfolded definition of `cauchyGreenTensor`. -/
theorem cauchyGreenTensor_def {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cauchyGreenTensor u a b t₀ t x =
      Matrix.rightCauchyGreen (flowDeformationMatrix u a b t₀ t x) := rfl

@[simp, grind =]
theorem cauchyGreenTensor_apply {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    cauchyGreenTensor u a b t₀ t x i j =
      ∑ k : Fin d, flowDeformationMatrix u a b t₀ t x k i *
        flowDeformationMatrix u a b t₀ t x k j := by
  rw [cauchyGreenTensor_def, Matrix.rightCauchyGreen_apply]

/-- At initial time `t₀ ∈ [a, b]`, the Cauchy–Green deformation tensor is `1`. -/
theorem cauchyGreenTensor_init {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x : EuclideanSpace ℝ (Fin d)) :
    cauchyGreenTensor u a b t₀ t₀ x = 1 := by
  rw [cauchyGreenTensor_def, flowDeformationMatrix_init u ht₀ x, Matrix.rightCauchyGreen_one]

/-- The Cauchy–Green deformation tensor is symmetric. -/
theorem isSymm_cauchyGreenTensor {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (cauchyGreenTensor u a b t₀ t x).IsSymm :=
  Matrix.isSymm_rightCauchyGreen (flowDeformationMatrix u a b t₀ t x)

/-- The Cauchy–Green deformation tensor is positive semidefinite. -/
theorem posSemidef_cauchyGreenTensor {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (cauchyGreenTensor u a b t₀ t x).PosSemidef :=
  Matrix.posSemidef_rightCauchyGreen (flowDeformationMatrix u a b t₀ t x)

/-- Automatic invertibility of the flow deformation matrix via the chain rule applied to
`\Phi_t^{t_0} \circ \Phi_{t_0}^t = \mathrm{id}` when `u` is continuous, spatially Lipschitz, and
spatially `C^1` on `[a, b]`. -/
theorem isUnit_flowDeformationMatrix {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ y z, ‖u τ y - u τ z‖ ≤ K * ‖y - z‖)
    (hu_diff : ∀ τ ∈ Icc a b, Differentiable ℝ (u τ))
    (hu_fderiv : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (u p.1) p.2) (Icc a b ×ˢ univ))
    (x : EuclideanSpace ℝ (Fin d)) :
    IsUnit (flowDeformationMatrix u a b t₀ t x) := by
  let Φ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ flowMap u a b t₀ y t
  let Φ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ flowMap u a b t z t₀
  have hΦ₁_diff : Differentiable ℝ Φ₁ :=
    (contDiff_one_flowMap ht₀ ht hu_cont hu_lip hu_diff hu_fderiv).differentiable one_ne_zero
  have hΦ₂_diff : Differentiable ℝ Φ₂ :=
    (contDiff_one_flowMap ht ht₀ hu_cont hu_lip hu_diff hu_fderiv).differentiable one_ne_zero
  have h21 : Φ₂ ∘ Φ₁ = id := by
    funext y
    exact flowMap_inv ht₀ ht hu_cont hu_lip y
  have h12 : Φ₁ ∘ Φ₂ = id := by
    funext z
    exact flowMap_inv ht ht₀ hu_cont hu_lip z
  have hleft : Matrix.deformationMatrix Φ₂ (Φ₁ x) * flowDeformationMatrix u a b t₀ t x = 1 := by
    rw [flowDeformationMatrix_def,
      ← Matrix.deformationMatrix_comp (hΦ₂_diff (Φ₁ x)) (hΦ₁_diff x), h21,
      Matrix.deformationMatrix_id]
  have hright : flowDeformationMatrix u a b t₀ t x * Matrix.deformationMatrix Φ₂ (Φ₁ x) = 1 := by
    have hcomp := Matrix.deformationMatrix_comp (χ₁ := Φ₁) (χ₂ := Φ₂) (X := Φ₁ x)
      (hΦ₁_diff (Φ₂ (Φ₁ x))) (hΦ₂_diff (Φ₁ x))
    have hx : Φ₂ (Φ₁ x) = x := flowMap_inv ht₀ ht hu_cont hu_lip x
    rw [h12, Matrix.deformationMatrix_id, hx] at hcomp
    exact hcomp.symm
  exact ⟨⟨flowDeformationMatrix u a b t₀ t x, Matrix.deformationMatrix Φ₂ (Φ₁ x),
    hright, hleft⟩, rfl⟩

/-- Automatic positive definiteness of `cauchyGreenTensor` for continuous, spatially
Lipschitz, spatially `C^1` velocity fields `u` on `[a, b]`. -/
theorem posDef_cauchyGreenTensor {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ y z, ‖u τ y - u τ z‖ ≤ K * ‖y - z‖)
    (hu_diff : ∀ τ ∈ Icc a b, Differentiable ℝ (u τ))
    (hu_fderiv : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (u p.1) p.2) (Icc a b ×ˢ univ))
    (x : EuclideanSpace ℝ (Fin d)) :
    (cauchyGreenTensor u a b t₀ t x).PosDef :=
  Matrix.posDef_rightCauchyGreen_of_isUnit
    (isUnit_flowDeformationMatrix ht₀ ht hu_cont hu_lip hu_diff hu_fderiv x)

/-- Strictly positive largest eigenvalue `\lambda_{\max}(\Delta^t_{t_0}(x)) > 0` in nonempty
dimension `[NeZero d]` for continuous, spatially Lipschitz, spatially `C^1` velocity fields. -/
theorem eigenvalues₀_zero_cauchyGreenTensor_pos {d : ℕ} [NeZero d]
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ y z, ‖u τ y - u τ z‖ ≤ K * ‖y - z‖)
    (hu_diff : ∀ τ ∈ Icc a b, Differentiable ℝ (u τ))
    (hu_fderiv : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (u p.1) p.2) (Icc a b ×ˢ univ))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < (posSemidef_cauchyGreenTensor u a b t₀ t x).isHermitian.eigenvalues₀
      ⟨0, Fintype.card_pos⟩ := by
  have hpd := posDef_cauchyGreenTensor ht₀ ht hu_cont hu_lip hu_diff hu_fderiv x
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  rw [← hpd.isHermitian.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩]
  exact hpd.eigenvalues_pos (e ⟨0, Fintype.card_pos⟩)

/-- First-order infinitesimal perturbation Taylor expansion in an arbitrary real Banach space:
`\Phi_{t_0}^t(x + \delta) - \Phi_{t_0}^t(x) - D_x \Phi_{t_0}^t(x) \delta = o(\delta)` as
`\delta \to 0`. -/
theorem flowMap_isLittleO_nhds_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : ℝ → E → E} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ y z, ‖u τ y - u τ z‖ ≤ K * ‖y - z‖)
    (hu_diff : ∀ τ ∈ Icc a b, Differentiable ℝ (u τ))
    (hu_fderiv : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (u p.1) p.2) (Icc a b ×ˢ univ))
    (x : E) :
    (fun δ : E ↦ flowMap u a b t₀ (x + δ) t - flowMap u a b t₀ x t -
      fderiv ℝ (fun y ↦ flowMap u a b t₀ y t) x δ) =o[𝓝 0] id := by
  have hdiff : DifferentiableAt ℝ (fun y ↦ flowMap u a b t₀ y t) x :=
    ((contDiff_one_flowMap ht₀ ht hu_cont hu_lip hu_diff hu_fderiv).differentiable
      one_ne_zero) x
  exact hasFDerivAt_iff_isLittleO_nhds_zero.mp hdiff.hasFDerivAt

/-- First-order infinitesimal perturbation Taylor expansion in `EuclideanSpace ℝ (Fin d)` using
`flowDeformationMatrix`. -/
theorem flowDeformationMatrix_isLittleO_nhds_zero {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ y z, ‖u τ y - u τ z‖ ≤ K * ‖y - z‖)
    (hu_diff : ∀ τ ∈ Icc a b, Differentiable ℝ (u τ))
    (hu_fderiv : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (u p.1) p.2) (Icc a b ×ˢ univ))
    (x : EuclideanSpace ℝ (Fin d)) :
    (fun δ : EuclideanSpace ℝ (Fin d) ↦ flowMap u a b t₀ (x + δ) t - flowMap u a b t₀ x t -
      (flowDeformationMatrix u a b t₀ t x).toEuclideanLin δ) =o[𝓝 0] id := by
  simpa only [flowDeformationMatrix_toEuclideanLin] using
    flowMap_isLittleO_nhds_zero ht₀ ht hu_cont hu_lip hu_diff hu_fderiv x

private lemma norm_sub_fderiv_taylor_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → E} (hΦ : ContDiff ℝ 2 Φ) (x : E) :
    ∃ r > 0, ∃ C ≥ 0, ∀ δ : E, ‖δ‖ < r →
      ‖Φ (x + δ) - Φ x - fderiv ℝ Φ x δ‖ ≤ C * ‖δ‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ Φ) := by
    have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) Φ := by
      simpa only [one_add_one_eq_two] using hΦ
    exact (contDiff_succ_iff_fderiv.mp h2).2.2
  have hcont : Continuous (fderiv ℝ (fderiv ℝ Φ)) := h1.continuous_fderiv one_ne_zero
  have hdiff1 : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hdiff2 : Differentiable ℝ (fderiv ℝ Φ) := h1.differentiable one_ne_zero
  set M : ℝ := ‖fderiv ℝ (fderiv ℝ Φ) x‖ + 1
  have hM : 0 ≤ M := by positivity
  have hmem : {z : E | ‖fderiv ℝ (fderiv ℝ Φ) z‖ < M} ∈ 𝓝 x :=
    (isOpen_lt hcont.norm continuous_const).mem_nhds (by simp [M])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨r, hr, M, hM, fun δ hδ ↦ ?_⟩
  let ψ : E → E := fun z ↦ Φ z - fderiv ℝ Φ x z
  have hψ_diff : ∀ z ∈ Metric.closedBall x ‖δ‖, DifferentiableAt ℝ ψ z := fun z _ ↦
    (hdiff1 z).sub (fderiv ℝ Φ x).differentiableAt
  have hsub : Metric.closedBall x ‖δ‖ ⊆ Metric.ball x r := fun z hz ↦
    (Metric.mem_closedBall.mp hz).trans_lt hδ
  have hψ_fderiv : ∀ z ∈ Metric.closedBall x ‖δ‖, ‖fderiv ℝ ψ z‖ ≤ M * ‖δ‖ := fun z hz ↦ by
    have hfd : fderiv ℝ ψ z = fderiv ℝ Φ z - fderiv ℝ Φ x :=
      ((hdiff1 z).hasFDerivAt.sub (fderiv ℝ Φ x).hasFDerivAt).fderiv
    rw [hfd]
    have hbound : ∀ w ∈ Metric.ball x r, ‖fderiv ℝ (fderiv ℝ Φ) w‖ ≤ M := fun w hw ↦
      (hball hw).le
    have hmv := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hdiff2 w) hbound (Metric.mem_ball_self hr) (hsub hz)
    have hz_dist : ‖z - x‖ ≤ ‖δ‖ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    exact hmv.trans (mul_le_mul_of_nonneg_left hz_dist hM)
  have hx_mem : x ∈ Metric.closedBall x ‖δ‖ := Metric.mem_closedBall_self (norm_nonneg δ)
  have hxd_mem : x + δ ∈ Metric.closedBall x ‖δ‖ := by
    simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, le_rfl]
  have hres := (convex_closedBall x ‖δ‖).norm_image_sub_le_of_norm_fderiv_le
    hψ_diff hψ_fderiv hx_mem hxd_mem
  have hdiff_eq : ψ (x + δ) - ψ x = Φ (x + δ) - Φ x - fderiv ℝ Φ x δ := by
    simp only [ψ, map_add]
    abel
  simpa only [hdiff_eq, add_sub_cancel_left, mul_assoc, ← sq] using hres

/-- Quadratic `O(‖\delta‖^2)` Taylor remainder bound for `flowMap` on a ball around `x` in an
arbitrary real Banach space when `u` is spatially `C^2` on `[a, b]`. -/
theorem exists_norm_flowMap_taylor_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : ℝ → E → E} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ 2 (u τ))
    (hu_iter : ∀ k : ℕ, k ≤ 2 →
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (u p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ y z, ‖u τ y - u τ z‖ ≤ K * ‖y - z‖)
    (x : E) :
    ∃ r > 0, ∃ C ≥ 0, ∀ δ : E, ‖δ‖ < r →
      ‖flowMap u a b t₀ (x + δ) t - flowMap u a b t₀ x t -
        fderiv ℝ (fun y ↦ flowMap u a b t₀ y t) x δ‖ ≤ C * ‖δ‖ ^ 2 := by
  have hΦ : ContDiff ℝ 2 (fun y ↦ flowMap u a b t₀ y t) := by
    simpa only [show ((1 : ℕ∞) : ℕ∞ω) + 1 = 2 by norm_num] using
      contDiff_flowMap (n := (1 : ℕ∞)) ht₀ ht
        (fun τ hτ ↦ by simpa only [show ((1 : ℕ∞) : ℕ∞ω) + 1 = 2 by norm_num] using hu_smooth τ hτ)
        (fun k hk ↦ hu_iter k (by exact_mod_cast hk)) hu_lip
  exact norm_sub_fderiv_taylor_ball hΦ x

/-- Quadratic `O(‖\delta‖^2)` Taylor remainder bound on a ball around `x` in
`EuclideanSpace ℝ (Fin d)` expressed via `flowDeformationMatrix`. -/
theorem exists_norm_flowDeformationMatrix_taylor_le {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ 2 (u τ))
    (hu_iter : ∀ k : ℕ, k ≤ 2 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ k (u p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ y z, ‖u τ y - u τ z‖ ≤ K * ‖y - z‖)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ r > 0, ∃ C ≥ 0, ∀ δ : EuclideanSpace ℝ (Fin d), ‖δ‖ < r →
      ‖flowMap u a b t₀ (x + δ) t - flowMap u a b t₀ x t -
        (flowDeformationMatrix u a b t₀ t x).toEuclideanLin δ‖ ≤ C * ‖δ‖ ^ 2 := by
  simpa only [flowDeformationMatrix_toEuclideanLin] using
    exists_norm_flowMap_taylor_le ht₀ ht hu_smooth hu_iter hu_lip x

/-- Asymptotic quadratic Taylor expansion `\Phi_{t_0}^t(x + \delta) - \Phi_{t_0}^t(x) -
\nabla \Phi_{t_0}^t(x)\delta = O(\|\delta\|^2)` as `\delta \to 0` when `u` is spatially `C^2`. -/
theorem flowDeformationMatrix_isBigO_sq {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ 2 (u τ))
    (hu_iter : ∀ k : ℕ, k ≤ 2 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ k (u p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ y z, ‖u τ y - u τ z‖ ≤ K * ‖y - z‖)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fun δ : EuclideanSpace ℝ (Fin d) ↦ flowMap u a b t₀ (x + δ) t - flowMap u a b t₀ x t -
      (flowDeformationMatrix u a b t₀ t x).toEuclideanLin δ) =O[𝓝 0]
        fun δ : EuclideanSpace ℝ (Fin d) ↦ ‖δ‖ ^ 2 := by
  obtain ⟨r, hr, C, hC, hbound⟩ :=
    exists_norm_flowDeformationMatrix_taylor_le ht₀ ht hu_smooth hu_iter hu_lip x
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hr] with δ hδ
  rw [Metric.mem_ball, dist_zero_right] at hδ
  simpa only [Real.norm_of_nonneg (sq_nonneg ‖δ‖)] using hbound δ hδ

/-- Leading-order infinitesimal perturbation norm formula:
`‖\nabla\Phi_{t_0}^t(x)\delta‖ = \sqrt{\langle \delta, \Delta^t_{t_0}(x)\delta\rangle}`. -/
theorem norm_flowDeformationMatrix_toEuclideanLin_eq_sqrt_inner {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (x δ : EuclideanSpace ℝ (Fin d)) :
    ‖(flowDeformationMatrix u a b t₀ t x).toEuclideanLin δ‖ =
      Real.sqrt ⟪δ, (cauchyGreenTensor u a b t₀ t x).toEuclideanLin δ⟫_ℝ := by
  rw [cauchyGreenTensor_def, Matrix.inner_rightCauchyGreen_toEuclideanLin,
    Real.sqrt_sq (norm_nonneg _)]

/-- Maximum directional stretching bound via the largest eigenvalue of `cauchyGreenTensor`:
`‖\nabla\Phi_{t_0}^t(x)\delta‖ \le \sqrt{\lambda_{\max}(\Delta^t_{t_0}(x))}\,\|\delta\|`. -/
theorem norm_flowDeformationMatrix_toEuclideanLin_le_sqrt_eigenvalues₀ {d : ℕ} [NeZero d]
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (x δ : EuclideanSpace ℝ (Fin d)) :
    ‖(flowDeformationMatrix u a b t₀ t x).toEuclideanLin δ‖ ≤
      Real.sqrt ((posSemidef_cauchyGreenTensor u a b t₀ t x).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩) * ‖δ‖ := by
  have hpsd := posSemidef_cauchyGreenTensor u a b t₀ t x
  have hlam : 0 ≤ hpsd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hpsd.eigenvalues₀_nonneg _
  have hsq : ‖(flowDeformationMatrix u a b t₀ t x).toEuclideanLin δ‖ ^ 2 ≤
      (Real.sqrt (hpsd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) * ‖δ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlam, ← Matrix.inner_rightCauchyGreen_toEuclideanLin,
      ← cauchyGreenTensor_def]
    exact hpsd.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq δ
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsq

/-- Attainment of maximum directional stretching by a unit eigenvector `e₀` of
`cauchyGreenTensor` associated with `\lambda_{\max}`. -/
theorem exists_unit_eigenvector_cauchyGreenTensor {d : ℕ} [NeZero d]
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let lamMax := (posSemidef_cauchyGreenTensor u a b t₀ t x).isHermitian.eigenvalues₀
      ⟨0, Fintype.card_pos⟩
    ∃ e₀ : EuclideanSpace ℝ (Fin d), ‖e₀‖ = 1 ∧
      (cauchyGreenTensor u a b t₀ t x).toEuclideanLin e₀ = lamMax • e₀ ∧
      ‖(flowDeformationMatrix u a b t₀ t x).toEuclideanLin e₀‖ = Real.sqrt lamMax := by
  dsimp only
  have hB := (posSemidef_cauchyGreenTensor u a b t₀ t x).isHermitian
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  set eigBasis := hT.eigenvectorBasis finrank_euclideanSpace
  set e₀ := eigBasis ⟨0, Fintype.card_pos⟩
  have he₀_norm : ‖e₀‖ = 1 := eigBasis.orthonormal.1 ⟨0, Fintype.card_pos⟩
  have heig : (cauchyGreenTensor u a b t₀ t x).toEuclideanLin e₀ =
      hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • e₀ :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
  refine ⟨e₀, he₀_norm, heig, ?_⟩
  rw [norm_flowDeformationMatrix_toEuclideanLin_eq_sqrt_inner, heig, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one]

end DeformationAndCauchyGreen

/-! ### 3. Finite-Time Lyapunov Exponent (FTLE) and Grönwall Bounds -/

section FTLE

/-- Finite-Time Lyapunov Exponent (FTLE)
`\sigma_{t_0}^t(x) = |t - t_0|^{-1} \ln \sqrt{\lambda_{\max}(\Delta^t_{t_0}(x))}`. -/
@[expose] noncomputable def ftleFlow {d : ℕ} [NeZero d]
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Matrix.ftle
    (Real.sqrt ((posSemidef_cauchyGreenTensor u a b t₀ t x).isHermitian.eigenvalues₀
      ⟨0, Fintype.card_pos⟩))
    |t - t₀|

/-- Unfolded definition of `ftleFlow`. -/
theorem ftleFlow_def {d : ℕ} [NeZero d]
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ftleFlow u a b t₀ t x = Matrix.ftle
      (Real.sqrt ((posSemidef_cauchyGreenTensor u a b t₀ t x).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩))
      |t - t₀| := rfl

/-- Explicit logarithmic formula `ftleFlow u a b t₀ t x = (1 / |t - t₀|) * Real.log (√λMax)`. -/
theorem ftleFlow_eq_div_mul_log {d : ℕ} [NeZero d]
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ftleFlow u a b t₀ t x = (1 / |t - t₀|) * Real.log
      (Real.sqrt ((posSemidef_cauchyGreenTensor u a b t₀ t x).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩)) := by
  rw [ftleFlow_def, Matrix.ftle_def, div_eq_inv_mul, one_div]

/-- At `t = t₀`, `ftleFlow` vanishes (`= 0`). -/
@[simp, grind =]
theorem ftleFlow_init {d : ℕ} [NeZero d]
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b t₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ftleFlow u a b t₀ t₀ x = 0 := by
  rw [ftleFlow_def, Matrix.ftle_def, sub_self, abs_zero, div_zero]

/-- Exponential recovery of the maximum stretching factor from `ftleFlow`:
`\sqrt{\lambda_{\max}(\Delta^t_{t_0}(x))} = \exp(\sigma_{t_0}^t(x) |t - t_0|)` for `t \ne t_0`
under `C^1` spatially Lipschitz regularity of `u`. -/
theorem sqrt_eigenvalues₀_zero_eq_exp_ftleFlow {d : ℕ} [NeZero d]
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (htne : t ≠ t₀)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ y z, ‖u τ y - u τ z‖ ≤ K * ‖y - z‖)
    (hu_diff : ∀ τ ∈ Icc a b, Differentiable ℝ (u τ))
    (hu_fderiv : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (u p.1) p.2) (Icc a b ×ˢ univ))
    (x : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt ((posSemidef_cauchyGreenTensor u a b t₀ t x).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩) =
      Real.exp (ftleFlow u a b t₀ t x * |t - t₀|) := by
  have hlam : 0 < (posSemidef_cauchyGreenTensor u a b t₀ t x).isHermitian.eigenvalues₀
      ⟨0, Fintype.card_pos⟩ :=
    eigenvalues₀_zero_cauchyGreenTensor_pos ht₀ ht hu_cont hu_lip hu_diff hu_fderiv x
  have hT : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr htne)
  rw [mul_comm, ftleFlow_def]
  exact (Matrix.exp_mul_ftle (Real.sqrt_pos.mpr hlam) hT).symm

/-- Directional exponential stretching upper bound for every initial perturbation `\delta`:
`‖\nabla\Phi_{t_0}^t(x)\delta‖ \le \exp(\sigma_{t_0}^t(x)|t - t_0|)\,\|\delta\|`. -/
theorem norm_flowDeformationMatrix_toEuclideanLin_le_exp_ftleFlow {d : ℕ} [NeZero d]
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (htne : t ≠ t₀)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ y z, ‖u τ y - u τ z‖ ≤ K * ‖y - z‖)
    (hu_diff : ∀ τ ∈ Icc a b, Differentiable ℝ (u τ))
    (hu_fderiv : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (u p.1) p.2) (Icc a b ×ˢ univ))
    (x δ : EuclideanSpace ℝ (Fin d)) :
    ‖(flowDeformationMatrix u a b t₀ t x).toEuclideanLin δ‖ ≤
      Real.exp (ftleFlow u a b t₀ t x * |t - t₀|) * ‖δ‖ := by
  rw [← sqrt_eigenvalues₀_zero_eq_exp_ftleFlow ht₀ ht htne hu_cont hu_lip hu_diff hu_fderiv x]
  exact norm_flowDeformationMatrix_toEuclideanLin_le_sqrt_eigenvalues₀ u a b t₀ t x δ

/-- Exponential perturbation growth identity along the maximizing unit eigenvector `e₀` of
`cauchyGreenTensor`: for every scalar multiple `\delta = c • e₀`,
`‖\nabla\Phi_{t_0}^t(x)\delta‖ = \exp(\sigma_{t_0}^t(x)|t - t_0|)\,\|\delta\|`. -/
theorem exists_unit_eigenvector_exp_ftleFlow {d : ℕ} [NeZero d]
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (htne : t ≠ t₀)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ y z, ‖u τ y - u τ z‖ ≤ K * ‖y - z‖)
    (hu_diff : ∀ τ ∈ Icc a b, Differentiable ℝ (u τ))
    (hu_fderiv : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (u p.1) p.2) (Icc a b ×ˢ univ))
    (x : EuclideanSpace ℝ (Fin d)) :
    let lamMax := (posSemidef_cauchyGreenTensor u a b t₀ t x).isHermitian.eigenvalues₀
      ⟨0, Fintype.card_pos⟩
    ∃ e₀ : EuclideanSpace ℝ (Fin d), ‖e₀‖ = 1 ∧
      (cauchyGreenTensor u a b t₀ t x).toEuclideanLin e₀ = lamMax • e₀ ∧
      ∀ c : ℝ, ‖(flowDeformationMatrix u a b t₀ t x).toEuclideanLin (c • e₀)‖ =
        Real.exp (ftleFlow u a b t₀ t x * |t - t₀|) * ‖c • e₀‖ := by
  dsimp only
  obtain ⟨e₀, he₀_norm, heig, hnorm⟩ := exists_unit_eigenvector_cauchyGreenTensor u a b t₀ t x
  refine ⟨e₀, he₀_norm, heig, fun c ↦ ?_⟩
  rw [← sqrt_eigenvalues₀_zero_eq_exp_ftleFlow ht₀ ht htne hu_cont hu_lip hu_diff hu_fderiv x,
    map_smul, norm_smul, norm_smul, hnorm, he₀_norm, mul_one, mul_comm]

/-- Grönwall upper bound on the FTLE: `ftleFlow u a b t₀ t x ≤ max K 0` whenever `u` is
continuous on `[a, b] × univ` and spatially `K`-Lipschitz on `[a, b]`. -/
theorem ftleFlow_le_of_lipschitz {d : ℕ} [NeZero d]
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a b K t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ y z, ‖u τ y - u τ z‖ ≤ K * ‖y - z‖)
    (x : EuclideanSpace ℝ (Fin d)) :
    ftleFlow u a b t₀ t x ≤ max K 0 := by
  by_cases htne : t = t₀
  · subst htne
    simp
  have hT : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr htne)
  have hpsd := posSemidef_cauchyGreenTensor u a b t₀ t x
  set lamMax := hpsd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hlam_nn : 0 ≤ lamMax := hpsd.eigenvalues₀_nonneg _
  by_cases hlam0 : lamMax = 0
  · rw [ftleFlow_eq_div_mul_log]
    change (1 / |t - t₀|) * Real.log (Real.sqrt lamMax) ≤ max K 0
    rw [hlam0, Real.sqrt_zero, Real.log_zero, mul_zero]
    exact le_max_right K 0
  have hlam_pos : 0 < lamMax := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
  have hsqrt_pos : 0 < Real.sqrt lamMax := Real.sqrt_pos.mpr hlam_pos
  obtain ⟨e₀, he₀_norm, _, he₀_stretch⟩ :=
    exists_unit_eigenvector_cauchyGreenTensor u a b t₀ t x
  have hsqrt_le : Real.sqrt lamMax ≤ Real.exp (K * |t - t₀|) := by
    calc Real.sqrt lamMax
        = ‖(flowDeformationMatrix u a b t₀ t x).toEuclideanLin e₀‖ := he₀_stretch.symm
      _ = ‖fderiv ℝ (fun y ↦ flowMap u a b t₀ y t) x e₀‖ := by
          rw [flowDeformationMatrix_toEuclideanLin]
      _ ≤ ‖fderiv ℝ (fun y ↦ flowMap u a b t₀ y t) x‖ * ‖e₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Real.exp (K * |t - t₀|) * 1 := by
          rw [he₀_norm]
          exact mul_le_mul_of_nonneg_right (norm_fderiv_flowMap_le ht₀ ht hu_cont hu_lip x)
            zero_le_one
      _ = Real.exp (K * |t - t₀|) := mul_one _
  have hlog : Real.log (Real.sqrt lamMax) ≤ K * |t - t₀| :=
    (Real.log_le_log hsqrt_pos hsqrt_le).trans_eq (Real.log_exp _)
  rw [ftleFlow_eq_div_mul_log, one_div, inv_mul_eq_div, div_le_iff₀ hT]
  exact hlog.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) hT.le)

end FTLE

/-! ### 4. Intermediate-Trajectory Blindness and Horizon Sensitivity -/

section TrajectoryBlindness

private lemma eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k = hB.eigenvalues₀ k := by
  subst h
  rfl

/-- Local equality of terminal flow maps near `x` implies equality of deformation matrices at `x`.
-/
theorem flowDeformationMatrix_eq_of_terminal_eventuallyEq {d : ℕ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {a b t₀ t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h_eq : (fun y ↦ flowMap u₁ a b t₀ y t) =ᶠ[𝓝 x] (fun y ↦ flowMap u₂ a b t₀ y t)) :
    flowDeformationMatrix u₁ a b t₀ t x = flowDeformationMatrix u₂ a b t₀ t x := by
  rw [flowDeformationMatrix_def, flowDeformationMatrix_def, Matrix.deformationMatrix_def,
    Matrix.deformationMatrix_def, h_eq.fderiv_eq]

/-- Local equality of terminal flow maps near `x` implies equality of Cauchy–Green tensors at
`x`. -/
theorem cauchyGreenTensor_eq_of_terminal_eventuallyEq {d : ℕ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {a b t₀ t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h_eq : (fun y ↦ flowMap u₁ a b t₀ y t) =ᶠ[𝓝 x] (fun y ↦ flowMap u₂ a b t₀ y t)) :
    cauchyGreenTensor u₁ a b t₀ t x = cauchyGreenTensor u₂ a b t₀ t x := by
  rw [cauchyGreenTensor_def, cauchyGreenTensor_def,
    flowDeformationMatrix_eq_of_terminal_eventuallyEq h_eq]

/-- **Intermediate-trajectory blindness of FTLE**: if two velocity fields `u₁, u₂` generate locally
identical terminal flow maps near `x` at time `t`, then their Cauchy–Green tensors and FTLE values
at `x` agree identically, regardless of how differently particles travel at intermediate times. -/
theorem ftleFlow_eq_of_terminal_eqOn {d : ℕ} [NeZero d]
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {a b t₀ t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h_eq : (fun y ↦ flowMap u₁ a b t₀ y t) =ᶠ[𝓝 x] (fun y ↦ flowMap u₂ a b t₀ y t)) :
    cauchyGreenTensor u₁ a b t₀ t x = cauchyGreenTensor u₂ a b t₀ t x ∧
      ftleFlow u₁ a b t₀ t x = ftleFlow u₂ a b t₀ t x := by
  have hcgt := cauchyGreenTensor_eq_of_terminal_eventuallyEq h_eq
  refine ⟨hcgt, ?_⟩
  rw [ftleFlow_def, ftleFlow_def,
    eigenvalues₀_congr hcgt (posSemidef_cauchyGreenTensor u₁ a b t₀ t x).isHermitian
      (posSemidef_cauchyGreenTensor u₂ a b t₀ t x).isHermitian ⟨0, Fintype.card_pos⟩]

private noncomputable def witnessZeroField :
    ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ _ ↦ 0

private noncomputable def witnessOscField :
    ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun t p ↦ (2 * Real.pi * Real.sin (2 * Real.pi * t) * Real.sin (p 1)) •
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private lemma coordOne_eq_inner (p : EuclideanSpace ℝ (Fin 2)) :
    p 1 = ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

private lemma inner_single_zero_single_one :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

private lemma contDiff_witnessOscField :
    ContDiff ℝ ∞ (uncurry witnessOscField) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hfun : uncurry witnessOscField = fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (2 * Real.pi * Real.sin (2 * Real.pi * q.1) * Real.sin (L q.2)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    funext ⟨t, p⟩
    have hLp : L p = p 1 := (coordOne_eq_inner p).symm
    simp [witnessOscField, hLp]
  rw [hfun]
  have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      2 * Real.pi * Real.sin (2 * Real.pi * q.1) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))
  have h2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.sin (L q.2) :=
    Real.contDiff_sin.comp (L.contDiff.comp contDiff_snd)
  exact (h1.mul h2).smul contDiff_const

private lemma lipschitz_witnessOscField (t : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessOscField t p - witnessOscField t q‖ ≤ (2 * Real.pi) * ‖p - q‖ := by
  have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hsub : witnessOscField t p - witnessOscField t q =
      (2 * Real.pi * Real.sin (2 * Real.pi * t) * (Real.sin (p 1) - Real.sin (q 1))) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    simp only [witnessOscField, ← sub_smul]
    congr 1
    ring
  rw [hsub, norm_smul, he0, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hsin1 : |Real.sin (2 * Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
  have hsin2 : |Real.sin (p 1) - Real.sin (q 1)| ≤ ‖p - q‖ := by
    have h1 := Real.abs_sin_sub_sin_le (p 1) (q 1)
    have h2 : |p 1 - q 1| ≤ ‖p - q‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p - q) 1
    exact h1.trans h2
  calc 2 * Real.pi * |Real.sin (2 * Real.pi * t)| * |Real.sin (p 1) - Real.sin (q 1)|
      ≤ 2 * Real.pi * 1 * ‖p - q‖ := by gcongr
    _ = 2 * Real.pi * ‖p - q‖ := by ring

private lemma hasFDerivAt_witnessOscField (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (witnessOscField t)
      ((2 * Real.pi * Real.sin (2 * Real.pi * t) * Real.cos (p 1)) •
        ((innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))) p := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hLp (y : EuclideanSpace ℝ (Fin 2)) : L y = y 1 := (coordOne_eq_inner y).symm
  have hfun : witnessOscField t =
      fun y ↦ (2 * Real.pi * Real.sin (2 * Real.pi * t) * Real.sin (L y)) • e₀ := by
    funext y
    simp [witnessOscField, e₀, hLp]
  rw [hfun]
  have hsin : HasFDerivAt (fun y ↦ Real.sin (L y)) (Real.cos (L p) • L) p :=
    (Real.hasDerivAt_sin (L p)).comp_hasFDerivAt p L.hasFDerivAt
  have hscal : HasFDerivAt (fun y ↦ 2 * Real.pi * Real.sin (2 * Real.pi * t) * Real.sin (L y))
      ((2 * Real.pi * Real.sin (2 * Real.pi * t) * Real.cos (L p)) • L) p := by
    simpa only [smul_smul, mul_assoc] using
      hsin.const_mul (2 * Real.pi * Real.sin (2 * Real.pi * t))
  rw [hLp p] at hscal
  have hsmul : ((2 * Real.pi * Real.sin (2 * Real.pi * t) * Real.cos (p 1)) • L).smulRight e₀ =
      (2 * Real.pi * Real.sin (2 * Real.pi * t) * Real.cos (p 1)) • (L.smulRight e₀) := by
    ext v
    simp [smul_smul]
  rw [← hsmul]
  exact hscal.smul_const e₀

private lemma flowMap_witnessZeroField (p : EuclideanSpace ℝ (Fin 2))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    flowMap witnessZeroField 0 1 0 p s = p := by
  have hcont : ContinuousOn (uncurry witnessZeroField) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    continuousOn_const
  have hlip : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y z,
      ‖witnessZeroField τ y - witnessZeroField τ z‖ ≤ (0 : ℝ) * ‖y - z‖ := by
    intro τ _ y z
    simp [witnessZeroField]
  exact (eq_flowMap_of_hasDerivAt ⟨le_rfl, zero_le_one⟩ hcont hlip
    (γ := fun _ ↦ p) continuousOn_const rfl
    (fun τ _ ↦ by simpa [witnessZeroField] using hasDerivAt_const τ p) hs).symm

private lemma flowMap_witnessOscField (p : EuclideanSpace ℝ (Fin 2))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    flowMap witnessOscField 0 1 0 p s =
      p + ((1 - Real.cos (2 * Real.pi * s)) * Real.sin (p 1)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ p + ((1 - Real.cos (2 * Real.pi * r)) * Real.sin (p 1)) • e₀
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by fun_prop
  have hγ_init : γ 0 = p := by simp [γ]
  have hγ_deriv : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (witnessOscField τ (γ τ)) τ := by
    intro τ _
    have hcoord : γ τ 1 = p 1 := by
      simp [γ, e₀, PiLp.add_apply, PiLp.smul_apply]
    have hlin : HasDerivAt (fun r ↦ 2 * Real.pi * r) (2 * Real.pi) τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 * Real.pi)
    have hcos : HasDerivAt (fun r ↦ Real.cos (2 * Real.pi * r))
        (-Real.sin (2 * Real.pi * τ) * (2 * Real.pi)) τ :=
      (Real.hasDerivAt_cos (2 * Real.pi * τ)).comp τ hlin
    have hsub : HasDerivAt (fun r ↦ 1 - Real.cos (2 * Real.pi * r))
        (2 * Real.pi * Real.sin (2 * Real.pi * τ)) τ := by
      convert (hasDerivAt_const τ (1 : ℝ)).sub hcos using 1
      ring
    have hmul : HasDerivAt (fun r ↦ (1 - Real.cos (2 * Real.pi * r)) * Real.sin (p 1))
        (2 * Real.pi * Real.sin (2 * Real.pi * τ) * Real.sin (p 1)) τ :=
      hsub.mul_const (Real.sin (p 1))
    have hvec : HasDerivAt γ
        ((2 * Real.pi * Real.sin (2 * Real.pi * τ) * Real.sin (p 1)) • e₀) τ :=
      (hmul.smul_const e₀).const_add p
    simpa [witnessOscField, e₀, hcoord] using hvec
  exact (eq_flowMap_of_hasDerivAt ⟨le_rfl, zero_le_one⟩
    contDiff_witnessOscField.continuous.continuousOn
    (fun τ _ y z ↦ lipschitz_witnessOscField τ y z) hγ_cont hγ_init hγ_deriv hs).symm

private lemma trace_deformationMatrix_witnessOscField (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix.trace (Matrix.deformationMatrix (witnessOscField t) p) = 0 := by
  have hf := (hasFDerivAt_witnessOscField t p).fderiv
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let A := Matrix.deformationMatrix (witnessOscField t) p
  have hcoord (i j : Fin 2) : A i j =
      ⟪EuclideanSpace.single i (1 : ℝ),
        A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
    rw [PiLp.inner_apply]
    have hlin : (A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))) i = A i j := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]
    rw [Finset.sum_eq_single i]
    · simp [hlin]
    · intro b _ hbi
      simp [hbi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have he10_inner : ⟪e₁, e₀⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_single_zero_single_one
  have he10_val : innerSL ℝ e₁ e₀ = 0 := he10_inner
  have hA00 : A 0 0 = 0 := by
    rw [hcoord 0 0, Matrix.deformationMatrix_mulVec, hf]
    change ⟪e₀, (2 * Real.pi * Real.sin (2 * Real.pi * t) * Real.cos (p 1)) •
      ((innerSL ℝ e₁ e₀) • e₀)⟫_ℝ = 0
    simp [he10_val]
  have hA11 : A 1 1 = 0 := by
    rw [hcoord 1 1, Matrix.deformationMatrix_mulVec, hf]
    change ⟪e₁, (2 * Real.pi * Real.sin (2 * Real.pi * t) * Real.cos (p 1)) •
      ((innerSL ℝ e₁ e₁) • e₀)⟫_ℝ = 0
    rw [real_inner_smul_right, real_inner_smul_right, he10_inner, mul_zero, mul_zero]
  rw [Matrix.trace, Fin.sum_univ_two]
  change A 0 0 + A 1 1 = 0
  rw [hA00, hA11, add_zero]

private lemma ftleFlow_witnessZeroField_one (p : EuclideanSpace ℝ (Fin 2)) :
    ftleFlow witnessZeroField 0 1 0 1 p = 0 := by
  have h_eq1 : (fun y ↦ flowMap witnessZeroField 0 1 0 y 1) = id := by
    funext y
    exact flowMap_witnessZeroField y ⟨zero_le_one, le_rfl⟩
  have hcgt : cauchyGreenTensor witnessZeroField 0 1 0 1 p = 1 := by
    rw [cauchyGreenTensor_def, flowDeformationMatrix_def, h_eq1, Matrix.deformationMatrix_id,
      Matrix.rightCauchyGreen_one]
  have h1_herm : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_one
  have heig : h1_herm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := by
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr h1_herm
    set eigB := hT.eigenvectorBasis finrank_euclideanSpace
    have hvec := hT.apply_eigenvectorBasis finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
    change (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (eigB ⟨0, Fintype.card_pos⟩) =
      h1_herm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • eigB ⟨0, Fintype.card_pos⟩ at hvec
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] at hvec
    have hnz : eigB ⟨0, Fintype.card_pos⟩ ≠ 0 := by
      intro hz
      have hn := eigB.orthonormal.1 ⟨0, Fintype.card_pos⟩
      rw [hz, norm_zero] at hn
      norm_num at hn
    have hsub : (1 - h1_herm.eigenvalues₀ ⟨0, Fintype.card_pos⟩) •
        eigB ⟨0, Fintype.card_pos⟩ = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact hvec
    rcases smul_eq_zero.mp hsub with hc | hv
    · linarith
    · exact absurd hv hnz
  have h1 : (posSemidef_cauchyGreenTensor witnessZeroField 0 1 0 1 p).isHermitian.eigenvalues₀
      ⟨0, Fintype.card_pos⟩ = 1 := by
    rw [eigenvalues₀_congr hcgt _ h1_herm ⟨0, Fintype.card_pos⟩, heig]
  rw [ftleFlow_eq_div_mul_log, h1, Real.sqrt_one, Real.log_one, mul_zero]

private lemma witnessOscField_half_ftle_pos :
    0 < ftleFlow witnessOscField 0 1 0 (1 / 2) 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e₁
  have hLy (y : EuclideanSpace ℝ (Fin 2)) : L y = y 1 := (coordOne_eq_inner y).symm
  have heq : (fun y ↦ flowMap witnessOscField 0 1 0 y (1 / 2)) =
      fun y ↦ y + (2 * Real.sin (L y)) • e₀ := by
    funext y
    rw [flowMap_witnessOscField y ⟨by norm_num, by norm_num⟩]
    have hcos : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    rw [hcos, hLy y]
    norm_num
    rfl
  have hderiv : HasFDerivAt (fun y ↦ y + (2 * Real.sin (L y)) • e₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + (2 : ℝ) • (L.smulRight e₀)) 0 := by
    have hsin : HasFDerivAt (fun y ↦ Real.sin (L y)) (Real.cos (L 0) • L) 0 :=
      (Real.hasDerivAt_sin (L 0)).comp_hasFDerivAt 0 L.hasFDerivAt
    have hL0 : L 0 = 0 := map_zero L
    rw [hL0, Real.cos_zero, one_smul] at hsin
    have h2 := (hsin.const_mul 2).smul_const e₀
    have hsmul : ((2 : ℝ) • L).smulRight e₀ = (2 : ℝ) • (L.smulRight e₀) := by
      ext v
      simp [mul_assoc]
    rw [← hsmul]
    exact (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))).add h2
  have hlin : (flowDeformationMatrix witnessOscField 0 1 0 (1 / 2) 0).toEuclideanLin e₁ =
      e₁ + (2 : ℝ) • e₀ := by
    rw [flowDeformationMatrix_toEuclideanLin, heq, hderiv.fderiv]
    have hLe1 : L e₁ = 1 := by
      change ⟪e₁, e₁⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq]
      simp [e₁, PiLp.norm_single]
    simp [hLe1]
  have hnorm_e1 : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hnorm_img_sq :
      ‖(flowDeformationMatrix witnessOscField 0 1 0 (1 / 2) 0).toEuclideanLin e₁‖ ^ 2 = 5 := by
    rw [hlin, norm_add_sq_real]
    have horth : ⟪e₁, (2 : ℝ) • e₀⟫_ℝ = 0 := by
      rw [real_inner_smul_right, real_inner_comm, inner_single_zero_single_one, mul_zero]
    have he0_norm : ‖(2 : ℝ) • e₀‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      simp [e₀, PiLp.norm_single]
    rw [hnorm_e1, horth, he0_norm]
    norm_num
  have hle := norm_flowDeformationMatrix_toEuclideanLin_le_sqrt_eigenvalues₀
    witnessOscField 0 1 0 (1 / 2) 0 e₁
  rw [hnorm_e1, mul_one] at hle
  have hsqrt5 : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have himg_eq : ‖(flowDeformationMatrix witnessOscField 0 1 0 (1 / 2) 0).toEuclideanLin e₁‖ =
      Real.sqrt 5 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_img_sq]
  have hlam_gt_one : 1 < Real.sqrt
      ((posSemidef_cauchyGreenTensor witnessOscField 0 1 0 (1 / 2) 0).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩) :=
    hsqrt5.trans_le (himg_eq ▸ hle)
  rw [ftleFlow_def]
  exact Matrix.ftle_pos_of_one_lt hlam_gt_one (by norm_num)

/-- **Concrete 2D smooth divergence-free witness for FTLE intermediate-trajectory blindness and
horizon sensitivity**: there exist two `C^∞` globally spatially Lipschitz, divergence-free velocity
fields `u₁, u₂ : ℝ → ℝ² → ℝ²` (namely `u₁ = 0` and
`u₂(t, p) = (2π sin(2π t) sin(p₁), 0)`) such that:
1. Both produce the exact identity flow `Φ(0, 1) = id` and `ftleFlow ... 0 1 p = 0` everywhere;
2. At intermediate time `t = 1/2`, `u₂` strictly separates trajectories (`dist p q <
   dist (Φ_{u₂}(0, 1/2)(p)) (Φ_{u₂}(0, 1/2)(q))` and `Φ_{u₂}(0, 1/2)(q) ≠ Φ_{u₁}(0, 1/2)(q)`);
3. At intermediate time `t = 1/2`, `0 < ftleFlow u₂ 0 1 0 (1 / 2) 0`, demonstrating sharp
   dependence on the integration horizon `T`. -/
theorem ftle_intermediate_blindness_witness :
    ∃ u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ ∞ (uncurry u₁) ∧ ContDiff ℝ ∞ (uncurry u₂) ∧
      (∃ K ≥ 0, (∀ t p q, ‖u₁ t p - u₁ t q‖ ≤ K * ‖p - q‖) ∧
        (∀ t p q, ‖u₂ t p - u₂ t q‖ ≤ K * ‖p - q‖)) ∧
      (∀ t p, Matrix.trace (Matrix.deformationMatrix (u₁ t) p) = 0 ∧
        Matrix.trace (Matrix.deformationMatrix (u₂ t) p) = 0) ∧
      (∀ p, flowMap u₁ 0 1 0 p 1 = p ∧ flowMap u₂ 0 1 0 p 1 = p) ∧
      (∀ p, ftleFlow u₁ 0 1 0 1 p = 0 ∧ ftleFlow u₂ 0 1 0 1 p = 0) ∧
      (∃ p q : EuclideanSpace ℝ (Fin 2),
        flowMap u₂ 0 1 0 q (1 / 2) ≠ flowMap u₁ 0 1 0 q (1 / 2) ∧
        dist p q < dist (flowMap u₂ 0 1 0 p (1 / 2)) (flowMap u₂ 0 1 0 q (1 / 2))) ∧
      0 < ftleFlow u₂ 0 1 0 (1 / 2) 0 := by
  refine ⟨witnessZeroField, witnessOscField, contDiff_const, contDiff_witnessOscField,
    ⟨2 * Real.pi, by positivity, ?_, lipschitz_witnessOscField⟩, ?_, ?_, ?_, ?_,
    witnessOscField_half_ftle_pos⟩
  · intro t p q
    simp [witnessZeroField, mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) (norm_nonneg _)]
  · intro t p
    refine ⟨?_, trace_deformationMatrix_witnessOscField t p⟩
    have h0 : witnessZeroField t = fun _ ↦ 0 := rfl
    simp [Matrix.deformationMatrix_def, h0]
  · intro p
    refine ⟨flowMap_witnessZeroField p ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [flowMap_witnessOscField p ⟨zero_le_one, le_rfl⟩]
    simp
  · intro p
    have h_eq1 : (fun y ↦ flowMap witnessZeroField 0 1 0 y 1) = id := by
      funext y
      exact flowMap_witnessZeroField y ⟨zero_le_one, le_rfl⟩
    have h_eq2 : (fun y ↦ flowMap witnessOscField 0 1 0 y 1) = id := by
      funext y
      rw [flowMap_witnessOscField y ⟨zero_le_one, le_rfl⟩]
      simp
    have hftle2 : ftleFlow witnessOscField 0 1 0 1 p =
        ftleFlow witnessZeroField 0 1 0 1 p := by
      refine (ftleFlow_eq_of_terminal_eqOn (Filter.Eventually.of_forall fun y ↦ ?_)).2.symm
      rw [h_eq1, h_eq2]
    exact ⟨ftleFlow_witnessZeroField_one p, hftle2.trans (ftleFlow_witnessZeroField_one p)⟩
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    refine ⟨0, (Real.pi / 2) • e₁, ?_, ?_⟩
    · rw [flowMap_witnessOscField ((Real.pi / 2) • e₁) ⟨by norm_num, by norm_num⟩,
        flowMap_witnessZeroField ((Real.pi / 2) • e₁) ⟨by norm_num, by norm_num⟩]
      have hcoord : ((Real.pi / 2) • e₁) 1 = Real.pi / 2 := by simp [e₁]
      have hcos : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
        rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
      rw [hcoord, hcos, Real.sin_pi_div_two]
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      simp [e₁] at h0
    · rw [flowMap_witnessOscField 0 ⟨by norm_num, by norm_num⟩,
        flowMap_witnessOscField ((Real.pi / 2) • e₁) ⟨by norm_num, by norm_num⟩]
      have hcoord : ((Real.pi / 2) • e₁) 1 = Real.pi / 2 := by simp [e₁]
      have hcos : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
        rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
      simp only [PiLp.zero_apply, Real.sin_zero, mul_zero, zero_smul, add_zero, hcoord, hcos,
        Real.sin_pi_div_two, mul_one, sub_neg_eq_add, one_add_one_eq_two]
      rw [dist_zero_left, dist_zero_left]
      have hlt_sq : ‖(Real.pi / 2) • e₁‖ ^ 2 < ‖(Real.pi / 2) • e₁ + (2 : ℝ) • e₀‖ ^ 2 := by
        have horth : ⟪(Real.pi / 2) • e₁, (2 : ℝ) • e₀⟫_ℝ = 0 := by
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm,
            inner_single_zero_single_one, mul_zero, mul_zero]
        rw [norm_add_sq_real, horth]
        have he0_norm : ‖(2 : ℝ) • e₀‖ = 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          simp [e₀, PiLp.norm_single]
        rw [he0_norm]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt_sq

end TrajectoryBlindness

end Papers.arxiv_2212_12647
