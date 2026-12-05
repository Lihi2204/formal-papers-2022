module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Yihong Chen, Wen-An Yong
   (Huang Qian, Chen Yihong, Yong Wen-An), "Discrete-velocity-direction models of BGK-type with
   minimum entropy: I. Basic idea", arXiv:2206.00572 (v1), https://arxiv.org/abs/2206.00572,
   DOI: https://doi.org/10.1007/s10915-023-02211-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2206_00572.Defs
public import Papers.arxiv_2206_00572.DvdmCore
import PaperLib.Analysis.KineticTransport.GaussianMoments
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# DVDM-BGK Transport System, Euler Flux, Positivity, Conservation, and $H$-Theorem

This module formalizes Section 2.2 (Eq. `eq:dvdm_bgk_full`, Theorem 2.3
`eq:dvdm_pos`–`eq:dvdm_Hthm`, and the Euler-form macroscopic flux identity with stress tensor and
heat flux) from Qian Huang, Yihong Chen, and Wen-An Yong, *Discrete-velocity-direction models of
BGK-type with minimum entropy: I. Basic idea* (`arXiv:2206.00572v1`), under standard Lean axioms:

* **Kinetic PDE system (`eq:dvdm_bgk_full`)**: `IsDvdmBgkSolution` and characteristic
  differentiation along `s ↦ (s, x + (s - t) • (ξ • dvdmSpatialProj hDx (l m)))`.
* **Positivity (`eq:dvdm_pos`)**: `dvdmBgk_characteristic_integrating_factor` and
  `dvdmBgk_positivity`.
* **Euler flux and macroscopic conservation (`eq:dvdm_consv`)**: `dvdmMacroFlux`,
  `dvdmStressTensor`, `dvdmHeatFlux`, `dvdmMacroFlux_eq_euler_form`, and
  `dvdmBgk_macro_conservation`.
* **Discrete $H$-theorem (`eq:dvdm_Hthm`)**: `dvdmEntropyFlux`,
  `dvdmBracket_collision_mul_log_equil_eq_zero`, and `dvdmBgk_hTheorem`.

Concrete homogeneous and spatially inhomogeneous joint witnesses appear in
`Papers.arxiv_2206_00572.TransportWitnesses` and
`Papers.arxiv_2206_00572.TransportInhWitness`.
-/

public section

namespace Papers.arxiv_2206_00572

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal Topology

/-! ## DVDM-BGK Kinetic Transport System (`eq:dvdm_bgk_full`) -/

/-- A classical spacetime solution `(f, α)` of the DVDM-BGK system (`eq:dvdm_bgk_full`) for
`t ≥ 0`, spatial dimension `Dx ≤ D`, discrete directions `l : Fin N → ℝ^D`, and relaxation
time `τ > 0`. -/
structure IsDvdmBgkSolution {D Dx N : ℕ} (hDx : Dx ≤ D)
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (τ : ℝ)
    (f : Fin N → ℝ → EuclideanSpace ℝ (Fin Dx) → ℝ → ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin Dx) → EuclideanSpace ℝ (Fin (D + 2))) : Prop where
  /-- The relaxation time `τ` is strictly positive. -/
  pos_tau : 0 < τ
  /-- At every `(t, x)` with `0 ≤ t`, the dual multiplier lies in `dvdmDomain`. -/
  mem_domain : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin Dx), α t x ∈ dvdmDomain
  /-- At every `(t, x)` with `0 ≤ t`, the elementary moments of `f m t x` are integrable. -/
  integrable_moment : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ (x : EuclideanSpace ℝ (Fin Dx)) (m : Fin N),
    Integrable (fun ξ' ↦ f m t x ξ' • dvdmElemMoment l m ξ')
  /-- Local equilibrium matches the macroscopic moments of `f` (`eq:dvdm_bgk_full`). -/
  macroVec_eq : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin Dx),
    dvdmMacroVec l (fun m' ξ' ↦ dvdmExpEquil l (α t x) m' ξ') =
      dvdmMacroVec l (fun m' ξ' ↦ f m' t x ξ')
  /-- Joint spacetime differentiability of `(t, x) ↦ f m t x ξ` for `0 ≤ t`. -/
  differentiableAt : ∀ ⦃t : ℝ⦄, 0 ≤ t →
    ∀ (x : EuclideanSpace ℝ (Fin Dx)) (ξ : ℝ) (m : Fin N),
      DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin Dx) ↦ f m p.1 p.2 ξ) (t, x)
  /-- Pointwise DVDM-BGK kinetic transport PDE (`eq:dvdm_bgk_full`). -/
  pde : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ (x : EuclideanSpace ℝ (Fin Dx)) (ξ : ℝ) (m : Fin N),
    deriv (fun s ↦ f m s x ξ) t +
        fderiv ℝ (fun y ↦ f m t y ξ) x (ξ • dvdmSpatialProj hDx (l m)) =
      (1 / τ) * (dvdmExpEquil l (α t x) m ξ - f m t x ξ)

theorem isDvdmBgkSolution_iff {D Dx N : ℕ} (hDx : Dx ≤ D)
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (τ : ℝ)
    (f : Fin N → ℝ → EuclideanSpace ℝ (Fin Dx) → ℝ → ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin Dx) → EuclideanSpace ℝ (Fin (D + 2))) :
    IsDvdmBgkSolution hDx l τ f α ↔
      (0 < τ) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin Dx), α t x ∈ dvdmDomain) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ (x : EuclideanSpace ℝ (Fin Dx)) (m : Fin N),
        Integrable (fun ξ' ↦ f m t x ξ' • dvdmElemMoment l m ξ')) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin Dx),
        dvdmMacroVec l (fun m' ξ' ↦ dvdmExpEquil l (α t x) m' ξ') =
          dvdmMacroVec l (fun m' ξ' ↦ f m' t x ξ')) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ (x : EuclideanSpace ℝ (Fin Dx)) (ξ : ℝ) (m : Fin N),
        DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin Dx) ↦ f m p.1 p.2 ξ) (t, x)) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ (x : EuclideanSpace ℝ (Fin Dx)) (ξ : ℝ) (m : Fin N),
        deriv (fun s ↦ f m s x ξ) t +
            fderiv ℝ (fun y ↦ f m t y ξ) x (ξ • dvdmSpatialProj hDx (l m)) =
          (1 / τ) * (dvdmExpEquil l (α t x) m ξ - f m t x ξ)) :=
  ⟨fun h ↦ ⟨h.pos_tau, h.mem_domain, h.integrable_moment, h.macroVec_eq, h.differentiableAt, h.pde⟩,
   fun ⟨h0, h1, h2, h3, h4, h5⟩ ↦ ⟨h0, h1, h2, h3, h4, h5⟩⟩

/-- Characteristic-line differentiation for `IsDvdmBgkSolution`: differentiating along
`r ↦ (r, x + (r - t) • (ξ • dvdmSpatialProj hDx (l m)))` yields the BGK relaxation rate. -/
theorem IsDvdmBgkSolution.hasDerivAt_characteristic {D Dx N : ℕ} {hDx : Dx ≤ D}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} {τ : ℝ}
    {f : Fin N → ℝ → EuclideanSpace ℝ (Fin Dx) → ℝ → ℝ}
    {α : ℝ → EuclideanSpace ℝ (Fin Dx) → EuclideanSpace ℝ (Fin (D + 2))}
    (hsol : IsDvdmBgkSolution hDx l τ f α) (m : Fin N) (t : ℝ)
    {s : ℝ} (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin Dx)) (ξ : ℝ) :
    HasDerivAt
      (fun r ↦ f m r (x + (r - t) • (ξ • dvdmSpatialProj hDx (l m))) ξ)
      ((1 / τ) *
        (dvdmExpEquil l (α s (x + (s - t) • (ξ • dvdmSpatialProj hDx (l m)))) m ξ -
          f m s (x + (s - t) • (ξ • dvdmSpatialProj hDx (l m))) ξ)) s := by
  let v : EuclideanSpace ℝ (Fin Dx) := ξ • dvdmSpatialProj hDx (l m)
  let xs : EuclideanSpace ℝ (Fin Dx) := x + (s - t) • v
  let F : ℝ × EuclideanSpace ℝ (Fin Dx) → ℝ := fun p ↦ f m p.1 p.2 ξ
  have hF : HasFDerivAt F (fderiv ℝ F (s, xs)) (s, xs) :=
    (hsol.differentiableAt hs xs ξ m).hasFDerivAt
  have hd1 := hF.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s xs))
  have hd2 := hF.comp xs ((hasFDerivAt_const s xs).prodMk (hasFDerivAt_id xs))
  have hγx : HasDerivAt (fun r : ℝ ↦ x + (r - t) • v) v s := by
    simpa using (((hasDerivAt_id s).sub_const t).smul_const v).const_add x
  refine (hF.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_id s) hγx)).congr_deriv ?_
  have hsplit : (1, v) = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin Dx))) + (0, v) := by
    ext <;> simp
  have hd2_apply : fderiv ℝ F (s, xs) (0, v) = fderiv ℝ (fun y ↦ f m s y ξ) xs v := by
    change (fderiv ℝ F (s, xs) ∘SL
      ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ _)) v = _
    rw [← hd2.fderiv]; rfl
  rw [hsplit, map_add, ← hd1.deriv, hd2_apply]
  exact hsol.pde hs xs ξ m

/-! ## Positivity (`eq:dvdm_pos`) -/

/-- Integrating-factor identity along characteristics:
`d/ds (exp (s / τ) * f m s (x + (s - t) • v_m) ξ) = (1 / τ) * exp (s / τ) * E_m(s, x + ...)`. -/
theorem dvdmBgk_characteristic_integrating_factor {D Dx N : ℕ} {hDx : Dx ≤ D}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} {τ : ℝ}
    {f : Fin N → ℝ → EuclideanSpace ℝ (Fin Dx) → ℝ → ℝ}
    {α : ℝ → EuclideanSpace ℝ (Fin Dx) → EuclideanSpace ℝ (Fin (D + 2))}
    (hsol : IsDvdmBgkSolution hDx l τ f α)
    (m : Fin N) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin Dx)) (ξ : ℝ) :
    HasDerivAt
      (fun r ↦ Real.exp (r / τ) *
        f m r (x + (r - t) • (ξ • dvdmSpatialProj hDx (l m))) ξ)
      ((1 / τ) * Real.exp (s / τ) *
        dvdmExpEquil l (α s (x + (s - t) • (ξ • dvdmSpatialProj hDx (l m)))) m ξ) s := by
  have hexp : HasDerivAt (fun r ↦ Real.exp (r / τ)) ((1 / τ) * Real.exp (s / τ)) s := by
    simpa [one_div, mul_comm] using ((hasDerivAt_id s).div_const τ).exp
  refine (hexp.mul (hsol.hasDerivAt_characteristic m t hs x ξ)).congr_deriv ?_; ring

/-- **Positivity of DVDM-BGK solutions (Theorem 2.3, `eq:dvdm_pos`)**:
for `0 ≤ t`, if the initial datum is strictly positive at the characteristic foot
`x - t • (ξ • dvdmSpatialProj hDx (l m))`, then `0 < f m t x ξ`. -/
theorem dvdmBgk_positivity {D Dx N : ℕ} {hDx : Dx ≤ D}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} {τ : ℝ}
    {f : Fin N → ℝ → EuclideanSpace ℝ (Fin Dx) → ℝ → ℝ}
    {α : ℝ → EuclideanSpace ℝ (Fin Dx) → EuclideanSpace ℝ (Fin (D + 2))}
    (hsol : IsDvdmBgkSolution hDx l τ f α)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin Dx)) (ξ : ℝ) (m : Fin N)
    (hf0 : 0 < f m 0 (x - t • (ξ • dvdmSpatialProj hDx (l m))) ξ) :
    0 < f m t x ξ := by
  have hτ : 0 < τ := hsol.pos_tau
  let v : EuclideanSpace ℝ (Fin Dx) := ξ • dvdmSpatialProj hDx (l m)
  let h : ℝ → ℝ := fun r ↦ Real.exp (r / τ) * f m r (x + (r - t) • v) ξ
  let h' : ℝ → ℝ := fun r ↦
    (1 / τ) * Real.exp (r / τ) * dvdmExpEquil l (α r (x + (r - t) • v)) m ξ
  have hd : ∀ r ∈ Set.Icc (0 : ℝ) t, HasDerivAt h (h' r) r := fun r hr ↦
    dvdmBgk_characteristic_integrating_factor hsol m t hr.1 x ξ
  have hmono : MonotoneOn h (Set.Icc (0 : ℝ) t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd r (interior_subset hr)).hasDerivWithinAt)
      (fun r _ ↦ by have hE := dvdmExpEquil_nonneg l (α r (x + (r - t) • v)) m ξ; positivity)
  have hle : h 0 ≤ h t := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have h0_pos : 0 < h 0 := by rwa [show h 0 = f m 0 (x - t • v) ξ by simp [h, ← sub_eq_add_neg]]
  have ht_pos : 0 < Real.exp (t / τ) * f m t x ξ := by
    rw [← show h t = Real.exp (t / τ) * f m t x ξ by simp [h]]; exact lt_of_lt_of_le h0_pos hle
  exact pos_of_mul_pos_right ht_pos (Real.exp_pos _).le

/-! ## Macroscopic Stress, Heat Flux, Euler Form, and Conservation (`eq:dvdm_consv`) -/

/-- Spatial macroscopic moment flux in coordinate direction `i : Fin Dx`:
`⟨(ξ (l_L)_i f_L) m_L⟩_L ∈ ℝ^{D+2}`. -/
noncomputable def dvdmMacroFlux {D Dx N : ℕ} (hDx : Dx ≤ D)
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (f : Fin N → ℝ → ℝ) (i : Fin Dx) :
    EuclideanSpace ℝ (Fin (D + 2)) :=
  dvdmBracketVec (fun m ξ ↦ (ξ * l m (Fin.castLE hDx i) * f m ξ) • dvdmElemMoment l m ξ)

theorem dvdmMacroFlux_def {D Dx N : ℕ} (hDx : Dx ≤ D)
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (f : Fin N → ℝ → ℝ) (i : Fin Dx) :
    dvdmMacroFlux hDx l f i =
      dvdmBracketVec (fun m ξ ↦ (ξ * l m (Fin.castLE hDx i) * f m ξ) • dvdmElemMoment l m ξ) := by
  rfl

@[simp, grind =]
theorem dvdmMacroFlux_apply {D Dx N : ℕ} (hDx : Dx ≤ D)
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (f : Fin N → ℝ → ℝ) (i : Fin Dx) :
    dvdmMacroFlux hDx l f i =
      ∑ m : Fin N, ∫ ξ : ℝ, (ξ * l m (Fin.castLE hDx i) * f m ξ) • dvdmElemMoment l m ξ := by
  rw [dvdmMacroFlux_def, dvdmBracketVec_apply]

/-- Macroscopic stress tensor `P_{ij} = ⟨(ξ (l_L)_i - U_i)(ξ (l_L)_j - U_j) f_L⟩_L`. -/
noncomputable def dvdmStressTensor {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D)) (f : Fin N → ℝ → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦
    dvdmBracket (fun m ξ ↦ (ξ * l m i - U i) * (ξ * l m j - U j) * f m ξ)

theorem dvdmStressTensor_def {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D)) (f : Fin N → ℝ → ℝ) :
    dvdmStressTensor l U f =
      Matrix.of fun i j ↦
        dvdmBracket (fun m ξ ↦ (ξ * l m i - U i) * (ξ * l m j - U j) * f m ξ) := by
  rfl

@[simp, grind =]
theorem dvdmStressTensor_apply {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D)) (f : Fin N → ℝ → ℝ) (i j : Fin D) :
    dvdmStressTensor l U f i j =
      dvdmBracket (fun m ξ ↦ (ξ * l m i - U i) * (ξ * l m j - U j) * f m ξ) := by
  rw [dvdmStressTensor_def, Matrix.of_apply]

/-- Macroscopic heat flux vector `q = (1/2) ⟨|ξ l_L - U|² f_L (ξ l_L - U)⟩_L`. -/
noncomputable def dvdmHeatFlux {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D)) (f : Fin N → ℝ → ℝ) :
    EuclideanSpace ℝ (Fin D) :=
  (1 / 2 : ℝ) • dvdmBracketVec (fun m ξ ↦ (‖ξ • l m - U‖ ^ 2 * f m ξ) • (ξ • l m - U))

theorem dvdmHeatFlux_def {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D)) (f : Fin N → ℝ → ℝ) :
    dvdmHeatFlux l U f =
      (1 / 2 : ℝ) • dvdmBracketVec (fun m ξ ↦ (‖ξ • l m - U‖ ^ 2 * f m ξ) • (ξ • l m - U)) := by
  rfl

@[simp, grind =]
theorem dvdmHeatFlux_apply {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D)) (f : Fin N → ℝ → ℝ) :
    dvdmHeatFlux l U f =
      (1 / 2 : ℝ) • ∑ m : Fin N, ∫ ξ : ℝ, (‖ξ • l m - U‖ ^ 2 * f m ξ) • (ξ • l m - U) := by
  rw [dvdmHeatFlux_def, dvdmBracketVec_apply]

private lemma int_add {E : Type*} [NormedAddCommGroup E] {g h : ℝ → E}
    (hg : Integrable g) (hh : Integrable h) : Integrable (fun x ↦ g x + h x) := hg.add hh

private lemma int_sub {E : Type*} [NormedAddCommGroup E] {g h : ℝ → E}
    (hg : Integrable g) (hh : Integrable h) : Integrable (fun x ↦ g x - h x) := hg.sub hh

private lemma int_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    {g : ℝ → E} (hg : Integrable g) : Integrable (fun x ↦ c • g x) := hg.smul c

private lemma dvdmBracket_sub {N : ℕ} {g h : Fin N → ℝ → ℝ}
    (hg : ∀ m, Integrable (g m)) (hh : ∀ m, Integrable (h m)) :
    dvdmBracket (fun m ξ ↦ g m ξ - h m ξ) = dvdmBracket g - dvdmBracket h := by
  simp only [dvdmBracket_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ integral_sub (hg m) (hh m)

private lemma dvdmBracket_const_mul {N : ℕ} (c : ℝ) (g : Fin N → ℝ → ℝ) :
    dvdmBracket (fun m ξ ↦ c * g m ξ) = c * dvdmBracket g := by
  simp only [dvdmBracket_apply, integral_const_mul, Finset.mul_sum]

private lemma integrable_smul_elemMoment {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {g : Fin N → ℝ → ℝ} (hg0 : ∀ m, Integrable (g m))
    (hg1 : ∀ m, Integrable (fun ξ ↦ ξ * g m ξ))
    (hg2 : ∀ m, Integrable (fun ξ ↦ ξ ^ 2 * g m ξ)) (m : Fin N) :
    Integrable (fun ξ : ℝ ↦ g m ξ • dvdmElemMoment l m ξ) := by
  have h2 : Integrable (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * g m ξ) :=
    ((hg2 m).div_const 2).congr (Filter.Eventually.of_forall fun ξ ↦ by ring)
  refine ((dvdmSplitCLE D).symm.toContinuousLinearMap.integrable_comp
    ((hg0 m).prodMk (((hg1 m).smul_const (l m)).prodMk h2))).congr
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  apply dvdm_ext <;> simp [dvdmElemMoment_def, smul_smul, mul_comm]

private lemma integrable_heatFlux_integrand {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D)) {f : Fin N → ℝ → ℝ}
    (hf_int : ∀ m : Fin N, ∀ k : ℕ, k ≤ 3 → Integrable (fun ξ : ℝ ↦ ξ ^ k * f m ξ))
    (m : Fin N) :
    Integrable (fun ξ : ℝ ↦ (‖ξ • l m - U‖ ^ 2 * f m ξ) • (ξ • l m - U)) := by
  have h0 : Integrable (f m) := by simpa using hf_int m 0 (by omega)
  have h1 : Integrable (fun ξ : ℝ ↦ ξ * f m ξ) := by simpa using hf_int m 1 (by omega)
  have h2 := hf_int m 2 (by omega)
  have h3 := hf_int m 3 (by omega)
  let A : ℝ → ℝ := fun ξ ↦
    ‖l m‖ ^ 2 * (ξ ^ 3 * f m ξ) - 2 * ⟪l m, U⟫_ℝ * (ξ ^ 2 * f m ξ) + ‖U‖ ^ 2 * (ξ * f m ξ)
  let B : ℝ → ℝ := fun ξ ↦
    ‖l m‖ ^ 2 * (ξ ^ 2 * f m ξ) - 2 * ⟪l m, U⟫_ℝ * (ξ * f m ξ) + ‖U‖ ^ 2 * f m ξ
  have hA : Integrable A := int_add (int_sub (h3.const_mul _) (h2.const_mul _)) (h1.const_mul _)
  have hB : Integrable B := int_add (int_sub (h2.const_mul _) (h1.const_mul _)) (h0.const_mul _)
  refine (int_sub (hA.smul_const (l m)) (hB.smul_const U)).congr
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hns : ‖ξ • l m - U‖ ^ 2 = ‖l m‖ ^ 2 * ξ ^ 2 - 2 * ⟪l m, U⟫_ℝ * ξ + ‖U‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
    ring
  ext j; dsimp only [A, B]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hns]; ring

/-- **Euler-form macroscopic flux identity (Section 2.2, `eq:dvdm_consv`)**:
given unit directions `‖l m‖ = 1`, integrable moments up to degree 3, and
`dvdmMacroVec l f = (ρ, ρ • U, ρ * E)`, the spatial flux `dvdmMacroFlux hDx l f i` equals
`(ρ * U_i, ρ * U_i • U + P_i, ρ * E * U_i + ∑ j, P_{ij} * U_j + q_i)`. -/
theorem dvdmMacroFlux_eq_euler_form {D Dx N : ℕ} (hDx : Dx ≤ D)
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : ∀ m : Fin N, ‖l m‖ = 1)
    {f : Fin N → ℝ → ℝ}
    (hf_int : ∀ m : Fin N, ∀ k : ℕ, k ≤ 3 → Integrable (fun ξ : ℝ ↦ ξ ^ k * f m ξ))
    {ρ : ℝ} {U : EuclideanSpace ℝ (Fin D)} {E : ℝ}
    (hmacro : dvdmMacroVec l f = dvdmPack ρ (ρ • U) (ρ * E)) (i : Fin Dx) :
    dvdmMacroFlux hDx l f i =
      dvdmPack (ρ * U (Fin.castLE hDx i))
        ((ρ * U (Fin.castLE hDx i)) • U +
          WithLp.toLp 2 (dvdmStressTensor l U f (Fin.castLE hDx i)))
        (ρ * E * U (Fin.castLE hDx i) +
          ∑ j : Fin D, dvdmStressTensor l U f (Fin.castLE hDx i) j * U j +
          dvdmHeatFlux l U f (Fin.castLE hDx i)) := by
  let a : Fin D := Fin.castLE hDx i
  let g : Fin N → ℝ → ℝ := fun m ξ ↦ ξ * l m a * f m ξ
  have hi0 : ∀ m : Fin N, Integrable (f m) := fun m ↦ by simpa using hf_int m 0 (by omega)
  have hi1' : ∀ m : Fin N, Integrable (fun ξ : ℝ ↦ ξ * f m ξ) := fun m ↦ by
    simpa using hf_int m 1 (by omega)
  have hi2' : ∀ m : Fin N, Integrable (fun ξ : ℝ ↦ ξ ^ 2 * f m ξ) := fun m ↦ hf_int m 2 (by omega)
  have hi3' : ∀ m : Fin N, Integrable (fun ξ : ℝ ↦ ξ ^ 3 * f m ξ) := fun m ↦ hf_int m 3 (by omega)
  have hi1 : ∀ k : Fin D, ∀ m : Fin N, Integrable (fun ξ : ℝ ↦ ξ * l m k * f m ξ) := fun k m ↦
    ((hi1' m).const_mul (l m k)).congr (Filter.Eventually.of_forall fun ξ ↦ by ring)
  have hi2 : ∀ (k r : Fin D) (m : Fin N),
      Integrable (fun ξ : ℝ ↦ ξ * l m k * (ξ * l m r) * f m ξ) := fun k r m ↦
    (((hi2' m).const_mul (l m k)).const_mul (l m r)).congr
      (Filter.Eventually.of_forall fun ξ ↦ by ring)
  have hi3 : ∀ m : Fin N, Integrable (fun ξ : ℝ ↦ ξ * l m a * (ξ ^ 2 / 2) * f m ξ) := fun m ↦
    (((hi3' m).const_mul (l m a)).div_const 2).congr (Filter.Eventually.of_forall fun ξ ↦ by ring)
  have hf_mom : ∀ m : Fin N, Integrable (fun ξ ↦ f m ξ • dvdmElemMoment l m ξ) :=
    integrable_smul_elemMoment l hi0 hi1' hi2'
  have hg_mom : ∀ m : Fin N, Integrable (fun ξ ↦ g m ξ • dvdmElemMoment l m ξ) :=
    integrable_smul_elemMoment l (hi1 a)
      (fun m ↦ ((hi2' m).const_mul (l m a)).congr (Filter.Eventually.of_forall fun ξ ↦ by ring))
      (fun m ↦ ((hi3' m).const_mul (l m a)).congr (Filter.Eventually.of_forall fun ξ ↦ by ring))
  have h0 : dvdmBracket f = ρ := by
    rw [← dvdmHead_dvdmMacroVec l hf_mom, hmacro, dvdmHead_dvdmPack]
  have h1 : ∀ k : Fin D, dvdmBracket (fun m ξ ↦ ξ * l m k * f m ξ) = ρ * U k := fun k ↦ by
    have hmid := congrArg (fun α ↦ dvdmMid α k) hmacro
    rw [dvdmMid_dvdmMacroVec l hf_mom, dvdmMid_dvdmPack, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul] at hmid
    rw [← hmid, dvdmBracket_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by ring)
  have h2 : dvdmBracket (fun m ξ ↦ (ξ ^ 2 / 2) * f m ξ) = ρ * E := by
    have hlast := congrArg dvdmLast hmacro
    rw [dvdmLast_dvdmMacroVec l hf_mom, dvdmLast_dvdmPack] at hlast
    rwa [dvdmBracket_apply]
  have hP_int : ∀ (k r : Fin D) (m : Fin N),
      Integrable (fun ξ : ℝ ↦ (ξ * l m k - U k) * (ξ * l m r - U r) * f m ξ) := fun k r m ↦ by
    rw [show (fun ξ : ℝ ↦ (ξ * l m k - U k) * (ξ * l m r - U r) * f m ξ) = fun ξ ↦
        ξ * l m k * (ξ * l m r) * f m ξ - U k * (ξ * l m r * f m ξ) -
          (U r * (ξ * l m k * f m ξ) - (U k * U r) * f m ξ) from funext fun ξ ↦ by ring]
    exact int_sub (int_sub (hi2 k r m) ((hi1 r m).const_mul _))
      (int_sub ((hi1 k m).const_mul _) ((hi0 m).const_mul _))
  have hP_eq : ∀ j : Fin D,
      dvdmStressTensor l U f a j =
        dvdmBracket (fun m ξ ↦ ξ * l m a * (ξ * l m j) * f m ξ) - ρ * U a * U j := fun j ↦ by
    have heq : (fun m ξ ↦ (ξ * l m a - U a) * (ξ * l m j - U j) * f m ξ) = fun m ξ ↦
        (ξ * l m a * (ξ * l m j) * f m ξ - U a * (ξ * l m j * f m ξ)) -
          (U j * (ξ * l m a * f m ξ) - (U a * U j) * f m ξ) := by ext m ξ; ring
    rw [dvdmStressTensor_apply, heq,
      dvdmBracket_sub (fun m ↦ int_sub (hi2 a j m) ((hi1 j m).const_mul _))
        (fun m ↦ int_sub ((hi1 a m).const_mul _) ((hi0 m).const_mul _)),
      dvdmBracket_sub (hi2 a j) (fun m ↦ (hi1 j m).const_mul _),
      dvdmBracket_sub (fun m ↦ (hi1 a m).const_mul _) (fun m ↦ (hi0 m).const_mul _),
      dvdmBracket_const_mul, dvdmBracket_const_mul, dvdmBracket_const_mul, h0, h1 a, h1 j]
    ring
  rw [dvdmMacroFlux_def, ← dvdmMacroVec_def]
  refine dvdm_ext ?_ ?_ ?_
  · rw [dvdmHead_dvdmMacroVec l hg_mom, dvdmHead_dvdmPack]; exact h1 a
  · ext j
    have htoLp : (WithLp.toLp 2 (dvdmStressTensor l U f (Fin.castLE hDx i))).ofLp j =
        dvdmStressTensor l U f a j := rfl
    rw [dvdmMid_dvdmMacroVec l hg_mom, dvdmMid_dvdmPack, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, htoLp, hP_eq j, WithLp.ofLp_sum, Finset.sum_apply, dvdmBracket_apply]
    have hsum : (∑ m : Fin N, ((∫ ξ : ℝ, ξ * g m ξ) • l m) j) =
        ∑ m : Fin N, ∫ ξ : ℝ, ξ * l m a * (ξ * l m j) * f m ξ := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, ← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by dsimp only [g]; ring)
    rw [hsum]; ring
  · rw [dvdmLast_dvdmMacroVec l hg_mom, dvdmLast_dvdmPack]
    have hlast_eq : (∑ m : Fin N, ∫ ξ : ℝ, (ξ ^ 2 / 2) * g m ξ) =
        dvdmBracket (fun m ξ ↦ ξ * l m a * (ξ ^ 2 / 2) * f m ξ) := by
      rw [dvdmBracket_apply]
      exact Finset.sum_congr rfl fun m _ ↦
        integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by dsimp only [g]; ring)
    have hq_coord :
        dvdmHeatFlux l U f a =
          (1 / 2 : ℝ) *
            dvdmBracket (fun m ξ ↦ ‖ξ • l m - U‖ ^ 2 * (ξ * l m a - U a) * f m ξ) := by
      rw [dvdmHeatFlux_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
        dvdmBracket_apply]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      let clm : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single a (1 : ℝ))
      have hclm : ∀ v : EuclideanSpace ℝ (Fin D), clm v = v a := fun v ↦ by
        simp [clm, EuclideanSpace.inner_single_left]
      rw [← hclm, (clm.integral_comp_comm (integrable_heatFlux_integrand l U hf_int m)).symm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only; rw [hclm]; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have hnorm_sq : ∀ (m : Fin N) (ξ : ℝ),
        ‖ξ • l m - U‖ ^ 2 = ξ ^ 2 - 2 * (∑ j : Fin D, ξ * l m j * U j) + ‖U‖ ^ 2 := fun m ξ ↦ by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hl m, one_pow,
        mul_one, real_inner_smul_left, PiLp.inner_apply]
      congr 1; congr 1
      simp only [Finset.mul_sum, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hU2 : ‖U‖ ^ 2 = ∑ j : Fin D, U j ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    have hq_expand :
        (fun m ξ ↦ ‖ξ • l m - U‖ ^ 2 * (ξ * l m a - U a) * f m ξ) = fun m ξ ↦
          ((2 * (ξ * l m a * (ξ ^ 2 / 2) * f m ξ) - 2 * (U a * ((ξ ^ 2 / 2) * f m ξ))) -
            2 * ∑ j : Fin D, ((ξ * l m a - U a) * (ξ * l m j - U j) * f m ξ) * U j) -
            (‖U‖ ^ 2 * (ξ * l m a * f m ξ) - (‖U‖ ^ 2 * U a) * f m ξ) := by
      ext m ξ
      have hsum_alg :
          (∑ j : Fin D, ((ξ * l m a - U a) * (ξ * l m j - U j) * f m ξ) * U j) =
            (ξ * l m a - U a) * f m ξ * (∑ j : Fin D, ξ * l m j * U j) -
              (ξ * l m a - U a) * f m ξ * ‖U‖ ^ 2 := by
        rw [hU2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hnorm_sq m ξ, hsum_alg]; ring
    have h2_int : ∀ m : Fin N, Integrable (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * f m ξ) := fun m ↦
      ((hi2' m).div_const 2).congr (Filter.Eventually.of_forall fun ξ ↦ by ring)
    have hsum_int : ∀ m : Fin N, Integrable (fun ξ : ℝ ↦
        ∑ j : Fin D, ((ξ * l m a - U a) * (ξ * l m j - U j) * f m ξ) * U j) := fun m ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hP_int a j m).mul_const (U j)
    have hsum_br : dvdmBracket (fun m ξ ↦
        ∑ j : Fin D, ((ξ * l m a - U a) * (ξ * l m j - U j) * f m ξ) * U j) =
        ∑ j : Fin D, dvdmStressTensor l U f a j * U j := by
      rw [dvdmBracket_apply]
      simp_rw [integral_finsetSum Finset.univ fun j _ ↦ (hP_int a j _).mul_const (U j)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dvdmStressTensor_apply, dvdmBracket_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ integral_mul_const _ _
    have hq_calc :
        dvdmBracket (fun m ξ ↦ ‖ξ • l m - U‖ ^ 2 * (ξ * l m a - U a) * f m ξ) =
          2 * dvdmBracket (fun m ξ ↦ ξ * l m a * (ξ ^ 2 / 2) * f m ξ) -
            2 * (U a * dvdmBracket (fun m ξ ↦ (ξ ^ 2 / 2) * f m ξ)) -
            2 * ∑ j : Fin D, dvdmStressTensor l U f a j * U j -
            ‖U‖ ^ 2 * dvdmBracket (fun m ξ ↦ ξ * l m a * f m ξ) +
            (‖U‖ ^ 2 * U a) * dvdmBracket f := by
      rw [hq_expand,
        dvdmBracket_sub
          (fun m ↦ int_sub (int_sub ((hi3 m).const_mul 2) (((h2_int m).const_mul _).const_mul 2))
            ((hsum_int m).const_mul 2))
          (fun m ↦ int_sub ((hi1 a m).const_mul _) ((hi0 m).const_mul _)),
        dvdmBracket_sub
          (fun m ↦ int_sub ((hi3 m).const_mul 2) (((h2_int m).const_mul _).const_mul 2))
          (fun m ↦ (hsum_int m).const_mul 2),
        dvdmBracket_sub (fun m ↦ (hi3 m).const_mul 2)
          (fun m ↦ ((h2_int m).const_mul _).const_mul 2),
        dvdmBracket_sub (fun m ↦ (hi1 a m).const_mul _) (fun m ↦ (hi0 m).const_mul _),
        dvdmBracket_const_mul, dvdmBracket_const_mul, dvdmBracket_const_mul,
        dvdmBracket_const_mul, dvdmBracket_const_mul, dvdmBracket_const_mul, hsum_br]
      ring
    rw [hlast_eq, hq_coord, hq_calc, h0, h1 a, h2]; ring

private lemma fderiv_spatialProj {D Dx N : ℕ} (hDx : Dx ≤ D)
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (g : EuclideanSpace ℝ (Fin Dx) → ℝ)
    (x : EuclideanSpace ℝ (Fin Dx)) (ξ : ℝ) (m : Fin N) :
    fderiv ℝ g x (ξ • dvdmSpatialProj hDx (l m)) =
      ∑ i : Fin Dx, ξ * l m (Fin.castLE hDx i) * fderiv ℝ g x (EuclideanSpace.single i 1) := by
  have hsp : dvdmSpatialProj hDx (l m) =
      ∑ i : Fin Dx, l m (Fin.castLE hDx i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j; rw [dvdmSpatialProj_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp [EuclideanSpace.single, PiLp.single_apply]
  rw [hsp, Finset.smul_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, map_smul, smul_eq_mul, mul_assoc]

private lemma dvdmBracketVec_equil_sub_eq_zero {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) {α : EuclideanSpace ℝ (Fin (D + 2))}
    (hα : α ∈ dvdmDomain) {f : Fin N → ℝ → ℝ}
    (hf_mom : ∀ m : Fin N, Integrable (fun ξ ↦ f m ξ • dvdmElemMoment l m ξ))
    (h_eq : dvdmMacroVec l (dvdmExpEquil l α) = dvdmMacroVec l f) :
    dvdmBracketVec (fun m ξ ↦ (dvdmExpEquil l α m ξ - f m ξ) • dvdmElemMoment l m ξ) = 0 := by
  have hsub : (fun m ξ ↦ (dvdmExpEquil l α m ξ - f m ξ) • dvdmElemMoment l m ξ) =
      fun m ξ ↦ dvdmExpEquil l α m ξ • dvdmElemMoment l m ξ - f m ξ • dvdmElemMoment l m ξ := by
    ext m ξ k; simp [sub_smul]
  rw [hsub, dvdmBracketVec_sub (fun m ↦ integrable_dvdmExpEquil_smul_moment l hα m) hf_mom,
    ← dvdmMacroVec_def, ← dvdmMacroVec_def, h_eq, sub_self]

/-- **Macroscopic conservation laws (Theorem 2.3, `eq:dvdm_consv`)**:
any `IsDvdmBgkSolution` satisfies `∂_t ⟨m_L f_L⟩_L + ∑ i, ∂_{x_i} Flux_i = 0` under standard
dominated-derivative regularity for `(s, y, ξ) ↦ f m s y ξ` around `(t, x)`. -/
theorem dvdmBgk_macro_conservation {D Dx N : ℕ} {hDx : Dx ≤ D}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} {τ : ℝ}
    {f : Fin N → ℝ → EuclideanSpace ℝ (Fin Dx) → ℝ → ℝ}
    {α : ℝ → EuclideanSpace ℝ (Fin Dx) → EuclideanSpace ℝ (Fin (D + 2))}
    (hsol : IsDvdmBgkSolution hDx l τ f α) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin Dx))
    {st : Set ℝ} (hst : st ∈ 𝓝 t)
    (ht_meas : ∀ m : Fin N, ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun ξ ↦ f m s x ξ • dvdmElemMoment l m ξ) volume)
    (ht_deriv_meas : ∀ m : Fin N,
      AEStronglyMeasurable (fun ξ ↦ deriv (fun s ↦ f m s x ξ) t • dvdmElemMoment l m ξ) volume)
    (ht_bound : ∀ m : Fin N, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ ξ ∂volume, ∀ s ∈ st,
        ‖deriv (fun r ↦ f m r x ξ) s • dvdmElemMoment l m ξ‖ ≤ bound ξ)
    (ht_diff : ∀ m : Fin N, ∀ᵐ ξ ∂volume, ∀ s ∈ st,
      DifferentiableAt ℝ (fun r ↦ f m r x ξ) s)
    {sx : Set (EuclideanSpace ℝ (Fin Dx))} (hsx : sx ∈ 𝓝 x)
    (hx_flux_int : ∀ m : Fin N, ∀ i : Fin Dx,
      Integrable (fun ξ ↦ (ξ * l m (Fin.castLE hDx i) * f m t x ξ) • dvdmElemMoment l m ξ))
    (hx_meas : ∀ (i : Fin Dx) (m : Fin N), ∀ᶠ y in 𝓝 x,
      AEStronglyMeasurable
        (fun ξ ↦ (ξ * l m (Fin.castLE hDx i) * f m t y ξ) • dvdmElemMoment l m ξ) volume)
    (hx_deriv_meas : ∀ (i : Fin Dx) (m : Fin N),
      AEStronglyMeasurable (fun ξ ↦
        ContinuousLinearMap.smulRight (fderiv ℝ (fun y ↦ f m t y ξ) x)
          ((ξ * l m (Fin.castLE hDx i)) • dvdmElemMoment l m ξ)) volume)
    (hx_bound : ∀ (i : Fin Dx) (m : Fin N), ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ ξ ∂volume, ∀ y ∈ sx,
        ‖ContinuousLinearMap.smulRight (fderiv ℝ (fun z ↦ f m t z ξ) y)
          ((ξ * l m (Fin.castLE hDx i)) • dvdmElemMoment l m ξ)‖ ≤ bound ξ)
    (hx_diff : ∀ m : Fin N, ∀ᵐ ξ ∂volume, ∀ y ∈ sx,
      DifferentiableAt ℝ (fun z ↦ f m t z ξ) y) :
    deriv (fun s ↦ dvdmMacroVec l (fun m ξ ↦ f m s x ξ)) t +
      ∑ i : Fin Dx,
        fderiv ℝ (fun y ↦ dvdmMacroFlux hDx l (fun m ξ ↦ f m t y ξ) i) x
          (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  have ht_comm : ∀ m : Fin N,
      Integrable (fun ξ ↦ deriv (fun s ↦ f m s x ξ) t • dvdmElemMoment l m ξ) ∧
        HasDerivAt (fun s ↦ ∫ ξ : ℝ, f m s x ξ • dvdmElemMoment l m ξ)
          (∫ ξ : ℝ, deriv (fun s ↦ f m s x ξ) t • dvdmElemMoment l m ξ) t := fun m ↦ by
    obtain ⟨bound, hbound_int, hbound_le⟩ := ht_bound m
    exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) hst (ht_meas m)
      (hsol.integrable_moment ht x m) (ht_deriv_meas m) hbound_le hbound_int
      ((ht_diff m).mono fun ξ hξ s hs ↦ (hξ s hs).hasDerivAt.smul_const (dvdmElemMoment l m ξ))
  have ht_int : ∀ m : Fin N,
      Integrable (fun ξ ↦ deriv (fun s ↦ f m s x ξ) t • dvdmElemMoment l m ξ) :=
    fun m ↦ (ht_comm m).1
  have ht_deriv : HasDerivAt (fun s ↦ dvdmMacroVec l (fun m ξ ↦ f m s x ξ))
      (dvdmBracketVec (fun m ξ ↦ deriv (fun s ↦ f m s x ξ) t • dvdmElemMoment l m ξ)) t := by
    simp only [dvdmMacroVec_def, dvdmBracketVec_apply]
    exact HasDerivAt.fun_sum fun m _ ↦ (ht_comm m).2
  have hx_fderiv_m : ∀ (i : Fin Dx) (m : Fin N),
      Integrable (fun ξ ↦
        ContinuousLinearMap.smulRight (fderiv ℝ (fun y ↦ f m t y ξ) x)
          ((ξ * l m (Fin.castLE hDx i)) • dvdmElemMoment l m ξ)) ∧
      HasFDerivAt
        (fun y ↦ ∫ ξ : ℝ, (ξ * l m (Fin.castLE hDx i) * f m t y ξ) • dvdmElemMoment l m ξ)
        (∫ ξ : ℝ, ContinuousLinearMap.smulRight (fderiv ℝ (fun y ↦ f m t y ξ) x)
          ((ξ * l m (Fin.castLE hDx i)) • dvdmElemMoment l m ξ)) x := fun i m ↦ by
    obtain ⟨bound, hbound_int, hbound_le⟩ := hx_bound i m
    let G' : EuclideanSpace ℝ (Fin Dx) → ℝ →
        EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin (D + 2)) :=
      fun y ξ ↦ ContinuousLinearMap.smulRight (fderiv ℝ (fun z ↦ f m t z ξ) y)
        ((ξ * l m (Fin.castLE hDx i)) • dvdmElemMoment l m ξ)
    have hdiff_y : ∀ᵐ ξ ∂volume, ∀ y ∈ sx,
        HasFDerivAt
          (fun z ↦ (ξ * l m (Fin.castLE hDx i) * f m t z ξ) • dvdmElemMoment l m ξ)
          (G' y ξ) y :=
      (hx_diff m).mono fun ξ hξ y hy ↦ by
        have hsm : (fun z ↦ (ξ * l m (Fin.castLE hDx i) * f m t z ξ) • dvdmElemMoment l m ξ) =
            fun z ↦ f m t z ξ • ((ξ * l m (Fin.castLE hDx i)) • dvdmElemMoment l m ξ) := by
          ext z k
          simp only [PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hsm]
        exact (hξ y hy).hasFDerivAt.smul_const
          ((ξ * l m (Fin.castLE hDx i)) • dvdmElemMoment l m ξ)
    have hG'_int : Integrable (G' x) := by
      refine hbound_int.mono' (hx_deriv_meas i m) ?_
      filter_upwards [hbound_le] with ξ hξ
      exact hξ x (mem_of_mem_nhds hsx)
    refine ⟨hG'_int, ?_⟩
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) hsx (hx_meas i m)
      (hx_flux_int m i) (hx_deriv_meas i m) hbound_le hbound_int hdiff_y
  have hx_int : ∀ (i : Fin Dx) (m : Fin N),
      Integrable (fun ξ ↦
        (ξ * l m (Fin.castLE hDx i) *
          fderiv ℝ (fun y ↦ f m t y ξ) x (EuclideanSpace.single i 1)) •
        dvdmElemMoment l m ξ) := fun i m ↦ by
    let e_eval : (EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin (D + 2))) →L[ℝ]
        EuclideanSpace ℝ (Fin (D + 2)) :=
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (D + 2))) (EuclideanSpace.single i (1 : ℝ))
    refine (e_eval.integrable_comp (hx_fderiv_m i m).1).congr
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change ContinuousLinearMap.smulRight (fderiv ℝ (fun y ↦ f m t y ξ) x)
        ((ξ * l m (Fin.castLE hDx i)) • dvdmElemMoment l m ξ)
        (EuclideanSpace.single i (1 : ℝ)) = _
    rw [ContinuousLinearMap.smulRight_apply, smul_smul, mul_comm]
  have hx_fderiv : ∀ i : Fin Dx,
      fderiv ℝ (fun y ↦ dvdmMacroFlux hDx l (fun m ξ ↦ f m t y ξ) i) x
          (EuclideanSpace.single i (1 : ℝ)) =
        dvdmBracketVec (fun m ξ ↦
          (ξ * l m (Fin.castLE hDx i) *
            fderiv ℝ (fun y ↦ f m t y ξ) x (EuclideanSpace.single i 1)) •
          dvdmElemMoment l m ξ) := fun i ↦ by
    have hsum_deriv :
        HasFDerivAt (fun y ↦ dvdmMacroFlux hDx l (fun m ξ ↦ f m t y ξ) i)
          (∑ m : Fin N, ∫ ξ : ℝ, ContinuousLinearMap.smulRight (fderiv ℝ (fun y ↦ f m t y ξ) x)
            ((ξ * l m (Fin.castLE hDx i)) • dvdmElemMoment l m ξ)) x := by
      simp only [dvdmMacroFlux_apply]
      exact HasFDerivAt.fun_sum fun m _ ↦ (hx_fderiv_m i m).2
    rw [hsum_deriv.fderiv, sum_apply, dvdmBracketVec_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    let e_eval : (EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin (D + 2))) →L[ℝ]
        EuclideanSpace ℝ (Fin (D + 2)) :=
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (D + 2))) (EuclideanSpace.single i (1 : ℝ))
    have hcomm := e_eval.integral_comp_comm (hx_fderiv_m i m).1
    change e_eval (∫ ξ : ℝ, ContinuousLinearMap.smulRight (fderiv ℝ (fun y ↦ f m t y ξ) x)
        ((ξ * l m (Fin.castLE hDx i)) • dvdmElemMoment l m ξ)) = _
    rw [← hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change e_eval (ContinuousLinearMap.smulRight (fderiv ℝ (fun y ↦ f m t y ξ) x)
        ((ξ * l m (Fin.castLE hDx i)) • dvdmElemMoment l m ξ)) = _
    change ContinuousLinearMap.smulRight (fderiv ℝ (fun y ↦ f m t y ξ) x)
        ((ξ * l m (Fin.castLE hDx i)) • dvdmElemMoment l m ξ)
        (EuclideanSpace.single i (1 : ℝ)) = _
    rw [ContinuousLinearMap.smulRight_apply, smul_smul, mul_comm]
  rw [ht_deriv.deriv]
  simp_rw [hx_fderiv, dvdmBracketVec_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have hsum_int : ∀ m : Fin N,
      (∫ ξ : ℝ, deriv (fun s ↦ f m s x ξ) t • dvdmElemMoment l m ξ) +
          ∑ i : Fin Dx, ∫ ξ : ℝ,
            (ξ * l m (Fin.castLE hDx i) *
              fderiv ℝ (fun y ↦ f m t y ξ) x (EuclideanSpace.single i 1)) •
            dvdmElemMoment l m ξ =
        (1 / τ) • ∫ ξ : ℝ,
          (dvdmExpEquil l (α t x) m ξ - f m t x ξ) • dvdmElemMoment l m ξ := fun m ↦ by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hx_int i m,
      ← integral_add (ht_int m) (integrable_finsetSum Finset.univ fun i _ ↦ hx_int i m),
      ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← Finset.sum_smul, ← add_smul, ← fderiv_spatialProj hDx l (fun y ↦ f m t y ξ) x ξ m,
      hsol.pde ht x ξ m, smul_smul]
  simp_rw [hsum_int, ← Finset.smul_sum]
  rw [← dvdmBracketVec_apply (fun m ξ ↦
      (dvdmExpEquil l (α t x) m ξ - f m t x ξ) • dvdmElemMoment l m ξ),
    dvdmBracketVec_equil_sub_eq_zero l (hsol.mem_domain ht x)
      (hsol.integrable_moment ht x) (hsol.macroVec_eq ht x),
    smul_zero]

/-! ## Discrete $H$-Theorem (`eq:dvdm_Hthm`) -/

/-- Spatial entropy flux in coordinate direction `i : Fin Dx`:
`⟨ξ (l_L)_i (f_L log f_L - f_L)⟩_L`. -/
noncomputable def dvdmEntropyFlux {D Dx N : ℕ} (hDx : Dx ≤ D)
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (f : Fin N → ℝ → ℝ) (i : Fin Dx) : ℝ :=
  dvdmBracket (fun m ξ ↦
    ξ * l m (Fin.castLE hDx i) * (f m ξ * Real.log (f m ξ) - f m ξ))

theorem dvdmEntropyFlux_def {D Dx N : ℕ} (hDx : Dx ≤ D)
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (f : Fin N → ℝ → ℝ) (i : Fin Dx) :
    dvdmEntropyFlux hDx l f i =
      dvdmBracket (fun m ξ ↦
        ξ * l m (Fin.castLE hDx i) * (f m ξ * Real.log (f m ξ) - f m ξ)) := by rfl

@[simp, grind =]
theorem dvdmEntropyFlux_apply {D Dx N : ℕ} (hDx : Dx ≤ D)
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (f : Fin N → ℝ → ℝ) (i : Fin Dx) :
    dvdmEntropyFlux hDx l f i =
      ∑ m : Fin N, ∫ ξ : ℝ,
        ξ * l m (Fin.castLE hDx i) * (f m ξ * Real.log (f m ξ) - f m ξ) := by
  rw [dvdmEntropyFlux_def, dvdmBracket_apply]

private lemma dvdmCollision_mul_log_le {e f : ℝ} (he : 0 < e) (hf : 0 < f) :
    (e - f) * Real.log f ≤ (e - f) * Real.log e := by
  have hnonneg : 0 ≤ (e - f) * (Real.log e - Real.log f) := by
    rcases le_total f e with hfe | hef
    · exact mul_nonneg (sub_nonneg.mpr hfe) (sub_nonneg.mpr (Real.log_le_log hf hfe))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hef)
        (sub_nonpos.mpr (Real.log_le_log he hef))
  linarith

/-- Conservation orthogonality of the equilibrium collision logarithm:
`⟨(E_L - f_L) log E_L⟩_L = 0` when `dvdmMacroVec l E_L = dvdmMacroVec l f_L`. -/
theorem dvdmBracket_collision_mul_log_equil_eq_zero {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) {α : EuclideanSpace ℝ (Fin (D + 2))}
    (hα : α ∈ dvdmDomain) {f : Fin N → ℝ → ℝ}
    (hf_mom : ∀ m : Fin N, Integrable (fun ξ ↦ f m ξ • dvdmElemMoment l m ξ))
    (h_eq : dvdmMacroVec l (dvdmExpEquil l α) = dvdmMacroVec l f) :
    dvdmBracket (fun m ξ ↦
      (dvdmExpEquil l α m ξ - f m ξ) * Real.log (dvdmExpEquil l α m ξ)) = 0 := by
  have hdiff : ∀ m : Fin N,
      Integrable (fun ξ ↦ (dvdmExpEquil l α m ξ - f m ξ) • dvdmElemMoment l m ξ) := fun m ↦
    ((integrable_dvdmExpEquil_smul_moment l hα m).sub (hf_mom m)).congr
      (Filter.Eventually.of_forall fun _ ↦ (sub_smul _ _ _).symm)
  have hlog :
      (fun m ξ ↦ (dvdmExpEquil l α m ξ - f m ξ) * Real.log (dvdmExpEquil l α m ξ)) =
        fun m ξ ↦ ⟪α, (dvdmExpEquil l α m ξ - f m ξ) • dvdmElemMoment l m ξ⟫_ℝ := by
    ext m ξ; simp [dvdmExpEquil_apply, inner_smul_right]
  rw [hlog, ← inner_dvdmBracketVec α hdiff, dvdmBracketVec_equil_sub_eq_zero l hα hf_mom h_eq,
    inner_zero_right]

private lemma hasDerivAt_mul_log_sub {g : ℝ → ℝ} {g' s : ℝ} (hg : HasDerivAt g g' s)
    (hpos : 0 < g s) :
    HasDerivAt (fun r ↦ g r * Real.log (g r) - g r) (Real.log (g s) * g') s := by
  have hmul : HasDerivAt (fun r ↦ g r * Real.log (g r)) ((Real.log (g s) + 1) * g') s := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_mul_log hpos.ne').comp s hg
  refine (hmul.sub hg).congr_deriv ?_; ring

private lemma hasFDerivAt_mul_log_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {g' : E →L[ℝ] ℝ} {z : E} (hg : HasFDerivAt g g' z) (hpos : 0 < g z) :
    HasFDerivAt (fun y ↦ g y * Real.log (g y) - g y) (Real.log (g z) • g') z := by
  have hlog := (Real.hasDerivAt_mul_log hpos.ne').hasFDerivAt.comp z hg
  refine (hlog.sub hg).congr_fderiv ?_
  ext v
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul]
  ring

/-- **Discrete $H$-theorem (Theorem 2.3, `eq:dvdm_Hthm`)**:
any positive `IsDvdmBgkSolution` satisfies `∂_t H[f_L] + ∑ i, ∂_{x_i} J_i ≤ 0` under standard
dominated-derivative regularity for `(s, y, ξ) ↦ f m s y ξ` around `(t, x)`. -/
theorem dvdmBgk_hTheorem {D Dx N : ℕ} {hDx : Dx ≤ D}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} {τ : ℝ}
    {f : Fin N → ℝ → EuclideanSpace ℝ (Fin Dx) → ℝ → ℝ}
    {α : ℝ → EuclideanSpace ℝ (Fin Dx) → EuclideanSpace ℝ (Fin (D + 2))}
    (hsol : IsDvdmBgkSolution hDx l τ f α) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin Dx)) (hf_pos : ∀ m : Fin N, ∀ ξ : ℝ, 0 < f m t x ξ)
    {st : Set ℝ} (hst : st ∈ 𝓝 t)
    (ht_ent_int : ∀ m : Fin N,
      Integrable (fun ξ ↦ f m t x ξ * Real.log (f m t x ξ) - f m t x ξ))
    (ht_meas : ∀ m : Fin N, ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun ξ ↦ f m s x ξ * Real.log (f m s x ξ) - f m s x ξ) volume)
    (ht_deriv_meas : ∀ m : Fin N,
      AEStronglyMeasurable
        (fun ξ ↦ Real.log (f m t x ξ) * deriv (fun s ↦ f m s x ξ) t) volume)
    (ht_bound : ∀ m : Fin N, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ ξ ∂volume, ∀ s ∈ st,
        ‖Real.log (f m s x ξ) * deriv (fun r ↦ f m r x ξ) s‖ ≤ bound ξ)
    (ht_pos_st : ∀ m : Fin N, ∀ᵐ ξ ∂volume, ∀ s ∈ st, 0 < f m s x ξ)
    (ht_diff : ∀ m : Fin N, ∀ᵐ ξ ∂volume, ∀ s ∈ st,
      DifferentiableAt ℝ (fun r ↦ f m r x ξ) s)
    {sx : Set (EuclideanSpace ℝ (Fin Dx))} (hsx : sx ∈ 𝓝 x)
    (hx_flux_int : ∀ m : Fin N, ∀ i : Fin Dx,
      Integrable (fun ξ ↦
        ξ * l m (Fin.castLE hDx i) * (f m t x ξ * Real.log (f m t x ξ) - f m t x ξ)))
    (hx_meas : ∀ (i : Fin Dx) (m : Fin N), ∀ᶠ y in 𝓝 x,
      AEStronglyMeasurable (fun ξ ↦
        ξ * l m (Fin.castLE hDx i) * (f m t y ξ * Real.log (f m t y ξ) - f m t y ξ)) volume)
    (hx_deriv_meas : ∀ (i : Fin Dx) (m : Fin N),
      AEStronglyMeasurable (fun ξ ↦
        (ξ * l m (Fin.castLE hDx i) * Real.log (f m t x ξ)) •
          fderiv ℝ (fun y ↦ f m t y ξ) x) volume)
    (hx_bound : ∀ (i : Fin Dx) (m : Fin N), ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ ξ ∂volume, ∀ y ∈ sx,
        ‖(ξ * l m (Fin.castLE hDx i) * Real.log (f m t y ξ)) •
          fderiv ℝ (fun z ↦ f m t z ξ) y‖ ≤ bound ξ)
    (hx_pos_sx : ∀ m : Fin N, ∀ᵐ ξ ∂volume, ∀ y ∈ sx, 0 < f m t y ξ)
    (hx_diff : ∀ m : Fin N, ∀ᵐ ξ ∂volume, ∀ y ∈ sx,
      DifferentiableAt ℝ (fun z ↦ f m t z ξ) y) :
    deriv (fun s ↦ dvdmEntropy (fun m ξ ↦ f m s x ξ)) t +
      ∑ i : Fin Dx,
        fderiv ℝ (fun y ↦ dvdmEntropyFlux hDx l (fun m ξ ↦ f m t y ξ) i) x
          (EuclideanSpace.single i (1 : ℝ)) ≤ 0 := by
  have hτ : 0 < τ := hsol.pos_tau
  have ht_comm : ∀ m : Fin N,
      Integrable (fun ξ ↦ Real.log (f m t x ξ) * deriv (fun s ↦ f m s x ξ) t) ∧
        HasDerivAt (fun s ↦ ∫ ξ : ℝ, f m s x ξ * Real.log (f m s x ξ) - f m s x ξ)
          (∫ ξ : ℝ, Real.log (f m t x ξ) * deriv (fun s ↦ f m s x ξ) t) t := fun m ↦ by
    obtain ⟨bound, hbound_int, hbound_le⟩ := ht_bound m
    have hdiff_s : ∀ᵐ ξ ∂volume, ∀ s ∈ st,
        HasDerivAt (fun r ↦ f m r x ξ * Real.log (f m r x ξ) - f m r x ξ)
          (Real.log (f m s x ξ) * deriv (fun r ↦ f m r x ξ) s) s := by
      filter_upwards [ht_diff m, ht_pos_st m] with ξ hξ_d hξ_p s hs
      exact hasDerivAt_mul_log_sub (hξ_d s hs).hasDerivAt (hξ_p s hs)
    exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) hst (ht_meas m)
      (ht_ent_int m) (ht_deriv_meas m) hbound_le hbound_int hdiff_s
  have ht_int : ∀ m : Fin N,
      Integrable (fun ξ ↦ Real.log (f m t x ξ) * deriv (fun s ↦ f m s x ξ) t) :=
    fun m ↦ (ht_comm m).1
  have ht_deriv : HasDerivAt (fun s ↦ dvdmEntropy (fun m ξ ↦ f m s x ξ))
      (dvdmBracket (fun m ξ ↦ Real.log (f m t x ξ) * deriv (fun s ↦ f m s x ξ) t)) t := by
    simp only [dvdmEntropy_apply, dvdmBracket_apply]
    exact HasDerivAt.fun_sum fun m _ ↦ (ht_comm m).2
  have hx_fderiv_m : ∀ (i : Fin Dx) (m : Fin N),
      Integrable (fun ξ ↦
        (ξ * l m (Fin.castLE hDx i) * Real.log (f m t x ξ)) •
          fderiv ℝ (fun y ↦ f m t y ξ) x) ∧
      HasFDerivAt
        (fun y ↦ ∫ ξ : ℝ,
          ξ * l m (Fin.castLE hDx i) * (f m t y ξ * Real.log (f m t y ξ) - f m t y ξ))
        (∫ ξ : ℝ, (ξ * l m (Fin.castLE hDx i) * Real.log (f m t x ξ)) •
          fderiv ℝ (fun y ↦ f m t y ξ) x) x := fun i m ↦ by
    obtain ⟨bound, hbound_int, hbound_le⟩ := hx_bound i m
    let G' : EuclideanSpace ℝ (Fin Dx) → ℝ → EuclideanSpace ℝ (Fin Dx) →L[ℝ] ℝ :=
      fun y ξ ↦ (ξ * l m (Fin.castLE hDx i) * Real.log (f m t y ξ)) •
        fderiv ℝ (fun z ↦ f m t z ξ) y
    have hdiff_y : ∀ᵐ ξ ∂volume, ∀ y ∈ sx,
        HasFDerivAt
          (fun z ↦ ξ * l m (Fin.castLE hDx i) *
            (f m t z ξ * Real.log (f m t z ξ) - f m t z ξ))
          (G' y ξ) y := by
      filter_upwards [hx_diff m, hx_pos_sx m] with ξ hξ_d hξ_p y hy
      have hfd := (hasFDerivAt_mul_log_sub (hξ_d y hy).hasFDerivAt (hξ_p y hy)).const_mul
        (ξ * l m (Fin.castLE hDx i))
      refine hfd.congr_fderiv ?_
      ext v
      dsimp only [G']
      simp only [smul_apply, smul_eq_mul]
      ring
    have hG'_int : Integrable (G' x) := by
      refine hbound_int.mono' (hx_deriv_meas i m) ?_
      filter_upwards [hbound_le] with ξ hξ
      exact hξ x (mem_of_mem_nhds hsx)
    refine ⟨hG'_int, ?_⟩
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) hsx (hx_meas i m)
      (hx_flux_int m i) (hx_deriv_meas i m) hbound_le hbound_int hdiff_y
  have hx_int : ∀ (i : Fin Dx) (m : Fin N),
      Integrable (fun ξ ↦
        ξ * l m (Fin.castLE hDx i) *
          (Real.log (f m t x ξ) *
            fderiv ℝ (fun y ↦ f m t y ξ) x (EuclideanSpace.single i 1))) := fun i m ↦ by
    let e_eval : (EuclideanSpace ℝ (Fin Dx) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
    refine (e_eval.integrable_comp (hx_fderiv_m i m).1).congr
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change ((ξ * l m (Fin.castLE hDx i) * Real.log (f m t x ξ)) •
        fderiv ℝ (fun y ↦ f m t y ξ) x) (EuclideanSpace.single i (1 : ℝ)) = _
    simp only [smul_apply, smul_eq_mul, mul_assoc]
  have hx_fderiv : ∀ i : Fin Dx,
      fderiv ℝ (fun y ↦ dvdmEntropyFlux hDx l (fun m ξ ↦ f m t y ξ) i) x
          (EuclideanSpace.single i (1 : ℝ)) =
        dvdmBracket (fun m ξ ↦
          ξ * l m (Fin.castLE hDx i) *
            (Real.log (f m t x ξ) *
              fderiv ℝ (fun y ↦ f m t y ξ) x (EuclideanSpace.single i 1))) := fun i ↦ by
    have hsum_deriv :
        HasFDerivAt (fun y ↦ dvdmEntropyFlux hDx l (fun m ξ ↦ f m t y ξ) i)
          (∑ m : Fin N, ∫ ξ : ℝ, (ξ * l m (Fin.castLE hDx i) * Real.log (f m t x ξ)) •
            fderiv ℝ (fun y ↦ f m t y ξ) x) x := by
      simp only [dvdmEntropyFlux_apply]
      exact HasFDerivAt.fun_sum fun m _ ↦ (hx_fderiv_m i m).2
    rw [hsum_deriv.fderiv, sum_apply, dvdmBracket_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    let e_eval : (EuclideanSpace ℝ (Fin Dx) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
    have hcomm := e_eval.integral_comp_comm (hx_fderiv_m i m).1
    change e_eval (∫ ξ : ℝ, (ξ * l m (Fin.castLE hDx i) * Real.log (f m t x ξ)) •
        fderiv ℝ (fun y ↦ f m t y ξ) x) = _
    rw [← hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change ((ξ * l m (Fin.castLE hDx i) * Real.log (f m t x ξ)) •
        fderiv ℝ (fun y ↦ f m t y ξ) x) (EuclideanSpace.single i (1 : ℝ)) = _
    simp only [smul_apply, smul_eq_mul, mul_assoc]
  have h_pde_log : ∀ (m : Fin N) (ξ : ℝ),
      Real.log (f m t x ξ) * deriv (fun s ↦ f m s x ξ) t +
          ∑ i : Fin Dx, ξ * l m (Fin.castLE hDx i) *
            (Real.log (f m t x ξ) *
              fderiv ℝ (fun y ↦ f m t y ξ) x (EuclideanSpace.single i 1)) =
        (1 / τ) * ((dvdmExpEquil l (α t x) m ξ - f m t x ξ) * Real.log (f m t x ξ)) := by
    intro m ξ
    have hsum :
        (∑ i : Fin Dx, ξ * l m (Fin.castLE hDx i) *
            (Real.log (f m t x ξ) *
              fderiv ℝ (fun y ↦ f m t y ξ) x (EuclideanSpace.single i 1))) =
          Real.log (f m t x ξ) *
            fderiv ℝ (fun y ↦ f m t y ξ) x (ξ • dvdmSpatialProj hDx (l m)) := by
      rw [fderiv_spatialProj hDx l (fun y ↦ f m t y ξ) x ξ m, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, ← mul_add, hsol.pde ht x ξ m]; ring
  have hlhs_int : ∀ m : Fin N,
      Integrable (fun ξ : ℝ ↦
        (1 / τ) * ((dvdmExpEquil l (α t x) m ξ - f m t x ξ) * Real.log (f m t x ξ))) := fun m ↦ by
    rw [show (fun ξ ↦ (1 / τ) * ((dvdmExpEquil l (α t x) m ξ - f m t x ξ) *
        Real.log (f m t x ξ))) = fun ξ ↦ Real.log (f m t x ξ) * deriv (fun s ↦ f m s x ξ) t +
          ∑ i : Fin Dx, ξ * l m (Fin.castLE hDx i) *
            (Real.log (f m t x ξ) * fderiv ℝ (fun y ↦ f m t y ξ) x (EuclideanSpace.single i 1))
      from funext fun ξ ↦ (h_pde_log m ξ).symm]
    exact (ht_int m).add (integrable_finsetSum Finset.univ fun i _ ↦ hx_int i m)
  have hrhs_int : ∀ m : Fin N,
      Integrable (fun ξ : ℝ ↦
        (1 / τ) * ((dvdmExpEquil l (α t x) m ξ - f m t x ξ) *
          Real.log (dvdmExpEquil l (α t x) m ξ))) := fun m ↦ by
    have hdiff : Integrable (fun ξ : ℝ ↦
        (dvdmExpEquil l (α t x) m ξ - f m t x ξ) • dvdmElemMoment l m ξ) :=
      ((integrable_dvdmExpEquil_smul_moment l (hsol.mem_domain ht x) m).sub
        (hsol.integrable_moment ht x m)).congr
        (Filter.Eventually.of_forall fun _ ↦ (sub_smul _ _ _).symm)
    rw [show (fun ξ : ℝ ↦ (1 / τ) * ((dvdmExpEquil l (α t x) m ξ - f m t x ξ) *
          Real.log (dvdmExpEquil l (α t x) m ξ))) =
        fun ξ ↦ (1 / τ) * (innerSL ℝ (α t x))
          ((dvdmExpEquil l (α t x) m ξ - f m t x ξ) • dvdmElemMoment l m ξ)
      from funext fun ξ ↦ by simp [dvdmExpEquil_apply]]
    exact ((innerSL ℝ (α t x)).integrable_comp hdiff).const_mul (1 / τ)
  rw [ht_deriv.deriv]
  simp_rw [hx_fderiv, dvdmBracket_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have hlhs_eq :
      (∑ m : Fin N, ((∫ ξ : ℝ, Real.log (f m t x ξ) * deriv (fun s ↦ f m s x ξ) t) +
          ∑ i : Fin Dx, ∫ ξ : ℝ, ξ * l m (Fin.castLE hDx i) *
            (Real.log (f m t x ξ) *
              fderiv ℝ (fun y ↦ f m t y ξ) x (EuclideanSpace.single i 1)))) =
        ∑ m : Fin N, ∫ ξ : ℝ,
          (1 / τ) * ((dvdmExpEquil l (α t x) m ξ - f m t x ξ) * Real.log (f m t x ξ)) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hx_int i m,
        ← integral_add (ht_int m) (integrable_finsetSum Finset.univ fun i _ ↦ hx_int i m)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ h_pde_log m ξ)
  have hle :
      (∑ m : Fin N, ∫ ξ : ℝ,
          (1 / τ) * ((dvdmExpEquil l (α t x) m ξ - f m t x ξ) * Real.log (f m t x ξ))) ≤
        ∑ m : Fin N, ∫ ξ : ℝ,
          (1 / τ) * ((dvdmExpEquil l (α t x) m ξ - f m t x ξ) *
            Real.log (dvdmExpEquil l (α t x) m ξ)) :=
    Finset.sum_le_sum fun m _ ↦ integral_mono (hlhs_int m) (hrhs_int m) fun ξ ↦
      mul_le_mul_of_nonneg_left
        (dvdmCollision_mul_log_le (dvdmExpEquil_pos l (α t x) m ξ) (hf_pos m ξ))
        (div_nonneg zero_le_one hτ.le)
  have hrhs_zero :
      (∑ m : Fin N, ∫ ξ : ℝ,
          (1 / τ) * ((dvdmExpEquil l (α t x) m ξ - f m t x ξ) *
            Real.log (dvdmExpEquil l (α t x) m ξ))) = 0 := by
    simp_rw [integral_const_mul, ← Finset.mul_sum]
    have hz := dvdmBracket_collision_mul_log_equil_eq_zero l (hsol.mem_domain ht x)
      (hsol.integrable_moment ht x) (hsol.macroVec_eq ht x)
    rw [dvdmBracket_apply] at hz; rw [hz, mul_zero]
  linarith

end Papers.arxiv_2206_00572
