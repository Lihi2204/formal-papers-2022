module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Shabara, Ossama Abdelkhalik,
   "On The Dynamics Of Variable-Shape Wave Energy Converters", arXiv:2201.08942 (v2),
   https://arxiv.org/abs/2201.08942, DOI: https://doi.org/10.48550/arXiv.2201.08942. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Kinematics and Reference Frames for Spherical Variable-Shape WECs

Formalization of Section 1 and Section 2 (through Subsection 2.1) of Mohamed A. Shabara and
Ossama Abdelkhalik, *On The Dynamics Of Variable-Shape Wave Energy Converters*
(`arXiv:2201.08942v2`, `bare_jrnl_new_sample4.tex`), together with the `(6 + N)` generalized
coordinate index used throughout the multi-body/modal formulation.

## Main declarations

- **Generalized coordinate indexing**: `GeneralizedCoordIdx`, `generalizedCoordEquiv`.
- **Section 1 (Cummins heave equation & Yu–Falnes radiation)**: `cumminsExcitationForce`,
  `cumminsRadiationForce`, `IsCumminsHeaveSolution`, `cummins_added_mass_form`,
  `cumminsHeaveSolution_nonvacuity`, `IsRadiationStateRealization`,
  `radiation_stateSpace_duhamel`, `radiationStateRealization_nonvacuity`.
- **Section 2 (Frames, 3-2-1 Euler DCM, and flexible-shell transport)**: `passiveRot1`,
  `passiveRot2`, `passiveRot3`, `surfaceDCM`, `surfaceToBodyDCM`, `euler321DCM`,
  `undeformedSurfVec`, `axisymDisp`, `surfaceInertialPos`, `shellLeverSkew`, `shellVelBlockMat`,
  `hasDerivAt_surfaceInertialPos_in_body_frame`, `surfaceInertialPos_body_vel_eq`.

## Source correspondence

From `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`):
- Eq. (1): `cumminsExcitationForce`, `cumminsRadiationForce`, `IsCumminsHeaveSolution`,
  `cummins_added_mass_form`, `cumminsHeaveSolution_nonvacuity`.
- Eq. (2): `IsRadiationStateRealization`, `radiation_stateSpace_duhamel`,
  `radiationStateRealization_nonvacuity`.
- Section 2 (reference-frame definitions): `passiveRot1`, `passiveRot2`, `passiveRot3`,
  `surfaceDCM`, `surfaceToBodyDCM`, `euler321DCM`.
- Eq. (3): `axisymDisp`.
- Eqs. (4)–(11): `undeformedSurfVec`, `surfaceInertialPos`, `shellLeverSkew`, `shellVelBlockMat`,
  `hasDerivAt_surfaceInertialPos_in_body_frame`, `surfaceInertialPos_body_vel_eq`.
- Eq. (81): `GeneralizedCoordIdx`, `generalizedCoordEquiv`.
-/

public section

namespace Papers.arxiv_2201_08942

open Dynamics Matrix MeasureTheory
open scoped Matrix

/-! ### 0. Generalized Coordinate Indexing -/

section GeneralizedCoordIndex

/-- Index type for `(6 + N)` generalized coordinates: `3` translational, `3` Euler-angle
rotational, and `N` Rayleigh–Ritz modal coordinates. -/
abbrev GeneralizedCoordIdx (N : ℕ) : Type := (Fin 3 ⊕ Fin 3) ⊕ Fin N

/-- Canonical equivalence between `GeneralizedCoordIdx N` and `Fin (6 + N)`. -/
def generalizedCoordEquiv (N : ℕ) : GeneralizedCoordIdx N ≃ Fin (6 + N) :=
  (finSumFinEquiv.sumCongr (Equiv.refl (Fin N))).trans finSumFinEquiv

theorem generalizedCoordEquiv_def (N : ℕ) :
    generalizedCoordEquiv N = (finSumFinEquiv.sumCongr (Equiv.refl (Fin N))).trans finSumFinEquiv :=
  by rfl
@[simp, grind =] theorem generalizedCoordEquiv_trans (N : ℕ) (i : Fin 3) :
    generalizedCoordEquiv N (Sum.inl (Sum.inl i)) = Fin.castAdd N (Fin.castAdd 3 i)  := by rfl
@[simp, grind =] theorem generalizedCoordEquiv_rot (N : ℕ) (i : Fin 3) :
    generalizedCoordEquiv N (Sum.inl (Sum.inr i)) = Fin.castAdd N (Fin.natAdd 3 i)  := by rfl
@[simp, grind =] theorem generalizedCoordEquiv_modal (N : ℕ) (k : Fin N) :
    generalizedCoordEquiv N (Sum.inr k) = Fin.natAdd 6 k  := by rfl
@[simp, grind =] theorem generalizedCoordEquiv_symm_trans (N : ℕ) (i : Fin 3) :
    (generalizedCoordEquiv N).symm (Fin.castAdd N (Fin.castAdd 3 i)) = Sum.inl (Sum.inl i) :=
  (generalizedCoordEquiv N).symm_apply_apply (Sum.inl (Sum.inl i))
@[simp, grind =] theorem generalizedCoordEquiv_symm_rot (N : ℕ) (i : Fin 3) :
    (generalizedCoordEquiv N).symm (Fin.castAdd N (i.addNat 3)) = Sum.inl (Sum.inr i) := by
  rw [← Fin.natAdd_eq_addNat]
  exact (generalizedCoordEquiv N).symm_apply_apply (Sum.inl (Sum.inr i))
@[simp, grind =] theorem generalizedCoordEquiv_symm_modal (N : ℕ) (k : Fin N) :
    (generalizedCoordEquiv N).symm (Fin.natAdd 6 k) = Sum.inr k :=
  (generalizedCoordEquiv N).symm_apply_apply (Sum.inr k)


end GeneralizedCoordIndex


section CumminsAndRadiation

/-- Hydrodynamic heave excitation force $f_e(t, z) = \int_{-\infty}^{\infty} h_f(\tau)\,
\eta(t - \tau, z)\,d\tau$ from the Cummins impulse-response model. -/
noncomputable def cumminsExcitationForce (hf : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  ∫ τ, hf τ * η (t - τ) z

/-- Definitional expansion of `cumminsExcitationForce`. -/
theorem cumminsExcitationForce_def (hf : ℝ → ℝ) (η : ℝ → ℝ → ℝ) :
    cumminsExcitationForce hf η = fun t z ↦ ∫ τ, hf τ * η (t - τ) z  := by rfl

/-- Evaluation of `cumminsExcitationForce`. -/
@[simp, grind =]
theorem cumminsExcitationForce_apply (hf : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t z : ℝ) :
    cumminsExcitationForce hf η t z = ∫ τ, hf τ * η (t - τ) z  := by rfl

/-- Hydrodynamic heave radiation force $f_r(t) = -\mu \ddot{z}(t) -
\int_{-\infty}^{t} h_r(\tau)\,\dot{z}(t - \tau)\,d\tau$ from the Cummins equation. -/
noncomputable def cumminsRadiationForce (μ : ℝ) (hr : ℝ → ℝ) (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  -μ * deriv (deriv z) t - ∫ τ in Set.Iic t, hr τ * deriv z (t - τ)

/-- Definitional expansion of `cumminsRadiationForce`. -/
theorem cumminsRadiationForce_def (μ : ℝ) (hr : ℝ → ℝ) (z : ℝ → ℝ) :
    cumminsRadiationForce μ hr z =
      fun t ↦ -μ * deriv (deriv z) t - ∫ τ in Set.Iic t, hr τ * deriv z (t - τ)  := by rfl

/-- Evaluation of `cumminsRadiationForce`. -/
@[simp, grind =]
theorem cumminsRadiationForce_apply (μ : ℝ) (hr : ℝ → ℝ) (z : ℝ → ℝ) (t : ℝ) :
    cumminsRadiationForce μ hr z t =
      -μ * deriv (deriv z) t - ∫ τ in Set.Iic t, hr τ * deriv z (t - τ)  := by rfl

/-- Predicate expressing the 1-DoF fixed-shape buoy Cummins equation of motion in heave:
$m \ddot{z}(t) = f_e(t, z(t)) + f_s(t) + f_r(t) - u(t)$. -/
def IsCumminsHeaveSolution (m μ : ℝ) (hf hr : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (fs u z : ℝ → ℝ) : Prop :=
  ∀ t, m * deriv (deriv z) t =
    cumminsExcitationForce hf η t (z t) + fs t + cumminsRadiationForce μ hr z t - u t

/-- Definitional expansion of `IsCumminsHeaveSolution`. -/
theorem isCumminsHeaveSolution_def (m μ : ℝ) (hf hr : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (fs u z : ℝ → ℝ) :
    IsCumminsHeaveSolution m μ hf hr η fs u z =
      (∀ t, m * deriv (deriv z) t =
        cumminsExcitationForce hf η t (z t) + fs t + cumminsRadiationForce μ hr z t - u t)  :=
  by rfl

/-- Characterization of `IsCumminsHeaveSolution`. -/
@[grind =]
theorem isCumminsHeaveSolution_iff {m μ : ℝ} {hf hr : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    {fs u z : ℝ → ℝ} :
    IsCumminsHeaveSolution m μ hf hr η fs u z ↔
      ∀ t, m * deriv (deriv z) t =
        cumminsExcitationForce hf η t (z t) + fs t + cumminsRadiationForce μ hr z t - u t :=
  by exact Iff.rfl

/-- Added-mass rearrangement of the Cummins heave equation: moving $-\mu \ddot{z}(t)$ to the
left-hand side yields $(m + \mu)\ddot{z}(t) = f_e(t, z(t)) + f_s(t) -
\int_{-\infty}^t h_r(\tau)\dot{z}(t - \tau)\,d\tau - u(t)$. -/
theorem cummins_added_mass_form {m μ : ℝ} {hf hr : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    {fs u z : ℝ → ℝ} (hsol : IsCumminsHeaveSolution m μ hf hr η fs u z) (t : ℝ) :
    (m + μ) * deriv (deriv z) t =
      cumminsExcitationForce hf η t (z t) + fs t -
        (∫ τ in Set.Iic t, hr τ * deriv z (t - τ)) - u t := by
  have ht := hsol t
  rw [cumminsRadiationForce_apply] at ht
  linarith

/-- Unconditional non-vacuity witness for `IsCumminsHeaveSolution` and `cummins_added_mass_form` on
an oscillatory heave trajectory $z(t) = \sin t$ with positive mass, added mass, restoring force,
and control force. -/
theorem cumminsHeaveSolution_nonvacuity :
    let m : ℝ := 1
    let μ : ℝ := 1 / 2
    let hf : ℝ → ℝ := 0
    let hr : ℝ → ℝ := 0
    let η : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let fs : ℝ → ℝ := Real.sin
    let u : ℝ → ℝ := fun t ↦ (5 / 2 : ℝ) * Real.sin t
    let z : ℝ → ℝ := Real.sin
    IsCumminsHeaveSolution m μ hf hr η fs u z ∧
      z (Real.pi / 2) = 1 ∧
      z ≠ 0 := by
  intro m μ hf hr η fs u z
  have hsol : IsCumminsHeaveSolution m μ hf hr η fs u z := by
    intro t
    have hdz : deriv Real.sin = Real.cos := by
      ext s; exact (Real.hasDerivAt_sin s).deriv
    have hddz : deriv (deriv Real.sin) t = -Real.sin t := by
      rw [hdz]; exact (Real.hasDerivAt_cos t).deriv
    simp only [m, μ, hf, hr, η, fs, u, z, cumminsExcitationForce_apply,
      cumminsRadiationForce_apply, Pi.zero_apply, zero_mul, integral_zero, sub_zero, hddz]
    ring
  refine ⟨hsol, Real.sin_pi_div_two, fun h0 ↦ ?_⟩
  have hpi := congrFun h0 (Real.pi / 2)
  simp only [z, Real.sin_pi_div_two, Pi.zero_apply] at hpi
  norm_num at hpi

/-- Yu–Falnes finite-dimensional state-space realization of the radiation force:
$\dot{\vec{x}}_r = A_r \vec{x}_r + B_r \dot{z}$ and $f_r = C_r \cdot \vec{x}_r$. -/
def IsRadiationStateRealization {N : ℕ} (Ar : Matrix (Fin N) (Fin N) ℝ)
    (Br Cr : Fin N → ℝ) (z : ℝ → ℝ) (xr : ℝ → Fin N → ℝ) (fr : ℝ → ℝ) : Prop :=
  ∀ t, (∀ i, HasDerivAt (fun s ↦ xr s i) ((Ar *ᵥ xr t + deriv z t • Br) i) t) ∧
    fr t = dotProduct Cr (xr t)

/-- Definitional expansion of `IsRadiationStateRealization`. -/
theorem isRadiationStateRealization_def {N : ℕ} (Ar : Matrix (Fin N) (Fin N) ℝ)
    (Br Cr : Fin N → ℝ) (z : ℝ → ℝ) (xr : ℝ → Fin N → ℝ) (fr : ℝ → ℝ) :
    IsRadiationStateRealization Ar Br Cr z xr fr =
      (∀ t, (∀ i, HasDerivAt (fun s ↦ xr s i) ((Ar *ᵥ xr t + deriv z t • Br) i) t) ∧
        fr t = dotProduct Cr (xr t))  := by rfl

/-- Characterization of `IsRadiationStateRealization`. -/
@[grind =]
theorem isRadiationStateRealization_iff {N : ℕ} {Ar : Matrix (Fin N) (Fin N) ℝ}
    {Br Cr : Fin N → ℝ} {z : ℝ → ℝ} {xr : ℝ → Fin N → ℝ} {fr : ℝ → ℝ} :
    IsRadiationStateRealization Ar Br Cr z xr fr ↔
      ∀ t, (∀ i, HasDerivAt (fun s ↦ xr s i) ((Ar *ᵥ xr t + deriv z t • Br) i) t) ∧
        fr t = dotProduct Cr (xr t)  := by exact Iff.rfl

/-- **Duhamel convolution theorem** for the Yu–Falnes radiation state-space realization: if
$z$ is $C^1$, $(A_r, B_r, C_r)$ realizes $f_r$ via $\vec{x}_r$, and $\vec{x}_r(t_0) = 0$, then
$f_r(t) = \int_{t_0}^{t} (C_r \cdot \exp((t - s) A_r) B_r)\,\dot{z}(s)\,ds$. -/
theorem radiation_stateSpace_duhamel {N : ℕ} {Ar : Matrix (Fin N) (Fin N) ℝ}
    {Br Cr : Fin N → ℝ} {z : ℝ → ℝ} {xr : ℝ → Fin N → ℝ} {fr : ℝ → ℝ} {t₀ t : ℝ}
    (hz : ContDiff ℝ 1 z) (hsol : IsRadiationStateRealization Ar Br Cr z xr fr)
    (hinit : xr t₀ = 0) :
    fr t = ∫ s in t₀..t, dotProduct Cr (NormedSpace.exp ((t - s) • Ar) *ᵥ Br) * deriv z s := by
  let F : ℝ → Fin N → ℝ := fun s ↦ NormedSpace.exp ((t - s) • Ar) *ᵥ xr s
  have hE_deriv : ∀ s i j,
      HasDerivAt (fun r ↦ NormedSpace.exp ((t - r) • Ar) i j)
        ((-(NormedSpace.exp ((t - s) • Ar) * Ar)) i j) s := fun s i j ↦ by
    have hcomp := (hasDerivAt_exp_smul_entry Ar (t - s) i j).comp s
      ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    refine hcomp.congr_deriv ?_
    simp only [Matrix.neg_apply, zero_sub, mul_neg, mul_one]
  have hF_deriv : ∀ s,
      HasDerivAt F (deriv z s • (NormedSpace.exp ((t - s) • Ar) *ᵥ Br)) s := fun s ↦ by
    have hxr : HasDerivAt xr (Ar *ᵥ xr s + deriv z s • Br) s :=
      hasDerivAt_pi.mpr (hsol s).1
    refine (hasDerivAt_mulVec_frame (hE_deriv s) hxr).congr_deriv ?_
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
    abel
  have hdot_deriv : ∀ s,
      HasDerivAt (fun r ↦ dotProduct Cr (F r))
        (dotProduct Cr (NormedSpace.exp ((t - s) • Ar) *ᵥ Br) * deriv z s) s := fun s ↦ by
    refine (hasDerivAt_dotProduct (hasDerivAt_const s Cr) (hF_deriv s)).congr_deriv ?_
    rw [zero_dotProduct, zero_add, dotProduct_smul, smul_eq_mul, mul_comm]
  have hG_deriv : ∀ s,
      HasDerivAt (fun r ↦ NormedSpace.exp ((t - r) • Ar) *ᵥ Br)
        ((-(NormedSpace.exp ((t - s) • Ar) * Ar)) *ᵥ Br) s := fun s ↦ by
    refine (hasDerivAt_mulVec_frame (hE_deriv s) (hasDerivAt_const s Br)).congr_deriv ?_
    rw [Matrix.mulVec_zero, zero_add]
  have hcont_dot : Continuous (fun s ↦ dotProduct Cr (NormedSpace.exp ((t - s) • Ar) *ᵥ Br)) :=
    continuous_iff_continuousAt.mpr fun s ↦
      ((hasDerivAt_dotProduct (hasDerivAt_const s Cr) (hG_deriv s)).continuousAt)
  have hcont_integrand :
      Continuous (fun s ↦ dotProduct Cr (NormedSpace.exp ((t - s) • Ar) *ᵥ Br) * deriv z s) :=
    hcont_dot.mul (hz.continuous_deriv le_rfl)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hdot_deriv s) (hcont_integrand.intervalIntegrable t₀ t)
  have hFt : F t = xr t := by
    simp only [F, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  have hFt0 : F t₀ = 0 := by
    simp only [F, hinit, Matrix.mulVec_zero]
  rw [hint, hFt, hFt0, dotProduct_zero, sub_zero, (hsol t).2]

/-- Unconditional non-vacuity witness for `IsRadiationStateRealization` and
`radiation_stateSpace_duhamel` on a two-state diagonal exponential realization with zero initial
state and nonzero output. -/
theorem radiationStateRealization_nonvacuity :
    let Ar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
    let Br : Fin 2 → ℝ := ![1, 1]
    let Cr : Fin 2 → ℝ := ![1, 2]
    let z : ℝ → ℝ := id
    let xr : ℝ → Fin 2 → ℝ := fun t ↦ ![1 - Real.exp (-t), (1 - Real.exp (-2 * t)) / 2]
    let fr : ℝ → ℝ := fun t ↦ (1 - Real.exp (-t)) + (1 - Real.exp (-2 * t))
    ContDiff ℝ 1 z ∧
      IsRadiationStateRealization Ar Br Cr z xr fr ∧
      xr 0 = 0 ∧
      fr 1 ≠ 0 := by
  intro Ar Br Cr z xr fr
  have hz : ContDiff ℝ 1 z := contDiff_id
  have hsol : IsRadiationStateRealization Ar Br Cr z xr fr := by
    intro t
    have hdz : deriv z t = 1 := by simp [z]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · have hd0 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
          have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
            convert (hasDerivAt_id t).neg.exp using 1 <;> simp [id]
          convert (hasDerivAt_const t (1 : ℝ)).sub hexp using 1; simp
        refine hd0.congr_deriv ?_
        simp only [Ar, Br, xr, hdz, Fin.zero_eta, Fin.isValue, Pi.add_apply, Matrix.mulVec_diagonal,
          Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, one_mul]
        ring
      · have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-2 * s)) / 2) (Real.exp (-2 * t)) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
            convert (hasDerivAt_id t).const_mul (-2) using 1 <;> simp
          have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t :=
            hlin.exp
          convert ((hasDerivAt_const t (1 : ℝ)).sub hexp).div_const 2 using 1; simp
        refine hd1.congr_deriv ?_
        simp only [Ar, Br, xr, hdz, Fin.mk_one, Fin.isValue, Pi.add_apply, Matrix.mulVec_diagonal,
          Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, one_mul]
        ring
    · simp only [Cr, xr, fr, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
  have hinit : xr 0 = 0 := by
    ext i; fin_cases i <;> simp [xr]
  have hfr1 : fr 1 ≠ 0 := by
    have h1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h2 : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hpos : 0 < fr 1 := by simp only [fr, mul_one]; linarith
    exact hpos.ne'
  exact ⟨hz, hsol, hinit, hfr1⟩

end CumminsAndRadiation

/-! ### 2. Reference Frames, 3-2-1 Euler DCM, and Flexible-Shell Kinematics -/

section ReferenceFramesAndKinematics

/-- Passive fundamental coordinate transformation about axis `1` (`x`-axis) by angle `x`:
$C_1(x) = R_x(x)^\mathsf{T}$. -/
noncomputable def passiveRot1 (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (rotMatX x)ᵀ

/-- Definitional expansion of `passiveRot1`. -/
theorem passiveRot1_def (x : ℝ) : passiveRot1 x = (rotMatX x)ᵀ  := by rfl

/-- Entry `(i, j)` of `passiveRot1 x`. -/
@[simp, grind =]
theorem passiveRot1_apply (x : ℝ) (i j : Fin 3) :
    passiveRot1 x i j = match i, j with
      | 0, 0 => 1
      | 1, 1 => Real.cos x
      | 1, 2 => Real.sin x
      | 2, 1 => -Real.sin x
      | 2, 2 => Real.cos x
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [passiveRot1_def]

/-- Passive rotation about axis `1` by angle `0` is the identity matrix. -/
@[simp]
theorem passiveRot1_zero : passiveRot1 0 = 1 := by
  simp [passiveRot1_def]

/-- The transpose of `passiveRot1 x` is `Dynamics.rotMatX x`. -/
@[simp]
theorem passiveRot1_transpose (x : ℝ) : (passiveRot1 x)ᵀ = rotMatX x := by
  simp [passiveRot1_def]

/-- Every `passiveRot1 x` lies in `SO(3)`. -/
theorem passiveRot1_mem_specialOrthogonalGroup (x : ℝ) :
    passiveRot1 x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  transpose_mem_specialOrthogonalGroup (rotMatX_mem_specialOrthogonalGroup x)

/-- Passive fundamental coordinate transformation about axis `2` (`y`-axis) by angle `x`:
$C_2(x) = R_y(x)^\mathsf{T}$. -/
noncomputable def passiveRot2 (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (rotMatY x)ᵀ

/-- Definitional expansion of `passiveRot2`. -/
theorem passiveRot2_def (x : ℝ) : passiveRot2 x = (rotMatY x)ᵀ  := by rfl

/-- Entry `(i, j)` of `passiveRot2 x`. -/
@[simp, grind =]
theorem passiveRot2_apply (x : ℝ) (i j : Fin 3) :
    passiveRot2 x i j = match i, j with
      | 0, 0 => Real.cos x
      | 0, 2 => -Real.sin x
      | 1, 1 => 1
      | 2, 0 => Real.sin x
      | 2, 2 => Real.cos x
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [passiveRot2_def]

/-- Passive rotation about axis `2` by angle `0` is the identity matrix. -/
@[simp]
theorem passiveRot2_zero : passiveRot2 0 = 1 := by
  simp [passiveRot2_def]

/-- The transpose of `passiveRot2 x` is `Dynamics.rotMatY x`. -/
@[simp]
theorem passiveRot2_transpose (x : ℝ) : (passiveRot2 x)ᵀ = rotMatY x := by
  simp [passiveRot2_def]

/-- Every `passiveRot2 x` lies in `SO(3)`. -/
theorem passiveRot2_mem_specialOrthogonalGroup (x : ℝ) :
    passiveRot2 x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  transpose_mem_specialOrthogonalGroup (rotMatY_mem_specialOrthogonalGroup x)

/-- Passive fundamental coordinate transformation about axis `3` (`z`-axis) by angle `x`:
$C_3(x) = R_z(x)^\mathsf{T}$. -/
noncomputable def passiveRot3 (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (rotMatZ x)ᵀ

/-- Definitional expansion of `passiveRot3`. -/
theorem passiveRot3_def (x : ℝ) : passiveRot3 x = (rotMatZ x)ᵀ  := by rfl

/-- Entry `(i, j)` of `passiveRot3 x`. -/
@[simp, grind =]
theorem passiveRot3_apply (x : ℝ) (i j : Fin 3) :
    passiveRot3 x i j = match i, j with
      | 0, 0 => Real.cos x
      | 0, 1 => Real.sin x
      | 1, 0 => -Real.sin x
      | 1, 1 => Real.cos x
      | 2, 2 => 1
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [passiveRot3_def]

/-- Passive rotation about axis `3` by angle `0` is the identity matrix. -/
@[simp]
theorem passiveRot3_zero : passiveRot3 0 = 1 := by
  simp [passiveRot3_def]

/-- The transpose of `passiveRot3 x` is `Dynamics.rotMatZ x`. -/
@[simp]
theorem passiveRot3_transpose (x : ℝ) : (passiveRot3 x)ᵀ = rotMatZ x := by
  simp [passiveRot3_def]

/-- Every `passiveRot3 x` lies in `SO(3)`. -/
theorem passiveRot3_mem_specialOrthogonalGroup (x : ℝ) :
    passiveRot3 x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  transpose_mem_specialOrthogonalGroup (rotMatZ_mem_specialOrthogonalGroup x)

/-- Spherical surface coordinate transformation matrix from the body frame $\hat{s}$ to the
undeformed local surface frame $\hat{e}$: $C_{es}(\phi, \theta) = C_2(\phi) C_3(\theta)$. -/
noncomputable def surfaceDCM (φ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  passiveRot2 φ * passiveRot3 θ

/-- Definitional expansion of `surfaceDCM`. -/
theorem surfaceDCM_def (φ θ : ℝ) : surfaceDCM φ θ = passiveRot2 φ * passiveRot3 θ  := by rfl

/-- Entry `(i, j)` of `surfaceDCM φ θ`. -/
@[simp, grind =]
theorem surfaceDCM_apply (φ θ : ℝ) (i j : Fin 3) :
    surfaceDCM φ θ i j = (passiveRot2 φ * passiveRot3 θ) i j  := by rfl

/-- Every `surfaceDCM φ θ` lies in `SO(3)`. -/
theorem surfaceDCM_mem_specialOrthogonalGroup (φ θ : ℝ) :
    surfaceDCM φ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _ (passiveRot2_mem_specialOrthogonalGroup φ)
    (passiveRot3_mem_specialOrthogonalGroup θ)

/-- Coordinate transformation matrix from the undeformed surface frame $\hat{e}$ to the body
frame $\hat{s}$: $C_{se}(\phi, \theta) = C_{es}(\phi, \theta)^\mathsf{T}$. -/
noncomputable def surfaceToBodyDCM (φ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (surfaceDCM φ θ)ᵀ

/-- Definitional expansion of `surfaceToBodyDCM`. -/
theorem surfaceToBodyDCM_def (φ θ : ℝ) : surfaceToBodyDCM φ θ = (surfaceDCM φ θ)ᵀ  := by rfl

/-- Entry `(i, j)` of `surfaceToBodyDCM φ θ`. -/
@[simp, grind =]
theorem surfaceToBodyDCM_apply (φ θ : ℝ) (i j : Fin 3) :
    surfaceToBodyDCM φ θ i j = (surfaceDCM φ θ)ᵀ i j  := by rfl

/-- Active factorization $C_{se}(\phi, \theta) = R_z(\theta) R_y(\phi)$. -/
theorem surfaceToBodyDCM_eq_rotMatZ_mul_rotMatY (φ θ : ℝ) :
    surfaceToBodyDCM φ θ = rotMatZ θ * rotMatY φ := by
  rw [surfaceToBodyDCM_def, surfaceDCM_def, Matrix.transpose_mul, passiveRot3_transpose,
    passiveRot2_transpose]

/-- Every `surfaceToBodyDCM φ θ` lies in `SO(3)`. -/
theorem surfaceToBodyDCM_mem_specialOrthogonalGroup (φ θ : ℝ) :
    surfaceToBodyDCM φ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  transpose_mem_specialOrthogonalGroup (surfaceDCM_mem_specialOrthogonalGroup φ θ)

/-- Action of $C_{se}(\phi, \theta)$ on the undeformed radial vector $r\hat{e}_3 = [0, 0, r]^T$:
$C_{se}(\phi, \theta)[0, 0, r]^T = [r \sin\phi \cos\theta, r \sin\phi \sin\theta, r \cos\phi]^T$. -/
theorem surfaceToBodyDCM_mulVec_undeformed (φ θ r : ℝ) :
    surfaceToBodyDCM φ θ *ᵥ ![0, 0, r] =
      ![r * Real.sin φ * Real.cos θ, r * Real.sin φ * Real.sin θ, r * Real.cos φ] := by
  ext i
  fin_cases i <;>
    simp only [surfaceToBodyDCM_eq_rotMatZ_mul_rotMatY, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.mul_apply, rotMatZ_apply, rotMatY_apply, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

/-- The 3-2-1 Euler-angle direction cosine matrix from the inertial frame $\hat{a}$ to the body
frame $\hat{s}$: $C_{sa}(\alpha, \beta, \gamma) = C_1(\alpha) C_2(\beta) C_3(\gamma)$. -/
noncomputable def euler321DCM (α β γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  passiveRot1 α * passiveRot2 β * passiveRot3 γ

/-- Definitional expansion of `euler321DCM`. -/
theorem euler321DCM_def (α β γ : ℝ) :
    euler321DCM α β γ = passiveRot1 α * passiveRot2 β * passiveRot3 γ  := by rfl

/-- Entry `(i, j)` of `euler321DCM α β γ`. -/
@[simp, grind =]
theorem euler321DCM_apply (α β γ : ℝ) (i j : Fin 3) :
    euler321DCM α β γ i j = (passiveRot1 α * passiveRot2 β * passiveRot3 γ) i j  := by rfl

/-- Every `euler321DCM α β γ` lies in `SO(3)`. -/
theorem euler321DCM_mem_specialOrthogonalGroup (α β γ : ℝ) :
    euler321DCM α β γ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (passiveRot1_mem_specialOrthogonalGroup α)
      (passiveRot2_mem_specialOrthogonalGroup β))
    (passiveRot3_mem_specialOrthogonalGroup γ)

/-- Undeformed surface position vector in the $\hat{e}$ frame: ${}^e\vec{r}_{cs} = [0, 0, r]^T$. -/
def undeformedSurfVec (r : ℝ) : Fin 3 → ℝ := ![0, 0, r]

/-- Definitional expansion of `undeformedSurfVec`. -/
theorem undeformedSurfVec_def (r : ℝ) : undeformedSurfVec r = ![0, 0, r]  := by rfl

/-- Coordinate `i` of `undeformedSurfVec r`. -/
@[simp, grind =]
theorem undeformedSurfVec_apply (r : ℝ) (i : Fin 3) :
    undeformedSurfVec r i = ![0, 0, r] i  := by rfl

/-- Axisymmetric shell displacement vector in the $\hat{e}$ frame:
${}^e\vec{r}_{dmc}(\phi, t) = [u(\phi, t), 0, v(\phi, t)]^T$. -/
def axisymDisp (u v : ℝ → ℝ → ℝ) (φ t : ℝ) : Fin 3 → ℝ := ![u φ t, 0, v φ t]

/-- Definitional expansion of `axisymDisp`. -/
theorem axisymDisp_def (u v : ℝ → ℝ → ℝ) (φ t : ℝ) :
    axisymDisp u v φ t = ![u φ t, 0, v φ t]  := by rfl

/-- Coordinate `i` of `axisymDisp u v φ t`. -/
@[simp, grind =]
theorem axisymDisp_apply (u v : ℝ → ℝ → ℝ) (φ t : ℝ) (i : Fin 3) :
    axisymDisp u v φ t i = ![u φ t, 0, v φ t] i  := by rfl

/-- Inertial position vector ${}^a\vec{r}_{dma}$ of a deformed spherical-shell surface element
in the $\hat{a}$ frame:
$\vec{r}_{dma} = \vec{r}_{sa} + C_{sa}^T C_{se} ({}^e\vec{r}_{cs} + {}^e\vec{r}_{dmc})$. -/
noncomputable def surfaceInertialPos (r : ℝ) (r_sa : ℝ → Fin 3 → ℝ)
    (C_sa : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (φ θ : ℝ) (u v : ℝ → ℝ → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  r_sa t + (C_sa t)ᵀ *ᵥ (surfaceToBodyDCM φ θ *ᵥ (undeformedSurfVec r + axisymDisp u v φ t))

/-- Definitional expansion of `surfaceInertialPos`. -/
theorem surfaceInertialPos_def (r : ℝ) (r_sa : ℝ → Fin 3 → ℝ)
    (C_sa : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (φ θ : ℝ) (u v : ℝ → ℝ → ℝ) (t : ℝ) :
    surfaceInertialPos r r_sa C_sa φ θ u v t =
      r_sa t + (C_sa t)ᵀ *ᵥ (surfaceToBodyDCM φ θ *ᵥ (undeformedSurfVec r + axisymDisp u v φ t)) :=
  by rfl

/-- Coordinate `i` of `surfaceInertialPos`. -/
@[simp, grind =]
theorem surfaceInertialPos_apply (r : ℝ) (r_sa : ℝ → Fin 3 → ℝ)
    (C_sa : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (φ θ : ℝ) (u v : ℝ → ℝ → ℝ) (t : ℝ)
    (i : Fin 3) :
    surfaceInertialPos r r_sa C_sa φ θ u v t i =
      (r_sa t +
        (C_sa t)ᵀ *ᵥ (surfaceToBodyDCM φ θ *ᵥ (undeformedSurfVec r + axisymDisp u v φ t))) i :=
  by rfl

/-- Skew-symmetric lever matrix $\mathcal{H} = [C_{se}({}^e\vec{r}_{cs} +
{}^e\vec{r}_{dmc})]^\times$ appearing in the body-frame velocity of a surface element. -/
def shellLeverSkew (C_se : Matrix (Fin 3) (Fin 3) ℝ) (r_cs r_dmc : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ (C_se *ᵥ (r_cs + r_dmc))

/-- Definitional expansion of `shellLeverSkew`. -/
theorem shellLeverSkew_def (C_se : Matrix (Fin 3) (Fin 3) ℝ) (r_cs r_dmc : Fin 3 → ℝ) :
    shellLeverSkew C_se r_cs r_dmc = TauCeti.crossProductMatrix ℝ (C_se *ᵥ (r_cs + r_dmc))  :=
  by rfl

/-- Entry `(i, j)` of `shellLeverSkew`. -/
@[simp, grind =]
theorem shellLeverSkew_apply (C_se : Matrix (Fin 3) (Fin 3) ℝ) (r_cs r_dmc : Fin 3 → ℝ)
    (i j : Fin 3) :
    shellLeverSkew C_se r_cs r_dmc i j =
      TauCeti.crossProductMatrix ℝ (C_se *ᵥ (r_cs + r_dmc)) i j  := by rfl

/-- `shellLeverSkew` is skew-symmetric. -/
@[simp]
theorem transpose_shellLeverSkew (C_se : Matrix (Fin 3) (Fin 3) ℝ) (r_cs r_dmc : Fin 3 → ℝ) :
    (shellLeverSkew C_se r_cs r_dmc)ᵀ = -shellLeverSkew C_se r_cs r_dmc :=
  TauCeti.transpose_crossProductMatrix _

/-- Block velocity transformation matrix $\begin{bmatrix} C_{sa} & -\mathcal{H} & C_{se}
\end{bmatrix}$ mapping $(v_{sa}, \omega_{sa}, \dot{\vec{r}}_{dmc})$ to body-frame inertial
surface velocity. -/
def shellVelBlockMat (C_sa C_se H : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ℝ :=
  Matrix.fromCols (Matrix.fromCols C_sa (-H)) C_se

/-- Definitional expansion of `shellVelBlockMat`. -/
theorem shellVelBlockMat_def (C_sa C_se H : Matrix (Fin 3) (Fin 3) ℝ) :
    shellVelBlockMat C_sa C_se H = Matrix.fromCols (Matrix.fromCols C_sa (-H)) C_se  := by rfl

/-- Entry `(i, j)` of `shellVelBlockMat`. -/
@[simp, grind =]
theorem shellVelBlockMat_apply (C_sa C_se H : Matrix (Fin 3) (Fin 3) ℝ)
    (i : Fin 3) (j : (Fin 3 ⊕ Fin 3) ⊕ Fin 3) :
    shellVelBlockMat C_sa C_se H i j = Matrix.fromCols (Matrix.fromCols C_sa (-H)) C_se i j  :=
  by rfl

/-- Block-matrix action of `shellVelBlockMat`:
$\begin{bmatrix} C_{sa} & -\mathcal{H} & C_{se} \end{bmatrix} [v_{sa}, \omega_{sa}, v_{dmc}]^T
= C_{sa} v_{sa} - \mathcal{H}\omega_{sa} + C_{se} v_{dmc}$. -/
theorem shellVelBlockMat_mulVec (C_sa C_se H : Matrix (Fin 3) (Fin 3) ℝ)
    (v_sa ω_sa v_dmc : Fin 3 → ℝ) :
    shellVelBlockMat C_sa C_se H *ᵥ Sum.elim (Sum.elim v_sa ω_sa) v_dmc =
      C_sa *ᵥ v_sa - H *ᵥ ω_sa + C_se *ᵥ v_dmc := by
  ext i
  simp only [shellVelBlockMat_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr,
    Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, Pi.add_apply, Pi.sub_apply]
  ring

private lemma hasDerivAt_transpose_of_crossProductMatrix_mul {C : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {ω : Fin 3 → ℝ} {t : ℝ}
    (hC : ∀ i j, HasDerivAt (fun s ↦ C s i j) (-(TauCeti.crossProductMatrix ℝ ω * C t) i j) t)
    (i j : Fin 3) :
    HasDerivAt (fun s ↦ (C s)ᵀ i j) (((C t)ᵀ * TauCeti.crossProductMatrix ℝ ω) i j) t := by
  refine (hC j i).congr_deriv ?_
  have hT : -(TauCeti.crossProductMatrix ℝ ω * C t)ᵀ =
      (C t)ᵀ * TauCeti.crossProductMatrix ℝ ω := by
    rw [Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, Matrix.mul_neg, neg_neg]
  simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun₂ hT i j

/-- **Moving-frame transport theorem for the flexible spherical shell**: given inertial CoM
velocity $v_{sa}$, attitude $C_{sa}(t) \in \mathrm{SO}(3)$ satisfying Poisson's equation
$\dot{C}_{sa}(t) = -\widehat{\omega}_{sa} C_{sa}(t)$, and displacement rates $(\dot{u}, \dot{v})$,
the surface element position `surfaceInertialPos` is differentiable at $t$ with velocity
$v_{dma}$ satisfying $C_{sa}(t) v_{dma} = C_{sa}(t) v_{sa} - \mathcal{H}\omega_{sa} +
C_{se}[\dot{u}, 0, \dot{v}]^T$. -/
theorem hasDerivAt_surfaceInertialPos_in_body_frame
    {r φ θ t u_dot v_dot : ℝ} {r_sa : ℝ → Fin 3 → ℝ} {v_sa ω_sa : Fin 3 → ℝ}
    {C_sa : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {u v : ℝ → ℝ → ℝ}
    (hr_sa : ∀ i, HasDerivAt (fun s ↦ r_sa s i) (v_sa i) t)
    (hC_SO : C_sa t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hC_deriv : ∀ i j, HasDerivAt (fun s ↦ C_sa s i j)
      (-(TauCeti.crossProductMatrix ℝ ω_sa * C_sa t) i j) t)
    (hu : HasDerivAt (fun s ↦ u φ s) u_dot t)
    (hv : HasDerivAt (fun s ↦ v φ s) v_dot t) :
    ∃ v_dma : Fin 3 → ℝ,
      (∀ i, HasDerivAt (fun s ↦ surfaceInertialPos r r_sa C_sa φ θ u v s i) (v_dma i) t) ∧
        C_sa t *ᵥ v_dma =
          C_sa t *ᵥ v_sa -
            shellLeverSkew (surfaceToBodyDCM φ θ) (undeformedSurfVec r)
              (axisymDisp u v φ t) *ᵥ ω_sa +
            surfaceToBodyDCM φ θ *ᵥ ![u_dot, 0, v_dot] := by
  let C_se := surfaceToBodyDCM φ θ
  let H := shellLeverSkew C_se (undeformedSurfVec r) (axisymDisp u v φ t)
  let Q : ℝ → Fin 3 → ℝ := fun s ↦ C_se *ᵥ (undeformedSurfVec r + axisymDisp u v φ s)
  let Q' : Fin 3 → ℝ := C_se *ᵥ ![u_dot, 0, v_dot]
  have hdisp_deriv : HasDerivAt (fun s ↦ undeformedSurfVec r + axisymDisp u v φ s)
      ![u_dot, 0, v_dot] t := by
    rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa [undeformedSurfVec_apply, axisymDisp_apply] using hu
    · simpa [undeformedSurfVec_apply, axisymDisp_apply] using hasDerivAt_const t (0 : ℝ)
    · simpa [undeformedSurfVec_apply, axisymDisp_apply] using
        ((hasDerivAt_const t r).fun_add hv).congr_deriv (zero_add v_dot)
  have hQ_deriv : HasDerivAt Q Q' t := hasDerivAt_const_mulVec C_se hdisp_deriv
  have hRt_mul_R : (C_sa t)ᵀ * ((C_sa t)ᵀ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).mp hC_SO.1
  have hSkew : ((C_sa t)ᵀ)ᵀ * ((C_sa t)ᵀ * TauCeti.crossProductMatrix ℝ ω_sa) =
      TauCeti.crossProductMatrix ℝ ω_sa := by
    rw [Matrix.transpose_transpose, ← Matrix.mul_assoc,
      (Matrix.mem_orthogonalGroup_iff _ _).mp hC_SO.1, Matrix.one_mul]
  have hrot := hasDerivAt_mulVec_of_bodySkewMat_eq hRt_mul_R hSkew
    (hasDerivAt_transpose_of_crossProductMatrix_mul hC_deriv) hQ_deriv
  have hpos := (hasDerivAt_pi.mpr hr_sa).add hrot
  have hcross : ω_sa ⨯₃ Q t = -(H *ᵥ ω_sa) := by
    rw [← cross_anticomm (Q t) ω_sa]
    simp only [H, shellLeverSkew_def, TauCeti.crossProductMatrix_mulVec, Q]
  refine ⟨v_sa + (C_sa t)ᵀ *ᵥ (Q' + ω_sa ⨯₃ Q t), hasDerivAt_pi.mp hpos, ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff _ _).mp hC_SO.1, Matrix.one_mulVec, hcross]
  abel

/-- Body-frame velocity identity for any velocity vector `v_dma` satisfying the entrywise
derivative condition for `surfaceInertialPos`. -/
theorem surfaceInertialPos_body_vel_eq
    {r φ θ t u_dot v_dot : ℝ} {r_sa : ℝ → Fin 3 → ℝ} {v_sa ω_sa v_dma : Fin 3 → ℝ}
    {C_sa : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {u v : ℝ → ℝ → ℝ}
    (hr_sa : ∀ i, HasDerivAt (fun s ↦ r_sa s i) (v_sa i) t)
    (hC_SO : C_sa t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hC_deriv : ∀ i j, HasDerivAt (fun s ↦ C_sa s i j)
      (-(TauCeti.crossProductMatrix ℝ ω_sa * C_sa t) i j) t)
    (hu : HasDerivAt (fun s ↦ u φ s) u_dot t)
    (hv : HasDerivAt (fun s ↦ v φ s) v_dot t)
    (hv_dma : ∀ i, HasDerivAt (fun s ↦ surfaceInertialPos r r_sa C_sa φ θ u v s i) (v_dma i) t) :
    C_sa t *ᵥ v_dma =
      shellVelBlockMat (C_sa t) (surfaceToBodyDCM φ θ)
        (shellLeverSkew (surfaceToBodyDCM φ θ) (undeformedSurfVec r) (axisymDisp u v φ t)) *ᵥ
        Sum.elim (Sum.elim v_sa ω_sa) ![u_dot, 0, v_dot] := by
  obtain ⟨v_dma', hv_dma', hbody⟩ :=
    hasDerivAt_surfaceInertialPos_in_body_frame hr_sa hC_SO hC_deriv hu hv
  have hv_eq : v_dma = v_dma' := funext fun i ↦ (hv_dma i).unique (hv_dma' i)
  rw [hv_eq, hbody, shellVelBlockMat_mulVec]

end ReferenceFramesAndKinematics

attribute [nolint defsWithUnderscore]
  GeneralizedCoordIdx generalizedCoordEquiv cumminsExcitationForce cumminsRadiationForce
  IsCumminsHeaveSolution IsRadiationStateRealization passiveRot1 passiveRot2 passiveRot3
  surfaceDCM surfaceToBodyDCM euler321DCM undeformedSurfVec axisymDisp
  surfaceInertialPos shellLeverSkew shellVelBlockMat

end Papers.arxiv_2201_08942
