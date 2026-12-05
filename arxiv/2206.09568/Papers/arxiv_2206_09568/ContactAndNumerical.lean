module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuan Anh Dao, Murtazo Nazarov, "Monolithic
   parabolic regularization of the MHD equations and entropy principles", arXiv:2206.09568,
   https://arxiv.org/abs/2206.09568, DOI: https://doi.org/10.1016/j.cma.2022.115269. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2206_09568.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Contact Waves, Visco-Advective Gaussian Pulses, and Divergence Cleaning (`arXiv:2206.09568`)

Contact-line compatibility of the monolithic parabolic MHD regularization versus incompatibility of
the resistive MHD flux, explicit visco-advective Gaussian contact pulses, and divergence-free
magnetic field projection for *Monolithic parabolic regularization of the MHD equations and entropy
principles* (`arXiv:2206.09568`, `manuscript.tex`).

## Main declarations

- **Spatial calculus identities**: `spaceDiv_spaceGrad_eq_laplacian`,
  `spaceDiv_inv_sq_smul_spaceGrad`.
- **Divergence cleaning projection**: `divergenceCleaning_div_zero`.
- **Contact wave compatibility**: `contactWaveState`, `contactWaveState_def`,
  `mhdDensity_contactWaveState`, `mhdMomentum_contactWaveState`,
  `mhdTotalEnergy_contactWaveState`, `mhdMagnetic_contactWaveState`,
  `mhdVelocity_contactWaveState`, `mhdDensity_mul_specificInternalEnergy_contactWaveState`,
  `mhdIdealGasPressure_contactWaveState`, `mem_mhdAdmissibleSet_contactWaveState`,
  `contactWave_isMonolithicMhdOn`, `contactWave_isResistiveMhdOn_iff`,
  `contactWave_resistive_forces_kappa_zero`.
- **Visco-advective Gaussian contact pulse**: `gaussianPulseDensity`,
  `gaussianPulseDensity_def`, `gaussianPulseDensity_zero_time`, `gaussianPulseDensity_bounds`,
  `one_lt_gaussianPulseDensity`, `gaussianPulseDensity_lt_three_halves`,
  `gaussianPulseDensity_tendsto_one`, `gaussianPulseDensity_solves_contact`,
  `gaussianPulseMhd_isMonolithicMhdOn`.

## Source correspondence

- Section 4.3 (`Divergence cleaning`): `divergenceCleaning_div_zero`.
- Section 4.5 (`\label{sec:ns-visc}`, `\eqref{eq:resistive_mhd_flux}`),
  Section 4.5.1 (`\label{sec:example_contact_wave}`,
  `\eqref{eq:example_contact_rho}`–`\eqref{eq:example_contact_E_resistive}`):
  `contactWaveState`, `contactWave_isMonolithicMhdOn`, `contactWave_isResistiveMhdOn_iff`,
  `contactWave_resistive_forces_kappa_zero`, `gaussianPulseDensity`,
  `gaussianPulseDensity_solves_contact`, and `gaussianPulseMhd_isMonolithicMhdOn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_09568

open InnerProductSpace Laplacian Filter
open scoped Topology

/-! ### Spatial calculus identities and divergence cleaning -/

private lemma basisFun_eq_basisVec {d : ℕ} (i : Fin d) :
    EuclideanSpace.basisFun (Fin d) ℝ i = basisVec i := by
  ext j; simp [EuclideanSpace.basisFun_apply, basisVec_apply]

private lemma differentiableAt_spaceGrad {d : ℕ} {ϕ : Vec d → ℝ} {x : Vec d}
    (hϕ : ContDiffAt ℝ 2 ϕ x) : DifferentiableAt ℝ (spaceGrad ϕ) x := by
  have hϕ1 : DifferentiableAt ℝ (fderiv ℝ ϕ) x :=
    (hϕ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [show spaceGrad ϕ = (InnerProductSpace.toDual ℝ (Vec d)).symm ∘ fderiv ℝ ϕ from
    funext fun y ↦ by rw [spaceGrad_def]; rfl]
  exact (InnerProductSpace.toDual ℝ (Vec d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    |>.differentiableAt.comp x hϕ1

private lemma spaceGrad_congr_nhds {d : ℕ} {f g : Vec d → ℝ} {x : Vec d}
    (h : f =ᶠ[𝓝 x] g) : spaceGrad f x = spaceGrad g x := by
  rw [spaceGrad_def, spaceGrad_def]; exact h.gradient_eq

private lemma spaceDiv_congr_nhds {d : ℕ} {v w : Vec d → Vec d} {x : Vec d}
    (h : v =ᶠ[𝓝 x] w) : spaceDiv v x = spaceDiv w x := by
  simp only [spaceDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ v y i) =ᶠ[𝓝 x] fun y ↦ w y i :=
    h.mono fun y hy ↦ congrArg (fun u : Vec d ↦ u i) hy
  rw [hi.fderiv_eq]

private lemma tensorDiv_congr_nhds {d : ℕ} {S T : Vec d → Matrix (Fin d) (Fin d) ℝ} {x : Vec d}
    (h : S =ᶠ[𝓝 x] T) : tensorDiv S x = tensorDiv T x := by
  ext i; simp only [tensorDiv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : (fun y ↦ S y j i) =ᶠ[𝓝 x] fun y ↦ T y j i :=
    h.mono fun y hy ↦ congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j i) hy
  rw [hji.fderiv_eq]

/-- The spatial divergence of a spatial gradient equals the Laplacian: `∇ ⋅ (∇ϕ) = Δϕ`. -/
theorem spaceDiv_spaceGrad_eq_laplacian {d : ℕ} {ϕ : Vec d → ℝ} {x : Vec d}
    (hϕ : ContDiffAt ℝ 2 ϕ x) : spaceDiv (spaceGrad ϕ) x = Δ ϕ x := by
  have hϕ1 : DifferentiableAt ℝ (fderiv ℝ ϕ) x :=
    (hϕ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hϕ1,
    spaceDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [basisFun_eq_basisVec]
  simp_rw [spaceGrad_apply]

/-- For a twice continuously differentiable nonvanishing scalar field `ρ`, the divergence of
`ρ⁻² ∇ρ` equals `-Δ(ρ⁻¹)`. -/
theorem spaceDiv_inv_sq_smul_spaceGrad {d : ℕ} {ρ : Vec d → ℝ} {x : Vec d}
    (hρ2 : ContDiffAt ℝ 2 ρ x) (hρ0 : ρ x ≠ 0) :
    spaceDiv (fun y ↦ (ρ y)⁻¹ ^ 2 • spaceGrad ρ y) x = -Δ (fun y ↦ (ρ y)⁻¹) x := by
  have hρ_ne : ∀ᶠ y in 𝓝 x, ρ y ≠ 0 := hρ2.continuousAt.eventually_ne hρ0
  have hρ_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ρ y :=
    (hρ2.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hgrad : (fun y ↦ (ρ y)⁻¹ ^ 2 • spaceGrad ρ y) =ᶠ[𝓝 x]
      fun y ↦ -spaceGrad (fun z ↦ (ρ z)⁻¹) y := by
    filter_upwards [hρ_ne, hρ_diff] with y hy0 hyd
    have hfd : HasFDerivAt (fun z ↦ (ρ z)⁻¹) (-(ρ y ^ 2)⁻¹ • fderiv ℝ ρ y) y :=
      (hasDerivAt_inv hy0).comp_hasFDerivAt y hyd.hasFDerivAt
    ext i
    rw [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, spaceGrad_apply, spaceGrad_apply, hfd.fderiv,
      smul_apply, smul_eq_mul, inv_pow]
    ring
  have hinv_cd : ContDiffAt ℝ 2 (fun y ↦ (ρ y)⁻¹) x := hρ2.inv hρ0
  rw [spaceDiv_congr_nhds hgrad, spaceDiv_neg, spaceDiv_spaceGrad_eq_laplacian hinv_cd]

/-- Divergence cleaning by scalar potential projection: if `ΔΨ = ∇ ⋅ B` at `x`, then the
projected magnetic field `B - ∇Ψ` has zero spatial divergence at `x`. -/
theorem divergenceCleaning_div_zero {d : ℕ} {Ψ : Vec d → ℝ} {B : Vec d → Vec d} {x : Vec d}
    (hΨ : ContDiffAt ℝ 2 Ψ x) (hB : DifferentiableAt ℝ B x) (hPoisson : Δ Ψ x = spaceDiv B x) :
    spaceDiv (fun y ↦ B y - spaceGrad Ψ y) x = 0 := by
  rw [spaceDiv_sub hB (differentiableAt_spaceGrad hΨ), spaceDiv_spaceGrad_eq_laplacian hΨ,
    hPoisson, sub_self]

/-! ### Contact wave states and ideal/monolithic/resistive compatibility -/

/-- Contact wave MHD state `(ρ, ρ u₀, p₀ / (γ - 1) + (1 / 2) ρ ‖u₀‖² + (1 / 2) ‖B₀‖², B₀)` with
uniform velocity `u₀`, pressure `p₀`, magnetic field `B₀`, and density field `ρ`. -/
def contactWaveState {d : ℕ} (γ : ℝ) (u₀ B₀ : Vec d) (p₀ : ℝ) (ρ : ℝ → Vec d → ℝ)
    (t : ℝ) (x : Vec d) : MhdState d :=
  (ρ t x, ρ t x • u₀,
    p₀ / (γ - 1) + (1 / 2 : ℝ) * ρ t x * ‖u₀‖ ^ 2 + (1 / 2 : ℝ) * ‖B₀‖ ^ 2, B₀)

theorem contactWaveState_def {d : ℕ} (γ : ℝ) (u₀ B₀ : Vec d) (p₀ : ℝ) (ρ : ℝ → Vec d → ℝ)
    (t : ℝ) (x : Vec d) :
    contactWaveState γ u₀ B₀ p₀ ρ t x =
      (ρ t x, ρ t x • u₀,
        p₀ / (γ - 1) + (1 / 2 : ℝ) * ρ t x * ‖u₀‖ ^ 2 + (1 / 2 : ℝ) * ‖B₀‖ ^ 2, B₀) := rfl

@[simp, grind =] theorem mhdDensity_contactWaveState {d : ℕ} (γ : ℝ) (u₀ B₀ : Vec d) (p₀ : ℝ)
    (ρ : ℝ → Vec d → ℝ) (t : ℝ) (x : Vec d) :
    mhdDensity (contactWaveState γ u₀ B₀ p₀ ρ t x) = ρ t x := rfl

@[simp, grind =] theorem mhdMomentum_contactWaveState {d : ℕ} (γ : ℝ) (u₀ B₀ : Vec d) (p₀ : ℝ)
    (ρ : ℝ → Vec d → ℝ) (t : ℝ) (x : Vec d) :
    mhdMomentum (contactWaveState γ u₀ B₀ p₀ ρ t x) = ρ t x • u₀ := rfl

@[simp, grind =] theorem mhdTotalEnergy_contactWaveState {d : ℕ} (γ : ℝ) (u₀ B₀ : Vec d) (p₀ : ℝ)
    (ρ : ℝ → Vec d → ℝ) (t : ℝ) (x : Vec d) :
    mhdTotalEnergy (contactWaveState γ u₀ B₀ p₀ ρ t x) =
      p₀ / (γ - 1) + (1 / 2 : ℝ) * ρ t x * ‖u₀‖ ^ 2 + (1 / 2 : ℝ) * ‖B₀‖ ^ 2 := rfl

@[simp, grind =] theorem mhdMagnetic_contactWaveState {d : ℕ} (γ : ℝ) (u₀ B₀ : Vec d) (p₀ : ℝ)
    (ρ : ℝ → Vec d → ℝ) (t : ℝ) (x : Vec d) :
    mhdMagnetic (contactWaveState γ u₀ B₀ p₀ ρ t x) = B₀ := rfl

@[simp] theorem mhdVelocity_contactWaveState {d : ℕ} {γ : ℝ} {u₀ B₀ : Vec d} {p₀ : ℝ}
    {ρ : ℝ → Vec d → ℝ} {t : ℝ} {x : Vec d} (hρ : ρ t x ≠ 0) :
    mhdVelocity (contactWaveState γ u₀ B₀ p₀ ρ t x) = u₀ := by
  rw [mhdVelocity_def, mhdDensity_contactWaveState, mhdMomentum_contactWaveState, smul_smul,
    inv_mul_cancel₀ hρ, one_smul]

/-- Total internal energy `ρ e` of a nonvanishing contact wave state equals `p₀ / (γ - 1)`. -/
theorem mhdDensity_mul_specificInternalEnergy_contactWaveState {d : ℕ} {γ : ℝ} {u₀ B₀ : Vec d}
    {p₀ : ℝ} {ρ : ℝ → Vec d → ℝ} {t : ℝ} {x : Vec d} (hρ : ρ t x ≠ 0) :
    mhdDensity (contactWaveState γ u₀ B₀ p₀ ρ t x) *
      mhdSpecificInternalEnergy (contactWaveState γ u₀ B₀ p₀ ρ t x) = p₀ / (γ - 1) := by
  rw [mhdDensity_mul_specificInternalEnergy (by simpa using hρ), mhdTotalEnergy_contactWaveState,
    mhdDensity_contactWaveState, mhdVelocity_contactWaveState hρ, mhdMagnetic_contactWaveState]
  ring

@[simp] theorem mhdIdealGasPressure_contactWaveState {d : ℕ} {γ : ℝ} (hγ : γ ≠ 1)
    {u₀ B₀ : Vec d} {p₀ : ℝ} {ρ : ℝ → Vec d → ℝ} {t : ℝ} {x : Vec d} (hρ : ρ t x ≠ 0) :
    mhdIdealGasPressure γ (contactWaveState γ u₀ B₀ p₀ ρ t x) = p₀ := by
  rw [mhdIdealGasPressure_def, mhdDensity_mul_specificInternalEnergy_contactWaveState hρ]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp [hγ1]

/-- For `1 < γ`, `0 < p₀`, and `0 < ρ t x`, the contact wave state lies in `mhdAdmissibleSet d`. -/
theorem mem_mhdAdmissibleSet_contactWaveState {d : ℕ} {γ p₀ : ℝ} (hγ : 1 < γ) (hp₀ : 0 < p₀)
    {u₀ B₀ : Vec d} {ρ : ℝ → Vec d → ℝ} {t : ℝ} {x : Vec d} (hρ : 0 < ρ t x) :
    contactWaveState γ u₀ B₀ p₀ ρ t x ∈ mhdAdmissibleSet d := by
  rw [mem_mhdAdmissibleSet_iff]
  refine ⟨by simpa using hρ, ?_⟩
  have hpe : 0 < mhdDensity (contactWaveState γ u₀ B₀ p₀ ρ t x) *
      mhdSpecificInternalEnergy (contactWaveState γ u₀ B₀ p₀ ρ t x) := by
    rw [mhdDensity_mul_specificInternalEnergy_contactWaveState hρ.ne']
    exact div_pos hp₀ (sub_pos.mpr hγ)
  exact (mul_pos_iff_of_pos_left (by simpa using hρ)).mp hpe

private lemma contactWave_mom_eq_lhs {d : ℕ} {γ p₀ : ℝ} (hγ : γ ≠ 1) (u₀ B₀ : Vec d)
    {ρ : ℝ → Vec d → ℝ} {t : ℝ} {x : Vec d} (hρ0 : ρ t x ≠ 0)
    (hρ2 : ContDiffAt ℝ 2 (ρ t) x) (hρt : DifferentiableAt ℝ (fun s ↦ ρ s x) t) :
    deriv (fun s ↦ mhdMomentum (contactWaveState γ u₀ B₀ p₀ ρ s x)) t +
      tensorDiv (fun y ↦ mhdEulerMomFlux (mhdIdealGasPressure γ)
        (contactWaveState γ u₀ B₀ p₀ ρ t y)) x +
      tensorDiv (fun y ↦ mhdMagMomFlux (contactWaveState γ u₀ B₀ p₀ ρ t y)) x =
      (deriv (fun s ↦ ρ s x) t + spaceDiv (fun y ↦ ρ t y • u₀) x) • u₀ := by
  have hρ_ne : ∀ᶠ y in 𝓝 x, ρ t y ≠ 0 := hρ2.continuousAt.eventually_ne hρ0
  have hρ_diff : DifferentiableAt ℝ (ρ t) x := hρ2.differentiableAt (by norm_num)
  have ht_deriv : deriv (fun s ↦ mhdMomentum (contactWaveState γ u₀ B₀ p₀ ρ s x)) t =
      deriv (fun s ↦ ρ s x) t • u₀ := by
    simp only [mhdMomentum_contactWaveState]
    exact (hρt.hasDerivAt.smul_const u₀).deriv
  have heuler_congr : (fun y ↦ mhdEulerMomFlux (mhdIdealGasPressure γ)
      (contactWaveState γ u₀ B₀ p₀ ρ t y)) =ᶠ[𝓝 x]
      fun y ↦ outerProd (ρ t y • u₀) u₀ + p₀ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    filter_upwards [hρ_ne] with y hy
    rw [mhdEulerMomFlux_def, mhdMomentum_contactWaveState, mhdVelocity_contactWaveState hy,
      mhdIdealGasPressure_contactWaveState hγ hy]
  have houter_diff : ∀ j i : Fin d,
      DifferentiableAt ℝ (fun y ↦ outerProd (ρ t y • u₀) u₀ j i) x := fun j i ↦ by
    simp only [outerProd_apply, PiLp.smul_apply, smul_eq_mul]
    exact (hρ_diff.mul_const _).mul_const _
  have hdiv_euler : tensorDiv (fun y ↦ mhdEulerMomFlux (mhdIdealGasPressure γ)
      (contactWaveState γ u₀ B₀ p₀ ρ t y)) x = spaceDiv (fun y ↦ ρ t y • u₀) x • u₀ := by
    let S : Vec d → Matrix (Fin d) (Fin d) ℝ := fun y ↦ outerProd (ρ t y • u₀) u₀
    let T : Vec d → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ p₀ • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hsplit : (fun y ↦ outerProd (ρ t y • u₀) u₀ + p₀ • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        fun y ↦ S y + T y := rfl
    rw [tensorDiv_congr_nhds heuler_congr, hsplit,
      tensorDiv_add (S := S) (T := T) houter_diff (fun _ _ ↦ differentiableAt_const _),
      tensorDiv_const, add_zero]
    dsimp only [S]
    rw [tensorDiv_outerProd (hρ_diff.smul_const u₀) (differentiableAt_const _)]
    simp
  have hdiv_mag : tensorDiv (fun y ↦ mhdMagMomFlux (contactWaveState γ u₀ B₀ p₀ ρ t y)) x = 0 := by
    rw [show (fun y ↦ mhdMagMomFlux (contactWaveState γ u₀ B₀ p₀ ρ t y)) =
        fun _ ↦ -maxwellStress B₀ from funext fun _ ↦ by
          rw [mhdMagMomFlux_def, mhdMagnetic_contactWaveState],
      tensorDiv_const]
  rw [ht_deriv, hdiv_euler, hdiv_mag, add_zero, add_smul]

private lemma contactWave_laplacian_momentum {d : ℕ} {γ p₀ : ℝ} (u₀ B₀ : Vec d)
    {ρ : ℝ → Vec d → ℝ} {t : ℝ} {x : Vec d} (hρ2 : ContDiffAt ℝ 2 (ρ t) x) :
    Δ (fun y ↦ mhdMomentum (contactWaveState γ u₀ B₀ p₀ ρ t y)) x = Δ (ρ t) x • u₀ := by
  let L : ℝ →L[ℝ] Vec d := (ContinuousLinearMap.id ℝ ℝ).smulRight u₀
  have hcomp : (fun y ↦ mhdMomentum (contactWaveState γ u₀ B₀ p₀ ρ t y)) = L ∘ ρ t := by
    funext y; simp [L]
  rw [hcomp, hρ2.laplacian_CLM_comp_left (l := L)]
  simp [L]

private lemma contactWave_energy_lhs {d : ℕ} {γ p₀ : ℝ} (hγ : γ ≠ 1) (u₀ B₀ : Vec d)
    {ρ : ℝ → Vec d → ℝ} {t : ℝ} {x : Vec d} (hρ0 : ρ t x ≠ 0)
    (hρ2 : ContDiffAt ℝ 2 (ρ t) x) (hρt : DifferentiableAt ℝ (fun s ↦ ρ s x) t) :
    deriv (fun s ↦ mhdTotalEnergy (contactWaveState γ u₀ B₀ p₀ ρ s x)) t +
      spaceDiv (fun y ↦ mhdEulerEnergyFlux (mhdIdealGasPressure γ)
        (contactWaveState γ u₀ B₀ p₀ ρ t y)) x +
      spaceDiv (fun y ↦ mhdMagEnergyFlux (contactWaveState γ u₀ B₀ p₀ ρ t y)) x =
      (1 / 2 : ℝ) * ‖u₀‖ ^ 2 *
        (deriv (fun s ↦ ρ s x) t + spaceDiv (fun y ↦ ρ t y • u₀) x) := by
  have hρ_ne : ∀ᶠ y in 𝓝 x, ρ t y ≠ 0 := hρ2.continuousAt.eventually_ne hρ0
  have hρ_diff : DifferentiableAt ℝ (ρ t) x := hρ2.differentiableAt (by norm_num)
  have ht_deriv : deriv (fun s ↦ mhdTotalEnergy (contactWaveState γ u₀ B₀ p₀ ρ s x)) t =
      (1 / 2 : ℝ) * ‖u₀‖ ^ 2 * deriv (fun s ↦ ρ s x) t := by
    have hf : (fun s ↦ mhdTotalEnergy (contactWaveState γ u₀ B₀ p₀ ρ s x)) =
        fun s ↦ ((1 / 2 : ℝ) * ‖u₀‖ ^ 2) * ρ s x +
          (p₀ / (γ - 1) + (1 / 2 : ℝ) * ‖B₀‖ ^ 2) := by
      funext s; rw [mhdTotalEnergy_contactWaveState]; ring
    rw [hf, ((hρt.hasDerivAt.const_mul _).add_const _).deriv]
  let c₀ : Vec d := (p₀ / (γ - 1) + p₀ + (1 / 2 : ℝ) * ‖B₀‖ ^ 2) • u₀
  have heuler_congr : (fun y ↦ mhdEulerEnergyFlux (mhdIdealGasPressure γ)
      (contactWaveState γ u₀ B₀ p₀ ρ t y)) =ᶠ[𝓝 x]
      fun y ↦ ((1 / 2 : ℝ) * ‖u₀‖ ^ 2) • (ρ t y • u₀) + c₀ := by
    filter_upwards [hρ_ne] with y hy
    rw [mhdEulerEnergyFlux_def, mhdTotalEnergy_contactWaveState,
      mhdIdealGasPressure_contactWaveState hγ hy, mhdVelocity_contactWaveState hy]
    simp only [c₀, smul_smul, ← add_smul]
    congr 1; ring
  have hdiv_euler : spaceDiv (fun y ↦ mhdEulerEnergyFlux (mhdIdealGasPressure γ)
      (contactWaveState γ u₀ B₀ p₀ ρ t y)) x =
      (1 / 2 : ℝ) * ‖u₀‖ ^ 2 * spaceDiv (fun y ↦ ρ t y • u₀) x := by
    let v₁ : Vec d → Vec d := fun y ↦ ((1 / 2 : ℝ) * ‖u₀‖ ^ 2) • (ρ t y • u₀)
    let v₂ : Vec d → Vec d := fun _ ↦ c₀
    have hsplit : (fun y ↦ ((1 / 2 : ℝ) * ‖u₀‖ ^ 2) • (ρ t y • u₀) + c₀) =
        fun y ↦ v₁ y + v₂ y := rfl
    have hv₁ : DifferentiableAt ℝ v₁ x :=
      (differentiableAt_const ((1 / 2 : ℝ) * ‖u₀‖ ^ 2)).smul (hρ_diff.smul_const u₀)
    rw [spaceDiv_congr_nhds heuler_congr, hsplit,
      spaceDiv_add (v := v₁) (w := v₂) hv₁ (differentiableAt_const _),
      spaceDiv_const, add_zero]
    dsimp only [v₁]
    rw [spaceDiv_const_smul _ (hρ_diff.smul_const u₀)]
  have hmag_congr : (fun y ↦ mhdMagEnergyFlux (contactWaveState γ u₀ B₀ p₀ ρ t y)) =ᶠ[𝓝 x]
      fun _ ↦ ((1 / 2 : ℝ) * ‖B₀‖ ^ 2) • u₀ - ⟪B₀, u₀⟫_ℝ • B₀ := by
    filter_upwards [hρ_ne] with y hy
    rw [mhdMagEnergyFlux_eq, mhdMagnetic_contactWaveState, mhdVelocity_contactWaveState hy]
  have hdiv_mag :
      spaceDiv (fun y ↦ mhdMagEnergyFlux (contactWaveState γ u₀ B₀ p₀ ρ t y)) x = 0 := by
    rw [spaceDiv_congr_nhds hmag_congr, spaceDiv_const]
  rw [ht_deriv, hdiv_euler, hdiv_mag, add_zero, mul_add]

private lemma contactWave_laplacian_energy {d : ℕ} {γ p₀ : ℝ} (u₀ B₀ : Vec d)
    {ρ : ℝ → Vec d → ℝ} {t : ℝ} {x : Vec d} (hρ2 : ContDiffAt ℝ 2 (ρ t) x) :
    Δ (fun y ↦ mhdTotalEnergy (contactWaveState γ u₀ B₀ p₀ ρ t y)) x =
      (1 / 2 : ℝ) * ‖u₀‖ ^ 2 * Δ (ρ t) x := by
  let f₁ : Vec d → ℝ := fun y ↦ ((1 / 2 : ℝ) * ‖u₀‖ ^ 2) • ρ t y
  let f₂ : Vec d → ℝ := fun _ ↦ p₀ / (γ - 1) + (1 / 2 : ℝ) * ‖B₀‖ ^ 2
  have hf : (fun y ↦ mhdTotalEnergy (contactWaveState γ u₀ B₀ p₀ ρ t y)) = f₁ + f₂ := by
    funext y
    simp only [f₁, f₂, mhdTotalEnergy_contactWaveState, Pi.add_apply, smul_eq_mul]
    ring
  have hf1 : ContDiffAt ℝ 2 f₁ x := hρ2.const_smul _
  rw [hf, hf1.laplacian_add contDiffAt_const]
  change Δ (((1 / 2 : ℝ) * ‖u₀‖ ^ 2) • ρ t) x + Δ f₂ x = _
  rw [laplacian_smul _ hρ2, laplacian_const, Pi.zero_apply, add_zero, smul_eq_mul]

private lemma contactWave_mag_lhs {d : ℕ} {γ p₀ : ℝ} (u₀ B₀ : Vec d)
    {ρ : ℝ → Vec d → ℝ} {t : ℝ} {x : Vec d} (hρ0 : ρ t x ≠ 0)
    (hρ2 : ContDiffAt ℝ 2 (ρ t) x) :
    deriv (fun s ↦ mhdMagnetic (contactWaveState γ u₀ B₀ p₀ ρ s x)) t +
        tensorDiv (fun y ↦ mhdMagBFlux (contactWaveState γ u₀ B₀ p₀ ρ t y)) x = 0 ∧
      spaceDiv (fun y ↦ mhdMagnetic (contactWaveState γ u₀ B₀ p₀ ρ t y)) x = 0 ∧
      Δ (fun y ↦ mhdMagnetic (contactWaveState γ u₀ B₀ p₀ ρ t y)) x = 0 := by
  have hρ_ne : ∀ᶠ y in 𝓝 x, ρ t y ≠ 0 := hρ2.continuousAt.eventually_ne hρ0
  have hbflux : (fun y ↦ mhdMagBFlux (contactWaveState γ u₀ B₀ p₀ ρ t y)) =ᶠ[𝓝 x]
      fun _ ↦ outerProd u₀ B₀ - outerProd B₀ u₀ := by
    filter_upwards [hρ_ne] with y hy
    rw [mhdMagBFlux_def, mhdVelocity_contactWaveState hy, mhdMagnetic_contactWaveState]
  refine ⟨?_, ?_, ?_⟩
  · simp only [mhdMagnetic_contactWaveState, deriv_const, zero_add]
    rw [tensorDiv_congr_nhds hbflux, tensorDiv_const]
  · simp only [mhdMagnetic_contactWaveState, spaceDiv_const]
  · simp only [mhdMagnetic_contactWaveState, laplacian_const, Pi.zero_apply]

/-- Contact waves with uniform velocity `u₀`, pressure `p₀`, and magnetic field `B₀` solve the
monolithic parabolic MHD system `IsMonolithicMhdOn (mhdIdealGasPressure γ) ε` whenever the
density `ρ` solves the scalar advection-diffusion equation `∂_t ρ + ∇ ⋅ (ρ u₀) = ε Δρ`, and
simultaneously satisfy the decomposed internal-energy compatibility identity. -/
theorem contactWave_isMonolithicMhdOn {d : ℕ} {γ ε p₀ : ℝ} (hγ : γ ≠ 1) (u₀ B₀ : Vec d)
    {ρ : ℝ → Vec d → ℝ} {D : Set (ℝ × Vec d)}
    (hρ0 : ∀ t x, (t, x) ∈ D → ρ t x ≠ 0)
    (hρ2 : ∀ t x, (t, x) ∈ D → ContDiffAt ℝ 2 (ρ t) x)
    (hρt : ∀ t x, (t, x) ∈ D → DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hsol : ∀ t x, (t, x) ∈ D →
      deriv (fun s ↦ ρ s x) t + spaceDiv (fun y ↦ ρ t y • u₀) x = ε * Δ (ρ t) x) :
    IsMonolithicMhdOn (mhdIdealGasPressure γ) ε (contactWaveState γ u₀ B₀ p₀ ρ) D ∧
      ∀ t x, (t, x) ∈ D →
        deriv (fun s ↦ mhdDensity (contactWaveState γ u₀ B₀ p₀ ρ s x) *
          mhdSpecificInternalEnergy (contactWaveState γ u₀ B₀ p₀ ρ s x)) t +
          spaceDiv (fun y ↦ (mhdDensity (contactWaveState γ u₀ B₀ p₀ ρ t y) *
            mhdSpecificInternalEnergy (contactWaveState γ u₀ B₀ p₀ ρ t y)) • u₀) x -
          ε * Δ (fun y ↦ mhdDensity (contactWaveState γ u₀ B₀ p₀ ρ t y) *
            mhdSpecificInternalEnergy (contactWaveState γ u₀ B₀ p₀ ρ t y)) x +
          (1 / 2 : ℝ) * ‖u₀‖ ^ 2 *
            (deriv (fun s ↦ ρ s x) t + spaceDiv (fun y ↦ ρ t y • u₀) x - ε * Δ (ρ t) x) = 0 := by
  refine ⟨?_, ?_⟩
  · intro t x htx
    have h0 := hρ0 t x htx
    have h2 := hρ2 t x htx
    have ht := hρt t x htx
    have hs := hsol t x htx
    rcases contactWave_mag_lhs (γ := γ) (p₀ := p₀) u₀ B₀ h0 h2 with ⟨hmag, hdivB, hlapB⟩
    refine ⟨?_, ?_, ?_, ?_, hdivB⟩
    · simpa [mhdEulerMassFlux_def] using hs
    · rw [contactWave_mom_eq_lhs hγ u₀ B₀ h0 h2 ht, contactWave_laplacian_momentum u₀ B₀ h2,
        hs, smul_smul]
    · rw [contactWave_energy_lhs hγ u₀ B₀ h0 h2 ht, contactWave_laplacian_energy u₀ B₀ h2, hs]
      ring
    · rw [hmag, hlapB, smul_zero]
  · intro t x htx
    have h0 := hρ0 t x htx
    have h2 := hρ2 t x htx
    have ht := hρt t x htx
    have hs := hsol t x htx
    have hρ_ne_x : ∀ᶠ y in 𝓝 x, ρ t y ≠ 0 := h2.continuousAt.eventually_ne h0
    have hρ_ne_t : ∀ᶠ s in 𝓝 t, ρ s x ≠ 0 := ht.continuousAt.eventually_ne h0
    have hpe_t : (fun s ↦ mhdDensity (contactWaveState γ u₀ B₀ p₀ ρ s x) *
        mhdSpecificInternalEnergy (contactWaveState γ u₀ B₀ p₀ ρ s x)) =ᶠ[𝓝 t]
        fun _ ↦ p₀ / (γ - 1) :=
      hρ_ne_t.mono fun s hs' ↦ mhdDensity_mul_specificInternalEnergy_contactWaveState hs'
    have hpe_x : (fun y ↦ mhdDensity (contactWaveState γ u₀ B₀ p₀ ρ t y) *
        mhdSpecificInternalEnergy (contactWaveState γ u₀ B₀ p₀ ρ t y)) =ᶠ[𝓝 x]
        fun _ ↦ p₀ / (γ - 1) :=
      hρ_ne_x.mono fun y hy' ↦ mhdDensity_mul_specificInternalEnergy_contactWaveState hy'
    have hpe_vec : (fun y ↦ (mhdDensity (contactWaveState γ u₀ B₀ p₀ ρ t y) *
        mhdSpecificInternalEnergy (contactWaveState γ u₀ B₀ p₀ ρ t y)) • u₀) =ᶠ[𝓝 x]
        fun _ ↦ (p₀ / (γ - 1)) • u₀ :=
      hpe_x.mono fun y hy ↦ congrArg (· • u₀) hy
    rw [hpe_t.deriv_eq, deriv_const, spaceDiv_congr_nhds hpe_vec, spaceDiv_const,
      (laplacian_congr_nhds hpe_x).eq_of_nhds, laplacian_const, Pi.zero_apply, hs]
    ring

/-- Under ideal-gas pressure and temperature `T = p / ρ`, a nonvanishing `C²` contact wave
satisfies the resistive MHD system `IsResistiveMhdOn κ μ lam η` on `D` if and only if at every
`(t, x) ∈ D`, `ρ` solves the inviscid advection equation `∂_t ρ + ∇ ⋅ (ρ u₀) = 0` and
`κ p₀ ∇ ⋅ (ρ⁻² ∇ρ) = 0`. -/
theorem contactWave_isResistiveMhdOn_iff {d : ℕ} {κ μ lam η γ p₀ : ℝ} (hγ : γ ≠ 1)
    (u₀ B₀ : Vec d) {ρ : ℝ → Vec d → ℝ} {D : Set (ℝ × Vec d)}
    (hρ0 : ∀ t x, (t, x) ∈ D → ρ t x ≠ 0)
    (hρ2 : ∀ t x, (t, x) ∈ D → ContDiffAt ℝ 2 (ρ t) x)
    (hρt : ∀ t x, (t, x) ∈ D → DifferentiableAt ℝ (fun s ↦ ρ s x) t) :
    IsResistiveMhdOn κ μ lam η (mhdIdealGasPressure γ)
      (fun U ↦ mhdIdealGasPressure γ U / mhdDensity U)
      (contactWaveState γ u₀ B₀ p₀ ρ) D ↔
      ∀ t x, (t, x) ∈ D →
        deriv (fun s ↦ ρ s x) t + spaceDiv (fun y ↦ ρ t y • u₀) x = 0 ∧
        κ * p₀ * spaceDiv (fun y ↦ (ρ t y)⁻¹ ^ 2 • spaceGrad (ρ t) y) x = 0 := by
  have hlocal : ∀ t x, (t, x) ∈ D →
      let U := contactWaveState γ u₀ B₀ p₀ ρ
      let T : MhdState d → ℝ := fun V ↦ mhdIdealGasPressure γ V / mhdDensity V
      tensorDiv (fun y ↦ viscousShearStress μ lam (fun z ↦ mhdVelocity (U t z)) y) x = 0 ∧
      spaceDiv (fun y ↦ resistiveEnergyFlux κ μ lam η T (U t) y) x =
        -(κ * p₀) * spaceDiv (fun y ↦ (ρ t y)⁻¹ ^ 2 • spaceGrad (ρ t) y) x ∧
      tensorDiv (fun y ↦ resistiveBFlux η (fun z ↦ mhdMagnetic (U t z)) y) x = 0 := by
    intro t x htx
    have h0 := hρ0 t x htx
    have h2 := hρ2 t x htx
    have hρ_ne : ∀ᶠ y in 𝓝 x, ρ t y ≠ 0 := h2.continuousAt.eventually_ne h0
    have hρ_ne2 : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ρ t z ≠ 0 := eventually_eventually_nhds.mpr hρ_ne
    have hρ2_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (ρ t) y := h2.eventually (by norm_num)
    have hρ_diff_x : DifferentiableAt ℝ (ρ t) x := h2.differentiableAt (by norm_num)
    have hvel_eq : ∀ᶠ y in 𝓝 x, (fun z ↦ mhdVelocity (contactWaveState γ u₀ B₀ p₀ ρ t z)) =ᶠ[𝓝 y]
        fun _ ↦ u₀ :=
      hρ_ne2.mono fun y hy ↦ hy.mono fun z hz ↦ mhdVelocity_contactWaveState hz
    have hτ_nhds : (fun y ↦ viscousShearStress μ lam
        (fun z ↦ mhdVelocity (contactWaveState γ u₀ B₀ p₀ ρ t z)) y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hvel_eq] with y hy
      have hJ : vecJacobianMat (fun z ↦ mhdVelocity (contactWaveState γ u₀ B₀ p₀ ρ t z)) y = 0 := by
        ext j i; rw [vecJacobianMat_apply]
        have hyi : (fun z ↦ mhdVelocity (contactWaveState γ u₀ B₀ p₀ ρ t z) i) =ᶠ[𝓝 y]
            fun _ ↦ u₀ i := hy.mono fun z hz ↦ congrArg (fun v : Vec d ↦ v i) hz
        rw [hyi.fderiv_eq]; simp [fderiv_const_apply]
      have hdiv : spaceDiv (fun z ↦ mhdVelocity (contactWaveState γ u₀ B₀ p₀ ρ t z)) y = 0 := by
        rw [spaceDiv_congr_nhds hy, spaceDiv_const]
      ext j i; simp [viscousShearStress_def, hJ, hdiv]
    have hB_flux : (fun y ↦ resistiveBFlux η
        (fun z ↦ mhdMagnetic (contactWaveState γ u₀ B₀ p₀ ρ t z)) y) = fun _ ↦ 0 := by
      ext y j i
      simp only [resistiveBFlux_def, mhdMagnetic_contactWaveState]
      have hJ : vecJacobianMat (fun _ : Vec d ↦ B₀) y = 0 := by
        ext a b; simp [vecJacobianMat_apply]
      simp [hJ]
    have hT_grad : (fun y ↦ spaceGrad (fun z ↦
        mhdIdealGasPressure γ (contactWaveState γ u₀ B₀ p₀ ρ t z) /
          mhdDensity (contactWaveState γ u₀ B₀ p₀ ρ t z)) y) =ᶠ[𝓝 x]
        fun y ↦ (-p₀) • ((ρ t y)⁻¹ ^ 2 • spaceGrad (ρ t) y) := by
      filter_upwards [hρ_ne2, hρ_ne, hρ2_nhds] with y hy_nhds hy0 hy2
      have hT_eq : (fun z ↦ mhdIdealGasPressure γ (contactWaveState γ u₀ B₀ p₀ ρ t z) /
          mhdDensity (contactWaveState γ u₀ B₀ p₀ ρ t z)) =ᶠ[𝓝 y]
          fun z ↦ p₀ * (ρ t z)⁻¹ :=
        hy_nhds.mono fun z hz ↦ by
          dsimp only
          rw [mhdIdealGasPressure_contactWaveState hγ hz, mhdDensity_contactWaveState,
            div_eq_mul_inv]
      have hyd : DifferentiableAt ℝ (ρ t) y := hy2.differentiableAt (by norm_num)
      have hfd : HasFDerivAt (fun z ↦ p₀ * (ρ t z)⁻¹)
          (p₀ • (-(ρ t y ^ 2)⁻¹ • fderiv ℝ (ρ t) y)) y :=
        ((hasDerivAt_inv hy0).comp_hasFDerivAt y hyd.hasFDerivAt).const_mul p₀
      ext i
      rw [spaceGrad_congr_nhds hT_eq, spaceGrad_apply, hfd.fderiv]
      simp only [PiLp.smul_apply, smul_eq_mul, spaceGrad_apply, smul_apply, inv_pow]
      ring
    have hE_nhds : (fun y ↦ resistiveEnergyFlux κ μ lam η
        (fun V ↦ mhdIdealGasPressure γ V / mhdDensity V)
        (contactWaveState γ u₀ B₀ p₀ ρ t) y) =ᶠ[𝓝 x]
        fun y ↦ (-(κ * p₀)) • ((ρ t y)⁻¹ ^ 2 • spaceGrad (ρ t) y) := by
      filter_upwards [hτ_nhds, hT_grad] with y hτy hTy
      have hBy : resistiveBFlux η
          (fun z ↦ mhdMagnetic (contactWaveState γ u₀ B₀ p₀ ρ t z)) y = 0 :=
        congrFun hB_flux y
      rw [resistiveEnergyFlux_def, hτy, hBy, hTy]
      ext i; simp [Matrix.zero_mulVec]; ring
    have hdiff_grad : DifferentiableAt ℝ (fun y ↦ (ρ t y)⁻¹ ^ 2 • spaceGrad (ρ t) y) x :=
      ((hρ_diff_x.inv h0).pow 2).smul (differentiableAt_spaceGrad h2)
    refine ⟨?_, ?_, ?_⟩
    · rw [tensorDiv_congr_nhds hτ_nhds, tensorDiv_const]
    · rw [spaceDiv_congr_nhds hE_nhds, spaceDiv_const_smul _ hdiff_grad]
    · rw [hB_flux, tensorDiv_const]
  rw [isResistiveMhdOn_iff]
  constructor
  · intro hRes t x htx
    have h0 := hρ0 t x htx
    have h2 := hρ2 t x htx
    have ht := hρt t x htx
    rcases hRes t x htx with ⟨hmass, _, henergy, _, _⟩
    rcases hlocal t x htx with ⟨_, hE_rhs, _⟩
    have hmass' : deriv (fun s ↦ ρ s x) t + spaceDiv (fun y ↦ ρ t y • u₀) x = 0 := by
      simpa [mhdEulerMassFlux_def] using hmass
    refine ⟨hmass', ?_⟩
    rw [contactWave_energy_lhs hγ u₀ B₀ h0 h2 ht, hmass', mul_zero, hE_rhs] at henergy
    have hneg : -(κ * p₀ * spaceDiv (fun y ↦ (ρ t y)⁻¹ ^ 2 • spaceGrad (ρ t) y) x) = 0 := by
      nlinarith
    exact neg_eq_zero.mp hneg
  · intro h t x htx
    have h0 := hρ0 t x htx
    have h2 := hρ2 t x htx
    have ht := hρt t x htx
    rcases h t x htx with ⟨hmass, hkappa⟩
    rcases hlocal t x htx with ⟨hτ_rhs, hE_rhs, hB_rhs⟩
    rcases contactWave_mag_lhs (γ := γ) (p₀ := p₀) u₀ B₀ h0 h2 with ⟨hmag, hdivB, _⟩
    refine ⟨?_, ?_, ?_, ?_, hdivB⟩
    · simpa [mhdEulerMassFlux_def] using hmass
    · rw [contactWave_mom_eq_lhs hγ u₀ B₀ h0 h2 ht, hmass, zero_smul, hτ_rhs]
    · rw [contactWave_energy_lhs hγ u₀ B₀ h0 h2 ht, hmass, mul_zero, hE_rhs, neg_mul, hkappa,
        neg_zero]
    · rw [hmag, hB_rhs]

/-- Concrete non-harmonic advected Gaussian contact wave witness `ρ(t, x) = 1 + exp(-‖x - t u₀‖²)`
for `1 ≤ d`, `1 < γ`, `0 < p₀`: solves `IsIdealMhdOn (mhdIdealGasPressure γ) ... Set.univ` and
lies in `mhdAdmissibleSet d` everywhere, while satisfying `IsResistiveMhdOn κ μ lam η` forces
the thermal diffusivity `κ = 0`. -/
theorem contactWave_resistive_forces_kappa_zero {d : ℕ} (hd : 1 ≤ d) {γ p₀ : ℝ}
    (hγ : 1 < γ) (hp₀ : 0 < p₀) (u₀ B₀ : Vec d) :
    IsIdealMhdOn (mhdIdealGasPressure γ)
        (contactWaveState γ u₀ B₀ p₀ (fun t x ↦ 1 + Real.exp (-‖x - t • u₀‖ ^ 2))) Set.univ ∧
      (∀ t x, contactWaveState γ u₀ B₀ p₀
          (fun t x ↦ 1 + Real.exp (-‖x - t • u₀‖ ^ 2)) t x ∈ mhdAdmissibleSet d) ∧
      (∀ κ μ lam η : ℝ,
        IsResistiveMhdOn κ μ lam η (mhdIdealGasPressure γ)
          (fun U ↦ mhdIdealGasPressure γ U / mhdDensity U)
          (contactWaveState γ u₀ B₀ p₀ (fun t x ↦ 1 + Real.exp (-‖x - t • u₀‖ ^ 2)))
          Set.univ → κ = 0) := by
  let ρ : ℝ → Vec d → ℝ := fun t x ↦ 1 + Real.exp (-‖x - t • u₀‖ ^ 2)
  let g : Vec d → ℝ := fun y ↦ 1 + Real.exp (-‖y‖ ^ 2)
  have hg_cd : ContDiff ℝ 2 g :=
    contDiff_const.add ((contDiff_norm_sq ℝ).neg.exp)
  have hρ_pos : ∀ t x, 0 < ρ t x := fun t x ↦ by
    dsimp [ρ]; linarith [Real.exp_pos (-‖x - t • u₀‖ ^ 2)]
  have hρ_ne : ∀ t x, ρ t x ≠ 0 := fun t x ↦ (hρ_pos t x).ne'
  have hρ2 : ∀ t x, ContDiffAt ℝ 2 (ρ t) x := fun t x ↦ by
    have hcomp : ρ t = fun y ↦ g (y - t • u₀) := funext fun _ ↦ rfl
    rw [hcomp]
    exact hg_cd.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  have hρt : ∀ t x, DifferentiableAt ℝ (fun s ↦ ρ s x) t := fun t x ↦
    (hg_cd.differentiable (by norm_num) _).comp t
      ((differentiableAt_const x).sub (differentiableAt_id.smul_const u₀))
  have hadv : ∀ t x, deriv (fun s ↦ ρ s x) t + spaceDiv (fun y ↦ ρ t y • u₀) x = 0 := by
    intro t x
    have hy : HasDerivAt (fun s ↦ x - s • u₀) (-u₀) t := by
      simpa using ((hasDerivAt_id t).smul_const u₀).const_sub x
    have ht_der : deriv (fun s ↦ ρ s x) t = fderiv ℝ g (x - t • u₀) (-u₀) :=
      ((hg_cd.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hy).deriv
    have hx_der : fderiv ℝ (ρ t) x = fderiv ℝ g (x - t • u₀) := by
      have hcomp : ρ t = g ∘ fun y ↦ y - t • u₀ := rfl
      have hfd := (hg_cd.differentiable (by norm_num) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const (t • u₀))
      simpa [hcomp] using hfd.fderiv
    rw [ht_der, map_neg, spaceDiv_smul_vec ((hρ2 t x).differentiableAt (by norm_num))
      (differentiableAt_const u₀), spaceDiv_const, mul_zero, add_zero, hx_der]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [isIdealMhdOn_iff]
    exact (contactWave_isMonolithicMhdOn hγ.ne' u₀ B₀
      (fun t x _ ↦ hρ_ne t x) (fun t x _ ↦ hρ2 t x) (fun t x _ ↦ hρt t x)
      (fun t x _ ↦ by rw [hadv t x, zero_mul])).1
  · intro t x
    exact mem_mhdAdmissibleSet_contactWaveState hγ hp₀ (hρ_pos t x)
  · intro κ μ lam η hRes
    have hiff := (contactWave_isResistiveMhdOn_iff hγ.ne' u₀ B₀
      (fun t x _ ↦ hρ_ne t x) (fun t x _ ↦ hρ2 t x) (fun t x _ ↦ hρt t x)).mp hRes
    have hE0 := (hiff 0 0 (Set.mem_univ _)).2
    rw [spaceDiv_inv_sq_smul_spaceGrad (hρ2 0 0) (hρ_ne 0 0)] at hE0
    let φ : ℝ → ℝ := fun r ↦ (1 + Real.exp (-r))⁻¹
    have hφ_ne : ∀ r : ℝ, 1 + Real.exp (-r) ≠ 0 := fun r ↦ by
      linarith [Real.exp_pos (-r)]
    have hφ2 : ContDiff ℝ 2 φ :=
      (contDiff_const.add (contDiff_id.neg.exp)).inv hφ_ne
    have hφ0_deriv : deriv φ 0 = 1 / 4 := by
      have h0 : HasDerivAt (fun r : ℝ ↦ 1 + Real.exp (-r)) (-1) 0 := by
        simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_add ((hasDerivAt_id 0).neg.exp)
      have hinv := h0.fun_inv (hφ_ne 0)
      simpa [φ] using hinv.deriv.trans (by norm_num)
    have hrad : (fun y : Vec d ↦ (ρ 0 y)⁻¹) = fun y ↦ φ (‖y‖ ^ 2) := by
      funext y; simp [ρ, φ]
    have hlap : Δ (fun y : Vec d ↦ (ρ 0 y)⁻¹) 0 = (d : ℝ) / 2 := by
      rw [hrad, hφ2.laplacian_comp_norm_sq 0, finrank_euclideanSpace_fin]
      simp [hφ0_deriv]; ring
    rw [hlap] at hE0
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hfac : -(p₀ * ((d : ℝ) / 2)) ≠ 0 := neg_ne_zero.mpr (by positivity)
    have hκ : κ * (-(p₀ * ((d : ℝ) / 2))) = 0 := by linarith
    exact (mul_eq_zero.mp hκ).resolve_right hfac

/-! ### Visco-advective Gaussian contact pulse -/

/-- Explicit visco-advective Gaussian contact pulse density:
`1 + (1 / 2) * (1 + 4 * ε * t) ^ (-d / 2) * exp(-‖x - t • u₀‖² / (1 + 4 * ε * t))`. -/
def gaussianPulseDensity (d : ℕ) (ε : ℝ) (u₀ : Vec d) (t : ℝ) (x : Vec d) : ℝ :=
  1 + (1 / 2 : ℝ) * (1 + 4 * ε * t) ^ (-(d : ℝ) / 2) *
    Real.exp (-‖x - t • u₀‖ ^ 2 / (1 + 4 * ε * t))

theorem gaussianPulseDensity_def (d : ℕ) (ε : ℝ) (u₀ : Vec d) (t : ℝ) (x : Vec d) :
    gaussianPulseDensity d ε u₀ t x =
      1 + (1 / 2 : ℝ) * (1 + 4 * ε * t) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - t • u₀‖ ^ 2 / (1 + 4 * ε * t)) := rfl

@[simp] theorem gaussianPulseDensity_zero_time (d : ℕ) (ε : ℝ) (u₀ x : Vec d) :
    gaussianPulseDensity d ε u₀ 0 x = 1 + (1 / 2 : ℝ) * Real.exp (-‖x‖ ^ 2) := by
  simp [gaussianPulseDensity_def]

/-- For `ε > 0` and `0 ≤ t`, `gaussianPulseDensity d ε u₀ t x` is strictly greater than `1`. -/
theorem one_lt_gaussianPulseDensity {d : ℕ} {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (u₀ x : Vec d) :
    1 < gaussianPulseDensity d ε u₀ t x := by
  have ha : 0 < 1 + 4 * ε * t := by nlinarith
  have hrpow : 0 < (1 + 4 * ε * t) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos ha _
  have hexp : 0 < Real.exp (-‖x - t • u₀‖ ^ 2 / (1 + 4 * ε * t)) := Real.exp_pos _
  rw [gaussianPulseDensity_def]
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hrpow) hexp]

/-- Uniform `[1, 3 / 2]` and time-decay upper bounds for `gaussianPulseDensity` when `ε > 0` and
`0 ≤ t`. -/
theorem gaussianPulseDensity_bounds {d : ℕ} {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (u₀ x : Vec d) :
    1 ≤ gaussianPulseDensity d ε u₀ t x ∧
      gaussianPulseDensity d ε u₀ t x ≤ 1 + (1 / 2 : ℝ) * (1 + 4 * ε * t) ^ (-(d : ℝ) / 2) ∧
      gaussianPulseDensity d ε u₀ t x ≤ 3 / 2 := by
  have ha1 : 1 ≤ 1 + 4 * ε * t := by nlinarith
  have ha0 : 0 < 1 + 4 * ε * t := by linarith
  have hrpow_pos : 0 < (1 + 4 * ε * t) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos ha0 _
  have hrpow_le : (1 + 4 * ε * t) ^ (-(d : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha1
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num))
  have hexp_le : Real.exp (-‖x - t • u₀‖ ^ 2 / (1 + 4 * ε * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ha0.le)
  have hlow : 1 ≤ gaussianPulseDensity d ε u₀ t x :=
    (one_lt_gaussianPulseDensity hε ht u₀ x).le
  have hmid : gaussianPulseDensity d ε u₀ t x ≤
      1 + (1 / 2 : ℝ) * (1 + 4 * ε * t) ^ (-(d : ℝ) / 2) := by
    rw [gaussianPulseDensity_def]
    have hmul : (1 / 2 : ℝ) * (1 + 4 * ε * t) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - t • u₀‖ ^ 2 / (1 + 4 * ε * t)) ≤
        (1 / 2 : ℝ) * (1 + 4 * ε * t) ^ (-(d : ℝ) / 2) * 1 :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    linarith
  have htop : gaussianPulseDensity d ε u₀ t x ≤ 3 / 2 := by linarith
  exact ⟨hlow, hmid, htop⟩

/-- For `1 ≤ d`, `ε > 0`, and `0 < t`, `gaussianPulseDensity d ε u₀ t x` is strictly less than
`3 / 2`. -/
theorem gaussianPulseDensity_lt_three_halves {d : ℕ} (hd : 1 ≤ d) {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 < t) (u₀ x : Vec d) : gaussianPulseDensity d ε u₀ t x < 3 / 2 := by
  have ha1 : 1 < 1 + 4 * ε * t := by nlinarith
  have hexp_neg : -(d : ℝ) / 2 < 0 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hrpow_lt : (1 + 4 * ε * t) ^ (-(d : ℝ) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg ha1 hexp_neg
  have hmid := (gaussianPulseDensity_bounds hε ht.le u₀ x).2.1
  linarith

/-- For any `ε > 0` and `T : ℝ`, `gaussianPulseDensity d ε u₀ t x` converges uniformly for
`t ∈ [0, T]` to `1` as `‖x‖ → ∞`. -/
theorem gaussianPulseDensity_tendsto_one {d : ℕ} {ε : ℝ} (hε : 0 < ε) (u₀ : Vec d) (T : ℝ) :
    TendstoUniformlyOn (fun x t ↦ gaussianPulseDensity d ε u₀ t x) (fun _ ↦ 1)
      (Filter.comap norm Filter.atTop) (Set.Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  obtain ⟨L, hL⟩ := Filter.eventually_atBot.mp
    (Real.tendsto_exp_atBot.eventually (eventually_lt_nhds (by positivity : 0 < 2 * δ)))
  let B : ℝ := max T 0 * ‖u₀‖
  let M : ℝ := 1 + 4 * ε * max T 0
  have hM_pos : 0 < M := by positivity
  let R : ℝ := B + Real.sqrt (M * max (-L) 0 + 1)
  rw [Filter.eventually_comap]
  refine Filter.eventually_atTop.mpr ⟨R, fun r hr x hxr t ht ↦ ?_⟩
  have hRx : R ≤ ‖x‖ := hxr ▸ hr
  have ht0 : 0 ≤ t := ht.1
  have htM : 1 + 4 * ε * t ≤ M := by
    have htmax : t ≤ max T 0 := ht.2.trans (le_max_left T 0)
    nlinarith
  have ha0 : 0 < 1 + 4 * ε * t := by nlinarith
  have htu : ‖t • u₀‖ ≤ B := by
    rw [norm_smul, Real.norm_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_right (ht.2.trans (le_max_left T 0)) (norm_nonneg u₀)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (M * max (-L) 0 + 1) := Real.sqrt_nonneg _
  have hdiff_le : Real.sqrt (M * max (-L) 0 + 1) ≤ ‖x - t • u₀‖ := by
    have htri : ‖x‖ - ‖t • u₀‖ ≤ ‖x - t • u₀‖ := norm_sub_norm_le x (t • u₀)
    dsimp [R] at hRx
    linarith
  have hsq_ge : M * max (-L) 0 + 1 ≤ ‖x - t • u₀‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ hsqrt_nonneg hdiff_le 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hdiv_ge : max (-L) 0 + 1 / M ≤ ‖x - t • u₀‖ ^ 2 / (1 + 4 * ε * t) := by
    have h1 : (M * max (-L) 0 + 1) / M ≤ ‖x - t • u₀‖ ^ 2 / M :=
      div_le_div_of_nonneg_right hsq_ge hM_pos.le
    have h2 : ‖x - t • u₀‖ ^ 2 / M ≤ ‖x - t • u₀‖ ^ 2 / (1 + 4 * ε * t) :=
      div_le_div_of_nonneg_left (sq_nonneg _) ha0 htM
    have hid : (M * max (-L) 0 + 1) / M = max (-L) 0 + 1 / M := by
      field_simp [hM_pos.ne']
    linarith
  have hexp_arg : -‖x - t • u₀‖ ^ 2 / (1 + 4 * ε * t) ≤ L := by
    have hnegL : -L ≤ max (-L) 0 := le_max_left (-L) 0
    have hinvM : 0 < 1 / M := by positivity
    rw [neg_div]
    linarith
  have hexp_lt : Real.exp (-‖x - t • u₀‖ ^ 2 / (1 + 4 * ε * t)) < 2 * δ := hL _ hexp_arg
  have hbounds := gaussianPulseDensity_bounds hε ht0 u₀ x
  have hrpow_le : (1 + 4 * ε * t) ^ (-(d : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num))
  have hdist : dist (1 : ℝ) (gaussianPulseDensity d ε u₀ t x) =
      gaussianPulseDensity d ε u₀ t x - 1 := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hbounds.1])]
    ring
  rw [hdist, gaussianPulseDensity_def]
  have hmul : (1 / 2 : ℝ) * (1 + 4 * ε * t) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x - t • u₀‖ ^ 2 / (1 + 4 * ε * t)) ≤
      (1 / 2 : ℝ) * 1 * Real.exp (-‖x - t • u₀‖ ^ 2 / (1 + 4 * ε * t)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_le (by norm_num)) (Real.exp_pos _).le
  linarith

private lemma gaussianPulseDensity_contDiff (d : ℕ) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (u₀ : Vec d) : ContDiff ℝ 2 (gaussianPulseDensity d ε u₀ t) := by
  have hlin : ContDiff ℝ 2 (fun y : Vec d ↦ y - t • u₀) := contDiff_id.sub contDiff_const
  have hexp : ContDiff ℝ 2 (fun y : Vec d ↦ Real.exp (-‖y - t • u₀‖ ^ 2 / (1 + 4 * ε * t))) :=
    (((hlin.norm_sq ℝ).neg).div_const (1 + 4 * ε * t)).exp
  have ha0 : 0 < 1 + 4 * ε * t := by nlinarith
  exact contDiff_const.add (contDiff_const.mul hexp)

private lemma gaussianPulseDensity_hasDerivAt_time (d : ℕ) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (u₀ x : Vec d) :
    HasDerivAt (fun s ↦ gaussianPulseDensity d ε u₀ s x)
      ((1 / 2 : ℝ) * (1 + 4 * ε * t) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - t • u₀‖ ^ 2 / (1 + 4 * ε * t)) *
        (-2 * (d : ℝ) * ε / (1 + 4 * ε * t) + 2 * ⟪x - t • u₀, u₀⟫_ℝ / (1 + 4 * ε * t) +
          4 * ε * ‖x - t • u₀‖ ^ 2 / (1 + 4 * ε * t) ^ 2)) t := by
  let a : ℝ → ℝ := fun s ↦ 1 + 4 * ε * s
  have ha_pos : 0 < a t := by dsimp [a]; nlinarith
  have ha_ne : a t ≠ 0 := ha_pos.ne'
  have ha_der : HasDerivAt a (4 * ε) t := by
    have h1 := ((hasDerivAt_id t).const_mul (4 * ε)).const_add (1 : ℝ)
    simpa [a] using h1
  have hrpow_der : HasDerivAt (fun s ↦ a s ^ (-(d : ℝ) / 2))
      (-(d : ℝ) / 2 * a t ^ (-(d : ℝ) / 2 - 1) * (4 * ε)) t := by
    convert ha_der.rpow_const (p := -(d : ℝ) / 2) (Or.inl ha_ne) using 1
    ring
  have hy_der : HasDerivAt (fun s ↦ x - s • u₀) (-u₀) t := by
    simpa using ((hasDerivAt_id t).smul_const u₀).const_sub x
  have hnorm_der : HasDerivAt (fun s ↦ ‖x - s • u₀‖ ^ 2) (-2 * ⟪x - t • u₀, u₀⟫_ℝ) t := by
    have h1 := hy_der.inner ℝ hy_der
    simp_rw [real_inner_self_eq_norm_sq, inner_neg_left, inner_neg_right, real_inner_comm u₀] at h1
    convert h1 using 1
    rw [real_inner_comm]; ring
  have harg_der : HasDerivAt (fun s ↦ -‖x - s • u₀‖ ^ 2 / a s)
      ((2 * ⟪x - t • u₀, u₀⟫_ℝ) / a t + 4 * ε * ‖x - t • u₀‖ ^ 2 / a t ^ 2) t := by
    convert hnorm_der.fun_neg.fun_div ha_der ha_ne using 1
    field_simp [ha_ne]; ring
  have hexp_der : HasDerivAt (fun s ↦ Real.exp (-‖x - s • u₀‖ ^ 2 / a s))
      (Real.exp (-‖x - t • u₀‖ ^ 2 / a t) *
        ((2 * ⟪x - t • u₀, u₀⟫_ℝ) / a t + 4 * ε * ‖x - t • u₀‖ ^ 2 / a t ^ 2)) t :=
    harg_der.exp
  have hprod := (hrpow_der.fun_mul hexp_der).const_mul (1 / 2 : ℝ) |>.const_add 1
  have hrpow_sub : a t ^ (-(d : ℝ) / 2 - 1) = a t ^ (-(d : ℝ) / 2) / a t := by
    rw [Real.rpow_sub ha_pos, Real.rpow_one]
  simp_rw [gaussianPulseDensity_def]
  convert hprod using 1
  · ext s; dsimp only [a]; ring
  · rw [hrpow_sub]; field_simp [ha_ne]; ring

/-- For `ε > 0` and `0 ≤ t`, the visco-advective Gaussian contact pulse `gaussianPulseDensity`
solves the scalar advection-diffusion equation `∂_t ρ + ∇ ⋅ (ρ u₀) = ε Δρ`. -/
theorem gaussianPulseDensity_solves_contact {d : ℕ} {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (u₀ x : Vec d) :
    deriv (fun s ↦ gaussianPulseDensity d ε u₀ s x) t +
      spaceDiv (fun y ↦ gaussianPulseDensity d ε u₀ t y • u₀) x =
      ε * Δ (gaussianPulseDensity d ε u₀ t) x := by
  let a : ℝ := 1 + 4 * ε * t
  have ha_pos : 0 < a := by dsimp [a]; nlinarith
  have ha_ne : a ≠ 0 := ha_pos.ne'
  let P : ℝ := a ^ (-(d : ℝ) / 2)
  let z : Vec d := x - t • u₀
  let E : ℝ := Real.exp (-‖z‖ ^ 2 / a)
  have hderiv : deriv (fun s ↦ gaussianPulseDensity d ε u₀ s x) t =
      (1 / 2 : ℝ) * P * E *
        (-2 * (d : ℝ) * ε / a + 2 * ⟪z, u₀⟫_ℝ / a + 4 * ε * ‖z‖ ^ 2 / a ^ 2) :=
    (gaussianPulseDensity_hasDerivAt_time d hε ht u₀ x).deriv
  have hfd_x : fderiv ℝ (gaussianPulseDensity d ε u₀ t) x u₀ =
      (1 / 2 : ℝ) * P * E * (-2 * ⟪z, u₀⟫_ℝ / a) := by
    have hy : HasFDerivAt (fun y : Vec d ↦ y - t • u₀) (ContinuousLinearMap.id ℝ (Vec d)) x :=
      (hasFDerivAt_id x).sub_const (t • u₀)
    have hnorm : HasFDerivAt (fun y : Vec d ↦ ‖y - t • u₀‖ ^ 2) (2 • innerSL ℝ z) x := by
      simpa [Function.comp_def] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt.comp x hy
    have harg : HasFDerivAt (fun y : Vec d ↦ -‖y - t • u₀‖ ^ 2 / a)
        ((-1 / a) • (2 • innerSL ℝ z)) x := by
      have hrewrite : (fun y : Vec d ↦ -‖y - t • u₀‖ ^ 2 / a) =
          fun y ↦ (-1 / a) * ‖y - t • u₀‖ ^ 2 := funext fun y ↦ by ring
      rw [hrewrite]
      exact hnorm.const_mul (-1 / a)
    have hexp := harg.exp
    have htot := ((hexp.const_mul ((1 / 2 : ℝ) * P)).const_add 1)
    have hfd_eq : fderiv ℝ (gaussianPulseDensity d ε u₀ t) x =
        ((1 / 2 : ℝ) * P) • (E • ((-1 / a) • (2 • innerSL ℝ z))) := htot.fderiv
    rw [hfd_eq]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hdiv : spaceDiv (fun y ↦ gaussianPulseDensity d ε u₀ t y • u₀) x =
      (1 / 2 : ℝ) * P * E * (-2 * ⟪z, u₀⟫_ℝ / a) := by
    have hdiff := (gaussianPulseDensity_contDiff d hε ht u₀).differentiable (by norm_num) x
    rw [spaceDiv_smul_vec hdiff (differentiableAt_const u₀), spaceDiv_const, mul_zero, add_zero,
      hfd_x]
  let φ : ℝ → ℝ := fun r ↦ Real.exp (-r / a)
  have hφ2 : ContDiff ℝ 2 φ := ((contDiff_id.neg).div_const a).exp
  have hφ_d1 : ∀ r, deriv φ r = (-1 / a) * Real.exp (-r / a) := fun r ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ -s / a) (-1 / a) r := by
      simpa using (hasDerivAt_id r).neg.div_const a
    rw [show φ = fun s ↦ Real.exp (-s / a) from rfl, harg.exp.deriv]; ring
  have hφ_d2 : ∀ r, deriv (deriv φ) r = (1 / a ^ 2) * Real.exp (-r / a) := fun r ↦ by
    have hfun : deriv φ = fun s ↦ (-1 / a) * Real.exp (-s / a) := funext hφ_d1
    have harg : HasDerivAt (fun s : ℝ ↦ -s / a) (-1 / a) r := by
      simpa using (hasDerivAt_id r).neg.div_const a
    rw [hfun, (harg.exp.const_mul (-1 / a)).deriv]
    field_simp [ha_ne]
  let g₁ : Vec d → ℝ := fun _ ↦ (1 : ℝ)
  let g₂ : Vec d → ℝ := fun y : Vec d ↦
    ((1 / 2 : ℝ) * P) • (fun w : Vec d ↦ φ (‖w‖ ^ 2)) (y + -(t • u₀))
  have hρ_rad : gaussianPulseDensity d ε u₀ t = g₁ + g₂ := by
    funext y
    simp only [g₁, g₂, gaussianPulseDensity_def, Pi.add_apply, smul_eq_mul, φ, P, a]
    rw [show y + -(t • u₀) = y - t • u₀ from (sub_eq_add_neg y (t • u₀)).symm]
  have hrad_cd :
      ContDiffAt ℝ 2 (fun y : Vec d ↦ (fun w : Vec d ↦ φ (‖w‖ ^ 2)) (y + -(t • u₀))) x :=
    (hφ2.comp (contDiff_norm_sq ℝ)).contDiffAt.comp x (contDiffAt_id.add contDiffAt_const)
  have hg₂_cd : ContDiffAt ℝ 2 g₂ x := hrad_cd.const_smul _
  have hlap : Δ (gaussianPulseDensity d ε u₀ t) x =
      (1 / 2 : ℝ) * P * E * (4 * ‖z‖ ^ 2 / a ^ 2 - 2 * (d : ℝ) / a) := by
    rw [hρ_rad, contDiffAt_const.laplacian_add hg₂_cd, laplacian_const,
      Pi.zero_apply, zero_add]
    change Δ (((1 / 2 : ℝ) * P) •
      fun y : Vec d ↦ (fun w : Vec d ↦ φ (‖w‖ ^ 2)) (y + -(t • u₀))) x = _
    rw [laplacian_smul _ hrad_cd,
      TauCeti.laplacian_comp_add_right (fun w : Vec d ↦ φ (‖w‖ ^ 2)) (-(t • u₀))]
    dsimp only
    rw [hφ2.laplacian_comp_norm_sq, finrank_euclideanSpace_fin,
      show x + -(t • u₀) = z from (sub_eq_add_neg x (t • u₀)).symm,
      hφ_d2, hφ_d1]
    simp only [smul_eq_mul, E]
    ring
  rw [hderiv, hdiv, hlap]
  field_simp [ha_ne]; ring

/-- For `1 < γ`, `0 < p₀`, and `0 < ε`, the contact wave state built from `gaussianPulseDensity`
solves `IsMonolithicMhdOn (mhdIdealGasPressure γ) ε` globally on `[0, ∞) × ℝ^d` and stays in
`mhdAdmissibleSet d` everywhere on `[0, ∞) × ℝ^d`. -/
theorem gaussianPulseMhd_isMonolithicMhdOn {d : ℕ} {γ ε p₀ : ℝ}
    (hγ : 1 < γ) (hp₀ : 0 < p₀) (hε : 0 < ε) (u₀ B₀ : Vec d) :
    IsMonolithicMhdOn (mhdIdealGasPressure γ) ε
        (contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀)) (Set.Ici 0 ×ˢ Set.univ) ∧
      ∀ t x, (t, x) ∈ Set.Ici 0 ×ˢ Set.univ →
        contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀) t x ∈ mhdAdmissibleSet d := by
  have hsol := contactWave_isMonolithicMhdOn (p₀ := p₀) hγ.ne' u₀ B₀
    (ρ := gaussianPulseDensity d ε u₀) (D := Set.Ici 0 ×ˢ Set.univ)
    (fun t x ht ↦ (lt_trans zero_lt_one (one_lt_gaussianPulseDensity hε ht.1 u₀ x)).ne')
    (fun t x ht ↦ (gaussianPulseDensity_contDiff d hε ht.1 u₀).contDiffAt)
    (fun t x ht ↦ (gaussianPulseDensity_hasDerivAt_time d hε ht.1 u₀ x).differentiableAt)
    (fun t x ht ↦ gaussianPulseDensity_solves_contact hε ht.1 u₀ x)
  refine ⟨hsol.1, fun t x ht ↦ ?_⟩
  exact mem_mhdAdmissibleSet_contactWaveState hγ hp₀
    (lt_trans zero_lt_one (one_lt_gaussianPulseDensity hε ht.1 u₀ x))

end Papers.arxiv_2206_09568
