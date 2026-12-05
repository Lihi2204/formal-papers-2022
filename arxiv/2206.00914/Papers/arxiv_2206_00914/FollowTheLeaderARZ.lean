module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felisia Angela Chiarello, Andrea Tosin,
   "Macroscopic limits of non-local kinetic descriptions of vehicular traffic", arXiv:2206.00914
   (v1), https://arxiv.org/abs/2206.00914, DOI: https://doi.org/10.3934/krm.2022038. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00914.FollowTheLeader
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Aw–Rascle–Zhang Hydrodynamic Limit of Follow-the-Leader Dynamics

This module formalizes the hydrodynamic closure and Aw–Rascle–Zhang (ARZ) macroscopic limit in
Section 3 (`sect:approx.hydro`) of Chiarello and Tosin:
1. Collisional invariants `φ(v) = 1` and `φ(v) = v` of `Q_B(f, f)`, the second-moment energy
   dissipation identity `∫₀¹ v² Q_B(f, f) dv = λ (1 - λ) ρ² (u² - E)` (`eq:int.v^2Q`), and the
   first moment of the spatial correction `Q_B(f, ∂_x f)`.
2. Derivation of the scaled macroscopic balance laws (`eq:feps-balance.laws`) from the scaled
   kinetic equation `∂_t f^ε + v ∂_x f^ε = (ℬ₀ / ε) Q_B(f^ε, f^ε) + ℬ₁ Q_B(f^ε, ∂_x f^ε)`
   (`eq:kinetic.strong.eps-2nd.ord`) via differentiation under the integral sign and the
   strong-to-weak Boltzmann change of variables.
3. Local monokinetic closure `E⁰ = (u⁰)²` for `0 < λ < 1` and derivation of the ARZ system
   (`eq:ARZ`) with pseudo-pressure `p(ρ) = (λ ℬ₁ / 2) ρ` via `HasDerivAt` product rules.
4. Hyperbolicity (`arzEigenvalues_charpoly`, `arzFluxJacobian_isRoot_iff`) and front-rear
   anisotropy (`≤ u` since `ℬ₁ > 0`).

## Main declarations

- `integral_boltzmannFTLWeak_one`, `integral_boltzmannFTLWeak_id`: Collisional invariants
  `φ(v) = 1, v`.
- `integral_boltzmannFTLWeak_sq`: Energy relaxation identity (`eq:int.v^2Q`).
- `integral_boltzmannFTLWeak_correction_id`: First moment of `Q_B(f, ∂_x f)`
  (`eq:feps-balance.laws`).
- `ftlScaledBalanceLaws`: Mass and momentum balance laws (`eq:feps-balance.laws`) from
  `eq:kinetic.strong.eps-2nd.ord`.
- `ftlLocalEquilibrium_energy_eq`, `arzMacroscopicSystem_of_balanceLaws`: Monokinetic energy
  closure and PDE derivation of the ARZ system (`eq:ARZ`).
- `arzFluxJacobian`, `arzEigenvalues_charpoly`, `arzFluxJacobian_isRoot_iff`,
  `arzEigenvalues_le_speed`: Hyperbolicity, eigenvalue characterization, and anisotropy (`≤ u`).

## Source correspondence

- `CfTa-kinetic_nonlocal.tex` (`arXiv:2206.00914v1`), Section 3:
  `eq:kinetic.strong.eps-2nd.ord`, `eq:int.v^2Q`, `eq:feps-balance.laws`, `eq:ARZ`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_00914

open MeasureTheory Set Filter Polynomial
open scoped Topology

/-! ### Collisional Invariants, Energy Identity & Correction Moments (`eq:int.v^2Q`) -/

/-- Mass conservation for the local Boltzmann FTL operator: `φ ≡ 1` is a collisional invariant, so
`∫₀¹ Q_B(f, g)(x, v) dv = 0` (`sect:approx.hydro`). -/
theorem integral_boltzmannFTLWeak_one (lam : ℝ) (f g : ℝ → ℝ → ℝ) (x : ℝ) :
    boltzmannFTLWeakOperator lam f g (fun _ ↦ 1) x = 0 := by
  simp [boltzmannFTLWeakOperator_def]

private lemma boltzmannFTLWeakOperator_id_eq {lam : ℝ} {f g : ℝ → ℝ → ℝ} {x : ℝ}
    (hf0 : IntervalIntegrable (f x) volume 0 1)
    (hf1 : IntervalIntegrable (fun v ↦ v * f x v) volume 0 1)
    (hg0 : IntervalIntegrable (g x) volume 0 1)
    (hg1 : IntervalIntegrable (fun v ↦ v * g x v) volume 0 1) :
    boltzmannFTLWeakOperator lam f g id x =
      (lam / 2 : ℝ) * (velDensity f x * velMomentum g x - velMomentum f x * velDensity g x) := by
  rw [boltzmannFTLWeakOperator_def]
  have hv_eval : ∀ vStar : ℝ,
      (∫ v in (0 : ℝ)..1, (id (ftlDirectVel lam vStar v) - id v) * f x v * g x vStar) =
      lam * (vStar * g x vStar * velDensity f x - g x vStar * velMomentum f x) := by
    intro vStar
    have hrew :
        (fun v ↦ (id (ftlDirectVel lam vStar v) - id v) * f x v * g x vStar) =
        (fun v ↦ (lam * g x vStar) * (vStar * f x v - v * f x v)) := by
      ext v; simp only [id_eq, ftlDirectVel_apply]; ring
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hf0.const_mul _) hf1,
      intervalIntegral.integral_const_mul, ← velDensity_def, ← velMomentum_def]
    ring
  simp_rw [hv_eval, intervalIntegral.integral_const_mul]
  have hrew2 :
      (fun vStar ↦ vStar * g x vStar * velDensity f x - g x vStar * velMomentum f x) =
      (fun vStar ↦ velDensity f x * (vStar * g x vStar) - velMomentum f x * g x vStar) := by
    ext vStar; ring
  rw [hrew2, intervalIntegral.integral_sub (hg1.const_mul _) (hg0.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← velMomentum_def, ← velDensity_def]
  ring

/-- Momentum conservation for `Q_B(f, f)`: `φ(v) = v` is a collisional invariant of `Q_B(f, f)`,
so `∫₀¹ v Q_B(f, f)(x, v) dv = 0` (`sect:approx.hydro`). -/
theorem integral_boltzmannFTLWeak_id (lam : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ)
    (hf0 : IntervalIntegrable (f x) volume 0 1)
    (hf1 : IntervalIntegrable (fun v ↦ v * f x v) volume 0 1) :
    boltzmannFTLWeakOperator lam f f id x = 0 := by
  rw [boltzmannFTLWeakOperator_id_eq hf0 hf1 hf0 hf1]
  ring

/-- Second-moment energy relaxation identity (`eq:int.v^2Q`):
`∫₀¹ v² Q_B(f, f)(x, v) dv = λ (1 - λ) ρ(x)² (u(x)² - E(x))`. -/
theorem integral_boltzmannFTLWeak_sq {lam : ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hρx : velDensity f x ≠ 0)
    (hf0 : IntervalIntegrable (f x) volume 0 1)
    (hf1 : IntervalIntegrable (fun v ↦ v * f x v) volume 0 1)
    (hf2 : IntervalIntegrable (fun v ↦ v ^ 2 * f x v) volume 0 1) :
    boltzmannFTLWeakOperator lam f f (fun v ↦ v ^ 2) x =
      lam * (1 - lam) * velDensity f x ^ 2 * (velMeanSpeed f x ^ 2 - velEnergy f x) := by
  rw [boltzmannFTLWeakOperator_def]
  have hinner : ∀ vStar : ℝ,
      (∫ v in (0 : ℝ)..1,
        (ftlDirectVel lam vStar v ^ 2 - v ^ 2) * f x v * f x vStar) =
      lam * (f x vStar *
        (2 * (1 - lam) * vStar * velMomentum f x +
          lam * vStar ^ 2 * velDensity f x - (2 - lam) * velSecondMoment f x)) := by
    intro vStar
    have hrew :
        (fun v ↦ (ftlDirectVel lam vStar v ^ 2 - v ^ 2) * f x v * f x vStar) =
        (fun v ↦ (lam * f x vStar) *
          ((2 * (1 - lam) * vStar * (v * f x v) + lam * vStar ^ 2 * f x v) -
            (2 - lam) * (v ^ 2 * f x v))) := by
      ext v; simp only [ftlDirectVel_apply]; ring
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((hf1.const_mul _).add (hf0.const_mul _)) (hf2.const_mul _),
      intervalIntegral.integral_add (hf1.const_mul _) (hf0.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← velMomentum_def, ← velDensity_def,
      ← velSecondMoment_def]
    ring
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  have hrew2 :
      (fun vStar ↦ f x vStar * (2 * (1 - lam) * vStar * velMomentum f x +
        lam * vStar ^ 2 * velDensity f x - (2 - lam) * velSecondMoment f x)) =
      (fun vStar ↦ (2 * (1 - lam) * velMomentum f x * (vStar * f x vStar) +
        lam * velDensity f x * (vStar ^ 2 * f x vStar)) -
        (2 - lam) * velSecondMoment f x * f x vStar) := by
    ext vStar; ring
  rw [hrew2, intervalIntegral.integral_sub ((hf1.const_mul _).add (hf2.const_mul _))
      (hf0.const_mul _),
    intervalIntegral.integral_add (hf1.const_mul _) (hf2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← velMomentum_def, ← velSecondMoment_def,
    ← velDensity_def]
  have h1 := velDensity_mul_velMeanSpeed hρx
  have h2 := velDensity_mul_velEnergy hρx
  have hlhs :
      (1 / 2 : ℝ) * (lam * (2 * (1 - lam) * velMomentum f x * velMomentum f x +
        lam * velDensity f x * velSecondMoment f x -
        (2 - lam) * velSecondMoment f x * velDensity f x)) =
      lam * (1 - lam) * velDensity f x ^ 2 * (velMeanSpeed f x ^ 2 - velEnergy f x) := by
    rw [← h1, ← h2]; ring
  exact hlhs

/-- First moment of the spatial correction operator `Q_B(f, ∂_x f)` (`eq:feps-balance.laws`):
`∫₀¹ v Q_B(f, ∂_x f)(x, v) dv = (λ / 2) * (ρ(x) * ∂_x (ρ u)(x) - ρ u(x) * ∂_x ρ(x))`. -/
theorem integral_boltzmannFTLWeak_correction_id {lam : ℝ} {f dfx : ℝ → ℝ → ℝ} {x : ℝ}
    (hf0 : IntervalIntegrable (f x) volume 0 1)
    (hf1 : IntervalIntegrable (fun v ↦ v * f x v) volume 0 1)
    (hdf0 : IntervalIntegrable (dfx x) volume 0 1)
    (hdf1 : IntervalIntegrable (fun v ↦ v * dfx x v) volume 0 1) :
    boltzmannFTLWeakOperator lam f dfx id x =
      (lam / 2 : ℝ) *
        (velDensity f x * velMomentum dfx x - velMomentum f x * velDensity dfx x) :=
  boltzmannFTLWeakOperator_id_eq hf0 hf1 hdf0 hdf1

/-! ### Scaled Hydrodynamic Balance Laws (`eq:kinetic.strong.eps-2nd.ord`,
  `eq:feps-balance.laws`) -/

/-- Algebraic rescaling of `eq:kinetic.strong.eps-2nd.ord` via right-linearity of `Q_B`:
`(1 / ε) (ℬ₀ Q_B(f, f) + ℬ₁ Q_B(f, ε ∂_x f)) = (ℬ₀ / ε) Q_B(f, f) + ℬ₁ Q_B(f, ∂_x f)` for
`ε ≠ 0`. -/
theorem ftlScaledKineticEquation_rhs_eq {B : ℝ → ℝ} {lam eps : ℝ} {f dfx : ℝ → ℝ → ℝ}
    {x v : ℝ} (heps : eps ≠ 0) :
    (1 / eps) *
        (kernelMass B * boltzmannFTLOperator lam f f x v +
          kernelFirstMoment B * boltzmannFTLOperator lam f (eps • dfx) x v) =
      (kernelMass B / eps) * boltzmannFTLOperator lam f f x v +
        kernelFirstMoment B * boltzmannFTLOperator lam f dfx x v := by
  rw [boltzmannFTLOperator_smul_right]
  field_simp [heps]

private lemma intervalIntegrable_of_norm_le_ae {g b : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 1)))
    (h_bound : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)), ‖g v‖ ≤ b v)
    (hb : IntervalIntegrable b volume 0 1) :
    IntervalIntegrable g volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hb ⊢
  exact hb.mono' hg_meas h_bound

private lemma integrable_fst_mul_Ioc_prod {F : ℝ × ℝ → ℝ}
    (hF : Integrable F ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)))) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 * F p)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod
      (volume.restrict (Ioc (0 : ℝ) 1))), p.1 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  refine hF.norm.mono' (continuous_fst.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
  filter_upwards [hae] with p hp
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith [hp.1], hp.2⟩)

private lemma boltzmannFTLOperator_intervalIntegrable {lam : ℝ} {f g : ℝ → ℝ → ℝ} {x₀ : ℝ}
    (hswap : Integrable
      (fun p : ℝ × ℝ ↦
        (1 / (1 - lam)) * (Icc (0 : ℝ) 1).indicator (f x₀) (ftlInverseVel lam p.2 p.1) *
          g x₀ p.2 - f x₀ p.1 * g x₀ p.2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)))) :
    IntervalIntegrable (boltzmannFTLOperator lam f g x₀) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hprod := (hswap.integral_prod_left).const_mul (1 / 2 : ℝ)
  refine hprod.congr (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [boltzmannFTLOperator_def, intervalIntegral.integral_of_le zero_le_one]

/-- Derivation of the scaled macroscopic balance laws (`eq:feps-balance.laws`) from the scaled
kinetic equation `∂_t f^ε + v ∂_x f^ε = (ℬ₀ / ε) Q_B(f^ε, f^ε) + ℬ₁ Q_B(f^ε, ∂_x f^ε)`
(`eq:kinetic.strong.eps-2nd.ord`) at `(x₀, t₀)` with `ε ≠ 0` and `λ ∈ [0, 1)`. -/
theorem ftlScaledBalanceLaws {B : ℝ → ℝ} {lam eps x₀ t₀ : ℝ}
    (fEps : ℝ → ℝ → ℝ → ℝ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (_heps : eps ≠ 0)
    {st sx : Set ℝ} {bt bx : ℝ → ℝ}
    (hst : st ∈ 𝓝 t₀)
    (ht_meas : ∀ᶠ τ in 𝓝 t₀,
      AEStronglyMeasurable (fun v ↦ fEps x₀ v τ) (volume.restrict (Ioc 0 1)))
    (ht_int : IntervalIntegrable (fun v ↦ fEps x₀ v t₀) volume 0 1)
    (hdt_meas : AEStronglyMeasurable (fun v ↦ deriv (fun s ↦ fEps x₀ v s) t₀)
      (volume.restrict (Ioc 0 1)))
    (hdt_bound : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)),
      ∀ τ ∈ st, ‖deriv (fun s ↦ fEps x₀ v s) τ‖ ≤ bt v)
    (hbt_int : IntervalIntegrable bt volume 0 1)
    (hdt_diff : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)),
      ∀ τ ∈ st, DifferentiableAt ℝ (fun s ↦ fEps x₀ v s) τ)
    (hsx : sx ∈ 𝓝 x₀)
    (hx_meas : ∀ᶠ y in 𝓝 x₀,
      AEStronglyMeasurable (fun v ↦ fEps y v t₀) (volume.restrict (Ioc 0 1)))
    (hdx_meas : AEStronglyMeasurable (fun v ↦ deriv (fun z ↦ fEps z v t₀) x₀)
      (volume.restrict (Ioc 0 1)))
    (hdx_bound : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)),
      ∀ y ∈ sx, ‖deriv (fun z ↦ fEps z v t₀) y‖ ≤ bx v)
    (hbx_int : IntervalIntegrable bx volume 0 1)
    (hdx_diff : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)),
      ∀ y ∈ sx, DifferentiableAt ℝ (fun z ↦ fEps z v t₀) y)
    (hgain : ∀ vStar : ℝ,
      IntervalIntegrable
        (fun v ↦ (1 / (1 - lam)) *
          (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps x₀ w t₀) (ftlInverseVel lam vStar v))
        volume 0 1)
    (hswap_ff : Integrable
      (fun p : ℝ × ℝ ↦
        (1 / (1 - lam)) * (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps x₀ w t₀)
            (ftlInverseVel lam p.2 p.1) * fEps x₀ p.2 t₀ -
          fEps x₀ p.1 t₀ * fEps x₀ p.2 t₀)
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))))
    (hswap_fdf : Integrable
      (fun p : ℝ × ℝ ↦
        (1 / (1 - lam)) * (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps x₀ w t₀)
            (ftlInverseVel lam p.2 p.1) * deriv (fun z ↦ fEps z p.2 t₀) x₀ -
          fEps x₀ p.1 t₀ * deriv (fun z ↦ fEps z p.2 t₀) x₀)
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))))
    (hpde : ∀ v ∈ Icc (0 : ℝ) 1,
      deriv (fun τ ↦ fEps x₀ v τ) t₀ + v * deriv (fun y ↦ fEps y v t₀) x₀ =
        (kernelMass B / eps) *
            boltzmannFTLOperator lam (fun y w ↦ fEps y w t₀) (fun y w ↦ fEps y w t₀) x₀ v +
          kernelFirstMoment B *
            boltzmannFTLOperator lam (fun y w ↦ fEps y w t₀)
              (fun y w ↦ deriv (fun z ↦ fEps z w t₀) y) x₀ v) :
    deriv (fun τ ↦ velDensity (fun y v ↦ fEps y v τ) x₀) t₀ +
        deriv (fun y ↦ velMomentum (fun z v ↦ fEps z v t₀) y) x₀ = 0 ∧
      deriv (fun τ ↦ velMomentum (fun y v ↦ fEps y v τ) x₀) t₀ +
        deriv (fun y ↦ velSecondMoment (fun z v ↦ fEps z v t₀) y) x₀ =
      (lam * kernelFirstMoment B / 2) *
        (velDensity (fun y v ↦ fEps y v t₀) x₀ *
           deriv (fun y ↦ velMomentum (fun z v ↦ fEps z v t₀) y) x₀ -
         velMomentum (fun y v ↦ fEps y v t₀) x₀ *
           deriv (fun y ↦ velDensity (fun z v ↦ fEps z v t₀) y) x₀) := by
  let f_t0 : ℝ → ℝ → ℝ := fun y v ↦ fEps y v t₀
  let df_x : ℝ → ℝ → ℝ := fun y v ↦ deriv (fun z ↦ fEps z v t₀) y
  have hae_v : ∀ᵐ v ∂(volume.restrict (Ioc (0 : ℝ) 1)), v ∈ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  have hpow_le_one : ∀ v ∈ Ioc (0 : ℝ) 1, |v| ≤ 1 ∧ |v ^ 2| ≤ 1 := fun v hv ↦
    ⟨abs_le.mpr ⟨by linarith [hv.1], hv.2⟩,
      abs_le.mpr ⟨by nlinarith [hv.1], by nlinarith [hv.1, hv.2]⟩⟩
  have hdt_ρ : deriv (fun τ ↦ velDensity (fun y v ↦ fEps y v τ) x₀) t₀ =
      ∫ v in (0 : ℝ)..1, deriv (fun s ↦ fEps x₀ v s) t₀ := by
    have hd := hasDerivAt_intervalIntegral_zero_one hst ht_meas ht_int hdt_meas hdt_bound hbt_int
      (by filter_upwards [hdt_diff] with v hv τ hτ; exact (hv τ hτ).hasDerivAt)
    simpa [velDensity_def] using hd.deriv
  have hdt_m : deriv (fun τ ↦ velMomentum (fun y v ↦ fEps y v τ) x₀) t₀ =
      ∫ v in (0 : ℝ)..1, v * deriv (fun s ↦ fEps x₀ v s) t₀ := by
    have hd := hasDerivAt_intervalIntegral_zero_one hst
      (ht_meas.mono fun τ hτ ↦ continuous_id.aestronglyMeasurable.mul hτ)
      (ht_int.continuousOn_mul continuousOn_id)
      (continuous_id.aestronglyMeasurable.mul hdt_meas)
      (by
        filter_upwards [hae_v, hdt_bound] with v hv hbv τ hτ
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hpow_le_one v hv).1 |>.trans (hbv τ hτ))
      hbt_int
      (by filter_upwards [hdt_diff] with v hv τ hτ; exact (hv τ hτ).hasDerivAt.const_mul v)
    simpa [velMomentum_def] using hd.deriv
  have hdx_ρ : deriv (fun y ↦ velDensity f_t0 y) x₀ = ∫ v in (0 : ℝ)..1, df_x x₀ v := by
    have hd := hasDerivAt_intervalIntegral_zero_one hsx hx_meas ht_int hdx_meas hdx_bound hbx_int
      (by filter_upwards [hdx_diff] with v hv y hy; exact (hv y hy).hasDerivAt)
    simpa [velDensity_def] using hd.deriv
  have hdx_m : deriv (fun y ↦ velMomentum f_t0 y) x₀ = ∫ v in (0 : ℝ)..1, v * df_x x₀ v := by
    have hd := hasDerivAt_intervalIntegral_zero_one hsx
      (hx_meas.mono fun y hy ↦ continuous_id.aestronglyMeasurable.mul hy)
      (ht_int.continuousOn_mul continuousOn_id)
      (continuous_id.aestronglyMeasurable.mul hdx_meas)
      (by
        filter_upwards [hae_v, hdx_bound] with v hv hbv y hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hpow_le_one v hv).1 |>.trans (hbv y hy))
      hbx_int
      (by filter_upwards [hdx_diff] with v hv y hy; exact (hv y hy).hasDerivAt.const_mul v)
    simpa [velMomentum_def] using hd.deriv
  have hdx_e : deriv (fun y ↦ velSecondMoment f_t0 y) x₀ =
      ∫ v in (0 : ℝ)..1, v ^ 2 * df_x x₀ v := by
    have hd := hasDerivAt_intervalIntegral_zero_one hsx
      (hx_meas.mono fun y hy ↦ (continuous_pow 2).aestronglyMeasurable.mul hy)
      (ht_int.continuousOn_mul (continuous_pow 2).continuousOn)
      ((continuous_pow 2).aestronglyMeasurable.mul hdx_meas)
      (by
        filter_upwards [hae_v, hdx_bound] with v hv hbv y hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hpow_le_one v hv).2 |>.trans (hbv y hy))
      hbx_int
      (by filter_upwards [hdx_diff] with v hv y hy; exact (hv y hy).hasDerivAt.const_mul (v ^ 2))
    simpa [velSecondMoment_def] using hd.deriv
  have hdt_int0 : IntervalIntegrable (fun v ↦ deriv (fun s ↦ fEps x₀ v s) t₀) volume 0 1 :=
    intervalIntegrable_of_norm_le_ae hdt_meas
      (by filter_upwards [hdt_bound] with v hv; exact hv t₀ (mem_of_mem_nhds hst)) hbt_int
  have hdt_int1 : IntervalIntegrable (fun v ↦ v * deriv (fun s ↦ fEps x₀ v s) t₀) volume 0 1 :=
    hdt_int0.continuousOn_mul continuousOn_id
  have hdx_int0 : IntervalIntegrable (df_x x₀) volume 0 1 :=
    intervalIntegrable_of_norm_le_ae hdx_meas
      (by filter_upwards [hdx_bound] with v hv; exact hv x₀ (mem_of_mem_nhds hsx)) hbx_int
  have hdx_int1 : IntervalIntegrable (fun v ↦ v * df_x x₀ v) volume 0 1 :=
    hdx_int0.continuousOn_mul continuousOn_id
  have hdx_int2 : IntervalIntegrable (fun v ↦ v ^ 2 * df_x x₀ v) volume 0 1 :=
    hdx_int0.continuousOn_mul (continuous_pow 2).continuousOn
  have hQ_ff_int : IntervalIntegrable (boltzmannFTLOperator lam f_t0 f_t0 x₀) volume 0 1 :=
    boltzmannFTLOperator_intervalIntegrable hswap_ff
  have hQ_fdf_int : IntervalIntegrable (boltzmannFTLOperator lam f_t0 df_x x₀) volume 0 1 :=
    boltzmannFTLOperator_intervalIntegrable hswap_fdf
  have hQ_ff_id_int :
      IntervalIntegrable (fun v ↦ v * boltzmannFTLOperator lam f_t0 f_t0 x₀ v) volume 0 1 :=
    hQ_ff_int.continuousOn_mul continuousOn_id
  have hQ_fdf_id_int :
      IntervalIntegrable (fun v ↦ v * boltzmannFTLOperator lam f_t0 df_x x₀ v) volume 0 1 :=
    hQ_fdf_int.continuousOn_mul continuousOn_id
  have hpost_id : ∀ vStar : ℝ,
      IntervalIntegrable (fun v ↦ id (ftlDirectVel lam vStar v) * f_t0 x₀ v) volume 0 1 := by
    intro vStar
    have hcont : Continuous (fun v ↦ id (ftlDirectVel lam vStar v)) :=
      continuous_id.add (continuous_const.mul (continuous_const.sub continuous_id))
    exact ht_int.continuousOn_mul hcont.continuousOn
  have hQ_ff_one :
      (∫ v in (0 : ℝ)..1, (1 : ℝ) * boltzmannFTLOperator lam f_t0 f_t0 x₀ v) = 0 := by
    have hcov := integral_mul_boltzmannFTLOperator_eq_weak (f := f_t0) (g := f_t0)
      (φ := fun _ ↦ (1 : ℝ)) hlam0 hlam1
      (fun vStar ↦ by simpa only [one_mul] using hgain vStar)
      (by simpa only [one_mul] using ht_int)
      (fun _ ↦ by simpa only [one_mul] using ht_int)
      (by simpa only [one_mul] using hswap_ff)
    rw [hcov, integral_boltzmannFTLWeak_one]
  have hQ_fdf_one :
      (∫ v in (0 : ℝ)..1, (1 : ℝ) * boltzmannFTLOperator lam f_t0 df_x x₀ v) = 0 := by
    have hcov := integral_mul_boltzmannFTLOperator_eq_weak (f := f_t0) (g := df_x)
      (φ := fun _ ↦ (1 : ℝ)) hlam0 hlam1
      (fun vStar ↦ by simpa only [one_mul] using hgain vStar)
      (by simpa only [one_mul] using ht_int)
      (fun _ ↦ by simpa only [one_mul] using ht_int)
      (by simpa only [one_mul] using hswap_fdf)
    rw [hcov, integral_boltzmannFTLWeak_one]
  have hQ_ff_id :
      (∫ v in (0 : ℝ)..1, v * boltzmannFTLOperator lam f_t0 f_t0 x₀ v) = 0 := by
    have hcov := integral_mul_boltzmannFTLOperator_eq_weak (f := f_t0) (g := f_t0) (φ := id)
      hlam0 hlam1 (fun vStar ↦ (hgain vStar).continuousOn_mul continuousOn_id)
      (ht_int.continuousOn_mul continuousOn_id) hpost_id (integrable_fst_mul_Ioc_prod hswap_ff)
    simpa [id_eq] using hcov.trans (integral_boltzmannFTLWeak_id lam f_t0 x₀
      ht_int (ht_int.continuousOn_mul continuousOn_id))
  have hQ_fdf_id :
      (∫ v in (0 : ℝ)..1, v * boltzmannFTLOperator lam f_t0 df_x x₀ v) =
      (lam / 2 : ℝ) *
        (velDensity f_t0 x₀ * velMomentum df_x x₀ - velMomentum f_t0 x₀ * velDensity df_x x₀) := by
    have hcov := integral_mul_boltzmannFTLOperator_eq_weak (f := f_t0) (g := df_x) (φ := id)
      hlam0 hlam1 (fun vStar ↦ (hgain vStar).continuousOn_mul continuousOn_id)
      (ht_int.continuousOn_mul continuousOn_id) hpost_id (integrable_fst_mul_Ioc_prod hswap_fdf)
    simpa [id_eq] using hcov.trans (integral_boltzmannFTLWeak_correction_id
      ht_int (ht_int.continuousOn_mul continuousOn_id) hdx_int0 hdx_int1)
  constructor
  · rw [hdt_ρ, hdx_m, ← intervalIntegral.integral_add hdt_int0 hdx_int1]
    have hlhs :
        (∫ v in (0 : ℝ)..1, deriv (fun s ↦ fEps x₀ v s) t₀ + v * df_x x₀ v) =
        ∫ v in (0 : ℝ)..1,
          (kernelMass B / eps) * boltzmannFTLOperator lam f_t0 f_t0 x₀ v +
            kernelFirstMoment B * boltzmannFTLOperator lam f_t0 df_x x₀ v := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hv
      exact hpde v hv
    rw [hlhs, intervalIntegral.integral_add (hQ_ff_int.const_mul _) (hQ_fdf_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h0' : (∫ v in (0 : ℝ)..1, boltzmannFTLOperator lam f_t0 f_t0 x₀ v) = 0 := by
      simpa using hQ_ff_one
    have h1' : (∫ v in (0 : ℝ)..1, boltzmannFTLOperator lam f_t0 df_x x₀ v) = 0 := by
      simpa using hQ_fdf_one
    rw [h0', h1', mul_zero, mul_zero, add_zero]
  · rw [hdt_m, hdx_e, ← intervalIntegral.integral_add hdt_int1 hdx_int2]
    have hlhs :
        (∫ v in (0 : ℝ)..1, v * deriv (fun s ↦ fEps x₀ v s) t₀ + v ^ 2 * df_x x₀ v) =
        ∫ v in (0 : ℝ)..1,
          (kernelMass B / eps) * (v * boltzmannFTLOperator lam f_t0 f_t0 x₀ v) +
            kernelFirstMoment B * (v * boltzmannFTLOperator lam f_t0 df_x x₀ v) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hv
      linear_combination v * hpde v hv
    rw [hlhs, intervalIntegral.integral_add (hQ_ff_id_int.const_mul _)
        (hQ_fdf_id_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hQ_ff_id, hQ_fdf_id, mul_zero, zero_add, hdx_m, hdx_ρ, ← velMomentum_def, ← velDensity_def]
    ring

/-! ### Monokinetic Energy Closure & Aw–Rascle–Zhang System (`eq:ARZ`) -/

/-- Local equilibrium energy closure (`sect:approx.hydro`): for `0 < λ < 1` and `ρ⁰(x) ≠ 0`,
vanishing of the second moment `∫₀¹ v² Q_B(f⁰, f⁰)(x, v) dv = 0` implies `E⁰(x) = (u⁰(x))²`. -/
theorem ftlLocalEquilibrium_energy_eq {lam : ℝ} {f0 : ℝ → ℝ → ℝ} {x : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hρx : velDensity f0 x ≠ 0)
    (hf0 : IntervalIntegrable (f0 x) volume 0 1)
    (hf1 : IntervalIntegrable (fun v ↦ v * f0 x v) volume 0 1)
    (hf2 : IntervalIntegrable (fun v ↦ v ^ 2 * f0 x v) volume 0 1)
    (heq : boltzmannFTLWeakOperator lam f0 f0 (fun v ↦ v ^ 2) x = 0) :
    velEnergy f0 x = velMeanSpeed f0 x ^ 2 := by
  rw [integral_boltzmannFTLWeak_sq hρx hf0 hf1 hf2] at heq
  have hcoef : lam * (1 - lam) * velDensity f0 x ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlam0.ne' (sub_pos.mpr hlam1).ne') (pow_ne_zero 2 hρx)
  have hdiff : velMeanSpeed f0 x ^ 2 - velEnergy f0 x = 0 := (mul_eq_zero.mp heq).resolve_left hcoef
  linarith

/-- Derivation of the Aw–Rascle–Zhang (ARZ) second-order macroscopic system (`eq:ARZ`) from the
hydrodynamic balance laws (`eq:feps-balance.laws`) under the monokinetic closure `E = u²`:
for differentiable fields `ρ, u : ℝ → ℝ → ℝ` with `ρ(x, t) ≠ 0`,
`∂_t ρ + ∂_x (ρ u) = 0` and
`∂_t (ρ u) + ∂_x (ρ u²) = (λ ℬ₁ / 2) (ρ ∂_x (ρ u) - (ρ u) ∂_x ρ)` yield
`∂_t u + (u - ρ (λ ℬ₁ / 2)) ∂_x u = 0`. -/
theorem arzMacroscopicSystem_of_balanceLaws {lam B1 : ℝ} {ρ u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hρ : ρ x t ≠ 0)
    (ht_rho : DifferentiableAt ℝ (fun τ ↦ ρ x τ) t)
    (hx_rho : DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (ht_u : DifferentiableAt ℝ (fun τ ↦ u x τ) t)
    (hx_u : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hmass : deriv (fun τ ↦ ρ x τ) t + deriv (fun y ↦ ρ y t * u y t) x = 0)
    (hmom : deriv (fun τ ↦ ρ x τ * u x τ) t + deriv (fun y ↦ ρ y t * (u y t) ^ 2) x =
      (lam * B1 / 2) *
        (ρ x t * deriv (fun y ↦ ρ y t * u y t) x -
          (ρ x t * u x t) * deriv (fun y ↦ ρ y t) x)) :
    deriv (fun τ ↦ ρ x τ) t + deriv (fun y ↦ ρ y t * u y t) x = 0 ∧
      deriv (fun τ ↦ u x τ) t + (u x t - ρ x t * (lam * B1 / 2)) * deriv (fun y ↦ u y t) x = 0 := by
  refine ⟨hmass, ?_⟩
  have hdt_ru : deriv (fun τ ↦ ρ x τ * u x τ) t =
      deriv (fun τ ↦ ρ x τ) t * u x t + ρ x t * deriv (fun τ ↦ u x τ) t :=
    (ht_rho.hasDerivAt.mul ht_u.hasDerivAt).deriv
  have hdx_ru : deriv (fun y ↦ ρ y t * u y t) x =
      deriv (fun y ↦ ρ y t) x * u x t + ρ x t * deriv (fun y ↦ u y t) x :=
    (hx_rho.hasDerivAt.mul hx_u.hasDerivAt).deriv
  have hdx_u2 : HasDerivAt (fun y ↦ (u y t) ^ 2) (2 * u x t * deriv (fun y ↦ u y t) x) x := by
    have hp : HasDerivAt (fun y ↦ (u y t) ^ 2)
        ((2 : ℕ) * u x t ^ (2 - 1) * deriv (fun y ↦ u y t) x) x :=
      hx_u.hasDerivAt.pow 2
    simpa [mul_comm, mul_assoc] using hp
  have hdx_ru2 : deriv (fun y ↦ ρ y t * (u y t) ^ 2) x =
      deriv (fun y ↦ ρ y t) x * (u x t) ^ 2 +
        ρ x t * (2 * u x t * deriv (fun y ↦ u y t) x) :=
    (hx_rho.hasDerivAt.mul hdx_u2).deriv
  rw [hdx_ru] at hmass
  rw [hdt_ru, hdx_ru2, hdx_ru] at hmom
  have hmass_u :
      deriv (fun τ ↦ ρ x τ) t * u x t +
        (deriv (fun y ↦ ρ y t) x * u x t + ρ x t * deriv (fun y ↦ u y t) x) * u x t = 0 := by
    linear_combination u x t * hmass
  have hcancel :
      ρ x t * (deriv (fun τ ↦ u x τ) t +
        (u x t - ρ x t * (lam * B1 / 2)) * deriv (fun y ↦ u y t) x) = 0 := by
    linear_combination hmom - hmass_u
  exact (mul_eq_zero.mp hcancel).resolve_left hρ

/-! ### Hyperbolicity & Front-Rear Anisotropy of the ARZ System (`eq:ARZ`) -/

/-- Flux Jacobian matrix of the Aw–Rascle–Zhang system (`eq:ARZ`) in conserved/primitive variables
`(ρ, u)`: `[[u, ρ], [0, u - ρ (λ ℬ₁ / 2)]]`. -/
noncomputable def arzFluxJacobian (lam B1 ρ u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![u, ρ], ![0, u - ρ * (lam * B1 / 2)]]

lemma arzFluxJacobian_def (lam B1 ρ u : ℝ) :
    arzFluxJacobian lam B1 ρ u = Matrix.of ![![u, ρ], ![0, u - ρ * (lam * B1 / 2)]] := by
  unfold arzFluxJacobian; rfl

/-- Characteristic polynomial of the ARZ Jacobian (`eq:ARZ`) splits completely over `ℝ` with real
eigenvalues `u` and `u - ρ (λ ℬ₁ / 2)`. -/
theorem arzEigenvalues_charpoly (lam B1 ρ u : ℝ) :
    (arzFluxJacobian lam B1 ρ u).charpoly =
      (X - C u) * (X - C (u - ρ * (lam * B1 / 2))) := by
  rw [Matrix.charpoly_fin_two]
  have htr : (arzFluxJacobian lam B1 ρ u).trace = u + (u - ρ * (lam * B1 / 2)) := by
    simp [arzFluxJacobian_def, Matrix.trace, Fin.sum_univ_two]
  have hdet : (arzFluxJacobian lam B1 ρ u).det = u * (u - ρ * (lam * B1 / 2)) := by
    simp [arzFluxJacobian_def, Matrix.det_fin_two]
  rw [htr, hdet, C_add, C_mul]
  ring

/-- Characterization of the characteristic eigenvalues of the ARZ Jacobian (`eq:ARZ`): `μ` is a
root of `(arzFluxJacobian lam B1 ρ u).charpoly` iff `μ = u` or `μ = u - ρ (λ ℬ₁ / 2)`. -/
theorem arzFluxJacobian_isRoot_iff (lam B1 ρ u μ : ℝ) :
    (arzFluxJacobian lam B1 ρ u).charpoly.IsRoot μ ↔
      μ = u ∨ μ = u - ρ * (lam * B1 / 2) := by
  rw [Polynomial.IsRoot, arzEigenvalues_charpoly]
  simp [sub_eq_zero]

/-- Front-rear anisotropy (`eq:ARZ`): under Assumption `ass:B` with `ℬ₀ > 0` (hence `ℬ₁ > 0`),
`0 ≤ λ`, and `0 ≤ ρ`, neither characteristic speed `{u, u - ρ (λ ℬ₁ / 2)}` exceeds the vehicle
flow speed `u`, so traffic disturbances never propagate faster than vehicles. -/
theorem arzEigenvalues_le_speed {B : ℝ → ℝ} {η M_B lam ρ u : ℝ}
    (hB : IsForwardLookingKernel B η M_B) (hBpos : 0 < kernelMass B)
    (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) :
    u - ρ * (lam * kernelFirstMoment B / 2) ≤ u ∧ u ≤ u := by
  have hB1 : 0 < kernelFirstMoment B := hB.kernelFirstMoment_pos hBpos
  have hnonneg : 0 ≤ ρ * (lam * kernelFirstMoment B / 2) :=
    mul_nonneg hρ (div_nonneg (mul_nonneg hlam hB1.le) (by norm_num))
  exact ⟨by linarith, le_rfl⟩

end Papers.arxiv_2206_00914
