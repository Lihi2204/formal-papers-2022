module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Continuous Vlasov--Poisson Moments and 1D1V Balance Laws

Formalizes continuous 1D1V and multi-dimensional (`EuclideanSpace ℝ (Fin d)`) Vlasov--Poisson
moments (`contMassDensity1D`--`contHeatFlux1D`, `contMassDensity`--`contHeatFlux`), exact 1D1V
mass, momentum, and energy balance laws (`cont_mass_balance_1d`, `cont_momentum_balance_1d`,
`cont_energy_balance_1d`), 1D1V Poisson--Ampere compatibility
(`cont_ampere_compat_of_poisson_1d`), periodic total energy conservation
(`cont_periodic_total_energy_const_1d`), and a Maxwellian non-vacuity witness
(`cont_periodic_total_energy_const_1d_witness`) from Guo--Qiu (arXiv:2201.10397, Section 2;
`\label{eq: mass_d}`--`\label{eq: energy_d}`, `\label{eq:mass}`, `\label{eq:mom}`,
`\label{eq:ener}`). Multi-dimensional balance laws live in `ContinuousBalanceMultiD`.

## Source Notes

1. Pointwise energy equation (`\label{eq:ener}` in Section 2): the printed source writes `= 0`
   on the right-hand side; the exact Vlasov--Poisson identity is
   $\partial_t e + \nabla_{\mathbf{x}} \cdot \mathbf{Q} =
   \mathbf{E} \cdot (\partial_t \mathbf{E} + \mathbf{J})$, proved in 1D1V in
   `cont_energy_balance_1d`, while Poisson compatibility gives
   $\partial_x(\partial_t E + J) = 0$ (`cont_ampere_compat_of_poisson_1d`) and periodicity gives
   $\frac{d}{dt}\int_0^L e(x, t)\,dx = 0$ (`cont_periodic_total_energy_const_1d`).
2. Energy density notation (`\label{eq: energy_d}`): the source writes
   $\frac{1}{2}\mathbf{E}(\mathbf{x})^2$ with the time argument $t$ omitted; `contEnergy1D` and
   `contEnergy` take the explicit time-slice electric field.
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open MeasureTheory
open scoped RealInnerProductSpace Interval Topology

/-! ### 1. Continuous Vlasov--Poisson Moments -/

section Moments1D

/-- Continuous 1D1V mass density $\rho(x) = \int f(x, v)\, dv$. -/
noncomputable def contMassDensity1D (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := ∫ v, f x v

theorem contMassDensity1D_def (f : ℝ → ℝ → ℝ) (x : ℝ) :
    contMassDensity1D f x = ∫ v, f x v := rfl

@[simp, grind =] theorem contMassDensity1D_zero (x : ℝ) :
    contMassDensity1D (fun _ _ ↦ 0) x = 0 := by rw [contMassDensity1D_def, integral_zero]

/-- Continuous 1D1V current density $J(x) = \int v f(x, v)\, dv$. -/
noncomputable def contCurrentDensity1D (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := ∫ v, v * f x v

theorem contCurrentDensity1D_def (f : ℝ → ℝ → ℝ) (x : ℝ) :
    contCurrentDensity1D f x = ∫ v, v * f x v := rfl

@[simp, grind =] theorem contCurrentDensity1D_zero (x : ℝ) :
    contCurrentDensity1D (fun _ _ ↦ 0) x = 0 := by simp [contCurrentDensity1D_def]

/-- Continuous 1D1V kinetic energy density $\kappa(x) = \frac{1}{2} \int v^2 f(x, v)\, dv$. -/
noncomputable def contKineticEnergy1D (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ v, v ^ 2 * f x v

theorem contKineticEnergy1D_def (f : ℝ → ℝ → ℝ) (x : ℝ) :
    contKineticEnergy1D f x = (1 / 2 : ℝ) * ∫ v, v ^ 2 * f x v := rfl

@[simp, grind =] theorem contKineticEnergy1D_zero (x : ℝ) :
    contKineticEnergy1D (fun _ _ ↦ 0) x = 0 := by simp [contKineticEnergy1D_def]

/-- Continuous 1D1V total energy density $e(x) = \kappa(x) + \frac{1}{2} E(x)^2$. -/
noncomputable def contEnergy1D (f : ℝ → ℝ → ℝ) (E : ℝ → ℝ) (x : ℝ) : ℝ :=
  contKineticEnergy1D f x + (1 / 2 : ℝ) * E x ^ 2

theorem contEnergy1D_def (f : ℝ → ℝ → ℝ) (E : ℝ → ℝ) (x : ℝ) :
    contEnergy1D f E x = contKineticEnergy1D f x + (1 / 2 : ℝ) * E x ^ 2 := rfl

@[simp, grind =] theorem contEnergy1D_zero (x : ℝ) :
    contEnergy1D (fun _ _ ↦ 0) 0 x = 0 := by simp [contEnergy1D_def]

/-- Continuous 1D1V stress $\sigma(x) = \int v^2 f(x, v)\, dv$. -/
noncomputable def contStress1D (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := ∫ v, v ^ 2 * f x v

theorem contStress1D_def (f : ℝ → ℝ → ℝ) (x : ℝ) :
    contStress1D f x = ∫ v, v ^ 2 * f x v := rfl

@[simp, grind =] theorem contStress1D_zero (x : ℝ) :
    contStress1D (fun _ _ ↦ 0) x = 0 := by simp [contStress1D_def]

/-- Relation $\sigma(x) = 2 \kappa(x)$ in 1D1V. -/
theorem contStress1D_eq_two_mul_contKineticEnergy1D (f : ℝ → ℝ → ℝ) (x : ℝ) :
    contStress1D f x = 2 * contKineticEnergy1D f x := by
  rw [contStress1D_def, contKineticEnergy1D_def]; ring

/-- Continuous 1D1V heat flux $Q(x) = \frac{1}{2} \int v^3 f(x, v)\, dv$. -/
noncomputable def contHeatFlux1D (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ v, v * v ^ 2 * f x v

theorem contHeatFlux1D_def (f : ℝ → ℝ → ℝ) (x : ℝ) :
    contHeatFlux1D f x = (1 / 2 : ℝ) * ∫ v, v * v ^ 2 * f x v := rfl

@[simp, grind =] theorem contHeatFlux1D_zero (x : ℝ) :
    contHeatFlux1D (fun _ _ ↦ 0) x = 0 := by simp [contHeatFlux1D_def]

theorem contMassDensity1D_sub {f₁ f₂ : ℝ → ℝ → ℝ} {x : ℝ}
    (hf₁ : Integrable (f₁ x)) (hf₂ : Integrable (f₂ x)) :
    contMassDensity1D (fun y v ↦ f₁ y v - f₂ y v) x =
      contMassDensity1D f₁ x - contMassDensity1D f₂ x := by
  rw [contMassDensity1D_def, contMassDensity1D_def, contMassDensity1D_def, integral_sub hf₁ hf₂]

theorem contCurrentDensity1D_sub {f₁ f₂ : ℝ → ℝ → ℝ} {x : ℝ}
    (hf₁ : Integrable (fun v ↦ v * f₁ x v)) (hf₂ : Integrable (fun v ↦ v * f₂ x v)) :
    contCurrentDensity1D (fun y v ↦ f₁ y v - f₂ y v) x =
      contCurrentDensity1D f₁ x - contCurrentDensity1D f₂ x := by
  simp only [contCurrentDensity1D_def, mul_sub]; exact integral_sub hf₁ hf₂

theorem contKineticEnergy1D_sub {f₁ f₂ : ℝ → ℝ → ℝ} {x : ℝ}
    (hf₁ : Integrable (fun v ↦ v ^ 2 * f₁ x v)) (hf₂ : Integrable (fun v ↦ v ^ 2 * f₂ x v)) :
    contKineticEnergy1D (fun y v ↦ f₁ y v - f₂ y v) x =
      contKineticEnergy1D f₁ x - contKineticEnergy1D f₂ x := by
  simp only [contKineticEnergy1D_def, mul_sub]; rw [integral_sub hf₁ hf₂, mul_sub]

end Moments1D

section MomentsMultiD

/-- Continuous $d$-dimensional mass density
$\rho(\mathbf{x}) = \int f(\mathbf{x}, \mathbf{v})\, d\mathbf{v}$. -/
noncomputable def contMassDensity {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ v, f x v

theorem contMassDensity_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : contMassDensity f x = ∫ v, f x v := rfl

@[simp, grind =] theorem contMassDensity_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    contMassDensity (fun _ _ ↦ 0) x = 0 := by rw [contMassDensity_def, integral_zero]

/-- Continuous $d$-dimensional current density
$\mathbf{J}(\mathbf{x}) = \int f(\mathbf{x}, \mathbf{v}) \mathbf{v}\, d\mathbf{v}$. -/
noncomputable def contCurrentDensity {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := ∫ v, f x v • v

theorem contCurrentDensity_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : contCurrentDensity f x = ∫ v, f x v • v := rfl

@[simp, grind =] theorem contCurrentDensity_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    contCurrentDensity (fun _ _ ↦ 0) x = 0 := by simp [contCurrentDensity_def]

/-- Continuous $d$-dimensional kinetic energy density
$\kappa(\mathbf{x}) = \frac{1}{2} \int \|\mathbf{v}\|^2 f(\mathbf{x}, \mathbf{v})\, d\mathbf{v}$. -/
noncomputable def contKineticEnergy {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (1 / 2 : ℝ) * ∫ v, ‖v‖ ^ 2 * f x v

theorem contKineticEnergy_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    contKineticEnergy f x = (1 / 2 : ℝ) * ∫ v, ‖v‖ ^ 2 * f x v := rfl

@[simp, grind =] theorem contKineticEnergy_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    contKineticEnergy (fun _ _ ↦ 0) x = 0 := by simp [contKineticEnergy_def]

/-- Continuous $d$-dimensional total energy density
$e(\mathbf{x}) = \kappa(\mathbf{x}) + \frac{1}{2} \|\mathbf{E}(\mathbf{x})\|^2$. -/
noncomputable def contEnergy {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := contKineticEnergy f x + (1 / 2 : ℝ) * ‖E x‖ ^ 2

theorem contEnergy_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    contEnergy f E x = contKineticEnergy f x + (1 / 2 : ℝ) * ‖E x‖ ^ 2 := rfl

@[simp, grind =] theorem contEnergy_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    contEnergy (fun _ _ ↦ 0) (fun _ ↦ 0) x = 0 := by simp [contEnergy_def]

/-- Continuous $d$-dimensional stress tensor
$\sigma(\mathbf{x})_{i,j} = \int v_i v_j f(\mathbf{x}, \mathbf{v})\, d\mathbf{v}$. -/
noncomputable def contStress {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ v, (v i * v j) * f x v

theorem contStress_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    contStress f x = Matrix.of fun i j ↦ ∫ v, (v i * v j) * f x v := rfl

@[simp, grind =] theorem contStress_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    contStress (fun _ _ ↦ 0) x = 0 := by ext i j; simp [contStress_def]

/-- Continuous $d$-dimensional heat flux
$\mathbf{Q}(\mathbf{x}) = \frac{1}{2}\int \|\mathbf{v}\|^2 f(\mathbf{x}, \mathbf{v})
\mathbf{v}\, d\mathbf{v}$. -/
noncomputable def contHeatFlux {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / 2 : ℝ) • ∫ v, (‖v‖ ^ 2 * f x v) • v

theorem contHeatFlux_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    contHeatFlux f x = (1 / 2 : ℝ) • ∫ v, (‖v‖ ^ 2 * f x v) • v := rfl

@[simp, grind =] theorem contHeatFlux_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    contHeatFlux (fun _ _ ↦ 0) x = 0 := by simp [contHeatFlux_def]

end MomentsMultiD

/-! ### 2. Continuous 1D1V Vlasov--Poisson Balance Laws -/

section BalanceLaws1D

private lemma aestronglyMeasurable_of_hasDerivAt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : ℝ → α → ℝ} {g' : α → ℝ} {x₀ : ℝ}
    (hm : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (g x) μ)
    (hd : ∀ v, HasDerivAt (fun x ↦ g x v) (g' v) x₀) : AEStronglyMeasurable g' μ := by
  rcases Metric.mem_nhds_iff.mp hm with ⟨r, hr, hball⟩
  obtain ⟨N, hN⟩ := exists_nat_gt r⁻¹
  let u : ℕ → α → ℝ := fun n v ↦
    ((n + N + 1 : ℕ) : ℝ) * (g (x₀ + ((n + N + 1 : ℕ) : ℝ)⁻¹) v - g x₀ v)
  have hu_meas : ∀ n, AEStronglyMeasurable (u n) μ := fun n ↦ by
    have hpos : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
    refine ((hball ?_).sub (hball (Metric.mem_ball_self hr))).const_mul _
    rw [Metric.mem_ball, dist_self_add_left, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact inv_lt_of_inv_lt₀ hr (lt_of_lt_of_le hN (by norm_cast; omega))
  have hu_lim : ∀ v, Filter.Tendsto (fun n ↦ u n v) Filter.atTop (𝓝 (g' v)) := fun v ↦ by
    have hseq : Filter.Tendsto (fun n : ℕ ↦ x₀ + ((n + N + 1 : ℕ) : ℝ)⁻¹)
        Filter.atTop (𝓝[≠] x₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
      · have hsub : (fun n : ℕ ↦ x₀ + ((n + N + 1 : ℕ) : ℝ)⁻¹) =
            fun n : ℕ ↦ x₀ + ((((n + (N + 1) : ℕ) : ℝ))⁻¹) := by ext n; simp [add_assoc]
        rw [hsub]
        simpa only [add_zero, Function.comp_def] using tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
            (Filter.tendsto_add_atTop_nat (N + 1))))
      · have hpos : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
        exact (lt_add_of_pos_right x₀ (inv_pos.mpr hpos)).ne'
    refine ((hasDerivAt_iff_tendsto_slope.mp (hd v)).comp hseq).congr (fun n ↦ ?_)
    simp only [u, Function.comp_def, slope_def_field, add_sub_cancel_left, div_eq_mul_inv,
      inv_inv, mul_comm]
  exact aestronglyMeasurable_of_tendsto_ae Filter.atTop hu_meas (Filter.Eventually.of_forall hu_lim)

private lemma integral_pow_mul_deriv_1d {k : ℕ} {f f_v : ℝ → ℝ}
    (hf_v : ∀ v, HasDerivAt f (f_v v) v) (h1 : Integrable (fun v ↦ v ^ (k + 1) * f v))
    (h2 : Integrable (fun v ↦ v ^ (k + 1) * f_v v)) (h3 : Integrable (fun v ↦ v ^ k * f v)) :
    (∫ v, v ^ (k + 1) * f_v v) = -((k + 1 : ℕ) : ℝ) * ∫ v, v ^ k * f v := by
  have hd : ∀ v : ℝ, HasDerivAt (fun u ↦ u ^ (k + 1) * f u)
      (((k + 1 : ℕ) : ℝ) * v ^ k * f v + v ^ (k + 1) * f_v v) v := fun v ↦ by
    simpa [mul_assoc] using (hasDerivAt_pow (k + 1) v).fun_mul (hf_v v)
  have h3' : Integrable (fun v ↦ ((k + 1 : ℕ) : ℝ) * v ^ k * f v) := by
    simpa only [mul_assoc] using h3.const_mul ((k + 1 : ℕ) : ℝ)
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hd (h3'.add h2) h1
  rw [integral_add h3' h2, show (fun v ↦ ((k + 1 : ℕ) : ℝ) * v ^ k * f v) =
    fun v ↦ ((k + 1 : ℕ) : ℝ) * (v ^ k * f v) by ext v; ring, integral_const_mul] at hzero
  linarith

private lemma hasDerivAt_weighted_integral_1d {F F' : ℝ → ℝ → ℝ} {m B : ℝ → ℝ} {s : Set ℝ}
    {x₀ : ℝ} (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun v ↦ F x v) volume)
    (hF_int : Integrable (fun v ↦ m v * F x₀ v)) (hm_meas : AEStronglyMeasurable m volume)
    (hB_int : Integrable (fun v ↦ |m v| * B v)) (hB : ∀ v, ∀ x ∈ s, |F' x v| ≤ B v)
    (hd : ∀ x ∈ s, ∀ v, HasDerivAt (fun y ↦ F y v) (F' x v) x) :
    Integrable (fun v ↦ m v * F' x₀ v) ∧
      HasDerivAt (fun x ↦ ∫ v, m v * F x v) (∫ v, m v * F' x₀ v) x₀ := by
  have hF'_meas := aestronglyMeasurable_of_hasDerivAt hF_meas (hd x₀ (mem_of_mem_nhds hs))
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x v ↦ m v * F x v)
    (F' := fun x v ↦ m v * F' x v) (bound := fun v ↦ |m v| * B v) hs
    (hF_meas.mono fun x hx ↦ hm_meas.mul hx) hF_int (hm_meas.mul hF'_meas)
    (Filter.Eventually.of_forall fun v x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hB v x hx) (abs_nonneg _))
    hB_int (Filter.Eventually.of_forall fun v x hx ↦ (hd x hx v).const_mul (m v))

/-- **Continuous 1D1V mass balance (`\label{eq:mass}`)**:
$\partial_t \rho + \partial_x J = 0$ for a solution of the 1D1V Vlasov PDE. -/
theorem cont_mass_balance_1d {f f_t f_x : ℝ → ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    {f_v B_t B_x : ℝ → ℝ} {s_t s_x : Set ℝ} {t₀ x₀ : ℝ}
    (hs_t : s_t ∈ 𝓝 t₀) (hs_x : s_x ∈ 𝓝 x₀)
    (hf_t : ∀ t ∈ s_t, ∀ v, HasDerivAt (fun τ ↦ f τ x₀ v) (f_t t x₀ v) t)
    (hf_x : ∀ x ∈ s_x, ∀ v, HasDerivAt (fun y ↦ f t₀ y v) (f_x t₀ x v) x)
    (hf_v : ∀ v, HasDerivAt (fun u ↦ f t₀ x₀ u) (f_v v) v)
    (hvlasov : ∀ v, f_t t₀ x₀ v + v * f_x t₀ x₀ v + E t₀ x₀ * f_v v = 0)
    (hm_t : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun v ↦ f t x₀ v) volume)
    (hm_x : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun v ↦ f t₀ x v) volume)
    (hf_int : Integrable (fun v ↦ f t₀ x₀ v)) (hvf_int : Integrable (fun v ↦ v * f t₀ x₀ v))
    (hfv_int : Integrable f_v) (hBt_int : Integrable B_t)
    (hBt : ∀ v, ∀ t ∈ s_t, |f_t t x₀ v| ≤ B_t v)
    (hBx_int : Integrable (fun v ↦ |v| * B_x v)) (hBx : ∀ v, ∀ x ∈ s_x, |f_x t₀ x v| ≤ B_x v) :
    DifferentiableAt ℝ (fun t ↦ contMassDensity1D (f t) x₀) t₀ ∧
      DifferentiableAt ℝ (fun x ↦ contCurrentDensity1D (f t₀) x) x₀ ∧
      deriv (fun t ↦ contMassDensity1D (f t) x₀) t₀ +
        deriv (fun x ↦ contCurrentDensity1D (f t₀) x) x₀ = 0 := by
  obtain ⟨hft_int, hdt⟩ := hasDerivAt_weighted_integral_1d (m := fun _ ↦ (1 : ℝ)) hs_t hm_t
    (by simpa only [one_mul] using hf_int) aestronglyMeasurable_const
    (by simpa only [abs_one, one_mul] using hBt_int) hBt hf_t
  obtain ⟨hvfx_int, hdx⟩ := hasDerivAt_weighted_integral_1d (m := fun v ↦ v) hs_x hm_x
    hvf_int continuous_id.aestronglyMeasurable hBx_int hBx hf_x
  have hdt' : HasDerivAt (fun t ↦ contMassDensity1D (f t) x₀) (∫ v, f_t t₀ x₀ v) t₀ := by
    simpa only [contMassDensity1D_def, one_mul] using hdt
  have hdx' : HasDerivAt (fun x ↦ contCurrentDensity1D (f t₀) x) (∫ v, v * f_x t₀ x₀ v) x₀ := by
    simpa only [contCurrentDensity1D_def] using hdx
  refine ⟨hdt'.differentiableAt, hdx'.differentiableAt, ?_⟩
  rw [hdt'.deriv, hdx'.deriv, ← integral_add (by simpa only [one_mul] using hft_int) hvfx_int]
  have hcomb : (fun v ↦ f_t t₀ x₀ v + v * f_x t₀ x₀ v) = fun v ↦ -(E t₀ x₀ * f_v v) := by
    ext v; linarith [hvlasov v]
  rw [hcomb, integral_neg, integral_const_mul,
    integral_eq_zero_of_hasDerivAt_of_integrable hf_v hfv_int hf_int, mul_zero, neg_zero]

/-- **Continuous 1D1V momentum balance (`\label{eq:mom}`)**:
$\partial_t J + \partial_x \sigma = \rho E$ for a solution of the 1D1V Vlasov PDE. -/
theorem cont_momentum_balance_1d {f f_t f_x : ℝ → ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    {f_v B_t B_x : ℝ → ℝ} {s_t s_x : Set ℝ} {t₀ x₀ : ℝ}
    (hs_t : s_t ∈ 𝓝 t₀) (hs_x : s_x ∈ 𝓝 x₀)
    (hf_t : ∀ t ∈ s_t, ∀ v, HasDerivAt (fun τ ↦ f τ x₀ v) (f_t t x₀ v) t)
    (hf_x : ∀ x ∈ s_x, ∀ v, HasDerivAt (fun y ↦ f t₀ y v) (f_x t₀ x v) x)
    (hf_v : ∀ v, HasDerivAt (fun u ↦ f t₀ x₀ u) (f_v v) v)
    (hvlasov : ∀ v, f_t t₀ x₀ v + v * f_x t₀ x₀ v + E t₀ x₀ * f_v v = 0)
    (hm_t : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun v ↦ f t x₀ v) volume)
    (hm_x : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun v ↦ f t₀ x v) volume)
    (hf_int : Integrable (fun v ↦ f t₀ x₀ v)) (hvf_int : Integrable (fun v ↦ v * f t₀ x₀ v))
    (hv2f_int : Integrable (fun v ↦ v ^ 2 * f t₀ x₀ v)) (hvfv_int : Integrable (fun v ↦ v * f_v v))
    (hBt_int : Integrable (fun v ↦ |v| * B_t v)) (hBt : ∀ v, ∀ t ∈ s_t, |f_t t x₀ v| ≤ B_t v)
    (hBx_int : Integrable (fun v ↦ |v ^ 2| * B_x v))
    (hBx : ∀ v, ∀ x ∈ s_x, |f_x t₀ x v| ≤ B_x v) :
    DifferentiableAt ℝ (fun t ↦ contCurrentDensity1D (f t) x₀) t₀ ∧
      DifferentiableAt ℝ (fun x ↦ contStress1D (f t₀) x) x₀ ∧
      deriv (fun t ↦ contCurrentDensity1D (f t) x₀) t₀ +
        deriv (fun x ↦ contStress1D (f t₀) x) x₀ =
        contMassDensity1D (f t₀) x₀ * E t₀ x₀ := by
  obtain ⟨hvft_int, hdt⟩ := hasDerivAt_weighted_integral_1d (m := fun v ↦ v) hs_t hm_t
    hvf_int continuous_id.aestronglyMeasurable hBt_int hBt hf_t
  obtain ⟨hv2fx_int, hdx⟩ := hasDerivAt_weighted_integral_1d (m := fun v ↦ v ^ 2) hs_x hm_x
    hv2f_int (continuous_pow 2).aestronglyMeasurable hBx_int hBx hf_x
  have hdt' : HasDerivAt (fun t ↦ contCurrentDensity1D (f t) x₀) (∫ v, v * f_t t₀ x₀ v) t₀ := by
    simpa only [contCurrentDensity1D_def] using hdt
  have hdx' : HasDerivAt (fun x ↦ contStress1D (f t₀) x) (∫ v, v ^ 2 * f_x t₀ x₀ v) x₀ := by
    simpa only [contStress1D_def] using hdx
  have hv_ibp : (∫ v, v * f_v v) = -contMassDensity1D (f t₀) x₀ := by
    simpa only [zero_add, pow_one, pow_zero, one_mul, Nat.cast_one, neg_mul,
      contMassDensity1D_def] using
      integral_pow_mul_deriv_1d (k := 0) hf_v (by simpa only [zero_add, pow_one] using hvf_int)
        (by simpa only [zero_add, pow_one] using hvfv_int)
        (by simpa only [pow_zero, one_mul] using hf_int)
  refine ⟨hdt'.differentiableAt, hdx'.differentiableAt, ?_⟩
  rw [hdt'.deriv, hdx'.deriv, ← integral_add hvft_int hv2fx_int]
  have hcomb : (fun v ↦ v * f_t t₀ x₀ v + v ^ 2 * f_x t₀ x₀ v) =
      fun v ↦ -(E t₀ x₀ * (v * f_v v)) := by ext v; linear_combination v * hvlasov v
  rw [hcomb, integral_neg, integral_const_mul, hv_ibp]; ring

/-- **Continuous 1D1V energy balance (repaired `\label{eq:ener}`)**:
$\partial_t e + \partial_x Q = E (\partial_t E + J)$ for a solution of the 1D1V Vlasov PDE. -/
theorem cont_energy_balance_1d {f f_t f_x : ℝ → ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    {f_v B_t B_x : ℝ → ℝ} {s_t s_x : Set ℝ} {t₀ x₀ : ℝ}
    (hs_t : s_t ∈ 𝓝 t₀) (hs_x : s_x ∈ 𝓝 x₀)
    (hf_t : ∀ t ∈ s_t, ∀ v, HasDerivAt (fun τ ↦ f τ x₀ v) (f_t t x₀ v) t)
    (hf_x : ∀ x ∈ s_x, ∀ v, HasDerivAt (fun y ↦ f t₀ y v) (f_x t₀ x v) x)
    (hf_v : ∀ v, HasDerivAt (fun u ↦ f t₀ x₀ u) (f_v v) v)
    (hE_t : DifferentiableAt ℝ (fun t ↦ E t x₀) t₀)
    (hvlasov : ∀ v, f_t t₀ x₀ v + v * f_x t₀ x₀ v + E t₀ x₀ * f_v v = 0)
    (hm_t : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun v ↦ f t x₀ v) volume)
    (hm_x : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun v ↦ f t₀ x v) volume)
    (hvf_int : Integrable (fun v ↦ v * f t₀ x₀ v))
    (hv2f_int : Integrable (fun v ↦ v ^ 2 * f t₀ x₀ v))
    (hv3f_int : Integrable (fun v ↦ v * v ^ 2 * f t₀ x₀ v))
    (hv2fv_int : Integrable (fun v ↦ v ^ 2 * f_v v))
    (hBt_int : Integrable (fun v ↦ |v ^ 2| * B_t v)) (hBt : ∀ v, ∀ t ∈ s_t, |f_t t x₀ v| ≤ B_t v)
    (hBx_int : Integrable (fun v ↦ |v * v ^ 2| * B_x v))
    (hBx : ∀ v, ∀ x ∈ s_x, |f_x t₀ x v| ≤ B_x v) :
    DifferentiableAt ℝ (fun t ↦ contEnergy1D (f t) (E t) x₀) t₀ ∧
      DifferentiableAt ℝ (fun x ↦ contHeatFlux1D (f t₀) x) x₀ ∧
      deriv (fun t ↦ contEnergy1D (f t) (E t) x₀) t₀ +
        deriv (fun x ↦ contHeatFlux1D (f t₀) x) x₀ =
        E t₀ x₀ * (deriv (fun t ↦ E t x₀) t₀ + contCurrentDensity1D (f t₀) x₀) := by
  obtain ⟨hv2ft_int, hdt_k⟩ := hasDerivAt_weighted_integral_1d (m := fun v ↦ v ^ 2) hs_t hm_t
    hv2f_int (continuous_pow 2).aestronglyMeasurable hBt_int hBt hf_t
  obtain ⟨hv3fx_int, hdx_Q⟩ := hasDerivAt_weighted_integral_1d (m := fun v ↦ v * v ^ 2) hs_x
    hm_x hv3f_int (continuous_id.mul (continuous_pow 2)).aestronglyMeasurable hBx_int hBx hf_x
  have hdt_k' : HasDerivAt (fun t ↦ contKineticEnergy1D (f t) x₀)
      ((1 / 2 : ℝ) * (∫ v, v ^ 2 * f_t t₀ x₀ v)) t₀ := by
    simpa only [contKineticEnergy1D_def] using hdt_k.const_mul (1 / 2 : ℝ)
  have hdt_E : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * E t x₀ ^ 2)
      (E t₀ x₀ * deriv (fun t ↦ E t x₀) t₀) t₀ := by
    convert (hE_t.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ) using 1; ring
  have hdt_e : HasDerivAt (fun t ↦ contEnergy1D (f t) (E t) x₀)
      ((1 / 2 : ℝ) * (∫ v, v ^ 2 * f_t t₀ x₀ v) + E t₀ x₀ * deriv (fun t ↦ E t x₀) t₀) t₀ := by
    simp only [contEnergy1D_def]; exact hdt_k'.fun_add hdt_E
  have hdx_Q' : HasDerivAt (fun x ↦ contHeatFlux1D (f t₀) x)
      ((1 / 2 : ℝ) * (∫ v, v * v ^ 2 * f_x t₀ x₀ v)) x₀ := by
    simpa only [contHeatFlux1D_def] using hdx_Q.const_mul (1 / 2 : ℝ)
  have hv2_ibp : (∫ v, v ^ 2 * f_v v) = -2 * contCurrentDensity1D (f t₀) x₀ := by
    have hraw := integral_pow_mul_deriv_1d (k := 1) hf_v hv2f_int hv2fv_int
      (by simpa only [pow_one] using hvf_int)
    simp only [show (1 : ℕ) + 1 = 2 from rfl, Nat.cast_ofNat, pow_one] at hraw
    exact hraw
  refine ⟨hdt_e.differentiableAt, hdx_Q'.differentiableAt, ?_⟩
  rw [hdt_e.deriv, hdx_Q'.deriv]
  have hsum : (1 / 2 : ℝ) * (∫ v, v ^ 2 * f_t t₀ x₀ v) +
      (1 / 2 : ℝ) * (∫ v, v * v ^ 2 * f_x t₀ x₀ v) = E t₀ x₀ * contCurrentDensity1D (f t₀) x₀ := by
    rw [← mul_add (1 / 2 : ℝ), ← integral_add hv2ft_int hv3fx_int]
    have hcomb : (fun v ↦ v ^ 2 * f_t t₀ x₀ v + v * v ^ 2 * f_x t₀ x₀ v) =
        fun v ↦ -(E t₀ x₀ * (v ^ 2 * f_v v)) := by ext v; linear_combination v ^ 2 * hvlasov v
    rw [hcomb, integral_neg, integral_const_mul, hv2_ibp]; ring
  linarith [hsum]

private lemma contDiffAt_deriv_snd {φ : ℝ → ℝ → ℝ} {p₀ : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 3 (Function.uncurry φ) p₀) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ deriv (φ p.1) p.2) p₀ := by
  refine ((hφ.fderiv_right (m := 2) (by norm_num)).clm_apply
    (contDiffAt_const (c := ((0, 1) : ℝ × ℝ)))).congr_of_eventuallyEq ?_
  filter_upwards [(hφ.eventually (by decide)).mono fun p hp ↦
    hp.differentiableAt (by norm_num)] with p hp
  exact (hp.hasFDerivAt.comp_hasDerivAt p.2
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))).deriv

/-- **1D1V Poisson--Ampere compatibility**: from $-\partial_{xx}\phi = \rho - \rho_0$,
$E = -\partial_x\phi$, and $\partial_t\rho + \partial_x J = 0$, the total current
$\partial_t E + J$ satisfies $\partial_x(\partial_t E + J) = 0$. -/
theorem cont_ampere_compat_of_poisson_1d {f : ℝ → ℝ → ℝ → ℝ} {φ E : ℝ → ℝ → ℝ}
    {ρ₀ t₀ x₀ : ℝ} (hφ : ContDiffAt ℝ 3 (Function.uncurry φ) (t₀, x₀))
    (hE : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), E p.1 p.2 = -deriv (φ p.1) p.2)
    (hpoisson : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀),
      -(deriv (deriv (φ p.1)) p.2) = contMassDensity1D (f p.1) p.2 - ρ₀)
    (hρ_diff : DifferentiableAt ℝ (fun t ↦ contMassDensity1D (f t) x₀) t₀)
    (hJ_diff : DifferentiableAt ℝ (fun x ↦ contCurrentDensity1D (f t₀) x) x₀)
    (hmass : deriv (fun t ↦ contMassDensity1D (f t) x₀) t₀ +
      deriv (fun x ↦ contCurrentDensity1D (f t₀) x) x₀ = 0) :
    DifferentiableAt ℝ (fun x ↦ deriv (fun t ↦ E t x) t₀ + contCurrentDensity1D (f t₀) x) x₀ ∧
      deriv (fun x ↦ deriv (fun t ↦ E t x) t₀ + contCurrentDensity1D (f t₀) x) x₀ = 0 := by
  let Ψ : ℝ × ℝ → ℝ := Function.uncurry E
  have hΨ : ContDiffAt ℝ 2 Ψ (t₀, x₀) := (contDiffAt_deriv_snd hφ).neg.congr_of_eventuallyEq hE
  have hsymm : fderiv ℝ (fderiv ℝ Ψ) (t₀, x₀) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ Ψ) (t₀, x₀) (0, 1) (1, 0) :=
    (hΨ.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have hdiffΨ : ∀ᶠ p in 𝓝 (t₀, x₀), DifferentiableAt ℝ Ψ p :=
    (hΨ.eventually (by decide)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ Ψ) (t₀, x₀) :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp : (1 : WithTop ℕ∞) ≠ 0)
  have hEt_line : ∀ᶠ x in 𝓝 x₀, deriv (fun t ↦ E t x) t₀ = fderiv ℝ Ψ (t₀, x) (1, 0) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hdiffΨ]
      with x hx
    exact (hx.hasFDerivAt.comp_hasDerivAt t₀
      (HasDerivAt.prodMk (hasDerivAt_id' t₀) (hasDerivAt_const t₀ x))).deriv
  have hEt_comp : HasDerivAt (fun x ↦ fderiv ℝ Ψ (t₀, x) (1, 0))
      (fderiv ℝ (fderiv ℝ Ψ) (t₀, x₀) (0, 1) (1, 0)) x₀ :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt x₀
      (hfd_diff.hasFDerivAt.comp_hasDerivAt x₀
        (HasDerivAt.prodMk (hasDerivAt_const x₀ t₀) (hasDerivAt_id x₀)))
  have hEt_deriv : HasDerivAt (fun x ↦ deriv (fun t ↦ E t x) t₀)
      (fderiv ℝ (fderiv ℝ Ψ) (t₀, x₀) (0, 1) (1, 0)) x₀ :=
    hEt_comp.congr_of_eventuallyEq hEt_line
  have hEx_line : ∀ᶠ t in 𝓝 t₀, deriv (E t) x₀ = fderiv ℝ Ψ (t, x₀) (0, 1) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hdiffΨ]
      with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt x₀
      (HasDerivAt.prodMk (hasDerivAt_const x₀ t) (hasDerivAt_id' x₀))).deriv
  have hEx_comp : HasDerivAt (fun t ↦ fderiv ℝ Ψ (t, x₀) (0, 1))
      (fderiv ℝ (fderiv ℝ Ψ) (t₀, x₀) (1, 0) (0, 1)) t₀ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t₀
      (hfd_diff.hasFDerivAt.comp_hasDerivAt t₀
        (HasDerivAt.prodMk (hasDerivAt_id t₀) (hasDerivAt_const t₀ x₀)))
  have hEx_deriv : HasDerivAt (fun t ↦ deriv (E t) x₀)
      (fderiv ℝ (fderiv ℝ Ψ) (t₀, x₀) (1, 0) (0, 1)) t₀ :=
    hEx_comp.congr_of_eventuallyEq hEx_line
  have hEx_eq_rho : ∀ᶠ t in 𝓝 t₀, deriv (E t) x₀ = contMassDensity1D (f t) x₀ - ρ₀ := by
    have hopen := eventually_eventually_nhds.mpr hE
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
      (hE.and (hpoisson.and hopen))] with t ⟨_, hpt, hny⟩
    have hny' : (fun y ↦ E t y) =ᶠ[𝓝 x₀] fun y ↦ -deriv (φ t) y :=
      (continuousAt_const.prodMk continuousAt_id).eventually hny
    rw [hny'.deriv_eq, deriv.fun_neg]
    exact hpt
  have hdt_Ex_eq : fderiv ℝ (fderiv ℝ Ψ) (t₀, x₀) (1, 0) (0, 1) =
      deriv (fun t ↦ contMassDensity1D (f t) x₀) t₀ :=
    (hEx_deriv.congr_of_eventuallyEq (Filter.EventuallyEq.symm hEx_eq_rho)).unique
      (hρ_diff.hasDerivAt.sub_const ρ₀)
  refine ⟨hEt_deriv.differentiableAt.add hJ_diff, ?_⟩
  rw [(hEt_deriv.fun_add hJ_diff.hasDerivAt).deriv, ← hsymm, hdt_Ex_eq, hmass]

/-- **Periodic 1D1V total energy conservation**: for a spatially $L$-periodic Vlasov--Poisson
solution, $\frac{d}{dt} \int_0^L e(x, t)\, dx = 0$. -/
theorem cont_periodic_total_energy_const_1d {L : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    {φ E : ℝ → ℝ → ℝ} {ρ₀ t₀ : ℝ} {s_t : Set ℝ} {e_t : ℝ → ℝ → ℝ} {B_e Q_x : ℝ → ℝ}
    (hs_t : s_t ∈ 𝓝 t₀) (hper_f : ∀ v, Function.Periodic (fun x ↦ f t₀ x v) L)
    (hper_φ : Function.Periodic (φ t₀) L)
    (hφ : ∀ x ∈ [[(0 : ℝ), L]], ContDiffAt ℝ 3 (Function.uncurry φ) (t₀, x))
    (hE : ∀ x ∈ [[(0 : ℝ), L]], ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x), E p.1 p.2 = -deriv (φ p.1) p.2)
    (hpoisson : ∀ x ∈ [[(0 : ℝ), L]], ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x),
      -(deriv (deriv (φ p.1)) p.2) = contMassDensity1D (f p.1) p.2 - ρ₀)
    (he_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun x ↦ contEnergy1D (f t) (E t) x) (volume.restrict (Ι 0 L)))
    (he_int : IntervalIntegrable (fun x ↦ contEnergy1D (f t₀) (E t₀) x) volume 0 L)
    (he_diff : ∀ x ∈ [[(0 : ℝ), L]], ∀ t ∈ s_t,
      HasDerivAt (fun τ ↦ contEnergy1D (f τ) (E τ) x) (e_t t x) t)
    (he_bound : ∀ x ∈ [[(0 : ℝ), L]], ∀ t ∈ s_t, |e_t t x| ≤ B_e x)
    (hBe_int : IntervalIntegrable B_e volume 0 L)
    (hQ_diff : ∀ x ∈ [[(0 : ℝ), L]], HasDerivAt (fun y ↦ contHeatFlux1D (f t₀) y) (Q_x x) x)
    (hQx_int : IntervalIntegrable Q_x volume 0 L)
    (hρ_diff : ∀ x ∈ [[(0 : ℝ), L]], DifferentiableAt ℝ (fun t ↦ contMassDensity1D (f t) x) t₀)
    (hJ_diff : ∀ x ∈ [[(0 : ℝ), L]], DifferentiableAt ℝ (fun y ↦ contCurrentDensity1D (f t₀) y) x)
    (hmass : ∀ x ∈ [[(0 : ℝ), L]],
      deriv (fun t ↦ contMassDensity1D (f t) x) t₀ +
        deriv (fun y ↦ contCurrentDensity1D (f t₀) y) x = 0)
    (hener : ∀ x ∈ [[(0 : ℝ), L]],
      e_t t₀ x + Q_x x = E t₀ x * (deriv (fun t ↦ E t x) t₀ + contCurrentDensity1D (f t₀) x)) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..L, contEnergy1D (f t) (E t) x) 0 t₀ := by
  by_cases hL : L = 0
  · subst hL; simpa only [intervalIntegral.integral_same] using hasDerivAt_const t₀ (0 : ℝ)
  have hne : (0 : ℝ) ≠ L := fun h ↦ hL h.symm
  let g : ℝ → ℝ := fun x ↦ deriv (fun t ↦ E t x) t₀ + contCurrentDensity1D (f t₀) x
  have hamp : ∀ x ∈ [[(0 : ℝ), L]], DifferentiableAt ℝ g x ∧ deriv g x = 0 := fun x hx ↦
    cont_ampere_compat_of_poisson_1d (hφ x hx) (hE x hx) (hpoisson x hx)
      (hρ_diff x hx) (hJ_diff x hx) (hmass x hx)
  have hconst : ∀ x ∈ [[(0 : ℝ), L]], g x = g 0 := fun x hx ↦
    (convex_uIcc (0 : ℝ) L).is_const_of_fderivWithin_eq_zero
      (fun y hy ↦ (hamp y hy).1.differentiableWithinAt)
      (fun y hy ↦ by
        rw [(hamp y hy).1.fderivWithin (uniqueDiffOn_uIcc hne y hy),
          ← (hamp y hy).1.hasDerivAt.hasFDerivAt.unique (hamp y hy).1.hasFDerivAt,
          (hamp y hy).2]
        ext; simp)
      hx Set.left_mem_uIcc
  have hφ_deriv : ∀ x ∈ [[(0 : ℝ), L]], HasDerivAt (φ t₀) (deriv (φ t₀) x) x := fun x hx ↦
    (((hφ x hx).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x
      (HasDerivAt.prodMk (hasDerivAt_const x t₀) (hasDerivAt_id' x))).differentiableAt.hasDerivAt
  have hφ_deriv_cont : ContinuousOn (fun x ↦ deriv (φ t₀) x) [[(0 : ℝ), L]] := fun x hx ↦ by
    have hc : ContinuousAt (fun y ↦ fderiv ℝ (Function.uncurry φ) (t₀, y) (0, 1)) x :=
      (((hφ x hx).fderiv_right (m := 2) (by norm_num)).continuousAt.clm_apply
        continuousAt_const).comp (continuousAt_const.prodMk continuousAt_id)
    have hdiff : ∀ᶠ p in 𝓝 (t₀, x), DifferentiableAt ℝ (Function.uncurry φ) p :=
      ((hφ x hx).eventually (by decide)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
    have hderiv_phi_eq : ∀ y, DifferentiableAt ℝ (Function.uncurry φ) (t₀, y) →
        fderiv ℝ (Function.uncurry φ) (t₀, y) (0, 1) = deriv (φ t₀) y := fun y hy ↦
      ((hy.hasFDerivAt.comp_hasDerivAt y
        (HasDerivAt.prodMk (hasDerivAt_const y t₀) (hasDerivAt_id y))).deriv).symm
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds
        ((continuous_const.prodMk continuous_id).continuousAt.eventually hdiff)] with y hy
      exact (hderiv_phi_eq y hy).symm
    · exact (hderiv_phi_eq x ((hφ x hx).differentiableAt (by norm_num))).symm
  have hE_eq_uIcc : ∀ x ∈ [[(0 : ℝ), L]], E t₀ x = -deriv (φ t₀) x := fun x hx ↦
    ((continuous_const.prodMk continuous_id).continuousAt.eventually (hE x hx)).self_of_nhds
  have hE_int : IntervalIntegrable (E t₀) volume 0 L :=
    (hφ_deriv_cont.neg.congr fun x hx ↦ hE_eq_uIcc x hx).intervalIntegrable
  have hE_int_zero : ∫ x in (0 : ℝ)..L, E t₀ x = 0 := by
    have hsub :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hφ_deriv_cont.intervalIntegrable
    have hper0 : φ t₀ L = φ t₀ 0 := by simpa only [zero_add] using hper_φ 0
    rw [intervalIntegral.integral_congr hE_eq_uIcc, intervalIntegral.integral_neg, hsub, hper0,
      sub_self, neg_zero]
  have hQ_int_zero : ∫ x in (0 : ℝ)..L, Q_x x = 0 := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hQ_diff hQx_int
    have hperQ : contHeatFlux1D (f t₀) L = contHeatFlux1D (f t₀) 0 := by
      simp only [contHeatFlux1D_def]; congr 2; ext v
      rw [show f t₀ L v = f t₀ 0 v from by simpa only [zero_add] using hper_f v 0]
    rw [hsub, hperQ, sub_self]
  have het_eq : ∀ x ∈ [[(0 : ℝ), L]], e_t t₀ x = g 0 * E t₀ x - Q_x x := fun x hx ↦ by
    have h1 := hener x hx; change e_t t₀ x + Q_x x = E t₀ x * g x at h1
    rw [hconst x hx] at h1; linarith
  have het_int : IntervalIntegrable (e_t t₀) volume 0 L :=
    ((hE_int.const_mul (g 0)).sub hQx_int).congr fun x hx ↦
      (het_eq x (Set.uIoc_subset_uIcc hx)).symm
  have het_int_zero : ∫ x in (0 : ℝ)..L, e_t t₀ x = 0 := by
    rw [intervalIntegral.integral_congr het_eq,
      intervalIntegral.integral_sub (hE_int.const_mul (g 0)) hQx_int,
      intervalIntegral.integral_const_mul, hE_int_zero, hQ_int_zero, mul_zero, sub_zero]
  have het_aem : AEStronglyMeasurable (e_t t₀) (volume.restrict (Ι 0 L)) := by
    by_cases h0L : 0 ≤ L
    · rw [Set.uIoc_of_le h0L]; exact het_int.1.aestronglyMeasurable
    · rw [Set.uIoc_of_ge (le_of_not_ge h0L)]; exact het_int.2.aestronglyMeasurable
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ contEnergy1D (f t) (E t) x) (F' := e_t) (bound := B_e)
    hs_t he_meas he_int het_aem
    (ae_of_all _ fun x hx t ht ↦ by
      rw [Real.norm_eq_abs]; exact he_bound x (Set.uIoc_subset_uIcc hx) t ht)
    hBe_int (ae_of_all _ fun x hx t ht ↦ he_diff x (Set.uIoc_subset_uIcc hx) t ht)
  rw [het_int_zero] at hderiv
  exact hderiv.2

/-- Non-degenerate non-vacuity witness for `cont_periodic_total_energy_const_1d`: a spatially
uniform Maxwellian equilibrium with zero electric potential satisfies all hypotheses of
`cont_periodic_total_energy_const_1d` and yields
$\frac{d}{dt} \int_0^1 e(x, t)\, dx = 0$. -/
theorem cont_periodic_total_energy_const_1d_witness :
    let L : ℝ := 1
    let t₀ : ℝ := 0
    let E : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ v ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v ^ 2 / 2))
    (∀ t x v, 0 < f t x v) ∧
      HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..L, contEnergy1D (f t) (E t) x) 0 t₀ := by
  intro L t₀ E f
  let φ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hpos : ∀ t x v, 0 < f t x v := fun _ _ v ↦
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have hρ_fun : ∀ x, (fun t ↦ contMassDensity1D (f t) x) = fun _ ↦ 1 := fun x ↦
    funext fun _ ↦ by
      rw [contMassDensity1D_def, integral_const_mul]
      have hg := integral_gaussian (1 / 2 : ℝ)
      rw [show (Real.pi / (1 / 2 : ℝ)) = 2 * Real.pi by ring] at hg
      rw [show (fun v : ℝ ↦ Real.exp (-(v ^ 2 / 2))) = fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * v ^ 2)
        by ext v; ring_nf, hg, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  have hJ_fun : (fun y ↦ contCurrentDensity1D (f t₀) y) =
      fun _ ↦ contCurrentDensity1D (f t₀) 0 := rfl
  refine ⟨hpos, cont_periodic_total_energy_const_1d (L := L) (f := f) (φ := φ) (E := E) (ρ₀ := 1)
    (t₀ := t₀) (s_t := Set.univ) (e_t := fun _ _ ↦ 0) (B_e := fun _ ↦ 0) (Q_x := fun _ ↦ 0)
    Filter.univ_mem (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ contDiffAt_const)
    (fun _ _ ↦ Filter.Eventually.of_forall fun p ↦ by simp [E, φ])
    (fun _ _ ↦ Filter.Eventually.of_forall fun p ↦ by simp [φ, congrFun (hρ_fun p.2) p.1])
    (Filter.Eventually.of_forall fun t ↦
      aestronglyMeasurable_const (b := contEnergy1D (f t) (E t) 0))
    (intervalIntegrable_const (c := contEnergy1D (f t₀) (E t₀) 0))
    (fun x _ t _ ↦ hasDerivAt_const t (contEnergy1D (f 0) (E 0) x)) (fun _ _ _ _ ↦ by simp)
    (intervalIntegrable_const (c := (0 : ℝ)))
    (fun _ _ ↦ hasDerivAt_const _ (contHeatFlux1D (f 0) 0))
    (intervalIntegrable_const (c := (0 : ℝ)))
    (fun x _ ↦ by rw [hρ_fun x]; exact differentiableAt_const 1)
    (fun _ _ ↦ differentiableAt_const (contCurrentDensity1D (f t₀) 0))
    (fun x _ ↦ by rw [hρ_fun x, hJ_fun]; simp) (fun _ _ ↦ by simp [E])⟩

end BalanceLaws1D

end Papers.arxiv_2201_10397
