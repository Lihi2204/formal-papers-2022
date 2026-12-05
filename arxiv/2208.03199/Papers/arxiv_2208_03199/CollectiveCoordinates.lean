module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Takanobu
   Taira, "Moduli spaces for PT-regularized solitons", arXiv:2208.03199 (v1),
   https://arxiv.org/abs/2208.03199, DOI: https://doi.org/10.1007/JHEP10(2022)109. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03199.Defs

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Collective-Coordinate Reduction, Lorentz Boosts, and 1D Moduli Dynamics

General theory of collective-coordinate (moduli-space) reduction for 1+1-dimensional scalar
field theories from Section 2 and Section 2.1 of `arXiv:2208.03199v1` under standard Lean axioms.

## Main declarations

- **Target-space metric and collective-coordinate reduction**:
  `moduliMetric_symm`, `moduliMetric_swap`, `hasDerivAt_collectiveAnsatz`,
  `deriv_collectiveAnsatz`, `moduliKineticEnergy_eq_half_integral_sq`,
  `integral_fieldLagrangianDensity_collectiveAnsatz`, `fieldEnergy_collectiveAnsatz`,
  `moduliKineticEnergy_oneDim_eq`, `integral_fieldLagrangianDensity_collectiveAnsatz1D`,
  `fieldEnergy_collectiveAnsatz1D`.
- **Lorentz boost invariance and static Bogomol'nyi first integral**:
  `isFieldEquationSolution_lorentzBoost`, `hasDerivAt_staticFirstIntegral_zero`,
  `deriv_staticFirstIntegral_eq_zero`, `staticFirstIntegral_eq_const`,
  `half_deriv_sq_eq_potential_of_tendsto_zero`,
  `printedReducedPotential1D_eq_zero_of_static_bogomolnyi`,
  `reducedPotential1D_eq_integral_deriv_sq_of_static_bogomolnyi`.
- **1D & `n`D reduced Euler–Lagrange equations, Noether energy conservation, and quadrature**:
  `deriv_reducedLagrangian_vel`, `reducedEulerLagrangeResidual_oneDim`,
  `eulerLagrange1D_reducedLagrangian1D`, `eulerLagrange1D_reducedLagrangian1D_eq_zero_iff`,
  `eulerLagrange1D_reducedLagrangian1D_const_eq_zero_iff`, `forall_deriv_deriv_eq_zero_iff`,
  `forall_eulerLagrange1D_reducedLagrangian1D_const_eq_zero_iff`,
  `hasDerivAt_reducedEnergy1D_along`, `deriv_reducedEnergy1D_eq_zero_of_eulerLagrange1D`,
  `reducedEnergy1D_conserved_of_eulerLagrange1D`,
  `moduliQuadratureIntegral_eq_sub_of_deriv_nonneg`,
  `moduliQuadratureIntegral_eq_neg_sub_of_deriv_nonpos`,
  `positionExpectation_const_mul`, `positionExpectation_sub_right`.

## Source correspondence

Corresponds to `NHModuli.tex` (`arXiv:2208.03199v1`):
- Section 2 (`NHModuli.tex:62-99`):
  - , , : `moduliMetric_symm`,
    `hasDerivAt_collectiveAnsatz`, `moduliKineticEnergy_eq_half_integral_sq`,
    `integral_fieldLagrangianDensity_collectiveAnsatz`,
    `integral_fieldLagrangianDensity_collectiveAnsatz1D`.
  -  (and static Bogomol'nyi identity explaining the sign in ):
    `hasDerivAt_staticFirstIntegral_zero`, `half_deriv_sq_eq_potential_of_tendsto_zero`,
    `printedReducedPotential1D_eq_zero_of_static_bogomolnyi`.
  - Lorentz boost invariance (`NHModuli.tex:94`): `isFieldEquationSolution_lorentzBoost`.
  - : `fieldEnergy_collectiveAnsatz`, `fieldEnergy_collectiveAnsatz1D`.
- Section 2.1 (`NHModuli.tex:100-120`):
  - , : `eulerLagrange1D_reducedLagrangian1D`,
    `eulerLagrange1D_reducedLagrangian1D_eq_zero_iff`,
    `forall_eulerLagrange1D_reducedLagrangian1D_const_eq_zero_iff`.
  - : `hasDerivAt_reducedEnergy1D_along`,
    `reducedEnergy1D_conserved_of_eulerLagrange1D`.
  - : `moduliQuadratureIntegral_eq_sub_of_deriv_nonneg`,
    `moduliQuadratureIntegral_eq_neg_sub_of_deriv_nonpos`.
  - : `positionExpectation_const_mul`, `positionExpectation_sub_right`.

## Formalization Notes

- In  (`NHModuli.tex:81`), `L_{\mathrm{red}} = \int \mathcal{L}\,dx = T -
  V_{\mathrm{red}}` requires `+ V(\phi)` inside `V_{\mathrm{red}}` (`reducedPotential`), proved in
  `integral_fieldLagrangianDensity_collectiveAnsatz`; for decaying static solutions of ,
  the printed `\frac{1}{2}(\phi')^2 - V(\phi)` integrand vanishes identically
  (`printedReducedPotential1D_eq_zero_of_static_bogomolnyi`).
- In  (`NHModuli.tex:111`), the true Euler–Lagrange acceleration of
  `L(v, u) = \frac{1}{2} g(u) v^2 - V(u)` is `repairedReducedAccel1D` with factor `-1/g(u)` and
  `1/2` before `g'(u) v^2` (`eulerLagrange1D_reducedLagrangian1D_eq_zero_iff`); see
  `README.md#formalization-notes` and `Papers/arxiv_2208_03199/Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex Filter MeasureTheory Set
open scoped Real Interval Topology

/-! ### Collective-coordinate chain rule and field-to-moduli reduction -/

private lemma integrable_finsetSum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun x : ℝ ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x : ℝ ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Symmetry of the moduli-space target metric `g_{ij}(\mathbf{u}) = g_{ji}(\mathbf{u})`. -/
theorem moduliMetric_symm (n : ℕ) (φ : ℝ → (Fin n → ℝ) → ℂ) (u : Fin n → ℝ) :
    (moduliMetric n φ u).transpose = moduliMetric n φ u := by
  ext i j
  simp [mul_comm]

/-- Entrywise symmetry `g_{ji}(\mathbf{u}) = g_{ij}(\mathbf{u})` of `moduliMetric`. -/
theorem moduliMetric_swap (n : ℕ) (φ : ℝ → (Fin n → ℝ) → ℂ) (u : Fin n → ℝ) (i j : Fin n) :
    moduliMetric n φ u j i = moduliMetric n φ u i j := by
  simpa using congr_fun (congr_fun (moduliMetric_symm n φ u) i) j

private lemma fderiv_apply_single_eq_moduliPartial {n : ℕ} {φ : ℝ → (Fin n → ℝ) → ℂ} {x : ℝ}
    {u : Fin n → ℝ} (hφ : DifferentiableAt ℝ (φ x) u) (i : Fin n) :
    fderiv ℝ (φ x) u (Pi.single i (1 : ℝ)) = moduliPartial n φ i x u := by
  have hφ' : HasFDerivAt (φ x) (fderiv ℝ (φ x) u) (Function.update u i (u i)) := by
    rw [Function.update_eq_self]
    exact hφ.hasFDerivAt
  have hcomp := (hφ'.comp_hasDerivAt (u i) (hasDerivAt_update u i (u i))).deriv
  rw [moduliPartial_apply]
  exact hcomp.symm

/-- Multivariable chain rule `\partial_t \phi(x, \mathbf{u}(t)) = \sum_i (\partial_{u^i}\phi)
\dot{u}^i` for a collective-coordinate ansatz `\varphi(x, t) = \phi(x, \mathbf{u}(t))`. -/
theorem hasDerivAt_collectiveAnsatz {n : ℕ} {φ : ℝ → (Fin n → ℝ) → ℂ} {u : ℝ → Fin n → ℝ}
    {uDot : Fin n → ℝ} {x t : ℝ} (hφ : DifferentiableAt ℝ (φ x) (u t))
    (hu : ∀ i : Fin n, HasDerivAt (fun s ↦ u s i) (uDot i) t) :
    HasDerivAt (fun s ↦ φ x (u s))
      (∑ i : Fin n, moduliPartial n φ i x (u t) * (uDot i : ℂ)) t := by
  have hu_vec : HasDerivAt u uDot t := by
    rw [hasDerivAt_iff_hasFDerivAt]
    refine hasFDerivAt_pi'' fun i ↦ ?_
    have hproj : (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.toSpanSingleton ℝ uDot) =
        ContinuousLinearMap.toSpanSingleton ℝ (uDot i) := by
      ext
      simp
    rw [hproj, ← hasDerivAt_iff_hasFDerivAt]
    exact hu i
  have hcomp : HasDerivAt (fun s ↦ φ x (u s)) (fderiv ℝ (φ x) (u t) uDot) t :=
    hφ.hasFDerivAt.comp_hasDerivAt t hu_vec
  refine hcomp.congr_deriv ?_
  have hdecomp : uDot = ∑ i : Fin n, uDot i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, fderiv_apply_single_eq_moduliPartial hφ i, Complex.real_smul, mul_comm]

/-- Pointwise time-derivative formula `\partial_t \phi(x, \mathbf{u}(t)) = \sum_i
(\partial_{u^i}\phi)\dot{u}^i` along a coordinatewise differentiable moduli trajectory. -/
theorem deriv_collectiveAnsatz {n : ℕ} {φ : ℝ → (Fin n → ℝ) → ℂ} {u : ℝ → Fin n → ℝ} {x t : ℝ}
    (hφ : DifferentiableAt ℝ (φ x) (u t))
    (hu : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ u s i) t) :
    deriv (fun s ↦ φ x (u s)) t =
      ∑ i : Fin n, moduliPartial n φ i x (u t) * ((deriv (fun s ↦ u s i) t : ℝ) : ℂ) :=
  (hasDerivAt_collectiveAnsatz hφ fun i ↦ (hu i).hasDerivAt).deriv

private lemma integrable_collectiveKineticDensity {n : ℕ} {φ : ℝ → (Fin n → ℝ) → ℂ}
    {u : ℝ → Fin n → ℝ} {t : ℝ} (hφ : ∀ x : ℝ, DifferentiableAt ℝ (φ x) (u t))
    (hu : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ u s i) t)
    (hkin : ∀ i j : Fin n, Integrable fun x : ℝ ↦
      moduliPartial n φ i x (u t) * moduliPartial n φ j x (u t)) :
    Integrable fun x : ℝ ↦ (1 / 2 : ℂ) * (deriv (fun s ↦ φ x (u s)) t) ^ 2 := by
  have heq : (fun x : ℝ ↦ (1 / 2 : ℂ) * (deriv (fun s ↦ φ x (u s)) t) ^ 2) =
      fun x : ℝ ↦ (1 / 2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n,
        (moduliPartial n φ i x (u t) * moduliPartial n φ j x (u t)) *
          (((deriv (fun s ↦ u s i) t : ℝ) : ℂ) * ((deriv (fun s ↦ u s j) t : ℝ) : ℂ)) := by
    ext x
    rw [deriv_collectiveAnsatz (hφ x) hu, sq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  refine Integrable.const_mul ?_ _
  refine integrable_finsetSum_fun _ fun i _ ↦ integrable_finsetSum_fun _ fun j _ ↦ ?_
  exact (hkin i j).mul_const _

/-- Spatial kinetic-energy reduction `\frac{1}{2}\int (\partial_t\phi)^2\,dx = \frac{1}{2}
\sum_{i,j} g_{ij}(\mathbf{u})\dot{u}^i\dot{u}^j` under pairwise integrability of the moduli
partial derivatives. -/
theorem moduliKineticEnergy_eq_half_integral_sq {n : ℕ} {φ : ℝ → (Fin n → ℝ) → ℂ}
    {u : ℝ → Fin n → ℝ} {t : ℝ} (hφ : ∀ x : ℝ, DifferentiableAt ℝ (φ x) (u t))
    (hu : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ u s i) t)
    (hkin : ∀ i j : Fin n, Integrable fun x : ℝ ↦
      moduliPartial n φ i x (u t) * moduliPartial n φ j x (u t)) :
    (1 / 2 : ℂ) * ∫ x : ℝ, (deriv (fun s ↦ φ x (u s)) t) ^ 2 =
      moduliKineticEnergy n φ (u t) (fun i ↦ deriv (fun s ↦ u s i) t) := by
  have heq : (fun x : ℝ ↦ (deriv (fun s ↦ φ x (u s)) t) ^ 2) =
      fun x : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n,
        (moduliPartial n φ i x (u t) * moduliPartial n φ j x (u t)) *
          (((deriv (fun s ↦ u s i) t : ℝ) : ℂ) * ((deriv (fun s ↦ u s j) t : ℝ) : ℂ)) := by
    ext x
    rw [deriv_collectiveAnsatz (hφ x) hu, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum_fun _ fun j _ ↦ (hkin i j).mul_const _]
  rw [moduliKineticEnergy_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hkin i j).mul_const _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, moduliMetric_apply]
  ring

/-- Spatial integration of the 1+1D scalar field Lagrangian density along a collective-coordinate
ansatz yields `L_{\mathrm{red}} = T - V_{\mathrm{red}}` with `+ V(\phi)` in `reducedPotential`. -/
theorem integral_fieldLagrangianDensity_collectiveAnsatz {n : ℕ} {V : ℂ → ℂ}
    {φ : ℝ → (Fin n → ℝ) → ℂ} {u : ℝ → Fin n → ℝ} {t : ℝ}
    (hφ : ∀ x : ℝ, DifferentiableAt ℝ (φ x) (u t))
    (hu : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ u s i) t)
    (hkin : ∀ i j : Fin n, Integrable fun x : ℝ ↦
      moduliPartial n φ i x (u t) * moduliPartial n φ j x (u t))
    (hpot : Integrable fun x : ℝ ↦
      (1 / 2 : ℂ) * (deriv (fun y ↦ φ y (u t)) x) ^ 2 + V (φ x (u t))) :
    ∫ x : ℝ, fieldLagrangianDensity V (fun x s ↦ φ x (u s)) x t =
      reducedLagrangian n V φ (u t) (fun i ↦ deriv (fun s ↦ u s i) t) := by
  have hkin_int := integrable_collectiveKineticDensity hφ hu hkin
  have hrew : (fun x : ℝ ↦ fieldLagrangianDensity V (fun x s ↦ φ x (u s)) x t) =
      fun x : ℝ ↦ (1 / 2 : ℂ) * (deriv (fun s ↦ φ x (u s)) t) ^ 2 -
        ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y (u t)) x) ^ 2 + V (φ x (u t))) := by
    ext x
    rw [fieldLagrangianDensity_apply]
    ring
  rw [hrew, integral_sub hkin_int hpot, integral_const_mul,
    moduliKineticEnergy_eq_half_integral_sq hφ hu hkin, reducedLagrangian_apply,
    reducedPotential_apply]

/-- Total field energy along a collective-coordinate ansatz decomposes into `T + V_{\mathrm{red}}`
with `moduliKineticEnergy` and `reducedPotential`. -/
theorem fieldEnergy_collectiveAnsatz {n : ℕ} {V : ℂ → ℂ} {φ : ℝ → (Fin n → ℝ) → ℂ}
    {u : ℝ → Fin n → ℝ} {t : ℝ} (hφ : ∀ x : ℝ, DifferentiableAt ℝ (φ x) (u t))
    (hu : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ u s i) t)
    (hkin : ∀ i j : Fin n, Integrable fun x : ℝ ↦
      moduliPartial n φ i x (u t) * moduliPartial n φ j x (u t))
    (hpot : Integrable fun x : ℝ ↦
      (1 / 2 : ℂ) * (deriv (fun y ↦ φ y (u t)) x) ^ 2 + V (φ x (u t))) :
    fieldEnergy V (fun x s ↦ φ x (u s)) t =
      moduliKineticEnergy n φ (u t) (fun i ↦ deriv (fun s ↦ u s i) t) +
        reducedPotential n V φ (u t) := by
  have hkin_int := integrable_collectiveKineticDensity hφ hu hkin
  have hrew : (fun x : ℝ ↦ fieldEnergyDensity V (fun x s ↦ φ x (u s)) x t) =
      fun x : ℝ ↦ (1 / 2 : ℂ) * (deriv (fun s ↦ φ x (u s)) t) ^ 2 +
        ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y (u t)) x) ^ 2 + V (φ x (u t))) := by
    ext x
    rw [fieldEnergyDensity_apply]
    ring
  rw [fieldEnergy_apply, hrew, integral_add hkin_int hpot, integral_const_mul,
    moduliKineticEnergy_eq_half_integral_sq hφ hu hkin, reducedPotential_apply]

/-- One-modulus kinetic-energy identity `\frac{1}{2}\int (\partial_t \phi(x, u(t)))^2\,dx =
\frac{1}{2} g(u(t)) \dot{u}(t)^2` in terms of `moduliMetric1D`. -/
theorem moduliKineticEnergy_oneDim_eq {φ : ℝ → ℝ → ℂ} {u : ℝ → ℝ} {t : ℝ}
    (hφ : ∀ x : ℝ, DifferentiableAt ℝ (φ x) (u t)) (hu : DifferentiableAt ℝ u t) :
    (1 / 2 : ℂ) * ∫ x : ℝ, (deriv (fun s ↦ φ x (u s)) t) ^ 2 =
      (1 / 2 : ℂ) * moduliMetric1D φ (u t) * ((deriv u t : ℝ) : ℂ) ^ 2 := by
  have heq : (fun x : ℝ ↦ (deriv (fun s ↦ φ x (u s)) t) ^ 2) =
      fun x : ℝ ↦ (deriv (φ x) (u t)) ^ 2 * ((deriv u t : ℝ) : ℂ) ^ 2 := by
    ext x
    have hc : deriv (φ x ∘ u) t = (deriv u t : ℝ) • deriv (φ x) (u t) :=
      ((hφ x).hasDerivAt.scomp t hu.hasDerivAt).deriv
    change deriv (φ x ∘ u) t ^ 2 = _
    rw [hc, Complex.real_smul]
    ring
  rw [heq, integral_mul_const, moduliMetric1D_apply]
  ring

/-- One-modulus reduction of `\int \mathcal{L}\,dx` to `\frac{1}{2} g(u)\dot{u}^2 -
V_{\mathrm{red}}(u)` in terms of `moduliMetric1D` and `reducedPotential1D`. -/
theorem integral_fieldLagrangianDensity_collectiveAnsatz1D {V : ℂ → ℂ} {φ : ℝ → ℝ → ℂ}
    {u : ℝ → ℝ} {t : ℝ} (hφ : ∀ x : ℝ, DifferentiableAt ℝ (φ x) (u t))
    (hu : DifferentiableAt ℝ u t)
    (hkin : Integrable fun x : ℝ ↦ (deriv (φ x) (u t)) ^ 2)
    (hpot : Integrable fun x : ℝ ↦
      (1 / 2 : ℂ) * (deriv (fun y ↦ φ y (u t)) x) ^ 2 + V (φ x (u t))) :
    ∫ x : ℝ, fieldLagrangianDensity V (fun x s ↦ φ x (u s)) x t =
      (1 / 2 : ℂ) * moduliMetric1D φ (u t) * ((deriv u t : ℝ) : ℂ) ^ 2 -
        reducedPotential1D V φ (u t) := by
  have hkin' : Integrable fun x : ℝ ↦ (1 / 2 : ℂ) * (deriv (fun s ↦ φ x (u s)) t) ^ 2 := by
    have heq : (fun x : ℝ ↦ (1 / 2 : ℂ) * (deriv (fun s ↦ φ x (u s)) t) ^ 2) =
        fun x : ℝ ↦ (1 / 2 : ℂ) * ((deriv (φ x) (u t)) ^ 2 * ((deriv u t : ℝ) : ℂ) ^ 2) := by
      ext x
      have hc : deriv (φ x ∘ u) t = (deriv u t : ℝ) • deriv (φ x) (u t) :=
        ((hφ x).hasDerivAt.scomp t hu.hasDerivAt).deriv
      change (1 / 2 : ℂ) * deriv (φ x ∘ u) t ^ 2 = _
      rw [hc, Complex.real_smul]
      ring
    rw [heq]
    exact (hkin.mul_const _).const_mul _
  have hrew : (fun x : ℝ ↦ fieldLagrangianDensity V (fun x s ↦ φ x (u s)) x t) =
      fun x : ℝ ↦ (1 / 2 : ℂ) * (deriv (fun s ↦ φ x (u s)) t) ^ 2 -
        ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y (u t)) x) ^ 2 + V (φ x (u t))) := by
    ext x
    rw [fieldLagrangianDensity_apply]
    ring
  rw [hrew, integral_sub hkin' hpot, integral_const_mul,
    moduliKineticEnergy_oneDim_eq hφ hu, reducedPotential1D_apply]

/-- One-modulus decomposition of `fieldEnergy` into `\frac{1}{2} g(u)\dot{u}^2 +
V_{\mathrm{red}}(u)` in terms of `moduliMetric1D` and `reducedPotential1D`. -/
theorem fieldEnergy_collectiveAnsatz1D {V : ℂ → ℂ} {φ : ℝ → ℝ → ℂ} {u : ℝ → ℝ} {t : ℝ}
    (hφ : ∀ x : ℝ, DifferentiableAt ℝ (φ x) (u t)) (hu : DifferentiableAt ℝ u t)
    (hkin : Integrable fun x : ℝ ↦ (deriv (φ x) (u t)) ^ 2)
    (hpot : Integrable fun x : ℝ ↦
      (1 / 2 : ℂ) * (deriv (fun y ↦ φ y (u t)) x) ^ 2 + V (φ x (u t))) :
    fieldEnergy V (fun x s ↦ φ x (u s)) t =
      (1 / 2 : ℂ) * moduliMetric1D φ (u t) * ((deriv u t : ℝ) : ℂ) ^ 2 +
        reducedPotential1D V φ (u t) := by
  have hkin' : Integrable fun x : ℝ ↦ (1 / 2 : ℂ) * (deriv (fun s ↦ φ x (u s)) t) ^ 2 := by
    have heq : (fun x : ℝ ↦ (1 / 2 : ℂ) * (deriv (fun s ↦ φ x (u s)) t) ^ 2) =
        fun x : ℝ ↦ (1 / 2 : ℂ) * ((deriv (φ x) (u t)) ^ 2 * ((deriv u t : ℝ) : ℂ) ^ 2) := by
      ext x
      have hc : deriv (φ x ∘ u) t = (deriv u t : ℝ) • deriv (φ x) (u t) :=
        ((hφ x).hasDerivAt.scomp t hu.hasDerivAt).deriv
      change (1 / 2 : ℂ) * deriv (φ x ∘ u) t ^ 2 = _
      rw [hc, Complex.real_smul]
      ring
    rw [heq]
    exact (hkin.mul_const _).const_mul _
  have hrew : (fun x : ℝ ↦ fieldEnergyDensity V (fun x s ↦ φ x (u s)) x t) =
      fun x : ℝ ↦ (1 / 2 : ℂ) * (deriv (fun s ↦ φ x (u s)) t) ^ 2 +
        ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y (u t)) x) ^ 2 + V (φ x (u t))) := by
    ext x
    rw [fieldEnergyDensity_apply]
    ring
  rw [fieldEnergy_apply, hrew, integral_add hkin' hpot, integral_const_mul,
    moduliKineticEnergy_oneDim_eq hφ hu, reducedPotential1D_apply]

/-! ### Lorentz boost invariance and static Bogomol'nyi identity -/

/-- A Lorentz boost `\varphi(x, t) = \phi((x - v t)/\sqrt{1 - v^2})` with subluminal velocity
`|v| < 1` maps any twice-differentiable static field solution `\phi'' - V'(\phi) = 0` to a full
1+1D field-equation solution `\partial_t^2 \varphi - \partial_x^2 \varphi + V'(\varphi) = 0`. -/
theorem isFieldEquationSolution_lorentzBoost {V' : ℂ → ℂ} {φ : ℝ → ℂ} {v : ℝ}
    (hsol : IsStaticFieldSolution V' φ) (hφ₁ : Differentiable ℝ φ)
    (hφ₂ : Differentiable ℝ (deriv φ)) (hv : |v| < 1) :
    IsFieldEquationSolution V' (lorentzBoost φ v) := by
  rw [isFieldEquationSolution_iff]
  have hv_sq : v ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one v).mpr hv
  have h1v : 0 < 1 - v ^ 2 := sub_pos.mpr hv_sq
  intro x t
  let ξT : ℝ → ℝ := fun s ↦ (x - v * s) / √(1 - v ^ 2)
  let ξX : ℝ → ℝ := fun y ↦ (y - v * t) / √(1 - v ^ 2)
  have hξT : ∀ s : ℝ, HasDerivAt ξT (-v / √(1 - v ^ 2)) s := fun s ↦ by
    simpa [ξT, neg_div] using
      ((hasDerivAt_const s x).fun_sub ((hasDerivAt_id s).const_mul v)).div_const √(1 - v ^ 2)
  have hξX : ∀ y : ℝ, HasDerivAt ξX (1 / √(1 - v ^ 2)) y := fun y ↦ by
    simpa [ξX] using
      ((hasDerivAt_id y).fun_sub (hasDerivAt_const y (v * t))).div_const √(1 - v ^ 2)
  have hdT₁ : deriv (lorentzBoost φ v x) =
      fun s ↦ ((-v / √(1 - v ^ 2) : ℝ) : ℂ) * deriv φ (ξT s) := by
    ext s
    have hc : deriv (φ ∘ ξT) s = (-v / √(1 - v ^ 2) : ℝ) • deriv φ (ξT s) :=
      ((hφ₁ (ξT s)).hasDerivAt.scomp s (hξT s)).deriv
    rw [lorentzBoost_def]
    change deriv (φ ∘ ξT) s = _
    rw [hc, Complex.real_smul]
  have hdT₂ : deriv (deriv (lorentzBoost φ v x)) t =
      ((-v / √(1 - v ^ 2) : ℝ) : ℂ) ^ 2 * deriv (deriv φ) (ξT t) := by
    rw [hdT₁]
    have hc : deriv (fun s ↦ ((-v / √(1 - v ^ 2) : ℝ) : ℂ) * (deriv φ ∘ ξT) s) t =
        ((-v / √(1 - v ^ 2) : ℝ) : ℂ) * ((-v / √(1 - v ^ 2) : ℝ) • deriv (deriv φ) (ξT t)) :=
      (((hφ₂ (ξT t)).hasDerivAt.scomp t (hξT t)).const_mul
        ((-v / √(1 - v ^ 2) : ℝ) : ℂ)).deriv
    change deriv (fun s ↦ ((-v / √(1 - v ^ 2) : ℝ) : ℂ) * (deriv φ ∘ ξT) s) t = _
    rw [hc, Complex.real_smul]
    ring
  have hdX₁ : deriv (fun y ↦ lorentzBoost φ v y t) =
      fun y ↦ ((1 / √(1 - v ^ 2) : ℝ) : ℂ) * deriv φ (ξX y) := by
    ext y
    have hc : deriv (φ ∘ ξX) y = (1 / √(1 - v ^ 2) : ℝ) • deriv φ (ξX y) :=
      ((hφ₁ (ξX y)).hasDerivAt.scomp y (hξX y)).deriv
    simp_rw [lorentzBoost_apply]
    change deriv (φ ∘ ξX) y = _
    rw [hc, Complex.real_smul]
  have hdX₂ : deriv (deriv (fun y ↦ lorentzBoost φ v y t)) x =
      ((1 / √(1 - v ^ 2) : ℝ) : ℂ) ^ 2 * deriv (deriv φ) (ξT t) := by
    rw [hdX₁]
    have hc : deriv (fun y ↦ ((1 / √(1 - v ^ 2) : ℝ) : ℂ) * (deriv φ ∘ ξX) y) x =
        ((1 / √(1 - v ^ 2) : ℝ) : ℂ) * ((1 / √(1 - v ^ 2) : ℝ) • deriv (deriv φ) (ξX x)) :=
      (((hφ₂ (ξX x)).hasDerivAt.scomp x (hξX x)).const_mul
        ((1 / √(1 - v ^ 2) : ℝ) : ℂ)).deriv
    change deriv (fun y ↦ ((1 / √(1 - v ^ 2) : ℝ) : ℂ) * (deriv φ ∘ ξX) y) x = _
    rw [hc, Complex.real_smul]
    change _ * (_ * deriv (deriv φ) (ξT t)) = _
    ring
  rw [hdT₂, hdX₂, lorentzBoost_apply]
  have hcoeff : ((-v / √(1 - v ^ 2) : ℝ) : ℂ) ^ 2 - ((1 / √(1 - v ^ 2) : ℝ) : ℂ) ^ 2 = -1 := by
    have hreal : (-v / √(1 - v ^ 2)) ^ 2 - (1 / √(1 - v ^ 2)) ^ 2 = -1 := by
      have hsq : √(1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt h1v.le
      rw [div_pow, div_pow, hsq, ← sub_div, div_eq_iff h1v.ne']
      ring
    exact_mod_cast hreal
  have hstat : deriv (deriv φ) (ξT t) - V' (φ (ξT t)) = 0 :=
    (isStaticFieldSolution_iff V' φ).mp hsol (ξT t)
  calc
    ((-v / √(1 - v ^ 2) : ℝ) : ℂ) ^ 2 * deriv (deriv φ) (ξT t) -
        ((1 / √(1 - v ^ 2) : ℝ) : ℂ) ^ 2 * deriv (deriv φ) (ξT t) + V' (φ (ξT t))
      = (((-v / √(1 - v ^ 2) : ℝ) : ℂ) ^ 2 - ((1 / √(1 - v ^ 2) : ℝ) : ℂ) ^ 2) *
          deriv (deriv φ) (ξT t) + V' (φ (ξT t)) := by ring
    _ = -1 * deriv (deriv φ) (ξT t) + V' (φ (ξT t)) := by rw [hcoeff]
    _ = -(deriv (deriv φ) (ξT t) - V' (φ (ξT t))) := by ring
    _ = 0 := by rw [hstat, neg_zero]

/-- Along any twice-differentiable solution of `\phi''(x) - V'(\phi(x)) = 0`, the mechanical
first-integral density `\frac{1}{2}(\phi'(x))^2 - V(\phi(x))` has zero spatial derivative. -/
theorem hasDerivAt_staticFirstIntegral_zero {V V' : ℂ → ℂ} {φ : ℝ → ℂ}
    (hV : ∀ x : ℝ, HasDerivAt V (V' (φ x)) (φ x)) (hsol : IsStaticFieldSolution V' φ)
    (hφ₁ : Differentiable ℝ φ) (hφ₂ : Differentiable ℝ (deriv φ)) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℂ) * (deriv φ y) ^ 2 - V (φ y)) 0 x := by
  have hkin : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℂ) * (deriv φ y) ^ 2)
      (deriv φ x * deriv (deriv φ) x) x := by
    have hsq := (((hφ₂ x).hasDerivAt.pow 2).const_mul (1 / 2 : ℂ))
    refine hsq.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hpot : HasDerivAt (fun y : ℝ ↦ V (φ y)) (V' (φ x) * deriv φ x) x := by
    have hVF : HasFDerivAt V
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (V' (φ x))).restrictScalars ℝ) (φ x) :=
      (hV x).hasFDerivAt.restrictScalars ℝ
    refine (hVF.comp_hasDerivAt x (hφ₁ x).hasDerivAt).congr_deriv ?_
    simp [mul_comm]
  refine (hkin.fun_sub hpot).congr_deriv ?_
  have hstat := (isStaticFieldSolution_iff V' φ).mp hsol x
  calc
    deriv φ x * deriv (deriv φ) x - V' (φ x) * deriv φ x
      = (deriv (deriv φ) x - V' (φ x)) * deriv φ x := by ring
    _ = 0 * deriv φ x := by rw [hstat]
    _ = 0 := zero_mul _

/-- Pointwise vanishing `d/dx[\frac{1}{2}(\phi')^2 - V(\phi)] = 0` for static solutions. -/
theorem deriv_staticFirstIntegral_eq_zero {V V' : ℂ → ℂ} {φ : ℝ → ℂ}
    (hV : ∀ x : ℝ, HasDerivAt V (V' (φ x)) (φ x)) (hsol : IsStaticFieldSolution V' φ)
    (hφ₁ : Differentiable ℝ φ) (hφ₂ : Differentiable ℝ (deriv φ)) (x : ℝ) :
    deriv (fun y : ℝ ↦ (1 / 2 : ℂ) * (deriv φ y) ^ 2 - V (φ y)) x = 0 :=
  (hasDerivAt_staticFirstIntegral_zero hV hsol hφ₁ hφ₂ x).deriv

/-- Spatial constancy of `\frac{1}{2}(\phi'(x))^2 - V(\phi(x))` for static solutions. -/
theorem staticFirstIntegral_eq_const {V V' : ℂ → ℂ} {φ : ℝ → ℂ}
    (hV : ∀ x : ℝ, HasDerivAt V (V' (φ x)) (φ x)) (hsol : IsStaticFieldSolution V' φ)
    (hφ₁ : Differentiable ℝ φ) (hφ₂ : Differentiable ℝ (deriv φ)) (x y : ℝ) :
    (1 / 2 : ℂ) * (deriv φ x) ^ 2 - V (φ x) = (1 / 2 : ℂ) * (deriv φ y) ^ 2 - V (φ y) := by
  let E : ℝ → ℂ := fun z ↦ (1 / 2 : ℂ) * (deriv φ z) ^ 2 - V (φ z)
  have hEdiff : Differentiable ℝ E := fun z ↦
    (hasDerivAt_staticFirstIntegral_zero hV hsol hφ₁ hφ₂ z).differentiableAt
  exact is_const_of_deriv_eq_zero hEdiff
    (deriv_staticFirstIntegral_eq_zero hV hsol hφ₁ hφ₂) x y

/-- Bogomol'nyi equipartition `\frac{1}{2}(\phi'(x))^2 = V(\phi(x))` for any static solution
whose derivative `\phi'(x)` and potential `V(\phi(x))` decay to zero as `x \to +\infty`. -/
theorem half_deriv_sq_eq_potential_of_tendsto_zero {V V' : ℂ → ℂ} {φ : ℝ → ℂ}
    (hV : ∀ x : ℝ, HasDerivAt V (V' (φ x)) (φ x)) (hsol : IsStaticFieldSolution V' φ)
    (hφ₁ : Differentiable ℝ φ) (hφ₂ : Differentiable ℝ (deriv φ))
    (hdφ_top : Tendsto (deriv φ) atTop (𝓝 0))
    (hV_top : Tendsto (fun y : ℝ ↦ V (φ y)) atTop (𝓝 0)) (x : ℝ) :
    (1 / 2 : ℂ) * (deriv φ x) ^ 2 = V (φ x) := by
  let E : ℝ → ℂ := fun y ↦ (1 / 2 : ℂ) * (deriv φ y) ^ 2 - V (φ y)
  have hE_const : Tendsto E atTop (𝓝 (E x)) := by
    have heq : E = fun _ ↦ E x := funext fun y ↦ staticFirstIntegral_eq_const hV hsol hφ₁ hφ₂ y x
    rw [heq]
    exact tendsto_const_nhds
  have hE_zero : Tendsto E atTop (𝓝 0) := by
    simpa [E] using ((hdφ_top.pow 2).const_mul (1 / 2 : ℂ)).sub hV_top
  exact sub_eq_zero.mp (tendsto_nhds_unique hE_const hE_zero)

/-- For a static soliton family satisfying the vacuum boundary conditions at `+\infty`, the
literally printed spatial integral `\int [\frac{1}{2}(\partial_x\phi)^2 - V(\phi)]\,dx` vanishes
identically. -/
theorem printedReducedPotential1D_eq_zero_of_static_bogomolnyi {V V' : ℂ → ℂ} {φ : ℝ → ℝ → ℂ}
    {u : ℝ} (hV : ∀ x : ℝ, HasDerivAt V (V' (φ x u)) (φ x u))
    (hsol : IsStaticFieldSolution V' (fun x ↦ φ x u))
    (hφ₁ : Differentiable ℝ (fun x ↦ φ x u))
    (hφ₂ : Differentiable ℝ (deriv (fun x ↦ φ x u)))
    (hdφ_top : Tendsto (deriv (fun x ↦ φ x u)) atTop (𝓝 0))
    (hV_top : Tendsto (fun x : ℝ ↦ V (φ x u)) atTop (𝓝 0)) :
    printedReducedPotential1D V φ u = 0 := by
  rw [printedReducedPotential1D_apply]
  have hzero : (fun x : ℝ ↦ (1 / 2 : ℂ) * (deriv (fun y ↦ φ y u) x) ^ 2 - V (φ x u)) =
      fun _ ↦ 0 := by
    ext x
    exact sub_eq_zero.mpr
      (half_deriv_sq_eq_potential_of_tendsto_zero hV hsol hφ₁ hφ₂ hdφ_top hV_top x)
  rw [hzero, integral_zero]

/-- Under Bogomol'nyi equipartition `\frac{1}{2}(\partial_x\phi)^2 = V(\phi)`, the true reduced
potential `reducedPotential1D V φ u` equals `\int (\partial_x\phi(x, u))^2\,dx`. -/
theorem reducedPotential1D_eq_integral_deriv_sq_of_static_bogomolnyi {V V' : ℂ → ℂ}
    {φ : ℝ → ℝ → ℂ} {u : ℝ} (hV : ∀ x : ℝ, HasDerivAt V (V' (φ x u)) (φ x u))
    (hsol : IsStaticFieldSolution V' (fun x ↦ φ x u))
    (hφ₁ : Differentiable ℝ (fun x ↦ φ x u))
    (hφ₂ : Differentiable ℝ (deriv (fun x ↦ φ x u)))
    (hdφ_top : Tendsto (deriv (fun x ↦ φ x u)) atTop (𝓝 0))
    (hV_top : Tendsto (fun x : ℝ ↦ V (φ x u)) atTop (𝓝 0)) :
    reducedPotential1D V φ u = ∫ x : ℝ, (deriv (fun y ↦ φ y u) x) ^ 2 := by
  rw [reducedPotential1D_apply]
  congr 1
  ext x
  rw [← half_deriv_sq_eq_potential_of_tendsto_zero hV hsol hφ₁ hφ₂ hdφ_top hV_top x]
  ring

/-! ### `n`D and 1D reduced Euler–Lagrange equations, energy conservation, and quadrature -/

/-- Generalized momentum `\partial_{\dot{u}^i} L_{\mathrm{red}}(\mathbf{u}, \dot{\mathbf{u}}) =
\sum_j g_{ij}(\mathbf{u}) \dot{u}^j` of the `n`-coordinate reduced Lagrangian. -/
theorem deriv_reducedLagrangian_vel (n : ℕ) (V : ℂ → ℂ) (φ : ℝ → (Fin n → ℝ) → ℂ)
    (u uDot : Fin n → ℝ) (i : Fin n) :
    deriv (fun v : ℝ ↦ reducedLagrangian n V φ u (Function.update uDot i v)) (uDot i) =
      ∑ j : Fin n, moduliMetric n φ u i j * (uDot j : ℂ) := by
  classical
  have hquad : ∀ v : ℝ, moduliKineticEnergy n φ u (Function.update uDot i v) =
      (1 / 2 : ℂ) * moduliMetric n φ u i i * (v : ℂ) ^ 2 +
        (∑ j ∈ Finset.univ.erase i, moduliMetric n φ u i j * (uDot j : ℂ)) * (v : ℂ) +
        (1 / 2 : ℂ) * ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
          moduliMetric n φ u j k * (uDot j : ℂ) * (uDot k : ℂ) := fun v ↦ by
    rw [moduliKineticEnergy_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have hrow : ∑ x ∈ Finset.univ.erase i,
        moduliMetric n φ u i x * (v : ℂ) * ((Function.update uDot i v x : ℝ) : ℂ) =
        (∑ j ∈ Finset.univ.erase i, moduliMetric n φ u i j * (uDot j : ℂ)) * (v : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; ring
    have hcol : ∑ x ∈ Finset.univ.erase i,
        ∑ y : Fin n, moduliMetric n φ u x y *
          ((Function.update uDot i v x : ℝ) : ℂ) * ((Function.update uDot i v y : ℝ) : ℂ) =
        (∑ j ∈ Finset.univ.erase i, moduliMetric n φ u i j * (uDot j : ℂ)) * (v : ℂ) +
          ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
            moduliMetric n φ u j k * (uDot j : ℂ) * (uDot k : ℂ) := by
      trans ∑ j ∈ Finset.univ.erase i,
        (moduliMetric n φ u i j * (uDot j : ℂ) * (v : ℂ) +
          ∑ k ∈ Finset.univ.erase i, moduliMetric n φ u j k * (uDot j : ℂ) * (uDot k : ℂ))
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          Function.update_of_ne (Finset.ne_of_mem_erase hj), Function.update_self,
          moduliMetric_swap n φ u j i]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hrow, hcol]; ring
  have hd_cast : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 (uDot i) :=
    (hasDerivAt_id (uDot i)).ofReal_comp
  have hd_sq : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℂ) * moduliMetric n φ u i i * (v : ℂ) ^ 2)
      (moduliMetric n φ u i i * (uDot i : ℂ)) (uDot i) := by
    refine ((hd_cast.pow 2).const_mul ((1 / 2 : ℂ) * moduliMetric n φ u i i)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hd_lin : HasDerivAt
      (fun v : ℝ ↦ (∑ j ∈ Finset.univ.erase i, moduliMetric n φ u i j * (uDot j : ℂ)) * (v : ℂ))
      (∑ j ∈ Finset.univ.erase i, moduliMetric n φ u i j * (uDot j : ℂ)) (uDot i) := by
    simpa using hd_cast.const_mul (∑ j ∈ Finset.univ.erase i, moduliMetric n φ u i j * (uDot j : ℂ))
  set C₀ : ℂ := (1 / 2 : ℂ) * ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
    moduliMetric n φ u j k * (uDot j : ℂ) * (uDot k : ℂ)
  have hd_tot : HasDerivAt
      (fun v : ℝ ↦ ((1 / 2 : ℂ) * moduliMetric n φ u i i * (v : ℂ) ^ 2 +
        (∑ j ∈ Finset.univ.erase i, moduliMetric n φ u i j * (uDot j : ℂ)) * (v : ℂ) + C₀) -
        reducedPotential n V φ u)
      (moduliMetric n φ u i i * (uDot i : ℂ) +
        ∑ j ∈ Finset.univ.erase i, moduliMetric n φ u i j * (uDot j : ℂ)) (uDot i) :=
    (((hd_sq.fun_add hd_lin).add_const C₀).sub_const (reducedPotential n V φ u)).congr_deriv
      (by ring)
  have hfn : (fun v : ℝ ↦ reducedLagrangian n V φ u (Function.update uDot i v)) =
      fun v : ℝ ↦ ((1 / 2 : ℂ) * moduliMetric n φ u i i * (v : ℂ) ^ 2 +
        (∑ j ∈ Finset.univ.erase i, moduliMetric n φ u i j * (uDot j : ℂ)) * (v : ℂ) + C₀) -
        reducedPotential n V φ u := by
    ext v; rw [reducedLagrangian_apply, hquad v]
  rw [hfn, hd_tot.deriv, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]

/-- For a single real collective coordinate (`n = 1`) and real-valued `g`, `V`, the `n`-coordinate
Euler–Lagrange residual `reducedEulerLagrangeResidual` equals `-(TauCeti.eulerLagrange1D ...)`. -/
theorem reducedEulerLagrangeResidual_oneDim (g V u : ℝ → ℝ) (t : ℝ) :
    reducedEulerLagrangeResidual 1
      (fun q qDot ↦ (reducedLagrangian1D g V (qDot 0, q 0, t) : ℂ))
      (fun s _ ↦ u s) 0 t =
      -((TauCeti.eulerLagrange1D (reducedLagrangian1D g V) u t : ℝ) : ℂ) := by
  rw [reducedEulerLagrangeResidual_apply, TauCeti.eulerLagrange1D_def,
    TauCeti.lagrangianPosDeriv_def]
  have hmom_eq : TauCeti.lagrangianMomentum (reducedLagrangian1D g V) u =
      fun τ ↦ deriv (fun v : ℝ ↦ reducedLagrangian1D g V (v, u τ, τ)) (deriv u τ) := by
    ext τ; rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
  rw [hmom_eq]
  have hpos : (fun s : ℝ ↦ (reducedLagrangian1D g V
      ((fun j : Fin 1 ↦ deriv (fun r ↦ u r) t) 0,
        Function.update (fun _ : Fin 1 ↦ u t) 0 s 0, t) : ℂ)) =
      fun s : ℝ ↦ ((reducedLagrangian1D g V (deriv u t, s, t) : ℝ) : ℂ) := by
    ext s; simp
  have hvel : ∀ τ : ℝ, (fun v : ℝ ↦ (reducedLagrangian1D g V
      (Function.update (fun _ : Fin 1 ↦ deriv u τ) 0 v 0, u τ, t) : ℂ)) =
      fun v : ℝ ↦ ((reducedLagrangian1D g V (v, u τ, τ) : ℝ) : ℂ) := fun τ ↦ by
    ext v; simp [reducedLagrangian1D_apply]
  have hderiv_ofReal : ∀ (f : ℝ → ℝ) (x : ℝ),
      deriv (fun r : ℝ ↦ (f r : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
    intro f x
    by_cases hf : DifferentiableAt ℝ f x
    · exact hf.hasDerivAt.ofReal_comp.deriv
    · have hfC : ¬ DifferentiableAt ℝ (fun r : ℝ ↦ (f r : ℂ)) x := fun hc ↦
        hf ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc.hasDerivAt).differentiableAt)
      rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hfC,
        Complex.ofReal_zero]
  simp_rw [hpos, hvel, hderiv_ofReal]
  push_cast; ring

private lemma lagrangianVelDeriv_reducedLagrangian1D (g V : ℝ → ℝ) (v q s : ℝ) :
    TauCeti.lagrangianVelDeriv (reducedLagrangian1D g V) v q s = g q * v := by
  rw [TauCeti.lagrangianVelDeriv_def]
  simp_rw [reducedLagrangian1D_apply, sq]
  have hd : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * g q * (w * w) - V q) (g q * v) v := by
    have hsq := (((hasDerivAt_id v).fun_mul (hasDerivAt_id v)).const_mul
      ((1 / 2 : ℝ) * g q)).fun_sub (hasDerivAt_const v (V q))
    exact hsq.congr_deriv (by simp only [id_eq]; ring)
  exact hd.deriv

private lemma lagrangianMomentum_reducedLagrangian1D (g V : ℝ → ℝ) (u : ℝ → ℝ) :
    TauCeti.lagrangianMomentum (reducedLagrangian1D g V) u = fun s ↦ g (u s) * deriv u s := by
  ext s
  rw [TauCeti.lagrangianMomentum_def, lagrangianVelDeriv_reducedLagrangian1D]

/-- Explicit evaluation of `TauCeti.eulerLagrange1D` on the 1D mechanical Lagrangian
`L(v, u, t) = \frac{1}{2} g(u) v^2 - V(u)`:
`d/dt(g(u)\dot{u}) - \partial_u L = g(u)\ddot{u} + \frac{1}{2} g'(u)\dot{u}^2 + V'(u)`. -/
theorem eulerLagrange1D_reducedLagrangian1D {g V u : ℝ → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g (u t)) (hV : DifferentiableAt ℝ V (u t))
    (hu : ContDiffAt ℝ 2 u t) :
    TauCeti.eulerLagrange1D (reducedLagrangian1D g V) u t =
      g (u t) * deriv (deriv u) t + (1 / 2 : ℝ) * deriv g (u t) * (deriv u t) ^ 2 +
        deriv V (u t) := by
  have hu₁ : HasDerivAt u (deriv u t) t := (hu.differentiableAt two_ne_zero).hasDerivAt
  have hu₂ : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
    ((hu.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hmom : HasDerivAt (TauCeti.lagrangianMomentum (reducedLagrangian1D g V) u)
      ((deriv g (u t) * deriv u t) * deriv u t + g (u t) * deriv (deriv u) t) t := by
    rw [lagrangianMomentum_reducedLagrangian1D]
    exact (hg.hasDerivAt.comp t hu₁).fun_mul hu₂
  have hpos : deriv (fun q : ℝ ↦ reducedLagrangian1D g V (deriv u t, q, t)) (u t) =
      (1 / 2 : ℝ) * deriv g (u t) * (deriv u t) ^ 2 - deriv V (u t) := by
    have hgq := (((hg.hasDerivAt.const_mul (1 / 2 : ℝ)).mul_const ((deriv u t) ^ 2)).fun_sub
      hV.hasDerivAt).deriv
    simpa [reducedLagrangian1D_apply, mul_assoc] using hgq
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def, hmom.deriv, hpos]
  ring

/-- When `g(u(t)) \neq 0`, the 1D Euler–Lagrange equation of `reducedLagrangian1D g V` is
equivalent to `\ddot{u}(t) = -( \frac{1}{2} g'(u)\dot{u}^2 + V'(u) ) / g(u)`
(`repairedReducedAccel1D`). -/
theorem eulerLagrange1D_reducedLagrangian1D_eq_zero_iff {g V u : ℝ → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g (u t)) (hV : DifferentiableAt ℝ V (u t))
    (hu : ContDiffAt ℝ 2 u t) (hg0 : g (u t) ≠ 0) :
    TauCeti.eulerLagrange1D (reducedLagrangian1D g V) u t = 0 ↔
      deriv (deriv u) t = repairedReducedAccel1D g V (deriv u t) (u t) := by
  rw [eulerLagrange1D_reducedLagrangian1D hg hV hu, repairedReducedAccel1D_apply]
  constructor <;> intro h
  · rw [eq_div_iff hg0]
    linarith
  · have h' : deriv (deriv u) t * g (u t) =
        -((1 / 2 : ℝ) * deriv g (u t) * (deriv u t) ^ 2 + deriv V (u t)) :=
      (eq_div_iff hg0).mp h
    linarith

/-- For constant nonzero metric `g_0 \neq 0` and constant potential `V_0`, the 1D Euler–Lagrange
equation reduces pointwise to `\ddot{u}(t) = 0`. -/
theorem eulerLagrange1D_reducedLagrangian1D_const_eq_zero_iff {g₀ V₀ : ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) (hg₀ : g₀ ≠ 0) :
    TauCeti.eulerLagrange1D (reducedLagrangian1D (fun _ ↦ g₀) (fun _ ↦ V₀)) u t = 0 ↔
      deriv (deriv u) t = 0 := by
  rw [eulerLagrange1D_reducedLagrangian1D (differentiableAt_const g₀)
    (differentiableAt_const V₀) hu]
  simp [hg₀]

/-- A `C^2` trajectory `u : ℝ → ℝ` satisfies `\ddot{u}(t) = 0` everywhere if and only if it is
affine in time (`u(t) = c_1 t + c_2`). -/
theorem forall_deriv_deriv_eq_zero_iff {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    (∀ t : ℝ, deriv (deriv u) t = 0) ↔ ∃ c₁ c₂ : ℝ, ∀ t : ℝ, u t = c₁ * t + c₂ := by
  constructor
  · intro hdd
    have hdu_diff : Differentiable ℝ (deriv u) := fun t ↦
      ((hu.contDiffAt.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)
    have hdu_const : ∀ t : ℝ, deriv u t = deriv u 0 := fun t ↦
      is_const_of_deriv_eq_zero hdu_diff hdd t 0
    refine ⟨deriv u 0, u 0, fun t ↦ ?_⟩
    let f : ℝ → ℝ := fun s ↦ u s - (deriv u 0 * s + u 0)
    have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
      have hu_s : HasDerivAt u (deriv u s) s := (hu.differentiable two_ne_zero s).hasDerivAt
      have hlin : HasDerivAt (fun r : ℝ ↦ deriv u 0 * r + u 0) (deriv u 0) s := by
        simpa using ((hasDerivAt_id s).const_mul (deriv u 0)).add_const (u 0)
      refine (hu_s.fun_sub hlin).congr_deriv ?_
      rw [hdu_const s, sub_self]
    have hf_const : f t = f 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hf_deriv s).differentiableAt)
        (fun s ↦ (hf_deriv s).deriv) t 0
    have hf0 : f 0 = 0 := by simp [f]
    linarith [show u t - (deriv u 0 * t + u 0) = 0 from hf_const.trans hf0]
  · rintro ⟨c₁, c₂, hlin⟩
    have heq : u = fun t : ℝ ↦ c₁ * t + c₂ := funext hlin
    have hdu : deriv u = fun _ : ℝ ↦ c₁ := by
      ext t
      rw [heq]
      exact (((hasDerivAt_id t).const_mul c₁).add_const c₂ |>.congr_deriv (mul_one c₁)).deriv
    intro t
    rw [hdu, deriv_const]

/-- Global solution equivalence `u(t) = c_1 t + c_2` for the constant-metric, constant-potential
1D reduced Lagrangian `L = \frac{1}{2} g_0 \dot{u}^2 - V_0` (`g_0 \neq 0`). -/
theorem forall_eulerLagrange1D_reducedLagrangian1D_const_eq_zero_iff {g₀ V₀ : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hg₀ : g₀ ≠ 0) :
    (∀ t : ℝ, TauCeti.eulerLagrange1D
      (reducedLagrangian1D (fun _ ↦ g₀) (fun _ ↦ V₀)) u t = 0) ↔
      ∃ c₁ c₂ : ℝ, ∀ t : ℝ, u t = c₁ * t + c₂ := by
  have hiff : ∀ t : ℝ,
      TauCeti.eulerLagrange1D (reducedLagrangian1D (fun _ ↦ g₀) (fun _ ↦ V₀)) u t = 0 ↔
        deriv (deriv u) t = 0 :=
    fun t ↦ eulerLagrange1D_reducedLagrangian1D_const_eq_zero_iff hu.contDiffAt hg₀
  simp_rw [hiff]
  exact forall_deriv_deriv_eq_zero_iff hu

/-- Instantaneous power identity `d/dt[\frac{1}{2}g(u)\dot{u}^2 + V(u)] = \dot{u} \cdot
\mathrm{EL}(u)` relating time-differentiation of `reducedEnergy1D` to `TauCeti.eulerLagrange1D`. -/
theorem hasDerivAt_reducedEnergy1D_along {g V u : ℝ → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g (u t)) (hV : DifferentiableAt ℝ V (u t))
    (hu : ContDiffAt ℝ 2 u t) :
    HasDerivAt (fun s ↦ reducedEnergy1D g V (deriv u s) (u s))
      (deriv u t * TauCeti.eulerLagrange1D (reducedLagrangian1D g V) u t) t := by
  have hu₁ : HasDerivAt u (deriv u t) t := (hu.differentiableAt two_ne_zero).hasDerivAt
  have hu₂ : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
    ((hu.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hgu : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * g (u s))
      ((1 / 2 : ℝ) * (deriv g (u t) * deriv u t)) t :=
    (hg.hasDerivAt.comp t hu₁).const_mul (1 / 2 : ℝ)
  have hvsq : HasDerivAt (fun s ↦ (deriv u s) ^ 2) (2 * deriv u t * deriv (deriv u) t) t := by
    simpa [sq] using (hu₂.fun_mul hu₂).congr_deriv (by ring)
  have hVu : HasDerivAt (fun s ↦ V (u s)) (deriv V (u t) * deriv u t) t :=
    hV.hasDerivAt.comp t hu₁
  simp_rw [reducedEnergy1D_apply]
  refine ((hgu.fun_mul hvsq).fun_add hVu).congr_deriv ?_
  rw [eulerLagrange1D_reducedLagrangian1D hg hV hu]
  ring

/-- Vanishing time derivative of `reducedEnergy1D` along a `C^2` Euler–Lagrange trajectory. -/
theorem deriv_reducedEnergy1D_eq_zero_of_eulerLagrange1D {g V u : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hV : Differentiable ℝ V) (hu : ContDiff ℝ 2 u)
    (hEL : ∀ t : ℝ, TauCeti.eulerLagrange1D (reducedLagrangian1D g V) u t = 0) (t : ℝ) :
    deriv (fun s ↦ reducedEnergy1D g V (deriv u s) (u s)) t = 0 := by
  rw [(hasDerivAt_reducedEnergy1D_along (hg (u t)) (hV (u t)) hu.contDiffAt).deriv, hEL t,
    mul_zero]

/-- Conservation of mechanical energy `\frac{1}{2}g(u)\dot{u}^2 + V(u) = E` along any `C^2`
solution of `TauCeti.eulerLagrange1D (reducedLagrangian1D g V) u = 0`. -/
theorem reducedEnergy1D_conserved_of_eulerLagrange1D {g V u : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hV : Differentiable ℝ V) (hu : ContDiff ℝ 2 u)
    (hEL : ∀ t : ℝ, TauCeti.eulerLagrange1D (reducedLagrangian1D g V) u t = 0) (t t₀ : ℝ) :
    reducedEnergy1D g V (deriv u t) (u t) = reducedEnergy1D g V (deriv u t₀) (u t₀) := by
  let E : ℝ → ℝ := fun s ↦ reducedEnergy1D g V (deriv u s) (u s)
  have hEdiff : Differentiable ℝ E := fun s ↦
    (hasDerivAt_reducedEnergy1D_along (hg (u s)) (hV (u s)) hu.contDiffAt).differentiableAt
  exact is_const_of_deriv_eq_zero hEdiff
    (deriv_reducedEnergy1D_eq_zero_of_eulerLagrange1D hg hV hu hEL) t t₀

private lemma sqrt_energy_ratio_eq_inv_abs_deriv {g V u : ℝ → ℝ} {E s : ℝ}
    (hE : reducedEnergy1D g V (deriv u s) (u s) = E) (hEV : E ≠ V (u s)) :
    √(g (u s) / (2 * (E - V (u s)))) = |deriv u s|⁻¹ ∧ deriv u s ≠ 0 := by
  have hrel : g (u s) * (deriv u s) ^ 2 = 2 * (E - V (u s)) := by
    rw [reducedEnergy1D_apply] at hE
    linarith
  have h2EV : 2 * (E - V (u s)) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hEV)
  have hdu_sq_ne : (deriv u s) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hrel
    exact h2EV hrel.symm
  have hdu_ne : deriv u s ≠ 0 := fun h0 ↦ hdu_sq_ne (by rw [h0, sq, zero_mul])
  refine ⟨?_, hdu_ne⟩
  have hquot : g (u s) / (2 * (E - V (u s))) = (|deriv u s|⁻¹) ^ 2 := by
    rw [inv_pow, sq_abs, div_eq_iff h2EV, ← hrel]
    field_simp [hdu_sq_ne]
  rw [hquot, Real.sqrt_sq (inv_nonneg.mpr (abs_nonneg _))]

/-- Separation-of-variables quadrature `\int_{u(t_0)}^{u(t_1)} \sqrt{g(\tilde{u}) /
(2(E - V(\tilde{u})))}\,d\tilde{u} = t_1 - t_0` for a nondecreasing `C^1` solution of the energy
equation away from turning points `E \neq V(u(s))`. -/
theorem moduliQuadratureIntegral_eq_sub_of_deriv_nonneg {g V u : ℝ → ℝ} {E t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hu : ContDiffOn ℝ 1 u (Icc t₀ t₁))
    (hE : ∀ s ∈ Ioo t₀ t₁, reducedEnergy1D g V (deriv u s) (u s) = E)
    (hEV : ∀ s ∈ Ioo t₀ t₁, E ≠ V (u s)) (hdu : ∀ s ∈ Ioo t₀ t₁, 0 ≤ deriv u s) :
    moduliQuadratureIntegral g V E (u t₀) (u t₁) = t₁ - t₀ := by
  let F : ℝ → ℝ := fun w ↦ √(g w / (2 * (E - V w)))
  have hu_cont : ContinuousOn u [[t₀, t₁]] := by
    rw [uIcc_of_le ht]
    exact hu.continuousOn
  have hu_deriv : ∀ s ∈ Ioo (min t₀ t₁) (max t₀ t₁), HasDerivAt u (deriv u s) s := by
    rw [min_eq_left ht, max_eq_right ht]
    intro s hs
    exact ((hu.contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero).hasDerivAt
  have hdu' : ∀ s ∈ Ioo (min t₀ t₁) (max t₀ t₁), 0 ≤ deriv u s := by
    rwa [min_eq_left ht, max_eq_right ht]
  rw [moduliQuadratureIntegral_apply,
    ← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := F) hu_cont hu_deriv hdu']
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc t₀ t₁ → (F ∘ u) s * deriv u s = (1 : ℝ) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t₁)] with s hs_ne hs_ioc
    rw [uIoc_of_le ht] at hs_ioc
    have hs : s ∈ Ioo t₀ t₁ := ⟨hs_ioc.1, hs_ioc.2.lt_of_ne hs_ne⟩
    obtain ⟨hsqrt, hne⟩ := sqrt_energy_ratio_eq_inv_abs_deriv (hE s hs) (hEV s hs)
    change F (u s) * deriv u s = 1
    rw [show F (u s) = √(g (u s) / (2 * (E - V (u s)))) from rfl, hsqrt,
      abs_of_nonneg (hdu s hs), inv_mul_cancel₀ hne]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
    mul_one]

/-- Separation-of-variables quadrature `\int_{u(t_0)}^{u(t_1)} \sqrt{g(\tilde{u}) /
(2(E - V(\tilde{u})))}\,d\tilde{u} = -(t_1 - t_0)` for a nonincreasing `C^1` solution of the
energy equation away from turning points `E \neq V(u(s))`. -/
theorem moduliQuadratureIntegral_eq_neg_sub_of_deriv_nonpos {g V u : ℝ → ℝ} {E t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hu : ContDiffOn ℝ 1 u (Icc t₀ t₁))
    (hE : ∀ s ∈ Ioo t₀ t₁, reducedEnergy1D g V (deriv u s) (u s) = E)
    (hEV : ∀ s ∈ Ioo t₀ t₁, E ≠ V (u s)) (hdu : ∀ s ∈ Ioo t₀ t₁, deriv u s ≤ 0) :
    moduliQuadratureIntegral g V E (u t₀) (u t₁) = -(t₁ - t₀) := by
  let F : ℝ → ℝ := fun w ↦ √(g w / (2 * (E - V w)))
  have hu_cont : ContinuousOn u [[t₀, t₁]] := by
    rw [uIcc_of_le ht]
    exact hu.continuousOn
  have hu_deriv : ∀ s ∈ Ioo (min t₀ t₁) (max t₀ t₁), HasDerivAt u (deriv u s) s := by
    rw [min_eq_left ht, max_eq_right ht]
    intro s hs
    exact ((hu.contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero).hasDerivAt
  have hdu' : ∀ s ∈ Ioo (min t₀ t₁) (max t₀ t₁), deriv u s ≤ 0 := by
    rwa [min_eq_left ht, max_eq_right ht]
  rw [moduliQuadratureIntegral_apply,
    ← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := F) hu_cont hu_deriv hdu']
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc t₀ t₁ → (F ∘ u) s * deriv u s = (-1 : ℝ) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t₁)] with s hs_ne hs_ioc
    rw [uIoc_of_le ht] at hs_ioc
    have hs : s ∈ Ioo t₀ t₁ := ⟨hs_ioc.1, hs_ioc.2.lt_of_ne hs_ne⟩
    obtain ⟨hsqrt, hne⟩ := sqrt_energy_ratio_eq_inv_abs_deriv (hE s hs) (hEV s hs)
    change F (u s) * deriv u s = -1
    rw [show F (u s) = √(g (u s) / (2 * (E - V (u s)))) from rfl, hsqrt,
      abs_of_nonpos (hdu s hs), inv_neg, neg_mul, inv_mul_cancel₀ hne]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
    mul_neg_one]

/-- Scale invariance `\langle x \rangle_{c\varrho} = \langle x \rangle_\varrho` of the position
expectation functional for any nonzero constant `c \neq 0`. -/
theorem positionExpectation_const_mul {c : ℂ} (hc : c ≠ 0) (ρ : ℝ → ℂ) :
    positionExpectation (fun x ↦ c * ρ x) = positionExpectation ρ := by
  rw [positionExpectation_apply, positionExpectation_apply]
  have hnum : (fun x : ℝ ↦ (x : ℂ) * (c * ρ x)) = fun x : ℝ ↦ c * ((x : ℂ) * ρ x) := by
    ext x
    ring
  rw [hnum, integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hc]

/-- Spatial translation covariance `\langle x \rangle_{\varrho(\cdot - x_0)} =
\langle x \rangle_\varrho + x_0` of `positionExpectation` for integrable densities with nonzero
total charge. -/
theorem positionExpectation_sub_right {ρ : ℝ → ℂ} (hρ : Integrable ρ)
    (hxρ : Integrable fun x : ℝ ↦ (x : ℂ) * ρ x) (hQ : ∫ x : ℝ, ρ x ≠ 0) (x₀ : ℝ) :
    positionExpectation (fun x ↦ ρ (x - x₀)) = positionExpectation ρ + (x₀ : ℂ) := by
  rw [positionExpectation_apply, positionExpectation_apply,
    integral_sub_right_eq_self (μ := volume) ρ x₀]
  have hshift : ∫ x : ℝ, (x : ℂ) * ρ (x - x₀) =
      ∫ y : ℝ, ((y : ℂ) * ρ y + (x₀ : ℂ) * ρ y) := by
    have hsub := integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ ↦ ((y : ℂ) + (x₀ : ℂ)) * ρ y) x₀
    calc
      ∫ x : ℝ, (x : ℂ) * ρ (x - x₀)
        = ∫ x : ℝ, (((x - x₀ : ℝ) : ℂ) + (x₀ : ℂ)) * ρ (x - x₀) := by
            congr 1; ext x; push_cast; ring
      _ = ∫ y : ℝ, ((y : ℂ) + (x₀ : ℂ)) * ρ y := hsub
      _ = ∫ y : ℝ, ((y : ℂ) * ρ y + (x₀ : ℂ) * ρ y) := by
            congr 1; ext y; ring
  rw [hshift, integral_add hxρ (hρ.const_mul (x₀ : ℂ)), integral_const_mul, add_div,
    mul_div_cancel_right₀ (x₀ : ℂ) hQ]

end Papers.arxiv_2208_03199
