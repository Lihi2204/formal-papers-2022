module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Adam, K. Oles, T. Romanczukiewicz, A.
   Wereszczynski, "Moduli space with a boundary", arXiv:2210.09068 (v1),
   https://arxiv.org/abs/2210.09068, DOI: https://doi.org/10.1016/j.physletb.2022.137611.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Collective Coordinates and Moduli Space Reduction (Section 2)

Formalization of Section 2 (Eqs. (1)–(5), lines 102–137) of C. Adam, K. Oles, T. Romanczukiewicz,
and A. Wereszczynski, "Moduli space with a boundary" (`arXiv:2210.09068v1`), covering:

1. `(1+1)`-dimensional scalar field Lagrangian density and spatial integral Lagrangian (Eq. (1)).
2. General `N`-dimensional collective coordinate reduction (Eqs. (2)–(4)), moduli metric
   symmetry, and positive semi-definiteness of the kinetic quadratic form.
3. One-dimensional translational Bogomol'nyi moduli space (Eq. (5)), non-relativistic
   constant-velocity geodesic motion via `TauCeti.eulerLagrange1D`, and a genuine-carrier
   counterexample and repair on the `sG²` kink for the missing factor of `2` in the soliton mass.
4. Two-dimensional relativistic scale-deformed moduli space, strict energy increase away from
   `b = 1`, explicit metric and potential formulas, Lorentz-boosted kink solutions via
   `TauCeti.eulerLagrange1D`, and a joint non-vacuity witness on the `sG²` kink.

All results are proved under standard Lean axioms (`0` `sorry`).

## Formalization Notes

* Line 129 (`moduli_space_with_boundary.tex:129`, `arXiv:2210.09068v1`): writes
  `g_{aa} = V = M` with `M = ∫ U(Φ) dx`, missing a factor of `2`. Because the Bogomol'nyi
  identity `(1 / 2) * (Φ') ^ 2 = U(Φ)` makes the gradient and potential energies equal, the
  actual values are `g_{aa} = V = 2 * ∫ U(Φ) dx = ∫ (Φ') ^ 2 dx`. Witnessed on the `sG²` kink in
  `erratum_oneD_solitonMass_missing_two` and repaired in `moduliMetricTensor_translAnsatz` and
  `effectivePotential_translAnsatz`.
-/

public section

namespace Papers.arxiv_2210_09068

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Scalar Field Lagrangian (Eq. (1)) -/

section ScalarFieldLagrangian

/-- Pointwise `(1+1)`-dimensional scalar field Lagrangian density
`ℒ(φ_t, φ_x, φ) = (1 / 2) * φ_t ^ 2 - (1 / 2) * φ_x ^ 2 - U(φ)` (Eq. (1)). -/
noncomputable def scalarLagrangianDensity (U : ℝ → ℝ) (φt φx φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * φx ^ 2 - U φ

/-- Definitional unfolding of `scalarLagrangianDensity`. -/
theorem scalarLagrangianDensity_def (U : ℝ → ℝ) (φt φx φ : ℝ) :
    scalarLagrangianDensity U φt φx φ =
      (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * φx ^ 2 - U φ := by rfl

theorem scalarLagrangianDensity_apply (U : ℝ → ℝ) (φt φx φ : ℝ) :
    scalarLagrangianDensity U φt φx φ = 2⁻¹ * φt ^ 2 - 2⁻¹ * φx ^ 2 - U φ := by
  simp [scalarLagrangianDensity_def]

/-- `(1+1)`-dimensional scalar field Lagrangian `L[φ] = ∫ ℒ(φ_t, φ_x, φ) dx` (Eq. (1)). -/
noncomputable def scalarLagrangian (U : ℝ → ℝ) (φt φx φ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, scalarLagrangianDensity U (φt x) (φx x) (φ x)

/-- Definitional unfolding of `scalarLagrangian`. -/
theorem scalarLagrangian_def (U : ℝ → ℝ) (φt φx φ : ℝ → ℝ) :
    scalarLagrangian U φt φx φ =
      ∫ x : ℝ, scalarLagrangianDensity U (φt x) (φx x) (φ x) := by rfl

theorem scalarLagrangian_apply (U : ℝ → ℝ) (φt φx φ : ℝ → ℝ) :
    scalarLagrangian U φt φx φ =
      ∫ x : ℝ, (2⁻¹ * φt x ^ 2 - 2⁻¹ * φx x ^ 2 - U (φ x)) := by
  simp [scalarLagrangian_def, scalarLagrangianDensity_apply]

/-- Standing assumption from Section 2: `U` is a nonnegative field potential with at least two
distinct vacua. -/
def HasTwoVacua (U : ℝ → ℝ) : Prop :=
  (∀ φ : ℝ, 0 ≤ U φ) ∧ ∃ φ₁ φ₂ : ℝ, φ₁ ≠ φ₂ ∧ U φ₁ = 0 ∧ U φ₂ = 0

/-- Definitional unfolding of `HasTwoVacua`. -/
theorem hasTwoVacua_def (U : ℝ → ℝ) :
    HasTwoVacua U ↔
      (∀ φ : ℝ, 0 ≤ U φ) ∧ ∃ φ₁ φ₂ : ℝ, φ₁ ≠ φ₂ ∧ U φ₁ = 0 ∧ U φ₂ = 0 := Iff.rfl

theorem hasTwoVacua_iff (U : ℝ → ℝ) :
    HasTwoVacua U ↔
      (∀ φ : ℝ, 0 ≤ U φ) ∧ ∃ φ₁ φ₂ : ℝ, φ₁ ≠ φ₂ ∧ U φ₁ = 0 ∧ U φ₂ = 0 := Iff.rfl

end ScalarFieldLagrangian

/-! ### 2. General `N`-Dimensional Collective Coordinate Reduction (Eqs. (2)–(4)) -/

section GeneralCCM

/-- Coordinate partial derivative `∂ Φ(x; a) / ∂ a^i` of a collective-coordinate ansatz
`Φ : ℝ → (Fin N → ℝ) → ℝ`. -/
noncomputable def coordPartial {N : ℕ} (Φ : ℝ → (Fin N → ℝ) → ℝ) (x : ℝ)
    (a : Fin N → ℝ) (i : Fin N) : ℝ :=
  deriv (fun s ↦ Φ x (Function.update a i s)) (a i)

/-- Definitional unfolding of `coordPartial`. -/
theorem coordPartial_def {N : ℕ} (Φ : ℝ → (Fin N → ℝ) → ℝ) (x : ℝ)
    (a : Fin N → ℝ) (i : Fin N) :
    coordPartial Φ x a i = deriv (fun s ↦ Φ x (Function.update a i s)) (a i) := by rfl

theorem coordPartial_apply {N : ℕ} (Φ : ℝ → (Fin N → ℝ) → ℝ) (x : ℝ)
    (a : Fin N → ℝ) (i : Fin N) :
    coordPartial Φ x a i = deriv (fun s ↦ Φ x (Function.update a i s)) (a i) := by rfl

/-- Derivative of updating the `i`-th coordinate of `a : Fin N → ℝ`. -/
theorem hasDerivAt_update {N : ℕ} (a : Fin N → ℝ) (i : Fin N) (s : ℝ) :
    HasDerivAt (fun r ↦ Function.update a i r) (Pi.single i (1 : ℝ)) s := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hj : j = i
  · subst hj
    simpa [Function.update_self] using (hasDerivAt_id' s)
  · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using hasDerivAt_const s (a j)

/-- When `b ↦ Φ x b` is differentiable at `a`, `coordPartial` agrees with the directional
Fréchet derivative along the `i`-th basis vector `Pi.single i 1`. -/
theorem coordPartial_eq_fderiv {N : ℕ} {Φ : ℝ → (Fin N → ℝ) → ℝ} {x : ℝ} {a : Fin N → ℝ}
    (hΦ : DifferentiableAt ℝ (fun b ↦ Φ x b) a) (i : Fin N) :
    coordPartial Φ x a i = fderiv ℝ (fun b ↦ Φ x b) a (Pi.single i 1) := by
  have hΦ' : HasFDerivAt (fun b ↦ Φ x b) (fderiv ℝ (fun b ↦ Φ x b) a)
      (Function.update a i (a i)) := by
    simpa [Function.update_eq_self] using hΦ.hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ Φ x (Function.update a i s))
      (fderiv ℝ (fun b ↦ Φ x b) a (Pi.single i 1)) (a i) :=
    hΦ'.comp_hasDerivAt (a i) (hasDerivAt_update a i (a i))
  exact hcomp.deriv

/-- Chain rule for time differentiation of a collective-coordinate configuration `s ↦ Φ x (a s)`
at `t`. -/
theorem hasDerivAt_comp_coordPartial {N : ℕ} {Φ : ℝ → (Fin N → ℝ) → ℝ} {x : ℝ}
    {a : ℝ → (Fin N → ℝ)} {t : ℝ}
    (hΦ : DifferentiableAt ℝ (fun b ↦ Φ x b) (a t))
    (ha : ∀ i : Fin N, DifferentiableAt ℝ (fun s ↦ a s i) t) :
    HasDerivAt (fun s ↦ Φ x (a s))
      (∑ i : Fin N, coordPartial Φ x (a t) i * deriv (fun s ↦ a s i) t) t := by
  have ha_pi : HasDerivAt a (fun i ↦ deriv (fun s ↦ a s i) t) t :=
    hasDerivAt_pi.2 fun i ↦ (ha i).hasDerivAt
  have hcomp := hΦ.hasFDerivAt.comp_hasDerivAt t ha_pi
  refine hcomp.congr_deriv ?_
  have hv : (fun i ↦ deriv (fun s ↦ a s i) t) =
      ∑ i : Fin N, deriv (fun s ↦ a s i) t • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, coordPartial_eq_fderiv hΦ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Time derivative of `s ↦ Φ x (a s)` in terms of `coordPartial` and
`deriv (fun s ↦ a s i) t`. -/
theorem deriv_comp_coordPartial {N : ℕ} {Φ : ℝ → (Fin N → ℝ) → ℝ} {x : ℝ}
    {a : ℝ → (Fin N → ℝ)} {t : ℝ}
    (hΦ : DifferentiableAt ℝ (fun b ↦ Φ x b) (a t))
    (ha : ∀ i : Fin N, DifferentiableAt ℝ (fun s ↦ a s i) t) :
    deriv (fun s ↦ Φ x (a s)) t =
      ∑ i : Fin N, coordPartial Φ x (a t) i * deriv (fun s ↦ a s i) t :=
  (hasDerivAt_comp_coordPartial hΦ ha).deriv

/-- Moduli space metric tensor `g_{ij}(a) = ∫ (∂ Φ / ∂ a^i)(x; a) * (∂ Φ / ∂ a^j)(x; a) dx`
(Eq. (3)). -/
noncomputable def moduliMetricTensor {N : ℕ} (Φ : ℝ → (Fin N → ℝ) → ℝ)
    (a : Fin N → ℝ) (i j : Fin N) : ℝ :=
  ∫ x : ℝ, coordPartial Φ x a i * coordPartial Φ x a j

/-- Definitional unfolding of `moduliMetricTensor`. -/
theorem moduliMetricTensor_def {N : ℕ} (Φ : ℝ → (Fin N → ℝ) → ℝ)
    (a : Fin N → ℝ) (i j : Fin N) :
    moduliMetricTensor Φ a i j =
      ∫ x : ℝ, coordPartial Φ x a i * coordPartial Φ x a j := by rfl

theorem moduliMetricTensor_apply {N : ℕ} (Φ : ℝ → (Fin N → ℝ) → ℝ)
    (a : Fin N → ℝ) (i j : Fin N) :
    moduliMetricTensor Φ a i j =
      ∫ x : ℝ, coordPartial Φ x a i * coordPartial Φ x a j := by rfl

/-- Fréchet-derivative characterization of `moduliMetricTensor` when `b ↦ Φ x b` is
differentiable at `a` for every `x : ℝ`. -/
theorem moduliMetricTensor_eq_fderiv {N : ℕ} {Φ : ℝ → (Fin N → ℝ) → ℝ} {a : Fin N → ℝ}
    (hΦ : ∀ x : ℝ, DifferentiableAt ℝ (fun b ↦ Φ x b) a) (i j : Fin N) :
    moduliMetricTensor Φ a i j =
      ∫ x : ℝ, fderiv ℝ (fun b ↦ Φ x b) a (Pi.single i 1) *
        fderiv ℝ (fun b ↦ Φ x b) a (Pi.single j 1) := by
  simp_rw [moduliMetricTensor_def, coordPartial_eq_fderiv (hΦ _)]

/-- Symmetry of the moduli space metric tensor: `g_{ij}(a) = g_{ji}(a)`. -/
theorem moduliMetricTensor_symm {N : ℕ} (Φ : ℝ → (Fin N → ℝ) → ℝ)
    (a : Fin N → ℝ) (i j : Fin N) :
    moduliMetricTensor Φ a i j = moduliMetricTensor Φ a j i := by
  simp only [moduliMetricTensor_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)

/-- The quadratic kinetic form `∑ i, ∑ j, g_{ij}(a) v^i v^j` equals the `L²` norm squared
`∫ (∑ i, (∂ Φ / ∂ a^i)(x; a) v^i)^2 dx` whenever pairwise products are integrable. -/
theorem moduliMetricTensor_quadForm_eq {N : ℕ} {Φ : ℝ → (Fin N → ℝ) → ℝ} {a : Fin N → ℝ}
    (hg : ∀ i j : Fin N, Integrable (fun x : ℝ ↦ coordPartial Φ x a i * coordPartial Φ x a j))
    (v : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, moduliMetricTensor Φ a i j * v i * v j) =
      ∫ x : ℝ, (∑ i : Fin N, coordPartial Φ x a i * v i) ^ 2 := by
  have hint : ∀ i j : Fin N,
      Integrable (fun x : ℝ ↦ coordPartial Φ x a i * coordPartial Φ x a j * v i * v j) :=
    fun i j ↦ ((hg i j).mul_const (v i)).mul_const (v j)
  have hterm : ∀ i j : Fin N,
      moduliMetricTensor Φ a i j * v i * v j =
        ∫ x : ℝ, coordPartial Φ x a i * coordPartial Φ x a j * v i * v j := fun i j ↦ by
    rw [moduliMetricTensor_def, ← integral_mul_const, ← integral_mul_const]
  simp_rw [hterm]
  have hinner : ∀ i : Fin N,
      (∑ j : Fin N, ∫ x : ℝ, coordPartial Φ x a i * coordPartial Φ x a j * v i * v j) =
        ∫ x : ℝ, ∑ j : Fin N, coordPartial Φ x a i * coordPartial Φ x a j * v i * v j :=
    fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
  simp_rw [hinner]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive semi-definiteness of the moduli space metric quadratic form. -/
theorem moduliMetricTensor_quadForm_nonneg {N : ℕ} {Φ : ℝ → (Fin N → ℝ) → ℝ} {a : Fin N → ℝ}
    (hg : ∀ i j : Fin N, Integrable (fun x : ℝ ↦ coordPartial Φ x a i * coordPartial Φ x a j))
    (v : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, moduliMetricTensor Φ a i j * v i * v j := by
  rw [moduliMetricTensor_quadForm_eq hg v]
  exact integral_nonneg fun x ↦ sq_nonneg _

/-- Effective potential `V(a) = ∫ ((1 / 2) * (∂_x Φ(x; a))^2 + U(Φ(x; a))) dx` (Eq. (4)). -/
noncomputable def effectivePotential {N : ℕ} (U : ℝ → ℝ) (Φ : ℝ → (Fin N → ℝ) → ℝ)
    (a : Fin N → ℝ) : ℝ :=
  ∫ x : ℝ, ((1 / 2 : ℝ) * deriv (fun y ↦ Φ y a) x ^ 2 + U (Φ x a))

/-- Definitional unfolding of `effectivePotential`. -/
theorem effectivePotential_def {N : ℕ} (U : ℝ → ℝ) (Φ : ℝ → (Fin N → ℝ) → ℝ)
    (a : Fin N → ℝ) :
    effectivePotential U Φ a =
      ∫ x : ℝ, ((1 / 2 : ℝ) * deriv (fun y ↦ Φ y a) x ^ 2 + U (Φ x a)) := by rfl

theorem effectivePotential_apply {N : ℕ} (U : ℝ → ℝ) (Φ : ℝ → (Fin N → ℝ) → ℝ)
    (a : Fin N → ℝ) :
    effectivePotential U Φ a =
      ∫ x : ℝ, (2⁻¹ * deriv (fun y ↦ Φ y a) x ^ 2 + U (Φ x a)) := by
  simp [effectivePotential_def]

/-- Effective collective-coordinate Lagrangian `L[a] = (1 / 2) * g_{ij}(a) ȧ^i ȧ^j - V(a)`
(Eq. (2)). -/
noncomputable def ccmLagrangian {N : ℕ} (g : (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (V : (Fin N → ℝ) → ℝ) (a da : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, g a i j * da i * da j) - V a

/-- Definitional unfolding of `ccmLagrangian`. -/
theorem ccmLagrangian_def {N : ℕ} (g : (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (V : (Fin N → ℝ) → ℝ) (a da : Fin N → ℝ) :
    ccmLagrangian g V a da =
      (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, g a i j * da i * da j) - V a := by rfl

theorem ccmLagrangian_apply {N : ℕ} (g : (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (V : (Fin N → ℝ) → ℝ) (a da : Fin N → ℝ) :
    ccmLagrangian g V a da =
      2⁻¹ * (∑ i : Fin N, ∑ j : Fin N, g a i j * da i * da j) - V a := by
  simp [ccmLagrangian_def]

/-- Collective coordinate reduction (Eqs. (1)–(4)): substituting `φ(x, t) = Φ(x; a(t))` into the
`(1+1)`-dimensional scalar field Lagrangian yields the finite-dimensional CCM Lagrangian with
metric `moduliMetricTensor Φ` and potential `effectivePotential U Φ`. -/
theorem scalarLagrangian_comp_ccm {N : ℕ} {U : ℝ → ℝ} {Φ : ℝ → (Fin N → ℝ) → ℝ}
    {a : ℝ → (Fin N → ℝ)} {t : ℝ}
    (hΦ : ∀ x : ℝ, DifferentiableAt ℝ (fun b ↦ Φ x b) (a t))
    (ha : ∀ i : Fin N, DifferentiableAt ℝ (fun s ↦ a s i) t)
    (hg : ∀ i j : Fin N,
      Integrable (fun x : ℝ ↦ coordPartial Φ x (a t) i * coordPartial Φ x (a t) j))
    (hV : Integrable (fun x : ℝ ↦
      (1 / 2 : ℝ) * deriv (fun y ↦ Φ y (a t)) x ^ 2 + U (Φ x (a t)))) :
    scalarLagrangian U (fun x ↦ deriv (fun s ↦ Φ x (a s)) t)
      (fun x ↦ deriv (fun y ↦ Φ y (a t)) x) (fun x ↦ Φ x (a t)) =
      ccmLagrangian (moduliMetricTensor Φ) (effectivePotential U Φ) (a t)
        (fun i ↦ deriv (fun s ↦ a s i) t) := by
  let da : Fin N → ℝ := fun i ↦ deriv (fun s ↦ a s i) t
  have hdt : ∀ x : ℝ, deriv (fun s ↦ Φ x (a s)) t =
      ∑ i : Fin N, coordPartial Φ x (a t) i * da i :=
    fun x ↦ deriv_comp_coordPartial (hΦ x) ha
  have hkin_int : Integrable (fun x : ℝ ↦
      (1 / 2 : ℝ) * (∑ i : Fin N, coordPartial Φ x (a t) i * da i) ^ 2) := by
    have hrew : (fun x : ℝ ↦ (1 / 2 : ℝ) * (∑ i : Fin N, coordPartial Φ x (a t) i * da i) ^ 2) =
        fun x : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          coordPartial Φ x (a t) i * coordPartial Φ x (a t) j * da i * da j := by
      ext x
      congr 1
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    refine (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ?_).const_mul (1 / 2 : ℝ)
    exact ((hg i j).mul_const (da i)).mul_const (da j)
  have hcong :
      (fun x : ℝ ↦ scalarLagrangianDensity U (deriv (fun s ↦ Φ x (a s)) t)
        (deriv (fun y ↦ Φ y (a t)) x) (Φ x (a t))) =
      (fun x : ℝ ↦ (1 / 2 : ℝ) * (∑ i : Fin N, coordPartial Φ x (a t) i * da i) ^ 2 -
        ((1 / 2 : ℝ) * deriv (fun y ↦ Φ y (a t)) x ^ 2 + U (Φ x (a t)))) := by
    ext x
    rw [scalarLagrangianDensity_def, hdt x]
    ring
  rw [scalarLagrangian_def, hcong, integral_sub hkin_int hV, integral_const_mul,
    ← moduliMetricTensor_quadForm_eq hg da, ccmLagrangian_def, effectivePotential_def]

end GeneralCCM

/-! ### 3. 1D Translational Bogomol'nyi Moduli Space (Eq. (5), Lines 129–130, & Mass Discrepancy) -/

section OneDTranslational

/-- First-order Bogomol'nyi equation `(1 / 2) * (φ_x)^2 = U(φ)` (squared form of Eq. (5)). -/
def IsBogomolnyi1D (U : ℝ → ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, (1 / 2 : ℝ) * deriv φ x ^ 2 = U (φ x)

/-- Definitional unfolding of `IsBogomolnyi1D`. -/
theorem isBogomolnyi1D_def (U : ℝ → ℝ) (φ : ℝ → ℝ) :
    IsBogomolnyi1D U φ ↔ ∀ x : ℝ, (1 / 2 : ℝ) * deriv φ x ^ 2 = U (φ x) := Iff.rfl

theorem isBogomolnyi1D_iff (U : ℝ → ℝ) (φ : ℝ → ℝ) :
    IsBogomolnyi1D U φ ↔ ∀ x : ℝ, 2⁻¹ * deriv φ x ^ 2 = U (φ x) := by
  simp [isBogomolnyi1D_def]

/-- Pointwise equivalence between Eq. (5) `φ_x = ±√(2 U)` and `(1 / 2) * φ_x^2 = U`, guarded by
`0 ≤ U` to exclude totalized `Real.sqrt` values for negative potentials. -/
theorem bogomolnyi_pointwise_iff {U φx : ℝ} (hU : 0 ≤ U) :
    (φx = Real.sqrt (2 * U) ∨ φx = -Real.sqrt (2 * U)) ↔ (1 / 2 : ℝ) * φx ^ 2 = U := by
  constructor
  · rintro (rfl | rfl)
    · rw [Real.sq_sqrt (by linarith)]
      ring
    · rw [neg_sq, Real.sq_sqrt (by linarith)]
      ring
  · intro h
    have hsq : φx ^ 2 = Real.sqrt (2 * U) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- Global equivalence between `IsBogomolnyi1D U φ` and Eq. (5) `φ_x = ±√(2 U(φ))` when
`0 ≤ U(φ(x))`. -/
theorem isBogomolnyi1D_iff_sqrt {U φ : ℝ → ℝ} (hU : ∀ x : ℝ, 0 ≤ U (φ x)) :
    IsBogomolnyi1D U φ ↔
      ∀ x : ℝ, deriv φ x = Real.sqrt (2 * U (φ x)) ∨ deriv φ x = -Real.sqrt (2 * U (φ x)) := by
  simp only [isBogomolnyi1D_def]
  exact forall_congr' fun x ↦ (bogomolnyi_pointwise_iff (hU x)).symm

/-- Spatial translation preserves solutions of the first-order Bogomol'nyi ODE. -/
theorem isBogomolnyi1D_translate {U Φ₀ : ℝ → ℝ} (hΦ₀ : Differentiable ℝ Φ₀)
    (hbog : IsBogomolnyi1D U Φ₀) (a : ℝ) :
    IsBogomolnyi1D U (fun x ↦ Φ₀ (x - a)) := by
  intro x
  have hd : HasDerivAt (fun y ↦ Φ₀ (y - a)) (deriv Φ₀ (x - a)) x := by
    simpa [Function.comp_def, mul_one] using
      ((hΦ₀ (x - a)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const a))
  rw [hd.deriv]
  exact hbog (x - a)

/-- One-dimensional translational soliton family `Φ(x; c) = Φ₀(x - c₀)`. -/
def translAnsatz (Φ₀ : ℝ → ℝ) (x : ℝ) (c : Fin 1 → ℝ) : ℝ :=
  Φ₀ (x - c 0)

/-- Definitional unfolding of `translAnsatz`. -/
theorem translAnsatz_def (Φ₀ : ℝ → ℝ) (x : ℝ) (c : Fin 1 → ℝ) :
    translAnsatz Φ₀ x c = Φ₀ (x - c 0) := by rfl

theorem translAnsatz_apply (Φ₀ : ℝ → ℝ) (x : ℝ) (c : Fin 1 → ℝ) :
    translAnsatz Φ₀ x c = Φ₀ (x - c 0) := by rfl

private lemma deriv_transl_param {Φ₀ : ℝ → ℝ} {x a : ℝ}
    (hΦ₀ : DifferentiableAt ℝ Φ₀ (x - a)) :
    deriv (fun s ↦ Φ₀ (x - s)) a = -deriv Φ₀ (x - a) := by
  have hd : HasDerivAt (fun s ↦ Φ₀ (x - s)) (-deriv Φ₀ (x - a)) a := by
    simpa [Function.comp_def] using
      (hΦ₀.hasDerivAt.comp a ((hasDerivAt_const a x).fun_sub (hasDerivAt_id' a)))
  exact hd.deriv

private lemma deriv_transl_space {Φ₀ : ℝ → ℝ} {x a : ℝ}
    (hΦ₀ : DifferentiableAt ℝ Φ₀ (x - a)) :
    deriv (fun y ↦ Φ₀ (y - a)) x = deriv Φ₀ (x - a) := by
  have hd : HasDerivAt (fun y ↦ Φ₀ (y - a)) (deriv Φ₀ (x - a)) x := by
    simpa [Function.comp_def] using
      (hΦ₀.hasDerivAt.comp x ((hasDerivAt_id' x).sub_const a))
  exact hd.deriv

/-- Coordinate partial derivative of `translAnsatz Φ₀` with respect to the center position. -/
theorem coordPartial_translAnsatz {Φ₀ : ℝ → ℝ} {x : ℝ} {c : Fin 1 → ℝ}
    (hΦ₀ : DifferentiableAt ℝ Φ₀ (x - c 0)) :
    coordPartial (translAnsatz Φ₀) x c 0 = -deriv Φ₀ (x - c 0) := by
  have hfun : (fun s ↦ translAnsatz Φ₀ x (Function.update c 0 s)) = fun s ↦ Φ₀ (x - s) := by
    ext s
    simp only [translAnsatz_def, Function.update_self]
  rw [coordPartial_def, hfun, deriv_transl_param hΦ₀]

private lemma integral_sub_right_eq_self_of_integrable {f : ℝ → ℝ} (hf : Integrable f)
    (a : ℝ) : ∫ x : ℝ, f (x - a) = ∫ x : ℝ, f x := by
  have hf_sub : Integrable (fun x : ℝ ↦ f (x - a)) := hf.comp_sub_right a
  rw [← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hf_sub,
    ← integral_add_compl (measurableSet_Iic (a := -a)) hf]
  have hmp : MeasurePreserving (fun x : ℝ ↦ x - a) volume volume :=
    measurePreserving_sub_right volume a
  have hemb : MeasurableEmbedding (fun x : ℝ ↦ x - a) :=
    (MeasurableEquiv.subRight a).measurableEmbedding
  have h1 : ∫ x in Iic (0 : ℝ), f (x - a) = ∫ y in Iic (-a), f y := by
    have hpre : (fun x : ℝ ↦ x - a) ⁻¹' Iic (-a) = Iic (0 : ℝ) := by
      ext x
      simp
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb hemb f (Iic (-a))
  have h2 : ∫ x in (Iic (0 : ℝ))ᶜ, f (x - a) = ∫ y in (Iic (-a))ᶜ, f y := by
    have hpre : (fun x : ℝ ↦ x - a) ⁻¹' (Iic (-a))ᶜ = (Iic (0 : ℝ))ᶜ := by
      ext x
      simp
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb hemb f (Iic (-a))ᶜ
  rw [h1, h2]

private lemma integral_comp_mul_left_of_integrable (f : ℝ → ℝ)
    {b : ℝ} (hb : 0 < b) : ∫ x : ℝ, f (b * x) = b⁻¹ * ∫ u : ℝ, f u := by
  simpa [smul_eq_mul, Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hb)] using
    Measure.integral_comp_smul volume f b

private lemma integral_neg_eq_self_of_integrable {f : ℝ → ℝ} (hf : Integrable f) :
    ∫ u : ℝ, f (-u) = ∫ u : ℝ, f u := by
  have hf_neg : Integrable (fun u : ℝ ↦ f (-u)) := hf.comp_neg
  rw [← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hf_neg,
    ← integral_add_compl (measurableSet_Ici (a := (0 : ℝ))) hf]
  have hmp : MeasurePreserving (fun u : ℝ ↦ -u) volume volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (fun u : ℝ ↦ -u) :=
    (Homeomorph.neg ℝ).measurableEmbedding
  have h1 : ∫ u in Iic (0 : ℝ), f (-u) = ∫ v in Ici (0 : ℝ), f v := by
    have hpre : (fun u : ℝ ↦ -u) ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by
      ext u
      simp
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb hemb f (Ici (0 : ℝ))
  have h2 : ∫ u in (Iic (0 : ℝ))ᶜ, f (-u) = ∫ v in (Ici (0 : ℝ))ᶜ, f v := by
    have hpre : (fun u : ℝ ↦ -u) ⁻¹' (Ici (0 : ℝ))ᶜ = (Iic (0 : ℝ))ᶜ := by
      ext u
      simp
    rw [← hpre]
    exact hmp.setIntegral_preimage_emb hemb f (Ici (0 : ℝ))ᶜ
  rw [h1, h2]

/-- The 1D translational moduli metric component `g_{aa}` is constant and equals
`∫ (Φ₀')^2 dx`. -/
theorem moduliMetricTensor_translAnsatz {Φ₀ : ℝ → ℝ} (hΦ₀ : Differentiable ℝ Φ₀)
    (hΦ₀_int : Integrable (fun x : ℝ ↦ deriv Φ₀ x ^ 2)) (c : Fin 1 → ℝ) :
    moduliMetricTensor (translAnsatz Φ₀) c 0 0 = ∫ x : ℝ, deriv Φ₀ x ^ 2 := by
  rw [moduliMetricTensor_def]
  have hcongr : (fun x : ℝ ↦ coordPartial (translAnsatz Φ₀) x c 0 *
      coordPartial (translAnsatz Φ₀) x c 0) = fun x : ℝ ↦ deriv Φ₀ (x - c 0) ^ 2 := by
    ext x
    rw [coordPartial_translAnsatz (hΦ₀ (x - c 0))]
    ring
  rw [hcongr]
  exact integral_sub_right_eq_self_of_integrable hΦ₀_int (c 0)

/-- The 1D translational effective potential `V(a)` is constant and equals `2 * ∫ U(Φ₀(x)) dx`. -/
theorem effectivePotential_translAnsatz {U Φ₀ : ℝ → ℝ} (hΦ₀ : Differentiable ℝ Φ₀)
    (hbog : IsBogomolnyi1D U Φ₀) (hU_int : Integrable (fun x : ℝ ↦ U (Φ₀ x)))
    (c : Fin 1 → ℝ) :
    effectivePotential U (translAnsatz Φ₀) c = 2 * ∫ x : ℝ, U (Φ₀ x) := by
  have hkin_eq : (fun x : ℝ ↦ (1 / 2 : ℝ) * deriv (fun y ↦ translAnsatz Φ₀ y c) x ^ 2) =
      fun x : ℝ ↦ U (Φ₀ (x - c 0)) := by
    ext x
    simp_rw [translAnsatz_def]
    rw [deriv_transl_space (hΦ₀ (x - c 0)), hbog (x - c 0)]
  have hpot_eq : (fun x : ℝ ↦ U (translAnsatz Φ₀ x c)) = fun x : ℝ ↦ U (Φ₀ (x - c 0)) := rfl
  have hsub_int : Integrable (fun x : ℝ ↦ U (Φ₀ (x - c 0))) := hU_int.comp_sub_right (c 0)
  have hkin_int : Integrable (fun x : ℝ ↦
      (1 / 2 : ℝ) * deriv (fun y ↦ translAnsatz Φ₀ y c) x ^ 2) := by
    rw [hkin_eq]
    exact hsub_int
  have hpot_int : Integrable (fun x : ℝ ↦ U (translAnsatz Φ₀ x c)) := hsub_int
  rw [effectivePotential_def, integral_add hkin_int hpot_int, hkin_eq, hpot_eq,
    integral_sub_right_eq_self_of_integrable hU_int (c 0), two_mul]

/-- Repaired identity for Eq. (5) / line 129: for a 1D Bogomol'nyi soliton,
`g_{aa} = V = 2 * ∫ U(Φ₀) dx`. -/
theorem moduliMetricTensor_translAnsatz_eq_effectivePotential {U Φ₀ : ℝ → ℝ}
    (hΦ₀ : Differentiable ℝ Φ₀) (hbog : IsBogomolnyi1D U Φ₀)
    (hU_int : Integrable (fun x : ℝ ↦ U (Φ₀ x))) (c : Fin 1 → ℝ) :
    moduliMetricTensor (translAnsatz Φ₀) c 0 0 = effectivePotential U (translAnsatz Φ₀) c ∧
      effectivePotential U (translAnsatz Φ₀) c = 2 * ∫ x : ℝ, U (Φ₀ x) := by
  have hcongr : (fun x : ℝ ↦ deriv Φ₀ x ^ 2) = fun x : ℝ ↦ 2 * U (Φ₀ x) := by
    ext x
    linarith [hbog x]
  have hΦ₀_int : Integrable (fun x : ℝ ↦ deriv Φ₀ x ^ 2) := by
    rw [hcongr]
    exact hU_int.const_mul 2
  rw [moduliMetricTensor_translAnsatz hΦ₀ hΦ₀_int c,
    effectivePotential_translAnsatz hΦ₀ hbog hU_int c, hcongr, integral_const_mul]
  exact ⟨rfl, rfl⟩

/-- The `sG²` potential `U(φ) = (1 / 2) * (1 - cos φ)^2` (used in Sec. 3 and for the line-129
soliton mass counterexample). -/
noncomputable def sG2Potential (φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - Real.cos φ) ^ 2

/-- Definitional unfolding of `sG2Potential`. -/
theorem sG2Potential_def (φ : ℝ) :
    sG2Potential φ = (1 / 2 : ℝ) * (1 - Real.cos φ) ^ 2 := by rfl

theorem sG2Potential_apply (φ : ℝ) :
    sG2Potential φ = 2⁻¹ * (1 - Real.cos φ) ^ 2 := by
  simp [sG2Potential_def]

/-- The static `sG²` kink `Φ₀(x) = π + 2 * arctan x`. -/
noncomputable def sG2Kink (x : ℝ) : ℝ :=
  Real.pi + 2 * Real.arctan x

/-- Definitional unfolding of `sG2Kink`. -/
theorem sG2Kink_def (x : ℝ) :
    sG2Kink x = Real.pi + 2 * Real.arctan x := by rfl

theorem sG2Kink_apply (x : ℝ) :
    sG2Kink x = Real.pi + 2 * Real.arctan x := by rfl

/-- The `sG²` potential is nonnegative and has at least two distinct vacua (`0` and `2π`). -/
theorem hasTwoVacua_sG2Potential : HasTwoVacua sG2Potential := by
  refine ⟨fun φ ↦ ?_, 0, 2 * Real.pi, ?_, ?_, ?_⟩
  · rw [sG2Potential_def]
    positivity
  · positivity
  · simp only [sG2Potential_def, Real.cos_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
  · simp only [sG2Potential_def, Real.cos_two_pi, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]

/-- Derivative of the `sG²` kink: `Φ₀'(x) = 2 / (1 + x^2)`. -/
theorem hasDerivAt_sG2Kink (x : ℝ) :
    HasDerivAt sG2Kink (2 / (1 + x ^ 2)) x := by
  have h : HasDerivAt (fun y ↦ Real.pi + 2 * Real.arctan y) (2 * (1 / (1 + x ^ 2))) x := by
    simpa using ((Real.hasDerivAt_arctan x).const_mul 2).const_add Real.pi
  exact h.congr_deriv (by ring)

/-- Differentiability of `sG2Kink`. -/
theorem differentiable_sG2Kink : Differentiable ℝ sG2Kink :=
  fun x ↦ (hasDerivAt_sG2Kink x).differentiableAt

/-- Explicit formula `1 - cos(sG2Kink x) = 2 / (1 + x^2)`. -/
theorem one_sub_cos_sG2Kink (x : ℝ) :
    1 - Real.cos (sG2Kink x) = 2 / (1 + x ^ 2) := by
  have hpos : 0 ≤ 1 + x ^ 2 := by positivity
  rw [sG2Kink_def, add_comm Real.pi _, Real.cos_add_pi, Real.cos_two_mul, Real.cos_arctan]
  have hsq : (1 / Real.sqrt (1 + x ^ 2)) ^ 2 = 1 / (1 + x ^ 2) := by
    rw [div_pow, one_pow, Real.sq_sqrt hpos]
  rw [hsq]
  ring

/-- The `sG²` kink satisfies the Bogomol'nyi equation `(1 / 2) * (Φ₀')^2 = U(Φ₀)`. -/
theorem isBogomolnyi1D_sG2Kink : IsBogomolnyi1D sG2Potential sG2Kink := by
  intro x
  rw [(hasDerivAt_sG2Kink x).deriv, sG2Potential_def, one_sub_cos_sG2Kink x]

private lemma tendsto_div_one_add_sq_atTop :
    Tendsto (fun x : ℝ ↦ x / (1 + x ^ 2)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ x⁻¹) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  calc
    x = x⁻¹ * x ^ 2 := by field_simp
    _ ≤ x⁻¹ * (1 + x ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma tendsto_div_one_add_sq_atBot :
    Tendsto (fun x : ℝ ↦ x / (1 + x ^ 2)) atBot (𝓝 0) := by
  have h : (fun x : ℝ ↦ x / (1 + x ^ 2)) = fun x : ℝ ↦ -((-x) / (1 + (-x) ^ 2)) := by
    ext x
    ring
  rw [h]
  simpa using (tendsto_div_one_add_sq_atTop.comp tendsto_neg_atBot_atTop).neg

/-- Exact improper integral `∫ (1 + x^2)^(-2) dx = π / 2`. -/
theorem integral_inv_one_add_sq_sq :
    ∫ x : ℝ, ((1 + x ^ 2) ^ 2)⁻¹ = Real.pi / 2 := by
  let F : ℝ → ℝ := fun x ↦ (Real.arctan x + x / (1 + x ^ 2)) / 2
  have hF : ∀ x : ℝ, HasDerivAt F (((1 + x ^ 2) ^ 2)⁻¹) x := by
    intro x
    have hpos : 1 + x ^ 2 ≠ 0 := by positivity
    have hden : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    have hrat : HasDerivAt (fun y : ℝ ↦ y / (1 + y ^ 2))
        ((1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2) x :=
      (hasDerivAt_id' x).fun_div hden hpos
    refine (((Real.hasDerivAt_arctan x).fun_add hrat).div_const 2).congr_deriv ?_
    field_simp
    ring
  have hint : Integrable (fun x : ℝ ↦ ((1 + x ^ 2) ^ 2)⁻¹) := by
    refine integrable_inv_one_add_sq.mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg x])
  have hbot : Tendsto F atBot (𝓝 (-(Real.pi / 4))) := by
    have hlim : Tendsto F atBot (𝓝 ((-(Real.pi / 2) + 0) / 2)) :=
      ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).add
        tendsto_div_one_add_sq_atBot).div_const 2
    rwa [show (-(Real.pi / 2) + 0) / 2 = -(Real.pi / 4) by ring] at hlim
  have htop : Tendsto F atTop (𝓝 (Real.pi / 4)) := by
    have hlim : Tendsto F atTop (𝓝 ((Real.pi / 2 + 0) / 2)) :=
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).add
        tendsto_div_one_add_sq_atTop).div_const 2
    rwa [show (Real.pi / 2 + 0) / 2 = Real.pi / 4 by ring] at hlim
  simpa [show Real.pi / 4 - -(Real.pi / 4) = Real.pi / 2 by ring] using
    integral_of_hasDerivAt_of_tendsto hF hint hbot htop

/-- Integrability of `x ↦ sG2Potential (sG2Kink x)`. -/
theorem integrable_sG2Potential_kink :
    Integrable (fun x : ℝ ↦ sG2Potential (sG2Kink x)) := by
  have hrew : (fun x : ℝ ↦ sG2Potential (sG2Kink x)) =
      fun x : ℝ ↦ 2 * ((1 + x ^ 2) ^ 2)⁻¹ := by
    ext x
    rw [sG2Potential_def, one_sub_cos_sG2Kink]
    field_simp
  rw [hrew]
  refine (integrable_inv_one_add_sq.mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x ↦ ?_)).const_mul 2
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg x])

/-- Exact potential integral `∫ U_sG2(Φ_K(x)) dx = π` for the `sG²` kink. -/
theorem integral_sG2Potential_kink :
    ∫ x : ℝ, sG2Potential (sG2Kink x) = Real.pi := by
  have hrew : (fun x : ℝ ↦ sG2Potential (sG2Kink x)) =
      fun x : ℝ ↦ 2 * ((1 + x ^ 2) ^ 2)⁻¹ := by
    ext x
    rw [sG2Potential_def, one_sub_cos_sG2Kink]
    field_simp
  rw [hrew, integral_const_mul, integral_inv_one_add_sq_sq]
  ring

/-- Counterexample for the line-129 mass discrepancy (`moduli_space_with_boundary.tex:129`,
`arXiv:2210.09068v1`): for the `sG²` kink solving Eq. (5) of the two-vacuum potential
`sG2Potential`, the metric and effective potential satisfy `g_{aa} = V = 2π = 2 ∫ U(Φ_K) dx`,
whereas `∫ U(Φ_K) dx = π ≠ 2π`. -/
theorem erratum_oneD_solitonMass_missing_two (c : Fin 1 → ℝ) :
    moduliMetricTensor (translAnsatz sG2Kink) c 0 0 = 2 * Real.pi ∧
      effectivePotential sG2Potential (translAnsatz sG2Kink) c = 2 * Real.pi ∧
      ∫ x : ℝ, sG2Potential (sG2Kink x) = Real.pi ∧
      moduliMetricTensor (translAnsatz sG2Kink) c 0 0 =
        effectivePotential sG2Potential (translAnsatz sG2Kink) c ∧
      moduliMetricTensor (translAnsatz sG2Kink) c 0 0 ≠ ∫ x : ℝ, sG2Potential (sG2Kink x) ∧
      effectivePotential sG2Potential (translAnsatz sG2Kink) c ≠
        ∫ x : ℝ, sG2Potential (sG2Kink x) := by
  obtain ⟨hgV, hV⟩ :=
    moduliMetricTensor_translAnsatz_eq_effectivePotential differentiable_sG2Kink
      isBogomolnyi1D_sG2Kink integrable_sG2Potential_kink c
  rw [integral_sG2Potential_kink] at hV
  have hg : moduliMetricTensor (translAnsatz sG2Kink) c 0 0 = 2 * Real.pi := hgV.trans hV
  have hne : (2 * Real.pi : ℝ) ≠ Real.pi := by linarith [Real.pi_pos]
  refine ⟨hg, hV, integral_sG2Potential_kink, hgV, ?_, ?_⟩
  · rw [hg, integral_sG2Potential_kink]
    exact hne
  · rw [hV, integral_sG2Potential_kink]
    exact hne

/-- Constant-metric 1D CCM Lagrangian `L(da, a, t) = (1 / 2) * M * da^2 - M` (line 130). -/
noncomputable def oneDConstMetricLagrangian (M : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun (da, _, _) ↦ (1 / 2 : ℝ) * M * da ^ 2 - M

/-- Definitional unfolding of `oneDConstMetricLagrangian`. -/
theorem oneDConstMetricLagrangian_def (M : ℝ) :
    oneDConstMetricLagrangian M = fun (da, _, _) ↦ (1 / 2 : ℝ) * M * da ^ 2 - M := by rfl

theorem oneDConstMetricLagrangian_apply (M da a t : ℝ) :
    oneDConstMetricLagrangian M (da, a, t) = 2⁻¹ * M * da ^ 2 - M := by
  simp [oneDConstMetricLagrangian_def]

/-- The 1D translational CCM Lagrangian reduces to `oneDConstMetricLagrangian M` with
`M = 2 * ∫ U(Φ₀) dx`. -/
theorem ccmLagrangian_translAnsatz {U Φ₀ : ℝ → ℝ} (hΦ₀ : Differentiable ℝ Φ₀)
    (hbog : IsBogomolnyi1D U Φ₀) (hU_int : Integrable (fun x : ℝ ↦ U (Φ₀ x))) (a da t : ℝ) :
    ccmLagrangian (moduliMetricTensor (translAnsatz Φ₀))
        (effectivePotential U (translAnsatz Φ₀)) ![a] ![da] =
      oneDConstMetricLagrangian (2 * ∫ x : ℝ, U (Φ₀ x)) (da, a, t) := by
  obtain ⟨hgV, hV⟩ :=
    moduliMetricTensor_translAnsatz_eq_effectivePotential hΦ₀ hbog hU_int ![a]
  have hg : moduliMetricTensor (translAnsatz Φ₀) ![a] 0 0 = 2 * ∫ x : ℝ, U (Φ₀ x) :=
    hgV.trans hV
  rw [ccmLagrangian_def, oneDConstMetricLagrangian_def, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero]
  rw [hg, hV]
  ring

/-- Euler–Lagrange operator `TauCeti.eulerLagrange1D` for `oneDConstMetricLagrangian M` equals
`M * a''(t)`. -/
theorem eulerLagrange1D_oneDConstMetricLagrangian (M : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    TauCeti.eulerLagrange1D (oneDConstMetricLagrangian M) a t = M * deriv (deriv a) t := by
  have hm_fun : TauCeti.lagrangianMomentum (oneDConstMetricLagrangian M) a =
      fun s ↦ M * deriv a s := by
    ext s
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    have hvel : HasDerivAt (fun w : ℝ ↦ oneDConstMetricLagrangian M (w, a s, s))
        (M * deriv a s) (deriv a s) := by
      have hpow : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * M * w ^ 2 - M)
          ((1 / 2 : ℝ) * M * (2 * deriv a s)) (deriv a s) := by
        simpa using (((hasDerivAt_pow 2 (deriv a s)).const_mul ((1 / 2 : ℝ) * M)).sub_const M)
      exact hpow.congr_deriv (by ring)
    exact hvel.deriv
  have hpos :
      TauCeti.lagrangianPosDeriv (oneDConstMetricLagrangian M) (deriv a t) (a t) t = 0 := by
    rw [TauCeti.lagrangianPosDeriv_def, oneDConstMetricLagrangian_def]
    simp
  rw [TauCeti.eulerLagrange1D_def, hm_fun, deriv_const_mul_field, hpos, sub_zero]

/-- Constant-velocity trajectory `a(t) = v * t + a₀` solves the 1D constant-metric CCM equation
of motion (line 130). -/
theorem eulerLagrange1D_oneDConstMetric_linear (M v a₀ t : ℝ) :
    TauCeti.eulerLagrange1D (oneDConstMetricLagrangian M) (fun s ↦ v * s + a₀) t = 0 := by
  rw [eulerLagrange1D_oneDConstMetricLagrangian]
  have hd1 : deriv (fun s : ℝ ↦ v * s + a₀) = fun _ ↦ v := by
    ext s
    have hd : HasDerivAt (fun r : ℝ ↦ v * r + a₀) v s := by
      simpa using ((hasDerivAt_id' s).const_mul v).add_const a₀
    exact hd.deriv
  rw [hd1, deriv_const', mul_zero]

/-- Converse characterization: for `M ≠ 0`, every `C²` solution of the constant-metric CCM
Euler–Lagrange equation has the constant-velocity affine form `a(t) = v * t + a₀`. -/
theorem eq_linear_of_eulerLagrange1D_oneDConstMetric_eq_zero {M : ℝ} (hM : M ≠ 0)
    {a : ℝ → ℝ} (ha : Differentiable ℝ a) (hda : Differentiable ℝ (deriv a))
    (hEL : ∀ t : ℝ, TauCeti.eulerLagrange1D (oneDConstMetricLagrangian M) a t = 0) :
    ∃ v a₀ : ℝ, ∀ t : ℝ, a t = v * t + a₀ := by
  have hdd : ∀ t : ℝ, deriv (deriv a) t = 0 := fun t ↦ by
    have ht := hEL t
    rw [eulerLagrange1D_oneDConstMetricLagrangian] at ht
    exact (mul_eq_zero.mp ht).resolve_left hM
  have hda_const : ∀ t : ℝ, deriv a t = deriv a 0 :=
    fun t ↦ is_const_of_deriv_eq_zero hda hdd t 0
  let v : ℝ := deriv a 0
  let a₀ : ℝ := a 0
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ a s - v * s) :=
    ha.sub (differentiable_id.const_mul v)
  have hdiff_deriv : ∀ t : ℝ, deriv (fun s : ℝ ↦ a s - v * s) t = 0 := fun t ↦ by
    have hv : HasDerivAt (fun s : ℝ ↦ v * s) v t := by
      simpa using (hasDerivAt_id' t).const_mul v
    have hd : HasDerivAt (fun s : ℝ ↦ a s - v * s) (deriv a t - v) t :=
      (ha t).hasDerivAt.fun_sub hv
    rw [hd.deriv, hda_const t]
    exact sub_self _
  refine ⟨v, a₀, fun t ↦ ?_⟩
  have hc := is_const_of_deriv_eq_zero hdiff hdiff_deriv t 0
  simp only [mul_zero, sub_zero] at hc
  linarith

end OneDTranslational

/-! ### 4. 2D Relativistic Scale-Deformed Moduli Space (Lines 130–131) -/

section TwoDRelativistic

/-- Two-dimensional scale-deformed soliton family `Φ_rel(x; a, b) = Φ₀(b * (x - a))`. -/
def relAnsatz (Φ₀ : ℝ → ℝ) (x : ℝ) (c : Fin 2 → ℝ) : ℝ :=
  Φ₀ (c 1 * (x - c 0))

/-- Definitional unfolding of `relAnsatz`. -/
theorem relAnsatz_def (Φ₀ : ℝ → ℝ) (x : ℝ) (c : Fin 2 → ℝ) :
    relAnsatz Φ₀ x c = Φ₀ (c 1 * (x - c 0)) := by rfl

theorem relAnsatz_apply (Φ₀ : ℝ → ℝ) (x : ℝ) (c : Fin 2 → ℝ) :
    relAnsatz Φ₀ x c = Φ₀ (c 1 * (x - c 0)) := by rfl

/-- Partial derivative with respect to `a`: `∂_a Φ_rel(x; a, b) = -b * Φ₀'(b * (x - a))`. -/
theorem coordPartial_relAnsatz_zero {Φ₀ : ℝ → ℝ} {x a b : ℝ}
    (hΦ₀ : DifferentiableAt ℝ Φ₀ (b * (x - a))) :
    coordPartial (relAnsatz Φ₀) x ![a, b] 0 = -b * deriv Φ₀ (b * (x - a)) := by
  have hfun : (fun s ↦ relAnsatz Φ₀ x (Function.update ![a, b] 0 s)) =
      fun s ↦ Φ₀ (b * (x - s)) := by
    ext s
    simp only [relAnsatz_def, Function.update_self, Function.update_of_ne,
      ne_eq, Fin.isValue, one_ne_zero, not_false_eq_true, Matrix.cons_val_one,
      Matrix.cons_val_zero]
  have hinner : HasDerivAt (fun s : ℝ ↦ b * (x - s)) (-b) a := by
    simpa using ((hasDerivAt_const a x).fun_sub (hasDerivAt_id' a)).const_mul b
  have hd : HasDerivAt (fun s : ℝ ↦ Φ₀ (b * (x - s))) (-b * deriv Φ₀ (b * (x - a))) a := by
    simpa [Function.comp_def] using (hΦ₀.hasDerivAt.comp a hinner).congr_deriv (by ring)
  rw [coordPartial_def, hfun, Matrix.cons_val_zero, hd.deriv]

/-- Partial derivative with respect to `b`: `∂_b Φ_rel(x; a, b) = (x - a) * Φ₀'(b * (x - a))`. -/
theorem coordPartial_relAnsatz_one {Φ₀ : ℝ → ℝ} {x a b : ℝ}
    (hΦ₀ : DifferentiableAt ℝ Φ₀ (b * (x - a))) :
    coordPartial (relAnsatz Φ₀) x ![a, b] 1 = (x - a) * deriv Φ₀ (b * (x - a)) := by
  have hfun : (fun s ↦ relAnsatz Φ₀ x (Function.update ![a, b] 1 s)) =
      fun s ↦ Φ₀ (s * (x - a)) := by
    ext s
    simp only [relAnsatz_def, Function.update_self, Function.update_of_ne,
      ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true, Matrix.cons_val_zero]
  have hinner : HasDerivAt (fun s : ℝ ↦ s * (x - a)) (x - a) b := by
    simpa using (hasDerivAt_id' b).mul_const (x - a)
  have hd : HasDerivAt (fun s : ℝ ↦ Φ₀ (s * (x - a))) ((x - a) * deriv Φ₀ (b * (x - a))) b := by
    simpa [Function.comp_def] using (hΦ₀.hasDerivAt.comp b hinner).congr_deriv (by ring)
  rw [coordPartial_def, hfun, Matrix.cons_val_one, Matrix.cons_val_zero, hd.deriv]

/-- Spatial derivative `∂_x Φ_rel(x; a, b) = b * Φ₀'(b * (x - a))`. -/
theorem deriv_space_relAnsatz {Φ₀ : ℝ → ℝ} {x a b : ℝ}
    (hΦ₀ : DifferentiableAt ℝ Φ₀ (b * (x - a))) :
    deriv (fun y ↦ relAnsatz Φ₀ y ![a, b]) x = b * deriv Φ₀ (b * (x - a)) := by
  have hfun : (fun y ↦ relAnsatz Φ₀ y ![a, b]) = fun y ↦ Φ₀ (b * (y - a)) := by
    ext y
    simp only [relAnsatz_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hinner : HasDerivAt (fun y : ℝ ↦ b * (y - a)) b x := by
    simpa using ((hasDerivAt_id' x).sub_const a).const_mul b
  have hd : HasDerivAt (fun y : ℝ ↦ Φ₀ (b * (y - a))) (b * deriv Φ₀ (b * (x - a))) x := by
    simpa [Function.comp_def] using (hΦ₀.hasDerivAt.comp x hinner).congr_deriv (by ring)
  rw [hfun, hd.deriv]

/-- Translation-position metric component `g_{aa}(a, b) = b * ∫ (Φ₀')^2 du` for `0 < b`. -/
theorem moduliMetricTensor_relAnsatz_zero_zero {Φ₀ : ℝ → ℝ} (hΦ₀ : Differentiable ℝ Φ₀)
    (hΦ₀_int : Integrable (fun u : ℝ ↦ deriv Φ₀ u ^ 2)) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    moduliMetricTensor (relAnsatz Φ₀) ![a, b] 0 0 = b * ∫ u : ℝ, deriv Φ₀ u ^ 2 := by
  rw [moduliMetricTensor_def]
  have hcongr : (fun x : ℝ ↦ coordPartial (relAnsatz Φ₀) x ![a, b] 0 *
      coordPartial (relAnsatz Φ₀) x ![a, b] 0) =
      fun x : ℝ ↦ b ^ 2 * deriv Φ₀ (b * (x - a)) ^ 2 := by
    ext x
    rw [coordPartial_relAnsatz_zero (hΦ₀ (b * (x - a)))]
    ring
  have hmul_int : Integrable (fun y : ℝ ↦ deriv Φ₀ (b * y) ^ 2) :=
    hΦ₀_int.comp_mul_left' hb.ne'
  rw [hcongr, integral_const_mul,
    integral_sub_right_eq_self_of_integrable hmul_int a,
    integral_comp_mul_left_of_integrable (fun u ↦ deriv Φ₀ u ^ 2) hb]
  have hbne : b ≠ 0 := hb.ne'
  field_simp

/-- Off-diagonal metric component `g_{ab}(a, b) = -(1 / b) * ∫ u * (Φ₀'(u))^2 du` for `0 < b`. -/
theorem moduliMetricTensor_relAnsatz_zero_one {Φ₀ : ℝ → ℝ} (hΦ₀ : Differentiable ℝ Φ₀)
    (hI₁ : Integrable (fun u : ℝ ↦ u * deriv Φ₀ u ^ 2)) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    moduliMetricTensor (relAnsatz Φ₀) ![a, b] 0 1 = -(1 / b) * ∫ u : ℝ, u * deriv Φ₀ u ^ 2 := by
  rw [moduliMetricTensor_def]
  have hcongr : (fun x : ℝ ↦ coordPartial (relAnsatz Φ₀) x ![a, b] 0 *
      coordPartial (relAnsatz Φ₀) x ![a, b] 1) =
      fun x : ℝ ↦ -((b * (x - a)) * deriv Φ₀ (b * (x - a)) ^ 2) := by
    ext x
    rw [coordPartial_relAnsatz_zero (hΦ₀ (b * (x - a))),
      coordPartial_relAnsatz_one (hΦ₀ (b * (x - a)))]
    ring
  have hmul_int : Integrable (fun y : ℝ ↦ (b * y) * deriv Φ₀ (b * y) ^ 2) :=
    hI₁.comp_mul_left' hb.ne'
  rw [hcongr, integral_neg,
    integral_sub_right_eq_self_of_integrable hmul_int a,
    integral_comp_mul_left_of_integrable (fun u ↦ u * deriv Φ₀ u ^ 2) hb]
  ring

/-- Vanishing of `g_{ab}` when `(Φ₀')^2` is even (so the metric is diagonal with only `g_{aa}` and
`g_{bb}`). -/
theorem moduliMetricTensor_relAnsatz_zero_one_eq_zero_of_even {Φ₀ : ℝ → ℝ}
    (hΦ₀ : Differentiable ℝ Φ₀) (hI₁ : Integrable (fun u : ℝ ↦ u * deriv Φ₀ u ^ 2))
    (heven : ∀ u : ℝ, deriv Φ₀ (-u) ^ 2 = deriv Φ₀ u ^ 2)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    moduliMetricTensor (relAnsatz Φ₀) ![a, b] 0 1 = 0 := by
  rw [moduliMetricTensor_relAnsatz_zero_one hΦ₀ hI₁ a hb]
  have hodd : ∫ u : ℝ, u * deriv Φ₀ u ^ 2 = 0 := by
    have hneg : (∫ u : ℝ, (-u) * deriv Φ₀ (-u) ^ 2) = ∫ u : ℝ, u * deriv Φ₀ u ^ 2 :=
      integral_neg_eq_self_of_integrable hI₁
    have heq : (fun u : ℝ ↦ (-u) * deriv Φ₀ (-u) ^ 2) = fun u : ℝ ↦ -(u * deriv Φ₀ u ^ 2) := by
      ext u
      rw [heven u]
      ring
    rw [heq, integral_neg] at hneg
    linarith
  rw [hodd, mul_zero]

/-- Scale-coordinate metric component `g_{bb}(a, b) = b^(-3) * ∫ u^2 * (Φ₀'(u))^2 du` for
`0 < b`. -/
theorem moduliMetricTensor_relAnsatz_one_one {Φ₀ : ℝ → ℝ} (hΦ₀ : Differentiable ℝ Φ₀)
    (hI₂ : Integrable (fun u : ℝ ↦ u ^ 2 * deriv Φ₀ u ^ 2))
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    moduliMetricTensor (relAnsatz Φ₀) ![a, b] 1 1 =
      b ^ (-3 : ℤ) * ∫ u : ℝ, u ^ 2 * deriv Φ₀ u ^ 2 := by
  have hbne : b ≠ 0 := hb.ne'
  rw [moduliMetricTensor_def]
  have hcongr : (fun x : ℝ ↦ coordPartial (relAnsatz Φ₀) x ![a, b] 1 *
      coordPartial (relAnsatz Φ₀) x ![a, b] 1) =
      fun x : ℝ ↦ b ^ (-2 : ℤ) * ((b * (x - a)) ^ 2 * deriv Φ₀ (b * (x - a)) ^ 2) := by
    ext x
    rw [coordPartial_relAnsatz_one (hΦ₀ (b * (x - a)))]
    field_simp
  have hmul_int : Integrable (fun y : ℝ ↦ (b * y) ^ 2 * deriv Φ₀ (b * y) ^ 2) :=
    hI₂.comp_mul_left' hbne
  rw [hcongr, integral_const_mul,
    integral_sub_right_eq_self_of_integrable hmul_int a,
    integral_comp_mul_left_of_integrable (fun u ↦ u ^ 2 * deriv Φ₀ u ^ 2) hb]
  rw [show b ^ (-2 : ℤ) * (b⁻¹ * ∫ u : ℝ, u ^ 2 * deriv Φ₀ u ^ 2) =
      (b ^ (-2 : ℤ) * b ^ (-1 : ℤ)) * ∫ u : ℝ, u ^ 2 * deriv Φ₀ u ^ 2 by
    rw [zpow_neg_one]; ring, ← zpow_add₀ hbne]
  norm_num

/-- Effective potential of the 2D scale-deformed Bogomol'nyi family for `0 < b`:
`V_rel(a, b) = (M / 2) * (b + b⁻¹)` where `M = 2 * ∫ U(Φ₀) du`. -/
theorem effectivePotential_relAnsatz {U Φ₀ : ℝ → ℝ} (hΦ₀ : Differentiable ℝ Φ₀)
    (hbog : IsBogomolnyi1D U Φ₀) (hU : Integrable (fun u : ℝ ↦ U (Φ₀ u)))
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    effectivePotential U (relAnsatz Φ₀) ![a, b] =
      ((2 * ∫ u : ℝ, U (Φ₀ u)) / 2) * (b + b⁻¹) := by
  have hbne : b ≠ 0 := hb.ne'
  have hU_mul : Integrable (fun y : ℝ ↦ U (Φ₀ (b * y))) := hU.comp_mul_left' hbne
  have hU_comp : Integrable (fun x : ℝ ↦ U (Φ₀ (b * (x - a)))) := hU_mul.comp_sub_right a
  have hkin_eq :
      (fun x : ℝ ↦ (1 / 2 : ℝ) * deriv (fun y ↦ relAnsatz Φ₀ y ![a, b]) x ^ 2) =
        fun x : ℝ ↦ b ^ 2 * U (Φ₀ (b * (x - a))) := by
    ext x
    rw [deriv_space_relAnsatz (hΦ₀ (b * (x - a)))]
    have hbog_x := hbog (b * (x - a))
    nlinarith
  have hpot_eq : (fun x : ℝ ↦ U (relAnsatz Φ₀ x ![a, b])) =
      fun x : ℝ ↦ U (Φ₀ (b * (x - a))) := by
    ext x
    simp only [relAnsatz_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [effectivePotential_def,
    integral_add (hkin_eq ▸ hU_comp.const_mul (b ^ 2)) (hpot_eq ▸ hU_comp),
    hkin_eq, hpot_eq, integral_const_mul,
    integral_sub_right_eq_self_of_integrable hU_mul a,
    integral_comp_mul_left_of_integrable (fun u ↦ U (Φ₀ u)) hb]
  field_simp

/-- At `b = 1`, `V_rel(a, 1) = M = 2 * ∫ U(Φ₀) du`. -/
theorem effectivePotential_relAnsatz_one {U Φ₀ : ℝ → ℝ} (hΦ₀ : Differentiable ℝ Φ₀)
    (hbog : IsBogomolnyi1D U Φ₀) (hU : Integrable (fun u : ℝ ↦ U (Φ₀ u))) (a : ℝ) :
    effectivePotential U (relAnsatz Φ₀) ![a, 1] = 2 * ∫ u : ℝ, U (Φ₀ u) := by
  rw [effectivePotential_relAnsatz hΦ₀ hbog hU a zero_lt_one]
  ring

/-- Strict increase of the effective potential away from `b = 1` (line 130): for `0 < b`, `b ≠ 1`,
and positive soliton mass `0 < 2 * ∫ U(Φ₀) du`, `V_rel(a, 1) < V_rel(a, b)`. -/
theorem effectivePotential_relAnsatz_gt_of_ne_one {U Φ₀ : ℝ → ℝ} (hΦ₀ : Differentiable ℝ Φ₀)
    (hbog : IsBogomolnyi1D U Φ₀) (hM : 0 < 2 * ∫ u : ℝ, U (Φ₀ u))
    (a : ℝ) {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) :
    effectivePotential U (relAnsatz Φ₀) ![a, 1] <
      effectivePotential U (relAnsatz Φ₀) ![a, b] := by
  have hU : Integrable (fun u : ℝ ↦ U (Φ₀ u)) :=
    Integrable.of_integral_ne_zero (by linarith)
  rw [effectivePotential_relAnsatz_one hΦ₀ hbog hU a,
    effectivePotential_relAnsatz hΦ₀ hbog hU a hb]
  have hbsub : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hdiff : ((2 * ∫ u : ℝ, U (Φ₀ u)) / 2) * (b + b⁻¹) - 2 * ∫ u : ℝ, U (Φ₀ u) =
      ((2 * ∫ u : ℝ, U (Φ₀ u)) / 2) * ((b - 1) ^ 2 / b) := by
    field_simp
    ring
  have hpos : 0 < ((2 * ∫ u : ℝ, U (Φ₀ u)) / 2) * ((b - 1) ^ 2 / b) := by
    have hsq : 0 < (b - 1) ^ 2 := sq_pos_of_ne_zero hbsub
    positivity
  linarith

/-- Closed-form 2D relativistic CCM Lagrangian with parameters `(M, I₁, I₂)` where
`I₁ = ∫ u * (Φ₀'(u))^2 du` and `I₂ = ∫ u^2 * (Φ₀'(u))^2 du`. -/
noncomputable def relCCMLagrangian (M I₁ I₂ : ℝ) (c dc : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (c 1 * M) * dc 0 ^ 2 - (I₁ / c 1) * dc 0 * dc 1 +
    (1 / 2 : ℝ) * (I₂ * c 1 ^ (-3 : ℤ)) * dc 1 ^ 2 - (M / 2) * (c 1 + (c 1)⁻¹)

/-- Definitional unfolding of `relCCMLagrangian`. -/
theorem relCCMLagrangian_def (M I₁ I₂ : ℝ) (c dc : Fin 2 → ℝ) :
    relCCMLagrangian M I₁ I₂ c dc =
      (1 / 2 : ℝ) * (c 1 * M) * dc 0 ^ 2 - (I₁ / c 1) * dc 0 * dc 1 +
        (1 / 2 : ℝ) * (I₂ * c 1 ^ (-3 : ℤ)) * dc 1 ^ 2 - (M / 2) * (c 1 + (c 1)⁻¹) := by rfl

theorem relCCMLagrangian_apply (M I₁ I₂ : ℝ) (c dc : Fin 2 → ℝ) :
    relCCMLagrangian M I₁ I₂ c dc =
      2⁻¹ * (c 1 * M) * dc 0 ^ 2 - I₁ / c 1 * dc 0 * dc 1 +
        2⁻¹ * (I₂ * (c 1 ^ 3)⁻¹) * dc 1 ^ 2 - M / 2 * (c 1 + (c 1)⁻¹) := by
  simp [relCCMLagrangian_def]

/-- Equivalence between `ccmLagrangian` of `relAnsatz Φ₀` and `relCCMLagrangian` on the positive
scale domain `0 < c 1`. -/
theorem ccmLagrangian_relAnsatz_eq {U Φ₀ : ℝ → ℝ} (hΦ₀ : Differentiable ℝ Φ₀)
    (hbog : IsBogomolnyi1D U Φ₀) (hU : Integrable (fun u : ℝ ↦ U (Φ₀ u)))
    (hI₁ : Integrable (fun u : ℝ ↦ u * deriv Φ₀ u ^ 2))
    (hI₂ : Integrable (fun u : ℝ ↦ u ^ 2 * deriv Φ₀ u ^ 2))
    {c dc : Fin 2 → ℝ} (hc1 : 0 < c 1) :
    ccmLagrangian (moduliMetricTensor (relAnsatz Φ₀)) (effectivePotential U (relAnsatz Φ₀)) c dc =
      relCCMLagrangian (2 * ∫ u : ℝ, U (Φ₀ u)) (∫ u : ℝ, u * deriv Φ₀ u ^ 2)
        (∫ u : ℝ, u ^ 2 * deriv Φ₀ u ^ 2) c dc := by
  have hc : c = ![c 0, c 1] := by
    ext i
    fin_cases i <;> rfl
  have hcongr : (fun u : ℝ ↦ deriv Φ₀ u ^ 2) = fun u : ℝ ↦ 2 * U (Φ₀ u) := by
    ext u
    linarith [hbog u]
  have hM : ∫ u : ℝ, deriv Φ₀ u ^ 2 = 2 * ∫ u : ℝ, U (Φ₀ u) := by
    rw [hcongr, integral_const_mul]
  have hΦ₀_int : Integrable (fun u : ℝ ↦ deriv Φ₀ u ^ 2) := by
    rw [hcongr]
    exact hU.const_mul 2
  rw [hc, ccmLagrangian_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hg00 := moduliMetricTensor_relAnsatz_zero_zero hΦ₀ hΦ₀_int (c 0) hc1
  have hg01 := moduliMetricTensor_relAnsatz_zero_one hΦ₀ hI₁ (c 0) hc1
  have hg10 := (moduliMetricTensor_symm (relAnsatz Φ₀) ![c 0, c 1] 1 0).trans hg01
  have hg11 := moduliMetricTensor_relAnsatz_one_one hΦ₀ hI₂ (c 0) hc1
  have hV := effectivePotential_relAnsatz hΦ₀ hbog hU (c 0) hc1
  rw [hg00, hg01, hg10, hg11, hV, hM, relCCMLagrangian_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma lorentzFactor_pos {v : ℝ} (hv : |v| < 1) :
    0 < 1 / Real.sqrt (1 - v ^ 2) := by
  have hv' := abs_lt.mp hv
  have hvsq : v ^ 2 < 1 := by nlinarith
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hvsq))

private lemma lorentzFactor_inv_sq {v : ℝ} (hv : |v| < 1) :
    1 - (1 / Real.sqrt (1 - v ^ 2)) ^ (-2 : ℤ) = v ^ 2 := by
  have hv' := abs_lt.mp hv
  have hvsq : 0 < 1 - v ^ 2 := by nlinarith
  rw [zpow_neg, zpow_two, one_div, ← mul_inv, Real.mul_self_sqrt hvsq.le, inv_inv]
  ring

/-- Relativistic Lorentz-boost solution theorem for `relCCMLagrangian` (line 130–131): for
subluminal velocity `|v| < 1`, constant `b₀ = 1 / √(1 - v^2)` and linear `a(t) = v * t + a₀`
annihilate both 1D Euler–Lagrange operators `TauCeti.eulerLagrange1D`. -/
theorem eulerLagrange1D_relCCMLagrangian_boost (M I₁ I₂ a₀ : ℝ) {v : ℝ} (hv : |v| < 1)
    (t : ℝ) :
    let b₀ : ℝ := 1 / Real.sqrt (1 - v ^ 2)
    let a : ℝ → ℝ := fun s ↦ v * s + a₀
    let b : ℝ → ℝ := fun _ ↦ b₀
    TauCeti.eulerLagrange1D
        (fun (da, a', s) ↦ relCCMLagrangian M I₁ I₂ ![a', b s] ![da, deriv b s]) a t = 0 ∧
      TauCeti.eulerLagrange1D
        (fun (db, b', s) ↦ relCCMLagrangian M I₁ I₂ ![a s, b'] ![deriv a s, db]) b t = 0 := by
  intro b₀ a b
  have hbpos : 0 < b₀ := lorentzFactor_pos hv
  have hbne : b₀ ≠ 0 := hbpos.ne'
  have hda : ∀ s : ℝ, deriv a s = v := fun s ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ v * r + a₀) v s := by
      simpa using ((hasDerivAt_id' s).const_mul v).add_const a₀
    exact hd.deriv
  have hdb : ∀ s : ℝ, deriv b s = 0 := fun s ↦ deriv_const s b₀
  refine ⟨?_, ?_⟩
  · have hm_a : TauCeti.lagrangianMomentum
        (fun (da, a', s) ↦ relCCMLagrangian M I₁ I₂ ![a', b s] ![da, deriv b s]) a =
        fun _ ↦ b₀ * M * v := by
      ext s
      rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
      have hfun : (fun w : ℝ ↦ relCCMLagrangian M I₁ I₂ ![a s, b s] ![w, deriv b s]) =
          fun w : ℝ ↦ (1 / 2 : ℝ) * (b₀ * M) * w ^ 2 - (M / 2) * (b₀ + b₀⁻¹) := by
        ext w
        simp only [relCCMLagrangian_def, b, hdb s, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hfun]
      have hd : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * (b₀ * M) * w ^ 2 - (M / 2) * (b₀ + b₀⁻¹))
          (b₀ * M * deriv a s) (deriv a s) := by
        have h := ((hasDerivAt_pow 2 (deriv a s)).const_mul ((1 / 2 : ℝ) * (b₀ * M))).sub_const
          ((M / 2) * (b₀ + b₀⁻¹))
        exact h.congr_deriv (by ring)
      rw [hd.deriv, hda s]
    have hpos_a : TauCeti.lagrangianPosDeriv
        (fun (da, a', s) ↦ relCCMLagrangian M I₁ I₂ ![a', b s] ![da, deriv b s])
        (deriv a t) (a t) t = 0 := by
      rw [TauCeti.lagrangianPosDeriv_def]
      have hfun : (fun q : ℝ ↦ relCCMLagrangian M I₁ I₂ ![q, b t] ![deriv a t, deriv b t]) =
          fun _ ↦ relCCMLagrangian M I₁ I₂ ![0, b t] ![deriv a t, deriv b t] := by
        ext q
        simp only [relCCMLagrangian_def, Matrix.cons_val_one]
      rw [hfun, deriv_const']
    rw [TauCeti.eulerLagrange1D_def, hm_a, deriv_const', hpos_a, sub_zero]
  · have hm_b : TauCeti.lagrangianMomentum
        (fun (db, b', s) ↦ relCCMLagrangian M I₁ I₂ ![a s, b'] ![deriv a s, db]) b =
        fun _ ↦ -(I₁ / b₀) * v := by
      ext s
      rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
      have hfun : (fun w : ℝ ↦ relCCMLagrangian M I₁ I₂ ![a s, b s] ![deriv a s, w]) =
          fun w : ℝ ↦ (1 / 2 : ℝ) * (I₂ * b₀ ^ (-3 : ℤ)) * w ^ 2 - (I₁ / b₀) * v * w +
            ((1 / 2 : ℝ) * (b₀ * M) * v ^ 2 - (M / 2) * (b₀ + b₀⁻¹)) := by
        ext w
        simp only [relCCMLagrangian_def, b, hda s, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hfun]
      have hd : HasDerivAt
          (fun w : ℝ ↦ (1 / 2 : ℝ) * (I₂ * b₀ ^ (-3 : ℤ)) * w ^ 2 - (I₁ / b₀) * v * w +
            ((1 / 2 : ℝ) * (b₀ * M) * v ^ 2 - (M / 2) * (b₀ + b₀⁻¹)))
          (I₂ * b₀ ^ (-3 : ℤ) * deriv b s - (I₁ / b₀) * v) (deriv b s) := by
        have h1 := ((hasDerivAt_pow 2 (deriv b s)).const_mul ((1 / 2 : ℝ) * (I₂ * b₀ ^ (-3 : ℤ))))
        have h2 := ((hasDerivAt_id' (deriv b s)).const_mul ((I₁ / b₀) * v))
        exact ((h1.fun_sub h2).add_const _).congr_deriv (by ring)
      rw [hd.deriv, hdb s, mul_zero, zero_sub]
      ring
    have hpos_b : TauCeti.lagrangianPosDeriv
        (fun (db, b', s) ↦ relCCMLagrangian M I₁ I₂ ![a s, b'] ![deriv a s, db])
        (deriv b t) (b t) t = 0 := by
      rw [TauCeti.lagrangianPosDeriv_def]
      have hfun : (fun q : ℝ ↦ relCCMLagrangian M I₁ I₂ ![a t, q] ![deriv a t, deriv b t]) =
          fun q : ℝ ↦ (1 / 2 : ℝ) * (q * M) * v ^ 2 - (M / 2) * (q + q⁻¹) := by
        ext q
        simp only [relCCMLagrangian_def, hda t, hdb t, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hfun]
      have hq1 : HasDerivAt (fun q : ℝ ↦ (1 / 2 : ℝ) * (q * M) * v ^ 2)
          ((M / 2) * v ^ 2) b₀ := by
        have h := ((hasDerivAt_id' b₀).mul_const M).const_mul ((1 / 2 : ℝ) * v ^ 2)
        have hfun2 : (fun q : ℝ ↦ (1 / 2 : ℝ) * v ^ 2 * (q * M)) =
            fun q : ℝ ↦ (1 / 2 : ℝ) * (q * M) * v ^ 2 := by
          ext q
          ring
        rw [hfun2] at h
        exact h.congr_deriv (by ring)
      have hq2 : HasDerivAt (fun q : ℝ ↦ (M / 2) * (q + q⁻¹))
          ((M / 2) * (1 - b₀ ^ (-2 : ℤ))) b₀ := by
        have h := ((hasDerivAt_id' b₀).fun_add (hasDerivAt_inv hbne)).const_mul (M / 2)
        refine h.congr_deriv ?_
        rw [zpow_neg, zpow_two]
        ring
      have hd := (hq1.fun_sub hq2).congr_deriv (by
        have hinv := lorentzFactor_inv_sq hv
        change (M / 2) * v ^ 2 - (M / 2) * (1 - b₀ ^ (-2 : ℤ)) = 0
        rw [hinv]
        ring)
      simpa [b] using hd.deriv
    rw [TauCeti.eulerLagrange1D_def, hm_b, deriv_const', hpos_b, sub_zero]

/-- Full 2D relativistic Lorentz-boost theorem directly for the integral collective-coordinate
Lagrangian of `relAnsatz Φ₀` (connecting `scalarLagrangian`, `moduliMetricTensor`,
`effectivePotential`, and `TauCeti.eulerLagrange1D`). -/
theorem eulerLagrange1D_relAnsatz_boost {U Φ₀ : ℝ → ℝ} (hΦ₀ : Differentiable ℝ Φ₀)
    (hbog : IsBogomolnyi1D U Φ₀) (hU : Integrable (fun u : ℝ ↦ U (Φ₀ u)))
    (hI₁ : Integrable (fun u : ℝ ↦ u * deriv Φ₀ u ^ 2))
    (hI₂ : Integrable (fun u : ℝ ↦ u ^ 2 * deriv Φ₀ u ^ 2))
    (a₀ : ℝ) {v : ℝ} (hv : |v| < 1) (t : ℝ) :
    let b₀ : ℝ := 1 / Real.sqrt (1 - v ^ 2)
    let a : ℝ → ℝ := fun s ↦ v * s + a₀
    let b : ℝ → ℝ := fun _ ↦ b₀
    let L := ccmLagrangian (moduliMetricTensor (relAnsatz Φ₀))
      (effectivePotential U (relAnsatz Φ₀))
    TauCeti.eulerLagrange1D (fun (da, a', s) ↦ L ![a', b s] ![da, deriv b s]) a t = 0 ∧
      TauCeti.eulerLagrange1D (fun (db, b', s) ↦ L ![a s, b'] ![deriv a s, db]) b t = 0 := by
  intro b₀ a b L
  let M : ℝ := 2 * ∫ u : ℝ, U (Φ₀ u)
  let I₁ : ℝ := ∫ u : ℝ, u * deriv Φ₀ u ^ 2
  let I₂ : ℝ := ∫ u : ℝ, u ^ 2 * deriv Φ₀ u ^ 2
  have hbpos : 0 < b₀ := lorentzFactor_pos hv
  have hEL := eulerLagrange1D_relCCMLagrangian_boost M I₁ I₂ a₀ hv t
  refine ⟨?_, ?_⟩
  · have heq : (fun (da, a', s) ↦ L ![a', b s] ![da, deriv b s]) =
        fun (da, a', s) ↦ relCCMLagrangian M I₁ I₂ ![a', b s] ![da, deriv b s] := by
      ext ⟨da, a', s⟩
      exact ccmLagrangian_relAnsatz_eq hΦ₀ hbog hU hI₁ hI₂ (c := ![a', b s]) hbpos
    rw [heq]
    exact hEL.1
  · have hev : (fun (db, b', s) ↦ L ![a s, b'] ![deriv a s, db]) =ᶠ[𝓝 (deriv b t, b t, t)]
        fun (db, b', s) ↦ relCCMLagrangian M I₁ I₂ ![a s, b'] ![deriv a s, db] := by
      have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
        isOpen_Ioi.preimage (continuous_fst.comp continuous_snd)
      filter_upwards [hopen.mem_nhds hbpos] with ⟨db, b', s⟩ hb'
      exact ccmLagrangian_relAnsatz_eq hΦ₀ hbog hU hI₁ hI₂ (c := ![a s, b']) hb'
    have hcb : ContinuousAt b t := continuousAt_const
    have hcdb : ContinuousAt (deriv b) t := by
      have hconst : deriv b = fun _ ↦ 0 := funext fun s ↦ deriv_const s b₀
      rw [hconst]
      exact continuousAt_const
    rw [TauCeti.eulerLagrange1D_congr_of_eventuallyEq hev EventuallyEq.rfl hcb hcdb]
    exact hEL.2

/-- The boost trajectory `a(t) = v * t + a₀`, `b = 1 / √(1 - v^2)` produces the Lorentz-boosted
kink profile `Φ₀((x - v * t - a₀) / √(1 - v^2))` (line 131). -/
theorem relAnsatz_boost_eq (Φ₀ : ℝ → ℝ) (x a₀ v t : ℝ) :
    relAnsatz Φ₀ x ![v * t + a₀, 1 / Real.sqrt (1 - v ^ 2)] =
      Φ₀ ((x - (v * t + a₀)) / Real.sqrt (1 - v ^ 2)) := by
  rw [relAnsatz_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_div]
  ring_nf

/-- Joint non-vacuity witness on the genuine two-vacuum `sG²` kink: verifies `HasTwoVacua`,
Bogomol'nyi satisfaction, integrability of all 2D metric and potential integrands (satisfying the
hypotheses of `scalarLagrangian_comp_ccm`), vanishing off-diagonal metric `g_{ab} = 0`, positive
soliton mass `2π`, strict energy increase for `b ≠ 1`, and the relativistic Lorentz-boost CCM
solution. -/
theorem nonvacuity_sG2_collectiveCoordinates (a₀ : ℝ) {v b : ℝ} (hv : |v| < 1)
    (hb : 0 < b) (hb1 : b ≠ 1) (t : ℝ) :
    HasTwoVacua sG2Potential ∧
      IsBogomolnyi1D sG2Potential sG2Kink ∧
      (∀ i j : Fin 2, Integrable (fun x : ℝ ↦
        coordPartial (relAnsatz sG2Kink) x ![a₀, b] i *
          coordPartial (relAnsatz sG2Kink) x ![a₀, b] j)) ∧
      Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * deriv (fun y ↦ relAnsatz sG2Kink y ![a₀, b]) x ^ 2 +
        sG2Potential (relAnsatz sG2Kink x ![a₀, b])) ∧
      moduliMetricTensor (relAnsatz sG2Kink) ![a₀, b] 0 1 = 0 ∧
      effectivePotential sG2Potential (relAnsatz sG2Kink) ![a₀, 1] = 2 * Real.pi ∧
      effectivePotential sG2Potential (relAnsatz sG2Kink) ![a₀, 1] <
        effectivePotential sG2Potential (relAnsatz sG2Kink) ![a₀, b] ∧
      TauCeti.eulerLagrange1D
        (fun (da, a', s) ↦ ccmLagrangian (moduliMetricTensor (relAnsatz sG2Kink))
          (effectivePotential sG2Potential (relAnsatz sG2Kink))
          ![a', 1 / Real.sqrt (1 - v ^ 2)]
          ![da, deriv (fun _ : ℝ ↦ 1 / Real.sqrt (1 - v ^ 2)) s])
        (fun s ↦ v * s + a₀) t = 0 ∧
      TauCeti.eulerLagrange1D
        (fun (db, b', s) ↦ ccmLagrangian (moduliMetricTensor (relAnsatz sG2Kink))
          (effectivePotential sG2Potential (relAnsatz sG2Kink))
          ![v * s + a₀, b']
          ![deriv (fun r ↦ v * r + a₀) s, db])
        (fun _ ↦ 1 / Real.sqrt (1 - v ^ 2)) t = 0 := by
  have hderiv_kink : ∀ u : ℝ, deriv sG2Kink u = 2 / (1 + u ^ 2) :=
    fun u ↦ (hasDerivAt_sG2Kink u).deriv
  have heven : ∀ u : ℝ, deriv sG2Kink (-u) ^ 2 = deriv sG2Kink u ^ 2 := fun u ↦ by
    rw [hderiv_kink (-u), hderiv_kink u]
    ring
  have hint0 : Integrable (fun u : ℝ ↦ deriv sG2Kink u ^ 2) := by
    have hrew : (fun u : ℝ ↦ deriv sG2Kink u ^ 2) = fun u : ℝ ↦ 2 * sG2Potential (sG2Kink u) := by
      ext u
      linarith [isBogomolnyi1D_sG2Kink u]
    rw [hrew]
    exact integrable_sG2Potential_kink.const_mul 2
  have hint1 : Integrable (fun u : ℝ ↦ u * deriv sG2Kink u ^ 2) := by
    refine (integrable_inv_one_add_sq.const_mul 2).mono'
      (Measurable.aestronglyMeasurable (by
        simp_rw [hderiv_kink]
        fun_prop)) (Eventually.of_forall fun u ↦ ?_)
    rw [hderiv_kink u, Real.norm_eq_abs, abs_mul, abs_sq]
    have hpos : 0 < 1 + u ^ 2 := by positivity
    have h2u : 2 * |u| ≤ 1 + u ^ 2 := by
      nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
    calc
      |u| * (2 / (1 + u ^ 2)) ^ 2 = 2 * ((2 * |u|) / (1 + u ^ 2) ^ 2) := by
        field_simp
      _ ≤ 2 * ((1 + u ^ 2) / (1 + u ^ 2) ^ 2) := by gcongr
      _ = 2 * (1 + u ^ 2)⁻¹ := by field_simp
  have hint2 : Integrable (fun u : ℝ ↦ u ^ 2 * deriv sG2Kink u ^ 2) := by
    refine (integrable_inv_one_add_sq.const_mul 4).mono'
      (Measurable.aestronglyMeasurable (by
        simp_rw [hderiv_kink]
        fun_prop)) (Eventually.of_forall fun u ↦ ?_)
    rw [hderiv_kink u, Real.norm_of_nonneg (by positivity)]
    have hpos : 0 < 1 + u ^ 2 := by positivity
    calc
      u ^ 2 * (2 / (1 + u ^ 2)) ^ 2 = 4 * (u ^ 2 / (1 + u ^ 2) ^ 2) := by
        field_simp
        norm_num
      _ ≤ 4 * ((1 + u ^ 2) / (1 + u ^ 2) ^ 2) := by
        gcongr
        linarith
      _ = 4 * (1 + u ^ 2)⁻¹ := by field_simp
  have hM : 0 < 2 * ∫ u : ℝ, sG2Potential (sG2Kink u) := by
    rw [integral_sG2Potential_kink]
    positivity
  have hEL := eulerLagrange1D_relAnsatz_boost differentiable_sG2Kink
    isBogomolnyi1D_sG2Kink integrable_sG2Potential_kink hint1 hint2 a₀ hv t
  refine ⟨hasTwoVacua_sG2Potential, isBogomolnyi1D_sG2Kink, ?_, ?_, ?_, ?_, ?_, hEL.1, hEL.2⟩
  · intro i j
    have hcomp_add : ∀ {f : ℝ → ℝ}, Integrable f →
        Integrable (fun x : ℝ ↦ f (b * (x - a₀))) := fun {f} hf ↦ by
      have h1 : Integrable (fun y : ℝ ↦ f (b * y)) := hf.comp_mul_left' hb.ne'
      simpa [sub_eq_add_neg] using h1.comp_sub_right a₀
    fin_cases i <;> fin_cases j <;> dsimp
    · have hrew : (fun x : ℝ ↦ coordPartial (relAnsatz sG2Kink) x ![a₀, b] 0 *
          coordPartial (relAnsatz sG2Kink) x ![a₀, b] 0) =
          fun x : ℝ ↦ b ^ 2 * deriv sG2Kink (b * (x - a₀)) ^ 2 := by
        ext x
        rw [coordPartial_relAnsatz_zero (differentiable_sG2Kink (b * (x - a₀)))]
        ring
      rw [hrew]
      exact (hcomp_add hint0).const_mul (b ^ 2)
    · have hrew : (fun x : ℝ ↦ coordPartial (relAnsatz sG2Kink) x ![a₀, b] 0 *
          coordPartial (relAnsatz sG2Kink) x ![a₀, b] 1) =
          fun x : ℝ ↦ -(b * (x - a₀) * deriv sG2Kink (b * (x - a₀)) ^ 2) := by
        ext x
        rw [coordPartial_relAnsatz_zero (differentiable_sG2Kink (b * (x - a₀))),
          coordPartial_relAnsatz_one (differentiable_sG2Kink (b * (x - a₀)))]
        ring
      rw [hrew]
      exact (hcomp_add hint1).neg
    · have hrew : (fun x : ℝ ↦ coordPartial (relAnsatz sG2Kink) x ![a₀, b] 1 *
          coordPartial (relAnsatz sG2Kink) x ![a₀, b] 0) =
          fun x : ℝ ↦ -(b * (x - a₀) * deriv sG2Kink (b * (x - a₀)) ^ 2) := by
        ext x
        rw [coordPartial_relAnsatz_zero (differentiable_sG2Kink (b * (x - a₀))),
          coordPartial_relAnsatz_one (differentiable_sG2Kink (b * (x - a₀)))]
        ring
      rw [hrew]
      exact (hcomp_add hint1).neg
    · have hrew : (fun x : ℝ ↦ coordPartial (relAnsatz sG2Kink) x ![a₀, b] 1 *
          coordPartial (relAnsatz sG2Kink) x ![a₀, b] 1) =
          fun x : ℝ ↦ b ^ (-2 : ℤ) *
            ((b * (x - a₀)) ^ 2 * deriv sG2Kink (b * (x - a₀)) ^ 2) := by
        ext x
        rw [coordPartial_relAnsatz_one (differentiable_sG2Kink (b * (x - a₀)))]
        have hbne : b ≠ 0 := hb.ne'
        field_simp
      rw [hrew]
      exact (hcomp_add hint2).const_mul (b ^ (-2 : ℤ))
  · have hrew : (fun x : ℝ ↦ (1 / 2 : ℝ) * deriv (fun y ↦ relAnsatz sG2Kink y ![a₀, b]) x ^ 2 +
        sG2Potential (relAnsatz sG2Kink x ![a₀, b])) =
        fun x : ℝ ↦ (b ^ 2 + 1) * sG2Potential (sG2Kink (b * (x - a₀))) := by
      ext x
      rw [deriv_space_relAnsatz (differentiable_sG2Kink (b * (x - a₀))), relAnsatz_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hU := isBogomolnyi1D_sG2Kink (b * (x - a₀))
      nlinarith
    rw [hrew]
    have h1 : Integrable (fun y : ℝ ↦ sG2Potential (sG2Kink (b * y))) :=
      integrable_sG2Potential_kink.comp_mul_left' hb.ne'
    simpa [sub_eq_add_neg] using (h1.comp_sub_right a₀).const_mul (b ^ 2 + 1)
  · exact moduliMetricTensor_relAnsatz_zero_one_eq_zero_of_even differentiable_sG2Kink hint1 heven
      a₀ hb
  · rw [effectivePotential_relAnsatz_one differentiable_sG2Kink isBogomolnyi1D_sG2Kink
        integrable_sG2Potential_kink a₀,
      integral_sG2Potential_kink]
  · exact effectivePotential_relAnsatz_gt_of_ne_one differentiable_sG2Kink isBogomolnyi1D_sG2Kink
      hM a₀ hb hb1

end TwoDRelativistic

end Papers.arxiv_2210_09068
