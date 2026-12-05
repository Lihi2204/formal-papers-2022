module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "Analytic
   solution and Noether symmetries for the hyperbolic inflationary model in the Jordan frame",
   arXiv:2206.03302 (v1), https://arxiv.org/abs/2206.03302, DOI:
   https://doi.org/10.3390/universe8060325. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03302.Defs
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange

/-!
# Cosmological Field Equations and Euler–Lagrange Equivalence

Formalizes Section 2 of `arXiv:2206.03302v1`: the Hamiltonian constraint, the `a`, `φ`, and `ψ`
field equations, equivalence with the Euler–Lagrange
equations and stationary action principle (`TauCeti.isActionStationary_iff_eulerLagrange`) of
`jordanLagrangian`, energy conservation (`TauCeti.energy_eq_of_eulerLagrange`),
and integration by parts from the FLRW Ricci scalar integrand (`scalarCurvature_flrwMetric`).

## Main declarations

* `Papers.arxiv_2206_03302.curveOf`: Configuration curve `t ↦ mkConfig (a t) (φ t) (ψ t)`.
* `Papers.arxiv_2206_03302.actionIntegrand_flrwMetric_eq_jordanLagrangian_add_deriv`:
  Integration by parts from `(1/2) φ R_flrw` to
  `jordanLagrangian`.
* `Papers.arxiv_2206_03302.hamiltonianConstraintEq`: Constraint `\label{con1}`.
* `Papers.arxiv_2206_03302.scaleFactorFieldEq`,
  `Papers.arxiv_2206_03302.scalarPhiFieldEqRepaired`,
  `Papers.arxiv_2206_03302.scalarPsiFieldEq`: Repaired Section 2 field equations.
* `Papers.arxiv_2206_03302.scalarPhiFieldEqLiteral`: Literal compiled `φ`-equation (refuted).
* `Papers.arxiv_2206_03302.eulerLagrange_jordanLagrangian_iff`: Full equivalence between
  the vector Euler–Lagrange equation for `jordanLagrangian` and the Section 2 field equations.
* `Papers.arxiv_2206_03302.erratum_actionIntegrand_bb01_literal_false`: Concrete smooth positive
  witness refuting the literal `\label{bb.01}` positive scalar kinetic signs under `\label{bd.05}`.
* `Papers.arxiv_2206_03302.erratum_scalarPhiEq_literal_false`: Concrete smooth positive
  Euler–Lagrange and constraint solution refuting `scalarPhiFieldEqLiteral`.

## Source correspondence

* `main.tex`, Section 2 (`\label{sec2}`, lines 186–240):
  - `\label{bb.01}`, `\label{ln.01}`: `actionIntegrand_eq_jordanLagrangian_add_deriv`,
    `actionIntegrand_flrwMetric_eq_jordanLagrangian_add_deriv`.
  - `\label{con1}`: `hamiltonianConstraintEq`, `hamiltonianConstraintEq_iff_jordanEnergy_eq_zero`,
    `hamiltonianConstraintEq_preserved_of_eulerLagrange`.
  - Field equations (204–216): `scaleFactorFieldEq`, `scalarPhiFieldEqRepaired`,
    `scalarPsiFieldEq`, `eulerLagrange_jordanLagrangian_iff`.

## Formalization Notes

* Section 2 (`\label{bb.01}`, lines 186–189): paired with the `(+,-,-,-)` FLRW metric
  (`\label{bd.05}`, `g^{00} = +1`), the literal action integrand prints positive scalar kinetic
  terms `+(ω_BD/(2φ)) φ'² + (1/2) F(φ)² ψ'²` instead of negative kinetic signs compatible with
  `jordanLagrangian` (refuted by `erratum_actionIntegrand_bb01_literal_false`,
  repaired in `actionIntegrand_flrwMetric_eq_jordanLagrangian_add_deriv`).
* Section 2 (lines 209–212): the literal `φ`-equation has `-(1/2)(φ'/φ)²` instead of
  `-(1/2)φ'²/φ` and `+6 H² φ + 3 φ H'` instead of `-6 H² φ - 3 φ H'` (refuted by
  `erratum_scalarPhiEq_literal_false`, repaired in `scalarPhiFieldEqRepaired`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_03302

open ContinuousLinearMap Set TopologicalSpace
open scoped ContDiff Manifold

/-! ### 1. Trajectory Curves in Configuration Space -/

/-- Trajectory curve `t ↦ (a(t), φ(t), ψ(t))` in `EuclideanSpace ℝ (Fin 3)`. -/
def curveOf (a φ ψ : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mkConfig (a t) (φ t) (ψ t)

@[simp]
lemma curveOf_zero (a φ ψ : ℝ → ℝ) (t : ℝ) : curveOf a φ ψ t 0 = a t := by
  rw [curveOf, mkConfig_apply]
  rfl

@[simp]
lemma curveOf_one (a φ ψ : ℝ → ℝ) (t : ℝ) : curveOf a φ ψ t 1 = φ t := by
  rw [curveOf, mkConfig_apply]
  rfl

@[simp]
lemma curveOf_two (a φ ψ : ℝ → ℝ) (t : ℝ) : curveOf a φ ψ t 2 = ψ t := by
  rw [curveOf, mkConfig_apply]
  rfl

lemma curveOf_def (a φ ψ : ℝ → ℝ) (t : ℝ) :
    curveOf a φ ψ t = mkConfig (a t) (φ t) (ψ t) := by
  rfl

private lemma curveOf_eq_smul_add (a φ ψ : ℝ → ℝ) :
    curveOf a φ ψ = fun s ↦
      a s • mkConfig 1 0 0 + φ s • mkConfig 0 1 0 + ψ s • mkConfig 0 0 1 := by
  ext s i
  fin_cases i <;> simp [curveOf_def, mkConfig_apply]

/-- Derivative of `curveOf a φ ψ` at `t` from componentwise `HasDerivAt`. -/
theorem hasDerivAt_curveOf {a φ ψ : ℝ → ℝ} {a' φ' ψ' t : ℝ}
    (ha : HasDerivAt a a' t) (hφ : HasDerivAt φ φ' t) (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (curveOf a φ ψ) (mkConfig a' φ' ψ') t := by
  rw [curveOf_eq_smul_add]
  refine (((ha.smul_const (mkConfig 1 0 0)).add
    (hφ.smul_const (mkConfig 0 1 0))).add
    (hψ.smul_const (mkConfig 0 0 1))).congr_deriv ?_
  ext i
  fin_cases i <;> simp

/-- `deriv (curveOf a φ ψ) t` equals `mkConfig (deriv a t) (deriv φ t) (deriv ψ t)`
when all three coordinate functions are differentiable at `t`. -/
theorem deriv_curveOf {a φ ψ : ℝ → ℝ} {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (hφ : DifferentiableAt ℝ φ t)
    (hψ : DifferentiableAt ℝ ψ t) :
    deriv (curveOf a φ ψ) t = mkConfig (deriv a t) (deriv φ t) (deriv ψ t) :=
  (hasDerivAt_curveOf ha.hasDerivAt hφ.hasDerivAt hψ.hasDerivAt).deriv

/-! ### 2. FLRW Ricci Scalar Integration by Parts (`\label{bb.01}` to `\label{ln.01}`) -/

/-- Integrating by parts the FLRW scalar-curvature term `-3 a² φ (a''/a + (a'/a)²)` connects
the homogeneous Jordan-frame action integrand with `jordanLagrangian` up to
the total time derivative `d/dt (3 a² φ a')`. -/
theorem actionIntegrand_eq_jordanLagrangian_add_deriv (ωBD : ℝ) (F V : ℝ → ℝ)
    {a φ ψ : ℝ → ℝ} {t : ℝ} (ha : DifferentiableAt ℝ a t)
    (ha' : DifferentiableAt ℝ (deriv a) t) (hφ : DifferentiableAt ℝ φ t)
    (ha0 : a t ≠ 0) (hφ0 : φ t ≠ 0) :
    a t ^ 3 *
        (-(1 / 2 : ℝ) * φ t * (6 * (deriv (deriv a) t / a t + (deriv a t / a t) ^ 2)) -
          ωBD / (2 * φ t) * deriv φ t ^ 2 -
          (1 / 2 : ℝ) * F (φ t) ^ 2 * deriv ψ t ^ 2 + V (φ t)) +
        deriv (fun s ↦ 3 * a s ^ 2 * φ s * deriv a s) t =
      jordanLagrangian ωBD F V
        (curveOf a φ ψ t, mkConfig (deriv a t) (deriv φ t) (deriv ψ t)) := by
  have hterm : HasDerivAt (fun s ↦ 3 * a s ^ 2 * φ s * deriv a s)
      (((6 * a t * deriv a t * φ t + 3 * a t ^ 2 * deriv φ t) * deriv a t) +
        3 * a t ^ 2 * φ t * deriv (deriv a) t) t := by
    have h1 := (((ha.hasDerivAt.pow 2).const_mul 3).mul hφ.hasDerivAt).mul ha'.hasDerivAt
    refine h1.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
    ring
  rw [hterm.deriv, jordanLagrangian_apply]
  simp only [curveOf_zero, curveOf_one, mkConfig_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp [ha0, hφ0]
  ring

/-- Integrating by parts the FLRW scalar-curvature term `(1/2) φ R_flrw` of `flrwMetric` with
the repaired `(+,-,-,-)` scalar kinetic signs connects
the homogeneous Jordan-frame action integrand with `jordanLagrangian` up to
the total time derivative `d/dt (3 a² φ a')`. -/
theorem actionIntegrand_flrwMetric_eq_jordanLagrangian_add_deriv (ωBD : ℝ) (F V : ℝ → ℝ)
    {a φ ψ : ℝ → ℝ} {t : ℝ} (ha_cd : ContDiff ℝ ∞ a) (ha_pos : ∀ s, 0 < a s)
    (hφ : DifferentiableAt ℝ φ t) (hφ0 : φ t ≠ 0) :
    a t ^ 3 *
        ((1 / 2 : ℝ) * φ t *
            (flrwMetric (⊤ : Opens ℝ) (fun s : (⊤ : Opens ℝ) ↦ a s.1)
              (ha_cd.contMDiff.comp contMDiff_subtype_val)
              (fun s ↦ ha_pos s.1)).scalarCurvature
              (flrwMetric (⊤ : Opens ℝ) (fun s : (⊤ : Opens ℝ) ↦ a s.1)
                (ha_cd.contMDiff.comp contMDiff_subtype_val)
                (fun s ↦ ha_pos s.1)).leviCivitaConnection
              (⟨t, trivial⟩, 0) -
          ωBD / (2 * φ t) * deriv φ t ^ 2 -
          (1 / 2 : ℝ) * F (φ t) ^ 2 * deriv ψ t ^ 2 + V (φ t)) +
        deriv (fun s ↦ 3 * a s ^ 2 * φ s * deriv a s) t =
      jordanLagrangian ωBD F V
        (curveOf a φ ψ t, mkConfig (deriv a t) (deriv φ t) (deriv ψ t)) := by
  have hcd := contDiff_infty_iff_deriv.mp ha_cd
  have ha : DifferentiableAt ℝ a t := hcd.1 t
  have ha' : DifferentiableAt ℝ (deriv a) t := (contDiff_infty_iff_deriv.mp hcd.2).1 t
  rw [scalarCurvature_flrwMetric, timeDeriv_top_apply ha, timeDeriv_timeDeriv_top_apply ha_cd t]
  rw [← actionIntegrand_eq_jordanLagrangian_add_deriv ωBD F V ha ha' hφ (ha_pos t).ne' hφ0]
  field_simp [(ha_pos t).ne', hφ0]

/-! ### 3. Section 2 Cosmological Field Equations (`\label{con1}` and EL Equations) -/

/-- Hamiltonian constraint equation:
`-3 H² = 3 H (φ'/φ) - (ω_BD / 2)(φ'/φ)² - (F(φ)² / (2φ)) ψ'² - V(φ) / φ`. -/
def hamiltonianConstraintEq (ωBD : ℝ) (F V : ℝ → ℝ) (a φ ψ : ℝ → ℝ) (t : ℝ) : Prop :=
  -3 * hubble a t ^ 2 =
    3 * hubble a t * (deriv φ t / φ t) - ωBD / 2 * (deriv φ t / φ t) ^ 2 -
      (1 / 2 : ℝ) * (F (φ t) ^ 2 / φ t) * deriv ψ t ^ 2 - V (φ t) / φ t

lemma hamiltonianConstraintEq_def (ωBD : ℝ) (F V : ℝ → ℝ) (a φ ψ : ℝ → ℝ) (t : ℝ) :
    hamiltonianConstraintEq ωBD F V a φ ψ t ↔
      -3 * hubble a t ^ 2 =
        3 * hubble a t * (deriv φ t / φ t) - ωBD / 2 * (deriv φ t / φ t) ^ 2 -
          (1 / 2 : ℝ) * (F (φ t) ^ 2 / φ t) * deriv ψ t ^ 2 - V (φ t) / φ t := by
  rfl

/-- Scale-factor field equation (`a`-equation, lines 204–207):
`-(3 φ H² + 2 φ H') = 2 H φ' + (ω_BD/(2φ)) φ'² + (1/2) F(φ)² ψ'² + φ'' - V(φ)`. -/
def scaleFactorFieldEq (ωBD : ℝ) (F V : ℝ → ℝ) (a φ ψ : ℝ → ℝ) (t : ℝ) : Prop :=
  -(3 * φ t * hubble a t ^ 2 + 2 * φ t * deriv (hubble a) t) =
    2 * hubble a t * deriv φ t + ωBD / (2 * φ t) * deriv φ t ^ 2 +
      (1 / 2 : ℝ) * F (φ t) ^ 2 * deriv ψ t ^ 2 + deriv (deriv φ) t - V (φ t)

lemma scaleFactorFieldEq_def (ωBD : ℝ) (F V : ℝ → ℝ) (a φ ψ : ℝ → ℝ) (t : ℝ) :
    scaleFactorFieldEq ωBD F V a φ ψ t ↔
      -(3 * φ t * hubble a t ^ 2 + 2 * φ t * deriv (hubble a) t) =
        2 * hubble a t * deriv φ t + ωBD / (2 * φ t) * deriv φ t ^ 2 +
          (1 / 2 : ℝ) * F (φ t) ^ 2 * deriv ψ t ^ 2 + deriv (deriv φ) t - V (φ t) := by
  rfl

/-- Literal compiled `φ` field equation (lines 209–212), containing sign and denominator
discrepancies relative to `EL_φ = 0` (`erratum_scalarPhiEq_literal_false`). -/
def scalarPhiFieldEqLiteral (ωBD : ℝ) (F2' V' : ℝ → ℝ) (a φ ψ : ℝ → ℝ) (t : ℝ) : Prop :=
  ωBD * (deriv (deriv φ) t - (1 / 2 : ℝ) * (deriv φ t / φ t) ^ 2 + 3 * hubble a t * deriv φ t) +
    6 * hubble a t ^ 2 * φ t +
    φ t * (3 * deriv (hubble a) t + V' (φ t) - (1 / 2 : ℝ) * F2' (φ t) * deriv ψ t ^ 2) = 0

/-- Repaired `φ` field equation (`-(φ / a³) EL_φ = 0`):
`ω_BD (φ'' - φ'²/(2φ) + 3 H φ') - 6 H² φ + φ (-3 H' + V'(φ) - (1/2) (F²)'(φ) ψ'²) = 0`. -/
def scalarPhiFieldEqRepaired (ωBD : ℝ) (F2' V' : ℝ → ℝ) (a φ ψ : ℝ → ℝ) (t : ℝ) : Prop :=
  ωBD * (deriv (deriv φ) t - (1 / 2 : ℝ) * (deriv φ t ^ 2 / φ t) + 3 * hubble a t * deriv φ t) -
    6 * hubble a t ^ 2 * φ t +
    φ t * (-3 * deriv (hubble a) t + V' (φ t) - (1 / 2 : ℝ) * F2' (φ t) * deriv ψ t ^ 2) = 0

lemma scalarPhiFieldEqRepaired_def (ωBD : ℝ) (F2' V' : ℝ → ℝ) (a φ ψ : ℝ → ℝ) (t : ℝ) :
    scalarPhiFieldEqRepaired ωBD F2' V' a φ ψ t ↔
      ωBD * (deriv (deriv φ) t - (1 / 2 : ℝ) * (deriv φ t ^ 2 / φ t) + 3 * hubble a t * deriv φ t) -
        6 * hubble a t ^ 2 * φ t +
        φ t * (-3 * deriv (hubble a) t + V' (φ t) - (1 / 2 : ℝ) * F2' (φ t) * deriv ψ t ^ 2) =
          0 := by
  rfl

/-- Second scalar field equation (`ψ`-equation, lines 214–216):
`ψ'' + 3 H ψ' + ((F²)'(φ) / F(φ)²) φ' ψ' = 0`. -/
def scalarPsiFieldEq (F F2' : ℝ → ℝ) (a φ ψ : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (deriv ψ) t + 3 * hubble a t * deriv ψ t +
    (F2' (φ t) / F (φ t) ^ 2) * deriv φ t * deriv ψ t = 0

lemma scalarPsiFieldEq_def (F F2' : ℝ → ℝ) (a φ ψ : ℝ → ℝ) (t : ℝ) :
    scalarPsiFieldEq F F2' a φ ψ t ↔
      deriv (deriv ψ) t + 3 * hubble a t * deriv ψ t +
        (F2' (φ t) / F (φ t) ^ 2) * deriv φ t * deriv ψ t = 0 := by
  rfl

/-! ### 4. Equivalence Between Euler–Lagrange Equations, Action Principle, and Field Equations -/

/-- `\label{con1}` holds iff `jordanEnergy = 0` when `a t ≠ 0` and `φ t ≠ 0`. -/
theorem hamiltonianConstraintEq_iff_jordanEnergy_eq_zero (ωBD : ℝ) (F V : ℝ → ℝ)
    {a φ ψ : ℝ → ℝ} {t : ℝ} (ha0 : a t ≠ 0) (hφ0 : φ t ≠ 0) :
    hamiltonianConstraintEq ωBD F V a φ ψ t ↔
      jordanEnergy ωBD F V
        (curveOf a φ ψ t, mkConfig (deriv a t) (deriv φ t) (deriv ψ t)) = 0 := by
  rw [hamiltonianConstraintEq_def, jordanEnergy_apply, hubble_apply]
  simp only [curveOf_zero, curveOf_one, mkConfig_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> intro h
  · have hmul := congrArg (fun x ↦ -(a t ^ 3 * φ t) * x) h
    linear_combination (norm := (field_simp [ha0, hφ0]; ring)) hmul
  · have hmul := congrArg (fun x ↦ -(a t ^ 3 * φ t)⁻¹ * x) h
    simp only [mul_zero] at hmul
    linear_combination (norm := (field_simp [ha0, hφ0]; ring)) hmul

/-- Derivative of `hubble a` at `t`. -/
theorem hasDerivAt_hubble {a : ℝ → ℝ} {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (ha' : DifferentiableAt ℝ (deriv a) t) (ha0 : a t ≠ 0) :
    HasDerivAt (hubble a) ((deriv (deriv a) t * a t - deriv a t ^ 2) / a t ^ 2) t := by
  have hfun : hubble a = fun s ↦ deriv a s / a s := funext (hubble_apply a)
  rw [hfun]
  simpa [sq] using ha'.hasDerivAt.fun_div ha.hasDerivAt ha0

/-- Stationary action (`TauCeti.IsActionStationary`) for `jordanLagrangian` on `[t₀, t₁]`
is equivalent to the vector Euler–Lagrange equation on `(t₀, t₁)`. -/
theorem isActionStationary_jordanLagrangian_iff_eulerLagrange (ωBD : ℝ) {F V : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ioi 0)) (hV : ContDiffOn ℝ ∞ V (Ioi 0))
    {a φ ψ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 a t)
    (hφ : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 φ t)
    (hψ : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 ψ t)
    (ha_pos : ∀ t ∈ uIcc t₀ t₁, 0 < a t) (hφ_pos : ∀ t ∈ uIcc t₀ t₁, 0 < φ t) :
    TauCeti.IsActionStationary 2 (fun _ ↦ jordanLagrangian ωBD F V) (curveOf a φ ψ) t₀ t₁ ↔
      ∀ t ∈ uIoo t₀ t₁,
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ jordanLagrangian ωBD F V
            (curveOf a φ ψ s, u)) (deriv (curveOf a φ ψ) s))
          (fderiv ℝ (fun y ↦ jordanLagrangian ωBD F V
            (y, deriv (curveOf a φ ψ) t)) (curveOf a φ ψ t)) t := by
  have hq : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 (curveOf a φ ψ) t := by
    intro t ht
    rw [curveOf_eq_smul_add]
    exact (((ha t ht).smul contDiffAt_const).add
      ((hφ t ht).smul contDiffAt_const)).add ((hψ t ht).smul contDiffAt_const)
  have hL : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2
      (Function.uncurry (fun _ : ℝ ↦ jordanLagrangian ωBD F V))
      (t, (curveOf a φ ψ t, deriv (curveOf a φ ψ) t)) := by
    intro t ht
    have hmem : (curveOf a φ ψ t, deriv (curveOf a φ ψ) t) ∈
        (positiveConfigDomain : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ Set.univ := by
      rw [mem_prod, SetLike.mem_coe, mem_positiveConfigDomain_iff]
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · simpa using ha_pos t ht
      · simpa using hφ_pos t ht
    have hopen : IsOpen
        ((positiveConfigDomain : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ Set.univ) :=
      positiveConfigDomain.isOpen.prod
        (isOpen_univ : IsOpen (Set.univ : Set (EuclideanSpace ℝ (Fin 3))))
    have hcd : ContDiffAt ℝ 2 (jordanLagrangian ωBD F V)
        (curveOf a φ ψ t, deriv (curveOf a φ ψ) t) :=
      ((contDiffOn_jordanLagrangian ωBD hF hV).of_le (by simp)).contDiffAt
        (hopen.mem_nhds hmem)
    exact hcd.comp (t, (curveOf a φ ψ t, deriv (curveOf a φ ψ) t)) contDiffAt_snd
  exact TauCeti.isActionStationary_iff_eulerLagrange le_rfl (by simp) hq hL

/-- Helper: decomposing `HasDerivAt` of a linear combination of `coordProj 0/1/2`. -/
private lemma hasDerivAt_coordCLM_iff {p0 p1 p2 : ℝ → ℝ} {dp0 dp1 dp2 f0 f1 f2 t : ℝ}
    (hp0 : HasDerivAt p0 dp0 t) (hp1 : HasDerivAt p1 dp1 t)
    (hp2 : HasDerivAt p2 dp2 t) :
    HasDerivAt (fun s ↦ p0 s • coordProj 0 + p1 s • coordProj 1 - p2 s • coordProj 2)
        (f0 • coordProj 0 + f1 • coordProj 1 - f2 • coordProj 2) t ↔
      dp0 = f0 ∧ dp1 = f1 ∧ dp2 = f2 := by
  have hcur : HasDerivAt (fun s ↦ p0 s • coordProj 0 + p1 s • coordProj 1 - p2 s • coordProj 2)
      (dp0 • coordProj 0 + dp1 • coordProj 1 - dp2 • coordProj 2) t :=
    ((hp0.smul_const (coordProj 0)).add (hp1.smul_const (coordProj 1))).sub
      (hp2.smul_const (coordProj 2))
  constructor
  · intro h
    have heq := h.unique hcur
    have e0 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L (mkConfig 1 0 0)) heq
    have e1 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L (mkConfig 0 1 0)) heq
    have e2 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L (mkConfig 0 0 1)) heq
    simp only [sub_apply, add_apply, smul_apply, coordProj_apply, mkConfig_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub] at e0 e1 e2
    exact ⟨e0.symm, e1.symm, neg_inj.mp e2.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact hcur

/-- Full equivalence between the vector Euler–Lagrange equation of `jordanLagrangian` and the
Section 2 cosmological field equations `(scaleFactorFieldEq, scalarPhiFieldEqRepaired,
scalarPsiFieldEq)`. -/
theorem eulerLagrange_jordanLagrangian_iff (ωBD : ℝ) {F V F2' V' : ℝ → ℝ} {F' : ℝ}
    {a φ ψ : ℝ → ℝ} {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (ha' : DifferentiableAt ℝ (deriv a) t)
    (hφ : DifferentiableAt ℝ φ t) (hφ' : DifferentiableAt ℝ (deriv φ) t)
    (hψ' : DifferentiableAt ℝ (deriv ψ) t)
    (ha0 : a t ≠ 0) (hφ0 : φ t ≠ 0) (hF0 : F (φ t) ≠ 0)
    (hF : HasDerivAt F F' (φ t)) (hV : HasDerivAt V (V' (φ t)) (φ t))
    (hF2' : F2' (φ t) = 2 * F (φ t) * F') :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ jordanLagrangian ωBD F V (curveOf a φ ψ s, u))
        (mkConfig (deriv a s) (deriv φ s) (deriv ψ s)))
        (fderiv ℝ (fun y ↦ jordanLagrangian ωBD F V
          (y, mkConfig (deriv a t) (deriv φ t) (deriv ψ t))) (curveOf a φ ψ t)) t ↔
      scaleFactorFieldEq ωBD F V a φ ψ t ∧
        scalarPhiFieldEqRepaired ωBD F2' V' a φ ψ t ∧
        scalarPsiFieldEq F F2' a φ ψ t := by
  have hvel_eq : (fun s ↦ fderiv ℝ (fun u ↦ jordanLagrangian ωBD F V (curveOf a φ ψ s, u))
      (mkConfig (deriv a s) (deriv φ s) (deriv ψ s))) =
      fun s ↦ (6 * a s * φ s * deriv a s + 3 * a s ^ 2 * deriv φ s) • coordProj 0 +
        (3 * a s ^ 2 * deriv a s - ωBD / φ s * a s ^ 3 * deriv φ s) • coordProj 1 -
        (a s ^ 3 * F (φ s) ^ 2 * deriv ψ s) • coordProj 2 := by
    funext s
    rw [fderiv_jordanLagrangian_vel]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [jordanVelDerivLM_apply]
  have hpos_eq : fderiv ℝ (fun y ↦ jordanLagrangian ωBD F V
      (y, mkConfig (deriv a t) (deriv φ t) (deriv ψ t))) (curveOf a φ ψ t) =
      (3 * φ t * deriv a t ^ 2 + 6 * a t * deriv a t * deriv φ t -
          3 * ωBD / (2 * φ t) * a t ^ 2 * deriv φ t ^ 2 -
          (3 / 2 : ℝ) * a t ^ 2 * F (φ t) ^ 2 * deriv ψ t ^ 2 +
          3 * a t ^ 2 * V (φ t)) • coordProj 0 +
        (3 * a t * deriv a t ^ 2 + ωBD / (2 * φ t ^ 2) * a t ^ 3 * deriv φ t ^ 2 -
          a t ^ 3 * F (φ t) * F' * deriv ψ t ^ 2 + a t ^ 3 * V' (φ t)) • coordProj 1 -
        (0 : ℝ) • coordProj 2 := by
    have hpos := hasFDerivAt_jordanLagrangian_pos ωBD (q := curveOf a φ ψ t)
      (by simpa using hφ0) (by simpa using hF) (by simpa using hV)
      (mkConfig (deriv a t) (deriv φ t) (deriv ψ t))
    rw [hpos.fderiv]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [jordanPosDerivLM_apply]
  rw [hvel_eq, hpos_eq]
  have hp0 : HasDerivAt (fun s ↦ 6 * a s * φ s * deriv a s + 3 * a s ^ 2 * deriv φ s)
      ((6 * deriv a t * φ t + 6 * a t * deriv φ t) * deriv a t +
        6 * a t * φ t * deriv (deriv a) t +
        (6 * a t * deriv a t * deriv φ t + 3 * a t ^ 2 * deriv (deriv φ) t)) t := by
    have ht1 := (((ha.hasDerivAt.const_mul 6).mul hφ.hasDerivAt).mul ha'.hasDerivAt)
    have ht2 := (((ha.hasDerivAt.pow 2).const_mul 3).mul hφ'.hasDerivAt)
    refine (ht1.add ht2).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
    ring
  have hp1 : HasDerivAt (fun s ↦ 3 * a s ^ 2 * deriv a s - ωBD / φ s * a s ^ 3 * deriv φ s)
      ((6 * a t * deriv a t ^ 2 + 3 * a t ^ 2 * deriv (deriv a) t) -
        (((-(ωBD / φ t ^ 2) * deriv φ t) * a t ^ 3 +
          ωBD / φ t * (3 * a t ^ 2 * deriv a t)) * deriv φ t +
          ωBD / φ t * a t ^ 3 * deriv (deriv φ) t)) t := by
    have ht1 := ((ha.hasDerivAt.pow 2).const_mul 3).mul ha'.hasDerivAt
    have hdiv : HasDerivAt (fun s ↦ ωBD / φ s) (-(ωBD / φ t ^ 2) * deriv φ t) t := by
      have hinv := (hφ.hasDerivAt.inv hφ0).const_mul ωBD
      refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [div_eq_mul_inv])).congr_deriv ?_
      ring
    have ht2 := ((hdiv.mul (ha.hasDerivAt.pow 3)).mul hφ'.hasDerivAt)
    refine (ht1.sub ht2).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
    ring
  have hp2 : HasDerivAt (fun s ↦ a s ^ 3 * F (φ s) ^ 2 * deriv ψ s)
      ((3 * a t ^ 2 * deriv a t * F (φ t) ^ 2 +
          a t ^ 3 * (2 * F (φ t) * (F' * deriv φ t))) * deriv ψ t +
        a t ^ 3 * F (φ t) ^ 2 * deriv (deriv ψ) t) t := by
    have hFφ : HasDerivAt (fun s ↦ F (φ s)) (F' * deriv φ t) t := hF.comp t hφ.hasDerivAt
    have ht := ((ha.hasDerivAt.pow 3).mul (hFφ.pow 2)).mul hψ'.hasDerivAt
    refine ht.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
    ring
  rw [hasDerivAt_coordCLM_iff hp0 hp1 hp2, scaleFactorFieldEq_def,
    scalarPhiFieldEqRepaired_def, scalarPsiFieldEq_def]
  have hdH : deriv (hubble a) t = (deriv (deriv a) t * a t - deriv a t ^ 2) / a t ^ 2 :=
    (hasDerivAt_hubble ha ha' ha0).deriv
  rw [hdH, hubble_apply, hF2']
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor <;> intro h
    · linear_combination (norm := (field_simp [ha0, hφ0]; ring)) -h / (3 * a t ^ 2)
    · linear_combination (norm := (field_simp [ha0, hφ0]; ring)) -3 * a t ^ 2 * h
  · constructor <;> intro h
    · linear_combination (norm := (field_simp [ha0, hφ0]; ring)) -(φ t / a t ^ 3) * h
    · linear_combination (norm := (field_simp [ha0, hφ0]; ring)) -(a t ^ 3 / φ t) * h
  · constructor <;> intro h
    · linear_combination (norm := (field_simp [ha0, hF0]; ring)) h / (a t ^ 3 * F (φ t) ^ 2)
    · linear_combination (norm := (field_simp [ha0, hF0]; ring)) a t ^ 3 * F (φ t) ^ 2 * h

/-- Conservation of `jordanEnergy` along any smooth global Euler–Lagrange trajectory
(`TauCeti.energy_eq_of_eulerLagrange`). -/
theorem energy_eq_of_jordanEulerLagrange (ωBD : ℝ) {F V : ℝ → ℝ}
    {a φ ψ : ℝ → ℝ}
    (ha : ∀ t, DifferentiableAt ℝ a t) (ha' : ∀ t, DifferentiableAt ℝ (deriv a) t)
    (hφ : ∀ t, DifferentiableAt ℝ φ t) (hφ' : ∀ t, DifferentiableAt ℝ (deriv φ) t)
    (hψ : ∀ t, DifferentiableAt ℝ ψ t) (hψ' : ∀ t, DifferentiableAt ℝ (deriv ψ) t)
    (hφ0 : ∀ t, φ t ≠ 0)
    (hF : ∀ t, DifferentiableAt ℝ F (φ t)) (hV : ∀ t, DifferentiableAt ℝ V (φ t))
    (hEL : ∀ t, HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ jordanLagrangian ωBD F V (curveOf a φ ψ s, u))
        (mkConfig (deriv a s) (deriv φ s) (deriv ψ s)))
      (fderiv ℝ (fun y ↦ jordanLagrangian ωBD F V
        (y, mkConfig (deriv a t) (deriv φ t) (deriv ψ t))) (curveOf a φ ψ t)) t)
    (s t : ℝ) :
    jordanEnergy ωBD F V (curveOf a φ ψ s, mkConfig (deriv a s) (deriv φ s) (deriv ψ s)) =
      jordanEnergy ωBD F V
        (curveOf a φ ψ t, mkConfig (deriv a t) (deriv φ t) (deriv ψ t)) := by
  let v : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun r ↦ mkConfig (deriv a r) (deriv φ r) (deriv ψ r)
  have hq : ∀ r, HasDerivAt (curveOf a φ ψ) (v r) r := fun r ↦
    hasDerivAt_curveOf (ha r).hasDerivAt (hφ r).hasDerivAt (hψ r).hasDerivAt
  have hv : ∀ r, DifferentiableAt ℝ v r := fun r ↦ by
    change DifferentiableAt ℝ (curveOf (deriv a) (deriv φ) (deriv ψ)) r
    exact (hasDerivAt_curveOf (ha' r).hasDerivAt (hφ' r).hasDerivAt
      (hψ' r).hasDerivAt).differentiableAt
  have hL : ∀ r, DifferentiableAt ℝ (jordanLagrangian ωBD F V) (curveOf a φ ψ r, v r) :=
    fun r ↦
      (hasFDerivAt_jordanLagrangian ωBD (q := curveOf a φ ψ r) (v := v r)
        (by simpa using hφ0 r)
        (curveOf_one a φ ψ r ▸ (hF r).hasDerivAt)
        (curveOf_one a φ ψ r ▸ (hV r).hasDerivAt)).differentiableAt
  have hen := TauCeti.energy_eq_of_eulerLagrange hq hEL hL hv s t
  rw [fderiv_vel_sub_jordanLagrangian, fderiv_vel_sub_jordanLagrangian] at hen
  exact hen

/-- Along a global Euler–Lagrange trajectory, `\label{con1}` propagates from any time `t₀`
to every time `t`. -/
theorem hamiltonianConstraintEq_preserved_of_eulerLagrange (ωBD : ℝ) {F V : ℝ → ℝ}
    {a φ ψ : ℝ → ℝ}
    (ha : ∀ t, DifferentiableAt ℝ a t) (ha' : ∀ t, DifferentiableAt ℝ (deriv a) t)
    (hφ : ∀ t, DifferentiableAt ℝ φ t) (hφ' : ∀ t, DifferentiableAt ℝ (deriv φ) t)
    (hψ : ∀ t, DifferentiableAt ℝ ψ t) (hψ' : ∀ t, DifferentiableAt ℝ (deriv ψ) t)
    (ha0 : ∀ t, a t ≠ 0) (hφ0 : ∀ t, φ t ≠ 0)
    (hF : ∀ t, DifferentiableAt ℝ F (φ t)) (hV : ∀ t, DifferentiableAt ℝ V (φ t))
    (hEL : ∀ t, HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ jordanLagrangian ωBD F V (curveOf a φ ψ s, u))
        (mkConfig (deriv a s) (deriv φ s) (deriv ψ s)))
      (fderiv ℝ (fun y ↦ jordanLagrangian ωBD F V
        (y, mkConfig (deriv a t) (deriv φ t) (deriv ψ t))) (curveOf a φ ψ t)) t)
    {t₀ : ℝ} (hcon : hamiltonianConstraintEq ωBD F V a φ ψ t₀) (t : ℝ) :
    hamiltonianConstraintEq ωBD F V a φ ψ t := by
  rw [hamiltonianConstraintEq_iff_jordanEnergy_eq_zero ωBD F V (ha0 t) (hφ0 t)]
  rw [← energy_eq_of_jordanEulerLagrange ωBD ha ha' hφ hφ' hψ hψ' hφ0 hF hV hEL t₀ t]
  exact (hamiltonianConstraintEq_iff_jordanEnergy_eq_zero ωBD F V (ha0 t₀) (hφ0 t₀)).mp hcon

/-! ### 5. Case-1 Refutations of Literal Section 2 Equations (Lines 186–189, 209–212) -/

/-- Counterexample witnessing that the literal compiled `φ`-equation (lines 209–212) fails on
a smooth positive de Sitter solution `(a(t) = exp((4/7)t), φ(t) = exp((2/7)t), ψ(t) = 0)`
with `ω_BD = 1`, `F(φ) = φ^(1/2)`, `V(φ) = (10/7) φ` satisfying `0 < 3 + 2 ω_BD`, smooth
`F, V` on `Ioi 0`, `F(φ) ≠ 0`, `F2' = (F²)'`, `V' = deriv V`, stationary action on
every compact interval, all Euler–Lagrange equations, and `scalarPhiFieldEqRepaired`. -/
theorem erratum_scalarPhiEq_literal_false :
    ∃ (ωBD : ℝ) (F V F2' V' a φ ψ : ℝ → ℝ),
      0 < 3 + 2 * ωBD ∧
      ContDiffOn ℝ ∞ F (Ioi 0) ∧ ContDiffOn ℝ ∞ V (Ioi 0) ∧
      ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      (∀ t, 0 < a t ∧ 0 < φ t ∧ F (φ t) ≠ 0) ∧
      (∀ t, HasDerivAt (fun x ↦ F x ^ 2) (F2' (φ t)) (φ t) ∧
        HasDerivAt V (V' (φ t)) (φ t)) ∧
      (∀ t₀ t₁, TauCeti.IsActionStationary 2 (fun _ ↦ jordanLagrangian ωBD F V)
        (curveOf a φ ψ) t₀ t₁) ∧
      (∀ t, hamiltonianConstraintEq ωBD F V a φ ψ t ∧
        scaleFactorFieldEq ωBD F V a φ ψ t ∧
        scalarPhiFieldEqRepaired ωBD F2' V' a φ ψ t ∧
        scalarPsiFieldEq F F2' a φ ψ t) ∧
      ¬ scalarPhiFieldEqLiteral ωBD F2' V' a φ ψ 0 := by
  refine ⟨1, powerCoupling 1 (1 / 2), powerPotential (10 / 7) 1,
    fun _ ↦ 1, fun _ ↦ 10 / 7,
    fun t ↦ Real.exp ((4 / 7 : ℝ) * t),
    fun t ↦ Real.exp ((2 / 7 : ℝ) * t),
    fun _ ↦ 0, by norm_num, contDiffOn_powerCoupling 1 (1 / 2),
    contDiffOn_powerPotential (10 / 7) 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.mul contDiff_id).exp
  · exact (contDiff_const.mul contDiff_id).exp
  · exact contDiff_const
  · intro t
    have hφ_pos : 0 < Real.exp ((2 / 7 : ℝ) * t) := Real.exp_pos _
    refine ⟨Real.exp_pos _, hφ_pos, ?_⟩
    rw [powerCoupling_apply, one_mul]
    exact (Real.rpow_pos_of_pos hφ_pos _).ne'
  · intro t
    have hφ_pos : 0 < Real.exp ((2 / 7 : ℝ) * t) := Real.exp_pos _
    have hpc : powerCoupling 1 (1 / 2 : ℝ) = fun x : ℝ ↦ x ^ (1 / 2 : ℝ) :=
      funext fun x ↦ by simp [powerCoupling_apply]
    have hF : HasDerivAt (powerCoupling 1 (1 / 2))
        ((1 / 2 : ℝ) * (Real.exp ((2 / 7 : ℝ) * t)) ^ ((1 / 2 : ℝ) - 1))
        (Real.exp ((2 / 7 : ℝ) * t)) := by
      rw [hpc]
      exact Real.hasDerivAt_rpow_const (Or.inl hφ_pos.ne')
    have hF2 : HasDerivAt (fun x ↦ powerCoupling 1 (1 / 2) x ^ 2)
        ((fun _ : ℝ ↦ (1 : ℝ)) (Real.exp ((2 / 7 : ℝ) * t)))
        (Real.exp ((2 / 7 : ℝ) * t)) := by
      refine (hF.pow 2).congr_deriv ?_
      rw [pow_one, powerCoupling_apply, one_mul]
      have hr : Real.exp ((2 / 7 : ℝ) * t) ^ (1 / 2 : ℝ) *
          Real.exp ((2 / 7 : ℝ) * t) ^ ((1 / 2 : ℝ) - 1) =
          Real.exp ((2 / 7 : ℝ) * t) ^ ((1 / 2 : ℝ) + ((1 / 2 : ℝ) - 1)) :=
        (Real.rpow_add hφ_pos _ _).symm
      have hz : (1 / 2 : ℝ) + ((1 / 2 : ℝ) - 1) = 0 := by norm_num
      calc
        ((2 : ℕ) : ℝ) * Real.exp ((2 / 7 : ℝ) * t) ^ (1 / 2 : ℝ) *
            ((1 / 2 : ℝ) * Real.exp ((2 / 7 : ℝ) * t) ^ ((1 / 2 : ℝ) - 1))
          = (Real.exp ((2 / 7 : ℝ) * t) ^ (1 / 2 : ℝ) *
              Real.exp ((2 / 7 : ℝ) * t) ^ ((1 / 2 : ℝ) - 1)) := by norm_num; ring
        _ = Real.exp ((2 / 7 : ℝ) * t) ^ ((1 / 2 : ℝ) + ((1 / 2 : ℝ) - 1)) := hr
        _ = (1 : ℝ) := by rw [hz, Real.rpow_zero]
    have hpp : powerPotential (10 / 7 : ℝ) 1 = fun x : ℝ ↦ (10 / 7 : ℝ) * x :=
      funext fun x ↦ by simp [powerPotential_apply]
    have hV : HasDerivAt (powerPotential (10 / 7) 1)
        ((fun _ : ℝ ↦ (10 / 7 : ℝ)) (Real.exp ((2 / 7 : ℝ) * t)))
        (Real.exp ((2 / 7 : ℝ) * t)) := by
      rw [hpp]
      simpa using (hasDerivAt_id (Real.exp ((2 / 7 : ℝ) * t))).const_mul (10 / 7 : ℝ)
    exact ⟨hF2, hV⟩
  all_goals
    have ha_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp ((4 / 7 : ℝ) * t)) :=
      (contDiff_const.mul contDiff_id).exp
    have hφ_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp ((2 / 7 : ℝ) * t)) :=
      (contDiff_const.mul contDiff_id).exp
    have hψ_cd : ContDiff ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
    have hV_cd : ContDiffOn ℝ ∞ (powerPotential (10 / 7) 1) (Ioi 0) :=
      contDiffOn_powerPotential (10 / 7) 1
    have ha_d : ∀ r : ℝ, deriv (fun s ↦ Real.exp ((4 / 7 : ℝ) * s)) r =
        (4 / 7 : ℝ) * Real.exp ((4 / 7 : ℝ) * r) := fun r ↦ by
      have hd := ((hasDerivAt_id' r).const_mul (4 / 7 : ℝ)).exp
      rw [hd.deriv]
      ring
    have hφ_d : ∀ r : ℝ, deriv (fun s ↦ Real.exp ((2 / 7 : ℝ) * s)) r =
        (2 / 7 : ℝ) * Real.exp ((2 / 7 : ℝ) * r) := fun r ↦ by
      have hd := ((hasDerivAt_id' r).const_mul (2 / 7 : ℝ)).exp
      rw [hd.deriv]
      ring
    have ha_dd : ∀ r : ℝ, deriv (deriv (fun s ↦ Real.exp ((4 / 7 : ℝ) * s))) r =
        (16 / 49 : ℝ) * Real.exp ((4 / 7 : ℝ) * r) := fun r ↦ by
      rw [funext ha_d]
      have hd := (((hasDerivAt_id' r).const_mul (4 / 7 : ℝ)).exp).const_mul (4 / 7 : ℝ)
      rw [hd.deriv]
      ring
    have hφ_dd : ∀ r : ℝ, deriv (deriv (fun s ↦ Real.exp ((2 / 7 : ℝ) * s))) r =
        (4 / 49 : ℝ) * Real.exp ((2 / 7 : ℝ) * r) := fun r ↦ by
      rw [funext hφ_d]
      have hd := (((hasDerivAt_id' r).const_mul (2 / 7 : ℝ)).exp).const_mul (2 / 7 : ℝ)
      rw [hd.deriv]
      ring
    have hH : ∀ r : ℝ, hubble (fun s ↦ Real.exp ((4 / 7 : ℝ) * s)) r = 4 / 7 := fun r ↦ by
      rw [hubble_apply, ha_d]
      have hexp : Real.exp ((4 / 7 : ℝ) * r) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hexp]
    have hH' : ∀ r : ℝ, deriv (hubble (fun s ↦ Real.exp ((4 / 7 : ℝ) * s))) r = 0 := fun r ↦ by
      rw [funext hH]
      simp
  · have hEL : ∀ t : ℝ, HasDerivAt
        (fun s ↦ fderiv ℝ (fun u ↦ jordanLagrangian 1 (powerCoupling 1 (1 / 2))
            (powerPotential (10 / 7) 1) (curveOf (fun r ↦ Real.exp ((4 / 7 : ℝ) * r))
              (fun r ↦ Real.exp ((2 / 7 : ℝ) * r)) (fun _ ↦ (0 : ℝ)) s, u))
          (mkConfig (deriv (fun r ↦ Real.exp ((4 / 7 : ℝ) * r)) s)
            (deriv (fun r ↦ Real.exp ((2 / 7 : ℝ) * r)) s)
            (deriv (fun _ : ℝ ↦ (0 : ℝ)) s)))
        (fderiv ℝ (fun y ↦ jordanLagrangian 1 (powerCoupling 1 (1 / 2))
            (powerPotential (10 / 7) 1)
            (y, mkConfig (deriv (fun r ↦ Real.exp ((4 / 7 : ℝ) * r)) t)
              (deriv (fun r ↦ Real.exp ((2 / 7 : ℝ) * r)) t)
              (deriv (fun _ : ℝ ↦ (0 : ℝ)) t)))
          (curveOf (fun r ↦ Real.exp ((4 / 7 : ℝ) * r))
            (fun r ↦ Real.exp ((2 / 7 : ℝ) * r)) (fun _ ↦ (0 : ℝ)) t)) t := by
      intro t
      have hφ_pos : 0 < Real.exp ((2 / 7 : ℝ) * t) := Real.exp_pos _
      have hpc : powerCoupling 1 (1 / 2 : ℝ) = fun x : ℝ ↦ x ^ (1 / 2 : ℝ) :=
        funext fun x ↦ by simp [powerCoupling_apply]
      have hF : HasDerivAt (powerCoupling 1 (1 / 2))
          ((1 / 2 : ℝ) * (Real.exp ((2 / 7 : ℝ) * t)) ^ ((1 / 2 : ℝ) - 1))
          (Real.exp ((2 / 7 : ℝ) * t)) := by
        rw [hpc]
        exact Real.hasDerivAt_rpow_const (Or.inl hφ_pos.ne')
      have hpp : powerPotential (10 / 7 : ℝ) 1 = fun x : ℝ ↦ (10 / 7 : ℝ) * x :=
        funext fun x ↦ by simp [powerPotential_apply]
      have hV : HasDerivAt (powerPotential (10 / 7) 1)
          ((fun _ : ℝ ↦ (10 / 7 : ℝ)) (Real.exp ((2 / 7 : ℝ) * t)))
          (Real.exp ((2 / 7 : ℝ) * t)) := by
        rw [hpp]
        simpa using (hasDerivAt_id (Real.exp ((2 / 7 : ℝ) * t))).const_mul (10 / 7 : ℝ)
      have hF2' : (fun _ : ℝ ↦ (1 : ℝ)) (Real.exp ((2 / 7 : ℝ) * t)) =
          2 * powerCoupling 1 (1 / 2) (Real.exp ((2 / 7 : ℝ) * t)) *
            ((1 / 2 : ℝ) * (Real.exp ((2 / 7 : ℝ) * t)) ^ ((1 / 2 : ℝ) - 1)) := by
        rw [powerCoupling_apply, one_mul]
        have hr : Real.exp ((2 / 7 : ℝ) * t) ^ (1 / 2 : ℝ) *
            Real.exp ((2 / 7 : ℝ) * t) ^ ((1 / 2 : ℝ) - 1) =
            Real.exp ((2 / 7 : ℝ) * t) ^ ((1 / 2 : ℝ) + ((1 / 2 : ℝ) - 1)) :=
          (Real.rpow_add hφ_pos _ _).symm
        have hz : (1 / 2 : ℝ) + ((1 / 2 : ℝ) - 1) = 0 := by norm_num
        calc (1 : ℝ) = 2 * (1 / 2 : ℝ) * 1 := by norm_num
          _ = 2 * (1 / 2 : ℝ) *
              Real.exp ((2 / 7 : ℝ) * t) ^ ((1 / 2 : ℝ) + ((1 / 2 : ℝ) - 1)) := by
            rw [hz, Real.rpow_zero, mul_one]
          _ = 2 * (1 / 2 : ℝ) * (Real.exp ((2 / 7 : ℝ) * t) ^ (1 / 2 : ℝ) *
              Real.exp ((2 / 7 : ℝ) * t) ^ ((1 / 2 : ℝ) - 1)) := by rw [← hr]
          _ = _ := by ring
      have hF_ne : powerCoupling 1 (1 / 2) (Real.exp ((2 / 7 : ℝ) * t)) ≠ 0 := by
        rw [powerCoupling_apply, one_mul]
        exact (Real.rpow_pos_of_pos hφ_pos _).ne'
      have ha'_diff : DifferentiableAt ℝ
          (deriv (fun r ↦ Real.exp ((4 / 7 : ℝ) * r))) t :=
        ((contDiff_const.mul ha_cd).differentiable (by simp) t).congr_of_eventuallyEq
          (Filter.Eventually.of_forall ha_d)
      have hφ'_diff : DifferentiableAt ℝ
          (deriv (fun r ↦ Real.exp ((2 / 7 : ℝ) * r))) t :=
        ((contDiff_const.mul hφ_cd).differentiable (by simp) t).congr_of_eventuallyEq
          (Filter.Eventually.of_forall hφ_d)
      have hψ'_diff : DifferentiableAt ℝ (deriv (fun _ : ℝ ↦ (0 : ℝ))) t :=
        (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ deriv_const x (0 : ℝ))
      refine (eulerLagrange_jordanLagrangian_iff 1 (F2' := fun _ ↦ 1) (V' := fun _ ↦ 10 / 7)
        (ha_cd.differentiable (by simp) t) ha'_diff
        (hφ_cd.differentiable (by simp) t) hφ'_diff hψ'_diff
        (Real.exp_pos _).ne' hφ_pos.ne' hF_ne hF hV hF2').mpr ⟨?_, ?_, ?_⟩
      · rw [scaleFactorFieldEq_def, hH, hH', hφ_d, hφ_dd, powerPotential_apply, Real.rpow_one]
        simp only [deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, add_zero]
        have hexp : Real.exp ((2 / 7 : ℝ) * t) ≠ 0 := hφ_pos.ne'
        field_simp [hexp]
        ring
      · rw [scalarPhiFieldEqRepaired_def, hH, hH', hφ_d, hφ_dd]
        simp only [deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, sub_zero]
        have hexp : Real.exp ((2 / 7 : ℝ) * t) ≠ 0 := hφ_pos.ne'
        field_simp [hexp]
        ring
      · rw [scalarPsiFieldEq_def]
        simp [deriv_const']
    intro t₀ t₁
    rw [isActionStationary_jordanLagrangian_iff_eulerLagrange 1 (contDiffOn_powerCoupling 1 (1 / 2))
      hV_cd (fun t _ ↦ (ha_cd.of_le (by simp)).contDiffAt)
      (fun t _ ↦ (hφ_cd.of_le (by simp)).contDiffAt)
      (fun t _ ↦ (hψ_cd.of_le (by simp)).contDiffAt)
      (fun t _ ↦ Real.exp_pos _) (fun t _ ↦ Real.exp_pos _)]
    intro t _
    rw [deriv_curveOf (ha_cd.differentiable (by simp) t) (hφ_cd.differentiable (by simp) t)
      (hψ_cd.differentiable (by simp) t)]
    exact (hEL t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp only
      rw [deriv_curveOf (ha_cd.differentiable (by simp) s) (hφ_cd.differentiable (by simp) s)
        (hψ_cd.differentiable (by simp) s)])
  · intro t
    have hexp : Real.exp ((2 / 7 : ℝ) * t) ≠ 0 := (Real.exp_pos _).ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hamiltonianConstraintEq_def, hH, hφ_d, powerPotential_apply, Real.rpow_one]
      simp only [deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero]
      field_simp [hexp]
      ring
    · rw [scaleFactorFieldEq_def, hH, hH', hφ_d, hφ_dd, powerPotential_apply, Real.rpow_one]
      simp only [deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero]
      field_simp [hexp]
      ring
    · rw [scalarPhiFieldEqRepaired_def, hH, hH', hφ_d, hφ_dd]
      simp only [deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero]
      field_simp [hexp]
      ring
    · rw [scalarPsiFieldEq_def]
      simp [deriv_const']
  · rw [scalarPhiFieldEqLiteral, hH, hH', hφ_d, hφ_dd]
    simp only [mul_zero, Real.exp_zero, deriv_const', ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero]
    norm_num

/-- Counterexample witnessing that the literal `\label{bb.01}` action integrand with positive
scalar kinetic signs `+(ω_BD/(2φ)) φ'² + (1/2) F(φ)² ψ'²` (from `g^{00} = +1` in
`\label{bd.05}`) disagrees with `jordanLagrangian` up to the total time
derivative `d/dt (3 a² φ a')` on a smooth positive witness with `0 < 3 + 2 ω_BD`, `F(φ) ≠ 0`,
`φ'(0) ≠ 0`, and `ψ'(0) ≠ 0`. -/
theorem erratum_actionIntegrand_bb01_literal_false :
    ∃ (ωBD : ℝ) (F V a φ ψ : ℝ → ℝ)
      (ha_cd : ContDiff ℝ ∞ a) (ha_pos : ∀ s, 0 < a s),
      0 < 3 + 2 * ωBD ∧
      ContDiffOn ℝ ∞ F (Ioi 0) ∧ ContDiffOn ℝ ∞ V (Ioi 0) ∧
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      (∀ t, 0 < φ t ∧ F (φ t) ≠ 0) ∧
      deriv φ 0 ≠ 0 ∧ deriv ψ 0 ≠ 0 ∧
      a 0 ^ 3 *
          ((1 / 2 : ℝ) * φ 0 *
              (flrwMetric (⊤ : Opens ℝ) (fun s : (⊤ : Opens ℝ) ↦ a s.1)
                (ha_cd.contMDiff.comp contMDiff_subtype_val)
                (fun s ↦ ha_pos s.1)).scalarCurvature
                (flrwMetric (⊤ : Opens ℝ) (fun s : (⊤ : Opens ℝ) ↦ a s.1)
                  (ha_cd.contMDiff.comp contMDiff_subtype_val)
                  (fun s ↦ ha_pos s.1)).leviCivitaConnection
                (⟨0, trivial⟩, 0) +
            ωBD / (2 * φ 0) * deriv φ 0 ^ 2 +
            (1 / 2 : ℝ) * F (φ 0) ^ 2 * deriv ψ 0 ^ 2 + V (φ 0)) +
          deriv (fun s ↦ 3 * a s ^ 2 * φ s * deriv a s) 0 ≠
        jordanLagrangian ωBD F V
          (curveOf a φ ψ 0, mkConfig (deriv a 0) (deriv φ 0) (deriv ψ 0)) := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1, Real.exp, id,
    contDiff_const, fun _ ↦ one_pos, by norm_num, contDiffOn_const, contDiffOn_const,
    Real.contDiff_exp, contDiff_id, fun t ↦ ⟨Real.exp_pos t, one_ne_zero⟩, ?_, ?_, ?_⟩
  · simp [Real.deriv_exp]
  · simp
  · have ha_d : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    rw [scalarCurvature_flrwMetric, timeDeriv_top_apply (differentiableAt_const _),
      timeDeriv_timeDeriv_top_apply contDiff_const 0, ha_d]
    simp [Real.deriv_exp, jordanLagrangian_apply]
    norm_num

end Papers.arxiv_2206_03302

end
