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
public import Papers.arxiv_2206_03302.FieldEquations
public import Papers.arxiv_2206_03302.NoetherFramework
public import Papers.arxiv_2206_03302.NoetherSymmetries
public import TauCeti.Geometry.Symplectic.Hamiltonian.Noether

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Proposition 2 Noether Conservation Laws and Errata (`arXiv:2206.03302v1`)

Formalizes Proposition 2 (`main.tex`, L375–416)
under standard Lean axioms: phase-space first integrals `prop2IX1`..`prop2IX5Repaired`, exact
`noetherIntegral` and `-TauCeti.noetherCharge` identities, conservation along
`C²` positive solutions, and Case-1 counterexamples refuting `prop2IX4Literal`,
`prop2IX3BarLiteral`, `prop2IX4BarLiteral`, `prop2IX5Literal`, and `modelBKappaLiteral`
(L383–415).
-/

public section
noncomputable section
namespace Papers.arxiv_2206_03302
open ContinuousLinearMap Filter Set Topology

/-! ### 1. Proposition 2 Phase-Space First Integrals and `noetherIntegral` Identities -/

/-- Proposition 2 conservation law `I(X_1) = E_H` (`jordanPowerEnergy`). -/
def prop2IX1 (ωBD F₀ V₀ κ lam : ℝ) (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ℝ := jordanPowerEnergy ωBD F₀ V₀ κ lam x
@[simp] lemma prop2IX1_apply (ωBD F₀ V₀ κ lam : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    prop2IX1 ωBD F₀ V₀ κ lam (q, v) = jordanPowerEnergy ωBD F₀ V₀ κ lam (q, v) := by rfl

/-- Proposition 2 conservation law `I(X_2) = a³ F₀² φ^{2κ} ψ'`. -/
def prop2IX2 (F₀ κ : ℝ) (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x.1 0 ^ 3 * F₀ ^ 2 * x.1 1 ^ (2 * κ) * x.2 2
@[simp] lemma prop2IX2_apply (F₀ κ : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    prop2IX2 F₀ κ (q, v) = q 0 ^ 3 * F₀ ^ 2 * q 1 ^ (2 * κ) * v 2 := by rfl

/-- Proposition 2 conservation law `I(X_3)` under `\label{Lie.6}` (`-prop2IX3` is L383–384). -/
def prop2IX3 (ωBD : ℝ) (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(x.1 0 * (6 * x.1 0 * x.1 1 * x.2 0 + 3 * x.1 0 ^ 2 * x.2 1) - 3 * x.1 1 * (3 * x.1 0 ^ 2 *
    x.2 0 - (ωBD / x.1 1) * x.1 0 ^ 3 * x.2 1))
@[simp] lemma prop2IX3_apply (ωBD : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) : prop2IX3 ωBD (q, v) =
    -(q 0 * (6 * q 0 * q 1 * v 0 + 3 * q 0 ^ 2 * v 1) - 3 * q 1 * (3 * q 0 ^ 2 * v 0 -
      (ωBD / q 1) * q 0 ^ 3 * v 1)) := by rfl

/-- Repaired Proposition 2 conservation law `I(X_4)` for `(κ, λ) = (1/2, 1)`. -/
def prop2IX4Repaired (ωBD F₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(-(x.1 0 / 3) * x.1 2 * (6 * x.1 0 * x.1 1 * x.2 0 + 3 * x.1 0 ^ 2 * x.2 1) + x.1 1 * x.1 2 *
    (3 * x.1 0 ^ 2 * x.2 0 - (ωBD / x.1 1) * x.1 0 ^ 3 * x.2 1) - (1 / F₀ ^ 2 * Real.log (x.1 0 /
    x.1 1 ^ (1 + ωBD))) * (x.1 0 ^ 3 * F₀ ^ 2 * x.1 1 * x.2 2))
@[simp] lemma prop2IX4Repaired_apply (ωBD F₀ : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    prop2IX4Repaired ωBD F₀ (q, v) = -(-(q 0 / 3) * q 2 * (6 * q 0 * q 1 * v 0 + 3 * q 0 ^ 2 * v 1)
      + q 1 * q 2 * (3 * q 0 ^ 2 * v 0 - (ωBD / q 1) * q 0 ^ 3 * v 1) - (1 / F₀ ^ 2 * Real.log
      (q 0 / q 1 ^ (1 + ωBD))) * (q 0 ^ 3 * F₀ ^ 2 * q 1 * v 2)) := by rfl

/-- Repaired Proposition 2 conservation law `I(\bar{X}_3)` for Model B parameters. -/
def prop2IX3BarRepaired (ωBD : ℝ) (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(x.1 1 ^ beta1 ωBD * x.1 0 ^ beta2 ωBD * ((6 * x.1 0 * x.1 1 * x.2 0 + 3 * x.1 0 ^ 2 * x.2 1) -
    6 / (3 + Real.sqrt (3 * (3 + 2 * ωBD))) * x.1 1 * (3 * x.1 0 * x.2 0 - (ωBD / x.1 1) *
    x.1 0 ^ 2 * x.2 1)))
@[simp] lemma prop2IX3BarRepaired_apply (ωBD : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    prop2IX3BarRepaired ωBD (q, v) = -(q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD * ((6 * q 0 * q 1 * v 0 +
      3 * q 0 ^ 2 * v 1) - 6 / (3 + Real.sqrt (3 * (3 + 2 * ωBD))) * q 1 * (3 * q 0 * v 0 -
      (ωBD / q 1) * q 0 ^ 2 * v 1))) := by rfl

/-- Repaired Proposition 2 conservation law `I(\bar{X}_4)` for Model B parameters. -/
def prop2IX4BarRepaired (ωBD : ℝ) (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(x.1 1 ^ beta1 ωBD * x.1 0 ^ beta2 ωBD * (-x.1 2 * (6 * x.1 0 * x.1 1 * x.2 0 + 3 * x.1 0 ^ 2 *
    x.2 1) + 6 / (3 + Real.sqrt (3 * (3 + 2 * ωBD))) * x.1 2 * x.1 1 * (3 * x.1 0 * x.2 0 -
    (ωBD / x.1 1) * x.1 0 ^ 2 * x.2 1) - 24 * (ωBD + 3 / 2) * x.1 0 ^ 2 * x.1 1 * x.2 2 /
    ((Real.sqrt (3 * (3 + 2 * ωBD)) + 1) * (3 + Real.sqrt (3 * (3 + 2 * ωBD))))))
@[simp] lemma prop2IX4BarRepaired_apply (ωBD : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    prop2IX4BarRepaired ωBD (q, v) = -(q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD * (-q 2 * (6 * q 0 * q 1 *
      v 0 + 3 * q 0 ^ 2 * v 1) + 6 / (3 + Real.sqrt (3 * (3 + 2 * ωBD))) * q 2 * q 1 * (3 * q 0 *
      v 0 - (ωBD / q 1) * q 0 ^ 2 * v 1) - 24 * (ωBD + 3 / 2) * q 0 ^ 2 * q 1 * v 2 /
      ((Real.sqrt (3 * (3 + 2 * ωBD)) + 1) * (3 + Real.sqrt (3 * (3 + 2 * ωBD)))))) := by rfl

/-- Repaired Proposition 2 conservation law `I(X_5)` for arbitrary `κ` and `λ = 1`. -/
def prop2IX5Repaired (ωBD F₀ κ : ℝ) (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ℝ := -(-(x.1 0 / 3) * (6 * x.1 0 * x.1 1 * x.2 0 + 3 * x.1 0 ^ 2 * x.2 1) + x.1 1 * (3 *
  x.1 0 ^ 2 * x.2 0 - (ωBD / x.1 1) * x.1 0 ^ 3 * x.2 1) - (1 / 2 - κ) * x.1 0 ^ 3 * F₀ ^ 2 *
  x.1 1 ^ (2 * κ) * x.1 2 * x.2 2)
@[simp] lemma prop2IX5Repaired_apply (ωBD F₀ κ : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    prop2IX5Repaired ωBD F₀ κ (q, v) = -(-(q 0 / 3) * (6 * q 0 * q 1 * v 0 + 3 * q 0 ^ 2 * v 1) +
      q 1 * (3 * q 0 ^ 2 * v 0 - (ωBD / q 1) * q 0 ^ 3 * v 1) - (1 / 2 - κ) * q 0 ^ 3 * F₀ ^ 2 *
      q 1 ^ (2 * κ) * q 2 * v 2) := by rfl

private lemma smul_mkConfig_eq_cons (s a φ ψ : ℝ) :
    s • mkConfig a φ ψ = mkConfig (s * a) (s * φ) (s * ψ) := by
  ext i; fin_cases i <;> simp [mkConfig_apply]
private lemma noetherIntegral_jordanPower_zero_ξ (ωBD F₀ V₀ κ lam t : ℝ) (q v : EuclideanSpace ℝ
    (Fin 3)) (η : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : noetherIntegral (fun
    _ ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam) 0 η 0 t (q, v) = -jordanVelDerivLM ωBD
    (powerCoupling F₀ κ) q v (η (t, q)) := by
  rw [noetherIntegral_zero_ξ, TauCeti.noetherCharge_apply, Pi.zero_apply, sub_zero, show (fun u ↦
    jordanPowerLagrangian ωBD F₀ V₀ κ lam (q, u)) = fun u ↦ jordanLagrangian ωBD (powerCoupling F₀
    κ) (powerPotential V₀ lam) (q, u) from funext fun u ↦ jordanPowerLagrangian_def ωBD F₀ V₀ κ lam
    (q, u), fderiv_jordanLagrangian_vel]
private lemma rpow_sq_eq_two_mul {x κ : ℝ} (hx : 0 < x) : (x ^ κ) ^ 2 = x ^ (2 * κ) := by
  rw [sq, ← Real.rpow_add hx, two_mul]

/-- `noetherIntegral` of `X_1 = ∂_t` equals `prop2IX1`. -/
theorem noetherIntegral_X1_eq (ωBD F₀ V₀ κ lam t : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    noetherIntegral (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam) symX1_t symX1_q (fun _ ↦ 0)
        t (q, v) = prop2IX1 ωBD F₀ V₀ κ lam (q, v) := by
  rw [show symX1_t = fun _ ↦ (1 : ℝ) from funext symX1_t_apply, show symX1_q = fun _ ↦
    (0 : EuclideanSpace ℝ (Fin 3)) from funext symX1_q_apply, show (fun _ : ℝ ↦
    jordanPowerLagrangian ωBD F₀ V₀ κ lam) = fun _ ↦ jordanLagrangian ωBD (powerCoupling F₀ κ)
    (powerPotential V₀ lam) from funext fun _ ↦ funext (jordanPowerLagrangian_def ωBD F₀ V₀ κ lam),
    noetherIntegral_jordan_X1, ← jordanPowerEnergy_def, prop2IX1_apply]

/-- `noetherIntegral` of `X_2 = ∂_ψ` equals `prop2IX2` on `positiveConfigDomain`. -/
theorem noetherIntegral_X2_eq (ωBD F₀ V₀ κ lam t : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) (v : EuclideanSpace ℝ (Fin 3)) : noetherIntegral (fun _ ↦
    jordanPowerLagrangian ωBD F₀ V₀ κ lam) 0 symX2_q 0 t (q, v) = prop2IX2 F₀ κ (q, v) := by
  rw [noetherIntegral_jordanPower_zero_ξ, symX2_q_apply, jordanVelDerivLM_apply,
    powerCoupling_apply, mul_pow, rpow_sq_eq_two_mul ((mem_positiveConfigDomain_iff q).mp hq).2]
  simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    prop2IX2_apply]; ring

/-- `TauCeti.noetherCharge` of `X_2 = ∂_ψ` equals `-prop2IX2` on `positiveConfigDomain`. -/
theorem noetherCharge_X2_eq (ωBD F₀ V₀ κ lam t : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) (v : EuclideanSpace ℝ (Fin 3)) : TauCeti.noetherCharge (fun _
    ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam) symX2_q 0 t (q, v) = -prop2IX2 F₀ κ (q, v) := by
  have h := noetherIntegral_X2_eq ωBD F₀ V₀ κ lam t hq v; rw [noetherIntegral_zero_ξ] at h; linarith

/-- `noetherIntegral` of `X_3` equals `prop2IX3`. -/
theorem noetherIntegral_X3_eq (ωBD F₀ V₀ t : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) : noetherIntegral
    (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ (1 / 2) 1) 0 symX3_q 0 t (q, v) = prop2IX3 ωBD (q,
    v) := by
  rw [noetherIntegral_jordanPower_zero_ξ, symX3_q_apply, jordanVelDerivLM_apply, prop2IX3_apply]
  simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- `noetherIntegral` of repaired `X_4` equals `prop2IX4Repaired` on `positiveConfigDomain`. -/
theorem noetherIntegral_X4Repaired_eq (ωBD F₀ V₀ t : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) (v : EuclideanSpace ℝ (Fin 3)) : noetherIntegral (fun _ ↦
    jordanPowerLagrangian ωBD F₀ V₀ (1 / 2) 1) 0 (symX4Repaired_q ωBD F₀) 0 t (q, v) =
    prop2IX4Repaired ωBD F₀ (q, v) := by
  rw [noetherIntegral_jordanPower_zero_ξ, symX4Repaired_q_apply, jordanVelDerivLM_apply,
    powerCoupling_apply, mul_pow, rpow_sq_eq_two_mul ((mem_positiveConfigDomain_iff q).mp hq).2,
    show (2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one, prop2IX4Repaired_apply]
  simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- `noetherIntegral` of repaired `\bar{X}_3` equals `prop2IX3BarRepaired`. -/
theorem noetherIntegral_X3BarRepaired_eq (ωBD F₀ V₀ t : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) (v : EuclideanSpace ℝ (Fin 3)) : noetherIntegral (fun _ ↦
    jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD) (modelBLam ωBD)) 0 (symX3BarRepaired_q ωBD)
    0 t (q, v) = prop2IX3BarRepaired ωBD (q, v) := by
  rw [noetherIntegral_jordanPower_zero_ξ, symX3BarRepaired_q_apply, smul_mkConfig_eq_cons,
    jordanVelDerivLM_apply, prop2IX3BarRepaired_apply]
  simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
    sub_zero]; field_simp [((mem_positiveConfigDomain_iff q).mp hq).1.ne']; ring

/-- `noetherIntegral` of repaired `\bar{X}_4` equals `prop2IX4BarRepaired` when `F₀ ≠ 0`. -/
theorem noetherIntegral_X4BarRepaired_eq (ωBD F₀ V₀ t : ℝ) (hF₀ : F₀ ≠ 0)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain) (v : EuclideanSpace ℝ (Fin 3)) :
    noetherIntegral (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD) (modelBLam ωBD)) 0
        (symX4BarRepaired_q ωBD F₀) 0 t (q, v) = prop2IX4BarRepaired ωBD (q, v) := by
  obtain ⟨hq0, hq1⟩ := (mem_positiveConfigDomain_iff q).mp hq
  have hpow : q 1 ^ (2 * modelBKappa ωBD) = q 1 / q 1 ^ (-(1 + Real.sqrt (3 * (3 + 2 * ωBD))) /
      2) := by rw [eq_div_iff (Real.rpow_pos_of_pos hq1 _).ne', ← Real.rpow_add hq1,
    show 2 * modelBKappa ωBD + -(1 + Real.sqrt (3 * (3 + 2 * ωBD))) / 2 = 1 by
      rw [modelBKappa_apply]; ring, Real.rpow_one]
  rw [noetherIntegral_jordanPower_zero_ξ, symX4BarRepaired_q_apply, smul_mkConfig_eq_cons,
    jordanVelDerivLM_apply, powerCoupling_apply, mul_pow, rpow_sq_eq_two_mul hq1, hpow,
    prop2IX4BarRepaired_apply]
  simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hq0.ne', hF₀, (by positivity : Real.sqrt (3 * (3 + 2 * ωBD)) + 1 ≠ 0),
    (by positivity : 3 + Real.sqrt (3 * (3 + 2 * ωBD)) ≠ 0),
    (Real.rpow_pos_of_pos hq1 (-(1 + Real.sqrt (3 * (3 + 2 * ωBD))) / 2)).ne']

/-- `noetherIntegral` of repaired `X_5` equals `prop2IX5Repaired` on `positiveConfigDomain`. -/
theorem noetherIntegral_X5Repaired_eq (ωBD F₀ V₀ κ t : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) (v : EuclideanSpace ℝ (Fin 3)) : noetherIntegral (fun _ ↦
    jordanPowerLagrangian ωBD F₀ V₀ κ 1) 0 (symX5Repaired_q κ) 0 t (q, v) = prop2IX5Repaired ωBD
    F₀ κ (q, v) := by
  rw [noetherIntegral_jordanPower_zero_ξ, symX5Repaired_q_apply, jordanVelDerivLM_apply,
    powerCoupling_apply, mul_pow, rpow_sq_eq_two_mul ((mem_positiveConfigDomain_iff q).mp hq).2,
    prop2IX5Repaired_apply]
  simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-! ### 2. Euler–Lagrange Bridge and Conservation Along Field-Equation Trajectories -/

private lemma hasDerivAt_powerCoupling {F₀ κ x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (powerCoupling F₀ κ) (F₀ * (κ * x ^ (κ - 1))) x :=
  (show powerCoupling F₀ κ = fun y : ℝ ↦ F₀ * y ^ κ from funext (powerCoupling_apply F₀ κ)) ▸
    (Real.hasDerivAt_rpow_const (Or.inl hx)).const_mul F₀
private lemma hasDerivAt_powerPotential {V₀ lam x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (powerPotential V₀ lam) (V₀ * lam * x ^ (lam - 1)) x :=
  (show powerPotential V₀ lam = fun y : ℝ ↦ V₀ * y ^ lam from funext (powerPotential_apply V₀
    lam)) ▸ ((Real.hasDerivAt_rpow_const (Or.inl hx)).const_mul V₀).congr_deriv (by ring)

/-- Any `C²` positive curve `(a, φ, ψ)` satisfying the Section 2 field equations with power-law
`F, V` solves the Euler–Lagrange equation of `jordanPowerLagrangian ωBD F₀ V₀ κ lam`. -/
theorem jordanPower_eulerLagrange_of_fieldEqs {ωBD F₀ V₀ κ lam : ℝ} {F2' V' a φ ψ : ℝ → ℝ} {t : ℝ}
    (hF₀ : F₀ ≠ 0) (ha_cd : ContDiffAt ℝ 2 a t) (hφ_cd : ContDiffAt ℝ 2 φ t)
    (hψ_cd : ContDiffAt ℝ 2 ψ t) (ha_pos : 0 < a t) (hφ_pos : 0 < φ t)
    (hF2' : F2' (φ t) = 2 * κ * F₀ ^ 2 * φ t ^ (2 * κ - 1)) (hV' : V' (φ t) = V₀ * lam * φ t ^
      (lam - 1)) (hsf : scaleFactorFieldEq ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) a φ ψ
      t) (hphi : scalarPhiFieldEqRepaired ωBD F2' V' a φ ψ t) (hpsi : scalarPsiFieldEq
      (powerCoupling F₀ κ) F2' a φ ψ t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam
        (curveOf a φ ψ s, u)) (mkConfig (deriv a s) (deriv φ s) (deriv ψ s)))
      (fderiv ℝ (fun y ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam
        (y, mkConfig (deriv a t) (deriv φ t) (deriv ψ t))) (curveOf a φ ψ t)) t := by
  have hF2'_eq : F2' (φ t) = 2 * powerCoupling F₀ κ (φ t) * (F₀ * (κ * φ t ^ (κ - 1))) := by
    rw [hF2', powerCoupling_apply, ← show φ t ^ κ * φ t ^ (κ - 1) = φ t ^ (2 * κ - 1) by
      rw [← Real.rpow_add hφ_pos]; congr 1; ring]; ring
  simp_rw [jordanPowerLagrangian_def]; exact (eulerLagrange_jordanLagrangian_iff ωBD
    (ha_cd.differentiableAt (by decide)) ha_cd.differentiableAt_deriv_two (hφ_cd.differentiableAt
    (by decide)) hφ_cd.differentiableAt_deriv_two hψ_cd.differentiableAt_deriv_two ha_pos.ne'
    hφ_pos.ne' (by rw [powerCoupling_apply]; exact mul_ne_zero hF₀ (Real.rpow_pos_of_pos hφ_pos
    _).ne') (hasDerivAt_powerCoupling hφ_pos.ne') (hV' ▸ hasDerivAt_powerPotential hφ_pos.ne')
    hF2'_eq).mpr ⟨hsf, hphi, hpsi⟩

private lemma curveOf_mem_pos {a φ ψ : ℝ → ℝ} {t : ℝ} (ha : 0 < a t) (hφ : 0 < φ t) :
    curveOf a φ ψ t ∈ positiveConfigDomain :=
  (mem_positiveConfigDomain_iff _).mpr ⟨by simpa using ha, by simpa using hφ⟩
private lemma differentiableAt_jordanPower_along {ωBD F₀ V₀ κ lam : ℝ} {a φ ψ : ℝ → ℝ} {t : ℝ}
    (hφ_pos : 0 < φ t) : DifferentiableAt ℝ (jordanPowerLagrangian ωBD F₀ V₀ κ lam) (curveOf a φ ψ
      t, mkConfig (deriv a t) (deriv φ t) (deriv ψ t)) :=
  (show jordanPowerLagrangian ωBD F₀ V₀ κ lam = jordanLagrangian ωBD (powerCoupling F₀ κ)
    (powerPotential V₀ lam) from funext (jordanPowerLagrangian_def ωBD F₀ V₀ κ lam)) ▸
    (hasFDerivAt_jordanLagrangian ωBD (by simpa using hφ_pos.ne') (curveOf_one a φ ψ t ▸
      hasDerivAt_powerCoupling hφ_pos.ne') (curveOf_one a φ ψ t ▸ hasDerivAt_powerPotential
      hφ_pos.ne')).differentiableAt
private lemma hasDerivAt_curveOf_of_cd {a φ ψ : ℝ → ℝ} {t : ℝ} (ha : ContDiffAt ℝ 2 a t)
    (hφ : ContDiffAt ℝ 2 φ t) (hψ : ContDiffAt ℝ 2 ψ t) : HasDerivAt (curveOf a φ ψ) (mkConfig
      (deriv a t) (deriv φ t) (deriv ψ t)) t :=
  hasDerivAt_curveOf (ha.differentiableAt (by decide)).hasDerivAt
    (hφ.differentiableAt (by decide)).hasDerivAt (hψ.differentiableAt (by decide)).hasDerivAt
private lemma curveOf_deriv_diff {a φ ψ : ℝ → ℝ} {t : ℝ} (ha : ContDiffAt ℝ 2 a t)
    (hφ : ContDiffAt ℝ 2 φ t) (hψ : ContDiffAt ℝ 2 ψ t) : DifferentiableAt ℝ (fun r ↦ mkConfig
      (deriv a r) (deriv φ r) (deriv ψ r)) t := by
  rw [show (fun r ↦ mkConfig (deriv a r) (deriv φ r) (deriv ψ r)) = curveOf (deriv a) (deriv φ)
    (deriv ψ) from funext fun r ↦ (curveOf_def _ _ _ r).symm]
  exact (hasDerivAt_curveOf ha.differentiableAt_deriv_two.hasDerivAt
    hφ.differentiableAt_deriv_two.hasDerivAt hψ.differentiableAt_deriv_two.hasDerivAt
    ).differentiableAt
private lemma prop2_conserved_zero_ξ {ωBD F₀ V₀ κ lam : ℝ}
    {η : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {I : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} {F2' V' a φ ψ : ℝ → ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s) (hF₀ : F₀ ≠ 0) (ha_cd : ∀ t ∈ s,
      ContDiffAt ℝ 2 a t) (hφ_cd : ∀ t ∈ s, ContDiffAt ℝ 2 φ t) (hψ_cd : ∀ t ∈ s, ContDiffAt ℝ 2
      ψ t) (ha_pos : ∀ t ∈ s, 0 < a t) (hφ_pos : ∀ t ∈ s, 0 < φ t) (hF2' : ∀ t ∈ s, F2' (φ t) =
      2 * κ * F₀ ^ 2 * φ t ^ (2 * κ - 1)) (hV' : ∀ t ∈ s, V' (φ t) = V₀ * lam * φ t ^ (lam - 1))
    (hsf : ∀ t ∈ s, scaleFactorFieldEq ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) a φ ψ t)
    (hphi : ∀ t ∈ s, scalarPhiFieldEqRepaired ωBD F2' V' a φ ψ t) (hpsi : ∀ t ∈ s, scalarPsiFieldEq
      (powerCoupling F₀ κ) F2' a φ ψ t) (hη : ∀ t ∈ s, DifferentiableAt ℝ η (t, curveOf a φ ψ t))
    (hsym : ∀ t ∈ s, isNoetherSymmetry (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam) 0 η 0 t
      (curveOf a φ ψ t, mkConfig (deriv a t) (deriv φ t) (deriv ψ t))) (hI : ∀ r, curveOf a φ ψ r ∈
      positiveConfigDomain → noetherIntegral (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam) 0 η 0
      r (curveOf a φ ψ r, mkConfig (deriv a r) (deriv φ r) (deriv ψ r)) = I (curveOf a φ ψ r,
      mkConfig (deriv a r) (deriv φ r) (deriv ψ r))) : (∀ t ∈ s, HasDerivAt (fun r ↦ I (curveOf a
      φ ψ r, mkConfig (deriv a r) (deriv φ r) (deriv ψ r))) 0 t) ∧ (∀ t₀ ∈ s, ∀ t₁ ∈ s, I
      (curveOf a φ ψ t₀, mkConfig (deriv a t₀) (deriv φ t₀) (deriv ψ t₀)) = I (curveOf a φ ψ t₁,
      mkConfig (deriv a t₁) (deriv φ t₁) (deriv ψ t₁))) := by
  have hc t ht := hasDerivAt_curveOf_of_cd (ha_cd t ht) (hφ_cd t ht) (hψ_cd t ht)
  have hEL t ht := jordanPower_eulerLagrange_of_fieldEqs hF₀ (ha_cd t ht) (hφ_cd t ht) (hψ_cd t ht)
    (ha_pos t ht) (hφ_pos t ht) (hF2' t ht) (hV' t ht) (hsf t ht) (hphi t ht) (hpsi t ht)
  have hL t ht := differentiableAt_jordanPower_along (ωBD := ωBD) (F₀ := F₀) (V₀ := V₀)
    (κ := κ) (lam := lam) (a := a) (φ := φ) (ψ := ψ) (hφ_pos t ht)
  refine ⟨fun t ht ↦ (hasDerivAt_noetherIntegral_zero_ξ (hc t ht) (hEL t ht) (hL t ht) (hη t ht)
    (differentiableAt_const (0 : ℝ)) (hsym t ht)).congr_of_eventuallyEq (by
      filter_upwards [continuousAt_const.eventually_lt (ha_cd t ht).continuousAt (ha_pos t ht),
        continuousAt_const.eventually_lt (hφ_cd t ht).continuousAt (hφ_pos t ht)] with r har hφr
      exact (hI r (curveOf_mem_pos har hφr)).symm), fun t₀ h₀ t₁ h₁ ↦ ?_⟩
  rw [← hI t₀ (curveOf_mem_pos (ha_pos t₀ h₀) (hφ_pos t₀ h₀)), ← hI t₁ (curveOf_mem_pos
    (ha_pos t₁ h₁) (hφ_pos t₁ h₁))]; exact noetherIntegral_zero_ξ_eq_of_eulerLagrange hs hs' hc hEL
    hL hη (fun _ _ ↦ differentiableAt_const (0 : ℝ)) hsym h₀ h₁
private lemma f2'_half_eq (F₀ x : ℝ) :
    F₀ ^ 2 = 2 * (1 / 2 : ℝ) * F₀ ^ 2 * x ^ (2 * (1 / 2 : ℝ) - 1) := by norm_num
private lemma v'_one_eq_at (V₀ x : ℝ) : V₀ = V₀ * (1 : ℝ) * x ^ ((1 : ℝ) - 1) := by norm_num

/-- Conservation of `prop2IX1` (`I(X_1) = E_H`) along any `C²` positive solution on `s`. -/
theorem prop2IX1_conserved_of_fieldEqs {ωBD F₀ V₀ κ lam : ℝ} {a φ ψ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hs' : IsPreconnected s) (hF₀ : F₀ ≠ 0) (ha_cd : ∀ t ∈ s, ContDiffAt ℝ 2 a t)
    (hφ_cd : ∀ t ∈ s, ContDiffAt ℝ 2 φ t) (hψ_cd : ∀ t ∈ s, ContDiffAt ℝ 2 ψ t)
    (ha_pos : ∀ t ∈ s, 0 < a t) (hφ_pos : ∀ t ∈ s, 0 < φ t) (hsf : ∀ t ∈ s, scaleFactorFieldEq
      ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) a φ ψ t) (hphi : ∀ t ∈ s,
      scalarPhiFieldEqRepaired ωBD (fun x ↦ 2 * κ * F₀ ^ 2 * x ^ (2 * κ - 1)) (fun x ↦ V₀ * lam *
      x ^ (lam - 1)) a φ ψ t) (hpsi : ∀ t ∈ s, scalarPsiFieldEq (powerCoupling F₀ κ) (fun x ↦ 2 *
      κ * F₀ ^ 2 * x ^ (2 * κ - 1)) a φ ψ t) :
    (∀ t ∈ s, HasDerivAt (fun r ↦ prop2IX1 ωBD F₀ V₀ κ lam (curveOf a φ ψ r, mkConfig (deriv a r)
      (deriv φ r) (deriv ψ r))) 0 t) ∧ (∀ t₀ ∈ s, ∀ t₁ ∈ s, prop2IX1 ωBD F₀ V₀ κ lam
      (curveOf a φ ψ t₀, mkConfig (deriv a t₀) (deriv φ t₀) (deriv ψ t₀)) = prop2IX1 ωBD F₀ V₀ κ
      lam (curveOf a φ ψ t₁, mkConfig (deriv a t₁) (deriv φ t₁) (deriv ψ t₁))) := by
  have hd : ∀ t ∈ s, HasDerivAt (fun r ↦ prop2IX1 ωBD F₀ V₀ κ lam (curveOf a φ ψ r, mkConfig
      (deriv a r) (deriv φ r) (deriv ψ r))) 0 t := fun t ht ↦ (hasDerivAt_noetherIntegral
    (hasDerivAt_curveOf_of_cd (ha_cd t ht) (hφ_cd t ht) (hψ_cd t ht)) (curveOf_deriv_diff
    (ha_cd t ht) (hφ_cd t ht) (hψ_cd t ht)) (jordanPower_eulerLagrange_of_fieldEqs hF₀ (ha_cd t ht)
    (hφ_cd t ht) (hψ_cd t ht) (ha_pos t ht) (hφ_pos t ht) rfl rfl (hsf t ht) (hphi t ht) (hpsi t
    ht)) ((differentiableAt_jordanPower_along (hφ_pos t ht)).comp (t, (curveOf a φ ψ t, mkConfig
    (deriv a t) (deriv φ t) (deriv ψ t))) (differentiableAt_id (𝕜 := ℝ)).snd)
    (differentiableAt_symX1_t _) (differentiableAt_symX1_q _) (differentiableAt_const (0 : ℝ))
    (isNoetherSymmetry_X1 ωBD F₀ V₀ κ lam t _ _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ (noetherIntegral_X1_eq ωBD F₀ V₀ κ lam r _ _).symm)
  exact ⟨hd, fun t₀ h₀ t₁ h₁ ↦ hs.is_const_of_deriv_eq_zero hs' (fun t ht ↦
    (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ (hd t ht).deriv) h₀ h₁⟩

/-- Global conservation of `prop2IX1` via `noetherIntegral_timeTranslation_eq_of_eulerLagrange`. -/
theorem prop2IX1_global_eq_of_fieldEqs {ωBD F₀ V₀ κ lam : ℝ} {a φ ψ : ℝ → ℝ} (hF₀ : F₀ ≠ 0)
    (ha_cd : ∀ t, ContDiffAt ℝ 2 a t) (hφ_cd : ∀ t, ContDiffAt ℝ 2 φ t) (hψ_cd : ∀ t,
      ContDiffAt ℝ 2 ψ t) (ha_pos : ∀ t, 0 < a t) (hφ_pos : ∀ t, 0 < φ t) (hsf : ∀ t,
      scaleFactorFieldEq ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) a φ ψ t) (hphi : ∀ t,
      scalarPhiFieldEqRepaired ωBD (fun x ↦ 2 * κ * F₀ ^ 2 * x ^ (2 * κ - 1)) (fun x ↦ V₀ * lam *
      x ^ (lam - 1)) a φ ψ t) (hpsi : ∀ t, scalarPsiFieldEq (powerCoupling F₀ κ) (fun x ↦ 2 * κ *
      F₀ ^ 2 * x ^ (2 * κ - 1)) a φ ψ t) (s t : ℝ) : prop2IX1 ωBD F₀ V₀ κ lam (curveOf a φ ψ s,
    mkConfig (deriv a s) (deriv φ s) (deriv ψ s)) = prop2IX1 ωBD F₀ V₀ κ lam (curveOf a φ ψ t,
    mkConfig (deriv a t) (deriv φ t) (deriv ψ t)) := by
  rw [← noetherIntegral_X1_eq ωBD F₀ V₀ κ lam s, ← noetherIntegral_X1_eq ωBD F₀ V₀ κ lam t,
    show symX1_t = fun _ ↦ (1 : ℝ) from funext symX1_t_apply, show symX1_q = fun _ ↦
      (0 : EuclideanSpace ℝ (Fin 3)) from funext symX1_q_apply]
  exact noetherIntegral_timeTranslation_eq_of_eulerLagrange (fun r ↦ hasDerivAt_curveOf_of_cd
    (ha_cd r) (hφ_cd r) (hψ_cd r)) (fun r ↦ jordanPower_eulerLagrange_of_fieldEqs hF₀ (ha_cd r)
    (hφ_cd r) (hψ_cd r) (ha_pos r) (hφ_pos r) rfl rfl (hsf r) (hphi r) (hpsi r)) (fun r ↦
    differentiableAt_jordanPower_along (hφ_pos r)) (fun r ↦ curveOf_deriv_diff (ha_cd r) (hφ_cd r)
    (hψ_cd r)) s t

/-- Conservation of `prop2IX2` (`I(X_2)`) along any `C²` positive solution on `s`. -/
theorem prop2IX2_conserved_of_fieldEqs {ωBD F₀ V₀ κ lam : ℝ} {a φ ψ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hs' : IsPreconnected s) (hF₀ : F₀ ≠ 0) (ha_cd : ∀ t ∈ s, ContDiffAt ℝ 2 a t)
    (hφ_cd : ∀ t ∈ s, ContDiffAt ℝ 2 φ t) (hψ_cd : ∀ t ∈ s, ContDiffAt ℝ 2 ψ t) (ha_pos : ∀ t ∈ s,
      0 < a t) (hφ_pos : ∀ t ∈ s, 0 < φ t) (hsf : ∀ t ∈ s, scaleFactorFieldEq ωBD (powerCoupling F₀
      κ) (powerPotential V₀ lam) a φ ψ t) (hphi : ∀ t ∈ s, scalarPhiFieldEqRepaired ωBD (fun x ↦
      2 * κ * F₀ ^ 2 * x ^ (2 * κ - 1)) (fun x ↦ V₀ * lam * x ^ (lam - 1)) a φ ψ t) (hpsi : ∀ t ∈
      s, scalarPsiFieldEq (powerCoupling F₀ κ) (fun x ↦ 2 * κ * F₀ ^ 2 * x ^ (2 * κ - 1)) a φ ψ t) :
    (∀ t ∈ s, HasDerivAt (fun r ↦ prop2IX2 F₀ κ (curveOf a φ ψ r, mkConfig (deriv a r) (deriv φ r)
      (deriv ψ r))) 0 t) ∧ (∀ t₀ ∈ s, ∀ t₁ ∈ s, prop2IX2 F₀ κ (curveOf a φ ψ t₀, mkConfig
      (deriv a t₀) (deriv φ t₀) (deriv ψ t₀)) = prop2IX2 F₀ κ (curveOf a φ ψ t₁, mkConfig
      (deriv a t₁) (deriv φ t₁) (deriv ψ t₁))) :=
  prop2_conserved_zero_ξ hs hs' hF₀ ha_cd hφ_cd hψ_cd ha_pos hφ_pos (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    hsf hphi hpsi (fun _ _ ↦ differentiableAt_symX2_q _) (fun t ht ↦ isNoetherSymmetry_X2 ωBD F₀ V₀
    κ lam t (curveOf_mem_pos (ha_pos t ht) (hφ_pos t ht)) _) (fun r hr ↦ noetherIntegral_X2_eq ωBD
    F₀ V₀ κ lam r hr _)

/-- Conservation of `prop2IX3` (`I(X_3)`) along any `C²` positive Model A solution on `s`. -/
theorem prop2IX3_conserved_of_fieldEqs {ωBD F₀ V₀ : ℝ} {a φ ψ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hs' : IsPreconnected s) (hF₀ : F₀ ≠ 0) (ha_cd : ∀ t ∈ s, ContDiffAt ℝ 2 a t)
    (hφ_cd : ∀ t ∈ s, ContDiffAt ℝ 2 φ t) (hψ_cd : ∀ t ∈ s, ContDiffAt ℝ 2 ψ t) (ha_pos : ∀ t ∈ s,
      0 < a t) (hφ_pos : ∀ t ∈ s, 0 < φ t) (hsf : ∀ t ∈ s, scaleFactorFieldEq ωBD (powerCoupling F₀
      (1 / 2)) (powerPotential V₀ 1) a φ ψ t) (hphi : ∀ t ∈ s, scalarPhiFieldEqRepaired ωBD (fun _ ↦
      F₀ ^ 2) (fun _ ↦ V₀) a φ ψ t) (hpsi : ∀ t ∈ s, scalarPsiFieldEq (powerCoupling F₀ (1 / 2))
      (fun _ ↦ F₀ ^ 2) a φ ψ t) :
    (∀ t ∈ s, HasDerivAt (fun r ↦ prop2IX3 ωBD (curveOf a φ ψ r, mkConfig (deriv a r) (deriv φ r)
      (deriv ψ r))) 0 t) ∧ (∀ t₀ ∈ s, ∀ t₁ ∈ s, prop2IX3 ωBD (curveOf a φ ψ t₀, mkConfig
      (deriv a t₀) (deriv φ t₀) (deriv ψ t₀)) = prop2IX3 ωBD (curveOf a φ ψ t₁, mkConfig
      (deriv a t₁) (deriv φ t₁) (deriv ψ t₁))) :=
  prop2_conserved_zero_ξ hs hs' hF₀ ha_cd hφ_cd hψ_cd ha_pos hφ_pos (fun _ _ ↦ f2'_half_eq F₀ _)
    (fun _ _ ↦ v'_one_eq_at V₀ _) hsf hphi hpsi (fun _ _ ↦ differentiableAt_symX3_q _) (fun t ht ↦
    isNoetherSymmetry_X3 ωBD F₀ V₀ t (curveOf_mem_pos (ha_pos t ht) (hφ_pos t ht)) _) (fun r _ ↦
    noetherIntegral_X3_eq ωBD F₀ V₀ r _ _)

/-- Conservation of `prop2IX4Repaired` (`I(X_4)`) along any `C²` positive Model A solution. -/
theorem prop2IX4Repaired_conserved_of_fieldEqs {ωBD F₀ V₀ : ℝ} {a φ ψ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hs' : IsPreconnected s) (hF₀ : F₀ ≠ 0) (ha_cd : ∀ t ∈ s, ContDiffAt ℝ 2 a t)
    (hφ_cd : ∀ t ∈ s, ContDiffAt ℝ 2 φ t) (hψ_cd : ∀ t ∈ s, ContDiffAt ℝ 2 ψ t) (ha_pos : ∀ t ∈ s,
      0 < a t) (hφ_pos : ∀ t ∈ s, 0 < φ t) (hsf : ∀ t ∈ s, scaleFactorFieldEq ωBD (powerCoupling F₀
      (1 / 2)) (powerPotential V₀ 1) a φ ψ t) (hphi : ∀ t ∈ s, scalarPhiFieldEqRepaired ωBD (fun _ ↦
      F₀ ^ 2) (fun _ ↦ V₀) a φ ψ t) (hpsi : ∀ t ∈ s, scalarPsiFieldEq (powerCoupling F₀ (1 / 2))
      (fun _ ↦ F₀ ^ 2) a φ ψ t) :
    (∀ t ∈ s, HasDerivAt (fun r ↦ prop2IX4Repaired ωBD F₀ (curveOf a φ ψ r, mkConfig (deriv a r)
      (deriv φ r) (deriv ψ r))) 0 t) ∧ (∀ t₀ ∈ s, ∀ t₁ ∈ s, prop2IX4Repaired ωBD F₀
      (curveOf a φ ψ t₀, mkConfig (deriv a t₀) (deriv φ t₀) (deriv ψ t₀)) = prop2IX4Repaired ωBD F₀
      (curveOf a φ ψ t₁, mkConfig (deriv a t₁) (deriv φ t₁) (deriv ψ t₁))) :=
  prop2_conserved_zero_ξ hs hs' hF₀ ha_cd hφ_cd hψ_cd ha_pos hφ_pos (fun _ _ ↦ f2'_half_eq F₀ _)
    (fun _ _ ↦ v'_one_eq_at V₀ _) hsf hphi hpsi (fun t ht ↦ differentiableAt_symX4Repaired_q ωBD F₀
    (curveOf_mem_pos (ha_pos t ht) (hφ_pos t ht))) (fun t ht ↦ isNoetherSymmetry_X4Repaired ωBD F₀
    V₀ t hF₀ (curveOf_mem_pos (ha_pos t ht) (hφ_pos t ht)) _) (fun r hr ↦
    noetherIntegral_X4Repaired_eq ωBD F₀ V₀ r hr _)

/-- Conservation of `prop2IX3BarRepaired` along any `C²` positive Model B solution (`0 < 3+2ω`). -/
theorem prop2IX3BarRepaired_conserved_of_fieldEqs {ωBD F₀ V₀ : ℝ} {a φ ψ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hs' : IsPreconnected s) (hω : 0 < 3 + 2 * ωBD) (hF₀ : F₀ ≠ 0) (ha_cd : ∀ t ∈
      s, ContDiffAt ℝ 2 a t) (hφ_cd : ∀ t ∈ s, ContDiffAt ℝ 2 φ t) (hψ_cd : ∀ t ∈ s, ContDiffAt ℝ 2
      ψ t) (ha_pos : ∀ t ∈ s, 0 < a t) (hφ_pos : ∀ t ∈ s, 0 < φ t) (hsf : ∀ t ∈ s,
      scaleFactorFieldEq ωBD (powerCoupling F₀ (modelBKappa ωBD)) (powerPotential V₀ (modelBLam
      ωBD)) a φ ψ t) (hphi : ∀ t ∈ s, scalarPhiFieldEqRepaired ωBD (fun x ↦ 2 * modelBKappa ωBD * F₀
      ^ 2 * x ^ (2 * modelBKappa ωBD - 1)) (fun x ↦ V₀ * modelBLam ωBD * x ^ (modelBLam ωBD - 1)) a
      φ ψ t) (hpsi : ∀ t ∈ s, scalarPsiFieldEq (powerCoupling F₀ (modelBKappa ωBD)) (fun x ↦ 2 *
      modelBKappa ωBD * F₀ ^ 2 * x ^ (2 * modelBKappa ωBD - 1)) a φ ψ t) :
    (∀ t ∈ s, HasDerivAt (fun r ↦ prop2IX3BarRepaired ωBD (curveOf a φ ψ r, mkConfig (deriv a r)
      (deriv φ r) (deriv ψ r))) 0 t) ∧ (∀ t₀ ∈ s, ∀ t₁ ∈ s, prop2IX3BarRepaired ωBD
      (curveOf a φ ψ t₀, mkConfig (deriv a t₀) (deriv φ t₀) (deriv ψ t₀)) = prop2IX3BarRepaired ωBD
      (curveOf a φ ψ t₁, mkConfig (deriv a t₁) (deriv φ t₁) (deriv ψ t₁))) :=
  prop2_conserved_zero_ξ hs hs' hF₀ ha_cd hφ_cd hψ_cd ha_pos hφ_pos (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    hsf hphi hpsi (fun t ht ↦ differentiableAt_symX3BarRepaired_q ωBD (curveOf_mem_pos
    (ha_pos t ht) (hφ_pos t ht))) (fun t ht ↦ isNoetherSymmetry_X3BarRepaired ωBD F₀ V₀ t hω
    (curveOf_mem_pos (ha_pos t ht) (hφ_pos t ht)) _) (fun r hr ↦ noetherIntegral_X3BarRepaired_eq
    ωBD F₀ V₀ r hr _)

/-- Conservation of `prop2IX4BarRepaired` along any `C²` positive Model B solution (`0 < 3+2ω`). -/
theorem prop2IX4BarRepaired_conserved_of_fieldEqs {ωBD F₀ V₀ : ℝ} {a φ ψ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hs' : IsPreconnected s) (hω : 0 < 3 + 2 * ωBD) (hF₀ : F₀ ≠ 0) (ha_cd : ∀ t ∈
      s, ContDiffAt ℝ 2 a t) (hφ_cd : ∀ t ∈ s, ContDiffAt ℝ 2 φ t) (hψ_cd : ∀ t ∈ s, ContDiffAt ℝ 2
      ψ t) (ha_pos : ∀ t ∈ s, 0 < a t) (hφ_pos : ∀ t ∈ s, 0 < φ t) (hsf : ∀ t ∈ s,
      scaleFactorFieldEq ωBD (powerCoupling F₀ (modelBKappa ωBD)) (powerPotential V₀ (modelBLam
      ωBD)) a φ ψ t) (hphi : ∀ t ∈ s, scalarPhiFieldEqRepaired ωBD (fun x ↦ 2 * modelBKappa ωBD * F₀
      ^ 2 * x ^ (2 * modelBKappa ωBD - 1)) (fun x ↦ V₀ * modelBLam ωBD * x ^ (modelBLam ωBD - 1)) a
      φ ψ t) (hpsi : ∀ t ∈ s, scalarPsiFieldEq (powerCoupling F₀ (modelBKappa ωBD)) (fun x ↦ 2 *
      modelBKappa ωBD * F₀ ^ 2 * x ^ (2 * modelBKappa ωBD - 1)) a φ ψ t) :
    (∀ t ∈ s, HasDerivAt (fun r ↦ prop2IX4BarRepaired ωBD (curveOf a φ ψ r, mkConfig (deriv a r)
      (deriv φ r) (deriv ψ r))) 0 t) ∧ (∀ t₀ ∈ s, ∀ t₁ ∈ s, prop2IX4BarRepaired ωBD
      (curveOf a φ ψ t₀, mkConfig (deriv a t₀) (deriv φ t₀) (deriv ψ t₀)) = prop2IX4BarRepaired ωBD
      (curveOf a φ ψ t₁, mkConfig (deriv a t₁) (deriv φ t₁) (deriv ψ t₁))) :=
  prop2_conserved_zero_ξ hs hs' hF₀ ha_cd hφ_cd hψ_cd ha_pos hφ_pos (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    hsf hphi hpsi (fun t ht ↦ differentiableAt_symX4BarRepaired_q ωBD F₀ (curveOf_mem_pos
    (ha_pos t ht) (hφ_pos t ht))) (fun t ht ↦ isNoetherSymmetry_X4BarRepaired ωBD F₀ V₀ t hω hF₀
    (curveOf_mem_pos (ha_pos t ht) (hφ_pos t ht)) _) (fun r hr ↦ noetherIntegral_X4BarRepaired_eq
    ωBD F₀ V₀ r hF₀ hr _)

/-- Conservation of `prop2IX5Repaired` (`I(X_5)`) along any `C²` positive solution with `λ = 1`. -/
theorem prop2IX5Repaired_conserved_of_fieldEqs {ωBD F₀ V₀ κ : ℝ} {a φ ψ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hs' : IsPreconnected s) (hF₀ : F₀ ≠ 0) (ha_cd : ∀ t ∈ s, ContDiffAt ℝ 2 a t)
    (hφ_cd : ∀ t ∈ s, ContDiffAt ℝ 2 φ t) (hψ_cd : ∀ t ∈ s, ContDiffAt ℝ 2 ψ t) (ha_pos : ∀ t ∈ s,
      0 < a t) (hφ_pos : ∀ t ∈ s, 0 < φ t) (hsf : ∀ t ∈ s, scaleFactorFieldEq ωBD (powerCoupling F₀
      κ) (powerPotential V₀ 1) a φ ψ t) (hphi : ∀ t ∈ s, scalarPhiFieldEqRepaired ωBD (fun x ↦ 2 * κ
      * F₀ ^ 2 * x ^ (2 * κ - 1)) (fun _ ↦ V₀) a φ ψ t) (hpsi : ∀ t ∈ s, scalarPsiFieldEq
      (powerCoupling F₀ κ) (fun x ↦ 2 * κ * F₀ ^ 2 * x ^ (2 * κ - 1)) a φ ψ t) :
    (∀ t ∈ s, HasDerivAt (fun r ↦ prop2IX5Repaired ωBD F₀ κ (curveOf a φ ψ r, mkConfig (deriv a r)
      (deriv φ r) (deriv ψ r))) 0 t) ∧ (∀ t₀ ∈ s, ∀ t₁ ∈ s, prop2IX5Repaired ωBD F₀ κ
      (curveOf a φ ψ t₀, mkConfig (deriv a t₀) (deriv φ t₀) (deriv ψ t₀)) = prop2IX5Repaired ωBD F₀
      κ (curveOf a φ ψ t₁, mkConfig (deriv a t₁) (deriv φ t₁) (deriv ψ t₁))) :=
  prop2_conserved_zero_ξ hs hs' hF₀ ha_cd hφ_cd hψ_cd ha_pos hφ_pos (fun _ _ ↦ rfl) (fun _ _ ↦
    v'_one_eq_at V₀ _) hsf hphi hpsi (fun _ _ ↦ differentiableAt_symX5Repaired_q κ _) (fun t ht ↦
    isNoetherSymmetry_X5Repaired ωBD F₀ V₀ κ t (curveOf_mem_pos (ha_pos t ht) (hφ_pos t ht)) _)
    (fun r hr ↦ noetherIntegral_X5Repaired_eq ωBD F₀ V₀ κ r hr _)

/-! ### 3. Literal Proposition 2 Expressions and Case-1 Errata -/

/-- Literal Proposition 2 expression for `I(X_4)` (lines 387–390). -/
def prop2IX4Literal (ωBD κ : ℝ) (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(x.1 0 / 3) * x.1 2 * (6 * x.1 0 * x.1 1 * x.2 0 + 3 * x.1 0 ^ 2 * x.2 1) + x.1 1 * x.1 2 *
    (3 * x.1 0 ^ 2 * x.2 0 - (ωBD / x.1 1) * x.1 0 ^ 3 * x.2 1) +
    2 * x.1 0 ^ 3 * x.1 1 ^ (2 * κ) * x.2 2 * Real.log (x.1 0 / x.1 1 ^ (1 + ωBD))
@[simp] lemma prop2IX4Literal_apply (ωBD κ : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    prop2IX4Literal ωBD κ (q, v) = -(q 0 / 3) * q 2 * (6 * q 0 * q 1 * v 0 + 3 * q 0 ^ 2 * v 1) +
      q 1 * q 2 * (3 * q 0 ^ 2 * v 0 - (ωBD / q 1) * q 0 ^ 3 * v 1) +
      2 * q 0 ^ 3 * q 1 ^ (2 * κ) * v 2 * Real.log (q 0 / q 1 ^ (1 + ωBD)) := by rfl

/-- Literal Proposition 2 expression for `I(\bar{X}_3)` (lines 396–399). -/
def prop2IX3BarLiteral (ωBD : ℝ) (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x.1 1 ^ beta1 ωBD * x.1 0 ^ beta2 ωBD * ((6 * x.1 0 * x.1 1 * x.2 0 + 3 * x.1 0 ^ 2 * x.2 1) -
    6 / Real.sqrt (3 * (3 + 2 * ωBD)) * x.1 1 * (3 * x.1 0 * x.2 0 - (ωBD / x.1 1) * x.1 0 ^ 2 *
    x.2 1))
@[simp] lemma prop2IX3BarLiteral_apply (ωBD : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    prop2IX3BarLiteral ωBD (q, v) = q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD * ((6 * q 0 * q 1 * v 0 +
      3 * q 0 ^ 2 * v 1) - 6 / Real.sqrt (3 * (3 + 2 * ωBD)) * q 1 * (3 * q 0 * v 0 - (ωBD / q 1)
      * q 0 ^ 2 * v 1)) := by rfl

/-- Literal Proposition 2 expression for `I(\bar{X}_4)` (lines 402–407). -/
def prop2IX4BarLiteral (ωBD κ : ℝ) (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ℝ := x.1 1 ^ beta1 ωBD * x.1 0 ^ beta2 ωBD * (-x.1 2 * (6 * x.1 0 * x.1 1 * x.2 0 + 3 * x.1 0
    ^ 2 * x.2 1) + x.1 2 * x.1 1 * (3 * x.1 0 * x.2 0 - (ωBD / x.1 1) * x.1 0 ^ 2 * x.2 1) +
    8 * (ωBD + 3 / 2) * x.1 0 ^ 2 * x.2 2 / (Real.sqrt (3 * (3 + 2 * ωBD)) + 1) *
    x.1 1 ^ (2 * κ - (1 + Real.sqrt (3 * (3 + 2 * ωBD))) / 2))
@[simp] lemma prop2IX4BarLiteral_apply (ωBD κ : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    prop2IX4BarLiteral ωBD κ (q, v) = q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD * (-q 2 * (6 * q 0 * q 1 *
      v 0 + 3 * q 0 ^ 2 * v 1) + q 2 * q 1 * (3 * q 0 * v 0 - (ωBD / q 1) * q 0 ^ 2 * v 1) +
      8 * (ωBD + 3 / 2) * q 0 ^ 2 * v 2 / (Real.sqrt (3 * (3 + 2 * ωBD)) + 1) *
      q 1 ^ (2 * κ - (1 + Real.sqrt (3 * (3 + 2 * ωBD))) / 2)) := by rfl

/-- Literal Proposition 2 expression for `I(X_5)` (lines 412–415). -/
def prop2IX5Literal (ωBD κ : ℝ) (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(x.1 0 / 3) * (6 * x.1 0 * x.1 1 * x.2 0 + 3 * x.1 0 ^ 2 * x.2 1) + x.1 1 * (3 * x.1 0 ^ 2 *
    x.2 0 - (ωBD / x.1 1) * x.1 0 ^ 3 * x.2 1) - (Real.sqrt (3 * (3 + 2 * ωBD)) + 1) / 4 *
    x.1 1 ^ (2 * κ) * x.1 2 * x.2 2
@[simp] lemma prop2IX5Literal_apply (ωBD κ : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    prop2IX5Literal ωBD κ (q, v) = -(q 0 / 3) * (6 * q 0 * q 1 * v 0 + 3 * q 0 ^ 2 * v 1) + q 1 *
      (3 * q 0 ^ 2 * v 0 - (ωBD / q 1) * q 0 ^ 3 * v 1) - (Real.sqrt (3 * (3 + 2 * ωBD)) + 1) / 4
      * q 1 ^ (2 * κ) * q 2 * v 2 := by rfl

/-- Case-1 erratum (L393): `κ_lit = √(3(3+2ω))/2 + 3/4 ≠ modelBKappa ω` at `ω = 0`. -/
theorem erratum_prop2KappaLiteral_ne : modelBKappaLiteral 0 ≠ modelBKappa 0 := by
  have hs : Real.sqrt (3 * (3 + 2 * (0 : ℝ))) = 3 := by
    rw [show (3 * (3 + 2 * (0 : ℝ)) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [modelBKappaLiteral_def, modelBKappa_def, modelBSq_def, hs]; norm_num

private lemma contDiffAt_exp_mul (c t : ℝ) : ContDiffAt ℝ 2 (fun s ↦ Real.exp (c * s)) t :=
  (contDiff_const (n := (2 : WithTop ℕ∞)).mul contDiff_id).exp.contDiffAt
private lemma deriv_exp_mul_c (c t : ℝ) : deriv (fun s ↦ Real.exp (c * s)) t = c * Real.exp (c *
    t) := ((((hasDerivAt_id' t).const_mul c).exp).congr_deriv (by simp only [mul_one]; ring)).deriv
private lemma deriv2_exp_mul_c (c t : ℝ) :
    deriv (deriv (fun s ↦ Real.exp (c * s))) t = c ^ 2 * Real.exp (c * t) := by
  rw [funext (deriv_exp_mul_c c)]; exact (((((hasDerivAt_id' t).const_mul c).exp).const_mul
    c).congr_deriv (by simp only [mul_one]; ring)).deriv

/-- Case-1 erratum (`I(X_4)`): `prop2IX4Literal` (L387–390) is not conserved along
`(exp t, exp(-3t), t)` at `ω_BD = -7/3, F₀ = 3, V₀ = 0`. -/
theorem erratum_prop2IX4Literal_false :
    ∃ (ωBD F₀ V₀ : ℝ) (a φ ψ : ℝ → ℝ), (∀ t, ContDiffAt ℝ 2 a t ∧ ContDiffAt ℝ 2 φ t ∧
      ContDiffAt ℝ 2 ψ t) ∧ (∀ t, 0 < a t ∧ 0 < φ t) ∧ (∀ t, hamiltonianConstraintEq ωBD
      (powerCoupling F₀ (1 / 2)) (powerPotential V₀ 1) a φ ψ t ∧ scaleFactorFieldEq ωBD
      (powerCoupling F₀ (1 / 2)) (powerPotential V₀ 1) a φ ψ t ∧ scalarPhiFieldEqRepaired ωBD
      (fun _ ↦ F₀ ^ 2) (fun _ ↦ V₀) a φ ψ t ∧ scalarPsiFieldEq (powerCoupling F₀ (1 / 2)) (fun _
      ↦ F₀ ^ 2) a φ ψ t) ∧ deriv (fun t ↦ prop2IX4Literal ωBD (1 / 2) (curveOf a φ ψ t, mkConfig
      (deriv a t) (deriv φ t) (deriv ψ t))) 1 ≠ 0 := by
  refine ⟨-7 / 3, 3, 0, Real.exp, fun t ↦ Real.exp (-3 * t), fun t ↦ t, fun t ↦
    ⟨Real.contDiff_exp.contDiffAt, contDiffAt_exp_mul (-3) t, contDiff_id.contDiffAt⟩,
    fun _ ↦ ⟨Real.exp_pos _, Real.exp_pos _⟩, fun t ↦ ?_, ?_⟩
  · have hHa : hubble Real.exp = fun _ ↦ 1 := funext fun r ↦ by
      rw [hubble_apply, Real.deriv_exp, div_self (Real.exp_pos r).ne']
    have hFsq : (powerCoupling 3 (1 / 2) (Real.exp (-3 * t))) ^ 2 = 9 * Real.exp (-3 * t) := by
      rw [powerCoupling_apply, mul_pow, rpow_sq_eq_two_mul (Real.exp_pos _)]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hamiltonianConstraintEq_def, scaleFactorFieldEq_def,
      scalarPhiFieldEqRepaired_def, scalarPsiFieldEq_def, hHa, deriv_const', deriv_exp_mul_c,
      deriv2_exp_mul_c, hFsq, powerPotential_apply, zero_mul, deriv_id''] <;>
      · field_simp [(Real.exp_pos (-3 * t)).ne']; ring
  · have hev : (fun t ↦ prop2IX4Literal (-7 / 3) (1 / 2) (curveOf Real.exp (fun s ↦ Real.exp
        (-3 * s)) (fun s ↦ s) t, mkConfig (deriv Real.exp t) (deriv (fun s ↦ Real.exp (-3 * s)) t)
        (deriv (fun s : ℝ ↦ s) t))) = fun t ↦ -9 * t := by
      funext t; have hcube : Real.exp t ^ 3 * Real.exp (-3 * t) = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, show (3 : ℕ) * t + -3 * t = 0 by push_cast; ring,
          Real.exp_zero]
      have hlog : Real.log (Real.exp t / Real.exp (-3 * t) ^ (1 + (-7 / 3 : ℝ))) = -3 * t := by
        rw [Real.log_div (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne',
          Real.log_rpow (Real.exp_pos _), Real.log_exp, Real.log_exp]; ring
      rw [prop2IX4Literal_apply]; simp only [curveOf_zero, curveOf_one, curveOf_two, mkConfig_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.deriv_exp, deriv_exp_mul_c,
        deriv_id'', show (2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one, hlog]
      trans -9 * (Real.exp t ^ 3 * Real.exp (-3 * t)) * t
      · field_simp [(Real.exp_pos t).ne', (Real.exp_pos (-3 * t)).ne']; ring
      · rw [hcube, mul_one]
    rw [hev, ((hasDerivAt_id' (1 : ℝ)).const_mul (-9 : ℝ)).deriv]; norm_num

/-- Case-1 erratum (`I(X_5)`): `prop2IX5Literal` (L412–415) is not conserved along
`(1, exp t, exp t)` at `ω_BD = -5/4, F₀ = 1/2, V₀ = 1/2, κ = -1/2, λ = 1`. -/
theorem erratum_prop2IX5Literal_false :
    ∃ (ωBD F₀ V₀ κ : ℝ) (a φ ψ : ℝ → ℝ), 0 < 3 + 2 * ωBD ∧ F₀ ≠ 0 ∧ (∀ t, ContDiffAt ℝ 2 a t ∧
      ContDiffAt ℝ 2 φ t ∧ ContDiffAt ℝ 2 ψ t) ∧ (∀ t, 0 < a t ∧ 0 < φ t) ∧ (∀ t,
      hamiltonianConstraintEq ωBD (powerCoupling F₀ κ) (powerPotential V₀ 1) a φ ψ t ∧
      scaleFactorFieldEq ωBD (powerCoupling F₀ κ) (powerPotential V₀ 1) a φ ψ t ∧
      scalarPhiFieldEqRepaired ωBD (fun x ↦ 2 * κ * F₀ ^ 2 * x ^ (2 * κ - 1)) (fun _ ↦ V₀) a φ ψ
      t ∧ scalarPsiFieldEq (powerCoupling F₀ κ) (fun x ↦ 2 * κ * F₀ ^ 2 * x ^ (2 * κ - 1)) a φ ψ
      t) ∧ deriv (fun t ↦ prop2IX5Literal ωBD κ (curveOf a φ ψ t, mkConfig (deriv a t) (deriv φ t)
      (deriv ψ t))) 0 ≠ 0 := by
  refine ⟨-5 / 4, 1 / 2, 1 / 2, -1 / 2, fun _ ↦ 1, Real.exp, Real.exp, by norm_num, by norm_num,
    fun _ ↦ ⟨contDiffAt_const, Real.contDiff_exp.contDiffAt, Real.contDiff_exp.contDiffAt⟩,
    fun _ ↦ ⟨zero_lt_one, Real.exp_pos _⟩, fun t ↦ ?_, ?_⟩
  · have hH : hubble (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ by
      rw [hubble_apply, deriv_const', zero_div]
    have hFsq : (powerCoupling (1 / 2) (-1 / 2) (Real.exp t)) ^ 2 = 1 / 4 * (Real.exp t)⁻¹ := by
      rw [powerCoupling_apply, mul_pow, rpow_sq_eq_two_mul (Real.exp_pos _), show (2 * (-1 / 2 :
        ℝ)) = -1 by norm_num, Real.rpow_neg_one]; norm_num
    have hx2 : Real.exp t ^ (2 * (-1 / 2 : ℝ) - 1) = (Real.exp t ^ 2)⁻¹ := by rw [show (2 * (-1 / 2
      : ℝ) - 1 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (Real.exp_pos _).le, Real.rpow_natCast]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hamiltonianConstraintEq_def, scaleFactorFieldEq_def,
      scalarPhiFieldEqRepaired_def, scalarPsiFieldEq_def, hH, deriv_const', Real.deriv_exp, hFsq,
      powerPotential_apply, Real.rpow_one, hx2] <;> · field_simp [(Real.exp_pos t).ne']; ring
  · have hev : (fun t ↦ prop2IX5Literal (-5 / 4) (-1 / 2) (curveOf (fun _ ↦ 1) Real.exp Real.exp t,
        mkConfig (deriv (fun _ : ℝ ↦ (1 : ℝ)) t) (deriv Real.exp t) (deriv Real.exp t))) =
        fun t ↦ -(Real.sqrt (3 / 2) / 4) * Real.exp t := by
      funext t; rw [prop2IX5Literal_apply]; simp only [curveOf_zero, curveOf_one, curveOf_two,
        mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, deriv_const',
        Real.deriv_exp, show (2 * (-1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, show (3 * (3 +
        2 * (-5 / 4 : ℝ)) : ℝ) = 3 / 2 by norm_num]; field_simp [(Real.exp_pos t).ne']; ring
    rw [hev, ((Real.hasDerivAt_exp 0).const_mul (-(Real.sqrt (3 / 2) / 4))).deriv]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
      (by norm_num))) (Real.exp_pos 0).ne'

/-! #### Model B Power-Law Witness (`ω_BD = -4/3, F₀ = 1, V₀ = 0`) on `Ioi 0` -/

private lemma deriv_rpow_const {p t : ℝ} (ht : t ≠ 0) :
    deriv (fun s : ℝ ↦ s ^ p) t = p * t ^ (p - 1) := (Real.hasDerivAt_rpow_const (Or.inl ht)).deriv
private lemma deriv2_rpow_const {p t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun s : ℝ ↦ s ^ p)) t = p * (p - 1) * t ^ (p - 2) := by
  rw [Filter.EventuallyEq.deriv_eq (by
    filter_upwards [eventually_gt_nhds ht] with s hs; exact deriv_rpow_const hs.ne')]
  exact (((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht.ne')).const_mul p).congr_deriv
    (by rw [sub_sub, one_add_one_eq_two]; ring)).deriv
private lemma hubble_rpow_const {p t : ℝ} (ht : 0 < t) : hubble (fun s : ℝ ↦ s ^ p) t = p / t := by
  rw [hubble_apply, deriv_rpow_const ht.ne', Real.rpow_sub_one ht.ne']
  field_simp [ht.ne', (Real.rpow_pos_of_pos ht p).ne']
private lemma deriv_hubble_rpow_const {p t : ℝ} (ht : 0 < t) :
    deriv (hubble (fun s : ℝ ↦ s ^ p)) t = -p / t ^ 2 := by
  rw [Filter.EventuallyEq.deriv_eq (by
    filter_upwards [eventually_gt_nhds ht] with s hs; exact hubble_rpow_const hs)]
  exact (((hasDerivAt_const t p).div (hasDerivAt_id' t) ht.ne').congr_deriv (by ring)).deriv
private lemma omega_neg43_params :
    Real.sqrt (3 * (3 + 2 * (-4 / 3 : ℝ))) = 1 ∧ beta1 (-4 / 3) = -1 ∧ beta2 (-4 / 3) = -2 := by
  have hs : Real.sqrt (3 * (3 + 2 * (-4 / 3 : ℝ))) = 1 := by
    rw [show (3 * (3 + 2 * (-4 / 3 : ℝ)) : ℝ) = 1 by norm_num, Real.sqrt_one]
  refine ⟨hs, ?_, by rw [beta2_apply, hs]; norm_num⟩
  rw [beta1_apply, show (3 + 2 * (-4 / 3 : ℝ)) = (3 : ℝ)⁻¹ by norm_num, Real.sqrt_inv]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; rw [Real.sq_sqrt (by norm_num)]
  norm_num
private lemma modelB_pow_sol :
    let a : ℝ → ℝ := fun s ↦ s ^ (2 / 3 : ℝ); let φ : ℝ → ℝ := fun s ↦ s ^ (-1 : ℝ)
    let ψ : ℝ → ℝ := fun _ ↦ 1; let κ := modelBKappa (-4 / 3); let lam := modelBLam (-4 / 3)
    (∀ t ∈ Ioi (0 : ℝ), ContDiffAt ℝ 2 a t ∧ ContDiffAt ℝ 2 φ t ∧ ContDiffAt ℝ 2 ψ t) ∧
    (∀ t ∈ Ioi (0 : ℝ), 0 < a t ∧ 0 < φ t) ∧ (∀ t ∈ Ioi (0 : ℝ),
      hamiltonianConstraintEq (-4 / 3) (powerCoupling 1 κ) (powerPotential 0 lam) a φ ψ t ∧
      scaleFactorFieldEq (-4 / 3) (powerCoupling 1 κ) (powerPotential 0 lam) a φ ψ t ∧
      scalarPhiFieldEqRepaired (-4 / 3) (fun x ↦ 2 * κ * 1 ^ 2 * x ^ (2 * κ - 1))
        (fun x ↦ 0 * lam * x ^ (lam - 1)) a φ ψ t ∧ scalarPsiFieldEq (powerCoupling 1 κ)
        (fun x ↦ 2 * κ * 1 ^ 2 * x ^ (2 * κ - 1)) a φ ψ t) := by
  refine ⟨fun t ht ↦ ⟨Real.contDiffAt_rpow_const_of_ne ht.ne', Real.contDiffAt_rpow_const_of_ne
    ht.ne', contDiffAt_const⟩, fun t ht ↦ ⟨Real.rpow_pos_of_pos ht _, Real.rpow_pos_of_pos ht _⟩,
    fun t ht ↦ ?_⟩
  have hφ : t ^ (-1 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have h1 : t ^ ((-1 : ℝ) - 1) = t ^ (-1 : ℝ) / t := Real.rpow_sub_one ht.ne' (-1)
  have h2 : t ^ ((-1 : ℝ) - 2) = t ^ (-1 : ℝ) / t ^ 2 := by
    rw [Real.rpow_sub ht, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨?_, ?_, ?_, by rw [scalarPsiFieldEq_def, deriv_const', deriv_const']; simp⟩
  · rw [hamiltonianConstraintEq_def, hubble_rpow_const ht, deriv_rpow_const ht.ne', h1,
      powerPotential_apply, zero_mul, deriv_const', zero_div, zero_pow (by decide)]
    field_simp [ht.ne', hφ]; ring
  · rw [scaleFactorFieldEq_def, hubble_rpow_const ht, deriv_hubble_rpow_const ht, deriv_rpow_const
      ht.ne', deriv2_rpow_const ht, h1, h2, powerPotential_apply, zero_mul, deriv_const',
      zero_pow (by decide)]; field_simp [ht.ne', hφ]; ring
  · rw [scalarPhiFieldEqRepaired_def, hubble_rpow_const ht, deriv_hubble_rpow_const ht,
      deriv_rpow_const ht.ne', deriv2_rpow_const ht, h1, h2, deriv_const', zero_mul,
      zero_pow (by decide)]; field_simp [ht.ne', hφ]; ring
private lemma modelB_pow_eval {t : ℝ} (ht : 0 < t) :
    let a : ℝ → ℝ := fun s ↦ s ^ (2 / 3 : ℝ); let φ : ℝ → ℝ := fun s ↦ s ^ (-1 : ℝ)
    let z := (curveOf a φ (fun _ ↦ 1) t, mkConfig (deriv a t) (deriv φ t) (deriv (fun _ : ℝ ↦
      (1 : ℝ)) t))
    prop2IX3BarLiteral (-4 / 3) z = -3 * t⁻¹ ∧
    prop2IX4BarLiteral (-4 / 3) (modelBKappa (-4 / 3)) z = -(1 / 3 : ℝ) * t⁻¹ := by
  obtain ⟨hs, hβ1, hβ2⟩ := omega_neg43_params
  have hd1 : deriv (fun s : ℝ ↦ s ^ (2 / 3 : ℝ)) t = 2 / 3 * (t ^ (2 / 3 : ℝ) / t) := by
    rw [deriv_rpow_const ht.ne', Real.rpow_sub_one ht.ne']
  have hd2 : deriv (fun s : ℝ ↦ s ^ (-1 : ℝ)) t = -(t ^ (-1 : ℝ) / t) := by
    rw [deriv_rpow_const ht.ne', Real.rpow_sub_one ht.ne']; ring
  have hm2 : (t ^ (2 / 3 : ℝ)) ^ (-2 : ℝ) = ((t ^ (2 / 3 : ℝ)) ^ 2)⁻¹ := by rw [show (-2 : ℝ) =
    -(2 : ℕ) by norm_num, Real.rpow_neg (Real.rpow_pos_of_pos ht _).le, Real.rpow_natCast]
  refine ⟨?_, ?_⟩ <;> · rw [hd1, hd2]; simp only [prop2IX3BarLiteral_apply,
    prop2IX4BarLiteral_apply, hβ1, hβ2, hs, curveOf_zero, curveOf_one, curveOf_two, mkConfig_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, deriv_const', mul_zero, zero_div,
    zero_mul, add_zero, Real.rpow_neg_one, hm2]; field_simp [ht.ne', (Real.rpow_pos_of_pos ht
    (2 / 3 : ℝ)).ne', (Real.rpow_pos_of_pos ht (-1 : ℝ)).ne']; ring
private lemma deriv_mul_inv_one (c : ℝ) : deriv (fun t : ℝ ↦ c * t⁻¹) 1 = -c := by
  have hd : HasDerivAt (fun t : ℝ ↦ c * t⁻¹) (-c) 1 :=
    (((hasDerivAt_id' (1 : ℝ)).inv one_ne_zero).const_mul c).congr_deriv (by ring)
  exact hd.deriv

/-- Case-1 erratum (`I(\bar{X}_3)`): `prop2IX3BarLiteral` (L396–399) is not conserved along
`(t^(2/3), t⁻¹, 1)` at `ω_BD = -4/3, F₀ = 1, V₀ = 0` on `Ioi 0`. -/
theorem erratum_prop2IX3BarLiteral_false :
    ∃ (ωBD F₀ V₀ : ℝ) (a φ ψ : ℝ → ℝ), 0 < 3 + 2 * ωBD ∧ F₀ ≠ 0 ∧ (∀ t ∈ Ioi (0 : ℝ), ContDiffAt ℝ
      2 a t ∧ ContDiffAt ℝ 2 φ t ∧ ContDiffAt ℝ 2 ψ t) ∧ (∀ t ∈ Ioi (0 : ℝ), 0 < a t ∧ 0 < φ t) ∧
      (∀ t ∈ Ioi (0 : ℝ), hamiltonianConstraintEq ωBD (powerCoupling F₀ (modelBKappa ωBD))
      (powerPotential V₀ (modelBLam ωBD)) a φ ψ t ∧ scaleFactorFieldEq ωBD (powerCoupling F₀
      (modelBKappa ωBD)) (powerPotential V₀ (modelBLam ωBD)) a φ ψ t ∧ scalarPhiFieldEqRepaired ωBD
      (fun x ↦ 2 * modelBKappa ωBD * F₀ ^ 2 * x ^ (2 * modelBKappa ωBD - 1)) (fun x ↦ V₀ *
      modelBLam ωBD * x ^ (modelBLam ωBD - 1)) a φ ψ t ∧ scalarPsiFieldEq (powerCoupling F₀
      (modelBKappa ωBD)) (fun x ↦ 2 * modelBKappa ωBD * F₀ ^ 2 * x ^ (2 * modelBKappa ωBD - 1)) a φ
      ψ t) ∧ deriv (fun t ↦ prop2IX3BarLiteral ωBD (curveOf a φ ψ t, mkConfig (deriv a t)
      (deriv φ t) (deriv ψ t))) 1 ≠ 0 := by
  obtain ⟨hcd, hpos, heqs⟩ := modelB_pow_sol
  refine ⟨-4 / 3, 1, 0, _, _, _, by norm_num, one_ne_zero, hcd, hpos, heqs, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq (by
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    exact (modelB_pow_eval ht).1), deriv_mul_inv_one]; norm_num

/-- Case-1 erratum (`I(\bar{X}_4)`): `prop2IX4BarLiteral` (L402–407) is not conserved along
`(t^(2/3), t⁻¹, 1)` at `ω_BD = -4/3, F₀ = 1, V₀ = 0` on `Ioi 0`. -/
theorem erratum_prop2IX4BarLiteral_false :
    ∃ (ωBD F₀ V₀ : ℝ) (a φ ψ : ℝ → ℝ), 0 < 3 + 2 * ωBD ∧ F₀ ≠ 0 ∧ (∀ t ∈ Ioi (0 : ℝ), ContDiffAt ℝ
      2 a t ∧ ContDiffAt ℝ 2 φ t ∧ ContDiffAt ℝ 2 ψ t) ∧ (∀ t ∈ Ioi (0 : ℝ), 0 < a t ∧ 0 < φ t) ∧
      (∀ t ∈ Ioi (0 : ℝ), hamiltonianConstraintEq ωBD (powerCoupling F₀ (modelBKappa ωBD))
      (powerPotential V₀ (modelBLam ωBD)) a φ ψ t ∧ scaleFactorFieldEq ωBD (powerCoupling F₀
      (modelBKappa ωBD)) (powerPotential V₀ (modelBLam ωBD)) a φ ψ t ∧ scalarPhiFieldEqRepaired ωBD
      (fun x ↦ 2 * modelBKappa ωBD * F₀ ^ 2 * x ^ (2 * modelBKappa ωBD - 1)) (fun x ↦ V₀ *
      modelBLam ωBD * x ^ (modelBLam ωBD - 1)) a φ ψ t ∧ scalarPsiFieldEq (powerCoupling F₀
      (modelBKappa ωBD)) (fun x ↦ 2 * modelBKappa ωBD * F₀ ^ 2 * x ^ (2 * modelBKappa ωBD - 1)) a φ
      ψ t) ∧ deriv (fun t ↦ prop2IX4BarLiteral ωBD (modelBKappa ωBD) (curveOf a φ ψ t, mkConfig
      (deriv a t) (deriv φ t) (deriv ψ t))) 1 ≠ 0 := by
  obtain ⟨hcd, hpos, heqs⟩ := modelB_pow_sol
  refine ⟨-4 / 3, 1, 0, _, _, _, by norm_num, one_ne_zero, hcd, hpos, heqs, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq (by
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    exact (modelB_pow_eval ht).2), deriv_mul_inv_one]; norm_num

end Papers.arxiv_2206_03302
end
