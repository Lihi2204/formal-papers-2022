module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Pasiecznik, Simone Servadio, Richard
   Linares, "A Lambert's Problem Solution via the Koopman Operator with Orthogonal Polynomials",
   arXiv:2212.01390 (v1), https://arxiv.org/abs/2212.01390. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2212_01390.SphericalHamiltonian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Arnas–Linares Orbital Elements, $J_2$ Equations, and Degree-7 Structure

Formalizes Section 3 and the polynomial degree bound of Section 3.2 of Pasiecznik, Servadio, and
Linares (*A Lambert's Problem Solution via the Koopman Operator with Orthogonal Polynomials*,
`arXiv:2212.01390v1`), building on `Papers.arxiv_2212_01390.Defs` and
`Papers.arxiv_2212_01390.SphericalHamiltonian`:
1. Componentwise `@[simp]` API for the Arnas–Linares orbital elements
   $(\Lambda, \eta, s, \gamma, \kappa, \beta, \chi, \rho)$, exact algebraic invariants
   $s^2 + \gamma^2 + \rho^2 = 1$, $\chi(s^2 + \gamma^2) = \rho\kappa^3$, and
   $r = R_\oplus / (\kappa(\Lambda + \kappa))$, and both round-trip inverses between
   `SphericalState` and `ArnasLinaresElements`.
2. The $J_2$-perturbed Hamilton equations in true anomaly $\theta$ (Eq. (25) as printed in
   `main.tex`), the repaired vector field `j2OrbitalVectorFieldRepaired` restoring the missing
   factor $\gamma$ in the second term of $d\chi/d\theta$, Lie-derivative conservation laws,
   concrete algebraic and physical counterexamples for the printed Eq. (25), and the exact
   componentwise and vector derivation from `IsSphericalJ2HamiltonTraj`.
3. Verification that all eight components of both the printed and repaired $J_2$ vector fields are
   multivariate polynomials of total degree at most $7$ (Section 3.2).

## Main declarations

- `Papers.arxiv_2212_01390.toArnasLinares_s_sq_add_gamma_sq_add_rho_sq`,
  `Papers.arxiv_2212_01390.toArnasLinares_chi_mul_s_sq_add_gamma_sq`,
  `Papers.arxiv_2212_01390.toArnasLinares_r_eq`,
  `Papers.arxiv_2212_01390.fromArnasLinares_toArnasLinares`,
  `Papers.arxiv_2212_01390.sphericalPos_fromArnasLinares_toArnasLinares`,
  `Papers.arxiv_2212_01390.sphericalVel_fromArnasLinares_toArnasLinares`,
  `Papers.arxiv_2212_01390.toArnasLinares_fromArnasLinares`.
- `Papers.arxiv_2212_01390.j2OrbitalVectorField`,
  `Papers.arxiv_2212_01390.j2OrbitalVectorFieldRepaired`,
  `Papers.arxiv_2212_01390.j2_lieDeriv_unit_sphere`,
  `Papers.arxiv_2212_01390.j2_lieDeriv_chi_relation`,
  `Papers.arxiv_2212_01390.j2_eq25_chi_counterexample`,
  `Papers.arxiv_2212_01390.j2_repaired_lieDeriv_unit_sphere`,
  `Papers.arxiv_2212_01390.j2_repaired_lieDeriv_chi_relation`,
  `Papers.arxiv_2212_01390.j2_eq25_chi_physical_counterexample`,
  `Papers.arxiv_2212_01390.hasDerivAt_toArnasLinares_of_isSphericalJ2HamiltonTraj`.
- `Papers.arxiv_2212_01390.j2OrbitalMvPoly`,
  `Papers.arxiv_2212_01390.totalDegree_j2OrbitalMvPoly_le`,
  `Papers.arxiv_2212_01390.j2OrbitalMvPolyRepaired`,
  `Papers.arxiv_2212_01390.totalDegree_j2OrbitalMvPolyRepaired_le`.

## Source correspondence

- `main.tex` (Section 3, Eqs. (21)–(25), and Section 3.2):
  - Eq. (23) & inverse map: `toArnasLinares_*`,
    `fromArnasLinares_*`, `fromArnasLinares_toArnasLinares`, `toArnasLinares_fromArnasLinares`.
  - Eq. (25) & derivation from Eqs. (21)–(22):
    `j2OrbitalVectorField`, `j2OrbitalVectorFieldRepaired`, `j2_lieDeriv_*`,
    `j2_repaired_lieDeriv_*`, `hasDerivAt_toArnasLinares_*`,
    `hasDerivAt_toArnasLinares_of_isSphericalJ2HamiltonTraj`.
  - Section 3.2 degree-7 bound: `j2OrbitalMvPoly`, `totalDegree_j2OrbitalMvPoly_le`,
    `j2OrbitalMvPolyRepaired`, `totalDegree_j2OrbitalMvPolyRepaired_le`.

## Formalization notes

See `Papers/arxiv_2212_01390/README.md` (`## Formalization Notes`) regarding Section 3, Eq. (25)
($d\chi/d\theta$ omits a factor $\gamma$ in its second term).
-/

@[expose] public section

namespace Papers.arxiv_2212_01390

/-! ### 1. Arnas–Linares Orbital Elements API, Algebraic Invariants, and Round-Trip Inverses -/

@[simp]
theorem ArnasLinaresElements.toVec_zero (y : ArnasLinaresElements) : y.toVec 0 = y.lamElem := rfl

@[simp]
theorem ArnasLinaresElements.toVec_one (y : ArnasLinaresElements) : y.toVec 1 = y.eta := rfl

@[simp]
theorem ArnasLinaresElements.toVec_two (y : ArnasLinaresElements) : y.toVec 2 = y.s := rfl

@[simp]
theorem ArnasLinaresElements.toVec_three (y : ArnasLinaresElements) : y.toVec 3 = y.gamma := rfl

@[simp]
theorem ArnasLinaresElements.toVec_four (y : ArnasLinaresElements) : y.toVec 4 = y.kappa := rfl

@[simp]
theorem ArnasLinaresElements.toVec_five (y : ArnasLinaresElements) : y.toVec 5 = y.beta := rfl

@[simp]
theorem ArnasLinaresElements.toVec_six (y : ArnasLinaresElements) : y.toVec 6 = y.chi := rfl

@[simp]
theorem ArnasLinaresElements.toVec_seven (y : ArnasLinaresElements) : y.toVec 7 = y.rho := rfl

@[simp]
theorem ArnasLinaresElements.ofVec_lamElem (v : Fin 8 → ℝ) :
    (ArnasLinaresElements.ofVec v).lamElem = v 0 := rfl

@[simp]
theorem ArnasLinaresElements.ofVec_eta (v : Fin 8 → ℝ) :
    (ArnasLinaresElements.ofVec v).eta = v 1 := rfl

@[simp]
theorem ArnasLinaresElements.ofVec_s (v : Fin 8 → ℝ) :
    (ArnasLinaresElements.ofVec v).s = v 2 := rfl

@[simp]
theorem ArnasLinaresElements.ofVec_gamma (v : Fin 8 → ℝ) :
    (ArnasLinaresElements.ofVec v).gamma = v 3 := rfl

@[simp]
theorem ArnasLinaresElements.ofVec_kappa (v : Fin 8 → ℝ) :
    (ArnasLinaresElements.ofVec v).kappa = v 4 := rfl

@[simp]
theorem ArnasLinaresElements.ofVec_beta (v : Fin 8 → ℝ) :
    (ArnasLinaresElements.ofVec v).beta = v 5 := rfl

@[simp]
theorem ArnasLinaresElements.ofVec_chi (v : Fin 8 → ℝ) :
    (ArnasLinaresElements.ofVec v).chi = v 6 := rfl

@[simp]
theorem ArnasLinaresElements.ofVec_rho (v : Fin 8 → ℝ) :
    (ArnasLinaresElements.ofVec v).rho = v 7 := rfl

@[simp]
theorem toArnasLinares_lamElem (μ Rₑ : ℝ) (q : SphericalState) :
    (toArnasLinares μ Rₑ q).lamElem =
      Real.sqrt (Rₑ / μ) * (angularMomentumMag q / q.r - μ / angularMomentumMag q) := rfl

@[simp]
theorem toArnasLinares_eta (μ Rₑ : ℝ) (q : SphericalState) :
    (toArnasLinares μ Rₑ q).eta = q.pr * Real.sqrt (Rₑ / μ) := rfl

@[simp]
theorem toArnasLinares_s (μ Rₑ : ℝ) (q : SphericalState) :
    (toArnasLinares μ Rₑ q).s = Real.sin q.φ := rfl

@[simp]
theorem toArnasLinares_gamma (μ Rₑ : ℝ) (q : SphericalState) :
    (toArnasLinares μ Rₑ q).gamma = (q.pφ / angularMomentumMag q) * Real.cos q.φ := rfl

@[simp]
theorem toArnasLinares_kappa (μ Rₑ : ℝ) (q : SphericalState) :
    (toArnasLinares μ Rₑ q).kappa =
      Real.sqrt (μ * Rₑ / (q.pφ ^ 2 + q.plam ^ 2 / (Real.cos q.φ) ^ 2)) := rfl

@[simp]
theorem toArnasLinares_beta (μ Rₑ : ℝ) (q : SphericalState) :
    (toArnasLinares μ Rₑ q).beta =
      q.lam - Real.arcsin (Real.tan q.φ *
        Real.sqrt (q.plam ^ 2 / ((angularMomentumMag q) ^ 2 - q.plam ^ 2))) := rfl

@[simp]
theorem toArnasLinares_chi (μ Rₑ : ℝ) (q : SphericalState) :
    (toArnasLinares μ Rₑ q).chi = (q.plam / (angularMomentumMag q) ^ 4) *
      ((μ * Rₑ) ^ ((3 : ℝ) / 2) /
        ((Real.sin q.φ) ^ 2 + (q.pφ / angularMomentumMag q) ^ 2 * (Real.cos q.φ) ^ 2)) := rfl

@[simp]
theorem toArnasLinares_rho (μ Rₑ : ℝ) (q : SphericalState) :
    (toArnasLinares μ Rₑ q).rho = q.plam / angularMomentumMag q := rfl

@[simp]
theorem fromArnasLinares_r (μ Rₑ : ℝ) (y : ArnasLinaresElements) :
    (fromArnasLinares μ Rₑ y).r = Rₑ / (y.kappa * (y.lamElem + y.kappa)) := rfl

@[simp]
theorem fromArnasLinares_φ (μ Rₑ : ℝ) (y : ArnasLinaresElements) :
    (fromArnasLinares μ Rₑ y).φ = Real.arcsin y.s := rfl

@[simp]
theorem fromArnasLinares_lam (μ Rₑ : ℝ) (y : ArnasLinaresElements) :
    (fromArnasLinares μ Rₑ y).lam = y.beta + Real.arcsin ((y.s / Real.sqrt (1 - y.s ^ 2)) *
      Real.sqrt (y.rho ^ 2 / (1 - y.rho ^ 2))) := rfl

@[simp]
theorem fromArnasLinares_pr (μ Rₑ : ℝ) (y : ArnasLinaresElements) :
    (fromArnasLinares μ Rₑ y).pr = y.eta * Real.sqrt (μ / Rₑ) := rfl

@[simp]
theorem fromArnasLinares_pφ (μ Rₑ : ℝ) (y : ArnasLinaresElements) :
    (fromArnasLinares μ Rₑ y).pφ =
      (y.gamma * (Real.sqrt (μ * Rₑ) / y.kappa)) / Real.sqrt (1 - y.s ^ 2) := rfl

@[simp]
theorem fromArnasLinares_plam (μ Rₑ : ℝ) (y : ArnasLinaresElements) :
    (fromArnasLinares μ Rₑ y).plam = y.rho * (Real.sqrt (μ * Rₑ) / y.kappa) := rfl

/-- Equivalent expression `κ = √(μ R⊕) / p_θ` for nonnegative `μ` and `Rₑ`. -/
theorem toArnasLinares_kappa_eq {μ Rₑ : ℝ} (hμ : 0 ≤ μ) (hR : 0 ≤ Rₑ) (q : SphericalState) :
    (toArnasLinares μ Rₑ q).kappa = Real.sqrt (μ * Rₑ) / angularMomentumMag q := by
  rw [toArnasLinares_kappa, ← angularMomentumMag_sq, Real.sqrt_div (mul_nonneg hμ hR),
    Real.sqrt_sq (angularMomentumMag_nonneg q)]

private lemma rpow_three_halves_eq_sqrt_cube {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = (Real.sqrt x) ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma sqrt_div_mul_self {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 ≤ Rₑ) :
    Real.sqrt (Rₑ / μ) * μ = Real.sqrt (μ * Rₑ) := by
  rw [Real.sqrt_div hR, Real.sqrt_mul hμ.le]
  have hμsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
  calc
    Real.sqrt Rₑ / Real.sqrt μ * μ =
        Real.sqrt Rₑ / Real.sqrt μ * (Real.sqrt μ * Real.sqrt μ) := by rw [hμsq]
    _ = Real.sqrt μ * Real.sqrt Rₑ := by field_simp [Real.sqrt_ne_zero'.mpr hμ]

private lemma sqrt_mul_mul_sqrt_div {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 ≤ Rₑ) :
    Real.sqrt (μ * Rₑ) * Real.sqrt (Rₑ / μ) = Rₑ := by
  rw [← Real.sqrt_mul (mul_nonneg hμ.le hR)]
  have harg : μ * Rₑ * (Rₑ / μ) = Rₑ ^ 2 := by field_simp [hμ.ne']
  rw [harg, Real.sqrt_sq hR]

private lemma sqrt_mul_pow_three_mul_sqrt_div {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 ≤ Rₑ) :
    Real.sqrt (μ * Rₑ) ^ 3 * Real.sqrt (Rₑ / μ) = μ * Rₑ ^ 2 := by
  calc
    Real.sqrt (μ * Rₑ) ^ 3 * Real.sqrt (Rₑ / μ) =
        Real.sqrt (μ * Rₑ) ^ 2 * (Real.sqrt (μ * Rₑ) * Real.sqrt (Rₑ / μ)) := by ring
    _ = (μ * Rₑ) * Rₑ := by
      rw [Real.sq_sqrt (mul_nonneg hμ.le hR), sqrt_mul_mul_sqrt_div hμ hR]
    _ = μ * Rₑ ^ 2 := by ring

private lemma toArnasLinares_lamElem_add_kappa {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 ≤ Rₑ)
    (q : SphericalState) :
    (toArnasLinares μ Rₑ q).lamElem + (toArnasLinares μ Rₑ q).kappa =
      Real.sqrt (Rₑ / μ) * angularMomentumMag q / q.r := by
  by_cases hpθ : angularMomentumMag q = 0
  · rw [toArnasLinares_lamElem, toArnasLinares_kappa_eq hμ.le hR, hpθ]; simp
  · rw [toArnasLinares_lamElem, toArnasLinares_kappa_eq hμ.le hR, ← sqrt_div_mul_self hμ hR]
    field_simp [hpθ]
    ring

private lemma toArnasLinares_lamElem_add_two_kappa {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 ≤ Rₑ)
    (q : SphericalState) :
    (toArnasLinares μ Rₑ q).lamElem + 2 * (toArnasLinares μ Rₑ q).kappa =
      Real.sqrt (Rₑ / μ) * (angularMomentumMag q / q.r + μ / angularMomentumMag q) := by
  by_cases hpθ : angularMomentumMag q = 0
  · rw [toArnasLinares_lamElem, toArnasLinares_kappa_eq hμ.le hR, hpθ]; simp
  · rw [toArnasLinares_lamElem, toArnasLinares_kappa_eq hμ.le hR, ← sqrt_div_mul_self hμ hR]
    field_simp [hpθ]
    ring

private lemma toArnasLinares_kappa_cube_mul_lam_add_kappa {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 ≤ Rₑ)
    {q : SphericalState} (hr : q.r ≠ 0) (hpθ : angularMomentumMag q ≠ 0) :
    (toArnasLinares μ Rₑ q).kappa ^ 3 *
        ((toArnasLinares μ Rₑ q).lamElem + (toArnasLinares μ Rₑ q).kappa) =
      μ * Rₑ ^ 2 / (angularMomentumMag q ^ 2 * q.r) := by
  rw [toArnasLinares_lamElem_add_kappa hμ hR, toArnasLinares_kappa_eq hμ.le hR]
  calc
    (Real.sqrt (μ * Rₑ) / angularMomentumMag q) ^ 3 *
        (Real.sqrt (Rₑ / μ) * angularMomentumMag q / q.r) =
        (Real.sqrt (μ * Rₑ) ^ 3 * Real.sqrt (Rₑ / μ)) * angularMomentumMag q /
          (angularMomentumMag q ^ 3 * q.r) := by ring
    _ = (μ * Rₑ ^ 2) * angularMomentumMag q / (angularMomentumMag q ^ 3 * q.r) := by
        rw [sqrt_mul_pow_three_mul_sqrt_div hμ hR]
    _ = μ * Rₑ ^ 2 / (angularMomentumMag q ^ 2 * q.r) := by field_simp [hpθ, hr]

/-- Unit-sphere identity `s² + γ² + ρ² = 1` satisfied by the Arnas–Linares orbital elements. -/
theorem toArnasLinares_s_sq_add_gamma_sq_add_rho_sq (μ Rₑ : ℝ) {q : SphericalState}
    (hc : Real.cos q.φ ≠ 0) (hpθ : angularMomentumMag q ≠ 0) :
    let y := toArnasLinares μ Rₑ q
    y.s ^ 2 + y.gamma ^ 2 + y.rho ^ 2 = 1 := by
  dsimp only
  rw [toArnasLinares_s, toArnasLinares_gamma, toArnasLinares_rho]
  have hpθ_sq : (angularMomentumMag q) ^ 2 = q.pφ ^ 2 + q.plam ^ 2 / (Real.cos q.φ) ^ 2 :=
    angularMomentumMag_sq q
  have hnum : q.pφ ^ 2 * (Real.cos q.φ) ^ 2 + q.plam ^ 2 =
      (angularMomentumMag q) ^ 2 * (Real.cos q.φ) ^ 2 := by
    rw [hpθ_sq]; field_simp [hc]
  calc
    (Real.sin q.φ) ^ 2 + ((q.pφ / angularMomentumMag q) * Real.cos q.φ) ^ 2 +
        (q.plam / angularMomentumMag q) ^ 2 =
        (Real.sin q.φ) ^ 2 +
          (q.pφ ^ 2 * (Real.cos q.φ) ^ 2 + q.plam ^ 2) / (angularMomentumMag q) ^ 2 := by
      field_simp [hpθ]
      ring
    _ = (Real.sin q.φ) ^ 2 +
          ((angularMomentumMag q) ^ 2 * (Real.cos q.φ) ^ 2) / (angularMomentumMag q) ^ 2 := by
      rw [hnum]
    _ = (Real.sin q.φ) ^ 2 + (Real.cos q.φ) ^ 2 := by field_simp [hpθ]
    _ = 1 := Real.sin_sq_add_cos_sq q.φ

/-- Non-equatorial inclination positivity: when `|p_λ| < p_θ` and `cos(φ) ≠ 0`, the denominator
`s² + γ²` is strictly positive. -/
theorem s_sq_add_gamma_sq_pos_of_abs_plam_lt {q : SphericalState} (hc : Real.cos q.φ ≠ 0)
    (hplam : |q.plam| < angularMomentumMag q) :
    0 < (Real.sin q.φ) ^ 2 + (q.pφ / angularMomentumMag q) ^ 2 * (Real.cos q.φ) ^ 2 := by
  have hpθ_pos : 0 < angularMomentumMag q := lt_of_le_of_lt (abs_nonneg _) hplam
  have h1 := toArnasLinares_s_sq_add_gamma_sq_add_rho_sq 1 1 hc hpθ_pos.ne'
  simp only [toArnasLinares_s, toArnasLinares_gamma, toArnasLinares_rho] at h1
  have hρ_lt : (q.plam / angularMomentumMag q) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (sq_pos_of_pos hpθ_pos), ← sq_abs]
    exact sq_lt_sq.mpr (by simpa [abs_of_pos hpθ_pos] using hplam)
  nlinarith

/-- Exact algebraic relation `χ (s² + γ²) = ρ κ³` linking the auxiliary element `χ` to
`ρ`, `κ`, `s`, and `γ` on non-equatorial orbits (`s² + γ² ≠ 0`). -/
theorem toArnasLinares_chi_mul_s_sq_add_gamma_sq {μ Rₑ : ℝ} (hμ : 0 ≤ μ) (hR : 0 ≤ Rₑ)
    {q : SphericalState} (hpθ : 0 < angularMomentumMag q)
    (hsγ : (Real.sin q.φ) ^ 2 + (q.pφ / angularMomentumMag q) ^ 2 * (Real.cos q.φ) ^ 2 ≠ 0) :
    let y := toArnasLinares μ Rₑ q
    y.chi * (y.s ^ 2 + y.gamma ^ 2) = y.rho * y.kappa ^ 3 := by
  dsimp only
  have hpθ_ne : angularMomentumMag q ≠ 0 := hpθ.ne'
  rw [toArnasLinares_chi, toArnasLinares_s, toArnasLinares_gamma, toArnasLinares_rho,
    toArnasLinares_kappa_eq hμ hR, rpow_three_halves_eq_sqrt_cube (mul_nonneg hμ hR)]
  have hγ_sq : ((q.pφ / angularMomentumMag q) * Real.cos q.φ) ^ 2 =
      (q.pφ / angularMomentumMag q) ^ 2 * (Real.cos q.φ) ^ 2 := by ring
  rw [hγ_sq]
  field_simp [hpθ_ne, hsγ]
  have hden : angularMomentumMag q ^ 2 * Real.sin q.φ ^ 2 + q.pφ ^ 2 * Real.cos q.φ ^ 2 ≠ 0 := by
    intro h0
    apply hsγ
    calc
      Real.sin q.φ ^ 2 + (q.pφ / angularMomentumMag q) ^ 2 * Real.cos q.φ ^ 2 =
          (angularMomentumMag q ^ 2 * Real.sin q.φ ^ 2 + q.pφ ^ 2 * Real.cos q.φ ^ 2) /
            angularMomentumMag q ^ 2 := by
        field_simp [hpθ_ne]
      _ = 0 := by rw [h0, zero_div]
  exact mul_div_cancel_right₀ _ hden

/-- Radial recovery identity `R⊕ / (κ (Λ + κ)) = r`. -/
theorem toArnasLinares_r_eq {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ) {q : SphericalState}
    (hr : 0 < q.r) (hpθ : 0 < angularMomentumMag q) :
    let y := toArnasLinares μ Rₑ q
    Rₑ / (y.kappa * (y.lamElem + y.kappa)) = q.r := by
  dsimp only
  rw [toArnasLinares_lamElem_add_kappa hμ hR.le, toArnasLinares_kappa_eq hμ.le hR.le]
  calc
    Rₑ / (Real.sqrt (μ * Rₑ) / angularMomentumMag q *
        (Real.sqrt (Rₑ / μ) * angularMomentumMag q / q.r)) =
        Rₑ * q.r / (Real.sqrt (μ * Rₑ) * Real.sqrt (Rₑ / μ)) := by
      field_simp [hpθ.ne', hr.ne']
    _ = Rₑ * q.r / Rₑ := by rw [sqrt_mul_mul_sqrt_div hμ hR.le]
    _ = q.r := by field_simp [hR.ne']

/-- Exact round-trip inversion `fromArnasLinares μ Rₑ (toArnasLinares μ Rₑ q) = q` on the
physical orbital domain `r > 0`, `φ ∈ (-π/2, π/2)`, `|p_λ| < p_θ`. -/
theorem fromArnasLinares_toArnasLinares {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ)
    {q : SphericalState} (hr : 0 < q.r) (hφ_lo : -(Real.pi / 2) < q.φ)
    (hφ_hi : q.φ < Real.pi / 2) (hplam_lt : |q.plam| < angularMomentumMag q) :
    fromArnasLinares μ Rₑ (toArnasLinares μ Rₑ q) = q := by
  have hpθ_pos : 0 < angularMomentumMag q := lt_of_le_of_lt (abs_nonneg _) hplam_lt
  have hcos_pos : 0 < Real.cos q.φ := Real.cos_pos_of_mem_Ioo ⟨hφ_lo, hφ_hi⟩
  have hsqrt_cos : Real.sqrt (1 - (Real.sin q.φ) ^ 2) = Real.cos q.φ := by
    have h1 : 1 - (Real.sin q.φ) ^ 2 = (Real.cos q.φ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq q.φ]
    rw [h1, Real.sqrt_sq hcos_pos.le]
  have hkappa : (toArnasLinares μ Rₑ q).kappa = Real.sqrt (μ * Rₑ) / angularMomentumMag q :=
    toArnasLinares_kappa_eq hμ.le hR.le q
  have hpθ_rec : Real.sqrt (μ * Rₑ) / (toArnasLinares μ Rₑ q).kappa = angularMomentumMag q := by
    rw [hkappa]
    have hne : Real.sqrt (μ * Rₑ) ≠ 0 := Real.sqrt_ne_zero'.mpr (mul_pos hμ hR)
    field_simp [hne, hpθ_pos.ne']
  ext
  · exact toArnasLinares_r_eq hμ hR hr hpθ_pos
  · exact Real.arcsin_sin hφ_lo.le hφ_hi.le
  · rw [fromArnasLinares_lam, toArnasLinares_beta, toArnasLinares_s, toArnasLinares_rho,
      hsqrt_cos, ← Real.tan_eq_sin_div_cos]
    have hrho_quot : (q.plam / angularMomentumMag q) ^ 2 /
        (1 - (q.plam / angularMomentumMag q) ^ 2) =
        q.plam ^ 2 / ((angularMomentumMag q) ^ 2 - q.plam ^ 2) := by
      field_simp [hpθ_pos.ne']
    rw [hrho_quot, sub_add_cancel]
  · rw [fromArnasLinares_pr, toArnasLinares_eta, mul_assoc,
      ← Real.sqrt_mul (div_nonneg hR.le hμ.le)]
    have h1 : Rₑ / μ * (μ / Rₑ) = 1 := by field_simp [hμ.ne', hR.ne']
    rw [h1, Real.sqrt_one, mul_one]
  · simp only [fromArnasLinares_pφ, hpθ_rec, toArnasLinares_s, hsqrt_cos, toArnasLinares_gamma]
    field_simp [hpθ_pos.ne', hcos_pos.ne']
  · simp only [fromArnasLinares_plam, hpθ_rec, toArnasLinares_rho]
    exact div_mul_cancel₀ q.plam hpθ_pos.ne'

/-- Cartesian position recovery along the round-trip `fromArnasLinares ∘ toArnasLinares`. -/
theorem sphericalPos_fromArnasLinares_toArnasLinares {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ)
    {q : SphericalState} (hr : 0 < q.r) (hφ_lo : -(Real.pi / 2) < q.φ)
    (hφ_hi : q.φ < Real.pi / 2) (hplam_lt : |q.plam| < angularMomentumMag q) :
    sphericalPos (fromArnasLinares μ Rₑ (toArnasLinares μ Rₑ q)) = sphericalPos q := by
  rw [fromArnasLinares_toArnasLinares hμ hR hr hφ_lo hφ_hi hplam_lt]

/-- Cartesian velocity recovery along the round-trip `fromArnasLinares ∘ toArnasLinares`. -/
theorem sphericalVel_fromArnasLinares_toArnasLinares {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ)
    {q : SphericalState} (hr : 0 < q.r) (hφ_lo : -(Real.pi / 2) < q.φ)
    (hφ_hi : q.φ < Real.pi / 2) (hplam_lt : |q.plam| < angularMomentumMag q) :
    sphericalVel (fromArnasLinares μ Rₑ (toArnasLinares μ Rₑ q)) = sphericalVel q := by
  rw [fromArnasLinares_toArnasLinares hμ hR hr hφ_lo hφ_hi hplam_lt]

/-- Converse round-trip inversion `toArnasLinares μ Rₑ (fromArnasLinares μ Rₑ y) = y` on the
constrained orbital-element manifold (`0 < κ`, `0 < Λ + κ`, `|s| < 1`, `|ρ| < 1`,
`s² + γ² + ρ² = 1`, `χ(s² + γ²) = ρ κ³`). -/
theorem toArnasLinares_fromArnasLinares {μ Rₑ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ)
    {y : ArnasLinaresElements} (hκ : 0 < y.kappa) (hΛ : 0 < y.lamElem + y.kappa)
    (hs : |y.s| < 1) (hρ : |y.rho| < 1)
    (hsphere : y.s ^ 2 + y.gamma ^ 2 + y.rho ^ 2 = 1)
    (hchi : y.chi * (y.s ^ 2 + y.gamma ^ 2) = y.rho * y.kappa ^ 3) :
    toArnasLinares μ Rₑ (fromArnasLinares μ Rₑ y) = y := by
  set pθ₀ : ℝ := Real.sqrt (μ * Rₑ) / y.kappa
  have hsqrtμR_pos : 0 < Real.sqrt (μ * Rₑ) := Real.sqrt_pos.mpr (mul_pos hμ hR)
  have hpθ₀_pos : 0 < pθ₀ := div_pos hsqrtμR_pos hκ
  have hs_abs_lt : -1 < y.s ∧ y.s < 1 := abs_lt.mp hs
  have hρ_abs_lt : -1 < y.rho ∧ y.rho < 1 := abs_lt.mp hρ
  have hs_sq_lt : y.s ^ 2 < 1 := by nlinarith [hs_abs_lt.1, hs_abs_lt.2]
  have hρ_sq_lt : y.rho ^ 2 < 1 := by nlinarith [hρ_abs_lt.1, hρ_abs_lt.2]
  have h1s_pos : 0 < 1 - y.s ^ 2 := sub_pos.mpr hs_sq_lt
  have h1ρ_pos : 0 < 1 - y.rho ^ 2 := sub_pos.mpr hρ_sq_lt
  have hsqrt_1s_pos : 0 < Real.sqrt (1 - y.s ^ 2) := Real.sqrt_pos.mpr h1s_pos
  have hsin_φ : Real.sin (Real.arcsin y.s) = y.s :=
    Real.sin_arcsin hs_abs_lt.1.le hs_abs_lt.2.le
  have hcos_φ : Real.cos (Real.arcsin y.s) = Real.sqrt (1 - y.s ^ 2) := Real.cos_arcsin y.s
  have hpθ_eq : angularMomentumMag (fromArnasLinares μ Rₑ y) = pθ₀ := by
    have hsq : (angularMomentumMag (fromArnasLinares μ Rₑ y)) ^ 2 = pθ₀ ^ 2 := by
      rw [angularMomentumMag_sq]
      simp only [fromArnasLinares_pφ, fromArnasLinares_plam, fromArnasLinares_φ, hcos_φ]
      have hsq1 : (Real.sqrt (1 - y.s ^ 2)) ^ 2 = 1 - y.s ^ 2 := Real.sq_sqrt h1s_pos.le
      have hγρ : y.gamma ^ 2 + y.rho ^ 2 = 1 - y.s ^ 2 := by linarith [hsphere]
      calc
        ((y.gamma * pθ₀) / Real.sqrt (1 - y.s ^ 2)) ^ 2 +
            (y.rho * pθ₀) ^ 2 / (Real.sqrt (1 - y.s ^ 2)) ^ 2 =
            pθ₀ ^ 2 * ((y.gamma ^ 2 + y.rho ^ 2) / (Real.sqrt (1 - y.s ^ 2)) ^ 2) := by
          field_simp [hsqrt_1s_pos.ne']
        _ = pθ₀ ^ 2 * ((1 - y.s ^ 2) / (1 - y.s ^ 2)) := by rw [hsq1, hγρ]
        _ = pθ₀ ^ 2 := by field_simp [h1s_pos.ne']
    nlinarith [angularMomentumMag_nonneg (fromArnasLinares μ Rₑ y), hpθ₀_pos]
  ext
  · rw [toArnasLinares_lamElem, hpθ_eq]
    simp only [fromArnasLinares_r]
    have hr_ne : Rₑ / (y.kappa * (y.lamElem + y.kappa)) ≠ 0 :=
      div_ne_zero hR.ne' (mul_ne_zero hκ.ne' hΛ.ne')
    have hinv_r : pθ₀ / (Rₑ / (y.kappa * (y.lamElem + y.kappa))) =
        pθ₀ * (y.kappa * (y.lamElem + y.kappa)) / Rₑ := by
      rw [div_eq_iff hr_ne]
      field_simp [hR.ne', hκ.ne', hΛ.ne']
    rw [hinv_r]
    calc
      Real.sqrt (Rₑ / μ) * (pθ₀ * (y.kappa * (y.lamElem + y.kappa)) / Rₑ - μ / pθ₀) =
          (Real.sqrt (μ * Rₑ) * Real.sqrt (Rₑ / μ)) * (y.lamElem + y.kappa) / Rₑ -
            (Real.sqrt (Rₑ / μ) * μ) * y.kappa / Real.sqrt (μ * Rₑ) := by
        dsimp only [pθ₀]; field_simp [hR.ne', hκ.ne', hsqrtμR_pos.ne']
      _ = Rₑ * (y.lamElem + y.kappa) / Rₑ -
            Real.sqrt (μ * Rₑ) * y.kappa / Real.sqrt (μ * Rₑ) := by
        rw [sqrt_mul_mul_sqrt_div hμ hR.le, sqrt_div_mul_self hμ hR.le]
      _ = y.lamElem := by field_simp [hR.ne', hsqrtμR_pos.ne']; ring
  · rw [toArnasLinares_eta]
    simp only [fromArnasLinares_pr, mul_assoc, ← Real.sqrt_mul (div_nonneg hμ.le hR.le)]
    have h1 : μ / Rₑ * (Rₑ / μ) = 1 := by field_simp [hμ.ne', hR.ne']
    rw [h1, Real.sqrt_one, mul_one]
  · rw [toArnasLinares_s, fromArnasLinares_φ, hsin_φ]
  · rw [toArnasLinares_gamma, hpθ_eq, fromArnasLinares_pφ, fromArnasLinares_φ, hcos_φ]
    dsimp only [pθ₀]
    field_simp [hsqrtμR_pos.ne', hκ.ne', hsqrt_1s_pos.ne']
  · rw [toArnasLinares_kappa_eq hμ.le hR.le, hpθ_eq]
    dsimp only [pθ₀]
    field_simp [hsqrtμR_pos.ne', hκ.ne']
  · rw [toArnasLinares_beta, hpθ_eq, fromArnasLinares_lam, fromArnasLinares_φ,
      fromArnasLinares_plam, Real.tan_eq_sin_div_cos, hsin_φ, hcos_φ]
    have harg : (y.rho * pθ₀) ^ 2 / (pθ₀ ^ 2 - (y.rho * pθ₀) ^ 2) =
        y.rho ^ 2 / (1 - y.rho ^ 2) := by
      field_simp [hpθ₀_pos.ne']
    rw [harg]
    ring
  · rw [toArnasLinares_chi, hpθ_eq, fromArnasLinares_plam, fromArnasLinares_pφ,
      fromArnasLinares_φ, hsin_φ, hcos_φ, rpow_three_halves_eq_sqrt_cube (mul_pos hμ hR).le]
    have hsγ_eq : y.s ^ 2 + ((y.gamma * pθ₀ / Real.sqrt (1 - y.s ^ 2) / pθ₀) ^ 2 *
        (Real.sqrt (1 - y.s ^ 2)) ^ 2) = y.s ^ 2 + y.gamma ^ 2 := by
      field_simp [hpθ₀_pos.ne', hsqrt_1s_pos.ne']
    have hsγ_ne : y.s ^ 2 + y.gamma ^ 2 ≠ 0 := by linarith [hsphere, h1ρ_pos]
    rw [hsγ_eq]
    have hnum : (y.rho * pθ₀ / pθ₀ ^ 4) * (Real.sqrt (μ * Rₑ) ^ 3 / (y.s ^ 2 + y.gamma ^ 2)) =
        (y.rho * y.kappa ^ 3) / (y.s ^ 2 + y.gamma ^ 2) := by
      dsimp only [pθ₀]
      field_simp [hpθ₀_pos.ne', hsγ_ne, hsqrtμR_pos.ne', hκ.ne']
    rw [hnum, ← hchi]
    exact mul_div_cancel_right₀ y.chi hsγ_ne
  · rw [toArnasLinares_rho, hpθ_eq, fromArnasLinares_plam]
    exact mul_div_cancel_right₀ y.rho hpθ₀_pos.ne'

/-! ### 2. $J_2$-Perturbed Hamilton Equations (Eq. (25)) and Repaired Vector Field -/

/-- Right-hand side of Hamilton's equations in the Arnas–Linares orbital elements with Earth
oblateness (`J₂`) perturbations, parameterized by true anomaly `θ` (exact Eq. (25) as printed in
`main.tex`). -/
noncomputable def j2OrbitalVectorField (J₂ : ℝ) (y : ArnasLinaresElements) :
    ArnasLinaresElements where
  lamElem := -y.eta - 3 * J₂ * y.s * y.gamma * y.kappa ^ 3 *
    (y.lamElem + y.kappa) * (y.lamElem + 2 * y.kappa)
  eta := y.lamElem + (3 / 2 : ℝ) * J₂ * y.kappa ^ 3 *
    (y.lamElem + y.kappa) ^ 2 * (3 * y.s ^ 2 - 1)
  s := y.gamma
  gamma := -y.s - 3 * J₂ * y.s * y.rho ^ 2 * y.kappa ^ 3 * (y.lamElem + y.kappa)
  kappa := 3 * J₂ * y.s * y.gamma * y.kappa ^ 4 * (y.lamElem + y.kappa)
  beta := -3 * J₂ * y.s ^ 2 * y.chi * (y.lamElem + y.kappa)
  chi := 12 * J₂ * y.s * y.gamma * y.chi * y.kappa ^ 3 * (y.lamElem + y.kappa) +
    6 * J₂ * y.s * y.rho * y.chi ^ 2 * (y.lamElem + y.kappa)
  rho := 3 * J₂ * y.s * y.gamma * y.rho * y.kappa ^ 3 * (y.lamElem + y.kappa)

@[simp]
theorem j2OrbitalVectorField_lamElem (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorField J₂ y).lamElem = -y.eta - 3 * J₂ * y.s * y.gamma * y.kappa ^ 3 *
      (y.lamElem + y.kappa) * (y.lamElem + 2 * y.kappa) := rfl

@[simp]
theorem j2OrbitalVectorField_eta (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorField J₂ y).eta = y.lamElem + (3 / 2 : ℝ) * J₂ * y.kappa ^ 3 *
      (y.lamElem + y.kappa) ^ 2 * (3 * y.s ^ 2 - 1) := rfl

@[simp]
theorem j2OrbitalVectorField_s (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorField J₂ y).s = y.gamma := rfl

@[simp]
theorem j2OrbitalVectorField_gamma (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorField J₂ y).gamma =
      -y.s - 3 * J₂ * y.s * y.rho ^ 2 * y.kappa ^ 3 * (y.lamElem + y.kappa) := rfl

@[simp]
theorem j2OrbitalVectorField_kappa (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorField J₂ y).kappa =
      3 * J₂ * y.s * y.gamma * y.kappa ^ 4 * (y.lamElem + y.kappa) := rfl

@[simp]
theorem j2OrbitalVectorField_beta (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorField J₂ y).beta =
      -3 * J₂ * y.s ^ 2 * y.chi * (y.lamElem + y.kappa) := rfl

@[simp]
theorem j2OrbitalVectorField_chi (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorField J₂ y).chi =
      12 * J₂ * y.s * y.gamma * y.chi * y.kappa ^ 3 * (y.lamElem + y.kappa) +
        6 * J₂ * y.s * y.rho * y.chi ^ 2 * (y.lamElem + y.kappa) := rfl

@[simp]
theorem j2OrbitalVectorField_rho (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorField J₂ y).rho =
      3 * J₂ * y.s * y.gamma * y.rho * y.kappa ^ 3 * (y.lamElem + y.kappa) := rfl

/-- Repaired $J_2$-perturbed Arnas–Linares vector field restoring the missing factor `γ` in the
second term `6 J₂ s γ ρ χ² (Λ + κ)` of `dχ/dθ`. -/
noncomputable def j2OrbitalVectorFieldRepaired (J₂ : ℝ) (y : ArnasLinaresElements) :
    ArnasLinaresElements where
  lamElem := -y.eta - 3 * J₂ * y.s * y.gamma * y.kappa ^ 3 *
    (y.lamElem + y.kappa) * (y.lamElem + 2 * y.kappa)
  eta := y.lamElem + (3 / 2 : ℝ) * J₂ * y.kappa ^ 3 *
    (y.lamElem + y.kappa) ^ 2 * (3 * y.s ^ 2 - 1)
  s := y.gamma
  gamma := -y.s - 3 * J₂ * y.s * y.rho ^ 2 * y.kappa ^ 3 * (y.lamElem + y.kappa)
  kappa := 3 * J₂ * y.s * y.gamma * y.kappa ^ 4 * (y.lamElem + y.kappa)
  beta := -3 * J₂ * y.s ^ 2 * y.chi * (y.lamElem + y.kappa)
  chi := 12 * J₂ * y.s * y.gamma * y.chi * y.kappa ^ 3 * (y.lamElem + y.kappa) +
    6 * J₂ * y.s * y.gamma * y.rho * y.chi ^ 2 * (y.lamElem + y.kappa)
  rho := 3 * J₂ * y.s * y.gamma * y.rho * y.kappa ^ 3 * (y.lamElem + y.kappa)

@[simp]
theorem j2OrbitalVectorFieldRepaired_lamElem (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorFieldRepaired J₂ y).lamElem =
      -y.eta - 3 * J₂ * y.s * y.gamma * y.kappa ^ 3 *
        (y.lamElem + y.kappa) * (y.lamElem + 2 * y.kappa) := rfl

@[simp]
theorem j2OrbitalVectorFieldRepaired_eta (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorFieldRepaired J₂ y).eta = y.lamElem + (3 / 2 : ℝ) * J₂ * y.kappa ^ 3 *
      (y.lamElem + y.kappa) ^ 2 * (3 * y.s ^ 2 - 1) := rfl

@[simp]
theorem j2OrbitalVectorFieldRepaired_s (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorFieldRepaired J₂ y).s = y.gamma := rfl

@[simp]
theorem j2OrbitalVectorFieldRepaired_gamma (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorFieldRepaired J₂ y).gamma =
      -y.s - 3 * J₂ * y.s * y.rho ^ 2 * y.kappa ^ 3 * (y.lamElem + y.kappa) := rfl

@[simp]
theorem j2OrbitalVectorFieldRepaired_kappa (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorFieldRepaired J₂ y).kappa =
      3 * J₂ * y.s * y.gamma * y.kappa ^ 4 * (y.lamElem + y.kappa) := rfl

@[simp]
theorem j2OrbitalVectorFieldRepaired_beta (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorFieldRepaired J₂ y).beta =
      -3 * J₂ * y.s ^ 2 * y.chi * (y.lamElem + y.kappa) := rfl

@[simp]
theorem j2OrbitalVectorFieldRepaired_chi (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorFieldRepaired J₂ y).chi =
      12 * J₂ * y.s * y.gamma * y.chi * y.kappa ^ 3 * (y.lamElem + y.kappa) +
        6 * J₂ * y.s * y.gamma * y.rho * y.chi ^ 2 * (y.lamElem + y.kappa) := rfl

@[simp]
theorem j2OrbitalVectorFieldRepaired_rho (J₂ : ℝ) (y : ArnasLinaresElements) :
    (j2OrbitalVectorFieldRepaired J₂ y).rho =
      3 * J₂ * y.s * y.gamma * y.rho * y.kappa ^ 3 * (y.lamElem + y.kappa) := rfl

/-- At `J₂ = 0`, the repaired vector field coincides with `j2OrbitalVectorField 0`. -/
theorem j2OrbitalVectorFieldRepaired_zero_eq (y : ArnasLinaresElements) :
    j2OrbitalVectorFieldRepaired 0 y = j2OrbitalVectorField 0 y := by
  ext <;> simp

/-- Exact invariance of the unit-sphere constraint `s² + γ² + ρ² = 1` under the printed
`J₂`-perturbed vector field: its Lie derivative vanishes identically for all `J₂`. -/
theorem j2_lieDeriv_unit_sphere (J₂ : ℝ) (y : ArnasLinaresElements) :
    let f := j2OrbitalVectorField J₂ y
    2 * y.s * f.s + 2 * y.gamma * f.gamma + 2 * y.rho * f.rho = 0 := by
  dsimp only [j2OrbitalVectorField]
  ring

/-- Lie derivative of `χ(s² + γ²) - ρ κ³` along Eq. (25) as printed in `main.tex`: on the
invariant manifold `χ(s² + γ²) = ρ κ³`, the residual `6 J₂ s ρ² κ³ χ (Λ + κ)(1 - γ)` reflects
the omitted factor `γ` in the second term `6 J₂ s γ ρ χ² (Λ + κ)` of `dχ/dθ` (see
`Papers/arxiv_2212_01390/README.md`, `## Formalization Notes`). -/
theorem j2_lieDeriv_chi_relation (J₂ : ℝ) {y : ArnasLinaresElements}
    (hchi : y.chi * (y.s ^ 2 + y.gamma ^ 2) = y.rho * y.kappa ^ 3) :
    let f := j2OrbitalVectorField J₂ y
    f.chi * (y.s ^ 2 + y.gamma ^ 2) + y.chi * (2 * y.s * f.s + 2 * y.gamma * f.gamma) -
      (f.rho * y.kappa ^ 3 + 3 * y.rho * y.kappa ^ 2 * f.kappa) =
      6 * J₂ * y.s * y.rho ^ 2 * y.kappa ^ 3 * y.chi * (y.lamElem + y.kappa) * (1 - y.gamma) := by
  dsimp only [j2OrbitalVectorField]
  have hid :
      (12 * J₂ * y.s * y.gamma * y.chi * y.kappa ^ 3 * (y.lamElem + y.kappa) +
          6 * J₂ * y.s * y.rho * y.chi ^ 2 * (y.lamElem + y.kappa)) * (y.s ^ 2 + y.gamma ^ 2) +
        y.chi * (2 * y.s * y.gamma +
          2 * y.gamma * (-y.s - 3 * J₂ * y.s * y.rho ^ 2 * y.kappa ^ 3 * (y.lamElem + y.kappa))) -
        (3 * J₂ * y.s * y.gamma * y.rho * y.kappa ^ 3 * (y.lamElem + y.kappa) * y.kappa ^ 3 +
          3 * y.rho * y.kappa ^ 2 *
            (3 * J₂ * y.s * y.gamma * y.kappa ^ 4 * (y.lamElem + y.kappa))) =
        12 * J₂ * y.s * y.gamma * y.kappa ^ 3 * (y.lamElem + y.kappa) *
          (y.chi * (y.s ^ 2 + y.gamma ^ 2) - y.rho * y.kappa ^ 3) +
        6 * J₂ * y.s * y.rho * y.chi * (y.lamElem + y.kappa) *
          (y.chi * (y.s ^ 2 + y.gamma ^ 2)) -
        6 * J₂ * y.s * y.rho ^ 2 * y.kappa ^ 3 * y.chi * (y.lamElem + y.kappa) * y.gamma := by
    ring
  rw [hid, hchi]
  ring

/-- Counterexample to conservation of `χ(s² + γ²) = ρ κ³` under Eq. (25) as printed in
`main.tex`: for `J₂ = 1`, `s = 1/2`, `γ = 0`, `ρ = √3 / 2`, `Λ = 0`, `κ = 1`, `χ = 2√3`, the
state lies on both `s² + γ² + ρ² = 1` and `χ(s² + γ²) = ρ κ³`, yet the Lie derivative of
`χ(s² + γ²) - ρ κ³` along `j2OrbitalVectorField 1` is `3√3 / 2 ≠ 0`. -/
theorem j2_eq25_chi_counterexample :
    let y : ArnasLinaresElements :=
      { lamElem := 0, eta := 0, s := 1 / 2, gamma := 0, kappa := 1, beta := 0,
        chi := 2 * Real.sqrt 3, rho := Real.sqrt 3 / 2 }
    let f := j2OrbitalVectorField 1 y
    y.s ^ 2 + y.gamma ^ 2 + y.rho ^ 2 = 1 ∧
      y.chi * (y.s ^ 2 + y.gamma ^ 2) = y.rho * y.kappa ^ 3 ∧
      f.chi * (y.s ^ 2 + y.gamma ^ 2) + y.chi * (2 * y.s * f.s + 2 * y.gamma * f.gamma) -
        (f.rho * y.kappa ^ 3 + 3 * y.rho * y.kappa ^ 2 * f.kappa) ≠ 0 := by
  dsimp only
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [j2_lieDeriv_chi_relation 1 (by nlinarith)]
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

/-- Exact invariance of the unit-sphere constraint `s² + γ² + ρ² = 1` under the repaired
`J₂`-perturbed vector field `j2OrbitalVectorFieldRepaired`. -/
theorem j2_repaired_lieDeriv_unit_sphere (J₂ : ℝ) (y : ArnasLinaresElements) :
    let f := j2OrbitalVectorFieldRepaired J₂ y
    2 * y.s * f.s + 2 * y.gamma * f.gamma + 2 * y.rho * f.rho = 0 := by
  dsimp only [j2OrbitalVectorFieldRepaired]
  ring

/-- Repaired conservation law under `j2OrbitalVectorFieldRepaired`: when the second term of
`dχ/dθ` includes the factor `γ`, the Lie derivative of `χ(s² + γ²) - ρ κ³` vanishes identically
on the constraint manifold. -/
theorem j2_repaired_lieDeriv_chi_relation (J₂ : ℝ) {y : ArnasLinaresElements}
    (hchi : y.chi * (y.s ^ 2 + y.gamma ^ 2) = y.rho * y.kappa ^ 3) :
    let f := j2OrbitalVectorFieldRepaired J₂ y
    f.chi * (y.s ^ 2 + y.gamma ^ 2) + y.chi * (2 * y.s * f.s + 2 * y.gamma * f.gamma) -
      (f.rho * y.kappa ^ 3 + 3 * y.rho * y.kappa ^ 2 * f.kappa) = 0 := by
  dsimp only [j2OrbitalVectorFieldRepaired]
  calc
    (12 * J₂ * y.s * y.gamma * y.chi * y.kappa ^ 3 * (y.lamElem + y.kappa) +
        6 * J₂ * y.s * y.gamma * y.rho * y.chi ^ 2 * (y.lamElem + y.kappa)) *
          (y.s ^ 2 + y.gamma ^ 2) +
        y.chi * (2 * y.s * y.gamma +
          2 * y.gamma * (-y.s - 3 * J₂ * y.s * y.rho ^ 2 * y.kappa ^ 3 * (y.lamElem + y.kappa))) -
        (3 * J₂ * y.s * y.gamma * y.rho * y.kappa ^ 3 * (y.lamElem + y.kappa) * y.kappa ^ 3 +
          3 * y.rho * y.kappa ^ 2 *
            (3 * J₂ * y.s * y.gamma * y.kappa ^ 4 * (y.lamElem + y.kappa))) =
        12 * J₂ * y.s * y.gamma * y.kappa ^ 3 * (y.lamElem + y.kappa) *
          (y.chi * (y.s ^ 2 + y.gamma ^ 2) - y.rho * y.kappa ^ 3) +
        6 * J₂ * y.s * y.gamma * y.rho * y.chi * (y.lamElem + y.kappa) *
          (y.chi * (y.s ^ 2 + y.gamma ^ 2) - y.rho * y.kappa ^ 3) := by ring
    _ = 0 := by rw [hchi, sub_self, mul_zero, mul_zero, add_zero]

/-- Physical `SphericalState` counterexample showing that the printed Eq. (25) violates
conservation of `χ(s² + γ²) = ρ κ³` at an actual physical state `(r = 1, φ = π/6, λ = 0,
p_r = 0, p_φ = 0, p_λ = √3 / 2)` inside the round-trip domain (`r > 0`, `φ ∈ (-π/2, π/2)`,
`|p_λ| < p_θ`). -/
theorem j2_eq25_chi_physical_counterexample :
    let q : SphericalState :=
      { r := 1, φ := Real.pi / 6, lam := 0, pr := 0, pφ := 0, plam := Real.sqrt 3 / 2 }
    let y := toArnasLinares 1 1 q
    let f := j2OrbitalVectorField 1 y
    0 < q.r ∧ -(Real.pi / 2) < q.φ ∧ q.φ < Real.pi / 2 ∧
      |q.plam| < angularMomentumMag q ∧
      y.s ^ 2 + y.gamma ^ 2 + y.rho ^ 2 = 1 ∧
      y.chi * (y.s ^ 2 + y.gamma ^ 2) = y.rho * y.kappa ^ 3 ∧
      f.chi * (y.s ^ 2 + y.gamma ^ 2) + y.chi * (2 * y.s * f.s + 2 * y.gamma * f.gamma) -
        (f.rho * y.kappa ^ 3 + 3 * y.rho * y.kappa ^ 2 * f.kappa) ≠ 0 := by
  dsimp only
  set q₀ : SphericalState :=
    { r := 1, φ := Real.pi / 6, lam := 0, pr := 0, pφ := 0, plam := Real.sqrt 3 / 2 }
  have hcos : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hcos_ne : Real.cos (Real.pi / 6) ≠ 0 := by rw [hcos]; positivity
  have hpθ : angularMomentumMag q₀ = 1 := by
    rw [angularMomentumMag_def]
    have hrad : q₀.pφ ^ 2 + q₀.plam ^ 2 / (Real.cos q₀.φ) ^ 2 = 1 := by
      dsimp only [q₀]; rw [hcos]; field_simp; norm_num
    rw [hrad, Real.sqrt_one]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hplam_lt : |q₀.plam| < angularMomentumMag q₀ := by
    rw [hpθ]
    dsimp only [q₀]
    rw [abs_of_pos (by positivity)]
    nlinarith
  have hsphere := toArnasLinares_s_sq_add_gamma_sq_add_rho_sq 1 1 hcos_ne
    (by rw [hpθ]; exact one_ne_zero)
  have hchi : (toArnasLinares 1 1 q₀).chi *
      ((toArnasLinares 1 1 q₀).s ^ 2 + (toArnasLinares 1 1 q₀).gamma ^ 2) =
      (toArnasLinares 1 1 q₀).rho * (toArnasLinares 1 1 q₀).kappa ^ 3 := by
    refine toArnasLinares_chi_mul_s_sq_add_gamma_sq zero_le_one zero_le_one
      (by rw [hpθ]; exact zero_lt_one) ?_
    simp [q₀, hsin]
  refine ⟨zero_lt_one, by linarith [Real.pi_pos], by linarith [Real.pi_pos], hplam_lt,
    hsphere, hchi, ?_⟩
  rw [j2_lieDeriv_chi_relation 1 hchi]
  have hlam : (toArnasLinares 1 1 q₀).lamElem = 0 := by simp [q₀, hpθ]
  have hkap : (toArnasLinares 1 1 q₀).kappa = 1 := by
    rw [toArnasLinares_kappa_eq zero_le_one zero_le_one, hpθ]; simp
  have hs : (toArnasLinares 1 1 q₀).s = 1 / 2 := by simp [q₀, hsin]
  have hgam : (toArnasLinares 1 1 q₀).gamma = 0 := by simp [q₀]
  have hrho : (toArnasLinares 1 1 q₀).rho = Real.sqrt 3 / 2 := by simp [q₀, hpθ]
  have hchi_val : (toArnasLinares 1 1 q₀).chi = 2 * Real.sqrt 3 := by
    simp [q₀, hpθ, hsin]; ring
  rw [hs, hrho, hkap, hchi_val, hlam, hgam]
  nlinarith

/-! ### 3. Derivation from Spherical Hamilton's Equations (`IsSphericalJ2HamiltonTraj`) -/

private lemma hasDerivAt_sq_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f t * f') t := by
  refine ((hasDerivAt_pow 2 (f t)).comp t hf).congr_deriv ?_
  norm_num

private lemma hasDerivAt_cube_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ f s ^ 3) (3 * f t ^ 2 * f') t := by
  refine ((hasDerivAt_pow 3 (f t)).comp t hf).congr_deriv ?_
  norm_num

private lemma hasDerivAt_cos_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Real.cos (f s)) (-Real.sin (f t) * f') t :=
  (Real.hasDerivAt_cos (f t)).comp t hf

private lemma hasDerivAt_sin_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Real.sin (f s)) (Real.cos (f t) * f') t :=
  (Real.hasDerivAt_sin (f t)).comp t hf

private lemma hasDerivAt_const_div {f : ℝ → ℝ} {f' x : ℝ} (a : ℝ)
    (hf : HasDerivAt f f' x) (hx : f x ≠ 0) :
    HasDerivAt (fun y ↦ a / f y) (-a * f' / f x ^ 2) x := by
  refine ((hf.inv hx).const_mul a).congr_of_eventuallyEq (.of_forall fun y ↦ ?_) |>.congr_deriv ?_
  · simp [div_eq_mul_inv]
  · ring

/-- Exact `s` component of Hamilton's equations along `IsSphericalJ2HamiltonTraj`:
`ds/dt = (p_θ / r²) · (j2OrbitalVectorFieldRepaired J₂ y).s`. -/
theorem hasDerivAt_toArnasLinares_s {μ Rₑ J₂ : ℝ} {q : ℝ → SphericalState}
    (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) {t : ℝ} (hpθ : 0 < angularMomentumMag (q t)) :
    HasDerivAt (fun u ↦ (toArnasLinares μ Rₑ (q u)).s)
      ((angularMomentumMag (q t) / (q t).r ^ 2) *
        (j2OrbitalVectorFieldRepaired J₂ (toArnasLinares μ Rₑ (q t))).s) t := by
  obtain ⟨_, _, _, hdφ, _, _, _, _⟩ := hq t
  refine (hasDerivAt_sin_comp hdφ).congr_of_eventuallyEq (.of_forall fun u ↦ ?_)
    |>.congr_deriv ?_
  · exact toArnasLinares_s μ Rₑ (q u)
  · simp only [j2OrbitalVectorFieldRepaired_s, toArnasLinares_gamma]
    field_simp [hpθ.ne']

/-- Exact `κ` component of Hamilton's equations along `IsSphericalJ2HamiltonTraj`:
`dκ/dt = (p_θ / r²) · (j2OrbitalVectorFieldRepaired J₂ y).κ`. -/
theorem hasDerivAt_toArnasLinares_kappa {μ Rₑ J₂ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ)
    {q : ℝ → SphericalState} (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) {t : ℝ}
    (hpθ : 0 < angularMomentumMag (q t)) :
    HasDerivAt (fun u ↦ (toArnasLinares μ Rₑ (q u)).kappa)
      ((angularMomentumMag (q t) / (q t).r ^ 2) *
        (j2OrbitalVectorFieldRepaired J₂ (toArnasLinares μ Rₑ (q t))).kappa) t := by
  obtain ⟨hr, hc, _, _, _, _, _, _⟩ := hq t
  have hdpθ := hasDerivAt_angularMomentumMag_of_isSphericalJ2HamiltonTraj hq hpθ
  have hdiv := hasDerivAt_const_div (Real.sqrt (μ * Rₑ)) hdpθ hpθ.ne'
  refine (hdiv.congr_of_eventuallyEq (.of_forall fun u ↦ ?_)).congr_deriv ?_
  · exact toArnasLinares_kappa_eq hμ.le hR.le (q u)
  · rw [j2OrbitalVectorFieldRepaired_kappa]
    have hpow4 : (toArnasLinares μ Rₑ (q t)).kappa ^ 4 *
        ((toArnasLinares μ Rₑ (q t)).lamElem + (toArnasLinares μ Rₑ (q t)).kappa) =
        (toArnasLinares μ Rₑ (q t)).kappa *
          ((toArnasLinares μ Rₑ (q t)).kappa ^ 3 *
            ((toArnasLinares μ Rₑ (q t)).lamElem + (toArnasLinares μ Rₑ (q t)).kappa)) := by ring
    rw [mul_assoc _ ((toArnasLinares μ Rₑ (q t)).kappa ^ 4), hpow4,
      toArnasLinares_kappa_cube_mul_lam_add_kappa hμ hR.le hr hpθ.ne']
    simp only [toArnasLinares_s, toArnasLinares_gamma, toArnasLinares_kappa_eq hμ.le hR.le]
    field_simp [hr, hc, hpθ.ne']

/-- Exact `ρ` component of Hamilton's equations along `IsSphericalJ2HamiltonTraj`:
`dρ/dt = (p_θ / r²) · (j2OrbitalVectorFieldRepaired J₂ y).ρ`. -/
theorem hasDerivAt_toArnasLinares_rho {μ Rₑ J₂ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ)
    {q : ℝ → SphericalState} (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) {t : ℝ}
    (hpθ : 0 < angularMomentumMag (q t)) :
    HasDerivAt (fun u ↦ (toArnasLinares μ Rₑ (q u)).rho)
      ((angularMomentumMag (q t) / (q t).r ^ 2) *
        (j2OrbitalVectorFieldRepaired J₂ (toArnasLinares μ Rₑ (q t))).rho) t := by
  obtain ⟨hr, hc, _, _, _, _, _, hdplam⟩ := hq t
  have hdpθ := hasDerivAt_angularMomentumMag_of_isSphericalJ2HamiltonTraj hq hpθ
  refine ((hdplam.div hdpθ hpθ.ne').congr_of_eventuallyEq (.of_forall fun u ↦ ?_)).congr_deriv ?_
  · exact toArnasLinares_rho μ Rₑ (q u)
  · rw [j2OrbitalVectorFieldRepaired_rho,
      mul_assoc _ ((toArnasLinares μ Rₑ (q t)).kappa ^ 3),
      toArnasLinares_kappa_cube_mul_lam_add_kappa hμ hR.le hr hpθ.ne']
    simp only [toArnasLinares_s, toArnasLinares_gamma, toArnasLinares_rho]
    field_simp [hr, hc, hpθ.ne']
    ring

/-- Exact `η` component of Hamilton's equations along `IsSphericalJ2HamiltonTraj`:
`dη/dt = (p_θ / r²) · (j2OrbitalVectorFieldRepaired J₂ y).η`. -/
theorem hasDerivAt_toArnasLinares_eta {μ Rₑ J₂ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ)
    {q : ℝ → SphericalState} (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) {t : ℝ}
    (hpθ : 0 < angularMomentumMag (q t)) :
    HasDerivAt (fun u ↦ (toArnasLinares μ Rₑ (q u)).eta)
      ((angularMomentumMag (q t) / (q t).r ^ 2) *
        (j2OrbitalVectorFieldRepaired J₂ (toArnasLinares μ Rₑ (q t))).eta) t := by
  obtain ⟨hr, hc, _, _, _, hdpr, _, _⟩ := hq t
  refine ((hdpr.mul_const (Real.sqrt (Rₑ / μ))).congr_of_eventuallyEq (.of_forall fun u ↦ ?_))
    |>.congr_deriv ?_
  · exact toArnasLinares_eta μ Rₑ (q u)
  · rw [j2OrbitalVectorFieldRepaired_eta]
    have hsq_term : (toArnasLinares μ Rₑ (q t)).kappa ^ 3 *
        ((toArnasLinares μ Rₑ (q t)).lamElem + (toArnasLinares μ Rₑ (q t)).kappa) ^ 2 =
        (μ * Rₑ ^ 2 / (angularMomentumMag (q t) ^ 2 * (q t).r)) *
          (Real.sqrt (Rₑ / μ) * angularMomentumMag (q t) / (q t).r) := by
      rw [sq, ← mul_assoc, toArnasLinares_kappa_cube_mul_lam_add_kappa hμ hR.le hr hpθ.ne',
        toArnasLinares_lamElem_add_kappa hμ hR.le]
    rw [mul_assoc _ ((toArnasLinares μ Rₑ (q t)).kappa ^ 3), hsq_term]
    simp only [toArnasLinares_lamElem, toArnasLinares_s]
    have hpow_r : (q t).pφ ^ 2 / (q t).r ^ 3 +
        (q t).plam ^ 2 / ((q t).r ^ 3 * (Real.cos (q t).φ) ^ 2) =
        angularMomentumMag (q t) ^ 2 / (q t).r ^ 3 := by
      rw [angularMomentumMag_sq]
      field_simp [hr, hc]
    rw [hpow_r]
    field_simp [hr, hpθ.ne']

/-- Exact `Λ` component of Hamilton's equations along `IsSphericalJ2HamiltonTraj`:
`dΛ/dt = (p_θ / r²) · (j2OrbitalVectorFieldRepaired J₂ y).Λ`. -/
theorem hasDerivAt_toArnasLinares_lamElem {μ Rₑ J₂ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ)
    {q : ℝ → SphericalState} (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) {t : ℝ}
    (hpθ : 0 < angularMomentumMag (q t)) :
    HasDerivAt (fun u ↦ (toArnasLinares μ Rₑ (q u)).lamElem)
      ((angularMomentumMag (q t) / (q t).r ^ 2) *
        (j2OrbitalVectorFieldRepaired J₂ (toArnasLinares μ Rₑ (q t))).lamElem) t := by
  obtain ⟨hr, hc, hdr, _, _, _, _, _⟩ := hq t
  have hdpθ := hasDerivAt_angularMomentumMag_of_isSphericalJ2HamiltonTraj hq hpθ
  have htot := ((hdpθ.div hdr hr).sub (hasDerivAt_const_div μ hdpθ hpθ.ne')).const_mul
    (Real.sqrt (Rₑ / μ))
  refine (htot.congr_of_eventuallyEq (.of_forall fun u ↦ ?_)).congr_deriv ?_
  · exact toArnasLinares_lamElem μ Rₑ (q u)
  · rw [j2OrbitalVectorFieldRepaired_lamElem,
      mul_assoc _ ((toArnasLinares μ Rₑ (q t)).kappa ^ 3),
      toArnasLinares_kappa_cube_mul_lam_add_kappa hμ hR.le hr hpθ.ne',
      toArnasLinares_lamElem_add_two_kappa hμ hR.le]
    simp only [toArnasLinares_eta, toArnasLinares_s, toArnasLinares_gamma]
    field_simp [hr, hc, hpθ.ne']
    ring

/-- Exact `γ` component of Hamilton's equations along `IsSphericalJ2HamiltonTraj`:
`dγ/dt = (p_θ / r²) · (j2OrbitalVectorFieldRepaired J₂ y).γ`. -/
theorem hasDerivAt_toArnasLinares_gamma {μ Rₑ J₂ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ)
    {q : ℝ → SphericalState} (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) {t : ℝ}
    (hpθ : 0 < angularMomentumMag (q t)) :
    HasDerivAt (fun u ↦ (toArnasLinares μ Rₑ (q u)).gamma)
      ((angularMomentumMag (q t) / (q t).r ^ 2) *
        (j2OrbitalVectorFieldRepaired J₂ (toArnasLinares μ Rₑ (q t))).gamma) t := by
  obtain ⟨hr, hc, _, hdφ, _, _, hdpφ, _⟩ := hq t
  have hdpθ := hasDerivAt_angularMomentumMag_of_isSphericalJ2HamiltonTraj hq hpθ
  refine (((hdpφ.div hdpθ hpθ.ne').mul (hasDerivAt_cos_comp hdφ)).congr_of_eventuallyEq
    (.of_forall fun u ↦ ?_)).congr_deriv ?_
  · exact toArnasLinares_gamma μ Rₑ (q u)
  · rw [j2OrbitalVectorFieldRepaired_gamma,
      mul_assoc _ ((toArnasLinares μ Rₑ (q t)).kappa ^ 3),
      toArnasLinares_kappa_cube_mul_lam_add_kappa hμ hR.le hr hpθ.ne']
    simp only [toArnasLinares_s, toArnasLinares_rho, Pi.div_apply]
    have hpθ_sq : angularMomentumMag (q t) ^ 2 * Real.cos (q t).φ ^ 2 =
        (q t).pφ ^ 2 * Real.cos (q t).φ ^ 2 + (q t).plam ^ 2 := by
      rw [angularMomentumMag_sq]; field_simp [hc]
    have hplam_sq : (q t).plam ^ 2 =
        angularMomentumMag (q t) ^ 2 * Real.cos (q t).φ ^ 2 -
          (q t).pφ ^ 2 * Real.cos (q t).φ ^ 2 := by linarith [hpθ_sq]
    field_simp [hr, hc, hpθ.ne']
    rw [hplam_sq]
    ring

/-- Exact `χ` component of Hamilton's equations along `IsSphericalJ2HamiltonTraj`:
`dχ/dt = (p_θ / r²) · (j2OrbitalVectorFieldRepaired J₂ y).χ`. -/
theorem hasDerivAt_toArnasLinares_chi {μ Rₑ J₂ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ)
    {q : ℝ → SphericalState} (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) {t : ℝ}
    (hplam_lt : |(q t).plam| < angularMomentumMag (q t)) :
    HasDerivAt (fun u ↦ (toArnasLinares μ Rₑ (q u)).chi)
      ((angularMomentumMag (q t) / (q t).r ^ 2) *
        (j2OrbitalVectorFieldRepaired J₂ (toArnasLinares μ Rₑ (q t))).chi) t := by
  have hpθ : 0 < angularMomentumMag (q t) := lt_of_le_of_lt (abs_nonneg _) hplam_lt
  obtain ⟨_, hc, _, _, _, _, _, _⟩ := hq t
  have hdpθ := hasDerivAt_angularMomentumMag_of_isSphericalJ2HamiltonTraj hq hpθ
  have hds := hasDerivAt_toArnasLinares_s hq hpθ
  have hdγ := hasDerivAt_toArnasLinares_gamma hμ hR hq hpθ
  have hdκ := hasDerivAt_toArnasLinares_kappa hμ hR hq hpθ
  have hdρ := hasDerivAt_toArnasLinares_rho hμ hR hq hpθ
  set y : ℝ → ArnasLinaresElements := fun u ↦ toArnasLinares μ Rₑ (q u)
  set c : ℝ := angularMomentumMag (q t) / (q t).r ^ 2
  set f := j2OrbitalVectorFieldRepaired J₂ (y t)
  have hsγ_eq (u : ℝ) : (y u).s ^ 2 + (y u).gamma ^ 2 =
      Real.sin (q u).φ ^ 2 + ((q u).pφ / angularMomentumMag (q u)) ^ 2 * Real.cos (q u).φ ^ 2 := by
    dsimp [y]; ring
  have hsγ_pos : 0 < (y t).s ^ 2 + (y t).gamma ^ 2 := by
    rw [hsγ_eq]
    exact s_sq_add_gamma_sq_pos_of_abs_plam_lt hc hplam_lt
  have hsγ_deriv := (hasDerivAt_sq_comp hds).add (hasDerivAt_sq_comp hdγ)
  have hquot_deriv := (hdρ.mul (hasDerivAt_cube_comp hdκ)).div hsγ_deriv hsγ_pos.ne'
  have hev_pθ : ∀ᶠ u in nhds t, 0 < angularMomentumMag (q u) :=
    hdpθ.continuousAt.eventually (lt_mem_nhds hpθ)
  have hev_sγ : ∀ᶠ u in nhds t, 0 < (y u).s ^ 2 + (y u).gamma ^ 2 :=
    hsγ_deriv.continuousAt.eventually (lt_mem_nhds hsγ_pos)
  have hev_eq : (fun u ↦ (y u).chi) =ᶠ[nhds t]
      fun u ↦ ((y u).rho * (y u).kappa ^ 3) / ((y u).s ^ 2 + (y u).gamma ^ 2) := by
    filter_upwards [hev_pθ, hev_sγ] with u hu_pθ hu_sγ
    have hmul := toArnasLinares_chi_mul_s_sq_add_gamma_sq hμ.le hR.le hu_pθ (by
      rw [← hsγ_eq u]; exact hu_sγ.ne')
    exact eq_div_of_mul_eq hu_sγ.ne' hmul
  refine (hquot_deriv.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  have hchi_rel : (y t).chi * ((y t).s ^ 2 + (y t).gamma ^ 2) = (y t).rho * (y t).kappa ^ 3 :=
    toArnasLinares_chi_mul_s_sq_add_gamma_sq hμ.le hR.le hpθ (by
      rw [← hsγ_eq t]; exact hsγ_pos.ne')
  have hrep := j2_repaired_lieDeriv_chi_relation J₂ hchi_rel
  have hsγ_ne : (y t).s ^ 2 + (y t).gamma ^ 2 ≠ 0 := hsγ_pos.ne'
  simp only [Pi.mul_apply, Pi.add_apply]
  have halg : ((c * f.rho * (y t).kappa ^ 3 + (y t).rho * (3 * (y t).kappa ^ 2 * (c * f.kappa))) *
        ((y t).s ^ 2 + (y t).gamma ^ 2) -
        (y t).rho * (y t).kappa ^ 3 * (2 * (y t).s * (c * f.s) + 2 * (y t).gamma * (c * f.gamma))) /
      ((y t).s ^ 2 + (y t).gamma ^ 2) ^ 2 =
      c * ((f.rho * (y t).kappa ^ 3 + 3 * (y t).rho * (y t).kappa ^ 2 * f.kappa) -
        ((y t).rho * (y t).kappa ^ 3 / ((y t).s ^ 2 + (y t).gamma ^ 2)) *
          (2 * (y t).s * f.s + 2 * (y t).gamma * f.gamma)) /
      ((y t).s ^ 2 + (y t).gamma ^ 2) := by
    field_simp [hsγ_ne]
  rw [halg, ← hchi_rel, mul_div_cancel_right₀ (y t).chi hsγ_ne]
  have hlin : f.rho * (y t).kappa ^ 3 + 3 * (y t).rho * (y t).kappa ^ 2 * f.kappa -
      (y t).chi * (2 * (y t).s * f.s + 2 * (y t).gamma * f.gamma) =
      f.chi * ((y t).s ^ 2 + (y t).gamma ^ 2) := by linarith [hrep]
  rw [hlin]
  field_simp [hsγ_ne]

/-- Exact `β` component of Hamilton's equations along `IsSphericalJ2HamiltonTraj` on the
positive-momentum chart (`p_φ > 0`, `p_λ > 0`, `|p_λ| < p_θ`):
`dβ/dt = (p_θ / r²) · (j2OrbitalVectorFieldRepaired J₂ y).β`. -/
theorem hasDerivAt_toArnasLinares_beta {μ Rₑ J₂ : ℝ} (hμ : 0 < μ) (hR : 0 < Rₑ)
    {q : ℝ → SphericalState} (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) {t : ℝ}
    (hpφ : 0 < (q t).pφ) (hplam : 0 < (q t).plam)
    (hplam_lt : |(q t).plam| < angularMomentumMag (q t)) :
    HasDerivAt (fun u ↦ (toArnasLinares μ Rₑ (q u)).beta)
      ((angularMomentumMag (q t) / (q t).r ^ 2) *
        (j2OrbitalVectorFieldRepaired J₂ (toArnasLinares μ Rₑ (q t))).beta) t := by
  have hpθ : 0 < angularMomentumMag (q t) := lt_of_le_of_lt (abs_nonneg _) hplam_lt
  obtain ⟨hr, hc, _, hdφ, hdlam, _, _, hdplam⟩ := hq t
  have hdpθ := hasDerivAt_angularMomentumMag_of_isSphericalJ2HamiltonTraj hq hpθ
  set pθ : ℝ := angularMomentumMag (q t)
  set D : ℝ := pθ ^ 2 - (q t).plam ^ 2
  have hD_pos : 0 < D := by
    have hlt : (q t).plam ^ 2 < pθ ^ 2 := by
      rw [← sq_abs (q t).plam]
      exact sq_lt_sq.mpr (by simpa [abs_of_pos hpθ] using hplam_lt)
    exact sub_pos.mpr hlt
  have hsqrt_D_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hg_pos : 0 < (q t).plam ^ 2 / D := div_pos (sq_pos_of_pos hplam) hD_pos
  have hd_den := (hasDerivAt_sq_comp hdpθ).sub (hasDerivAt_sq_comp hdplam)
  have hd_g : HasDerivAt
      (fun u ↦ (q u).plam ^ 2 / (angularMomentumMag (q u) ^ 2 - (q u).plam ^ 2))
      ((q t).plam ^ 2 *
        (6 * μ * Rₑ ^ 2 * J₂ * (q t).pφ * Real.sin (q t).φ * Real.cos (q t).φ /
          (q t).r ^ 3) / D ^ 2) t := by
    refine ((hasDerivAt_sq_comp hdplam).div hd_den hD_pos.ne').congr_deriv ?_
    dsimp only [Pi.sub_apply]
    have hD_eq : angularMomentumMag (q t) ^ 2 - (q t).plam ^ 2 = D := rfl
    rw [hD_eq]
    field_simp [hpθ.ne', hr, hD_pos.ne']
    ring
  have hd_sqrt_g : HasDerivAt
      (fun u ↦ Real.sqrt ((q u).plam ^ 2 / (angularMomentumMag (q u) ^ 2 - (q u).plam ^ 2)))
      ((q t).plam *
        (3 * μ * Rₑ ^ 2 * J₂ * (q t).pφ * Real.sin (q t).φ * Real.cos (q t).φ /
          (q t).r ^ 3) / (D * Real.sqrt D)) t := by
    refine (hd_g.sqrt hg_pos.ne').congr_deriv ?_
    have hsg : Real.sqrt ((q t).plam ^ 2 / D) = (q t).plam / Real.sqrt D := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hplam.le]
    have hD_eq : angularMomentumMag (q t) ^ 2 - (q t).plam ^ 2 = D := rfl
    rw [hD_eq, hsg]
    field_simp [hplam.ne', hr, hD_pos.ne', hsqrt_D_pos.ne']
    rw [Real.sq_sqrt hD_pos.le]
    ring
  have hd_A := ((Real.hasDerivAt_tan hc).comp t hdφ).mul hd_sqrt_g
  set A : ℝ := Real.tan (q t).φ * Real.sqrt ((q t).plam ^ 2 / D)
  have hD_alt : D =
      (q t).pφ ^ 2 + (q t).plam ^ 2 * Real.sin (q t).φ ^ 2 / Real.cos (q t).φ ^ 2 := by
    dsimp only [D, pθ]
    rw [angularMomentumMag_sq]
    have htrig : 1 - Real.cos (q t).φ ^ 2 = Real.sin (q t).φ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (q t).φ]
    calc
      (q t).pφ ^ 2 + (q t).plam ^ 2 / Real.cos (q t).φ ^ 2 - (q t).plam ^ 2 =
          (q t).pφ ^ 2 +
            (q t).plam ^ 2 * (1 - Real.cos (q t).φ ^ 2) / Real.cos (q t).φ ^ 2 := by
        field_simp [hc]; ring
      _ = (q t).pφ ^ 2 + (q t).plam ^ 2 * Real.sin (q t).φ ^ 2 / Real.cos (q t).φ ^ 2 := by
        rw [htrig]
  have h1_sub_A2 : 1 - A ^ 2 = (q t).pφ ^ 2 / D := by
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt hg_pos.le, Real.tan_eq_sin_div_cos, div_pow]
    field_simp [hc, hD_pos.ne']
    rw [hD_alt]
    field_simp [hc]
    ring
  have h1_sub_A2_pos : 0 < 1 - A ^ 2 := by
    rw [h1_sub_A2]
    exact div_pos (sq_pos_of_pos hpφ) hD_pos
  have hA_ne_neg : A ≠ -1 := by intro h; rw [h] at h1_sub_A2_pos; norm_num at h1_sub_A2_pos
  have hA_ne_pos : A ≠ 1 := by intro h; rw [h] at h1_sub_A2_pos; norm_num at h1_sub_A2_pos
  have hd_arcsin := (Real.hasDerivAt_arcsin hA_ne_neg hA_ne_pos).comp t hd_A
  refine ((hdlam.sub hd_arcsin).congr_of_eventuallyEq (.of_forall fun u ↦ ?_)).congr_deriv ?_
  · exact toArnasLinares_beta μ Rₑ (q u)
  · have hsqrt_g_eq : Real.sqrt ((q t).plam ^ 2 / D) = (q t).plam / Real.sqrt D := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hplam.le]
    have hsqrt_1A_eq : Real.sqrt (1 - A ^ 2) = (q t).pφ / Real.sqrt D := by
      rw [h1_sub_A2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hpφ.le]
    have hchi_eq : (toArnasLinares μ Rₑ (q t)).chi =
        (q t).plam * (Real.sqrt (μ * Rₑ)) ^ 3 / (pθ ^ 2 * D) := by
      rw [toArnasLinares_chi, rpow_three_halves_eq_sqrt_cube (mul_pos hμ hR).le]
      have hsγ_eq : (Real.sin (q t).φ) ^ 2 +
          ((q t).pφ / angularMomentumMag (q t)) ^ 2 * (Real.cos (q t).φ) ^ 2 = D / pθ ^ 2 := by
        have hsphere := toArnasLinares_s_sq_add_gamma_sq_add_rho_sq 1 1 hc hpθ.ne'
        simp only [toArnasLinares_s, toArnasLinares_gamma, toArnasLinares_rho] at hsphere
        dsimp only [D, pθ]
        have h1 : (Real.sin (q t).φ) ^ 2 +
            ((q t).pφ / angularMomentumMag (q t)) ^ 2 * (Real.cos (q t).φ) ^ 2 =
            1 - ((q t).plam / angularMomentumMag (q t)) ^ 2 := by linarith
        rw [h1, div_pow, one_sub_div (pow_ne_zero 2 hpθ.ne')]
      rw [hsγ_eq]
      change ((q t).plam / pθ ^ 4) * ((Real.sqrt (μ * Rₑ)) ^ 3 / (D / pθ ^ 2)) =
        (q t).plam * (Real.sqrt (μ * Rₑ)) ^ 3 / (pθ ^ 2 * D)
      field_simp [hpθ.ne', hD_pos.ne']
    have hchi_lam : (toArnasLinares μ Rₑ (q t)).chi *
        ((toArnasLinares μ Rₑ (q t)).lamElem + (toArnasLinares μ Rₑ (q t)).kappa) =
        (q t).plam * μ * Rₑ ^ 2 / (pθ * D * (q t).r) := by
      rw [hchi_eq, toArnasLinares_lamElem_add_kappa hμ hR.le]
      dsimp only [pθ]
      calc
        ((q t).plam * Real.sqrt (μ * Rₑ) ^ 3 / (angularMomentumMag (q t) ^ 2 * D)) *
            (Real.sqrt (Rₑ / μ) * angularMomentumMag (q t) / (q t).r) =
            (q t).plam * (Real.sqrt (μ * Rₑ) ^ 3 * Real.sqrt (Rₑ / μ)) *
              angularMomentumMag (q t) / (angularMomentumMag (q t) ^ 2 * D * (q t).r) := by ring
        _ = (q t).plam * (μ * Rₑ ^ 2) * angularMomentumMag (q t) /
              (angularMomentumMag (q t) ^ 2 * D * (q t).r) := by
            rw [sqrt_mul_pow_three_mul_sqrt_div hμ hR.le]
        _ = (q t).plam * μ * Rₑ ^ 2 / (angularMomentumMag (q t) * D * (q t).r) := by
            field_simp [hpθ.ne', hD_pos.ne', hr]
    rw [j2OrbitalVectorFieldRepaired_beta, mul_assoc _ ((toArnasLinares μ Rₑ (q t)).chi), hchi_lam]
    simp only [toArnasLinares_s]
    dsimp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply, pθ]
    rw [hsqrt_1A_eq, hsqrt_g_eq, Real.tan_eq_sin_div_cos]
    have hpθ_ne : angularMomentumMag (q t) ≠ 0 := hpθ.ne'
    field_simp [hr, hc, hpθ_ne, hpφ.ne', hplam.ne', hD_pos.ne', hsqrt_D_pos.ne']
    ring

/-- **Full Hamiltonian derivation of the repaired Eq. (25) vector field**: along any canonical
spherical Hamilton trajectory `q` satisfying `IsSphericalJ2HamiltonTraj μ Rₑ J₂ q`, the time
derivative of the Arnas–Linares element vector equals `(p_θ / r²)` times
`j2OrbitalVectorFieldRepaired J₂ (toArnasLinares μ Rₑ (q t))`. -/
theorem hasDerivAt_toArnasLinares_of_isSphericalJ2HamiltonTraj {μ Rₑ J₂ : ℝ}
    (hμ : 0 < μ) (hR : 0 < Rₑ) {q : ℝ → SphericalState}
    (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) {t : ℝ}
    (hpφ : 0 < (q t).pφ) (hplam : 0 < (q t).plam)
    (hplam_lt : |(q t).plam| < angularMomentumMag (q t)) :
    HasDerivAt (fun u ↦ (toArnasLinares μ Rₑ (q u)).toVec)
      ((angularMomentumMag (q t) / (q t).r ^ 2) •
        (j2OrbitalVectorFieldRepaired J₂ (toArnasLinares μ Rₑ (q t))).toVec) t := by
  have hpθ : 0 < angularMomentumMag (q t) := lt_of_le_of_lt (abs_nonneg _) hplam_lt
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_toArnasLinares_lamElem hμ hR hq hpθ
  · exact hasDerivAt_toArnasLinares_eta hμ hR hq hpθ
  · exact hasDerivAt_toArnasLinares_s hq hpθ
  · exact hasDerivAt_toArnasLinares_gamma hμ hR hq hpθ
  · exact hasDerivAt_toArnasLinares_kappa hμ hR hq hpθ
  · exact hasDerivAt_toArnasLinares_beta hμ hR hq hpφ hplam hplam_lt
  · exact hasDerivAt_toArnasLinares_chi hμ hR hq hplam_lt
  · exact hasDerivAt_toArnasLinares_rho hμ hR hq hpθ

/-! ### 4. Section 3.2 Polynomial Degree Bound (Degree `≤ 7`) -/

/-- Coordinate monomial `X_k` in `ℝ[X₀, …, X₇]`. -/
noncomputable abbrev xVar (k : Fin 8) : MvPolynomial (Fin 8) ℝ :=
  MvPolynomial.X k

/-- Constant polynomial `C c` in `ℝ[X₀, …, X₇]`. -/
noncomputable abbrev cVal (c : ℝ) : MvPolynomial (Fin 8) ℝ :=
  MvPolynomial.C c

/-- Explicit multivariate polynomial representation of the 8 components of
`j2OrbitalVectorField J₂` in variables `(Λ, η, s, γ, κ, β, χ, ρ)`. -/
noncomputable def j2OrbitalMvPoly (J₂ : ℝ) : Fin 8 → MvPolynomial (Fin 8) ℝ
  | 0 => -xVar 1 - cVal (3 * J₂) * xVar 2 * xVar 3 * (xVar 4) ^ 3 *
      (xVar 0 + xVar 4) * (xVar 0 + cVal 2 * xVar 4)
  | 1 => xVar 0 + cVal ((3 / 2 : ℝ) * J₂) * (xVar 4) ^ 3 *
      (xVar 0 + xVar 4) ^ 2 * (cVal 3 * (xVar 2) ^ 2 - 1)
  | 2 => xVar 3
  | 3 => -xVar 2 - cVal (3 * J₂) * xVar 2 * (xVar 7) ^ 2 *
      (xVar 4) ^ 3 * (xVar 0 + xVar 4)
  | 4 => cVal (3 * J₂) * xVar 2 * xVar 3 * (xVar 4) ^ 4 * (xVar 0 + xVar 4)
  | 5 => -cVal (3 * J₂) * (xVar 2) ^ 2 * xVar 6 * (xVar 0 + xVar 4)
  | 6 => cVal (12 * J₂) * xVar 2 * xVar 3 * xVar 6 * (xVar 4) ^ 3 * (xVar 0 + xVar 4) +
      cVal (6 * J₂) * xVar 2 * xVar 7 * (xVar 6) ^ 2 * (xVar 0 + xVar 4)
  | 7 => cVal (3 * J₂) * xVar 2 * xVar 3 * xVar 7 * (xVar 4) ^ 3 * (xVar 0 + xVar 4)

/-- Evaluating `j2OrbitalMvPoly J₂` at `y.toVec` reproduces `j2OrbitalVectorField J₂ y`. -/
theorem eval_j2OrbitalMvPoly (J₂ : ℝ) (y : ArnasLinaresElements) (i : Fin 8) :
    MvPolynomial.eval y.toVec (j2OrbitalMvPoly J₂ i) =
      (j2OrbitalVectorField J₂ y).toVec i := by
  fin_cases i <;> simp [j2OrbitalMvPoly, j2OrbitalVectorField]

/-- Explicit multivariate polynomial representation of the 8 components of
`j2OrbitalVectorFieldRepaired J₂` in variables `(Λ, η, s, γ, κ, β, χ, ρ)`. -/
noncomputable def j2OrbitalMvPolyRepaired (J₂ : ℝ) (i : Fin 8) : MvPolynomial (Fin 8) ℝ :=
  if i = 6 then
    cVal (12 * J₂) * xVar 2 * xVar 3 * xVar 6 * (xVar 4) ^ 3 * (xVar 0 + xVar 4) +
      cVal (6 * J₂) * xVar 2 * xVar 3 * xVar 7 * (xVar 6) ^ 2 * (xVar 0 + xVar 4)
  else j2OrbitalMvPoly J₂ i

/-- Evaluating `j2OrbitalMvPolyRepaired J₂` at `y.toVec` reproduces
`j2OrbitalVectorFieldRepaired J₂ y`. -/
theorem eval_j2OrbitalMvPolyRepaired (J₂ : ℝ) (y : ArnasLinaresElements) (i : Fin 8) :
    MvPolynomial.eval y.toVec (j2OrbitalMvPolyRepaired J₂ i) =
      (j2OrbitalVectorFieldRepaired J₂ y).toVec i := by
  fin_cases i <;>
    simp [j2OrbitalMvPolyRepaired, j2OrbitalMvPoly, j2OrbitalVectorFieldRepaired]

private lemma totalDegree_neg_le (q : MvPolynomial (Fin 8) ℝ) :
    (-q).totalDegree ≤ q.totalDegree := by
  rw [← neg_one_smul ℝ q]
  exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) q

private lemma totalDegree_sub_le (p q : MvPolynomial (Fin 8) ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  have h1 : p.totalDegree ≤ max p.totalDegree q.totalDegree := le_max_left _ _
  have h2 : (-q).totalDegree ≤ max p.totalDegree q.totalDegree :=
    le_trans (totalDegree_neg_le q) (le_max_right _ _)
  exact le_trans (MvPolynomial.totalDegree_add p (-q)) (max_le h1 h2)

private lemma totalDegree_xVar (k : Fin 8) : (xVar k).totalDegree = 1 :=
  MvPolynomial.totalDegree_X k

private lemma totalDegree_xVar_pow (k : Fin 8) (n : ℕ) : ((xVar k) ^ n).totalDegree = n :=
  MvPolynomial.totalDegree_X_pow k n

private lemma totalDegree_cVal (c : ℝ) : (cVal c).totalDegree = 0 :=
  MvPolynomial.totalDegree_C c

private lemma totalDegree_cVal_mul_le (c : ℝ) (p : MvPolynomial (Fin 8) ℝ) :
    (cVal c * p).totalDegree ≤ p.totalDegree := by
  calc
    (cVal c * p).totalDegree ≤ (cVal c).totalDegree + p.totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ = p.totalDegree := by rw [totalDegree_cVal, zero_add]

private lemma totalDegree_mul_le_of_le {p q : MvPolynomial (Fin 8) ℝ} {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    (p * q).totalDegree ≤ a + b :=
  le_trans (MvPolynomial.totalDegree_mul p q) (Nat.add_le_add hp hq)

/-- **Maximum polynomial degree bound (Section 3.2)**: every component of the printed
`J₂`-perturbed orbital element vector field has total polynomial degree at most `7`. -/
theorem totalDegree_j2OrbitalMvPoly_le (J₂ : ℝ) (i : Fin 8) :
    (j2OrbitalMvPoly J₂ i).totalDegree ≤ 7 := by
  have hx (k : Fin 8) : (xVar k).totalDegree ≤ 1 := by rw [totalDegree_xVar]
  have hxp (k : Fin 8) (n : ℕ) : ((xVar k) ^ n).totalDegree ≤ n := by rw [totalDegree_xVar_pow]
  have h04 : (xVar 0 + xVar 4).totalDegree ≤ 1 :=
    le_trans (MvPolynomial.totalDegree_add _ _) (max_le (hx 0) (hx 4))
  fin_cases i
  · dsimp only [j2OrbitalMvPoly]
    refine le_trans (totalDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_neg_le _) (le_trans (hx 1) (by decide))
    · have h04_2 : (xVar 0 + cVal 2 * xVar 4).totalDegree ≤ 1 :=
        le_trans (MvPolynomial.totalDegree_add _ _)
          (max_le (hx 0) (le_trans (totalDegree_cVal_mul_le 2 _) (hx 4)))
      have h1 : (cVal (3 * J₂) * xVar 2).totalDegree ≤ 1 :=
        le_trans (totalDegree_cVal_mul_le _ _) (hx 2)
      have h2 := totalDegree_mul_le_of_le h1 (hx 3)
      have h3 := totalDegree_mul_le_of_le h2 (hxp 4 3)
      have h4 := totalDegree_mul_le_of_le h3 h04
      exact totalDegree_mul_le_of_le h4 h04_2
  · dsimp only [j2OrbitalMvPoly]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (hx 0) (by decide)
    · have h1 : (cVal ((3 / 2 : ℝ) * J₂) * (xVar 4) ^ 3).totalDegree ≤ 3 :=
        le_trans (totalDegree_cVal_mul_le _ _) (hxp 4 3)
      have hsq : ((xVar 0 + xVar 4) ^ 2).totalDegree ≤ 2 := by
        calc
          ((xVar 0 + xVar 4) ^ 2).totalDegree ≤ 2 * (xVar 0 + xVar 4).totalDegree :=
            MvPolynomial.totalDegree_pow _ 2
          _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 h04
          _ = 2 := Nat.mul_one 2
      have hquad : (cVal 3 * (xVar 2) ^ 2 - 1).totalDegree ≤ 2 :=
        le_trans (totalDegree_sub_le _ _)
          (max_le (le_trans (totalDegree_cVal_mul_le 3 _) (hxp 2 2)) (by simp))
      exact totalDegree_mul_le_of_le (totalDegree_mul_le_of_le h1 hsq) hquad
  · dsimp only [j2OrbitalMvPoly]; exact le_trans (hx 3) (by decide)
  · dsimp only [j2OrbitalMvPoly]
    refine le_trans (totalDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_neg_le _) (le_trans (hx 2) (by decide))
    · have h1 : (cVal (3 * J₂) * xVar 2).totalDegree ≤ 1 :=
        le_trans (totalDegree_cVal_mul_le _ _) (hx 2)
      have h2 := totalDegree_mul_le_of_le h1 (hxp 7 2)
      have h3 := totalDegree_mul_le_of_le h2 (hxp 4 3)
      exact totalDegree_mul_le_of_le h3 h04
  · dsimp only [j2OrbitalMvPoly]
    have h1 : (cVal (3 * J₂) * xVar 2).totalDegree ≤ 1 :=
      le_trans (totalDegree_cVal_mul_le _ _) (hx 2)
    have h2 := totalDegree_mul_le_of_le h1 (hx 3)
    have h3 := totalDegree_mul_le_of_le h2 (hxp 4 4)
    exact totalDegree_mul_le_of_le h3 h04
  · dsimp only [j2OrbitalMvPoly]
    have h1 : (cVal (3 * J₂) * (xVar 2) ^ 2).totalDegree ≤ 2 :=
      le_trans (totalDegree_cVal_mul_le _ _) (hxp 2 2)
    have h2 : (-cVal (3 * J₂) * (xVar 2) ^ 2).totalDegree ≤ 2 := by
      rw [neg_mul]
      exact le_trans (totalDegree_neg_le _) h1
    have h3 := totalDegree_mul_le_of_le h2 (hx 6)
    exact le_trans (totalDegree_mul_le_of_le h3 h04) (by decide)
  · dsimp only [j2OrbitalMvPoly]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · have h1 : (cVal (12 * J₂) * xVar 2).totalDegree ≤ 1 :=
        le_trans (totalDegree_cVal_mul_le _ _) (hx 2)
      have h2 := totalDegree_mul_le_of_le h1 (hx 3)
      have h3 := totalDegree_mul_le_of_le h2 (hx 6)
      have h4 := totalDegree_mul_le_of_le h3 (hxp 4 3)
      exact totalDegree_mul_le_of_le h4 h04
    · have h1 : (cVal (6 * J₂) * xVar 2).totalDegree ≤ 1 :=
        le_trans (totalDegree_cVal_mul_le _ _) (hx 2)
      have h2 := totalDegree_mul_le_of_le h1 (hx 7)
      have h3 := totalDegree_mul_le_of_le h2 (hxp 6 2)
      exact le_trans (totalDegree_mul_le_of_le h3 h04) (by decide)
  · dsimp only [j2OrbitalMvPoly]
    have h1 : (cVal (3 * J₂) * xVar 2).totalDegree ≤ 1 :=
      le_trans (totalDegree_cVal_mul_le _ _) (hx 2)
    have h2 := totalDegree_mul_le_of_le h1 (hx 3)
    have h3 := totalDegree_mul_le_of_le h2 (hx 7)
    have h4 := totalDegree_mul_le_of_le h3 (hxp 4 3)
    exact totalDegree_mul_le_of_le h4 h04

/-- **Maximum polynomial degree bound (repaired Eq. (25))**: every component of
`j2OrbitalVectorFieldRepaired J₂` also has total polynomial degree at most `7`. -/
theorem totalDegree_j2OrbitalMvPolyRepaired_le (J₂ : ℝ) (i : Fin 8) :
    (j2OrbitalMvPolyRepaired J₂ i).totalDegree ≤ 7 := by
  by_cases hi : i = 6
  · subst hi
    simp only [j2OrbitalMvPolyRepaired, ↓reduceIte]
    have hx (k : Fin 8) : (xVar k).totalDegree ≤ 1 := by rw [totalDegree_xVar]
    have hxp (k : Fin 8) (n : ℕ) : ((xVar k) ^ n).totalDegree ≤ n := by rw [totalDegree_xVar_pow]
    have h04 : (xVar 0 + xVar 4).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_add _ _) (max_le (hx 0) (hx 4))
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · have h1 : (cVal (12 * J₂) * xVar 2).totalDegree ≤ 1 :=
        le_trans (totalDegree_cVal_mul_le _ _) (hx 2)
      have h2 := totalDegree_mul_le_of_le h1 (hx 3)
      have h3 := totalDegree_mul_le_of_le h2 (hx 6)
      have h4 := totalDegree_mul_le_of_le h3 (hxp 4 3)
      exact totalDegree_mul_le_of_le h4 h04
    · have h1 : (cVal (6 * J₂) * xVar 2).totalDegree ≤ 1 :=
        le_trans (totalDegree_cVal_mul_le _ _) (hx 2)
      have h2 := totalDegree_mul_le_of_le h1 (hx 3)
      have h3 := totalDegree_mul_le_of_le h2 (hx 7)
      have h4 := totalDegree_mul_le_of_le h3 (hxp 6 2)
      exact le_trans (totalDegree_mul_le_of_le h4 h04) (by decide)
  · simp only [j2OrbitalMvPolyRepaired, hi, ↓reduceIte]
    exact totalDegree_j2OrbitalMvPoly_le J₂ i

end Papers.arxiv_2212_01390
