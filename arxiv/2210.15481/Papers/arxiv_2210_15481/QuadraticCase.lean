module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, Jorge Arroyo-Esquivel, and
   Juan Gabriel Calvo, "A mathematical model with nonlinear relapse: conditions for a
   forward-backward bifurcation", arXiv:2210.15481 (2022-10-17),
   https://arxiv.org/abs/2210.15481. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2210_15481.Model

/-!
# Endemic Equilibria and Backward Bifurcation at `ν = 0` (`arXiv:2210.15481`)

This module formalizes Section 3.2.1 (`ν = 0`: absence of willingness factor) from
*A mathematical model with nonlinear relapse: conditions for a forward-backward bifurcation*
(`arXiv:2210.15481`, `JBD.tex`, lines 219–253):

- **Steady-state parameterization (`JBD.tex` line 221) and quadratic equation (lines 232–238)**:
  `Papers.arxiv_2210_15481.s1Star`, `Papers.arxiv_2210_15481.sTilde1Star`,
  `Papers.arxiv_2210_15481.endemicPointNuZero`, `Papers.arxiv_2210_15481.quadCoeff2`,
  `Papers.arxiv_2210_15481.quadCoeff1`, `Papers.arxiv_2210_15481.quadCoeff0`,
  `Papers.arxiv_2210_15481.quadPoly`, `Papers.arxiv_2210_15481.quadPolynomial`,
  `Papers.arxiv_2210_15481.endemic_nu_zero_iff`, and
  `Papers.arxiv_2210_15481.endemicPointNuZero_mem_massSimplex`.
- **Critical threshold and discriminant identity (, line 241)**:
  `Papers.arxiv_2210_15481.RcQuad`, `Papers.arxiv_2210_15481.RcQuadMinus`,
  `Papers.arxiv_2210_15481.RcQuad_pos`, `Papers.arxiv_2210_15481.RcQuad_le_one`,
  `Papers.arxiv_2210_15481.RcQuad_lt_one_iff`, and `Papers.arxiv_2210_15481.discrim_quadPoly`.
- **Complete positive-equilibrium classification (`JBD.tex` line 244, sharp & repaired)**:
  `Papers.arxiv_2210_15481.no_pos_equilibria_of_R0_lt_RcQuad`,
  `Papers.arxiv_2210_15481.two_pos_roots_quadPoly_iff`,
  `Papers.arxiv_2210_15481.two_pos_equilibria_nu_zero_iff`,
  `Papers.arxiv_2210_15481.exists_unique_pos_root_of_R0_eq_RcQuad`,
  `Papers.arxiv_2210_15481.exists_unique_pos_equilibrium_of_R0_eq_RcQuad`,
  `Papers.arxiv_2210_15481.exists_unique_pos_root_of_one_lt_R0`,
  `Papers.arxiv_2210_15481.exists_unique_pos_equilibrium_of_one_lt_R0`,
  `Papers.arxiv_2210_15481.no_pos_equilibria_of_Rphi_mul_one_sub_Rmu_le_one`, and
  `Papers.arxiv_2210_15481.counterexample_line244_no_pos_equilibria`.
- **Figure 1 (, line 250) benchmark witness**:
  `Papers.arxiv_2210_15481.paperFig1Params_spec` and
  `Papers.arxiv_2210_15481.paperFig1_bifurcation_witnesses`.

## Main declarations

- `Papers.arxiv_2210_15481.s1Star`, `Papers.arxiv_2210_15481.sTilde1Star`,
  `Papers.arxiv_2210_15481.endemicPointNuZero`, `Papers.arxiv_2210_15481.quadCoeff2`,
  `Papers.arxiv_2210_15481.quadCoeff1`, `Papers.arxiv_2210_15481.quadCoeff0`,
  `Papers.arxiv_2210_15481.quadPoly`, `Papers.arxiv_2210_15481.quadPolynomial`,
  `Papers.arxiv_2210_15481.endemic_nu_zero_iff`,
  `Papers.arxiv_2210_15481.endemic_nu_zero_massSimplex_iff`,
  `Papers.arxiv_2210_15481.endemicPointNuZero_mem_massSimplex`.
- `Papers.arxiv_2210_15481.RcQuad`, `Papers.arxiv_2210_15481.RcQuadMinus`,
  `Papers.arxiv_2210_15481.RcQuad_pos`, `Papers.arxiv_2210_15481.RcQuadMinus_pos`,
  `Papers.arxiv_2210_15481.RcQuad_le_one`, `Papers.arxiv_2210_15481.RcQuad_lt_one_iff`,
  `Papers.arxiv_2210_15481.discrim_quadPoly`,
  `Papers.arxiv_2210_15481.discrim_quadPoly_lt_zero_iff`.
- `Papers.arxiv_2210_15481.no_pos_roots_of_R0_lt_RcQuad`,
  `Papers.arxiv_2210_15481.no_pos_equilibria_of_R0_lt_RcQuad`,
  `Papers.arxiv_2210_15481.two_pos_roots_quadPoly_iff`,
  `Papers.arxiv_2210_15481.two_pos_equilibria_nu_zero_iff`,
  `Papers.arxiv_2210_15481.exists_unique_pos_root_of_R0_eq_RcQuad`,
  `Papers.arxiv_2210_15481.exists_unique_pos_equilibrium_of_R0_eq_RcQuad`,
  `Papers.arxiv_2210_15481.exists_unique_pos_root_of_one_lt_R0`,
  `Papers.arxiv_2210_15481.exists_unique_pos_equilibrium_of_one_lt_R0`,
  `Papers.arxiv_2210_15481.no_pos_equilibria_of_Rphi_mul_one_sub_Rmu_le_one`,
  `Papers.arxiv_2210_15481.counterexample_line244_no_pos_equilibria`.
- `Papers.arxiv_2210_15481.paperFig1Params_spec`,
  `Papers.arxiv_2210_15481.paperFig1_bifurcation_witnesses`.

## Source correspondence

- `JBD.tex`, Section 3.2.1 (lines 219–253):
  - Line 221 & lines 232–238: `Papers.arxiv_2210_15481.s1Star`,
    `Papers.arxiv_2210_15481.sTilde1Star`, `Papers.arxiv_2210_15481.endemicPointNuZero`,
    `Papers.arxiv_2210_15481.quadCoeff2`, `Papers.arxiv_2210_15481.quadCoeff1`,
    `Papers.arxiv_2210_15481.quadCoeff0`, `Papers.arxiv_2210_15481.quadPoly`,
    `Papers.arxiv_2210_15481.quadPolynomial`, `Papers.arxiv_2210_15481.endemic_nu_zero_iff`,
    `Papers.arxiv_2210_15481.endemicPointNuZero_mem_massSimplex`.
  - Eq.  (lines 240–242): `Papers.arxiv_2210_15481.RcQuad`,
    `Papers.arxiv_2210_15481.RcQuad_pos`, `Papers.arxiv_2210_15481.RcQuad_le_one`,
    `Papers.arxiv_2210_15481.discrim_quadPoly`.
  - Line 244 (sharp repaired classification):
    `Papers.arxiv_2210_15481.no_pos_equilibria_of_R0_lt_RcQuad`,
    `Papers.arxiv_2210_15481.two_pos_equilibria_nu_zero_iff`,
    `Papers.arxiv_2210_15481.exists_unique_pos_equilibrium_of_R0_eq_RcQuad`,
    `Papers.arxiv_2210_15481.exists_unique_pos_equilibrium_of_one_lt_R0`,
    `Papers.arxiv_2210_15481.no_pos_equilibria_of_Rphi_mul_one_sub_Rmu_le_one`.
  - Figure 1  (lines 246–253): `Papers.arxiv_2210_15481.paperFig1Params_spec`,
    `Papers.arxiv_2210_15481.paperFig1_bifurcation_witnesses`.

## Formalization Notes

- `JBD.tex` (arXiv:2210.15481, Section 3.2.1, line 244): the paper
  states that there are two positive endemic equilibria whenever `R_c < R_0 < 1`, omitting the
  necessary condition `1 < R_φ * (1 - R_μ)` (not implied by `R_φ > 1` on line 215). When
  `R_φ * (1 - R_μ) ≤ 1` and `R_0 ≤ 1`, all coefficients `x₂, x₁, x₀` are nonnegative and not all
  zero, so zero positive equilibria exist
  (`Papers.arxiv_2210_15481.no_pos_equilibria_of_Rphi_mul_one_sub_Rmu_le_one`), even with
  `R_φ > 1` and `R_c < R_0 < 1`
  (`Papers.arxiv_2210_15481.counterexample_line244_no_pos_equilibria`). Under the repaired
  condition `1 < R_φ * (1 - R_μ) ∧ R_c < R_0`,
  `Papers.arxiv_2210_15481.two_pos_equilibria_nu_zero_iff` holds unconditionally for `R_0 < 1`.
  Also, for `0 ≤ R_0 ≤ RcQuadMinus`, the quadratic has nonnegative discriminant and nonpositive
  real roots rather than no real roots, yet zero positive endemic equilibria exist for all
  `R_0 < R_c` (`Papers.arxiv_2210_15481.no_pos_equilibria_of_R0_lt_RcQuad`).
-/

@[expose] public section

open Filter Set
open scoped Polynomial

noncomputable section

namespace Papers.arxiv_2210_15481

/-! ### 1. Steady-State Parameterization and Quadratic Equation -/

/-- Susceptible equilibrium fraction `s₁*(a) = μ / (β κ a + μ)` for `ν = 0`. -/
def s1Star (p : RelapseParams) (a : ℝ) : ℝ :=
  p.μ / (p.β * p.κ * a + p.μ)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.s1Star`. -/
theorem s1Star_def (p : RelapseParams) (a : ℝ) :
    s1Star p a = p.μ / (p.β * p.κ * a + p.μ) := rfl

/-- Positivity of `s1Star p a` when `0 < μ`, `0 ≤ β, κ`, and `0 ≤ a`. -/
theorem s1Star_pos {p : RelapseParams} (hμ : 0 < p.μ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ)
    {a : ℝ} (ha : 0 ≤ a) : 0 < s1Star p a := by
  rw [s1Star_def]
  exact div_pos hμ (by linarith [mul_nonneg (mul_nonneg hβ hκ) ha])

/-- Temporarily reformed equilibrium fraction `s̃₁*(a) = γ a / (φ a + μ)` for `ν = 0`. -/
def sTilde1Star (p : RelapseParams) (a : ℝ) : ℝ :=
  p.γ * a / (p.φ * a + p.μ)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.sTilde1Star`. -/
theorem sTilde1Star_def (p : RelapseParams) (a : ℝ) :
    sTilde1Star p a = p.γ * a / (p.φ * a + p.μ) := rfl

/-- Nonnegativity of `sTilde1Star p a` when `0 < μ`, `0 ≤ γ, φ`, and `0 ≤ a`. -/
theorem sTilde1Star_nonneg {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ)
    {a : ℝ} (ha : 0 ≤ a) : 0 ≤ sTilde1Star p a := by
  rw [sTilde1Star_def]
  exact div_nonneg (mul_nonneg hγ ha) (by linarith [mul_nonneg hφ ha])

/-- Parameterized candidate endemic steady state `(s₁*(a), a, s̃₁*(a))` in `EuclideanSpace ℝ
(Fin 3)` for `ν = 0`. -/
def endemicPointNuZero (p : RelapseParams) (a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![s1Star p a, a, sTilde1Star p a]

/-- Definitional unfolding of `Papers.arxiv_2210_15481.endemicPointNuZero`. -/
theorem endemicPointNuZero_def (p : RelapseParams) (a : ℝ) :
    endemicPointNuZero p a = WithLp.toLp 2 ![s1Star p a, a, sTilde1Star p a] := rfl

/-- Zeroth (`s`) coordinate of `endemicPointNuZero`. -/
@[simp, grind =]
theorem endemicPointNuZero_apply_zero (p : RelapseParams) (a : ℝ) :
    endemicPointNuZero p a 0 = s1Star p a := rfl

/-- First (`a`) coordinate of `endemicPointNuZero`. -/
@[simp, grind =]
theorem endemicPointNuZero_apply_one (p : RelapseParams) (a : ℝ) :
    endemicPointNuZero p a 1 = a := rfl

/-- Second (`s̃`) coordinate of `endemicPointNuZero`. -/
@[simp, grind =]
theorem endemicPointNuZero_apply_two (p : RelapseParams) (a : ℝ) :
    endemicPointNuZero p a 2 = sTilde1Star p a := rfl

/-- Quadratic coefficient `x₂ = R_φ * R₀` of the `ν = 0` equilibrium polynomial. -/
def quadCoeff2 (p : RelapseParams) : ℝ :=
  Rphi p * R0 p

/-- Definitional unfolding of `Papers.arxiv_2210_15481.quadCoeff2`. -/
theorem quadCoeff2_def (p : RelapseParams) : quadCoeff2 p = Rphi p * R0 p := rfl

/-- Linear coefficient `x₁ = R₀ * (1 - R_φ) + R_μ * R_φ` of the `ν = 0` equilibrium polynomial.
-/
def quadCoeff1 (p : RelapseParams) : ℝ :=
  R0 p * (1 - Rphi p) + Rmu p * Rphi p

/-- Definitional unfolding of `Papers.arxiv_2210_15481.quadCoeff1`. -/
theorem quadCoeff1_def (p : RelapseParams) :
    quadCoeff1 p = R0 p * (1 - Rphi p) + Rmu p * Rphi p := rfl

/-- Constant coefficient `x₀ = R_μ * (1 - R₀)` of the `ν = 0` equilibrium polynomial. -/
def quadCoeff0 (p : RelapseParams) : ℝ :=
  Rmu p * (1 - R0 p)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.quadCoeff0`. -/
theorem quadCoeff0_def (p : RelapseParams) : quadCoeff0 p = Rmu p * (1 - R0 p) := rfl

/-- Equilibrium quadratic expression `x₂ a² + x₁ a + x₀` for `ν = 0`. -/
def quadPoly (p : RelapseParams) (a : ℝ) : ℝ :=
  quadCoeff2 p * a ^ 2 + quadCoeff1 p * a + quadCoeff0 p

/-- Definitional unfolding of `Papers.arxiv_2210_15481.quadPoly`. -/
theorem quadPoly_def (p : RelapseParams) (a : ℝ) :
    quadPoly p a = quadCoeff2 p * a ^ 2 + quadCoeff1 p * a + quadCoeff0 p := rfl

/-- Expanded form `x₂ * (a * a) + x₁ * a + x₀` matching `QuadraticDiscriminant`. -/
theorem quadPoly_eq_mul_self (p : RelapseParams) (a : ℝ) :
    quadPoly p a = quadCoeff2 p * (a * a) + quadCoeff1 p * a + quadCoeff0 p := by
  rw [quadPoly_def, sq]

/-- Polynomial `x₂ X² + x₁ X + x₀` in `ℝ[X]` for `ν = 0` endemic equilibria. -/
def quadPolynomial (p : RelapseParams) : ℝ[X] :=
  Polynomial.C (quadCoeff2 p) * Polynomial.X ^ 2 +
    Polynomial.C (quadCoeff1 p) * Polynomial.X + Polynomial.C (quadCoeff0 p)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.quadPolynomial`. -/
theorem quadPolynomial_def (p : RelapseParams) :
    quadPolynomial p =
      Polynomial.C (quadCoeff2 p) * Polynomial.X ^ 2 +
        Polynomial.C (quadCoeff1 p) * Polynomial.X + Polynomial.C (quadCoeff0 p) := rfl

/-- Evaluating `quadPolynomial p` at `a` equals `quadPoly p a`. -/
@[simp, grind =]
theorem quadPolynomial_eval (p : RelapseParams) (a : ℝ) :
    (quadPolynomial p).eval a = quadPoly p a := by
  rw [quadPolynomial_def, quadPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul_X_pow, Polynomial.eval_mul_X,
    Polynomial.eval_C]

/-- Root characterization `(quadPolynomial p).IsRoot a ↔ quadPoly p a = 0`. -/
theorem quadPolynomial_isRoot_iff (p : RelapseParams) (a : ℝ) :
    (quadPolynomial p).IsRoot a ↔ quadPoly p a = 0 := by
  rw [Polynomial.IsRoot.def, quadPolynomial_eval]

private lemma rescaledReducingFactor_eq_kappa {p : RelapseParams} (hν : p.ν = 0) (sTilde : ℝ) :
    rescaledReducingFactor p sTilde = p.κ := by
  rw [rescaledReducingFactor_def, hν, zero_mul, add_zero, div_one]

private lemma denom1_pos {p : RelapseParams} (hμ : 0 < p.μ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ)
    {a : ℝ} (ha : 0 ≤ a) : 0 < p.β * p.κ * a + p.μ := by
  linarith [mul_nonneg (mul_nonneg hβ hκ) ha]

private lemma denom2_pos {p : RelapseParams} (hμ : 0 < p.μ) (hφ : 0 ≤ p.φ)
    {a : ℝ} (ha : 0 ≤ a) : 0 < p.φ * a + p.μ := by
  linarith [mul_nonneg hφ ha]

private lemma endemicPoint_rhs_one_formula {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) {a : ℝ} (ha : 0 ≤ a) :
    p.β * p.κ * s1Star p a * a + p.φ * sTilde1Star p a * a - (p.μ + p.γ) * a =
      -(p.μ * (p.μ + p.γ) ^ 2 * a / ((p.β * p.κ * a + p.μ) * (p.φ * a + p.μ))) *
        quadPoly p a := by
  have hd1 : p.β * p.κ * a + p.μ ≠ 0 := (denom1_pos hμ hβ hκ ha).ne'
  have hd2 : p.φ * a + p.μ ≠ 0 := (denom2_pos hμ hφ ha).ne'
  have hμγ : p.μ + p.γ ≠ 0 := by linarith
  simp only [s1Star_def, sTilde1Star_def, quadPoly_def, quadCoeff2_def, quadCoeff1_def,
    quadCoeff0_def, R0_def, Rphi_def, Rmu_def]
  field_simp [hd1, hd2, hμγ]
  ring

private lemma rescaledRHS_endemicPoint_zero_eq_zero {p : RelapseParams} (hν : p.ν = 0)
    (hμ : 0 < p.μ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) {a : ℝ} (ha : 0 ≤ a) :
    rescaledRHS p (endemicPointNuZero p a) 0 = 0 := by
  have hd1 : p.β * p.κ * a + p.μ ≠ 0 := (denom1_pos hμ hβ hκ ha).ne'
  simp only [rescaledRHS_apply_zero, endemicPointNuZero_apply_zero, endemicPointNuZero_apply_one,
    endemicPointNuZero_apply_two, rescaledReducingFactor_eq_kappa hν, s1Star_def]
  field_simp [hd1]
  ring

private lemma rescaledRHS_endemicPoint_two_eq_zero {p : RelapseParams}
    (hμ : 0 < p.μ) (hφ : 0 ≤ p.φ) {a : ℝ} (ha : 0 ≤ a) :
    rescaledRHS p (endemicPointNuZero p a) 2 = 0 := by
  have hd2 : p.φ * a + p.μ ≠ 0 := (denom2_pos hμ hφ ha).ne'
  simp only [rescaledRHS_apply_two, endemicPointNuZero_apply_one, endemicPointNuZero_apply_two,
    sTilde1Star_def]
  field_simp [hd2]
  ring

private lemma rescaledRHS_endemicPoint_one_eq {p : RelapseParams} (hν : p.ν = 0) (hμ : 0 < p.μ)
    (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) {a : ℝ} (ha : 0 ≤ a) :
    rescaledRHS p (endemicPointNuZero p a) 1 =
      -(p.μ * (p.μ + p.γ) ^ 2 * a / ((p.β * p.κ * a + p.μ) * (p.φ * a + p.μ))) *
        quadPoly p a := by
  simp only [rescaledRHS_apply_one, endemicPointNuZero_apply_zero, endemicPointNuZero_apply_one,
    endemicPointNuZero_apply_two, rescaledReducingFactor_eq_kappa hν]
  exact endemicPoint_rhs_one_formula hμ hγ hφ hβ hκ ha

/-- At `ν = 0`, any vector `x` with `0 < x 1` is an equilibrium of `rescaledRHS p` if and only
if `x = endemicPointNuZero p (x 1)` and `quadPoly p (x 1) = 0`.
This strengthens the nonnegative-orthant statement by requiring only `0 < x 1` (nonnegativity and
unit simplex membership follow automatically via `endemicPointNuZero_mem_massSimplex`). -/
theorem endemic_nu_zero_iff {p : RelapseParams} (hν : p.ν = 0) (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx1 : 0 < x 1) :
    rescaledRHS p x = 0 ↔ x = endemicPointNuZero p (x 1) ∧ quadPoly p (x 1) = 0 := by
  have hd1 : 0 < p.β * p.κ * x 1 + p.μ := denom1_pos hμ hβ hκ hx1.le
  have hd2 : 0 < p.φ * x 1 + p.μ := denom2_pos hμ hφ hx1.le
  have hfac : -(p.μ * (p.μ + p.γ) ^ 2 * x 1 /
      ((p.β * p.κ * x 1 + p.μ) * (p.φ * x 1 + p.μ))) ≠ 0 := by
    refine neg_ne_zero.mpr (div_ne_zero ?_ (mul_pos hd1 hd2).ne')
    exact mul_ne_zero (mul_ne_zero hμ.ne' (pow_ne_zero 2 (by linarith))) hx1.ne'
  constructor
  · intro hzero
    have h0 : rescaledRHS p x 0 = 0 := by rw [hzero]; rfl
    have h1 : rescaledRHS p x 1 = 0 := by rw [hzero]; rfl
    have h2 : rescaledRHS p x 2 = 0 := by rw [hzero]; rfl
    rw [rescaledRHS_apply_zero, rescaledReducingFactor_eq_kappa hν] at h0
    rw [rescaledRHS_apply_two] at h2
    have hx0 : x 0 = s1Star p (x 1) := by rw [s1Star_def, eq_div_iff hd1.ne']; linarith
    have hx2 : x 2 = sTilde1Star p (x 1) := by rw [sTilde1Star_def, eq_div_iff hd2.ne']; linarith
    have hx_eq : x = endemicPointNuZero p (x 1) := by ext i; fin_cases i <;> simp [hx0, hx2]
    rw [hx_eq, rescaledRHS_endemicPoint_one_eq hν hμ hγ hφ hβ hκ hx1.le, mul_eq_zero] at h1
    exact ⟨hx_eq, h1.resolve_left hfac⟩
  · rintro ⟨hx_eq, hroot⟩
    rw [hx_eq]
    ext i
    fin_cases i
    · exact rescaledRHS_endemicPoint_zero_eq_zero hν hμ hβ hκ hx1.le
    · change rescaledRHS p (endemicPointNuZero p (x 1)) 1 = 0
      rw [rescaledRHS_endemicPoint_one_eq hν hμ hγ hφ hβ hκ hx1.le, hroot, mul_zero]
    · exact rescaledRHS_endemicPoint_two_eq_zero hμ hφ hx1.le

/-- Any positive root `a > 0` of `quadPoly p` yields an interior-addicted point
`endemicPointNuZero p a` lying automatically in `ODE.massSimplex (Fin 3) 1`, with `a < 1`,
`0 < s1Star p a`, and `0 ≤ sTilde1Star p a`. -/
theorem endemicPointNuZero_mem_massSimplex {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) {a : ℝ} (ha : 0 < a)
    (hroot : quadPoly p a = 0) :
    a < 1 ∧ 0 < s1Star p a ∧ 0 ≤ sTilde1Star p a ∧
      endemicPointNuZero p a ∈ ODE.massSimplex (Fin 3) 1 := by
  have hs1 : 0 < s1Star p a := s1Star_pos hμ hβ hκ ha.le
  have hs2 : 0 ≤ sTilde1Star p a := sTilde1Star_nonneg hμ hγ hφ ha.le
  have hd1 : p.β * p.κ * a + p.μ ≠ 0 := (denom1_pos hμ hβ hκ ha.le).ne'
  have hd2 : p.φ * a + p.μ ≠ 0 := (denom2_pos hμ hφ ha.le).ne'
  have h0 : p.μ - p.β * p.κ * s1Star p a * a - p.μ * s1Star p a = 0 := by
    rw [s1Star_def]; field_simp [hd1]; ring
  have h2 : p.γ * a - p.φ * sTilde1Star p a * a - p.μ * sTilde1Star p a = 0 := by
    rw [sTilde1Star_def]; field_simp [hd2]; ring
  have h1 : p.β * p.κ * s1Star p a * a + p.φ * sTilde1Star p a * a - (p.μ + p.γ) * a = 0 := by
    rw [endemicPoint_rhs_one_formula hμ hγ hφ hβ hκ ha.le, hroot, mul_zero]
  have hmu_sum : p.μ * (1 - (s1Star p a + a + sTilde1Star p a)) = 0 := by
    linear_combination h0 + h1 + h2
  have hsum_val : s1Star p a + a + sTilde1Star p a = 1 := by
    have hsub := (mul_eq_zero.mp hmu_sum).resolve_left hμ.ne'
    linarith
  refine ⟨by linarith, hs1, hs2, ?_⟩
  rw [ODE.mem_massSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simpa using hs1.le
    · simpa using ha.le
    · simpa using hs2
  · rw [Fin.sum_univ_three, endemicPointNuZero_apply_zero, endemicPointNuZero_apply_one,
      endemicPointNuZero_apply_two]
    exact hsum_val

/-- Characterization of positive endemic equilibria in `ODE.massSimplex (Fin 3) 1` at `ν = 0`. -/
theorem endemic_nu_zero_massSimplex_iff {p : RelapseParams} (hν : p.ν = 0) (hμ : 0 < p.μ)
    (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx1 : 0 < x 1) :
    (x ∈ ODE.massSimplex (Fin 3) 1 ∧ rescaledRHS p x = 0) ↔
      x = endemicPointNuZero p (x 1) ∧ quadPoly p (x 1) = 0 := by
  constructor
  · rintro ⟨-, hrhs⟩
    exact (endemic_nu_zero_iff hν hμ hγ hφ hβ hκ hx1).mp hrhs
  · rintro ⟨hx_eq, hroot⟩
    refine ⟨?_, (endemic_nu_zero_iff hν hμ hγ hφ hβ hκ hx1).mpr ⟨hx_eq, hroot⟩⟩
    rw [hx_eq]
    exact (endemicPointNuZero_mem_massSimplex hμ hγ hφ hβ hκ hx1 hroot).2.2.2

/-! ### 2. Critical Threshold `RcQuad` and Exact Discriminant Identity -/

/-- Critical reproduction threshold `R_c` at `ν = 0`, where the equilibrium quadratic has a double
root. -/
def RcQuad (p : RelapseParams) : ℝ :=
  Rmu p * Rphi p * (1 + Rphi p + 2 * Real.sqrt (Rphi p * (1 - Rmu p))) /
    ((Rphi p - 1) ^ 2 + 4 * Rmu p * Rphi p)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.RcQuad`. -/
theorem RcQuad_def (p : RelapseParams) :
    RcQuad p =
      Rmu p * Rphi p * (1 + Rphi p + 2 * Real.sqrt (Rphi p * (1 - Rmu p))) /
        ((Rphi p - 1) ^ 2 + 4 * Rmu p * Rphi p) := rfl

/-- Companion lower root `R_c⁻` of the quadratic discriminant viewed as a function of `R₀`. -/
def RcQuadMinus (p : RelapseParams) : ℝ :=
  Rmu p * Rphi p * (1 + Rphi p - 2 * Real.sqrt (Rphi p * (1 - Rmu p))) /
    ((Rphi p - 1) ^ 2 + 4 * Rmu p * Rphi p)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.RcQuadMinus`. -/
theorem RcQuadMinus_def (p : RelapseParams) :
    RcQuadMinus p =
      Rmu p * Rphi p * (1 + Rphi p - 2 * Real.sqrt (Rphi p * (1 - Rmu p))) /
        ((Rphi p - 1) ^ 2 + 4 * Rmu p * Rphi p) := rfl

private lemma quadThresholdDenom_pos {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) : 0 < (Rphi p - 1) ^ 2 + 4 * Rmu p * Rphi p := by
  have hμp := (Rmu_pos_and_le_one hμ hγ).1
  have hφn := Rphi_nonneg hφ hμ hγ
  rcases eq_or_lt_of_le hφn with h0 | hpos
  · rw [← h0]; norm_num
  · linarith [sq_nonneg (Rphi p - 1), mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hμp) hpos]

private lemma radicand_nonneg {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) : 0 ≤ Rphi p * (1 - Rmu p) :=
  mul_nonneg (Rphi_nonneg hφ hμ hγ) (sub_nonneg.mpr (Rmu_pos_and_le_one hμ hγ).2)

private lemma conjugate_factor_pos {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) : 0 < 1 + Rphi p - 2 * Real.sqrt (Rphi p * (1 - Rmu p)) := by
  have hrad := radicand_nonneg hμ hγ hφ
  have hD := quadThresholdDenom_pos hμ hγ hφ
  have hsum : 0 < 1 + Rphi p := by linarith [Rphi_nonneg hφ hμ hγ]
  have hsq : (2 * Real.sqrt (Rphi p * (1 - Rmu p))) ^ 2 < (1 + Rphi p) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad]
    linarith
  have hlt : 2 * Real.sqrt (Rphi p * (1 - Rmu p)) < 1 + Rphi p := by
    nlinarith [Real.sqrt_nonneg (Rphi p * (1 - Rmu p))]
  linarith

private lemma denom_factor_identity {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) :
    (1 + Rphi p - 2 * Real.sqrt (Rphi p * (1 - Rmu p))) *
        (1 + Rphi p + 2 * Real.sqrt (Rphi p * (1 - Rmu p))) =
      (Rphi p - 1) ^ 2 + 4 * Rmu p * Rphi p := by
  have hsq := Real.sq_sqrt (radicand_nonneg hμ hγ hφ)
  linear_combination -4 * hsq

private lemma RcQuad_eq_div {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ) :
    RcQuad p =
      Rmu p * Rphi p / (1 + Rphi p - 2 * Real.sqrt (Rphi p * (1 - Rmu p))) := by
  have hden := quadThresholdDenom_pos hμ hγ hφ
  have hfac := conjugate_factor_pos hμ hγ hφ
  have hD := denom_factor_identity hμ hγ hφ
  rw [RcQuad_def, div_eq_div_iff hden.ne' hfac.ne']
  linear_combination Rmu p * Rphi p * hD

private lemma RcQuadMinus_eq_div {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) :
    RcQuadMinus p =
      Rmu p * Rphi p / (1 + Rphi p + 2 * Real.sqrt (Rphi p * (1 - Rmu p))) := by
  have hden := quadThresholdDenom_pos hμ hγ hφ
  have hsum : 0 < 1 + Rphi p + 2 * Real.sqrt (Rphi p * (1 - Rmu p)) := by
    linarith [Rphi_nonneg hφ hμ hγ, Real.sqrt_nonneg (Rphi p * (1 - Rmu p))]
  have hD := denom_factor_identity hμ hγ hφ
  rw [RcQuadMinus_def, div_eq_div_iff hden.ne' hsum.ne']
  linear_combination Rmu p * Rphi p * hD

/-- Positivity `0 < RcQuad p` whenever `0 < μ`, `0 ≤ γ`, and `0 < φ`. -/
theorem RcQuad_pos {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hφ : 0 < p.φ) :
    0 < RcQuad p := by
  rw [RcQuad_eq_div hμ hγ hφ.le]
  exact div_pos (mul_pos (Rmu_pos_and_le_one hμ hγ).1 (Rphi_pos hφ hμ hγ))
    (conjugate_factor_pos hμ hγ hφ.le)

/-- Positivity `0 < RcQuadMinus p` whenever `0 < μ`, `0 ≤ γ`, and `0 < φ`. -/
theorem RcQuadMinus_pos {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hφ : 0 < p.φ) :
    0 < RcQuadMinus p := by
  rw [RcQuadMinus_eq_div hμ hγ hφ.le]
  have hφp := Rphi_pos hφ hμ hγ
  have hsum : 0 < 1 + Rphi p + 2 * Real.sqrt (Rphi p * (1 - Rmu p)) := by
    linarith [Real.sqrt_nonneg (Rphi p * (1 - Rmu p))]
  exact div_pos (mul_pos (Rmu_pos_and_le_one hμ hγ).1 hφp) hsum

/-- Ordering `RcQuadMinus p ≤ RcQuad p` whenever `0 < μ`, `0 ≤ γ`, and `0 ≤ φ`. -/
theorem RcQuadMinus_le_RcQuad {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) : RcQuadMinus p ≤ RcQuad p := by
  rw [RcQuadMinus_def, RcQuad_def]
  have hμp := (Rmu_pos_and_le_one hμ hγ).1
  have hφn := Rphi_nonneg hφ hμ hγ
  have hden := quadThresholdDenom_pos hμ hγ hφ
  refine div_le_div_of_nonneg_right ?_ hden.le
  exact mul_le_mul_of_nonneg_left
    (by linarith [Real.sqrt_nonneg (Rphi p * (1 - Rmu p))]) (mul_nonneg hμp.le hφn)

/-- Strict ordering `RcQuadMinus p < RcQuad p` whenever `0 < μ, γ, φ`. -/
theorem RcQuadMinus_lt_RcQuad {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 < p.γ)
    (hφ : 0 < p.φ) : RcQuadMinus p < RcQuad p := by
  rw [RcQuadMinus_def, RcQuad_def]
  have hμp := (Rmu_pos_and_le_one hμ hγ.le).1
  have hφp := Rphi_pos hφ hμ hγ.le
  have hden := quadThresholdDenom_pos hμ hγ.le hφ.le
  have h1m : 0 < 1 - Rmu p := by
    rw [one_sub_Rmu (by linarith)]
    exact div_pos hγ (by linarith)
  have hsqrt : 0 < Real.sqrt (Rphi p * (1 - Rmu p)) :=
    Real.sqrt_pos.mpr (mul_pos hφp h1m)
  refine div_lt_div_of_pos_right ?_ hden
  exact mul_lt_mul_of_pos_left (by linarith) (mul_pos hμp hφp)

private lemma one_sub_RcQuad_eq {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) :
    1 - RcQuad p =
      (Real.sqrt (Rphi p * (1 - Rmu p)) - 1) ^ 2 /
        (1 + Rphi p - 2 * Real.sqrt (Rphi p * (1 - Rmu p))) := by
  have hfac := conjugate_factor_pos hμ hγ hφ
  have hsq := Real.sq_sqrt (radicand_nonneg hμ hγ hφ)
  rw [RcQuad_eq_div hμ hγ hφ, one_sub_div hfac.ne']
  congr 1
  linear_combination -hsq

/-- Upper bound `RcQuad p ≤ 1` whenever `0 < μ`, `0 ≤ γ`, and `0 ≤ φ`. -/
theorem RcQuad_le_one {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ) :
    RcQuad p ≤ 1 := by
  have hdiff : 0 ≤ 1 - RcQuad p := by
    rw [one_sub_RcQuad_eq hμ hγ hφ]
    exact div_nonneg (sq_nonneg _) (conjugate_factor_pos hμ hγ hφ).le
  linarith

/-- Strict inequality `RcQuad p < 1 ↔ R_φ * (1 - R_μ) ≠ 1` whenever `0 < μ`, `0 ≤ γ`, and
`0 ≤ φ`. -/
theorem RcQuad_lt_one_iff {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ) :
    RcQuad p < 1 ↔ Rphi p * (1 - Rmu p) ≠ 1 := by
  have hfac := conjugate_factor_pos hμ hγ hφ
  have hrad := radicand_nonneg hμ hγ hφ
  rw [← sub_pos, one_sub_RcQuad_eq hμ hγ hφ, div_pos_iff_of_pos_right hfac, sq_pos_iff,
    sub_ne_zero]
  constructor
  · intro hne heq
    apply hne
    rw [heq, Real.sqrt_one]
  · intro hne heq
    apply hne
    have hsq : Real.sqrt (Rphi p * (1 - Rmu p)) ^ 2 = 1 := by rw [heq, one_pow]
    rwa [Real.sq_sqrt hrad] at hsq

/-- Exact factorization of the discriminant of `quadPoly p` as a quadratic in `R₀`:
`discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p) = D * (R₀ - RcQuadMinus p) * (R₀ - RcQuad p)`
where `D = (R_φ - 1) ^ 2 + 4 * R_μ * R_φ`. -/
theorem discrim_quadPoly {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ) :
    discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p) =
      ((Rphi p - 1) ^ 2 + 4 * Rmu p * Rphi p) *
        (R0 p - RcQuadMinus p) * (R0 p - RcQuad p) := by
  have hfac := conjugate_factor_pos hμ hγ hφ
  have hsum : 0 < 1 + Rphi p + 2 * Real.sqrt (Rphi p * (1 - Rmu p)) := by
    linarith [Rphi_nonneg hφ hμ hγ, Real.sqrt_nonneg (Rphi p * (1 - Rmu p))]
  have hD := denom_factor_identity hμ hγ hφ
  have hsq := Real.sq_sqrt (radicand_nonneg hμ hγ hφ)
  have h1 : (1 + Rphi p + 2 * Real.sqrt (Rphi p * (1 - Rmu p))) * (R0 p - RcQuadMinus p) =
      (1 + Rphi p + 2 * Real.sqrt (Rphi p * (1 - Rmu p))) * R0 p - Rmu p * Rphi p := by
    rw [RcQuadMinus_eq_div hμ hγ hφ, mul_sub, mul_div_cancel₀ _ hsum.ne']
  have h2 : (1 + Rphi p - 2 * Real.sqrt (Rphi p * (1 - Rmu p))) * (R0 p - RcQuad p) =
      (1 + Rphi p - 2 * Real.sqrt (Rphi p * (1 - Rmu p))) * R0 p - Rmu p * Rphi p := by
    rw [RcQuad_eq_div hμ hγ hφ, mul_sub, mul_div_cancel₀ _ hfac.ne']
  rw [← hD]
  calc discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p)
      = ((1 + Rphi p + 2 * Real.sqrt (Rphi p * (1 - Rmu p))) * R0 p - Rmu p * Rphi p) *
          ((1 + Rphi p - 2 * Real.sqrt (Rphi p * (1 - Rmu p))) * R0 p - Rmu p * Rphi p) := by
        simp only [discrim, quadCoeff2_def, quadCoeff1_def, quadCoeff0_def]
        linear_combination 4 * R0 p ^ 2 * hsq
    _ = ((1 + Rphi p - 2 * Real.sqrt (Rphi p * (1 - Rmu p))) *
          (1 + Rphi p + 2 * Real.sqrt (Rphi p * (1 - Rmu p)))) *
          (R0 p - RcQuadMinus p) * (R0 p - RcQuad p) := by rw [← h1, ← h2]; ring

/-- Characterization of negative discriminant: `discrim < 0 ↔ R₀ ∈ (RcQuadMinus p, RcQuad p)`. -/
theorem discrim_quadPoly_lt_zero_iff {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) :
    discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p) < 0 ↔
      R0 p ∈ Ioo (RcQuadMinus p) (RcQuad p) := by
  have hD := quadThresholdDenom_pos hμ hγ hφ
  have hle := RcQuadMinus_le_RcQuad hμ hγ hφ
  rw [discrim_quadPoly hμ hγ hφ, mul_assoc, mul_neg_iff, mem_Ioo]
  constructor
  · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
    · rcases mul_neg_iff.mp h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨by linarith, by linarith⟩
      · linarith
    · linarith
  · exact fun ⟨h1, h2⟩ ↦ Or.inl ⟨hD, mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h2)⟩

private lemma quadCoeff1_neg_of_Rphi_mul_one_sub_Rmu_gt_one_and_RcQuad_le {p : RelapseParams}
    (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ)
    (hcond : 1 < Rphi p * (1 - Rmu p)) (hR0 : RcQuad p ≤ R0 p) : quadCoeff1 p < 0 := by
  have hμp := (Rmu_pos_and_le_one hμ hγ).1
  have hφn := Rphi_nonneg hφ hμ hγ
  have hφ1 : 1 < Rphi p := by nlinarith [show 1 - Rmu p ≤ 1 by linarith]
  have hsqrt : 1 < Real.sqrt (Rphi p * (1 - Rmu p)) :=
    Real.lt_sqrt_of_sq_lt (by simpa using hcond)
  have hfac := conjugate_factor_pos hμ hγ hφ
  have hRc_mul : (RcQuad p * (Rphi p - 1) - Rmu p * Rphi p) *
      (1 + Rphi p - 2 * Real.sqrt (Rphi p * (1 - Rmu p))) =
      2 * Rmu p * Rphi p * (Real.sqrt (Rphi p * (1 - Rmu p)) - 1) := by
    rw [RcQuad_eq_div hμ hγ hφ, sub_mul, div_mul_eq_mul_div, mul_right_comm,
      div_mul_cancel₀ _ hfac.ne']
    ring
  have hprod : 0 < (RcQuad p * (Rphi p - 1) - Rmu p * Rphi p) *
      (1 + Rphi p - 2 * Real.sqrt (Rphi p * (1 - Rmu p))) := by
    rw [hRc_mul]; exact mul_pos (mul_pos (mul_pos two_pos hμp) (by linarith)) (by linarith)
  have hRc_pos := pos_of_mul_pos_left hprod hfac.le
  rw [quadCoeff1_def]
  linarith [mul_le_mul_of_nonneg_right hR0 (by linarith : 0 ≤ Rphi p - 1)]

private lemma RcQuadMinus_lt_of_quadCoeff1_lt_zero {p : RelapseParams} (hμ : 0 < p.μ)
    (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ) (hR0 : 0 ≤ R0 p) (hq1 : quadCoeff1 p < 0) :
    RcQuadMinus p < R0 p := by
  have hμp := (Rmu_pos_and_le_one hμ hγ).1
  have hφn := Rphi_nonneg hφ hμ hγ
  rw [quadCoeff1_def] at hq1
  have hφ1 : 1 < Rphi p := by nlinarith
  have hsum : 0 < 1 + Rphi p + 2 * Real.sqrt (Rphi p * (1 - Rmu p)) := by
    linarith [Real.sqrt_nonneg (Rphi p * (1 - Rmu p))]
  have hRm_mul : (RcQuadMinus p * (Rphi p - 1) - Rmu p * Rphi p) *
      (1 + Rphi p + 2 * Real.sqrt (Rphi p * (1 - Rmu p))) =
      -(2 * Rmu p * Rphi p * (Real.sqrt (Rphi p * (1 - Rmu p)) + 1)) := by
    rw [RcQuadMinus_eq_div hμ hγ hφ, sub_mul, div_mul_eq_mul_div, mul_right_comm,
      div_mul_cancel₀ _ hsum.ne']
    ring
  have hprod : (RcQuadMinus p * (Rphi p - 1) - Rmu p * Rphi p) *
      (1 + Rphi p + 2 * Real.sqrt (Rphi p * (1 - Rmu p))) < 0 := by
    rw [hRm_mul, neg_lt_zero]
    exact mul_pos (mul_pos (mul_pos two_pos hμp) (by linarith))
      (by linarith [Real.sqrt_nonneg (Rphi p * (1 - Rmu p))])
  have hRm_neg := neg_of_mul_neg_left hprod hsum.le
  exact (mul_lt_mul_iff_left₀ (by linarith : 0 < Rphi p - 1)).mp (by linarith)

/-! ### 3. Complete Positive-Equilibrium Classification (`JBD.tex` line 244) -/

/-- Whenever `R₀ < RcQuad p` (with `0 < μ`, `0 ≤ γ`, `0 < φ`, `0 ≤ β, κ`), `quadPoly p a > 0`
for every `a ≥ 0`. Note that when `0 ≤ R₀ ≤ RcQuadMinus p`, `quadPoly p` has two negative real
roots (or one negative root at `R₀ = 0`), whereas for `RcQuadMinus p < R₀ < RcQuad p`, the
discriminant is negative and `quadPoly p` has no real roots at all. -/
theorem no_pos_roots_of_R0_lt_RcQuad {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 < p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hR0 : R0 p < RcQuad p) :
    ∀ a : ℝ, 0 ≤ a → 0 < quadPoly p a := by
  have hR0_nn : 0 ≤ R0 p := R0_nonneg hβ hκ hμ hγ
  have hR0_lt1 : R0 p < 1 := hR0.trans_le (RcQuad_le_one hμ hγ hφ.le)
  have hq0 : 0 < quadCoeff0 p := by
    rw [quadCoeff0_def]; exact mul_pos (Rmu_pos_and_le_one hμ hγ).1 (sub_pos.mpr hR0_lt1)
  have hq2 : 0 ≤ quadCoeff2 p := by
    rw [quadCoeff2_def]; exact mul_nonneg (Rphi_nonneg hφ.le hμ hγ) hR0_nn
  intro a ha
  rcases le_or_gt 0 (quadCoeff1 p) with hq1 | hq1
  · rw [quadPoly_def]; nlinarith [sq_nonneg a]
  · have hRm := RcQuadMinus_lt_of_quadCoeff1_lt_zero hμ hγ hφ.le hR0_nn hq1
    have hdisc := (discrim_quadPoly_lt_zero_iff hμ hγ hφ.le).mpr ⟨hRm, hR0⟩
    have hq2_pos : 0 < quadCoeff2 p := by
      rw [quadCoeff2_def]; exact mul_pos (Rphi_pos hφ hμ hγ) ((RcQuadMinus_pos hμ hγ hφ).trans hRm)
    have hid : 4 * quadCoeff2 p * quadPoly p a = (2 * quadCoeff2 p * a + quadCoeff1 p) ^ 2 -
        discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p) := by rw [quadPoly_def, discrim]; ring
    have hmul_pos : 0 < 4 * quadCoeff2 p * quadPoly p a := by
      rw [hid]; linarith [sq_nonneg (2 * quadCoeff2 p * a + quadCoeff1 p)]
    nlinarith

/-- Unconditional nonexistence of positive endemic equilibria when `ν = 0` and `R₀ < RcQuad p`
(with `0 < p.μ, p.φ` and `0 ≤ p.γ, p.β, p.κ`). -/
theorem no_pos_equilibria_of_R0_lt_RcQuad {p : RelapseParams} (hν : p.ν = 0) (hμ : 0 < p.μ)
    (hγ : 0 ≤ p.γ) (hφ : 0 < p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hR0 : R0 p < RcQuad p) :
    (∀ a : ℝ, 0 < a → quadPoly p a ≠ 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), 0 < x 1 → rescaledRHS p x ≠ 0 := by
  have hpos := no_pos_roots_of_R0_lt_RcQuad hμ hγ hφ hβ hκ hR0
  refine ⟨fun a ha ↦ (hpos a ha.le).ne', fun x hx1 hrhs ↦ ?_⟩
  have hq := ((endemic_nu_zero_iff hν hμ hγ hφ.le hβ hκ hx1).mp hrhs).2
  exact (hpos (x 1) hx1.le).ne' hq

/-- Sharp necessary and sufficient condition for `quadPoly p` to have two distinct positive roots
when `R₀ < 1`: `1 < R_φ * (1 - R_μ) ∧ RcQuad p < R₀`. -/
theorem two_pos_roots_quadPoly_iff {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 < p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hR0 : R0 p < 1) :
    (∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ < a₂ ∧ quadPoly p a₁ = 0 ∧ quadPoly p a₂ = 0) ↔
      1 < Rphi p * (1 - Rmu p) ∧ RcQuad p < R0 p := by
  have hμp := (Rmu_pos_and_le_one hμ hγ).1
  have hφp := Rphi_pos hφ hμ hγ
  have hR0_nn := R0_nonneg hβ hκ hμ hγ
  have hq0_pos : 0 < quadCoeff0 p := by
    rw [quadCoeff0_def]; exact mul_pos hμp (sub_pos.mpr hR0)
  constructor
  · rintro ⟨a₁, a₂, ha₁, ha₁₂, hroot1, hroot2⟩
    have hR0_pos : 0 < R0 p := by
      rcases eq_or_lt_of_le hR0_nn with h0 | hpos
      · have hq2_0 : quadCoeff2 p = 0 := by rw [quadCoeff2_def, ← h0, mul_zero]
        have hq1_nn : 0 ≤ quadCoeff1 p := by
          rw [quadCoeff1_def, ← h0, zero_mul, zero_add]
          exact mul_nonneg hμp.le hφp.le
        rw [quadPoly_def, hq2_0, zero_mul, zero_add] at hroot1
        nlinarith
      · exact hpos
    have hq2_pos : 0 < quadCoeff2 p := by
      rw [quadCoeff2_def]; exact mul_pos hφp hR0_pos
    rw [quadPoly_def] at hroot1 hroot2
    have hsub : (a₂ - a₁) * (quadCoeff2 p * (a₁ + a₂) + quadCoeff1 p) = 0 := by
      linear_combination hroot2 - hroot1
    have hsum_zero : quadCoeff2 p * (a₁ + a₂) + quadCoeff1 p = 0 :=
      (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha₁₂.ne')
    have hq1_neg : quadCoeff1 p < 0 := by nlinarith
    have hdisc_eq : discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p) =
        (quadCoeff2 p * (a₂ - a₁)) ^ 2 := by
      rw [discrim]
      have hq0_eq : quadCoeff0 p = quadCoeff2 p * a₁ * a₂ := by
        linear_combination hroot1 - a₁ * hsum_zero
      linear_combination (quadCoeff1 p - quadCoeff2 p * (a₁ + a₂)) * hsum_zero -
        4 * quadCoeff2 p * hq0_eq
    have hdisc_pos : 0 < discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p) := by
      rw [hdisc_eq]
      exact sq_pos_of_pos (mul_pos hq2_pos (sub_pos.mpr ha₁₂))
    have hcond : 1 < Rphi p * (1 - Rmu p) := by
      rw [quadCoeff1_def] at hq1_neg
      have h1sub : 1 - Rphi p < 0 := by nlinarith
      have h1 : 1 - Rphi p < R0 p * (1 - Rphi p) := by nlinarith
      linarith
    have hRm : RcQuadMinus p < R0 p :=
      RcQuadMinus_lt_of_quadCoeff1_lt_zero hμ hγ hφ.le hR0_nn hq1_neg
    rw [discrim_quadPoly hμ hγ hφ.le] at hdisc_pos
    have hD := quadThresholdDenom_pos hμ hγ hφ.le
    have hmul_pos : 0 < (R0 p - RcQuadMinus p) * (R0 p - RcQuad p) := by nlinarith
    have hRc : RcQuad p < R0 p := by
      have h2 := (mul_pos_iff_of_pos_left (sub_pos.mpr hRm)).mp hmul_pos
      linarith
    exact ⟨hcond, hRc⟩
  · rintro ⟨hcond, hRc⟩
    have hR0_pos : 0 < R0 p := (RcQuad_pos hμ hγ hφ).trans hRc
    have hq2_pos : 0 < quadCoeff2 p := by rw [quadCoeff2_def]; exact mul_pos hφp hR0_pos
    have hq1_neg : quadCoeff1 p < 0 :=
      quadCoeff1_neg_of_Rphi_mul_one_sub_Rmu_gt_one_and_RcQuad_le hμ hγ hφ.le hcond hRc.le
    have hRm_lt : RcQuadMinus p < R0 p := (RcQuadMinus_le_RcQuad hμ hγ hφ.le).trans_lt hRc
    have hdisc_pos : 0 < discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p) := by
      rw [discrim_quadPoly hμ hγ hφ.le]
      exact mul_pos (mul_pos (quadThresholdDenom_pos hμ hγ hφ.le) (sub_pos.mpr hRm_lt))
        (sub_pos.mpr hRc)
    let s : ℝ := Real.sqrt (discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
    have hs_sq : discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p) = s * s :=
      (Real.mul_self_sqrt hdisc_pos.le).symm
    let a₁ : ℝ := (-quadCoeff1 p - s) / (2 * quadCoeff2 p)
    let a₂ : ℝ := (-quadCoeff1 p + s) / (2 * quadCoeff2 p)
    have ha₂_pos : 0 < a₂ := div_pos (by linarith) (by linarith)
    have ha₁₂ : a₁ < a₂ := div_lt_div_of_pos_right (by linarith) (by linarith)
    have hprod : a₁ * a₂ = quadCoeff0 p / quadCoeff2 p := by
      have hs2 : s * s = quadCoeff1 p ^ 2 - 4 * quadCoeff2 p * quadCoeff0 p := by
        rw [← hs_sq, discrim]
      dsimp [a₁, a₂]
      field_simp [hq2_pos.ne']
      linear_combination -hs2
    have ha₁_pos : 0 < a₁ := by
      have hprod_pos : 0 < a₁ * a₂ := by rw [hprod]; exact div_pos hq0_pos hq2_pos
      exact pos_of_mul_pos_left hprod_pos ha₂_pos.le
    exact ⟨a₁, a₂, ha₁_pos, ha₁₂,
      by rw [quadPoly_eq_mul_self, quadratic_eq_zero_iff hq2_pos.ne' hs_sq]; exact Or.inr rfl,
      by rw [quadPoly_eq_mul_self, quadratic_eq_zero_iff hq2_pos.ne' hs_sq]; exact Or.inl rfl⟩

/-- Exact classification of two positive endemic equilibria at `ν = 0` when `R₀ < 1`
(with `0 < p.μ, p.φ` and `0 ≤ p.γ, p.β, p.κ`): two distinct positive equilibria in
`ODE.massSimplex (Fin 3) 1` exist if and only if `1 < R_φ * (1 - R_μ) ∧ RcQuad p < R₀`. -/
theorem two_pos_equilibria_nu_zero_iff {p : RelapseParams} (hν : p.ν = 0) (hμ : 0 < p.μ)
    (hγ : 0 ≤ p.γ) (hφ : 0 < p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hR0 : R0 p < 1) :
    (∃ x₁ x₂ : EuclideanSpace ℝ (Fin 3),
        x₁ ∈ ODE.massSimplex (Fin 3) 1 ∧ x₂ ∈ ODE.massSimplex (Fin 3) 1 ∧
        0 < x₁ 1 ∧ x₁ 1 < x₂ 1 ∧ rescaledRHS p x₁ = 0 ∧ rescaledRHS p x₂ = 0) ↔
      1 < Rphi p * (1 - Rmu p) ∧ RcQuad p < R0 p := by
  rw [← two_pos_roots_quadPoly_iff hμ hγ hφ hβ hκ hR0]
  constructor
  · rintro ⟨x₁, x₂, -, -, hx₁, hx₁₂, hr1, hr2⟩
    exact ⟨x₁ 1, x₂ 1, hx₁, hx₁₂,
      ((endemic_nu_zero_iff hν hμ hγ hφ.le hβ hκ hx₁).mp hr1).2,
      ((endemic_nu_zero_iff hν hμ hγ hφ.le hβ hκ (hx₁.trans hx₁₂)).mp hr2).2⟩
  · rintro ⟨a₁, a₂, ha₁, ha₁₂, hroot1, hroot2⟩
    exact ⟨endemicPointNuZero p a₁, endemicPointNuZero p a₂,
      (endemicPointNuZero_mem_massSimplex hμ hγ hφ.le hβ hκ ha₁ hroot1).2.2.2,
      (endemicPointNuZero_mem_massSimplex hμ hγ hφ.le hβ hκ (ha₁.trans ha₁₂) hroot2).2.2.2,
      ha₁, ha₁₂,
      (endemic_nu_zero_iff hν hμ hγ hφ.le hβ hκ (by simpa using ha₁)).mpr ⟨rfl, hroot1⟩,
      (endemic_nu_zero_iff hν hμ hγ hφ.le hβ hκ
        (by simpa using ha₁.trans ha₁₂)).mpr ⟨rfl, hroot2⟩⟩

private lemma unique_pos_equilibrium_of_unique_pos_root {p : RelapseParams} (hν : p.ν = 0)
    (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ)
    (hroot : ∃! a : ℝ, 0 < a ∧ quadPoly p a = 0) :
    ∃! x : EuclideanSpace ℝ (Fin 3),
      x ∈ ODE.massSimplex (Fin 3) 1 ∧ 0 < x 1 ∧ rescaledRHS p x = 0 := by
  obtain ⟨a, ⟨ha, hqa⟩, ha_uniq⟩ := hroot
  refine ⟨endemicPointNuZero p a,
    ⟨(endemicPointNuZero_mem_massSimplex hμ hγ hφ hβ hκ ha hqa).2.2.2, by simpa using ha,
      (endemic_nu_zero_iff hν hμ hγ hφ hβ hκ (by simpa using ha)).mpr ⟨rfl, hqa⟩⟩,
    fun x ⟨_, hx1, hrhs⟩ ↦ ?_⟩
  obtain ⟨hx_eq, hqx⟩ := (endemic_nu_zero_iff hν hμ hγ hφ hβ hκ hx1).mp hrhs
  rw [hx_eq, ha_uniq (x 1) ⟨hx1, hqx⟩]

/-- At the critical threshold `R₀ = RcQuad p` (with `1 < R_φ * (1 - R_μ)`), `quadPoly p` has a
unique real root, which is positive and given by `-quadCoeff1 p / (2 * quadCoeff2 p)`. -/
theorem exists_unique_pos_root_of_R0_eq_RcQuad {p : RelapseParams} (hμ : 0 < p.μ)
    (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ) (hcond : 1 < Rphi p * (1 - Rmu p))
    (hR0 : R0 p = RcQuad p) :
    0 < -quadCoeff1 p / (2 * quadCoeff2 p) ∧
      ∀ a : ℝ, quadPoly p a = 0 ↔ a = -quadCoeff1 p / (2 * quadCoeff2 p) := by
  have hφ_pos : 0 < p.φ := by
    rcases eq_or_lt_of_le hφ with h0 | hpos
    · have : Rphi p = 0 := by rw [Rphi_def, ← h0, zero_div]
      linarith [show Rphi p * (1 - Rmu p) = 0 by rw [this, zero_mul]]
    · exact hpos
  have hq2_pos : 0 < quadCoeff2 p := by
    rw [quadCoeff2_def]; exact mul_pos (Rphi_pos hφ_pos hμ hγ) (hR0 ▸ RcQuad_pos hμ hγ hφ_pos)
  have hq1_neg :=
    quadCoeff1_neg_of_Rphi_mul_one_sub_Rmu_gt_one_and_RcQuad_le hμ hγ hφ hcond hR0.ge
  have hdisc : discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p) = 0 := by
    rw [discrim_quadPoly hμ hγ hφ, hR0, sub_self, mul_zero]
  refine ⟨div_pos (neg_pos.mpr hq1_neg) (by linarith), fun a ↦ ?_⟩
  rw [quadPoly_eq_mul_self]
  exact quadratic_eq_zero_iff_of_discrim_eq_zero hq2_pos.ne' hdisc a

/-- At `ν = 0`, `1 < R_φ * (1 - R_μ)`, and `R₀ = RcQuad p`, there is a unique positive endemic
equilibrium in `ODE.massSimplex (Fin 3) 1`, located at the double root
`endemicPointNuZero p (-quadCoeff1 p / (2 * quadCoeff2 p))`. -/
theorem exists_unique_pos_equilibrium_of_R0_eq_RcQuad {p : RelapseParams} (hν : p.ν = 0)
    (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ)
    (hcond : 1 < Rphi p * (1 - Rmu p)) (hR0 : R0 p = RcQuad p) :
    ∃! x : EuclideanSpace ℝ (Fin 3),
      x ∈ ODE.massSimplex (Fin 3) 1 ∧ 0 < x 1 ∧ rescaledRHS p x = 0 := by
  obtain ⟨ha_pos, hiff⟩ := exists_unique_pos_root_of_R0_eq_RcQuad hμ hγ hφ hcond hR0
  refine unique_pos_equilibrium_of_unique_pos_root hν hμ hγ hφ hβ hκ
    ⟨-quadCoeff1 p / (2 * quadCoeff2 p), ⟨ha_pos, (hiff _).mpr rfl⟩,
      fun a ⟨_, hqa⟩ ↦ (hiff a).mp hqa⟩

/-- Whenever `1 < R₀` (and `0 < μ`, `0 ≤ γ, φ`), `quadPoly p` has a unique positive root. -/
theorem exists_unique_pos_root_of_one_lt_R0 {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) (hR0 : 1 < R0 p) :
    ∃! a : ℝ, 0 < a ∧ quadPoly p a = 0 := by
  have hμp := (Rmu_pos_and_le_one hμ hγ).1
  have hφn := Rphi_nonneg hφ hμ hγ
  have hq0_neg : quadCoeff0 p < 0 := by
    rw [quadCoeff0_def]; exact mul_neg_of_pos_of_neg hμp (sub_neg.mpr hR0)
  rcases eq_or_lt_of_le hφn with hφ0 | hφ_pos
  · have hq2_0 : quadCoeff2 p = 0 := by rw [quadCoeff2_def, ← hφ0, zero_mul]
    have hq1_eq : quadCoeff1 p = R0 p := by
      rw [quadCoeff1_def, ← hφ0, sub_zero, mul_one, mul_zero, add_zero]
    refine ⟨-quadCoeff0 p / R0 p,
      ⟨div_pos (neg_pos.mpr hq0_neg) (by linarith), ?_⟩,
      fun a ⟨_, hroot⟩ ↦ ?_⟩
    · rw [quadPoly_def, hq2_0, zero_mul, zero_add, hq1_eq]
      field_simp [show R0 p ≠ 0 by linarith]
      ring
    · rw [quadPoly_def, hq2_0, zero_mul, zero_add, hq1_eq] at hroot
      rw [eq_div_iff (show R0 p ≠ 0 by linarith)]
      linarith
  · have hq2_pos : 0 < quadCoeff2 p := by
      rw [quadCoeff2_def]; exact mul_pos hφ_pos (by linarith)
    have hdisc_gt : quadCoeff1 p ^ 2 < discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p) := by
      rw [discrim]; nlinarith
    have hdisc_pos : 0 < discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p) :=
      (sq_nonneg (quadCoeff1 p)).trans_lt hdisc_gt
    let s : ℝ := Real.sqrt (discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p))
    have hs_sq : discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p) = s * s :=
      (Real.mul_self_sqrt hdisc_pos.le).symm
    have hs_sq2 : s ^ 2 = discrim (quadCoeff2 p) (quadCoeff1 p) (quadCoeff0 p) :=
      Real.sq_sqrt hdisc_pos.le
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_gt_abs : |quadCoeff1 p| < s := by
      rw [← abs_of_nonneg hs_nn, ← sq_lt_sq, hs_sq2]
      exact hdisc_gt
    have ha_neg : (-quadCoeff1 p - s) / (2 * quadCoeff2 p) < 0 :=
      div_neg_of_neg_of_pos (by linarith [neg_le_abs (quadCoeff1 p)]) (by linarith)
    have ha_pos : 0 < (-quadCoeff1 p + s) / (2 * quadCoeff2 p) :=
      div_pos (by linarith [le_abs_self (quadCoeff1 p)]) (by linarith)
    refine ⟨(-quadCoeff1 p + s) / (2 * quadCoeff2 p), ⟨ha_pos, ?_⟩, fun a ⟨ha, hroot⟩ ↦ ?_⟩
    · rw [quadPoly_eq_mul_self, quadratic_eq_zero_iff hq2_pos.ne' hs_sq]
      exact Or.inl rfl
    · rw [quadPoly_eq_mul_self, quadratic_eq_zero_iff hq2_pos.ne' hs_sq] at hroot
      rcases hroot with h | h <;> linarith

/-- When `ν = 0` and `1 < R₀`, there is a unique positive endemic equilibrium in
`ODE.massSimplex (Fin 3) 1`. -/
theorem exists_unique_pos_equilibrium_of_one_lt_R0 {p : RelapseParams} (hν : p.ν = 0)
    (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ)
    (hR0 : 1 < R0 p) :
    ∃! x : EuclideanSpace ℝ (Fin 3),
      x ∈ ODE.massSimplex (Fin 3) 1 ∧ 0 < x 1 ∧ rescaledRHS p x = 0 :=
  unique_pos_equilibrium_of_unique_pos_root hν hμ hγ hφ hβ hκ
    (exists_unique_pos_root_of_one_lt_R0 hμ hγ hφ hR0)

/-- Sharpness theorem showing why two positive sub-threshold equilibria require
`1 < R_φ * (1 - R_μ)`: whenever `R_φ * (1 - R_μ) ≤ 1` and `R₀ ≤ 1` (with `0 < μ` and
`0 ≤ γ, φ, β, κ`), `quadPoly p a > 0` for all `a > 0`, and hence zero positive endemic equilibria
exist at `ν = 0`. -/
theorem no_pos_equilibria_of_Rphi_mul_one_sub_Rmu_le_one {p : RelapseParams} (hμ : 0 < p.μ)
    (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ)
    (hcond : Rphi p * (1 - Rmu p) ≤ 1) (hR0 : R0 p ≤ 1) :
    (∀ a : ℝ, 0 < a → 0 < quadPoly p a) ∧
      (p.ν = 0 → ∀ x : EuclideanSpace ℝ (Fin 3), 0 < x 1 → rescaledRHS p x ≠ 0) := by
  have hμp := (Rmu_pos_and_le_one hμ hγ).1
  have hφn := Rphi_nonneg hφ hμ hγ
  have hR0_nn := R0_nonneg hβ hκ hμ hγ
  have hq2 : 0 ≤ quadCoeff2 p := by rw [quadCoeff2_def]; exact mul_nonneg hφn hR0_nn
  have hq0 : 0 ≤ quadCoeff0 p := by
    rw [quadCoeff0_def]; exact mul_nonneg hμp.le (sub_nonneg.mpr hR0)
  have hq1 : 0 ≤ quadCoeff1 p := by
    rw [quadCoeff1_def]
    rcases le_or_gt (Rphi p) 1 with hle | hgt
    · exact add_nonneg (mul_nonneg hR0_nn (sub_nonneg.mpr hle)) (mul_nonneg hμp.le hφn)
    · have h1 : 1 - Rphi p ≤ R0 p * (1 - Rphi p) := by nlinarith
      linarith
  have hpos : ∀ a : ℝ, 0 < a → 0 < quadPoly p a := fun a ha ↦ by
    rw [quadPoly_def]
    rcases lt_or_eq_of_le hR0 with hlt | heq
    · have hq0_pos : 0 < quadCoeff0 p := by
        rw [quadCoeff0_def]; exact mul_pos hμp (sub_pos.mpr hlt)
      nlinarith [sq_nonneg a]
    · rcases eq_or_lt_of_le hφn with hφ0 | hφ_pos
      · have hq1_pos : 0 < quadCoeff1 p := by rw [quadCoeff1_def, ← hφ0, heq]; norm_num
        nlinarith [sq_nonneg a]
      · have hq2_pos : 0 < quadCoeff2 p := by rw [quadCoeff2_def, heq, mul_one]; exact hφ_pos
        nlinarith [sq_pos_of_pos ha]
  refine ⟨hpos, fun hν x hx1 hrhs ↦ ?_⟩
  exact (hpos (x 1) hx1).ne' ((endemic_nu_zero_iff hν hμ hγ hφ hβ hκ hx1).mp hrhs).2

/-- Explicit rational counterexample showing `RcQuad p < R₀ < 1` does not suffice without
`1 < R_φ * (1 - R_μ)`: with `β = 1`, `μ = 1/2`, `γ = 1/2`, `φ = 9/8`, `κ = 19/20`, `ν = 0`, all
standing assumptions (`IsNonneg`, `ν = 0`, `1 < R_φ`, `R₀ < R_φ`, and
`RcQuad p = 9/10 < 19/20 = R₀ < 1`) hold, yet `R_φ * (1 - R_μ) = 9/16 ≤ 1`, so there are zero
positive endemic equilibria. -/
theorem counterexample_line244_no_pos_equilibria :
    let p : RelapseParams := ⟨1, 1 / 2, 1 / 2, 9 / 8, 19 / 20, 0⟩
    p.IsNonneg ∧ p.ν = 0 ∧ 1 < Rphi p ∧ R0 p < Rphi p ∧
      RcQuad p < R0 p ∧ R0 p < 1 ∧
      (∀ a : ℝ, 0 < a → quadPoly p a ≠ 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), 0 < x 1 → rescaledRHS p x ≠ 0 := by
  dsimp only
  set p : RelapseParams := ⟨1, 1 / 2, 1 / 2, 9 / 8, 19 / 20, 0⟩
  have hp : p.IsNonneg := by
    rw [RelapseParams.isNonneg_iff]
    refine ⟨by norm_num [p], by norm_num [p], by norm_num [p], by norm_num [p], ?_, ?_⟩ <;>
      exact ⟨by norm_num [p], by norm_num [p]⟩
  have hRmu : Rmu p = 1 / 2 := by simp only [Rmu_def, p]; norm_num
  have hRphi : Rphi p = 9 / 8 := by simp only [Rphi_def, p]; norm_num
  have hR0 : R0 p = 19 / 20 := by simp only [R0_def, p]; norm_num
  have hRc : RcQuad p = 9 / 10 := by
    rw [RcQuad_def, hRmu, hRphi,
      show (9 / 8 : ℝ) * (1 - 1 / 2) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hno := no_pos_equilibria_of_Rphi_mul_one_sub_Rmu_le_one (p := p)
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
    (by rw [hRphi, hRmu]; norm_num) (by rw [hR0]; norm_num)
  refine ⟨hp, rfl, by rw [hRphi]; norm_num, by rw [hR0, hRphi]; norm_num,
    by rw [hRc, hR0]; norm_num, by rw [hR0]; norm_num,
    fun a ha ↦ (hno.1 a ha).ne', hno.2 rfl⟩

/-! ### 4. Figure 1 (, line 250) Benchmark Witness -/

/-- `paperFig1Params κ` satisfies `RelapseParams.IsNonneg` for every `κ ∈ [0, 1]`, with `ν = 0`,
`R_μ = 1 / 19`, `R_φ = 100 / 57`, `R₀ = (60 / 19) * κ`, `1 < R_φ * (1 - R_μ)`, and
`RcQuad (paperFig1Params κ) ∈ (51 / 100, 53 / 100)` (matching `R_c ≈ 0.52`). -/
theorem paperFig1Params_spec {κ : ℝ} (hκ : κ ∈ Icc 0 1) :
    (paperFig1Params κ).IsNonneg ∧ (paperFig1Params κ).ν = 0 ∧
      Rmu (paperFig1Params κ) = 1 / 19 ∧ Rphi (paperFig1Params κ) = 100 / 57 ∧
      R0 (paperFig1Params κ) = (60 / 19) * κ ∧
      1 < Rphi (paperFig1Params κ) * (1 - Rmu (paperFig1Params κ)) ∧
      RcQuad (paperFig1Params κ) ∈ Ioo (51 / 100) (53 / 100) := by
  have hp : (paperFig1Params κ).IsNonneg := by
    rw [RelapseParams.isNonneg_iff, paperFig1Params_def]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hκ, ⟨by norm_num, by norm_num⟩⟩
  have hRmu : Rmu (paperFig1Params κ) = 1 / 19 := by
    simp only [Rmu_def, paperFig1Params_def]; norm_num
  have hRphi : Rphi (paperFig1Params κ) = 100 / 57 := by
    simp only [Rphi_def, paperFig1Params_def]; norm_num
  have hR0 : R0 (paperFig1Params κ) = (60 / 19) * κ := by
    simp only [R0_def, paperFig1Params_def]; ring
  have hRc_eq : RcQuad (paperFig1Params κ) = 100 * (157 + 60 * Real.sqrt 6) / 57931 := by
    rw [RcQuad_def, hRmu, hRphi,
      show (100 / 57 : ℝ) * (1 - 1 / 19) = (10 / 19) ^ 2 * 6 by norm_num,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    ring
  have hsqrt_lo : (12 / 5 : ℝ) < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_hi : Real.sqrt 6 < (49 / 20 : ℝ) := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  exact ⟨hp, by rw [paperFig1Params_def], hRmu, hRphi, hR0, by rw [hRphi, hRmu]; norm_num,
    by rw [hRc_eq]; linarith, by rw [hRc_eq]; linarith⟩

/-- Benchmark bifurcation witnesses on `paperFig1Params` across all three `ν = 0` regimes:
- at `κ = 19 / 120` (`R₀ = 1 / 2 < RcQuad`), zero positive equilibria exist;
- at `κ = 19 / 75` (`RcQuad < R₀ = 4 / 5 < 1`), two distinct positive endemic equilibria exist in
  `ODE.massSimplex (Fin 3) 1`;
- at `κ = 19 / 50` (`R₀ = 6 / 5 > 1`), a unique positive endemic equilibrium exists in
  `ODE.massSimplex (Fin 3) 1`. -/
theorem paperFig1_bifurcation_witnesses :
    (R0 (paperFig1Params (19 / 120)) = 1 / 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), 0 < x 1 →
        rescaledRHS (paperFig1Params (19 / 120)) x ≠ 0)) ∧
    (R0 (paperFig1Params (19 / 75)) = 4 / 5 ∧
      ∃ x₁ x₂ : EuclideanSpace ℝ (Fin 3),
        x₁ ∈ ODE.massSimplex (Fin 3) 1 ∧ x₂ ∈ ODE.massSimplex (Fin 3) 1 ∧
        0 < x₁ 1 ∧ x₁ 1 < x₂ 1 ∧
        rescaledRHS (paperFig1Params (19 / 75)) x₁ = 0 ∧
        rescaledRHS (paperFig1Params (19 / 75)) x₂ = 0) ∧
    (R0 (paperFig1Params (19 / 50)) = 6 / 5 ∧
      ∃! x : EuclideanSpace ℝ (Fin 3),
        x ∈ ODE.massSimplex (Fin 3) 1 ∧ 0 < x 1 ∧
        rescaledRHS (paperFig1Params (19 / 50)) x = 0) := by
  have hs1 := paperFig1Params_spec (κ := 19 / 120) (by norm_num)
  have hs2 := paperFig1Params_spec (κ := 19 / 75) (by norm_num)
  have hs3 := paperFig1Params_spec (κ := 19 / 50) (by norm_num)
  obtain ⟨hβ1, hμ1, hγ1, hφ1, hκ1, -⟩ := RelapseParams.isNonneg_iff.mp hs1.1
  obtain ⟨hβ2, hμ2, hγ2, hφ2, hκ2, -⟩ := RelapseParams.isNonneg_iff.mp hs2.1
  obtain ⟨hβ3, hμ3, hγ3, hφ3, hκ3, -⟩ := RelapseParams.isNonneg_iff.mp hs3.1
  have hφ1_pos : 0 < (paperFig1Params (19 / 120)).φ := by rw [paperFig1Params_def]; norm_num
  have hφ2_pos : 0 < (paperFig1Params (19 / 75)).φ := by rw [paperFig1Params_def]; norm_num
  have hR0_1 : R0 (paperFig1Params (19 / 120)) = 1 / 2 := by rw [hs1.2.2.2.2.1]; norm_num
  have hR0_2 : R0 (paperFig1Params (19 / 75)) = 4 / 5 := by rw [hs2.2.2.2.2.1]; norm_num
  have hR0_3 : R0 (paperFig1Params (19 / 50)) = 6 / 5 := by rw [hs3.2.2.2.2.1]; norm_num
  have hnone := (no_pos_equilibria_of_R0_lt_RcQuad hs1.2.1 hμ1 hγ1 hφ1_pos hβ1 hκ1.1
    (by linarith [hs1.2.2.2.2.2.2.1])).2
  have htwo := (two_pos_equilibria_nu_zero_iff hs2.2.1 hμ2 hγ2 hφ2_pos hβ2 hκ2.1
    (by linarith)).mpr ⟨hs2.2.2.2.2.2.1, by linarith [hs2.2.2.2.2.2.2.2]⟩
  have hone := exists_unique_pos_equilibrium_of_one_lt_R0 hs3.2.1 hμ3 hγ3 hφ3 hβ3 hκ3.1
    (by linarith)
  exact ⟨⟨hR0_1, hnone⟩, ⟨hR0_2, htwo⟩, ⟨hR0_3, hone⟩⟩

end Papers.arxiv_2210_15481

end
