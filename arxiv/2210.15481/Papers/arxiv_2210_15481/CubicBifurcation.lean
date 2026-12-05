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

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2210_15481.Model

import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Cubic Endemic Equilibria and Bifurcation Curve (`ν > 0`)

This module formalizes the steady-state parameterization, cubic equation, remark bounds,
Descartes rule-of-signs bound, bifurcation curve `R0Curve`, quartic Wronskian bound, and
piecewise monotonicity from Section 3.2.2 of *A mathematical model with nonlinear relapse:
conditions for a forward-backward bifurcation* (`arXiv:2210.15481`).

1. **Steady-state parameterization and cubic equation**: `Papers.arxiv_2210_15481.denomD`,
   `Papers.arxiv_2210_15481.s2Star`, `Papers.arxiv_2210_15481.sTilde2Star`,
   `Papers.arxiv_2210_15481.endemicPointNuPos`,
   `Papers.arxiv_2210_15481.cubicCoeff3`..`cubicCoeff0`, `Papers.arxiv_2210_15481.cubicPoly`,
   `Papers.arxiv_2210_15481.cubicPolynomial`, `Papers.arxiv_2210_15481.endemic_nu_pos_iff`,
   and `Papers.arxiv_2210_15481.endemicPointNuPos_mem_massSimplex`.
2. **Remark boundary observations and Descartes bound**:
   `Papers.arxiv_2210_15481.cubicPoly_eval_zero`, `Papers.arxiv_2210_15481.cubicPoly_eval_one`,
   `Papers.arxiv_2210_15481.exists_pos_equilibrium_of_one_lt_R0`,
   `Papers.arxiv_2210_15481.no_pos_equilibrium_of_R0_lt_one_of_Rphi_lt_one`, and
   `Papers.arxiv_2210_15481.atMostOne_pos_root_of_Rphi_le_one`.
3. **Bifurcation curve and quartic Wronskian analysis**: `Papers.arxiv_2210_15481.qPoly`,
   `Papers.arxiv_2210_15481.aPoly`, `Papers.arxiv_2210_15481.bPoly`,
   `Papers.arxiv_2210_15481.aMin`, `Papers.arxiv_2210_15481.aMax`,
   `Papers.arxiv_2210_15481.R0Curve`, `Papers.arxiv_2210_15481.wronskianPoly`,
   `Papers.arxiv_2210_15481.IsForwardBackwardThresholds`, piecewise monotonicity of `R0Curve`,
   and instantiation `Papers.arxiv_2210_15481.paperFig2_thresholds` on
   `Papers.arxiv_2210_15481.paperFig2Params`.

## Main declarations

- `Papers.arxiv_2210_15481.denomD`, `Papers.arxiv_2210_15481.s2Star`,
  `Papers.arxiv_2210_15481.sTilde2Star`, `Papers.arxiv_2210_15481.endemicPointNuPos`,
  `Papers.arxiv_2210_15481.cubicPoly`, `Papers.arxiv_2210_15481.cubicPolynomial`,
  `Papers.arxiv_2210_15481.endemic_nu_pos_iff`,
  `Papers.arxiv_2210_15481.endemicPointNuPos_mem_massSimplex`.
- `Papers.arxiv_2210_15481.cubicPoly_eval_zero`, `Papers.arxiv_2210_15481.cubicPoly_eval_one`,
  `Papers.arxiv_2210_15481.exists_pos_equilibrium_of_one_lt_R0`,
  `Papers.arxiv_2210_15481.no_pos_equilibrium_of_R0_lt_one_of_Rphi_lt_one`,
  `Papers.arxiv_2210_15481.atMostOne_pos_root_of_Rphi_le_one`.
- `Papers.arxiv_2210_15481.qPoly`, `Papers.arxiv_2210_15481.aPoly`,
  `Papers.arxiv_2210_15481.bPoly`, `Papers.arxiv_2210_15481.aMin`,
  `Papers.arxiv_2210_15481.aMax`, `Papers.arxiv_2210_15481.R0Curve`,
  `Papers.arxiv_2210_15481.wronskianPoly`,
  `Papers.arxiv_2210_15481.wronskianPoly_countP_nonneg_le_two`,
  `Papers.arxiv_2210_15481.IsForwardBackwardThresholds`,
  `Papers.arxiv_2210_15481.strictMonoOn_R0Curve_Icc_zero`,
  `Papers.arxiv_2210_15481.strictAntiOn_R0Curve_Icc`,
  `Papers.arxiv_2210_15481.strictMonoOn_R0Curve_Ico`,
  `Papers.arxiv_2210_15481.paperFig2_thresholds`.

## Source correspondence

- `JBD.tex`, Section 3.2.2 (`0 < ν ≤ 1`):
  - Endemic parameterization & Eq.  (lines 258–292):
    `Papers.arxiv_2210_15481.denomD`, `Papers.arxiv_2210_15481.s2Star`,
    `Papers.arxiv_2210_15481.sTilde2Star`, `Papers.arxiv_2210_15481.endemicPointNuPos`,
    `Papers.arxiv_2210_15481.cubicCoeff3`..`cubicCoeff0`, `Papers.arxiv_2210_15481.cubicPoly`,
    `Papers.arxiv_2210_15481.endemic_nu_pos_iff`.
  - Remark items 1–2 (lines 301–304): `Papers.arxiv_2210_15481.cubicPoly_eval_zero`,
    `Papers.arxiv_2210_15481.cubicPoly_eval_one`,
    `Papers.arxiv_2210_15481.exists_pos_equilibrium_of_one_lt_R0`,
    `Papers.arxiv_2210_15481.no_pos_equilibrium_of_R0_lt_one_of_Rphi_lt_one`.
  - Figure 2 (, line 310) fold thresholds:
    `Papers.arxiv_2210_15481.IsForwardBackwardThresholds`,
    `Papers.arxiv_2210_15481.paperFig2_thresholds`.

## Formalization Notes

- In `JBD.tex` (line 274), the cubic equation is printed as
  `f(x) = x_3 a^3 + x_2 a^2 + x_1 a + x_0` (`f(x)` for `f(a)`), and line 298 defines
  `R_c < R_0^*` as double-root values of the cubic without hypotheses ensuring two positive
  double roots exist. See `Papers/arxiv_2210_15481/BifurcationRegions.lean` for the full
  classification and Theorem `\ref{prop3}`/`\ref{prop5}` discrepancies.
-/

@[expose] public section

open Filter Polynomial Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_2210_15481

/-! ### 1. Endemic Equilibrium Parameterization and Cubic Equation (`ν > 0`) -/

/-- Auxiliary denominator `D(a) = 1 + ν * γ * a / (φ * a + μ)`. -/
def denomD (p : RelapseParams) (a : ℝ) : ℝ :=
  1 + p.ν * p.γ * a / (p.φ * a + p.μ)

theorem denomD_def (p : RelapseParams) (a : ℝ) :
    denomD p a = 1 + p.ν * p.γ * a / (p.φ * a + p.μ) := rfl

/-- Susceptible equilibrium coordinate `s₂*(a) = (μ * D(a)) / (β * κ * a + μ * D(a))`. -/
def s2Star (p : RelapseParams) (a : ℝ) : ℝ :=
  (p.μ * denomD p a) / (p.β * p.κ * a + p.μ * denomD p a)

theorem s2Star_def (p : RelapseParams) (a : ℝ) :
    s2Star p a = (p.μ * denomD p a) / (p.β * p.κ * a + p.μ * denomD p a) := rfl

/-- Temporarily reformed equilibrium coordinate `s̃₂*(a) = γ * a / (φ * a + μ)`. -/
def sTilde2Star (p : RelapseParams) (a : ℝ) : ℝ :=
  p.γ * a / (p.φ * a + p.μ)

theorem sTilde2Star_def (p : RelapseParams) (a : ℝ) :
    sTilde2Star p a = p.γ * a / (p.φ * a + p.μ) := rfl

/-- Endemic equilibrium point `(s₂*(a), a, s̃₂*(a))` on `EuclideanSpace ℝ (Fin 3)`. -/
def endemicPointNuPos (p : RelapseParams) (a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![s2Star p a, a, sTilde2Star p a]

theorem endemicPointNuPos_def (p : RelapseParams) (a : ℝ) :
    endemicPointNuPos p a = WithLp.toLp 2 ![s2Star p a, a, sTilde2Star p a] := rfl

@[simp, grind =]
theorem endemicPointNuPos_apply_zero (p : RelapseParams) (a : ℝ) :
    endemicPointNuPos p a 0 = s2Star p a := rfl

@[simp, grind =]
theorem endemicPointNuPos_apply_one (p : RelapseParams) (a : ℝ) :
    endemicPointNuPos p a 1 = a := rfl

@[simp, grind =]
theorem endemicPointNuPos_apply_two (p : RelapseParams) (a : ℝ) :
    endemicPointNuPos p a 2 = sTilde2Star p a := rfl

/-- Cubic coefficient `x₃ = R_φ² * R₀`. -/
def cubicCoeff3 (p : RelapseParams) : ℝ :=
  Rphi p ^ 2 * R0 p

theorem cubicCoeff3_def (p : RelapseParams) : cubicCoeff3 p = Rphi p ^ 2 * R0 p := rfl

/-- Cubic coefficient `x₂ = R_φ * (R₀ * (1 - R_φ) + R_μ * (R₀ + R_φ) + ν * R_μ * (1 - R_μ))`. -/
def cubicCoeff2 (p : RelapseParams) : ℝ :=
  Rphi p * (R0 p * (1 - Rphi p) + Rmu p * (R0 p + Rphi p) + p.ν * Rmu p * (1 - Rmu p))

theorem cubicCoeff2_def (p : RelapseParams) :
    cubicCoeff2 p =
      Rphi p * (R0 p * (1 - Rphi p) + Rmu p * (R0 p + Rphi p) + p.ν * Rmu p * (1 - Rmu p)) :=
  rfl

/-- Cubic coefficient
`x₁ = R_μ * (ν * (1 - R_μ) + R₀ * (1 - R_φ) + R_φ * (1 - R₀) + R_μ * R_φ)`. -/
def cubicCoeff1 (p : RelapseParams) : ℝ :=
  Rmu p * (p.ν * (1 - Rmu p) + R0 p * (1 - Rphi p) + Rphi p * (1 - R0 p) + Rmu p * Rphi p)

theorem cubicCoeff1_def (p : RelapseParams) :
    cubicCoeff1 p =
      Rmu p * (p.ν * (1 - Rmu p) + R0 p * (1 - Rphi p) + Rphi p * (1 - R0 p) + Rmu p * Rphi p) :=
  rfl

/-- Cubic constant term `x₀ = R_μ² * (1 - R₀)`. -/
def cubicCoeff0 (p : RelapseParams) : ℝ :=
  Rmu p ^ 2 * (1 - R0 p)

theorem cubicCoeff0_def (p : RelapseParams) : cubicCoeff0 p = Rmu p ^ 2 * (1 - R0 p) := rfl

/-- Endemic cubic value `f(a) = x₃ a³ + x₂ a² + x₁ a + x₀`. -/
def cubicPoly (p : RelapseParams) (a : ℝ) : ℝ :=
  cubicCoeff3 p * a ^ 3 + cubicCoeff2 p * a ^ 2 + cubicCoeff1 p * a + cubicCoeff0 p

theorem cubicPoly_def (p : RelapseParams) (a : ℝ) :
    cubicPoly p a =
      cubicCoeff3 p * a ^ 3 + cubicCoeff2 p * a ^ 2 + cubicCoeff1 p * a + cubicCoeff0 p := rfl

/-- Endemic cubic polynomial `x₃ X³ + x₂ X² + x₁ X + x₀` in `ℝ[X]`. -/
def cubicPolynomial (p : RelapseParams) : ℝ[X] :=
  C (cubicCoeff3 p) * X ^ 3 + C (cubicCoeff2 p) * X ^ 2 +
    C (cubicCoeff1 p) * X + C (cubicCoeff0 p)

theorem cubicPolynomial_def (p : RelapseParams) :
    cubicPolynomial p =
      C (cubicCoeff3 p) * X ^ 3 + C (cubicCoeff2 p) * X ^ 2 +
        C (cubicCoeff1 p) * X + C (cubicCoeff0 p) := rfl

@[simp, grind =]
theorem cubicPolynomial_eval (p : RelapseParams) (a : ℝ) :
    (cubicPolynomial p).eval a = cubicPoly p a := by
  simp [cubicPolynomial_def, cubicPoly_def]

private lemma denomD_ge_one {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ)
    (hν : 0 ≤ p.ν) {a : ℝ} (ha : 0 ≤ a) : 1 ≤ denomD p a := by
  rw [denomD_def]
  have hden : 0 < p.φ * a + p.μ := by positivity
  linarith [div_nonneg (mul_nonneg (mul_nonneg hν hγ) ha) hden.le]

private lemma one_add_nu_sTilde2Star {p : RelapseParams} (hμ : 0 < p.μ) (hφ : 0 ≤ p.φ)
    {a : ℝ} (ha : 0 ≤ a) : 1 + p.ν * sTilde2Star p a = denomD p a := by
  have hden : p.φ * a + p.μ ≠ 0 := by positivity
  rw [sTilde2Star_def, denomD_def]
  field_simp [hden]

/-- Characterization of positive endemic equilibria (`x 1 > 0`) of the rescaled nonlinear-relapse
system: `rescaledRHS p x = 0` holds if and only if `x = endemicPointNuPos p (x 1)` and
`cubicPoly p (x 1) = 0`. -/
theorem endemic_nu_pos_iff {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ)
    (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hν : 0 ≤ p.ν) {x : EuclideanSpace ℝ (Fin 3)}
    (hx1 : 0 < x 1) :
    rescaledRHS p x = 0 ↔ x = endemicPointNuPos p (x 1) ∧ cubicPoly p (x 1) = 0 := by
  set a := x 1
  have hφaμ : 0 < p.φ * a + p.μ := by positivity
  have hD : 1 ≤ denomD p a := denomD_ge_one hμ hγ hφ hν hx1.le
  have hden2 : 0 < p.β * p.κ * a + p.μ * denomD p a := by positivity
  have hμγ : 0 < p.μ + p.γ := by linarith
  have h2_iff : rescaledRHS p x 2 = 0 ↔ x 2 = sTilde2Star p a := by
    rw [rescaledRHS_apply_two, sTilde2Star_def]
    constructor <;> intro h
    · field_simp [hφaμ.ne']; linarith
    · rw [h]; field_simp [hφaμ.ne']; ring
  have h0_iff (hst : x 2 = sTilde2Star p a) : rescaledRHS p x 0 = 0 ↔ x 0 = s2Star p a := by
    rw [rescaledRHS_apply_zero, hst, rescaledReducingFactor_def,
      one_add_nu_sTilde2Star hμ hφ hx1.le, s2Star_def]
    have hD0 : denomD p a ≠ 0 := by linarith
    constructor <;> intro h
    · have h1 : p.μ * denomD p a - x 0 * (p.β * p.κ * a + p.μ * denomD p a) = 0 := by
        calc p.μ * denomD p a - x 0 * (p.β * p.κ * a + p.μ * denomD p a)
            = denomD p a * (p.μ - p.β * (p.κ / denomD p a) * x 0 * a - p.μ * x 0) := by
              field_simp [hD0]; ring
          _ = 0 := by rw [h, mul_zero]
      exact (eq_div_iff hden2.ne').mpr (by linarith)
    · rw [h]; field_simp [hD0, hden2.ne']; ring
  have h1_iff (hs : x 0 = s2Star p a) (hst : x 2 = sTilde2Star p a) :
      rescaledRHS p x 1 = 0 ↔ cubicPoly p a = 0 := by
    rw [rescaledRHS_apply_one, hs, hst, rescaledReducingFactor_def,
      one_add_nu_sTilde2Star hμ hφ hx1.le, s2Star_def, sTilde2Star_def]
    have hD0 : denomD p a ≠ 0 := by linarith
    have hbal : (p.φ * a + p.μ) ^ 2 * (p.β * p.κ * a + p.μ * denomD p a) *
        (p.β * (p.κ / denomD p a) *
          ((p.μ * denomD p a) / (p.β * p.κ * a + p.μ * denomD p a)) * a +
          p.φ * (p.γ * a / (p.φ * a + p.μ)) * a - (p.μ + p.γ) * a) =
        -a * p.μ * (p.μ + p.γ) ^ 3 * cubicPoly p a := by
      rw [cubicPoly_def, cubicCoeff3_def, cubicCoeff2_def, cubicCoeff1_def, cubicCoeff0_def,
        R0_def, Rphi_def, Rmu_def, denomD_def]
      field_simp [hφaμ.ne', hD0, hden2.ne', hμγ.ne']
      ring
    have hfac : (p.φ * a + p.μ) ^ 2 * (p.β * p.κ * a + p.μ * denomD p a) ≠ 0 := by positivity
    have hlin : -a * p.μ * (p.μ + p.γ) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx1.ne') hμ.ne') (pow_ne_zero 3 hμγ.ne')
    constructor <;> intro h
    · have hz : -a * p.μ * (p.μ + p.γ) ^ 3 * cubicPoly p a = 0 := by rw [← hbal, h, mul_zero]
      exact (mul_eq_zero.mp hz).resolve_left hlin
    · have hz : (p.φ * a + p.μ) ^ 2 * (p.β * p.κ * a + p.μ * denomD p a) *
          (p.β * (p.κ / denomD p a) *
            ((p.μ * denomD p a) / (p.β * p.κ * a + p.μ * denomD p a)) * a +
            p.φ * (p.γ * a / (p.φ * a + p.μ)) * a - (p.μ + p.γ) * a) = 0 := by
        rw [hbal, h, mul_zero]
      exact (mul_eq_zero.mp hz).resolve_left hfac
  have hvec : x = endemicPointNuPos p a ↔ x 0 = s2Star p a ∧ x 2 = sTilde2Star p a := by
    constructor
    · intro h
      exact ⟨by rw [h, endemicPointNuPos_apply_zero], by rw [h, endemicPointNuPos_apply_two]⟩
    · intro ⟨h0, h2⟩
      ext i
      fin_cases i <;> simp [a, h0, h2]
  constructor
  · intro hrhs
    have h2 : x 2 = sTilde2Star p a := h2_iff.mp (by rw [hrhs]; rfl)
    have h0 : x 0 = s2Star p a := (h0_iff h2).mp (by rw [hrhs]; rfl)
    exact ⟨hvec.mpr ⟨h0, h2⟩, (h1_iff h0 h2).mp (by rw [hrhs]; rfl)⟩
  · intro ⟨hpt, hroot⟩
    obtain ⟨h0, h2⟩ := hvec.mp hpt
    ext i
    fin_cases i
    · exact (h0_iff h2).mpr h0
    · exact (h1_iff h0 h2).mpr hroot
    · exact h2_iff.mpr h2

/-- Any positive root `a > 0` of `cubicPoly p` induces an endemic point `endemicPointNuPos p a`
inside `ODE.massSimplex (Fin 3) 1`, with `a ∈ Ioo 0 1`. -/
theorem endemicPointNuPos_mem_massSimplex {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hν : 0 ≤ p.ν) {a : ℝ} (ha : 0 < a)
    (hroot : cubicPoly p a = 0) :
    a ∈ Ioo 0 1 ∧ endemicPointNuPos p a ∈ ODE.massSimplex (Fin 3) 1 := by
  set x := endemicPointNuPos p a
  have hφaμ : 0 < p.φ * a + p.μ := by positivity
  have hD : 1 ≤ denomD p a := denomD_ge_one hμ hγ hφ hν ha.le
  have hs0 : 0 < s2Star p a := by rw [s2Star_def]; exact div_pos (by positivity) (by positivity)
  have hs2 : 0 ≤ sTilde2Star p a := by
    rw [sTilde2Star_def]; exact div_nonneg (mul_nonneg hγ ha.le) hφaμ.le
  have hx_nn : x ∈ ODE.nonnegOrthant (Fin 3) := fun i ↦ by
    fin_cases i <;> [exact hs0.le; exact ha.le; exact hs2]
  have hx1 : 0 < x 1 := by simpa [x] using ha
  have hrhs : rescaledRHS p x = 0 := (endemic_nu_pos_iff hμ hγ hφ hβ hκ hν hx1).mpr
    ⟨by simp [x], by simpa [x] using hroot⟩
  have hsum : ∑ i, x i = 1 := by
    have h0 := sum_rescaledRHS p x
    rw [hrhs] at h0
    simp only [PiLp.zero_apply, Finset.sum_const_zero] at h0
    linarith [(mul_eq_zero.mp h0.symm).resolve_left hμ.ne']
  have ha_lt : a < 1 := by
    have h3 : x 0 + x 1 + x 2 = 1 := by simpa [Fin.sum_univ_three] using hsum
    have h0' : 0 < x 0 := by simpa [x] using hs0
    have h2' : 0 ≤ x 2 := by simpa [x] using hs2
    have h1' : x 1 = a := by simp [x]
    linarith
  exact ⟨⟨ha, ha_lt⟩, ⟨hx_nn, hsum⟩⟩

/-- Combined orthant equilibrium characterization for positive `x 1`. -/
theorem endemic_nu_pos_orthant_iff {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hν : 0 ≤ p.ν)
    {x : EuclideanSpace ℝ (Fin 3)} (hx1 : 0 < x 1) :
    (x ∈ ODE.nonnegOrthant (Fin 3) ∧ rescaledRHS p x = 0) ↔
      x = endemicPointNuPos p (x 1) ∧ cubicPoly p (x 1) = 0 := by
  constructor
  · intro ⟨_, hrhs⟩; exact (endemic_nu_pos_iff hμ hγ hφ hβ hκ hν hx1).mp hrhs
  · intro ⟨hpt, hroot⟩
    have hm := (endemicPointNuPos_mem_massSimplex hμ hγ hφ hβ hκ hν hx1 hroot).2
    exact ⟨hpt ▸ hm.1, (endemic_nu_pos_iff hμ hγ hφ hβ hκ hν hx1).mpr ⟨hpt, hroot⟩⟩

/-! ### 2. Remark Items and Descartes Rule-of-Signs Bound -/

/-- Constant term evaluation `cubicPoly p 0 = R_μ² * (1 - R₀)`. -/
theorem cubicPoly_eval_zero (p : RelapseParams) :
    cubicPoly p 0 = Rmu p ^ 2 * (1 - R0 p) := by
  simp [cubicPoly_def, cubicCoeff0_def]

/-- Exact evaluation at `a = 1`. -/
theorem cubicPoly_eval_one (p : RelapseParams) :
    cubicPoly p 1 =
      R0 p * (1 - Rmu p) * (Rmu p + Rphi p) +
        Rmu p * (1 + Rphi p) * (Rmu p + Rphi p + p.ν * (1 - Rmu p)) := by
  simp only [cubicPoly_def, cubicCoeff3_def, cubicCoeff2_def, cubicCoeff1_def, cubicCoeff0_def]
  ring

/-- When `1 < R₀`, `cubicPoly p` admits at least one root in `(0, 1)`. -/
theorem exists_pos_equilibrium_of_one_lt_R0 {p : RelapseParams} (hR0 : 1 < R0 p) (hμ : 0 < p.μ)
    (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ) (hν : 0 ≤ p.ν) :
    ∃ a ∈ Ioo 0 1, cubicPoly p a = 0 := by
  obtain ⟨hRμ_pos, hRμ_le⟩ := Rmu_pos_and_le_one hμ hγ
  have hRφ_nn : 0 ≤ Rphi p := Rphi_nonneg hφ hμ hγ
  have hf0 : cubicPoly p 0 < 0 := by
    rw [cubicPoly_eval_zero]
    exact mul_neg_of_pos_of_neg (pow_pos hRμ_pos 2) (sub_neg.mpr hR0)
  have hf1 : 0 < cubicPoly p 1 := by
    rw [cubicPoly_eval_one]
    have h1 : 0 ≤ R0 p * (1 - Rmu p) * (Rmu p + Rphi p) := by positivity
    have h1_sub : 0 ≤ 1 - Rmu p := sub_nonneg.mpr hRμ_le
    have h2 : 0 < Rmu p * (1 + Rphi p) * (Rmu p + Rphi p + p.ν * (1 - Rmu p)) := by positivity
    linarith
  have hcont : ContinuousOn (cubicPoly p) (Icc 0 1) := by
    have h : cubicPoly p = fun a ↦ (cubicPolynomial p).eval a := funext fun a ↦
      (cubicPolynomial_eval p a).symm
    rw [h]; exact (cubicPolynomial p).continuousOn
  exact intermediate_value_Ioo zero_le_one hcont ⟨hf0, hf1⟩

/-- When `R₀ < 1` and `R_φ < 1`, all cubic coefficients are nonnegative with `x₀ > 0`, so
`cubicPoly p a ≠ 0` for all `a ≥ 0`. -/
theorem no_pos_equilibrium_of_R0_lt_one_of_Rphi_lt_one {p : RelapseParams} (hR0_lt : R0 p < 1)
    (hRφ_lt : Rphi p < 1) (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ) (hβ : 0 ≤ p.β)
    (hκ : 0 ≤ p.κ) (hν : 0 ≤ p.ν) {a : ℝ} (ha : 0 ≤ a) :
    cubicPoly p a ≠ 0 := by
  obtain ⟨hRμ_pos, hRμ_le⟩ := Rmu_pos_and_le_one hμ hγ
  have hR0_nn : 0 ≤ R0 p := R0_nonneg hβ hκ hμ hγ
  have hRφ_nn : 0 ≤ Rphi p := Rphi_nonneg hφ hμ hγ
  have h1_R0 : 0 < 1 - R0 p := sub_pos.mpr hR0_lt
  have h1_Rφ : 0 < 1 - Rphi p := sub_pos.mpr hRφ_lt
  have h1_Rμ : 0 ≤ 1 - Rmu p := sub_nonneg.mpr hRμ_le
  have hc3 : 0 ≤ cubicCoeff3 p := by rw [cubicCoeff3_def]; positivity
  have hc2 : 0 ≤ cubicCoeff2 p := by rw [cubicCoeff2_def]; positivity
  have hc1 : 0 ≤ cubicCoeff1 p := by rw [cubicCoeff1_def]; positivity
  have hc0 : 0 < cubicCoeff0 p := by rw [cubicCoeff0_def]; positivity
  have hpos : 0 < cubicPoly p a := by
    rw [cubicPoly_def]
    have t3 : 0 ≤ cubicCoeff3 p * a ^ 3 := by positivity
    have t2 : 0 ≤ cubicCoeff2 p * a ^ 2 := by positivity
    have t1 : 0 ≤ cubicCoeff1 p * a := by positivity
    linarith
  exact hpos.ne'

private lemma list_signVariations_four_le_one {c₃ c₂ c₁ c₀ : ℝ} (hc₃ : 0 < c₃) (hc₂ : 0 < c₂)
    (hc₁₀ : (0 < c₁ ∧ 0 ≤ c₀) ∨ c₀ < 0) :
    List.signVariations [c₃, c₂, c₁, c₀] ≤ 1 := by
  rcases hc₁₀ with ⟨hc₁, hc₀⟩ | hc₀
  · rcases eq_or_lt_of_le hc₀ with rfl | hc₀p
    · rw [List.signVariations_cons_cons_of_ne_zero _ hc₃.ne' hc₂.ne',
        List.signVariations_cons_cons_of_ne_zero _ hc₂.ne' hc₁.ne',
        List.signVariations_cons_zero_cons]
      simp [sign_pos hc₃, sign_pos hc₂, sign_pos hc₁]
    · rw [List.signVariations_cons_cons_of_ne_zero _ hc₃.ne' hc₂.ne',
        List.signVariations_cons_cons_of_ne_zero _ hc₂.ne' hc₁.ne',
        List.signVariations_cons_cons_of_ne_zero _ hc₁.ne' hc₀p.ne']
      simp [sign_pos hc₃, sign_pos hc₂, sign_pos hc₁, sign_pos hc₀p]
  · rcases lt_trichotomy c₁ 0 with hc₁ | rfl | hc₁
    · rw [List.signVariations_cons_cons_of_ne_zero _ hc₃.ne' hc₂.ne',
        List.signVariations_cons_cons_of_ne_zero _ hc₂.ne' hc₁.ne,
        List.signVariations_cons_cons_of_ne_zero _ hc₁.ne hc₀.ne]
      simp [sign_pos hc₃, sign_pos hc₂, sign_neg hc₁, sign_neg hc₀]
    · rw [List.signVariations_cons_cons_of_ne_zero _ hc₃.ne' hc₂.ne',
        List.signVariations_cons_zero_cons,
        List.signVariations_cons_cons_of_ne_zero _ hc₂.ne' hc₀.ne]
      simp [sign_pos hc₃, sign_pos hc₂, sign_neg hc₀]
    · rw [List.signVariations_cons_cons_of_ne_zero _ hc₃.ne' hc₂.ne',
        List.signVariations_cons_cons_of_ne_zero _ hc₂.ne' hc₁.ne',
        List.signVariations_cons_cons_of_ne_zero _ hc₁.ne' hc₀.ne]
      simp [sign_pos hc₃, sign_pos hc₂, sign_pos hc₁, sign_neg hc₀]

/-- Descartes' rule-of-signs bound: when `R_φ ≤ 1` (with `0 < φ`, `0 < μ`, and nonnegative
`γ, β, κ, ν`), `cubicPolynomial p` has at most one positive root counted with multiplicity. -/
theorem atMostOne_pos_root_of_Rphi_le_one {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hν : 0 ≤ p.ν) (hφ : 0 < p.φ) (hRφ : Rphi p ≤ 1) :
    (cubicPolynomial p).roots.countP (0 < ·) ≤ 1 := by
  obtain ⟨hRμ_pos, hRμ_le⟩ := Rmu_pos_and_le_one hμ hγ
  have hR0_nn : 0 ≤ R0 p := R0_nonneg hβ hκ hμ hγ
  have hRφ_pos : 0 < Rphi p := Rphi_pos hφ hμ hγ
  have h1_Rφ : 0 ≤ 1 - Rphi p := sub_nonneg.mpr hRφ
  have h1_Rμ : 0 ≤ 1 - Rmu p := sub_nonneg.mpr hRμ_le
  rcases eq_or_lt_of_le hR0_nn with hR0_zero | hR0_pos
  · have hno : ∀ a ∈ (cubicPolynomial p).roots, ¬ (0 < a) := by
      intro a ha ha_pos
      have heval : cubicPoly p a = 0 := by simpa using (isRoot_of_mem_roots ha)
      have hc3 : cubicCoeff3 p = 0 := by rw [cubicCoeff3_def, ← hR0_zero, mul_zero]
      have hc2 : 0 ≤ cubicCoeff2 p := by rw [cubicCoeff2_def]; positivity
      have hc1 : 0 ≤ cubicCoeff1 p := by rw [cubicCoeff1_def, ← hR0_zero]; positivity
      have hc0 : 0 < cubicCoeff0 p := by
        rw [cubicCoeff0_def, ← hR0_zero, sub_zero]
        simpa using pow_pos hRμ_pos 2
      rw [cubicPoly_def, hc3, zero_mul, zero_add] at heval
      have t2 : 0 ≤ cubicCoeff2 p * a ^ 2 := by positivity
      have t1 : 0 ≤ cubicCoeff1 p * a := by positivity
      linarith
    rw [Multiset.countP_eq_zero.mpr hno]
    exact zero_le_one
  · have hc3 : 0 < cubicCoeff3 p := by rw [cubicCoeff3_def]; positivity
    have hc2 : 0 < cubicCoeff2 p := by
      rw [cubicCoeff2_def]
      have h1 : 0 ≤ R0 p * (1 - Rphi p) := mul_nonneg hR0_pos.le h1_Rφ
      have h2 : 0 < Rmu p * (R0 p + Rphi p) := mul_pos hRμ_pos (add_pos hR0_pos hRφ_pos)
      have h3 : 0 ≤ p.ν * Rmu p * (1 - Rmu p) := by positivity
      exact mul_pos hRφ_pos (by linarith)
    have hP_ne : cubicPolynomial p ≠ 0 := fun h0 ↦ by
      have hcoef := congrArg (fun q : ℝ[X] ↦ q.coeff 3) h0
      simp [cubicPolynomial_def, hc3.ne'] at hcoef
    have hdeg : (cubicPolynomial p).natDegree = 3 := by
      rw [cubicPolynomial_def]; compute_degree!; exact hc3.ne'
    have hcoeffList : (cubicPolynomial p).coeffList =
        [cubicCoeff3 p, cubicCoeff2 p, cubicCoeff1 p, cubicCoeff0 p] := by
      rw [Polynomial.coeffList_of_ne_zero hP_ne, hdeg]
      have hrange : (List.range 4).reverse = [3, 2, 1, 0] := by decide
      rw [hrange, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
      simp [cubicPolynomial_def]
    have hc1₀ : (0 < cubicCoeff1 p ∧ 0 ≤ cubicCoeff0 p) ∨ cubicCoeff0 p < 0 := by
      rcases le_or_gt (R0 p) 1 with hle | hgt
      · left
        have h1_R0 : 0 ≤ 1 - R0 p := sub_nonneg.mpr hle
        refine ⟨?_, by rw [cubicCoeff0_def]; positivity⟩
        rw [cubicCoeff1_def]
        have t1 : 0 ≤ p.ν * (1 - Rmu p) := mul_nonneg hν h1_Rμ
        have t2 : 0 ≤ R0 p * (1 - Rphi p) := mul_nonneg hR0_pos.le h1_Rφ
        have t3 : 0 ≤ Rphi p * (1 - R0 p) := mul_nonneg hRφ_pos.le h1_R0
        have t4 : 0 < Rmu p * Rphi p := mul_pos hRμ_pos hRφ_pos
        exact mul_pos hRμ_pos (by linarith)
      · right
        rw [cubicCoeff0_def]
        exact mul_neg_of_pos_of_neg (pow_pos hRμ_pos 2) (sub_neg.mpr hgt)
    refine (Polynomial.roots_countP_pos_le_signVariations (cubicPolynomial p)).trans ?_
    rw [Polynomial.signVariations, hcoeffList]
    exact list_signVariations_four_le_one hc3 hc2 hc1₀

/-! ### 3. Bifurcation Curve and Quartic Wronskian Analysis -/

/-- Auxiliary quadratic `q(a) = R_φ * a + R_μ - R_φ * a² - a`. -/
def qPoly (p : RelapseParams) : ℝ[X] :=
  C (-Rphi p) * X ^ 2 + C (Rphi p - 1) * X + C (Rmu p)

theorem qPoly_def (p : RelapseParams) :
    qPoly p = C (-Rphi p) * X ^ 2 + C (Rphi p - 1) * X + C (Rmu p) := rfl

@[simp, grind =]
theorem qPoly_eval (p : RelapseParams) (a : ℝ) :
    (qPoly p).eval a = Rphi p * a + Rmu p - Rphi p * a ^ 2 - a := by
  simp [qPoly_def]; ring

/-- Denominator factor polynomial `aPoly(a) = -(R_φ * a + R_μ) * q(a)`. -/
def aPoly (p : RelapseParams) : ℝ[X] :=
  -(C (Rphi p) * X + C (Rmu p)) * qPoly p

theorem aPoly_def (p : RelapseParams) :
    aPoly p = -(C (Rphi p) * X + C (Rmu p)) * qPoly p := rfl

@[simp, grind =]
theorem aPoly_eval (p : RelapseParams) (a : ℝ) :
    (aPoly p).eval a = -(Rphi p * a + Rmu p) * (qPoly p).eval a := by
  simp [aPoly_def]

/-- Numerator polynomial `bPoly(a) = R_μ * (R_φ * a + 1) * (R_φ * a + R_μ + ν * (1 - R_μ) * a)`. -/
def bPoly (p : RelapseParams) : ℝ[X] :=
  C (Rmu p) * (C (Rphi p) * X + 1) *
    (C (Rphi p) * X + C (Rmu p) + C (p.ν * (1 - Rmu p)) * X)

theorem bPoly_def (p : RelapseParams) :
    bPoly p =
      C (Rmu p) * (C (Rphi p) * X + 1) *
        (C (Rphi p) * X + C (Rmu p) + C (p.ν * (1 - Rmu p)) * X) := rfl

@[simp, grind =]
theorem bPoly_eval (p : RelapseParams) (a : ℝ) :
    (bPoly p).eval a =
      Rmu p * (Rphi p * a + 1) * (Rphi p * a + Rmu p + p.ν * (1 - Rmu p) * a) := by
  simp [bPoly_def]

private lemma aPoly_expanded (p : RelapseParams) :
    aPoly p = C (Rphi p ^ 2) * X ^ 3 + C (Rphi p * (1 - Rphi p + Rmu p)) * X ^ 2 +
      C (Rmu p * (1 - 2 * Rphi p)) * X + C (-(Rmu p ^ 2)) := by
  rw [aPoly_def, qPoly_def]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

private lemma bPoly_expanded (p : RelapseParams) :
    bPoly p = C (Rmu p * Rphi p * (Rphi p + p.ν * (1 - Rmu p))) * X ^ 2 +
      C (Rmu p * (Rphi p * Rmu p + Rphi p + p.ν * (1 - Rmu p))) * X + C (Rmu p ^ 2) := by
  rw [bPoly_def]
  simp only [map_add, map_sub, map_mul, map_pow]
  ring

/-- Exact linear-in-`R₀` polynomial decomposition
`cubicPolynomial p = C (R₀ p) * aPoly p + bPoly p`. -/
theorem cubicPolynomial_eq_R0_mul_aPoly_add_bPoly (p : RelapseParams) :
    cubicPolynomial p = C (R0 p) * aPoly p + bPoly p := by
  rw [cubicPolynomial_def, cubicCoeff3_def, cubicCoeff2_def, cubicCoeff1_def, cubicCoeff0_def,
    aPoly_expanded, bPoly_expanded]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
  ring

/-- Pointwise linear-in-`R₀` decomposition of `cubicPoly`. -/
theorem cubicPoly_eq_R0_mul_aPoly_add_bPoly (p : RelapseParams) (a : ℝ) :
    cubicPoly p a = R0 p * (aPoly p).eval a + (bPoly p).eval a := by
  simpa using congrArg (fun q : ℝ[X] ↦ q.eval a) (cubicPolynomial_eq_R0_mul_aPoly_add_bPoly p)

/-- Upper root `aMax p` of `qPoly p` in `(0, 1)`. -/
def aMax (p : RelapseParams) : ℝ :=
  (Rphi p - 1 + Real.sqrt ((Rphi p - 1) ^ 2 + 4 * Rphi p * Rmu p)) / (2 * Rphi p)

theorem aMax_def (p : RelapseParams) :
    aMax p =
      (Rphi p - 1 + Real.sqrt ((Rphi p - 1) ^ 2 + 4 * Rphi p * Rmu p)) / (2 * Rphi p) := rfl

/-- Lower root `aMin p` of `qPoly p` in `(-(R_φ)⁻¹, -R_μ / R_φ)`. -/
def aMin (p : RelapseParams) : ℝ :=
  (Rphi p - 1 - Real.sqrt ((Rphi p - 1) ^ 2 + 4 * Rphi p * Rmu p)) / (2 * Rphi p)

theorem aMin_def (p : RelapseParams) :
    aMin p =
      (Rphi p - 1 - Real.sqrt ((Rphi p - 1) ^ 2 + 4 * Rphi p * Rmu p)) / (2 * Rphi p) := rfl

/-- Exact quadratic factorization `(qPoly p).eval a = R_φ * (a - aMin p) * (aMax p - a)`
when `0 < R_φ` and `0 < R_μ`. -/
theorem qPoly_eval_factor {p : RelapseParams} (hφ : 0 < Rphi p) (hμ : 0 < Rmu p) (a : ℝ) :
    (qPoly p).eval a = Rphi p * (a - aMin p) * (aMax p - a) := by
  have hΔ : 0 ≤ (Rphi p - 1) ^ 2 + 4 * Rphi p * Rmu p := by positivity
  have hsq : Real.sqrt ((Rphi p - 1) ^ 2 + 4 * Rphi p * Rmu p) ^ 2 =
      (Rphi p - 1) ^ 2 + 4 * Rphi p * Rmu p := Real.sq_sqrt hΔ
  set s := Real.sqrt ((Rphi p - 1) ^ 2 + 4 * Rphi p * Rmu p)
  have hprod : Rphi p * (2 * Rphi p * a - (Rphi p - 1 - s)) *
      (Rphi p - 1 + s - 2 * Rphi p * a) =
      Rphi p * (s ^ 2 - (2 * Rphi p * a - (Rphi p - 1)) ^ 2) := by ring
  rw [qPoly_eval, aMin_def, aMax_def]
  calc Rphi p * a + Rmu p - Rphi p * a ^ 2 - a
      = Rphi p * (s ^ 2 - (2 * Rphi p * a - (Rphi p - 1)) ^ 2) / (4 * Rphi p ^ 2) := by
        rw [hsq]; field_simp [hφ.ne']; ring
    _ = Rphi p * (2 * Rphi p * a - (Rphi p - 1 - s)) * (Rphi p - 1 + s - 2 * Rphi p * a) /
          (4 * Rphi p ^ 2) := by rw [← hprod]
    _ = Rphi p * (a - (Rphi p - 1 - s) / (2 * Rphi p)) *
          ((Rphi p - 1 + s) / (2 * Rphi p) - a) := by field_simp [hφ.ne']; ring

private lemma aMin_lt_aMax {p : RelapseParams} (hφ : 0 < Rphi p) (hμ : 0 < Rmu p) :
    aMin p < aMax p := by
  have hΔ : 0 < (Rphi p - 1) ^ 2 + 4 * Rphi p * Rmu p := by positivity
  rw [aMin_def, aMax_def]
  exact div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.mpr hΔ]) (by positivity)

/-- When `0 < R_φ` and `R_μ ∈ (0, 1)`, `aMax p ∈ Ioo 0 1`. -/
theorem aMax_mem_Ioo {p : RelapseParams} (hφ : 0 < Rphi p) (hμ : Rmu p ∈ Ioo 0 1) :
    aMax p ∈ Ioo 0 1 := by
  have hq0 : 0 < (qPoly p).eval 0 := by simp [hμ.1]
  have hq1 : (qPoly p).eval 1 < 0 := by simp; linarith [hμ.2]
  have hmin_lt : aMin p < aMax p := aMin_lt_aMax hφ hμ.1
  rw [qPoly_eval_factor hφ hμ.1] at hq0 hq1
  have h0_gt_min : aMin p < 0 := by
    by_contra hle; push Not at hle
    have : Rphi p * (0 - aMin p) * (aMax p - 0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hφ.le (by linarith))
        (by linarith)
    linarith
  have h0_lt_max : 0 < aMax p := by nlinarith [mul_pos hφ (sub_pos.mpr h0_gt_min)]
  have h1_gt_max : aMax p < 1 := by
    by_contra hle; push Not at hle
    have : Rphi p * (1 - aMin p) * (aMax p - 1) ≥ 0 :=
      mul_nonneg (mul_nonneg hφ.le (by linarith)) (by linarith)
    linarith
  exact ⟨h0_lt_max, h1_gt_max⟩

/-- When `0 < R_φ` and `R_μ ∈ (0, 1)`, `aMin p ∈ Ioo (-(R_φ p)⁻¹) (-R_μ p / R_φ p)`. -/
theorem aMin_mem_Ioo {p : RelapseParams} (hφ : 0 < Rphi p) (hμ : Rmu p ∈ Ioo 0 1) :
    aMin p ∈ Ioo (-(Rphi p)⁻¹) (-Rmu p / Rphi p) := by
  have hmax_pos : 0 < aMax p := (aMax_mem_Ioo hφ hμ).1
  have hinv_neg : (qPoly p).eval (-(Rphi p)⁻¹) < 0 := by
    rw [qPoly_eval]
    have hcalc : Rphi p * -(Rphi p)⁻¹ + Rmu p - Rphi p * (-(Rphi p)⁻¹) ^ 2 - -(Rphi p)⁻¹ =
        Rmu p - 1 := by field_simp [hφ.ne']; ring
    linarith [hμ.2]
  have hrat_pos : 0 < (qPoly p).eval (-Rmu p / Rphi p) := by
    rw [qPoly_eval]
    have hcalc : Rphi p * (-Rmu p / Rphi p) + Rmu p - Rphi p * (-Rmu p / Rphi p) ^ 2 -
        (-Rmu p / Rphi p) = Rmu p * (1 - Rmu p) / Rphi p := by field_simp [hφ.ne']; ring
    rw [hcalc]
    exact div_pos (mul_pos hμ.1 (sub_pos.mpr hμ.2)) hφ
  rw [qPoly_eval_factor hφ hμ.1] at hinv_neg hrat_pos
  have hinv_lt_max : -(Rphi p)⁻¹ < aMax p :=
    lt_trans (neg_neg_of_pos (inv_pos.mpr hφ)) hmax_pos
  have hrat_lt_max : -Rmu p / Rphi p < aMax p :=
    lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hμ.1) hφ) hmax_pos
  have h1 : -(Rphi p)⁻¹ < aMin p := by
    by_contra hle; push Not at hle
    have : Rphi p * (-(Rphi p)⁻¹ - aMin p) * (aMax p - -(Rphi p)⁻¹) ≥ 0 :=
      mul_nonneg (mul_nonneg hφ.le (by linarith)) (by linarith)
    linarith
  have h2 : aMin p < -Rmu p / Rphi p := by
    by_contra hle; push Not at hle
    have : Rphi p * (-Rmu p / Rphi p - aMin p) * (aMax p - -Rmu p / Rphi p) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hφ.le (by linarith))
        (by linarith)
    linarith
  exact ⟨h1, h2⟩

/-- On `(-R_μ / R_φ, aMax p)`, `(aPoly p).eval a < 0`. -/
theorem aPoly_neg_of_mem_Ioo {p : RelapseParams} (hφ : 0 < Rphi p) (hμ : Rmu p ∈ Ioo 0 1)
    {a : ℝ} (ha : a ∈ Ioo (-Rmu p / Rphi p) (aMax p)) :
    (aPoly p).eval a < 0 := by
  have hmin : aMin p < -Rmu p / Rphi p := (aMin_mem_Ioo hφ hμ).2
  have hq : 0 < (qPoly p).eval a := by
    rw [qPoly_eval_factor hφ hμ.1]
    exact mul_pos (mul_pos hφ (by linarith [ha.1])) (sub_pos.mpr ha.2)
  have hlin : 0 < Rphi p * a + Rmu p := by
    have hmul := mul_lt_mul_of_pos_left ha.1 hφ
    rw [mul_div_cancel₀ _ hφ.ne'] at hmul
    linarith
  rw [aPoly_eval]
  nlinarith

/-- For `a ≥ 0` (when `0 < R_φ`, `R_μ ∈ (0, 1)`, `0 ≤ ν`), `(bPoly p).eval a > 0`. -/
theorem bPoly_pos_of_nonneg {p : RelapseParams} (hφ : 0 < Rphi p) (hμ : Rmu p ∈ Ioo 0 1)
    (hν : 0 ≤ p.ν) {a : ℝ} (ha : 0 ≤ a) :
    0 < (bPoly p).eval a := by
  rw [bPoly_eval]
  have h1 : 0 < Rmu p := hμ.1
  have h2 : 0 < Rphi p * a + 1 := by positivity
  have h3 : 0 < Rphi p * a + Rmu p + p.ν * (1 - Rmu p) * a := by
    have : 0 ≤ p.ν * (1 - Rmu p) * a := mul_nonneg (mul_nonneg hν (sub_nonneg.mpr hμ.2.le)) ha
    linarith [mul_nonneg hφ.le ha]
  positivity

/-- For `a ≥ aMax p` (when `0 ≤ R₀`, `0 < R_φ`, `R_μ ∈ (0, 1)`, `0 ≤ ν`), `0 < cubicPoly p a`. -/
theorem cubicPoly_pos_of_aMax_le {p : RelapseParams} (hR0 : 0 ≤ R0 p) (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 ≤ p.ν) {a : ℝ} (ha : aMax p ≤ a) :
    0 < cubicPoly p a := by
  have ha_pos : 0 ≤ a := le_trans (aMax_mem_Ioo hφ hμ).1.le ha
  have hmin : aMin p < aMax p := aMin_lt_aMax hφ hμ.1
  have hq : (qPoly p).eval a ≤ 0 := by
    rw [qPoly_eval_factor hφ hμ.1]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hφ (by linarith)).le (by linarith)
  have haPoly : 0 ≤ (aPoly p).eval a := by
    rw [aPoly_eval]
    have hlin : 0 < Rphi p * a + Rmu p := by linarith [mul_nonneg hφ.le ha_pos, hμ.1]
    nlinarith
  have hbPoly : 0 < (bPoly p).eval a := bPoly_pos_of_nonneg hφ hμ hν ha_pos
  rw [cubicPoly_eq_R0_mul_aPoly_add_bPoly]
  linarith [mul_nonneg hR0 haPoly]

/-- Bifurcation curve `R₀(a) = bPoly(a) / (-aPoly(a))`. -/
def R0Curve (p : RelapseParams) (a : ℝ) : ℝ :=
  (bPoly p).eval a / (-(aPoly p).eval a)

theorem R0Curve_def (p : RelapseParams) (a : ℝ) :
    R0Curve p a = (bPoly p).eval a / (-(aPoly p).eval a) := rfl

/-- At `a = 0`, `R0Curve p 0 = 1` whenever `R_μ p ≠ 0`. -/
theorem R0Curve_zero {p : RelapseParams} (hRμ : Rmu p ≠ 0) : R0Curve p 0 = 1 := by
  rw [R0Curve_def, bPoly_eval, aPoly_eval, qPoly_eval]
  field_simp [hRμ]
  ring

/-- Every positive root `a > 0` of `cubicPoly p` lies in `Ioo 0 (aMax p)` and satisfies
`R₀ p = R0Curve p a`. -/
theorem mem_Ioo_aMax_and_R0Curve_eq_of_pos_root {p : RelapseParams} (hR0 : 0 ≤ R0 p)
    (hφ : 0 < Rphi p) (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 ≤ p.ν) {a : ℝ} (ha : 0 < a)
    (hroot : cubicPoly p a = 0) :
    a ∈ Ioo 0 (aMax p) ∧ R0 p = R0Curve p a := by
  have ha_lt : a < aMax p := by
    by_contra hle; push Not at hle
    exact (cubicPoly_pos_of_aMax_le hR0 hφ hμ hν hle).ne' hroot
  have hneg : (aPoly p).eval a < 0 := aPoly_neg_of_mem_Ioo hφ hμ
    ⟨lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hμ.1) hφ) ha, ha_lt⟩
  rw [cubicPoly_eq_R0_mul_aPoly_add_bPoly] at hroot
  rw [R0Curve_def, eq_div_iff (by linarith)]
  exact ⟨⟨ha, ha_lt⟩, by linarith⟩

/-- On `[0, aMax p)`, `cubicPoly p a = 0 ↔ R₀ p = R0Curve p a`. -/
theorem cubicPoly_eq_zero_iff_R0Curve {p : RelapseParams} (hφ : 0 < Rphi p) (hμ : Rmu p ∈ Ioo 0 1)
    {a : ℝ} (ha : a ∈ Ico 0 (aMax p)) :
    cubicPoly p a = 0 ↔ R0 p = R0Curve p a := by
  have hneg : (aPoly p).eval a < 0 := aPoly_neg_of_mem_Ioo hφ hμ
    ⟨lt_of_lt_of_le (div_neg_of_neg_of_pos (neg_neg_of_pos hμ.1) hφ) ha.1, ha.2⟩
  rw [cubicPoly_eq_R0_mul_aPoly_add_bPoly, R0Curve_def, eq_div_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-- Quartic Wronskian polynomial `W(a) = b'(a) a(a) - b(a) a'(a)`. -/
def wronskianPoly (p : RelapseParams) : ℝ[X] :=
  (bPoly p).derivative * aPoly p - bPoly p * (aPoly p).derivative

theorem wronskianPoly_def (p : RelapseParams) :
    wronskianPoly p = (bPoly p).derivative * aPoly p - bPoly p * (aPoly p).derivative := rfl

private lemma aPoly_derivative_eq (p : RelapseParams) :
    (aPoly p).derivative =
      C (3 * Rphi p ^ 2) * X ^ 2 + C (2 * Rphi p * (1 - Rphi p + Rmu p)) * X +
        C (Rmu p * (1 - 2 * Rphi p)) := by
  rw [aPoly_expanded]
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_pow, Nat.cast_ofNat, derivative_X, mul_one, add_zero]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

private lemma bPoly_derivative_eq (p : RelapseParams) :
    (bPoly p).derivative =
      C (2 * Rmu p * Rphi p * (Rphi p + p.ν * (1 - Rmu p))) * X +
        C (Rmu p * (Rphi p * Rmu p + Rphi p + p.ν * (1 - Rmu p))) := by
  rw [bPoly_expanded]
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_pow, Nat.cast_ofNat, derivative_X, mul_one, add_zero]
  simp only [map_add, map_sub, map_mul, map_ofNat]
  ring

@[simp, grind =]
theorem wronskianPoly_eval (p : RelapseParams) (a : ℝ) :
    (wronskianPoly p).eval a =
      (2 * Rmu p * Rphi p * (Rphi p + p.ν * (1 - Rmu p)) * a +
          Rmu p * (Rphi p * Rmu p + Rphi p + p.ν * (1 - Rmu p))) *
        (aPoly p).eval a -
      (bPoly p).eval a *
        (3 * Rphi p ^ 2 * a ^ 2 + 2 * Rphi p * (1 - Rphi p + Rmu p) * a +
          Rmu p * (1 - 2 * Rphi p)) := by
  rw [wronskianPoly_def, eval_sub, eval_mul, eval_mul, bPoly_derivative_eq, aPoly_derivative_eq]
  simp

/-- Derivative formula `HasDerivAt (R0Curve p) (-W(a) / a(a)²) a`
wherever `(aPoly p).eval a ≠ 0`. -/
theorem hasDerivAt_R0Curve {p : RelapseParams} {a : ℝ} (ha : (aPoly p).eval a ≠ 0) :
    HasDerivAt (R0Curve p) (-(wronskianPoly p).eval a / ((aPoly p).eval a) ^ 2) a := by
  have hb : HasDerivAt (fun x ↦ (bPoly p).eval x) ((bPoly p).derivative.eval a) a :=
    (bPoly p).hasDerivAt a
  have ha' : HasDerivAt (fun x ↦ -(aPoly p).eval x) (-((aPoly p).derivative.eval a)) a :=
    ((aPoly p).hasDerivAt a).neg
  refine (hb.div ha' (neg_ne_zero.mpr ha)).congr_deriv ?_
  rw [wronskianPoly_def]
  simp only [eval_sub, eval_mul]
  ring

private lemma wronskianPoly_natDegree_and_coeff_four (p : RelapseParams) :
    (wronskianPoly p).natDegree ≤ 4 ∧
      (wronskianPoly p).coeff 4 = -Rmu p * Rphi p ^ 3 * (Rphi p + p.ν * (1 - Rmu p)) := by
  have ha0 : (aPoly p).natDegree ≤ 3 := by rw [aPoly_expanded]; compute_degree!
  have hb0 : (bPoly p).natDegree ≤ 2 := by rw [bPoly_expanded]; compute_degree!
  have hda0 : (aPoly p).derivative.natDegree ≤ 2 := by
    rw [aPoly_derivative_eq]; compute_degree!
  have hdb0 : (bPoly p).derivative.natDegree ≤ 1 := by
    rw [bPoly_derivative_eq]; compute_degree!
  have hdeg : (wronskianPoly p).natDegree ≤ 4 := by
    rw [wronskianPoly_def]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
      (natDegree_mul_le.trans (by omega)))
  have ha3 : (aPoly p).coeff 3 = Rphi p ^ 2 := by
    rw [aPoly_expanded]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hb2 : (bPoly p).coeff 2 = Rmu p * Rphi p * (Rphi p + p.ν * (1 - Rmu p)) := by
    rw [bPoly_expanded]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hda2 : (aPoly p).derivative.coeff 2 = 3 * Rphi p ^ 2 := by
    rw [aPoly_derivative_eq]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hdb1 : (bPoly p).derivative.coeff 1 =
      2 * (Rmu p * Rphi p * (Rphi p + p.ν * (1 - Rmu p))) := by
    rw [bPoly_derivative_eq]
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    norm_num
    ring
  have ht1 : ((bPoly p).derivative * aPoly p).coeff 4 =
      (bPoly p).derivative.coeff 1 * (aPoly p).coeff 3 := by
    rw [coeff_mul, Finset.sum_eq_single (1, 3)]
    · intro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      by_cases hi : 1 < i
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdb0 hi), zero_mul]
      · have hj : 3 < j := by by_contra hjle; apply hne; ext <;> dsimp <;> omega
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha0 hj), mul_zero]
    · simp
  have ht2 : (bPoly p * (aPoly p).derivative).coeff 4 =
      (bPoly p).coeff 2 * (aPoly p).derivative.coeff 2 := by
    rw [coeff_mul, Finset.sum_eq_single (2, 2)]
    · intro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      by_cases hi : 2 < i
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hb0 hi), zero_mul]
      · have hj : 2 < j := by by_contra hjle; apply hne; ext <;> dsimp <;> omega
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hda0 hj), mul_zero]
    · simp
  refine ⟨hdeg, ?_⟩
  rw [wronskianPoly_def, coeff_sub, ht1, ht2, hdb1, ha3, hb2, hda2]
  ring

private lemma wronskianPoly_natDegree_and_leadingCoeff {p : RelapseParams} (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 ≤ p.ν) :
    wronskianPoly p ≠ 0 ∧ (wronskianPoly p).natDegree = 4 ∧
      (wronskianPoly p).leadingCoeff < 0 := by
  obtain ⟨hdeg_le, hc4_eq⟩ := wronskianPoly_natDegree_and_coeff_four p
  have hc4 : (wronskianPoly p).coeff 4 < 0 := by
    rw [hc4_eq]
    have h1 : 0 ≤ p.ν * (1 - Rmu p) := mul_nonneg hν (sub_nonneg.mpr hμ.2.le)
    have h2 : 0 < Rphi p + p.ν * (1 - Rmu p) := by linarith
    have hpos : 0 < Rmu p * Rphi p ^ 3 * (Rphi p + p.ν * (1 - Rmu p)) :=
      mul_pos (mul_pos hμ.1 (pow_pos hφ 3)) h2
    linarith
  have hne : wronskianPoly p ≠ 0 := fun h0 ↦ by simp [h0] at hc4
  have hdeg : (wronskianPoly p).natDegree = 4 :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero hc4.ne)
  exact ⟨hne, hdeg, by rwa [leadingCoeff, hdeg]⟩

private lemma exists_lt_wronskianPoly_neg {p : RelapseParams} (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 ≤ p.ν) (M : ℝ) :
    ∃ a < M, (wronskianPoly p).eval a < 0 := by
  obtain ⟨_, hdeg, hlc⟩ := wronskianPoly_natDegree_and_leadingCoeff hφ hμ hν
  let W := wronskianPoly p
  have hc4 : W.coeff 4 < 0 := by rwa [leadingCoeff, hdeg] at hlc
  let B : ℝ := |W.coeff 3| + |W.coeff 2| + |W.coeff 1| + |W.coeff 0|
  let a : ℝ := min (M - 1) (-(1 + B / (-W.coeff 4)))
  have ha_lt_M : a < M := (min_le_left _ _).trans_lt (by linarith)
  have hmin_r : a ≤ -(1 + B / (-W.coeff 4)) := min_le_right _ _
  have ha_le_neg1 : a ≤ -1 := by
    have h1 : 0 ≤ B / (-W.coeff 4) := div_nonneg (by positivity) (by linarith)
    linarith
  have hneg_a : 1 ≤ -a := by linarith
  have ha_bound : B / (-W.coeff 4) < -a := by linarith
  have heval : W.eval a = W.coeff 4 * a ^ 4 + W.coeff 3 * a ^ 3 + W.coeff 2 * a ^ 2 +
      W.coeff 1 * a + W.coeff 0 := by
    rw [eval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have hrem_le : |W.coeff 3 * a ^ 3 + W.coeff 2 * a ^ 2 + W.coeff 1 * a + W.coeff 0| ≤
      B * (-a) ^ 3 := by
    have ha1 : |a| = -a := abs_of_nonpos (by linarith)
    have h3 : |W.coeff 3 * a ^ 3| = |W.coeff 3| * (-a) ^ 3 := by rw [abs_mul, abs_pow, ha1]
    have h2 : |W.coeff 2 * a ^ 2| ≤ |W.coeff 2| * (-a) ^ 3 := by
      rw [abs_mul, abs_pow, ha1]; exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    have h1 : |W.coeff 1 * a| ≤ |W.coeff 1| * (-a) ^ 3 := by
      rw [abs_mul, ha1]; exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    have h0 : |W.coeff 0| ≤ |W.coeff 0| * (-a) ^ 3 :=
      le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
    have ht := abs_add_le (W.coeff 3 * a ^ 3 + W.coeff 2 * a ^ 2 + W.coeff 1 * a) (W.coeff 0)
    have ht2 := abs_add_le (W.coeff 3 * a ^ 3 + W.coeff 2 * a ^ 2) (W.coeff 1 * a)
    have ht3 := abs_add_le (W.coeff 3 * a ^ 3) (W.coeff 2 * a ^ 2)
    dsimp [B]; linarith
  have hdom : B * (-a) ^ 3 < (-W.coeff 4) * a ^ 4 := by
    have hB : B < (-a) * (-W.coeff 4) := (div_lt_iff₀ (by linarith)).mp ha_bound
    calc B * (-a) ^ 3 < ((-a) * (-W.coeff 4)) * (-a) ^ 3 :=
          mul_lt_mul_of_pos_right hB (by positivity)
      _ = (-W.coeff 4) * a ^ 4 := by ring
  refine ⟨a, ha_lt_M, ?_⟩
  rw [heval]
  linarith [(abs_le.mp hrem_le).2]

/-- `wronskianPoly p` admits at least two negative roots `r₁ < aMin p < r₂ < -R_μ / R_φ < 0`
when `0 < R_φ`, `R_μ ∈ (0, 1)`, and `0 < ν`. -/
theorem wronskianPoly_exists_two_neg_roots {p : RelapseParams} (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 < p.ν) :
    ∃ r₁ r₂, r₁ < aMin p ∧ aMin p < r₂ ∧ r₂ < -Rmu p / Rphi p ∧
      (wronskianPoly p).eval r₁ = 0 ∧ (wronskianPoly p).eval r₂ = 0 := by
  have hmin := aMin_mem_Ioo hφ hμ
  have hμ_pos : 0 < Rmu p := hμ.1
  have hΔ : 0 < (Rphi p - 1) ^ 2 + 4 * Rphi p * Rmu p := by positivity
  have hq_min : (qPoly p).eval (aMin p) = 0 := by
    rw [qPoly_eval_factor hφ hμ.1, sub_self, mul_zero, zero_mul]
  have ha_min : (aPoly p).eval (aMin p) = 0 := by rw [aPoly_eval, hq_min, mul_zero]
  have ha_der_eq : ∀ r, (qPoly p).eval r = 0 →
      (aPoly p).derivative.eval r = -(Rphi p * r + Rmu p) * (-2 * Rphi p * r + (Rphi p - 1)) := by
    intro r hqr
    rw [aPoly_def, derivative_mul, derivative_neg, derivative_add, derivative_mul, derivative_C,
      zero_mul, zero_add, derivative_X, mul_one, derivative_C, add_zero]
    have hdq : (qPoly p).derivative = C (-2 * Rphi p) * X + C (Rphi p - 1) := by
      rw [qPoly_def]
      simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_pow, Nat.cast_ofNat, derivative_X, mul_one, add_zero]
      simp only [map_mul, map_neg, map_ofNat]
      ring
    simp only [eval_add, eval_mul, eval_neg, eval_C, eval_X, hqr, hdq]
    ring
  have hW_min : 0 < (wronskianPoly p).eval (aMin p) := by
    rw [wronskianPoly_def, eval_sub, eval_mul, eval_mul, ha_min, mul_zero, zero_sub]
    have hda : 0 < (aPoly p).derivative.eval (aMin p) := by
      rw [ha_der_eq (aMin p) hq_min]
      have hlin : Rphi p * aMin p + Rmu p < 0 := by
        have hm := mul_lt_mul_of_pos_left hmin.2 hφ
        rw [mul_div_cancel₀ _ hφ.ne'] at hm
        linarith
      have hdq : -2 * Rphi p * aMin p + (Rphi p - 1) =
          Real.sqrt ((Rphi p - 1) ^ 2 + 4 * Rphi p * Rmu p) := by
        rw [aMin_def]; field_simp [hφ.ne']; ring
      rw [hdq]
      exact mul_pos (neg_pos.mpr hlin) (Real.sqrt_pos.mpr hΔ)
    have hb : (bPoly p).eval (aMin p) < 0 := by
      rw [bPoly_eval]
      have h1 : 0 < Rphi p * aMin p + 1 := by
        have hm := mul_lt_mul_of_pos_left hmin.1 hφ
        rw [mul_neg, mul_inv_cancel₀ hφ.ne'] at hm
        linarith
      have h2 : Rphi p * aMin p + Rmu p + p.ν * (1 - Rmu p) * aMin p < 0 := by
        have hlin : Rphi p * aMin p + Rmu p < 0 := by
          have hm := mul_lt_mul_of_pos_left hmin.2 hφ
          rw [mul_div_cancel₀ _ hφ.ne'] at hm
          linarith
        have ha_neg : aMin p < 0 :=
          lt_trans hmin.2 (div_neg_of_neg_of_pos (neg_neg_of_pos hμ.1) hφ)
        have hterm : p.ν * (1 - Rmu p) * aMin p ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hν.le (sub_nonneg.mpr hμ.2.le)) ha_neg.le
        linarith
      exact mul_neg_of_pos_of_neg (mul_pos hμ.1 h1) h2
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hb hda)
  set x₀ := -Rmu p / Rphi p
  have hx0_zero : Rphi p * x₀ + Rmu p = 0 := by dsimp [x₀]; field_simp [hφ.ne']; ring
  have ha_x0 : (aPoly p).eval x₀ = 0 := by rw [aPoly_eval, hx0_zero, neg_zero, zero_mul]
  have hW_x0 : (wronskianPoly p).eval x₀ < 0 := by
    rw [wronskianPoly_def, eval_sub, eval_mul, eval_mul, ha_x0, mul_zero, zero_sub]
    have hq_x0 : 0 < (qPoly p).eval x₀ := by
      rw [qPoly_eval_factor hφ hμ.1]
      have hmax : x₀ < aMax p :=
        lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hμ.1) hφ) (aMax_mem_Ioo hφ hμ).1
      exact mul_pos (mul_pos hφ (sub_pos.mpr hmin.2)) (sub_pos.mpr hmax)
    have hda : (aPoly p).derivative.eval x₀ < 0 := by
      rw [aPoly_def, derivative_mul, derivative_neg, derivative_add, derivative_mul, derivative_C,
        zero_mul, zero_add, derivative_X, mul_one, derivative_C, add_zero]
      simp only [eval_add, eval_mul, eval_neg, eval_C, eval_X, hx0_zero, neg_zero, zero_mul,
        add_zero]
      have : 0 < Rphi p * (qPoly p).eval x₀ := mul_pos hφ hq_x0
      linarith
    have hb : (bPoly p).eval x₀ < 0 := by
      rw [bPoly_eval, hx0_zero, zero_add]
      have h1 : 0 < Rphi p * x₀ + 1 := by
        have : Rphi p * x₀ = -Rmu p := by dsimp [x₀]; field_simp [hφ.ne']
        linarith [hμ.2]
      have hx0_neg : x₀ < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hμ.1) hφ
      have h2 : p.ν * (1 - Rmu p) * x₀ < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hν (sub_pos.mpr hμ.2)) hx0_neg
      exact mul_neg_of_pos_of_neg (mul_pos hμ.1 h1) h2
    exact neg_neg_of_pos (mul_pos_of_neg_of_neg hb hda)
  obtain ⟨aL, haL_lt, hW_aL⟩ := exists_lt_wronskianPoly_neg hφ hμ hν.le (aMin p)
  obtain ⟨r₁, hr₁, hr₁_root⟩ :=
    intermediate_value_Ioo haL_lt.le (wronskianPoly p).continuousOn ⟨hW_aL, hW_min⟩
  obtain ⟨r₂, hr₂, hr₂_root⟩ :=
    intermediate_value_Ioo' hmin.2.le (wronskianPoly p).continuousOn ⟨hW_x0, hW_min⟩
  exact ⟨r₁, r₂, hr₁.2, hr₂.1, hr₂.2, hr₁_root, hr₂_root⟩

/-- Since `wronskianPoly p` has degree `4` and at least two negative roots, it has at most two
nonnegative roots (counted with multiplicity), hence at most two critical points in `[0, aMax p)`.
-/
theorem wronskianPoly_countP_nonneg_le_two {p : RelapseParams} (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 < p.ν) :
    (wronskianPoly p).roots.countP (0 ≤ ·) ≤ 2 := by
  obtain ⟨r₁, r₂, hr₁_lt, hr₂_gt, hr₂_lt, hWr₁, hWr₂⟩ :=
    wronskianPoly_exists_two_neg_roots hφ hμ hν
  have hr₁₂ : r₁ < r₂ := lt_trans hr₁_lt hr₂_gt
  have hr₂0 : r₂ < 0 := lt_trans hr₂_lt (div_neg_of_neg_of_pos (neg_neg_of_pos hμ.1) hφ)
  have hne : wronskianPoly p ≠ 0 := (wronskianPoly_natDegree_and_leadingCoeff hφ hμ hν.le).1
  have hdeg : (wronskianPoly p).natDegree = 4 :=
    (wronskianPoly_natDegree_and_leadingCoeff hφ hμ hν.le).2.1
  let S : Finset ℝ := {r₁, r₂}
  have hr₁_ne : r₁ ∉ ({r₂} : Finset ℝ) := by simp [hr₁₂.ne]
  have hS_le : S.val ≤ (wronskianPoly p).roots := by
    rw [← Multiset.prod_X_sub_C_dvd_iff_le_roots hne, ← Finset.prod_eq_multiset_prod]
    refine Finset.prod_dvd_of_coprime
      (fun x _ y _ hxy ↦ pairwise_coprime_X_sub_C Function.injective_id hxy) fun x hx ↦ ?_
    rw [dvd_iff_isRoot, IsRoot]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp hS_le
  have hcard := (card_roots' (wronskianPoly p)).trans_eq hdeg
  rw [hrest, Multiset.card_add] at hcard
  have hS_card : S.val.card = 2 := by
    simp only [S]
    rw [Finset.insert_val_of_notMem hr₁_ne, Finset.singleton_val, Multiset.card_cons,
      Multiset.card_singleton]
  have hS_cnt : S.val.countP (0 ≤ ·) = 0 := by
    rw [Multiset.countP_eq_zero]
    intro x hx
    simp only [S, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> linarith
  rw [hrest, Multiset.countP_add, hS_cnt, zero_add]
  exact (Multiset.countP_le_card (0 ≤ ·) rest).trans (by omega)

private lemma wronskianPoly_factor_of_two_pos_roots {p : RelapseParams} (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 < p.ν) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂)
    (hW1 : (wronskianPoly p).eval a₁ = 0) (hW2 : (wronskianPoly p).eval a₂ = 0) :
    ∃ r₁ r₂, r₁ < r₂ ∧ r₂ < 0 ∧
      ∀ x : ℝ, (wronskianPoly p).eval x =
        (wronskianPoly p).leadingCoeff * (x - r₁) * (x - r₂) * (x - a₁) * (x - a₂) := by
  obtain ⟨r₁, r₂, hr₁_lt, hr₂_gt, hr₂_lt, hWr₁, hWr₂⟩ :=
    wronskianPoly_exists_two_neg_roots hφ hμ hν
  have hr₁₂ : r₁ < r₂ := lt_trans hr₁_lt hr₂_gt
  have hr₂0 : r₂ < 0 := lt_trans hr₂_lt (div_neg_of_neg_of_pos (neg_neg_of_pos hμ.1) hφ)
  have hne : wronskianPoly p ≠ 0 := (wronskianPoly_natDegree_and_leadingCoeff hφ hμ hν.le).1
  have hdeg : (wronskianPoly p).natDegree = 4 :=
    (wronskianPoly_natDegree_and_leadingCoeff hφ hμ hν.le).2.1
  let S : Finset ℝ := {r₁, r₂, a₁, a₂}
  have hr₁_ne : r₁ ∉ ({r₂, a₁, a₂} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hr₁₂.ne, ?_, ?_⟩ <;> linarith
  have hr₂_ne : r₂ ∉ ({a₁, a₂} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩ <;> linarith
  have ha₁_ne : a₁ ∉ ({a₂} : Finset ℝ) := by simp [ha₁₂.ne]
  have hS_card : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem hr₁_ne, Finset.card_insert_of_notMem hr₂_ne,
      Finset.card_insert_of_notMem ha₁_ne, Finset.card_singleton]
  have hS_le : S.val ≤ (wronskianPoly p).roots := by
    rw [← Multiset.prod_X_sub_C_dvd_iff_le_roots hne, ← Finset.prod_eq_multiset_prod]
    refine Finset.prod_dvd_of_coprime
      (fun x _ y _ hxy ↦ pairwise_coprime_X_sub_C Function.injective_id hxy) fun x hx ↦ ?_
    rw [dvd_iff_isRoot]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard_eq : (wronskianPoly p).roots.card = 4 :=
    le_antisymm ((card_roots' _).trans_eq hdeg) (hS_card ▸ Multiset.card_le_card hS_le)
  have hroots_eq : (wronskianPoly p).roots = S.val :=
    Multiset.eq_of_le_of_card_le hS_le (by simp [hS_card, hcard_eq]) |>.symm
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (hcard_eq.trans hdeg.symm)
  rw [hroots_eq, ← Finset.prod_eq_multiset_prod] at hsplit
  refine ⟨r₁, r₂, hr₁₂, hr₂0, fun x ↦ ?_⟩
  have hev := congrArg (fun q : ℝ[X] ↦ q.eval x) hsplit
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] at hev
  dsimp only [S] at hev
  rw [Finset.prod_insert hr₁_ne, Finset.prod_insert hr₂_ne, Finset.prod_insert ha₁_ne,
    Finset.prod_singleton] at hev
  rw [← hev]
  ring

/-- Predicate for the 2-critical-point positive-branch fold regime
`0 < a₁ < a₂ < aMax p` with `(wronskianPoly p).eval a₁ = 0` and `(wronskianPoly p).eval a₂ = 0`. -/
def IsForwardBackwardThresholds (p : RelapseParams) (a₁ a₂ : ℝ) : Prop :=
  0 < a₁ ∧ a₁ < a₂ ∧ a₂ < aMax p ∧
    (wronskianPoly p).eval a₁ = 0 ∧ (wronskianPoly p).eval a₂ = 0

theorem isForwardBackwardThresholds_def (p : RelapseParams) (a₁ a₂ : ℝ) :
    IsForwardBackwardThresholds p a₁ a₂ =
      (0 < a₁ ∧ a₁ < a₂ ∧ a₂ < aMax p ∧
        (wronskianPoly p).eval a₁ = 0 ∧ (wronskianPoly p).eval a₂ = 0) := rfl

@[simp, grind =]
theorem isForwardBackwardThresholds_iff (p : RelapseParams) (a₁ a₂ : ℝ) :
    IsForwardBackwardThresholds p a₁ a₂ ↔
      0 < a₁ ∧ a₁ < a₂ ∧ a₂ < aMax p ∧
        (wronskianPoly p).eval a₁ = 0 ∧ (wronskianPoly p).eval a₂ = 0 := Iff.rfl

/-- Under `IsForwardBackwardThresholds`, `wronskianPoly` has negative sign on `[0, a₁)` and
`(a₂, aMax p)`, positive sign on `(a₁, a₂)`, and no other roots on `[0, aMax p)`. -/
theorem wronskianPoly_signs_of_thresholds {p : RelapseParams} (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 < p.ν) {a₁ a₂ : ℝ}
    (hfb : IsForwardBackwardThresholds p a₁ a₂) :
    (∀ x ∈ Ico 0 a₁, (wronskianPoly p).eval x < 0) ∧
    (∀ x ∈ Ioo a₁ a₂, 0 < (wronskianPoly p).eval x) ∧
    (∀ x ∈ Ioo a₂ (aMax p), (wronskianPoly p).eval x < 0) ∧
    (∀ x ∈ Ico 0 (aMax p), (wronskianPoly p).eval x = 0 → x = a₁ ∨ x = a₂) := by
  obtain ⟨ha₁, ha₁₂, _, hW1, hW2⟩ := hfb
  obtain ⟨r₁, r₂, _, hr₂0, hfac⟩ :=
    wronskianPoly_factor_of_two_pos_roots hφ hμ hν ha₁ ha₁₂ hW1 hW2
  have hlc : (wronskianPoly p).leadingCoeff < 0 :=
    (wronskianPoly_natDegree_and_leadingCoeff hφ hμ hν.le).2.2
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx hWx ↦ ?_⟩
  · rw [hfac x]
    have hpos : 0 < (x - r₁) * (x - r₂) * ((x - a₁) * (x - a₂)) :=
      mul_pos (mul_pos (by linarith [hx.1]) (by linarith [hx.1]))
        (mul_pos_of_neg_of_neg (sub_neg.mpr hx.2) (by linarith [hx.2]))
    nlinarith
  · rw [hfac x]
    have hneg : (x - r₁) * (x - r₂) * (x - a₁) * (x - a₂) < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos (mul_pos (by linarith [hx.1]) (by linarith [hx.1])) (sub_pos.mpr hx.1))
        (sub_neg.mpr hx.2)
    nlinarith
  · rw [hfac x]
    have hpos : 0 < (x - r₁) * (x - r₂) * (x - a₁) * (x - a₂) :=
      mul_pos (mul_pos (mul_pos (by linarith [hx.1]) (by linarith [hx.1])) (by linarith [hx.1]))
        (sub_pos.mpr hx.1)
    nlinarith
  · rw [hfac x] at hWx
    rcases mul_eq_zero.mp hWx with h1 | h4
    · rcases mul_eq_zero.mp h1 with h2 | h3
      · rcases mul_eq_zero.mp h2 with h3' | hr2
        · rcases mul_eq_zero.mp h3' with h0 | hr1
          · exact absurd h0 hlc.ne
          · linarith [hx.1]
        · linarith [hx.1]
      · exact Or.inl (sub_eq_zero.mp h3)
    · exact Or.inr (sub_eq_zero.mp h4)

/-- Continuity of `R0Curve p` on any subset of `[0, aMax p)`. -/
theorem continuousOn_R0Curve {p : RelapseParams} (hφ : 0 < Rphi p) (hμ : Rmu p ∈ Ioo 0 1)
    {s : Set ℝ} (hs : s ⊆ Ico 0 (aMax p)) : ContinuousOn (R0Curve p) s := by
  have hfun : R0Curve p = fun a ↦ (bPoly p).eval a / (-(aPoly p).eval a) :=
    funext fun a ↦ R0Curve_def p a
  rw [hfun]
  refine ContinuousOn.div (bPoly p).continuousOn (aPoly p).continuousOn.neg fun a ha ↦ ?_
  have ha_mem := hs ha
  have ha_neg : (aPoly p).eval a < 0 := aPoly_neg_of_mem_Ioo hφ hμ
    ⟨lt_of_lt_of_le (div_neg_of_neg_of_pos (neg_neg_of_pos hμ.1) hφ) ha_mem.1, ha_mem.2⟩
  linarith

/-- Under `IsForwardBackwardThresholds p a₁ a₂`, `R0Curve p` is strictly increasing on `[0, a₁]`. -/
theorem strictMonoOn_R0Curve_Icc_zero {p : RelapseParams} (hφ : 0 < Rphi p) (hμ : Rmu p ∈ Ioo 0 1)
    (hν : 0 < p.ν) {a₁ a₂ : ℝ} (hfb : IsForwardBackwardThresholds p a₁ a₂) :
    StrictMonoOn (R0Curve p) (Icc 0 a₁) := by
  have hW := (wronskianPoly_signs_of_thresholds hφ hμ hν hfb).1
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 a₁)
    (continuousOn_R0Curve hφ hμ fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 (hfb.2.1.trans hfb.2.2.1)⟩)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have ha_neg : (aPoly p).eval x < 0 := aPoly_neg_of_mem_Ioo hφ hμ
    ⟨lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hμ.1) hφ) hx.1,
      hx.2.trans (hfb.2.1.trans hfb.2.2.1)⟩
  rw [(hasDerivAt_R0Curve ha_neg.ne).deriv]
  exact div_pos (neg_pos.mpr (hW x ⟨hx.1.le, hx.2⟩)) (sq_pos_of_ne_zero ha_neg.ne)

/-- Under `IsForwardBackwardThresholds p a₁ a₂`, `R0Curve p` is strictly decreasing
on `[a₁, a₂]`. -/
theorem strictAntiOn_R0Curve_Icc {p : RelapseParams} (hφ : 0 < Rphi p) (hμ : Rmu p ∈ Ioo 0 1)
    (hν : 0 < p.ν) {a₁ a₂ : ℝ} (hfb : IsForwardBackwardThresholds p a₁ a₂) :
    StrictAntiOn (R0Curve p) (Icc a₁ a₂) := by
  have hW := (wronskianPoly_signs_of_thresholds hφ hμ hν hfb).2.1
  refine strictAntiOn_of_deriv_neg (convex_Icc a₁ a₂)
    (continuousOn_R0Curve hφ hμ fun x hx ↦
      ⟨hfb.1.le.trans hx.1, hx.2.trans_lt hfb.2.2.1⟩)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have ha_neg : (aPoly p).eval x < 0 := aPoly_neg_of_mem_Ioo hφ hμ
    ⟨lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hμ.1) hφ) (hfb.1.trans hx.1),
      hx.2.trans hfb.2.2.1⟩
  rw [(hasDerivAt_R0Curve ha_neg.ne).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (hW x hx)) (sq_pos_of_ne_zero ha_neg.ne)

/-- Under `IsForwardBackwardThresholds p a₁ a₂`, `R0Curve p` is strictly increasing on
`[a₂, aMax p)`. -/
theorem strictMonoOn_R0Curve_Ico {p : RelapseParams} (hφ : 0 < Rphi p) (hμ : Rmu p ∈ Ioo 0 1)
    (hν : 0 < p.ν) {a₁ a₂ : ℝ} (hfb : IsForwardBackwardThresholds p a₁ a₂) :
    StrictMonoOn (R0Curve p) (Ico a₂ (aMax p)) := by
  have hW := (wronskianPoly_signs_of_thresholds hφ hμ hν hfb).2.2.1
  refine strictMonoOn_of_deriv_pos (convex_Ico a₂ (aMax p))
    (continuousOn_R0Curve hφ hμ fun x hx ↦ ⟨(hfb.1.trans hfb.2.1).le.trans hx.1, hx.2⟩)
    fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have ha_neg : (aPoly p).eval x < 0 := aPoly_neg_of_mem_Ioo hφ hμ
    ⟨lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hμ.1) hφ)
      ((hfb.1.trans hfb.2.1).trans hx.1), hx.2⟩
  rw [(hasDerivAt_R0Curve ha_neg.ne).deriv]
  exact div_pos (neg_pos.mpr (hW x hx)) (sq_pos_of_ne_zero ha_neg.ne)

private lemma paperFig2_ratios (κ : ℝ) :
    Rmu (paperFig2Params κ) = 1 / 19 ∧ Rphi (paperFig2Params κ) = 88 / 57 ∧
      R0 (paperFig2Params κ) = 60 / 19 * κ ∧ (paperFig2Params κ).ν = 4 / 5 := by
  simp only [Rmu_def, Rphi_def, R0_def, paperFig2Params_def]
  exact ⟨by norm_num, by norm_num, by ring, trivial⟩

private lemma paperFig2_neg_aPoly_mono {κ x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 8) :
    -(aPoly (paperFig2Params κ)).eval x ≤ -(aPoly (paperFig2Params κ)).eval y := by
  obtain ⟨hRμ, hRφ, _, _⟩ := paperFig2_ratios κ
  rw [aPoly_eval, aPoly_eval, qPoly_eval, qPoly_eval, hRμ, hRφ]
  have hq_pos : 0 < 88 / 57 * x + 1 / 19 - 88 / 57 * x ^ 2 - x := by nlinarith
  have hq_le : 88 / 57 * x + 1 / 19 - 88 / 57 * x ^ 2 - x ≤
      88 / 57 * y + 1 / 19 - 88 / 57 * y ^ 2 - y := by
    have hdiff : (88 / 57 * y + 1 / 19 - 88 / 57 * y ^ 2 - y) -
        (88 / 57 * x + 1 / 19 - 88 / 57 * x ^ 2 - x) =
        (y - x) * (31 / 57 - 88 / 57 * (x + y)) := by ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 31 / 57 - 88 / 57 * (x + y) by linarith)]
  have hlin_pos : 0 < 88 / 57 * x + 1 / 19 := by linarith
  have hlin_le : 88 / 57 * x + 1 / 19 ≤ 88 / 57 * y + 1 / 19 := by linarith
  nlinarith

/-- Instantiation of `IsForwardBackwardThresholds` on `paperFig2Params κ`, locating the fold
points `a₁ ∈ (1/88, 1/85)` and `a₂ ∈ (1/10, 1/8)` and establishing
`12/19 < R_c < R0Curve (1/10) < 9333/9500 < 1 < 963/950 < R_0^* < 20/19`. -/
theorem paperFig2_thresholds (κ : ℝ) :
    ∃ a₁ ∈ Ioo (1 / 88) (1 / 85), ∃ a₂ ∈ Ioo (1 / 10) (1 / 8),
      IsForwardBackwardThresholds (paperFig2Params κ) a₁ a₂ ∧
        12 / 19 < R0Curve (paperFig2Params κ) a₂ ∧
        R0Curve (paperFig2Params κ) a₂ < 9333 / 9500 ∧
        R0Curve (paperFig2Params κ) a₂ < 1 ∧
        963 / 950 < R0Curve (paperFig2Params κ) a₁ ∧
        R0Curve (paperFig2Params κ) a₁ < 20 / 19 := by
  set p := paperFig2Params κ
  obtain ⟨hRμ, hRφ, _, hν⟩ := paperFig2_ratios κ
  have hφ_pos : 0 < Rphi p := by rw [hRφ]; norm_num
  have hμ_mem : Rmu p ∈ Ioo 0 1 := by rw [hRμ]; norm_num
  have hν_pos : 0 < p.ν := by rw [hν]; norm_num
  have hW_88 : (wronskianPoly p).eval (1 / 88) < 0 := by
    rw [wronskianPoly_eval, aPoly_eval, bPoly_eval, qPoly_eval, hRμ, hRφ, hν]; norm_num
  have hW_85 : 0 < (wronskianPoly p).eval (1 / 85) := by
    rw [wronskianPoly_eval, aPoly_eval, bPoly_eval, qPoly_eval, hRμ, hRφ, hν]; norm_num
  have hW_10 : 0 < (wronskianPoly p).eval (1 / 10) := by
    rw [wronskianPoly_eval, aPoly_eval, bPoly_eval, qPoly_eval, hRμ, hRφ, hν]; norm_num
  have hW_8 : (wronskianPoly p).eval (1 / 8) < 0 := by
    rw [wronskianPoly_eval, aPoly_eval, bPoly_eval, qPoly_eval, hRμ, hRφ, hν]; norm_num
  obtain ⟨a₁, ha₁, hWa₁⟩ := intermediate_value_Ioo (by norm_num : (1 / 88 : ℝ) ≤ 1 / 85)
    (wronskianPoly p).continuousOn ⟨hW_88, hW_85⟩
  obtain ⟨a₂, ha₂, hWa₂⟩ := intermediate_value_Ioo' (by norm_num : (1 / 10 : ℝ) ≤ 1 / 8)
    (wronskianPoly p).continuousOn ⟨hW_8, hW_10⟩
  have h8_lt_max : (1 / 8 : ℝ) < aMax p := by
    have hq8 : 0 < (qPoly p).eval (1 / 8) := by rw [qPoly_eval, hRμ, hRφ]; norm_num
    rw [qPoly_eval_factor hφ_pos hμ_mem.1] at hq8
    have hmin_neg : aMin p < 0 :=
      lt_trans (aMin_mem_Ioo hφ_pos hμ_mem).2
        (div_neg_of_neg_of_pos (neg_neg_of_pos hμ_mem.1) hφ_pos)
    nlinarith [mul_pos hφ_pos (show (0 : ℝ) < 1 / 8 - aMin p by linarith)]
  have hfb : IsForwardBackwardThresholds p a₁ a₂ :=
    ⟨by linarith [ha₁.1], by linarith [ha₁.2, ha₂.1], lt_trans ha₂.2 h8_lt_max, hWa₁, hWa₂⟩
  have hR0_10 : R0Curve p (1 / 10) < 9333 / 9500 := by
    rw [R0Curve_def, aPoly_eval, bPoly_eval, qPoly_eval, hRμ, hRφ, hν]; norm_num
  have hRc_lt_10 : R0Curve p a₂ < R0Curve p (1 / 10) :=
    strictAntiOn_R0Curve_Icc hφ_pos hμ_mem hν_pos hfb
      ⟨by linarith [ha₁.2, ha₂.1], ha₂.1.le⟩ ⟨hfb.2.1.le, le_rfl⟩ ha₂.1
  have hRc_lt_9333 : R0Curve p a₂ < 9333 / 9500 := lt_trans hRc_lt_10 hR0_10
  have hRc_lt_one : R0Curve p a₂ < 1 := lt_trans hRc_lt_9333 (by norm_num)
  have h100_lt : (963 / 950 : ℝ) < R0Curve p (1 / 100) := by
    rw [R0Curve_def, aPoly_eval, bPoly_eval, qPoly_eval, hRμ, hRφ, hν]; norm_num
  have h100_lt_R0star : R0Curve p (1 / 100) < R0Curve p a₁ :=
    strictMonoOn_R0Curve_Icc_zero hφ_pos hμ_mem hν_pos hfb
      ⟨by norm_num, by linarith [ha₁.1]⟩ ⟨hfb.1.le, le_rfl⟩ (by linarith [ha₁.1])
  have ha₁_upper : R0Curve p a₁ < 20 / 19 := by
    have hb_le : (bPoly p).eval a₁ ≤ (bPoly p).eval (1 / 85) := by
      rw [bPoly_eval, bPoly_eval, hRμ, hRφ, hν]; nlinarith [ha₁.1, ha₁.2]
    have ha_pos88 : 0 < -(aPoly p).eval (1 / 88) := by
      rw [aPoly_eval, qPoly_eval, hRμ, hRφ]; norm_num
    have ha_ge := paperFig2_neg_aPoly_mono (κ := κ) (by norm_num) ha₁.1.le (by linarith [ha₁.2])
    have hb_pos85 := bPoly_pos_of_nonneg hφ_pos hμ_mem hν_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 85)
    have hdiv_le : R0Curve p a₁ ≤ (bPoly p).eval (1 / 85) / (-(aPoly p).eval (1 / 88)) := by
      rw [R0Curve_def]
      exact div_le_div₀ hb_pos85.le hb_le ha_pos88 ha_ge
    have hnum : (bPoly p).eval (1 / 85) / (-(aPoly p).eval (1 / 88)) < 20 / 19 := by
      rw [aPoly_eval, bPoly_eval, qPoly_eval, hRμ, hRφ, hν]; norm_num
    exact lt_of_le_of_lt hdiv_le hnum
  have ha₂_lower : (12 / 19 : ℝ) < R0Curve p a₂ := by
    have hb_ge : (bPoly p).eval (1 / 10) ≤ (bPoly p).eval a₂ := by
      rw [bPoly_eval, bPoly_eval, hRμ, hRφ, hν]; nlinarith [ha₂.1, ha₂.2]
    have ha_pos_a₂ : 0 < -(aPoly p).eval a₂ := by
      have ha_neg := aPoly_neg_of_mem_Ioo hφ_pos hμ_mem
        ⟨lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hμ_mem.1) hφ_pos)
          (hfb.1.trans hfb.2.1), hfb.2.2.1⟩
      linarith
    have ha_le := paperFig2_neg_aPoly_mono (κ := κ) (by linarith [ha₂.1]) ha₂.2.le le_rfl
    have hb_pos_a2 := bPoly_pos_of_nonneg hφ_pos hμ_mem hν_pos.le (by linarith [ha₂.1] : 0 ≤ a₂)
    have hdiv_ge : (bPoly p).eval (1 / 10) / (-(aPoly p).eval (1 / 8)) ≤ R0Curve p a₂ := by
      rw [R0Curve_def]
      exact div_le_div₀ hb_pos_a2.le hb_ge ha_pos_a₂ ha_le
    have hnum : (12 / 19 : ℝ) < (bPoly p).eval (1 / 10) / (-(aPoly p).eval (1 / 8)) := by
      rw [aPoly_eval, bPoly_eval, qPoly_eval, hRμ, hRφ, hν]; norm_num
    exact lt_of_lt_of_le hnum hdiv_ge
  exact ⟨a₁, ha₁, a₂, ha₂, hfb, ha₂_lower, hRc_lt_9333, hRc_lt_one,
    lt_trans h100_lt h100_lt_R0star, ha₁_upper⟩

end Papers.arxiv_2210_15481

end
