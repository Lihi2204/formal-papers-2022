module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. M. Alvarenga, E. Cavalcanti, C. A.
   Linhares, J. A. Lourenço, J. R. P. Mahon, F. Reis, "Instantons and transseries of the Mathieu
   potential deformed by a $\mathcal{PT}$-symmetry parameter", arXiv:2207.14407 (v2),
   https://arxiv.org/abs/2207.14407, DOI: https://doi.org/10.1007/s13538-024-01593-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14407.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tilted Deformed Washboard Potential and Josephson Junctions

Formalization of Section 7 of `arXiv:2207.14407v2` (*Instantons and transseries of the Mathieu
potential deformed by a $\mathcal{PT}$-symmetry parameter*).

## Main results

- **RSJ / Brownian particle parallel**: first and second derivatives of `washboardPotential`,
  period drop `2 * π * Vtilt`, equivalence `rsj_iff_brownian_washboard` between the RSJ ODE and
  the damped Brownian ODE, `washboardPotential_eq_deformedHermitianPotential`, and Josephson
  supercurrent relation `josephsonDelta_eq_abs`.
- **Three-regime trichotomy & barrier height**: characterization of `criticalDelta V₀ Vtilt` in
  `[0, 1)` and `(0, 1)`, strict descent in the barrierless (`|δ| > δc` or `2 * Vtilt > V₀`) and
  critical (`|δ| = δc`) regimes with vanishing barrier at criticality, and exact critical points,
  piecewise monotonicity, positive barrier height `washboardBarrierHeight`, and strict decrease
  with `|δ|` in the tunneling regime (`|δ| < δc`), plus Fig. 4a–4c and Eq. (25) witnesses.
- **Bounce action & stationary separation**: strict antitonicity of `bounceSingleActionOverHbar`
  and `bounceTotalActionOverHbar` in `|δ|`, first and second derivatives and strict concavity on
  `(0, ħβ)`, existence, uniqueness, and concrete witness of the stationary bounce separation
  maximizing the action, and counterexample `bounceTotalActionOverHbarLit_ne_repaired`.

## Source correspondence

Corresponds to Section 7 (`\label{sec:washboard}`, Eqs. `\label{eq:RSJ}`) of
`Text-Instanton.tex` (`arXiv:2207.14407v2`).
-/

public section

open scoped Real Topology

open Filter

namespace Papers.arxiv_2207_14407

private lemma hasDerivAt_const_mul_div (c d x : ℝ) :
    HasDerivAt (fun t ↦ c * t / d) (c / d) x :=
  (((hasDerivAt_id x).const_mul c).div_const d).congr_deriv (by ring)

private lemma one_sub_sq_nonneg {δ : ℝ} (hδ : |δ| ≤ 1) : 0 ≤ 1 - δ ^ 2 := by
  have h := abs_le.mp hδ; nlinarith

private lemma one_sub_sq_pos {δ : ℝ} (hδ : |δ| < 1) : 0 < 1 - δ ^ 2 := by
  have h := abs_lt.mp hδ; nlinarith

private lemma sqrt_one_sub_sq_pos {δ : ℝ} (hδ : |δ| < 1) : 0 < Real.sqrt (1 - δ ^ 2) :=
  Real.sqrt_pos.mpr (one_sub_sq_pos hδ)

/-! ### RSJ Model and Brownian Particle Parallel -/

/-- First derivative of the tilted $\delta$-deformed washboard potential. -/
theorem washboardPotential_hasDerivAt (δ V₀ Vtilt X₀ X : ℝ) (hX₀ : X₀ ≠ 0) :
    HasDerivAt (washboardPotential δ V₀ Vtilt X₀)
      ((Real.sqrt (1 - δ ^ 2) * V₀ * Real.pi / X₀) * Real.sin (2 * Real.pi * X / X₀) -
        Vtilt * (2 * Real.pi / X₀)) X := by
  rw [washboardPotential_def]
  have hlin := hasDerivAt_const_mul_div (2 * Real.pi) X₀ X
  have hcos := (hlin.cos.sub_const (1 / 2)).const_mul (-(Real.sqrt (1 - δ ^ 2) / 2) * V₀)
  refine (hcos.sub (hlin.const_mul Vtilt)).congr_deriv ?_
  field_simp [hX₀]

/-- Formula for `deriv (washboardPotential δ V₀ Vtilt X₀)` when `X₀ ≠ 0`. -/
theorem washboardPotential_deriv (δ V₀ Vtilt X₀ X : ℝ) (hX₀ : X₀ ≠ 0) :
    deriv (washboardPotential δ V₀ Vtilt X₀) X =
      (Real.sqrt (1 - δ ^ 2) * V₀ * Real.pi / X₀) * Real.sin (2 * Real.pi * X / X₀) -
        Vtilt * (2 * Real.pi / X₀) :=
  (washboardPotential_hasDerivAt δ V₀ Vtilt X₀ X hX₀).deriv

/-- Second derivative of the tilted $\delta$-deformed washboard potential. -/
theorem washboardPotential_hasDerivAt_deriv (δ V₀ Vtilt X₀ X : ℝ) (hX₀ : X₀ ≠ 0) :
    HasDerivAt (deriv (washboardPotential δ V₀ Vtilt X₀))
      ((Real.sqrt (1 - δ ^ 2) * V₀ * 2 * Real.pi ^ 2 / X₀ ^ 2) *
        Real.cos (2 * Real.pi * X / X₀)) X := by
  rw [show deriv (washboardPotential δ V₀ Vtilt X₀) = fun x ↦
      (Real.sqrt (1 - δ ^ 2) * V₀ * Real.pi / X₀) * Real.sin (2 * Real.pi * x / X₀) -
        Vtilt * (2 * Real.pi / X₀) from funext fun x ↦ washboardPotential_deriv _ _ _ _ x hX₀]
  have hlin := hasDerivAt_const_mul_div (2 * Real.pi) X₀ X
  refine ((hlin.sin.const_mul (Real.sqrt (1 - δ ^ 2) * V₀ * Real.pi / X₀)).sub_const
    (Vtilt * (2 * Real.pi / X₀))).congr_deriv ?_
  field_simp [hX₀]

/-- Over one spatial period `X₀ ≠ 0`, the tilted washboard potential drops by `2 * π * Vtilt`. -/
theorem washboardPotential_period_drop (δ V₀ Vtilt X₀ X : ℝ) (hX₀ : X₀ ≠ 0) :
    washboardPotential δ V₀ Vtilt X₀ X -
        washboardPotential δ V₀ Vtilt X₀ (X + X₀) =
      2 * Real.pi * Vtilt := by
  simp only [washboardPotential_apply]
  rw [show 2 * Real.pi * (X + X₀) / X₀ = 2 * Real.pi * X / X₀ + 2 * Real.pi by
    field_simp [hX₀], Real.cos_add_two_pi]; ring

/-- Relation expressing `washboardPotential` in terms of `deformedHermitianPotential` at
`x = π * X / X₀` plus a constant offset and linear tilt. -/
theorem washboardPotential_eq_deformedHermitianPotential (δ V₀ Vtilt X₀ X : ℝ) :
    washboardPotential δ V₀ Vtilt X₀ X =
      V₀ * deformedHermitianPotential δ (Real.pi * X / X₀) -
        (Real.sqrt (1 - δ ^ 2) / 4) * V₀ - 2 * Vtilt * (Real.pi * X / X₀) := by
  simp only [washboardPotential_apply, deformedHermitianPotential_apply]
  have hcos : Real.cos (2 * Real.pi * X / X₀) = 1 - 2 * Real.sin (Real.pi * X / X₀) ^ 2 := by
    rw [show 2 * Real.pi * X / X₀ = 2 * (Real.pi * X / X₀) by ring, Real.cos_two_mul']
    linear_combination Real.sin_sq_add_cos_sq (Real.pi * X / X₀)
  rw [hcos]; ring

/-- Exact equivalence between the resistively shunted Josephson junction (RSJ) ODE and the
damped Brownian particle equation in the tilted $\delta$-deformed washboard potential. -/
theorem rsj_iff_brownian_washboard
    (C R hPlanck eCharge V₀ X₀ Iext δ : ℝ) (X : ℝ → ℝ) (t : ℝ)
    (hC : C ≠ 0) (hR : R ≠ 0) (hX₀ : X₀ ≠ 0) (he : eCharge ≠ 0) :
    let φ₀ := hPlanck / (2 * eCharge)
    let ψ := fun s ↦ 2 * Real.pi * X s / X₀
    let M := C * (φ₀ / X₀) ^ 2
    let γ := (R * C)⁻¹
    let E_J := (V₀ / 2) * Real.sqrt (1 - δ ^ 2)
    let Vtilt := Iext * φ₀ / (2 * Real.pi)
    (C * (φ₀ / (2 * Real.pi)) ^ 2 * deriv (deriv ψ) t +
      R⁻¹ * (φ₀ / (2 * Real.pi)) ^ 2 * deriv ψ t +
      E_J * Real.sin (ψ t) - Iext * (φ₀ / (2 * Real.pi)) = 0) ↔
    (M * deriv (deriv X) t + M * γ * deriv X t +
      deriv (washboardPotential δ V₀ Vtilt X₀) (X t) = 0) := by
  intro φ₀ ψ M γ E_J Vtilt
  have hψfun : ψ = fun s ↦ (2 * Real.pi / X₀) * X s := by ext s; dsimp [ψ]; ring
  have hd1 : deriv ψ = fun s ↦ (2 * Real.pi / X₀) * deriv X s := by
    ext s; rw [hψfun, deriv_const_mul_field]
  have hd2 : deriv (deriv ψ) t = (2 * Real.pi / X₀) * deriv (deriv X) t := by
    rw [hd1, deriv_const_mul_field]
  have hscale :
      C * (φ₀ / (2 * Real.pi)) ^ 2 * deriv (deriv ψ) t +
          R⁻¹ * (φ₀ / (2 * Real.pi)) ^ 2 * deriv ψ t +
          E_J * Real.sin (ψ t) - Iext * (φ₀ / (2 * Real.pi)) =
        (X₀ / (2 * Real.pi)) * (M * deriv (deriv X) t + M * γ * deriv X t +
          deriv (washboardPotential δ V₀ Vtilt X₀) (X t)) := by
    rw [hd2, hd1, washboardPotential_deriv δ V₀ Vtilt X₀ (X t) hX₀]
    dsimp [φ₀, ψ, M, γ, E_J, Vtilt]; field_simp [hC, hR, hX₀, he, Real.pi_ne_zero]; ring
  rw [hscale, mul_eq_zero]
  simp [div_ne_zero hX₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- Relating the deformation parameter magnitude `|δ|` to the Josephson supercurrent `Ic`. -/
theorem josephsonDelta_eq_abs {Ic hPlanck eCharge V₀ δ : ℝ}
    (hV₀ : V₀ ≠ 0) (he : eCharge ≠ 0) (hδ : |δ| ≤ 1)
    (hrel : (V₀ / 2) * Real.sqrt (1 - δ ^ 2) =
      Ic * (hPlanck / (2 * eCharge)) / (2 * Real.pi)) :
    josephsonDelta Ic hPlanck eCharge V₀ = |δ| := by
  rw [josephsonDelta_def]
  have hsq : ((V₀ / 2) * Real.sqrt (1 - δ ^ 2)) ^ 2 =
      (Ic * (hPlanck / (2 * eCharge)) / (2 * Real.pi)) ^ 2 := by rw [hrel]
  rw [mul_pow, Real.sq_sqrt (one_sub_sq_nonneg hδ)] at hsq
  have hmul : 4 * V₀ ^ 2 * Real.pi ^ 2 * eCharge ^ 2 * (1 - δ ^ 2) = Ic ^ 2 * hPlanck ^ 2 := by
    calc 4 * V₀ ^ 2 * Real.pi ^ 2 * eCharge ^ 2 * (1 - δ ^ 2)
        = (V₀ / 2) ^ 2 * (1 - δ ^ 2) * (16 * Real.pi ^ 2 * eCharge ^ 2) := by ring
      _ = (Ic * (hPlanck / (2 * eCharge)) / (2 * Real.pi)) ^ 2 *
            (16 * Real.pi ^ 2 * eCharge ^ 2) := by rw [hsq]
      _ = Ic ^ 2 * hPlanck ^ 2 := by field_simp [he, Real.pi_ne_zero]; ring
  have hpow : Ic ^ 2 * hPlanck ^ 2 / (4 * V₀ ^ 2 * Real.pi ^ 2 * eCharge ^ 2) = 1 - δ ^ 2 := by
    rw [← hmul]; field_simp [hV₀, he, Real.pi_ne_zero]
  rw [show 1 - Ic ^ 2 * hPlanck ^ 2 / (4 * V₀ ^ 2 * Real.pi ^ 2 * eCharge ^ 2) = δ ^ 2 by
    linarith, Real.sqrt_sq_eq_abs]

/-! ### Three-Regime Trichotomy and Exact Barrier Height -/

/-- The critical deformation threshold `criticalDelta V₀ Vtilt` lies in `[0, 1)` whenever
`0 < Vtilt` and `2 * Vtilt ≤ V₀`. -/
theorem criticalDelta_mem_Ico {V₀ Vtilt : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_le : 2 * Vtilt ≤ V₀) :
    criticalDelta V₀ Vtilt ∈ Set.Ico 0 1 := by
  rw [criticalDelta_def]
  have hdiv_pos : 0 < 4 * Vtilt ^ 2 / V₀ ^ 2 := by positivity
  have hdiv_le : 4 * Vtilt ^ 2 / V₀ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hV₀)).mpr (by nlinarith)
  exact ⟨Real.sqrt_nonneg _,
    (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one⟩

/-- The critical deformation threshold `criticalDelta V₀ Vtilt` lies strictly in `(0, 1)` when
`0 < Vtilt` and `2 * Vtilt < V₀`. -/
theorem criticalDelta_mem_Ioo {V₀ Vtilt : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) :
    criticalDelta V₀ Vtilt ∈ Set.Ioo 0 1 := by
  rw [criticalDelta_def]
  have hdiv_pos : 0 < 4 * Vtilt ^ 2 / V₀ ^ 2 := by positivity
  have hdiv_lt : 4 * Vtilt ^ 2 / V₀ ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hV₀)).mpr (by nlinarith)
  exact ⟨Real.sqrt_pos.mpr (by linarith),
    (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one⟩

private lemma amp_pos {δ V₀ : ℝ} (hV₀ : 0 < V₀) (hδ : |δ| < 1) :
    0 < V₀ * Real.sqrt (1 - δ ^ 2) / 2 := by
  have := sqrt_one_sub_sq_pos hδ; positivity

private lemma amp_sq_sub_vtilt_sq {δ V₀ Vtilt : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_le : 2 * Vtilt ≤ V₀) (hδ : |δ| < 1) :
    (V₀ * Real.sqrt (1 - δ ^ 2) / 2) ^ 2 - Vtilt ^ 2 =
      (V₀ ^ 2 / 4) * (criticalDelta V₀ Vtilt ^ 2 - δ ^ 2) := by
  have hdiv : 4 * Vtilt ^ 2 / V₀ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hV₀)).mpr (by nlinarith)
  rw [criticalDelta_def, Real.sq_sqrt (sub_nonneg.mpr hdiv), div_pow, mul_pow,
    Real.sq_sqrt (one_sub_sq_pos hδ).le]
  field_simp [hV₀.ne']; ring

private lemma vtilt_lt_amp_of_lt {δ V₀ Vtilt : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt) :
    Vtilt < V₀ * Real.sqrt (1 - δ ^ 2) / 2 := by
  have hamp := amp_pos hV₀ hδ
  have hsq : δ ^ 2 < criticalDelta V₀ Vtilt ^ 2 := by
    simpa [sq, sq_abs] using mul_self_lt_mul_self (abs_nonneg δ) hlt
  have hdiff := amp_sq_sub_vtilt_sq hV₀ hVt hVt_lt.le hδ
  nlinarith [mul_pos (by positivity : 0 < V₀ ^ 2 / 4) (sub_pos.mpr hsq)]

private lemma vtilt_eq_amp_of_eq {δ V₀ Vtilt : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_le : 2 * Vtilt ≤ V₀) (hδ : |δ| < 1)
    (heq_δ : |δ| = criticalDelta V₀ Vtilt) :
    Vtilt = V₀ * Real.sqrt (1 - δ ^ 2) / 2 := by
  have hamp := amp_pos hV₀ hδ
  have hsq : δ ^ 2 = criticalDelta V₀ Vtilt ^ 2 := by rw [← sq_abs δ, heq_δ]
  have hdiff := amp_sq_sub_vtilt_sq hV₀ hVt hVt_le hδ
  rw [sub_eq_zero.mpr hsq.symm, mul_zero] at hdiff
  nlinarith

private lemma amp_lt_vtilt_of_gt {δ V₀ Vtilt : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hδ : |δ| < 1)
    (hgt : criticalDelta V₀ Vtilt < |δ|) :
    V₀ * Real.sqrt (1 - δ ^ 2) / 2 < Vtilt := by
  have hamp := amp_pos hV₀ hδ
  have hnonneg : 0 ≤ criticalDelta V₀ Vtilt := by rw [criticalDelta_def]; exact Real.sqrt_nonneg _
  have hsq : criticalDelta V₀ Vtilt ^ 2 < δ ^ 2 := by
    simpa [sq, sq_abs] using mul_self_lt_mul_self hnonneg hgt
  have hle : 1 - 4 * Vtilt ^ 2 / V₀ ^ 2 ≤ criticalDelta V₀ Vtilt ^ 2 := by
    rw [criticalDelta_def]
    rcases le_total 0 (1 - 4 * Vtilt ^ 2 / V₀ ^ 2) with h0 | h0
    · rw [Real.sq_sqrt h0]
    · exact h0.trans (sq_nonneg _)
  have hlt1 : 1 - δ ^ 2 < 4 * Vtilt ^ 2 / V₀ ^ 2 := by linarith
  have hlt2 : (V₀ * Real.sqrt (1 - δ ^ 2) / 2) ^ 2 < Vtilt ^ 2 := by
    calc (V₀ * Real.sqrt (1 - δ ^ 2) / 2) ^ 2
        = (V₀ ^ 2 / 4) * (1 - δ ^ 2) := by
          rw [div_pow, mul_pow, Real.sq_sqrt (one_sub_sq_pos hδ).le]; ring
      _ < (V₀ ^ 2 / 4) * (4 * Vtilt ^ 2 / V₀ ^ 2) :=
          mul_lt_mul_of_pos_left hlt1 (by positivity)
      _ = Vtilt ^ 2 := by field_simp [hV₀.ne']
  nlinarith

private lemma washboardPotential_deriv_factor {δ V₀ Vtilt X₀ X : ℝ} (hX₀ : X₀ ≠ 0) :
    deriv (washboardPotential δ V₀ Vtilt X₀) X =
      (2 * Real.pi / X₀) * ((V₀ * Real.sqrt (1 - δ ^ 2) / 2) *
        Real.sin (2 * Real.pi * X / X₀) - Vtilt) := by
  rw [washboardPotential_deriv δ V₀ Vtilt X₀ X hX₀]; ring

/-- When `V₀ < 2 * Vtilt`, the slope of `washboardPotential` is strictly negative everywhere for
every `|δ| < 1` (including `δ = 0`). -/
theorem washboardPotential_deriv_neg_of_two_mul_gt {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt_gt : V₀ < 2 * Vtilt) (hX₀ : 0 < X₀) (hδ : |δ| < 1) (X : ℝ) :
    deriv (washboardPotential δ V₀ Vtilt X₀) X < 0 := by
  rw [washboardPotential_deriv_factor hX₀.ne']
  have hamp := amp_pos hV₀ hδ
  have hs_le : Real.sqrt (1 - δ ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])).trans_eq Real.sqrt_one
  have hsin := Real.sin_le_one (2 * Real.pi * X / X₀)
  exact mul_neg_of_pos_of_neg (div_pos (mul_pos two_pos Real.pi_pos) hX₀) (by nlinarith)

/-- When `V₀ < 2 * Vtilt`, `washboardPotential` is strictly decreasing on all of `ℝ` for every
`|δ| < 1`. -/
theorem washboardPotential_strictAnti_of_two_mul_gt {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt_gt : V₀ < 2 * Vtilt) (hX₀ : 0 < X₀) (hδ : |δ| < 1) :
    StrictAnti (washboardPotential δ V₀ Vtilt X₀) :=
  strictAnti_of_deriv_neg (washboardPotential_deriv_neg_of_two_mul_gt hV₀ hVt_gt hX₀ hδ)

/-- In the barrierless regime `|δ| > criticalDelta V₀ Vtilt`, the slope of `washboardPotential`
is everywhere strictly negative. -/
theorem washboardPotential_deriv_neg_of_gt_criticalDelta {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hgt : criticalDelta V₀ Vtilt < |δ|) (X : ℝ) :
    deriv (washboardPotential δ V₀ Vtilt X₀) X < 0 := by
  rw [washboardPotential_deriv_factor hX₀.ne']
  have hamp := amp_pos hV₀ hδ
  have hlt := amp_lt_vtilt_of_gt hV₀ hVt hδ hgt
  have hsin := Real.sin_le_one (2 * Real.pi * X / X₀)
  exact mul_neg_of_pos_of_neg (div_pos (mul_pos two_pos Real.pi_pos) hX₀) (by nlinarith)

/-- In the barrierless regime `|δ| > criticalDelta V₀ Vtilt`, `washboardPotential` is strictly
decreasing on all of `ℝ`. -/
theorem washboardPotential_strictAnti_of_gt_criticalDelta {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hgt : criticalDelta V₀ Vtilt < |δ|) :
    StrictAnti (washboardPotential δ V₀ Vtilt X₀) :=
  strictAnti_of_deriv_neg
    (washboardPotential_deriv_neg_of_gt_criticalDelta hV₀ hVt hX₀ hδ hgt)

/-- At the critical threshold `|δ| = criticalDelta V₀ Vtilt`, the slope of `washboardPotential`
is everywhere nonpositive. -/
theorem washboardPotential_deriv_nonpos_of_eq_criticalDelta {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_le : 2 * Vtilt ≤ V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (heq : |δ| = criticalDelta V₀ Vtilt) (X : ℝ) :
    deriv (washboardPotential δ V₀ Vtilt X₀) X ≤ 0 := by
  rw [washboardPotential_deriv_factor hX₀.ne', ← vtilt_eq_amp_of_eq hV₀ hVt hVt_le hδ heq]
  have hsin := Real.sin_le_one (2 * Real.pi * X / X₀)
  exact mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) hX₀.le) (by nlinarith)

/-- At criticality `|δ| = criticalDelta V₀ Vtilt`, `washboardPotential` is antitone on `ℝ`. -/
theorem washboardPotential_antitone_of_eq_criticalDelta {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_le : 2 * Vtilt ≤ V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (heq : |δ| = criticalDelta V₀ Vtilt) :
    Antitone (washboardPotential δ V₀ Vtilt X₀) :=
  antitone_of_deriv_nonpos
    (fun X ↦ (washboardPotential_hasDerivAt δ V₀ Vtilt X₀ X hX₀.ne').differentiableAt)
    (washboardPotential_deriv_nonpos_of_eq_criticalDelta hV₀ hVt hVt_le hX₀ hδ heq)

/-- At criticality `|δ| = criticalDelta V₀ Vtilt`, `washboardPotential` is in fact strictly
decreasing on `ℝ` since the inflection points where the slope vanishes are isolated. -/
theorem washboardPotential_strictAnti_of_eq_criticalDelta {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_le : 2 * Vtilt ≤ V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (heq : |δ| = criticalDelta V₀ Vtilt) :
    StrictAnti (washboardPotential δ V₀ Vtilt X₀) := by
  have hanti := washboardPotential_antitone_of_eq_criticalDelta hV₀ hVt hVt_le hX₀ hδ heq
  have hamp := vtilt_eq_amp_of_eq hV₀ hVt hVt_le hδ heq
  have hfac : 2 * Real.pi / X₀ ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hX₀.ne'
  intro a b hab
  refine lt_of_le_of_ne (hanti hab.le) fun hVb ↦ ?_
  have hconst : ∀ x ∈ Set.Ioo a b,
      washboardPotential δ V₀ Vtilt X₀ x = washboardPotential δ V₀ Vtilt X₀ b := fun x hx ↦
    le_antisymm (hVb ▸ hanti hx.1.le) (hanti hx.2.le)
  have hsin_one : ∀ x ∈ Set.Ioo a b, Real.sin (2 * Real.pi * x / X₀) = 1 := fun x hx ↦ by
    have hev : washboardPotential δ V₀ Vtilt X₀ =ᶠ[𝓝 x]
        fun _ ↦ washboardPotential δ V₀ Vtilt X₀ b :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hconst
    have hd0 : deriv (washboardPotential δ V₀ Vtilt X₀) x = 0 := by rw [hev.deriv_eq, deriv_const]
    rw [washboardPotential_deriv_factor hX₀.ne', ← hamp] at hd0
    have hmul0 : Vtilt * (Real.sin (2 * Real.pi * x / X₀) - 1) = 0 := by
      nlinarith [mul_eq_zero.mp hd0 |>.resolve_left hfac]
    linarith [mul_eq_zero.mp hmul0 |>.resolve_left hVt.ne']
  have hcos_zero : ∀ x ∈ Set.Ioo a b, Real.cos (2 * Real.pi * x / X₀) = 0 := fun x hx ↦ by
    have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * x / X₀)
    rw [hsin_one x hx, one_pow] at hsq
    exact sq_eq_zero_iff.mp (by linarith)
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hev_cos : (fun x ↦ Real.cos (2 * Real.pi * x / X₀)) =ᶠ[𝓝 m] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hm) hcos_zero
  have hdc0 : deriv (fun x ↦ Real.cos (2 * Real.pi * x / X₀)) m = 0 := by
    rw [hev_cos.deriv_eq, deriv_const]
  rw [(hasDerivAt_const_mul_div (2 * Real.pi) X₀ m).cos.deriv] at hdc0
  linarith [mul_eq_zero.mp hdc0 |>.resolve_right hfac, hsin_one m hm]

/-- At criticality `|δ| = criticalDelta V₀ Vtilt`, the barrier height vanishes. -/
theorem washboardBarrierHeight_eq_zero_of_eq_criticalDelta {δ V₀ Vtilt : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_le : 2 * Vtilt ≤ V₀) (hδ : |δ| < 1)
    (heq : |δ| = criticalDelta V₀ Vtilt) :
    washboardBarrierHeight δ V₀ Vtilt = 0 := by
  rw [washboardBarrierHeight_def]
  have hamp := vtilt_eq_amp_of_eq hV₀ hVt hVt_le hδ heq
  have h1 : (1 - δ ^ 2) / 4 * V₀ ^ 2 - Vtilt ^ 2 = 0 := by
    have hsq : (V₀ * Real.sqrt (1 - δ ^ 2) / 2) ^ 2 = Vtilt ^ 2 := by rw [← hamp]
    rw [div_pow, mul_pow, Real.sq_sqrt (one_sub_sq_pos hδ).le] at hsq; linarith
  have h2 : (Vtilt / V₀) / (Real.sqrt (1 - δ ^ 2) / 2) = 1 := by
    have hpos := sqrt_one_sub_sq_pos hδ
    calc (Vtilt / V₀) / (Real.sqrt (1 - δ ^ 2) / 2)
        = Vtilt / (V₀ * Real.sqrt (1 - δ ^ 2) / 2) := by field_simp [hV₀.ne', hpos.ne']
      _ = 1 := by rw [← hamp]; exact div_self hVt.ne'
  rw [h1, Real.sqrt_zero, h2, Real.arccos_one]; ring

private lemma ratio_mem_Ioo {δ V₀ Vtilt : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt) :
    Vtilt / (V₀ * Real.sqrt (1 - δ ^ 2) / 2) ∈ Set.Ioo 0 1 :=
  ⟨div_pos hVt (amp_pos hV₀ hδ),
    (div_lt_one (amp_pos hV₀ hδ)).mpr (vtilt_lt_amp_of_lt hV₀ hVt hVt_lt hδ hlt)⟩

private lemma arcsin_ratio_mem_Ioo {δ V₀ Vtilt : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt) :
    Real.arcsin (Vtilt / (V₀ * Real.sqrt (1 - δ ^ 2) / 2)) ∈ Set.Ioo 0 (Real.pi / 2) :=
  let hr := ratio_mem_Ioo hV₀ hVt hVt_lt hδ hlt
  ⟨Real.arcsin_pos.mpr hr.1, Real.arcsin_lt_pi_div_two.mpr hr.2⟩

private lemma theta_min_eq {δ V₀ Vtilt X₀ : ℝ} (hX₀ : X₀ ≠ 0) :
    2 * Real.pi * washboardMinPoint δ V₀ Vtilt X₀ / X₀ =
      Real.arcsin (Vtilt / (V₀ * Real.sqrt (1 - δ ^ 2) / 2)) := by
  rw [washboardMinPoint_def]; field_simp [hX₀, Real.pi_ne_zero]

private lemma theta_max_eq {δ V₀ Vtilt X₀ : ℝ} (hX₀ : X₀ ≠ 0) :
    2 * Real.pi * washboardMaxPoint δ V₀ Vtilt X₀ / X₀ =
      Real.pi - Real.arcsin (Vtilt / (V₀ * Real.sqrt (1 - δ ^ 2) / 2)) := by
  rw [washboardMaxPoint_def, washboardMinPoint_def]; field_simp [hX₀, Real.pi_ne_zero]

/-- In the tunneling regime `|δ| < criticalDelta V₀ Vtilt`, the local minimum `washboardMinPoint`
lies strictly in `(0, X₀ / 4)`. -/
theorem washboardMinPoint_mem_Ioo {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt) :
    washboardMinPoint δ V₀ Vtilt X₀ ∈ Set.Ioo 0 (X₀ / 4) := by
  rw [washboardMinPoint_def]
  have hθ := arcsin_ratio_mem_Ioo hV₀ hVt hVt_lt hδ hlt
  have hfac : 0 < X₀ / (2 * Real.pi) := div_pos hX₀ (mul_pos two_pos Real.pi_pos)
  refine ⟨mul_pos hfac hθ.1, ?_⟩
  calc (X₀ / (2 * Real.pi)) * Real.arcsin (Vtilt / (V₀ * Real.sqrt (1 - δ ^ 2) / 2))
      < (X₀ / (2 * Real.pi)) * (Real.pi / 2) := mul_lt_mul_of_pos_left hθ.2 hfac
    _ = X₀ / 4 := by field_simp [Real.pi_ne_zero]; ring

/-- In the tunneling regime `|δ| < criticalDelta V₀ Vtilt`, the local maximum `washboardMaxPoint`
lies strictly in `(X₀ / 4, X₀ / 2)`. -/
theorem washboardMaxPoint_mem_Ioo {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt) :
    washboardMaxPoint δ V₀ Vtilt X₀ ∈ Set.Ioo (X₀ / 4) (X₀ / 2) := by
  rw [washboardMaxPoint_def]
  have hmin := washboardMinPoint_mem_Ioo hV₀ hVt hVt_lt hX₀ hδ hlt
  exact ⟨by linarith [hmin.2], by linarith [hmin.1]⟩

/-- The first derivative of `washboardPotential` vanishes at `washboardMinPoint`. -/
theorem deriv_washboardMinPoint_eq_zero {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt) :
    deriv (washboardPotential δ V₀ Vtilt X₀) (washboardMinPoint δ V₀ Vtilt X₀) = 0 := by
  rw [washboardPotential_deriv_factor hX₀.ne', theta_min_eq hX₀.ne']
  have hr := ratio_mem_Ioo hV₀ hVt hVt_lt hδ hlt
  rw [Real.sin_arcsin (by linarith [hr.1]) hr.2.le]
  field_simp [hV₀.ne', (sqrt_one_sub_sq_pos hδ).ne', hX₀.ne']; ring

/-- The first derivative of `washboardPotential` vanishes at `washboardMaxPoint`. -/
theorem deriv_washboardMaxPoint_eq_zero {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt) :
    deriv (washboardPotential δ V₀ Vtilt X₀) (washboardMaxPoint δ V₀ Vtilt X₀) = 0 := by
  rw [washboardPotential_deriv_factor hX₀.ne', theta_max_eq hX₀.ne']
  have hr := ratio_mem_Ioo hV₀ hVt hVt_lt hδ hlt
  rw [Real.sin_pi_sub, Real.sin_arcsin (by linarith [hr.1]) hr.2.le]
  field_simp [hV₀.ne', (sqrt_one_sub_sq_pos hδ).ne', hX₀.ne']; ring

/-- At `washboardMinPoint`, the second derivative of `washboardPotential` is strictly positive. -/
theorem deriv2_washboardMinPoint_pos {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt) :
    0 < deriv (deriv (washboardPotential δ V₀ Vtilt X₀)) (washboardMinPoint δ V₀ Vtilt X₀) := by
  rw [(washboardPotential_hasDerivAt_deriv δ V₀ Vtilt X₀ _ hX₀.ne').deriv, theta_min_eq hX₀.ne']
  have hθ := arcsin_ratio_mem_Ioo hV₀ hVt hVt_lt hδ hlt
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hs := sqrt_one_sub_sq_pos hδ; positivity

/-- At `washboardMaxPoint`, the second derivative of `washboardPotential` is strictly negative. -/
theorem deriv2_washboardMaxPoint_neg {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt) :
    deriv (deriv (washboardPotential δ V₀ Vtilt X₀)) (washboardMaxPoint δ V₀ Vtilt X₀) < 0 := by
  rw [(washboardPotential_hasDerivAt_deriv δ V₀ Vtilt X₀ _ hX₀.ne').deriv,
    theta_max_eq hX₀.ne', Real.cos_pi_sub]
  have hθ := arcsin_ratio_mem_Ioo hV₀ hVt hVt_lt hδ hlt
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hs := sqrt_one_sub_sq_pos hδ
  have hpre : 0 < Real.sqrt (1 - δ ^ 2) * V₀ * 2 * Real.pi ^ 2 / X₀ ^ 2 := by positivity
  nlinarith

/-- In the tunneling regime `|δ| < criticalDelta V₀ Vtilt`, `washboardMinPoint` and
`washboardMaxPoint` are the unique critical points of `washboardPotential` in `(0, X₀ / 2)`. -/
theorem washboardPotential_criticalPoints_Ioo {δ V₀ Vtilt X₀ X : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt) (hX : X ∈ Set.Ioo 0 (X₀ / 2)) :
    deriv (washboardPotential δ V₀ Vtilt X₀) X = 0 ↔
      X = washboardMinPoint δ V₀ Vtilt X₀ ∨ X = washboardMaxPoint δ V₀ Vtilt X₀ := by
  refine ⟨fun hd ↦ ?_, ?_⟩
  · rw [washboardPotential_deriv_factor hX₀.ne', mul_eq_zero] at hd
    have hfac : 2 * Real.pi / X₀ ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hX₀.ne'
    have hsub := hd.resolve_left hfac
    have hamp := amp_pos hV₀ hδ
    have hr := ratio_mem_Ioo hV₀ hVt hVt_lt hδ hlt
    let r := Vtilt / (V₀ * Real.sqrt (1 - δ ^ 2) / 2)
    let θ := 2 * Real.pi * X / X₀
    let θ₁ := Real.arcsin r
    have hθ₁ : θ₁ ∈ Set.Ioo 0 (Real.pi / 2) := arcsin_ratio_mem_Ioo hV₀ hVt hVt_lt hδ hlt
    have hsin_eq : Real.sin θ = Real.sin θ₁ := by
      have hsinθ : Real.sin θ = r := by
        dsimp [θ, r]
        field_simp [hV₀.ne', (sqrt_one_sub_sq_pos hδ).ne']
        linarith
      rw [hsinθ, Real.sin_arcsin (by linarith [hr.1]) hr.2.le]
    have hθ_pos : 0 < θ := div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hX.1) hX₀
    have hθ_lt_pi : θ < Real.pi := by
      calc θ = 2 * Real.pi * X / X₀ := rfl
        _ < 2 * Real.pi * (X₀ / 2) / X₀ := by gcongr; exact hX.2
        _ = Real.pi := by field_simp [hX₀.ne']
    have hθ₁_mem : θ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2.le⟩
    rcases le_or_gt θ (Real.pi / 2) with hle | hgt
    · left
      have hθ_mem : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hθ_pos, Real.pi_pos], hle⟩
      have hθ_eq : θ = θ₁ := Real.strictMonoOn_sin.injOn hθ_mem hθ₁_mem hsin_eq
      rw [washboardMinPoint_def]
      calc X = (X₀ / (2 * Real.pi)) * θ := by
            dsimp [θ]; field_simp [hX₀.ne', Real.pi_ne_zero]
        _ = (X₀ / (2 * Real.pi)) * θ₁ := by rw [hθ_eq]
    · right
      have hsub_mem : Real.pi - θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hθ_lt_pi, Real.pi_pos], by linarith⟩
      have hθ_eq : Real.pi - θ = θ₁ :=
        Real.strictMonoOn_sin.injOn hsub_mem hθ₁_mem (by rw [Real.sin_pi_sub, hsin_eq])
      rw [washboardMaxPoint_def, washboardMinPoint_def]
      have hX_eq : X = (X₀ / (2 * Real.pi)) * θ := by
        dsimp [θ]; field_simp [hX₀.ne', Real.pi_ne_zero]
      rw [hX_eq, show θ = Real.pi - θ₁ by linarith]
      dsimp [θ₁, r]; field_simp [Real.pi_ne_zero]
  · rintro (rfl | rfl)
    · exact deriv_washboardMinPoint_eq_zero hV₀ hVt hVt_lt hX₀ hδ hlt
    · exact deriv_washboardMaxPoint_eq_zero hV₀ hVt hVt_lt hX₀ hδ hlt

private lemma washboardPotential_continuous {δ V₀ Vtilt X₀ : ℝ} (hX₀ : X₀ ≠ 0) :
    Continuous (washboardPotential δ V₀ Vtilt X₀) :=
  continuous_iff_continuousAt.mpr fun X ↦
    (washboardPotential_hasDerivAt δ V₀ Vtilt X₀ X hX₀).continuousAt

private lemma washboardPotential_deriv_lt_zero_of_sin_lt {δ V₀ Vtilt X₀ X : ℝ}
    (hV₀ : 0 < V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hsin : Real.sin (2 * Real.pi * X / X₀) < Vtilt / (V₀ * Real.sqrt (1 - δ ^ 2) / 2)) :
    deriv (washboardPotential δ V₀ Vtilt X₀) X < 0 := by
  rw [washboardPotential_deriv_factor hX₀.ne']
  have hamp := amp_pos hV₀ hδ
  have hmul := mul_lt_mul_of_pos_left hsin hamp
  rw [mul_div_cancel₀ _ hamp.ne'] at hmul
  exact mul_neg_of_pos_of_neg (div_pos (mul_pos two_pos Real.pi_pos) hX₀) (by linarith)

private lemma washboardPotential_deriv_pos_of_lt_sin {δ V₀ Vtilt X₀ X : ℝ}
    (hV₀ : 0 < V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hsin : Vtilt / (V₀ * Real.sqrt (1 - δ ^ 2) / 2) < Real.sin (2 * Real.pi * X / X₀)) :
    0 < deriv (washboardPotential δ V₀ Vtilt X₀) X := by
  rw [washboardPotential_deriv_factor hX₀.ne']
  have hamp := amp_pos hV₀ hδ
  have hmul := mul_lt_mul_of_pos_left hsin hamp
  rw [mul_div_cancel₀ _ hamp.ne'] at hmul
  exact mul_pos (div_pos (mul_pos two_pos Real.pi_pos) hX₀) (by linarith)

/-- On `[0, X₁]`, `washboardPotential` is strictly decreasing. -/
theorem washboardPotential_strictAntiOn_Icc_zero_min {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt) :
    StrictAntiOn (washboardPotential δ V₀ Vtilt X₀)
      (Set.Icc 0 (washboardMinPoint δ V₀ Vtilt X₀)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (washboardPotential_continuous hX₀.ne').continuousOn fun X hX ↦
      washboardPotential_deriv_lt_zero_of_sin_lt hV₀ hX₀ hδ ?_
  rw [interior_Icc] at hX
  have hr := ratio_mem_Ioo hV₀ hVt hVt_lt hδ hlt
  have hθ := arcsin_ratio_mem_Ioo hV₀ hVt hVt_lt hδ hlt
  have hXθ_lt : 2 * Real.pi * X / X₀ <
      Real.arcsin (Vtilt / (V₀ * Real.sqrt (1 - δ ^ 2) / 2)) := by
    rw [← theta_min_eq hX₀.ne']
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hX.2 (mul_pos two_pos Real.pi_pos)) hX₀
  have hXpos : 0 < 2 * Real.pi * X / X₀ :=
    div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hX.1) hX₀
  have h := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [hXθ_lt, hθ.2]⟩
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩ hXθ_lt
  rwa [Real.sin_arcsin (by linarith [hr.1]) hr.2.le] at h

/-- On `[X₁, X₂]`, `washboardPotential` is strictly increasing. -/
theorem washboardPotential_strictMonoOn_Icc_min_max {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt) :
    StrictMonoOn (washboardPotential δ V₀ Vtilt X₀)
      (Set.Icc (washboardMinPoint δ V₀ Vtilt X₀) (washboardMaxPoint δ V₀ Vtilt X₀)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (washboardPotential_continuous hX₀.ne').continuousOn fun X hX ↦
      washboardPotential_deriv_pos_of_lt_sin hV₀ hX₀ hδ ?_
  rw [interior_Icc] at hX
  have hr := ratio_mem_Ioo hV₀ hVt hVt_lt hδ hlt
  have hθ := arcsin_ratio_mem_Ioo hV₀ hVt hVt_lt hδ hlt
  let θ₁ := Real.arcsin (Vtilt / (V₀ * Real.sqrt (1 - δ ^ 2) / 2))
  have hθ₁ : θ₁ ∈ Set.Ioo 0 (Real.pi / 2) := hθ
  have hθ_lo : θ₁ < 2 * Real.pi * X / X₀ := by
    dsimp only [θ₁]; rw [← theta_min_eq hX₀.ne']
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hX.1 (mul_pos two_pos Real.pi_pos)) hX₀
  have hθ_hi : 2 * Real.pi * X / X₀ < Real.pi - θ₁ := by
    dsimp only [θ₁]; rw [← theta_max_eq hX₀.ne']
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hX.2 (mul_pos two_pos Real.pi_pos)) hX₀
  rw [← Real.sin_arcsin (by linarith [hr.1]) hr.2.le]
  change Real.sin θ₁ < Real.sin (2 * Real.pi * X / X₀)
  rcases le_or_gt (2 * Real.pi * X / X₀) (Real.pi / 2) with hle | hgt
  · exact Real.strictMonoOn_sin ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2.le⟩
      ⟨by linarith [hθ₁.1, hθ_lo, Real.pi_pos], hle⟩ hθ_lo
  · have hlt_s := Real.strictMonoOn_sin ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2.le⟩
      ⟨by linarith [hθ₁.1, hθ_hi, Real.pi_pos], by linarith⟩
      (by linarith : θ₁ < Real.pi - 2 * Real.pi * X / X₀)
    rwa [Real.sin_pi_sub] at hlt_s

/-- On `[X₂, X₀ / 2]`, `washboardPotential` is strictly decreasing. -/
theorem washboardPotential_strictAntiOn_Icc_max_half {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt) :
    StrictAntiOn (washboardPotential δ V₀ Vtilt X₀)
      (Set.Icc (washboardMaxPoint δ V₀ Vtilt X₀) (X₀ / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (washboardPotential_continuous hX₀.ne').continuousOn fun X hX ↦
      washboardPotential_deriv_lt_zero_of_sin_lt hV₀ hX₀ hδ ?_
  rw [interior_Icc] at hX
  have hr := ratio_mem_Ioo hV₀ hVt hVt_lt hδ hlt
  have hθ := arcsin_ratio_mem_Ioo hV₀ hVt hVt_lt hδ hlt
  let θ₁ := Real.arcsin (Vtilt / (V₀ * Real.sqrt (1 - δ ^ 2) / 2))
  have hθ₁ : θ₁ ∈ Set.Ioo 0 (Real.pi / 2) := hθ
  have hθ_lo : Real.pi - θ₁ < 2 * Real.pi * X / X₀ := by
    dsimp only [θ₁]; rw [← theta_max_eq hX₀.ne']
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hX.1 (mul_pos two_pos Real.pi_pos)) hX₀
  have hθ_hi : 2 * Real.pi * X / X₀ < Real.pi := by
    calc 2 * Real.pi * X / X₀ < 2 * Real.pi * (X₀ / 2) / X₀ := by gcongr; exact hX.2
      _ = Real.pi := by field_simp [hX₀.ne']
  rw [← Real.sin_arcsin (by linarith [hr.1]) hr.2.le, ← Real.sin_pi_sub (2 * Real.pi * X / X₀)]
  change Real.sin (Real.pi - 2 * Real.pi * X / X₀) < Real.sin θ₁
  exact Real.strictMonoOn_sin ⟨by linarith [hθ_hi, Real.pi_pos], by linarith [hθ₁.2, hθ_lo]⟩
    ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2.le⟩ (by linarith)

/-- `washboardMinPoint` is the unique strict local minimum on `[0, X₂)`. -/
theorem washboardMinPoint_isStrictMin {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt)
    {X : ℝ} (hX : X ∈ Set.Ico 0 (washboardMaxPoint δ V₀ Vtilt X₀))
    (hne : X ≠ washboardMinPoint δ V₀ Vtilt X₀) :
    washboardPotential δ V₀ Vtilt X₀ (washboardMinPoint δ V₀ Vtilt X₀) <
      washboardPotential δ V₀ Vtilt X₀ X := by
  rcases lt_or_gt_of_ne hne with hltX | hgtX
  · exact washboardPotential_strictAntiOn_Icc_zero_min hV₀ hVt hVt_lt hX₀ hδ hlt
      ⟨hX.1, hltX.le⟩ ⟨(washboardMinPoint_mem_Ioo hV₀ hVt hVt_lt hX₀ hδ hlt).1.le, le_rfl⟩ hltX
  · exact washboardPotential_strictMonoOn_Icc_min_max hV₀ hVt hVt_lt hX₀ hδ hlt
      ⟨le_rfl, (washboardMinPoint_mem_Ioo hV₀ hVt hVt_lt hX₀ hδ hlt).2.le.trans
        (washboardMaxPoint_mem_Ioo hV₀ hVt hVt_lt hX₀ hδ hlt).1.le⟩
      ⟨hgtX.le, hX.2.le⟩ hgtX

/-- `washboardMaxPoint` is the unique strict local maximum on `(X₁, X₀ / 2]`. -/
theorem washboardMaxPoint_isStrictMax {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt)
    {X : ℝ} (hX : X ∈ Set.Ioc (washboardMinPoint δ V₀ Vtilt X₀) (X₀ / 2))
    (hne : X ≠ washboardMaxPoint δ V₀ Vtilt X₀) :
    washboardPotential δ V₀ Vtilt X₀ X <
      washboardPotential δ V₀ Vtilt X₀ (washboardMaxPoint δ V₀ Vtilt X₀) := by
  rcases lt_or_gt_of_ne hne with hltX | hgtX
  · exact washboardPotential_strictMonoOn_Icc_min_max hV₀ hVt hVt_lt hX₀ hδ hlt
      ⟨hX.1.le, hltX.le⟩ ⟨(washboardMinPoint_mem_Ioo hV₀ hVt hVt_lt hX₀ hδ hlt).2.le.trans
        (washboardMaxPoint_mem_Ioo hV₀ hVt hVt_lt hX₀ hδ hlt).1.le, le_rfl⟩ hltX
  · exact washboardPotential_strictAntiOn_Icc_max_half hV₀ hVt hVt_lt hX₀ hδ hlt
      ⟨le_rfl, (washboardMaxPoint_mem_Ioo hV₀ hVt hVt_lt hX₀ hδ hlt).2.le⟩
      ⟨hgtX.le, hX.2⟩ hgtX

/-- Exact barrier height identity: `V(X₂) - V(X₁) = washboardBarrierHeight`. -/
theorem washboardPotential_max_sub_min {δ V₀ Vtilt X₀ : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hX₀ : 0 < X₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt) :
    washboardPotential δ V₀ Vtilt X₀ (washboardMaxPoint δ V₀ Vtilt X₀) -
        washboardPotential δ V₀ Vtilt X₀ (washboardMinPoint δ V₀ Vtilt X₀) =
      washboardBarrierHeight δ V₀ Vtilt := by
  have harg1 := theta_min_eq (δ := δ) (V₀ := V₀) (Vtilt := Vtilt) hX₀.ne'
  have harg2 := theta_max_eq (δ := δ) (V₀ := V₀) (Vtilt := Vtilt) hX₀.ne'
  have hr := ratio_mem_Ioo hV₀ hVt hVt_lt hδ hlt
  simp only [washboardPotential_apply, washboardBarrierHeight_def]
  rw [harg1, harg2, Real.cos_pi_sub]
  let A : ℝ := V₀ * Real.sqrt (1 - δ ^ 2) / 2
  let r : ℝ := Vtilt / A
  have hamp : 0 < A := amp_pos hV₀ hδ
  have hs := sqrt_one_sub_sq_pos hδ
  have hr' : r ∈ Set.Ioo 0 1 := hr
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr'.1, hr'.2]
  have hsqrt : Real.sqrt ((1 - δ ^ 2) / 4 * V₀ ^ 2 - Vtilt ^ 2) = A * Real.sqrt (1 - r ^ 2) := by
    have heq : (1 - δ ^ 2) / 4 * V₀ ^ 2 - Vtilt ^ 2 = A ^ 2 * (1 - r ^ 2) := by
      dsimp [r, A]; field_simp [hV₀.ne', hs.ne']
      rw [Real.sq_sqrt (one_sub_sq_pos hδ).le]; ring
    rw [heq, Real.sqrt_mul' (A ^ 2) h1r, Real.sqrt_sq hamp.le]
  have hr_eq : (Vtilt / V₀) / (Real.sqrt (1 - δ ^ 2) / 2) = r := by
    dsimp [r, A]; field_simp [hV₀.ne', hs.ne']
  rw [hsqrt, hr_eq, Real.cos_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin r,
    ← theta_max_eq (δ := δ) (V₀ := V₀) (Vtilt := Vtilt) hX₀.ne',
    ← theta_min_eq (δ := δ) (V₀ := V₀) (Vtilt := Vtilt) hX₀.ne',
    theta_max_eq hX₀.ne', theta_min_eq hX₀.ne']
  dsimp [A]; ring

/-- In the tunneling regime `|δ| < criticalDelta V₀ Vtilt`, the barrier height is positive. -/
theorem washboardBarrierHeight_pos {δ V₀ Vtilt : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) (hδ : |δ| < 1)
    (hlt : |δ| < criticalDelta V₀ Vtilt) :
    0 < washboardBarrierHeight δ V₀ Vtilt := by
  rw [← washboardPotential_max_sub_min hV₀ hVt hVt_lt one_pos hδ hlt]
  have hlt12 : washboardMinPoint δ V₀ Vtilt 1 < washboardMaxPoint δ V₀ Vtilt 1 :=
    (washboardMinPoint_mem_Ioo hV₀ hVt hVt_lt one_pos hδ hlt).2.trans
      (washboardMaxPoint_mem_Ioo hV₀ hVt hVt_lt one_pos hδ hlt).1
  linarith [(washboardPotential_strictMonoOn_Icc_min_max hV₀ hVt hVt_lt one_pos hδ hlt)
    ⟨le_rfl, hlt12.le⟩ ⟨hlt12.le, le_rfl⟩ hlt12]

/-- The barrier height is symmetric in `δ`. -/
theorem washboardBarrierHeight_neg (δ V₀ Vtilt : ℝ) :
    washboardBarrierHeight (-δ) V₀ Vtilt = washboardBarrierHeight δ V₀ Vtilt := by
  simp [washboardBarrierHeight_def]

/-- On `[0, criticalDelta V₀ Vtilt]`, increasing `δ` strictly lowers the barrier height. -/
theorem washboardBarrierHeight_strictAntiOn {V₀ Vtilt : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀) :
    StrictAntiOn (fun δ ↦ washboardBarrierHeight δ V₀ Vtilt)
      (Set.Icc 0 (criticalDelta V₀ Vtilt)) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt; dsimp only
  have hδc := criticalDelta_mem_Ioo hV₀ hVt hVt_lt
  have hδ₁_abs : |δ₁| < 1 := (abs_of_nonneg hδ₁.1).symm ▸ hδ₁.2.trans_lt hδc.2
  have hδ₁_crit : |δ₁| < criticalDelta V₀ Vtilt := (abs_of_nonneg hδ₁.1).symm ▸ hlt.trans_le hδ₂.2
  rcases eq_or_lt_of_le hδ₂.2 with heq2 | hlt2
  · have hδ₂_abs : |δ₂| < 1 := by rw [abs_of_nonneg hδ₂.1, heq2]; exact hδc.2
    rw [washboardBarrierHeight_eq_zero_of_eq_criticalDelta hV₀ hVt hVt_lt.le hδ₂_abs
      (by rwa [abs_of_nonneg hδ₂.1])]
    exact washboardBarrierHeight_pos hV₀ hVt hVt_lt hδ₁_abs hδ₁_crit
  · have hδ₂_abs : |δ₂| < 1 := (abs_of_nonneg hδ₂.1).symm ▸ hlt2.trans hδc.2
    have hδ₂_crit : |δ₂| < criticalDelta V₀ Vtilt := (abs_of_nonneg hδ₂.1).symm ▸ hlt2
    let x₁ := washboardMinPoint δ₁ V₀ Vtilt 1; let x₂ := washboardMaxPoint δ₁ V₀ Vtilt 1
    let y₁ := washboardMinPoint δ₂ V₀ Vtilt 1; let y₂ := washboardMaxPoint δ₂ V₀ Vtilt 1
    have hs_lt : Real.sqrt (1 - δ₂ ^ 2) < Real.sqrt (1 - δ₁ ^ 2) :=
      Real.sqrt_lt_sqrt (one_sub_sq_pos hδ₂_abs).le (by nlinarith [hδ₁.1, hlt])
    let r₁ := Vtilt / (V₀ * Real.sqrt (1 - δ₁ ^ 2) / 2)
    let r₂ := Vtilt / (V₀ * Real.sqrt (1 - δ₂ ^ 2) / 2)
    have hr₁ := ratio_mem_Ioo hV₀ hVt hVt_lt hδ₁_abs hδ₁_crit
    have hr₂ := ratio_mem_Ioo hV₀ hVt hVt_lt hδ₂_abs hδ₂_crit
    have hr₁_pos : 0 < r₁ := hr₁.1
    have harcsin_lt : Real.arcsin r₁ < Real.arcsin r₂ :=
      Real.arcsin_lt_arcsin (by linarith)
        (div_lt_div_of_pos_left hVt (amp_pos hV₀ hδ₂_abs) (by nlinarith)) hr₂.2.le
    have hy1_gt : x₁ < y₁ := by
      dsimp [x₁, y₁]; rw [washboardMinPoint_def, washboardMinPoint_def]
      exact mul_lt_mul_of_pos_left harcsin_lt (div_pos one_pos (mul_pos two_pos Real.pi_pos))
    have hy2_lt : y₂ < x₂ := by
      dsimp [x₂, y₂]; rw [washboardMaxPoint_def, washboardMaxPoint_def]; linarith
    have hy12 : y₁ < y₂ :=
      (washboardMinPoint_mem_Ioo hV₀ hVt hVt_lt one_pos hδ₂_abs hδ₂_crit).2.trans
        (washboardMaxPoint_mem_Ioo hV₀ hVt hVt_lt one_pos hδ₂_abs hδ₂_crit).1
    have hmono :=
      washboardPotential_strictMonoOn_Icc_min_max hV₀ hVt hVt_lt one_pos hδ₁_abs hδ₁_crit
    have hv1_lt := hmono ⟨le_rfl, (hy1_gt.trans hy12 |>.trans hy2_lt).le⟩
      ⟨hy1_gt.le, (hy12.trans hy2_lt).le⟩ hy1_gt
    have hv2_lt := hmono ⟨(hy1_gt.trans hy12).le, hy2_lt.le⟩
      ⟨(hy1_gt.trans hy12 |>.trans hy2_lt).le, le_rfl⟩ hy2_lt
    have hdiff_V1 : washboardPotential δ₁ V₀ Vtilt 1 y₂ - washboardPotential δ₁ V₀ Vtilt 1 y₁ <
        washboardBarrierHeight δ₁ V₀ Vtilt := by
      rw [← washboardPotential_max_sub_min hV₀ hVt hVt_lt one_pos hδ₁_abs hδ₁_crit]; linarith
    have hdiff_21 : washboardPotential δ₂ V₀ Vtilt 1 y₂ - washboardPotential δ₂ V₀ Vtilt 1 y₁ <
        washboardPotential δ₁ V₀ Vtilt 1 y₂ - washboardPotential δ₁ V₀ Vtilt 1 y₁ := by
      simp only [washboardPotential_apply]
      rw [theta_min_eq one_ne_zero, theta_max_eq one_ne_zero, Real.cos_pi_sub]
      have hθ₂' : Real.arcsin r₂ ∈ Set.Ioo 0 (Real.pi / 2) :=
        arcsin_ratio_mem_Ioo hV₀ hVt hVt_lt hδ₂_abs hδ₂_crit
      have hcos_pos : 0 < Real.cos (Real.arcsin r₂) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₂'.1, Real.pi_pos], hθ₂'.2⟩
      have heq_sub : ∀ d : ℝ,
          (-(Real.sqrt (1 - d ^ 2) / 2) * V₀ * (-Real.cos (Real.arcsin r₂) - 1 / 2) -
              Vtilt * (Real.pi - Real.arcsin r₂)) -
            (-(Real.sqrt (1 - d ^ 2) / 2) * V₀ * (Real.cos (Real.arcsin r₂) - 1 / 2) -
              Vtilt * Real.arcsin r₂) =
            Real.sqrt (1 - d ^ 2) * V₀ * Real.cos (Real.arcsin r₂) -
              Vtilt * (Real.pi - 2 * Real.arcsin r₂) := fun _ ↦ by ring
      dsimp [r₂] at heq_sub hcos_pos ⊢
      rw [heq_sub δ₂, heq_sub δ₁]
      have hVc : 0 < V₀ * Real.cos (Real.arcsin (Vtilt / (V₀ * Real.sqrt (1 - δ₂ ^ 2) / 2))) :=
        mul_pos hV₀ hcos_pos
      nlinarith
    rw [← washboardPotential_max_sub_min hV₀ hVt hVt_lt one_pos hδ₂_abs hδ₂_crit]
    exact hdiff_21.trans hdiff_V1

/-- For `|δ₁| < |δ₂| ≤ criticalDelta V₀ Vtilt`, the barrier height at `δ₂` is strictly smaller
than at `δ₁`. -/
theorem washboardBarrierHeight_lt_of_abs_lt {δ₁ δ₂ V₀ Vtilt : ℝ}
    (hV₀ : 0 < V₀) (hVt : 0 < Vtilt) (hVt_lt : 2 * Vtilt < V₀)
    (hlt : |δ₁| < |δ₂|) (hle : |δ₂| ≤ criticalDelta V₀ Vtilt) :
    washboardBarrierHeight δ₂ V₀ Vtilt < washboardBarrierHeight δ₁ V₀ Vtilt := by
  have hsym : ∀ d : ℝ,
      washboardBarrierHeight d V₀ Vtilt = washboardBarrierHeight |d| V₀ Vtilt := fun d ↦ by
    rcases abs_choice d with h | h <;> simp [h, washboardBarrierHeight_neg]
  rw [hsym δ₁, hsym δ₂]
  exact washboardBarrierHeight_strictAntiOn hV₀ hVt hVt_lt
    ⟨abs_nonneg δ₁, hlt.le.trans hle⟩ ⟨abs_nonneg δ₂, hle⟩ hlt

/-- Non-degenerate witness matching Fig. 4(a) (`δ = 0.8`, `V₀ = 1`, `Vtilt = 0.15`, `X₀ = 1`):
subcritical tunneling regime `|δ| < δc` with strict local minimum `X₁ ∈ (0, X₀ / 4)`, strict
local maximum `X₂ ∈ (X₀ / 4, X₀ / 2)`, and positive barrier height `V(X₂) - V(X₁) > 0`. -/
theorem washboard_fig4a_subcritical_witness :
    let δ : ℝ := 4 / 5; let V₀ : ℝ := 1; let Vtilt : ℝ := 3 / 20; let X₀ : ℝ := 1
    let V := washboardPotential δ V₀ Vtilt X₀
    let X₁ := washboardMinPoint δ V₀ Vtilt X₀
    let X₂ := washboardMaxPoint δ V₀ Vtilt X₀
    |δ| < criticalDelta V₀ Vtilt ∧
      0 < X₁ ∧ X₁ < X₀ / 4 ∧
      X₀ / 4 < X₂ ∧ X₂ < X₀ / 2 ∧
      deriv V X₁ = 0 ∧
      deriv V X₂ = 0 ∧
      0 < deriv (deriv V) X₁ ∧
      deriv (deriv V) X₂ < 0 ∧
      V X₂ - V X₁ = washboardBarrierHeight δ V₀ Vtilt ∧
      0 < washboardBarrierHeight δ V₀ Vtilt := by
  intro δ V₀ Vtilt X₀ V X₁ X₂
  have hδ : |δ| < 1 := by dsimp [δ]; norm_num
  have hlt : |δ| < criticalDelta V₀ Vtilt := by
    dsimp [δ, V₀, Vtilt]; rw [criticalDelta_def, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
    rw [show (4 / 5 : ℝ) = Real.sqrt (16 / 25) by
      rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hX₁ := washboardMinPoint_mem_Ioo (by norm_num : (0 : ℝ) < V₀)
    (by norm_num : (0 : ℝ) < Vtilt) (by norm_num : 2 * Vtilt < V₀)
    (by norm_num : (0 : ℝ) < X₀) hδ hlt
  have hX₂ := washboardMaxPoint_mem_Ioo (by norm_num : (0 : ℝ) < V₀)
    (by norm_num : (0 : ℝ) < Vtilt) (by norm_num : 2 * Vtilt < V₀)
    (by norm_num : (0 : ℝ) < X₀) hδ hlt
  exact ⟨hlt, hX₁.1, hX₁.2, hX₂.1, hX₂.2,
    deriv_washboardMinPoint_eq_zero (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hδ hlt,
    deriv_washboardMaxPoint_eq_zero (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hδ hlt,
    deriv2_washboardMinPoint_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hδ hlt,
    deriv2_washboardMaxPoint_neg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hδ hlt,
    washboardPotential_max_sub_min (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hδ hlt,
    washboardBarrierHeight_pos (by norm_num) (by norm_num) (by norm_num) hδ hlt⟩

/-- Non-degenerate witness matching Fig. 4(b) (`δ = 0.8`, `V₀ = 1`, `Vtilt = 0.3`, `X₀ = 1`):
critical threshold `|δ| = δc` where `washboardPotential` is strictly decreasing and the
barrier height vanishes. -/
theorem washboard_fig4b_critical_witness :
    let δ : ℝ := 4 / 5; let V₀ : ℝ := 1; let Vtilt : ℝ := 3 / 10; let X₀ : ℝ := 1
    |δ| = criticalDelta V₀ Vtilt ∧
      StrictAnti (washboardPotential δ V₀ Vtilt X₀) ∧
      washboardBarrierHeight δ V₀ Vtilt = 0 := by
  intro δ V₀ Vtilt X₀
  have hδ : |δ| < 1 := by dsimp [δ]; norm_num
  have heq : |δ| = criticalDelta V₀ Vtilt := by
    dsimp [δ, V₀, Vtilt]; rw [criticalDelta_def, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
    rw [show (1 - 4 * (3 / 10 : ℝ) ^ 2 / 1 ^ 2) = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  exact ⟨heq,
    washboardPotential_strictAnti_of_eq_criticalDelta (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hδ heq,
    washboardBarrierHeight_eq_zero_of_eq_criticalDelta (by norm_num) (by norm_num)
      (by norm_num) hδ heq⟩

/-- Non-degenerate witness matching Fig. 4(c) (`δ = 0.8`, `V₀ = 1`, `Vtilt = 0.6`, `X₀ = 1`):
unconditionally barrierless supercritical regime (`V₀ < 2 * Vtilt`, hence also
`criticalDelta V₀ Vtilt < |δ|`), where the slope is strictly negative everywhere and
`washboardPotential` is strictly decreasing. -/
theorem washboard_fig4c_supercritical_witness :
    let δ : ℝ := 4 / 5; let V₀ : ℝ := 1; let Vtilt : ℝ := 3 / 5; let X₀ : ℝ := 1
    0 < V₀ ∧ V₀ < 2 * Vtilt ∧ 0 < X₀ ∧ |δ| < 1 ∧
      criticalDelta V₀ Vtilt < |δ| ∧
      (∀ X, deriv (washboardPotential δ V₀ Vtilt X₀) X < 0) ∧
      StrictAnti (washboardPotential δ V₀ Vtilt X₀) := by
  intro δ V₀ Vtilt X₀
  have hV₀ : 0 < V₀ := by dsimp [V₀]; norm_num
  have hVt_gt : V₀ < 2 * Vtilt := by dsimp [V₀, Vtilt]; norm_num
  have hX₀ : 0 < X₀ := by dsimp [X₀]; norm_num
  have hδ : |δ| < 1 := by dsimp [δ]; norm_num
  have hgt : criticalDelta V₀ Vtilt < |δ| := by
    dsimp [δ, V₀, Vtilt]
    rw [criticalDelta_def, Real.sqrt_eq_zero_of_nonpos (by norm_num)]
    norm_num
  exact ⟨hV₀, hVt_gt, hX₀, hδ, hgt,
    washboardPotential_deriv_neg_of_two_mul_gt hV₀ hVt_gt hX₀ hδ,
    washboardPotential_strictAnti_of_two_mul_gt hV₀ hVt_gt hX₀ hδ⟩

/-- Non-totalized supercritical barrierless witness (`δ = 0.8`, `V₀ = 1`, `Vtilt = 0.4`,
`X₀ = 1`): here `2 * Vtilt < V₀` so `criticalDelta V₀ Vtilt = 3 / 5 > 0` without negative
square-root totalization, and `criticalDelta V₀ Vtilt < |δ| < 1`. -/
theorem washboard_supercritical_nondegenerate_witness :
    let δ : ℝ := 4 / 5; let V₀ : ℝ := 1; let Vtilt : ℝ := 2 / 5; let X₀ : ℝ := 1
    0 < V₀ ∧ 0 < Vtilt ∧ 2 * Vtilt < V₀ ∧ 0 < X₀ ∧ |δ| < 1 ∧
      0 < criticalDelta V₀ Vtilt ∧ criticalDelta V₀ Vtilt < |δ| ∧
      (∀ X, deriv (washboardPotential δ V₀ Vtilt X₀) X < 0) ∧
      StrictAnti (washboardPotential δ V₀ Vtilt X₀) := by
  intro δ V₀ Vtilt X₀
  have hV₀ : 0 < V₀ := by dsimp [V₀]; norm_num
  have hVt : 0 < Vtilt := by dsimp [Vtilt]; norm_num
  have hVt_lt : 2 * Vtilt < V₀ := by dsimp [V₀, Vtilt]; norm_num
  have hX₀ : 0 < X₀ := by dsimp [X₀]; norm_num
  have hδ : |δ| < 1 := by dsimp [δ]; norm_num
  have hδc_eq : criticalDelta V₀ Vtilt = 3 / 5 := by
    dsimp [V₀, Vtilt]
    rw [criticalDelta_def, show (1 - 4 * (2 / 5 : ℝ) ^ 2 / 1 ^ 2) = (3 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hδc_pos : 0 < criticalDelta V₀ Vtilt := by rw [hδc_eq]; norm_num
  have hgt : criticalDelta V₀ Vtilt < |δ| := by rw [hδc_eq]; dsimp [δ]; norm_num
  exact ⟨hV₀, hVt, hVt_lt, hX₀, hδ, hδc_pos, hgt,
    washboardPotential_deriv_neg_of_gt_criticalDelta hV₀ hVt hX₀ hδ hgt,
    washboardPotential_strictAnti_of_gt_criticalDelta hV₀ hVt hX₀ hδ hgt⟩

/-- Non-degenerate witness for the Josephson supercurrent relation: positive parameters
`V₀ = 1`, `eCharge = 1`, `hPlanck = 2 * π`, `Ic = 3 / 5` satisfy the Josephson coupling
identity `(V₀ / 2) * √(1 - δ²) = Ic * (hPlanck / (2 * eCharge)) / (2 * π)` with `δ = 4 / 5`
and yield `josephsonDelta Ic hPlanck eCharge V₀ = 4 / 5`. -/
theorem josephsonDelta_nondegenerate_witness :
    let V₀ : ℝ := 1; let eCharge : ℝ := 1; let hPlanck : ℝ := 2 * Real.pi
    let Ic : ℝ := 3 / 5; let δ : ℝ := 4 / 5
    0 < V₀ ∧ 0 < eCharge ∧ 0 < hPlanck ∧ 0 < Ic ∧
      (V₀ / 2) * Real.sqrt (1 - δ ^ 2) = Ic * (hPlanck / (2 * eCharge)) / (2 * Real.pi) ∧
      josephsonDelta Ic hPlanck eCharge V₀ = 4 / 5 := by
  intro V₀ eCharge hPlanck Ic δ
  have hrel : (V₀ / 2) * Real.sqrt (1 - δ ^ 2) =
      Ic * (hPlanck / (2 * eCharge)) / (2 * Real.pi) := by
    dsimp [V₀, eCharge, hPlanck, Ic, δ]
    rw [show (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    field_simp [Real.pi_ne_zero]
  have hjd : josephsonDelta Ic hPlanck eCharge V₀ = 4 / 5 := by
    rw [josephsonDelta_eq_abs (by norm_num) (by norm_num) (by dsimp [δ]; norm_num) hrel]
    dsimp [δ]; norm_num
  exact ⟨by norm_num, by norm_num, mul_pos two_pos Real.pi_pos, by norm_num, hrel, hjd⟩

/-! ### Bounce Action, `δ`-Monotonicity, and Stationary Separation -/

/-- The single-instanton bounce action is symmetric in `δ`. -/
theorem bounceSingleActionOverHbar_neg (M γ X₀ hbar V₀ ωc δ : ℝ) :
    bounceSingleActionOverHbar M γ X₀ hbar V₀ ωc (-δ) =
      bounceSingleActionOverHbar M γ X₀ hbar V₀ ωc δ := by
  simp [bounceSingleActionOverHbar_def]

/-- Increasing `δ` in `[0, 1)` strictly decreases the single-instanton action `S_I / ħ`. -/
theorem bounceSingleActionOverHbar_strictAntiOn
    {M γ X₀ hbar V₀ ωc : ℝ}
    (hM : 0 < M) (hγ : 0 < γ) (hX₀ : 0 < X₀) (hh : 0 < hbar) (hV₀ : 0 < V₀) (hω : 0 < ωc) :
    StrictAntiOn (fun δ ↦ bounceSingleActionOverHbar M γ X₀ hbar V₀ ωc δ) (Set.Ico 0 1) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt; simp only [bounceSingleActionOverHbar_def]
  have hδ₂_abs : |δ₂| < 1 := abs_lt.mpr ⟨by linarith [hδ₂.1], hδ₂.2⟩
  have hs_lt : Real.sqrt (1 - δ₂ ^ 2) < Real.sqrt (1 - δ₁ ^ 2) :=
    Real.sqrt_lt_sqrt (one_sub_sq_pos hδ₂_abs).le (by nlinarith [hδ₁.1, hlt])
  have hden_pos : 0 < M * γ * X₀ ^ 2 * ωc := by positivity
  have harg_pos : 0 < Real.pi ^ 2 * V₀ * Real.sqrt (1 - δ₂ ^ 2) / (M * γ * X₀ ^ 2 * ωc) := by
    have := sqrt_one_sub_sq_pos hδ₂_abs; positivity
  have hlog := Real.log_lt_log harg_pos
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hs_lt (by positivity)) hden_pos)
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- Increasing `δ` in `[0, 1)` strictly decreases the total bounce action `S(T) / ħ`. -/
theorem bounceTotalActionOverHbar_strictAntiOn_delta
    {M γ X₀ hbar β ωc V₀ Vtilt T : ℝ}
    (hM : 0 < M) (hγ : 0 < γ) (hX₀ : 0 < X₀) (hh : 0 < hbar)
    (_hβ : 0 < β) (hω : 0 < ωc) (hV₀ : 0 < V₀) (_hT : T ∈ Set.Ioo 0 (hbar * β)) :
    StrictAntiOn (fun δ ↦ bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ T)
      (Set.Ico 0 1) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt; dsimp only
  simp only [bounceTotalActionOverHbar_def]
  have hsingle := bounceSingleActionOverHbar_strictAntiOn hM hγ hX₀ hh hV₀ hω hδ₁ hδ₂ hlt
  linarith

/-- For `|δ₁| < |δ₂| < 1`, the total bounce action `S(T) / ħ` strictly decreases with `|δ|`. -/
theorem bounceTotalActionOverHbar_strictAnti_of_abs_lt
    {M γ X₀ hbar β ωc V₀ Vtilt δ₁ δ₂ T : ℝ}
    (hM : 0 < M) (hγ : 0 < γ) (hX₀ : 0 < X₀) (hh : 0 < hbar)
    (hβ : 0 < β) (hω : 0 < ωc) (hV₀ : 0 < V₀) (hT : T ∈ Set.Ioo 0 (hbar * β))
    (hlt : |δ₁| < |δ₂|) (h₂ : |δ₂| < 1) :
    bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ₂ T <
      bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ₁ T := by
  have hsym : ∀ δ : ℝ,
      bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ T =
        bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt |δ| T := fun δ ↦ by
    simp only [bounceTotalActionOverHbar_def, bounceSingleActionOverHbar_def, sq_abs]
  rw [hsym δ₁, hsym δ₂]
  exact bounceTotalActionOverHbar_strictAntiOn_delta hM hγ hX₀ hh hβ hω hV₀ hT
    ⟨abs_nonneg δ₁, hlt.le.trans_lt h₂⟩ ⟨abs_nonneg δ₂, h₂⟩ hlt

private lemma sin_pi_T_pos {hbar β T : ℝ}
    (hh : 0 < hbar) (hβ : 0 < β) (hT : T ∈ Set.Ioo 0 (hbar * β)) :
    0 < Real.sin (Real.pi * T / (hbar * β)) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity [hT.1])
    ((div_lt_iff₀ (mul_pos hh hβ)).mpr (by nlinarith [hT.2, Real.pi_pos]))

/-- First derivative of `bounceTotalActionOverHbar` on `(0, ħβ)`. -/
theorem bounceTotalActionOverHbar_hasDerivAt
    {M γ X₀ hbar β ωc V₀ Vtilt δ T : ℝ}
    (hh : 0 < hbar) (hβ : 0 < β) (hω : 0 < ωc) (hT : T ∈ Set.Ioo 0 (hbar * β)) :
    HasDerivAt (bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ)
      ((M * γ * X₀ ^ 2 / (hbar ^ 2 * β)) *
        (Real.cos (Real.pi * T / (hbar * β)) / Real.sin (Real.pi * T / (hbar * β))) -
        2 * Real.pi * Vtilt / hbar) T := by
  have hfun : bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ = fun t ↦
      2 * bounceSingleActionOverHbar M γ X₀ hbar V₀ ωc δ +
        (M * γ * X₀ ^ 2 / (Real.pi * hbar)) *
          Real.log ((hbar * β * ωc / Real.pi) * Real.sin (Real.pi * t / (hbar * β))) -
        (2 * Real.pi * Vtilt / hbar) * t := by
    ext t; simp [bounceTotalActionOverHbar_def, bounceInteraction_def]
  rw [hfun]
  have hsin := sin_pi_T_pos hh hβ hT
  have hu := (hasDerivAt_const_mul_div Real.pi (hbar * β) T).sin.const_mul
    (hbar * β * ωc / Real.pi)
  have hA := ((hu.log (mul_pos (by positivity) hsin).ne').const_mul
    (M * γ * X₀ ^ 2 / (Real.pi * hbar))).const_add
    (2 * bounceSingleActionOverHbar M γ X₀ hbar V₀ ωc δ)
  have hB : HasDerivAt (fun t ↦ (2 * Real.pi * Vtilt / hbar) * t)
      (2 * Real.pi * Vtilt / hbar) T := by
    simpa using (hasDerivAt_id T).const_mul (2 * Real.pi * Vtilt / hbar)
  refine (hA.sub hB).congr_deriv ?_
  field_simp [hh.ne', hβ.ne', hω.ne', Real.pi_ne_zero, hsin.ne']

/-- Exact formula for `deriv (bounceTotalActionOverHbar ...)` on `(0, ħβ)`. -/
theorem bounceTotalActionOverHbar_deriv
    {M γ X₀ hbar β ωc V₀ Vtilt δ T : ℝ}
    (hh : 0 < hbar) (hβ : 0 < β) (hω : 0 < ωc) (hT : T ∈ Set.Ioo 0 (hbar * β)) :
    deriv (bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ) T =
      (M * γ * X₀ ^ 2 / (hbar ^ 2 * β)) *
        (Real.cos (Real.pi * T / (hbar * β)) / Real.sin (Real.pi * T / (hbar * β))) -
        2 * Real.pi * Vtilt / hbar :=
  (bounceTotalActionOverHbar_hasDerivAt hh hβ hω hT).deriv

/-- Second derivative of `bounceTotalActionOverHbar` on `(0, ħβ)`. -/
theorem bounceTotalActionOverHbar_hasDerivAt_deriv
    {M γ X₀ hbar β ωc V₀ Vtilt δ T : ℝ}
    (hh : 0 < hbar) (hβ : 0 < β) (hω : 0 < ωc) (hT : T ∈ Set.Ioo 0 (hbar * β)) :
    HasDerivAt (deriv (bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ))
      (-(M * γ * X₀ ^ 2 * Real.pi / (hbar ^ 3 * β ^ 2)) /
        Real.sin (Real.pi * T / (hbar * β)) ^ 2) T := by
  have hev : deriv (bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ) =ᶠ[𝓝 T] fun t ↦
      (M * γ * X₀ ^ 2 / (hbar ^ 2 * β)) *
        (Real.cos (Real.pi * t / (hbar * β)) / Real.sin (Real.pi * t / (hbar * β))) -
        2 * Real.pi * Vtilt / hbar :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hT)
      fun t ht ↦ bounceTotalActionOverHbar_deriv hh hβ hω ht
  have hsin_ne := (sin_pi_T_pos hh hβ hT).ne'
  have hlin := hasDerivAt_const_mul_div Real.pi (hbar * β) T
  have hquot := ((hlin.cos.div hlin.sin hsin_ne).const_mul
    (M * γ * X₀ ^ 2 / (hbar ^ 2 * β))).sub_const (2 * Real.pi * Vtilt / hbar)
  refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
  have hnum : (-Real.sin (Real.pi * T / (hbar * β)) * (Real.pi / (hbar * β)) *
        Real.sin (Real.pi * T / (hbar * β)) - Real.cos (Real.pi * T / (hbar * β)) *
        (Real.cos (Real.pi * T / (hbar * β)) * (Real.pi / (hbar * β)))) =
      -(Real.pi / (hbar * β)) := by
    linear_combination -(Real.pi / (hbar * β)) * Real.sin_sq_add_cos_sq (Real.pi * T / (hbar * β))
  rw [hnum]; field_simp [hh.ne', hβ.ne', hsin_ne]

private lemma bounceTotalActionOverHbar_deriv2_neg
    {M γ X₀ hbar β ωc V₀ Vtilt δ T : ℝ}
    (hM : 0 < M) (hγ : 0 < γ) (hX₀ : 0 < X₀) (hh : 0 < hbar) (hβ : 0 < β) (hω : 0 < ωc)
    (hT : T ∈ Set.Ioo 0 (hbar * β)) :
    deriv (deriv (bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ)) T < 0 := by
  rw [(bounceTotalActionOverHbar_hasDerivAt_deriv hh hβ hω hT).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
    (sq_pos_of_pos (sin_pi_T_pos hh hβ hT))

/-- The bounce action `bounceTotalActionOverHbar` is strictly concave on `(0, ħβ)`. -/
theorem bounceTotalActionOverHbar_strictConcaveOn
    {M γ X₀ hbar β ωc V₀ Vtilt δ : ℝ}
    (hM : 0 < M) (hγ : 0 < γ) (hX₀ : 0 < X₀) (hh : 0 < hbar) (hβ : 0 < β) (hω : 0 < ωc) :
    StrictConcaveOn ℝ (Set.Ioo 0 (hbar * β))
      (bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ) :=
  strictConcaveOn_of_deriv2_neg (convex_Ioo (0 : ℝ) (hbar * β))
    (fun T hT ↦
      (bounceTotalActionOverHbar_hasDerivAt hh hβ hω hT).continuousAt.continuousWithinAt)
    fun T hT ↦
      bounceTotalActionOverHbar_deriv2_neg hM hγ hX₀ hh hβ hω (by rwa [interior_Ioo] at hT)

/-- For `M, γ, X₀, hbar, β, ωc, Vtilt > 0`, there exists a unique stationary bounce separation
`T* ∈ (0, ħβ)`, in fact `T* ∈ (0, ħβ / 2)`, strictly maximizing `bounceTotalActionOverHbar`. -/
theorem bounceTotalActionOverHbar_exists_unique_stationary
    {M γ X₀ hbar β ωc V₀ Vtilt δ : ℝ}
    (hM : 0 < M) (hγ : 0 < γ) (hX₀ : 0 < X₀) (hh : 0 < hbar)
    (hβ : 0 < β) (hω : 0 < ωc) (hVt : 0 < Vtilt) :
    ∃ Tstar ∈ Set.Ioo 0 (hbar * β / 2),
      deriv (bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ) Tstar = 0 ∧
      (∀ T ∈ Set.Ioo 0 (hbar * β),
        deriv (bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ) T = 0 → T = Tstar) ∧
      (∀ T ∈ Set.Ioo 0 (hbar * β), T ≠ Tstar →
        bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ T <
          bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ Tstar) := by
  let f := bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ
  let K : ℝ := 2 * Real.pi * Vtilt * hbar * β / (M * γ * X₀ ^ 2)
  have hK : 0 < K := by positivity
  let Tstar : ℝ := (hbar * β / Real.pi) * Real.arctan K⁻¹
  have hTstar_mem_half : Tstar ∈ Set.Ioo 0 (hbar * β / 2) := by
    have hfac : 0 < hbar * β / Real.pi := by positivity
    exact ⟨mul_pos hfac (Real.arctan_pos.mpr (inv_pos.mpr hK)),
      (mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two _) hfac).trans_eq
        (by field_simp [Real.pi_ne_zero])⟩
  have hTstar_mem : Tstar ∈ Set.Ioo 0 (hbar * β) :=
    ⟨hTstar_mem_half.1, hTstar_mem_half.2.trans (by linarith [mul_pos hh hβ])⟩
  have hderiv_star : deriv f Tstar = 0 := by
    rw [bounceTotalActionOverHbar_deriv hh hβ hω hTstar_mem,
      show Real.pi * Tstar / (hbar * β) = Real.arctan K⁻¹ by
        dsimp [Tstar]; field_simp [hh.ne', hβ.ne', Real.pi_ne_zero],
      Real.cos_arctan, Real.sin_arctan]
    have hsq : Real.sqrt (1 + (K⁻¹) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [show (1 / Real.sqrt (1 + (K⁻¹) ^ 2)) / (K⁻¹ / Real.sqrt (1 + (K⁻¹) ^ 2)) = K by
      field_simp [hsq, hK.ne']]
    dsimp [K]; field_simp [hh.ne', hβ.ne', hM.ne', hγ.ne', hX₀.ne']; ring
  have hd_anti : StrictAntiOn (deriv f) (Set.Ioo 0 (hbar * β)) :=
    strictAntiOn_of_deriv_neg (convex_Ioo (0 : ℝ) (hbar * β))
      (fun T hT ↦
        (bounceTotalActionOverHbar_hasDerivAt_deriv hh hβ hω hT).continuousAt.continuousWithinAt)
      fun T hT ↦
        bounceTotalActionOverHbar_deriv2_neg hM hγ hX₀ hh hβ hω (by rwa [interior_Ioo] at hT)
  refine ⟨Tstar, hTstar_mem_half, hderiv_star,
    fun T hT hdT ↦ hd_anti.injOn hT hTstar_mem (hdT.trans hderiv_star.symm), fun T hT hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn f (Set.Ioc 0 Tstar) :=
      strictMonoOn_of_deriv_pos (convex_Ioc (0 : ℝ) Tstar)
        (fun t ht ↦ (bounceTotalActionOverHbar_hasDerivAt hh hβ hω
          ⟨ht.1, ht.2.trans_lt hTstar_mem.2⟩).continuousAt.continuousWithinAt)
        fun t ht ↦ by
          have ht' : t ∈ Set.Ioo 0 Tstar := by rwa [interior_Ioc] at ht
          rw [← hderiv_star]
          exact hd_anti ⟨ht'.1, ht'.2.trans hTstar_mem.2⟩ hTstar_mem ht'.2
    exact hmono ⟨hT.1, hlt.le⟩ ⟨hTstar_mem.1, le_rfl⟩ hlt
  · have hanti : StrictAntiOn f (Set.Ico Tstar (hbar * β)) :=
      strictAntiOn_of_deriv_neg (convex_Ico Tstar (hbar * β))
        (fun t ht ↦ (bounceTotalActionOverHbar_hasDerivAt hh hβ hω
          ⟨hTstar_mem.1.trans_le ht.1, ht.2⟩).continuousAt.continuousWithinAt)
        fun t ht ↦ by
          have ht' : t ∈ Set.Ioo Tstar (hbar * β) := by rwa [interior_Ico] at ht
          rw [← hderiv_star]
          exact hd_anti hTstar_mem ⟨hTstar_mem.1.trans ht'.1, ht'.2⟩ ht'.1
    exact hanti ⟨le_rfl, hTstar_mem.2⟩ ⟨hgt.le, hT.2⟩ hgt

/-- Non-degenerate witness in the tunneling regime (`δ = 4 / 5`, `V₀ = 1`, `Vtilt = 3 / 20`,
`M = γ = X₀ = hbar = β = ωc = 1`) proving existence and uniqueness of the stationary bounce
separation `Tstar ∈ (0, ħβ / 2)` maximizing `bounceTotalActionOverHbar`. -/
theorem bounceTotalActionOverHbar_stationary_witness :
    let M : ℝ := 1; let γ : ℝ := 1; let X₀ : ℝ := 1; let hbar : ℝ := 1
    let β : ℝ := 1; let ωc : ℝ := 1; let V₀ : ℝ := 1; let Vtilt : ℝ := 3 / 20
    let δ : ℝ := 4 / 5
    0 < M ∧ 0 < γ ∧ 0 < X₀ ∧ 0 < hbar ∧ 0 < β ∧ 0 < ωc ∧ 0 < V₀ ∧ 0 < Vtilt ∧
      2 * Vtilt < V₀ ∧ |δ| < criticalDelta V₀ Vtilt ∧
      ∃ Tstar ∈ Set.Ioo 0 (hbar * β / 2),
        deriv (bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ) Tstar = 0 ∧
        (∀ T ∈ Set.Ioo 0 (hbar * β),
          deriv (bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ) T = 0 → T = Tstar) ∧
        (∀ T ∈ Set.Ioo 0 (hbar * β), T ≠ Tstar →
          bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ T <
            bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ Tstar) := by
  intro M γ X₀ hbar β ωc V₀ Vtilt δ
  have hlt : |δ| < criticalDelta V₀ Vtilt := by
    dsimp [δ, V₀, Vtilt]; rw [criticalDelta_def, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
    rw [show (4 / 5 : ℝ) = Real.sqrt (16 / 25) by
      rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hlt,
    bounceTotalActionOverHbar_exists_unique_stationary
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩

/-- Counterexample to the literal double-`ħ` division in the dimensionless bounce action: with
positive parameters in the tunneling regime (`2 * Vtilt < V₀` and `|δ| < criticalDelta V₀ Vtilt`)
and `ħ = 2`, `bounceTotalActionOverHbarLit` differs from the dimensionally consistent
`bounceTotalActionOverHbar`. -/
theorem bounceTotalActionOverHbarLit_ne_repaired :
    let M : ℝ := 1; let γ : ℝ := 1; let X₀ : ℝ := 1; let hbar : ℝ := 2
    let β : ℝ := 1; let ωc : ℝ := Real.pi ^ 2; let V₀ : ℝ := 1; let Vtilt : ℝ := 1 / 4
    let δ : ℝ := 0; let T : ℝ := 1
    0 < M ∧ 0 < γ ∧ 0 < X₀ ∧ 0 < hbar ∧ 0 < β ∧ 0 < ωc ∧ 0 < V₀ ∧ 0 < Vtilt ∧
      2 * Vtilt < V₀ ∧ |δ| < criticalDelta V₀ Vtilt ∧
      0 < T ∧ T < hbar * β ∧
      bounceSingleActionOverHbar M γ X₀ hbar V₀ ωc δ ≠ 0 ∧
      bounceTotalActionOverHbarLit M γ X₀ hbar β ωc V₀ Vtilt δ T ≠
        bounceTotalActionOverHbar M γ X₀ hbar β ωc V₀ Vtilt δ T := by
  intro M γ X₀ hbar β ωc V₀ Vtilt δ T
  have hS : bounceSingleActionOverHbar M γ X₀ hbar V₀ ωc δ = 1 / (4 * Real.pi) := by
    rw [bounceSingleActionOverHbar_def]; dsimp [M, γ, X₀, hbar, V₀, ωc, δ]
    rw [show Real.pi ^ 2 * 1 * Real.sqrt (1 - 0 ^ 2) / (1 * 1 * 1 ^ 2 * Real.pi ^ 2) = 1 by
      rw [show (1 - (0 : ℝ) ^ 2) = 1 by norm_num, Real.sqrt_one]; field_simp [Real.pi_ne_zero],
      Real.log_one]; ring
  have hSne : bounceSingleActionOverHbar M γ X₀ hbar V₀ ωc δ ≠ 0 := by
    rw [hS]; exact one_div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hδc : |δ| < criticalDelta V₀ Vtilt := by
    dsimp [δ, V₀, Vtilt]; rw [criticalDelta_def]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    sq_pos_of_pos Real.pi_pos, by norm_num, by norm_num, by norm_num, hδc,
    by norm_num, by norm_num, hSne, ?_⟩
  intro heq; rw [bounceTotalActionOverHbarLit_def, bounceTotalActionOverHbar_def] at heq
  have h2 : 2 * bounceSingleActionOverHbar M γ X₀ hbar V₀ ωc δ / hbar =
      2 * bounceSingleActionOverHbar M γ X₀ hbar V₀ ωc δ := by linarith
  dsimp [hbar] at h2; exact hSne (by linarith)

end Papers.arxiv_2207_14407
