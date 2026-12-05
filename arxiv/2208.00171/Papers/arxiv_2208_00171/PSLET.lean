module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Klein-Gordon particles in
   G\"odel-type Som-Raychaudhuri cosmic string spacetime and the phenomenon of spacetime
   associated degeneracies", arXiv:2208.00171 (v1), https://arxiv.org/abs/2208.00171, DOI:
   https://doi.org/10.1088/1402-4896/aca72b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Pseudo-Perturbative Shifted-`ℓ` Expansion Technique (PSLET)

Formalizes Section 4 and the Appendix of Omar Mustafa (`arXiv:2208.00171v1`,
`Phys. Scr. 98 (2023) 015302`) using standard Lean axioms:

1. Shifted-`ℓ` coordinate transformation, `O(t⁵)` Taylor expansion, and ODE change of variables.
2. Perturbation couplings `ε₁..ε₄`, `δ₁..δ₆`, grouping by `ℓ̆^(-1/2)`, and `α₁, α₂` formulas.
3. PSLET energy equations, stationarity `dE₀/dr₀ = 0`, `β`/`ω` selection, Cornell specialization,
   and exact vanishing `E₁ = E₂ = E₃ = 0` for the harmonic oscillator and 2D Coulomb potentials.
   (The scaled Hermite Fock basis and 4th-order Rayleigh–Schrödinger proofs reside in
   `PSLETBasis.lean` and `PSLETPerturbation.lean`.)
-/

public section
noncomputable section
open Asymptotics Filter Topology
namespace Papers.arxiv_2208_00171

/-! ### 1. Shifted-`ℓ` Coordinate Transformation and Taylor Expansions -/
/-- Effective angular-momentum parameter in dimension `D`. -/
def psletEllD (D ℓ : ℝ) : ℝ := ℓ + (D - 3) / 2
theorem psletEllD_def (D ℓ : ℝ) : psletEllD D ℓ = ℓ + (D - 3) / 2 := psletEllD.eq_1 D ℓ
/-- Shifted angular-momentum parameter `ℓ̆ = ℓ_D - β`. -/
def psletEllBar (D ℓ β : ℝ) : ℝ := psletEllD D ℓ - β
theorem psletEllBar_def (D ℓ β : ℝ) : psletEllBar D ℓ β = psletEllD D ℓ - β :=
  psletEllBar.eq_1 D ℓ β
/-- Shifted-`ℓ` centrifugal decomposition identity. -/
theorem psletEllD_centrifugal (D ℓ β : ℝ) :
    psletEllD D ℓ * (psletEllD D ℓ + 1) =
      psletEllBar D ℓ β ^ 2 + psletEllBar D ℓ β * (2 * β + 1) + β * (β + 1) := by
  rw [psletEllBar_def, psletEllD_def]; ring
/-- In dimension `D = 1`, the effective angular momentum is `ℓ - 1`. -/
theorem psletEllD_one (ℓ : ℝ) : psletEllD 1 ℓ = ℓ - 1 := by rw [psletEllD_def]; ring
/-- In dimension `D = 1`, the centrifugal factor vanishes for `ℓ = 0` and `ℓ = 1`. -/
theorem psletEllD_one_parity {ℓ : ℝ} (h : ℓ = 0 ∨ ℓ = 1) :
    psletEllD 1 ℓ * (psletEllD 1 ℓ + 1) = 0 := by
  rcases h with rfl | rfl <;> norm_num [psletEllD_def]
/-- In dimension `D = 2`, the effective parameter for `|ℓ|` gives centrifugal factor `ℓ² - 1/4`. -/
theorem psletEllD_two_abs (ℓ : ℝ) :
    psletEllD 2 |ℓ| = |ℓ| - 1 / 2 ∧ psletEllD 2 |ℓ| * (psletEllD 2 |ℓ| + 1) = ℓ ^ 2 - 1 / 4 := by
  rw [psletEllD_def]; exact ⟨by ring, by nlinarith [sq_abs ℓ]⟩
/-- In dimension `D = 3`, the effective angular momentum equals `ℓ`. -/
theorem psletEllD_three (ℓ : ℝ) : psletEllD 3 ℓ = ℓ := by rw [psletEllD_def]; ring
/-- Exact algebraic remainder for the order-4 Taylor polynomial of `(1 + u)⁻²`. -/
theorem inv_one_add_sq_sub_poly4 {u : ℝ} (hu : 1 + u ≠ 0) :
    ((1 + u) ^ 2)⁻¹ - (1 - 2 * u + 3 * u ^ 2 - 4 * u ^ 3 + 5 * u ^ 4) =
      -(6 * u ^ 5 + 5 * u ^ 6) / (1 + u) ^ 2 := by field_simp [hu]; ring
/-- Exact algebraic remainder for the order-6 Taylor polynomial of `(1 + u)⁻²`. -/
theorem inv_one_add_sq_sub_poly6 {u : ℝ} (hu : 1 + u ≠ 0) :
    ((1 + u) ^ 2)⁻¹ - (1 - 2 * u + 3 * u ^ 2 - 4 * u ^ 3 + 5 * u ^ 4 - 6 * u ^ 5 + 7 * u ^ 6) =
      -(8 * u ^ 7 + 7 * u ^ 8) / (1 + u) ^ 2 := by field_simp [hu]; ring

/-- The order-4 Taylor expansion of `(1 + t x)⁻²` has `O(t⁵)` error as `t → 0`. -/
theorem rpow_neg_two_sub_poly4_isBigO (x : ℝ) :
    (fun t : ℝ ↦ (1 + t * x) ^ (-2 : ℝ) -
        (1 - 2 * t * x + 3 * t ^ 2 * x ^ 2 - 4 * t ^ 3 * x ^ 3 + 5 * t ^ 4 * x ^ 4))
      =O[𝓝 0] (fun t ↦ t ^ 5) := by
  refine IsBigO.of_bound (4 * (6 * |x| ^ 5 + 5 * |x| ^ 6)) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < min 1 (1 / (2 * (|x| + 1))))]
    with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have ht1 : |t| ≤ 1 := (ht.trans_le (min_le_left _ _)).le
  have htx : |t * x| ≤ 1 / 2 := by
    rw [abs_mul, mul_comm]; refine (mul_le_mul_of_nonneg_left
      (ht.trans_le (min_le_right _ _)).le (abs_nonneg x)).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith [abs_nonneg x]
  have hu : 0 < 1 + t * x := by linarith [(abs_le.mp htx).1]
  have hsub : (1 + t * x) ^ (-2 : ℝ) - (1 - 2 * t * x + 3 * t ^ 2 * x ^ 2 - 4 * t ^ 3 * x ^ 3 +
      5 * t ^ 4 * x ^ 4) = -(6 * (t * x) ^ 5 + 5 * (t * x) ^ 6) / (1 + t * x) ^ 2 := by
    rw [Real.rpow_neg hu.le, Real.rpow_two, ← inv_one_add_sq_sub_poly4 hu.ne']; ring
  rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_pow, abs_pow, abs_of_pos hu]
  have ht6 : |t| ^ 6 ≤ |t| ^ 5 := pow_succ |t| 5 ▸ mul_le_of_le_one_right (by positivity) ht1
  have hnum : |6 * (t * x) ^ 5 + 5 * (t * x) ^ 6| ≤ (6 * |x| ^ 5 + 5 * |x| ^ 6) * |t| ^ 5 := by
    refine (abs_add_le _ _).trans ?_; simp only [abs_mul, abs_pow, mul_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    nlinarith [pow_nonneg (abs_nonneg x) 6]
  exact (div_le_div₀ (by positivity) hnum (by norm_num)
    (by nlinarith [(abs_le.mp htx).1] : (1 / 4 : ℝ) ≤ (1 + t * x) ^ 2)).trans_eq (by ring)

/-- Counterexample refuting the `+4 t³ x³` sign error in the inverse-square expansion. -/
theorem rpow_neg_two_paper_counterexample :
    ¬ ((fun t : ℝ ↦ (1 + t * 1) ^ (-2 : ℝ) -
        (1 - 2 * t * 1 + 3 * t ^ 2 * 1 ^ 2 + 4 * t ^ 3 * 1 ^ 3)) =O[𝓝 0] (fun t ↦ t ^ 4)) ∧
      |(1 + (1 / 2 : ℝ) * 1) ^ (-2 : ℝ) -
        (1 - 2 * (1 / 2 : ℝ) * 1 + 3 * (1 / 2 : ℝ) ^ 2 * 1 ^ 2 +
          4 * (1 / 2 : ℝ) ^ 3 * 1 ^ 3)| = 29 / 36 := by
  refine ⟨fun hbig ↦ ?_, by rw [show (1 + (1 / 2 : ℝ) * 1) = (3 / 2 : ℝ) by norm_num,
    Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num⟩
  have h4 : (fun t : ℝ ↦ (1 + t * 1) ^ (-2 : ℝ) - (1 - 2 * t * 1 + 3 * t ^ 2 * 1 ^ 2 -
      4 * t ^ 3 * 1 ^ 3 + 5 * t ^ 4 * 1 ^ 4)) =O[𝓝 0] (fun t ↦ t ^ 4) := by
    refine (rpow_neg_two_sub_poly4_isBigO 1).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [Metric.ball_mem_nhds 0 one_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    simp only [Real.norm_eq_abs, abs_pow, one_mul]; nlinarith [pow_nonneg (abs_nonneg t) 4, ht.le]
  have hlead : (fun t : ℝ ↦ 8 * t ^ 3) =O[𝓝 0] (fun t ↦ t ^ 4) := by
    convert (h4.sub hbig).add ((isBigO_refl (fun t : ℝ ↦ t ^ 4) (𝓝 0)).const_mul_left 5) using 1
    ext t; ring
  rcases hlead.bound with ⟨C, hC⟩; rcases Metric.eventually_nhds_iff.mp hC with ⟨δ, hδ, hball⟩
  set t : ℝ := min (δ / 2) (1 / (|C| + 1))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have hbd : ‖8 * t ^ 3‖ ≤ C * ‖t ^ 4‖ := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos ht_pos] at hbd
  have hc : C * t < 1 := (mul_le_mul_of_nonneg_right (le_abs_self C) ht_pos.le).trans_lt <|
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C)).trans_lt
      (by rw [mul_one_div, div_lt_one (by positivity)]; linarith [abs_nonneg C])
  nlinarith [pow_pos ht_pos 3]

/-- Exact ODE change of variables `r = r₀ (1 + x / √ℓ̆)` with potential scale `Q`. -/
theorem pslet_ode_change_of_vars {lbar r₀ Q β E r : ℝ} {V ψ : ℝ → ℝ}
    (hℓ : 0 < lbar) (hr₀ : 0 < r₀) (hQ : Q ≠ 0) (hr : 0 < r)
    (hψ1 : Differentiable ℝ ψ) (hψ2 : Differentiable ℝ (deriv ψ)) :
    let Φ := fun y ↦ ψ ((Real.sqrt lbar / r₀) * (y - r₀))
    let x := (Real.sqrt lbar / r₀) * (r - r₀)
    (-deriv (deriv Φ) r +
        ((lbar ^ 2 + lbar * (2 * β + 1) + β * (β + 1)) / r ^ 2 + V r) * Φ r = E * Φ r) ↔
      (-deriv (deriv ψ) x +
          ((lbar + (2 * β + 1) + β * (β + 1) / lbar) * (1 + x / Real.sqrt lbar) ^ (-2 : ℝ) +
            (r₀ ^ 2 * lbar / Q) * ((Q / lbar ^ 2) * V (r₀ * (1 + x / Real.sqrt lbar)))) * ψ x =
        (r₀ ^ 2 * lbar / Q) * ((Q / lbar ^ 2) * E) * ψ x) := by
  dsimp only; set s : ℝ := Real.sqrt lbar / r₀; set x : ℝ := s * (r - r₀)
  have hs_sq : s ^ 2 = lbar / r₀ ^ 2 := by dsimp [s]; rw [div_pow, Real.sq_sqrt hℓ.le]
  have hx_r : r₀ * (1 + x / Real.sqrt lbar) = r := by
    dsimp [x, s]; field_simp [(Real.sqrt_pos.mpr hℓ).ne', hr₀.ne']; ring
  have h1x : 0 < 1 + x / Real.sqrt lbar := by nlinarith [hx_r]
  have hlin (y : ℝ) : HasDerivAt (fun z ↦ s * (z - r₀)) s y := by
    simpa using ((hasDerivAt_id y).sub_const r₀).const_mul s
  have hd1 : deriv (fun z ↦ ψ (s * (z - r₀))) = fun z ↦ s * deriv ψ (s * (z - r₀)) :=
    funext fun y ↦ (((hψ1 _).hasDerivAt.comp y (hlin y)).deriv).trans (mul_comm _ _)
  have hd2 : deriv (deriv (fun z ↦ ψ (s * (z - r₀)))) r = s ^ 2 * deriv (deriv ψ) x := by
    rw [hd1]; exact (((hψ2 _).hasDerivAt.comp r (hlin r)).const_mul s).deriv.trans (by ring)
  rw [hd2, hx_r, Real.rpow_neg h1x.le, Real.rpow_two,
    show r ^ 2 = r₀ ^ 2 * (1 + x / Real.sqrt lbar) ^ 2 by rw [← hx_r, mul_pow], hs_sq]
  constructor <;> intro h
  · convert congrArg ((r₀ ^ 2 / lbar) * ·) h using 1 <;> field_simp [hℓ.ne', hr₀.ne', h1x.ne', hQ]
  · convert congrArg ((lbar / r₀ ^ 2) * ·) h using 1 <;> field_simp [hℓ.ne', hr₀.ne', h1x.ne', hQ]

/-! ### 2. Perturbation Coefficients, Grouping and Counterexamples -/
/-- Repaired first-order linear coefficient `ε₁ = -2 (2 β + 1)`. -/
def psletEps1 (β : ℝ) : ℝ := -2 * (2 * β + 1)
/-- Repaired second-order quadratic coefficient `ε₂ = 3 (2 β + 1)`. -/
def psletEps2 (β : ℝ) : ℝ := 3 * (2 * β + 1)
/-- First-order cubic coefficient `ε₃ = -4 + r₀⁵ V'''(r₀) / (6 Q)`. -/
def psletEps3 (r₀ Q V3 : ℝ) : ℝ := -4 + r₀ ^ 5 * V3 / (6 * Q)
/-- Second-order quartic coefficient `ε₄ = 5 + r₀⁶ V⁽⁴⁾(r₀) / (24 Q)`. -/
def psletEps4 (r₀ Q V4 : ℝ) : ℝ := 5 + r₀ ^ 6 * V4 / (24 * Q)
/-- Repaired third-order linear coefficient `δ₁ = -2 β (β + 1)`. -/
def psletDelta1 (β : ℝ) : ℝ := -2 * (β * (β + 1))
/-- Repaired fourth-order quadratic coefficient `δ₂ = 3 β (β + 1)`. -/
def psletDelta2 (β : ℝ) : ℝ := 3 * (β * (β + 1))
/-- Repaired third-order cubic coefficient `δ₃ = -4 (2 β + 1)`. -/
def psletDelta3 (β : ℝ) : ℝ := -4 * (2 * β + 1)
/-- Repaired fourth-order quartic coefficient `δ₄ = 5 (2 β + 1)`. -/
def psletDelta4 (β : ℝ) : ℝ := 5 * (2 * β + 1)
/-- Third-order quintic coefficient `δ₅ = -6 + r₀⁷ V⁽⁵⁾(r₀) / (120 Q)`. -/
def psletDelta5 (r₀ Q V5 : ℝ) : ℝ := -6 + r₀ ^ 7 * V5 / (120 * Q)
/-- Repaired fourth-order sextic coefficient `δ₆ = 7 + r₀⁸ V⁽⁶⁾(r₀) / (720 Q)`. -/
def psletDelta6 (r₀ Q V6 : ℝ) : ℝ := 7 + r₀ ^ 8 * V6 / (720 * Q)
/-- Literal source sextic coefficient with `120 Q` in the denominator. -/
def psletDelta6Paper (r₀ Q V6 : ℝ) : ℝ := 7 + r₀ ^ 8 * V6 / (120 * Q)
/-- Dimensionless perturbation coupling `e_j = ε_j / ω ^ (j / 2)`. -/
def psletE (ω : ℝ) (j : ℕ) (εj : ℝ) : ℝ := εj / ω ^ ((j : ℝ) / 2)
/-- Dimensionless perturbation coupling `d_i = δ_i / ω ^ (i / 2)`. -/
def psletD (ω : ℝ) (i : ℕ) (δi : ℝ) : ℝ := δi / ω ^ ((i : ℝ) / 2)
/-- Second-order Rayleigh–Schrödinger energy coefficient `α₁`. -/
def psletAlpha1 (k : ℕ) (ω e₁ e₂ e₃ e₄ : ℝ) : ℝ :=
  ((1 + 2 * (k : ℝ)) * e₂ + 3 * (1 + 2 * (k : ℝ) + 2 * (k : ℝ) ^ 2) * e₄) -
    (1 / ω) * (e₁ ^ 2 + 6 * (1 + 2 * (k : ℝ)) * e₁ * e₃ +
      (11 + 30 * (k : ℝ) + 30 * (k : ℝ) ^ 2) * e₃ ^ 2)
/-- Repaired fourth-order Rayleigh–Schrödinger energy coefficient `α₂`. -/
def psletAlpha2 (k : ℕ) (ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ) : ℝ :=
  let kr : ℝ := k
  ((1 + 2 * kr) * d₂ + 3 * (1 + 2 * kr + 2 * kr ^ 2) * d₄ +
      5 * (3 + 8 * kr + 6 * kr ^ 2 + 4 * kr ^ 3) * d₆) -
    (1 / ω) * ((1 + 2 * kr) * e₂ ^ 2 + 12 * (1 + 2 * kr + 2 * kr ^ 2) * e₂ * e₄ + 2 * e₁ * d₁ +
      2 * (21 + 59 * kr + 51 * kr ^ 2 + 34 * kr ^ 3) * e₄ ^ 2 + 6 * (1 + 2 * kr) * e₁ * d₃ +
      30 * (1 + 2 * kr + 2 * kr ^ 2) * e₁ * d₅ + 6 * (1 + 2 * kr) * e₃ * d₁ +
      2 * (11 + 30 * kr + 30 * kr ^ 2) * e₃ * d₃ +
      10 * (13 + 40 * kr + 42 * kr ^ 2 + 28 * kr ^ 3) * e₃ * d₅) +
    (1 / ω ^ 2) * (4 * e₁ ^ 2 * e₂ + 36 * (1 + 2 * kr) * e₁ * e₂ * e₃ +
      8 * (11 + 30 * kr + 30 * kr ^ 2) * e₂ * e₃ ^ 2 + 24 * (1 + 2 * kr) * e₁ ^ 2 * e₄ +
      8 * (31 + 78 * kr + 78 * kr ^ 2) * e₁ * e₃ * e₄ +
      12 * (57 + 189 * kr + 225 * kr ^ 2 + 150 * kr ^ 3) * e₃ ^ 2 * e₄) -
    (1 / ω ^ 3) * (8 * e₁ ^ 3 * e₃ + 108 * (1 + 2 * kr) * e₁ ^ 2 * e₃ ^ 2 +
      48 * (11 + 30 * kr + 30 * kr ^ 2) * e₁ * e₃ ^ 3 +
      30 * (31 + 109 * kr + 141 * kr ^ 2 + 94 * kr ^ 3) * e₃ ^ 4)
/-- Literal source fourth-order coefficient containing the `e₁ e₂ e₄` misprint. -/
def psletAlpha2Paper (k : ℕ) (ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ) : ℝ :=
  psletAlpha2 k ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ -
    (1 / ω ^ 2) * (8 * (31 + 78 * (k : ℝ) + 78 * (k : ℝ) ^ 2) * e₁ * e₃ * e₄) +
    (1 / ω ^ 2) * (8 * (31 + 78 * (k : ℝ) + 78 * (k : ℝ) ^ 2) * e₁ * e₂ * e₄)

theorem psletEps1_def (β : ℝ) : psletEps1 β = -2 * (2 * β + 1) := psletEps1.eq_1 β
theorem psletEps2_def (β : ℝ) : psletEps2 β = 3 * (2 * β + 1) := psletEps2.eq_1 β
theorem psletEps3_def (r₀ Q V3 : ℝ) : psletEps3 r₀ Q V3 = -4 + r₀ ^ 5 * V3 / (6 * Q) :=
  psletEps3.eq_1 r₀ Q V3
theorem psletEps4_def (r₀ Q V4 : ℝ) : psletEps4 r₀ Q V4 = 5 + r₀ ^ 6 * V4 / (24 * Q) :=
  psletEps4.eq_1 r₀ Q V4
theorem psletDelta1_def (β : ℝ) : psletDelta1 β = -2 * (β * (β + 1)) := psletDelta1.eq_1 β
theorem psletDelta2_def (β : ℝ) : psletDelta2 β = 3 * (β * (β + 1)) := psletDelta2.eq_1 β
theorem psletDelta3_def (β : ℝ) : psletDelta3 β = -4 * (2 * β + 1) := psletDelta3.eq_1 β
theorem psletDelta4_def (β : ℝ) : psletDelta4 β = 5 * (2 * β + 1) := psletDelta4.eq_1 β
theorem psletDelta5_def (r₀ Q V5 : ℝ) : psletDelta5 r₀ Q V5 = -6 + r₀ ^ 7 * V5 / (120 * Q) :=
  psletDelta5.eq_1 r₀ Q V5
theorem psletDelta6_def (r₀ Q V6 : ℝ) : psletDelta6 r₀ Q V6 = 7 + r₀ ^ 8 * V6 / (720 * Q) :=
  psletDelta6.eq_1 r₀ Q V6
theorem psletDelta6Paper_def (r₀ Q V6 : ℝ) :
    psletDelta6Paper r₀ Q V6 = 7 + r₀ ^ 8 * V6 / (120 * Q) := psletDelta6Paper.eq_1 r₀ Q V6
theorem psletE_def (ω : ℝ) (j : ℕ) (εj : ℝ) : psletE ω j εj = εj / ω ^ ((j : ℝ) / 2) :=
  psletE.eq_1 ω j εj
theorem psletD_def (ω : ℝ) (i : ℕ) (δi : ℝ) : psletD ω i δi = δi / ω ^ ((i : ℝ) / 2) :=
  psletD.eq_1 ω i δi
theorem psletAlpha1_def (k : ℕ) (ω e₁ e₂ e₃ e₄ : ℝ) :
    psletAlpha1 k ω e₁ e₂ e₃ e₄ =
      ((1 + 2 * (k : ℝ)) * e₂ + 3 * (1 + 2 * (k : ℝ) + 2 * (k : ℝ) ^ 2) * e₄) -
        (1 / ω) * (e₁ ^ 2 + 6 * (1 + 2 * (k : ℝ)) * e₁ * e₃ +
          (11 + 30 * (k : ℝ) + 30 * (k : ℝ) ^ 2) * e₃ ^ 2) := psletAlpha1.eq_1 k ω e₁ e₂ e₃ e₄
theorem psletAlpha2_def (k : ℕ) (ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ) :
    psletAlpha2 k ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ =
      let kr : ℝ := k
      ((1 + 2 * kr) * d₂ + 3 * (1 + 2 * kr + 2 * kr ^ 2) * d₄ +
          5 * (3 + 8 * kr + 6 * kr ^ 2 + 4 * kr ^ 3) * d₆) -
        (1 / ω) * ((1 + 2 * kr) * e₂ ^ 2 + 12 * (1 + 2 * kr + 2 * kr ^ 2) * e₂ * e₄ +
          2 * e₁ * d₁ + 2 * (21 + 59 * kr + 51 * kr ^ 2 + 34 * kr ^ 3) * e₄ ^ 2 +
          6 * (1 + 2 * kr) * e₁ * d₃ + 30 * (1 + 2 * kr + 2 * kr ^ 2) * e₁ * d₅ +
          6 * (1 + 2 * kr) * e₃ * d₁ + 2 * (11 + 30 * kr + 30 * kr ^ 2) * e₃ * d₃ +
          10 * (13 + 40 * kr + 42 * kr ^ 2 + 28 * kr ^ 3) * e₃ * d₅) +
        (1 / ω ^ 2) * (4 * e₁ ^ 2 * e₂ + 36 * (1 + 2 * kr) * e₁ * e₂ * e₃ +
          8 * (11 + 30 * kr + 30 * kr ^ 2) * e₂ * e₃ ^ 2 + 24 * (1 + 2 * kr) * e₁ ^ 2 * e₄ +
          8 * (31 + 78 * kr + 78 * kr ^ 2) * e₁ * e₃ * e₄ +
          12 * (57 + 189 * kr + 225 * kr ^ 2 + 150 * kr ^ 3) * e₃ ^ 2 * e₄) -
        (1 / ω ^ 3) * (8 * e₁ ^ 3 * e₃ + 108 * (1 + 2 * kr) * e₁ ^ 2 * e₃ ^ 2 +
          48 * (11 + 30 * kr + 30 * kr ^ 2) * e₁ * e₃ ^ 3 +
          30 * (31 + 109 * kr + 141 * kr ^ 2 + 94 * kr ^ 3) * e₃ ^ 4) :=
  psletAlpha2.eq_1 k ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆

/-- Grouping the centrifugal and Taylor potential expansion by powers of `t = ℓ̆^(-1/2)`. -/
theorem pslet_potential_grouping {t x r₀ Q β ω V0 V1 V2 V3 V4 V5 V6 : ℝ}
    (ht : t ≠ 0) (hQ : Q ≠ 0)
    (hr0 : r₀ ^ 3 * V1 / (2 * Q) = 1) (hω : ω ^ 2 / 4 = 3 + r₀ ^ 4 * V2 / (2 * Q)) :
    (t⁻¹ ^ 2 + (2 * β + 1) + β * (β + 1) * t ^ 2) *
        (1 - 2 * t * x + 3 * t ^ 2 * x ^ 2 - 4 * t ^ 3 * x ^ 3 + 5 * t ^ 4 * x ^ 4 -
          6 * t ^ 5 * x ^ 5 + 7 * t ^ 6 * x ^ 6) +
      (r₀ ^ 2 * t⁻¹ ^ 2 / Q) *
        (V0 + V1 * (r₀ * t * x) + V2 / 2 * (r₀ * t * x) ^ 2 + V3 / 6 * (r₀ * t * x) ^ 3 +
          V4 / 24 * (r₀ * t * x) ^ 4 + V5 / 120 * (r₀ * t * x) ^ 5 +
          V6 / 720 * (r₀ * t * x) ^ 6) =
      t⁻¹ ^ 2 * (1 + r₀ ^ 2 * V0 / Q) + ((2 * β + 1) + (1 / 4) * ω ^ 2 * x ^ 2) +
        t * (psletEps1 β * x + psletEps3 r₀ Q V3 * x ^ 3) +
        t ^ 2 * (psletEps2 β * x ^ 2 + psletEps4 r₀ Q V4 * x ^ 4 + β * (β + 1)) +
        t ^ 3 * (psletDelta1 β * x + psletDelta3 β * x ^ 3 + psletDelta5 r₀ Q V5 * x ^ 5) +
        t ^ 4 * (psletDelta2 β * x ^ 2 + psletDelta4 β * x ^ 4 + psletDelta6 r₀ Q V6 * x ^ 6) +
        t ^ 5 * (((-6 * (2 * β + 1) * x ^ 5 - 4 * (β * (β + 1)) * x ^ 3) +
            t * (7 * (2 * β + 1) * x ^ 6 + 5 * (β * (β + 1)) * x ^ 4)) +
          t ^ 2 * (-6 * (β * (β + 1)) * x ^ 5 + t * (7 * (β * (β + 1)) * x ^ 6))) := by
  have hV1 : r₀ ^ 3 * V1 / Q = 2 := by
    rw [show r₀ ^ 3 * V1 / Q = 2 * (r₀ ^ 3 * V1 / (2 * Q)) by ring, hr0]; ring
  have hV2 : r₀ ^ 4 * V2 / (2 * Q) = ω ^ 2 / 4 - 3 := by linarith
  simp only [psletEps1, psletEps2, psletEps3, psletEps4, psletDelta1, psletDelta2, psletDelta3,
    psletDelta4, psletDelta5, psletDelta6]
  have h_eq : (r₀ ^ 2 * t⁻¹ ^ 2 / Q) * (V0 + V1 * (r₀ * t * x) + V2 / 2 * (r₀ * t * x) ^ 2 +
      V3 / 6 * (r₀ * t * x) ^ 3 + V4 / 24 * (r₀ * t * x) ^ 4 + V5 / 120 * (r₀ * t * x) ^ 5 +
      V6 / 720 * (r₀ * t * x) ^ 6) = t⁻¹ ^ 2 * (r₀ ^ 2 * V0 / Q) + (r₀ ^ 3 * V1 / Q) * t⁻¹ * x +
      (r₀ ^ 4 * V2 / (2 * Q)) * x ^ 2 + t * (r₀ ^ 5 * V3 / (6 * Q) * x ^ 3) +
      t ^ 2 * (r₀ ^ 6 * V4 / (24 * Q) * x ^ 4) + t ^ 3 * (r₀ ^ 7 * V5 / (120 * Q) * x ^ 5) +
      t ^ 4 * (r₀ ^ 8 * V6 / (720 * Q) * x ^ 6) := by field_simp [ht, hQ]
  rw [h_eq, hV1, hV2]; field_simp [ht, hQ]; ring

/-- Counterexample showing the `120 Q` denominator in `δ₆` disagrees with `6! Q = 720 Q`. -/
theorem psletDelta6Paper_counterexample :
    psletDelta6 1 1 720 = 8 ∧ psletDelta6Paper 1 1 720 = 13 ∧
      psletDelta6 1 1 720 ≠ psletDelta6Paper 1 1 720 := by norm_num [psletDelta6, psletDelta6Paper]
/-- Counterexample showing the `e₁ e₂ e₄` term in `α₂` differs from `e₁ e₃ e₄` by `248`. -/
theorem psletAlpha2Paper_counterexample :
    psletAlpha2 0 1 1 0 1 1 0 0 0 0 0 0 = -660 ∧
      psletAlpha2Paper 0 1 1 0 1 1 0 0 0 0 0 0 = -908 ∧
      psletAlpha2 0 1 1 0 1 1 0 0 0 0 0 0 - psletAlpha2Paper 0 1 1 0 1 1 0 0 0 0 0 0 = 248 := by
  norm_num [psletAlpha2, psletAlpha2Paper]
/-- Counterexample showing `-4 β` disagrees with `psletEps1 β = -2 (2 β + 1)` at `β = 0`. -/
theorem psletAppendixBeta_counterexample :
    psletEps1 0 = -2 ∧ (-4 * (0 : ℝ)) = 0 ∧ psletEps1 0 ≠ -4 * (0 : ℝ) := by norm_num [psletEps1]

/-! ### 3. PSLET Energy Equations, Cornell Specialization and Exact Solvability -/

/-- Zeroth-order PSLET energy `E₀ = Q / r₀² + V(r₀)`. -/
def psletEnergy0 (Q r₀ V0 : ℝ) : ℝ := Q / r₀ ^ 2 + V0
/-- First-order PSLET energy correction `E₁ = (Q / r₀²) (2 β + 1 + (k + 1/2) ω)`. -/
def psletEnergy1 (Q r₀ ω β : ℝ) (k : ℕ) : ℝ := (Q / r₀ ^ 2) * (2 * β + 1 + ((k : ℝ) + 1 / 2) * ω)
/-- Second-order PSLET energy correction `E₂ = (Q / r₀²) (β (β + 1) + α₁)`. -/
def psletEnergy2 (Q r₀ β α₁ : ℝ) : ℝ := (Q / r₀ ^ 2) * (β * (β + 1) + α₁)
/-- Third-order PSLET energy correction `E₃ = (Q / r₀²) α₂`. -/
def psletEnergy3 (Q r₀ α₂ : ℝ) : ℝ := (Q / r₀ ^ 2) * α₂
/-- Total PSLET energy expansion through third order after setting `Q = ℓ̆²` and `E₁ = 0`. -/
def psletTotalEnergy (lbar r₀ V0 β α₁ α₂ : ℝ) : ℝ :=
  psletEnergy0 (lbar ^ 2) r₀ V0 + (1 / r₀ ^ 2) * (β * (β + 1) + α₁) + α₂ / (lbar * r₀ ^ 2)
/-- Effective radial Cornell-type potential `V_eff(r) = Ω̃² r² + 2 m a r + 2 m b / r`. -/
def psletCornellV (Omtilde m a b r : ℝ) : ℝ := Omtilde ^ 2 * r ^ 2 + 2 * m * a * r + 2 * m * b / r

theorem psletEnergy0_def (Q r₀ V0 : ℝ) : psletEnergy0 Q r₀ V0 = Q / r₀ ^ 2 + V0 :=
  psletEnergy0.eq_1 Q r₀ V0
theorem psletEnergy1_def (Q r₀ ω β : ℝ) (k : ℕ) :
    psletEnergy1 Q r₀ ω β k = (Q / r₀ ^ 2) * (2 * β + 1 + ((k : ℝ) + 1 / 2) * ω) :=
  psletEnergy1.eq_1 Q r₀ ω β k
theorem psletEnergy2_def (Q r₀ β α₁ : ℝ) :
    psletEnergy2 Q r₀ β α₁ = (Q / r₀ ^ 2) * (β * (β + 1) + α₁) := psletEnergy2.eq_1 Q r₀ β α₁
theorem psletEnergy3_def (Q r₀ α₂ : ℝ) : psletEnergy3 Q r₀ α₂ = (Q / r₀ ^ 2) * α₂ :=
  psletEnergy3.eq_1 Q r₀ α₂
theorem psletTotalEnergy_def (lbar r₀ V0 β α₁ α₂ : ℝ) :
    psletTotalEnergy lbar r₀ V0 β α₁ α₂ =
      psletEnergy0 (lbar ^ 2) r₀ V0 + (1 / r₀ ^ 2) * (β * (β + 1) + α₁) +
        α₂ / (lbar * r₀ ^ 2) := psletTotalEnergy.eq_1 lbar r₀ V0 β α₁ α₂
theorem psletCornellV_def (Omtilde m a b r : ℝ) :
    psletCornellV Omtilde m a b r =
      Omtilde ^ 2 * r ^ 2 + 2 * m * a * r + 2 * m * b / r := psletCornellV.eq_1 Omtilde m a b r

/-- Vanishing of the first-order correction `E₁ = 0` determines the shift parameter `β`. -/
theorem psletEnergy1_eq_zero_iff {Q r₀ : ℝ} (hQ : Q ≠ 0) (hr₀ : r₀ ≠ 0) (ω β : ℝ) (k : ℕ) :
    psletEnergy1 Q r₀ ω β k = 0 ↔ β = -(1 / 2) * ((k : ℝ) + 1 / 2) * ω - 1 / 2 := by
  rw [psletEnergy1_def, mul_eq_zero, or_iff_right (div_ne_zero hQ (pow_ne_zero 2 hr₀))]
  constructor <;> intro h <;> linarith

/-- Stationarity `dE₀/dr₀ = 0` determines `Q = r₀³ V'(r₀) / 2` (and `ℓ̆ = √(r₀³ V'(r₀) / 2)`). -/
theorem psletEnergy0_deriv_eq_zero_iff {Q r₀ V1 : ℝ} {V : ℝ → ℝ}
    (hr₀ : r₀ ≠ 0) (hV : HasDerivAt V V1 r₀) :
    deriv (fun r ↦ psletEnergy0 Q r (V r)) r₀ = 0 ↔ Q = r₀ ^ 3 * V1 / 2 := by
  have hinv : HasDerivAt (fun r : ℝ ↦ Q / r ^ 2) (-(2 * Q) / r₀ ^ 3) r₀ := by
    convert ((hasDerivAt_pow 2 r₀).inv (pow_ne_zero 2 hr₀)).const_mul Q using 1
    · ext r; simp [div_eq_mul_inv]
    · field_simp [hr₀]; ring
  rw [show (fun r ↦ psletEnergy0 Q r (V r)) = (fun r ↦ Q / r ^ 2) + V from
    funext fun r ↦ psletEnergy0_def Q r (V r), (hinv.add hV).deriv]
  constructor <;> intro h
  · have := congrArg (· * r₀ ^ 3) h
    rw [zero_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 3 hr₀)] at this; linarith
  · rw [h]; field_simp [hr₀]; ring

/-- Harmonic frequency relation `ω = 2 √(3 + r₀ V''(r₀) / V'(r₀))` under `Q = r₀³ V₁ / 2`. -/
theorem psletOmega_eq {r₀ Q V1 V2 ω : ℝ} (hQ : Q = r₀ ^ 3 * V1 / 2)
    (hV1 : V1 ≠ 0) (hr₀ : r₀ ≠ 0) (hω : 0 ≤ ω) (hnonneg : 0 ≤ 3 + r₀ * V2 / V1) :
    ω = 2 * Real.sqrt (3 + r₀ * V2 / V1) ↔ ω ^ 2 / 4 = 3 + r₀ ^ 4 * V2 / (2 * Q) := by
  have h2Q : 2 * Q ≠ 0 := by
    rw [hQ]
    exact mul_ne_zero two_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero 3 hr₀) hV1) two_ne_zero)
  have h34 : 3 + r₀ ^ 4 * V2 / (2 * Q) = 3 + r₀ * V2 / V1 := by
    congr 1; rw [div_eq_div_iff h2Q hV1, hQ]; ring
  rw [h34]
  constructor <;> intro h
  · rw [h, mul_pow, Real.sq_sqrt hnonneg]; ring
  · have hsq : ω ^ 2 = (2 * Real.sqrt (3 + r₀ * V2 / V1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnonneg]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · exact heq
    · nlinarith [Real.sqrt_nonneg (3 + r₀ * V2 / V1)]

/-- Consistency of `psletTotalEnergy` with the `Q = ℓ̆²` expansion when `E₁ = 0`. -/
theorem psletTotalEnergy_eq {lbar r₀ V0 ω β α₁ α₂ : ℝ} {k : ℕ} (hℓ : lbar ≠ 0)
    (hβ : β = -(1 / 2) * ((k : ℝ) + 1 / 2) * ω - 1 / 2) :
    psletTotalEnergy lbar r₀ V0 β α₁ α₂ =
      psletEnergy0 (lbar ^ 2) r₀ V0 + psletEnergy1 (lbar ^ 2) r₀ ω β k / lbar +
        psletEnergy2 (lbar ^ 2) r₀ β α₁ / lbar ^ 2 +
        psletEnergy3 (lbar ^ 2) r₀ α₂ / lbar ^ 3 := by
  have h1 : psletEnergy1 (lbar ^ 2) r₀ ω β k = 0 := by rw [psletEnergy1_def, hβ]; ring
  rw [psletTotalEnergy_def, psletEnergy2_def, psletEnergy3_def, h1]; field_simp [hℓ]; ring

/-- First and second derivatives of the effective Cornell-type potential away from `r = 0`. -/
theorem psletCornellV_deriv {Omtilde m a b r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (psletCornellV Omtilde m a b)
        (2 * Omtilde ^ 2 * r + 2 * m * a - 2 * m * b / r ^ 2) r ∧
      HasDerivAt (fun y ↦ 2 * Omtilde ^ 2 * y + 2 * m * a - 2 * m * b / y ^ 2)
        (2 * Omtilde ^ 2 + 4 * m * b / r ^ 3) r := by
  refine ⟨?_, ?_⟩
  · convert (((hasDerivAt_pow 2 r).const_mul (Omtilde ^ 2)).add
      ((hasDerivAt_id r).const_mul (2 * m * a))).add ((hasDerivAt_inv hr).const_mul (2 * m * b))
      using 1
    · ext y; simp [psletCornellV_def, div_eq_mul_inv]
    · field_simp [hr]; ring
  · convert (((hasDerivAt_id r).const_mul (2 * Omtilde ^ 2)).add_const (2 * m * a)).sub
      (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (2 * m * b)) using 1
    · ext y; simp [div_eq_mul_inv]
    · field_simp [hr]; ring

/-- Repaired Cornell `r₀` and `ω` relations matching `psletCornellV`. -/
theorem psletCornell_L2_and_omega1 {Omtilde m a b r₀ : ℝ} (hr₀ : r₀ ≠ 0)
    (hV1 : 2 * Omtilde ^ 2 * r₀ + 2 * m * a - 2 * m * b / r₀ ^ 2 ≠ 0) :
    let V1 := 2 * Omtilde ^ 2 * r₀ + 2 * m * a - 2 * m * b / r₀ ^ 2
    let V2 := 2 * Omtilde ^ 2 + 4 * m * b / r₀ ^ 3
    r₀ ^ 3 * V1 / 2 = Omtilde ^ 2 * r₀ ^ 4 + a * m * r₀ ^ 3 - b * m * r₀ ∧
      3 + r₀ * V2 / V1 =
        (4 * Omtilde ^ 2 * r₀ ^ 3 + 3 * a * m * r₀ ^ 2 - b * m) /
          (Omtilde ^ 2 * r₀ ^ 3 + a * m * r₀ ^ 2 - b * m) := by
  dsimp only
  have hV1_eq : 2 * Omtilde ^ 2 * r₀ + 2 * m * a - 2 * m * b / r₀ ^ 2 =
      2 * (Omtilde ^ 2 * r₀ ^ 3 + a * m * r₀ ^ 2 - b * m) / r₀ ^ 2 := by field_simp [hr₀]
  have hden : Omtilde ^ 2 * r₀ ^ 3 + a * m * r₀ ^ 2 - b * m ≠ 0 :=
    fun h ↦ hV1 (by rw [hV1_eq, h]; simp)
  refine ⟨by field_simp [hr₀], ?_⟩
  rw [hV1_eq, show r₀ * (2 * Omtilde ^ 2 + 4 * m * b / r₀ ^ 3) =
      2 * (Omtilde ^ 2 * r₀ ^ 3 + 2 * m * b) / r₀ ^ 2 by field_simp [hr₀]; ring,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hr₀), mul_div_mul_left _ _ two_ne_zero,
    eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]; ring

/-- Counterexamples showing the `a m r₀⁴ - b m r₀²` misprints in `L2` and missing `+ a²` in
`omega1`. -/
theorem psletCornell_paper_counterexamples :
    (let Omtilde := (0 : ℝ); let a := (1 : ℝ); let m := (1 : ℝ); let b := (0 : ℝ); let r₀ := (2 : ℝ)
     let V1 := 2 * Omtilde ^ 2 * r₀ + 2 * m * a - 2 * m * b / r₀ ^ 2
     r₀ ^ 3 * V1 / 2 = 8 ∧ Omtilde ^ 2 * r₀ ^ 4 + a * m * r₀ ^ 4 - b * m * r₀ ^ 2 = 16 ∧
       r₀ ^ 3 * V1 / 2 ≠ Omtilde ^ 2 * r₀ ^ 4 + a * m * r₀ ^ 4 - b * m * r₀ ^ 2) ∧
    (let Ω := (0 : ℝ); let E := (1 : ℝ); let a := (1 : ℝ)
     (Ω * E) ^ 2 = 0 ∧ Ω ^ 2 * E ^ 2 + a ^ 2 = 1 ∧ (Ω * E) ^ 2 ≠ Ω ^ 2 * E ^ 2 + a ^ 2) := by
  norm_num

private lemma psletHO_iteratedDeriv (c : ℝ) :
    (∀ r : ℝ, iteratedDeriv 1 (fun y : ℝ ↦ c * y ^ 2) r = 2 * c * r) ∧
      (∀ r : ℝ, iteratedDeriv 2 (fun y : ℝ ↦ c * y ^ 2) r = 2 * c) ∧
      (∀ m : ℕ, ∀ r : ℝ, iteratedDeriv (m + 3) (fun y : ℝ ↦ c * y ^ 2) r = 0) := by
  have h1 : ∀ r : ℝ, iteratedDeriv 1 (fun y : ℝ ↦ c * y ^ 2) r = 2 * c * r := fun r ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_zero, ((hasDerivAt_pow 2 r).const_mul c).deriv]; ring
  have h2 : ∀ r : ℝ, iteratedDeriv 2 (fun y : ℝ ↦ c * y ^ 2) r = 2 * c := fun r ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 1 (fun y : ℝ ↦ c * y ^ 2) = fun y ↦ 2 * c * y
      from funext h1, (by simpa using (hasDerivAt_id r).const_mul (2 * c) :
        HasDerivAt _ (2 * c) r).deriv]
  refine ⟨h1, h2, fun m ↦ ?_⟩
  induction m with
  | zero => intro r; rw [Nat.zero_add, iteratedDeriv_succ,
      show iteratedDeriv 2 (fun y : ℝ ↦ c * y ^ 2) = fun _ ↦ 2 * c from funext h2, deriv_const']
  | succ m ih => intro r; rw [show m + 1 + 3 = (m + 3) + 1 by omega, iteratedDeriv_succ,
      show iteratedDeriv (m + 3) (fun y : ℝ ↦ c * y ^ 2) = fun _ ↦ 0 from funext ih, deriv_const']

/-- Exact PSLET solvability for the harmonic oscillator `V(r) = c r²`: `E₁ = E₂ = E₃ = 0` for all
`k : ℕ`, giving the exact energy `2 √c ℓ̆`. -/
theorem psletHO_exact {c lbar : ℝ} (hc : 0 < c) (hℓ : 0 < lbar) (k : ℕ) :
    let V : ℝ → ℝ := fun r ↦ c * r ^ 2; let Q := lbar ^ 2
    let r₀ := (lbar ^ 2 / c) ^ (1 / 4 : ℝ); let ω : ℝ := 4; let β : ℝ := -2 * (k : ℝ) - 3 / 2
    let e₁ := psletE ω 1 (psletEps1 β); let e₂ := psletE ω 2 (psletEps2 β)
    let e₃ := psletE ω 3 (psletEps3 r₀ Q (iteratedDeriv 3 V r₀))
    let e₄ := psletE ω 4 (psletEps4 r₀ Q (iteratedDeriv 4 V r₀))
    let d₁ := psletD ω 1 (psletDelta1 β); let d₂ := psletD ω 2 (psletDelta2 β)
    let d₃ := psletD ω 3 (psletDelta3 β); let d₄ := psletD ω 4 (psletDelta4 β)
    let d₅ := psletD ω 5 (psletDelta5 r₀ Q (iteratedDeriv 5 V r₀))
    let d₆ := psletD ω 6 (psletDelta6 r₀ Q (iteratedDeriv 6 V r₀))
    let α₁ := psletAlpha1 k ω e₁ e₂ e₃ e₄
    let α₂ := psletAlpha2 k ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆
    0 < r₀ ∧ r₀ ^ 3 * iteratedDeriv 1 V r₀ / (2 * Q) = 1 ∧
      ω ^ 2 / 4 = 3 + r₀ ^ 4 * iteratedDeriv 2 V r₀ / (2 * Q) ∧
      psletEnergy1 Q r₀ ω β k = 0 ∧ psletEnergy2 Q r₀ β α₁ = 0 ∧
      psletEnergy3 Q r₀ α₂ = 0 ∧
      psletTotalEnergy lbar r₀ (V r₀) β α₁ α₂ = 2 * Real.sqrt c * lbar := by
  dsimp only
  set V : ℝ → ℝ := fun r ↦ c * r ^ 2; set r₀ : ℝ := (lbar ^ 2 / c) ^ (1 / 4 : ℝ)
  set β : ℝ := -2 * (k : ℝ) - 3 / 2
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (by positivity) _
  have hr₀4 : r₀ ^ 4 = lbar ^ 2 / c := by
    dsimp [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hr₀2 : r₀ ^ 2 = lbar / Real.sqrt c := by
    dsimp [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (sq_nonneg lbar), Real.sqrt_sq hℓ.le]
  obtain ⟨hv1, hv2, hv3⟩ := psletHO_iteratedDeriv c
  have h3 : iteratedDeriv 3 V r₀ = 0 := hv3 0 r₀
  have h4 : iteratedDeriv 4 V r₀ = 0 := hv3 1 r₀
  have h5 : iteratedDeriv 5 V r₀ = 0 := hv3 2 r₀
  have h6 : iteratedDeriv 6 V r₀ = 0 := hv3 3 r₀
  have h4half (n : ℕ) : (4 : ℝ) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ n := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num), show (2 : ℕ) * ((n : ℝ) / 2) = (n : ℝ) by ring,
      Real.rpow_natCast]
  have hα₁ : psletAlpha1 k 4 (psletE 4 1 (psletEps1 β)) (psletE 4 2 (psletEps2 β))
      (psletE 4 3 (psletEps3 r₀ (lbar ^ 2) (iteratedDeriv 3 V r₀)))
      (psletE 4 4 (psletEps4 r₀ (lbar ^ 2) (iteratedDeriv 4 V r₀))) = -(β * (β + 1)) := by
    simp only [psletAlpha1, psletE, psletEps1, psletEps2, psletEps3, psletEps4, h3, h4,
      h4half, β]; norm_num; ring
  have hα₂ : psletAlpha2 k 4 (psletE 4 1 (psletEps1 β)) (psletE 4 2 (psletEps2 β))
      (psletE 4 3 (psletEps3 r₀ (lbar ^ 2) (iteratedDeriv 3 V r₀)))
      (psletE 4 4 (psletEps4 r₀ (lbar ^ 2) (iteratedDeriv 4 V r₀)))
      (psletD 4 1 (psletDelta1 β)) (psletD 4 2 (psletDelta2 β)) (psletD 4 3 (psletDelta3 β))
      (psletD 4 4 (psletDelta4 β)) (psletD 4 5 (psletDelta5 r₀ (lbar ^ 2) (iteratedDeriv 5 V r₀)))
      (psletD 4 6 (psletDelta6 r₀ (lbar ^ 2) (iteratedDeriv 6 V r₀))) = 0 := by
    simp only [psletAlpha2, psletE, psletD, psletEps1, psletEps2, psletEps3, psletEps4,
      psletDelta1, psletDelta2, psletDelta3, psletDelta4, psletDelta5, psletDelta6,
      h3, h4, h5, h6, h4half, β]; norm_num; ring
  refine ⟨hr₀_pos,
    by rw [hv1 r₀, show r₀ ^ 3 * (2 * c * r₀) = 2 * c * r₀ ^ 4 by ring, hr₀4]
       field_simp [hc.ne', hℓ.ne'],
    by rw [hv2 r₀, hr₀4]; field_simp [hc.ne', hℓ.ne']; ring,
    by rw [psletEnergy1_def]; dsimp [β]; ring,
    by rw [psletEnergy2_def, hα₁]; ring,
    by rw [psletEnergy3_def, hα₂, mul_zero], ?_⟩
  rw [psletTotalEnergy_def, psletEnergy0_def, hα₁, hα₂, hr₀2]
  field_simp [(Real.sqrt_pos.mpr hc).ne', hℓ.ne']; ring_nf; rw [Real.sq_sqrt hc.le]; ring

/-- Counterexample showing the literal Appendix `-4 β` formula fails HO exactness at `k = 0`. -/
theorem psletHO_paper_appendix_counterexample :
    let β := -(3 / 2 : ℝ); let ω := (4 : ℝ)
    let e₁ := -4 * β / ω ^ (1 / 2 : ℝ); let e₂ := 6 * β / ω ^ (2 / 2 : ℝ)
    let e₃ := (-4 : ℝ) / ω ^ (3 / 2 : ℝ); let e₄ := (5 : ℝ) / ω ^ (4 / 2 : ℝ)
    β * (β + 1) + psletAlpha1 0 ω e₁ e₂ e₃ e₄ = -5 / 4 ∧ (-5 / 4 : ℝ) ≠ 0 := by
  have h1 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
  have h3 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]; norm_num
  dsimp only; rw [h1, h3]; norm_num [psletAlpha1]

private lemma psletCoulomb2D_iteratedDeriv (κ : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    iteratedDeriv n (fun y : ℝ ↦ -κ / y) r =
      (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * κ / r ^ (n + 1) := by
  induction n generalizing r with
  | zero => rw [iteratedDeriv_zero]; simp [div_eq_mul_inv]
  | succ n ih =>
    have hev : iteratedDeriv n (fun y : ℝ ↦ -κ / y) =ᶠ[𝓝 r]
        fun y : ℝ ↦ (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * κ * (y ^ (n + 1))⁻¹ :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds hr) fun y hy ↦ by rw [ih hy]; ring
    have hd : deriv (fun y : ℝ ↦ (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * κ * (y ^ (n + 1))⁻¹) r =
        (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * κ *
          (-(↑(n + 1) * r ^ (n + 1 - 1)) / (r ^ (n + 1)) ^ 2) :=
      (((hasDerivAt_pow (n + 1) r).inv (pow_ne_zero (n + 1) hr)).const_mul _).deriv
    rw [iteratedDeriv_succ, hev.deriv_eq, hd, Nat.factorial_succ, pow_succ (-1 : ℝ),
      pow_succ r (n + 1)]; push_cast; field_simp [hr]; ring

private lemma two_rpow_half_odd (m : ℕ) :
    (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ m * Real.sqrt 2 := by
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_div,
    mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_add (by norm_num), Real.rpow_natCast,
    Real.sqrt_eq_rpow]

/-- Exact PSLET solvability for the 2D Coulomb potential `V(r) = -κ / r`: `E₁ = E₂ = E₃ = 0` for
all `k : ℕ`, giving the exact energy `-κ² / (4 ℓ̆²)`. -/
theorem psletCoulomb2D_exact {κ lbar : ℝ} (hκ : 0 < κ) (hℓ : 0 < lbar) (k : ℕ) :
    let V : ℝ → ℝ := fun r ↦ -κ / r; let Q := lbar ^ 2; let r₀ := 2 * lbar ^ 2 / κ
    let ω : ℝ := 2; let β : ℝ := -(k : ℝ) - 1
    let e₁ := psletE ω 1 (psletEps1 β); let e₂ := psletE ω 2 (psletEps2 β)
    let e₃ := psletE ω 3 (psletEps3 r₀ Q (iteratedDeriv 3 V r₀))
    let e₄ := psletE ω 4 (psletEps4 r₀ Q (iteratedDeriv 4 V r₀))
    let d₁ := psletD ω 1 (psletDelta1 β); let d₂ := psletD ω 2 (psletDelta2 β)
    let d₃ := psletD ω 3 (psletDelta3 β); let d₄ := psletD ω 4 (psletDelta4 β)
    let d₅ := psletD ω 5 (psletDelta5 r₀ Q (iteratedDeriv 5 V r₀))
    let d₆ := psletD ω 6 (psletDelta6 r₀ Q (iteratedDeriv 6 V r₀))
    let α₁ := psletAlpha1 k ω e₁ e₂ e₃ e₄
    let α₂ := psletAlpha2 k ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆
    0 < r₀ ∧ r₀ ^ 3 * iteratedDeriv 1 V r₀ / (2 * Q) = 1 ∧
      ω ^ 2 / 4 = 3 + r₀ ^ 4 * iteratedDeriv 2 V r₀ / (2 * Q) ∧
      psletEnergy1 Q r₀ ω β k = 0 ∧ psletEnergy2 Q r₀ β α₁ = 0 ∧
      psletEnergy3 Q r₀ α₂ = 0 ∧
      psletTotalEnergy lbar r₀ (V r₀) β α₁ α₂ = -κ ^ 2 / (4 * lbar ^ 2) := by
  dsimp only
  set V : ℝ → ℝ := fun r ↦ -κ / r; set r₀ : ℝ := 2 * lbar ^ 2 / κ; set β : ℝ := -(k : ℝ) - 1
  have hr₀_pos : 0 < r₀ := by positivity
  have hVn (n : ℕ) : r₀ ^ (n + 2) * iteratedDeriv n V r₀ / ((n.factorial : ℝ) * lbar ^ 2) =
      (-1 : ℝ) ^ (n + 1) * 2 := by
    rw [psletCoulomb2D_iteratedDeriv κ n hr₀_pos.ne']; dsimp [r₀]
    have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; field_simp [hκ.ne', hℓ.ne', hf]
  have hV3 : r₀ ^ 5 * iteratedDeriv 3 V r₀ / (6 * lbar ^ 2) = 2 := by
    have h := hVn 3; norm_num [Nat.factorial] at h; exact h
  have hV4 : r₀ ^ 6 * iteratedDeriv 4 V r₀ / (24 * lbar ^ 2) = -2 := by
    have h := hVn 4; norm_num [Nat.factorial] at h; exact h
  have hV5 : r₀ ^ 7 * iteratedDeriv 5 V r₀ / (120 * lbar ^ 2) = 2 := by
    have h := hVn 5; norm_num [Nat.factorial] at h; exact h
  have hV6 : r₀ ^ 8 * iteratedDeriv 6 V r₀ / (720 * lbar ^ 2) = -2 := by
    have h := hVn 6; norm_num [Nat.factorial] at h; exact h
  have hp1 : (2 : ℝ) ^ ((1 : ℕ) / 2 : ℝ) = Real.sqrt 2 := by simpa using two_rpow_half_odd 0
  have hp3 : (2 : ℝ) ^ ((3 : ℕ) / 2 : ℝ) = 2 * Real.sqrt 2 := by simpa using two_rpow_half_odd 1
  have hp5 : (2 : ℝ) ^ ((5 : ℕ) / 2 : ℝ) = 4 * Real.sqrt 2 := by
    have h := two_rpow_half_odd 2; norm_num at h ⊢; exact h
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs4 : Real.sqrt 2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num
  have hs0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hα₁ : psletAlpha1 k 2 (psletE 2 1 (psletEps1 β)) (psletE 2 2 (psletEps2 β))
      (psletE 2 3 (psletEps3 r₀ (lbar ^ 2) (iteratedDeriv 3 V r₀)))
      (psletE 2 4 (psletEps4 r₀ (lbar ^ 2) (iteratedDeriv 4 V r₀))) = -(β * (β + 1)) := by
    simp only [psletAlpha1, psletE, psletEps1, psletEps2, psletEps3, psletEps4, hV3, hV4, β]
    rw [hp1, hp3]; field_simp [hs0]; ring_nf; simp only [hs2]; ring
  have hα₂ : psletAlpha2 k 2 (psletE 2 1 (psletEps1 β)) (psletE 2 2 (psletEps2 β))
      (psletE 2 3 (psletEps3 r₀ (lbar ^ 2) (iteratedDeriv 3 V r₀)))
      (psletE 2 4 (psletEps4 r₀ (lbar ^ 2) (iteratedDeriv 4 V r₀)))
      (psletD 2 1 (psletDelta1 β)) (psletD 2 2 (psletDelta2 β)) (psletD 2 3 (psletDelta3 β))
      (psletD 2 4 (psletDelta4 β)) (psletD 2 5 (psletDelta5 r₀ (lbar ^ 2) (iteratedDeriv 5 V r₀)))
      (psletD 2 6 (psletDelta6 r₀ (lbar ^ 2) (iteratedDeriv 6 V r₀))) = 0 := by
    simp only [psletAlpha2, psletE, psletD, psletEps1, psletEps2, psletEps3, psletEps4,
      psletDelta1, psletDelta2, psletDelta3, psletDelta4, psletDelta5, psletDelta6,
      hV3, hV4, hV5, hV6, β]
    rw [hp1, hp3, hp5]; field_simp [hs0]; ring_nf; simp only [hs2, hs4]; ring
  refine ⟨hr₀_pos, ?_, ?_, by rw [psletEnergy1_def]; dsimp [β]; ring,
    by rw [psletEnergy2_def, hα₁]; ring, by rw [psletEnergy3_def, hα₂, mul_zero], ?_⟩
  · have h := hVn 1; rw [show (1 : ℕ) + 2 = 3 by rfl] at h; norm_num [Nat.factorial] at h
    rw [iteratedDeriv_one, show r₀ ^ 3 * deriv V r₀ / (2 * lbar ^ 2) =
      (r₀ ^ 3 * deriv V r₀ / lbar ^ 2) / 2 by ring, h]; norm_num
  · have h := hVn 2; rw [show (2 : ℕ) + 2 = 4 by rfl] at h; norm_num [Nat.factorial] at h; linarith
  · rw [psletTotalEnergy_def, psletEnergy0_def, hα₁, hα₂]; dsimp [V, r₀]
    field_simp [hκ.ne', hℓ.ne']; ring

/-- Counterexample showing the literal Appendix `-4 β` formula fails 2D Coulomb exactness at
`k = 0`. -/
theorem psletCoulomb2D_paper_appendix_counterexample :
    let β := (-1 : ℝ); let ω := (2 : ℝ)
    let e₁ := -4 * β / ω ^ (1 / 2 : ℝ); let e₂ := 6 * β / ω ^ (2 / 2 : ℝ)
    let e₃ := (-2 : ℝ) / ω ^ (3 / 2 : ℝ); let e₄ := (3 : ℝ) / ω ^ (4 / 2 : ℝ)
    let d₁ := -2 * (β ^ 2 - 1 / 4) / ω ^ (1 / 2 : ℝ)
    let d₂ := 3 * (β ^ 2 - 1 / 4) / ω ^ (2 / 2 : ℝ)
    let d₃ := -8 * β / ω ^ (3 / 2 : ℝ); let d₄ := 10 * β / ω ^ (4 / 2 : ℝ)
    let d₅ := (-4 : ℝ) / ω ^ (5 / 2 : ℝ); let d₆ := (-5 : ℝ) / ω ^ (6 / 2 : ℝ)
    β * (β + 1) + psletAlpha1 0 ω e₁ e₂ e₃ e₄ = -3 / 2 ∧
      psletAlpha2 0 ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ = -77 / 4 := by
  have hp1 : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := by simpa using two_rpow_half_odd 0
  have hp3 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by simpa using two_rpow_half_odd 1
  have hp5 : (2 : ℝ) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 := by
    have h := two_rpow_half_odd 2; norm_num at h ⊢; exact h
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs4 : Real.sqrt 2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num
  have hs0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  dsimp only; rw [hp1, hp3, hp5]; norm_num [psletAlpha1, psletAlpha2]
  constructor <;> · field_simp [hs0]; ring_nf; simp only [hs2, hs4]; norm_num

end Papers.arxiv_2208_00171

end
