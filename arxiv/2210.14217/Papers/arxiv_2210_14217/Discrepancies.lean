module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217 (v1),
   https://arxiv.org/abs/2210.14217v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2210_14217.FastTransient
public import Papers.arxiv_2210_14217.HighO2Asymptotics
public import Papers.arxiv_2210_14217.InnerComposite
public import Papers.arxiv_2210_14217.LinearExpCases
public import Papers.arxiv_2210_14217.LowO2Verification
public import Papers.arxiv_2210_14217.MicrofluidicHighO2
public import Papers.arxiv_2210_14217.MicrofluidicLowO2
public import Papers.arxiv_2210_14217.Model
public import Papers.arxiv_2210_14217.OscillatoryAsymptotics
public import Papers.arxiv_2210_14217.QuadraticCases
public import Papers.arxiv_2210_14217.QuadraticPosCase

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Source Discrepancies and Concrete Counterexamples

Zero-`sorry`, standard-Lean-axioms counterexamples and discrepancy theorems for all compiled
source discrepancies in `template_v1.2.tex` (Sections 2.2.2,
2.3.2, 2.3.3, 3.1, 3.1.2, 4, and Appendix A.4).
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2210_14217

private lemma tenth_integral_exp_eq (η : ℝ) :
    (1 / 10 : ℝ) * ∫ ξ in (0 : ℝ)..η, Real.exp (-1 * (1 / 10) * ξ) =
      1 - Real.exp (-(η / 10)) := by
  have hd : ∀ ξ ∈ uIcc (0 : ℝ) η,
      HasDerivAt (fun τ ↦ -Real.exp (-(1 / 10) * τ))
        ((1 / 10 : ℝ) * Real.exp (-(1 / 10) * ξ)) ξ := fun ξ _ ↦
    (((hasDerivAt_id' ξ).const_mul (-(1 / 10 : ℝ))).exp.neg).congr_deriv (by ring)
  rw [show (fun ξ : ℝ ↦ Real.exp (-1 * (1 / 10) * ξ)) = fun ξ ↦ Real.exp (-(1 / 10) * ξ) from
    funext fun ξ ↦ by ring_nf, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 η), mul_zero, Real.exp_zero]; ring_nf

private lemma exp_cubic_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 * (2 / 9) ∧
      Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 + u ^ 3 * (2 / 9) := by
  have hb (y : ℝ) (hy : |y| ≤ 1) : Real.exp y ≤ 1 + y + y ^ 2 / 2 + |y| ^ 3 * (2 / 9) := by
    have h := (abs_le.mp (Real.exp_bound hy (n := 3) (by norm_num))).2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    norm_num at h; linarith
  have hp := hb u (abs_le.mpr ⟨by linarith, hu1⟩)
  have hn := hb (-u) (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [abs_of_nonneg hu0] at hp; rw [abs_neg, abs_of_nonneg hu0] at hn
  exact ⟨hp, by linarith [show (-u) ^ 2 = u ^ 2 by ring]⟩

private lemma tanh_lower_of_exp_bounds {x E_lo E_hi : ℝ} (hE : 0 ≤ E_lo)
    (hpos : 0 < E_lo + E_hi) (hlo : E_lo ≤ Real.exp x) (hhi : Real.exp (-x) ≤ E_hi) :
    (E_lo - E_hi) / (E_lo + E_hi) ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    div_div_div_cancel_right₀ two_ne_zero, div_le_div_iff₀ hpos (by positivity)]
  nlinarith [Real.exp_pos (-x)]

/-! ### 1. Moving-frame inner equation (Section 2.2.2, L298) -/

/-- Algebraic discrepancy in Section 2.2.2 (L298): `-α_x U ≠ -α_x` when `α_x ≠ 0` and `U ≠ 1`. -/
theorem inner_chemotaxis_term_ne_of_ne_one {α_x U : ℝ} (hα : α_x ≠ 0) (hU : U ≠ 1) :
    -α_x * U ≠ -α_x :=
  fun heq ↦ hU (mul_left_cancel₀ (neg_ne_zero.mpr hα) (by linarith))

/-- Concrete moving-frame counterexample for Section 2.2.2 (L298): for `α(t, x) = x`, `β = 0`,
`D = 1`, `δ = 1/2`, `x*(t) = 0`, and `U(τ, X) = X² + 2` at `(τ, X) = (0, 1)`, the exact PDE RHS
equals `3` whereas L298 (omitting `U`) equals `5`, and `u_{xx} = 8 ≠ 2 = U_{XX}`. -/
theorem inner_pde_rhs_and_second_deriv_discrepancy :
    let α : ℝ → ℝ → ℝ := fun _ x ↦ x
    let β : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let D : ℝ := 1
    let δ : ℝ := 1 / 2
    let xStar : ℝ → ℝ := fun _ ↦ 0
    let U : ℝ → ℝ → ℝ := fun _ X ↦ X ^ 2 + 2
    let u : ℝ → ℝ → ℝ := innerCoordTransform xStar δ U
    let τ : ℝ := 0; let X : ℝ := 1; let t : ℝ := δ * τ; let x : ℝ := xStar t + δ * X
    let exactRHS : ℝ := (1 / δ) * (deriv xStar t - α t x) * deriv (U τ) X +
      (D / δ ^ 2) * deriv (deriv (U τ)) X + β t x * U τ X * (1 - U τ X) - deriv (α t) x * U τ X
    let paperRHS : ℝ := (1 / δ) * (deriv xStar t - α t x) * deriv (U τ) X +
      (D / δ ^ 2) * deriv (deriv (U τ)) X + β t x * U τ X * (1 - U τ X) - deriv (α t) x
    exactRHS = 3 ∧ paperRHS = 5 ∧ exactRHS ≠ paperRHS ∧ deriv (deriv (u t)) x = 8 ∧
      deriv (deriv (U τ)) X = 2 ∧ deriv (deriv (u t)) x ≠ deriv (deriv (U τ)) X := by
  intro α β D δ xStar U u τ X t x exactRHS paperRHS
  have hdU : deriv (U τ) = fun Y : ℝ ↦ 2 * Y := funext fun Y ↦ by
    rw [((hasDerivAt_pow 2 Y).add_const 2).deriv]; simp
  have hUXX : deriv (deriv (U τ)) X = 2 := by rw [hdU]; simp
  have hdu : deriv (u t) = fun y : ℝ ↦ 8 * y := funext fun y ↦ by
    rw [show u t = fun y : ℝ ↦ 4 * y ^ 2 + 2 from funext fun y ↦ by
      simp [u, innerCoordTransform_apply, U, xStar, t, δ]; ring,
      (((hasDerivAt_pow 2 y).const_mul 4).add_const 2).deriv]; simp; ring
  have huxx : deriv (deriv (u t)) x = 8 := by rw [hdu]; simp
  have hex : exactRHS = 3 := by
    dsimp only [exactRHS]; rw [hUXX, show deriv xStar t = 0 by simp [xStar],
      show deriv (α t) x = 1 by simp [α], hdU]; norm_num [α, β, D, δ, xStar, U, t, x]
  have hpap : paperRHS = 5 := by
    dsimp only [paperRHS]; rw [hUXX, show deriv xStar t = 0 by simp [xStar],
      show deriv (α t) x = 1 by simp [α], hdU]; norm_num [α, β, D, δ, xStar, U, t, x]
  exact ⟨hex, hpap, by linarith, huxx, hUXX, by linarith⟩

/-! ### 2. Quadratic small-time estimate `app1` for `Δ < 0` (Section 2.3.2, L519) -/

/-- Exact evaluation `(1/3) (t √(-Δ) / 2)² = 1/16 > 0.06` at `a = b = c = 2, t = 1/4` (L519). -/
theorem quadNeg_app1_at_quarter :
    (1 / 3 : ℝ) * ((1 / 4 : ℝ) * √(-quadDisc 2 2 2) / 2) ^ 2 = 1 / 16 ∧
      (0.06 : ℝ) < (1 / 3 : ℝ) * ((1 / 4 : ℝ) * √(-quadDisc 2 2 2) / 2) ^ 2 := by
  have hval : (1 / 3 : ℝ) * ((1 / 4 : ℝ) * √(-quadDisc 2 2 2) / 2) ^ 2 = 1 / 16 := by
    rw [show -quadDisc 2 2 2 = 12 by rw [quadDisc_apply]; norm_num,
      show (1 / 3 : ℝ) * ((1 / 4 : ℝ) * √12 / 2) ^ 2 = (1 / 192 : ℝ) * √12 ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-! ### 3. Quadratic positive-discriminant small-time formulas (Section 2.3.2, L546–L551) -/

/-- For `a = 1, b = 4, c = 1` (`Δ = 12 > 0`), `-Δ < 0` has no real square root whereas `Δ > 0`
does (L546–L551). -/
theorem quadPos_neg_disc_sqrt_discrepancy :
    0 < quadDisc 1 4 1 ∧ -quadDisc 1 4 1 < 0 ∧
      (¬ ∃ y : ℝ, y ^ 2 = -quadDisc 1 4 1) ∧ √(quadDisc 1 4 1) ^ 2 = quadDisc 1 4 1 := by
  have hpos : 0 < quadDisc 1 4 1 := by rw [quadDisc_apply]; norm_num
  refine ⟨hpos, by linarith, ?_, Real.sq_sqrt hpos.le⟩
  rintro ⟨y, hy⟩
  nlinarith [sq_nonneg y]

/-- Discrepancy between L549's `u₀ eᵗ (1 - (b + 2 a x) t)` and the exact leading-order ratio
`u₀ eᵗ f(G(t; x)) / f(x)` at `a = 1, b = 4, c = 1, x = 0, t = 1/10, u₀ = 1` (L549–L551). -/
theorem quadPosSmallTimeProfile_discrepancy_at_tenth :
    quadPosSmallTimeProfile 1 4 (1 / 10) 0 1 ≠ 1 * Real.exp (1 / 10) *
      (quadChemo 1 4 1 (quadPosCharG 1 4 1 (fun _ ↦ 1) (1 / 10) 0) / quadChemo 1 4 1 0) := by
  have hdisc : quadDisc 1 4 1 = 12 := by rw [quadDisc_apply]; norm_num
  have hΔ : 0 < quadDisc 1 4 1 := by linarith
  have hx : (2 * (1 : ℝ) * 0 + 4) ^ 2 ≠ quadDisc 1 4 1 := by rw [hdisc]; norm_num
  set d := √(quadDisc 1 4 1); set θ := (1 / 10 : ℝ) * d / 2
  set D := Real.cosh θ + ((2 * (1 : ℝ) * 0 + 4) / d) * Real.sinh θ
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hΔ
  have hd_lt : d < 4 := (show d = √(quadDisc 1 4 1) from rfl) ▸ hdisc ▸
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 1 / 5 := by dsimp [θ]; linarith
  obtain ⟨hp, hn⟩ := exp_cubic_bounds hθ_pos.le (by linarith)
  have hθ2 : θ ^ 2 < 1 / 25 := by nlinarith
  have hθ3 : θ ^ 3 < 1 / 125 := by nlinarith
  have hcosh : Real.cosh θ < 46 / 45 := by rw [Real.cosh_eq]; linarith
  have hsinh : Real.sinh θ ≤ (19 / 18) * θ := by
    rw [Real.sinh_eq]; linarith [Real.add_one_le_exp (-θ), show θ ^ 2 ≤ θ / 5 by nlinarith,
      show θ ^ 3 ≤ θ / 25 by nlinarith]
  have hD_pos : 0 < D := add_pos (Real.cosh_pos θ)
    (mul_pos (by positivity) (Real.sinh_pos_iff.mpr hθ_pos))
  have hD_lt : D < 5 / 4 := by
    have h4 : ((2 * (1 : ℝ) * 0 + 4) / d) * Real.sinh θ ≤ 19 / 90 := by
      have hc : ((2 * (1 : ℝ) * 0 + 4) / d) * θ = 1 / 5 := by
        dsimp [θ]; field_simp [hd_pos.ne']; norm_num
      calc ((2 * (1 : ℝ) * 0 + 4) / d) * Real.sinh θ
          ≤ ((2 * (1 : ℝ) * 0 + 4) / d) * ((19 / 18) * θ) :=
            mul_le_mul_of_nonneg_left hsinh (by positivity)
        _ = 19 / 90 := by linear_combination (19 / 18) * hc
    dsimp [D]; linarith
  have hD_sq_lt : D ^ 2 < 5 / 3 := by nlinarith
  have hratio := quadChemo_quadPosCharG_div (a := 1) (b := 4) (c := 1) (t := 1 / 10) (x := 0)
    one_ne_zero hΔ hx hD_pos.ne'
  change quadChemo 1 4 1 (quadPosCharG 1 4 1 (fun _ ↦ 1) (1 / 10) 0) / quadChemo 1 4 1 0 =
    D⁻¹ ^ 2 at hratio
  rw [hratio, quadPosSmallTimeProfile_apply]; intro heq
  have h1 : (3 / 5 : ℝ) = D⁻¹ ^ 2 :=
    mul_right_cancel₀ (Real.exp_pos (1 / 10)).ne' (by linarith [heq])
  rw [inv_pow, eq_comm] at h1
  linarith [show D ^ 2 = 5 / 3 by rw [← inv_inv (D ^ 2), h1]; norm_num]

/-! ### 4. Exponential chemotaxis time-integral factor (Section 2.3.3, L596) -/

/-- Algebraic discrepancy in Section 2.3.3 (L596): `√(a b) λ T(τ) ≠ √(a b) T(τ)`. -/
theorem expChar_integral_factor_ne_of_ne_one {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) {g : ℝ → ℝ} {τ : ℝ} (hT : calT g τ ≠ 0) :
    Real.sqrt (a * b) * lam * calT g τ ≠ Real.sqrt (a * b) * calT g τ :=
  fun heq ↦ hlam (mul_left_cancel₀ (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
    (by simpa [mul_one] using mul_right_cancel₀ hT heq))

/-- Concrete counterexample for Section 2.3.3 (L596) at `a = 1, b = 1, λ = 2, g ≡ 1, τ = 1`. -/
theorem expChar_integral_factor_counterexample :
    Real.sqrt (1 * 1) * 2 * calT (fun _ ↦ 1) 1 ≠ Real.sqrt (1 * 1) * calT (fun _ ↦ 1) 1 :=
  expChar_integral_factor_ne_of_ne_one one_pos one_pos (by norm_num) (by simp)

/-! ### 5. Microfluidic non-dimensionalization, sign, and zero-flux BC (Section 3.1) -/

/-- Discrepancy in `eq:Pi_4` (L690): `piFourPaper` includes a spurious factor `c_sat`. -/
theorem piFourPaper_ne_piFour {α_B c_sat α_n B_star : ℝ} (hαB : α_B ≠ 0) (hαn : α_n ≠ 0)
    (hB : B_star ≠ 0) (hc : c_sat ≠ 1) :
    piFourPaper α_B c_sat α_n B_star ≠ piFour α_B α_n B_star := by
  simp only [piFourPaper_apply, piFour_apply]
  have hden : α_n * B_star ≠ 0 := mul_ne_zero hαn hB
  intro heq; rw [div_eq_div_iff hden hden] at heq
  exact hc (mul_left_cancel₀ hαB (by simpa [mul_one] using mul_right_cancel₀ hden heq))

/-- Concrete witness `piFourPaper 1 2 1 1 = 2 ≠ 1 = piFour 1 1 1`. -/
theorem piFourPaper_counterexample :
    piFourPaper 1 2 1 1 = 2 ∧ piFour 1 1 1 = 1 ∧ piFourPaper 1 2 1 1 ≠ piFour 1 1 1 :=
  ⟨by norm_num [piFourPaper_apply], by norm_num [piFour_apply],
    piFourPaper_ne_piFour one_ne_zero one_ne_zero one_ne_zero (by norm_num)⟩

/-- Sign discrepancy in Section 3.1 (`eq:governing_b_d` L681 vs `eq:governing_dimensionless_1b`
L710), witnessed by an explicit solution of `IsDimensionlessMicrofluidicSol`. -/
theorem microfluidic_chemoattractant_sign_discrepancy :
    (∀ {pi4 w : ℝ}, pi4 ≠ 0 → w ≠ 0 → pi4 * w ≠ -(pi4 * w)) ∧
      (let u : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let v : ℝ → ℝ → ℝ := fun t _ ↦ -t
       IsDimensionlessMicrofluidicSol 1 0 1 1 (fun _ ↦ 0) (fun _ _ ↦ 1) (Ioo 0 1) (Ioo 0 1) u v ∧
         deriv (fun s ↦ v s (1 / 2)) (1 / 2) ≠
           deriv (fun y ↦ 1 * deriv (v (1 / 2)) y) (1 / 2) + 1 * (1 : ℝ)) := by
  refine ⟨fun hpi hw heq ↦ mul_ne_zero hpi hw (by linarith), ?_⟩
  dsimp only; set u : ℝ → ℝ → ℝ := fun _ _ ↦ 0; set v : ℝ → ℝ → ℝ := fun t _ ↦ -t
  have hvt : ∀ t x : ℝ, HasDerivAt (fun s ↦ v s x) (-1) t := fun t _ ↦ (hasDerivAt_id' t).neg
  have hvf : ∀ t : ℝ, (fun y ↦ (1 : ℝ) * deriv (v t) y) = fun _ ↦ 0 := fun t ↦
    funext fun y ↦ by rw [(hasDerivAt_const y (-t)).deriv, mul_zero]
  have hfl : ∀ t : ℝ, dimlessCellFlux 1 0 u v t = fun _ ↦ 0 := fun t ↦ funext fun y ↦ by
    simp [dimlessCellFlux_apply, u]
  refine ⟨(isDimensionlessMicrofluidicSol_iff ..).mpr fun t _ x _ ↦
    ⟨(hasDerivAt_const t (0 : ℝ)).differentiableAt, (hvt t x).differentiableAt,
      (hasDerivAt_const x (0 : ℝ)).differentiableAt, (hasDerivAt_const x (-t)).differentiableAt,
      hfl t ▸ (hasDerivAt_const x (0 : ℝ)).differentiableAt,
      hvf t ▸ (hasDerivAt_const x (0 : ℝ)).differentiableAt,
      by rw [hfl t]; simp [u], by rw [(hvt t x).deriv, hvf t]; simp⟩,
    by rw [(hvt (1 / 2) (1 / 2)).deriv, hvf (1 / 2)]; norm_num⟩

/-- Zero-flux boundary condition discrepancy (L651–652, L698–699): for `D = 1, α = 0, L = 1,
u(t, x) = x`, `∂f_n/∂x = 0` everywhere on `ℝ`, yet `¬ HasZeroFluxBC α D L (Ioo 0 1) u`. -/
theorem deriv_flux_zero_not_hasZeroFluxBC :
    let α : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let D : ℝ := 1; let L : ℝ := 1
    let I : Set ℝ := Ioo 0 1; let u : ℝ → ℝ → ℝ := fun _ x ↦ x
    (∀ t x : ℝ, deriv (fun y ↦ D * deriv (u t) y - α t y * u t y) x = 0) ∧
      ¬ HasZeroFluxBC α D L I u := by
  intro α D L I u
  have hflux : ∀ t : ℝ, (fun y ↦ D * deriv (u t) y - α t y * u t y) = fun _ ↦ 1 := fun t ↦
    funext fun y ↦ by simp [D, α, u]
  refine ⟨fun t x ↦ by rw [hflux t]; simp, fun hbc ↦ ?_⟩
  have h0 := ((hasZeroFluxBC_iff ..).mp hbc (1 / 2) ⟨by norm_num, by norm_num⟩).2.2.1
  rw [show deriv (u (1 / 2)) 0 = 1 by simp [u]] at h0; norm_num [D, α, u] at h0

/-! ### 6. High-O₂ formulas, wavespeed sensitivity, and `h₂` (Section 3.1.2 & Section 4) -/

/-- Concrete counterexamples (`k = 1, λ = 1/10, ψ₂ ≡ 1, t = 2/3, x = 1`) for `eq:ex2_1`–`eq:ex2_3`
and L875 (`highO2FrontPaper`, `highO2CharFPaper`, `highO2CharGPaper`, `highO2GrowthKPaper`). -/
theorem highO2Paper_formulas_discrepancy :
    highO2FrontPaper 1 (1 / 10) (fun _ ↦ 1) (2 / 3) ≠
      highO2Front 1 (1 / 10) (fun _ ↦ 1) (2 / 3) ∧
    highO2CharFPaper 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1 ≠
      highO2CharF 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1 ∧
    highO2CharGPaper 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1 ≠
      highO2CharG 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1 ∧
    highO2GrowthKPaper id (1 / 10) 0 (fun _ ↦ 1) (2 / 3) 1 ≠
      highO2GrowthK id (1 / 10) 0 (fun _ ↦ 1) (2 / 3) 1 := by
  have hint : 0 < ∫ η in (0 : ℝ)..(2 / 3 : ℝ), Real.exp (-1 * (1 / 10) * η) := by
    have := tenth_integral_exp_eq (2 / 3)
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : -((2 / 3 : ℝ) / 10) < 0)]
  have hfront : highO2FrontPaper 1 (1 / 10) (fun _ ↦ 1) (2 / 3) ≠
      highO2Front 1 (1 / 10) (fun _ ↦ 1) (2 / 3) := by
    simp only [highO2FrontPaper_apply, highO2Front_apply, one_mul]; intro heq
    have := mul_right_cancel₀ hint.ne' (by linarith :
      (1 : ℝ) * ∫ η in (0 : ℝ)..(2 / 3 : ℝ), Real.exp (-1 * (1 / 10) * η) =
        Real.exp ((1 / 10 : ℝ) * (2 / 3)) *
          ∫ η in (0 : ℝ)..(2 / 3 : ℝ), Real.exp (-1 * (1 / 10) * η))
    linarith [Real.one_lt_exp_iff.mpr (by norm_num : 0 < (1 / 10 : ℝ) * (2 / 3))]
  have hcharF : highO2CharFPaper 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1 ≠
      highO2CharF 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1 := by
    simp only [highO2CharFPaper_apply, highO2CharF_apply]; intro heq; apply hfront
    simp only [highO2FrontPaper_apply, highO2Front_apply]; linarith
  have hcharG : highO2CharGPaper 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1 ≠
      highO2CharG 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1 := by
    simp only [highO2CharGPaper_apply, highO2CharG_apply, one_mul]; intro heq
    have := mul_right_cancel₀ hint.ne' (by linarith :
      Real.exp (-(1 : ℝ) * (1 / 10) * (2 / 3)) *
          ∫ η in (0 : ℝ)..(2 / 3 : ℝ), Real.exp (-1 * (1 / 10) * η) =
        (1 : ℝ) * ∫ η in (0 : ℝ)..(2 / 3 : ℝ), Real.exp (-1 * (1 / 10) * η))
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1 : ℝ) * (1 / 10) * (2 / 3) < 0)]
  exact ⟨hfront, hcharF, hcharG, by rw [highO2GrowthKPaper_apply, highO2GrowthK_eq]; norm_num⟩

/-- Counterexample (`k = 1, ψ₂ ≡ 1, λ = 1/10, t = 2/3`) refuting Section 4 (L1021)'s claim that
increasing `λ` always slows a right-moving front in the high-O₂ model. -/
theorem highO2Front_right_moving_and_speed_increases_with_lam :
    0 < deriv (highO2Front 1 (1 / 10) (fun _ ↦ 1)) (2 / 3) ∧
      0 < deriv (fun l ↦ deriv (highO2Front 1 l (fun _ ↦ 1)) (2 / 3)) (1 / 10) ∧
      deriv (fun l ↦ -(1 / 2 : ℝ) * 1 * l * Real.exp (1 * l * (2 / 3)) +
        1 * 1 * Real.exp (-1 * l * (2 / 3))) (1 / 10) < 0 := by
  have hfun : (fun l ↦ deriv (highO2Front 1 l (fun _ ↦ 1)) (2 / 3)) =
      fun l ↦ (1 : ℝ) * (1 - l / 2) * Real.exp (1 * l * (2 / 3)) :=
    funext fun l ↦ (hasDerivAt_highO2Front_const 1 l 1 (2 / 3)).deriv
  exact ⟨by rw [(hasDerivAt_highO2Front_const 1 (1 / 10) 1 (2 / 3)).deriv]; positivity,
    hfun ▸ (highO2Front_const_speed_lam_sign_flip (k := 1) (ψ₂ := 1) (t := 2 / 3)
      (lam := 1 / 10) one_pos (by norm_num)).2.2 (by norm_num),
    highO2FrontPaper_speed_lam_neg (k := 1) (ψ₂ := 1) (t := 2 / 3) (lam := 1 / 10)
      one_pos (by norm_num) (by norm_num) one_pos.le⟩

/-- Discrepancies in L882: `(1 - e^{-2λt}) / (4λ) ≠ (1 - e^{-2λt}) / 4` and
`highO2ExactC0 ≠ highO2PaperH2` (at `λ = 1/10, t = 2/3` and at `λ = 0, t = 1`). -/
theorem highO2_L882_quad_coeff_and_C0_discrepancy :
    (1 - Real.exp (-2 * (1 / 10 : ℝ) * (2 / 3))) / (4 * (1 / 10)) ≠
      (1 - Real.exp (-2 * (1 / 10 : ℝ) * (2 / 3))) / 4 ∧
    highO2ExactC0 (1 / 10) (fun _ ↦ 1) (2 / 3) ≠
      highO2PaperH2 (1 / 10) (fun _ ↦ 1) (2 / 3) ∧
    highO2ExactC0 0 (fun _ ↦ 1) 1 ≠ highO2PaperH2 0 (fun _ ↦ 1) 1 := by
  have hquad : (1 - Real.exp (-2 * (1 / 10 : ℝ) * (2 / 3))) / (4 * (1 / 10)) ≠
      (1 - Real.exp (-2 * (1 / 10 : ℝ) * (2 / 3))) / 4 := by
    have hpos : 0 < 1 - Real.exp (-2 * (1 / 10 : ℝ) * (2 / 3)) := by
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : -2 * (1 / 10 : ℝ) * (2 / 3) < 0)]
    intro heq; rw [div_eq_mul_inv, div_eq_mul_inv] at heq
    have := mul_left_cancel₀ hpos.ne' heq; norm_num at this
  have hC0_tenth : highO2ExactC0 (1 / 10) (fun _ ↦ 1) (2 / 3) ≠
      highO2PaperH2 (1 / 10) (fun _ ↦ 1) (2 / 3) := by
    set fE := highO2Front 1 (1 / 10) (fun _ ↦ 1)
    set fP := highO2FrontPaper 1 (1 / 10) (fun _ ↦ 1)
    have hfE : ∀ η, fE η = (19 / 2) * (Real.exp (η / 10) - 1) := fun η ↦ by
      have hexp : Real.exp (η / 10) * Real.exp (-(η / 10)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      simp only [fE, highO2Front_apply, one_mul, show (1 / 10 : ℝ) * η = η / 10 by ring]
      linear_combination 10 * Real.exp (η / 10) * tenth_integral_exp_eq η - 10 * hexp
    have hfP : ∀ η, fP η =
        10 * (1 - Real.exp (-(η / 10))) - (1 / 2) * (Real.exp (η / 10) - 1) := fun η ↦ by
      simp only [fP, highO2FrontPaper_apply, one_mul, show (1 / 10 : ℝ) * η = η / 10 by ring]
      linear_combination 10 * tenth_integral_exp_eq η
    let gE : ℝ → ℝ := fun η ↦ ((1 / 10 : ℝ) / 2) * (fE η) ^ 2 + (1 - (1 / 10 : ℝ) / 2) * fE η
    let gP : ℝ → ℝ := fun η ↦ ((1 : ℝ) / 2) * (fP η) ^ 2 + (1 - (1 / 10 : ℝ) / 2) * fP η
    have hpt : ∀ η ∈ Icc (0 : ℝ) (2 / 3), gE η ≤ gP η ∧ (η = 2 / 3 → gE η < gP η) := by
      intro η ⟨h0, h23⟩; set u : ℝ := η / 10
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 / 15 := by dsimp [u]; linarith
      obtain ⟨hp, hn⟩ := exp_cubic_bounds hu0 (by linarith)
      have hu2 : u ^ 2 ≤ (1 / 15) * u := by nlinarith
      have hu3 : u ^ 3 * (2 / 9) ≤ u ^ 2 / 2 := by nlinarith
      have hfE_lo : (19 / 2) * u ≤ fE η := by rw [hfE]; linarith [Real.add_one_le_exp u]
      have hfE_hi : fE η ≤ (152 / 15) * u := by rw [hfE]; linarith
      have hdiff : fE η - fP η ≤ 20 * u ^ 2 := by rw [hfE, hfP]; linarith
      have hfP_lo : 8 * u ≤ fP η := by linarith
      have hgap : 7 * u ^ 2 ≤ gP η - gE η := by dsimp [gP, gE]; nlinarith
      exact ⟨by linarith [sq_nonneg u],
        fun hη ↦ by linarith [sq_pos_of_pos (show 0 < u by dsimp [u]; linarith)]⟩
    have hgE : ContinuousOn gE (Icc 0 (2 / 3)) :=
      Continuous.continuousOn (by rw [show gE = fun η ↦ ((1 / 10 : ℝ) / 2) * (fE η) ^ 2 +
        (1 - (1 / 10 : ℝ) / 2) * fE η from rfl, funext hfE]; fun_prop)
    have hgP : ContinuousOn gP (Icc 0 (2 / 3)) :=
      Continuous.continuousOn (by rw [show gP = fun η ↦ ((1 : ℝ) / 2) * (fP η) ^ 2 +
        (1 - (1 / 10 : ℝ) / 2) * fP η from rfl, funext hfP]; fun_prop)
    rw [highO2ExactC0_apply, highO2PaperH2_apply]
    exact (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (0 : ℝ) < 2 / 3) hgE hgP (fun η hη ↦ (hpt η ⟨hη.1.le, hη.2⟩).1)
      ⟨2 / 3, ⟨by norm_num, le_rfl⟩, (hpt (2 / 3) ⟨by norm_num, le_rfl⟩).2 rfl⟩).ne
  have hC0_zero : highO2ExactC0 0 (fun _ ↦ 1) 1 ≠ highO2PaperH2 0 (fun _ ↦ 1) 1 := by
    have hfp0 : ∀ η, highO2FrontPaper 1 0 (fun _ ↦ 1) η = η := fun η ↦ by
      simp [highO2FrontPaper_apply]
    have hpap : highO2PaperH2 0 (fun _ ↦ 1) 1 = 2 / 3 := by
      simp only [highO2PaperH2_apply, hfp0, zero_div, sub_zero, one_mul]
      have hd : ∀ η ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun τ : ℝ ↦ τ ^ 3 / 6 + τ ^ 2 / 2) ((1 / 2 : ℝ) * η ^ 2 + η) η :=
        fun η _ ↦ by convert (((hasDerivAt_pow 3 η).div_const 6).add
          ((hasDerivAt_pow 2 η).div_const 2)) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
    rw [show highO2ExactC0 0 (fun _ ↦ 1) 1 = 1 / 2 by simp [highO2ExactC0_apply], hpap]; norm_num
  exact ⟨hquad, hC0_tenth, hC0_zero⟩

/-! ### 7. Low-O₂ gradient and symmetric profiles & front bound (Section 3.1.2, L949, L953, L973) -/

/-- Exact reciprocal relation and counterexample for L949/L953: `lowO2GradSmallU0Profile` equals
`(((1 - S²) + 2 S sinh(x / √10)) / (1 + S²))⁹`, strictly differing from L953's printed reciprocal
at `ψ ≡ 1, t = 2/3, x = 1`. -/
theorem lowO2GradSmallU0Profile_L953_discrepancy :
    (∀ (ψ : ℝ → ℝ) (t x : ℝ),
      0 < 1 - Real.exp (-x * Real.sqrt (1 / 10)) * lowO2GradS 1 (1 / 10) ψ t →
      0 < Real.exp (-x * Real.sqrt (1 / 10)) + lowO2GradS 1 (1 / 10) ψ t →
      let S := lowO2GradS 1 (1 / 10) ψ t
      (Real.cosh (Real.sqrt (1 / 10) * lowO2GradG 1 (1 / 10) ψ t x) /
          Real.cosh (Real.sqrt (1 / 10) * x)) ^ 9 =
        ((1 + S ^ 2) / ((1 - S ^ 2) + 2 * S * Real.sinh (x / Real.sqrt 10))) ^ 9 ∧
      lowO2GradSmallU0Profile 1 1 (1 / 10) 1 ψ t x =
        (((1 - S ^ 2) + 2 * S * Real.sinh (x / Real.sqrt 10)) / (1 + S ^ 2)) ^ 9) ∧
    (let S := lowO2GradS 1 (1 / 10) (fun _ ↦ 1) (2 / 3)
     lowO2GradSmallU0Profile 1 1 (1 / 10) 1 (fun _ ↦ 1) (2 / 3) 1 ≠
       ((1 + S ^ 2) / ((1 - S ^ 2) + 2 * S * Real.sinh (1 / Real.sqrt 10))) ^ 9) := by
  have hsqrt : ∀ x : ℝ, Real.sqrt (1 / 10) * x = x / Real.sqrt 10 := fun x ↦ by
    rw [Real.sqrt_div one_pos.le, Real.sqrt_one]; ring
  have halg : ∀ (ψ : ℝ → ℝ) (t x : ℝ),
      0 < 1 - Real.exp (-x * Real.sqrt (1 / 10)) * lowO2GradS 1 (1 / 10) ψ t →
      0 < Real.exp (-x * Real.sqrt (1 / 10)) + lowO2GradS 1 (1 / 10) ψ t →
      let S := lowO2GradS 1 (1 / 10) ψ t
      (Real.cosh (Real.sqrt (1 / 10) * lowO2GradG 1 (1 / 10) ψ t x) /
          Real.cosh (Real.sqrt (1 / 10) * x)) ^ 9 =
        ((1 + S ^ 2) / ((1 - S ^ 2) + 2 * S * Real.sinh (x / Real.sqrt 10))) ^ 9 ∧
      lowO2GradSmallU0Profile 1 1 (1 / 10) 1 ψ t x =
        (((1 - S ^ 2) + 2 * S * Real.sinh (x / Real.sqrt 10)) / (1 + S ^ 2)) ^ 9 := by
    intro ψ t x hn hd S
    have hc := hsqrt x ▸ cosh_lowO2GradG_div_cosh_eq (by norm_num : (0 : ℝ) < 1 / 10) 1 ψ hn hd
    refine ⟨by rw [hsqrt x]; exact congrArg (· ^ 9) hc, ?_⟩
    rw [lowO2GradSmallU0Profile_apply, one_mul,
      show ((1 - 1 * (1 / 10 : ℝ)) / (1 * (1 / 10)) : ℝ) = (9 : ℕ) by norm_num,
      Real.rpow_natCast, ← inv_div, hsqrt x, hc, inv_div]
  refine ⟨halg, ?_⟩; intro S
  have hS_eq : S = Real.tan (1 / 30) := by simp [S, lowO2GradS_apply]; ring_nf
  have hS_pos : 0 < S := hS_eq ▸ Real.tan_pos_of_pos_of_lt_pi_div_two (by norm_num)
    (by linarith [Real.pi_gt_three])
  have hcos_gt : (1 / 2 : ℝ) < Real.cos (1 / 30) := by
    linarith [Real.one_sub_sq_div_two_lt_cos (by norm_num : (1 / 30 : ℝ) ≠ 0)]
  have hS_lt : S < 1 / 15 := by
    rw [hS_eq, Real.tan_eq_sin_div_cos, div_lt_iff₀ (by linarith)]
    linarith [Real.sin_lt (by norm_num : (0 : ℝ) < 1 / 30)]
  have hκ_gt : (1 / 4 : ℝ) < Real.sqrt (1 / 10) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤
      1 / 4)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsinh_gt : (1 / 8 : ℝ) < Real.sinh (Real.sqrt (1 / 10) * 1) := by
    rw [Real.sinh_eq]
    linarith [Real.add_one_lt_exp (show Real.sqrt (1 / 10) * 1 ≠ 0 by positivity),
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity) : -(Real.sqrt (1 / 10) * 1) ≤ 0)]
  have hexp_le1 : Real.exp (-1 * Real.sqrt (1 / 10)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _))
  obtain ⟨_, hprof⟩ := halg (fun _ ↦ 1) (2 / 3) 1 (by nlinarith) (by positivity)
  rw [hprof, ← hsqrt 1]
  have hr : 1 < ((1 - S ^ 2) + 2 * S * Real.sinh (Real.sqrt (1 / 10) * 1)) / (1 + S ^ 2) :=
    (one_lt_div (by positivity)).mpr (by nlinarith)
  have hgt : 1 < (((1 - S ^ 2) + 2 * S * Real.sinh (Real.sqrt (1 / 10) * 1)) / (1 + S ^ 2)) ^ 9 :=
    one_lt_pow₀ hr (by norm_num)
  have hlt : ((1 + S ^ 2) / ((1 - S ^ 2) +
    2 * S * Real.sinh (Real.sqrt (1 / 10) * 1))) ^ 9 < 1 := by
    rw [← inv_div]; exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hr) (by norm_num)
  dsimp only [S] at hgt hlt; linarith

/-- Refutation of Section 3.1.2 (L953)'s claimed equivalence between `x*(t) ≤ 1` and
`T(t) ≤ tanh(1/2)` in both directions. -/
theorem lowO2GradFront_le_one_not_iff_calT_le_tanh_half :
    (lowO2GradFront 1 (1 / 10) (fun _ ↦ 1) 1 ≤ 1 ∧
      ¬ (calT (fun _ ↦ 1) 1 ≤ Real.tanh (1 / 2))) ∧
    (calT (fun _ ↦ 1) (3 / 8) ≤ Real.tanh (1 / 2) ∧
      ¬ (lowO2GradFront 1 4 (fun _ ↦ 1) (3 / 8) ≤ 1)) := by
  have h1 : lowO2GradFront 1 (1 / 10) (fun _ ↦ 1) 1 ≤ 1 := by
    set S := lowO2GradS 1 (1 / 10) (fun _ ↦ 1) 1
    have hS_eq : S = Real.tan (1 / 20) := by simp [S, lowO2GradS_apply]; ring_nf
    have hS0 : 0 ≤ S := (hS_eq ▸ Real.tan_pos_of_pos_of_lt_pi_div_two (by norm_num)
      (by linarith [Real.pi_gt_three])).le
    have hcos_gt : (9 / 10 : ℝ) < Real.cos (1 / 20) := by
      linarith [Real.one_sub_sq_div_two_lt_cos (by norm_num : (1 / 20 : ℝ) ≠ 0)]
    have hS_lt : S < 1 / 18 := by
      rw [hS_eq, Real.tan_eq_sin_div_cos, div_lt_iff₀ (by linarith)]
      linarith [Real.sin_lt (by norm_num : (0 : ℝ) < 1 / 20)]
    have hsq : (1 / 4 : ℝ) ≤ Real.sqrt (1 / 10) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hexp_lo : (9 / 8 : ℝ) ≤ Real.exp (Real.sqrt (1 / 10) / 2) := by
      linarith [Real.add_one_le_exp (Real.sqrt (1 / 10) / 2)]
    have htanh := tanh_lower_of_exp_bounds (x := Real.sqrt (1 / 10) / 2) (E_lo := 9 / 8)
      (E_hi := 8 / 9) (by norm_num) (by norm_num) hexp_lo
      (by rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith))
    exact (lowO2GradFront_le_one_iff (by norm_num : (0 : ℝ) < 1 / 10) 1 (fun _ ↦ 1)
      hS0 (by linarith)).mpr (by linarith)
  have h3 : calT (fun _ ↦ 1) (3 / 8) ≤ Real.tanh (1 / 2) := by
    rw [calT_const_one]
    have hlo : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hhi : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith [tanh_lower_of_exp_bounds (x := (1 / 2 : ℝ)) (E_lo := 3 / 2) (E_hi := 2 / 3)
      (by norm_num) (by norm_num) hlo hhi]
  have h4 : ¬ (lowO2GradFront 1 4 (fun _ ↦ 1) (3 / 8) ≤ 1) := by
    set S := lowO2GradS 1 4 (fun _ ↦ 1) (3 / 8)
    have hS_eq : S = Real.tan (3 / 4) := by simp [S, lowO2GradS_apply]; ring_nf
    have hpi_gt : (3 / 4 : ℝ) < Real.pi / 4 := by linarith [Real.pi_gt_three]
    have hS0 : 0 ≤ S := (hS_eq ▸ Real.tan_pos_of_pos_of_lt_pi_div_two (by norm_num)
      (by linarith)).le
    have hS1 : S < 1 := by
      rw [hS_eq, ← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩ hpi_gt
    have hsin_gt : (87 / 128 : ℝ) < Real.sin (3 / 4) := by
      linarith [Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 3 / 4)]
    have hcos_lt : Real.cos (3 / 4) < 7 / 8 := by
      have hlt := Real.strictAntiOn_cos ⟨by positivity, by linarith⟩
        ⟨by positivity, by linarith⟩ (by linarith [Real.pi_lt_four] : Real.pi / 6 < 3 / 4)
      rw [Real.cos_pi_div_six] at hlt
      have hsq3 : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      linarith
    have hS_gt : (87 / 112 : ℝ) < S := by
      rw [hS_eq, Real.tan_eq_sin_div_cos,
        lt_div_iff₀ (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)]
      nlinarith
    have htanh_1 : Real.tanh 1 < 77 / 100 := by
      have hp := Real.exp_pos 1
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
        div_div_div_cancel_right₀ two_ne_zero]
      field_simp; nlinarith [Real.exp_one_lt_d9]
    rw [lowO2GradFront_le_one_iff (by norm_num : (0 : ℝ) < 4) 1 (fun _ ↦ 1) hS0 hS1,
      show Real.sqrt 4 / 2 = 1 by rw [show (4 : ℝ) =
        2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num]
    dsimp only [S] at hS_gt; linarith
  exact ⟨⟨h1, by rw [calT_const_one]; linarith [Real.tanh_lt_one (1 / 2 : ℝ)]⟩, ⟨h3, h4⟩⟩

/-- Discrepancy for Section 3.1.2 (L973, symmetric configuration) at `m₀ = 1, k = 1, λ = 1/10,
u₀ = 1, ψ ≡ 1, t = 2/3, x = 1`: while L973 already prints the exact `sinh` ratio
`sinh(√λ x) / sinh(√λ G)`, evaluating it with `eq:ex3b_2`'s printed `arctan` map
`lowO2SymmGPaper` differs strictly from `lowO2SymmSmallU0Profile`. -/
theorem lowO2SymmSmallU0Profile_L973_discrepancy :
    lowO2SymmSmallU0Profile 1 1 (1 / 10) 1 (fun _ ↦ 1) (2 / 3) 1 ≠
      1 * (Real.sinh (Real.sqrt (1 / 10) * 1) /
        Real.sinh (Real.sqrt (1 / 10) * lowO2SymmGPaper 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1)) ^
          ((1 - 1 * (1 / 10 : ℝ)) / (1 * (1 / 10))) := by
  set κ := Real.sqrt (1 / 10)
  set G := lowO2SymmG 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1
  set GP := lowO2SymmGPaper 1 (1 / 10) (fun _ ↦ 1) (2 / 3) 1
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by norm_num)
  have hκ_lt1 : κ < 1 := (show κ = Real.sqrt (1 / 10) from rfl) ▸
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  set y : ℝ := Real.exp (-1 * (1 / 10 : ℝ) * (2 / 3)) * Real.tanh (1 * κ / 2)
  have htanh_pos : 0 < Real.tanh (1 * κ / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)
  have htanh_half : Real.tanh (1 * κ / 2) < 1 / 2 := by
    have h1 : Real.exp (κ / 2) ^ 2 = Real.exp κ := by
      rw [sq, ← Real.exp_add]; ring_nf
    have h3 : Real.exp κ < 3 := lt_trans (Real.exp_lt_exp.mpr hκ_lt1) Real.exp_one_lt_three
    have hp := Real.exp_pos (κ / 2)
    rw [one_mul, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ two_ne_zero, Real.exp_neg]
    field_simp; linarith
  have hy_pos : 0 < y := mul_pos (Real.exp_pos _) htanh_pos
  have hy_lt_tanh : y < Real.tanh (1 * κ / 2) :=
    mul_lt_of_lt_one_left htanh_pos (Real.exp_lt_one_iff.mpr (by norm_num))
  have hy_half : y < 1 / 2 := lt_trans hy_lt_tanh htanh_half
  have hy_lt_artanh : y < Real.artanh y := by
    rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩,
      show y < 1 / 2 * Real.log ((1 + y) / (1 - y)) ↔
        2 * y < Real.log ((1 + y) / (1 - y)) by constructor <;> intro h <;> linarith,
      ← Real.log_exp (2 * y)]
    refine Real.log_lt_log (Real.exp_pos _) ?_
    obtain ⟨hp, _⟩ := exp_cubic_bounds (by linarith : 0 ≤ 2 * y) (by linarith)
    have hcub : (2 * y) ^ 3 * (2 / 9) < 2 * y ^ 3 := by nlinarith [sq_pos_of_pos hy_pos]
    rw [lt_div_iff₀ (by linarith : 0 < 1 - y)]; nlinarith [sq_pos_of_pos hy_pos]
  have hGP_pos : 0 < GP := by
    dsimp [GP]; rw [lowO2SymmGPaper_apply, calT_const_one]
    exact mul_pos (div_pos two_pos hκ_pos) (Real.arctan_pos.mpr hy_pos)
  have hGP_lt_G : GP < G := by
    dsimp [GP, G]; rw [lowO2SymmGPaper_apply, lowO2SymmG_apply, calT_const_one]
    exact mul_lt_mul_of_pos_left (lt_trans (Real.arctan_lt_self hy_pos) hy_lt_artanh)
      (div_pos two_pos hκ_pos)
  have hsinhGP_pos : 0 < Real.sinh (κ * GP) := Real.sinh_pos_iff.mpr (mul_pos hκ_pos hGP_pos)
  have hsinhGP_lt := Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hGP_lt_G hκ_pos)
  simp only [lowO2SymmSmallU0Profile_apply, one_mul]
  rw [show (1 - 1 / 10 : ℝ) / (1 / 10) = (9 : ℕ) by norm_num]; simp only [Real.rpow_natCast]
  have hsinh1_pos : 0 < Real.sinh (κ * 1) := Real.sinh_pos_iff.mpr (mul_pos hκ_pos one_pos)
  exact (pow_lt_pow_left₀ (div_lt_div_of_pos_left hsinh1_pos hsinhGP_pos hsinhGP_lt)
    (div_nonneg hsinh1_pos.le (hsinhGP_pos.trans hsinhGP_lt).le) (by norm_num : (9 : ℕ) ≠ 0)).ne

/-! ### 8. Discussion PDE typo and low-O₂ front speed factor (Section 4, L1002 & L1021) -/

/-- Discrepancy in Section 4 (L1002): `u(t, x) = x, α = 1, β = 0, D = 1` satisfies L1002's
printed PDE `u_t = D u_{xx} - (α u_x)_x + β u (1 - u)`, yet fails `IsChemotaxisParabolicSol`. -/
theorem discussion_L1002_chemotaxis_pde_discrepancy :
    let α : ℝ → ℝ → ℝ := fun _ _ ↦ 1; let β : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let D : ℝ := 1; let I : Set ℝ := Ioo 0 1; let Ω : Set ℝ := Ioo 0 1
    let u : ℝ → ℝ → ℝ := fun _ x ↦ x
    (∀ t ∈ I, ∀ x ∈ Ω, deriv (fun s ↦ u s x) t = D * deriv (deriv (u t)) x -
      deriv (fun y ↦ α t y * deriv (u t) y) x + β t x * u t x * (1 - u t x)) ∧
    ¬ IsChemotaxisParabolicSol α β D I Ω u := by
  intro α β D I Ω u
  have hdu : ∀ t : ℝ, deriv (u t) = fun _ ↦ 1 := fun t ↦ funext fun y ↦ by simp [u]
  refine ⟨fun t _ x _ ↦ ?_, fun hsol ↦ ?_⟩
  · rw [hdu t, show (fun y ↦ α t y * (1 : ℝ)) = fun _ ↦ 1 from funext fun _ ↦ by simp [α]]
    simp [u, β]
  · have hpde := ((isChemotaxisParabolicSol_iff ..).mp hsol (1 / 2) ⟨by norm_num, by norm_num⟩
      (1 / 2) ⟨by norm_num, by norm_num⟩).2.2.2.2
    rw [hdu (1 / 2), show (fun y ↦ α (1 / 2) y * u (1 / 2) y) = fun y ↦ y from
      funext fun y ↦ by simp [α, u]] at hpde
    simp [u, β] at hpde

/-- Discrepancy in Section 4 (L1021): `(√λ / cos(k λ T)) ψ₂(t)` omits `k` relative to
`lowO2GradFrontSpeed k λ ψ₂ t` (`k ≠ 1`), witnessed at `k = 2, λ = 1, ψ₂ ≡ 1, t = 0`. -/
theorem lowO2GradFrontSpeed_L1021_discrepancy :
    (∀ {k lam : ℝ} {ψ₂ : ℝ → ℝ} {t : ℝ}, k ≠ 1 → 0 < lam → ψ₂ t ≠ 0 →
      Real.cos (k * lam * calT ψ₂ t) ≠ 0 →
      lowO2GradFrontSpeed k lam ψ₂ t ≠ Real.sqrt lam / Real.cos (k * lam * calT ψ₂ t) * ψ₂ t) ∧
    (deriv (lowO2GradFront 2 1 (fun _ ↦ 1)) 0 = 2 ∧
      lowO2GradFrontSpeed 2 1 (fun _ ↦ 1) 0 = 2 ∧
      lowO2GradFrontSpeed 2 1 (fun _ ↦ 1) 0 ≠
        Real.sqrt 1 / Real.cos (2 * 1 * calT (fun _ ↦ 1) 0) * 1) := by
  have hgen : ∀ {k lam : ℝ} {ψ₂ : ℝ → ℝ} {t : ℝ}, k ≠ 1 → 0 < lam → ψ₂ t ≠ 0 →
      Real.cos (k * lam * calT ψ₂ t) ≠ 0 →
      lowO2GradFrontSpeed k lam ψ₂ t ≠ Real.sqrt lam / Real.cos (k * lam * calT ψ₂ t) * ψ₂ t := by
    intro k lam ψ₂ t hk hlam hψ hcos heq
    rw [lowO2GradFrontSpeed_apply, div_eq_mul_inv, div_eq_mul_inv] at heq
    have hmul := mul_right_cancel₀ (inv_ne_zero hcos) (by linear_combination heq :
      (k * Real.sqrt lam * ψ₂ t) * (Real.cos (k * lam * calT ψ₂ t))⁻¹ =
        (Real.sqrt lam * ψ₂ t) * (Real.cos (k * lam * calT ψ₂ t))⁻¹)
    exact hk (mul_right_cancel₀ (mul_ne_zero (Real.sqrt_pos.mpr hlam).ne' hψ) (by linarith))
  have hder := (hasDerivAt_lowO2GradFront (lam := 1) one_pos 2 (ψ := fun _ ↦ 1)
    continuous_const (t := 0) (by simp [Real.pi_pos])).deriv
  have hspeed : lowO2GradFrontSpeed 2 1 (fun _ ↦ 1) 0 = 2 := by simp [lowO2GradFrontSpeed_apply]
  exact ⟨hgen, hder.trans hspeed, hspeed, hgen (by norm_num) one_pos one_ne_zero (by simp)⟩

/-! ### 9. Appendix A.4 dominant-growth first-order formula (L1220) -/

/-- Counterexample for Appendix A.4 (L1220) at `β = 2, a = 1, ω = 1, r* = 1, t = π/2`:
`oscDomGrowthApprox 2 1 1 1 (π / 2) > 1` whereas L1220's printed expression is `< 1`. -/
theorem oscDomGrowthApprox_L1220_discrepancy :
    let β : ℝ := 2; let a : ℝ := 1; let ω : ℝ := 1; let r_star : ℝ := 1
    let t : ℝ := Real.pi / 2; let γ : ℝ := Real.sqrt (β ^ 2 + ω ^ 2)
    let paperL1220 : ℝ :=
      1 + ((r_star - 1) * γ ^ 2 * ω - a * ((γ ^ 2 * r_star - γ + ω ^ 2 * Real.exp (β * t)) *
        Real.sin (ω * t) + ω * β * Real.exp (β * t) * Real.cos (ω * t) - β * ω)) /
        (ω * γ ^ 2 * Real.exp (β * t))
    1 < oscDomGrowthApprox β a ω r_star t ∧ paperL1220 < 1 ∧
      oscDomGrowthApprox β a ω r_star t ≠ paperL1220 := by
  intro β a ω r_star t γ paperL1220
  have hexp_gt : 2 < Real.exp Real.pi := by
    linarith [Real.add_one_lt_exp Real.pi_pos.ne', Real.pi_gt_three]
  have hexact : 1 < oscDomGrowthApprox β a ω r_star t := by
    rw [show oscDomGrowthApprox β a ω r_star t = 1 + (Real.exp Real.pi - 2) / (5 * Real.exp Real.pi)
      by simp only [oscDomGrowthApprox_apply, β, a, ω, r_star, t, one_mul, Real.sin_pi_div_two,
        Real.cos_pi_div_two]; ring_nf]
    linarith [div_pos (by linarith : 0 < Real.exp Real.pi - 2)
      (by positivity : 0 < 5 * Real.exp Real.pi)]
  have hγ_sq : γ ^ 2 = 5 := by
    dsimp [γ, β, ω]; rw [show (2 : ℝ) ^ 2 + 1 ^ 2 = 5 by norm_num, Real.sq_sqrt (by norm_num)]
  have hγ_lt3 : γ < 3 := by
    dsimp [γ, β, ω]; rw [show (2 : ℝ) ^ 2 + 1 ^ 2 = 5 by norm_num]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpap : paperL1220 < 1 := by
    rw [show paperL1220 = 1 - (Real.exp Real.pi + (3 - γ)) / (5 * Real.exp Real.pi) by
      dsimp only [paperL1220]; rw [hγ_sq]
      simp only [β, a, ω, r_star, t, one_mul, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring_nf]
    linarith [div_pos (by linarith : 0 < Real.exp Real.pi + (3 - γ))
      (by positivity : 0 < 5 * Real.exp Real.pi)]
  exact ⟨hexact, hpap, by linarith⟩

/-! ### 10. Low-O₂ `equfin` (`L942`, `L968`), boundary normalization (`L922`, `L925`, `L956`,
  `L957`),
and normalized wavefront speed reversal (`L1019`, `L1021`) -/

private lemma integral_mul_exp_integral_eq {p : ℝ → ℝ} {t : ℝ}
    (hp : ContinuousOn p (uIcc (0 : ℝ) t)) :
    ∫ η in (0 : ℝ)..t, p η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ) =
      Real.exp (∫ η in (0 : ℝ)..t, p η) - 1 := by
  let a : ℝ := min 0 t
  let b : ℝ := max 0 t
  have hab : a ≤ b := min_le_max
  let p' : ℝ → ℝ := fun z ↦ p (projIcc a b hab z)
  have hp' : Continuous p' :=
    hp.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  have h_eq : ∀ η ∈ uIcc (0 : ℝ) t, p' η = p η := fun η hη ↦ by
    dsimp only [p']; rw [projIcc_of_mem hab hη]
  have h_inner : ∀ η ∈ uIcc (0 : ℝ) t,
      ∫ ξ in (0 : ℝ)..η, p ξ = ∫ ξ in (0 : ℝ)..η, p' ξ := fun η hη ↦
    intervalIntegral.integral_congr fun ξ hξ ↦
      (h_eq ξ ((convex_uIcc (0 : ℝ) t).ordConnected.uIcc_subset left_mem_uIcc hη hξ)).symm
  have h_outer :
      ∫ η in (0 : ℝ)..t, p η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ) =
        ∫ η in (0 : ℝ)..t, p' η * Real.exp (∫ ξ in (0 : ℝ)..η, p' ξ) :=
    intervalIntegral.integral_congr fun η hη ↦ by rw [← h_eq η hη, h_inner η hη]
  have h_outer_P : ∫ η in (0 : ℝ)..t, p η = ∫ η in (0 : ℝ)..t, p' η :=
    intervalIntegral.integral_congr fun η hη ↦ (h_eq η hη).symm
  rw [h_outer, h_outer_P]
  have hder : ∀ η ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ Real.exp (∫ ξ in (0 : ℝ)..τ, p' ξ))
        (p' η * Real.exp (∫ ξ in (0 : ℝ)..η, p' ξ)) η := fun η _ ↦ by
    simpa [mul_comm] using (hp'.integral_hasStrictDerivAt 0 η).hasDerivAt.exp
  have hP' : Continuous (fun τ ↦ ∫ ξ in (0 : ℝ)..τ, p' ξ) :=
    continuous_iff_continuousAt.mpr
      fun τ ↦ (hp'.integral_hasStrictDerivAt 0 τ).hasDerivAt.continuousAt
  have hint : IntervalIntegrable
      (fun η ↦ p' η * Real.exp (∫ ξ in (0 : ℝ)..η, p' ξ)) volume 0 t :=
    (hp'.mul (Real.continuous_exp.comp hP')).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint, intervalIntegral.integral_same,
    Real.exp_zero]

private lemma exp_neg_half_bounds :
    (1 / 2 : ℝ) < Real.exp (-1 / 2) ∧ Real.exp (-1 / 2) < 2 / 3 := by
  have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 2 : ℝ)]
  have h2 : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
  refine ⟨?_, ?_⟩
  · rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]; norm_num; exact h1
  · rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; exact h2

private lemma tan_half_bounds {η : ℝ} (hη : η ∈ Icc (-1 / 4 : ℝ) (1 / 4)) :
    Real.cos (η / 2) ≠ 0 ∧ |Real.tan (η / 2)| < 1 / 7 := by
  have habs : |η / 2| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hcos : (9 / 10 : ℝ) < Real.cos (η / 2) := by
    have hsq : (η / 2) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (η / 2), habs]) habs
    linarith [Real.one_sub_sq_div_two_le_cos (x := η / 2)]
  have hcos_pos : 0 < Real.cos (η / 2) := by linarith
  have hsin : |Real.sin (η / 2)| ≤ 1 / 8 := (Real.abs_sin_le_abs).trans habs
  refine ⟨hcos_pos.ne', ?_⟩
  rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_pos, div_lt_iff₀ hcos_pos]
  linarith

private lemma lowO2GradProfilePaper_eval_zero_growth {t : ℝ} (ht : t ∈ Icc (-1 / 4 : ℝ) (1 / 4)) :
    let E : ℝ := Real.cosh (lowO2GradG 1 1 (fun _ ↦ 1) t (1 / 2)) / Real.cosh (1 / 2)
    lowO2GradProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) t (1 / 2) =
      E / (1 + E) := by
  intro E
  obtain ⟨hElo, hEhi⟩ := exp_neg_half_bounds
  have hS_bd : ∀ η ∈ Icc (-1 / 4 : ℝ) (1 / 4),
      Real.cos (1 * 1 * calT (fun _ ↦ 1) η / 2) ≠ 0 ∧ |lowO2GradS 1 1 (fun _ ↦ 1) η| < 1 / 7 := by
    intro η hη
    have hb := tan_half_bounds hη
    simpa [lowO2GradS_apply, calT_const_one] using hb
  have hSt := (hS_bd t ht).2
  have hSt_abs := abs_lt.mp hSt
  have hnumG : 0 < 1 - Real.exp (-(1 / 2 : ℝ) * Real.sqrt 1) * lowO2GradS 1 1 (fun _ ↦ 1) t := by
    rw [Real.sqrt_one, mul_one, show -(1 / 2 : ℝ) = -1 / 2 by ring]; nlinarith
  have hdenG : 0 < Real.exp (-(1 / 2 : ℝ) * Real.sqrt 1) + lowO2GradS 1 1 (fun _ ↦ 1) t := by
    rw [Real.sqrt_one, mul_one, show -(1 / 2 : ℝ) = -1 / 2 by ring]; linarith
  set s : ℝ := lowO2GradG 1 1 (fun _ ↦ 1) t (1 / 2)
  have hEs_eq : Real.exp (-s * Real.sqrt 1) =
      (Real.exp (-1 / 2) + lowO2GradS 1 1 (fun _ ↦ 1) t) /
        (1 - Real.exp (-1 / 2) * lowO2GradS 1 1 (fun _ ↦ 1) t) := by
    dsimp only [s]; rw [lowO2GradG_apply, Real.sqrt_one, mul_one, mul_one, one_div_one, one_mul,
      show -(1 / 2 : ℝ) = -1 / 2 by ring, Real.exp_neg, Real.exp_log (by
        rw [Real.sqrt_one, mul_one, show -(1 / 2 : ℝ) = -1 / 2 by ring] at hnumG hdenG
        exact div_pos hnumG hdenG), inv_div]
  have hnumG' : (19 / 21 : ℝ) < 1 - Real.exp (-1 / 2) * lowO2GradS 1 1 (fun _ ↦ 1) t ∧
      1 - Real.exp (-1 / 2) * lowO2GradS 1 1 (fun _ ↦ 1) t < 23 / 21 := by
    constructor <;> nlinarith
  have hdenG' : (5 / 14 : ℝ) < Real.exp (-1 / 2) + lowO2GradS 1 1 (fun _ ↦ 1) t ∧
      Real.exp (-1 / 2) + lowO2GradS 1 1 (fun _ ↦ 1) t < 17 / 21 := by
    constructor <;> linarith
  have hEs_lo : (15 / 46 : ℝ) < Real.exp (-s * Real.sqrt 1) := by
    rw [hEs_eq, lt_div_iff₀ (by linarith [hnumG'.1])]; linarith [hdenG'.1, hnumG'.2]
  have hEs_hi : Real.exp (-s * Real.sqrt 1) < 1 := by
    rw [hEs_eq, div_lt_one (by linarith [hnumG'.1])]; linarith [hdenG'.2, hnumG'.1]
  have hsub_icc : uIcc (0 : ℝ) t ⊆ Icc (-1 / 4) (1 / 4) :=
    (convex_Icc (-1 / 4 : ℝ) (1 / 4)).ordConnected.uIcc_subset
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1 / 4) (1 / 4)) ht
  have hcos : ∀ η ∈ uIcc (0 : ℝ) t, Real.cos (1 * 1 * calT (fun _ ↦ 1) η / 2) ≠ 0 :=
    fun η hη ↦ (hS_bd η (hsub_icc hη)).1
  have hnum : ∀ η ∈ uIcc (0 : ℝ) t,
      0 < 1 + Real.exp (-s * Real.sqrt 1) * lowO2GradS 1 1 (fun _ ↦ 1) η := fun η hη ↦ by
    have := abs_lt.mp (hS_bd η (hsub_icc hη)).2; nlinarith
  have hden : ∀ η ∈ uIcc (0 : ℝ) t,
      0 < Real.exp (-s * Real.sqrt 1) - lowO2GradS 1 1 (fun _ ↦ 1) η := fun η hη ↦ by
    have := abs_lt.mp (hS_bd η (hsub_icc hη)).2; linarith
  have hF0 : lowO2GradF 1 1 (fun _ ↦ 1) 0 s = s := by
    simp [lowO2GradF_apply]
  have hFt : lowO2GradF 1 1 (fun _ ↦ 1) t s = 1 / 2 :=
    lowO2GradF_lowO2GradG one_pos 1 (fun _ ↦ 1) hnumG hdenG
  have hint_P : ∫ η in (0 : ℝ)..t,
      lowO2GradK (fun _ ↦ 0) 1 1 (fun _ ↦ 1) η (lowO2GradF 1 1 (fun _ ↦ 1) η s) =
      Real.log E := by
    have hlin := integral_lowO2GradK_linear_eq one_ne_zero one_pos 0 continuous_const
      hF0 hFt hcos hnum hden
    have heq : (fun v : ℝ ↦ (0 : ℝ) * v) = fun _ ↦ 0 := funext fun _ ↦ zero_mul _
    rw [heq] at hlin
    rw [hlin, show ((0 - 1 * 1 : ℝ) / (1 * 1)) = -1 by norm_num, neg_one_mul,
      ← Real.log_inv, inv_div, Real.sqrt_one, one_mul, one_mul]
  have hp_cont : ContinuousOn
      (fun η ↦ lowO2GradK (fun _ ↦ 0) 1 1 (fun _ ↦ 1) η (lowO2GradF 1 1 (fun _ ↦ 1) η s))
      (uIcc 0 t) := by
    have hF_cont : ContinuousOn (fun η ↦ lowO2GradF 1 1 (fun _ ↦ 1) η s) (uIcc 0 t) :=
      fun η hη ↦ (hasDerivAt_lowO2GradF_time one_pos 1 (hasDerivAt_calT_of_continuous
        continuous_const η) (hcos η hη) (hnum η hη) (hden η hη)).continuousAt.continuousWithinAt
    have hrew : (fun η ↦ lowO2GradK (fun _ ↦ 0) 1 1 (fun _ ↦ 1) η
        (lowO2GradF 1 1 (fun _ ↦ 1) η s)) =
        fun η ↦ -Real.sinh (lowO2GradF 1 1 (fun _ ↦ 1) η s) := by
      ext η; simp [lowO2GradK_apply, outerSinhSol_apply]
    rw [hrew]
    exact (Real.continuous_sinh.comp_continuousOn hF_cont).neg
  have hint_Q := integral_mul_exp_integral_eq hp_cont
  have hE_pos : 0 < E := div_pos (Real.cosh_pos _) (Real.cosh_pos _)
  rw [lowO2GradProfilePaper_apply]
  change ((1 / 2 : ℝ) * Real.exp (∫ η in (0 : ℝ)..t,
      lowO2GradK (fun _ ↦ 0) 1 1 (fun _ ↦ 1) η (lowO2GradF 1 1 (fun _ ↦ 1) η s))) /
    (1 + (1 / 2 : ℝ) * ∫ η in (0 : ℝ)..t,
      lowO2GradK (fun _ ↦ 0) 1 1 (fun _ ↦ 1) η (lowO2GradF 1 1 (fun _ ↦ 1) η s) *
        Real.exp (∫ ξ in (0 : ℝ)..η,
          lowO2GradK (fun _ ↦ 0) 1 1 (fun _ ↦ 1) ξ (lowO2GradF 1 1 (fun _ ↦ 1) ξ s))) =
    E / (1 + E)
  rw [hint_Q, hint_P, Real.exp_log hE_pos]
  have h1E : 1 + E ≠ 0 := by positivity
  rw [div_eq_div_iff (by linarith : 1 + (1 / 2 : ℝ) * (E - 1) ≠ 0) h1E]; ring

private lemma lowO2SymmProfilePaper_eval_zero_growth {t : ℝ} (ht : t ∈ Icc (-1 / 4 : ℝ) (1 / 4)) :
    let E : ℝ := Real.sinh (lowO2SymmG 1 1 (fun _ ↦ 1) t (1 / 2)) / Real.sinh (1 / 2)
    lowO2SymmProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) t (1 / 2) =
      E / (1 + E) := by
  intro E
  have htanh_pos : 0 < Real.tanh (1 / 4 : ℝ) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
  have htanh_le : Real.tanh (1 / 4 : ℝ) ≤ 1 / 4 := by
    have hp := Real.exp_pos (1 / 4 : ℝ)
    have hexp12 : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
    have hsq14 : Real.exp (1 / 4 : ℝ) ^ 2 = Real.exp (1 / 2) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ two_ne_zero, Real.exp_neg,
      div_le_iff₀ (by positivity)]
    field_simp [hp.ne']
    nlinarith
  have hexp_bd : ∀ y : ℝ, |y| ≤ 1 / 2 → Real.exp y < 3 := fun y hy ↦
    (Real.exp_lt_exp.mpr (by linarith [(abs_le.mp hy).2])).trans Real.exp_one_lt_three
  have hdomG : |Real.exp (-1 * 1 * calT (fun _ ↦ 1) t) *
      Real.tanh ((1 / 2 : ℝ) * Real.sqrt 1 / 2)| < 1 := by
    rw [calT_const_one, Real.sqrt_one, mul_one, show (1 / 2 : ℝ) * 1 / 2 = 1 / 4 by norm_num,
      abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos htanh_pos]
    have hlt3 := hexp_bd (-1 * t) (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    nlinarith
  set s : ℝ := lowO2SymmG 1 1 (fun _ ↦ 1) t (1 / 2)
  have hs_pos : 0 < s := by
    dsimp only [s]
    rw [lowO2SymmG_apply, Real.sqrt_one, calT_const_one, mul_one,
      show (1 / 2 : ℝ) * 1 / 2 = 1 / 4 by norm_num, div_one]
    have ha_pos : 0 < Real.exp (-1 * t) * Real.tanh (1 / 4) :=
      mul_pos (Real.exp_pos _) htanh_pos
    have hdomG' : |Real.exp (-1 * t) * Real.tanh (1 / 4)| < 1 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos htanh_pos]
      have hlt3 := hexp_bd (-1 * t) (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      nlinarith
    exact mul_pos two_pos (Real.artanh_pos ⟨ha_pos, (abs_lt.mp hdomG').2⟩)
  have hsub_icc : uIcc (0 : ℝ) t ⊆ Icc (-1 / 4) (1 / 4) :=
    (convex_Icc (-1 / 4 : ℝ) (1 / 4)).ordConnected.uIcc_subset
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1 / 4) (1 / 4)) ht
  have htanh_s : Real.tanh (s * Real.sqrt 1 / 2) =
      Real.exp (-t) * Real.tanh (1 / 4) := by
    have hdomG' : |Real.exp (-t) * Real.tanh (1 / 4)| < 1 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos htanh_pos]
      have hlt3 := hexp_bd (-t) (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      nlinarith
    dsimp only [s]
    rw [lowO2SymmG_apply, Real.sqrt_one, calT_const_one,
      show (-1 : ℝ) * 1 * t = -t by ring,
      show (1 / 2 : ℝ) * 1 / 2 = 1 / 4 by norm_num,
      show (2 / 1 : ℝ) * Real.artanh (Real.exp (-t) * Real.tanh (1 / 4)) * 1 / 2 =
        Real.artanh (Real.exp (-t) * Real.tanh (1 / 4)) by ring]
    exact Real.tanh_artanh (abs_lt.mp hdomG')
  have hdom : ∀ η ∈ uIcc (0 : ℝ) t,
      |Real.exp (1 * 1 * calT (fun _ ↦ 1) η) * Real.tanh (s * Real.sqrt 1 / 2)| < 1 := by
    intro η hη
    have hη' := hsub_icc hη
    rw [calT_const_one, htanh_s, show 1 * 1 * η = η by ring, ← mul_assoc, ← Real.exp_add,
      abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos htanh_pos]
    have hlt3 := hexp_bd (η + -t)
      (abs_le.mpr ⟨by linarith [hη'.1, ht.2], by linarith [hη'.2, ht.1]⟩)
    nlinarith
  have hF0 : lowO2SymmF 1 1 (fun _ ↦ 1) 0 s = s := by
    rw [lowO2SymmF_apply, calT_zero, mul_zero, Real.exp_zero, one_mul, Real.artanh_tanh,
      Real.sqrt_one]
    ring
  have hFt : lowO2SymmF 1 1 (fun _ ↦ 1) t s = 1 / 2 :=
    lowO2SymmF_lowO2SymmG one_pos 1 (fun _ ↦ 1) hdomG
  have hint_P : ∫ η in (0 : ℝ)..t,
      lowO2SymmK (fun _ ↦ 0) 1 1 (fun _ ↦ 1) η (lowO2SymmF 1 1 (fun _ ↦ 1) η s) =
      Real.log E := by
    have hlin := integral_lowO2SymmK_linear_eq one_ne_zero one_pos 0 continuous_const
      hs_pos.ne' hF0 hFt hdom
    have heq : (fun v : ℝ ↦ (0 : ℝ) * v) = fun _ ↦ 0 := funext fun _ ↦ zero_mul _
    rw [heq] at hlin
    rw [hlin, show ((0 - 1 * 1 : ℝ) / (1 * 1)) = -1 by norm_num, neg_one_mul,
      ← Real.log_inv, inv_div, Real.sqrt_one, one_mul, one_mul]
  have hp_cont : ContinuousOn
      (fun η ↦ lowO2SymmK (fun _ ↦ 0) 1 1 (fun _ ↦ 1) η (lowO2SymmF 1 1 (fun _ ↦ 1) η s))
      (uIcc 0 t) := by
    have hF_cont : ContinuousOn (fun η ↦ lowO2SymmF 1 1 (fun _ ↦ 1) η s) (uIcc 0 t) :=
      fun η hη ↦ (hasDerivAt_lowO2SymmF_time one_pos 1 (hasDerivAt_calT_of_continuous
        continuous_const η) (hdom η hη)).continuousAt.continuousWithinAt
    have hrew : (fun η ↦ lowO2SymmK (fun _ ↦ 0) 1 1 (fun _ ↦ 1) η
        (lowO2SymmF 1 1 (fun _ ↦ 1) η s)) =
        fun η ↦ -Real.cosh (lowO2SymmF 1 1 (fun _ ↦ 1) η s) := by
      ext η; simp [lowO2SymmK_apply, outerCoshSol_apply]
    rw [hrew]
    exact (Real.continuous_cosh.comp_continuousOn hF_cont).neg
  have hint_Q := integral_mul_exp_integral_eq hp_cont
  have hE_pos : 0 < E := by
    change 0 < Real.sinh s / Real.sinh (1 / 2)
    exact div_pos (Real.sinh_pos_iff.mpr hs_pos) (Real.sinh_pos_iff.mpr (by norm_num))
  rw [lowO2SymmProfilePaper_apply]
  change ((1 / 2 : ℝ) * Real.exp (∫ η in (0 : ℝ)..t,
      lowO2SymmK (fun _ ↦ 0) 1 1 (fun _ ↦ 1) η (lowO2SymmF 1 1 (fun _ ↦ 1) η s))) /
    (1 + (1 / 2 : ℝ) * ∫ η in (0 : ℝ)..t,
      lowO2SymmK (fun _ ↦ 0) 1 1 (fun _ ↦ 1) η (lowO2SymmF 1 1 (fun _ ↦ 1) η s) *
        Real.exp (∫ ξ in (0 : ℝ)..η,
          lowO2SymmK (fun _ ↦ 0) 1 1 (fun _ ↦ 1) ξ (lowO2SymmF 1 1 (fun _ ↦ 1) ξ s))) =
    E / (1 + E)
  rw [hint_Q, hint_P, Real.exp_log hE_pos]
  have h1E : 1 + E ≠ 0 := by positivity
  rw [div_eq_div_iff (by linarith : 1 + (1 / 2 : ℝ) * (E - 1) ≠ 0) h1E]; ring

/-- Discrepancy in `equfin` (`L942`, `L968`): putting `K = m(v) - k v_{xx}` in both the
exponential `p` slot and the logistic denominator `q` slot of `charDensitySol` diverges from the
true outer PDE profile `q = m(v)` and fails `IsOuterHyperbolicSol`, witnessed at `m ≡ 0, k = 1,
λ = 1, ψ ≡ 1, u₀ ≡ 1/2`. -/
theorem lowO2_equfin_L942_L968_discrepancy :
    lowO2GradProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 4) (1 / 2) ≠
      lowO2GradProfile 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 4) (1 / 2) ∧
    ¬ IsOuterHyperbolicSol (fun t x ↦ lowO2GradChemoSpace 1 1 x * (fun _ ↦ 1) t)
        (fun t x ↦ (fun _ : ℝ ↦ (0 : ℝ)) (outerSinhSol 1 (fun _ ↦ 1) t x))
        (Ioo (-1 / 4) (1 / 4)) (Ioo 0 1)
        (lowO2GradProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1)) ∧
    lowO2SymmProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 4) (1 / 2) ≠
      lowO2SymmProfile 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 4) (1 / 2) ∧
    ¬ IsOuterHyperbolicSol (fun t x ↦ lowO2SymmChemoSpace 1 1 x * (fun _ ↦ 1) t)
        (fun t x ↦ (fun _ : ℝ ↦ (0 : ℝ)) (outerCoshSol 1 (fun _ ↦ 1) t x))
        (Ioo (-1 / 4) (1 / 4)) (Ioo 0 1)
        (lowO2SymmProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1)) := by
  have h14_mem : (1 / 4 : ℝ) ∈ Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by norm_num, le_rfl⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by norm_num, by norm_num⟩
  have h12_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hI_nhds : Icc (-1 / 4 : ℝ) (1 / 4) ∈ 𝓝 (0 : ℝ) :=
    mem_nhds_iff.mpr ⟨Ioo (-1 / 4) (1 / 4), Ioo_subset_Icc_self, isOpen_Ioo, h0_mem⟩
  have hgrad_ne :
      lowO2GradProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 4) (1 / 2) ≠
        lowO2GradProfile 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 4) (1 / 2) := by
    let E : ℝ := Real.cosh (lowO2GradG 1 1 (fun _ ↦ 1) (1 / 4) (1 / 2)) / Real.cosh (1 / 2)
    have hE_pos : 0 < E := div_pos (Real.cosh_pos _) (Real.cosh_pos _)
    have hE_lt : E < 1 := by
      have hS := tan_half_bounds h14_mem
      have hS_pos : 0 < Real.tan (1 / 8 : ℝ) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (by norm_num) (by linarith [Real.pi_gt_three])
      have hS_lt : Real.tan (1 / 8 : ℝ) < 1 / 7 := by
        have h2 := (abs_lt.mp hS.2).2
        rw [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] at h2
        exact h2
      obtain ⟨hElo, hEhi⟩ := exp_neg_half_bounds
      have hnumG : 0 < 1 - Real.exp (-(1 / 2 : ℝ) * Real.sqrt 1) *
          lowO2GradS 1 1 (fun _ ↦ 1) (1 / 4) := by
        rw [Real.sqrt_one, mul_one, lowO2GradS_apply, calT_const_one,
          show (1 : ℝ) * 1 * (1 / 4) / 2 = 1 / 8 by norm_num,
          show -(1 / 2 : ℝ) = -1 / 2 by ring]; nlinarith
      have hdenG : 0 < Real.exp (-(1 / 2 : ℝ) * Real.sqrt 1) +
          lowO2GradS 1 1 (fun _ ↦ 1) (1 / 4) := by
        rw [Real.sqrt_one, mul_one, lowO2GradS_apply, calT_const_one,
          show (1 : ℝ) * 1 * (1 / 4) / 2 = 1 / 8 by norm_num,
          show -(1 / 2 : ℝ) = -1 / 2 by ring]; linarith
      have hc := cosh_lowO2GradG_div_cosh_eq one_pos 1 (fun _ ↦ 1) hnumG hdenG
      simp only [Real.sqrt_one, one_mul] at hc
      have hE_eq : E = (1 + lowO2GradS 1 1 (fun _ ↦ 1) (1 / 4) ^ 2) /
          ((1 - lowO2GradS 1 1 (fun _ ↦ 1) (1 / 4) ^ 2) +
            2 * lowO2GradS 1 1 (fun _ ↦ 1) (1 / 4) * Real.sinh (1 / 2)) := hc
      have hsinh_gt : (5 / 12 : ℝ) < Real.sinh (1 / 2) := by
        have hp : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
          linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
        rw [Real.sinh_eq, show -(1 / 2 : ℝ) = -1 / 2 by ring]; linarith
      have hS_eq : lowO2GradS 1 1 (fun _ ↦ 1) (1 / 4) = Real.tan (1 / 8) := by
        simp [lowO2GradS_apply]; ring_nf
      rw [hS_eq] at hE_eq
      have hden_pos : 0 < (1 - Real.tan (1 / 8) ^ 2) +
          2 * Real.tan (1 / 8) * Real.sinh (1 / 2) := by
        nlinarith [hS_pos, hS_lt, hsinh_gt]
      rw [hE_eq, div_lt_one hden_pos]
      nlinarith [hS_pos, hS_lt, hsinh_gt]
    have hpap := lowO2GradProfilePaper_eval_zero_growth h14_mem
    change lowO2GradProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 4) (1 / 2) =
      E / (1 + E) at hpap
    have hrep : lowO2GradProfile 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 4) (1 / 2) =
        (1 / 2 : ℝ) * E := by
      have hexp : Real.exp (∫ η in (0 : ℝ)..(1 / 4 : ℝ), lowO2GradK (fun _ ↦ 0) 1 1
          (fun _ ↦ 1) η (lowO2GradF 1 1 (fun _ ↦ 1) η
            (lowO2GradG 1 1 (fun _ ↦ 1) (1 / 4) (1 / 2)))) = E := by
        obtain ⟨hElo, hEhi⟩ := exp_neg_half_bounds
        have hS := tan_half_bounds h14_mem
        have hS_lt : |lowO2GradS 1 1 (fun _ ↦ 1) (1 / 4)| < 1 / 7 := by
          simpa [lowO2GradS_apply, calT_const_one] using hS.2
        have hS_abs := abs_lt.mp hS_lt
        have hnumG : 0 < 1 - Real.exp (-(1 / 2 : ℝ) * Real.sqrt 1) *
            lowO2GradS 1 1 (fun _ ↦ 1) (1 / 4) := by
          rw [Real.sqrt_one, mul_one, show -(1 / 2 : ℝ) = -1 / 2 by ring]; nlinarith
        have hdenG : 0 < Real.exp (-(1 / 2 : ℝ) * Real.sqrt 1) +
            lowO2GradS 1 1 (fun _ ↦ 1) (1 / 4) := by
          rw [Real.sqrt_one, mul_one, show -(1 / 2 : ℝ) = -1 / 2 by ring]; linarith
        set s := lowO2GradG 1 1 (fun _ ↦ 1) (1 / 4) (1 / 2)
        have hEs_eq : Real.exp (-s * Real.sqrt 1) =
            (Real.exp (-1 / 2) + lowO2GradS 1 1 (fun _ ↦ 1) (1 / 4)) /
              (1 - Real.exp (-1 / 2) * lowO2GradS 1 1 (fun _ ↦ 1) (1 / 4)) := by
          dsimp only [s]; rw [lowO2GradG_apply, Real.sqrt_one, mul_one, mul_one, one_div_one,
            one_mul, show -(1 / 2 : ℝ) = -1 / 2 by ring, Real.exp_neg, Real.exp_log (by
              rw [Real.sqrt_one, mul_one, show -(1 / 2 : ℝ) = -1 / 2 by ring] at hnumG hdenG
              exact div_pos hnumG hdenG), inv_div]
        have hEs_lo : (15 / 46 : ℝ) < Real.exp (-s * Real.sqrt 1) := by
          rw [hEs_eq, lt_div_iff₀ (by nlinarith)]; nlinarith
        have hEs_hi : Real.exp (-s * Real.sqrt 1) < 1 := by
          rw [hEs_eq, div_lt_one (by nlinarith)]; nlinarith
        have hF0 : lowO2GradF 1 1 (fun _ ↦ 1) 0 s = s := by
          simp [lowO2GradF_apply, lowO2GradS_apply]
        have hFt : lowO2GradF 1 1 (fun _ ↦ 1) (1 / 4) s = 1 / 2 :=
          lowO2GradF_lowO2GradG one_pos 1 (fun _ ↦ 1) hnumG hdenG
        have hsub : uIcc (0 : ℝ) (1 / 4) ⊆ Icc (-1 / 4) (1 / 4) :=
          (convex_Icc (-1 / 4 : ℝ) (1 / 4)).ordConnected.uIcc_subset
            (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1 / 4) (1 / 4)) h14_mem
        have hlin := integral_lowO2GradK_linear_eq one_ne_zero one_pos 0 continuous_const hF0 hFt
          (fun η hη ↦ by
            simpa [calT_const_one] using (tan_half_bounds (hsub hη)).1)
          (fun η hη ↦ by
            have := abs_lt.mp (by simpa [lowO2GradS_apply, calT_const_one] using
              (tan_half_bounds (hsub hη)).2 : |lowO2GradS 1 1 (fun _ ↦ 1) η| < 1 / 7)
            nlinarith)
          (fun η hη ↦ by
            have := abs_lt.mp (by simpa [lowO2GradS_apply, calT_const_one] using
              (tan_half_bounds (hsub hη)).2 : |lowO2GradS 1 1 (fun _ ↦ 1) η| < 1 / 7)
            linarith)
        have heq : (fun v : ℝ ↦ (0 : ℝ) * v) = fun _ ↦ 0 := funext fun _ ↦ zero_mul _
        rw [heq] at hlin
        rw [hlin, show ((0 - 1 * 1 : ℝ) / (1 * 1)) = -1 by norm_num, neg_one_mul,
          ← Real.log_inv, inv_div, Real.sqrt_one, one_mul, one_mul, Real.exp_log hE_pos]
      simp only [lowO2GradProfile_apply, zero_mul, intervalIntegral.integral_zero, mul_zero,
        add_zero, div_one, hexp]
    rw [hpap, hrep]; intro heq
    rw [div_eq_iff (by positivity : 1 + E ≠ 0)] at heq
    nlinarith
  have hgrad_pde : ¬ IsOuterHyperbolicSol
      (fun t x ↦ lowO2GradChemoSpace 1 1 x * (fun _ ↦ 1) t)
      (fun t x ↦ (fun _ : ℝ ↦ (0 : ℝ)) (outerSinhSol 1 (fun _ ↦ 1) t x))
      (Ioo (-1 / 4) (1 / 4)) (Ioo 0 1)
      (lowO2GradProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1)) := by
    intro hsol
    have h0 : lowO2GradProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) 0 =
        fun _ ↦ 1 / 2 := by
      ext y; simp [lowO2GradProfilePaper_apply]
    have hE_eq : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4),
        let S := lowO2GradS 1 1 (fun _ ↦ 1) t
        lowO2GradProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) t (1 / 2) =
          let E := (1 + S ^ 2) / ((1 - S ^ 2) + 2 * S * Real.sinh (1 / 2))
          E / (1 + E) := fun t ht ↦ by
      obtain ⟨hElo, _⟩ := exp_neg_half_bounds
      have hS := abs_lt.mp (by simpa [lowO2GradS_apply, calT_const_one] using
        (tan_half_bounds ht).2 : |lowO2GradS 1 1 (fun _ ↦ 1) t| < 1 / 7)
      have hnumG : 0 < 1 - Real.exp (-(1 / 2 : ℝ) * Real.sqrt 1) *
          lowO2GradS 1 1 (fun _ ↦ 1) t := by
        rw [Real.sqrt_one, mul_one, show -(1 / 2 : ℝ) = -1 / 2 by ring]; nlinarith
      have hdenG : 0 < Real.exp (-(1 / 2 : ℝ) * Real.sqrt 1) +
          lowO2GradS 1 1 (fun _ ↦ 1) t := by
        rw [Real.sqrt_one, mul_one, show -(1 / 2 : ℝ) = -1 / 2 by ring]; linarith
      have hc := cosh_lowO2GradG_div_cosh_eq one_pos 1 (fun _ ↦ 1) hnumG hdenG
      simp only [Real.sqrt_one, one_mul] at hc
      rw [lowO2GradProfilePaper_eval_zero_growth ht, hc]
    have hS0 : lowO2GradS 1 1 (fun _ ↦ 1) 0 = 0 := by simp [lowO2GradS_apply]
    have hS' : HasDerivAt (lowO2GradS 1 1 (fun _ ↦ 1)) (1 / 2 : ℝ) 0 := by
      have harg : HasDerivAt (fun τ : ℝ ↦ τ / 2) (1 / 2 : ℝ) 0 :=
        (hasDerivAt_id' (0 : ℝ)).div_const 2
      have hcos0 : Real.cos ((0 : ℝ) / 2) ≠ 0 := by simp
      have ht : HasDerivAt (fun τ : ℝ ↦ Real.tan (τ / 2)) (1 / 2) 0 := by
        convert (Real.hasDerivAt_tan hcos0).comp 0 harg using 1
        · rfl
        · simp
      have hrew : (fun τ : ℝ ↦ Real.tan (τ / 2)) = lowO2GradS 1 1 (fun _ ↦ 1) := by
        ext τ; simp [lowO2GradS_apply]
      rw [← hrew]; exact ht
    let Efn : ℝ → ℝ := fun τ ↦
      (1 + (lowO2GradS 1 1 (fun _ ↦ 1) τ) ^ 2) /
        ((1 - (lowO2GradS 1 1 (fun _ ↦ 1) τ) ^ 2) +
          2 * lowO2GradS 1 1 (fun _ ↦ 1) τ * Real.sinh (1 / 2))
    have hE' : HasDerivAt Efn (-Real.sinh (1 / 2)) 0 := by
      have hnum' : HasDerivAt (fun τ ↦ 1 + (lowO2GradS 1 1 (fun _ ↦ 1) τ) ^ 2) 0 0 := by
        have hp : HasDerivAt (fun τ ↦ lowO2GradS 1 1 (fun _ ↦ 1) τ ^ 2) 0 0 :=
          (hS'.pow 2).congr_deriv (by simp)
        exact ((hasDerivAt_const 0 (1 : ℝ)).fun_add hp).congr_deriv (by ring)
      have hden' : HasDerivAt (fun τ ↦ (1 - (lowO2GradS 1 1 (fun _ ↦ 1) τ) ^ 2) +
          2 * lowO2GradS 1 1 (fun _ ↦ 1) τ * Real.sinh (1 / 2)) (Real.sinh (1 / 2)) 0 := by
        have hp := (hasDerivAt_const 0 (1 : ℝ)).fun_sub (hS'.pow 2)
        have hl := (hS'.const_mul 2).mul_const (Real.sinh (1 / 2))
        exact (hp.fun_add hl).congr_deriv (by simp)
      have hdiv := hnum'.fun_div hden' (by simp)
      exact hdiv.congr_deriv (by simp)
    have hu_t' : HasDerivAt
        (fun τ ↦ lowO2GradProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) τ (1 / 2))
        (-Real.sinh (1 / 2) / 4) 0 := by
      have hq : HasDerivAt (fun τ ↦ Efn τ / (1 + Efn τ)) (-Real.sinh (1 / 2) / 4) 0 := by
        have hE0 : Efn 0 = 1 := by simp [Efn]
        have hden0 : 1 + Efn 0 ≠ 0 := by rw [hE0]; norm_num
        have hd := hE'.fun_div ((hasDerivAt_const 0 (1 : ℝ)).fun_add hE') hden0
        exact hd.congr_deriv (by rw [hE0]; ring)
      exact hq.congr_of_eventuallyEq (eventually_of_mem hI_nhds fun τ hτ ↦ hE_eq τ hτ)
    have hpde := ((isOuterHyperbolicSol_iff ..).mp hsol 0 h0_mem (1 / 2) h12_mem).2.2.2
    have hx_d : deriv (fun y ↦ (lowO2GradChemoSpace 1 1 y * (fun _ ↦ 1) 0) *
        lowO2GradProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) 0 y) (1 / 2) =
        Real.sinh (1 / 2) / 2 := by
      rw [h0]
      have h1 : HasDerivAt (fun z : ℝ ↦ Real.sqrt 1 * z) (Real.sqrt 1) (1 / 2) := by
        simpa using (hasDerivAt_id' (1 / 2 : ℝ)).const_mul (Real.sqrt 1)
      have hch := (Real.hasDerivAt_cosh (Real.sqrt 1 * (1 / 2))).comp (1 / 2) h1
      have ha_d : HasDerivAt (fun y ↦ lowO2GradChemoSpace 1 1 y * (fun _ ↦ 1) 0)
          (Real.sinh (1 / 2)) (1 / 2) := by
        have := (hch.const_mul (1 * Real.sqrt 1)).mul_const (1 : ℝ)
        simpa [lowO2GradChemoSpace_apply, Real.sqrt_one] using this
      rw [(ha_d.mul_const (1 / 2 : ℝ)).deriv]; ring
    rw [hu_t'.deriv, hx_d, zero_mul, zero_mul] at hpde
    have hsh_pos : 0 < Real.sinh (1 / 2 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
    linarith
  have hsymm_ne :
      lowO2SymmProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 4) (1 / 2) ≠
        lowO2SymmProfile 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 4) (1 / 2) := by
    let E : ℝ := Real.sinh (lowO2SymmG 1 1 (fun _ ↦ 1) (1 / 4) (1 / 2)) / Real.sinh (1 / 2)
    have ht_pos : 0 < Real.tanh (1 / 4 : ℝ) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
    have hs_pos : 0 < lowO2SymmG 1 1 (fun _ ↦ 1) (1 / 4) (1 / 2) := by
      rw [lowO2SymmG_apply, Real.sqrt_one, calT_const_one, mul_one,
        show (1 / 2 : ℝ) * 1 / 2 = 1 / 4 by norm_num, div_one]
      have ha_pos : 0 < Real.exp (-1 * (1 / 4)) * Real.tanh (1 / 4) :=
        mul_pos (Real.exp_pos _) ht_pos
      have ha_lt1 : Real.exp (-1 * (1 / 4)) * Real.tanh (1 / 4) < 1 :=
        (mul_lt_of_lt_one_left ht_pos (Real.exp_lt_one_iff.mpr (by norm_num))).trans
          (Real.tanh_lt_one _)
      exact mul_pos two_pos (Real.artanh_pos ⟨ha_pos, ha_lt1⟩)
    have hs_lt : lowO2SymmG 1 1 (fun _ ↦ 1) (1 / 4) (1 / 2) < 1 / 2 := by
      rw [lowO2SymmG_apply, Real.sqrt_one, calT_const_one, mul_one,
        show (1 / 2 : ℝ) * 1 / 2 = 1 / 4 by norm_num, div_one]
      have harg_pos : 0 < Real.exp (-1 * (1 / 4)) * Real.tanh (1 / 4) :=
        mul_pos (Real.exp_pos _) ht_pos
      have harg_lt : Real.exp (-1 * (1 / 4)) * Real.tanh (1 / 4) < Real.tanh (1 / 4) :=
        mul_lt_of_lt_one_left ht_pos (Real.exp_lt_one_iff.mpr (by norm_num))
      have hart := Real.artanh_lt_artanh (by linarith) (Real.tanh_lt_one _) harg_lt
      rw [Real.artanh_tanh] at hart; linarith
    have hE_pos : 0 < E := div_pos (Real.sinh_pos_iff.mpr hs_pos)
      (Real.sinh_pos_iff.mpr (by norm_num))
    have hE_lt : E < 1 := (div_lt_one (Real.sinh_pos_iff.mpr (by norm_num))).mpr
      (Real.sinh_lt_sinh.mpr hs_lt)
    have hpap := lowO2SymmProfilePaper_eval_zero_growth h14_mem
    change lowO2SymmProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 4) (1 / 2) =
      E / (1 + E) at hpap
    have hrep : lowO2SymmProfile 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 4) (1 / 2) =
        (1 / 2 : ℝ) * E := by
      have hdomG : |Real.exp (-1 * 1 * calT (fun _ ↦ 1) (1 / 4)) *
          Real.tanh ((1 / 2 : ℝ) * Real.sqrt 1 / 2)| < 1 := by
        rw [calT_const_one, Real.sqrt_one, mul_one, show (1 / 2 : ℝ) * 1 / 2 = 1 / 4 by norm_num,
          abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos ht_pos]
        exact (mul_lt_of_lt_one_left ht_pos (Real.exp_lt_one_iff.mpr (by norm_num))).trans
          (Real.tanh_lt_one _)
      set s := lowO2SymmG 1 1 (fun _ ↦ 1) (1 / 4) (1 / 2)
      have hdomG_arg : |Real.exp (-1 / 4) * Real.tanh (1 / 4)| < 1 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos ht_pos]
        exact (mul_lt_of_lt_one_left ht_pos (Real.exp_lt_one_iff.mpr (by norm_num))).trans
          (Real.tanh_lt_one _)
      have htanh_s : Real.tanh (s * Real.sqrt 1 / 2) = Real.exp (-1 / 4) * Real.tanh (1 / 4) := by
        dsimp only [s]; rw [lowO2SymmG_apply, Real.sqrt_one, calT_const_one,
          show (-1 : ℝ) * 1 * (1 / 4) = -1 / 4 by norm_num,
          show (1 / 2 : ℝ) * 1 / 2 = 1 / 4 by norm_num,
          show (2 / 1 : ℝ) * Real.artanh (Real.exp (-1 / 4) * Real.tanh (1 / 4)) * 1 / 2 =
            Real.artanh (Real.exp (-1 / 4) * Real.tanh (1 / 4)) by ring]
        exact Real.tanh_artanh (abs_lt.mp hdomG_arg)
      have hdom : ∀ η ∈ uIcc (0 : ℝ) (1 / 4),
          |Real.exp (1 * 1 * calT (fun _ ↦ 1) η) * Real.tanh (s * Real.sqrt 1 / 2)| < 1 := by
        intro η hη
        rw [uIcc_of_le (by norm_num)] at hη
        rw [calT_const_one, htanh_s, show 1 * 1 * η = η by ring, ← mul_assoc, ← Real.exp_add,
          abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos ht_pos]
        exact (mul_le_of_le_one_left ht_pos.le
          (Real.exp_le_one_iff.mpr (by linarith [hη.2]))).trans_lt (Real.tanh_lt_one _)
      have hF0 : lowO2SymmF 1 1 (fun _ ↦ 1) 0 s = s := by
        rw [lowO2SymmF_apply, calT_zero, mul_zero, Real.exp_zero, one_mul, Real.artanh_tanh,
          Real.sqrt_one]; ring
      have hFt : lowO2SymmF 1 1 (fun _ ↦ 1) (1 / 4) s = 1 / 2 :=
        lowO2SymmF_lowO2SymmG one_pos 1 (fun _ ↦ 1) hdomG
      have hlin := integral_lowO2SymmK_linear_eq one_ne_zero one_pos 0 continuous_const hs_pos.ne'
        hF0 hFt hdom
      have heq : (fun v : ℝ ↦ (0 : ℝ) * v) = fun _ ↦ 0 := funext fun _ ↦ zero_mul _
      rw [heq] at hlin
      have hexp : Real.exp (∫ η in (0 : ℝ)..(1 / 4 : ℝ), lowO2SymmK (fun _ ↦ 0) 1 1
          (fun _ ↦ 1) η (lowO2SymmF 1 1 (fun _ ↦ 1) η s)) = E := by
        rw [hlin, show ((0 - 1 * 1 : ℝ) / (1 * 1)) = -1 by norm_num, neg_one_mul,
          ← Real.log_inv, inv_div, Real.sqrt_one, one_mul, one_mul, Real.exp_log hE_pos]
      simp only [lowO2SymmProfile_apply, zero_mul, intervalIntegral.integral_zero, mul_zero,
        add_zero, div_one]
      change (1 / 2 : ℝ) * Real.exp (∫ η in (0 : ℝ)..(1 / 4 : ℝ), lowO2SymmK (fun _ ↦ 0) 1 1
        (fun _ ↦ 1) η (lowO2SymmF 1 1 (fun _ ↦ 1) η s)) = (1 / 2 : ℝ) * E
      rw [hexp]
    rw [hpap, hrep]; intro heq
    rw [div_eq_iff (by positivity : 1 + E ≠ 0)] at heq
    nlinarith
  have hsymm_pde : ¬ IsOuterHyperbolicSol
      (fun t x ↦ lowO2SymmChemoSpace 1 1 x * (fun _ ↦ 1) t)
      (fun t x ↦ (fun _ : ℝ ↦ (0 : ℝ)) (outerCoshSol 1 (fun _ ↦ 1) t x))
      (Ioo (-1 / 4) (1 / 4)) (Ioo 0 1)
      (lowO2SymmProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1)) := by
    intro hsol
    have h0 : lowO2SymmProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) 0 =
        fun _ ↦ 1 / 2 := by
      ext y; simp [lowO2SymmProfilePaper_apply]
    let yG : ℝ → ℝ := fun τ ↦ Real.exp (-τ) * Real.tanh (1 / 4)
    have hyG0 : yG 0 = Real.tanh (1 / 4) := by simp [yG]
    have hyG' : HasDerivAt yG (-Real.tanh (1 / 4)) 0 := by
      simpa [yG] using (((hasDerivAt_id' (0 : ℝ)).neg.exp).mul_const (Real.tanh (1 / 4)))
    have hG' : HasDerivAt (fun τ ↦ lowO2SymmG 1 1 (fun _ ↦ 1) τ (1 / 2))
      (-Real.sinh (1 / 2)) 0 := by
      have hdom0 : yG 0 ∈ Ioo (-1 : ℝ) 1 := by
        rw [hyG0]; exact ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
      have hart := (hyG'.artanh hdom0).const_mul 2
      have hrew : (fun τ ↦ 2 * Real.artanh (yG τ)) =
          fun τ ↦ lowO2SymmG 1 1 (fun _ ↦ 1) τ (1 / 2) := by
        ext τ; simp [lowO2SymmG_apply, yG, Real.sqrt_one]; ring_nf
      rw [hrew] at hart
      refine hart.congr_deriv ?_
      rw [hyG0, Real.tanh_eq_sinh_div_cosh]
      have hch_ne : Real.cosh (1 / 4 : ℝ) ≠ 0 := (Real.cosh_pos _).ne'
      have hid := Real.cosh_sq_sub_sinh_sq (1 / 4 : ℝ)
      have h1t : 1 - (Real.sinh (1 / 4) / Real.cosh (1 / 4)) ^ 2 =
          (Real.cosh (1 / 4) ^ 2)⁻¹ := by
        field_simp [hch_ne]; linarith
      rw [h1t, inv_inv, show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, Real.sinh_two_mul]
      field_simp [hch_ne]
    let Efn : ℝ → ℝ :=
      fun τ ↦ Real.sinh (lowO2SymmG 1 1 (fun _ ↦ 1) τ (1 / 2)) / Real.sinh (1 / 2)
    have hG0 : lowO2SymmG 1 1 (fun _ ↦ 1) 0 (1 / 2) = 1 / 2 := by
      simp [lowO2SymmG_apply, Real.artanh_tanh]; norm_num
    have hE' : HasDerivAt Efn (-Real.cosh (1 / 2)) 0 := by
      have hsh := (Real.hasDerivAt_sinh _).comp 0 hG'
      have hdiv := hsh.div_const (Real.sinh (1 / 2))
      refine hdiv.congr_deriv ?_
      have hsh12 : Real.sinh (1 / 2 : ℝ) ≠ 0 := (Real.sinh_pos_iff.mpr (by norm_num)).ne'
      rw [hG0]; field_simp [hsh12]
    have hu_t' : HasDerivAt
        (fun τ ↦ lowO2SymmProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) τ (1 / 2))
        (-Real.cosh (1 / 2) / 4) 0 := by
      have hq : HasDerivAt (fun τ ↦ Efn τ / (1 + Efn τ)) (-Real.cosh (1 / 2) / 4) 0 := by
        have hE0 : Efn 0 = 1 := by
          dsimp only [Efn]
          rw [hG0, div_self (Real.sinh_pos_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne']
        have hden0 : 1 + Efn 0 ≠ 0 := by rw [hE0]; norm_num
        have hd := hE'.fun_div ((hasDerivAt_const 0 (1 : ℝ)).fun_add hE') hden0
        exact hd.congr_deriv (by rw [hE0]; ring)
      exact hq.congr_of_eventuallyEq
        (eventually_of_mem hI_nhds fun τ hτ ↦ lowO2SymmProfilePaper_eval_zero_growth hτ)
    have hpde := ((isOuterHyperbolicSol_iff ..).mp hsol 0 h0_mem (1 / 2) h12_mem).2.2.2
    have hx_d : deriv (fun y ↦ (lowO2SymmChemoSpace 1 1 y * (fun _ ↦ 1) 0) *
        lowO2SymmProfilePaper 1 1 (fun _ ↦ 0) (fun _ ↦ 1 / 2) (fun _ ↦ 1) 0 y) (1 / 2) =
        Real.cosh (1 / 2) / 2 := by
      rw [h0]
      have h1 : HasDerivAt (fun z : ℝ ↦ Real.sqrt 1 * z) (Real.sqrt 1) (1 / 2) := by
        simpa using (hasDerivAt_id' (1 / 2 : ℝ)).const_mul (Real.sqrt 1)
      have hsh := (Real.hasDerivAt_sinh (Real.sqrt 1 * (1 / 2))).comp (1 / 2) h1
      have ha_d : HasDerivAt (fun y ↦ lowO2SymmChemoSpace 1 1 y * (fun _ ↦ 1) 0)
          (Real.cosh (1 / 2)) (1 / 2) := by
        have := (hsh.const_mul (1 * Real.sqrt 1)).mul_const (1 : ℝ)
        simpa [lowO2SymmChemoSpace_apply, Real.sqrt_one] using this
      rw [(ha_d.mul_const (1 / 2 : ℝ)).deriv]; ring
    rw [hu_t'.deriv, hx_d, zero_mul, zero_mul] at hpde
    have hch_pos : 0 < Real.cosh (1 / 2 : ℝ) := Real.cosh_pos _
    linarith
  exact ⟨hgrad_ne, hgrad_pde, hsymm_ne, hsymm_pde⟩

/-- Discrepancies in low-O₂ boundary normalizations (`L922` vs `L925`/`L956`), growth rate
(`L957` `β = 1` vs `L970` `m(v)`), and wavefront speed `λ`-monotonicity under fixed right BC
`v(t, 1) = ψ₂(t)` (`L1019` vs `L1021`). -/
theorem lowO2_boundary_normalization_discrepancies :
    (outerSinhSol 1 (fun _ ↦ 1) 0 1 ≠ 1 ∧
      ∀ {lam : ℝ}, 0 < lam → ∀ (ψ₂ : ℝ → ℝ) (t : ℝ),
        outerHyperbolicSol lam (fun _ ↦ 0) ψ₂ t 0 = 0 ∧
        outerHyperbolicSol lam (fun _ ↦ 0) ψ₂ t 1 = ψ₂ t) ∧
    (∀ {lam : ℝ} {ψ : ℝ → ℝ} {t : ℝ}, 0 < lam → ψ t ≠ 0 →
      outerCoshSol lam ψ t 1 ≠ ψ t ∧ outerCoshSol lam ψ t 0 ≠ outerCoshSol lam ψ t 1) ∧
    (1 ≠ id (outerCoshSol 1 (fun _ ↦ 1) 0 1)) ∧
    (∀ {k lam₁ lam₂ : ℝ} {ψ₂ : ℝ → ℝ}, 0 < k → 0 < lam₁ → lam₁ < lam₂ → 0 < ψ₂ 0 →
      0 < lowO2GradNormalizedFrontSpeed k lam₂ ψ₂ 0 ∧
      lowO2GradNormalizedFrontSpeed k lam₂ ψ₂ 0 <
        lowO2GradNormalizedFrontSpeed k lam₁ ψ₂ 0) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), 0 < lowO2GradNormalizedFrontSpeed 1 4 (fun _ ↦ 1) t ∧
      lowO2GradNormalizedFrontSpeed 1 4 (fun _ ↦ 1) t <
        lowO2GradNormalizedFrontSpeed 1 1 (fun _ ↦ 1) t) := by
  refine ⟨⟨?_, fun {lam} hlam ψ₂ t ↦ ?_⟩, fun {lam} {ψ} {t} hlam hψ ↦ ?_, ?_,
      fun {k} {lam₁} {lam₂} {ψ₂} hk hlam₁ hlt hψ₂0 ↦ ?_, ?_⟩
  · simp only [outerSinhSol_apply, Real.sqrt_one, one_mul, mul_one]
    exact (Real.self_lt_sinh_iff.mpr one_pos).ne'
  · have hsh : Real.sinh (Real.sqrt lam) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (Real.sqrt_pos.mpr hlam)).ne'
    simp [outerHyperbolicSol_apply, hsh]
  · have hch : 1 < Real.cosh (Real.sqrt lam) :=
      Real.one_lt_cosh.mpr (Real.sqrt_pos.mpr hlam).ne'
    simp only [outerCoshSol_apply, mul_zero, Real.cosh_zero, mul_one]
    refine ⟨?_, ?_⟩
    · intro heq
      have h1 : Real.cosh (Real.sqrt lam) = 1 :=
        mul_left_cancel₀ hψ (by simpa [mul_one] using heq)
      linarith
    · intro heq
      have h1 : Real.cosh (Real.sqrt lam) = 1 :=
        mul_left_cancel₀ hψ (by simpa [mul_one] using heq.symm)
      linarith
  · simp only [id_eq, outerCoshSol_apply, Real.sqrt_one, one_mul, mul_one]
    exact (Real.one_lt_cosh.mpr one_ne_zero).ne
  · have hlam₂ : 0 < lam₂ := hlam₁.trans hlt
    have hpos : 0 < lowO2GradNormalizedFrontSpeed k lam₂ ψ₂ 0 := by
      rw [lowO2GradNormalizedFrontSpeed_zero]
      exact div_pos (mul_pos (mul_pos hk (Real.sqrt_pos.mpr hlam₂)) hψ₂0)
        (Real.sinh_pos_iff.mpr (Real.sqrt_pos.mpr hlam₂))
    exact ⟨hpos, strictAntiOn_lowO2GradNormalizedFrontSpeed_lam_zero hk hψ₂0 hlam₁ hlam₂ hlt⟩
  · exact eventually_lt_lowO2GradNormalizedFrontSpeed_nhds_zero one_pos one_pos
      (by norm_num : (1 : ℝ) < 4) continuous_const one_pos

end Papers.arxiv_2210_14217
