module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei N. Soklakov, "Information Geometry
   of Risks and Returns", arXiv:2206.08753 (v1), https://arxiv.org/abs/2206.08753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08753.Basic
public import Papers.arxiv_2206_08753.Geometry
public import Papers.arxiv_2206_08753.Hedging
public import Papers.arxiv_2206_08753.Duality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Tilted

/-!
# Hedge Elasticity, Reciprocal Risk Product, and Risk Recycling

Formalization in Lean 4 under standard Lean axioms of Sections 5, 5.3 (Figure 2), and Appendix
A.8.4 of Andrei N. Soklakov, *Information Geometry of Risks and Returns* (`arXiv:2206.08753v1`,
2022): hedge payoff elasticity, the reciprocal risk product, risk recycling for positive and
negative risk exposures, and portfolio risk reduction along `m`-geodesics.

## Main declarations

- Hedge payoff elasticity: `hedgePayoffElasticity_eq`, `hedgePayoffElasticity_spatial_eq`.
- Reciprocal risk product: `reciprocalProduct`, `reciprocalProduct_def`, `reciprocalProduct_apply`,
  `reciprocalProduct_pos`, `price_reciprocalProduct`,
  `impliedMeasure_reciprocalProduct_eq_eGeodesic`, `distRisk_reciprocalProduct`,
  `specificRisk_reciprocalProduct`.
- Recycled utility and risk recycling: `recycledUtility`, `recycledUtility_def`,
  `recycledUtility_apply`, `hasDerivAt_recycledUtility`, `deriv_recycledUtility`,
  `differentiableOn_recycledUtility`, `strictConcaveOn_recycledUtility`,
  `arrowPrattRRA_recycledUtility`, `riskRecycling_pos_isMax`, `riskRecycling_pos_unique`,
  `riskRecycling_neg_isMax`, `riskRecycling_neg_unique`.
- Portfolio risk reduction along `m`-geodesics and hedging: `impliedMeasure_add_smul_eq_mGeodesic`,
  `portfolioRisk_add_smul_eq_zero`, `portfolioRisk_add_smul_eGeodesicProduct_eq_zero`,
  `portfolioRisk_add_smul_reciprocalProduct_eq_zero`, `hedged_position_risk_neutral`.

## Source correspondence

- `QS_Risk_and_Return_v18_SSRN.tex`:
  - Section 5.3 and Appendix A.8.4: `hedgePayoffElasticity_eq`,
    `hedgePayoffElasticity_spatial_eq`, `reciprocalProduct`, `reciprocalProduct_def`,
    `reciprocalProduct_apply`, `reciprocalProduct_pos`, `price_reciprocalProduct`,
    `impliedMeasure_reciprocalProduct_eq_eGeodesic`, `distRisk_reciprocalProduct`,
    `specificRisk_reciprocalProduct`, `recycledUtility`, `recycledUtility_def`,
    `recycledUtility_apply`, `hasDerivAt_recycledUtility`, `deriv_recycledUtility`,
    `differentiableOn_recycledUtility`, `strictConcaveOn_recycledUtility`,
    `arrowPrattRRA_recycledUtility`, `riskRecycling_pos_isMax`, `riskRecycling_pos_unique`,
    `riskRecycling_neg_isMax`, `riskRecycling_neg_unique`, `hedged_position_risk_neutral`.
  - Section 5 (Figure 2): `impliedMeasure_add_smul_eq_mGeodesic`,
    `portfolioRisk_add_smul_eq_zero`, `portfolioRisk_add_smul_eGeodesicProduct_eq_zero`,
    `portfolioRisk_add_smul_reciprocalProduct_eq_zero`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2206_08753

section Helpers

private lemma hasDerivAt_log_comp {g : ℝ → ℝ} {g' x : ℝ}
    (hg_pos : 0 < g x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ Real.log (g y)) (g' / g x) x := by
  rw [div_eq_mul_inv, mul_comm]
  exact (Real.hasDerivAt_log hg_pos.ne').comp x hg

private lemma deriv_log_comp_exp {g : ℝ → ℝ} {g' s₀ : ℝ}
    (hs₀ : 0 < s₀) (hg_pos : 0 < g s₀) (hg : HasDerivAt g g' s₀) :
    deriv (fun z ↦ Real.log (g (Real.exp z))) (Real.log s₀) = s₀ * g' / g s₀ := by
  have hexp : HasDerivAt Real.exp s₀ (Real.log s₀) := by
    simpa [Real.exp_log hs₀] using Real.hasDerivAt_exp (Real.log s₀)
  have hg' : HasDerivAt g g' (Real.exp (Real.log s₀)) := by
    simpa [Real.exp_log hs₀] using hg
  have h1 : HasDerivAt (fun z ↦ g (Real.exp z)) (g' * s₀) (Real.log s₀) :=
    hg'.comp (Real.log s₀) hexp
  have hg_pos' : 0 < g (Real.exp (Real.log s₀)) := by
    simpa [Real.exp_log hs₀] using hg_pos
  have h2 := @hasDerivAt_log_comp (fun z ↦ g (Real.exp z)) (g' * s₀) (Real.log s₀) hg_pos' h1
  rw [Real.exp_log hs₀] at h2
  rw [h2.deriv, mul_comm g' s₀]

end Helpers

section RiskRecycling

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hedge payoff elasticity equation `d ln Φ / d ln s = μ_h / (Φ(s) φ''(Φ(s)))` along a smooth
pure-hedge profile `s ↦ Φ(s)` satisfying `φ'(Φ(s)) = lam_h + μ_h ln s`. -/
theorem hedgePayoffElasticity_eq {Φ φ : ℝ → ℝ} {Φ' s₀ lam_h μ_h : ℝ}
    (hs₀ : 0 < s₀) (hΦ_pos : 0 < Φ s₀) (hΦ : HasDerivAt Φ Φ' s₀)
    (hφ' : DifferentiableAt ℝ (deriv φ) (Φ s₀)) (hφ''_ne : deriv (deriv φ) (Φ s₀) ≠ 0)
    (hEL : ∀ᶠ s in 𝓝 s₀, deriv φ (Φ s) = lam_h + μ_h * Real.log s) :
    deriv (fun z ↦ Real.log (Φ (Real.exp z))) (Real.log s₀) =
      μ_h / (Φ s₀ * deriv (deriv φ) (Φ s₀)) := by
  have h_lhs : HasDerivAt (fun s ↦ deriv φ (Φ s)) (deriv (deriv φ) (Φ s₀) * Φ') s₀ :=
    hφ'.hasDerivAt.comp s₀ hΦ
  have h_rhs : HasDerivAt (fun s ↦ lam_h + μ_h * Real.log s) (μ_h * s₀⁻¹) s₀ := by
    simpa using ((Real.hasDerivAt_log hs₀.ne').const_mul μ_h).const_add lam_h
  have h_deriv_eq : deriv (deriv φ) (Φ s₀) * Φ' = μ_h * s₀⁻¹ :=
    (h_lhs.congr_of_eventuallyEq (EventuallyEq.symm hEL)).unique h_rhs
  have h_mul : s₀ * Φ' * deriv (deriv φ) (Φ s₀) = μ_h := by
    calc s₀ * Φ' * deriv (deriv φ) (Φ s₀)
        = s₀ * (deriv (deriv φ) (Φ s₀) * Φ') := by ring
      _ = s₀ * (μ_h * s₀⁻¹) := by rw [h_deriv_eq]
      _ = μ_h := by field_simp [hs₀.ne']
  rw [deriv_log_comp_exp hs₀ hΦ_pos hΦ, div_eq_div_iff hΦ_pos.ne' (mul_ne_zero hΦ_pos.ne' hφ''_ne)]
  linear_combination Φ s₀ * h_mul

/-- Spatial hedge payoff elasticity `d ln H / d ln S = μ_h / (H φ''(H))` at `x : ℝ`. -/
theorem hedgePayoffElasticity_spatial_eq {H S φ : ℝ → ℝ} {x lam_h μ_h : ℝ}
    (hS_pos : 0 < S x) (hH_pos : 0 < H x)
    (hS_diff : DifferentiableAt ℝ S x) (hH_diff : DifferentiableAt ℝ H x)
    (hS'_ne : deriv S x ≠ 0) (hφ'_diff : DifferentiableAt ℝ (deriv φ) (H x))
    (hφ''_ne : deriv (deriv φ) (H x) ≠ 0)
    (hEL : ∀ᶠ y in 𝓝 x, deriv φ (H y) = lam_h + μ_h * Real.log (S y)) :
    deriv (fun y ↦ Real.log (H y)) x / deriv (fun y ↦ Real.log (S y)) x =
      μ_h / (H x * deriv (deriv φ) (H x)) := by
  have h_lhs : HasDerivAt (fun y ↦ deriv φ (H y)) (deriv (deriv φ) (H x) * deriv H x) x :=
    hφ'_diff.hasDerivAt.comp x hH_diff.hasDerivAt
  have h_rhs : HasDerivAt (fun y ↦ lam_h + μ_h * Real.log (S y)) (μ_h * (deriv S x / S x)) x := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_log_comp hS_pos hS_diff.hasDerivAt).const_mul μ_h).const_add lam_h
  have h_deriv_eq : deriv (deriv φ) (H x) * deriv H x = μ_h * (deriv S x / S x) :=
    (h_lhs.congr_of_eventuallyEq (EventuallyEq.symm hEL)).unique h_rhs
  have hdH : deriv (fun y ↦ Real.log (H y)) x = deriv H x / H x :=
    (hasDerivAt_log_comp hH_pos hH_diff.hasDerivAt).deriv
  have hdS : deriv (fun y ↦ Real.log (S y)) x = deriv S x / S x :=
    (hasDerivAt_log_comp hS_pos hS_diff.hasDerivAt).deriv
  rw [hdH, hdS, div_div, div_eq_div_iff (mul_ne_zero hH_pos.ne' (div_ne_zero hS'_ne hS_pos.ne'))
    (mul_ne_zero hH_pos.ne' hφ''_ne)]
  calc deriv H x * (H x * deriv (deriv φ) (H x))
      = H x * (deriv (deriv φ) (H x) * deriv H x) := by ring
    _ = H x * (μ_h * (deriv S x / S x)) := by rw [h_deriv_eq]
    _ = μ_h * (H x * (deriv S x / S x)) := by ring

/-- Reciprocal risk product `S̄(x) = (1 / S(x)) / Price[1 / S]` reversing risk exposure. -/
noncomputable def reciprocalProduct (m : Measure Ω) (S : Ω → ℝ) (x : Ω) : ℝ :=
  (S x)⁻¹ / price m (fun y ↦ (S y)⁻¹)

/-- Definitional unfolding of `reciprocalProduct`. -/
theorem reciprocalProduct_def (m : Measure Ω) (S : Ω → ℝ) :
    reciprocalProduct m S = fun x ↦ (S x)⁻¹ / price m (fun y ↦ (S y)⁻¹) := rfl

/-- Pointwise evaluation formula for `reciprocalProduct`. -/
@[simp, grind =]
theorem reciprocalProduct_apply (m : Measure Ω) (S : Ω → ℝ) (x : Ω) :
    reciprocalProduct m S x = (S x)⁻¹ / price m (fun y ↦ (S y)⁻¹) := rfl

/-- Strict positivity of `reciprocalProduct m S x` when `0 < S x`, `0 < S` `m`-a.e., and `S⁻¹` is
`m`-integrable. -/
theorem reciprocalProduct_pos (m : Measure Ω) [NeZero m] {S : Ω → ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (h_inv_int : Integrable (fun y ↦ (S y)⁻¹) m)
    {x : Ω} (hx : 0 < S x) :
    0 < reciprocalProduct m S x :=
  div_pos (inv_pos.mpr hx) (price_pos m h_inv_int (hS_pos.mono fun _ h ↦ inv_pos.mpr h))

/-- Unit market price `price m (reciprocalProduct m S) = 1` when `0 < S` `m`-a.e. and `S⁻¹` is
`m`-integrable. -/
theorem price_reciprocalProduct (m : Measure Ω) [NeZero m] {S : Ω → ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (h_inv_int : Integrable (fun y ↦ (S y)⁻¹) m) :
    price m (reciprocalProduct m S) = 1 := by
  have h_pos : 0 < price m (fun y ↦ (S y)⁻¹) :=
    price_pos m h_inv_int (hS_pos.mono fun _ h ↦ inv_pos.mpr h)
  simp only [price_apply, reciprocalProduct_apply, integral_div]
  exact div_self h_pos.ne'

/-- Geometrically, the implied view of `S̄` lies on the same `e`-geodesic as `m` and `β_S` at
parameter `t = -1`: `impliedMeasure m (reciprocalProduct m S) = eGeodesic m S (-1)`. -/
theorem impliedMeasure_reciprocalProduct_eq_eGeodesic (m : Measure Ω) [NeZero m] {S : Ω → ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (h_inv_int : Integrable (fun y ↦ (S y)⁻¹) m) :
    impliedMeasure m (reciprocalProduct m S) = eGeodesic m S (-1) := by
  have h_eq : (fun x ↦ ENNReal.ofReal ((S x)⁻¹ / price m fun y ↦ (S y)⁻¹)) =
      fun x ↦ ENNReal.ofReal (S x ^ (-1 : ℝ) / price m fun y ↦ S y ^ (-1 : ℝ)) := by
    ext x; simp [Real.rpow_neg_one]
  rw [impliedMeasure_def, price_reciprocalProduct m hS_pos h_inv_int,
    eGeodesic_eq_withDensity_rpow m hS_pos (-1)]
  simp only [reciprocalProduct_apply, div_one]
  rw [h_eq]

/-- Replacing `S` with `reciprocalProduct m S` negates distributional risk:
`distRisk m S̄ β = -distRisk m S β`. -/
theorem distRisk_reciprocalProduct (m β : Measure Ω) [IsProbabilityMeasure m]
    [IsProbabilityMeasure β] {S : Ω → ℝ}
    (hS_pos_m : ∀ᵐ x ∂m, 0 < S x) (hS_pos_β : ∀ᵐ x ∂β, 0 < S x)
    (h_inv_int : Integrable (fun y ↦ (S y)⁻¹) m)
    (h_log_m : Integrable (fun x ↦ Real.log (S x)) m)
    (h_log_β : Integrable (fun x ↦ Real.log (S x)) β) :
    distRisk m (reciprocalProduct m S) β = -distRisk m S β := by
  set Z := price m (fun y ↦ (S y)⁻¹)
  have hZ_pos : 0 < Z := price_pos m h_inv_int (hS_pos_m.mono fun _ h ↦ inv_pos.mpr h)
  have h_ae_m : (fun x ↦ Real.log (reciprocalProduct m S x)) =ᵐ[m]
      fun x ↦ -Real.log (S x) - Real.log Z :=
    hS_pos_m.mono fun x hx ↦ by
      dsimp only
      rw [reciprocalProduct_apply, Real.log_div (inv_ne_zero hx.ne') hZ_pos.ne', Real.log_inv]
  have h_ae_β : (fun x ↦ Real.log (reciprocalProduct m S x)) =ᵐ[β]
      fun x ↦ -Real.log (S x) - Real.log Z :=
    hS_pos_β.mono fun x hx ↦ by
      dsimp only
      rw [reciprocalProduct_apply, Real.log_div (inv_ne_zero hx.ne') hZ_pos.ne', Real.log_inv]
  have h_int_β : ∫ x, -Real.log (S x) - Real.log Z ∂β =
      -∫ x, Real.log (S x) ∂β - Real.log Z := by
    rw [integral_sub (show Integrable (fun x ↦ -Real.log (S x)) β from h_log_β.neg)
      (integrable_const _), integral_neg, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h_int_m : ∫ x, -Real.log (S x) - Real.log Z ∂m =
      -∫ x, Real.log (S x) ∂m - Real.log Z := by
    rw [integral_sub (show Integrable (fun x ↦ -Real.log (S x)) m from h_log_m.neg)
      (integrable_const _), integral_neg, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [distRisk_apply, integral_congr_ae h_ae_β, integral_congr_ae h_ae_m, h_int_β, h_int_m,
    distRisk_apply]
  ring

/-- Replacing `S` with `reciprocalProduct m S` negates specific risk for any payoff `A`:
`specificRisk m S̄ A = -specificRisk m S A`. -/
theorem specificRisk_reciprocalProduct (m : Measure Ω) [IsProbabilityMeasure m]
    {S A : Ω → ℝ}
    (hA_nn : ∀ᵐ x ∂m, 0 ≤ A x) (hA_pos : 0 < price m A)
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (h_inv_int : Integrable (fun y ↦ (S y)⁻¹) m)
    (h_log_m : Integrable (fun x ↦ Real.log (S x)) m)
    (h_log_A : Integrable (fun x ↦ Real.log (S x)) (impliedMeasure m A)) :
    specificRisk m (reciprocalProduct m S) A = -specificRisk m S A := by
  have hβ_prob : IsProbabilityMeasure (impliedMeasure m A) :=
    isProbabilityMeasure_impliedMeasure m hA_nn hA_pos
  have hS_pos_A : ∀ᵐ x ∂(impliedMeasure m A), 0 < S x :=
    impliedMeasure_absolutelyContinuous m A hS_pos
  rw [specificRisk_apply, specificRisk_apply]
  exact @distRisk_reciprocalProduct Ω _ m (impliedMeasure m A) _ hβ_prob S hS_pos hS_pos_A
    h_inv_int h_log_m h_log_A

/-- Recycled investor utility `U(y) = ∫_{1}^{y} exp((lam_h - φ'(t)) / μ_h) dt` matching a pure
hedge `H` with Euler–Lagrange equation `φ'(H) = lam_h + μ_h ln f`. -/
noncomputable def recycledUtility (φ : ℝ → ℝ) (lam_h μ_h y : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..y, Real.exp ((lam_h - deriv φ t) / μ_h)

/-- Definitional unfolding of `recycledUtility`. -/
theorem recycledUtility_def (φ : ℝ → ℝ) (lam_h μ_h : ℝ) :
    recycledUtility φ lam_h μ_h =
      fun y ↦ ∫ t in (1 : ℝ)..y, Real.exp ((lam_h - deriv φ t) / μ_h) := rfl

/-- Pointwise interval-integral formula for `recycledUtility`. -/
@[simp, grind =]
theorem recycledUtility_apply (φ : ℝ → ℝ) (lam_h μ_h y : ℝ) :
    recycledUtility φ lam_h μ_h y =
      ∫ t in (1 : ℝ)..y, Real.exp ((lam_h - deriv φ t) / μ_h) := rfl

/-- Fundamental theorem of calculus derivative `exp((lam_h - φ'(y)) / μ_h)` for `recycledUtility`
at `y > 0` when `deriv φ` is continuous on `(0, ∞)`. -/
theorem hasDerivAt_recycledUtility {φ : ℝ → ℝ} (hφ'_cont : ContinuousOn (deriv φ) (Set.Ioi 0))
    (lam_h μ_h : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (recycledUtility φ lam_h μ_h) (Real.exp ((lam_h - deriv φ y) / μ_h)) y := by
  have h_cont : ContinuousOn (fun t ↦ Real.exp ((lam_h - deriv φ t) / μ_h)) (Set.Ioi 0) :=
    Real.continuous_exp.comp_continuousOn ((continuousOn_const.sub hφ'_cont).div_const μ_h)
  have h_uIcc : Set.uIcc 1 y ⊆ Set.Ioi 0 := fun t ht ↦ by
    rcases le_total 1 y with h1y | hy1
    · exact lt_of_lt_of_le zero_lt_one ((Set.uIcc_of_le h1y ▸ ht).1)
    · exact lt_of_lt_of_le hy ((Set.uIcc_of_ge hy1 ▸ ht).1)
  exact intervalIntegral.integral_hasDerivAt_right
    (h_cont.mono h_uIcc).intervalIntegrable
    ⟨Set.Ioi 0, Ioi_mem_nhds hy, h_cont.aestronglyMeasurable measurableSet_Ioi⟩
    (h_cont.continuousAt (Ioi_mem_nhds hy))

/-- Derivative formula `deriv (recycledUtility φ lam_h μ_h) y = exp((lam_h - φ'(y)) / μ_h)` for
`y > 0` when `deriv φ` is continuous on `(0, ∞)`. -/
theorem deriv_recycledUtility {φ : ℝ → ℝ} (hφ'_cont : ContinuousOn (deriv φ) (Set.Ioi 0))
    (lam_h μ_h : ℝ) {y : ℝ} (hy : 0 < y) :
    deriv (recycledUtility φ lam_h μ_h) y = Real.exp ((lam_h - deriv φ y) / μ_h) :=
  (hasDerivAt_recycledUtility hφ'_cont lam_h μ_h hy).deriv

/-- Differentiability of `recycledUtility φ lam_h μ_h` on `(0, ∞)` when `deriv φ` is continuous on
`(0, ∞)`. -/
theorem differentiableOn_recycledUtility {φ : ℝ → ℝ}
    (hφ'_cont : ContinuousOn (deriv φ) (Set.Ioi 0)) (lam_h μ_h : ℝ) :
    DifferentiableOn ℝ (recycledUtility φ lam_h μ_h) (Set.Ioi 0) :=
  fun _ hy ↦
    (hasDerivAt_recycledUtility hφ'_cont lam_h μ_h hy).differentiableAt.differentiableWithinAt

/-- When `StrictMonoOn (deriv φ) (Set.Ioi 0)` and `0 < μ_h`, `recycledUtility φ lam_h μ_h` is
strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_recycledUtility {φ : ℝ → ℝ}
    (hφ'_cont : ContinuousOn (deriv φ) (Set.Ioi 0))
    (hφ'_mono : StrictMonoOn (deriv φ) (Set.Ioi 0))
    (lam_h : ℝ) {μ_h : ℝ} (hμ_pos : 0 < μ_h) :
    StrictConcaveOn ℝ (Set.Ioi 0) (recycledUtility φ lam_h μ_h) := by
  have h_cont : ContinuousOn (recycledUtility φ lam_h μ_h) (Set.Ioi 0) :=
    (differentiableOn_recycledUtility hφ'_cont lam_h μ_h).continuousOn
  have h_anti : StrictAntiOn (deriv (recycledUtility φ lam_h μ_h)) (interior (Set.Ioi 0)) := by
    rw [interior_Ioi]
    intro y₁ hy₁ y₂ hy₂ hy
    rw [deriv_recycledUtility hφ'_cont lam_h μ_h hy₁,
      deriv_recycledUtility hφ'_cont lam_h μ_h hy₂, Real.exp_lt_exp]
    exact div_lt_div_of_pos_right (sub_lt_sub_left (hφ'_mono hy₁ hy₂ hy) lam_h) hμ_pos
  exact h_anti.strictConcaveOn_of_deriv (convex_Ioi 0) h_cont

/-- Arrow–Pratt relative risk aversion of `recycledUtility φ lam_h μ_h` is
`R(y) = y φ''(y) / μ_h`, matching the hedge elasticity equation. -/
theorem arrowPrattRRA_recycledUtility {φ : ℝ → ℝ}
    (hφ'_cont : ContinuousOn (deriv φ) (Set.Ioi 0))
    (lam_h : ℝ) {μ_h y : ℝ} (hμ_ne : μ_h ≠ 0) (hy : 0 < y)
    (hφ'_diff : DifferentiableAt ℝ (deriv φ) y) :
    arrowPrattRRA (recycledUtility φ lam_h μ_h) y = y * deriv (deriv φ) y / μ_h := by
  have h_ev : deriv (recycledUtility φ lam_h μ_h) =ᶠ[𝓝 y]
      fun t ↦ Real.exp ((lam_h - deriv φ t) / μ_h) :=
    (eventually_gt_nhds hy).mono fun _ ht ↦ deriv_recycledUtility hφ'_cont lam_h μ_h ht
  have h_inner : HasDerivAt (fun t ↦ (lam_h - deriv φ t) / μ_h) (-deriv (deriv φ) y / μ_h) y := by
    simpa using (hφ'_diff.hasDerivAt.const_sub lam_h).div_const μ_h
  have h_d2 : deriv (deriv (recycledUtility φ lam_h μ_h)) y =
      Real.exp ((lam_h - deriv φ y) / μ_h) * (-deriv (deriv φ) y / μ_h) := by
    rw [h_ev.deriv_eq]; exact h_inner.exp.deriv
  rw [arrowPrattRRA_apply, h_d2, deriv_recycledUtility hφ'_cont lam_h μ_h hy]
  field_simp [(Real.exp_pos ((lam_h - deriv φ y) / μ_h)).ne', hμ_ne]

private lemma riskRecycling_pos_eulerLagrange (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ'_cont : ContinuousOn (deriv φ) (Set.Ioi 0))
    (hφ'_mono : StrictMonoOn (deriv φ) (Set.Ioi 0))
    {S H : Ω → ℝ} {lam_h μ_h r : ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH_price : price m H = 1)
    (hH_risk : specificRisk m S H = r) (hr_pos : 0 < r)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    0 < μ_h ∧ ∀ᵐ x ∂m, S x * deriv (recycledUtility φ lam_h μ_h) (H x) = 1 := by
  have hμ_pos : 0 < μ_h := pureHedge_mu_pos_of_risk_pos m hφ'_mono hH_pos hH_price hH_risk
    hr_pos hS_int hSH_int hEL
  refine ⟨hμ_pos, ?_⟩
  filter_upwards [hS_pos, hH_pos, hEL] with x hSx hHx hxEL
  rw [deriv_recycledUtility hφ'_cont lam_h μ_h hHx, hxEL]
  have h_arg : (lam_h - (lam_h + μ_h * Real.log (S x))) / μ_h = -Real.log (S x) := by
    field_simp [hμ_pos.ne']; ring
  rw [h_arg, Real.exp_neg, Real.exp_log hSx, mul_inv_cancel₀ hSx.ne']

/-- Risk recycling for positive risk exposure (`r > 0`): an optimal pure hedge `H` with
`specificRisk m S H = r > 0` globally maximizes expected utility under belief `f = S` and utility
`recycledUtility φ lam_h μ_h`, with strictly positive multiplier `0 < μ_h`. -/
theorem riskRecycling_pos_isMax (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ'_cont : ContinuousOn (deriv φ) (Set.Ioi 0))
    (hφ'_mono : StrictMonoOn (deriv φ) (Set.Ioi 0)) {S H F' : Ω → ℝ} {lam_h μ_h r : ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hF'_pos : ∀ᵐ x ∂m, 0 < F' x)
    (hH_price : price m H = 1) (hF'_price : price m F' = 1)
    (hH_risk : specificRisk m S H = r) (hr_pos : 0 < r)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hUH_int : Integrable (fun x ↦ S x * recycledUtility φ lam_h μ_h (H x)) m)
    (hUF'_int : Integrable (fun x ↦ S x * recycledUtility φ lam_h μ_h (F' x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    0 < μ_h ∧ expectedUtility m S (recycledUtility φ lam_h μ_h) F' ≤
      expectedUtility m S (recycledUtility φ lam_h μ_h) H := by
  obtain ⟨hμ_pos, hEL_inv⟩ := riskRecycling_pos_eulerLagrange m hφ'_cont hφ'_mono hS_pos hH_pos
    hH_price hH_risk hr_pos hS_int hSH_int hEL
  exact ⟨hμ_pos, pureInvestment_isMax_of_eulerLagrange m
    (strictConcaveOn_recycledUtility hφ'_cont hφ'_mono lam_h hμ_pos).concaveOn
    (differentiableOn_recycledUtility hφ'_cont lam_h μ_h)
    (hS_pos.mono fun _ h ↦ h.le) hH_pos hF'_pos hH_price hF'_price hUH_int hUF'_int hEL_inv⟩

/-- `m`-a.e. uniqueness of the optimal investment payoff `H` in risk recycling for positive risk
exposure (`specificRisk m S H = r > 0`) under belief `f = S` and `recycledUtility φ lam_h μ_h`. -/
theorem riskRecycling_pos_unique (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ'_cont : ContinuousOn (deriv φ) (Set.Ioi 0))
    (hφ'_mono : StrictMonoOn (deriv φ) (Set.Ioi 0)) {S H F' : Ω → ℝ} {lam_h μ_h r : ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hF'_pos : ∀ᵐ x ∂m, 0 < F' x)
    (hH_price : price m H = 1) (hF'_price : price m F' = 1)
    (hH_risk : specificRisk m S H = r) (hr_pos : 0 < r)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hUH_int : Integrable (fun x ↦ S x * recycledUtility φ lam_h μ_h (H x)) m)
    (hUF'_int : Integrable (fun x ↦ S x * recycledUtility φ lam_h μ_h (F' x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x))
    (hle : expectedUtility m S (recycledUtility φ lam_h μ_h) H ≤
      expectedUtility m S (recycledUtility φ lam_h μ_h) F') :
    F' =ᵐ[m] H := by
  obtain ⟨hμ_pos, hEL_inv⟩ := riskRecycling_pos_eulerLagrange m hφ'_cont hφ'_mono hS_pos hH_pos
    hH_price hH_risk hr_pos hS_int hSH_int hEL
  exact pureInvestment_unique_of_strictConcave m
    (strictConcaveOn_recycledUtility hφ'_cont hφ'_mono lam_h hμ_pos)
    (differentiableOn_recycledUtility hφ'_cont lam_h μ_h)
    hS_pos hH_pos hF'_pos hH_price hF'_price hUH_int hUF'_int hEL_inv hle

private lemma riskRecycling_neg_eulerLagrange (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ'_cont : ContinuousOn (deriv φ) (Set.Ioi 0))
    (hφ'_mono : StrictMonoOn (deriv φ) (Set.Ioi 0)) {S H : Ω → ℝ} {lam_h μ_h r : ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (h_inv_int : Integrable (fun y ↦ (S y)⁻¹) m)
    (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH_price : price m H = 1)
    (hH_risk : specificRisk m S H = r) (hr_neg : r < 0)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    0 < -μ_h ∧ (∀ᵐ x ∂m, 0 < reciprocalProduct m S x) ∧
      ∀ᵐ x ∂m, reciprocalProduct m S x *
        deriv (recycledUtility φ (lam_h - μ_h * Real.log (price m (fun y ↦ (S y)⁻¹))) (-μ_h))
          (H x) = 1 := by
  have hμ_neg : μ_h < 0 := pureHedge_mu_neg_of_risk_neg m hφ'_mono hH_pos hH_price hH_risk
    hr_neg hS_int hSH_int hEL
  set Z := price m (fun y ↦ (S y)⁻¹)
  have hZ_pos : 0 < Z := price_pos m h_inv_int (hS_pos.mono fun _ h ↦ inv_pos.mpr h)
  set lam_bar := lam_h - μ_h * Real.log Z
  have hSbar_pos : ∀ᵐ x ∂m, 0 < reciprocalProduct m S x :=
    hS_pos.mono fun _ hx ↦ reciprocalProduct_pos m hS_pos h_inv_int hx
  refine ⟨neg_pos.mpr hμ_neg, hSbar_pos, ?_⟩
  filter_upwards [hS_pos, hSbar_pos, hH_pos, hEL] with x hSx hSbarx hHx hxEL
  rw [deriv_recycledUtility hφ'_cont lam_bar (-μ_h) hHx, hxEL]
  have hlog : Real.log (S x) = -Real.log (reciprocalProduct m S x) - Real.log Z := by
    rw [reciprocalProduct_apply, Real.log_div (inv_ne_zero hSx.ne') hZ_pos.ne', Real.log_inv]; ring
  have h_arg : (lam_bar - (lam_h + μ_h * Real.log (S x))) / (-μ_h) =
      -Real.log (reciprocalProduct m S x) := by
    rw [hlog]
    have h_num : lam_bar - (lam_h + μ_h * (-Real.log (reciprocalProduct m S x) - Real.log Z)) =
        μ_h * Real.log (reciprocalProduct m S x) := by dsimp only [lam_bar]; ring
    rw [h_num, div_neg, mul_div_cancel_left₀ _ hμ_neg.ne]
  rw [h_arg, Real.exp_neg, Real.exp_log hSbarx, mul_inv_cancel₀ hSbarx.ne']

/-- Risk recycling for negative risk exposure (`r < 0`): an optimal pure hedge `H` with
`specificRisk m S H = r < 0` (`μ_h < 0`) globally maximizes expected utility under the reciprocal
likelihood `f = reciprocalProduct m S` and utility `recycledUtility φ lam_bar (-μ_h)`, with
strictly positive risk-aversion parameter `0 < -μ_h`. -/
theorem riskRecycling_neg_isMax (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ'_cont : ContinuousOn (deriv φ) (Set.Ioi 0))
    (hφ'_mono : StrictMonoOn (deriv φ) (Set.Ioi 0)) {S H F' : Ω → ℝ} {lam_h μ_h r : ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (h_inv_int : Integrable (fun y ↦ (S y)⁻¹) m)
    (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hF'_pos : ∀ᵐ x ∂m, 0 < F' x)
    (hH_price : price m H = 1) (hF'_price : price m F' = 1)
    (hH_risk : specificRisk m S H = r) (hr_neg : r < 0)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hUH_int : Integrable (fun x ↦ reciprocalProduct m S x *
      recycledUtility φ (lam_h - μ_h * Real.log (price m (fun y ↦ (S y)⁻¹))) (-μ_h) (H x)) m)
    (hUF'_int : Integrable (fun x ↦ reciprocalProduct m S x *
      recycledUtility φ (lam_h - μ_h * Real.log (price m (fun y ↦ (S y)⁻¹))) (-μ_h) (F' x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    0 < -μ_h ∧ expectedUtility m (reciprocalProduct m S)
      (recycledUtility φ (lam_h - μ_h * Real.log (price m (fun y ↦ (S y)⁻¹))) (-μ_h)) F' ≤
      expectedUtility m (reciprocalProduct m S)
        (recycledUtility φ (lam_h - μ_h * Real.log (price m (fun y ↦ (S y)⁻¹))) (-μ_h)) H := by
  obtain ⟨hμ_bar, hSbar_pos, hEL_inv⟩ := riskRecycling_neg_eulerLagrange m hφ'_cont hφ'_mono
    hS_pos h_inv_int hH_pos hH_price hH_risk hr_neg hS_int hSH_int hEL
  exact ⟨hμ_bar, pureInvestment_isMax_of_eulerLagrange m
    (strictConcaveOn_recycledUtility hφ'_cont hφ'_mono _ hμ_bar).concaveOn
    (differentiableOn_recycledUtility hφ'_cont _ (-μ_h))
    (hSbar_pos.mono fun _ h ↦ h.le) hH_pos hF'_pos hH_price hF'_price hUH_int hUF'_int hEL_inv⟩

/-- `m`-a.e. uniqueness of the optimal investment payoff `H` in risk recycling for negative risk
exposure (`specificRisk m S H = r < 0`) under belief `f = reciprocalProduct m S` and
`recycledUtility φ (lam_h - μ_h * ln Price[S⁻¹]) (-μ_h)`. -/
theorem riskRecycling_neg_unique (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ'_cont : ContinuousOn (deriv φ) (Set.Ioi 0))
    (hφ'_mono : StrictMonoOn (deriv φ) (Set.Ioi 0)) {S H F' : Ω → ℝ} {lam_h μ_h r : ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (h_inv_int : Integrable (fun y ↦ (S y)⁻¹) m)
    (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hF'_pos : ∀ᵐ x ∂m, 0 < F' x)
    (hH_price : price m H = 1) (hF'_price : price m F' = 1)
    (hH_risk : specificRisk m S H = r) (hr_neg : r < 0)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hUH_int : Integrable (fun x ↦ reciprocalProduct m S x *
      recycledUtility φ (lam_h - μ_h * Real.log (price m (fun y ↦ (S y)⁻¹))) (-μ_h) (H x)) m)
    (hUF'_int : Integrable (fun x ↦ reciprocalProduct m S x *
      recycledUtility φ (lam_h - μ_h * Real.log (price m (fun y ↦ (S y)⁻¹))) (-μ_h) (F' x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x))
    (hle : expectedUtility m (reciprocalProduct m S)
        (recycledUtility φ (lam_h - μ_h * Real.log (price m (fun y ↦ (S y)⁻¹))) (-μ_h)) H ≤
      expectedUtility m (reciprocalProduct m S)
        (recycledUtility φ (lam_h - μ_h * Real.log (price m (fun y ↦ (S y)⁻¹))) (-μ_h)) F') :
    F' =ᵐ[m] H := by
  obtain ⟨hμ_bar, hSbar_pos, hEL_inv⟩ := riskRecycling_neg_eulerLagrange m hφ'_cont hφ'_mono
    hS_pos h_inv_int hH_pos hH_price hH_risk hr_neg hS_int hSH_int hEL
  exact pureInvestment_unique_of_strictConcave m
    (strictConcaveOn_recycledUtility hφ'_cont hφ'_mono _ hμ_bar)
    (differentiableOn_recycledUtility hφ'_cont _ (-μ_h))
    hSbar_pos hH_pos hF'_pos hH_price hF'_price hUH_int hUF'_int hEL_inv hle

/-- Adding a nonnegative notional `α` of the unit-price risk product `S` to a portfolio `P`
moves the implied view along the `m`-geodesic from `β_P` toward `β_S`. -/
theorem impliedMeasure_add_smul_eq_mGeodesic (m : Measure Ω) {P S : Ω → ℝ}
    (hP_nn : ∀ᵐ x ∂m, 0 ≤ P x) (hS_nn : ∀ᵐ x ∂m, 0 ≤ S x)
    (hP_int : Integrable P m) (hS_int : Integrable S m)
    (hP_pos : 0 < price m P) (hS_price : price m S = 1) {α : ℝ} (hα : 0 ≤ α) :
    impliedMeasure m (fun x ↦ P x + α * S x) =
      mGeodesic (impliedMeasure m P) (impliedMeasure m S) (α / (price m P + α)) := by
  have h_sum_pos : 0 < price m P + α := add_pos_of_pos_of_nonneg hP_pos hα
  have h_price : price m (fun x ↦ P x + α * S x) = price m P + α := by
    rw [price_add hP_int (hS_int.const_mul α), price_smul, hS_price, mul_one]
  simp_rw [impliedMeasure_def]; rw [h_price, hS_price, mGeodesic_def]
  ext1 A hA
  rw [withDensity_apply _ hA, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    withDensity_apply _ hA, withDensity_apply _ hA,
    ← lintegral_const_mul' (ENNReal.ofReal (1 - α / (price m P + α))) _ ENNReal.ofReal_lt_top.ne,
    ← lintegral_const_mul' (ENNReal.ofReal (α / (price m P + α))) _ ENNReal.ofReal_lt_top.ne,
    ← lintegral_add_left'
      ((hP_int.restrict.aemeasurable.div_const _).ennreal_ofReal.const_mul _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hP_nn, ae_restrict_of_ae hS_nn] with x hxP hxS
  have ht0 : 0 ≤ α / (price m P + α) := div_nonneg hα h_sum_pos.le
  have ht1 : α / (price m P + α) ≤ 1 :=
    (div_le_one h_sum_pos).mpr (le_add_of_nonneg_left hP_pos.le)
  have h1 : 0 ≤ (1 - α / (price m P + α)) * (P x / price m P) :=
    mul_nonneg (sub_nonneg.mpr ht1) (div_nonneg hxP hP_pos.le)
  have h2 : 0 ≤ (α / (price m P + α)) * (S x / 1) :=
    mul_nonneg ht0 (div_nonneg hxS zero_lt_one.le)
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr ht1), ← ENNReal.ofReal_mul ht0,
    ← ENNReal.ofReal_add h1 h2]
  congr 1; field_simp [hP_pos.ne', h_sum_pos.ne']; ring

/-- Neutralizing portfolio risk by adding `-portfolioRisk m S P / specificRisk m S S` units of
`S` yields zero total portfolio risk and moves along the `m`-geodesic toward `β_S` whenever
`portfolioRisk m S P ≤ 0`. -/
theorem portfolioRisk_add_smul_eq_zero (m : Measure Ω) [IsProbabilityMeasure m] {P S : Ω → ℝ}
    (hP_int : Integrable P m) (hS_int : Integrable S m)
    (hP_nn : ∀ᵐ x ∂m, 0 ≤ P x) (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_price : price m S = 1)
    (h_llr : Integrable (llr (impliedMeasure m S) m) (impliedMeasure m S))
    (h_log_m : Integrable (fun x ↦ Real.log (S x)) m)
    (h_log_S : Integrable (fun x ↦ Real.log (S x)) (impliedMeasure m S))
    (hSP_int : Integrable (fun x ↦ P x * Real.log (S x)) m)
    (hSS_int : Integrable (fun x ↦ S x * Real.log (S x)) m)
    (hS_ne_one : ¬ (S =ᵐ[m] fun _ ↦ 1)) (hP_risk_le : portfolioRisk m S P ≤ 0) :
    let α := -portfolioRisk m S P / specificRisk m S S
    0 ≤ α ∧ portfolioRisk m S (fun x ↦ P x + α * S x) = 0 ∧
      (0 < price m P → impliedMeasure m (fun x ↦ P x + α * S x) =
        mGeodesic (impliedMeasure m P) (impliedMeasure m S) (α / (price m P + α))) := by
  have hS_nn : ∀ᵐ x ∂m, 0 ≤ S x := hS_pos.mono fun _ h ↦ h.le
  have hS_prob : IsProbabilityMeasure (impliedMeasure m S) :=
    isProbabilityMeasure_impliedMeasure m hS_nn (hS_price ▸ zero_lt_one)
  have h_pyth : specificRisk m S S =
      (InformationTheory.klDiv (impliedMeasure m S) m).toReal +
        (InformationTheory.klDiv m (impliedMeasure m S)).toReal := by
    have h := specificRisk_eq_klDiv_pythagorean m hS_nn hS_int (hS_price ▸ zero_lt_one)
      hS_pos hS_int hS_price h_llr h_log_m h_log_S
    rwa [InformationTheory.klDiv_self, ENNReal.toReal_zero, sub_zero] at h
  have hS_risk_pos : 0 < specificRisk m S S := by
    rw [h_pyth]
    by_contra! hle
    have h2 : (InformationTheory.klDiv m (impliedMeasure m S)).toReal = 0 := by
      linarith [ENNReal.toReal_nonneg (a := InformationTheory.klDiv (impliedMeasure m S) m),
        ENNReal.toReal_nonneg (a := InformationTheory.klDiv m (impliedMeasure m S))]
    have hm_ac : m ≪ impliedMeasure m S := by
      rw [impliedMeasure_def]
      refine withDensity_absolutelyContinuous'
        ((hS_int.aemeasurable.div_const _).ennreal_ofReal) ?_
      exact hS_pos.mono fun x hx ↦
        ENNReal.ofReal_ne_zero_iff.mpr (div_pos hx (hS_price ▸ zero_lt_one))
    have h_llr_mS_ae : llr m (impliedMeasure m S) =ᵐ[m] fun x ↦ -Real.log (S x) := by
      have h_llr_S : llr (impliedMeasure m S) m =ᵐ[m] fun x ↦ Real.log (S x) := by
        filter_upwards [rnDeriv_impliedMeasure m hS_int.aemeasurable, hS_pos] with x hx hx_pos
        simp only [llr_def, hx, hS_price, div_one, ENNReal.toReal_ofReal hx_pos.le]
      filter_upwards [neg_llr hm_ac, h_llr_S] with x hx1 hx2
      rw [Pi.neg_apply] at hx1; linarith
    have h_kl0 : InformationTheory.klDiv m (impliedMeasure m S) = 0 := by
      rw [← ENNReal.ofReal_toReal
        (InformationTheory.klDiv_ne_top hm_ac (h_log_m.neg.congr h_llr_mS_ae.symm)),
        h2, ENNReal.ofReal_zero]
    have h_eq_meas : m = impliedMeasure m S := InformationTheory.klDiv_eq_zero_iff.mp h_kl0
    have h_rn : (fun x ↦ ((impliedMeasure m S).rnDeriv m x).toReal) =ᵐ[m] S := by
      filter_upwards [likelihoodPayoff_impliedMeasure m hS_int.aemeasurable hS_nn] with x hx
      rwa [likelihoodPayoff_apply, hS_price, div_one] at hx
    have h_rn1 : (fun x ↦ ((impliedMeasure m S).rnDeriv m x).toReal) =ᵐ[m] fun _ ↦ 1 := by
      rw [← h_eq_meas]
      exact (Measure.rnDeriv_self m).mono fun x hx ↦ by simp [hx]
    exact hS_ne_one (h_rn.symm.trans h_rn1)
  intro α
  have hα : 0 ≤ α := div_nonneg (neg_nonneg.mpr hP_risk_le) hS_risk_pos.le
  refine ⟨hα, ?_, fun hP_pos ↦
    impliedMeasure_add_smul_eq_mGeodesic m hP_nn hS_nn hP_int hS_int hP_pos hS_price hα⟩
  have h_nn : ∀ᵐ x ∂m, 0 ≤ α * S x := hS_nn.mono fun _ hx ↦ mul_nonneg hα hx
  rw [portfolioRisk_add m S hP_int (hS_int.const_mul α) hP_nn h_nn hSP_int
    (by simpa [mul_assoc] using hSS_int.const_mul α),
    portfolioRisk_smul m S hα S, portfolioRisk_def m S S, hS_price, one_mul]
  dsimp only [α]; field_simp [hS_risk_pos.ne']; ring

private lemma specificRisk_self_pos (m : Measure Ω) [IsProbabilityMeasure m] {S : Ω → ℝ}
    (hS_int : Integrable S m) (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_price : price m S = 1)
    (h_llr : Integrable (llr (impliedMeasure m S) m) (impliedMeasure m S))
    (h_log_m : Integrable (fun x ↦ Real.log (S x)) m)
    (h_log_S : Integrable (fun x ↦ Real.log (S x)) (impliedMeasure m S))
    (hS_ne_one : ¬ (S =ᵐ[m] fun _ ↦ 1)) :
    0 < specificRisk m S S := by
  have hS_nn : ∀ᵐ x ∂m, 0 ≤ S x := hS_pos.mono fun _ h ↦ h.le
  have hS_prob : IsProbabilityMeasure (impliedMeasure m S) :=
    isProbabilityMeasure_impliedMeasure m hS_nn (hS_price ▸ zero_lt_one)
  have h_pyth : specificRisk m S S =
      (InformationTheory.klDiv (impliedMeasure m S) m).toReal +
        (InformationTheory.klDiv m (impliedMeasure m S)).toReal := by
    have h := specificRisk_eq_klDiv_pythagorean m hS_nn hS_int (hS_price ▸ zero_lt_one)
      hS_pos hS_int hS_price h_llr h_log_m h_log_S
    rwa [InformationTheory.klDiv_self, ENNReal.toReal_zero, sub_zero] at h
  rw [h_pyth]
  by_contra! hle
  have h2 : (InformationTheory.klDiv m (impliedMeasure m S)).toReal = 0 := by
    linarith [ENNReal.toReal_nonneg (a := InformationTheory.klDiv (impliedMeasure m S) m),
      ENNReal.toReal_nonneg (a := InformationTheory.klDiv m (impliedMeasure m S))]
  have hm_ac : m ≪ impliedMeasure m S := by
    rw [impliedMeasure_def]
    refine withDensity_absolutelyContinuous'
      ((hS_int.aemeasurable.div_const _).ennreal_ofReal) ?_
    exact hS_pos.mono fun x hx ↦
      ENNReal.ofReal_ne_zero_iff.mpr (div_pos hx (hS_price ▸ zero_lt_one))
  have h_llr_mS_ae : llr m (impliedMeasure m S) =ᵐ[m] fun x ↦ -Real.log (S x) := by
    have h_llr_S : llr (impliedMeasure m S) m =ᵐ[m] fun x ↦ Real.log (S x) := by
      filter_upwards [rnDeriv_impliedMeasure m hS_int.aemeasurable, hS_pos] with x hx hx_pos
      simp only [llr_def, hx, hS_price, div_one, ENNReal.toReal_ofReal hx_pos.le]
    filter_upwards [neg_llr hm_ac, h_llr_S] with x hx1 hx2
    rw [Pi.neg_apply] at hx1; linarith
  have h_kl0 : InformationTheory.klDiv m (impliedMeasure m S) = 0 := by
    rw [← ENNReal.ofReal_toReal
      (InformationTheory.klDiv_ne_top hm_ac (h_log_m.neg.congr h_llr_mS_ae.symm)),
      h2, ENNReal.ofReal_zero]
  have h_eq_meas : m = impliedMeasure m S := InformationTheory.klDiv_eq_zero_iff.mp h_kl0
  have h_rn : (fun x ↦ ((impliedMeasure m S).rnDeriv m x).toReal) =ᵐ[m] S := by
    filter_upwards [likelihoodPayoff_impliedMeasure m hS_int.aemeasurable hS_nn] with x hx
    rwa [likelihoodPayoff_apply, hS_price, div_one] at hx
  have h_rn1 : (fun x ↦ ((impliedMeasure m S).rnDeriv m x).toReal) =ᵐ[m] fun _ ↦ 1 := by
    rw [← h_eq_meas]
    exact (Measure.rnDeriv_self m).mono fun x hx ↦ by simp [hx]
  exact hS_ne_one (h_rn.symm.trans h_rn1)

/-- Neutralizing portfolio risk along the `e`-geodesic: for `t > 0` (when
`portfolioRisk m S P ≤ 0`) or `t < 0` (when `0 ≤ portfolioRisk m S P`), adding
`-portfolioRisk m S P / specificRisk m S (eGeodesicProduct m S t)` units of
`eGeodesicProduct m S t` eliminates total portfolio risk and moves `impliedMeasure m P` along the
`m`-geodesic toward `eGeodesic m S t`. -/
theorem portfolioRisk_add_smul_eGeodesicProduct_eq_zero (m : Measure Ω)
    [IsProbabilityMeasure m] {P S : Ω → ℝ} {t : ℝ}
    (hP_int : Integrable P m) (hP_nn : ∀ᵐ x ∂m, 0 ≤ P x)
    (hS_pos : ∀ᵐ x ∂m, 0 < S x)
    (h_not_const : ¬ ∃ c : ℝ, (fun x ↦ Real.log (S x)) =ᵐ[m] fun _ ↦ c)
    (h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m))
    (ht : t ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m))
    (hSP_int : Integrable (fun x ↦ P x * Real.log (S x)) m)
    (h_sign : (0 < t ∧ portfolioRisk m S P ≤ 0) ∨ (t < 0 ∧ 0 ≤ portfolioRisk m S P)) :
    let α := -portfolioRisk m S P / specificRisk m S (eGeodesicProduct m S t)
    0 ≤ α ∧ portfolioRisk m S (fun x ↦ P x + α * eGeodesicProduct m S t x) = 0 ∧
      (0 < price m P →
        impliedMeasure m (fun x ↦ P x + α * eGeodesicProduct m S t x) =
          mGeodesic (impliedMeasure m P) (eGeodesic m S t) (α / (price m P + α))) := by
  set H := eGeodesicProduct m S t
  have h_exp : Integrable (fun x ↦ Real.exp (t * Real.log (S x))) m := interior_subset ht
  have h_rpow_ae : (fun x ↦ Real.exp (t * Real.log (S x))) =ᵐ[m] fun x ↦ (S x) ^ t :=
    hS_pos.mono fun x hx ↦ by dsimp only; rw [mul_comm, ← Real.rpow_def_of_pos hx t]
  have h_rpow_int : Integrable (fun x ↦ (S x) ^ t) m := h_exp.congr h_rpow_ae
  have hZ_pos : 0 < price m (fun y ↦ (S y) ^ t) :=
    price_pos m h_rpow_int (hS_pos.mono fun _ hy ↦ Real.rpow_pos_of_pos hy t)
  have hH_nn : ∀ᵐ x ∂m, 0 ≤ H x :=
    hS_pos.mono fun x hx ↦ div_nonneg (Real.rpow_pos_of_pos hx t).le hZ_pos.le
  have hH_int : Integrable H m := h_rpow_int.div_const _
  have hH_price : price m H = 1 := price_eGeodesicProduct m hS_pos h_rpow_int
  have hH_impl : impliedMeasure m H = eGeodesic m S t :=
    impliedMeasure_eGeodesicProduct m hS_pos h_rpow_int
  have h_log_e : Integrable (fun x ↦ Real.log (S x)) (eGeodesic m S t) :=
    (ProbabilityTheory.memLp_tilted_mul ht 1).integrable le_rfl
  have h_wd : eGeodesic m S t = m.withDensity (fun x ↦ ENNReal.ofReal (H x)) :=
    eGeodesic_eq_withDensity_rpow m hS_pos t
  have hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m := by
    have h_smul := (integrable_withDensity_iff_integrable_smul₀'
      hH_int.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp
      (h_wd ▸ h_log_e)
    refine h_smul.congr ?_
    filter_upwards [hH_nn] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
  have h_sr_eq : specificRisk m S H = distRisk m S (eGeodesic m S t) := by
    rw [specificRisk_def, hH_impl]
  have h_alpha_ne : 0 ≤ -portfolioRisk m S P / specificRisk m S H ∧
      specificRisk m S H ≠ 0 := by
    rcases h_sign with ⟨ht_pos, hP_le⟩ | ⟨ht_neg, hP_ge⟩
    · have h_pos : 0 < specificRisk m S H :=
        h_sr_eq ▸ distRisk_eGeodesic_pos_of_pos m h_not_const h0 ht ht_pos
      exact ⟨div_nonneg (neg_nonneg.mpr hP_le) h_pos.le, h_pos.ne'⟩
    · have h_neg : specificRisk m S H < 0 :=
        h_sr_eq ▸ distRisk_eGeodesic_neg_of_neg m h_not_const h0 ht ht_neg
      exact ⟨div_nonneg_of_nonpos (neg_nonpos.mpr hP_ge) h_neg.le, h_neg.ne⟩
  intro α
  rcases h_alpha_ne with ⟨hα, h_ne⟩
  refine ⟨hα, ?_, fun hP_pos ↦ ?_⟩
  · have h_nn : ∀ᵐ x ∂m, 0 ≤ α * H x := hH_nn.mono fun _ hx ↦ mul_nonneg hα hx
    rw [portfolioRisk_add m S hP_int (hH_int.const_mul α) hP_nn h_nn hSP_int
      (by simpa [mul_assoc] using hSH_int.const_mul α),
      portfolioRisk_smul m S hα H, portfolioRisk_def m S H, hH_price, one_mul,
      show α * specificRisk m S H = -portfolioRisk m S P from div_mul_cancel₀ _ h_ne,
      add_neg_cancel]
  · rw [← hH_impl]
    exact impliedMeasure_add_smul_eq_mGeodesic m hP_nn hH_nn hP_int hH_int hP_pos hH_price hα

/-- Neutralizing positive portfolio risk exposure (`0 ≤ portfolioRisk m S P`) using the
reciprocal risk product `reciprocalProduct m S` cancels total portfolio risk and moves
`impliedMeasure m P` along the `m`-geodesic toward `eGeodesic m S (-1)`. -/
theorem portfolioRisk_add_smul_reciprocalProduct_eq_zero (m : Measure Ω)
    [IsProbabilityMeasure m] {P S : Ω → ℝ}
    (hP_int : Integrable P m) (hS_inv_int : Integrable (fun y ↦ (S y)⁻¹) m)
    (hP_nn : ∀ᵐ x ∂m, 0 ≤ P x) (hS_pos : ∀ᵐ x ∂m, 0 < S x)
    (h_log_m : Integrable (fun x ↦ Real.log (S x)) m)
    (hSP_int : Integrable (fun x ↦ P x * Real.log (S x)) m)
    (hSbar_log_int : Integrable (fun x ↦ reciprocalProduct m S x * Real.log (S x)) m)
    (hS_not_const : ¬ ∃ c : ℝ, S =ᵐ[m] fun _ ↦ c)
    (hP_risk_ge : 0 ≤ portfolioRisk m S P) :
    let α := -portfolioRisk m S P / specificRisk m S (reciprocalProduct m S)
    0 ≤ α ∧ portfolioRisk m S (fun x ↦ P x + α * reciprocalProduct m S x) = 0 ∧
      (0 < price m P →
        impliedMeasure m (fun x ↦ P x + α * reciprocalProduct m S x) =
          mGeodesic (impliedMeasure m P) (eGeodesic m S (-1)) (α / (price m P + α))) := by
  set Sbar := reciprocalProduct m S
  set Z := price m (fun y ↦ (S y)⁻¹)
  have hZ_pos : 0 < Z := price_pos m hS_inv_int (hS_pos.mono fun _ h ↦ inv_pos.mpr h)
  have hSbar_pos : ∀ᵐ x ∂m, 0 < Sbar x :=
    hS_pos.mono fun _ hx ↦ reciprocalProduct_pos m hS_pos hS_inv_int hx
  have hSbar_nn : ∀ᵐ x ∂m, 0 ≤ Sbar x := hSbar_pos.mono fun _ h ↦ h.le
  have hSbar_int : Integrable Sbar m := hS_inv_int.div_const _
  have hSbar_price : price m Sbar = 1 := price_reciprocalProduct m hS_pos hS_inv_int
  have hSbar_ne_one : ¬ (Sbar =ᵐ[m] fun _ ↦ 1) := by
    intro h1
    apply hS_not_const
    refine ⟨Z⁻¹, ?_⟩
    filter_upwards [h1] with x hx1
    have hinv : (S x)⁻¹ = Z := (div_eq_one_iff_eq hZ_pos.ne').mp hx1
    rw [← inv_inv (S x), hinv]
  have hSbar_wd : impliedMeasure m Sbar = m.withDensity (fun x ↦ ENNReal.ofReal (Sbar x)) := by
    rw [impliedMeasure_def, hSbar_price]; simp only [div_one]
  have h_log_S_Sbar : Integrable (fun x ↦ Real.log (S x)) (impliedMeasure m Sbar) := by
    rw [hSbar_wd, integrable_withDensity_iff_integrable_smul₀'
      hSbar_int.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hSbar_log_int.congr ?_
    filter_upwards [hSbar_nn] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
  have h_log_Sbar_ae : (fun x ↦ Real.log (Sbar x)) =ᵐ[m] fun x ↦ -Real.log (S x) - Real.log Z := by
    filter_upwards [hS_pos] with x hx
    dsimp only [Sbar]
    rw [reciprocalProduct_apply, Real.log_div (inv_ne_zero hx.ne') hZ_pos.ne', Real.log_inv]
  have h_log_Sbar_m : Integrable (fun x ↦ Real.log (Sbar x)) m :=
    (h_log_m.neg.sub (integrable_const _)).congr h_log_Sbar_ae.symm
  have h_log_Sbar_Sbar : Integrable (fun x ↦ Real.log (Sbar x)) (impliedMeasure m Sbar) := by
    rw [hSbar_wd, integrable_withDensity_iff_integrable_smul₀'
      hSbar_int.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have h_prod_int : Integrable (fun x ↦ -(Sbar x * Real.log (S x)) - Real.log Z * Sbar x) m :=
      hSbar_log_int.neg.sub (hSbar_int.const_mul _)
    refine h_prod_int.congr ?_
    filter_upwards [hSbar_nn, h_log_Sbar_ae] with x hx hlog
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul, hlog]
    ring
  have h_llr_Sbar : Integrable (llr (impliedMeasure m Sbar) m) (impliedMeasure m Sbar) := by
    have h_llr_ae : llr (impliedMeasure m Sbar) m =ᵐ[m] fun x ↦ Real.log (Sbar x) := by
      filter_upwards [rnDeriv_impliedMeasure m hSbar_int.aemeasurable, hSbar_pos] with x hx hx_pos
      simp only [llr_def, hx, hSbar_price, div_one, ENNReal.toReal_ofReal hx_pos.le]
    exact h_log_Sbar_Sbar.congr (impliedMeasure_absolutelyContinuous m Sbar h_llr_ae.symm)
  have h_self_pos : 0 < specificRisk m Sbar Sbar :=
    specificRisk_self_pos m hSbar_int hSbar_pos hSbar_price h_llr_Sbar h_log_Sbar_m
      h_log_Sbar_Sbar hSbar_ne_one
  have h_sr_eq : specificRisk m Sbar Sbar = -specificRisk m S Sbar :=
    specificRisk_reciprocalProduct m hSbar_nn (hSbar_price ▸ zero_lt_one) hS_pos hS_inv_int
      h_log_m h_log_S_Sbar
  have h_sr_neg : specificRisk m S Sbar < 0 := by linarith
  intro α
  have hα : 0 ≤ α := div_nonneg_of_nonpos (neg_nonpos.mpr hP_risk_ge) h_sr_neg.le
  refine ⟨hα, ?_, fun hP_pos ↦ ?_⟩
  · have h_nn : ∀ᵐ x ∂m, 0 ≤ α * Sbar x := hSbar_nn.mono fun _ hx ↦ mul_nonneg hα hx
    rw [portfolioRisk_add m S hP_int (hSbar_int.const_mul α) hP_nn h_nn hSP_int
      (by simpa [mul_assoc] using hSbar_log_int.const_mul α),
      portfolioRisk_smul m S hα Sbar, portfolioRisk_def m S Sbar, hSbar_price, one_mul,
      show α * specificRisk m S Sbar = -portfolioRisk m S P from div_mul_cancel₀ _ h_sr_neg.ne,
      add_neg_cancel]
  · rw [← impliedMeasure_reciprocalProduct_eq_eGeodesic m hS_pos hS_inv_int]
    exact impliedMeasure_add_smul_eq_mGeodesic m hP_nn hSbar_nn hP_int hSbar_int hP_pos
      hSbar_price hα

/-- Selling `price m A` units of a unit-price pure hedge `H` matching the specific risk of `A`
(`specificRisk m S H = specificRisk m S A`) creates a risk-neutral hedged position `A - Price[A] H`
with zero price and zero risk exposure. -/
theorem hedged_position_risk_neutral (m : Measure Ω)
    {A H S : Ω → ℝ} (hA_nn : ∀ᵐ x ∂m, 0 ≤ A x) (hA_int : Integrable A m)
    (hH_nn : ∀ᵐ x ∂m, 0 ≤ H x) (hH_int : Integrable H m)
    (hH_price : price m H = 1)
    (hSA_int : Integrable (fun x ↦ A x * Real.log (S x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (h_risk : specificRisk m S H = specificRisk m S A) :
    price m (fun x ↦ A x - price m A * H x) = 0 ∧
      ∫ x, (A x - price m A * H x) * Real.log (S x) ∂m = 0 := by
  refine ⟨?_, ?_⟩
  · rw [price_apply, integral_sub hA_int (hH_int.const_mul (price m A)), integral_const_mul,
      ← price_apply, ← price_apply, hH_price, mul_one, sub_self]
  · have h_eq : (fun x ↦ (A x - price m A * H x) * Real.log (S x)) =
        fun x ↦ A x * Real.log (S x) - price m A * (H x * Real.log (S x)) := by
      ext x; ring
    rw [h_eq, integral_sub hSA_int (hSH_int.const_mul (price m A)), integral_const_mul]
    have hA_pr : ∫ x, A x * Real.log (S x) ∂m - price m A * ∫ x, Real.log (S x) ∂m =
        price m A * specificRisk m S A := by
      rw [← portfolioRisk_eq_integral_sub m S hA_int hA_nn, portfolioRisk_def]
    have hH_pr : ∫ x, H x * Real.log (S x) ∂m - ∫ x, Real.log (S x) ∂m =
        specificRisk m S H := by
      have h := portfolioRisk_eq_integral_sub m S hH_int hH_nn
      rw [portfolioRisk_def, hH_price, one_mul, one_mul] at h
      exact h.symm
    rw [h_risk] at hH_pr
    linear_combination hA_pr - price m A * hH_pr

end RiskRecycling

end Papers.arxiv_2206_08753

end
