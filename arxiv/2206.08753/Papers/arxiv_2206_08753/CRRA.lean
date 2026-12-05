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
public import Papers.arxiv_2206_08753.Duality
public import Papers.arxiv_2206_08753.Geometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# CRRA Utility, Explicit Constant-Risk-Aversion Optimality, and Geodesic Scaling

Formalization in Lean 4 under standard Lean axioms of the constant relative risk aversion (CRRA)
specialization of the pure investment problem in Andrei N. Soklakov, *Information Geometry of
Risks and Returns* (`arXiv:2206.08753v1`, 2022): the isoelastic utility family `crraUtility R`
with constant Arrow–Pratt relative risk aversion `R`, explicit optimality and `m`-a.e. uniqueness
of the CRRA payoff `F_R = f^(1/R) / Price[f^(1/R)]` (including `crraProduct`), payoff elasticity
`d ln F_R / d ln f = 1 / R`, logarithmic-utility optimality of likelihood products (`R = 1`), and
the characterization of the `e`-geodesic product `eGeodesicProduct m S t` as the unique CRRA
maximizer for relative risk aversion `R = 1 / t`, as well as arbitrary CRRA risk-aversion
scaling `eGeodesicProduct m (crraPayoff m f R) t = crraPayoff m f (R / t)`.

## Main declarations

- CRRA utility and Arrow–Pratt relative risk aversion: `crraUtility`, `crraUtility_def`,
  `crraUtility_apply`, `crraUtility_one`, `crraUtility_of_ne_one`, `crraUtility_at_one`,
  `tendsto_crraUtility_one`, `hasDerivAt_crraUtility`, `deriv_crraUtility`,
  `differentiableOn_crraUtility`, `hasDerivAt_deriv_crraUtility`, `deriv_deriv_crraUtility`,
  `strictAntiOn_deriv_crraUtility`, `strictConcaveOn_crraUtility`, `concaveOn_crraUtility`,
  `arrowPrattRRA_crraUtility`.
- CRRA optimal payoff and elasticity: `crraPayoff`, `crraPayoff_def`, `crraPayoff_apply`,
  `crraPayoff_pos`, `crraPayoff_pos_ae`, `price_crraPayoff`, `crraPayoff_eq_crraProduct`,
  `crraPayoff_eulerLagrange`, `crraPayoff_isMax_expectedUtility`,
  `crraPayoff_unique_expectedUtility`, `crraProduct_isMax_expectedUtility`,
  `crraProduct_unique_expectedUtility`, `payoffElasticity_crraPayoff_curve`,
  `payoffElasticity_crraPayoff`.
- Logarithmic utility (`R = 1`) and likelihood products: `crraPayoff_one`,
  `likelihood_isMax_expectedLogUtility`, `likelihood_unique_expectedLogUtility`,
  `likelihoodPayoff_isMax_expectedLogUtility`, `likelihoodPayoff_unique_expectedLogUtility`.
- `e`-geodesic products as CRRA-optimal portfolios: `eGeodesicProduct_eq_crraPayoff`,
  `eGeodesicProduct_isMax_expectedUtility`, `eGeodesicProduct_unique_expectedUtility`,
  `arrowPrattRRA_div_crraUtility_eGeodesic`, `eGeodesicProduct_crraPayoff_ae`,
  `eGeodesicProduct_crraPayoff_eq`, `eGeodesicProduct_crraPayoff_isMax_expectedUtility`,
  `eGeodesicProduct_crraPayoff_unique_expectedUtility`, `arrowPrattRRA_div_crraUtility_scaled`.

## Source correspondence

- `QS_Risk_and_Return_v18_SSRN.tex`:
  - Section 2: `crraUtility`, `arrowPrattRRA_crraUtility`,
    `crraPayoff_one`, `likelihood_isMax_expectedLogUtility`,
    `likelihood_unique_expectedLogUtility`, `likelihoodPayoff_isMax_expectedLogUtility`,
    `likelihoodPayoff_unique_expectedLogUtility`, `payoffElasticity_crraPayoff_curve`,
    `payoffElasticity_crraPayoff`.
  - Section 3: `crraPayoff`,
    `price_crraPayoff`, `crraPayoff_eq_crraProduct`, `crraPayoff_eulerLagrange`,
    `crraPayoff_isMax_expectedUtility`, `crraPayoff_unique_expectedUtility`,
    `crraProduct_isMax_expectedUtility`, `crraProduct_unique_expectedUtility`.
  - Appendix A.5:
    `eGeodesicProduct_eq_crraPayoff`, `eGeodesicProduct_isMax_expectedUtility`,
    `eGeodesicProduct_unique_expectedUtility`, `arrowPrattRRA_div_crraUtility_eGeodesic`,
    `eGeodesicProduct_crraPayoff_ae`, `eGeodesicProduct_crraPayoff_eq`,
    `eGeodesicProduct_crraPayoff_isMax_expectedUtility`,
    `eGeodesicProduct_crraPayoff_unique_expectedUtility`, `arrowPrattRRA_div_crraUtility_scaled`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2206_08753

/-! ### 1. Constant Relative Risk Aversion (CRRA) Utility -/

section CRRAUtility

/-- Isoelastic (CRRA) utility function with constant relative risk aversion `R`:
`Real.log y` for `R = 1` and `(y ^ (1 - R) - 1) / (1 - R)` for `R ≠ 1`. -/
noncomputable def crraUtility (R y : ℝ) : ℝ :=
  @ite ℝ (R = 1) (Classical.propDecidable _) (Real.log y) ((y ^ (1 - R) - 1) / (1 - R))

/-- Definitional unfolding of `crraUtility`. -/
theorem crraUtility_def (R : ℝ) :
    crraUtility R = fun y ↦
      @ite ℝ (R = 1) (Classical.propDecidable _) (Real.log y) ((y ^ (1 - R) - 1) / (1 - R)) := by
  rfl

/-- Pointwise evaluation formula for `crraUtility`. -/
@[simp, grind =]
theorem crraUtility_apply (R y : ℝ) :
    crraUtility R y =
      @ite ℝ (R = 1) (Classical.propDecidable _) (Real.log y) ((y ^ (1 - R) - 1) / (1 - R)) := by
  rfl

/-- At `R = 1`, `crraUtility 1` reduces to the logarithmic utility `Real.log`. -/
theorem crraUtility_one (y : ℝ) : crraUtility 1 y = Real.log y := by
  classical simp [crraUtility_apply]

/-- For `R ≠ 1`, `crraUtility R y = (y ^ (1 - R) - 1) / (1 - R)`. -/
theorem crraUtility_of_ne_one {R : ℝ} (hR : R ≠ 1) (y : ℝ) :
    crraUtility R y = (y ^ (1 - R) - 1) / (1 - R) := by
  classical simp [crraUtility_apply, hR]

/-- Normalization `crraUtility R 1 = 0` for every relative risk aversion `R : ℝ`. -/
theorem crraUtility_at_one (R : ℝ) : crraUtility R 1 = 0 := by
  by_cases hR : R = 1
  · classical simp [crraUtility_apply, hR]
  · classical simp [crraUtility_apply, hR]

/-- Continuity in the risk-aversion parameter at `R = 1`: `crraUtility R y → Real.log y` as
`R → 1` for every `y > 0`. -/
theorem tendsto_crraUtility_one {y : ℝ} (hy : 0 < y) :
    Tendsto (fun R ↦ crraUtility R y) (𝓝 1) (𝓝 (Real.log y)) := by
  rw [← crraUtility_one y]
  refine (continuousAt_iff_punctured_nhds (f := fun R ↦ crraUtility R y) (a := 1)).mpr ?_
  rw [crraUtility_one y]
  have hg : HasDerivAt (fun t : ℝ ↦ Real.exp (t * Real.log y)) (Real.log y) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log y) (1 * Real.log y) 0 :=
      (hasDerivAt_id 0).mul_const (Real.log y)
    simpa [Real.exp_zero] using h1.exp
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hg
  have hsub : Tendsto (fun R : ℝ ↦ 1 - R) (𝓝[≠] 1) (𝓝[≠] 0) := by
    have hcont : Continuous (fun R : ℝ ↦ 1 - R) := continuous_const.sub continuous_id
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using hcont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (1 : ℝ) ≤ 𝓝 1)
    · filter_upwards [eventually_mem_nhdsWithin] with R hR
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hR ⊢
      exact sub_ne_zero.mpr (Ne.symm hR)
  refine (hslope.comp hsub).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with R hR
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hR
  dsimp only [Function.comp_def]
  rw [crraUtility_of_ne_one hR, zero_add, zero_mul, Real.exp_zero, smul_eq_mul,
    ← div_eq_inv_mul, Real.rpow_def_of_pos hy, mul_comm (Real.log y)]

/-- Marginal CRRA utility: `HasDerivAt (crraUtility R) (y ^ (-R)) y` for all `R : ℝ` and `y > 0`. -/
theorem hasDerivAt_crraUtility (R : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (crraUtility R) (y ^ (-R)) y := by
  by_cases hR : R = 1
  · subst hR
    have h_eq : crraUtility 1 = Real.log := funext crraUtility_one
    rw [h_eq, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hy.ne'
  · have h_eq : crraUtility R = fun z ↦ (z ^ (1 - R) - 1) / (1 - R) :=
      funext (crraUtility_of_ne_one hR)
    have h1R : 1 - R ≠ 0 := sub_ne_zero.mpr (Ne.symm hR)
    rw [h_eq]
    have h_pow : HasDerivAt (fun z : ℝ ↦ z ^ (1 - R)) ((1 - R) * y ^ ((1 - R) - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy.ne')
    have h_div := (h_pow.sub_const 1).div_const (1 - R)
    convert h_div using 1
    rw [mul_div_cancel_left₀ _ h1R, sub_sub_cancel_left]

/-- First derivative formula `deriv (crraUtility R) y = y ^ (-R)` for all `R : ℝ` and `y > 0`. -/
theorem deriv_crraUtility (R : ℝ) {y : ℝ} (hy : 0 < y) :
    deriv (crraUtility R) y = y ^ (-R) :=
  (hasDerivAt_crraUtility R hy).deriv

/-- `crraUtility R` is differentiable on `(0, ∞)` for every `R : ℝ`. -/
theorem differentiableOn_crraUtility (R : ℝ) :
    DifferentiableOn ℝ (crraUtility R) (Set.Ioi 0) :=
  fun _ hy ↦ (hasDerivAt_crraUtility R hy).differentiableAt.differentiableWithinAt

/-- Second derivative `HasDerivAt (deriv (crraUtility R)) (-R * y ^ (-R - 1)) y` for `y > 0`. -/
theorem hasDerivAt_deriv_crraUtility (R : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (crraUtility R)) (-R * y ^ (-R - 1)) y := by
  have h_ev : deriv (crraUtility R) =ᶠ[𝓝 y] fun z ↦ z ^ (-R) :=
    (eventually_gt_nhds hy).mono fun _ hz ↦ deriv_crraUtility R hz
  exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).congr_of_eventuallyEq h_ev

/-- Second derivative formula `deriv (deriv (crraUtility R)) y = -R * y ^ (-R - 1)`
for `y > 0`. -/
theorem deriv_deriv_crraUtility (R : ℝ) {y : ℝ} (hy : 0 < y) :
    deriv (deriv (crraUtility R)) y = -R * y ^ (-R - 1) :=
  (hasDerivAt_deriv_crraUtility R hy).deriv

/-- For `R > 0`, marginal CRRA utility `deriv (crraUtility R)` is strictly decreasing on
`(0, ∞)`. -/
theorem strictAntiOn_deriv_crraUtility {R : ℝ} (hR : 0 < R) :
    StrictAntiOn (deriv (crraUtility R)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [deriv_crraUtility R hx, deriv_crraUtility R hy,
    Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx R) (Real.rpow_lt_rpow hx.le hxy hR)

/-- For `R > 0`, `crraUtility R` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_crraUtility {R : ℝ} (hR : 0 < R) :
    StrictConcaveOn ℝ (Set.Ioi 0) (crraUtility R) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ioi 0)
    (differentiableOn_crraUtility R).continuousOn fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  change deriv (deriv (crraUtility R)) x < 0
  rw [deriv_deriv_crraUtility R hx]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hR) (Real.rpow_pos_of_pos hx _)

/-- For `R ≥ 0`, `crraUtility R` is concave on `(0, ∞)`. -/
theorem concaveOn_crraUtility {R : ℝ} (hR : 0 ≤ R) :
    ConcaveOn ℝ (Set.Ioi 0) (crraUtility R) := by
  rcases hR.eq_or_lt with rfl | hpos
  · have h_eq : crraUtility 0 = fun y ↦ y - 1 := by
      ext y
      simp [crraUtility_apply]
    rw [h_eq]
    exact (concaveOn_id (convex_Ioi 0)).sub (convexOn_const 1 (convex_Ioi 0))
  · exact (strictConcaveOn_crraUtility hpos).concaveOn

/-- Constant Arrow–Pratt relative risk aversion: `arrowPrattRRA (crraUtility R) y = R` for every
`R : ℝ` and `y > 0`. -/
theorem arrowPrattRRA_crraUtility (R : ℝ) {y : ℝ} (hy : 0 < y) :
    arrowPrattRRA (crraUtility R) y = R := by
  rw [arrowPrattRRA_apply, deriv_deriv_crraUtility R hy, deriv_crraUtility R hy]
  have hpow : y * y ^ (-R - 1) = y ^ (-R) := by
    calc
      y * y ^ (-R - 1) = y ^ (1 : ℝ) * y ^ (-R - 1) := by rw [Real.rpow_one]
      _ = y ^ (1 + (-R - 1)) := (Real.rpow_add hy _ _).symm
      _ = y ^ (-R) := by ring_nf
  have hpos : y ^ (-R) ≠ 0 := (Real.rpow_pos_of_pos hy (-R)).ne'
  calc
    -y * (-R * y ^ (-R - 1)) / y ^ (-R) = R * (y * y ^ (-R - 1)) / y ^ (-R) := by ring
    _ = R * y ^ (-R) / y ^ (-R) := by rw [hpow]
    _ = R := mul_div_cancel_right₀ R hpos

end CRRAUtility

/-! ### 2. Explicit CRRA-Optimal Investment Products and Payoff Elasticity -/

section CRRAOptimality

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Normalized CRRA-optimal investment payoff `F_R(x) = f(x)^(1/R) / Price[f^(1/R)]`. -/
noncomputable def crraPayoff (m : Measure Ω) (f : Ω → ℝ) (R : ℝ) (x : Ω) : ℝ :=
  (f x) ^ (1 / R) / price m (fun y ↦ (f y) ^ (1 / R))

/-- Definitional unfolding of `crraPayoff`. -/
theorem crraPayoff_def (m : Measure Ω) (f : Ω → ℝ) (R : ℝ) :
    crraPayoff m f R = fun x ↦ (f x) ^ (1 / R) / price m (fun y ↦ (f y) ^ (1 / R)) := by
  rfl

/-- Pointwise evaluation formula for `crraPayoff`. -/
@[simp, grind =]
theorem crraPayoff_apply (m : Measure Ω) (f : Ω → ℝ) (R : ℝ) (x : Ω) :
    crraPayoff m f R x = (f x) ^ (1 / R) / price m (fun y ↦ (f y) ^ (1 / R)) := by
  rfl

/-- Pointwise strict positivity of `crraPayoff m f R x` whenever `0 < f x` and `f^(1/R)` is
`m`-integrable and `m`-a.e. positive. -/
theorem crraPayoff_pos (m : Measure Ω) [NeZero m] {f : Ω → ℝ} {R : ℝ}
    (hf_pos : ∀ᵐ y ∂m, 0 < f y) (h_int : Integrable (fun y ↦ (f y) ^ (1 / R)) m)
    {x : Ω} (hx : 0 < f x) :
    0 < crraPayoff m f R x := by
  rw [crraPayoff_apply]
  exact div_pos (Real.rpow_pos_of_pos hx (1 / R))
    (price_pos m h_int (hf_pos.mono fun _ hy ↦ Real.rpow_pos_of_pos hy (1 / R)))

/-- Almost-everywhere strict positivity of `crraPayoff m f R`. -/
theorem crraPayoff_pos_ae (m : Measure Ω) [NeZero m] {f : Ω → ℝ} {R : ℝ}
    (hf_pos : ∀ᵐ y ∂m, 0 < f y) (h_int : Integrable (fun y ↦ (f y) ^ (1 / R)) m) :
    ∀ᵐ x ∂m, 0 < crraPayoff m f R x :=
  hf_pos.mono fun _ hx ↦ crraPayoff_pos m hf_pos h_int hx

/-- Unit market price `price m (crraPayoff m f R) = 1`. -/
theorem price_crraPayoff (m : Measure Ω) [NeZero m] {f : Ω → ℝ} {R : ℝ}
    (hf_pos : ∀ᵐ y ∂m, 0 < f y) (h_int : Integrable (fun y ↦ (f y) ^ (1 / R)) m) :
    price m (crraPayoff m f R) = 1 := by
  have hZ : 0 < price m (fun y ↦ (f y) ^ (1 / R)) :=
    price_pos m h_int (hf_pos.mono fun _ hy ↦ Real.rpow_pos_of_pos hy (1 / R))
  simp only [price_apply, crraPayoff_apply, integral_div]
  exact div_self hZ.ne'

/-- For the parametric density ratio `f = p(σ + δ) / p(σ)`, `crraPayoff` coincides with
`crraProduct μ p σ R δ`. -/
theorem crraPayoff_eq_crraProduct (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ R δ : ℝ) :
    crraPayoff (marketMeasure μ p σ) (fun x ↦ p (σ + δ) x / p σ x) R =
      crraProduct μ p σ R δ := by
  rfl

private lemma crraPayoff_eulerLagrange_pointwise {s Z R : ℝ}
    (hs : 0 < s) (hZ : 0 < Z) (hR : R ≠ 0) :
    s * deriv (crraUtility R) (s ^ (1 / R) / Z) = Z ^ R := by
  have hpos : 0 < s ^ (1 / R) / Z := div_pos (Real.rpow_pos_of_pos hs (1 / R)) hZ
  have hmul : 1 / R * -R = -1 := by field_simp [hR]
  rw [deriv_crraUtility R hpos, Real.div_rpow (Real.rpow_pos_of_pos hs (1 / R)).le hZ.le,
    ← Real.rpow_mul hs.le, hmul, Real.rpow_neg_one, Real.rpow_neg hZ.le,
    div_inv_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

/-- Pure-investment Euler–Lagrange identity for `crraPayoff m f R`:
`f x * U_R'(F_R(x)) = (Price[f^(1/R)])^R` `m`-a.e. for every `R ≠ 0`. -/
theorem crraPayoff_eulerLagrange (m : Measure Ω) [NeZero m] {f : Ω → ℝ} {R : ℝ}
    (hR : R ≠ 0) (hf_pos : ∀ᵐ y ∂m, 0 < f y) (h_int : Integrable (fun y ↦ (f y) ^ (1 / R)) m) :
    ∀ᵐ x ∂m, f x * deriv (crraUtility R) (crraPayoff m f R x) =
      (price m (fun y ↦ (f y) ^ (1 / R))) ^ R := by
  have hZ : 0 < price m (fun y ↦ (f y) ^ (1 / R)) :=
    price_pos m h_int (hf_pos.mono fun _ hy ↦ Real.rpow_pos_of_pos hy (1 / R))
  filter_upwards [hf_pos] with x hx
  rw [crraPayoff_apply]
  exact crraPayoff_eulerLagrange_pointwise hx hZ hR

/-- Global optimality of `crraPayoff m f R` for CRRA utility `crraUtility R` (`R > 0`) among all
unit-price `m`-a.e. positive payoffs. -/
theorem crraPayoff_isMax_expectedUtility (m : Measure Ω) [NeZero m] {f F' : Ω → ℝ} {R : ℝ}
    (hR : 0 < R) (hf_pos : ∀ᵐ x ∂m, 0 < f x) (h_int : Integrable (fun y ↦ (f y) ^ (1 / R)) m)
    (hF'_pos : ∀ᵐ x ∂m, 0 < F' x) (hF'_price : price m F' = 1)
    (hUF_int : Integrable (fun x ↦ f x * crraUtility R (crraPayoff m f R x)) m)
    (hUF'_int : Integrable (fun x ↦ f x * crraUtility R (F' x)) m) :
    expectedUtility m f (crraUtility R) F' ≤
      expectedUtility m f (crraUtility R) (crraPayoff m f R) :=
  pureInvestment_isMax_of_eulerLagrange m (concaveOn_crraUtility hR.le)
    (differentiableOn_crraUtility R) (hf_pos.mono fun _ hx ↦ hx.le)
    (crraPayoff_pos_ae m hf_pos h_int) hF'_pos (price_crraPayoff m hf_pos h_int) hF'_price
    hUF_int hUF'_int (crraPayoff_eulerLagrange m hR.ne' hf_pos h_int)

/-- `m`-a.e. uniqueness of `crraPayoff m f R` as the expected-utility maximizer for `crraUtility R`
when `R > 0`. -/
theorem crraPayoff_unique_expectedUtility (m : Measure Ω) [NeZero m] {f F' : Ω → ℝ} {R : ℝ}
    (hR : 0 < R) (hf_pos : ∀ᵐ x ∂m, 0 < f x) (h_int : Integrable (fun y ↦ (f y) ^ (1 / R)) m)
    (hF'_pos : ∀ᵐ x ∂m, 0 < F' x) (hF'_price : price m F' = 1)
    (hUF_int : Integrable (fun x ↦ f x * crraUtility R (crraPayoff m f R x)) m)
    (hUF'_int : Integrable (fun x ↦ f x * crraUtility R (F' x)) m)
    (hle : expectedUtility m f (crraUtility R) (crraPayoff m f R) ≤
      expectedUtility m f (crraUtility R) F') :
    F' =ᵐ[m] crraPayoff m f R :=
  pureInvestment_unique_of_strictConcave m (strictConcaveOn_crraUtility hR)
    (differentiableOn_crraUtility R) hf_pos (crraPayoff_pos_ae m hf_pos h_int) hF'_pos
    (price_crraPayoff m hf_pos h_int) hF'_price hUF_int hUF'_int
    (crraPayoff_eulerLagrange m hR.ne' hf_pos h_int) hle

/-- Global CRRA optimality of `crraProduct μ p σ R δ` for the shifted-parameter belief
`f(x) = p(σ + δ, x) / p(σ, x)` under `marketMeasure μ p σ` (`R > 0`). -/
theorem crraProduct_isMax_expectedUtility (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ R δ : ℝ)
    [NeZero (marketMeasure μ p σ)] {F' : Ω → ℝ} (hR : 0 < R)
    (hf_pos : ∀ᵐ x ∂(marketMeasure μ p σ), 0 < p (σ + δ) x / p σ x)
    (h_int : Integrable (fun y ↦ (p (σ + δ) y / p σ y) ^ (1 / R)) (marketMeasure μ p σ))
    (hF'_pos : ∀ᵐ x ∂(marketMeasure μ p σ), 0 < F' x)
    (hF'_price : price (marketMeasure μ p σ) F' = 1)
    (hUF_int : Integrable (fun x ↦
      (p (σ + δ) x / p σ x) * crraUtility R (crraProduct μ p σ R δ x)) (marketMeasure μ p σ))
    (hUF'_int : Integrable (fun x ↦
      (p (σ + δ) x / p σ x) * crraUtility R (F' x)) (marketMeasure μ p σ)) :
    expectedUtility (marketMeasure μ p σ) (fun x ↦ p (σ + δ) x / p σ x) (crraUtility R) F' ≤
      expectedUtility (marketMeasure μ p σ) (fun x ↦ p (σ + δ) x / p σ x) (crraUtility R)
        (crraProduct μ p σ R δ) := by
  rw [← crraPayoff_eq_crraProduct] at hUF_int ⊢
  exact crraPayoff_isMax_expectedUtility (marketMeasure μ p σ) hR hf_pos h_int hF'_pos hF'_price
    hUF_int hUF'_int

/-- `marketMeasure μ p σ`-a.e. uniqueness of `crraProduct μ p σ R δ` as the CRRA expected-utility
maximizer (`R > 0`). -/
theorem crraProduct_unique_expectedUtility (μ : Measure Ω) (p : ℝ → Ω → ℝ) (σ R δ : ℝ)
    [NeZero (marketMeasure μ p σ)] {F' : Ω → ℝ} (hR : 0 < R)
    (hf_pos : ∀ᵐ x ∂(marketMeasure μ p σ), 0 < p (σ + δ) x / p σ x)
    (h_int : Integrable (fun y ↦ (p (σ + δ) y / p σ y) ^ (1 / R)) (marketMeasure μ p σ))
    (hF'_pos : ∀ᵐ x ∂(marketMeasure μ p σ), 0 < F' x)
    (hF'_price : price (marketMeasure μ p σ) F' = 1)
    (hUF_int : Integrable (fun x ↦
      (p (σ + δ) x / p σ x) * crraUtility R (crraProduct μ p σ R δ x)) (marketMeasure μ p σ))
    (hUF'_int : Integrable (fun x ↦
      (p (σ + δ) x / p σ x) * crraUtility R (F' x)) (marketMeasure μ p σ))
    (hle : expectedUtility (marketMeasure μ p σ) (fun x ↦ p (σ + δ) x / p σ x) (crraUtility R)
        (crraProduct μ p σ R δ) ≤
      expectedUtility (marketMeasure μ p σ) (fun x ↦ p (σ + δ) x / p σ x) (crraUtility R) F') :
    F' =ᵐ[marketMeasure μ p σ] crraProduct μ p σ R δ := by
  rw [← crraPayoff_eq_crraProduct] at hUF_int hle ⊢
  exact crraPayoff_unique_expectedUtility (marketMeasure μ p σ) hR hf_pos h_int hF'_pos hF'_price
    hUF_int hUF'_int hle

/-- Payoff elasticity `d ln Φ / d ln s = 1 / R` for the CRRA payoff curve `Φ(s) = s^(1/R) / Z`
at any `s₀ > 0`, `Z > 0`, `R ≠ 0`. -/
theorem payoffElasticity_crraPayoff_curve {s₀ Z R : ℝ}
    (hs₀ : 0 < s₀) (hZ : 0 < Z) (hR : R ≠ 0) :
    deriv (fun z ↦ Real.log ((Real.exp z) ^ (1 / R) / Z)) (Real.log s₀) = 1 / R := by
  have hΦ_pos : 0 < s₀ ^ (1 / R) / Z := div_pos (Real.rpow_pos_of_pos hs₀ (1 / R)) hZ
  have hΦ : HasDerivAt (fun s : ℝ ↦ s ^ (1 / R) / Z)
      ((1 / R) * s₀ ^ (1 / R - 1) / Z) s₀ :=
    (Real.hasDerivAt_rpow_const (Or.inl hs₀.ne')).div_const Z
  have hU'_diff : DifferentiableAt ℝ (deriv (crraUtility R)) (s₀ ^ (1 / R) / Z) :=
    (hasDerivAt_deriv_crraUtility R hΦ_pos).differentiableAt
  have hU'_ne : deriv (crraUtility R) (s₀ ^ (1 / R) / Z) ≠ 0 := by
    rw [deriv_crraUtility R hΦ_pos]
    exact (Real.rpow_pos_of_pos hΦ_pos (-R)).ne'
  have hU''_ne : deriv (deriv (crraUtility R)) (s₀ ^ (1 / R) / Z) ≠ 0 := by
    rw [deriv_deriv_crraUtility R hΦ_pos]
    exact mul_ne_zero (neg_ne_zero.mpr hR) (Real.rpow_pos_of_pos hΦ_pos _).ne'
  have hEL : ∀ᶠ s in 𝓝 s₀, deriv (crraUtility R) (s ^ (1 / R) / Z) = Z ^ R / s := by
    filter_upwards [eventually_gt_nhds hs₀] with s hs
    exact (eq_div_iff hs.ne').mpr (by
      rw [mul_comm]
      exact crraPayoff_eulerLagrange_pointwise hs hZ hR)
  have h_el := payoffElasticity_eq_inv_arrowPrattRRA hs₀ hΦ_pos hΦ hU'_diff hU'_ne hU''_ne hEL
  rw [arrowPrattRRA_crraUtility R hΦ_pos] at h_el
  rw [h_el, one_div]

/-- Spatial payoff elasticity `d ln F_R / d ln f = 1 / R` for `F_R = crraPayoff m f R` at any
point `x : ℝ` where `f(x) > 0`, `f` is differentiable, and `f'(x) ≠ 0`. -/
theorem payoffElasticity_crraPayoff (m : Measure ℝ) [NeZero m] {f : ℝ → ℝ} {R x : ℝ}
    (hR : R ≠ 0) (hf_pos : ∀ᵐ y ∂m, 0 < f y) (h_int : Integrable (fun y ↦ (f y) ^ (1 / R)) m)
    (hfx : 0 < f x) (hf_diff : DifferentiableAt ℝ f x) (hf'_ne : deriv f x ≠ 0) :
    deriv (fun y ↦ Real.log (crraPayoff m f R y)) x /
      deriv (fun y ↦ Real.log (f y)) x = 1 / R := by
  set Z := price m (fun y ↦ (f y) ^ (1 / R))
  have hZ : 0 < Z := price_pos m h_int (hf_pos.mono fun _ hy ↦ Real.rpow_pos_of_pos hy (1 / R))
  have hF_pos : 0 < crraPayoff m f R x := crraPayoff_pos m hf_pos h_int hfx
  have hF_diff : DifferentiableAt ℝ (crraPayoff m f R) x := by
    rw [crraPayoff_def]
    have hpow : HasDerivAt (fun y : ℝ ↦ (f y) ^ (1 / R))
        ((1 / R) * (f x) ^ (1 / R - 1) * deriv f x) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hfx.ne')).comp x hf_diff.hasDerivAt
    exact (hpow.div_const Z).differentiableAt
  have hU'_diff : DifferentiableAt ℝ (deriv (crraUtility R)) (crraPayoff m f R x) :=
    (hasDerivAt_deriv_crraUtility R hF_pos).differentiableAt
  have hU'_ne : deriv (crraUtility R) (crraPayoff m f R x) ≠ 0 := by
    rw [deriv_crraUtility R hF_pos]
    exact (Real.rpow_pos_of_pos hF_pos (-R)).ne'
  have hU''_ne : deriv (deriv (crraUtility R)) (crraPayoff m f R x) ≠ 0 := by
    rw [deriv_deriv_crraUtility R hF_pos]
    exact mul_ne_zero (neg_ne_zero.mpr hR) (Real.rpow_pos_of_pos hF_pos _).ne'
  have hEL : ∀ᶠ y in 𝓝 x, f y * deriv (crraUtility R) (crraPayoff m f R y) = Z ^ R := by
    filter_upwards [hf_diff.continuousAt.eventually (Ioi_mem_nhds hfx)] with y hy
    rw [crraPayoff_apply]
    exact crraPayoff_eulerLagrange_pointwise hy hZ hR
  have h_el := payoffElasticity_spatial_eq_inv_arrowPrattRRA hfx hF_pos hf_diff hF_diff hf'_ne
    hU'_diff hU'_ne hU''_ne hEL
  rw [arrowPrattRRA_crraUtility R hF_pos] at h_el
  rw [h_el, one_div]

end CRRAOptimality

/-! ### 3. Logarithmic Utility (`R = 1`): Likelihood Products Maximize Expected Log-Returns -/

section LogarithmicUtility

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For unit-price likelihood `f` and `R = 1`, `crraPayoff m f 1` equals `f` pointwise. -/
theorem crraPayoff_one (m : Measure Ω) {f : Ω → ℝ} (hf_price : price m f = 1) (x : Ω) :
    crraPayoff m f 1 x = f x := by
  simp only [crraPayoff_apply, div_one, Real.rpow_one, hf_price]

/-- Likelihood product optimality under logarithmic utility (`U = Real.log`): any unit-price
`m`-a.e. positive likelihood `f` maximizes expected log-return `∫ x, f x * log (F' x) dm` among
all unit-price `m`-a.e. positive payoffs `F'`. -/
theorem likelihood_isMax_expectedLogUtility (m : Measure Ω) {f F' : Ω → ℝ}
    (hf_pos : ∀ᵐ x ∂m, 0 < f x) (hf_price : price m f = 1)
    (hF'_pos : ∀ᵐ x ∂m, 0 < F' x) (hF'_price : price m F' = 1)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) m)
    (hF'_log : Integrable (fun x ↦ f x * Real.log (F' x)) m) :
    expectedUtility m f Real.log F' ≤ expectedUtility m f Real.log f := by
  have : NeZero m := ⟨fun hm ↦ by simp [price_apply, hm] at hf_price⟩
  have hf_int : Integrable (fun y ↦ (f y) ^ (1 / (1 : ℝ))) m := by
    simpa only [div_one, Real.rpow_one] using integrable_of_integral_eq_one hf_price
  have hU : crraUtility 1 = Real.log := funext crraUtility_one
  have hF : crraPayoff m f 1 = f := funext (crraPayoff_one m hf_price)
  have hmax := crraPayoff_isMax_expectedUtility m zero_lt_one hf_pos hf_int hF'_pos hF'_price
    (by simpa only [hU, hF] using hf_log) (by simpa only [hU] using hF'_log)
  simpa only [hU, hF] using hmax

/-- `m`-a.e. uniqueness of the likelihood product `f` as expected log-return maximizer among
unit-price `m`-a.e. positive payoffs. -/
theorem likelihood_unique_expectedLogUtility (m : Measure Ω) {f F' : Ω → ℝ}
    (hf_pos : ∀ᵐ x ∂m, 0 < f x) (hf_price : price m f = 1)
    (hF'_pos : ∀ᵐ x ∂m, 0 < F' x) (hF'_price : price m F' = 1)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) m)
    (hF'_log : Integrable (fun x ↦ f x * Real.log (F' x)) m)
    (hle : expectedUtility m f Real.log f ≤ expectedUtility m f Real.log F') :
    F' =ᵐ[m] f := by
  have : NeZero m := ⟨fun hm ↦ by simp [price_apply, hm] at hf_price⟩
  have hf_int : Integrable (fun y ↦ (f y) ^ (1 / (1 : ℝ))) m := by
    simpa only [div_one, Real.rpow_one] using integrable_of_integral_eq_one hf_price
  have hU : crraUtility 1 = Real.log := funext crraUtility_one
  have hF : crraPayoff m f 1 = f := funext (crraPayoff_one m hf_price)
  have huniq := crraPayoff_unique_expectedUtility m zero_lt_one hf_pos hf_int hF'_pos hF'_price
    (by simpa only [hU, hF] using hf_log) (by simpa only [hU] using hF'_log)
    (by simpa only [hU, hF] using hle)
  simpa only [hF] using huniq

/-- For any probability belief `b ≪ m` with `m`-a.e. positive Radon–Nikodym density, the
likelihood product `likelihoodPayoff m b` maximizes `b`-expected log-return `∫ x, log (F' x) ∂b`
among all unit-price `m`-a.e. positive payoffs `F'`. -/
theorem likelihoodPayoff_isMax_expectedLogUtility (m b : Measure Ω) [SigmaFinite m]
    [IsProbabilityMeasure b] (hbm : b ≪ m) {F' : Ω → ℝ}
    (hf_pos : ∀ᵐ x ∂m, 0 < likelihoodPayoff m b x)
    (hF'_pos : ∀ᵐ x ∂m, 0 < F' x) (hF'_price : price m F' = 1)
    (hf_log : Integrable (fun x ↦ likelihoodPayoff m b x * Real.log (likelihoodPayoff m b x)) m)
    (hF'_log : Integrable (fun x ↦ likelihoodPayoff m b x * Real.log (F' x)) m) :
    ∫ x, Real.log (F' x) ∂b ≤ ∫ x, Real.log (likelihoodPayoff m b x) ∂b := by
  rw [← expectedUtility_likelihoodPayoff m b hbm Real.log F',
    ← expectedUtility_likelihoodPayoff m b hbm Real.log (likelihoodPayoff m b)]
  exact likelihood_isMax_expectedLogUtility m hf_pos (price_likelihoodPayoff m b hbm)
    hF'_pos hF'_price hf_log hF'_log

/-- `m`-a.e. uniqueness of `likelihoodPayoff m b` as the `b`-expected log-return maximizer among
unit-price `m`-a.e. positive payoffs. -/
theorem likelihoodPayoff_unique_expectedLogUtility (m b : Measure Ω) [SigmaFinite m]
    [IsProbabilityMeasure b] (hbm : b ≪ m) {F' : Ω → ℝ}
    (hf_pos : ∀ᵐ x ∂m, 0 < likelihoodPayoff m b x)
    (hF'_pos : ∀ᵐ x ∂m, 0 < F' x) (hF'_price : price m F' = 1)
    (hf_log : Integrable (fun x ↦ likelihoodPayoff m b x * Real.log (likelihoodPayoff m b x)) m)
    (hF'_log : Integrable (fun x ↦ likelihoodPayoff m b x * Real.log (F' x)) m)
    (hle : ∫ x, Real.log (likelihoodPayoff m b x) ∂b ≤ ∫ x, Real.log (F' x) ∂b) :
    F' =ᵐ[m] likelihoodPayoff m b := by
  rw [← expectedUtility_likelihoodPayoff m b hbm Real.log F',
    ← expectedUtility_likelihoodPayoff m b hbm Real.log (likelihoodPayoff m b)] at hle
  exact likelihood_unique_expectedLogUtility m hf_pos (price_likelihoodPayoff m b hbm)
    hF'_pos hF'_price hf_log hF'_log hle

end LogarithmicUtility

/-! ### 4. `e`-Geodesic Products as CRRA-Optimal Portfolios (`R = 1 / t`) -/

section EGeodesicCRRA

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Pointwise identification `eGeodesicProduct m S t = crraPayoff m S (1 / t)`: moving along the
`e`-geodesic with parameter `t` corresponds to CRRA risk aversion `R = 1 / t`. -/
theorem eGeodesicProduct_eq_crraPayoff (m : Measure Ω) (S : Ω → ℝ) (t : ℝ) :
    eGeodesicProduct m S t = crraPayoff m S (1 / t) := by
  ext x
  simp only [eGeodesicProduct_apply, crraPayoff_apply, one_div_one_div]

/-- For `t > 0`, `eGeodesicProduct m S t` globally maximizes CRRA expected utility with relative
risk aversion `R = 1 / t` under belief likelihood `S`. -/
theorem eGeodesicProduct_isMax_expectedUtility (m : Measure Ω) [NeZero m] {S F' : Ω → ℝ} {t : ℝ}
    (ht : 0 < t) (hS_pos : ∀ᵐ x ∂m, 0 < S x) (h_int : Integrable (fun y ↦ (S y) ^ t) m)
    (hF'_pos : ∀ᵐ x ∂m, 0 < F' x) (hF'_price : price m F' = 1)
    (hUS_int : Integrable (fun x ↦ S x * crraUtility (1 / t) (eGeodesicProduct m S t x)) m)
    (hUF'_int : Integrable (fun x ↦ S x * crraUtility (1 / t) (F' x)) m) :
    expectedUtility m S (crraUtility (1 / t)) F' ≤
      expectedUtility m S (crraUtility (1 / t)) (eGeodesicProduct m S t) := by
  have h_eq := eGeodesicProduct_eq_crraPayoff m S t
  rw [h_eq] at hUS_int ⊢
  exact crraPayoff_isMax_expectedUtility m (one_div_pos.mpr ht) hS_pos
    (by simpa only [one_div_one_div] using h_int) hF'_pos hF'_price hUS_int hUF'_int

/-- `m`-a.e. uniqueness of `eGeodesicProduct m S t` as the CRRA expected-utility maximizer for
belief likelihood `S` and relative risk aversion `R = 1 / t` (`t > 0`). -/
theorem eGeodesicProduct_unique_expectedUtility (m : Measure Ω) [NeZero m] {S F' : Ω → ℝ} {t : ℝ}
    (ht : 0 < t) (hS_pos : ∀ᵐ x ∂m, 0 < S x) (h_int : Integrable (fun y ↦ (S y) ^ t) m)
    (hF'_pos : ∀ᵐ x ∂m, 0 < F' x) (hF'_price : price m F' = 1)
    (hUS_int : Integrable (fun x ↦ S x * crraUtility (1 / t) (eGeodesicProduct m S t x)) m)
    (hUF'_int : Integrable (fun x ↦ S x * crraUtility (1 / t) (F' x)) m)
    (hle : expectedUtility m S (crraUtility (1 / t)) (eGeodesicProduct m S t) ≤
      expectedUtility m S (crraUtility (1 / t)) F') :
    F' =ᵐ[m] eGeodesicProduct m S t := by
  have h_eq := eGeodesicProduct_eq_crraPayoff m S t
  rw [h_eq] at hUS_int hle ⊢
  exact crraPayoff_unique_expectedUtility m (one_div_pos.mpr ht) hS_pos
    (by simpa only [one_div_one_div] using h_int) hF'_pos hF'_price hUS_int hUF'_int hle

/-- Constant risk-aversion scaling along the `e`-geodesic: the ratio of relative risk aversions
between the logarithmic benchmark (`R = 1`, optimal product `S`) and `crraUtility (1 / t)`
(optimal product `eGeodesicProduct m S t`) equals `t`. -/
theorem arrowPrattRRA_div_crraUtility_eGeodesic {t y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    arrowPrattRRA (crraUtility 1) y₁ / arrowPrattRRA (crraUtility (1 / t)) y₂ = t := by
  rw [arrowPrattRRA_crraUtility 1 hy₁, arrowPrattRRA_crraUtility (1 / t) hy₂, one_div_one_div]

/-- General CRRA `e`-geodesic scaling (`m`-a.e. form): moving along the `e`-geodesic anchored at
`crraPayoff m f R` with parameter `t` equals `crraPayoff m f (R / t)` `m`-a.e. for all
`R t : ℝ`. -/
theorem eGeodesicProduct_crraPayoff_ae (m : Measure Ω) [NeZero m] {f : Ω → ℝ} {R t : ℝ}
    (hf_pos : ∀ᵐ x ∂m, 0 < f x)
    (h_intR : Integrable (fun y ↦ (f y) ^ (1 / R)) m) :
    eGeodesicProduct m (crraPayoff m f R) t =ᵐ[m] crraPayoff m f (R / t) := by
  set Z := price m (fun y ↦ (f y) ^ (1 / R))
  have hZ_def : Z = price m (fun y ↦ (f y) ^ (1 / R)) := rfl
  have hZ_pos : 0 < Z := price_pos m h_intR (hf_pos.mono fun _ hy ↦ Real.rpow_pos_of_pos hy (1 / R))
  have hZt_pos : 0 < Z ^ t := Real.rpow_pos_of_pos hZ_pos t
  have h_ae : (fun y ↦ (crraPayoff m f R y) ^ t) =ᵐ[m] fun y ↦ (f y) ^ (t / R) / Z ^ t := by
    filter_upwards [hf_pos] with y hy
    have hpow_nn : 0 ≤ (f y) ^ (1 / R) := (Real.rpow_pos_of_pos hy (1 / R)).le
    rw [crraPayoff_apply, Real.div_rpow hpow_nn hZ_pos.le, ← Real.rpow_mul hy.le,
      one_div_mul_eq_div]
  have h_price_eq : price m (fun y ↦ (crraPayoff m f R y) ^ t) =
      price m (fun y ↦ (f y) ^ (t / R)) / Z ^ t := by
    rw [price_apply, integral_congr_ae h_ae, integral_div, price_apply]
  have h_exp_eq : 1 / (R / t) = t / R := one_div_div R t
  filter_upwards [hf_pos] with x hx
  have hpow_nn : 0 ≤ (f x) ^ (1 / R) := (Real.rpow_pos_of_pos hx (1 / R)).le
  rw [eGeodesicProduct_apply, h_price_eq, crraPayoff_apply, crraPayoff_apply, h_exp_eq, ← hZ_def,
    Real.div_rpow hpow_nn hZ_pos.le, ← Real.rpow_mul hx.le, one_div_mul_eq_div,
    div_div_div_cancel_right₀ hZt_pos.ne']

/-- General CRRA `e`-geodesic scaling (pointwise form): when `0 ≤ f x` everywhere (in particular
for any nonnegative likelihood), `eGeodesicProduct m (crraPayoff m f R) t = crraPayoff m f (R / t)`
for all `R t : ℝ`. -/
theorem eGeodesicProduct_crraPayoff_eq (m : Measure Ω) [NeZero m] {f : Ω → ℝ} {R t : ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_pos : ∀ᵐ x ∂m, 0 < f x)
    (h_intR : Integrable (fun y ↦ (f y) ^ (1 / R)) m) :
    eGeodesicProduct m (crraPayoff m f R) t = crraPayoff m f (R / t) := by
  set Z := price m (fun y ↦ (f y) ^ (1 / R))
  have hZ_def : Z = price m (fun y ↦ (f y) ^ (1 / R)) := rfl
  have hZ_pos : 0 < Z := price_pos m h_intR (hf_pos.mono fun _ hy ↦ Real.rpow_pos_of_pos hy (1 / R))
  have hZt_pos : 0 < Z ^ t := Real.rpow_pos_of_pos hZ_pos t
  have h_ae : (fun y ↦ (crraPayoff m f R y) ^ t) =ᵐ[m] fun y ↦ (f y) ^ (t / R) / Z ^ t := by
    filter_upwards [hf_pos] with y hy
    have hpow_nn : 0 ≤ (f y) ^ (1 / R) := (Real.rpow_pos_of_pos hy (1 / R)).le
    rw [crraPayoff_apply, Real.div_rpow hpow_nn hZ_pos.le, ← Real.rpow_mul hy.le,
      one_div_mul_eq_div]
  have h_price_eq : price m (fun y ↦ (crraPayoff m f R y) ^ t) =
      price m (fun y ↦ (f y) ^ (t / R)) / Z ^ t := by
    rw [price_apply, integral_congr_ae h_ae, integral_div, price_apply]
  have h_exp_eq : 1 / (R / t) = t / R := one_div_div R t
  ext x
  have hpow_nn : 0 ≤ (f x) ^ (1 / R) := Real.rpow_nonneg (hf_nonneg x) (1 / R)
  rw [eGeodesicProduct_apply, h_price_eq, crraPayoff_apply, crraPayoff_apply, h_exp_eq, ← hZ_def,
    Real.div_rpow hpow_nn hZ_pos.le, ← Real.rpow_mul (hf_nonneg x), one_div_mul_eq_div,
    div_div_div_cancel_right₀ hZt_pos.ne']

/-- For `R > 0` and `t > 0`, `eGeodesicProduct m (crraPayoff m f R) t` globally maximizes CRRA
expected utility with scaled relative risk aversion `R / t` under belief likelihood `f`. -/
theorem eGeodesicProduct_crraPayoff_isMax_expectedUtility (m : Measure Ω) [NeZero m]
    {f F' : Ω → ℝ} {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hf_pos : ∀ᵐ x ∂m, 0 < f x)
    (h_intR : Integrable (fun y ↦ (f y) ^ (1 / R)) m)
    (h_intRt : Integrable (fun y ↦ (f y) ^ (t / R)) m)
    (hF'_pos : ∀ᵐ x ∂m, 0 < F' x) (hF'_price : price m F' = 1)
    (hUF_int : Integrable (fun x ↦
      f x * crraUtility (R / t) (eGeodesicProduct m (crraPayoff m f R) t x)) m)
    (hUF'_int : Integrable (fun x ↦ f x * crraUtility (R / t) (F' x)) m) :
    expectedUtility m f (crraUtility (R / t)) F' ≤
      expectedUtility m f (crraUtility (R / t)) (eGeodesicProduct m (crraPayoff m f R) t) := by
  have h_ae := eGeodesicProduct_crraPayoff_ae m (t := t) hf_pos h_intR
  have h_eq : expectedUtility m f (crraUtility (R / t)) (eGeodesicProduct m (crraPayoff m f R) t) =
      expectedUtility m f (crraUtility (R / t)) (crraPayoff m f (R / t)) :=
    integral_congr_ae (h_ae.mono fun x hx ↦ congrArg (fun y ↦ f x * crraUtility (R / t) y) hx)
  have hUF_int' : Integrable (fun x ↦ f x * crraUtility (R / t) (crraPayoff m f (R / t) x)) m :=
    hUF_int.congr (h_ae.mono fun x hx ↦ congrArg (fun y ↦ f x * crraUtility (R / t) y) hx)
  rw [h_eq]
  exact crraPayoff_isMax_expectedUtility m (div_pos hR ht) hf_pos
    (by simpa only [one_div_div R t] using h_intRt) hF'_pos hF'_price hUF_int' hUF'_int

/-- `m`-a.e. uniqueness of `eGeodesicProduct m (crraPayoff m f R) t` as the CRRA expected-utility
maximizer for belief likelihood `f` and scaled relative risk aversion `R / t` (`R > 0`, `t > 0`). -/
theorem eGeodesicProduct_crraPayoff_unique_expectedUtility (m : Measure Ω) [NeZero m]
    {f F' : Ω → ℝ} {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hf_pos : ∀ᵐ x ∂m, 0 < f x)
    (h_intR : Integrable (fun y ↦ (f y) ^ (1 / R)) m)
    (h_intRt : Integrable (fun y ↦ (f y) ^ (t / R)) m)
    (hF'_pos : ∀ᵐ x ∂m, 0 < F' x) (hF'_price : price m F' = 1)
    (hUF_int : Integrable (fun x ↦
      f x * crraUtility (R / t) (eGeodesicProduct m (crraPayoff m f R) t x)) m)
    (hUF'_int : Integrable (fun x ↦ f x * crraUtility (R / t) (F' x)) m)
    (hle : expectedUtility m f (crraUtility (R / t)) (eGeodesicProduct m (crraPayoff m f R) t) ≤
      expectedUtility m f (crraUtility (R / t)) F') :
    F' =ᵐ[m] eGeodesicProduct m (crraPayoff m f R) t := by
  have h_ae := eGeodesicProduct_crraPayoff_ae m (t := t) hf_pos h_intR
  have h_eq : expectedUtility m f (crraUtility (R / t)) (eGeodesicProduct m (crraPayoff m f R) t) =
      expectedUtility m f (crraUtility (R / t)) (crraPayoff m f (R / t)) :=
    integral_congr_ae (h_ae.mono fun x hx ↦ congrArg (fun y ↦ f x * crraUtility (R / t) y) hx)
  have hUF_int' : Integrable (fun x ↦ f x * crraUtility (R / t) (crraPayoff m f (R / t) x)) m :=
    hUF_int.congr (h_ae.mono fun x hx ↦ congrArg (fun y ↦ f x * crraUtility (R / t) y) hx)
  rw [h_eq] at hle
  have huniq := crraPayoff_unique_expectedUtility m (div_pos hR ht) hf_pos
    (by simpa only [one_div_div R t] using h_intRt) hF'_pos hF'_price hUF_int' hUF'_int hle
  exact huniq.trans h_ae.symm

/-- General CRRA risk-aversion scaling along the `e`-geodesic: for any `R ≠ 0` and `t ≠ 0`,
`arrowPrattRRA (crraUtility R) y₁ / arrowPrattRRA (crraUtility (R / t)) y₂ = t`. -/
theorem arrowPrattRRA_div_crraUtility_scaled {R t y₁ y₂ : ℝ} (hR : R ≠ 0) (ht : t ≠ 0)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    arrowPrattRRA (crraUtility R) y₁ / arrowPrattRRA (crraUtility (R / t)) y₂ = t := by
  rw [arrowPrattRRA_crraUtility R hy₁, arrowPrattRRA_crraUtility (R / t) hy₂]
  field_simp [hR, ht]

end EGeodesicCRRA

end Papers.arxiv_2206_08753
