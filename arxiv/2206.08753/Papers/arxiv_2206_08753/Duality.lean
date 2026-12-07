module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei N. Soklakov, "Information Geometry
   of Risks and Returns", arXiv:2206.08753 (v3), https://arxiv.org/abs/2206.08753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08753.Basic
public import Papers.arxiv_2206_08753.VariationalCore
public import Papers.arxiv_2206_08753.Geometry
public import Papers.arxiv_2206_08753.Hedging

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Pure Investment and Hedge–Investment Duality

Formalization in Lean 4 under standard Lean axioms of Sections 2, 5.3, and Appendices A.5, A.8.2,
and A.8.4 of Andrei N. Soklakov, *Information Geometry of Risks and Returns* (`arXiv:2206.08753v3`,
2022): pure investment expected-utility maximization, payoff elasticity, relative payoff
elasticity, risk-aversion scaling along the `e`-geodesic, and bidirectional hedge–investment
duality.

## Main declarations

- Pure investment optimization, payoff elasticity, and `e`-geodesic risk-aversion scaling:
  `expectedUtility`, `expectedUtility_def`, `expectedUtility_apply`,
  `expectedUtility_likelihoodPayoff`, `pureInvestmentMap`, `pureInvestmentMap_def`,
  `pureInvestmentMap_apply`, `pureInvestment_eq_pureInvestmentMap`,
  `strictMonoOn_pureInvestmentMap`, `pureInvestment_isMax_of_eulerLagrange`,
  `pureInvestment_unique_of_strictConcave`, `exists_lagrangeMultiplier_pureInvestment`,
  `payoffElasticity_eq_inv_arrowPrattRRA`, `payoffElasticity_spatial_eq_inv_arrowPrattRRA`,
  `relativePayoffElasticity_eq_div_arrowPrattRRA`, `arrowPrattRRA_div_eq_of_eGeodesicProduct`.
- Hedge–investment duality: `dualDiv`, `dualDiv_def`, `dualDiv_apply`, `dualDiv_one`,
  `strictConvexOn_dualDiv`, `convexOn_dualDiv`, `differentiableOn_dualDiv`, `deriv_dualDiv`,
  `dualPureHedge_eq_invFunOn`, `dualRiskProduct`, `dualRiskProduct_def`, `dualRiskProduct_apply`,
  `dualRiskProduct_pos`, `price_dualRiskProduct`, `log_dualRiskProduct`,
  `dualPureHedge_eq_pureInvestmentMap`, `investment_to_pureHedge_eulerLagrange`,
  `investment_to_pureHedge_isMin`, `investment_to_pureHedge_unique`,
  `investment_to_pureHedge_fDiv_isMin`, `investment_to_pureHedge_fDiv_unique`,
  `pureHedge_to_investment_unique`, `investment_eq_pureHedge_of_isMin`.

## Source correspondence

- `QS_Risk_and_Return_v18_SSRN.tex`:
  - Section 2, Appendix A.5, and Appendix A.8.2: `expectedUtility`, `pureInvestmentMap`,
    `pureInvestment_isMax_of_eulerLagrange`, `pureInvestment_unique_of_strictConcave`,
    `exists_lagrangeMultiplier_pureInvestment`, `payoffElasticity_eq_inv_arrowPrattRRA`,
    `payoffElasticity_spatial_eq_inv_arrowPrattRRA`,
    `relativePayoffElasticity_eq_div_arrowPrattRRA`, `arrowPrattRRA_div_eq_of_eGeodesicProduct`.
  - Section 5.3 and
    Appendix A.8.4: `dualDiv`,
    `dualPureHedge_eq_invFunOn`, `dualRiskProduct`, `dualPureHedge_eq_pureInvestmentMap`,
    `investment_to_pureHedge_eulerLagrange`, `investment_to_pureHedge_isMin`,
    `investment_to_pureHedge_unique`, `investment_to_pureHedge_fDiv_isMin`,
    `investment_to_pureHedge_fDiv_unique`, `pureHedge_to_investment_unique`,
    `investment_eq_pureHedge_of_isMin`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2206_08753

section Helpers

private lemma strictConcaveOn_const_mul {U : ℝ → ℝ} {D : Set ℝ}
    (hU : StrictConcaveOn ℝ D U) {c : ℝ} (hc : 0 < c) :
    StrictConcaveOn ℝ D (fun y ↦ c * U y) :=
  ⟨hU.1, fun x hx y hy hxy a b ha hb hab ↦ by
    simpa [smul_eq_mul, mul_add, mul_left_comm, mul_comm] using
      mul_lt_mul_of_pos_left (hU.2 hx hy hxy ha hb hab) hc⟩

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

private lemma strictAntiOn_invFunOn {f : ℝ → ℝ} {D : Set ℝ} (hf : StrictAntiOn f D) :
    StrictAntiOn (Function.invFunOn f D) (f '' D) := by
  intro b₁ hb₁ b₂ hb₂ hb
  by_contra! hle
  have hle_f := hf.antitoneOn (Function.invFunOn_mem hb₁) (Function.invFunOn_mem hb₂) hle
  rw [Function.invFunOn_eq hb₁, Function.invFunOn_eq hb₂] at hle_f
  exact not_lt_of_ge hle_f hb

end Helpers

/-! ### 1. Pure Investment Products and Payoff Elasticity -/

section PureInvestment

/-- Classic optimal investment payoff profile `F(f) = (U')⁻¹(lam₀ / f)` on `(0, ∞)`. -/
noncomputable def pureInvestmentMap (U : ℝ → ℝ) (lam₀ f : ℝ) : ℝ :=
  Function.invFunOn (deriv U) (Set.Ioi 0) (lam₀ / f)

/-- Definitional unfolding of `pureInvestmentMap`. -/
theorem pureInvestmentMap_def (U : ℝ → ℝ) (lam₀ : ℝ) :
    pureInvestmentMap U lam₀ =
      fun f ↦ Function.invFunOn (deriv U) (Set.Ioi 0) (lam₀ / f) := rfl

/-- Pointwise evaluation formula for `pureInvestmentMap`. -/
@[simp, grind =]
theorem pureInvestmentMap_apply (U : ℝ → ℝ) (lam₀ f : ℝ) :
    pureInvestmentMap U lam₀ f =
      Function.invFunOn (deriv U) (Set.Ioi 0) (lam₀ / f) := rfl

/-- Inversion of the pure-investment Euler–Lagrange equation expressing `F x` via
`pureInvestmentMap`. -/
theorem pureInvestment_eq_pureInvestmentMap {Ω : Type*} {U : ℝ → ℝ} {f F : Ω → ℝ} {lam₀ : ℝ}
    {x : Ω} (hStrict : StrictAntiOn (deriv U) (Set.Ioi 0)) (hF_pos : 0 < F x) (hf_ne : f x ≠ 0)
    (hEL : f x * deriv U (F x) = lam₀) :
    F x = pureInvestmentMap U lam₀ (f x) := by
  have h_eq : deriv U (F x) = lam₀ / f x :=
    (eq_div_iff hf_ne).mpr (by rw [mul_comm]; exact hEL)
  rw [pureInvestmentMap_apply, ← h_eq, hStrict.injOn.leftInvOn_invFunOn hF_pos]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Investor-expected utility `∫ x, f(x) U(F(x)) dm(x)` under prior `m` and likelihood `f`. -/
noncomputable def expectedUtility (m : Measure Ω) (f : Ω → ℝ) (U : ℝ → ℝ) (F : Ω → ℝ) : ℝ :=
  ∫ x, f x * U (F x) ∂m

/-- Definitional unfolding of `expectedUtility`. -/
theorem expectedUtility_def (m : Measure Ω) (f : Ω → ℝ) (U : ℝ → ℝ) :
    expectedUtility m f U = fun F ↦ ∫ x, f x * U (F x) ∂m := rfl

/-- Integral formula for `expectedUtility`. -/
@[simp, grind =]
theorem expectedUtility_apply (m : Measure Ω) (f : Ω → ℝ) (U : ℝ → ℝ) (F : Ω → ℝ) :
    expectedUtility m f U F = ∫ x, f x * U (F x) ∂m := rfl

/-- When `b ≪ m` is a probability belief with likelihood `f = likelihoodPayoff m b`,
`expectedUtility m f U F` equals `∫ x, U (F x) ∂b`. -/
theorem expectedUtility_likelihoodPayoff (m b : Measure Ω) [SigmaFinite m]
    [IsProbabilityMeasure b] (hbm : b ≪ m) (U : ℝ → ℝ) (F : Ω → ℝ) :
    expectedUtility m (likelihoodPayoff m b) U F = ∫ x, U (F x) ∂b := by
  have h_meas : AEMeasurable (likelihoodPayoff m b) m :=
    (Measure.measurable_rnDeriv b m).ennreal_toReal.aemeasurable
  have h_nn : ∀ᵐ x ∂m, 0 ≤ likelihoodPayoff m b x := ae_of_all m (likelihoodPayoff_nonneg m b)
  have h_int := integral_impliedMeasure m h_meas h_nn (fun x ↦ U (F x))
  rw [impliedMeasure_likelihoodPayoff m b hbm, price_likelihoodPayoff m b hbm, div_one] at h_int
  exact h_int.symm

/-- For strictly concave utility (`StrictAntiOn (deriv U) (Set.Ioi 0)`) and `0 < lam₀`,
`pureInvestmentMap U lam₀` is strictly increasing with likelihood `f`. -/
theorem strictMonoOn_pureInvestmentMap {U : ℝ → ℝ} {lam₀ : ℝ}
    (hStrict : StrictAntiOn (deriv U) (Set.Ioi 0)) (hlam : 0 < lam₀) :
    StrictMonoOn (pureInvestmentMap U lam₀)
      {s | 0 < s ∧ lam₀ / s ∈ (deriv U) '' Set.Ioi 0} := by
  intro s₁ hs₁ s₂ hs₂ hs
  rw [pureInvestmentMap_apply, pureInvestmentMap_apply]
  exact strictAntiOn_invFunOn hStrict hs₂.2 hs₁.2 (div_lt_div_of_pos_left hlam hs₁.1 hs)

/-- Global optimality of an Euler–Lagrange critical point maximizing `expectedUtility m f U`
among unit-price positive payoffs when `U` is concave on `(0, ∞)`. -/
theorem pureInvestment_isMax_of_eulerLagrange (m : Measure Ω)
    {U : ℝ → ℝ} (hU_conc : ConcaveOn ℝ (Set.Ioi 0) U)
    (hU_diff : DifferentiableOn ℝ U (Set.Ioi 0))
    {f F F' : Ω → ℝ} {lam₀ : ℝ}
    (hf_nn : ∀ᵐ x ∂m, 0 ≤ f x) (hF_pos : ∀ᵐ x ∂m, 0 < F x) (hF'_pos : ∀ᵐ x ∂m, 0 < F' x)
    (hF_price : price m F = 1) (hF'_price : price m F' = 1)
    (hUF_int : Integrable (fun x ↦ f x * U (F x)) m)
    (hUF'_int : Integrable (fun x ↦ f x * U (F' x)) m)
    (hEL : ∀ᵐ x ∂m, f x * deriv U (F x) = lam₀) :
    expectedUtility m f U F' ≤ expectedUtility m f U F := by
  have hF_int : Integrable F m := integrable_of_integral_eq_one hF_price
  have hF'_int : Integrable F' m := integrable_of_integral_eq_one hF'_price
  have hg₀_eq : ∫ x, (1 : ℝ) * F' x ∂m = ∫ x, (1 : ℝ) * F x ∂m := by
    simpa [price_apply] using hF'_price.trans hF_price.symm
  refine isMax_integral_of_eulerLagrange
    (L := fun x y ↦ f x * U y) (L' := fun x y ↦ f x * deriv U y)
    (g₀ := fun _ ↦ 1) (g₁ := fun _ ↦ 0) (D := Set.Ioi 0) (c₀ := lam₀) (c₁ := 0)
    (hf_nn.mono fun x hx ↦ hU_conc.smul hx) hF_pos hF'_pos
    (hF_pos.mono fun x hx ↦ (hU_diff.differentiableAt (Ioi_mem_nhds hx)).hasDerivAt.const_mul _)
    (hEL.mono fun x hx ↦ by simpa using hx) hg₀_eq (by simp)
    hUF_int hUF'_int (by simpa using hF_int) (by simpa using hF'_int)
    (by simp) (by simp)

/-- `m`-a.e. uniqueness of the expected-utility maximizer when `U` is strictly concave on `(0, ∞)`
and `0 < f x` `m`-a.e. -/
theorem pureInvestment_unique_of_strictConcave (m : Measure Ω)
    {U : ℝ → ℝ} (hU_sconc : StrictConcaveOn ℝ (Set.Ioi 0) U)
    (hU_diff : DifferentiableOn ℝ U (Set.Ioi 0))
    {f F F' : Ω → ℝ} {lam₀ : ℝ}
    (hf_pos : ∀ᵐ x ∂m, 0 < f x) (hF_pos : ∀ᵐ x ∂m, 0 < F x) (hF'_pos : ∀ᵐ x ∂m, 0 < F' x)
    (hF_price : price m F = 1) (hF'_price : price m F' = 1)
    (hUF_int : Integrable (fun x ↦ f x * U (F x)) m)
    (hUF'_int : Integrable (fun x ↦ f x * U (F' x)) m)
    (hEL : ∀ᵐ x ∂m, f x * deriv U (F x) = lam₀)
    (hle : expectedUtility m f U F ≤ expectedUtility m f U F') :
    F' =ᵐ[m] F := by
  have hF_int : Integrable F m := integrable_of_integral_eq_one hF_price
  have hF'_int : Integrable F' m := integrable_of_integral_eq_one hF'_price
  have hg₀_eq : ∫ x, (1 : ℝ) * F' x ∂m = ∫ x, (1 : ℝ) * F x ∂m := by
    simpa [price_apply] using hF'_price.trans hF_price.symm
  refine eq_ae_of_isMax_strictConcave_integral
    (L := fun x y ↦ f x * U y) (L' := fun x y ↦ f x * deriv U y)
    (g₀ := fun _ ↦ 1) (g₁ := fun _ ↦ 0) (D := Set.Ioi 0) (c₀ := lam₀) (c₁ := 0)
    (hf_pos.mono fun x hx ↦ strictConcaveOn_const_mul hU_sconc hx) hF_pos hF'_pos
    (hF_pos.mono fun x hx ↦ (hU_diff.differentiableAt (Ioi_mem_nhds hx)).hasDerivAt.const_mul _)
    (hEL.mono fun x hx ↦ by simpa using hx) hg₀_eq (by simp)
    hUF_int hUF'_int (by simpa using hF_int) (by simpa using hF'_int)
    (by simp) (by simp) hle

/-- Euler–Lagrange necessity for a local maximizer of `expectedUtility m f U` subject to unit
price `price m F = 1` under relative perturbations of a strictly positive payoff `F`. -/
theorem exists_lagrangeMultiplier_pureInvestment (m : Measure Ω)
    {U : ℝ → ℝ} {f F : Ω → ℝ}
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1)
    (hf_meas : AEStronglyMeasurable f m) (hF_meas : Measurable F) (hF_pos : ∀ᵐ x ∂m, 0 < F x)
    (hF_price : price m F = 1) (hUF_int : Integrable (fun x ↦ f x * U (F x)) m)
    (hmax : ∀ F' : Ω → ℝ, Measurable F' → (∀ᵐ x ∂m, 0 < F' x) →
      (∀ᵐ x ∂m, |F' x - F x| ≤ ε₀ * F x) → Integrable (fun x ↦ f x * U (F' x)) m →
      price m F' = 1 → expectedUtility m f U F' ≤ expectedUtility m f U F)
    (hU_deriv : ∀ᵐ x ∂m,
      ∀ y ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x), HasDerivAt U (deriv U y) y)
    (hU'_meas : AEStronglyMeasurable (fun x ↦ deriv U (F x)) m)
    {bound : Ω → ℝ} (hbound_int : Integrable bound m)
    (hbound : ∀ᵐ x ∂m,
      ∀ y ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x), |f x * deriv U y * F x| ≤ bound x) :
    ∃ lam₀ : ℝ, ∀ᵐ x ∂m, f x * deriv U (F x) = lam₀ := by
  have hg₀F : Integrable (fun x ↦ (1 : ℝ) * F x) m := by
    simpa using integrable_of_integral_eq_one hF_price
  have hmax' : ∀ F' : Ω → ℝ, Measurable F' → (∀ᵐ x ∂m, 0 < F' x) →
      (∀ᵐ x ∂m, |F' x - F x| ≤ ε₀ * F x) → Integrable (fun x ↦ f x * U (F' x)) m →
      ∫ x, (1 : ℝ) * F' x ∂m = ∫ x, (1 : ℝ) * F x ∂m →
      ∫ x, f x * U (F' x) ∂m ≤ ∫ x, f x * U (F x) ∂m := by
    intro F' h1 h2 h3 h4 hg₀
    refine hmax F' h1 h2 h3 h4 ?_
    rw [price_apply]
    simpa [← price_apply, hF_price] using hg₀
  have hderiv : ∀ᵐ x ∂m, ∀ y ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x),
      HasDerivAt (fun z ↦ f x * U z) (f x * deriv U y) y :=
    hU_deriv.mono fun x hx y hy ↦ (hx y hy).const_mul (f x)
  obtain ⟨lam₀, hEL⟩ := exists_lagrangeMultiplier_of_isLocalMax_integral m
    hε₀_pos hε₀_lt hF_meas hF_pos hg₀F hUF_int (fun _ ↦ hf_meas.mul_const _) hmax' hderiv
    (hf_meas.mul hU'_meas) hbound_int hbound
  exact ⟨lam₀, hEL.mono fun x hx ↦ by simpa using hx⟩

/-- Payoff elasticity equation `d ln Φ / d ln s = 1 / R` for a smooth optimal payoff curve
`s ↦ Φ(s)` satisfying `U'(Φ(s)) = lam₀ / s` near `s₀ > 0`. -/
theorem payoffElasticity_eq_inv_arrowPrattRRA {Φ U : ℝ → ℝ} {Φ' s₀ lam₀ : ℝ}
    (hs₀ : 0 < s₀) (hΦ_pos : 0 < Φ s₀) (hΦ : HasDerivAt Φ Φ' s₀)
    (hU' : DifferentiableAt ℝ (deriv U) (Φ s₀))
    (hU'_ne : deriv U (Φ s₀) ≠ 0) (hU''_ne : deriv (deriv U) (Φ s₀) ≠ 0)
    (hEL : ∀ᶠ s in 𝓝 s₀, deriv U (Φ s) = lam₀ / s) :
    deriv (fun z ↦ Real.log (Φ (Real.exp z))) (Real.log s₀) =
      (arrowPrattRRA U (Φ s₀))⁻¹ := by
  have h_lhs : HasDerivAt (fun s ↦ deriv U (Φ s)) (deriv (deriv U) (Φ s₀) * Φ') s₀ :=
    hU'.hasDerivAt.comp s₀ hΦ
  have h_rhs : HasDerivAt (fun s : ℝ ↦ lam₀ / s) (-lam₀ / s₀ ^ 2) s₀ := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hs₀.ne').const_mul lam₀
  have h_deriv_eq : deriv (deriv U) (Φ s₀) * Φ' = -lam₀ / s₀ ^ 2 :=
    (h_lhs.congr_of_eventuallyEq (EventuallyEq.symm hEL)).unique h_rhs
  have h_lam : lam₀ = s₀ * deriv U (Φ s₀) := by
    have h_eq : deriv U (Φ s₀) = lam₀ / s₀ := Eventually.self_of_nhds (x := s₀) hEL
    rw [eq_div_iff hs₀.ne'] at h_eq
    linarith
  rw [deriv_log_comp_exp hs₀ hΦ_pos hΦ, arrowPrattRRA_apply, inv_div]
  have h_mul : s₀ * Φ' * deriv (deriv U) (Φ s₀) = -deriv U (Φ s₀) := by
    calc s₀ * Φ' * deriv (deriv U) (Φ s₀)
        = s₀ * (deriv (deriv U) (Φ s₀) * Φ') := by ring
      _ = s₀ * (-lam₀ / s₀ ^ 2) := by rw [h_deriv_eq]
      _ = -deriv U (Φ s₀) := by rw [h_lam]; field_simp [hs₀.ne']
  rw [div_eq_div_iff hΦ_pos.ne' (mul_ne_zero (neg_ne_zero.mpr hΦ_pos.ne') hU''_ne)]
  calc s₀ * Φ' * (-Φ s₀ * deriv (deriv U) (Φ s₀))
      = -Φ s₀ * (s₀ * Φ' * deriv (deriv U) (Φ s₀)) := by ring
    _ = -Φ s₀ * (-deriv U (Φ s₀)) := by rw [h_mul]
    _ = deriv U (Φ s₀) * Φ s₀ := by ring

/-- Spatial payoff elasticity equation `d ln F / d ln f = 1 / R` at `x : ℝ` when
`f(y) U'(F(y)) = lam₀` in a neighborhood of `x`. -/
theorem payoffElasticity_spatial_eq_inv_arrowPrattRRA {f F U : ℝ → ℝ} {x lam₀ : ℝ}
    (hf_pos : 0 < f x) (hF_pos : 0 < F x)
    (hf_diff : DifferentiableAt ℝ f x) (hF_diff : DifferentiableAt ℝ F x)
    (hf'_ne : deriv f x ≠ 0) (hU'_diff : DifferentiableAt ℝ (deriv U) (F x))
    (hU'_ne : deriv U (F x) ≠ 0) (hU''_ne : deriv (deriv U) (F x) ≠ 0)
    (hEL : ∀ᶠ y in 𝓝 x, f y * deriv U (F y) = lam₀) :
    deriv (fun y ↦ Real.log (F y)) x / deriv (fun y ↦ Real.log (f y)) x =
      (arrowPrattRRA U (F x))⁻¹ := by
  have h_ev : ∀ᶠ y in 𝓝 x, deriv U (F y) = lam₀ / f y := by
    filter_upwards [hEL, hf_diff.continuousAt.eventually_ne hf_pos.ne'] with y hy hfy
    exact (eq_div_iff hfy).mpr (by rw [mul_comm]; exact hy)
  have h_lhs : HasDerivAt (fun y ↦ deriv U (F y))
      (deriv (deriv U) (F x) * deriv F x) x :=
    hU'_diff.hasDerivAt.comp x hF_diff.hasDerivAt
  have h_rhs : HasDerivAt (fun y ↦ lam₀ / f y) (-lam₀ * deriv f x / f x ^ 2) x := by
    have hinv := (hasDerivAt_inv hf_pos.ne').comp x hf_diff.hasDerivAt
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hinv.const_mul lam₀
  have h_deriv_eq : deriv (deriv U) (F x) * deriv F x = -lam₀ * deriv f x / f x ^ 2 :=
    (h_lhs.congr_of_eventuallyEq (EventuallyEq.symm h_ev)).unique h_rhs
  have h_lam : lam₀ = f x * deriv U (F x) := (Eventually.self_of_nhds hEL).symm
  have hdF : deriv (fun y ↦ Real.log (F y)) x = deriv F x / F x :=
    (hasDerivAt_log_comp hF_pos hF_diff.hasDerivAt).deriv
  have hdf : deriv (fun y ↦ Real.log (f y)) x = deriv f x / f x :=
    (hasDerivAt_log_comp hf_pos hf_diff.hasDerivAt).deriv
  have hdf_ne : deriv f x / f x ≠ 0 := div_ne_zero hf'_ne hf_pos.ne'
  have hR_ne : -F x * deriv (deriv U) (F x) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hF_pos.ne') hU''_ne
  rw [hdF, hdf, arrowPrattRRA_apply, inv_div, div_div, div_eq_div_iff
    (mul_ne_zero hF_pos.ne' hdf_ne) hR_ne]
  have h1 : deriv F x * (-F x * deriv (deriv U) (F x)) =
      -F x * (deriv (deriv U) (F x) * deriv F x) := by ring
  rw [h1, h_deriv_eq, h_lam]
  field_simp [hf_pos.ne', hF_pos.ne', hf'_ne, hU'_ne]

/-- Relative payoff elasticity equation `d ln F₁ / d ln F₂ = R₂ / R₁` at `x : ℝ` for two smooth
optimal investment payoffs `F₁` and `F₂` under a common belief likelihood `f`. -/
theorem relativePayoffElasticity_eq_div_arrowPrattRRA {f F₁ F₂ U₁ U₂ : ℝ → ℝ}
    {x lam₁ lam₂ : ℝ} (hf_pos : 0 < f x) (hF₁_pos : 0 < F₁ x) (hF₂_pos : 0 < F₂ x)
    (hf_diff : DifferentiableAt ℝ f x) (hf'_ne : deriv f x ≠ 0)
    (hF₁_diff : DifferentiableAt ℝ F₁ x) (hF₂_diff : DifferentiableAt ℝ F₂ x)
    (hU₁'_diff : DifferentiableAt ℝ (deriv U₁) (F₁ x))
    (hU₂'_diff : DifferentiableAt ℝ (deriv U₂) (F₂ x))
    (hU₁'_ne : deriv U₁ (F₁ x) ≠ 0) (hU₂'_ne : deriv U₂ (F₂ x) ≠ 0)
    (hU₁''_ne : deriv (deriv U₁) (F₁ x) ≠ 0) (hU₂''_ne : deriv (deriv U₂) (F₂ x) ≠ 0)
    (hEL₁ : ∀ᶠ y in 𝓝 x, f y * deriv U₁ (F₁ y) = lam₁)
    (hEL₂ : ∀ᶠ y in 𝓝 x, f y * deriv U₂ (F₂ y) = lam₂) :
    deriv (fun y ↦ Real.log (F₁ y)) x / deriv (fun y ↦ Real.log (F₂ y)) x =
      arrowPrattRRA U₂ (F₂ x) / arrowPrattRRA U₁ (F₁ x) := by
  have hdf_ne : deriv (fun y ↦ Real.log (f y)) x ≠ 0 := by
    rw [(hasDerivAt_log_comp hf_pos hf_diff.hasDerivAt).deriv]
    exact div_ne_zero hf'_ne hf_pos.ne'
  have h₁ := (div_eq_iff hdf_ne).mp
    (payoffElasticity_spatial_eq_inv_arrowPrattRRA hf_pos hF₁_pos hf_diff hF₁_diff hf'_ne
      hU₁'_diff hU₁'_ne hU₁''_ne hEL₁)
  have h₂ := (div_eq_iff hdf_ne).mp
    (payoffElasticity_spatial_eq_inv_arrowPrattRRA hf_pos hF₂_pos hf_diff hF₂_diff hf'_ne
      hU₂'_diff hU₂'_ne hU₂''_ne hEL₂)
  rw [h₁, h₂, mul_div_mul_right _ _ hdf_ne, div_inv_eq_mul, inv_mul_eq_div]

/-- Risk-aversion scaling along the `e`-geodesic: if `S` and `eGeodesicProduct m S t` are smooth
optimal investment payoffs at `x : ℝ` under utilities `U_S` and `U_t` for a common belief
likelihood `f`, then `R_S(S(x)) / R_t(S_t(x)) = t`. -/
theorem arrowPrattRRA_div_eq_of_eGeodesicProduct (m : Measure ℝ) [NeZero m]
    {f S U_S U_t : ℝ → ℝ} {t x lam_S lam_t : ℝ}
    (hS_pos : ∀ᵐ z ∂m, 0 < S z) (h_int : Integrable (fun z ↦ (S z) ^ t) m)
    (hf_pos : 0 < f x) (hSx_pos : 0 < S x)
    (hf_diff : DifferentiableAt ℝ f x) (hS_diff : DifferentiableAt ℝ S x)
    (hf'_ne : deriv f x ≠ 0) (hS'_ne : deriv S x ≠ 0)
    (hUS'_diff : DifferentiableAt ℝ (deriv U_S) (S x))
    (hUt'_diff : DifferentiableAt ℝ (deriv U_t) (eGeodesicProduct m S t x))
    (hUS'_ne : deriv U_S (S x) ≠ 0)
    (hUt'_ne : deriv U_t (eGeodesicProduct m S t x) ≠ 0)
    (hUS''_ne : deriv (deriv U_S) (S x) ≠ 0)
    (hUt''_ne : deriv (deriv U_t) (eGeodesicProduct m S t x) ≠ 0)
    (hEL_S : ∀ᶠ y in 𝓝 x, f y * deriv U_S (S y) = lam_S)
    (hEL_t : ∀ᶠ y in 𝓝 x, f y * deriv U_t (eGeodesicProduct m S t y) = lam_t) :
    arrowPrattRRA U_S (S x) / arrowPrattRRA U_t (eGeodesicProduct m S t x) = t := by
  set Z := price m (fun z ↦ (S z) ^ t)
  have hZ_pos : 0 < Z := price_pos m h_int (hS_pos.mono fun _ hz ↦ Real.rpow_pos_of_pos hz t)
  have hSt_pos : 0 < eGeodesicProduct m S t x :=
    div_pos (Real.rpow_pos_of_pos hSx_pos t) hZ_pos
  have h_ev_pos : ∀ᶠ y in 𝓝 x, 0 < S y := hS_diff.continuousAt.eventually (Ioi_mem_nhds hSx_pos)
  have hSt_ev : eGeodesicProduct m S t =ᶠ[𝓝 x] fun y ↦ Real.exp (t * Real.log (S y)) / Z :=
    h_ev_pos.mono fun y hy ↦ by
      simp only [eGeodesicProduct_apply, Z, Real.rpow_def_of_pos hy, mul_comm]
  have hd_logS : HasDerivAt (fun y ↦ Real.log (S y)) (deriv S x / S x) x :=
    hasDerivAt_log_comp hSx_pos hS_diff.hasDerivAt
  have hSt_diff : DifferentiableAt ℝ (eGeodesicProduct m S t) x :=
    (((hd_logS.const_mul t).exp.div_const Z).congr_of_eventuallyEq hSt_ev).differentiableAt
  have h_logSt_ev : (fun y ↦ Real.log (eGeodesicProduct m S t y)) =ᶠ[𝓝 x]
      fun y ↦ t * Real.log (S y) - Real.log Z :=
    h_ev_pos.mono fun y hy ↦ by
      dsimp only
      rw [eGeodesicProduct_apply, Real.log_div (Real.rpow_pos_of_pos hy t).ne' hZ_pos.ne',
        Real.log_rpow hy t]
  have hd_logSt : deriv (fun y ↦ Real.log (eGeodesicProduct m S t y)) x =
      t * (deriv S x / S x) :=
    (((hd_logS.const_mul t).sub_const (Real.log Z)).congr_of_eventuallyEq h_logSt_ev).deriv
  have h_rel := relativePayoffElasticity_eq_div_arrowPrattRRA hf_pos hSt_pos hSx_pos hf_diff
    hf'_ne hSt_diff hS_diff hUt'_diff hUS'_diff hUt'_ne hUS'_ne hUt''_ne hUS''_ne hEL_t hEL_S
  rw [← h_rel, hd_logSt, hd_logS.deriv, mul_div_cancel_right₀ _ (div_ne_zero hS'_ne hSx_pos.ne')]

end PureInvestment

/-! ### 2. Hedge–Investment Duality -/

section HedgeInvestmentDuality

variable {Ω : Type*}

/-- Dual divergence generator `φ(y) = -U(y) + U(1)` matching expected utility maximization
to `φ`-divergence minimization. -/
noncomputable def dualDiv (U : ℝ → ℝ) (y : ℝ) : ℝ :=
  -U y + U 1

/-- Definitional unfolding of `dualDiv`. -/
theorem dualDiv_def (U : ℝ → ℝ) :
    dualDiv U = fun y ↦ -U y + U 1 := rfl

/-- Pointwise evaluation formula for `dualDiv`. -/
@[simp, grind =]
theorem dualDiv_apply (U : ℝ → ℝ) (y : ℝ) :
    dualDiv U y = -U y + U 1 := rfl

/-- At unit payoff `1`, `dualDiv U 1` vanishes. -/
theorem dualDiv_one (U : ℝ → ℝ) :
    dualDiv U 1 = 0 := by
  simp [dualDiv_apply]

/-- Strict concavity of `U` on `(0, ∞)` implies strict convexity of `dualDiv U` on `(0, ∞)`. -/
theorem strictConvexOn_dualDiv {U : ℝ → ℝ} (hU : StrictConcaveOn ℝ (Set.Ioi 0) U) :
    StrictConvexOn ℝ (Set.Ioi 0) (dualDiv U) :=
  hU.neg.add_const (U 1)

/-- Concavity of `U` on `(0, ∞)` implies convexity of `dualDiv U` on `(0, ∞)`. -/
theorem convexOn_dualDiv {U : ℝ → ℝ} (hU : ConcaveOn ℝ (Set.Ioi 0) U) :
    ConvexOn ℝ (Set.Ioi 0) (dualDiv U) :=
  hU.neg.add_const (U 1)

/-- Differentiability of `U` on `(0, ∞)` transfers to `dualDiv U`. -/
theorem differentiableOn_dualDiv {U : ℝ → ℝ} (hU : DifferentiableOn ℝ U (Set.Ioi 0)) :
    DifferentiableOn ℝ (dualDiv U) (Set.Ioi 0) :=
  hU.neg.add_const (U 1)

/-- Derivative formula `deriv (dualDiv U) y = -deriv U y` when `U` is differentiable at `y`. -/
theorem deriv_dualDiv {U : ℝ → ℝ} {y : ℝ} (hU : DifferentiableAt ℝ U y) :
    deriv (dualDiv U) y = -deriv U y :=
  show deriv (fun z ↦ -U z + U 1) y = -deriv U y from
    (hU.hasDerivAt.neg.add_const (U 1)).deriv

/-- Dual pure-hedge inversion formula `H(x) = (U')⁻¹(-lam_h - μ_h log S(x))` for
`φ(y) = -U(y) + U(1)`. -/
theorem dualPureHedge_eq_invFunOn {U : ℝ → ℝ} {S H : Ω → ℝ} {lam_h μ_h : ℝ} {x : Ω}
    (hStrict : StrictAntiOn (deriv U) (Set.Ioi 0)) (hH_pos : 0 < H x)
    (hU : DifferentiableAt ℝ U (H x))
    (hEL : deriv (dualDiv U) (H x) = lam_h + μ_h * Real.log (S x)) :
    H x = Function.invFunOn (deriv U) (Set.Ioi 0) (-lam_h - μ_h * Real.log (S x)) := by
  have h_eq : deriv U (H x) = -lam_h - μ_h * Real.log (S x) := by
    rw [deriv_dualDiv hU] at hEL
    linarith
  rw [← h_eq, hStrict.injOn.leftInvOn_invFunOn hH_pos]

variable [MeasurableSpace Ω]

/-- Dual risk scenario product `S(x) = exp(-1 / f(x)) / Price[exp(-1 / f)]` pairing a pure
investment likelihood `f` with an equivalent pure hedging problem. -/
noncomputable def dualRiskProduct (m : Measure Ω) (f : Ω → ℝ) (x : Ω) : ℝ :=
  Real.exp (-1 / f x) / price m (fun y ↦ Real.exp (-1 / f y))

/-- Definitional unfolding of `dualRiskProduct`. -/
theorem dualRiskProduct_def (m : Measure Ω) (f : Ω → ℝ) :
    dualRiskProduct m f =
      fun x ↦ Real.exp (-1 / f x) / price m (fun y ↦ Real.exp (-1 / f y)) := rfl

/-- Pointwise evaluation formula for `dualRiskProduct`. -/
@[simp, grind =]
theorem dualRiskProduct_apply (m : Measure Ω) (f : Ω → ℝ) (x : Ω) :
    dualRiskProduct m f x =
      Real.exp (-1 / f x) / price m (fun y ↦ Real.exp (-1 / f y)) := rfl

/-- Strict positivity of `dualRiskProduct m f x` when `exp(-1 / f)` is `m`-integrable. -/
theorem dualRiskProduct_pos (m : Measure Ω) [NeZero m] {f : Ω → ℝ}
    (h_int : Integrable (fun y ↦ Real.exp (-1 / f y)) m) (x : Ω) :
    0 < dualRiskProduct m f x :=
  div_pos (Real.exp_pos _) (price_pos m h_int (ae_of_all m fun _ ↦ Real.exp_pos _))

/-- Unit market price `price m (dualRiskProduct m f) = 1` when `exp(-1 / f)` is `m`-integrable. -/
theorem price_dualRiskProduct (m : Measure Ω) [NeZero m] {f : Ω → ℝ}
    (h_int : Integrable (fun y ↦ Real.exp (-1 / f y)) m) :
    price m (dualRiskProduct m f) = 1 := by
  have h_pos : 0 < price m (fun y ↦ Real.exp (-1 / f y)) :=
    price_pos m h_int (ae_of_all m fun _ ↦ Real.exp_pos _)
  simp only [price_apply, dualRiskProduct_apply, integral_div]
  exact div_self h_pos.ne'

/-- Log-payoff identity `ln (dualRiskProduct m f x) = -1 / f(x) - ln Price[exp(-1 / f)]`. -/
theorem log_dualRiskProduct (m : Measure Ω) [NeZero m] {f : Ω → ℝ}
    (h_int : Integrable (fun y ↦ Real.exp (-1 / f y)) m) (x : Ω) :
    Real.log (dualRiskProduct m f x) =
      -1 / f x - Real.log (price m (fun y ↦ Real.exp (-1 / f y))) := by
  have h_pos : 0 < price m (fun y ↦ Real.exp (-1 / f y)) :=
    price_pos m h_int (ae_of_all m fun _ ↦ Real.exp_pos _)
  rw [dualRiskProduct_apply, Real.log_div (Real.exp_pos _).ne' h_pos.ne', Real.log_exp]

/-- Investment → Hedge Euler–Lagrange correspondence: if `f x * deriv U (F x) = lam₀`, then `F`
satisfies the pure-hedge Euler–Lagrange equation for `dualDiv U` and `dualRiskProduct m f`
with multipliers `(lam₀ * log Z, lam₀)`. -/
theorem investment_to_pureHedge_eulerLagrange (m : Measure Ω) [NeZero m]
    {U : ℝ → ℝ} {f F : Ω → ℝ} {lam₀ : ℝ}
    (h_exp_int : Integrable (fun y ↦ Real.exp (-1 / f y)) m) (hf_pos : ∀ᵐ x ∂m, 0 < f x)
    (hU_diff : ∀ᵐ x ∂m, DifferentiableAt ℝ U (F x))
    (hEL : ∀ᵐ x ∂m, f x * deriv U (F x) = lam₀) :
    ∀ᵐ x ∂m, deriv (dualDiv U) (F x) =
      lam₀ * Real.log (price m (fun y ↦ Real.exp (-1 / f y))) +
        lam₀ * Real.log (dualRiskProduct m f x) := by
  filter_upwards [hf_pos, hU_diff, hEL] with x hfx hUx hxEL
  have h_div : deriv U (F x) = lam₀ / f x :=
    (eq_div_iff hfx.ne').mpr (by rw [mul_comm]; exact hxEL)
  rw [deriv_dualDiv hUx, h_div, log_dualRiskProduct m h_exp_int x]; ring

/-- Substitution of `S = dualRiskProduct m f` into the dual pure-hedge inversion formula
recovers the pure-investment optimal payoff profile `pureInvestmentMap U lam₀ (f x)`. -/
theorem dualPureHedge_eq_pureInvestmentMap (m : Measure Ω) [NeZero m]
    {U : ℝ → ℝ} {f H : Ω → ℝ} {lam₀ : ℝ} {x : Ω}
    (h_exp_int : Integrable (fun y ↦ Real.exp (-1 / f y)) m)
    (hStrict : StrictAntiOn (deriv U) (Set.Ioi 0)) (hH_pos : 0 < H x)
    (hU : DifferentiableAt ℝ U (H x)) (hf_ne : f x ≠ 0)
    (hEL : deriv (dualDiv U) (H x) =
      lam₀ * Real.log (price m (fun y ↦ Real.exp (-1 / f y))) +
        lam₀ * Real.log (dualRiskProduct m f x)) :
    H x = pureInvestmentMap U lam₀ (f x) := by
  have h_inv := dualPureHedge_eq_invFunOn hStrict hH_pos hU hEL
  rw [log_dualRiskProduct m h_exp_int x] at h_inv
  have h_arg : -(lam₀ * Real.log (price m (fun y ↦ Real.exp (-1 / f y)))) -
      lam₀ * (-1 / f x - Real.log (price m (fun y ↦ Real.exp (-1 / f y)))) = lam₀ / f x := by
    field_simp [hf_ne]
    ring
  rw [h_inv, h_arg, pureInvestmentMap_apply]

/-- Investment → Hedge global optimality: any pure investment solution `F` globally minimizes
`phiDivergence m (dualDiv U)` among unit-price positive payoffs with the same specific risk
w.r.t. `dualRiskProduct m f`. -/
theorem investment_to_pureHedge_isMin (m : Measure Ω) [NeZero m]
    {U : ℝ → ℝ} (hU_conc : ConcaveOn ℝ (Set.Ioi 0) U) (hU_diff : DifferentiableOn ℝ U (Set.Ioi 0))
    {f F H : Ω → ℝ} {lam₀ : ℝ} (h_exp_int : Integrable (fun y ↦ Real.exp (-1 / f y)) m)
    (hf_pos : ∀ᵐ x ∂m, 0 < f x) (hF_pos : ∀ᵐ x ∂m, 0 < F x) (hH_pos : ∀ᵐ x ∂m, 0 < H x)
    (hF_price : price m F = 1) (hH_price : price m H = 1)
    (h_risk : specificRisk m (dualRiskProduct m f) H = specificRisk m (dualRiskProduct m f) F)
    (hφF_int : Integrable (fun x ↦ dualDiv U (F x)) m)
    (hφH_int : Integrable (fun x ↦ dualDiv U (H x)) m)
    (hSF_int : Integrable (fun x ↦ F x * Real.log (dualRiskProduct m f x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (dualRiskProduct m f x)) m)
    (hEL : ∀ᵐ x ∂m, f x * deriv U (F x) = lam₀) :
    phiDivergence m (dualDiv U) F ≤ phiDivergence m (dualDiv U) H :=
  pureHedge_isMin_of_eulerLagrange m (convexOn_dualDiv hU_conc)
    (differentiableOn_dualDiv hU_diff) hF_pos hH_pos hF_price hH_price rfl h_risk
    hφF_int hφH_int hSF_int hSH_int
    (investment_to_pureHedge_eulerLagrange m h_exp_int hf_pos
      (hF_pos.mono fun _ hx ↦ hU_diff.differentiableAt (Ioi_mem_nhds hx)) hEL)

/-- Investment → Hedge uniqueness (`H =ᵐ[m] F`): under strict concavity of `U`, the pure
hedge minimizing `phiDivergence m (dualDiv U)` with risk `specificRisk m (dualRiskProduct m f) F`
coincides `m`-a.e. with the rational investment `F`. -/
theorem investment_to_pureHedge_unique (m : Measure Ω) [NeZero m]
    {U : ℝ → ℝ} (hU_sconc : StrictConcaveOn ℝ (Set.Ioi 0) U)
    (hU_diff : DifferentiableOn ℝ U (Set.Ioi 0)) {f F H : Ω → ℝ} {lam₀ : ℝ}
    (h_exp_int : Integrable (fun y ↦ Real.exp (-1 / f y)) m)
    (hf_pos : ∀ᵐ x ∂m, 0 < f x) (hF_pos : ∀ᵐ x ∂m, 0 < F x) (hH_pos : ∀ᵐ x ∂m, 0 < H x)
    (hF_price : price m F = 1) (hH_price : price m H = 1)
    (h_risk : specificRisk m (dualRiskProduct m f) H = specificRisk m (dualRiskProduct m f) F)
    (hφF_int : Integrable (fun x ↦ dualDiv U (F x)) m)
    (hφH_int : Integrable (fun x ↦ dualDiv U (H x)) m)
    (hSF_int : Integrable (fun x ↦ F x * Real.log (dualRiskProduct m f x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (dualRiskProduct m f x)) m)
    (hEL : ∀ᵐ x ∂m, f x * deriv U (F x) = lam₀)
    (hle : phiDivergence m (dualDiv U) H ≤ phiDivergence m (dualDiv U) F) :
    H =ᵐ[m] F :=
  pureHedge_unique_of_strictConvex m (strictConvexOn_dualDiv hU_sconc)
    (differentiableOn_dualDiv hU_diff) hF_pos hH_pos hF_price hH_price rfl h_risk
    hφF_int hφH_int hSF_int hSH_int
    (investment_to_pureHedge_eulerLagrange m h_exp_int hf_pos
      (hF_pos.mono fun _ hx ↦ hU_diff.differentiableAt (Ioi_mem_nhds hx)) hEL) hle

/-- Investment → Hedge global optimality in `InformationTheory.fDiv` form: for a probability
market measure `m`, any pure investment solution `F` globally minimizes
`InformationTheory.fDiv (dualDiv U) (impliedMeasure m ·) m` among unit-price positive payoffs with
the same specific risk w.r.t. `dualRiskProduct m f`. -/
theorem investment_to_pureHedge_fDiv_isMin (m : Measure Ω) [IsProbabilityMeasure m]
    {U : ℝ → ℝ} (hU_conc : ConcaveOn ℝ (Set.Ioi 0) U) (hU_diff : DifferentiableOn ℝ U (Set.Ioi 0))
    {f F H : Ω → ℝ} {lam₀ : ℝ} (h_exp_int : Integrable (fun y ↦ Real.exp (-1 / f y)) m)
    (hf_pos : ∀ᵐ x ∂m, 0 < f x) (hF_pos : ∀ᵐ x ∂m, 0 < F x) (hH_pos : ∀ᵐ x ∂m, 0 < H x)
    (hF_price : price m F = 1) (hH_price : price m H = 1)
    (h_risk : specificRisk m (dualRiskProduct m f) H = specificRisk m (dualRiskProduct m f) F)
    (hφF_int : Integrable (fun x ↦ dualDiv U (F x)) m)
    (hφH_int : Integrable (fun x ↦ dualDiv U (H x)) m)
    (hSF_int : Integrable (fun x ↦ F x * Real.log (dualRiskProduct m f x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (dualRiskProduct m f x)) m)
    (hEL : ∀ᵐ x ∂m, f x * deriv U (F x) = lam₀) :
    InformationTheory.fDiv (dualDiv U) (impliedMeasure m F) m ≤
      InformationTheory.fDiv (dualDiv U) (impliedMeasure m H) m :=
  fDiv_impliedMeasure_le_of_eulerLagrange m (convexOn_dualDiv hU_conc) (dualDiv_one U)
    (differentiableOn_dualDiv hU_diff) hF_pos hH_pos hF_price hH_price rfl h_risk
    hφF_int hφH_int hSF_int hSH_int
    (investment_to_pureHedge_eulerLagrange m h_exp_int hf_pos
      (hF_pos.mono fun _ hx ↦ hU_diff.differentiableAt (Ioi_mem_nhds hx)) hEL)

/-- Investment → Hedge uniqueness in `InformationTheory.fDiv` form (`H =ᵐ[m] F`): for a
probability market measure `m` and strictly concave `U`, any unit-price positive payoff `H` with
specific risk `specificRisk m (dualRiskProduct m f) F` and no larger `InformationTheory.fDiv`
coincides `m`-a.e. with the rational investment `F`. -/
theorem investment_to_pureHedge_fDiv_unique (m : Measure Ω) [IsProbabilityMeasure m]
    {U : ℝ → ℝ} (hU_sconc : StrictConcaveOn ℝ (Set.Ioi 0) U)
    (hU_diff : DifferentiableOn ℝ U (Set.Ioi 0)) {f F H : Ω → ℝ} {lam₀ : ℝ}
    (h_exp_int : Integrable (fun y ↦ Real.exp (-1 / f y)) m)
    (hf_pos : ∀ᵐ x ∂m, 0 < f x) (hF_pos : ∀ᵐ x ∂m, 0 < F x) (hH_pos : ∀ᵐ x ∂m, 0 < H x)
    (hF_price : price m F = 1) (hH_price : price m H = 1)
    (h_risk : specificRisk m (dualRiskProduct m f) H = specificRisk m (dualRiskProduct m f) F)
    (hφF_int : Integrable (fun x ↦ dualDiv U (F x)) m)
    (hφH_int : Integrable (fun x ↦ dualDiv U (H x)) m)
    (hSF_int : Integrable (fun x ↦ F x * Real.log (dualRiskProduct m f x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (dualRiskProduct m f x)) m)
    (hEL : ∀ᵐ x ∂m, f x * deriv U (F x) = lam₀)
    (hle : InformationTheory.fDiv (dualDiv U) (impliedMeasure m H) m ≤
      InformationTheory.fDiv (dualDiv U) (impliedMeasure m F) m) :
    H =ᵐ[m] F :=
  fDiv_impliedMeasure_eq_of_strictConvex m (strictConvexOn_dualDiv hU_sconc) (dualDiv_one U)
    (differentiableOn_dualDiv hU_diff) hF_pos hH_pos hF_price hH_price rfl h_risk
    hφF_int hφH_int hSF_int hSH_int
    (investment_to_pureHedge_eulerLagrange m h_exp_int hf_pos
      (hF_pos.mono fun _ hx ↦ hU_diff.differentiableAt (Ioi_mem_nhds hx)) hEL) hle

/-- Converse Hedge → Investment equivalence: any payoff `H` satisfying the dual pure-hedge
Euler–Lagrange equation with multipliers `(lam₀ * log Z, lam₀)` maximizes `expectedUtility m f U`
among unit-price positive payoffs and coincides `m`-a.e. with any optimal investment `F`. -/
theorem pureHedge_to_investment_unique (m : Measure Ω) [NeZero m]
    {U : ℝ → ℝ} (hU_sconc : StrictConcaveOn ℝ (Set.Ioi 0) U)
    (hU_diff : DifferentiableOn ℝ U (Set.Ioi 0)) {f F H : Ω → ℝ} {lam₀ : ℝ}
    (h_exp_int : Integrable (fun y ↦ Real.exp (-1 / f y)) m)
    (hf_pos : ∀ᵐ x ∂m, 0 < f x) (hF_pos : ∀ᵐ x ∂m, 0 < F x) (hH_pos : ∀ᵐ x ∂m, 0 < H x)
    (hF_price : price m F = 1) (hH_price : price m H = 1)
    (hUF_int : Integrable (fun x ↦ f x * U (F x)) m)
    (hUH_int : Integrable (fun x ↦ f x * U (H x)) m)
    (hEL_F : ∀ᵐ x ∂m, f x * deriv U (F x) = lam₀)
    (hEL_H : ∀ᵐ x ∂m, deriv (dualDiv U) (H x) =
      lam₀ * Real.log (price m (fun y ↦ Real.exp (-1 / f y))) +
        lam₀ * Real.log (dualRiskProduct m f x)) :
    expectedUtility m f U F ≤ expectedUtility m f U H ∧ H =ᵐ[m] F := by
  have hEL_inv : ∀ᵐ x ∂m, f x * deriv U (H x) = lam₀ := by
    filter_upwards [hf_pos, hH_pos, hEL_H] with x hfx hHx hxEL
    rw [deriv_dualDiv (hU_diff.differentiableAt (Ioi_mem_nhds hHx)),
      log_dualRiskProduct m h_exp_int x] at hxEL
    have h_rhs : lam₀ * Real.log (price m (fun y ↦ Real.exp (-1 / f y))) +
        lam₀ * (-1 / f x - Real.log (price m (fun y ↦ Real.exp (-1 / f y)))) = -(lam₀ / f x) := by
      ring
    rw [h_rhs] at hxEL
    rw [neg_injective hxEL, mul_div_cancel₀ _ hfx.ne']
  have hmax := pureInvestment_isMax_of_eulerLagrange m hU_sconc.concaveOn hU_diff
    (hf_pos.mono fun _ h ↦ h.le) hH_pos hF_pos hH_price hF_price hUH_int hUF_int hEL_inv
  exact ⟨hmax, pureInvestment_unique_of_strictConcave m hU_sconc hU_diff
    hf_pos hF_pos hH_pos hF_price hH_price hUF_int hUH_int hEL_F hmax⟩

/-- Investment–pure-hedge equivalence at the minimum: any unit-price positive payoff `H` achieving
no larger dual `φ`-divergence than an optimal investment `F` at the same dual specific risk
coincides `m`-a.e. with `F` and achieves the same expected utility. -/
theorem investment_eq_pureHedge_of_isMin (m : Measure Ω) [NeZero m]
    {U : ℝ → ℝ} (hU_sconc : StrictConcaveOn ℝ (Set.Ioi 0) U)
    (hU_diff : DifferentiableOn ℝ U (Set.Ioi 0)) {f F H : Ω → ℝ} {lam₀ : ℝ}
    (h_exp_int : Integrable (fun y ↦ Real.exp (-1 / f y)) m)
    (hf_pos : ∀ᵐ x ∂m, 0 < f x) (hF_pos : ∀ᵐ x ∂m, 0 < F x) (hH_pos : ∀ᵐ x ∂m, 0 < H x)
    (hF_price : price m F = 1) (hH_price : price m H = 1)
    (h_risk : specificRisk m (dualRiskProduct m f) H = specificRisk m (dualRiskProduct m f) F)
    (hφF_int : Integrable (fun x ↦ dualDiv U (F x)) m)
    (hφH_int : Integrable (fun x ↦ dualDiv U (H x)) m)
    (hSF_int : Integrable (fun x ↦ F x * Real.log (dualRiskProduct m f x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (dualRiskProduct m f x)) m)
    (hEL : ∀ᵐ x ∂m, f x * deriv U (F x) = lam₀)
    (hle : phiDivergence m (dualDiv U) H ≤ phiDivergence m (dualDiv U) F) :
    H =ᵐ[m] F ∧ expectedUtility m f U H = expectedUtility m f U F := by
  have h_ae := investment_to_pureHedge_unique m hU_sconc hU_diff h_exp_int hf_pos hF_pos hH_pos
    hF_price hH_price h_risk hφF_int hφH_int hSF_int hSH_int hEL hle
  refine ⟨h_ae, integral_congr_ae (h_ae.mono fun x hx ↦ by dsimp only; rw [hx])⟩

end HedgeInvestmentDuality

end Papers.arxiv_2206_08753

end
