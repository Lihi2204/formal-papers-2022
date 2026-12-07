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
public import Papers.arxiv_2206_08753.Duality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Partially Hedged (Risk-Constrained) Investment Products

Formalization in Lean 4 under standard Lean axioms of Section 5.4 and Appendix A.8.5 of
Andrei N. Soklakov, *Information Geometry of Risks and Returns* (`arXiv:2206.08753v3`, 2022):
risk-constrained expected-utility maximization for partially hedged investment products,
automatic positivity of the unit-price Lagrange multiplier `ν` and of `1 + α_r ln S`, the
log-utility Euler–Lagrange identity, modified relative risk aversion `R*`, and the
risk-constrained payoff elasticity equation.

## Main declarations

- Partially hedged investment products:
  `exists_lagrangeMultipliers_riskConstrainedInvestment`,
  `riskConstrainedInvestment_isMax_of_eulerLagrange`,
  `riskConstrainedInvestment_unique_of_strictConcave`,
  `riskConstrainedInvestment_nu_pos`, `riskConstrainedInvestment_one_add_alpha_log_pos`.
- Modified relative risk aversion and payoff elasticity:
  `riskConstrainedInvestment_eulerLagrange_logUtility`, `modifiedRRA`, `modifiedRRA_def`,
  `modifiedRRA_apply`, `modifiedRRA_zero`,
  `riskConstrainedPayoffElasticity_mul_arrowPrattRRA_eq`,
  `riskConstrainedPayoffElasticity_eq`, `riskConstrainedPayoffElasticity_param_eq`,
  `riskConstrainedPayoffElasticity_of_add`, `riskConstrainedPayoffElasticity_param_of_add`.

## Source correspondence

- `QS_Risk_and_Return_v18_SSRN.tex`:
  - Section 5.4 and
    Appendix A.8.5:
    `exists_lagrangeMultipliers_riskConstrainedInvestment`,
    `riskConstrainedInvestment_isMax_of_eulerLagrange`,
    `riskConstrainedInvestment_unique_of_strictConcave`, `riskConstrainedInvestment_nu_pos`,
    `riskConstrainedInvestment_one_add_alpha_log_pos`,
    `riskConstrainedInvestment_eulerLagrange_logUtility`, `modifiedRRA`, `modifiedRRA_zero`,
    `riskConstrainedPayoffElasticity_mul_arrowPrattRRA_eq`,
    `riskConstrainedPayoffElasticity_eq`, `riskConstrainedPayoffElasticity_param_eq`,
    `riskConstrainedPayoffElasticity_of_add`, `riskConstrainedPayoffElasticity_param_of_add`.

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

end Helpers

section PartiallyHedgedInvestments

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma riskConstrained_constraints_prep {m : Measure Ω} {S F F' : Ω → ℝ} {r : ℝ}
    (hF_pos : ∀ᵐ x ∂m, 0 < F x) (hF'_pos : ∀ᵐ x ∂m, 0 < F' x)
    (hF_price : price m F = 1) (hF'_price : price m F' = 1)
    (hF_risk : specificRisk m S F = r) (hF'_risk : specificRisk m S F' = r)
    (hSF_int : Integrable (fun x ↦ F x * Real.log (S x)) m)
    (hSF'_int : Integrable (fun x ↦ F' x * Real.log (S x)) m) :
    (∫ x, (1 : ℝ) * F' x ∂m = ∫ x, (1 : ℝ) * F x ∂m) ∧
      (∫ x, Real.log (S x) * F' x ∂m = ∫ x, Real.log (S x) * F x ∂m) ∧
      Integrable (fun x ↦ (1 : ℝ) * F x) m ∧ Integrable (fun x ↦ (1 : ℝ) * F' x) m ∧
      Integrable (fun x ↦ Real.log (S x) * F x) m ∧
      Integrable (fun x ↦ Real.log (S x) * F' x) m := by
  have hF_int : Integrable F m := integrable_of_integral_eq_one hF_price
  have hF'_int : Integrable F' m := integrable_of_integral_eq_one hF'_price
  have hg₀_eq : ∫ x, (1 : ℝ) * F' x ∂m = ∫ x, (1 : ℝ) * F x ∂m := by
    simpa [price_apply] using hF'_price.trans hF_price.symm
  have h_log_eq : ∫ x, Real.log (S x) ∂(impliedMeasure m F') =
      ∫ x, Real.log (S x) ∂(impliedMeasure m F) := by
    have h1 := hF_risk; have h2 := hF'_risk
    rw [specificRisk_apply, distRisk_apply] at h1 h2; linarith
  have hg₁_eq : ∫ x, Real.log (S x) * F' x ∂m = ∫ x, Real.log (S x) * F x ∂m := by
    have h1 : ∫ x, Real.log (S x) ∂(impliedMeasure m F) = ∫ x, F x * Real.log (S x) ∂m := by
      rw [integral_impliedMeasure m hF_int.aemeasurable (hF_pos.mono fun _ h ↦ h.le),
        hF_price, div_one]
    have h2 : ∫ x, Real.log (S x) ∂(impliedMeasure m F') = ∫ x, F' x * Real.log (S x) ∂m := by
      rw [integral_impliedMeasure m hF'_int.aemeasurable (hF'_pos.mono fun _ h ↦ h.le),
        hF'_price, div_one]
    simpa [mul_comm] using h2.symm.trans (h_log_eq.trans h1)
  exact ⟨hg₀_eq, hg₁_eq, by simpa using hF_int, by simpa using hF'_int,
    by simpa [mul_comm] using hSF_int, by simpa [mul_comm] using hSF'_int⟩

/-- Euler–Lagrange necessity for a local maximizer of `expectedUtility m f U` subject to unit
price `price m F = 1` and risk constraint `specificRisk m S F = r` under relative perturbations
of a strictly positive payoff `F`. -/
theorem exists_lagrangeMultipliers_riskConstrainedInvestment (m : Measure Ω)
    {U : ℝ → ℝ} {f S F : Ω → ℝ} {r : ℝ}
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1)
    (hf_meas : AEStronglyMeasurable f m) (hF_meas : Measurable F) (hF_pos : ∀ᵐ x ∂m, 0 < F x)
    (hF_price : price m F = 1) (hF_risk : specificRisk m S F = r)
    (hUF_int : Integrable (fun x ↦ f x * U (F x)) m)
    (hSF_int : Integrable (fun x ↦ F x * Real.log (S x)) m)
    (hmax : ∀ F' : Ω → ℝ, Measurable F' → (∀ᵐ x ∂m, 0 < F' x) →
      (∀ᵐ x ∂m, |F' x - F x| ≤ ε₀ * F x) → Integrable (fun x ↦ f x * U (F' x)) m →
      price m F' = 1 → specificRisk m S F' = r →
      expectedUtility m f U F' ≤ expectedUtility m f U F)
    (hU_deriv : ∀ᵐ x ∂m,
      ∀ y ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x), HasDerivAt U (deriv U y) y)
    (hU'_meas : AEStronglyMeasurable (fun x ↦ deriv U (F x)) m)
    {bound : Ω → ℝ} (hbound_int : Integrable bound m)
    (hbound : ∀ᵐ x ∂m,
      ∀ y ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x), |f x * deriv U y * F x| ≤ bound x) :
    ∃ ν ρ : ℝ, ∀ᵐ x ∂m, f x * deriv U (F x) = ν + ρ * Real.log (S x) := by
  have hF_int : Integrable F m := integrable_of_integral_eq_one hF_price
  have hF_nn : ∀ᵐ x ∂m, 0 ≤ F x := hF_pos.mono fun _ hx ↦ hx.le
  have hg₀F : Integrable (fun x ↦ (1 : ℝ) * F x) m := by simpa using hF_int
  have hg₁F : Integrable (fun x ↦ Real.log (S x) * F x) m := by simpa [mul_comm] using hSF_int
  have hmax' : ∀ F' : Ω → ℝ, Measurable F' → (∀ᵐ x ∂m, 0 < F' x) →
      (∀ᵐ x ∂m, |F' x - F x| ≤ ε₀ * F x) → Integrable (fun x ↦ f x * U (F' x)) m →
      ∫ x, (1 : ℝ) * F' x ∂m = ∫ x, (1 : ℝ) * F x ∂m →
      ∫ x, Real.log (S x) * F' x ∂m = ∫ x, Real.log (S x) * F x ∂m →
      ∫ x, f x * U (F' x) ∂m ≤ ∫ x, f x * U (F x) ∂m := by
    intro F' h1 h2 h3 h4 hg₀ hg₁
    have hF'_price : price m F' = 1 := by
      rw [price_apply]
      simpa [← price_apply, hF_price] using hg₀
    have hF'_int : Integrable F' m := integrable_of_integral_eq_one hF'_price
    have hF'_risk : specificRisk m S F' = r := by
      rw [specificRisk_apply, distRisk_apply,
        integral_impliedMeasure m hF'_int.aemeasurable (h2.mono fun _ hx ↦ hx.le),
        hF'_price, div_one,
        show (∫ x, F' x * Real.log (S x) ∂m) = ∫ x, F x * Real.log (S x) ∂m from by
          simpa [mul_comm] using hg₁,
        ← div_one (∫ x, F x * Real.log (S x) ∂m), ← hF_price,
        ← integral_impliedMeasure m hF_int.aemeasurable hF_nn,
        ← distRisk_apply, ← specificRisk_apply, hF_risk]
    exact hmax F' h1 h2 h3 h4 hF'_price hF'_risk
  have hderiv : ∀ᵐ x ∂m, ∀ y ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x),
      HasDerivAt (fun z ↦ f x * U z) (f x * deriv U y) y :=
    hU_deriv.mono fun x hx y hy ↦ (hx y hy).const_mul (f x)
  obtain ⟨ν, ρ, hEL⟩ := exists_lagrangeMultipliers_of_isLocalMax_integral m
    hε₀_pos hε₀_lt hF_meas hF_pos hg₀F hg₁F hUF_int
    (fun _ ↦ hf_meas.mul_const _) hmax' hderiv (hf_meas.mul hU'_meas) hbound_int hbound
  exact ⟨ν, ρ, hEL.mono fun x hx ↦ by simpa using hx⟩

/-- Global optimality of an Euler–Lagrange critical point maximizing `expectedUtility m f U`
subject to `price m F = 1` and `specificRisk m S F = r` when `U` is concave on `(0, ∞)`. -/
theorem riskConstrainedInvestment_isMax_of_eulerLagrange (m : Measure Ω)
    {U : ℝ → ℝ} (hU_conc : ConcaveOn ℝ (Set.Ioi 0) U)
    (hU_diff : DifferentiableOn ℝ U (Set.Ioi 0))
    {f S F F' : Ω → ℝ} {ν ρ r : ℝ}
    (hf_nn : ∀ᵐ x ∂m, 0 ≤ f x) (hF_pos : ∀ᵐ x ∂m, 0 < F x) (hF'_pos : ∀ᵐ x ∂m, 0 < F' x)
    (hF_price : price m F = 1) (hF'_price : price m F' = 1)
    (hF_risk : specificRisk m S F = r) (hF'_risk : specificRisk m S F' = r)
    (hUF_int : Integrable (fun x ↦ f x * U (F x)) m)
    (hUF'_int : Integrable (fun x ↦ f x * U (F' x)) m)
    (hSF_int : Integrable (fun x ↦ F x * Real.log (S x)) m)
    (hSF'_int : Integrable (fun x ↦ F' x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, f x * deriv U (F x) = ν + ρ * Real.log (S x)) :
    expectedUtility m f U F' ≤ expectedUtility m f U F := by
  obtain ⟨hg₀_eq, hg₁_eq, hg₀F, hg₀F', hg₁F, hg₁F'⟩ :=
    riskConstrained_constraints_prep hF_pos hF'_pos hF_price hF'_price hF_risk hF'_risk
      hSF_int hSF'_int
  exact isMax_integral_of_eulerLagrange
    (L := fun x y ↦ f x * U y) (L' := fun x y ↦ f x * deriv U y)
    (g₀ := fun _ ↦ 1) (g₁ := fun x ↦ Real.log (S x)) (D := Set.Ioi 0) (c₀ := ν) (c₁ := ρ)
    (hf_nn.mono fun x hx ↦ hU_conc.smul hx) hF_pos hF'_pos
    (hF_pos.mono fun x hx ↦ (hU_diff.differentiableAt (Ioi_mem_nhds hx)).hasDerivAt.const_mul _)
    (hEL.mono fun x hx ↦ by simpa using hx) hg₀_eq hg₁_eq
    hUF_int hUF'_int hg₀F hg₀F' hg₁F hg₁F'

/-- `m`-a.e. uniqueness of the risk-constrained investment maximizer when `U` is strictly concave
on `(0, ∞)` and `0 < f x` `m`-a.e. -/
theorem riskConstrainedInvestment_unique_of_strictConcave (m : Measure Ω)
    {U : ℝ → ℝ} (hU_sconc : StrictConcaveOn ℝ (Set.Ioi 0) U)
    (hU_diff : DifferentiableOn ℝ U (Set.Ioi 0))
    {f S F F' : Ω → ℝ} {ν ρ r : ℝ}
    (hf_pos : ∀ᵐ x ∂m, 0 < f x) (hF_pos : ∀ᵐ x ∂m, 0 < F x) (hF'_pos : ∀ᵐ x ∂m, 0 < F' x)
    (hF_price : price m F = 1) (hF'_price : price m F' = 1)
    (hF_risk : specificRisk m S F = r) (hF'_risk : specificRisk m S F' = r)
    (hUF_int : Integrable (fun x ↦ f x * U (F x)) m)
    (hUF'_int : Integrable (fun x ↦ f x * U (F' x)) m)
    (hSF_int : Integrable (fun x ↦ F x * Real.log (S x)) m)
    (hSF'_int : Integrable (fun x ↦ F' x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, f x * deriv U (F x) = ν + ρ * Real.log (S x))
    (hle : expectedUtility m f U F ≤ expectedUtility m f U F') :
    F' =ᵐ[m] F := by
  obtain ⟨hg₀_eq, hg₁_eq, hg₀F, hg₀F', hg₁F, hg₁F'⟩ :=
    riskConstrained_constraints_prep hF_pos hF'_pos hF_price hF'_price hF_risk hF'_risk
      hSF_int hSF'_int
  exact eq_ae_of_isMax_strictConcave_integral
    (L := fun x y ↦ f x * U y) (L' := fun x y ↦ f x * deriv U y)
    (g₀ := fun _ ↦ 1) (g₁ := fun x ↦ Real.log (S x)) (D := Set.Ioi 0) (c₀ := ν) (c₁ := ρ)
    (hf_pos.mono fun x hx ↦ strictConcaveOn_const_mul hU_sconc hx) hF_pos hF'_pos
    (hF_pos.mono fun x hx ↦ (hU_diff.differentiableAt (Ioi_mem_nhds hx)).hasDerivAt.const_mul _)
    (hEL.mono fun x hx ↦ by simpa using hx) hg₀_eq hg₁_eq
    hUF_int hUF'_int hg₀F hg₀F' hg₁F hg₁F' hle

/-- Automatic positivity `0 < ν` of the unit-price Lagrange multiplier in risk-constrained
expected utility maximization whenever `price m S = 1` and `0 < f(x) U'(F(x))` `m`-a.e. -/
theorem riskConstrainedInvestment_nu_pos (m : Measure Ω) [IsProbabilityMeasure m]
    {U : ℝ → ℝ} {f S F : Ω → ℝ} {ν ρ : ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m) (hS_price : price m S = 1)
    (h_pos : ∀ᵐ x ∂m, 0 < f x * deriv U (F x))
    (hEL : ∀ᵐ x ∂m, f x * deriv U (F x) = ν + ρ * Real.log (S x)) :
    0 < ν := by
  have h_all : ∀ᵐ x ∂m, 0 < S x ∧ 0 < ν + ρ * Real.log (S x) := by
    filter_upwards [hS_pos, h_pos, hEL] with x hSx hpx hxEL
    exact ⟨hSx, hxEL ▸ hpx⟩
  rcases lt_trichotomy ρ 0 with hρ_neg | rfl | hρ_pos
  · by_cases h_le : ∀ᵐ x ∂m, S x ≤ 1
    · have h_zero : ∫ x, (1 - S x) ∂m = 0 := by
        rw [integral_sub (integrable_const 1) hS_int, integral_const, probReal_univ,
          smul_eq_mul, one_mul, ← price_apply, hS_price, sub_self]
      have h_ae1 := (integral_eq_zero_iff_of_nonneg_ae
        (h_le.mono fun _ hx ↦ sub_nonneg.mpr hx) ((integrable_const 1).sub hS_int)).mp h_zero
      obtain ⟨x, ⟨_, hx⟩, hx1⟩ := (h_all.and h_ae1).exists
      rwa [← sub_eq_zero.mp hx1, Real.log_one, mul_zero, add_zero] at hx
    · have hex : ∃ x, (0 < S x ∧ 0 < ν + ρ * Real.log (S x)) ∧ 1 < S x := by
        by_contra! h_imp; exact h_le (h_all.mono h_imp)
      obtain ⟨x, ⟨_, hx⟩, hx1⟩ := hex
      linarith [mul_neg_of_neg_of_pos hρ_neg (Real.log_pos hx1)]
  · obtain ⟨x, _, hx⟩ := h_all.exists; simpa using hx
  · by_cases h_ge : ∀ᵐ x ∂m, 1 ≤ S x
    · have h_zero : ∫ x, (S x - 1) ∂m = 0 := by
        rw [integral_sub hS_int (integrable_const 1), ← price_apply, hS_price,
          integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
      have h_ae1 := (integral_eq_zero_iff_of_nonneg_ae
        (h_ge.mono fun _ hx ↦ sub_nonneg.mpr hx) (hS_int.sub (integrable_const 1))).mp h_zero
      obtain ⟨x, ⟨_, hx⟩, hx1⟩ := (h_all.and h_ae1).exists
      rwa [sub_eq_zero.mp hx1, Real.log_one, mul_zero, add_zero] at hx
    · have hex : ∃ x, (0 < S x ∧ 0 < ν + ρ * Real.log (S x)) ∧ S x < 1 := by
        by_contra! h_imp; exact h_ge (h_all.mono h_imp)
      obtain ⟨x, ⟨hSx, hx⟩, hx1⟩ := hex
      linarith [mul_neg_of_pos_of_neg hρ_pos (Real.log_neg hSx hx1)]

/-- Automatic positivity `0 < 1 + (ρ / ν) * Real.log (S x)` `m`-a.e. in risk-constrained
expected utility maximization whenever `price m S = 1` and `0 < f(x) U'(F(x))` `m`-a.e. -/
theorem riskConstrainedInvestment_one_add_alpha_log_pos (m : Measure Ω)
    [IsProbabilityMeasure m] {U : ℝ → ℝ} {f S F : Ω → ℝ} {ν ρ : ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m) (hS_price : price m S = 1)
    (h_pos : ∀ᵐ x ∂m, 0 < f x * deriv U (F x))
    (hEL : ∀ᵐ x ∂m, f x * deriv U (F x) = ν + ρ * Real.log (S x)) :
    ∀ᵐ x ∂m, 0 < 1 + (ρ / ν) * Real.log (S x) := by
  have hν : 0 < ν := riskConstrainedInvestment_nu_pos m hS_pos hS_int hS_price h_pos hEL
  filter_upwards [h_pos, hEL] with x hpx hxEL
  have h_mul : 0 < ν * (1 + (ρ / ν) * Real.log (S x)) := by
    have h_eq : ν * (1 + (ρ / ν) * Real.log (S x)) = ν + ρ * Real.log (S x) := by
      field_simp [hν.ne']
    rwa [h_eq, ← hxEL]
  exact pos_of_mul_pos_right h_mul hν.le

end PartiallyHedgedInvestments

section PartiallyHedgedElasticity

/-- Log-utility Euler–Lagrange identity
`F(x) = (u'(ln F(x)) / (ν (1 + α_r ln S(x)))) f(x)` where `u = logUtility U`. -/
theorem riskConstrainedInvestment_eulerLagrange_logUtility {Ω : Type*} {U : ℝ → ℝ}
    {f S F : Ω → ℝ} {ν α_r : ℝ} {x : Ω} (hF_pos : 0 < F x) (hU : DifferentiableAt ℝ U (F x))
    (hν : ν ≠ 0) (h_denom : 1 + α_r * Real.log (S x) ≠ 0)
    (hEL : f x * deriv U (F x) = ν * (1 + α_r * Real.log (S x))) :
    F x = (deriv (logUtility U) (Real.log (F x)) /
      (ν * (1 + α_r * Real.log (S x)))) * f x := by
  have hexp : HasDerivAt Real.exp (F x) (Real.log (F x)) := by
    simpa [Real.exp_log hF_pos] using Real.hasDerivAt_exp (Real.log (F x))
  have hU_exp : HasDerivAt U (deriv U (F x)) (Real.exp (Real.log (F x))) := by
    simpa [Real.exp_log hF_pos] using hU.hasDerivAt
  have hu : HasDerivAt (logUtility U) (deriv U (F x) * F x) (Real.log (F x)) :=
    hU_exp.comp (Real.log (F x)) hexp
  rw [hu.deriv]
  have h_mul : deriv U (F x) * f x = ν * (1 + α_r * Real.log (S x)) := by rw [mul_comm, hEL]
  have h_prod_ne : ν * (1 + α_r * Real.log (S x)) ≠ 0 := mul_ne_zero hν h_denom
  calc F x = (F x * (deriv U (F x) * f x)) / (ν * (1 + α_r * Real.log (S x))) := by
        rw [h_mul, mul_div_cancel_right₀ _ h_prod_ne]
    _ = (deriv U (F x) * F x / (ν * (1 + α_r * Real.log (S x)))) * f x := by ring

/-- Modified relative risk aversion
`R*(x) = R(F(x)) / (1 - d ln(1 + α_r ln S(x)) / d ln f(x))` for partially hedged
investment products. -/
noncomputable def modifiedRRA (U S f F : ℝ → ℝ) (α_r x : ℝ) : ℝ :=
  arrowPrattRRA U (F x) /
    (1 - deriv (fun y ↦ Real.log (1 + α_r * Real.log (S y))) x /
      deriv (fun y ↦ Real.log (f y)) x)

/-- Definitional unfolding of `modifiedRRA`. -/
theorem modifiedRRA_def (U S f F : ℝ → ℝ) (α_r : ℝ) :
    modifiedRRA U S f F α_r = fun x ↦
      arrowPrattRRA U (F x) /
        (1 - deriv (fun y ↦ Real.log (1 + α_r * Real.log (S y))) x /
          deriv (fun y ↦ Real.log (f y)) x) := rfl

/-- Pointwise evaluation formula for `modifiedRRA`. -/
@[simp, grind =]
theorem modifiedRRA_apply (U S f F : ℝ → ℝ) (α_r x : ℝ) :
    modifiedRRA U S f F α_r x =
      arrowPrattRRA U (F x) /
        (1 - deriv (fun y ↦ Real.log (1 + α_r * Real.log (S y))) x /
          deriv (fun y ↦ Real.log (f y)) x) := rfl

/-- At `α_r = 0` (no active risk-constraint adjustment), `modifiedRRA` reduces to
`arrowPrattRRA`. -/
theorem modifiedRRA_zero (U S f F : ℝ → ℝ) (x : ℝ) :
    modifiedRRA U S f F 0 x = arrowPrattRRA U (F x) := by
  simp [modifiedRRA_apply]

/-- Division-free risk-constrained payoff elasticity identity
`R(F(x)) * (d ln F / d ln f) = 1 - d ln(1 + α_r ln S) / d ln f` at `x : ℝ` when
`f(y) U'(F(y)) = ν (1 + α_r ln S(y))` in a neighborhood of `x`. -/
theorem riskConstrainedPayoffElasticity_mul_arrowPrattRRA_eq {U S f F : ℝ → ℝ} {ν α_r x : ℝ}
    (hF_pos : 0 < F x) (hf_pos : 0 < f x) (hS_pos : 0 < S x)
    (h_arg_pos : 0 < 1 + α_r * Real.log (S x))
    (hF_diff : DifferentiableAt ℝ F x) (hf_diff : DifferentiableAt ℝ f x)
    (hS_diff : DifferentiableAt ℝ S x) (hf'_ne : deriv f x ≠ 0)
    (hU'_diff : DifferentiableAt ℝ (deriv U) (F x)) (hU'_ne : deriv U (F x) ≠ 0)
    (hEL : ∀ᶠ y in 𝓝 x, f y * deriv U (F y) = ν * (1 + α_r * Real.log (S y))) :
    arrowPrattRRA U (F x) *
        (deriv (fun y ↦ Real.log (F y)) x / deriv (fun y ↦ Real.log (f y)) x) =
      1 - deriv (fun y ↦ Real.log (1 + α_r * Real.log (S y))) x /
        deriv (fun y ↦ Real.log (f y)) x := by
  have hd_inner : HasDerivAt (fun y ↦ 1 + α_r * Real.log (S y))
      (α_r * (deriv S x / S x)) x := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_log_comp hS_pos hS_diff.hasDerivAt).const_mul α_r).const_add 1
  have hd_log_arg : HasDerivAt (fun y ↦ Real.log (1 + α_r * Real.log (S y)))
      (α_r * (deriv S x / S x) / (1 + α_r * Real.log (S x))) x :=
    hasDerivAt_log_comp h_arg_pos hd_inner
  have hd_lhs : HasDerivAt (fun y ↦ f y * deriv U (F y))
      (deriv f x * deriv U (F x) + f x * (deriv (deriv U) (F x) * deriv F x)) x :=
    hf_diff.hasDerivAt.mul (hU'_diff.hasDerivAt.comp x hF_diff.hasDerivAt)
  have h_deriv_eq : deriv f x * deriv U (F x) + f x * (deriv (deriv U) (F x) * deriv F x) =
      ν * (α_r * (deriv S x / S x)) :=
    (hd_lhs.congr_of_eventuallyEq (EventuallyEq.symm hEL)).unique (hd_inner.const_mul ν)
  have h0 : f x * deriv U (F x) = ν * (1 + α_r * Real.log (S x)) :=
    Eventually.self_of_nhds (x := x) hEL
  have hd_clear :
      (deriv f x * deriv U (F x) + f x * deriv (deriv U) (F x) * deriv F x) * S x =
        ν * α_r * deriv S x := by
    calc (deriv f x * deriv U (F x) + f x * deriv (deriv U) (F x) * deriv F x) * S x
        = (deriv f x * deriv U (F x) + f x * (deriv (deriv U) (F x) * deriv F x)) * S x := by ring
      _ = ν * (α_r * (deriv S x / S x)) * S x := by rw [h_deriv_eq]
      _ = ν * α_r * deriv S x := by field_simp [hS_pos.ne']
  rw [arrowPrattRRA_apply, (hasDerivAt_log_comp hF_pos hF_diff.hasDerivAt).deriv,
    (hasDerivAt_log_comp hf_pos hf_diff.hasDerivAt).deriv, hd_log_arg.deriv]
  field_simp [hF_pos.ne', hf_pos.ne', hS_pos.ne', h_arg_pos.ne', hf'_ne, hU'_ne]
  linear_combination
    α_r * deriv S x * h0 - (1 + α_r * Real.log (S x)) * hd_clear

/-- Risk-constrained payoff elasticity equation `d ln F / d ln f = 1 / R*` at `x : ℝ` when
`f(y) U'(F(y)) = ν (1 + α_r ln S(y))` in a neighborhood of `x` and the denominator of `R*` is
nonzero (`d ln(1 + α_r ln S) / dx ≠ d ln f / dx`). -/
theorem riskConstrainedPayoffElasticity_eq {U S f F : ℝ → ℝ} {ν α_r x : ℝ}
    (hF_pos : 0 < F x) (hf_pos : 0 < f x) (hS_pos : 0 < S x)
    (h_arg_pos : 0 < 1 + α_r * Real.log (S x))
    (hF_diff : DifferentiableAt ℝ F x) (hf_diff : DifferentiableAt ℝ f x)
    (hS_diff : DifferentiableAt ℝ S x) (hf'_ne : deriv f x ≠ 0)
    (hU'_diff : DifferentiableAt ℝ (deriv U) (F x))
    (hU'_ne : deriv U (F x) ≠ 0) (hU''_ne : deriv (deriv U) (F x) ≠ 0)
    (h_denom_ne : deriv (fun y ↦ Real.log (1 + α_r * Real.log (S y))) x ≠
      deriv (fun y ↦ Real.log (f y)) x)
    (hEL : ∀ᶠ y in 𝓝 x, f y * deriv U (F y) = ν * (1 + α_r * Real.log (S y))) :
    deriv (fun y ↦ Real.log (F y)) x / deriv (fun y ↦ Real.log (f y)) x =
      (modifiedRRA U S f F α_r x)⁻¹ := by
  have hdf_ne : deriv (fun y ↦ Real.log (f y)) x ≠ 0 := by
    rw [(hasDerivAt_log_comp hf_pos hf_diff.hasDerivAt).deriv]
    exact div_ne_zero hf'_ne hf_pos.ne'
  have hD_ne :
      1 - deriv (fun y ↦ Real.log (1 + α_r * Real.log (S y))) x /
        deriv (fun y ↦ Real.log (f y)) x ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ h_denom_ne ((div_eq_one_iff_eq hdf_ne).mp h.symm)
  have hR_ne : arrowPrattRRA U (F x) ≠ 0 := by
    rw [arrowPrattRRA_apply]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hF_pos.ne') hU''_ne) hU'_ne
  have h_mul := riskConstrainedPayoffElasticity_mul_arrowPrattRRA_eq
    hF_pos hf_pos hS_pos h_arg_pos hF_diff hf_diff hS_diff hf'_ne hU'_diff hU'_ne hEL
  have h_eq_div : deriv (fun y ↦ Real.log (F y)) x / deriv (fun y ↦ Real.log (f y)) x =
      (1 - deriv (fun y ↦ Real.log (1 + α_r * Real.log (S y))) x /
        deriv (fun y ↦ Real.log (f y)) x) / arrowPrattRRA U (F x) :=
    (eq_div_iff hR_ne).mpr (by rw [mul_comm]; exact h_mul)
  rw [h_eq_div, modifiedRRA_apply]
  refine eq_inv_of_mul_eq_one_right ?_
  field_simp [hR_ne, hD_ne]

/-- Likelihood-parameterized risk-constrained payoff elasticity equation `d ln Φ / d ln s = 1 / R*`
when `s ↦ (Φ s, S_map s)` satisfies `s U'(Φ s) = ν (1 + α_r ln S_map(s))` near `s₀ > 0` and
`d ln(1 + α_r ln S_map) / ds ≠ s₀⁻¹` at `s₀`. -/
theorem riskConstrainedPayoffElasticity_param_eq {U S_map Φ : ℝ → ℝ} {ν α_r s₀ : ℝ}
    (hs₀ : 0 < s₀) (hΦ_pos : 0 < Φ s₀) (hS_pos : 0 < S_map s₀)
    (h_arg_pos : 0 < 1 + α_r * Real.log (S_map s₀))
    (hΦ_diff : DifferentiableAt ℝ Φ s₀) (hS_diff : DifferentiableAt ℝ S_map s₀)
    (hU'_diff : DifferentiableAt ℝ (deriv U) (Φ s₀))
    (hU'_ne : deriv U (Φ s₀) ≠ 0) (hU''_ne : deriv (deriv U) (Φ s₀) ≠ 0)
    (h_denom_ne : deriv (fun y ↦ Real.log (1 + α_r * Real.log (S_map y))) s₀ ≠ s₀⁻¹)
    (hEL : ∀ᶠ s in 𝓝 s₀, s * deriv U (Φ s) = ν * (1 + α_r * Real.log (S_map s))) :
    deriv (fun z ↦ Real.log (Φ (Real.exp z))) (Real.log s₀) =
      (modifiedRRA U S_map id Φ α_r s₀)⁻¹ := by
  have hid : deriv (fun y ↦ Real.log (id y)) s₀ = s₀⁻¹ := by simp
  have h_spatial := riskConstrainedPayoffElasticity_eq (f := id)
    hΦ_pos hs₀ hS_pos h_arg_pos hΦ_diff differentiableAt_id hS_diff
    (by simp) hU'_diff hU'_ne hU''_ne (hid.symm ▸ h_denom_ne) hEL
  rw [(hasDerivAt_log_comp hΦ_pos hΦ_diff.hasDerivAt).deriv, hid, div_inv_eq_mul, mul_comm]
    at h_spatial
  rw [deriv_log_comp_exp hs₀ hΦ_pos hΦ_diff.hasDerivAt, mul_div_assoc]
  exact h_spatial

/-- Risk-constrained payoff elasticity equation `d ln F / d ln f = 1 / R*` at `x : ℝ` directly
from the additive Euler–Lagrange relation `f(y) U'(F(y)) = ν + ρ ln S(y)` near `x` with `ν ≠ 0`
and `α_r = ρ / ν`. -/
theorem riskConstrainedPayoffElasticity_of_add {U S f F : ℝ → ℝ} {ν ρ x : ℝ}
    (hν : ν ≠ 0) (hF_pos : 0 < F x) (hf_pos : 0 < f x) (hS_pos : 0 < S x)
    (h_arg_pos : 0 < 1 + (ρ / ν) * Real.log (S x))
    (hF_diff : DifferentiableAt ℝ F x) (hf_diff : DifferentiableAt ℝ f x)
    (hS_diff : DifferentiableAt ℝ S x) (hf'_ne : deriv f x ≠ 0)
    (hU'_diff : DifferentiableAt ℝ (deriv U) (F x))
    (hU'_ne : deriv U (F x) ≠ 0) (hU''_ne : deriv (deriv U) (F x) ≠ 0)
    (h_denom_ne : deriv (fun y ↦ Real.log (1 + (ρ / ν) * Real.log (S y))) x ≠
      deriv (fun y ↦ Real.log (f y)) x)
    (hEL : ∀ᶠ y in 𝓝 x, f y * deriv U (F y) = ν + ρ * Real.log (S y)) :
    deriv (fun y ↦ Real.log (F y)) x / deriv (fun y ↦ Real.log (f y)) x =
      (modifiedRRA U S f F (ρ / ν) x)⁻¹ := by
  have hEL' : ∀ᶠ y in 𝓝 x, f y * deriv U (F y) = ν * (1 + (ρ / ν) * Real.log (S y)) :=
    hEL.mono fun y hy ↦ by
      rw [hy, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hν]
  exact riskConstrainedPayoffElasticity_eq hF_pos hf_pos hS_pos h_arg_pos hF_diff hf_diff
    hS_diff hf'_ne hU'_diff hU'_ne hU''_ne h_denom_ne hEL'

/-- Likelihood-parameterized risk-constrained payoff elasticity equation `d ln Φ / d ln s = 1 / R*`
directly from the additive Euler–Lagrange relation `s U'(Φ(s)) = ν + ρ ln S_map(s)` near `s₀ > 0`
with `ν ≠ 0` and `α_r = ρ / ν`. -/
theorem riskConstrainedPayoffElasticity_param_of_add (U S_map Φ : ℝ → ℝ) {ν ρ s₀ : ℝ}
    (hν : ν ≠ 0) (hs₀ : 0 < s₀) (hΦ_pos : 0 < Φ s₀) (hS_pos : 0 < S_map s₀)
    (h_arg_pos : 0 < 1 + (ρ / ν) * Real.log (S_map s₀))
    (hΦ_diff : DifferentiableAt ℝ Φ s₀) (hS_diff : DifferentiableAt ℝ S_map s₀)
    (hU'_diff : DifferentiableAt ℝ (deriv U) (Φ s₀))
    (hU'_ne : deriv U (Φ s₀) ≠ 0) (hU''_ne : deriv (deriv U) (Φ s₀) ≠ 0)
    (h_denom_ne : deriv (fun y ↦ Real.log (1 + (ρ / ν) * Real.log (S_map y))) s₀ ≠ s₀⁻¹)
    (hEL : ∀ᶠ s in 𝓝 s₀, s * deriv U (Φ s) = ν + ρ * Real.log (S_map s)) :
    deriv (fun z ↦ Real.log (Φ (Real.exp z))) (Real.log s₀) =
      (modifiedRRA U S_map id Φ (ρ / ν) s₀)⁻¹ := by
  have hEL' : ∀ᶠ s in 𝓝 s₀, s * deriv U (Φ s) = ν * (1 + (ρ / ν) * Real.log (S_map s)) :=
    hEL.mono fun s hs ↦ by
      rw [hs, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hν]
  exact riskConstrainedPayoffElasticity_param_eq hs₀ hΦ_pos hS_pos h_arg_pos hΦ_diff hS_diff
    hU'_diff hU'_ne hU''_ne h_denom_ne hEL'

end PartiallyHedgedElasticity

end Papers.arxiv_2206_08753

end
