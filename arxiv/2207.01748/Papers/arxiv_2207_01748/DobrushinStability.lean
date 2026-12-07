module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonin Della Noce, Paul-Henry Cournède,
   "Analysis of the dynamics induced by a competition index in a heterogeneous population of
   plants: from an individual-based model to a macroscopic model", arXiv:2207.01748,
   https://arxiv.org/abs/2207.01748. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01748.DobrushinBounds
public import Papers.arxiv_2207_01748.EmpiricalFlowMap
public import Papers.arxiv_2207_01748.MeanFieldExistence
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dobrushin Stability Functionals and Pointwise Flow Gap

Formalization of the Dobrushin stability functionals, coefficients, and Appendix A.1 pointwise
flow-gap inequality (`schneider_article.tex`, Section 3.3, Eqs. (49)–(51) and Appendix A.1,
lines 1638–1654) of Della Noce and Cournède (`arXiv:2207.01748`).

## Main declarations

* `Papers.arxiv_2207_01748.dobrushinFunctionalA`,
  `Papers.arxiv_2207_01748.dobrushinFunctionalB`,
  `Papers.arxiv_2207_01748.dobrushinAlphaS`,
  `Papers.arxiv_2207_01748.dobrushinAlphaGamma`, and
  `Papers.arxiv_2207_01748.dobrushinBetaN` — the stability functionals `A(μ)`, `B(μ₁, μ₂)` and
  coefficients `α_S`, `α_γ`, `β_N` in Section 3.3, Eqs. (49)–(51).
* `Papers.arxiv_2207_01748.coupledFlowGap` — integrated coupling gap `D_N^{π₀}(t)`.
* `Papers.arxiv_2207_01748.dobrushin_pointwise_flow_gap` — pointwise gap inequality between the
  empirical flow `ŝ_N(t, s₁, θ₁)` and the mean-field flow `s_∞(t, s₂, θ₂)`
  (`schneider_article.tex`, Appendix A.1, lines 1638–1654).
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2207_01748

noncomputable section

/-- Phase-space point `(s, x, S, γ) ∈ ℝ × ℝ² × ℝ × ℝ` representing size and plant traits. -/
@[nolint defsWithUnderscore]
abbrev PhasePt := ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ

/-! ### Stability functionals `A(μ)`, `B(μ₁, μ₂)` and coefficients `α_S, α_γ, β_N`
(Eqs. (49)–(51)) -/

/-- Uniform positive lower bound `s_m^N = sₘ exp(-2 Rₘ / (2 N - 3))` of the empirical flow
(`schneider_article.tex`, Eq. (19), line 485). -/
@[expose, nolint defsWithUnderscore]
noncomputable def empiricalMinSize (N : ℕ) (sₘ Rₘ : ℝ) : ℝ :=
  sₘ * Real.exp (-2 * Rₘ / (2 * (N : ℝ) - 3))

lemma empiricalMinSize_def (N : ℕ) (sₘ Rₘ : ℝ) :
    empiricalMinSize N sₘ Rₘ = sₘ * Real.exp (-2 * Rₘ / (2 * (N : ℝ) - 3)) :=
  rfl

lemma empiricalMinSize_pos {N : ℕ} (sₘ Rₘ : ℝ) (hsₘ : 0 < sₘ) :
    0 < empiricalMinSize N sₘ Rₘ :=
  mul_pos hsₘ (Real.exp_pos _)

lemma empiricalMinSize_le {N : ℕ} (hN : 2 ≤ N) {sₘ Rₘ : ℝ} (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) :
    empiricalMinSize N sₘ Rₘ ≤ sₘ := by
  have h2N3 : (0 : ℝ) < 2 * (N : ℝ) - 3 := by
    have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith
  have hexp : Real.exp (-2 * Rₘ / (2 * (N : ℝ) - 3)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) h2N3.le)
  dsimp [empiricalMinSize]
  nlinarith

/-- Finite-size discretization functional `A(μ)` (`schneider_article.tex`, Section 3.3,
Eq. (50), lines 948–950). -/
@[expose, nolint defsWithUnderscore]
noncomputable def dobrushinFunctionalA (sₘ Rₘ s₀Max : ℝ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) : ℝ :=
  (1 / (2 * Rₘ)) * ∫ z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ,
    (z.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (z.1 / sₘ) * Real.log (z.2.2.1 / sₘ) +
      s₀Max * Real.exp (2 * Rₘ) * Rₘ * z.2.2.2 * Real.log (z.2.2.1 / sₘ)) ∂μ

lemma dobrushinFunctionalA_def (sₘ Rₘ s₀Max : ℝ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) :
    dobrushinFunctionalA sₘ Rₘ s₀Max μ =
      (1 / (2 * Rₘ)) * ∫ z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ,
        (z.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (z.1 / sₘ) * Real.log (z.2.2.1 / sₘ) +
          s₀Max * Real.exp (2 * Rₘ) * Rₘ * z.2.2.2 * Real.log (z.2.2.1 / sₘ)) ∂μ :=
  rfl

/-- Spatial moment functional `B(μ₁, μ₂)` (`schneider_article.tex`, Section 3.3, Eq. (50),
lines 951–957, using the repaired `spatialQuadKernel`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def dobrushinFunctionalB (Rₘ σₓ s₀Max γM : ℝ)
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) *
    (2 * ∫ x, ‖x‖ ∂μ₂ +
      Real.sqrt (2 * ∫ x, ‖x‖ ^ 2 ∂μ₂ + 2 * ∫ x, ‖x‖ ^ 2 ∂μ₁) +
      ∫ x', spatialQuadKernel x' μ₁ μ₂ ∂μ₁)

lemma dobrushinFunctionalB_def (Rₘ σₓ s₀Max γM : ℝ)
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))) :
    dobrushinFunctionalB Rₘ σₓ s₀Max γM μ₁ μ₂ =
      (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) *
        (2 * ∫ x, ‖x‖ ∂μ₂ +
          Real.sqrt (2 * ∫ x, ‖x‖ ^ 2 ∂μ₂ + 2 * ∫ x, ‖x‖ ^ 2 ∂μ₁) +
          ∫ x', spatialQuadKernel x' μ₁ μ₂ ∂μ₁) :=
  rfl

/-- Trait Lipschitz coefficient `α_S = s₀^{\max} / sₘ` (`schneider_article.tex`, line 1488). -/
@[expose, nolint defsWithUnderscore]
def dobrushinAlphaS (sₘ s₀Max : ℝ) : ℝ :=
  s₀Max / sₘ

lemma dobrushinAlphaS_def (sₘ s₀Max : ℝ) :
    dobrushinAlphaS sₘ s₀Max = s₀Max / sₘ :=
  rfl

/-- Trait Lipschitz coefficient `α_γ` (`schneider_article.tex`, Eq. (51), lines 964–965). -/
@[expose, nolint defsWithUnderscore]
noncomputable def dobrushinAlphaGamma (sₘ Rₘ s₀Max : ℝ) : ℝ :=
  s₀Max * Real.log (s₀Max / sₘ) * Real.exp (2 * Rₘ) + s₀Max * Real.exp (2 * Rₘ) * Rₘ

lemma dobrushinAlphaGamma_def (sₘ Rₘ s₀Max : ℝ) :
    dobrushinAlphaGamma sₘ Rₘ s₀Max =
      s₀Max * Real.log (s₀Max / sₘ) * Real.exp (2 * Rₘ) + s₀Max * Real.exp (2 * Rₘ) * Rₘ :=
  rfl

/-- Grönwall growth rate `β_N` (`schneider_article.tex`, Eq. (51), lines 966–967). -/
@[expose, nolint defsWithUnderscore]
noncomputable def dobrushinBetaN (N : ℕ) (sₘ Rₘ σᵣ s₀Max γM : ℝ) : ℝ :=
  (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / (empiricalMinSize N sₘ Rₘ * σᵣ) *
    (1 + σᵣ / Rₘ + 1 / 2)

lemma dobrushinBetaN_def (N : ℕ) (sₘ Rₘ σᵣ s₀Max γM : ℝ) :
    dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM =
      (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / (empiricalMinSize N sₘ Rₘ * σᵣ) *
        (1 + σᵣ / Rₘ + 1 / 2) :=
  rfl

lemma dobrushinBetaN_pos {N : ℕ} {sₘ Rₘ σᵣ s₀Max γM : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hs₀Max : 0 < s₀Max) (hγM : 0 < γM) :
    0 < dobrushinBetaN N sₘ Rₘ σᵣ s₀Max γM := by
  have := empiricalMinSize_pos (N := N) sₘ Rₘ hsₘ
  dsimp [dobrushinBetaN]
  positivity

/-! ### Exponential competition kernel sensitivity in `γ` (`schneider_article.tex`,
lines 1532–1542) -/

private lemma abs_mul_exp_sub_le {t τ γ₁ γ₂ : ℝ} (hτ : τ ≤ t) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    |γ₁ * Real.exp (γ₁ * (τ - t)) - γ₂ * Real.exp (γ₂ * (τ - t))| ≤ |γ₁ - γ₂| := by
  let a : ℝ := min γ₁ γ₂
  let b : ℝ := max γ₁ γ₂
  have ha0 : 0 ≤ a := le_min hγ₁ hγ₂
  let g : ℝ → ℝ := fun γ ↦ γ * Real.exp (γ * (τ - t))
  let g' : ℝ → ℝ := fun γ ↦ (1 + γ * (τ - t)) * Real.exp (γ * (τ - t))
  have hderiv : ∀ γ ∈ Icc a b, HasDerivAt g (g' γ) γ := by
    intro γ _
    have hlin : HasDerivAt (fun u ↦ u * (τ - t)) (τ - t) γ := by
      simpa using (hasDerivAt_id γ).mul_const (τ - t)
    have hexp : HasDerivAt (fun u ↦ Real.exp (u * (τ - t)))
        (Real.exp (γ * (τ - t)) * (τ - t)) γ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (γ * (τ - t))).comp γ hlin
    convert (hasDerivAt_id γ).mul hexp using 1
    · ext u; simp [g]
    · dsimp [g']; ring
  have hbound : ∀ γ ∈ Icc a b, ‖g' γ‖ ≤ 1 := by
    intro γ hγ
    rw [Real.norm_eq_abs]
    dsimp [g']
    have hγ0 : 0 ≤ γ := ha0.trans hγ.1
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← le_div_iff₀ (Real.exp_pos _), abs_le]
    have hnonneg : 0 ≤ γ * (t - τ) := mul_nonneg hγ0 (by linarith)
    have hdiv_eq : 1 / Real.exp (γ * (τ - t)) = Real.exp (γ * (t - τ)) := by
      rw [one_div, ← Real.exp_neg]
      congr 1
      ring
    rw [hdiv_eq]
    have hexp_ge : 1 + γ * (t - τ) ≤ Real.exp (γ * (t - τ)) := by
      linarith [Real.add_one_le_exp (γ * (t - τ))]
    constructor <;> linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun γ hγ ↦ (hderiv γ hγ).hasDerivWithinAt) hbound (convex_Icc a b)
    (⟨min_le_left _ _, le_max_left _ _⟩ : γ₁ ∈ Icc a b)
    (⟨min_le_right _ _, le_max_right _ _⟩ : γ₂ ∈ Icc a b)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_sub_comm γ₂, one_mul] at hmvt
  exact hmvt

/-- Sensitivity of `γ ↦ γ ∫₀ᵗ w(τ) e^{γ(τ - t)} dτ` with respect to `γ ≥ 0` when `|w(τ)| ≤ 1`. -/
theorem abs_mul_integral_exp_sub_le {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_bound : ∀ τ : ℝ, |w τ| ≤ 1) {t γ₁ γ₂ : ℝ} (ht : 0 ≤ t) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    |(γ₁ * ∫ τ in (0 : ℝ)..t, w τ * Real.exp (γ₁ * (τ - t))) -
      (γ₂ * ∫ τ in (0 : ℝ)..t, w τ * Real.exp (γ₂ * (τ - t)))| ≤ t * |γ₁ - γ₂| := by
  have hint1 : IntervalIntegrable (fun τ ↦ w τ * Real.exp (γ₁ * (τ - t))) volume 0 t :=
    (by fun_prop : Continuous fun τ ↦ w τ * Real.exp (γ₁ * (τ - t))).intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun τ ↦ w τ * Real.exp (γ₂ * (τ - t))) volume 0 t :=
    (by fun_prop : Continuous fun τ ↦ w τ * Real.exp (γ₂ * (τ - t))).intervalIntegrable 0 t
  have hrew : (γ₁ * ∫ τ in (0 : ℝ)..t, w τ * Real.exp (γ₁ * (τ - t))) -
      (γ₂ * ∫ τ in (0 : ℝ)..t, w τ * Real.exp (γ₂ * (τ - t))) =
      ∫ τ in (0 : ℝ)..t, w τ * (γ₁ * Real.exp (γ₁ * (τ - t)) -
        γ₂ * Real.exp (γ₂ * (τ - t))) := by
    have hfun_eq : (fun τ ↦ w τ * (γ₁ * Real.exp (γ₁ * (τ - t)) -
        γ₂ * Real.exp (γ₂ * (τ - t)))) =
        fun τ ↦ γ₁ * (w τ * Real.exp (γ₁ * (τ - t))) -
          γ₂ * (w τ * Real.exp (γ₂ * (τ - t))) := by
      ext τ; ring
    rw [hfun_eq, intervalIntegral.integral_sub (hint1.const_mul γ₁) (hint2.const_mul γ₂),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hrew]
  calc |∫ τ in (0 : ℝ)..t, w τ * (γ₁ * Real.exp (γ₁ * (τ - t)) -
          γ₂ * Real.exp (γ₂ * (τ - t)))|
      ≤ ∫ τ in (0 : ℝ)..t, |w τ * (γ₁ * Real.exp (γ₁ * (τ - t)) -
          γ₂ * Real.exp (γ₂ * (τ - t)))| :=
        intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ _τ in (0 : ℝ)..t, |γ₁ - γ₂| := by
        refine intervalIntegral.integral_mono_on ht
          ((by fun_prop : Continuous fun τ ↦ |w τ * (γ₁ * Real.exp (γ₁ * (τ - t)) -
            γ₂ * Real.exp (γ₂ * (τ - t)))|).intervalIntegrable 0 t)
          intervalIntegrable_const fun τ hτ ↦ ?_
        rw [abs_mul]
        have h1 : |w τ| ≤ 1 := hw_bound τ
        have h2 : |γ₁ * Real.exp (γ₁ * (τ - t)) - γ₂ * Real.exp (γ₂ * (τ - t))| ≤ |γ₁ - γ₂| :=
          abs_mul_exp_sub_le hτ.2 hγ₁ hγ₂
        calc |w τ| * |γ₁ * Real.exp (γ₁ * (τ - t)) - γ₂ * Real.exp (γ₂ * (τ - t))|
            ≤ 1 * |γ₁ - γ₂| := by gcongr
          _ = |γ₁ - γ₂| := one_mul _
    _ = t * |γ₁ - γ₂| := by simp

/-! ### Multi-variable `flowProfile` bound and spatial quadratic identity -/

private lemma flowProfile_rescale_C {sₘ t s γ S C : ℝ} (hsₘ : 0 < sₘ) (hS : 0 < S) :
    flowProfile sₘ t s γ S C =
      flowProfile sₘ t s γ (sₘ * (S / sₘ) ^ (2 : ℝ)) (C / 2) := by
  rw [flowProfile_def, flowProfile_def]
  congr 1
  rw [mul_div_cancel_left₀ _ hsₘ.ne', ← Real.rpow_mul (div_nonneg hS.le hsₘ.le)]
  congr 1
  ring

private lemma flowProfile_four_var_lip {sₘ Rₘ s₀Max t s₁ s₂ γ₁ γ₂ S₁ S₂ C₁ C₂ : ℝ}
    (hsₘ : 0 < sₘ)
    (hs₁_low : sₘ ≤ s₁) (hs₁_high : s₁ ≤ s₀Max)
    (hs₂_low : sₘ ≤ s₂) (hs₂_high : s₂ ≤ s₀Max)
    (hS₁_low : sₘ ≤ S₁) (hS₁_high : S₁ ≤ sₘ * Real.exp Rₘ)
    (hS₂_low : sₘ ≤ S₂)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hC₁_high : C₁ ≤ 2) (hC₂_low : -1 ≤ C₂) (hC₂_high : C₂ ≤ 1) (ht : 0 ≤ t) :
    |flowProfile sₘ t s₁ γ₁ S₁ C₁ - flowProfile sₘ t s₂ γ₂ S₂ C₂| ≤
      t * s₀Max * Real.log (s₁ / sₘ) * Real.exp (2 * Rₘ) * |γ₁ - γ₂| +
        Real.exp (2 * Rₘ) * |s₁ - s₂| +
        (s₀Max / sₘ) * |S₁ - S₂| +
        s₀Max * Real.exp (2 * Rₘ) * Rₘ * |C₁ - C₂| := by
  let S₁' : ℝ := sₘ * (S₁ / sₘ) ^ (2 : ℝ)
  have hS₁_pos : 0 < S₁ := hsₘ.trans_le hS₁_low
  have hS₁'_low : sₘ ≤ S₁' := by
    have hge1 : 1 ≤ S₁ / sₘ := (one_le_div hsₘ).mpr hS₁_low
    have hpow : 1 ≤ (S₁ / sₘ) ^ (2 : ℝ) := Real.one_le_rpow hge1 (by norm_num)
    dsimp [S₁']; nlinarith
  have hS₁'_high : S₁' ≤ sₘ * Real.exp (2 * Rₘ) := by
    have hdiv : S₁ / sₘ ≤ Real.exp Rₘ := (div_le_iff₀ hsₘ).mpr (by simpa [mul_comm] using hS₁_high)
    have hpow : (S₁ / sₘ) ^ (2 : ℝ) ≤ Real.exp (2 * Rₘ) := by
      calc (S₁ / sₘ) ^ (2 : ℝ) ≤ (Real.exp Rₘ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (div_nonneg hS₁_pos.le hsₘ.le) hdiv (by norm_num)
        _ = Real.exp (Rₘ * 2) := (Real.exp_mul Rₘ 2).symm
        _ = Real.exp (2 * Rₘ) := by ring_nf
    dsimp [S₁']; gcongr
  have h1 : |flowProfile sₘ t s₁ γ₁ S₁ C₁ - flowProfile sₘ t s₁ γ₂ S₁ C₁| ≤
      t * s₀Max * Real.log (s₁ / sₘ) * Real.exp (2 * Rₘ) * |γ₁ - γ₂| := by
    rw [flowProfile_rescale_C hsₘ hS₁_pos, flowProfile_rescale_C hsₘ hS₁_pos]
    exact flowProfile_gamma_lip hsₘ hs₁_low hs₁_high hS₁'_low hS₁'_high
      (by linarith) ht hγ₁ hγ₂
  have h2 : |flowProfile sₘ t s₁ γ₂ S₁ C₁ - flowProfile sₘ t s₂ γ₂ S₁ C₁| ≤
      Real.exp (2 * Rₘ) * |s₁ - s₂| := by
    rw [flowProfile_rescale_C hsₘ hS₁_pos, flowProfile_rescale_C hsₘ hS₁_pos]
    exact flowProfile_s_lip hsₘ hS₁'_low hS₁'_high (by linarith) ht hγ₂ hs₁_low hs₂_low
  have h3 : |flowProfile sₘ t s₂ γ₂ S₁ C₁ - flowProfile sₘ t s₂ γ₂ S₁ C₂| ≤
      s₀Max * Real.exp (2 * Rₘ) * Rₘ * |C₁ - C₂| := by
    rw [flowProfile_rescale_C hsₘ hS₁_pos, flowProfile_rescale_C hsₘ hS₁_pos]
    have hlip := flowProfile_C_lip (Rₘ := 2 * Rₘ) (C₁ := C₁ / 2) (C₂ := C₂ / 2)
      hsₘ hs₂_low hs₂_high hS₁'_low hS₁'_high
      ht hγ₂ (div_le_one_of_le₀ hC₁_high (by norm_num))
      (div_le_one_of_le₀ (by linarith [hC₂_high]) (by norm_num))
    have hdiv_eq : |C₁ / 2 - C₂ / 2| = |C₁ - C₂| / 2 := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |flowProfile sₘ t s₂ γ₂ S₁' (C₁ / 2) - flowProfile sₘ t s₂ γ₂ S₁' (C₂ / 2)|
        ≤ s₀Max * Real.exp (2 * Rₘ) * (2 * Rₘ) * |C₁ / 2 - C₂ / 2| := hlip
      _ = s₀Max * Real.exp (2 * Rₘ) * (2 * Rₘ) * (|C₁ - C₂| / 2) := by rw [hdiv_eq]
      _ = s₀Max * Real.exp (2 * Rₘ) * Rₘ * |C₁ - C₂| := by ring
  have h4 : |flowProfile sₘ t s₂ γ₂ S₁ C₂ - flowProfile sₘ t s₂ γ₂ S₂ C₂| ≤
      (s₀Max / sₘ) * |S₁ - S₂| :=
    flowProfile_S_lip hsₘ hs₂_low hs₂_high hC₂_low hC₂_high ht hγ₂ hS₁_low hS₂_low
  have htri : |flowProfile sₘ t s₁ γ₁ S₁ C₁ - flowProfile sₘ t s₂ γ₂ S₂ C₂| ≤
      |flowProfile sₘ t s₁ γ₁ S₁ C₁ - flowProfile sₘ t s₁ γ₂ S₁ C₁| +
      |flowProfile sₘ t s₁ γ₂ S₁ C₁ - flowProfile sₘ t s₂ γ₂ S₁ C₁| +
      |flowProfile sₘ t s₂ γ₂ S₁ C₁ - flowProfile sₘ t s₂ γ₂ S₁ C₂| +
      |flowProfile sₘ t s₂ γ₂ S₁ C₂ - flowProfile sₘ t s₂ γ₂ S₂ C₂| := by
    have t1 := abs_sub_le (flowProfile sₘ t s₁ γ₁ S₁ C₁)
      (flowProfile sₘ t s₁ γ₂ S₁ C₁) (flowProfile sₘ t s₂ γ₂ S₂ C₂)
    have t2 := abs_sub_le (flowProfile sₘ t s₁ γ₂ S₁ C₁)
      (flowProfile sₘ t s₂ γ₂ S₁ C₁) (flowProfile sₘ t s₂ γ₂ S₂ C₂)
    have t3 := abs_sub_le (flowProfile sₘ t s₂ γ₂ S₁ C₁)
      (flowProfile sₘ t s₂ γ₂ S₁ C₂) (flowProfile sₘ t s₂ γ₂ S₂ C₂)
    linarith
  linarith

private lemma spatial_sq_diff_le (x₁ x₂ x₁' x₂' : EuclideanSpace ℝ (Fin 2)) :
    |‖x₁ - x₁'‖ ^ 2 - ‖x₂ - x₂'‖ ^ 2| ≤
      ‖x₁ - x₂‖ ^ 2 + 2 * ‖x₁ - x₂‖ * (‖x₂‖ + ‖x₂'‖) +
        ‖x₁' - x₂'‖ * ‖x₁' + x₂' - (2 : ℝ) • x₁‖ := by
  let u := x₁ - x₂
  let v := x₁' - x₂'
  let w := x₂ - x₂'
  have huw : x₁ - x₁' = u - v + w := by dsimp [u, v, w]; abel
  have hvw : v - (2 : ℝ) • u - (2 : ℝ) • w = x₁' + x₂' - (2 : ℝ) • x₁ := by
    dsimp [u, v, w]; module
  have hid : ‖x₁ - x₁'‖ ^ 2 - ‖x₂ - x₂'‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * inner ℝ u w + inner ℝ v (x₁' + x₂' - (2 : ℝ) • x₁) := by
    simp only [huw, show (x₂ - x₂') = w from rfl, norm_add_sq_real (u - v) w,
      norm_sub_sq_real u v, inner_sub_left, ← hvw,
      inner_sub_right, inner_smul_right, real_inner_comm v u, ← real_inner_self_eq_norm_sq v]
    ring
  rw [hid]
  have hi1 : |2 * inner ℝ u w| ≤ 2 * ‖u‖ * (‖x₂‖ + ‖x₂'‖) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |inner ℝ u w| ≤ 2 * (‖u‖ * ‖w‖) := by gcongr; exact abs_real_inner_le_norm u w
      _ ≤ 2 * (‖u‖ * (‖x₂‖ + ‖x₂'‖)) := by gcongr; exact norm_sub_le x₂ x₂'
      _ = 2 * ‖u‖ * (‖x₂‖ + ‖x₂'‖) := by ring
  have hi2 : |inner ℝ v (x₁' + x₂' - (2 : ℝ) • x₁)| ≤ ‖v‖ * ‖x₁' + x₂' - (2 : ℝ) • x₁‖ :=
    abs_real_inner_le_norm _ _
  calc |‖u‖ ^ 2 + 2 * inner ℝ u w + inner ℝ v (x₁' + x₂' - (2 : ℝ) • x₁)|
      ≤ |‖u‖ ^ 2 + 2 * inner ℝ u w| + |inner ℝ v (x₁' + x₂' - (2 : ℝ) • x₁)| := abs_add_le _ _
    _ ≤ |‖u‖ ^ 2| + |2 * inner ℝ u w| + |inner ℝ v (x₁' + x₂' - (2 : ℝ) • x₁)| := by
        gcongr; exact abs_add_le _ _
    _ = ‖u‖ ^ 2 + |2 * inner ℝ u w| + |inner ℝ v (x₁' + x₂' - (2 : ℝ) • x₁)| := by
        rw [abs_of_nonneg (sq_nonneg _)]
    _ ≤ ‖u‖ ^ 2 + 2 * ‖u‖ * (‖x₂‖ + ‖x₂'‖) + ‖v‖ * ‖x₁' + x₂' - (2 : ℝ) • x₁‖ := by linarith

/-! ### Coupled flow gap and Appendix A.1 pointwise bound (`schneider_article.tex`,
lines 1638–1653) -/

/-- Integrated coupling gap `D_N^{π₀}(t) = ∫ |ŝ_N(t, s₁, θ₁) - s_∞(t, s₂, θ₂)| dπ₀`
(`schneider_article.tex`, Section 3.3, Eq. (48), line 924). -/
@[expose, nolint defsWithUnderscore]
noncomputable def coupledFlowGap {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (s_inf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → ℝ)
    (π₀ : Measure (PhasePt × PhasePt))
    (t : ℝ) : ℝ :=
  ∫ w, |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
    hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 t - s_inf t w.2.1 w.2.2| ∂π₀

private lemma gamma_integral_exp_sub_pos {γ t : ℝ} (ht : 0 ≤ t) :
    γ * ∫ τ in (0 : ℝ)..t, Real.exp (γ * (τ - t)) = 1 - Real.exp (-γ * t) := by
  have hdrv : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun u ↦ Real.exp (γ * (u - t)))
      (γ * Real.exp (γ * (τ - t))) (Ioi τ) τ := fun τ _ ↦ by
    have h1 : HasDerivAt (fun u ↦ Real.exp (γ * (u - t))) (Real.exp (γ * (τ - t)) * (γ * 1)) τ :=
      (((hasDerivAt_id τ).sub_const t).const_mul γ).exp
    rw [mul_one, mul_comm] at h1
    exact h1.hasDerivWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (by fun_prop : Continuous (fun u ↦ Real.exp (γ * (u - t)))).continuousOn
    (fun τ hτ ↦ hdrv τ (Ioo_subset_Icc_self hτ))
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable 0 t)
  simp only [sub_self, mul_zero, Real.exp_zero, zero_sub, mul_neg] at hftc
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa [neg_mul] using hftc

private lemma exp_ratio_sub_le {γ₁ γ₂ t : ℝ} (hγ₂_pos : 0 < γ₂) (hγ₂_le : γ₂ ≤ γ₁) (ht : 0 ≤ t) :
    (1 - Real.exp (-γ₂ * t)) / γ₂ - (1 - Real.exp (-γ₁ * t)) / γ₁ ≤
      (γ₁ - γ₂) / (γ₁ * γ₂) := by
  have hγ₁_pos : 0 < γ₁ := lt_of_lt_of_le hγ₂_pos hγ₂_le
  have hexp : Real.exp (-γ₁ * t) ≤ Real.exp (-γ₂ * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hquot : Real.exp (-γ₁ * t) / γ₁ ≤ Real.exp (-γ₂ * t) / γ₂ :=
    div_le_div₀ (Real.exp_pos _).le hexp hγ₂_pos hγ₂_le
  have hrew : (1 - Real.exp (-γ₂ * t)) / γ₂ - (1 - Real.exp (-γ₁ * t)) / γ₁ =
      (γ₁ - γ₂) / (γ₁ * γ₂) - (Real.exp (-γ₂ * t) / γ₂ - Real.exp (-γ₁ * t) / γ₁) := by
    field_simp [hγ₁_pos.ne', hγ₂_pos.ne']
    ring
  linarith

private lemma ae_empMeasure_zero_mem {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i) :
    ∀ᵐ z ∂(populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ 0 : Measure PhasePt),
      sₘ < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < z.2.2.2 := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  rw [populationEmpiricalMeasure_def, ae_iff,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, sum_apply]
  simp only [smul_apply, Measure.dirac_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero]
  intro i _
  simp [hs₀_low i, hs₀_high i, hS_high i, hγ i]

private lemma ae_empMeasure_zero_exists_fin {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i) :
    ∀ᵐ z ∂(populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ 0 : Measure PhasePt),
      ∃ i : Fin N, z = (s₀ i, x i, S i, γ i) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  rw [populationEmpiricalMeasure_def, ae_iff,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, sum_apply]
  simp only [smul_apply, Measure.dirac_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero]
  intro i _
  simp only [Fintype.card_fin, not_exists, finitePlantSol_zero, mul_eq_zero, ENNReal.inv_eq_zero,
    ENNReal.natCast_ne_top, indicator_apply_eq_zero, mem_ofPred_eq, Prod.mk.injEq, not_and,
    Pi.one_apply, one_ne_zero, imp_false, not_forall, Decidable.not_not, false_or]
  exact ⟨i, rfl, rfl, rfl, rfl⟩

private lemma integrable_empMeasure_zero {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (g : PhasePt → ℝ) :
    Integrable g
      (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ 0 : Measure PhasePt) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hN0 : N ≠ 0 := by omega
  rw [populationEmpiricalMeasure_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
  exact integrable_finsetSum_measure.mpr fun i _ ↦
    (integrable_dirac (by simp)).smul_measure (by simp [hN0])

private lemma continuousOn_coupledFlowGap {N : ℕ} (hN : 2 ≤ N)
    {sₘ Rₘ σᵣ σₓ γM : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hγM : 0 < γM)
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} {s₀ S γ : Fin N → ℝ}
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      sₘ < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧ z.2 ∈ ThetaSet sₘ Rₘ γM)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀)
    {π₀ : Measure ((ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ×
      (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))}
    (hπ₀ : TauCeti.IsCoupling π₀
      (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ 0 :
        Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
      (μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)))
    {t : ℝ} :
    let hsupp' : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
        0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γM := hsupp.mono fun _ h ↦ ⟨hsₘ.trans h.1, h.2.2.2⟩
    let s_inf := meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int
    ContinuousOn (coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ s_inf π₀) (Icc 0 t) := by
  intro hsupp' s_inf
  have hsupp_Ioo : ∀ᵐ z ∂(μ₀ : Measure PhasePt),
      z.1 ∈ Ioo sₘ (sₘ * Real.exp Rₘ) ∧ z.2 ∈ ThetaSet sₘ Rₘ γM :=
    hsupp.mono fun z hz ↦ ⟨⟨hz.1, hz.2.1.trans hz.2.2.1⟩, hz.2.2.2⟩
  have hN_ge2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hπ₀_prob : IsProbabilityMeasure π₀ := hπ₀.isProbabilityMeasure_of_right
  have hae_w1 := hπ₀.measurePreserving_fst.quasiMeasurePreserving.ae
    (ae_empMeasure_zero_mem hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ)
  have hae_w2 := hπ₀.measurePreserving_snd.quasiMeasurePreserving.ae hsupp
  refine continuousOn_of_dominated (bound := fun _ ↦ sₘ * Real.exp (7 * Rₘ) + sₘ * Real.exp Rₘ)
    (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_) (integrable_const _) (Eventually.of_forall fun w ↦ ?_)
  · have hint_emp : Integrable (fun w : PhasePt × PhasePt ↦
        empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ) π₀ :=
      hπ₀.integrable_comp_fst (integrable_empMeasure_zero hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
        x s₀ S γ hs₀_low hs₀_high hS_high hγ
        (fun z' : PhasePt ↦ empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ z'.1 z'.2 τ))
    have hint_sinf : Integrable (fun w : PhasePt × PhasePt ↦ s_inf τ w.2.1 w.2.2) π₀ := by
      refine hπ₀.integrable_comp_snd (f := fun z' : PhasePt ↦ s_inf τ z'.1 z'.2) ?_
      refine (integrable_const (sₘ * Real.exp Rₘ)).mono' ?_ ?_
      · classical
        let U₀ : Set PhasePt := {z' | 0 < z'.1 ∧ z'.2 ∈ ThetaSet sₘ Rₘ γM}
        have hU₀_meas : MeasurableSet U₀ :=
          (isOpen_lt continuous_const continuous_fst).measurableSet.inter
            ((isClosed_univ.prod (isClosed_Icc.prod isClosed_Icc)).measurableSet.preimage
              measurable_snd)
        have hcont_U₀ : ContinuousOn (fun z' : PhasePt ↦ s_inf τ z'.1 z'.2) U₀ := by
          have h1 := (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
            hμ₀_int).choose_spec.1.1
          exact h1.comp
            (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn
            fun z' hz' ↦ ⟨hτ.1, hz'.1, hz'.2⟩
        have heq_pw : (fun z' : PhasePt ↦ s_inf τ z'.1 z'.2) =
            U₀.piecewise (fun z' : PhasePt ↦ s_inf τ z'.1 z'.2) Prod.fst := by
          ext z'; by_cases hz' : z' ∈ U₀
          · simp [Set.piecewise, hz']
          · simp only [Set.piecewise, hz', ↓reduceIte]
            exact (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
              hμ₀_int).choose_spec.1.2.2.2.2.2 τ z'.1 z'.2 fun h ↦ hz' ⟨h.2.1, h.2.2⟩
        have hm_s : Measurable (fun z' : PhasePt ↦ s_inf τ z'.1 z'.2) := by
          rw [heq_pw]
          exact hcont_U₀.measurable_piecewise continuous_fst.continuousOn hU₀_meas
        exact hm_s.aestronglyMeasurable
      · filter_upwards [hsupp] with z' ⟨hz'1, hz'2, _, hz'θ⟩
        obtain ⟨hlo, hhi⟩ := meanFieldFlow_mem_Ioo hsₘ hRₘ hσᵣ hγM hsupp_Ioo hμ₀_int
          hτ.1 hz'1 hz'θ hz'2
        have hθ' := hz'θ; simp only [mem_thetaSet_iff] at hθ'
        rw [Real.norm_of_nonneg (hsₘ.trans hlo).le]
        exact hhi.le.trans hθ'.1.2
    exact (hint_emp.sub hint_sinf).abs.aestronglyMeasurable
  · filter_upwards [hae_w1, hae_w2] with w hw1 ⟨hw2_1, hw2_2, _, hw2_θ⟩
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hb1 := empiricalFlow_bounds hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 hw1.1 hw1.2.1 hw1.2.2.1 hw1.2.2.2 hτ.1
    have h2N3 : (0 : ℝ) < 2 * (N : ℝ) - 3 := by linarith only [hN_ge2]
    have hb1_le : empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ ≤ sₘ * Real.exp (7 * Rₘ) := by
      refine hb1.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hsₘ.le)
      have hfrac : (6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) ≤ 7 := by
        rw [div_le_iff₀ h2N3]; linarith only [hN_ge2]
      nlinarith only [hfrac, hRₘ]
    obtain ⟨hb2_lo, hb2_hi⟩ := meanFieldFlow_mem_Ioo (μ₀ := μ₀) hsₘ hRₘ hσᵣ hγM hsupp_Ioo hμ₀_int
      hτ.1 hw2_1 hw2_θ hw2_2
    have hθ' := hw2_θ; simp only [mem_thetaSet_iff] at hθ'
    have hp1 : 0 ≤ empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ :=
      (mul_pos hsₘ (Real.exp_pos _)).le.trans hb1.1
    have hp2 : 0 ≤ s_inf τ w.2.1 w.2.2 := (hsₘ.trans hb2_lo).le
    calc |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ sₘ * Real.exp (7 * Rₘ) + sₘ * Real.exp Rₘ := by
          rw [abs_of_nonneg hp1, abs_of_nonneg hp2]
          change _ + meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int τ w.2.1 w.2.2 ≤ _
          linarith only [hb1_le, hb2_hi, hθ'.1.2]
  · have hf_c : ContinuousOn (fun τ ↦ empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ) (Icc 0 t) := by
      by_cases hw1 : sₘ < w.1.1 ∧ w.1.1 < w.1.2.2.1 ∧ w.1.2.2.1 < sₘ * Real.exp Rₘ ∧ 0 < w.1.2.2.2
      · intro τ hτ
        exact (hasDerivWithinAt_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 hw1.1 hw1.2.1 hw1.2.2.1 hw1.2.2.2 hτ.1
          ).continuousWithinAt.mono Icc_subset_Ici_self
      · have heq : (fun τ ↦ empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ) = fun _ ↦ w.1.1 := by
          ext τ; exact empiricalFlow_of_not_mem hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 hw1 τ
        rw [heq]; exact continuousOn_const
    by_cases hw2 : 0 < w.2.1 ∧ w.2.2 ∈ ThetaSet sₘ Rₘ γM
    · have hs_c : ContinuousOn (fun τ ↦ s_inf τ w.2.1 w.2.2) (Icc 0 t) := fun τ hτ ↦
        (hasDerivWithinAt_meanFieldFlow hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int
          hτ.1 hw2.1 hw2.2).continuousWithinAt.mono Icc_subset_Ici_self
      exact (hf_c.sub hs_c).abs
    · have hs_eq : ∀ τ : ℝ, s_inf τ w.2.1 w.2.2 = w.2.1 := fun τ ↦
        (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
          hμ₀_int).choose_spec.1.2.2.2.2.2 τ w.2.1 w.2.2 fun h ↦ hw2 ⟨h.2.1, h.2.2⟩
      simp_rw [hs_eq]
      exact (hf_c.sub continuousOn_const).abs

private lemma flowProfile_gamma_empirical_gap {N : ℕ} (hN : 2 ≤ N)
    {sₘ Rₘ s₀Max t s₁ S₁ γ₁ CN : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ)
    (hs₁_low : sₘ < s₁) (hs₁_sMax : s₁ ≤ s₀Max)
    (hs₁_high : s₁ < S₁) (hS₁_high : S₁ < sₘ * Real.exp Rₘ)
    (hγ₁_pos : 0 < γ₁) (hCN_bounds : CN ≤ 2) (ht : 0 ≤ t) :
    |flowProfile sₘ t s₁ (effectiveGamma N sₘ Rₘ S₁ γ₁) S₁ CN -
      flowProfile sₘ t s₁ γ₁ S₁ CN| ≤
    t * ((1 / (2 * Rₘ)) *
      (γ₁ * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (s₁ / sₘ) *
        Real.log (S₁ / sₘ))) / ((N : ℝ) - 1) := by
  have hN_ge2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith only [hN_ge2]
  have hS₁_pos : 0 < S₁ := hsₘ.trans (hs₁_low.trans hs₁_high)
  have hlogS₁ : 0 ≤ Real.log (S₁ / sₘ) ∧ Real.log (S₁ / sₘ) ≤ Rₘ := by
    refine ⟨Real.log_nonneg ((one_le_div hsₘ).mpr (hs₁_low.trans hs₁_high).le), ?_⟩
    rw [← Real.log_exp Rₘ]
    exact Real.log_le_log (div_pos hS₁_pos hsₘ)
      ((div_le_iff₀ hsₘ).mpr (by simpa [mul_comm] using hS₁_high.le))
  have hγN_pos : 0 < effectiveGamma N sₘ Rₘ S₁ γ₁ :=
    lt_of_lt_of_le (half_pos hγ₁_pos)
      (effectiveGamma_bounds hN hsₘ hRₘ (hs₁_low.trans hs₁_high) hS₁_high hγ₁_pos).1.le
  let S₁' : ℝ := sₘ * (S₁ / sₘ) ^ (2 : ℝ)
  have hS₁'_low : sₘ ≤ S₁' := by
    have hge1 : 1 ≤ S₁ / sₘ := (one_le_div hsₘ).mpr (hs₁_low.trans hs₁_high).le
    have hpow : 1 ≤ (S₁ / sₘ) ^ (2 : ℝ) := Real.one_le_rpow hge1 (by norm_num)
    dsimp only [S₁']; nlinarith only [hsₘ, hpow]
  have hS₁'_high : S₁' ≤ sₘ * Real.exp (2 * Rₘ) := by
    have hdiv : S₁ / sₘ ≤ Real.exp Rₘ :=
      (div_le_iff₀ hsₘ).mpr (by simpa [mul_comm] using hS₁_high.le)
    have hpow : (S₁ / sₘ) ^ (2 : ℝ) ≤ Real.exp (2 * Rₘ) := by
      calc (S₁ / sₘ) ^ (2 : ℝ) ≤ (Real.exp Rₘ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (div_nonneg hS₁_pos.le hsₘ.le) hdiv (by norm_num)
        _ = Real.exp (Rₘ * 2) := (Real.exp_mul Rₘ 2).symm
        _ = Real.exp (2 * Rₘ) := by ring_nf
    dsimp only [S₁']; gcongr
  have hlip := flowProfile_gamma_lip (Rₘ := 2 * Rₘ) hsₘ hs₁_low.le hs₁_sMax hS₁'_low hS₁'_high
    (div_le_one_of_le₀ hCN_bounds (by norm_num)) ht hγN_pos.le hγ₁_pos.le
  rw [flowProfile_rescale_C hsₘ hS₁_pos, flowProfile_rescale_C hsₘ hS₁_pos]
  have hdiff_γ : |effectiveGamma N sₘ Rₘ S₁ γ₁ - γ₁| =
      γ₁ * Real.log (S₁ / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ) := by
    have hsub : effectiveGamma N sₘ Rₘ S₁ γ₁ - γ₁ =
        -(γ₁ * Real.log (S₁ / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ)) := by
      rw [effectiveGamma_def]; ring
    rw [hsub, abs_neg,
      abs_of_nonneg (div_nonneg (mul_nonneg hγ₁_pos.le hlogS₁.1) (by positivity))]
  calc |flowProfile sₘ t s₁ (effectiveGamma N sₘ Rₘ S₁ γ₁) S₁' (CN / 2) -
          flowProfile sₘ t s₁ γ₁ S₁' (CN / 2)|
      ≤ t * s₀Max * Real.log (s₁ / sₘ) * Real.exp (2 * Rₘ) *
          |effectiveGamma N sₘ Rₘ S₁ γ₁ - γ₁| := hlip
    _ = t * ((1 / (2 * Rₘ)) *
          (γ₁ * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (s₁ / sₘ) *
            Real.log (S₁ / sₘ))) / ((N : ℝ) - 1) := by
        rw [hdiff_γ]; field_simp [hRₘ.ne', hN1.ne']

-- Multi-term variation-of-constants and coupling-integral decomposition over `PhasePt × PhasePt`.
/-- **Appendix A.1 (`schneider_article.tex`, lines 1638–1653)**: pointwise gap estimate between the
empirical flow `ŝ_N(t, z₁)` and the mean-field flow `s_∞(t, z₂)` under a coupling `π₀` of
`μ̂_N(0)` and `μ₀`. -/
theorem dobrushin_pointwise_flow_gap {N : ℕ} (hN : 2 ≤ N)
    {sₘ Rₘ σᵣ σₓ s₀Max γM : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (hσₓ : 0 < σₓ)
    (hs₀Max_gt : sₘ < s₀Max) (hγM : 0 < γM)
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} {s₀ S γ : Fin N → ℝ}
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    {μ₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    (hsupp : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
      sₘ < z.1 ∧ z.1 < z.2.2.1 ∧ z.2.2.1 < sₘ * Real.exp Rₘ ∧ z.2 ∈ ThetaSet sₘ Rₘ γM)
    (hμ₀_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      (Real.log (z.1 / sₘ)) ^ 2) μ₀)
    (hμ₀x_sq : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ‖z.2.1‖ ^ 2) μ₀)
    {π₀ : Measure ((ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ×
      (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))}
    (hπ₀ : TauCeti.IsCoupling π₀
      (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ 0 :
        Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
      (μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)))
    {z₁ z₂ : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ}
    (hz₁_low : sₘ < z₁.1) (hz₁_sMax : z₁.1 ≤ s₀Max)
    (hz₁_high : z₁.1 < z₁.2.2.1) (hS₁_high : z₁.2.2.1 < sₘ * Real.exp Rₘ)
    (hγ₁_pos : 0 < z₁.2.2.2)
    (hz₂_low : sₘ < z₂.1) (hz₂_sMax : z₂.1 ≤ s₀Max)
    (hz₂_high : z₂.1 < z₂.2.2.1) (hS₂_high : z₂.2.2.1 < sₘ * Real.exp Rₘ)
    (hγ₂_pos : 0 < z₂.2.2.2) (hγ₂_le : z₂.2.2.2 ≤ γM)
    {t : ℝ} (ht : 0 ≤ t) :
    let hsupp' : ∀ᵐ z ∂(μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)),
        0 < z.1 ∧ z.2 ∈ ThetaSet sₘ Rₘ γM := hsupp.mono fun _ h ↦ ⟨hsₘ.trans h.1, h.2.2.2⟩
    let s_inf := meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int
    |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ
        z₁.1 z₁.2 t -
      s_inf t z₂.1 z₂.2| ≤
      (2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ) / ((N : ℝ) - 1) +
        t * ((1 / (2 * Rₘ)) *
          (z₁.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (z₁.1 / sₘ) *
            Real.log (z₁.2.2.1 / sₘ) +
          s₀Max * Real.exp (2 * Rₘ) * Rₘ * z₁.2.2.2 * Real.log (z₁.2.2.1 / sₘ))) /
          ((N : ℝ) - 1) +
        Real.exp (2 * Rₘ) * |z₁.1 - z₂.1| +
        (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) *
          (∫ _τ in (0 : ℝ)..t,
            ∫ w, |‖z₁.2.1 - w.1.2.1‖ ^ 2 - ‖z₂.2.1 - w.2.2.1‖ ^ 2| ∂π₀) +
        dobrushinAlphaS sₘ s₀Max * |z₁.2.2.1 - z₂.2.2.1| +
        dobrushinAlphaGamma sₘ Rₘ s₀Max * t * |z₁.2.2.2 - z₂.2.2.2| +
        ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) *
          (∫ τ in (0 : ℝ)..t,
            |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
              hs₀_low hs₀_high hS_high hγ z₁.1 z₁.2 τ - s_inf τ z₂.1 z₂.2|) +
        ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) * ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ))) *
          ∫ τ in (0 : ℝ)..t, coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ s_inf π₀ τ := by
  intro hsupp' s_inf
  have hsupp_Ioo : ∀ᵐ z ∂(μ₀ : Measure PhasePt),
      z.1 ∈ Ioo sₘ (sₘ * Real.exp Rₘ) ∧ z.2 ∈ ThetaSet sₘ Rₘ γM :=
    hsupp.mono fun z hz ↦ ⟨⟨hz.1, hz.2.1.trans hz.2.2.1⟩, hz.2.2.2⟩
  have hN_ge2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hs₀Max_pos : 0 < s₀Max := hsₘ.trans hs₀Max_gt
  have hθ₂_mem : z₂.2 ∈ ThetaSet sₘ Rₘ γM := by
    simp only [mem_thetaSet_iff]
    exact ⟨⟨(hz₂_low.trans hz₂_high).le, hS₂_high.le⟩, ⟨hγ₂_pos.le, hγ₂_le⟩⟩
  let μ_emp := populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
    hs₀_low hs₀_high hS_high hγ
  let f₁ := empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
    hs₀_low hs₀_high hS_high hγ z₁.1 z₁.2
  let γN := effectiveGamma N sₘ Rₘ z₁.2.2.1 z₁.2.2.2
  let cN : ℝ → ℝ := fun τ ↦ ((N : ℝ) / ((N : ℝ) - 1)) *
    meanCompetitionPotential sₘ Rₘ σᵣ σₓ (f₁ τ) z₁.2.1 (μ_emp τ)
  let cInf : ℝ → ℝ := fun τ ↦
    meanFieldCompetitionIndex sₘ Rₘ σᵣ σₓ μ₀ s_inf τ z₂.1 z₂.2
  let CN : ℝ := z₁.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cN τ) * Real.exp (γN * (τ - t))
  let CInf : ℝ := z₂.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cInf τ) * Real.exp (z₂.2.2.2 * (τ - t))
  have hf₁_eq : f₁ t = flowProfile sₘ t z₁.1 γN z₁.2.2.1 CN := by
    have h1 := empiricalFlow_integral_eq hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ z₁.1 z₁.2 hz₁_low hz₁_high hS₁_high hγ₁_pos ht
    have hS₁_div_pos : 0 < z₁.2.2.1 / sₘ := div_pos (hsₘ.trans (hz₁_low.trans hz₁_high)) hsₘ
    dsimp only [f₁, CN, cN, γN, μ_emp]; rw [flowProfile_def]
    rw [h1, Real.rpow_def_of_pos hS₁_div_pos]
    congr 2
    ring
  have hsInf_eq : s_inf t z₂.1 z₂.2 = flowProfile sₘ t z₂.1 z₂.2.2.2 z₂.2.2.1 CInf := by
    have h2 := meanFieldFlow_integral_eq (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int
      ht (hsₘ.trans hz₂_low) hθ₂_mem
    have hS₂_div_pos : 0 < z₂.2.2.1 / sₘ := div_pos (hsₘ.trans (hz₂_low.trans hz₂_high)) hsₘ
    dsimp only [s_inf, CInf, cInf]; rw [flowProfile_def]
    rw [h2, Real.rpow_def_of_pos hS₂_div_pos]
    congr 2
    ring
  have hlogS₁ : 0 ≤ Real.log (z₁.2.2.1 / sₘ) ∧ Real.log (z₁.2.2.1 / sₘ) ≤ Rₘ := by
    refine ⟨Real.log_nonneg ((one_le_div hsₘ).mpr (hz₁_low.trans hz₁_high).le), ?_⟩
    rw [← Real.log_exp Rₘ]
    exact Real.log_le_log (div_pos (hsₘ.trans (hz₁_low.trans hz₁_high)) hsₘ)
      ((div_le_iff₀ hsₘ).mpr (by simpa [mul_comm] using hS₁_high.le))
  have hγN_bounds : z₁.2.2.2 / 2 ≤ γN ∧ γN ≤ z₁.2.2.2 := by
    dsimp only [γN]; rw [effectiveGamma_def]
    have hnn : 0 ≤ Real.log (z₁.2.2.1 / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ) :=
      div_nonneg hlogS₁.1 (by positivity)
    have hle : Real.log (z₁.2.2.1 / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hlogS₁.2, hRₘ, hN1]
    constructor <;> nlinarith [hγ₁_pos]
  have hγN_pos : 0 < γN := lt_of_lt_of_le (half_pos hγ₁_pos) hγN_bounds.1
  have hf₁_pos : ∀ τ ≥ 0, 0 < f₁ τ := fun τ hτ ↦
    lt_of_lt_of_le (mul_pos hsₘ (Real.exp_pos _))
      (empiricalFlow_bounds hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ z₁.1 z₁.2 hz₁_low hz₁_high hS₁_high hγ₁_pos hτ).1
  have hf₁_ge_sMin : ∀ τ ≥ 0, empiricalMinSize N sₘ Rₘ ≤ f₁ τ := fun τ hτ ↦
    (empiricalFlow_bounds hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ z₁.1 z₁.2 hz₁_low hz₁_high hS₁_high hγ₁_pos hτ).1
  have hcN_bounds : ∀ τ ≥ 0, 0 ≤ cN τ ∧ cN τ ≤ (N : ℝ) / ((N : ℝ) - 1) := by
    intro τ hτ
    dsimp [cN]
    rw [meanCompetitionPotential_populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
      x s₀ S γ hs₀_low hs₀_high hS_high hγ τ (hf₁_pos τ hτ) z₁.2.1]
    have hsum_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, competitionPotential sₘ Rₘ σᵣ σₓ (f₁ τ)
        (finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ τ j)
        ‖z₁.2.1 - x j‖ :=
      mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun j _ ↦ by
        obtain ⟨hlo, _⟩ := finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ
          hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ hτ j
        exact competitionPotential_nonneg hsₘ hRₘ hlo.le)
    have hsum_le1 : (N : ℝ)⁻¹ * ∑ j : Fin N, competitionPotential sₘ Rₘ σᵣ σₓ (f₁ τ)
        (finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ τ j)
        ‖z₁.2.1 - x j‖ ≤ 1 := by
      calc _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
              (inv_nonneg.mpr hN_pos.le)
            obtain ⟨hlo, hhi⟩ := finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
              hs₀_low hs₀_high hS_high hγ hτ j
            exact competitionPotential_le_one hsₘ hRₘ hlo.le (hhi.trans (hS_high j)).le
        _ = 1 := by simp [inv_mul_cancel₀ hN_pos.ne']
    refine ⟨mul_nonneg (div_nonneg hN_pos.le hN1.le) hsum_nn, ?_⟩
    calc ((N : ℝ) / ((N : ℝ) - 1)) * _ ≤ ((N : ℝ) / ((N : ℝ) - 1)) * 1 := by gcongr
      _ = (N : ℝ) / ((N : ℝ) - 1) := mul_one _
  have hcN_cont : ContinuousOn cN (Icc 0 t) := by
    dsimp [cN]
    refine ContinuousOn.mul continuousOn_const ?_
    have hf₁_cont : ContinuousOn f₁ (Icc 0 t) := fun τ hτ ↦
      (hasDerivWithinAt_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ z₁.1 z₁.2 hz₁_low hz₁_high hS₁_high hγ₁_pos hτ.1
        ).continuousWithinAt.mono Icc_subset_Ici_self
    have hmcp : ∀ τ ∈ Icc (0 : ℝ) t,
        meanCompetitionPotential sₘ Rₘ σᵣ σₓ (f₁ τ) z₁.2.1 (μ_emp τ) =
          (N : ℝ)⁻¹ * ∑ j : Fin N, competitionPotential sₘ Rₘ σᵣ σₓ (f₁ τ)
            (finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
              hs₀_low hs₀_high hS_high hγ τ j) ‖z₁.2.1 - x j‖ :=
      fun τ hτ ↦ meanCompetitionPotential_populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
        x s₀ S γ hs₀_low hs₀_high hS_high hγ τ (hf₁_pos τ hτ.1) z₁.2.1
    refine ContinuousOn.congr ?_ hmcp
    refine ContinuousOn.mul continuousOn_const ?_
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin N)) (by simp [continuousOn_const])
      fun j S' hj ih ↦ ?_
    simp only [Finset.sum_insert hj]
    refine ContinuousOn.add ?_ ih
    simp_rw [competitionPotential_def]
    refine ContinuousOn.mul (ContinuousOn.div (ContinuousOn.log ?_ ?_) continuousOn_const
      (fun _ _ ↦ by positivity)) ?_
    · intro τ hτ
      exact (hasDerivWithinAt_finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hτ.1 j).continuousWithinAt.mono Icc_subset_Ici_self
        |>.div_const sₘ
    · intro τ hτ
      obtain ⟨hlo, _⟩ := finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hτ.1 j
      exact (div_pos (hsₘ.trans hlo) hsₘ).ne'
    · refine continuousOn_const.add (Real.continuous_tanh.comp_continuousOn
        ((ContinuousOn.log ?_ ?_).div_const σᵣ))
      · intro τ hτ
        exact ((hasDerivWithinAt_finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ hτ.1 j).continuousWithinAt.mono Icc_subset_Ici_self).div
          (hf₁_cont τ hτ) (hf₁_pos τ hτ.1).ne'
      · intro τ hτ
        obtain ⟨hlo, _⟩ := finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ hτ.1 j
        exact (div_pos (hsₘ.trans hlo) (hf₁_pos τ hτ.1)).ne'
  have hcInf_bounds : ∀ τ ≥ 0, 0 ≤ cInf τ ∧ cInf τ ≤ 1 := by
    intro τ hτ
    dsimp only [cInf]; rw [meanFieldCompetitionIndex_def]
    refine ⟨integral_nonneg_of_ae ?_, ?_⟩
    · filter_upwards [hsupp] with z' ⟨hz'1, hz'2, _, hz'θ⟩
      obtain ⟨hlo, _⟩ := meanFieldFlow_mem_Ioo hsₘ hRₘ hσᵣ hγM hsupp_Ioo hμ₀_int hτ hz'1 hz'θ hz'2
      exact competitionPotential_nonneg hsₘ hRₘ hlo.le
    · calc ∫ z' : PhasePt,
              competitionPotential sₘ Rₘ σᵣ σₓ (s_inf τ z₂.1 z₂.2) (s_inf τ z'.1 z'.2)
                ‖z₂.2.1 - z'.2.1‖ ∂(μ₀ : Measure PhasePt)
          ≤ ∫ _z' : PhasePt, (1 : ℝ) ∂(μ₀ : Measure PhasePt) := by
            refine integral_mono_of_nonneg ?_ (integrable_const 1) ?_
            · filter_upwards [hsupp] with z' ⟨hz'1, hz'2, _, hz'θ⟩
              obtain ⟨hlo, _⟩ := meanFieldFlow_mem_Ioo hsₘ hRₘ hσᵣ hγM hsupp_Ioo hμ₀_int
                hτ hz'1 hz'θ hz'2
              exact competitionPotential_nonneg hsₘ hRₘ hlo.le
            · filter_upwards [hsupp] with z' ⟨hz'1, hz'2, _, hz'θ⟩
              obtain ⟨hlo, hhi⟩ := meanFieldFlow_mem_Ioo hsₘ hRₘ hσᵣ hγM hsupp_Ioo hμ₀_int
                hτ hz'1 hz'θ hz'2
              have hθ' := hz'θ; simp only [mem_thetaSet_iff] at hθ'
              exact competitionPotential_le_one hsₘ hRₘ hlo.le (hhi.le.trans hθ'.1.2)
        _ = 1 := by simp
  have hcInf_cont : ContinuousOn cInf (Icc 0 t) := by
    dsimp only [cInf]; simp_rw [meanFieldCompetitionIndex_def]
    have hs₂_cont : ContinuousOn (fun τ : ℝ ↦ s_inf τ z₂.1 z₂.2) (Icc 0 t) := fun τ hτ ↦
      (hasDerivWithinAt_meanFieldFlow hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int
        hτ.1 (hsₘ.trans hz₂_low) hθ₂_mem).continuousWithinAt.mono Icc_subset_Ici_self
    have hs₂_pos : ∀ τ ∈ Icc (0 : ℝ) t, 0 < s_inf τ z₂.1 z₂.2 := fun τ hτ ↦
      meanFieldFlow_pos hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int hτ.1 (hsₘ.trans hz₂_low) hθ₂_mem
    refine continuousOn_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro τ hτ
      have hmeas_z' : Measurable (fun z' : PhasePt ↦ s_inf τ z'.1 z'.2) := by
        classical
        let U₀ : Set PhasePt := {z' | 0 < z'.1 ∧ z'.2 ∈ ThetaSet sₘ Rₘ γM}
        have hU₀_meas : MeasurableSet U₀ :=
          (isOpen_lt continuous_const continuous_fst).measurableSet.inter
            ((isClosed_univ.prod (isClosed_Icc.prod isClosed_Icc)).measurableSet.preimage
              measurable_snd)
        have hcont_U₀ : ContinuousOn (fun z' : PhasePt ↦ s_inf τ z'.1 z'.2) U₀ := by
          have h1 := (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
            hμ₀_int).choose_spec.1.1
          exact h1.comp
            (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn
            fun z' hz' ↦ ⟨hτ.1, hz'.1, hz'.2⟩
        have heq_pw : (fun z' : PhasePt ↦ s_inf τ z'.1 z'.2) =
            U₀.piecewise (fun z' : PhasePt ↦ s_inf τ z'.1 z'.2) Prod.fst := by
          ext z'; by_cases hz' : z' ∈ U₀
          · simp only [Set.piecewise, hz', ↓reduceIte]
          · simp only [Set.piecewise, hz', ↓reduceIte]
            exact (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
              hμ₀_int).choose_spec.1.2.2.2.2.2 τ z'.1 z'.2 fun h ↦ hz' ⟨h.2.1, h.2.2⟩
        rw [heq_pw]
        exact hcont_U₀.measurable_piecewise continuous_fst.continuousOn hU₀_meas
      have hcomp_meas : Measurable (fun z' : PhasePt ↦
          competitionPotential sₘ Rₘ σᵣ σₓ (s_inf τ z₂.1 z₂.2) (s_inf τ z'.1 z'.2)
            ‖z₂.2.1 - z'.2.1‖) := by
        simp_rw [competitionPotential_def]
        refine Measurable.mul (Measurable.div
          (Real.measurable_log.comp (hmeas_z'.div_const sₘ)) (by fun_prop)) ?_
        exact measurable_const.add (Real.continuous_tanh.measurable.comp
          ((Real.measurable_log.comp (hmeas_z'.div_const (s_inf τ z₂.1 z₂.2))).div_const σᵣ))
      exact hcomp_meas.aestronglyMeasurable
    · intro τ hτ
      filter_upwards [hsupp] with z' ⟨hz'1, hz'2, _, hz'θ⟩
      obtain ⟨hlo, hhi⟩ := meanFieldFlow_mem_Ioo hsₘ hRₘ hσᵣ hγM hsupp_Ioo hμ₀_int
        hτ.1 hz'1 hz'θ hz'2
      have hθ' := hz'θ; simp only [mem_thetaSet_iff] at hθ'
      rw [Real.norm_eq_abs, abs_of_nonneg (competitionPotential_nonneg hsₘ hRₘ hlo.le)]
      exact competitionPotential_le_one hsₘ hRₘ hlo.le (hhi.le.trans hθ'.1.2)
    · filter_upwards [hsupp] with z' ⟨hz'1, hz'2, _, hz'θ⟩
      have hz'_cont : ContinuousOn (fun τ : ℝ ↦ s_inf τ z'.1 z'.2) (Icc 0 t) := fun τ hτ ↦
        (hasDerivWithinAt_meanFieldFlow hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int
          hτ.1 (hsₘ.trans hz'1) hz'θ).continuousWithinAt.mono Icc_subset_Ici_self
      have hz'_pos : ∀ τ ∈ Icc (0 : ℝ) t, 0 < s_inf τ z'.1 z'.2 := fun τ hτ ↦
        meanFieldFlow_pos hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int hτ.1 (hsₘ.trans hz'1) hz'θ
      simp_rw [competitionPotential_def]
      refine ContinuousOn.mul (ContinuousOn.div
        (ContinuousOn.log (hz'_cont.div_const sₘ) fun τ hτ ↦ (div_pos (hz'_pos τ hτ) hsₘ).ne')
        continuousOn_const fun _ _ ↦ by positivity) ?_
      refine continuousOn_const.add (Real.continuous_tanh.comp_continuousOn
        ((ContinuousOn.log (hz'_cont.div hs₂_cont fun τ hτ ↦ (hs₂_pos τ hτ).ne')
          fun τ hτ ↦ (div_pos (hz'_pos τ hτ) (hs₂_pos τ hτ)).ne').div_const σᵣ))
  have hCN_bounds : CN ≤ 2 := by
    dsimp [CN]
    have h_i1 : IntervalIntegrable (fun τ ↦ (1 - cN τ) * Real.exp (γN * (τ - t))) volume 0 t :=
      ((continuousOn_const.sub hcN_cont).mul
        (by fun_prop : Continuous fun τ ↦ Real.exp (γN * (τ - t))).continuousOn
        ).intervalIntegrable_of_Icc ht
    have h1 : ∫ τ in (0 : ℝ)..t, (1 - cN τ) * Real.exp (γN * (τ - t)) ≤
        ∫ τ in (0 : ℝ)..t, Real.exp (γN * (τ - t)) :=
      intervalIntegral.integral_mono_on ht h_i1
        ((by fun_prop : Continuous fun τ ↦ Real.exp (γN * (τ - t))).intervalIntegrable 0 t)
        fun τ hτ ↦ mul_le_of_le_one_left (Real.exp_pos _).le (by linarith [(hcN_bounds τ hτ.1).1])
    have h2 : γN * ∫ τ in (0 : ℝ)..t, Real.exp (γN * (τ - t)) ≤ 1 := by
      rw [gamma_integral_exp_sub_pos ht]
      linarith [Real.exp_pos (-γN * t)]
    have h0_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, Real.exp (γN * (τ - t)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le
    calc z₁.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cN τ) * Real.exp (γN * (τ - t))
        ≤ z₁.2.2.2 * ∫ τ in (0 : ℝ)..t, Real.exp (γN * (τ - t)) :=
          mul_le_mul_of_nonneg_left h1 hγ₁_pos.le
      _ ≤ (2 * γN) * ∫ τ in (0 : ℝ)..t, Real.exp (γN * (τ - t)) :=
          mul_le_mul_of_nonneg_right (by linarith [hγN_bounds.1]) h0_nn
      _ = 2 * (γN * ∫ τ in (0 : ℝ)..t, Real.exp (γN * (τ - t))) := by ring
      _ ≤ 2 * 1 := by gcongr
      _ = 2 := mul_one 2
  have hCInf_bounds : -1 ≤ CInf ∧ CInf ≤ 1 := by
    dsimp [CInf]
    have h0 : 0 ≤ ∫ τ in (0 : ℝ)..t, (1 - cInf τ) * Real.exp (z₂.2.2.2 * (τ - t)) :=
      intervalIntegral.integral_nonneg ht fun τ hτ ↦
        mul_nonneg (by linarith [(hcInf_bounds τ hτ.1).2]) (Real.exp_pos _).le
    have h_i1 : IntervalIntegrable
        (fun τ ↦ (1 - cInf τ) * Real.exp (z₂.2.2.2 * (τ - t))) volume 0 t :=
      ((continuousOn_const.sub hcInf_cont).mul
        (by fun_prop : Continuous fun τ ↦ Real.exp (z₂.2.2.2 * (τ - t))).continuousOn
        ).intervalIntegrable_of_Icc ht
    have h1 : ∫ τ in (0 : ℝ)..t, (1 - cInf τ) * Real.exp (z₂.2.2.2 * (τ - t)) ≤
        ∫ τ in (0 : ℝ)..t, Real.exp (z₂.2.2.2 * (τ - t)) :=
      intervalIntegral.integral_mono_on ht h_i1
        ((by fun_prop : Continuous fun τ ↦ Real.exp (z₂.2.2.2 * (τ - t))).intervalIntegrable 0 t)
        fun τ hτ ↦ mul_le_of_le_one_left (Real.exp_pos _).le (by linarith [(hcInf_bounds τ hτ.1).1])
    have h2 : z₂.2.2.2 * ∫ τ in (0 : ℝ)..t, Real.exp (z₂.2.2.2 * (τ - t)) ≤ 1 := by
      rw [gamma_integral_exp_sub_pos ht]
      linarith [Real.exp_pos (-z₂.2.2.2 * t)]
    refine ⟨by nlinarith [hγ₂_pos], ?_⟩
    calc z₂.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cInf τ) * Real.exp (z₂.2.2.2 * (τ - t))
        ≤ z₂.2.2.2 * ∫ τ in (0 : ℝ)..t, Real.exp (z₂.2.2.2 * (τ - t)) := by gcongr
      _ ≤ 1 := h2
  -- Bound `|CN - CInf|` via `T₁ + T₂ + T₃`
  have hN_div_le2 : (N : ℝ) / ((N : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hN1]; linarith
  have h1cN_abs : ∀ τ ≥ 0, |1 - cN τ| ≤ 1 := by
    intro τ hτ
    have hb := hcN_bounds τ hτ
    rw [abs_le]; constructor <;> linarith
  have hT1 :
      |(z₁.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cN τ) * Real.exp (γN * (τ - t))) -
        z₁.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cN τ) * Real.exp (z₁.2.2.2 * (τ - t))| ≤
      1 / ((N : ℝ) - 1) := by
    rw [← mul_sub z₁.2.2.2, abs_mul, abs_of_pos hγ₁_pos]
    have hint_a : IntervalIntegrable
        (fun τ ↦ (1 - cN τ) * Real.exp (γN * (τ - t))) volume 0 t :=
      ((continuousOn_const.sub hcN_cont).mul (by fun_prop)).intervalIntegrable_of_Icc ht
    have hint_b : IntervalIntegrable
        (fun τ ↦ (1 - cN τ) * Real.exp (z₁.2.2.2 * (τ - t))) volume 0 t :=
      ((continuousOn_const.sub hcN_cont).mul (by fun_prop)).intervalIntegrable_of_Icc ht
    rw [← intervalIntegral.integral_sub hint_a hint_b]
    have h_int_le : |∫ τ in (0 : ℝ)..t, ((1 - cN τ) * Real.exp (γN * (τ - t)) -
          (1 - cN τ) * Real.exp (z₁.2.2.2 * (τ - t)))| ≤
        (1 - Real.exp (-γN * t)) / γN - (1 - Real.exp (-z₁.2.2.2 * t)) / z₁.2.2.2 := by
      calc _ ≤ ∫ τ in (0 : ℝ)..t, |(1 - cN τ) * Real.exp (γN * (τ - t)) -
                (1 - cN τ) * Real.exp (z₁.2.2.2 * (τ - t))| :=
              intervalIntegral.abs_integral_le_integral_abs ht
        _ ≤ ∫ τ in (0 : ℝ)..t,
              (Real.exp (γN * (τ - t)) - Real.exp (z₁.2.2.2 * (τ - t))) := by
            refine intervalIntegral.integral_mono_on ht (hint_a.sub hint_b).abs
              ((by fun_prop : Continuous fun τ ↦
                Real.exp (γN * (τ - t)) - Real.exp (z₁.2.2.2 * (τ - t))).intervalIntegrable 0 t)
              fun τ hτ ↦ ?_
            have hfac : (1 - cN τ) * Real.exp (γN * (τ - t)) -
                (1 - cN τ) * Real.exp (z₁.2.2.2 * (τ - t)) =
                (1 - cN τ) * (Real.exp (γN * (τ - t)) - Real.exp (z₁.2.2.2 * (τ - t))) := by ring
            have hexp_nn : 0 ≤ Real.exp (γN * (τ - t)) - Real.exp (z₁.2.2.2 * (τ - t)) := by
              have hle := Real.exp_le_exp.mpr
                (show z₁.2.2.2 * (τ - t) ≤ γN * (τ - t) by nlinarith [hγN_bounds.2, hτ.2])
              linarith
            rw [hfac, abs_mul, abs_of_nonneg hexp_nn]
            exact mul_le_of_le_one_left hexp_nn (h1cN_abs τ hτ.1)
        _ = (1 - Real.exp (-γN * t)) / γN - (1 - Real.exp (-z₁.2.2.2 * t)) / z₁.2.2.2 := by
            rw [intervalIntegral.integral_sub
                ((by fun_prop : Continuous fun τ ↦ Real.exp (γN * (τ - t))).intervalIntegrable 0 t)
                ((by fun_prop : Continuous fun τ ↦
                  Real.exp (z₁.2.2.2 * (τ - t))).intervalIntegrable 0 t)]
            have g1 := gamma_integral_exp_sub_pos (γ := γN) ht
            have g2 := gamma_integral_exp_sub_pos (γ := z₁.2.2.2) ht
            rw [show ∫ τ in (0 : ℝ)..t, Real.exp (γN * (τ - t)) =
                (1 - Real.exp (-γN * t)) / γN by
                  rw [eq_div_iff hγN_pos.ne', mul_comm]; linarith,
              show ∫ τ in (0 : ℝ)..t, Real.exp (z₁.2.2.2 * (τ - t)) =
                (1 - Real.exp (-z₁.2.2.2 * t)) / z₁.2.2.2 by
                  rw [eq_div_iff hγ₁_pos.ne', mul_comm]; linarith]
    have hdiff_γ : z₁.2.2.2 - γN ≤ z₁.2.2.2 / (2 * ((N : ℝ) - 1)) := by
      dsimp only [γN]; rw [effectiveGamma_def]
      have hsub : z₁.2.2.2 - z₁.2.2.2 * (1 - Real.log (z₁.2.2.1 / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ)) =
          z₁.2.2.2 * Real.log (z₁.2.2.1 / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ) := by ring
      rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
      calc z₁.2.2.2 * Real.log (z₁.2.2.1 / sₘ) * (2 * ((N : ℝ) - 1))
          ≤ z₁.2.2.2 * Rₘ * (2 * ((N : ℝ) - 1)) := by gcongr; exact hlogS₁.2
        _ = z₁.2.2.2 * (2 * ((N : ℝ) - 1) * Rₘ) := by ring
    have hratio := exp_ratio_sub_le hγN_pos hγN_bounds.2 ht
    have hdiv_le : (z₁.2.2.2 - γN) / (z₁.2.2.2 * γN) ≤
        (z₁.2.2.2 / (2 * ((N : ℝ) - 1))) / (z₁.2.2.2 * (z₁.2.2.2 / 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hγ_le' := hγN_bounds.1
      gcongr
    calc z₁.2.2.2 * |∫ τ in (0 : ℝ)..t, _|
        ≤ z₁.2.2.2 * ((z₁.2.2.2 - γN) / (z₁.2.2.2 * γN)) :=
          mul_le_mul_of_nonneg_left (h_int_le.trans hratio) hγ₁_pos.le
      _ ≤ z₁.2.2.2 * ((z₁.2.2.2 / (2 * ((N : ℝ) - 1))) /
            (z₁.2.2.2 * (z₁.2.2.2 / 2))) :=
          mul_le_mul_of_nonneg_left hdiv_le hγ₁_pos.le
      _ = 1 / ((N : ℝ) - 1) := by field_simp [hγ₁_pos.ne', hN1.ne']
  have hT2 :
      |(z₁.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cN τ) * Real.exp (z₁.2.2.2 * (τ - t))) -
        z₂.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cN τ) * Real.exp (z₂.2.2.2 * (τ - t))| ≤
      t * |z₁.2.2.2 - z₂.2.2.2| := by
    let cN_ext : ℝ → ℝ := fun τ ↦ 1 - cN (max 0 (min t τ))
    have hcN_ext_cont : Continuous cN_ext := by
      dsimp [cN_ext]
      exact continuous_const.sub (hcN_cont.comp_continuous (by fun_prop) fun τ ↦
        ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩)
    have hcN_ext_b : ∀ τ : ℝ, |cN_ext τ| ≤ 1 := fun τ ↦
      h1cN_abs (max 0 (min t τ)) (le_max_left _ _)
    have hmul_cN := abs_mul_integral_exp_sub_le hcN_ext_cont hcN_ext_b ht hγ₁_pos.le hγ₂_pos.le
    have hrew_int : ∀ γ₀ : ℝ,
        γ₀ * ∫ τ in (0 : ℝ)..t, (1 - cN τ) * Real.exp (γ₀ * (τ - t)) =
        γ₀ * ∫ τ in (0 : ℝ)..t, cN_ext τ * Real.exp (γ₀ * (τ - t)) := by
      intro γ₀
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht] at hτ
      dsimp [cN_ext]
      simp [min_eq_right hτ.2, max_eq_right hτ.1]
    rw [hrew_int z₁.2.2.2, hrew_int z₂.2.2.2]
    exact hmul_cN
  have hπ₀_prob : IsProbabilityMeasure π₀ := hπ₀.isProbabilityMeasure_of_right
  have hae_w1 := hπ₀.measurePreserving_fst.quasiMeasurePreserving.ae
    (ae_empMeasure_zero_mem hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ)
  have hae_w2 := hπ₀.measurePreserving_snd.quasiMeasurePreserving.ae hsupp
  let mN : ℝ → ℝ := fun τ ↦ meanCompetitionPotential sₘ Rₘ σᵣ σₓ (f₁ τ) z₁.2.1 (μ_emp τ)
  have hmN_bounds : ∀ τ ≥ 0, 0 ≤ mN τ ∧ mN τ ≤ 1 := by
    intro τ hτ
    have h1 := hcN_bounds τ hτ
    dsimp [cN] at h1
    have hpref_pos : 0 < (N : ℝ) / ((N : ℝ) - 1) := div_pos hN_pos hN1
    exact ⟨nonneg_of_mul_nonneg_right h1.1 hpref_pos,
      le_of_mul_le_mul_left (by simpa [mul_one] using h1.2) hpref_pos⟩
  have hmN_cont : ContinuousOn mN (Icc 0 t) := by
    have hmN_eq : ∀ τ ∈ Icc (0 : ℝ) t, mN τ = (((N : ℝ) - 1) / (N : ℝ)) * cN τ := fun τ _ ↦ by
      dsimp [cN, mN]; field_simp [hN_pos.ne', hN1.ne']
    exact (continuousOn_const.mul hcN_cont).congr hmN_eq
  -- Bound `|mN τ - cInf τ|` for `τ ∈ Icc 0 t`
  have hm_diff_τ : ∀ τ ∈ Icc (0 : ℝ) t,
      |mN τ - cInf τ| ≤
        (1 / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) * |f₁ τ - s_inf τ z₂.1 z₂.2| +
        ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ)) *
          coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ s_inf π₀ τ +
        (1 / σₓ ^ 2) * ∫ w, |‖z₁.2.1 - w.1.2.1‖ ^ 2 - ‖z₂.2.1 - w.2.2.1‖ ^ 2| ∂π₀ := by
    intro τ hτ
    -- Rewrite `mN τ` and `cInf τ` as integrals over `π₀`
    have hmN_eq_pi : mN τ = ∫ w,
        competitionPotential sₘ Rₘ σᵣ σₓ (f₁ τ)
          (empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ)
          ‖z₁.2.1 - w.1.2.1‖ ∂π₀ := by
      dsimp only [mN, μ_emp]; rw [meanCompetitionPotential_def]
      rw [populationEmpiricalMeasure_eq_map_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
        x s₀ S γ hs₀_low hs₀_high hS_high hγ τ]
      have hmeas_emp := measurable_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
        x s₀ S γ hs₀_low hs₀_high hS_high hγ τ
      have hmeas_pot : Measurable (fun z' : PhasePt ↦
          competitionPotential sₘ Rₘ σᵣ σₓ (f₁ τ) z'.1 ‖z₁.2.1 - z'.2.1‖) := by
        simp_rw [competitionPotential_def]
        refine Measurable.mul (Measurable.div
          (Real.measurable_log.comp (measurable_fst.div_const sₘ))
          (measurable_const.mul (measurable_const.add
            (((continuous_const.sub continuous_snd.fst).norm.pow 2).measurable.div_const
              (σₓ ^ 2))))) ?_
        exact measurable_const.add (Real.continuous_tanh.measurable.comp
          ((Real.measurable_log.comp (measurable_fst.div_const (f₁ τ))).div_const σᵣ))
      rw [ProbabilityMeasure.toMeasure_map
          (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ 0),
        integral_map hmeas_emp.aemeasurable hmeas_pot.aestronglyMeasurable]
      exact (hπ₀.integral_comp_fst (integrable_empMeasure_zero hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
        x s₀ S γ hs₀_low hs₀_high hS_high hγ
        (fun z' : PhasePt ↦ competitionPotential sₘ Rₘ σᵣ σₓ (f₁ τ)
          (empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ z'.1 z'.2 τ)
          ‖z₁.2.1 - z'.2.1‖)).aestronglyMeasurable).symm
    have hm_s_inf : Measurable (fun z' : PhasePt ↦
        meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int τ z'.1 z'.2) := by
      classical
      let U₀ : Set PhasePt := {z' | 0 < z'.1 ∧ z'.2 ∈ ThetaSet sₘ Rₘ γM}
      have hU₀_meas : MeasurableSet U₀ :=
        (isOpen_lt continuous_const continuous_fst).measurableSet.inter
          ((isClosed_univ.prod (isClosed_Icc.prod isClosed_Icc)).measurableSet.preimage
            measurable_snd)
      have hcont_U₀ : ContinuousOn (fun z' : PhasePt ↦
          meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int τ z'.1 z'.2) U₀ := by
        have h1 := (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
          hμ₀_int).choose_spec.1.1
        exact h1.comp
          (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn
          fun z' hz' ↦ ⟨hτ.1, hz'.1, hz'.2⟩
      have heq_pw : (fun z' : PhasePt ↦
          meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int τ z'.1 z'.2) =
          U₀.piecewise (fun z' : PhasePt ↦
            meanFieldFlow sₘ Rₘ σᵣ σₓ γM hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int τ z'.1 z'.2) Prod.fst := by
        ext z'; by_cases hz' : z' ∈ U₀
        · simp only [Set.piecewise, hz', ↓reduceIte]
        · simp only [Set.piecewise, hz', ↓reduceIte]
          exact (existsUnique_meanFieldFlow (σₓ := σₓ) hsₘ hRₘ hσᵣ hγM hsupp'
            hμ₀_int).choose_spec.1.2.2.2.2.2 τ z'.1 z'.2 fun h ↦ hz' ⟨h.2.1, h.2.2⟩
      rw [heq_pw]
      exact hcont_U₀.measurable_piecewise continuous_fst.continuousOn hU₀_meas
    have hcInf_eq_pi : cInf τ = ∫ w,
        competitionPotential sₘ Rₘ σᵣ σₓ (s_inf τ z₂.1 z₂.2) (s_inf τ w.2.1 w.2.2)
          ‖z₂.2.1 - w.2.2.1‖ ∂π₀ := by
      dsimp only [cInf]; rw [meanFieldCompetitionIndex_def]
      have hmeas_z' : Measurable (fun z' : PhasePt ↦
          competitionPotential sₘ Rₘ σᵣ σₓ (s_inf τ z₂.1 z₂.2) (s_inf τ z'.1 z'.2)
            ‖z₂.2.1 - z'.2.1‖) := by
        simp_rw [competitionPotential_def]
        refine Measurable.mul (Measurable.div
          (Real.measurable_log.comp (hm_s_inf.div_const sₘ))
          (measurable_const.mul (measurable_const.add
            (((continuous_const.sub continuous_snd.fst).norm.pow 2).measurable.div_const
              (σₓ ^ 2))))) ?_
        exact measurable_const.add (Real.continuous_tanh.measurable.comp
          ((Real.measurable_log.comp (hm_s_inf.div_const (s_inf τ z₂.1 z₂.2))).div_const σᵣ))
      exact (hπ₀.integral_comp_snd hmeas_z'.aestronglyMeasurable).symm
    -- Integrability of the two potentials under `π₀`
    have hint_p1 : Integrable (fun w : PhasePt × PhasePt ↦
        competitionPotential sₘ Rₘ σᵣ σₓ (f₁ τ)
          (empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ)
          ‖z₁.2.1 - w.1.2.1‖) π₀ :=
      hπ₀.integrable_comp_fst (integrable_empMeasure_zero hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
        x s₀ S γ hs₀_low hs₀_high hS_high hγ
        (fun z' : PhasePt ↦ competitionPotential sₘ Rₘ σᵣ σₓ (f₁ τ)
          (empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ z'.1 z'.2 τ)
          ‖z₁.2.1 - z'.2.1‖))
    have hint_p2 : Integrable (fun w : PhasePt × PhasePt ↦
        competitionPotential sₘ Rₘ σᵣ σₓ (s_inf τ z₂.1 z₂.2) (s_inf τ w.2.1 w.2.2)
          ‖z₂.2.1 - w.2.2.1‖) π₀ := by
      refine hπ₀.integrable_comp_snd (f := fun z' : PhasePt ↦
        competitionPotential sₘ Rₘ σᵣ σₓ (s_inf τ z₂.1 z₂.2) (s_inf τ z'.1 z'.2)
          ‖z₂.2.1 - z'.2.1‖) ?_
      refine (integrable_const (1 : ℝ)).mono' ?_ ?_
      · simp_rw [competitionPotential_def]
        exact (Measurable.mul (Measurable.div
          (Real.measurable_log.comp (hm_s_inf.div_const sₘ))
          (measurable_const.mul (measurable_const.add
            (((continuous_const.sub continuous_snd.fst).norm.pow 2).measurable.div_const
              (σₓ ^ 2)))))
          (measurable_const.add (Real.continuous_tanh.measurable.comp
            ((Real.measurable_log.comp (hm_s_inf.div_const (s_inf τ z₂.1 z₂.2))).div_const σᵣ)))
          ).aestronglyMeasurable
      · filter_upwards [hsupp] with z' ⟨hz'1, hz'2, _, hz'θ⟩
        obtain ⟨hlo, hhi⟩ := meanFieldFlow_mem_Ioo hsₘ hRₘ hσᵣ hγM hsupp_Ioo hμ₀_int
          hτ.1 hz'1 hz'θ hz'2
        have hθ' := hz'θ; simp only [mem_thetaSet_iff] at hθ'
        rw [Real.norm_eq_abs, abs_of_nonneg (competitionPotential_nonneg hsₘ hRₘ hlo.le)]
        exact competitionPotential_le_one hsₘ hRₘ hlo.le (hhi.le.trans hθ'.1.2)
    have hs₂_ge_sMin : empiricalMinSize N sₘ Rₘ ≤ s_inf τ z₂.1 z₂.2 := by
      obtain ⟨hlo, _⟩ := meanFieldFlow_mem_Ioo hsₘ hRₘ hσᵣ hγM hsupp_Ioo hμ₀_int
        hτ.1 hz₂_low hθ₂_mem hz₂_high
      exact (empiricalMinSize_le hN hsₘ hRₘ).trans hlo.le
    have hae_w1_fin := hπ₀.measurePreserving_fst.quasiMeasurePreserving.ae
      (ae_empMeasure_zero_exists_fin hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ)
    have hvar_ae : ∀ᵐ w ∂π₀,
        |competitionPotential sₘ Rₘ σᵣ σₓ (f₁ τ)
            (empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
              hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ)
            ‖z₁.2.1 - w.1.2.1‖ -
          competitionPotential sₘ Rₘ σᵣ σₓ (s_inf τ z₂.1 z₂.2) (s_inf τ w.2.1 w.2.2)
            ‖z₂.2.1 - w.2.2.1‖| ≤
        (1 / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) * |f₁ τ - s_inf τ z₂.1 z₂.2| +
        ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ)) *
          |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ - s_inf τ w.2.1 w.2.2| +
        (1 / σₓ ^ 2) * |‖z₁.2.1 - w.1.2.1‖ ^ 2 - ‖z₂.2.1 - w.2.2.1‖ ^ 2| := by
      filter_upwards [hae_w1, hae_w1_fin, hae_w2] with w _ ⟨i, hwi⟩ ⟨hw2_1, hw2_2, _, hw2_θ⟩
      have hemp_eq : empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ =
          finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ τ i := by
        simp only [hwi]
        exact empiricalFlow_eq_finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ i τ
      obtain ⟨hsol_lo, hsol_hi⟩ := finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hτ.1 i
      have hw1_s_ge : sₘ ≤ empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ := by
        rw [hemp_eq]; exact hsol_lo.le
      have hw1_s_le : empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ ≤ sₘ * Real.exp Rₘ := by
        rw [hemp_eq]; exact (hsol_hi.trans (hS_high i)).le
      obtain ⟨hw2_lo, hw2_hi⟩ := meanFieldFlow_mem_Ioo hsₘ hRₘ hσᵣ hγM hsupp_Ioo hμ₀_int
        hτ.1 hw2_1 hw2_θ hw2_2
      have hθw2 := hw2_θ; simp only [mem_thetaSet_iff] at hθw2
      exact competitionPotential_variation_bound hsₘ hRₘ hσᵣ hσₓ
        (empiricalMinSize_pos sₘ Rₘ hsₘ) (hf₁_ge_sMin τ hτ.1) hs₂_ge_sMin
        hw1_s_ge hw1_s_le hw2_lo.le (hw2_hi.le.trans hθw2.1.2)
    have hint_emp_fst : Integrable (fun w : PhasePt × PhasePt ↦
        empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ) π₀ :=
      hπ₀.integrable_comp_fst (integrable_empMeasure_zero hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
        x s₀ S γ hs₀_low hs₀_high hS_high hγ
        (fun z' : PhasePt ↦ empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ z'.1 z'.2 τ))
    have hint_sinf_snd : Integrable (fun w : PhasePt × PhasePt ↦ s_inf τ w.2.1 w.2.2) π₀ := by
      refine hπ₀.integrable_comp_snd (f := fun z' : PhasePt ↦ s_inf τ z'.1 z'.2) ?_
      refine (integrable_const (sₘ * Real.exp Rₘ)).mono' hm_s_inf.aestronglyMeasurable ?_
      filter_upwards [hsupp] with z' ⟨hz'1, hz'2, _, hz'θ⟩
      obtain ⟨hlo, hhi⟩ := meanFieldFlow_mem_Ioo hsₘ hRₘ hσᵣ hγM hsupp_Ioo hμ₀_int
        hτ.1 hz'1 hz'θ hz'2
      have hθ' := hz'θ; simp only [mem_thetaSet_iff] at hθ'
      rw [Real.norm_of_nonneg (hsₘ.trans hlo).le]
      exact (hhi.le.trans hθ'.1.2)
    have hint_sp_p : Integrable (fun w : PhasePt × PhasePt ↦
        |‖z₁.2.1 - w.1.2.1‖ ^ 2 - ‖z₂.2.1 - w.2.2.1‖ ^ 2|) π₀ := by
      have hsp1 : Integrable (fun w : PhasePt × PhasePt ↦ ‖z₁.2.1 - w.1.2.1‖ ^ 2) π₀ :=
        hπ₀.integrable_comp_fst (integrable_empMeasure_zero hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
          x s₀ S γ hs₀_low hs₀_high hS_high hγ (fun z' : PhasePt ↦ ‖z₁.2.1 - z'.2.1‖ ^ 2))
      have hsp2 : Integrable (fun w : PhasePt × PhasePt ↦ ‖z₂.2.1 - w.2.2.1‖ ^ 2) π₀ := by
        refine ((integrable_const (2 * ‖z₂.2.1‖ ^ 2)).add
          ((hπ₀.integrable_comp_snd hμ₀x_sq).const_mul 2)).mono'
          (by fun_prop) (Eventually.of_forall fun w ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖z₂.2.1 - w.2.2.1‖ ≤ ‖z₂.2.1‖ + ‖w.2.2.1‖ := norm_sub_le _ _
        have hsq : ‖z₂.2.1 - w.2.2.1‖ ^ 2 ≤ (‖z₂.2.1‖ + ‖w.2.2.1‖) ^ 2 := by gcongr
        dsimp only [Pi.add_apply]
        nlinarith only [hsq, sq_nonneg (‖z₂.2.1‖ - ‖w.2.2.1‖)]
      exact (hsp1.sub hsp2).abs
    have hint_gap_p : Integrable (fun w : PhasePt × PhasePt ↦
        |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ - s_inf τ w.2.1 w.2.2|) π₀ :=
      (hint_emp_fst.sub hint_sinf_snd).abs
    have h_int_ae := MeasureTheory.abs_integral_le_integral_abs.trans
      (integral_mono_ae (hint_p1.sub hint_p2).abs
        (((integrable_const _).add (hint_gap_p.const_mul _)).add (hint_sp_p.const_mul _)) hvar_ae)
    simp only [Pi.sub_apply, Pi.add_apply] at h_int_ae
    rw [integral_sub hint_p1 hint_p2, ← hmN_eq_pi, ← hcInf_eq_pi] at h_int_ae
    have hi_12 : Integrable (fun w : PhasePt × PhasePt ↦
        (1 / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) * |f₁ τ - s_inf τ z₂.1 z₂.2| +
        ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ)) *
          |empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ w.1.1 w.1.2 τ - s_inf τ w.2.1 w.2.2|) π₀ :=
      (integrable_const _).add (hint_gap_p.const_mul _)
    rw [integral_add hi_12 (hint_sp_p.const_mul _),
      integral_add (integrable_const _) (hint_gap_p.const_mul _),
      MeasureTheory.integral_const, probReal_univ, one_smul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at h_int_ae
    dsimp only [coupledFlowGap]
    exact h_int_ae
  -- Combine `T₁`, `T₂`, `T₃` to bound `|CN - CInf|`
  have hT3 :
      |(z₁.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cN τ) * Real.exp (z₁.2.2.2 * (τ - t))) -
        z₂.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cInf τ) * Real.exp (z₂.2.2.2 * (τ - t))| ≤
      t * |z₁.2.2.2 - z₂.2.2.2| + 1 / ((N : ℝ) - 1) + γM * ∫ τ in (0 : ℝ)..t, |mN τ - cInf τ| := by
    have htri := abs_sub_le
      (z₁.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cN τ) * Real.exp (z₁.2.2.2 * (τ - t)))
      (z₂.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cN τ) * Real.exp (z₂.2.2.2 * (τ - t)))
      (z₂.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cInf τ) * Real.exp (z₂.2.2.2 * (τ - t)))
    have hint_a : IntervalIntegrable
        (fun τ ↦ (1 - cN τ) * Real.exp (z₂.2.2.2 * (τ - t))) volume 0 t :=
      ((continuousOn_const.sub hcN_cont).mul (by fun_prop)).intervalIntegrable_of_Icc ht
    have hint_b : IntervalIntegrable
        (fun τ ↦ (1 - cInf τ) * Real.exp (z₂.2.2.2 * (τ - t))) volume 0 t :=
      ((continuousOn_const.sub hcInf_cont).mul (by fun_prop)).intervalIntegrable_of_Icc ht
    have hint_diff1 : IntervalIntegrable
        (fun τ ↦ (cInf τ - mN τ) * Real.exp (z₂.2.2.2 * (τ - t))) volume 0 t :=
      ((hcInf_cont.sub hmN_cont).mul (by fun_prop)).intervalIntegrable_of_Icc ht
    have hint_diff2 : IntervalIntegrable
        (fun τ ↦ (1 / ((N : ℝ) - 1)) * (mN τ * Real.exp (z₂.2.2.2 * (τ - t)))) volume 0 t :=
      (continuousOn_const.mul (hmN_cont.mul (by fun_prop))).intervalIntegrable_of_Icc ht
    have hT3b :
        |(z₂.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cN τ) * Real.exp (z₂.2.2.2 * (τ - t))) -
          z₂.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cInf τ) * Real.exp (z₂.2.2.2 * (τ - t))| ≤
        1 / ((N : ℝ) - 1) + γM * ∫ τ in (0 : ℝ)..t, |mN τ - cInf τ| := by
      rw [← mul_sub z₂.2.2.2, abs_mul, abs_of_pos hγ₂_pos,
        ← intervalIntegral.integral_sub hint_a hint_b]
      have hsplit_int :
          ∫ τ in (0 : ℝ)..t, ((1 - cN τ) * Real.exp (z₂.2.2.2 * (τ - t)) -
            (1 - cInf τ) * Real.exp (z₂.2.2.2 * (τ - t))) =
          (∫ τ in (0 : ℝ)..t, (cInf τ - mN τ) * Real.exp (z₂.2.2.2 * (τ - t))) -
            (1 / ((N : ℝ) - 1)) * ∫ τ in (0 : ℝ)..t, mN τ * Real.exp (z₂.2.2.2 * (τ - t)) := by
        have hcongr : ∫ τ in (0 : ℝ)..t, ((1 - cN τ) * Real.exp (z₂.2.2.2 * (τ - t)) -
              (1 - cInf τ) * Real.exp (z₂.2.2.2 * (τ - t))) =
            ∫ τ in (0 : ℝ)..t, ((cInf τ - mN τ) * Real.exp (z₂.2.2.2 * (τ - t)) -
              (1 / ((N : ℝ) - 1)) * (mN τ * Real.exp (z₂.2.2.2 * (τ - t)))) := by
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          have hcN_eq : cN τ = ((N : ℝ) / ((N : ℝ) - 1)) * mN τ := rfl
          rw [hcN_eq]; field_simp [hN1.ne']; ring
        rw [hcongr, intervalIntegral.integral_sub hint_diff1 hint_diff2,
          intervalIntegral.integral_const_mul]
      have hpart1 :
          z₂.2.2.2 * |∫ τ in (0 : ℝ)..t, (cInf τ - mN τ) * Real.exp (z₂.2.2.2 * (τ - t))| ≤
          γM * ∫ τ in (0 : ℝ)..t, |mN τ - cInf τ| := by
        calc z₂.2.2.2 * |∫ τ in (0 : ℝ)..t, (cInf τ - mN τ) * Real.exp (z₂.2.2.2 * (τ - t))|
            ≤ γM * ∫ τ in (0 : ℝ)..t, |(cInf τ - mN τ) * Real.exp (z₂.2.2.2 * (τ - t))| :=
              mul_le_mul hγ₂_le (intervalIntegral.abs_integral_le_integral_abs ht)
                (abs_nonneg _) hγM.le
          _ ≤ γM * ∫ τ in (0 : ℝ)..t, |mN τ - cInf τ| := by
              refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht
                hint_diff1.abs ((hmN_cont.sub hcInf_cont).abs.intervalIntegrable_of_Icc ht)
                fun τ hτ ↦ ?_) hγM.le
              have hexp1 : Real.exp (z₂.2.2.2 * (τ - t)) ≤ 1 :=
                Real.exp_le_one_iff.mpr
                  (mul_nonpos_of_nonneg_of_nonpos hγ₂_pos.le (by linarith [hτ.2]))
              rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
              exact mul_le_of_le_one_right (abs_nonneg _) hexp1
      have hpart2 : z₂.2.2.2 * |(1 / ((N : ℝ) - 1)) *
            ∫ τ in (0 : ℝ)..t, mN τ * Real.exp (z₂.2.2.2 * (τ - t))| ≤ 1 / ((N : ℝ) - 1) := by
        have hm_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, mN τ * Real.exp (z₂.2.2.2 * (τ - t)) :=
          intervalIntegral.integral_nonneg ht fun τ hτ ↦
            mul_nonneg (hmN_bounds τ hτ.1).1 (Real.exp_pos _).le
        have hm_le : ∫ τ in (0 : ℝ)..t, mN τ * Real.exp (z₂.2.2.2 * (τ - t)) ≤
            ∫ τ in (0 : ℝ)..t, Real.exp (z₂.2.2.2 * (τ - t)) :=
          intervalIntegral.integral_mono_on ht
            ((hmN_cont.mul ((by fun_prop : Continuous fun τ ↦
              Real.exp (z₂.2.2.2 * (τ - t))).continuousOn)).intervalIntegrable_of_Icc ht)
            ((by fun_prop : Continuous fun τ ↦ Real.exp (z₂.2.2.2 * (τ - t))).intervalIntegrable
              0 t)
            fun τ hτ ↦ mul_le_of_le_one_left (Real.exp_pos _).le (hmN_bounds τ hτ.1).2
        have hg_le : z₂.2.2.2 * ∫ τ in (0 : ℝ)..t, Real.exp (z₂.2.2.2 * (τ - t)) ≤ 1 := by
          rw [gamma_integral_exp_sub_pos ht]; linarith [Real.exp_pos (-z₂.2.2.2 * t)]
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hN1), abs_of_nonneg hm_nn]
        calc z₂.2.2.2 *
              ((1 / ((N : ℝ) - 1)) * ∫ τ in (0 : ℝ)..t, mN τ * Real.exp (z₂.2.2.2 * (τ - t)))
            = (1 / ((N : ℝ) - 1)) *
                (z₂.2.2.2 * ∫ τ in (0 : ℝ)..t, mN τ * Real.exp (z₂.2.2.2 * (τ - t))) := by
              ring
          _ ≤ (1 / ((N : ℝ) - 1)) *
                (z₂.2.2.2 * ∫ τ in (0 : ℝ)..t, Real.exp (z₂.2.2.2 * (τ - t))) := by
              gcongr
          _ ≤ (1 / ((N : ℝ) - 1)) * 1 := by gcongr
          _ = 1 / ((N : ℝ) - 1) := mul_one _
      rw [hsplit_int]
      have hmul_sub := mul_le_mul_of_nonneg_left
        (abs_sub (∫ τ in (0 : ℝ)..t, (cInf τ - mN τ) * Real.exp (z₂.2.2.2 * (τ - t)))
          ((1 / ((N : ℝ) - 1)) * ∫ τ in (0 : ℝ)..t, mN τ * Real.exp (z₂.2.2.2 * (τ - t))))
        hγ₂_pos.le
      rw [mul_add] at hmul_sub
      linarith only [hmul_sub, hpart1, hpart2]
    linarith only [htri, hT2, hT3b]
  have hCN_diff : |CN - CInf| ≤
      2 / ((N : ℝ) - 1) + t * |z₁.2.2.2 - z₂.2.2.2| +
        γM * ∫ τ in (0 : ℝ)..t, |mN τ - cInf τ| := by
    change |(z₁.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cN τ) * Real.exp (γN * (τ - t))) -
        z₂.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cInf τ) * Real.exp (z₂.2.2.2 * (τ - t))| ≤
      2 / ((N : ℝ) - 1) + t * |z₁.2.2.2 - z₂.2.2.2| +
        γM * ∫ τ in (0 : ℝ)..t, |mN τ - cInf τ|
    have htri := abs_sub_le
      (z₁.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cN τ) * Real.exp (γN * (τ - t)))
      (z₁.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cN τ) * Real.exp (z₁.2.2.2 * (τ - t)))
      (z₂.2.2.2 * ∫ τ in (0 : ℝ)..t, (1 - cInf τ) * Real.exp (z₂.2.2.2 * (τ - t)))
    have h2N : (1 : ℝ) / ((N : ℝ) - 1) + 1 / ((N : ℝ) - 1) = 2 / ((N : ℝ) - 1) := by ring
    linarith only [htri, hT1, hT3, h2N]
  have hgap_cont : ContinuousOn (coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ s_inf π₀) (Icc 0 t) :=
    continuousOn_coupledFlowGap hN hsₘ hRₘ hσᵣ hγM hs₀_low hs₀_high hS_high hγ hsupp hμ₀_int hπ₀
  have hf₁_cont : ContinuousOn f₁ (Icc 0 t) := fun τ hτ ↦
    (hasDerivWithinAt_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ z₁.1 z₁.2 hz₁_low hz₁_high hS₁_high hγ₁_pos hτ.1
      ).continuousWithinAt.mono Icc_subset_Ici_self
  have hs₂_cont : ContinuousOn (fun τ ↦ s_inf τ z₂.1 z₂.2) (Icc 0 t) := fun τ hτ ↦
    (hasDerivWithinAt_meanFieldFlow hsₘ hRₘ hσᵣ hγM hsupp' hμ₀_int
      hτ.1 (hsₘ.trans hz₂_low) hθ₂_mem).continuousWithinAt.mono Icc_subset_Ici_self
  -- Integrate `hm_diff_τ` over `0..t`
  have hint_m_diff : ∫ τ in (0 : ℝ)..t, |mN τ - cInf τ| ≤
      (1 / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) *
        (∫ τ in (0 : ℝ)..t, |f₁ τ - s_inf τ z₂.1 z₂.2|) +
      ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ)) *
        (∫ τ in (0 : ℝ)..t, coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ s_inf π₀ τ) +
      (1 / σₓ ^ 2) * (∫ τ in (0 : ℝ)..t,
        ∫ w, |‖z₁.2.1 - w.1.2.1‖ ^ 2 - ‖z₂.2.1 - w.2.2.1‖ ^ 2| ∂π₀) := by
    let c₁ := 1 / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)
    let c₂ := (2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ)
    let c₃ := 1 / σₓ ^ 2
    let sp := ∫ w, |‖z₁.2.1 - w.1.2.1‖ ^ 2 - ‖z₂.2.1 - w.2.2.1‖ ^ 2| ∂π₀
    have hi1 : IntervalIntegrable (fun τ ↦ c₁ * |f₁ τ - s_inf τ z₂.1 z₂.2|) volume 0 t :=
      (ContinuousOn.mul continuousOn_const (hf₁_cont.sub hs₂_cont).abs).intervalIntegrable_of_Icc ht
    have hi2 : IntervalIntegrable (fun τ ↦ c₂ * coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ s_inf π₀ τ) volume 0 t :=
      (ContinuousOn.mul continuousOn_const hgap_cont).intervalIntegrable_of_Icc ht
    have hi3 : IntervalIntegrable (fun _ : ℝ ↦ c₃ * sp) volume 0 t := intervalIntegrable_const
    have hi_lhs : IntervalIntegrable (fun τ ↦ |mN τ - cInf τ|) volume 0 t :=
      (hmN_cont.sub hcInf_cont).abs.intervalIntegrable_of_Icc ht
    calc ∫ τ in (0 : ℝ)..t, |mN τ - cInf τ|
        ≤ ∫ τ in (0 : ℝ)..t, (c₁ * |f₁ τ - s_inf τ z₂.1 z₂.2| +
            c₂ * coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
              hs₀_low hs₀_high hS_high hγ s_inf π₀ τ + c₃ * sp) :=
          intervalIntegral.integral_mono_on ht hi_lhs
            ((hi1.add hi2).add hi3) hm_diff_τ
      _ = c₁ * (∫ τ in (0 : ℝ)..t, |f₁ τ - s_inf τ z₂.1 z₂.2|) +
          c₂ * (∫ τ in (0 : ℝ)..t, coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ s_inf π₀ τ) +
          c₃ * (∫ _τ in (0 : ℝ)..t, sp) := by
          rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
            intervalIntegral.integral_add hi1 hi2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
  -- Bound `|flowProfile sₘ t z₁.1 γN z₁.2.2.1 CN - flowProfile sₘ t z₁.1 z₁.2.2.2 z₁.2.2.1 CN|`
  have hfp_gamma :
      |flowProfile sₘ t z₁.1 γN z₁.2.2.1 CN -
        flowProfile sₘ t z₁.1 z₁.2.2.2 z₁.2.2.1 CN| ≤
      t * ((1 / (2 * Rₘ)) *
        (z₁.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (z₁.1 / sₘ) *
          Real.log (z₁.2.2.1 / sₘ))) / ((N : ℝ) - 1) :=
    flowProfile_gamma_empirical_gap hN hsₘ hRₘ hz₁_low hz₁_sMax hz₁_high hS₁_high
      hγ₁_pos hCN_bounds ht
  -- Apply `flowProfile_four_var_lip`
  have hfp_lip := flowProfile_four_var_lip hsₘ
    hz₁_low.le hz₁_sMax hz₂_low.le hz₂_sMax
    (hz₁_low.trans hz₁_high).le hS₁_high.le (hz₂_low.trans hz₂_high).le
    hγ₁_pos.le hγ₂_pos.le hCN_bounds hCInf_bounds.1 hCInf_bounds.2 ht
  have htri_fp :
      |flowProfile sₘ t z₁.1 γN z₁.2.2.1 CN - flowProfile sₘ t z₂.1 z₂.2.2.2 z₂.2.2.1 CInf| ≤
      |flowProfile sₘ t z₁.1 γN z₁.2.2.1 CN - flowProfile sₘ t z₁.1 z₁.2.2.2 z₁.2.2.1 CN| +
      |flowProfile sₘ t z₁.1 z₁.2.2.2 z₁.2.2.1 CN -
        flowProfile sₘ t z₂.1 z₂.2.2.2 z₂.2.2.1 CInf| :=
    abs_sub_le _ _ _
  have h_lhs_eq : empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ z₁.1 z₁.2 t = f₁ t := rfl
  rw [h_lhs_eq, hf₁_eq, hsInf_eq]
  have hlog_z1_le : Real.log (z₁.1 / sₘ) ≤ Real.log (s₀Max / sₘ) :=
    Real.log_le_log (div_pos (hsₘ.trans hz₁_low) hsₘ) (div_le_div_of_nonneg_right hz₁_sMax hsₘ.le)
  have hlog_z1_nn : 0 ≤ Real.log (z₁.1 / sₘ) := Real.log_nonneg ((one_le_div hsₘ).mpr hz₁_low.le)
  have h_term1 :
      t * s₀Max * Real.log (z₁.1 / sₘ) * Real.exp (2 * Rₘ) * |z₁.2.2.2 - z₂.2.2.2| +
        s₀Max * Real.exp (2 * Rₘ) * Rₘ * (t * |z₁.2.2.2 - z₂.2.2.2|) ≤
      dobrushinAlphaGamma sₘ Rₘ s₀Max * t * |z₁.2.2.2 - z₂.2.2.2| := by
    have hmul1 : t * s₀Max * Real.log (z₁.1 / sₘ) * Real.exp (2 * Rₘ) * |z₁.2.2.2 - z₂.2.2.2| ≤
        t * s₀Max * Real.log (s₀Max / sₘ) * Real.exp (2 * Rₘ) * |z₁.2.2.2 - z₂.2.2.2| := by
      gcongr
    have heq_ag : dobrushinAlphaGamma sₘ Rₘ s₀Max * t * |z₁.2.2.2 - z₂.2.2.2| =
        t * s₀Max * Real.log (s₀Max / sₘ) * Real.exp (2 * Rₘ) * |z₁.2.2.2 - z₂.2.2.2| +
          s₀Max * Real.exp (2 * Rₘ) * Rₘ * (t * |z₁.2.2.2 - z₂.2.2.2|) := by
      dsimp only [dobrushinAlphaGamma]; ring
    linarith only [hmul1, heq_ag]
  set I_pt : ℝ := ∫ τ in (0 : ℝ)..t, |f₁ τ - s_inf τ z₂.1 z₂.2|
  set I_gap : ℝ := ∫ τ in (0 : ℝ)..t, coupledFlowGap hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
    hs₀_low hs₀_high hS_high hγ s_inf π₀ τ
  set I_sp : ℝ := ∫ τ in (0 : ℝ)..t,
    ∫ w, |‖z₁.2.1 - w.1.2.1‖ ^ 2 - ‖z₂.2.1 - w.2.2.1‖ ^ 2| ∂π₀
  have hC_sub_bound :
      s₀Max * Real.exp (2 * Rₘ) * Rₘ * |CN - CInf| ≤
      s₀Max * Real.exp (2 * Rₘ) * Rₘ *
        (2 / ((N : ℝ) - 1) + t * |z₁.2.2.2 - z₂.2.2.2| +
          γM * ((1 / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) * I_pt +
            ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ)) * I_gap +
            (1 / σₓ ^ 2) * I_sp)) := by
    have h_mul_g := mul_le_mul_of_nonneg_left hint_m_diff hγM.le
    change γM * ∫ τ in (0 : ℝ)..t, |mN τ - cInf τ| ≤
      γM * ((1 / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) * I_pt +
        ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ)) * I_gap +
        (1 / σₓ ^ 2) * I_sp) at h_mul_g
    exact mul_le_mul_of_nonneg_left (by linarith only [hCN_diff, h_mul_g]) (by positivity)
  have h_alg :
      t * ((1 / (2 * Rₘ)) *
        (z₁.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (z₁.1 / sₘ) *
          Real.log (z₁.2.2.1 / sₘ))) / ((N : ℝ) - 1) +
      s₀Max * Real.exp (2 * Rₘ) * Rₘ *
        (2 / ((N : ℝ) - 1) +
          γM * ((1 / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) * I_pt +
            ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ)) * I_gap +
            (1 / σₓ ^ 2) * I_sp)) =
      (2 * s₀Max * Real.exp (2 * Rₘ) * Rₘ) / ((N : ℝ) - 1) +
        t * ((1 / (2 * Rₘ)) *
          (z₁.2.2.2 * (s₀Max * Real.exp (2 * Rₘ)) * Real.log (z₁.1 / sₘ) *
            Real.log (z₁.2.2.1 / sₘ) +
          s₀Max * Real.exp (2 * Rₘ) * Rₘ * z₁.2.2.2 * Real.log (z₁.2.2.1 / sₘ))) /
          ((N : ℝ) - 1) +
        (s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM / σₓ ^ 2) * I_sp +
        ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) / (2 * empiricalMinSize N sₘ Rₘ * σᵣ)) * I_pt +
        ((s₀Max * Real.exp (2 * Rₘ) * Rₘ * γM) * ((2 * σᵣ + Rₘ) / (2 * Rₘ * sₘ * σᵣ))) * I_gap -
        t * ((1 / (2 * Rₘ)) *
          (s₀Max * Real.exp (2 * Rₘ) * Rₘ * z₁.2.2.2 * Real.log (z₁.2.2.1 / sₘ))) /
          ((N : ℝ) - 1) := by
    ring
  have h_extra2_nn : 0 ≤ t * ((1 / (2 * Rₘ)) *
      (s₀Max * Real.exp (2 * Rₘ) * Rₘ * z₁.2.2.2 * Real.log (z₁.2.2.1 / sₘ))) /
      ((N : ℝ) - 1) := by
    have := hlogS₁.1
    positivity
  have h_s_prod : s₀Max * Real.exp (2 * Rₘ) * Rₘ * (t * |z₁.2.2.2 - z₂.2.2.2|) =
      s₀Max * Real.exp (2 * Rₘ) * Rₘ * (t * |z₁.2.2.2 - z₂.2.2.2|) := rfl
  dsimp only [dobrushinAlphaS]
  linarith only [htri_fp, hfp_gamma, hfp_lip, hC_sub_bound, h_alg, h_extra2_nn, h_s_prod, h_term1]

end

end Papers.arxiv_2207_01748
