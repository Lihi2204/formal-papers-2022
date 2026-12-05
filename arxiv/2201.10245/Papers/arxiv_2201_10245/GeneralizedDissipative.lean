/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Wang, Mikael Johansson, "On Uniform
   Boundedness Properties of SGD and its Momentum Variants", arXiv:2201.10245 (v1),
   https://arxiv.org/abs/2201.10245. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10245.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# SGD and Momentum SGD under Generalized $R$-Dissipativity (`arXiv:2201.10245v1`, Section 4)

Formalization of the valid results in Section 4 and Appendix C of
Xiaoyu Wang and Mikael Johansson, *On Uniform Boundedness Properties of SGD and its Momentum
Variants* (`arXiv:2201.10245v1`), using only standard Lean axioms.

## Main results

* `rem_general_dissipative`, `rem_general_dissipative_zero_tau`:
  transfer of origin-centered generalized dissipativity to generalized $R$-dissipativity around
  $x^{\ast}$ under $\tau$-growth gradients.
* `mom_lem2_1_const`, `mom_lem2_1_decay`: conditional one-step drift
  bounds for $\tilde{x}_{n+1}$ under pointwise generalized dissipativity at $x_n$.
* `mom_general_decaying_exp` (, exponential decay bullet): uniform
  boundedness of $\mathbb{E}[\|x_n - x^{\ast}\|^2]$ and $\mathbb{E}[f(x_n) - f(x^{\ast})]$ for all
  stochastic gradient oracles under exponentially decaying step-sizes.

Refutations of the false uniform boundedness claims in Section 4 (,
, the polynomial bullet of , and both the
all-iteration and $N$-independent finite-horizon wordings of ) appear
in `Papers/arxiv_2201_10245/GeneralizedDissipativeRefutations.lean`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2201_10245

/-! ### Origin-centered generalized dissipativity (`rem:general:dissipative`) -/

private lemma norm_sub_rpow_ge_half {E : Type*} [SeminormedAddCommGroup E]
    {x xStar : E} {p R : ℝ} (hp0 : 0 ≤ p) (hR : 2 * ‖xStar‖ ≤ R) (hx : R ≤ ‖x - xStar‖) :
    ‖x - xStar‖ ^ p / 2 ^ p ≤ ‖x‖ ^ p := by
  have hhalf : ‖x - xStar‖ / 2 ≤ ‖x‖ := by
    have htri : ‖x - xStar‖ ≤ ‖x‖ + ‖xStar‖ := by
      simpa [sub_eq_add_neg] using norm_add_le x (-xStar)
    linarith
  have hpow := Real.rpow_le_rpow (by positivity) hhalf hp0
  rwa [Real.div_rpow (norm_nonneg _) (by positivity)] at hpow

private lemma inner_grad_xStar_le_pos_tau {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {gradf : E → E} {x xStar : E} {p τ θ₁' θ₃ R : ℝ}
    (hgrowth : HasTauGrowthGradOutside gradf xStar τ θ₃ R)
    (hτ : 0 < τ) (hτp : τ ≤ p / 2) (hθ₁' : 0 < θ₁') (hθ₃ : 0 < θ₃)
    (hR1 : 1 ≤ R) (hx : R ≤ ‖x - xStar‖) :
    ⟪gradf x, xStar⟫_ℝ ≤
      (θ₁' / 2 ^ (p + 1)) * ‖x - xStar‖ ^ p +
        ‖xStar‖ ^ (p / (p - τ)) /
          (((θ₁' * p / (τ * 2 ^ (p + 1))) ^ (τ / p) / Real.sqrt (2 * θ₃)) ^ (p / (p - τ)) *
            (p / (p - τ))) := by
  have hp : 0 < p := by linarith
  have hpτ : 0 < p - τ := by linarith
  set α₁ : ℝ := p / τ
  set α₂ : ℝ := p / (p - τ)
  set c : ℝ := θ₁' * p / (τ * 2 ^ (p + 1))
  set s : ℝ := c ^ (τ / p) / Real.sqrt (2 * θ₃)
  have hα₁ : 1 < α₁ := (one_lt_div hτ).2 (by linarith)
  have hconj : α₁.HolderConjugate α₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨hα₁, ?_⟩
    dsimp [α₁, α₂]
    field_simp
    ring
  have hc_pos : 0 < c := by positivity
  have hs_pos : 0 < s := by positivity
  have hyoung := Real.young_inequality_of_nonneg
    (mul_nonneg hs_pos.le (norm_nonneg (gradf x)))
    (div_nonneg (norm_nonneg xStar) hs_pos.le) hconj
  have hcs : ⟪gradf x, xStar⟫_ℝ ≤ (s * ‖gradf x‖) * (‖xStar‖ / s) :=
    le_trans (real_inner_le_norm _ _) (by field_simp; rfl)
  have hpow1 : 1 ≤ ‖x - xStar‖ ^ (2 * τ) := Real.one_le_rpow (le_trans hR1 hx) (by positivity)
  have hgrad_sq : ‖gradf x‖ ^ 2 ≤ (Real.sqrt (2 * θ₃) * ‖x - xStar‖ ^ τ) ^ 2 := by
    have hg := hgrowth.2.2.2 x hx
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (‖x - xStar‖ ^ τ) 2,
      ← Real.rpow_mul (norm_nonneg _)]
    have h2τ : τ * (2 : ℕ) = 2 * τ := by norm_num; ring
    rw [h2τ]
    nlinarith
  have hgrad_le : ‖gradf x‖ ≤ Real.sqrt (2 * θ₃) * ‖x - xStar‖ ^ τ := by
    have hnn : 0 ≤ Real.sqrt (2 * θ₃) * ‖x - xStar‖ ^ τ := by positivity
    nlinarith [norm_nonneg (gradf x)]
  have hsgrad : s * ‖gradf x‖ ≤ c ^ (τ / p) * ‖x - xStar‖ ^ τ := by
    calc s * ‖gradf x‖ ≤ s * (Real.sqrt (2 * θ₃) * ‖x - xStar‖ ^ τ) := by gcongr
      _ = c ^ (τ / p) * ‖x - xStar‖ ^ τ := by
          dsimp [s]
          have : Real.sqrt (2 * θ₃) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
          field_simp
  have hterm1 : (s * ‖gradf x‖) ^ α₁ / α₁ ≤ (θ₁' / 2 ^ (p + 1)) * ‖x - xStar‖ ^ p := by
    have hpow := Real.rpow_le_rpow (mul_nonneg hs_pos.le (norm_nonneg _)) hsgrad
      (by positivity : 0 ≤ α₁)
    rw [Real.mul_rpow (Real.rpow_nonneg hc_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul hc_pos.le, ← Real.rpow_mul (norm_nonneg _)] at hpow
    have h1 : τ / p * α₁ = 1 := by dsimp [α₁]; field_simp
    have h2 : τ * α₁ = p := by dsimp [α₁]; field_simp
    rw [h1, Real.rpow_one, h2] at hpow
    calc (s * ‖gradf x‖) ^ α₁ / α₁ ≤ (c * ‖x - xStar‖ ^ p) / α₁ := by gcongr
      _ = (θ₁' / 2 ^ (p + 1)) * ‖x - xStar‖ ^ p := by dsimp [c, α₁]; field_simp
  have hterm2 : (‖xStar‖ / s) ^ α₂ / α₂ = ‖xStar‖ ^ α₂ / (s ^ α₂ * α₂) := by
    rw [Real.div_rpow (norm_nonneg _) hs_pos.le, div_div]
  linarith

/-- Transfer of origin-centered generalized dissipativity to generalized $R$-dissipativity around
$x^{\ast}$ for $\tau > 0$. -/
public theorem rem_general_dissipative {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {gradf : E → E} {xStar : E} {p τ θ₁' θ₂' θ₃ R : ℝ}
    (hgrowth : HasTauGrowthGradOutside gradf xStar τ θ₃ R)
    (hτ : 0 < τ) (hτp : τ ≤ p / 2) (hp2 : p < 2)
    (hθ₁' : 0 < θ₁') (hθ₂' : 0 ≤ θ₂') (hθ₃ : 0 < θ₃)
    (hR : max (2 * ‖xStar‖) 1 ≤ R)
    (horig : ∀ x : E, R ≤ ‖x - xStar‖ → θ₁' * ‖x‖ ^ p - θ₂' ≤ ⟪gradf x, x⟫_ℝ) :
    IsGeneralizedRDissipative gradf xStar p (θ₁' / 2 ^ (p + 1))
      (θ₂' + ‖xStar‖ ^ (p / (p - τ)) /
        (((θ₁' * p / (τ * 2 ^ (p + 1))) ^ (τ / p) / Real.sqrt (2 * θ₃)) ^ (p / (p - τ)) *
          (p / (p - τ)))) R := by
  have hp0 : 0 ≤ p := by linarith
  have hp : 0 < p := by linarith
  have hpτ : 0 < p - τ := by linarith
  have hR2 : 2 * ‖xStar‖ ≤ R := le_trans (le_max_left _ _) hR
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  have hc_pos : 0 < θ₁' * p / (τ * 2 ^ (p + 1)) := by positivity
  have hs_pos : 0 < (θ₁' * p / (τ * 2 ^ (p + 1))) ^ (τ / p) / Real.sqrt (2 * θ₃) := by positivity
  refine ⟨hp0, hp2, by positivity, by positivity, by linarith, fun x hx ↦ ?_⟩
  have hlow := norm_sub_rpow_ge_half hp0 hR2 hx
  have horig_x : (θ₁' / 2 ^ p) * ‖x - xStar‖ ^ p - θ₂' ≤ ⟪gradf x, x⟫_ℝ := by
    have h1 := horig x hx
    have h2 : θ₁' * (‖x - xStar‖ ^ p / 2 ^ p) ≤ θ₁' * ‖x‖ ^ p := by gcongr
    have h3 : θ₁' * (‖x - xStar‖ ^ p / 2 ^ p) = (θ₁' / 2 ^ p) * ‖x - xStar‖ ^ p := by ring
    linarith
  have hhigh := inner_grad_xStar_le_pos_tau hgrowth hτ hτp hθ₁' hθ₃ hR1 hx
  have hsplit : ⟪gradf x, x - xStar⟫_ℝ = ⟪gradf x, x⟫_ℝ - ⟪gradf x, xStar⟫_ℝ :=
    inner_sub_right (gradf x) x xStar
  have hpow2 : (2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ p * 2 := Real.rpow_add_one two_ne_zero p
  have hcoeff : (θ₁' / 2 ^ p) * ‖x - xStar‖ ^ p - (θ₁' / 2 ^ (p + 1)) * ‖x - xStar‖ ^ p =
      (θ₁' / 2 ^ (p + 1)) * ‖x - xStar‖ ^ p := by
    rw [hpow2]; field_simp; ring
  linarith

/-- Boundary case $\tau = 0$ of : bounded gradients outside radius
$R$ transfer origin-centered generalized dissipativity to generalized $R$-dissipativity around
$x^{\ast}$. -/
public theorem rem_general_dissipative_zero_tau {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {gradf : E → E} {xStar : E} {p θ₁' θ₂' θ₃ R : ℝ}
    (hgrowth : HasTauGrowthGradOutside gradf xStar 0 θ₃ R)
    (hp0 : 0 ≤ p) (hp2 : p < 2) (hθ₁' : 0 < θ₁') (hθ₂' : 0 ≤ θ₂') (hθ₃ : 0 ≤ θ₃)
    (hR : 2 * ‖xStar‖ ≤ R)
    (horig : ∀ x : E, R ≤ ‖x - xStar‖ → θ₁' * ‖x‖ ^ p - θ₂' ≤ ⟪gradf x, x⟫_ℝ) :
    IsGeneralizedRDissipative gradf xStar p (θ₁' / 2 ^ p)
      (θ₂' + Real.sqrt (2 * θ₃) * ‖xStar‖) R := by
  refine ⟨hp0, hp2, by positivity, by positivity, le_trans (by positivity) hR, fun x hx ↦ ?_⟩
  have hlow := norm_sub_rpow_ge_half hp0 hR hx
  have horig_x : (θ₁' / 2 ^ p) * ‖x - xStar‖ ^ p - θ₂' ≤ ⟪gradf x, x⟫_ℝ := by
    have h1 := horig x hx
    have h2 : θ₁' * (‖x - xStar‖ ^ p / 2 ^ p) ≤ θ₁' * ‖x‖ ^ p := by gcongr
    have h3 : θ₁' * (‖x - xStar‖ ^ p / 2 ^ p) = (θ₁' / 2 ^ p) * ‖x - xStar‖ ^ p := by ring
    linarith
  have hgrad_le : ‖gradf x‖ ≤ Real.sqrt (2 * θ₃) := by
    have hg := hgrowth.2.2.2 x hx
    simp only [mul_zero, Real.rpow_zero] at hg
    nlinarith [norm_nonneg (gradf x), Real.sqrt_nonneg (2 * θ₃),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * θ₃)]
  have hhigh : ⟪gradf x, xStar⟫_ℝ ≤ Real.sqrt (2 * θ₃) * ‖xStar‖ :=
    le_trans (real_inner_le_norm _ _) (by gcongr)
  have hsplit : ⟪gradf x, x - xStar⟫_ℝ = ⟪gradf x, x⟫_ℝ - ⟪gradf x, xStar⟫_ℝ :=
    inner_sub_right (gradf x) x xStar
  linarith

/-! ### Auxiliary momentum drift (`mom:lem2:1`) -/

private lemma norm_convex_comb_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (u v : E) :
    ‖a • u + (1 - a) • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + (1 - a) * ‖v‖ ^ 2 := by
  have htri := norm_add_le (a • u) ((1 - a) • v)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha0, Real.norm_of_nonneg (sub_nonneg.2 ha1)] at htri
  have h1 : ‖a • u + (1 - a) • v‖ ^ 2 ≤ (a * ‖u‖ + (1 - a) * ‖v‖) ^ 2 := by
    nlinarith [norm_nonneg (a • u + (1 - a) • v)]
  have : 0 ≤ a * (1 - a) * (‖u‖ - ‖v‖) ^ 2 :=
    mul_nonneg (mul_nonneg ha0 (sub_nonneg.2 ha1)) (sq_nonneg _)
  linarith [show a * ‖u‖ ^ 2 + (1 - a) * ‖v‖ ^ 2 - (a * ‖u‖ + (1 - a) * ‖v‖) ^ 2 =
    a * (1 - a) * (‖u‖ - ‖v‖) ^ 2 by ring]

private lemma memLp_two_norm_sub_sq_integrable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → E} (hX : MemLp X 2 μ) (xStar : E) :
    Integrable (fun ω ↦ ‖X ω - xStar‖ ^ 2) μ := by
  simpa [Real.norm_eq_abs, sq_abs] using
    (hX.sub (memLp_const xStar)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private lemma memLp_two_norm_sq_integrable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {μ : Measure Ω}
    {X : Ω → E} (hX : MemLp X 2 μ) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ := by
  simpa [Real.norm_eq_abs, sq_abs] using
    hX.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private lemma memLp_two_integrable_inner {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω}
    {X Y : Ω → E} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) μ := by
  refine Integrable.mono'
    ((memLp_two_norm_sq_integrable hX).add (memLp_two_norm_sq_integrable hY)) ?_ ?_
  · exact hX.aestronglyMeasurable.inner hY.aestronglyMeasurable
  · filter_upwards with ω
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (X ω) (Y ω)
    nlinarith [sq_nonneg (‖X ω‖ - ‖Y ω‖), sq_nonneg ‖X ω‖, sq_nonneg ‖Y ω‖]

private lemma mom_tilde_vec_step {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β : ℝ}
    (hβ : β ≠ 1) {n : ℕ} (hη_prev : momPrevStep η n ≠ 0) (hηn : η n ≠ 0) (ω : Ω) :
    momTildeIterate x₀ g η β (n + 1) ω =
      momStepRatio η n • momTildeIterate x₀ g η β n ω +
        (1 - momStepRatio η n) • momIterate x₀ g η β n ω - η n • g n ω := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.2 hβ.symm
  cases n with
  | zero =>
    rw [momStepRatio_zero hηn, momTildeIterate_succ, momTildeIterate_zero _ _ _ hβ,
      one_smul, sub_self, zero_smul, add_zero, momIterate_succ, momIterate_zero,
      momVelocity_succ, momVelocity_zero, smul_zero, zero_add]
    have hc1 : (1 - β)⁻¹ * (1 - β) = 1 := inv_mul_cancel₀ h1β
    calc (1 - β)⁻¹ • (x₀ ω - η 0 • ((1 - β) • g 0 ω) - β • x₀ ω)
        = ((1 - β)⁻¹ * (1 - β)) • x₀ ω - (((1 - β)⁻¹ * (1 - β)) * η 0) • g 0 ω := by module
      _ = x₀ ω - η 0 • g 0 ω := by rw [hc1, one_smul, one_mul]
  | succ m =>
    have hηm : η m ≠ 0 := by simpa [momPrevStep_succ] using hη_prev
    have hv : momVelocity g β (m + 1) ω =
        (η m)⁻¹ • (momIterate x₀ g η β m ω - momIterate x₀ g η β (m + 1) ω) := by
      have hx1 : momIterate x₀ g η β (m + 1) ω =
          momIterate x₀ g η β m ω - η m • momVelocity g β (m + 1) ω :=
        momIterate_succ x₀ g η β m ω
      rw [show momIterate x₀ g η β m ω - momIterate x₀ g η β (m + 1) ω =
            η m • momVelocity g β (m + 1) ω by rw [hx1]; abel,
        inv_smul_smul₀ hηm]
    rw [momStepRatio_succ, momTildeIterate_succ, momTildeIterate_succ,
      momIterate_succ _ _ _ _ (m + 1), momVelocity_succ _ _ (m + 1), hv]
    have hc1 : (1 - β)⁻¹ * (1 + η (m + 1) * (β * (η m)⁻¹)) - (1 - β)⁻¹ * β =
        η (m + 1) / η m * (1 - β)⁻¹ + (1 - η (m + 1) / η m) := by field_simp; ring
    have hc2 : (1 - β)⁻¹ * (η (m + 1) * (β * (η m)⁻¹)) =
        η (m + 1) / η m * (1 - β)⁻¹ * β := by field_simp
    have hc3 : (1 - β)⁻¹ * (η (m + 1) * (1 - β)) = η (m + 1) := by field_simp
    calc (1 - β)⁻¹ • (momIterate x₀ g η β (m + 1) ω -
            η (m + 1) • (β • ((η m)⁻¹ • (momIterate x₀ g η β m ω -
              momIterate x₀ g η β (m + 1) ω)) + (1 - β) • g (m + 1) ω) -
            β • momIterate x₀ g η β (m + 1) ω)
        = ((1 - β)⁻¹ * (1 + η (m + 1) * (β * (η m)⁻¹)) - (1 - β)⁻¹ * β) •
              momIterate x₀ g η β (m + 1) ω -
            ((1 - β)⁻¹ * (η (m + 1) * (β * (η m)⁻¹))) • momIterate x₀ g η β m ω -
            ((1 - β)⁻¹ * (η (m + 1) * (1 - β))) • g (m + 1) ω := by module
      _ = (η (m + 1) / η m * (1 - β)⁻¹ + (1 - η (m + 1) / η m)) •
              momIterate x₀ g η β (m + 1) ω -
            (η (m + 1) / η m * (1 - β)⁻¹ * β) • momIterate x₀ g η β m ω -
            η (m + 1) • g (m + 1) ω := by rw [hc1, hc2, hc3]
      _ = (η (m + 1) / η m) • ((1 - β)⁻¹ •
              (momIterate x₀ g η β (m + 1) ω - β • momIterate x₀ g η β m ω)) +
            (1 - η (m + 1) / η m) • momIterate x₀ g η β (m + 1) ω -
            η (m + 1) • g (m + 1) ω := by module

/-- Conditional one-step drift bound for `momTildeIterate` under pointwise generalized
dissipativity at $x_n$ when `momStepRatio η n ∈ [0, 1]` (, part (ii)).
Omits the stray unused parameter $\omega_1 > 0$ printed in the source display and gives the sharper
coefficient $\beta L \tau_n \eta_n / (1 - \beta)$ on $\|x_n - x_{n-1}\|^2$. -/
public theorem mom_lem2_1_decay {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L p θ₁ θ₂ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β ρ σ : ℝ}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hsmooth : IsLSmooth L f gradf)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ}
    (hη_prev : momPrevStep η n ≠ 0) (hηn : 0 < η n)
    (hτ0 : 0 ≤ momStepRatio η n) (hτ1 : momStepRatio η n ≤ 1)
    (hdiss_at : ∀ ω, θ₁ * ‖momIterate x₀ g η β n ω - xStar‖ ^ p - θ₂ ≤
      ⟪gradf (momIterate x₀ g η β n ω), momIterate x₀ g η β n ω - xStar⟫_ℝ) :
    μ[fun ω ↦ ‖momTildeIterate x₀ g η β (n + 1) ω - xStar‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦
        momStepRatio η n * ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 -
          2 * η n * θ₁ * ‖momIterate x₀ g η β n ω - xStar‖ ^ p +
          (1 - momStepRatio η n) * ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 +
          2 * η n * θ₂ + η n ^ 2 * μ[fun ω' ↦ ‖g n ω'‖ ^ 2 | ℱ n] ω +
          (2 * β * momStepRatio η n * η n / (1 - β)) *
            (f (momPrevIterate x₀ g η β n ω) - f (momIterate x₀ g η β n ω) +
              L / 2 * ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2) := by
  let x := momIterate x₀ g η β
  let xprev := momPrevIterate x₀ g η β
  let xtilde := momTildeIterate x₀ g η β
  let τ := momStepRatio η n
  let u : Ω → E := fun ω ↦ xtilde n ω - xStar
  let v : Ω → E := fun ω ↦ x n ω - xStar
  have hadapt := ProbabilityTheory.sgdMomentumIter_stronglyAdapted (η := η) (β := β)
    hx₀_meas horacle.stronglyMeasurable_g
  have hxp_meas : StronglyMeasurable[ℱ n] (xprev n) := by
    cases n with
    | zero => exact hx₀_meas
    | succ k => exact (hadapt k).mono (ℱ.mono (Nat.le_succ k))
  have hu_meas : StronglyMeasurable[ℱ n] u :=
    (((hadapt n).sub (hxp_meas.const_smul β)).const_smul (1 - β)⁻¹).sub stronglyMeasurable_const
  have hv_meas : StronglyMeasurable[ℱ n] v := (hadapt n).sub stronglyMeasurable_const
  have hxn_L2 := ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β)
    hx₀_L2 horacle.memLp_g n
  have hxp_L2 : MemLp (xprev n) 2 μ := by
    cases n with
    | zero => exact hx₀_L2
    | succ k =>
      change MemLp (momIterate x₀ g η β k) 2 μ
      exact ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g k
  have hu_L2 : MemLp u 2 μ :=
    ((hxn_L2.sub (hxp_L2.const_smul β)).const_smul (1 - β)⁻¹).sub (memLp_const xStar)
  have hv_L2 : MemLp v 2 μ := hxn_L2.sub (memLp_const xStar)
  let q : Ω → ℝ := fun ω ↦ ‖τ • u ω + (1 - τ) • v ω‖ ^ 2
  have hq_meas : StronglyMeasurable[ℱ n] q :=
    ((hu_meas.const_smul τ).add (hv_meas.const_smul (1 - τ))).norm.pow 2
  have hq_int : Integrable q μ :=
    memLp_two_norm_sq_integrable ((hu_L2.const_smul τ).add (hv_L2.const_smul (1 - τ)))
  have hg_sq : Integrable (fun ω ↦ ‖g n ω‖ ^ 2) μ :=
    memLp_two_norm_sq_integrable (horacle.memLp_g n)
  have hinu_int := memLp_two_integrable_inner hu_L2 (horacle.memLp_g n)
  have hinv_int := memLp_two_integrable_inner hv_L2 (horacle.memLp_g n)
  have hexpand : (fun ω ↦ ‖xtilde (n + 1) ω - xStar‖ ^ 2) =
      ((q + (η n ^ 2) • (fun ω ↦ ‖g n ω‖ ^ 2)) -
        (2 * τ * η n) • (fun ω ↦ ⟪u ω, g n ω⟫_ℝ)) -
        (2 * (1 - τ) * η n) • (fun ω ↦ ⟪v ω, g n ω⟫_ℝ) := by
    ext ω
    have hrec : xtilde (n + 1) ω - xStar = (τ • u ω + (1 - τ) • v ω) - η n • g n ω := by
      have h1 := mom_tilde_vec_step (x₀ := x₀) (g := g) (η := η) (β := β)
        hβ1.ne hη_prev hηn.ne' ω
      rw [show xtilde (n + 1) ω = τ • xtilde n ω + (1 - τ) • x n ω - η n • g n ω from h1]
      dsimp only [u, v]
      module
    rw [hrec, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    simp only [q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, conj_trivial]
    ring
  have hq_cond := condExp_of_stronglyMeasurable (ℱ.le n) hq_meas hq_int
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1
  rw [hexpand]
  filter_upwards [condExp_sub (((hq_int.add (hg_sq.smul (η n ^ 2))).sub
      (hinu_int.smul (2 * τ * η n)))) (hinv_int.smul (2 * (1 - τ) * η n)) (ℱ n),
    condExp_sub (hq_int.add (hg_sq.smul (η n ^ 2))) (hinu_int.smul (2 * τ * η n)) (ℱ n),
    condExp_add hq_int (hg_sq.smul (η n ^ 2)) (ℱ n),
    condExp_smul (η n ^ 2) (fun ω ↦ ‖g n ω‖ ^ 2) (ℱ n),
    condExp_smul (2 * τ * η n) (fun ω ↦ ⟪u ω, g n ω⟫_ℝ) (ℱ n),
    condExp_smul (2 * (1 - τ) * η n) (fun ω ↦ ⟪v ω, g n ω⟫_ℝ) (ℱ n),
    horacle.condExp_inner_left_ae_eq hu_meas hu_L2,
    horacle.condExp_inner_left_ae_eq hv_meas hv_L2] with ω c1 c2 c3 cg ciu civ eiu eiv
  rw [c1]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at c2 c3 cg ciu civ eiu eiv ⊢
  rw [c2, c3, hq_cond, cg, ciu, civ, eiu, eiv]
  have hq_le : q ω ≤ τ * ‖u ω‖ ^ 2 + (1 - τ) * ‖v ω‖ ^ 2 :=
    norm_convex_comb_sq hτ0 hτ1 (u ω) (v ω)
  have hu_eq : u ω = v ω - (β / (1 - β)) • (xprev n ω - x n ω) := by
    dsimp only [u, v, xtilde]
    rw [momTildeIterate_def]
    have h1 : (1 - β)⁻¹ = 1 + β / (1 - β) := by field_simp [h1β.ne']; ring
    have h2 : (1 - β)⁻¹ * β = β / (1 - β) := by ring
    calc (1 - β)⁻¹ • (x n ω - β • xprev n ω) - xStar
        = (1 - β)⁻¹ • x n ω - ((1 - β)⁻¹ * β) • xprev n ω - xStar := by module
      _ = (1 + β / (1 - β)) • x n ω - (β / (1 - β)) • xprev n ω - xStar := by rw [h2, h1]
      _ = (x n ω - xStar) - (β / (1 - β)) • (xprev n ω - x n ω) := by module
  have hlip := (abs_le.mp (hsmooth.abs_sub_sub_inner_le (x n ω) (xprev n ω))).1
  have hcomm : ⟪gradf (x n ω), xprev n ω - x n ω⟫_ℝ =
      ⟪xprev n ω - x n ω, gradf (x n ω)⟫_ℝ := real_inner_comm _ _
  have hnorm : ‖xprev n ω - x n ω‖ ^ 2 = ‖x n ω - xprev n ω‖ ^ 2 := by rw [norm_sub_rev]
  rw [hcomm, hnorm] at hlip
  have hlip' : ⟪xprev n ω - x n ω, gradf (x n ω)⟫_ℝ ≤
      f (xprev n ω) - f (x n ω) + L / 2 * ‖x n ω - xprev n ω‖ ^ 2 := by linarith
  have hdiss_v : θ₁ * ‖v ω‖ ^ p - θ₂ ≤ ⟪v ω, gradf (x n ω)⟫_ℝ := by
    rw [real_inner_comm]; exact hdiss_at ω
  have hinner_u : -⟪u ω, gradf (x n ω)⟫_ℝ ≤
      -(θ₁ * ‖v ω‖ ^ p - θ₂) +
        (β / (1 - β)) * (f (xprev n ω) - f (x n ω) + L / 2 * ‖x n ω - xprev n ω‖ ^ 2) := by
    rw [hu_eq, inner_sub_left, inner_smul_left]; simp only [conj_trivial]
    have hcoeff_nn : 0 ≤ β / (1 - β) := div_nonneg hβ0.le h1β.le
    linarith [mul_le_mul_of_nonneg_left hlip' hcoeff_nn]
  have halg :
      2 * τ * η n * (-(θ₁ * ‖v ω‖ ^ p - θ₂) +
        (β / (1 - β)) * (f (xprev n ω) - f (x n ω) + L / 2 * ‖x n ω - xprev n ω‖ ^ 2)) +
      2 * (1 - τ) * η n * (-(θ₁ * ‖v ω‖ ^ p - θ₂)) =
      -2 * η n * θ₁ * ‖v ω‖ ^ p + 2 * η n * θ₂ +
        (2 * β * τ * η n / (1 - β)) *
          (f (xprev n ω) - f (x n ω) + L / 2 * ‖x n ω - xprev n ω‖ ^ 2) := by
    field_simp [h1β.ne']; ring
  have h2τη_nn : 0 ≤ 2 * τ * η n := by positivity
  have h21τη_nn : 0 ≤ 2 * (1 - τ) * η n := by positivity
  have hv_inner : -⟪v ω, gradf (x n ω)⟫_ℝ ≤ -(θ₁ * ‖v ω‖ ^ p - θ₂) := by linarith
  linarith [mul_le_mul_of_nonneg_left hinner_u h2τη_nn,
    mul_le_mul_of_nonneg_left hv_inner h21τη_nn]

/-- Conditional one-step drift bound for `momTildeIterate` under pointwise generalized
dissipativity at $x_n$ when `momStepRatio η n = 1` (, part (i)). -/
public theorem mom_lem2_1_const {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L p θ₁ θ₂ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    {x₀ : Ω → E} {g : ℕ → Ω → E} {η : ℕ → ℝ} {β ρ σ : ℝ}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hsmooth : IsLSmooth L f gradf)
    (horacle : IsStochasticOracle gradf (momIterate x₀ g η β) g ℱ μ ρ σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ}
    (hη_prev : momPrevStep η n ≠ 0) (hηn : 0 < η n)
    (hτ_eq : momStepRatio η n = 1)
    (hdiss_at : ∀ ω, θ₁ * ‖momIterate x₀ g η β n ω - xStar‖ ^ p - θ₂ ≤
      ⟪gradf (momIterate x₀ g η β n ω), momIterate x₀ g η β n ω - xStar⟫_ℝ) :
    μ[fun ω ↦ ‖momTildeIterate x₀ g η β (n + 1) ω - xStar‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦
        ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 -
          2 * θ₁ * η n * ‖momIterate x₀ g η β n ω - xStar‖ ^ p +
          2 * θ₂ * η n + η n ^ 2 * μ[fun ω' ↦ ‖g n ω'‖ ^ 2 | ℱ n] ω +
          (2 * β * η n / (1 - β)) *
            (f (momPrevIterate x₀ g η β n ω) - f (momIterate x₀ g η β n ω) +
              L / 2 * ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2) := by
  have h := mom_lem2_1_decay hsmooth horacle hx₀_meas hx₀_L2 hβ0 hβ1 hη_prev hηn
    (by linarith) (by linarith) hdiss_at
  filter_upwards [h] with ω hω
  rw [hτ_eq] at hω
  have hsimp :
      (1 : ℝ) * ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 -
          2 * η n * θ₁ * ‖momIterate x₀ g η β n ω - xStar‖ ^ p +
          (1 - (1 : ℝ)) * ‖momIterate x₀ g η β n ω - xStar‖ ^ 2 +
          2 * η n * θ₂ + η n ^ 2 * μ[fun ω' ↦ ‖g n ω'‖ ^ 2 | ℱ n] ω +
        2 * β * 1 * η n / (1 - β) *
          (f (momPrevIterate x₀ g η β n ω) - f (momIterate x₀ g η β n ω) +
            L / 2 * ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2) =
      ‖momTildeIterate x₀ g η β n ω - xStar‖ ^ 2 -
        2 * θ₁ * η n * ‖momIterate x₀ g η β n ω - xStar‖ ^ p +
        2 * θ₂ * η n + η n ^ 2 * μ[fun ω' ↦ ‖g n ω'‖ ^ 2 | ℱ n] ω +
        2 * β * η n / (1 - β) *
          (f (momPrevIterate x₀ g η β n ω) - f (momIterate x₀ g η β n ω) +
            L / 2 * ‖momIterate x₀ g η β n ω - momPrevIterate x₀ g η β n ω‖ ^ 2) := by
    ring
  linarith

/-! ### Exponential decay (`mom:general:decaying`) -/

private lemma integral_obj_sub_le_half_L_mul {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (hf : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    {X : Ω → E} (hX : MemLp X 2 μ) :
    ∫ ω, (f (X ω) - f xStar) ∂μ ≤ (L / 2) * ∫ ω, ‖X ω - xStar‖ ^ 2 ∂μ := by
  have hint_sq := memLp_two_norm_sub_sq_integrable hX xStar
  have hpt : ∀ ω, |f (X ω) - f xStar| ≤ (L / 2) * ‖X ω - xStar‖ ^ 2 := fun ω ↦ by
    simpa [hstat] using isLSmooth_quadratic_sandwich hf (X ω) xStar
  have hint_f : Integrable (fun ω ↦ f (X ω) - f xStar) μ := by
    refine Integrable.mono' (hint_sq.const_mul (L / 2)) ?_ ?_
    · exact (hf.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable).sub
        aestronglyMeasurable_const
    · filter_upwards with ω
      simpa [Real.norm_eq_abs] using hpt ω
  calc ∫ ω, (f (X ω) - f xStar) ∂μ
      ≤ ∫ ω, (L / 2) * ‖X ω - xStar‖ ^ 2 ∂μ :=
        integral_mono hint_f (hint_sq.const_mul (L / 2)) fun ω ↦ (abs_le.1 (hpt ω)).2
    _ = (L / 2) * ∫ ω, ‖X ω - xStar‖ ^ 2 ∂μ := integral_const_mul _ _

private lemma norm_sub_smul_sq_le_young {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 ≤ t) (u w : E) :
    ‖u - t • w‖ ^ 2 ≤ (1 + t) * ‖u‖ ^ 2 + (t + t ^ 2) * ‖w‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht, inner_smul_right]
  have hcs := real_inner_le_norm (-u) w
  rw [inner_neg_left, norm_neg] at hcs
  have hsq : 2 * (‖u‖ * ‖w‖) ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
  nlinarith

private lemma mom_exp_alpha_gt_one {ν : ℝ} {T : ℕ} (hν : 0 < ν) (hνT : ν < (T : ℝ)) :
    1 < (ν / (T : ℝ)) ^ (-(1 : ℝ) / (T : ℝ)) := by
  have hT : 0 < (T : ℝ) := lt_trans hν hνT
  have hdiv_gt : 1 < (T : ℝ) / ν := (one_lt_div hν).2 hνT
  have hinv : (ν / (T : ℝ)) ^ (-(1 : ℝ) / (T : ℝ)) = ((T : ℝ) / ν) ^ ((1 : ℝ) / (T : ℝ)) := by
    rw [show -(1 : ℝ) / (T : ℝ) = -((1 : ℝ) / (T : ℝ)) by ring,
      Real.rpow_neg (div_nonneg hν.le hT.le), ← Real.inv_rpow (div_nonneg hν.le hT.le), inv_div]
  rw [hinv]
  exact Real.one_lt_rpow hdiv_gt (by positivity)

private lemma mom_exp_step_sum_le {η₁ ν : ℝ} {T : ℕ} (hη₁ : 0 < η₁) (hν : 0 < ν)
    (hνT : ν < (T : ℝ)) (n : ℕ) :
    ∑ k ∈ Finset.range n, expStep η₁ ν T k ≤
      η₁ / (1 - ((ν / (T : ℝ)) ^ (-(1 : ℝ) / (T : ℝ)))⁻¹) := by
  set α : ℝ := (ν / (T : ℝ)) ^ (-(1 : ℝ) / (T : ℝ))
  have hα : 1 < α := mom_exp_alpha_gt_one hν hνT
  have hαinv_lt : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have hsum : ∑ k ∈ Finset.range n, expStep η₁ ν T k =
      η₁ * ∑ k ∈ Finset.range n, (α⁻¹) ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [expStep_apply, div_eq_mul_inv, inv_pow]
  rw [hsum, geom_sum_eq hαinv_lt.ne]
  have hsub : 0 < 1 - α⁻¹ := sub_pos.2 hαinv_lt
  have hpow_nn : 0 ≤ (α⁻¹) ^ n := pow_nonneg (inv_nonneg.2 (lt_trans zero_lt_one hα).le) n
  have h1 : (1 - (α⁻¹) ^ n) / (1 - α⁻¹) ≤ 1 / (1 - α⁻¹) :=
    div_le_div_of_nonneg_right (by linarith) hsub.le
  calc η₁ * (((α⁻¹) ^ n - 1) / (α⁻¹ - 1))
      = η₁ * ((1 - (α⁻¹) ^ n) / (1 - α⁻¹)) := by
          congr 1; rw [← neg_div_neg_eq, neg_sub, neg_sub]
    _ ≤ η₁ * (1 / (1 - α⁻¹)) := mul_le_mul_of_nonneg_left h1 hη₁.le
    _ = η₁ / (1 - α⁻¹) := by ring

/-- Uniform second-moment and objective-gap boundedness of momentum SGD under exponentially
decaying step-sizes (, exponential decay bullet), holding uniformly
in `n : ℕ` for any fixed horizon parameter `T` (with `T`-dependent constants `C₁, C₂`) and all
filtered stochastic gradient oracles on $L$-smooth objectives. -/
public theorem mom_general_decaying_exp {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E} {x₀ : Ω → E} {g : ℕ → Ω → E}
    {η₁ ν β ρ σ : ℝ} {T : ℕ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hf : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη₁ : 0 < η₁) (hν : 0 < ν) (hνT : ν < (T : ℝ))
    (horacle : IsStochasticOracle gradf (momIterate x₀ g (expStep η₁ ν T) β) g ℱ μ ρ σ)
    (hx₀_L2 : MemLp x₀ 2 μ) :
    ∃ C₁ C₂ : ℝ, ∀ n : ℕ,
      (∫ ω, ‖momIterate x₀ g (expStep η₁ ν T) β n ω - xStar‖ ^ 2 ∂μ ≤ C₁) ∧
      (∫ ω, (f (momIterate x₀ g (expStep η₁ ν T) β n ω) - f xStar) ∂μ ≤ C₂) := by
  set η := expStep η₁ ν T; set x := momIterate x₀ g η β; set v := momVelocity g β
  set X : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ
  set V : ℕ → ℝ := fun k ↦ ∫ ω, ‖v k ω‖ ^ 2 ∂μ
  set M : ℕ → ℝ := fun k ↦ (Finset.range (k + 1)).sup' ⟨0, by simp⟩ X
  set α : ℝ := (ν / (T : ℝ)) ^ (-(1 : ℝ) / (T : ℝ))
  have hα : 1 < α := mom_exp_alpha_gt_one hν hνT
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by
    dsimp [η]; exact div_pos hη₁ (pow_pos (lt_trans zero_lt_one hα) k)
  have hη_le : ∀ k, η k ≤ η₁ := fun k ↦ by
    dsimp [η]; exact div_le_self hη₁.le (one_le_pow₀ hα.le)
  have hX_nn : ∀ k, 0 ≤ X k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hX_le_M : ∀ {i k}, i ≤ k → X i ≤ M k := fun {i k} hik ↦
    Finset.le_sup' X (Finset.mem_range.2 (Nat.lt_succ_of_le hik))
  have hM_nn : ∀ k, 0 ≤ M k := fun k ↦ le_trans (hX_nn 0) (hX_le_M (Nat.zero_le k))
  have hM_succ : ∀ k, M (k + 1) ≤ max (M k) (X (k + 1)) := fun k ↦
    Finset.sup'_le _ _ fun i hi ↦ by
      rcases (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).lt_or_eq with hlt | rfl
      · exact le_trans (hX_le_M (Nat.lt_succ_iff.1 hlt)) (le_max_left _ _)
      · exact le_max_right _ _
  have h1ρ : 0 ≤ 1 + ρ := by linarith [horacle.nonneg_ρ]
  have h1β : 0 ≤ 1 - β := sub_nonneg.2 hβ1.le
  have hV_step : ∀ k, V (k + 1) ≤ β * V k + (1 - β) * ((1 + ρ) * L ^ 2 * X k + σ ^ 2) := fun k ↦ by
    have hint_vk := memLp_two_norm_sq_integrable
      (ProbabilityTheory.sgdMomentumVel_memLp (β := β) horacle.memLp_g k)
    have hint_v1 := memLp_two_norm_sq_integrable
      (ProbabilityTheory.sgdMomentumVel_memLp (β := β) horacle.memLp_g (k + 1))
    have hint_gk := memLp_two_norm_sq_integrable (horacle.memLp_g k)
    have hint_xk := memLp_two_norm_sub_sq_integrable
      (ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g k) xStar
    have hconv : V (k + 1) ≤ β * V k + (1 - β) * ∫ ω, ‖g k ω‖ ^ 2 ∂μ := by
      have h1 : ∫ ω, ‖v (k + 1) ω‖ ^ 2 ∂μ ≤
          ∫ ω, (β * ‖v k ω‖ ^ 2 + (1 - β) * ‖g k ω‖ ^ 2) ∂μ :=
        integral_mono hint_v1 ((hint_vk.const_mul β).add (hint_gk.const_mul (1 - β))) fun ω ↦ by
          simpa only [v, momVelocity_succ] using norm_convex_comb_sq hβ0.le hβ1.le (v k ω) (g k ω)
      rw [integral_add (hint_vk.const_mul β) (hint_gk.const_mul (1 - β)),
        integral_const_mul, integral_const_mul] at h1
      exact h1
    have hgrad_le : ∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂μ ≤ L ^ 2 * X k := by
      have hpt : ∀ ω, ‖gradf (x k ω)‖ ^ 2 ≤ L ^ 2 * ‖x k ω - xStar‖ ^ 2 := fun ω ↦ by
        have hlip := hf.lipschitz (x k ω) xStar; rw [hstat, sub_zero] at hlip
        have hnn : 0 ≤ L * ‖x k ω - xStar‖ := mul_nonneg hf.nonneg (norm_nonneg _)
        nlinarith [norm_nonneg (gradf (x k ω))]
      calc ∫ ω, ‖gradf (x k ω)‖ ^ 2 ∂μ
          ≤ ∫ ω, L ^ 2 * ‖x k ω - xStar‖ ^ 2 ∂μ :=
            integral_mono (memLp_two_norm_sq_integrable (horacle.memLp_grad k))
              (hint_xk.const_mul (L ^ 2)) hpt
        _ = L ^ 2 * X k := integral_const_mul _ _
    have hg_bound : ∫ ω, ‖g k ω‖ ^ 2 ∂μ ≤ (1 + ρ) * L ^ 2 * X k + σ ^ 2 := by
      nlinarith [horacle.integral_norm_sq_le k]
    nlinarith
  have hV_le : ∀ k j, j ≤ k + 1 → V j ≤ (1 + ρ) * L ^ 2 * M k + σ ^ 2 := fun k j ↦ by
    induction j with
    | zero =>
      intro _; have hV0 : V 0 = 0 := by simp [V, v]
      rw [hV0]; have hM0 := hM_nn k; positivity
    | succ i ih =>
      intro hi; have hik : i ≤ k := Nat.lt_succ_iff.1 hi
      have hVi := ih (Nat.le_succ_of_le hik); have hXi := hX_le_M hik; have hstep := hV_step i
      have hXi' : (1 + ρ) * L ^ 2 * X i + σ ^ 2 ≤ (1 + ρ) * L ^ 2 * M k + σ ^ 2 := by
        have : 0 ≤ (1 + ρ) * L ^ 2 := by positivity
        nlinarith
      nlinarith
  set K : ℝ := 1 + (1 + η₁) * (1 + ρ) * L ^ 2 + (1 + η₁) * σ ^ 2
  have hK_pos : 0 < K := by positivity
  have hM_step : ∀ k, M (k + 1) + 1 ≤ Real.exp (K * η k) * (M k + 1) := fun k ↦ by
    have hint_xk := memLp_two_norm_sub_sq_integrable
      (ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g k) xStar
    have hint_x1 := memLp_two_norm_sub_sq_integrable
      (ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g (k + 1))
      xStar
    have hint_v1 := memLp_two_norm_sq_integrable
      (ProbabilityTheory.sgdMomentumVel_memLp (β := β) horacle.memLp_g (k + 1))
    have hX1 : X (k + 1) ≤ (1 + η k) * X k + (η k + η k ^ 2) * V (k + 1) := by
      have h1 : ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
          ∫ ω, ((1 + η k) * ‖x k ω - xStar‖ ^ 2 + (η k + η k ^ 2) * ‖v (k + 1) ω‖ ^ 2) ∂μ :=
        integral_mono hint_x1
          ((hint_xk.const_mul (1 + η k)).add (hint_v1.const_mul (η k + η k ^ 2))) fun ω ↦ by
            have hstep : x (k + 1) ω - xStar = (x k ω - xStar) - η k • v (k + 1) ω := by
              simp only [x, v, momIterate_succ]; abel
            rw [hstep]; exact norm_sub_smul_sq_le_young (hη_pos k).le _ _
      rw [integral_add (hint_xk.const_mul _) (hint_v1.const_mul _),
        integral_const_mul, integral_const_mul] at h1
      exact h1
    have hη_sq : η k + η k ^ 2 ≤ (1 + η₁) * η k := by nlinarith [hη_pos k, hη_le k]
    have hV1_nn : 0 ≤ V (k + 1) := integral_nonneg fun _ ↦ sq_nonneg _
    have hV1_le := hV_le k (k + 1) le_rfl; have hXk_le := hX_le_M (le_refl k)
    have hX1_bound : X (k + 1) + 1 ≤ (1 + K * η k) * (M k + 1) := by
      have hηk := hη_pos k; have hMk := hM_nn k
      have hVterm : (η k + η k ^ 2) * V (k + 1) ≤
          (1 + η₁) * η k * ((1 + ρ) * L ^ 2 * M k + σ ^ 2) :=
        le_trans (mul_le_mul_of_nonneg_right hη_sq hV1_nn)
          (mul_le_mul_of_nonneg_left hV1_le (by positivity))
      have hXterm : (1 + η k) * X k ≤ (1 + η k) * M k :=
        mul_le_mul_of_nonneg_left hXk_le (by linarith)
      have hK_expand : (1 + K * η k) * (M k + 1) -
          ((1 + η k) * M k + (1 + η₁) * η k * ((1 + ρ) * L ^ 2 * M k + σ ^ 2) + 1) =
          η k * (1 + (1 + η₁) * (1 + ρ) * L ^ 2 + (1 + η₁) * σ ^ 2 * M k) := by dsimp [K]; ring
      have hrem_nn : 0 ≤ η k * (1 + (1 + η₁) * (1 + ρ) * L ^ 2 + (1 + η₁) * σ ^ 2 * M k) := by
        positivity
      linarith
    have hexp : 1 + K * η k ≤ Real.exp (K * η k) := by linarith [Real.add_one_le_exp (K * η k)]
    have h1_le_exp : 1 ≤ Real.exp (K * η k) := Real.one_le_exp (by positivity [hη_pos k])
    have hMk1_pos : 0 ≤ M k + 1 := by linarith [hM_nn k]
    have hX1_exp : X (k + 1) + 1 ≤ Real.exp (K * η k) * (M k + 1) :=
      le_trans hX1_bound (mul_le_mul_of_nonneg_right hexp hMk1_pos)
    have hMk_exp : M k + 1 ≤ Real.exp (K * η k) * (M k + 1) := by nlinarith
    have hmax := hM_succ k
    rcases le_total (M k) (X (k + 1)) with hle | hle
    · rw [max_eq_right hle] at hmax; linarith
    · rw [max_eq_left hle] at hmax; linarith
  have hM_bound : ∀ n, M n + 1 ≤ Real.exp (K * ∑ k ∈ Finset.range n, η k) * (M 0 + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add K, Real.exp_add,
        mul_comm (Real.exp (K * ∑ _ ∈ _, _)), mul_assoc]
      exact le_trans (hM_step k) (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
  set C₁ : ℝ := Real.exp (K * (η₁ / (1 - α⁻¹))) * (M 0 + 1)
  refine ⟨C₁, (L / 2) * C₁, fun n ↦ ?_⟩
  have hXn_le : X n ≤ C₁ := by
    have hexp_le : Real.exp (K * ∑ k ∈ Finset.range n, η k) ≤
        Real.exp (K * (η₁ / (1 - α⁻¹))) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mom_exp_step_sum_le hη₁ hν hνT n) hK_pos.le)
    have hMn_le : M n + 1 ≤ C₁ :=
      le_trans (hM_bound n) (mul_le_mul_of_nonneg_right hexp_le (by linarith [hM_nn 0]))
    linarith [hX_le_M (le_refl n)]
  refine ⟨hXn_le, le_trans (integral_obj_sub_le_half_L_mul hf hstat
    (ProbabilityTheory.sgdMomentumIter_memLp (η := η) (β := β) hx₀_L2 horacle.memLp_g n))
    (mul_le_mul_of_nonneg_left hXn_le (by linarith [hf.nonneg]))⟩

end Papers.arxiv_2201_10245
