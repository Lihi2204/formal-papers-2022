module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Cooperative Colorings of
   Forests", arXiv:2204.10968, https://arxiv.org/abs/2204.10968, DOI:
   https://doi.org/10.37236/11461. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_10968.QuotientTreeDepth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bounded-Treedepth Quotient Upper Bounds and Star Forest Corollary

Formalization of the quotient-treedepth upper bound (Theorem 3.4) and its star forest corollary
from Peter Bradshaw, *Cooperative colorings of forests* (`arXiv:2204.10968`, *The Electronic
Journal of Combinatorics*, 2023, `CC.tex`, Section 3).

## Main declarations

- **Theorem 3.4 (`\label{thm:td}`) and star forest corollary**:
  `Papers.«arxiv-2204.10968».coopListColoringNum_quotientTreeDepthClass_upper_bound`,
  `Papers.«arxiv-2204.10968».coopListColoringNum_upper_bound_of_subset_quotientTreeDepthClass`,
  `Papers.«arxiv-2204.10968».starForestClass_subset_quotientTreeDepthClass_one_two`,
  `Papers.«arxiv-2204.10968».coopListColoringNum_starForestClass_upper_bound_via_td`.

## Source correspondence

- `CC.tex` Section 3 (lines 285–305):
  - Theorem 3.4 (`\label{thm:td}`, lines 285–303):
    `Papers.«arxiv-2204.10968».coopListColoringNum_quotientTreeDepthClass_upper_bound`,
    `Papers.«arxiv-2204.10968».coopListColoringNum_upper_bound_of_subset_quotientTreeDepthClass`.
  - Star forest corollary via treedepth (line 304):
    `Papers.«arxiv-2204.10968».starForestClass_subset_quotientTreeDepthClass_one_two`,
    `Papers.«arxiv-2204.10968».coopListColoringNum_starForestClass_upper_bound_via_td`.
-/

@[expose] public section

open Filter SimpleGraph
open scoped Topology

namespace Papers.arxiv_2204_10968

/-! ### 1. Theorem 3.4 (`\label{thm:td}`) and Star Forest Corollary -/

section Theorem34

private lemma tendsto_log_div_self :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private lemma tendsto_self_div_log :
    Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.log_pos hx) (lt_trans zero_lt_one hx)
  have hinv : Tendsto (fun x : ℝ ↦ (Real.log x / x)⁻¹) atTop atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ tendsto_log_div_self hpos)
  exact hinv.congr fun x ↦ inv_div (Real.log x) x

private lemma tendsto_rpow_log_div_log_atTop {ε : ℝ} (hε : ε < 1) :
    Tendsto (fun d : ℕ ↦ (Real.log (d : ℝ)) ^ ε / Real.log (d : ℝ)) atTop (𝓝 0) := by
  have hlogd : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ (-(1 - ε))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (sub_pos.mpr hε)
  refine (hrpow.comp hlogd).congr' ?_
  filter_upwards [hlogd.eventually (eventually_gt_atTop 0)] with d hpos
  simp only [Function.comp_apply]
  rw [show -(1 - ε) = ε - 1 by ring, Real.rpow_sub hpos, Real.rpow_one]

private lemma tendsto_rpow_log_mul_loglog_div_log {ε : ℝ} (hε : ε < 1) :
    Tendsto (fun d : ℕ ↦
      (Real.log (d : ℝ)) ^ ε * Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) atTop (𝓝 0) := by
  have hlogd : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let δ : ℝ := (1 - ε) / 2
  have hδ : 0 < δ := div_pos (sub_pos.mpr hε) (by norm_num)
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ δ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
  have h2 : Tendsto (fun d : ℕ ↦ (Real.log (d : ℝ)) ^ (ε + δ) / Real.log (d : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_log_div_log_atTop (by dsimp only [δ]; linarith)
  have hmul := h2.mul (h1.comp hlogd)
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [hlogd.eventually (eventually_gt_atTop 0)] with d hpos
  simp only [Function.comp_apply]
  rw [Real.rpow_add hpos]
  field_simp [(Real.rpow_pos_of_pos hpos δ).ne']

private lemma lll_ineq_of_pointwise {d t ℓ m bt k : ℕ} {α γ' δ : ℝ}
    (hd1 : 1 ≤ d) (ht1' : 1 ≤ t) (hℓ1' : 1 ≤ ℓ) (hα0 : 0 < α) (hγ' : 0 < γ')
    (hδ : δ = (1 - α) * (1 + γ') - 1) (hδ0 : 0 < δ)
    (hlogd1 : 1 < Real.log (d : ℝ)) (hbt_pos : (0 : ℝ) < (bt : ℝ))
    (hR_gt1 : 1 < Real.log (d : ℝ) / (bt : ℝ)) (hk_pos : (0 : ℝ) < (k : ℝ))
    (hL_le_k : (1 + γ') * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ) / (bt : ℝ))) ≤ (k : ℝ))
    (hmk : (1 - α) * ((1 + γ') * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ) / (bt : ℝ)))) ≤
      (m : ℝ))
    (ht_logd : (t : ℝ) ≤ Real.log (d : ℝ)) (hℓ_logd : (ℓ : ℝ) ≤ Real.log (d : ℝ))
    (ht1 : 1 ≤ (δ / 8) * Real.log (d : ℝ))
    (ht2 : (ℓ : ℝ) * Real.log 2 ≤ (δ / 8) * Real.log (d : ℝ))
    (ht3 : Real.log (Real.log (Real.log (d : ℝ) / (bt : ℝ))) - Real.log (α * (1 + γ')) ≤
      (δ / (2 * (1 + δ))) * Real.log (Real.log (d : ℝ) / (bt : ℝ)))
    (ht4 : Real.log 2 + 3 * Real.log (Real.log (d : ℝ)) ≤ (δ / 8) * Real.log (d : ℝ)) :
    Real.exp 1 * ((2 : ℝ) ^ ℓ * (((bt : ℝ) / (α * (k : ℝ))) ^ m)) *
      ((((ℓ ^ 2 * t * d : ℕ) : ℝ)) + 1) ≤ 1 := by
  set R : ℝ := Real.log (d : ℝ) / (bt : ℝ)
  set L : ℝ := (1 + γ') * (Real.log (d : ℝ) / Real.log R)
  have hlogd_pos : 0 < Real.log (d : ℝ) := lt_trans zero_lt_one hlogd1
  have hR_pos : 0 < R := lt_trans zero_lt_one hR_gt1
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR_gt1
  set X : ℝ := Real.exp 1 * ((2 : ℝ) ^ ℓ * (((bt : ℝ) / (α * (k : ℝ))) ^ m)) *
    ((((ℓ ^ 2 * t * d : ℕ) : ℝ)) + 1)
  have hX_pos : 0 < X := by positivity
  rw [← Real.exp_log hX_pos, Real.exp_le_one_iff]
  have hlogX : Real.log X = 1 + (ℓ : ℝ) * Real.log 2 +
      (m : ℝ) * Real.log ((bt : ℝ) / (α * (k : ℝ))) +
      Real.log ((((ℓ ^ 2 * t * d : ℕ) : ℝ)) + 1) := by
    dsimp only [X]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, Real.log_pow]
    ring
  have hratio_le : (bt : ℝ) / (α * (k : ℝ)) ≤ Real.log R / (α * (1 + γ') * R) := by
    calc (bt : ℝ) / (α * (k : ℝ))
        ≤ (bt : ℝ) / (α * L) :=
          div_le_div_of_nonneg_left hbt_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hL_le_k hα0.le)
      _ = Real.log R / (α * (1 + γ') * R) := by
          dsimp only [L, R]
          field_simp [hbt_pos.ne', hlogR_pos.ne', hlogd_pos.ne', hα0.ne',
            (show (0 : ℝ) < 1 + γ' by linarith only [hγ']).ne']
  have hlog_ratio : Real.log ((bt : ℝ) / (α * (k : ℝ))) ≤
      -(1 - δ / (2 * (1 + δ))) * Real.log R := by
    calc Real.log ((bt : ℝ) / (α * (k : ℝ)))
        ≤ Real.log (Real.log R / (α * (1 + γ') * R)) :=
          Real.log_le_log (by positivity) hratio_le
      _ = Real.log (Real.log R) - Real.log (α * (1 + γ')) - Real.log R := by
          rw [Real.log_div hlogR_pos.ne' (by positivity),
            Real.log_mul (by positivity) hR_pos.ne']
          ring
      _ ≤ (δ / (2 * (1 + δ))) * Real.log R - Real.log R := by linarith only [ht3]
      _ = -(1 - δ / (2 * (1 + δ))) * Real.log R := by ring
  have hm_ge : (1 + δ) * (Real.log (d : ℝ) / Real.log R) ≤ (m : ℝ) := by
    have h2 : (1 - α) * L = (1 + δ) * (Real.log (d : ℝ) / Real.log R) := by
      dsimp only [L]; rw [hδ]; ring
    linarith only [hmk, h2]
  have hcoeff_neg : -(1 - δ / (2 * (1 + δ))) * Real.log R ≤ 0 := by
    have h1 : δ / (2 * (1 + δ)) ≤ 1 := by
      rw [div_le_one (by linarith only [hδ0])]
      linarith only [hδ0]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr h1)) hlogR_pos.le
  have hterm3 : (m : ℝ) * Real.log ((bt : ℝ) / (α * (k : ℝ))) ≤
      -(1 + δ / 2) * Real.log (d : ℝ) := by
    calc (m : ℝ) * Real.log ((bt : ℝ) / (α * (k : ℝ)))
        ≤ (m : ℝ) * (-(1 - δ / (2 * (1 + δ))) * Real.log R) :=
          mul_le_mul_of_nonneg_left hlog_ratio (Nat.cast_nonneg _)
      _ ≤ ((1 + δ) * (Real.log (d : ℝ) / Real.log R)) *
            (-(1 - δ / (2 * (1 + δ))) * Real.log R) :=
          mul_le_mul_of_nonpos_right hm_ge hcoeff_neg
      _ = -(1 + δ / 2) * Real.log (d : ℝ) := by
          field_simp [hlogR_pos.ne', (show (0 : ℝ) < 1 + δ by linarith only [hδ0]).ne']; ring
  have hterm4 : Real.log ((((ℓ ^ 2 * t * d : ℕ) : ℝ)) + 1) ≤ (1 + δ / 8) * Real.log (d : ℝ) := by
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ1'
    have ht1'' : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1'
    have hd1'' : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    have hdeg_le : (((ℓ ^ 2 * t * d : ℕ) : ℝ)) + 1 ≤ 2 * (Real.log (d : ℝ)) ^ 3 * (d : ℝ) := by
      have hprod1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 * (t : ℝ) * (d : ℝ) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓ1) ht1'') hd1''
      have hcast : (((ℓ ^ 2 * t * d : ℕ) : ℝ)) = (ℓ : ℝ) ^ 2 * (t : ℝ) * (d : ℝ) := by
        push_cast; ring
      rw [hcast]
      have hsq : (ℓ : ℝ) ^ 2 ≤ (Real.log (d : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_logd 2
      have hcube : (ℓ : ℝ) ^ 2 * (t : ℝ) ≤ (Real.log (d : ℝ)) ^ 3 :=
        calc (ℓ : ℝ) ^ 2 * (t : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 * Real.log (d : ℝ) :=
              mul_le_mul hsq ht_logd (Nat.cast_nonneg _) (by positivity)
          _ = (Real.log (d : ℝ)) ^ 3 := by ring
      have hmuld : (ℓ : ℝ) ^ 2 * (t : ℝ) * (d : ℝ) ≤ (Real.log (d : ℝ)) ^ 3 * (d : ℝ) :=
        mul_le_mul_of_nonneg_right hcube (Nat.cast_nonneg _)
      linarith only [hprod1, hmuld]
    calc Real.log ((((ℓ ^ 2 * t * d : ℕ) : ℝ)) + 1)
        ≤ Real.log (2 * (Real.log (d : ℝ)) ^ 3 * (d : ℝ)) :=
          Real.log_le_log (by positivity) hdeg_le
      _ = Real.log 2 + 3 * Real.log (Real.log (d : ℝ)) + Real.log (d : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          norm_num
      _ ≤ (1 + δ / 8) * Real.log (d : ℝ) := by linarith only [ht4]
  rw [hlogX]
  linarith only [ht1, ht2, hterm3, hterm4, hδ0, hlogd_pos]

/-- Single-step LLL asymptotic reduction for `d`-dependent classes `ℋ d`, `𝒜 d`, `ℬ d`:
if `HasBoundedBipartition (ℋ d) (𝒜 d) (ℬ d) d (t d)`, `ℓ_ℬ(d) * t(d) = O((log d)^(2ε))`
with `0 < ε < 1 / 2`, and `ℓ_𝒜(d) ≤ (c + o(1)) * (log d / log log d)`, then
`ℓ_ℋ(d) ≤ (c + 1 / (1 - 2ε) + o(1)) * (log d / log log d)`. -/
private lemma coopListColoringNum_step_of_rpow_bound
    (ℋ 𝒜 ℬ : ℕ → GraphClass) (h𝒜 : ∀ d, IsGraphClass (𝒜 d)) (hℬ : ∀ d, IsGraphClass (ℬ d))
    (t : ℕ → ℕ) (ht : ∀ᶠ d : ℕ in atTop, 1 ≤ t d)
    (hpart : ∀ᶠ d : ℕ in atTop, HasBoundedBipartition (ℋ d) (𝒜 d) (ℬ d) d (t d))
    {ε c : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (hbt_bound : ∀ᶠ d : ℕ in atTop,
      ((coopListColoringNum (ℬ d) d * t d : ℕ) : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ (2 * ε))
    (hA_bound : ∀ γ : ℝ, 0 < γ → ∀ᶠ d : ℕ in atTop,
      (coopListColoringNum (𝒜 d) d : ℝ) ≤
        (c + γ) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) :
    ∀ γ : ℝ, 0 < γ → ∀ᶠ d : ℕ in atTop,
      (coopListColoringNum (ℋ d) d : ℝ) ≤
        (c + 1 / (1 - 2 * ε) + γ) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
  intro γ hγ
  have h1m2ε : 0 < 1 - 2 * ε := by linarith
  let η : ℝ := min (γ / 2) (1 / (1 - 2 * ε))
  have hη : 0 < η := lt_min (half_pos hγ) (by positivity)
  have hη_le_half : η ≤ γ / 2 := min_le_left _ _
  have hη_le_inv : η ≤ 1 / (1 - 2 * ε) := min_le_right _ _
  -- Choose `γ₁` and `θ` so `(1 + γ₁) / (1 - 2ε - θ) ≤ 1 / (1 - 2ε) + η`:
  -- specifically `γ₁ = η * (1 - 2ε) / 4` and `θ = (η * (1 - 2ε)^2) / (4 * (1 + γ₁))`.
  let γ₁ : ℝ := η * (1 - 2 * ε) / 4
  have hγ₁ : 0 < γ₁ := by positivity
  let θ : ℝ := η * (1 - 2 * ε) ^ 2 / (4 * (1 + γ₁))
  have hθ : 0 < θ := by positivity
  have hθ_lt : θ ≤ (1 - 2 * ε) / 4 := by
    have h1 : η * (1 - 2 * ε) ≤ 1 := (mul_le_mul_of_nonneg_right hη_le_inv h1m2ε.le).trans
      (by rw [one_div_mul_cancel h1m2ε.ne'])
    have h2 : 4 * (1 + γ₁) ≥ 4 := by linarith
    calc θ = (η * (1 - 2 * ε)) * (1 - 2 * ε) / (4 * (1 + γ₁)) := by ring
      _ ≤ 1 * (1 - 2 * ε) / 4 := by
          gcongr
      _ = (1 - 2 * ε) / 4 := by ring
  let c_eff : ℝ := 1 - 2 * ε - θ
  have hc_eff_pos : 0 < c_eff := by dsimp only [c_eff]; linarith
  have hcoeff_le : (1 + γ₁) / c_eff ≤ 1 / (1 - 2 * ε) + η := by
    rw [div_le_iff₀ hc_eff_pos]
    have hdiff : (1 / (1 - 2 * ε) + η) * c_eff =
        (1 + η * (1 - 2 * ε)) - θ * (1 / (1 - 2 * ε) + η) := by
      dsimp only [c_eff]; field_simp [h1m2ε.ne']
    have hsum : 1 / (1 - 2 * ε) + η ≤ 2 / (1 - 2 * ε) := by
      have hdiv : 1 / (1 - 2 * ε) + 1 / (1 - 2 * ε) = 2 / (1 - 2 * ε) := by ring
      linarith only [hη_le_inv, hdiv]
    have hθ_mul : θ * (1 / (1 - 2 * ε) + η) ≤ θ * (2 / (1 - 2 * ε)) :=
      mul_le_mul_of_nonneg_left hsum hθ.le
    have hθ_bound : θ * (2 / (1 - 2 * ε)) ≤ η * (1 - 2 * ε) / 2 := by
      calc θ * (2 / (1 - 2 * ε))
          = η * (1 - 2 * ε) / (2 * (1 + γ₁)) := by
            dsimp only [θ]; field_simp [h1m2ε.ne']; ring
        _ ≤ η * (1 - 2 * ε) / 2 := by gcongr; linarith only [hγ₁]
    have hγ₁_eq : η * (1 - 2 * ε) = 4 * γ₁ := by dsimp only [γ₁]; ring
    linarith only [hdiff, hθ_mul, hθ_bound, hγ₁_eq, hγ₁]
  let γ' : ℝ := γ₁ / 2
  have hγ' : 0 < γ' := half_pos hγ₁
  let α : ℝ := min (1 / 2) (γ' / (4 * (1 + γ')))
  have hα0 : 0 < α := lt_min (by norm_num) (by positivity)
  have hα1 : α ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let δ : ℝ := (1 - α) * (1 + γ') - 1
  have hδ : 0 < δ := by
    have h1 : α ≤ γ' / (4 * (1 + γ')) := min_le_right _ _
    have h2 : α * (1 + γ') ≤ γ' / 4 := by
      have hpos : 0 < 1 + γ' := by linarith
      calc α * (1 + γ') ≤ (γ' / (4 * (1 + γ'))) * (1 + γ') :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = γ' / 4 := by field_simp
    dsimp only [δ]; linarith
  let ℓA : ℕ → ℕ := fun d ↦ coopListColoringNum (𝒜 d) d
  let ℓB : ℕ → ℕ := fun d ↦ coopListColoringNum (ℬ d) d
  let bt : ℕ → ℕ := fun d ↦ ℓB d * t d
  let R : ℕ → ℝ := fun d ↦ Real.log (d : ℝ) / (bt d : ℝ)
  let L : ℕ → ℝ := fun d ↦ (1 + γ') * (Real.log (d : ℝ) / Real.log (R d))
  let ℓ : ℕ → ℕ := fun d ↦ ⌈L d⌉₊ + ℓA d
  let m : ℕ → ℕ := fun d ↦ ⌈(1 - α) * ((ℓ d - ℓA d : ℕ) : ℝ)⌉₊
  have hlogd_atTop : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogd_atTop : Tendsto (fun d : ℕ ↦ Real.log (Real.log (d : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogd_atTop
  have hbt_ge1 : ∀ᶠ d : ℕ in atTop, 1 ≤ bt d := by
    filter_upwards [ht] with d htd
    exact Nat.mul_le_mul (one_le_coopListColoringNum (ℬ d) d) htd
  have hBt_o : Tendsto (fun d : ℕ ↦ ((bt d : ℕ) : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun d : ℕ ↦ 2 * ((Real.log (d : ℝ)) ^ (2 * ε) / Real.log (d : ℝ)))
        atTop (𝓝 (2 * 0)) := (tendsto_rpow_log_div_log_atTop (by linarith)).const_mul 2
    refine squeeze_zero' ?_ ?_ (by simpa using hupper)
    · filter_upwards [hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hlogd
      exact div_nonneg (Nat.cast_nonneg _) hlogd.le
    · filter_upwards [hbt_bound, hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hbd hlogd
      calc ((bt d : ℕ) : ℝ) / Real.log (d : ℝ)
          ≤ (2 * (Real.log (d : ℝ)) ^ (2 * ε)) / Real.log (d : ℝ) :=
            div_le_div_of_nonneg_right hbd hlogd.le
        _ = 2 * ((Real.log (d : ℝ)) ^ (2 * ε) / Real.log (d : ℝ)) := by ring
  have hA_o : Tendsto (fun d : ℕ ↦ (ℓA d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun d : ℕ ↦ (|c| + 1) * (1 / Real.log (Real.log (d : ℝ))))
        atTop (𝓝 ((|c| + 1) * 0)) :=
      (tendsto_const_nhds.div_atTop hloglogd_atTop).const_mul (|c| + 1)
    refine squeeze_zero' ?_ ?_ (by simpa using hupper)
    · filter_upwards [hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hlogd
      exact div_nonneg (Nat.cast_nonneg _) hlogd.le
    · filter_upwards [hA_bound 1 zero_lt_one, hlogd_atTop.eventually (eventually_gt_atTop 0),
        hloglogd_atTop.eventually (eventually_gt_atTop 0)] with d hAd hlogd hloglogd
      have hc_le : c ≤ |c| := le_abs_self c
      have h1 : (ℓA d : ℝ) ≤ (|c| + 1) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) :=
        hAd.trans (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hlogd.le hloglogd.le))
      have h2 := div_le_div_of_nonneg_right h1 hlogd.le
      have hEq : ((|c| + 1) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) / Real.log (d : ℝ) =
          (|c| + 1) * (Real.log (Real.log (d : ℝ)))⁻¹ := by field_simp [hlogd.ne']
      exact h2.trans_eq hEq
  have hR_atTop : Tendsto R atTop atTop := by
    have hpos : ∀ᶠ d : ℕ in atTop, 0 < ((bt d : ℕ) : ℝ) / Real.log (d : ℝ) := by
      filter_upwards [hbt_ge1, hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hbt hlog
      exact div_pos (Nat.cast_pos.mpr hbt) hlog
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hBt_o hpos)
    exact hinv.congr fun d ↦ inv_div ((bt d : ℕ) : ℝ) (Real.log (d : ℝ))
  have hlogR_atTop : Tendsto (fun d ↦ Real.log (R d)) atTop atTop :=
    Real.tendsto_log_atTop.comp hR_atTop
  have hR_div_logR : Tendsto (fun d ↦ R d / Real.log (R d)) atTop atTop :=
    tendsto_self_div_log.comp hR_atTop
  have hL_atTop : Tendsto L atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hR_div_logR.const_mul_atTop (by linarith : 0 < 1 + γ'))
    filter_upwards [hbt_ge1, hR_atTop.eventually (eventually_gt_atTop 1)] with d hbt hR1
    have hbt_pos : (0 : ℝ) < (bt d : ℝ) := Nat.cast_pos.mpr hbt
    have hbt1 : (1 : ℝ) ≤ (bt d : ℝ) := Nat.one_le_cast.mpr hbt
    have hlogR : 0 < Real.log (R d) := Real.log_pos hR1
    have hEq : L d = (1 + γ') * (bt d : ℝ) * (R d / Real.log (R d)) := by
      dsimp only [L, R]; field_simp [hbt_pos.ne', hlogR.ne']
    rw [hEq]
    have hnonneg : 0 ≤ (1 + γ') * (R d / Real.log (R d)) := by positivity
    calc (1 + γ') * (R d / Real.log (R d))
        = 1 * ((1 + γ') * (R d / Real.log (R d))) := (one_mul _).symm
      _ ≤ (bt d : ℝ) * ((1 + γ') * (R d / Real.log (R d))) :=
          mul_le_mul_of_nonneg_right hbt1 hnonneg
      _ = (1 + γ') * (bt d : ℝ) * (R d / Real.log (R d)) := by ring
  have hL_div_logd : Tendsto (fun d ↦ L d / Real.log (d : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun d ↦ (1 + γ') / Real.log (R d)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogR_atTop
    refine h0.congr' ?_
    filter_upwards [hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hlogd
    dsimp only [L]; field_simp [hlogd.ne']
  have hℓ_div_logd : Tendsto (fun d ↦ (ℓ d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ ↦ (1 : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogd_atTop
    have hupper : Tendsto (fun d ↦ (L d + 1 + (ℓA d : ℝ)) / Real.log (d : ℝ)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun d ↦ L d / Real.log (d : ℝ) + 1 / Real.log (d : ℝ) +
          (ℓA d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 (0 + 0 + 0)) := (hL_div_logd.add h1).add hA_o
      simpa [add_div] using hsum
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hlogd
      exact div_nonneg (Nat.cast_nonneg _) hlogd.le
    · filter_upwards [hlogd_atTop.eventually (eventually_gt_atTop 0),
        hL_atTop.eventually (eventually_ge_atTop 0)] with d hlogd hL0
      refine div_le_div_of_nonneg_right ?_ hlogd.le
      have hceil : (⌈L d⌉₊ : ℝ) ≤ L d + 1 := (Nat.ceil_lt_add_one hL0).le
      have hcast : (ℓ d : ℝ) = (⌈L d⌉₊ : ℝ) + (ℓA d : ℝ) := by simp [ℓ]
      linarith
  have hloglogR_div : Tendsto (fun d ↦ (Real.log (Real.log (R d)) - Real.log (α * (1 + γ'))) /
      Real.log (R d)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d ↦ Real.log (Real.log (R d)) / Real.log (R d)) atTop (𝓝 0) :=
      tendsto_log_div_self.comp hlogR_atTop
    have h2 : Tendsto (fun d ↦ Real.log (α * (1 + γ')) / Real.log (R d)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogR_atTop
    simpa [sub_div] using h1.sub h2
  have hterm4_div : Tendsto (fun d : ℕ ↦ (Real.log 2 + 3 * Real.log (Real.log (d : ℝ))) /
      Real.log (d : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ ↦ Real.log 2 / Real.log (d : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogd_atTop
    have h2 : Tendsto (fun d : ℕ ↦ 3 * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)))
        atTop (𝓝 (3 * 0)) := (tendsto_log_div_self.comp hlogd_atTop).const_mul 3
    simpa [add_div, mul_div_assoc] using h1.add h2
  have hev_t1 : ∀ᶠ d : ℕ in atTop, 1 ≤ (δ / 8) * Real.log (d : ℝ) := by
    filter_upwards [hlogd_atTop.eventually (eventually_ge_atTop (8 / δ))] with d hd
    have h1 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ δ / 8)
    rwa [show δ / 8 * (8 / δ) = 1 by field_simp [hδ.ne']] at h1
  have hev_t2 : ∀ᶠ d : ℕ in atTop, (ℓ d : ℝ) * Real.log 2 ≤ (δ / 8) * Real.log (d : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    filter_upwards [hℓ_div_logd.eventually
        (eventually_le_nhds (by positivity : 0 < δ / (8 * Real.log 2))),
      hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hdiv hlogd
    have h1 := (div_le_iff₀ hlogd).mp hdiv
    have h2 := mul_le_mul_of_nonneg_right h1 hlog2_pos.le
    calc (ℓ d : ℝ) * Real.log 2 ≤ δ / (8 * Real.log 2) * Real.log (d : ℝ) * Real.log 2 := h2
      _ = δ / 8 * Real.log (d : ℝ) := by field_simp [hlog2_pos.ne']
  have hev_t3 : ∀ᶠ d : ℕ in atTop,
      Real.log (Real.log (R d)) - Real.log (α * (1 + γ')) ≤
        (δ / (2 * (1 + δ))) * Real.log (R d) := by
    filter_upwards [hloglogR_div.eventually
        (eventually_le_nhds (by positivity : 0 < δ / (2 * (1 + δ)))),
      hlogR_atTop.eventually (eventually_gt_atTop 0)] with d hdiv hlogR
    exact (div_le_iff₀ hlogR).mp hdiv
  have hev_t4 : ∀ᶠ d : ℕ in atTop,
      Real.log 2 + 3 * Real.log (Real.log (d : ℝ)) ≤ (δ / 8) * Real.log (d : ℝ) := by
    filter_upwards [hterm4_div.eventually (eventually_le_nhds (by positivity : 0 < δ / 8)),
      hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hdiv hlogd
    exact (div_le_iff₀ hlogd).mp hdiv
  have hev_ℓ_le_logd : ∀ᶠ d : ℕ in atTop, (ℓ d : ℝ) ≤ Real.log (d : ℝ) := by
    filter_upwards [hℓ_div_logd.eventually (eventually_le_nhds zero_lt_one),
      hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hdiv hlogd
    simpa using (div_le_iff₀ hlogd).mp hdiv
  have hev_bt_le_logd : ∀ᶠ d : ℕ in atTop, ((bt d : ℕ) : ℝ) ≤ Real.log (d : ℝ) := by
    filter_upwards [hBt_o.eventually (eventually_le_nhds zero_lt_one),
      hlogd_atTop.eventually (eventually_gt_atTop 0)] with d hdiv hlogd
    simpa [bt] using (div_le_iff₀ hlogd).mp hdiv
  have hev_αL : ∀ᶠ d : ℕ in atTop, ((bt d : ℕ) : ℝ) ≤ α * L d := by
    filter_upwards [hR_div_logR.eventually (eventually_ge_atTop (1 / (α * (1 + γ')))),
      hbt_ge1, hlogR_atTop.eventually (eventually_gt_atTop 0)] with d hR hbt hlogR
    have hbt_pos : (0 : ℝ) < (bt d : ℝ) := Nat.cast_pos.mpr hbt
    have hEq : α * L d = α * (1 + γ') * (bt d : ℝ) * (R d / Real.log (R d)) := by
      dsimp only [L, R]; field_simp [hbt_pos.ne', hlogR.ne']
    rw [hEq]
    have hmul : 1 ≤ α * (1 + γ') * (R d / Real.log (R d)) := by
      have h1 := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ α * (1 + γ'))
      rwa [show α * (1 + γ') * (1 / (α * (1 + γ'))) = 1 by
        field_simp [hα0.ne', (show (0 : ℝ) < 1 + γ' by linarith).ne']] at h1
    nlinarith
  have hev_L_upper : ∀ᶠ d : ℕ in atTop, 1 ≤ (γ' / (1 + γ')) * L d := by
    filter_upwards [hL_atTop.eventually (eventually_ge_atTop ((1 + γ') / γ'))] with d hL
    have h1 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ γ' / (1 + γ'))
    rwa [show γ' / (1 + γ') * ((1 + γ') / γ') = 1 by
      field_simp [hγ'.ne', (show (0 : ℝ) < 1 + γ' by linarith).ne']] at h1
  have hev_logR_lower : ∀ᶠ d : ℕ in atTop,
      c_eff * Real.log (Real.log (d : ℝ)) ≤ Real.log (R d) := by
    have hlim : Tendsto (fun d : ℕ ↦ Real.log 2 / Real.log (Real.log (d : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hloglogd_atTop
    filter_upwards [hbt_bound, hbt_ge1, hlogd_atTop.eventually (eventually_gt_atTop 1),
      hloglogd_atTop.eventually (eventually_gt_atTop 0),
      hlim.eventually (eventually_le_nhds hθ)] with d hbd hbt hlogd1 hloglogd hlimd
    have hlogd_pos : 0 < Real.log (d : ℝ) := lt_trans zero_lt_one hlogd1
    have hbt_pos : (0 : ℝ) < (bt d : ℝ) := Nat.cast_pos.mpr hbt
    have hlog2_le : Real.log 2 ≤ θ * Real.log (Real.log (d : ℝ)) := (div_le_iff₀ hloglogd).mp hlimd
    have hlogbt : Real.log ((bt d : ℕ) : ℝ) ≤ Real.log 2 + 2 * ε * Real.log (Real.log (d : ℝ)) := by
      calc Real.log ((bt d : ℕ) : ℝ)
          ≤ Real.log (2 * (Real.log (d : ℝ)) ^ (2 * ε)) := Real.log_le_log hbt_pos hbd
        _ = Real.log 2 + Real.log ((Real.log (d : ℝ)) ^ (2 * ε)) :=
            Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 2 + 2 * ε * Real.log (Real.log (d : ℝ)) := by rw [Real.log_rpow hlogd_pos]
    have hlogR_eq : Real.log (R d) =
        Real.log (Real.log (d : ℝ)) - Real.log ((bt d : ℕ) : ℝ) :=
      Real.log_div hlogd_pos.ne' hbt_pos.ne'
    dsimp only [c_eff]; linarith
  filter_upwards [ht, hpart, hbt_ge1, eventually_ge_atTop 2, hA_bound (γ / 2) (half_pos hγ),
    hlogd_atTop.eventually (eventually_gt_atTop 1),
    hloglogd_atTop.eventually (eventually_gt_atTop 0),
    hR_atTop.eventually (eventually_gt_atTop 1),
    hlogR_atTop.eventually (eventually_gt_atTop 1),
    hL_atTop.eventually (eventually_gt_atTop 0),
    hev_t1, hev_t2, hev_t3, hev_t4, hev_ℓ_le_logd, hev_bt_le_logd, hev_αL, hev_L_upper,
    hev_logR_lower] with
    d htd hpartd hbtd hd2 hAd hlogd1 hloglogd hR1 hlogR1 hLpos ht1 ht2 ht3 ht4 hℓ_logd hbt_logd
    hαL hL_up hlogR_low
  have hlogd_pos : 0 < Real.log (d : ℝ) := lt_trans zero_lt_one hlogd1
  have hbt_pos : (0 : ℝ) < (bt d : ℝ) := Nat.cast_pos.mpr hbtd
  have hR_pos : 0 < R d := lt_trans zero_lt_one hR1
  have hlogR_pos : 0 < Real.log (R d) := lt_trans zero_lt_one hlogR1
  have hdiff_eq : ℓ d - ℓA d = ⌈L d⌉₊ := Nat.add_sub_cancel _ _
  have hL_le_diff : L d ≤ ((ℓ d - ℓA d : ℕ) : ℝ) := by rw [hdiff_eq]; exact Nat.le_ceil _
  have hdiff_pos : (0 : ℝ) < ((ℓ d - ℓA d : ℕ) : ℝ) := lt_of_lt_of_le hLpos hL_le_diff
  have hℓB_le_bt : (ℓB d : ℝ) ≤ (bt d : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right (ℓB d) htd
  have hℓB_cond : (ℓB d : ℝ) ≤ α * ((ℓ d - ℓA d : ℕ) : ℝ) :=
    hℓB_le_bt.trans (hαL.trans (mul_le_mul_of_nonneg_left hL_le_diff hα0.le))
  have hlll_d : Real.exp 1 *
      ((2 : ℝ) ^ (ℓ d) *
        (((bt d : ℕ) : ℝ) / (α * ((ℓ d - ℓA d : ℕ) : ℝ))) ^ (m d)) *
      ((((ℓ d) ^ 2 * t d * d : ℕ) : ℝ) + 1) ≤ 1 := by
    have ht_le_bt : (t d : ℝ) ≤ (bt d : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left (t d) (one_le_coopListColoringNum (ℬ d) d)
    have hmk : (1 - α) * ((1 + γ') *
        (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ) / (bt d : ℝ)))) ≤ (m d : ℝ) := by
      calc (1 - α) * L d ≤ (1 - α) * ((ℓ d - ℓA d : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hL_le_diff (sub_nonneg.mpr hα1)
        _ ≤ (m d : ℝ) := Nat.le_ceil _
    exact lll_ineq_of_pointwise (hd1 := by omega) (ht1' := htd)
      (hℓ1' := le_trans (one_le_coopListColoringNum (𝒜 d) d) (Nat.le_add_left _ _))
      hα0 hγ' rfl hδ hlogd1 hbt_pos hR1 hdiff_pos hL_le_diff hmk
      (ht_le_bt.trans hbt_logd) hℓ_logd ht1 ht2 ht3 ht4
  have hbound : coopListColoringNum (ℋ d) d ≤ ℓ d :=
    coopListColoringNum_le_of_hasBoundedBipartition_lll (h𝒜 d) (hℬ d) hpartd
      (Nat.le_add_left _ _) hℓB_cond hlll_d
  have hℓ_le_target : (ℓ d : ℝ) ≤
      (1 + γ₁) * (Real.log (d : ℝ) / Real.log (R d)) + (ℓA d : ℝ) := by
    have hceil : (⌈L d⌉₊ : ℝ) ≤ L d + 1 := (Nat.ceil_lt_add_one hLpos.le).le
    have hcast : (ℓ d : ℝ) = (⌈L d⌉₊ : ℝ) + (ℓA d : ℝ) := by simp [ℓ]
    have h1 : L d + 1 ≤ (1 + γ' / (1 + γ')) * L d := by linarith only [hL_up]
    have h2 : (1 + γ' / (1 + γ')) * L d = (1 + γ₁) * (Real.log (d : ℝ) / Real.log (R d)) := by
      dsimp only [L, γ']
      field_simp [(show (0 : ℝ) < 1 + γ₁ / 2 by linarith only [hγ₁]).ne']
      ring
    linarith only [hceil, hcast, h1, h2]
  have hdiv_le : Real.log (d : ℝ) / Real.log (R d) ≤
      (1 / c_eff) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
    have h2 : 1 / Real.log (R d) ≤ 1 / (c_eff * Real.log (Real.log (d : ℝ))) :=
      one_div_le_one_div_of_le (mul_pos hc_eff_pos hloglogd) hlogR_low
    calc Real.log (d : ℝ) / Real.log (R d)
        = Real.log (d : ℝ) * (1 / Real.log (R d)) := by ring
      _ ≤ Real.log (d : ℝ) * (1 / (c_eff * Real.log (Real.log (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left h2 hlogd_pos.le
      _ = (1 / c_eff) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
          field_simp [hc_eff_pos.ne', hloglogd.ne']
  calc (coopListColoringNum (ℋ d) d : ℝ)
      ≤ (ℓ d : ℝ) := Nat.cast_le.mpr hbound
    _ ≤ (1 + γ₁) * (Real.log (d : ℝ) / Real.log (R d)) + (ℓA d : ℝ) := hℓ_le_target
    _ ≤ (1 + γ₁) * ((1 / c_eff) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))) +
          (c + γ / 2) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) hAd
    _ = ((1 + γ₁) / c_eff + c + γ / 2) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
        ring
    _ ≤ (c + 1 / (1 - 2 * ε) + γ) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hlogd_pos.le hloglogd.le)
        linarith only [hcoeff_le, hη_le_half]

/-- **Theorem 3.4 (`\label{thm:td}`, explicit quotient-treedepth family form)**: for `0 < ε < 1/2`
and `h ≥ 1`, if `t(d) = max 1 ⌊(log d)^ε⌋₊`, then
$$\ell_{\mathcal H_{t(d), h}}(d) \le \frac{h - 1 + o_h(1)}{1 - 2\varepsilon}
  \cdot \frac{\log d}{\log \log d}.$$ -/
theorem coopListColoringNum_quotientTreeDepthClass_upper_bound {ε : ℝ} (hε0 : 0 < ε)
    (hεhalf : ε < 1 / 2) {h : ℕ} (hh : 1 ≤ h) :
    ∀ γ : ℝ, 0 < γ → ∀ᶠ d : ℕ in atTop,
      (coopListColoringNum
        (quotientTreeDepthClass (max 1 ⌊(Real.log (d : ℝ)) ^ ε⌋₊) h) d : ℝ) ≤
        (((h : ℝ) - 1 + γ) / (1 - 2 * ε)) *
          (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
  let t : ℕ → ℕ := fun d ↦ max 1 ⌊(Real.log (d : ℝ)) ^ ε⌋₊
  have hlogd_atTop : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogd_atTop : Tendsto (fun d : ℕ ↦ Real.log (Real.log (d : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogd_atTop
  have h1m2ε : 0 < 1 - 2 * ε := by linarith
  have ht_pos : ∀ d : ℕ, 1 ≤ t d := fun d ↦ le_max_left 1 _
  have ht_le_rpow : ∀ᶠ d : ℕ in atTop, (t d : ℝ) ≤ (Real.log (d : ℝ)) ^ ε := by
    have hrpow_atTop : Tendsto (fun d : ℕ ↦ (Real.log (d : ℝ)) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε0).comp hlogd_atTop
    filter_upwards [hrpow_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with d h1
    have hfl : 1 ≤ ⌊(Real.log (d : ℝ)) ^ ε⌋₊ := by
      rw [Nat.succ_le_iff, Nat.floor_pos]; exact h1
    have hteq : t d = ⌊(Real.log (d : ℝ)) ^ ε⌋₊ := max_eq_right hfl
    rw [hteq]
    exact Nat.floor_le (by linarith)
  have hbt_bound : ∀ᶠ d : ℕ in atTop,
      ((coopListColoringNum (componentCardLeClass (t d)) d * t d : ℕ) : ℝ) ≤
        2 * (Real.log (d : ℝ)) ^ (2 * ε) := by
    filter_upwards [ht_le_rpow, hlogd_atTop.eventually (eventually_gt_atTop 0)] with d htd hlogd
    have hℓ_lt : coopListColoringNum (componentCardLeClass (t d)) d < 2 * t d :=
      coopListColoringNum_componentCardLeClass_lt (ht_pos d) d
    have hprod_le : coopListColoringNum (componentCardLeClass (t d)) d * t d ≤ 2 * (t d) ^ 2 := by
      have := Nat.mul_le_mul_right (t d) hℓ_lt.le
      nlinarith
    have hsq : (t d : ℝ) ^ 2 ≤ (Real.log (d : ℝ)) ^ (2 * ε) := by
      calc (t d : ℝ) ^ 2
          ≤ ((Real.log (d : ℝ)) ^ ε) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) htd 2
        _ = (Real.log (d : ℝ)) ^ (2 * ε) := by
            rw [← Real.rpow_natCast ((Real.log (d : ℝ)) ^ ε) 2, ← Real.rpow_mul hlogd.le]
            ring_nf
    calc ((coopListColoringNum (componentCardLeClass (t d)) d * t d : ℕ) : ℝ)
        ≤ ((2 * (t d) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hprod_le
      _ = 2 * (t d : ℝ) ^ 2 := by push_cast; ring
      _ ≤ 2 * (Real.log (d : ℝ)) ^ (2 * ε) := by linarith
  have hind : ∀ k : ℕ, ∀ γ : ℝ, 0 < γ → ∀ᶠ d : ℕ in atTop,
      (coopListColoringNum (quotientTreeDepthClass (t d) (k + 1)) d : ℝ) ≤
        (((k : ℝ) + γ) / (1 - 2 * ε)) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
    intro k
    induction k with
    | zero =>
      intro γ hγ
      have hlim : Tendsto (fun d : ℕ ↦
          2 * ((Real.log (d : ℝ)) ^ ε * Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)))
          atTop (𝓝 (2 * 0)) := (tendsto_rpow_log_mul_loglog_div_log (by linarith)).const_mul 2
      rw [mul_zero] at hlim
      filter_upwards [ht_le_rpow, hlogd_atTop.eventually (eventually_gt_atTop 1),
        hloglogd_atTop.eventually (eventually_gt_atTop 0),
        hlim.eventually (eventually_le_nhds (by positivity : 0 < γ / (1 - 2 * ε)))]
        with d htd hlogd1 hloglogd hlimd
      have hlogd_pos : 0 < Real.log (d : ℝ) := lt_trans zero_lt_one hlogd1
      have hℓ1 : coopListColoringNum (quotientTreeDepthClass (t d) 1) d < 2 * t d :=
        coopListColoringNum_quotientTreeDepthClass_one_lt (ht_pos d) d
      have h1 : (coopListColoringNum (quotientTreeDepthClass (t d) 1) d : ℝ) ≤
          2 * (Real.log (d : ℝ)) ^ ε := by
        have hlt : (coopListColoringNum (quotientTreeDepthClass (t d) 1) d : ℝ) ≤
            2 * (t d : ℝ) := by
          exact_mod_cast hℓ1.le
        linarith
      have h2 : 2 * (Real.log (d : ℝ)) ^ ε ≤
          (γ / (1 - 2 * ε)) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
        have hdiv := hlimd
        rw [show 2 * ((Real.log (d : ℝ)) ^ ε * Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) =
          (2 * (Real.log (d : ℝ)) ^ ε) / (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) by
          field_simp [hlogd_pos.ne', hloglogd.ne']] at hdiv
        exact (div_le_iff₀ (div_pos hlogd_pos hloglogd)).mp hdiv
      simpa using h1.trans h2
    | succ k ih =>
      intro γ hγ
      have hstep := coopListColoringNum_step_of_rpow_bound
        (fun d ↦ quotientTreeDepthClass (t d) (k + 2))
        (fun d ↦ quotientTreeDepthClass (t d) (k + 1))
        (fun d ↦ componentCardLeClass (t d))
        (fun d ↦ isGraphClass_quotientTreeDepthClass (t d) (k + 1))
        (fun d ↦ isGraphClass_componentCardLeClass (t d))
        t (Eventually.of_forall ht_pos)
        (Eventually.of_forall fun d ↦ hasBoundedBipartition_quotientTreeDepthClass (t d) (k + 2) d
          (by omega))
        hε0 hεhalf hbt_bound
        (fun γ' hγ' ↦ by
          have h1 := ih (γ' * (1 - 2 * ε)) (by positivity)
          filter_upwards [h1] with d hd
          rwa [show ((k : ℝ) + γ' * (1 - 2 * ε)) / (1 - 2 * ε) =
            (k : ℝ) / (1 - 2 * ε) + γ' by field_simp [h1m2ε.ne']] at hd)
        (γ / (1 - 2 * ε)) (by positivity)
      filter_upwards [hstep] with d hd
      have hEq : (k : ℝ) / (1 - 2 * ε) + 1 / (1 - 2 * ε) + γ / (1 - 2 * ε) =
          (((k + 1 : ℕ) : ℝ) + γ) / (1 - 2 * ε) := by
        push_cast; ring
      rwa [hEq] at hd
  intro γ hγ
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, h = k + 1 := ⟨h - 1, by omega⟩
  have hk := hind k γ hγ
  filter_upwards [hk] with d hd
  simpa using hd

/-- **Theorem 3.4 (`\label{thm:td}`)**: if `0 < ε < 1 / 2`, `1 ≤ h`, and every `G ∈ ℋ` admits a
finite partition into parts of size at most `⌊(log d)^ε⌋₊` whose quotient components have
treedepth at most `h`, then
$$\ell_{\mathcal H}(d) \le \frac{h - 1 + o_h(1)}{1 - 2\varepsilon}
  \cdot \frac{\log d}{\log \log d}.$$ -/
theorem coopListColoringNum_upper_bound_of_subset_quotientTreeDepthClass
    (ℋ : GraphClass) {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) {h : ℕ} (hh : 1 ≤ h)
    (hsub : ∀ᶠ d : ℕ in atTop, ℋ.Subset (quotientTreeDepthClass ⌊(Real.log (d : ℝ)) ^ ε⌋₊ h)) :
    ∀ γ : ℝ, 0 < γ → ∀ᶠ d : ℕ in atTop,
      (coopListColoringNum ℋ d : ℝ) ≤
        (((h : ℝ) - 1 + γ) / (1 - 2 * ε)) *
          (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
  intro γ hγ
  filter_upwards [hsub, coopListColoringNum_quotientTreeDepthClass_upper_bound hε0 hεhalf hh γ hγ]
    with d hsubd hbd
  have hmono : ℋ.Subset (quotientTreeDepthClass (max 1 ⌊(Real.log (d : ℝ)) ^ ε⌋₊) h) :=
    hsubd.trans (quotientTreeDepthClass_mono_t (le_max_right 1 _) h)
  exact (Nat.cast_le.mpr (coopListColoringNum_mono_class hmono d)).trans hbd

/-- Every star forest belongs to `quotientTreeDepthClass 1 2` (using the singleton partition
`π = id`, since every star component has treedepth at most `2` rooted at its center). -/
theorem starForestClass_subset_quotientTreeDepthClass_one_two :
    starForestClass.Subset (quotientTreeDepthClass 1 2) := by
  intro V G hG hfin
  rw [starForestClass_apply] at hG
  have := Fintype.ofFinite V
  refine ⟨V, inferInstance, id, fun i ↦ ?_, fun c ↦ ?_⟩
  · have hpre : (id ⁻¹' {i} : Set V) = {i} := rfl
    rw [hpre, Set.ncard_singleton]
  · -- `quotientGraph G id` is isomorphic to `G`, so `(quotientGraph G id).induce c.supp` is a star!
    let eQ : G ≃g quotientGraph G id :=
      { toEquiv := Equiv.refl V
        map_rel_iff' := by
          intro u v
          simp only [Equiv.refl_apply, quotientGraph_adj, id_eq]
          constructor
          · rintro ⟨_, u', v', rfl, rfl, h⟩
            exact h
          · exact fun h ↦ ⟨h.ne, u, v, rfl, rfl, h⟩ }
    obtain ⟨cG, rfl⟩ := eQ.connectedComponentEquiv.surjective c
    let cIso : G.induce cG.supp ≃g
        (quotientGraph G id).induce (eQ.connectedComponentEquiv cG).supp :=
      { toEquiv := ConnectedComponent.isoEquivSupp eQ cG
        map_rel_iff' := fun {_ _} ↦ eQ.map_rel_iff }
    refine (Iso.hasTreeDepthLe_iff cIso 2).mp ?_
    obtain ⟨hT, r, hr⟩ := hG cG
    refine ⟨by omega, G.induce cG.supp, hT, r, fun v ↦ ?_, le_treeClosure hT r⟩
    by_cases hv : v = r
    · subst hv; rw [dist_self]; exact Nat.zero_le _
    · rw [dist_eq_one_iff_adj.mpr (hr v hv)]

/-- **Star forest cooperative list coloring upper bound via treedepth** (`CC.tex` line 304):
$$\ell_{\mathcal S}(d) \le (1 + o(1)) \frac{\log d}{\log \log d}.$$ -/
theorem coopListColoringNum_starForestClass_upper_bound_via_td :
    ∀ γ : ℝ, 0 < γ → ∀ᶠ d : ℕ in atTop,
      (coopListColoringNum starForestClass d : ℝ) ≤
        (1 + γ) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) := by
  intro γ hγ
  -- Choose `0 < ε < 1 / 2` and `γ₁ > 0` so `(1 + γ₁) / (1 - 2ε) ≤ 1 + γ`.
  let ε : ℝ := min (1 / 4) (γ / (4 * (1 + γ)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεhalf : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have h1m2ε : 0 < 1 - 2 * ε := by linarith
  have h2ε : 2 * ε ≤ γ / (2 * (1 + γ)) := by
    have h1 : ε ≤ γ / (4 * (1 + γ)) := min_le_right _ _
    have hEq : γ / (2 * (1 + γ)) = 2 * (γ / (4 * (1 + γ))) := by field_simp; ring
    linarith only [h1, hEq]
  let γ₁ : ℝ := γ / 2 * (1 - 2 * ε)
  have hγ₁ : 0 < γ₁ := by positivity
  have hlogd_atTop : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow_atTop : Tendsto (fun d : ℕ ↦ (Real.log (d : ℝ)) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε0).comp hlogd_atTop
  have hsub : ∀ᶠ d : ℕ in atTop,
      starForestClass.Subset (quotientTreeDepthClass ⌊(Real.log (d : ℝ)) ^ ε⌋₊ 2) := by
    filter_upwards [hrpow_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with d hd
    have h1 : 1 ≤ ⌊(Real.log (d : ℝ)) ^ ε⌋₊ := by
      rw [Nat.succ_le_iff, Nat.floor_pos]; exact hd
    exact starForestClass_subset_quotientTreeDepthClass_one_two.trans
      (quotientTreeDepthClass_mono_t h1 2)
  have hbound := coopListColoringNum_upper_bound_of_subset_quotientTreeDepthClass
    starForestClass hε0 hεhalf (by omega : 1 ≤ 2) hsub γ₁ hγ₁
  filter_upwards [hbound, hlogd_atTop.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.comp hlogd_atTop).eventually (eventually_gt_atTop 0)]
    with d hd hlogd1 hloglogd
  have hcoeff : (((2 : ℕ) : ℝ) - 1 + γ₁) / (1 - 2 * ε) ≤ 1 + γ := by
    have hinv : 1 / (1 - 2 * ε) ≤ 1 + γ / 2 := by
      rw [div_le_iff₀ h1m2ε]
      have hmul : 2 * ε * (1 + γ) ≤ γ / 2 := by
        calc 2 * ε * (1 + γ) ≤ (γ / (2 * (1 + γ))) * (1 + γ) :=
              mul_le_mul_of_nonneg_right h2ε (by linarith)
          _ = γ / 2 := by field_simp [(show (0 : ℝ) < 1 + γ by linarith).ne']
      nlinarith
    have hsplit : (((2 : ℕ) : ℝ) - 1 + γ₁) / (1 - 2 * ε) =
        1 / (1 - 2 * ε) + γ / 2 := by
      dsimp only [γ₁]; push_cast; field_simp [h1m2ε.ne']; ring
    linarith
  have hdiv_nonneg : 0 ≤ Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)) :=
    div_nonneg (lt_trans zero_lt_one hlogd1).le hloglogd.le
  exact hd.trans (mul_le_mul_of_nonneg_right hcoeff hdiv_nonneg)

end Theorem34

end Papers.arxiv_2204_10968
