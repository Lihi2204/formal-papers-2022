module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Optimal exact
   quantum algorithm for the promised element distinctness problem", arXiv:2211.05443,
   https://arxiv.org/abs/2211.05443, DOI: https://doi.org/10.1016/j.tcs.2024.114551. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence and Asymptotics of Inner-Loop Phase Parameters

This module formalizes Appendix A and Lemma 2 (`thm:inner_exist`) / Lemma 4 (`lem:hx`) of
Guanzhong Li and Lvzhou Li, *Optimal exact quantum algorithm for the promised element distinctness
problem* (`arXiv:2211.05443`).

## Main definitions

* `Papers.arxiv_2211_05443.rParam`: subset size `r = ⌊N^(2/3)⌋` (Eq. (1)).
* `Papers.arxiv_2211_05443.innerLambda`: spectral parameter
  `λ_i = i (N + 1 - i) / ((N - r)(r + 1))` (Eq. (7)).
* `Papers.arxiv_2211_05443.innerCosPhi`: `cos φ_i` as a function of `θ₁, θ₂` (Eq. (7)).
* `Papers.arxiv_2211_05443.cosRatio`: `h(a, b, x) = (cos(ax) - cos x) / (cos(bx) - cos x)`
  (Lemma 4, `lem:hx`).
* `Papers.arxiv_2211_05443.innerT2`: inner iteration count `t₂ = ⌈(π / 2) √r⌉` (Eq. (6)).

## Main results

* `Papers.arxiv_2211_05443.strictMonoOn_cosRatio` and
  `Papers.arxiv_2211_05443.tendsto_cosRatio_zero`: Lemma 4 (`lem:hx`), proving strict
  monotonicity on `(0, π/2)` and the `x → 0` limit `(1 - a²) / (1 - b²)`.
* `Papers.arxiv_2211_05443.exists_inner_angles`: Lemma 2 (`thm:inner_exist`), proving existence
  of `d, θ₁, θ₂` solving Eqs. (7), (39), (40) for every `N ≥ 5`, `c = 10`, and integer
  `t₂ ≥ (π / 2) √r`, with `10 * d * π ∉ 2πℤ`.
* `Papers.arxiv_2211_05443.tendsto_inner_d`: asymptotic limit `d(N) → √7 / 5` as `N → ∞`
  from Lemma 2 (`thm:inner_exist`).
-/

public section

namespace Papers.arxiv_2211_05443

open Filter Topology

/-- The subset size `r = ⌊N^(2/3)⌋` from Eq. (1) (`eq:r_def`) of `arXiv:2211.05443`. -/
noncomputable def rParam (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ ((2 : ℝ) / 3)⌋₊

/-- Upper bound `rParam N ≤ N^(2/3)`. -/
theorem rParam_le (N : ℕ) : (rParam N : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) :=
  Nat.floor_le (by positivity)

/-- Lower bound `N^(2/3) < rParam N + 1`. -/
theorem lt_rParam_add_one (N : ℕ) : (N : ℝ) ^ ((2 : ℝ) / 3) < (rParam N : ℝ) + 1 :=
  Nat.lt_floor_add_one _

/-- The inner-loop iteration multiplier `t₂ = ⌈(π / 2) √r⌉` from Eq. (6) (`eq:inner_iter1`). -/
noncomputable def innerT2 (N : ℕ) : ℕ :=
  ⌈Real.pi / 2 * Real.sqrt (rParam N)⌉₊

/-- Lower bound `(π / 2) √(rParam N) ≤ innerT2 N`. -/
theorem le_innerT2 (N : ℕ) : Real.pi / 2 * Real.sqrt (rParam N) ≤ (innerT2 N : ℝ) :=
  Nat.le_ceil _

/-- Upper bound `innerT2 N < (π / 2) √(rParam N) + 1`. -/
theorem innerT2_lt_add_one (N : ℕ) : (innerT2 N : ℝ) < Real.pi / 2 * Real.sqrt (rParam N) + 1 :=
  Nat.ceil_lt_add_one (by positivity)

/-- The spectral parameter `λ_i = i (N + 1 - i) / ((N - r)(r + 1))` from Eq. (7)
(`eq:inner_angle1`). -/
@[expose] noncomputable def innerLambda (N r i : ℕ) : ℝ :=
  (i : ℝ) * ((N : ℝ) + 1 - (i : ℝ)) / (((N : ℝ) - (r : ℝ)) * ((r : ℝ) + 1))

/-- Explicit quotient formula for `innerLambda`. -/
theorem innerLambda_eq_div (N r i : ℕ) :
    innerLambda N r i =
      (i : ℝ) * ((N : ℝ) + 1 - (i : ℝ)) / (((N : ℝ) - (r : ℝ)) * ((r : ℝ) + 1)) := by
  simp [innerLambda]

/-- `innerLambda N r 0 = 0`. -/
theorem innerLambda_zero (N r : ℕ) : innerLambda N r 0 = 0 := by
  simp [innerLambda]

/-- Positivity `0 < innerLambda N r i` for `2 ≤ r`, `r + 2 ≤ N`, and `i ∈ {1, 2}`. -/
theorem innerLambda_pos {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2) : 0 < innerLambda N r i := by
  rw [innerLambda_eq_div]
  have hNr : (r : ℝ) + 2 ≤ N := by exact_mod_cast hN
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hi2' : (i : ℝ) ≤ 2 := by exact_mod_cast hi2
  exact div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith))
    (mul_pos (by linarith) (by positivity))

/-- The Bloch rotation cosine `cos φ_i = cos((θ₁ + θ₂)/2) + 2 sin(θ₁/2) sin(θ₂/2) λ_i` from
Eq. (7) (`eq:inner_angle1`). -/
@[expose] noncomputable def innerCosPhi (N r i : ℕ) (θ₁ θ₂ : ℝ) : ℝ :=
  Real.cos ((θ₁ + θ₂) / 2) + 2 * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) * innerLambda N r i

/-- The cosine ratio `h(a, b, x) = (cos (a x) - cos x) / (cos (b x) - cos x)` from Lemma 4
(`lem:hx`). -/
noncomputable def cosRatio (a b x : ℝ) : ℝ :=
  (Real.cos (a * x) - Real.cos x) / (Real.cos (b * x) - Real.cos x)

/-! ### Elementary bounds on `rParam` -/

private theorem rParam_cube_le (N : ℕ) : rParam N ^ 3 ≤ N ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hfl : (rParam N : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := Nat.floor_le hnonneg
  have hpow : ((rParam N : ℝ)) ^ (3 : ℕ) ≤ ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 3
  have hrhs : ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = ((N : ℝ)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  rw [hrhs] at hpow
  exact_mod_cast hpow

private theorem sq_lt_succ_rParam_cube (N : ℕ) : N ^ 2 < (rParam N + 1) ^ 3 := by
  have hlt : (N : ℝ) ^ ((2 : ℝ) / 3) < (rParam N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow : ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) < ((rParam N : ℝ) + 1) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  have hlhs : ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = ((N : ℝ)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  rw [hlhs] at hpow
  exact_mod_cast hpow

private theorem rParam_eq_of_bounds {N k : ℕ} (h1 : k ^ 3 ≤ N ^ 2) (h2 : N ^ 2 < (k + 1) ^ 3) :
    rParam N = k := by
  have hl := rParam_cube_le N
  have hu := sq_lt_succ_rParam_cube N
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : rParam N + 1 ≤ k := hlt
    have : (rParam N + 1) ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  · have hle : k + 1 ≤ rParam N := hgt
    have : (k + 1) ^ 3 ≤ rParam N ^ 3 := Nat.pow_le_pow_left hle 3
    omega

/-- For `N ≥ 5`, `r = ⌊N^(2/3)⌋` satisfies `2 ≤ r`. -/
theorem two_le_rParam {N : ℕ} (hN : 5 ≤ N) : 2 ≤ rParam N := by
  by_contra hlt
  push Not at hlt
  have hle : rParam N + 1 ≤ 2 := hlt
  have h1 : N ^ 2 < 2 ^ 3 := (sq_lt_succ_rParam_cube N).trans_le (Nat.pow_le_pow_left hle 3)
  nlinarith

/-- For `N ≥ 5`, `r = ⌊N^(2/3)⌋` satisfies `r + 2 < N`, ensuring `η₀⁰` is nonempty. -/
theorem rParam_add_two_lt {N : ℕ} (hN : 5 ≤ N) : rParam N + 2 < N := by
  by_contra hge
  push Not at hge
  have h1 : (N - 2) ^ 3 ≤ rParam N ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (N - 2) ^ 3 ≤ N ^ 2 := h1.trans (rParam_cube_le N)
  have h5 : N = 5 ∨ N = 6 ∨ N = 7 ∨ 8 ≤ N := by omega
  rcases h5 with rfl | rfl | rfl | h8
  · norm_num at h2
  · norm_num at h2
  · norm_num at h2
  · have hcast : ((N : ℤ) - 2) ^ 3 ≤ (N : ℤ) ^ 2 := by
      have : ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 := by omega
      rw [← this]
      exact_mod_cast h2
    nlinarith

/-- Concrete values of `rParam` for small `N`. -/
theorem rParam_five : rParam 5 = 2 :=
  rParam_eq_of_bounds (by norm_num) (by norm_num)

theorem rParam_six : rParam 6 = 3 :=
  rParam_eq_of_bounds (by norm_num) (by norm_num)

theorem rParam_seven : rParam 7 = 3 :=
  rParam_eq_of_bounds (by norm_num) (by norm_num)

/-- For `N ≥ 6`, `N < (rParam N) ^ 2`, which implies `1 / λ₂ < r / 2`. -/
theorem lt_rParam_sq {N : ℕ} (hN : 6 ≤ N) : N < rParam N ^ 2 := by
  have hcases : N = 6 ∨ N = 7 ∨ 8 ≤ N := by omega
  rcases hcases with rfl | rfl | h8
  · rw [rParam_six]; norm_num
  · rw [rParam_seven]; norm_num
  · by_contra hle
    push Not at hle
    have hr4 : 4 ≤ rParam N := by
      by_contra hlt
      push Not at hlt
      have h1 : N ^ 2 < 4 ^ 3 :=
        (sq_lt_succ_rParam_cube N).trans_le (Nat.pow_le_pow_left (by omega) 3)
      nlinarith
    have hcube : N ^ 2 < (rParam N + 1) ^ 3 := sq_lt_succ_rParam_cube N
    -- Wait: if r^2 ≤ N then (r+1)^3 ≤ r^4? For r = 4: 125 ≤ 256; for r ≥ 4: (r+1)^3 < r^4!
    have hr4_ineq : (rParam N + 1) ^ 3 ≤ rParam N ^ 4 := by
      nlinarith
    have hN2 : rParam N ^ 4 ≤ N ^ 2 := by
      calc rParam N ^ 4 = (rParam N ^ 2) ^ 2 := by ring
        _ ≤ N ^ 2 := Nat.pow_le_pow_left hle 2
    omega

/-- For `N ≥ 5`, `rParam N → ∞` as `N → ∞`. -/
theorem tendsto_rParam_atTop : Tendsto rParam atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(b + 1) ^ 2, fun N hN => ?_⟩
  by_contra hlt
  push Not at hlt
  have hle : rParam N + 1 ≤ b := hlt
  have h1 : N ^ 2 < b ^ 3 :=
    (sq_lt_succ_rParam_cube N).trans_le (Nat.pow_le_pow_left hle 3)
  have h2 : (b + 1) ^ 4 ≤ N ^ 2 := by
    calc (b + 1) ^ 4 = ((b + 1) ^ 2) ^ 2 := by ring
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
  have h3 : b ^ 3 ≤ (b + 1) ^ 4 := by nlinarith
  omega

/-! ### Lemma 4 (`lem:hx`): Monotonicity and limit of `cosRatio` -/

private theorem sin_div_mul_cos_sq_strictMonoOn :
    StrictMonoOn (fun t : ℝ ↦ Real.sin t / (t * Real.cos t ^ 2)) (Set.Ioo 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2)) ?_ ?_
  · refine ContinuousOn.div Real.continuous_sin.continuousOn ?_ ?_
    · fun_prop
    · intro t ht
      have hpos : 0 < t := ht.1
      have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht.2⟩
      positivity
  · intro t ht
    rw [interior_Ioo] at ht
    have hpos : 0 < t := ht.1
    have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht.2⟩
    have hsin_lt : Real.sin t < t := Real.sin_lt hpos
    have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [ht.2, Real.pi_pos])
    have hd1 : HasDerivAt (fun s ↦ Real.sin s) (Real.cos t) t := Real.hasDerivAt_sin t
    have hd2 : HasDerivAt (fun s ↦ s * Real.cos s ^ 2)
        (1 * Real.cos t ^ 2 + t * (2 * Real.cos t ^ 1 * (-Real.sin t))) t := by
      have hc2 : HasDerivAt (fun s ↦ Real.cos s ^ 2) (2 * Real.cos t ^ 1 * (-Real.sin t)) t :=
        (Real.hasDerivAt_cos t).pow 2
      exact (hasDerivAt_id t).mul hc2
    have hden : t * Real.cos t ^ 2 ≠ 0 := by positivity
    have hd : HasDerivAt (fun s ↦ Real.sin s / (s * Real.cos s ^ 2))
        ((Real.cos t * (t * Real.cos t ^ 2) -
          Real.sin t * (1 * Real.cos t ^ 2 + t * (2 * Real.cos t ^ 1 * (-Real.sin t)))) /
          (t * Real.cos t ^ 2) ^ 2) t := hd1.div hd2 hden
    rw [hd.deriv]
    refine div_pos ?_ (by positivity)
    have hnum :
        Real.cos t * (t * Real.cos t ^ 2) -
          Real.sin t * (1 * Real.cos t ^ 2 + t * (2 * Real.cos t ^ 1 * (-Real.sin t))) =
        Real.cos t * (t * (1 + Real.sin t ^ 2) - Real.sin t * Real.cos t) := by
      have hsc : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq t]
      calc Real.cos t * (t * Real.cos t ^ 2) -
            Real.sin t * (1 * Real.cos t ^ 2 + t * (2 * Real.cos t ^ 1 * (-Real.sin t)))
          = Real.cos t *
              (t * Real.cos t ^ 2 - Real.sin t * Real.cos t + 2 * t * Real.sin t ^ 2) := by
            ring
        _ = Real.cos t * (t * (1 + Real.sin t ^ 2) - Real.sin t * Real.cos t) := by
            rw [hsc]; ring
    rw [hnum]
    refine mul_pos hcos ?_
    have h1 : Real.sin t * Real.cos t < t * 1 := by
      nlinarith
    have h2 : t * 1 ≤ t * (1 + Real.sin t ^ 2) := by
      nlinarith [sq_nonneg (Real.sin t)]
    linarith

private theorem sec_sqrt_strictMono_deriv {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (Real.cos (x * Real.sqrt s))⁻¹)
        ((x ^ 2 / 2) * (Real.sin (x * Real.sqrt u) /
          (x * Real.sqrt u * Real.cos (x * Real.sqrt u) ^ 2))) u := by
  intro u hu
  have hu0 : 0 < u := hu.1
  have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hxu_lt : x * Real.sqrt u < Real.pi / 2 := by
    have : Real.sqrt u ≤ 1 := by rw [Real.sqrt_le_one]; exact hu.2
    nlinarith
  have hcos_pos : 0 < Real.cos (x * Real.sqrt u) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_pos hx0 hsq], hxu_lt⟩
  have h1 : HasDerivAt (fun s : ℝ ↦ x * Real.sqrt s) (x * (1 / (2 * Real.sqrt u))) u :=
    (Real.hasDerivAt_sqrt hu0.ne').const_mul x
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (x * Real.sqrt s))
      (-Real.sin (x * Real.sqrt u) * (x * (1 / (2 * Real.sqrt u)))) u :=
    h1.cos
  have h3 := h2.inv hcos_pos.ne'
  convert h3 using 1
  field_simp [hsq.ne', hx0.ne', hcos_pos.ne']

private theorem cosRatio_z_deriv_pos {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    0 < (b ^ 2 - a ^ 2) * Real.cos (a * x) * Real.cos (b * x) +
      (1 - b ^ 2) * Real.cos x * Real.cos (b * x) -
      (1 - a ^ 2) * Real.cos x * Real.cos (a * x) := by
  let ψ : ℝ → ℝ := fun s ↦ (Real.cos (x * Real.sqrt s))⁻¹
  let ψ' : ℝ → ℝ := fun s ↦ (x ^ 2 / 2) * (Real.sin (x * Real.sqrt s) /
    (x * Real.sqrt s * Real.cos (x * Real.sqrt s) ^ 2))
  have hderiv : ∀ u ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt ψ (ψ' u) u :=
    sec_sqrt_strictMono_deriv hx0 hx1
  have ha2 : 0 < a ^ 2 := by positivity
  have hab2 : a ^ 2 < b ^ 2 := by nlinarith
  have hb2_pos : 0 < b ^ 2 := ha2.trans hab2
  have hb2 : b ^ 2 < 1 := by nlinarith
  have hmvt1 :
      ∃ c₁ ∈ Set.Ioo (a ^ 2) (b ^ 2), ψ' c₁ = (ψ (b ^ 2) - ψ (a ^ 2)) / (b ^ 2 - a ^ 2) := by
    apply exists_hasDerivAt_eq_slope ψ ψ' hab2
    · exact fun u hu ↦
        (hderiv u ⟨lt_of_lt_of_le ha2 hu.1, hu.2.trans hb2.le⟩).continuousAt.continuousWithinAt
    · exact fun u hu ↦ hderiv u ⟨ha2.trans hu.1, hu.2.le.trans hb2.le⟩
  have hmvt2 : ∃ c₂ ∈ Set.Ioo (b ^ 2) 1, ψ' c₂ = (ψ 1 - ψ (b ^ 2)) / (1 - b ^ 2) := by
    apply exists_hasDerivAt_eq_slope ψ ψ' hb2
    · exact fun u hu ↦
        (hderiv u ⟨lt_of_lt_of_le hb2_pos hu.1, hu.2⟩).continuousAt.continuousWithinAt
    · exact fun u hu ↦ hderiv u ⟨hb2_pos.trans hu.1, hu.2.le⟩
  obtain ⟨c₁, hc₁, hslope1⟩ := hmvt1
  obtain ⟨c₂, hc₂, hslope2⟩ := hmvt2
  have hc1_pos : 0 < c₁ := ha2.trans hc₁.1
  have hc2_pos : 0 < c₂ := hb2_pos.trans hc₂.1
  have hc1_lt_c2 : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hsq1_lt : x * Real.sqrt c₁ < x * Real.sqrt c₂ :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hc1_pos.le hc1_lt_c2) hx0
  have hmem1 : x * Real.sqrt c₁ ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine ⟨mul_pos hx0 (Real.sqrt_pos.mpr hc1_pos), ?_⟩
    have : Real.sqrt c₁ ≤ 1 := by rw [Real.sqrt_le_one]; linarith [hc₁.2, hb2]
    nlinarith
  have hmem2 : x * Real.sqrt c₂ ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine ⟨mul_pos hx0 (Real.sqrt_pos.mpr hc2_pos), ?_⟩
    have : Real.sqrt c₂ ≤ 1 := by rw [Real.sqrt_le_one]; linarith [hc₂.2]
    nlinarith
  have hlt_deriv : ψ' c₁ < ψ' c₂ := by
    dsimp only [ψ']
    exact mul_lt_mul_of_pos_left
      (sin_div_mul_cos_sq_strictMonoOn hmem1 hmem2 hsq1_lt) (by positivity)
  rw [hslope1, hslope2] at hlt_deriv
  have hba_pos : 0 < b ^ 2 - a ^ 2 := by linarith
  have h1b_pos : 0 < 1 - b ^ 2 := by linarith
  have hcross : (ψ (b ^ 2) - ψ (a ^ 2)) * (1 - b ^ 2) < (ψ 1 - ψ (b ^ 2)) * (b ^ 2 - a ^ 2) := by
    rwa [div_lt_div_iff₀ hba_pos h1b_pos] at hlt_deriv
  have hψa : ψ (a ^ 2) = (Real.cos (a * x))⁻¹ := by
    simp only [ψ, Real.sqrt_sq ha.le, mul_comm x a]
  have hψb : ψ (b ^ 2) = (Real.cos (b * x))⁻¹ := by
    simp only [ψ, Real.sqrt_sq (ha.trans hab).le, mul_comm x b]
  have hψ1 : ψ 1 = (Real.cos x)⁻¹ := by
    simp only [ψ, Real.sqrt_one, mul_one]
  rw [hψa, hψb, hψ1] at hcross
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx1⟩
  have hca : 0 < Real.cos (a * x) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_pos ha hx0], by nlinarith⟩
  have hcb : 0 < Real.cos (b * x) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_pos (ha.trans hab) hx0], by nlinarith⟩
  have hprod : 0 < Real.cos x * Real.cos (a * x) * Real.cos (b * x) := by positivity
  have hscaled := mul_lt_mul_of_pos_right hcross hprod
  have hident1 :
      ((Real.cos (b * x))⁻¹ - (Real.cos (a * x))⁻¹) *
        (Real.cos x * Real.cos (a * x) * Real.cos (b * x)) =
      Real.cos x * (Real.cos (a * x) - Real.cos (b * x)) := by
    have h1 : (Real.cos (b * x))⁻¹ * (Real.cos x * Real.cos (a * x) * Real.cos (b * x)) =
        Real.cos x * Real.cos (a * x) := by
      rw [mul_comm (Real.cos (b * x))⁻¹, mul_assoc, mul_inv_cancel₀ hcb.ne', mul_one]
    have h2 : (Real.cos (a * x))⁻¹ * (Real.cos x * Real.cos (a * x) * Real.cos (b * x)) =
        Real.cos x * Real.cos (b * x) := by
      calc (Real.cos (a * x))⁻¹ * (Real.cos x * Real.cos (a * x) * Real.cos (b * x))
          = Real.cos x * Real.cos (b * x) * ((Real.cos (a * x))⁻¹ * Real.cos (a * x)) := by ring
        _ = Real.cos x * Real.cos (b * x) := by rw [inv_mul_cancel₀ hca.ne', mul_one]
    rw [sub_mul, h1, h2]; ring
  have hident2 :
      ((Real.cos x)⁻¹ - (Real.cos (b * x))⁻¹) *
        (Real.cos x * Real.cos (a * x) * Real.cos (b * x)) =
      Real.cos (a * x) * (Real.cos (b * x) - Real.cos x) := by
    have h1 : (Real.cos x)⁻¹ * (Real.cos x * Real.cos (a * x) * Real.cos (b * x)) =
        Real.cos (a * x) * Real.cos (b * x) := by
      calc (Real.cos x)⁻¹ * (Real.cos x * Real.cos (a * x) * Real.cos (b * x))
          = ((Real.cos x)⁻¹ * Real.cos x) * (Real.cos (a * x) * Real.cos (b * x)) := by ring
        _ = Real.cos (a * x) * Real.cos (b * x) := by rw [inv_mul_cancel₀ hcx.ne', one_mul]
    have h2 : (Real.cos (b * x))⁻¹ * (Real.cos x * Real.cos (a * x) * Real.cos (b * x)) =
        Real.cos x * Real.cos (a * x) := by
      rw [mul_comm (Real.cos (b * x))⁻¹, mul_assoc, mul_inv_cancel₀ hcb.ne', mul_one]
    rw [sub_mul, h1, h2]; ring
  have hL : ((Real.cos (b * x))⁻¹ - (Real.cos (a * x))⁻¹) * (1 - b ^ 2) *
      (Real.cos x * Real.cos (a * x) * Real.cos (b * x)) =
      (1 - b ^ 2) * (Real.cos x * (Real.cos (a * x) - Real.cos (b * x))) := by
    rw [← hident1]; ring
  have hR : ((Real.cos x)⁻¹ - (Real.cos (b * x))⁻¹) * (b ^ 2 - a ^ 2) *
      (Real.cos x * Real.cos (a * x) * Real.cos (b * x)) =
      (b ^ 2 - a ^ 2) * (Real.cos (a * x) * (Real.cos (b * x) - Real.cos x)) := by
    rw [← hident2]; ring
  rw [hL, hR] at hscaled
  linarith

/-- **Lemma 4 (`lem:hx`), Part 1**: For `0 < a < b < 1`, the function
`h(x) = (cos (a x) - cos x) / (cos (b x) - cos x)` is strictly increasing on `(0, π / 2)`. -/
theorem strictMonoOn_cosRatio {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    StrictMonoOn (cosRatio a b) (Set.Ioo 0 (Real.pi / 2)) := by
  have hden_pos : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < Real.cos (b * t) - Real.cos t := by
    intro t ht
    have hbt : b * t < t := by nlinarith [ht.1]
    have hlt := Real.strictAntiOn_cos
      ⟨by nlinarith [ht.1, ha, hab], by nlinarith [ht.2, Real.pi_pos]⟩
      ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩ hbt
    linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2)) ?_ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ (hden_pos t ht).ne'
  · intro x hx
    rw [interior_Ioo] at hx
    let f : ℝ → ℝ := fun t ↦ Real.cos (a * t) - Real.cos t
    let g : ℝ → ℝ := fun t ↦ Real.cos (b * t) - Real.cos t
    let f' : ℝ → ℝ := fun t ↦ -a * Real.sin (a * t) + Real.sin t
    let g' : ℝ → ℝ := fun t ↦ -b * Real.sin (b * t) + Real.sin t
    let z : ℝ → ℝ := fun t ↦ f' t * g t - g' t * f t
    have hdf : ∀ t, HasDerivAt f (f' t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s ↦ Real.cos (a * s)) (-Real.sin (a * t) * a) t := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul a).cos
      convert h1.sub (Real.hasDerivAt_cos t) using 1
      dsimp only [f']
      ring
    have hdg : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s ↦ Real.cos (b * s)) (-Real.sin (b * t) * b) t := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul b).cos
      convert h1.sub (Real.hasDerivAt_cos t) using 1
      dsimp only [g']
      ring
    have hdh : HasDerivAt (cosRatio a b) (z x / g x ^ 2) x := by
      have h := (hdf x).div (hdg x) (hden_pos x hx).ne'
      have hfn : (fun t ↦ f t / g t) = cosRatio a b := rfl
      rw [← hfn]
      convert h using 1
      dsimp only [z]
      ring
    rw [hdh.deriv]
    refine div_pos ?_ (sq_pos_of_pos (hden_pos x hx))
    -- Show z x > 0 via MVT from z 0 = 0 and z' > 0 on (0, x).
    let z' : ℝ → ℝ := fun t ↦
      (b ^ 2 - a ^ 2) * Real.cos (a * t) * Real.cos (b * t) +
        (1 - b ^ 2) * Real.cos t * Real.cos (b * t) -
        (1 - a ^ 2) * Real.cos t * Real.cos (a * t)
    have hdz : ∀ t, HasDerivAt z (z' t) t := fun t ↦ by
      have hdf' : HasDerivAt f' (-a ^ 2 * Real.cos (a * t) + Real.cos t) t := by
        have h1 : HasDerivAt (fun s ↦ Real.sin (a * s)) (Real.cos (a * t) * a) t := by
          simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul a).sin
        convert (h1.const_mul (-a)).add (Real.hasDerivAt_sin t) using 1
        ring
      have hdg' : HasDerivAt g' (-b ^ 2 * Real.cos (b * t) + Real.cos t) t := by
        have h1 : HasDerivAt (fun s ↦ Real.sin (b * s)) (Real.cos (b * t) * b) t := by
          simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul b).sin
        convert (h1.const_mul (-b)).add (Real.hasDerivAt_sin t) using 1
        ring
      convert (hdf'.mul (hdg t)).sub (hdg'.mul (hdf t)) using 1
      dsimp only [f, g, f', g', z']
      ring
    have hz0 : z 0 = 0 := by
      simp [z, f, g, f', g']
    have hmvt : ∃ c ∈ Set.Ioo 0 x, z' c = (z x - z 0) / (x - 0) :=
      exists_hasDerivAt_eq_slope z z' hx.1
        (fun t _ ↦ (hdz t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hdz t)
    obtain ⟨c, hc, hslope⟩ := hmvt
    have hzc_pos : 0 < z' c := cosRatio_z_deriv_pos ha hab hb hc.1 (hc.2.trans hx.2)
    rw [hz0, sub_zero, sub_zero] at hslope
    have hzx : z x = z' c * x := by
      rw [hslope, div_mul_cancel₀ _ hx.1.ne']
    rw [hzx]
    exact mul_pos hzc_pos hx.1

/-- **Lemma 4 (`lem:hx`), Part 1 (monotone form)**: `cosRatio a b` is monotone increasing on
`(0, π / 2)`. -/
theorem monotoneOn_cosRatio {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    MonotoneOn (cosRatio a b) (Set.Ioo 0 (Real.pi / 2)) :=
  (strictMonoOn_cosRatio ha hab hb).monotoneOn

private theorem tendsto_one_sub_cos_div_sq :
    Tendsto (fun x : ℝ ↦ (1 - Real.cos x) / x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2)) := by
  have hsin : Tendsto (fun x : ℝ ↦ Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using h
  have hhalf_map : Tendsto (fun x : ℝ ↦ x / 2) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun x : ℝ ↦ x / 2) := continuous_id.div_const 2
      have h0 : Tendsto (fun x : ℝ ↦ x / 2) (nhds 0) (nhds ((0 : ℝ) / 2)) :=
        hcont.continuousAt.tendsto
      rw [zero_div] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
      exact div_ne_zero hx two_ne_zero
  have hsin2 : Tendsto (fun x : ℝ ↦ (Real.sin (x / 2) / (x / 2)) ^ 2 / 2)
      (nhdsWithin 0 {0}ᶜ) (nhds ((1 : ℝ) ^ 2 / 2)) :=
    ((hsin.comp hhalf_map).pow 2).div_const 2
  norm_num at hsin2
  refine hsin2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul' (x / 2)
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    have hx2 : 2 * (x / 2) = x := by ring
    rw [hx2] at this
    linarith
  rw [hcos]
  field_simp [hx]
  ring

/-- **Lemma 4 (`lem:hx`), Part 2**: As `x → 0`,
`(cos (a x) - cos x) / (cos (b x) - cos x) → (1 - a²) / (1 - b²)`. -/
theorem tendsto_cosRatio_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Tendsto (cosRatio a b) (nhdsWithin 0 {0}ᶜ) (nhds ((1 - a ^ 2) / (1 - b ^ 2))) := by
  have hb0 : 0 < b := ha.trans hab
  have hscale : ∀ c : ℝ, c ≠ 0 →
      Tendsto (fun x : ℝ ↦ c * x) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    intro c hc
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun x : ℝ ↦ c * x) := continuous_const.mul continuous_id
      have h0 : Tendsto (fun x : ℝ ↦ c * x) (nhds 0) (nhds (c * 0)) :=
        hcont.continuousAt.tendsto
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
      exact mul_ne_zero hc hx
  have h1 := tendsto_one_sub_cos_div_sq
  have ha_t := (h1.comp (hscale a ha.ne')).const_mul (a ^ 2)
  have hb_t := (h1.comp (hscale b hb0.ne')).const_mul (b ^ 2)
  have hnum := h1.sub ha_t
  have hden := h1.sub hb_t
  have hden_ne : (1 / 2 : ℝ) - b ^ 2 * (1 / 2) ≠ 0 := by nlinarith
  have hq := hnum.div hden hden_ne
  have hlim : ((1 / 2 : ℝ) - a ^ 2 * (1 / 2)) / ((1 / 2 : ℝ) - b ^ 2 * (1 / 2)) =
      (1 - a ^ 2) / (1 - b ^ 2) := by
    have h1b : 1 - b ^ 2 ≠ 0 := by nlinarith
    field_simp [h1b]
  rw [hlim] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  dsimp only [cosRatio, Function.comp_apply, Pi.div_apply]
  have hL : (1 - Real.cos x) / x ^ 2 - a ^ 2 * ((1 - Real.cos (a * x)) / (a * x) ^ 2) =
      (Real.cos (a * x) - Real.cos x) / x ^ 2 := by
    have hax : a ^ 2 * ((1 - Real.cos (a * x)) / (a * x) ^ 2) = (1 - Real.cos (a * x)) / x ^ 2 := by
      field_simp [ha.ne', hx]
    rw [hax, ← sub_div]; ring
  have hR : (1 - Real.cos x) / x ^ 2 - b ^ 2 * ((1 - Real.cos (b * x)) / (b * x) ^ 2) =
      (Real.cos (b * x) - Real.cos x) / x ^ 2 := by
    have hbx : b ^ 2 * ((1 - Real.cos (b * x)) / (b * x) ^ 2) = (1 - Real.cos (b * x)) / x ^ 2 := by
      field_simp [hb0.ne', hx]
    rw [hbx, ← sub_div]; ring
  rw [hL, hR, div_div_div_cancel_right₀ (pow_ne_zero 2 hx)]

/-- Strict lower bound from Lemma 4 (`lem:hx`): for `0 < a < b < 1` and `0 < x < π / 2`,
`(1 - a²) / (1 - b²) < cosRatio a b x`. -/
theorem limit_lt_cosRatio {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    (1 - a ^ 2) / (1 - b ^ 2) < cosRatio a b x := by
  have hmono := strictMonoOn_cosRatio ha hab hb
  have hx2 : x / 2 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hstep : cosRatio a b (x / 2) < cosRatio a b x :=
    hmono hx2 ⟨hx0, hx1⟩ (by linarith)
  have hle : (1 - a ^ 2) / (1 - b ^ 2) ≤ cosRatio a b (x / 2) := by
    have ht : Tendsto (cosRatio a b) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((1 - a ^ 2) / (1 - b ^ 2))) :=
      (tendsto_cosRatio_zero ha hab hb).mono_left
        (nhdsWithin_mono 0 (fun t ht ↦ ne_of_gt ht))
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < x / 2)] with y hy
    exact (hmono ⟨hy.1, hy.2.trans hx2.2⟩ hx2 hy.2).le
  linarith

/-! ### Auxiliary trigonometric bounds for Lemma 2 (`thm:inner_exist`) -/

private theorem cosRatio_06_08_lt_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    cosRatio (3 / 5) (4 / 5) x < 2 := by
  have hden : 0 < Real.cos ((4 / 5 : ℝ) * x) - Real.cos x := by
    have hlt := Real.strictAntiOn_cos ⟨by nlinarith, by nlinarith [Real.pi_pos]⟩
      ⟨hx0.le, by linarith [Real.pi_pos]⟩ (by linarith : (4 / 5 : ℝ) * x < x)
    linarith
  dsimp only [cosRatio]
  rw [div_lt_iff₀ hden]
  -- cos is strictly concave on [0, π/2], so cos(0.8x) > (cos(0.6x) + cos(x)) / 2!
  have hconc : StrictConcaveOn ℝ (Set.Icc 0 (Real.pi / 2)) Real.cos := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 (Real.pi / 2))
      Real.continuous_cos.continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    have h1 : deriv Real.cos = fun s ↦ -Real.sin s := by
      ext s; exact (Real.hasDerivAt_cos s).deriv
    change deriv (deriv Real.cos) t < 0
    rw [h1]
    have h2 : HasDerivAt (fun s ↦ -Real.sin s) (-Real.cos t) t :=
      (Real.hasDerivAt_sin t).neg
    rw [h2.deriv]
    have hpos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
    linarith
  have hmid := hconc.2 ⟨by nlinarith, by nlinarith⟩ ⟨hx0.le, hx1.le⟩
    (by linarith : (3 / 5 : ℝ) * x ≠ x) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have heq : (1 / 2 : ℝ) • ((3 / 5 : ℝ) * x) + (1 / 2 : ℝ) • x = (4 / 5 : ℝ) * x := by
    simp only [smul_eq_mul]; ring
  rw [heq] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

private theorem cosRatio_04_08_pi_div_three_lt_25 :
    cosRatio (2 / 5) (4 / 5) (Real.pi / 3) < 5 / 2 := by
  have hc5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hs5_sq : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 5)
    rw [hc5] at hsc
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hs5_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h215 : (2 / 5 : ℝ) * (Real.pi / 3) = Real.pi / 3 - Real.pi / 5 := by ring
  have h415 : (4 / 5 : ℝ) * (Real.pi / 3) = 2 * ((2 / 5 : ℝ) * (Real.pi / 3)) := by ring
  have hc215 : Real.cos ((2 / 5 : ℝ) * (Real.pi / 3)) =
      (1 / 2) * Real.cos (Real.pi / 5) + (Real.sqrt 3 / 2) * Real.sin (Real.pi / 5) := by
    rw [h215, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hden : 0 < Real.cos ((4 / 5 : ℝ) * (Real.pi / 3)) - Real.cos (Real.pi / 3) := by
    have hlt := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] :
        (4 / 5 : ℝ) * (Real.pi / 3) < Real.pi / 3)
    linarith
  dsimp only [cosRatio]
  rw [div_lt_iff₀ hden, h415, Real.cos_two_mul, Real.cos_pi_div_three]
  -- Goal: c - 1/2 < (5/2) * (2*c^2 - 1 - 1/2), i.e. 10*c^2 - 2*c - 13/2 > 0!
  -- Let us bound √5 ∈ (2.236, 2.2361), √3 ∈ (1.732, 1.7321), sin(π/5) ∈ (0.5877, 0.5878).
  have hsq5_lb : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq5_ub : Real.sqrt 5 < (2.2361 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq3_lb : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_lb : (0.5877 : ℝ) < Real.sin (Real.pi / 5) := by
    nlinarith [hs5_sq, hsq5_ub, hs5_pos]
  have hc_lb : (0.9135 : ℝ) < Real.cos ((2 / 5 : ℝ) * (Real.pi / 3)) := by
    rw [hc215, hc5]
    nlinarith [hsq5_lb, hsq3_lb, hs5_lb]
  have hc_ub : Real.cos ((2 / 5 : ℝ) * (Real.pi / 3)) ≤ 1 := Real.cos_le_one _
  nlinarith

private theorem cosRatio_04_08_pi_div_three_gt_24 :
    (12 / 5 : ℝ) < cosRatio (2 / 5) (4 / 5) (Real.pi / 3) := by
  have hc5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hs5_sq : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 5)
    rw [hc5] at hsc
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hs5_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h215 : (2 / 5 : ℝ) * (Real.pi / 3) = Real.pi / 3 - Real.pi / 5 := by ring
  have h415 : (4 / 5 : ℝ) * (Real.pi / 3) = 2 * ((2 / 5 : ℝ) * (Real.pi / 3)) := by ring
  have hc215 : Real.cos ((2 / 5 : ℝ) * (Real.pi / 3)) =
      (1 / 2) * Real.cos (Real.pi / 5) + (Real.sqrt 3 / 2) * Real.sin (Real.pi / 5) := by
    rw [h215, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hden : 0 < Real.cos ((4 / 5 : ℝ) * (Real.pi / 3)) - Real.cos (Real.pi / 3) := by
    have hlt := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] :
        (4 / 5 : ℝ) * (Real.pi / 3) < Real.pi / 3)
    linarith
  dsimp only [cosRatio]
  rw [lt_div_iff₀ hden, h415, Real.cos_two_mul, Real.cos_pi_div_three]
  -- Goal: (12/5)*(2*c^2 - 3/2) < c - 1/2, i.e., 24*c^2 - 5*c - 31/2 < 0!
  -- At c = 0.9136: 24*(0.834665) - 4.568 - 15.5 = 20.032 - 20.068 = -0.036 < 0!
  have hsq5_lb : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq5_ub : Real.sqrt 5 < (2.2361 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq3_ub : Real.sqrt 3 < (1.7321 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs5_ub : Real.sin (Real.pi / 5) < (0.5878 : ℝ) := by
    nlinarith [hs5_sq, hsq5_lb, hs5_pos]
  have hc_ub : Real.cos ((2 / 5 : ℝ) * (Real.pi / 3)) < (0.9136 : ℝ) := by
    rw [hc215, hc5]
    nlinarith [hsq5_ub, hsq3_ub, hs5_ub]
  have hc_lb : (0.9 : ℝ) < Real.cos ((2 / 5 : ℝ) * (Real.pi / 3)) := by
    rw [hc215, hc5]
    have hsq3_lb : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs5_lb : (0.58 : ℝ) < Real.sin (Real.pi / 5) := by nlinarith [hs5_sq, hsq5_ub, hs5_pos]
    nlinarith [hsq5_lb, hsq3_lb, hs5_lb]
  nlinarith

private theorem cosRatio_04_08_pi_div_four_lt_24 :
    cosRatio (2 / 5) (4 / 5) (Real.pi / 4) < 12 / 5 := by
  -- 0.4 * π/4 = π/10, 0.8 * π/4 = π/5!
  -- cos(π/5) = (1 + √5)/4, cos(π/10) = √((1 + cos(π/5))/2) = √((5 + √5)/8), cos(π/4) = √2/2!
  have hc5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hc10_sq : Real.cos (Real.pi / 10) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    have h := Real.cos_two_mul (Real.pi / 10)
    have h2 : 2 * (Real.pi / 10) = Real.pi / 5 := by ring
    rw [h2, hc5] at h
    linarith
  have hc10_pos : 0 < Real.cos (Real.pi / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h1 : (2 / 5 : ℝ) * (Real.pi / 4) = Real.pi / 10 := by ring
  have h2 : (4 / 5 : ℝ) * (Real.pi / 4) = Real.pi / 5 := by ring
  have hden : 0 < Real.cos (Real.pi / 5) - Real.cos (Real.pi / 4) := by
    have hlt := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] :
        Real.pi / 5 < Real.pi / 4)
    linarith
  dsimp only [cosRatio]
  rw [h1, h2, div_lt_iff₀ hden, hc5, Real.cos_pi_div_four]
  -- √5 ∈ (2.236, 2.2361), √2 ∈ (1.4142, 1.4143)
  -- cos(π/10) < 0.9511, cos(π/5) > 0.8090, √2/2 < 0.70715
  -- LHS = cos(π/10) - √2/2 < 0.9511 - 0.7071 = 0.2440
  -- RHS = 2.4 * (0.8090 - 0.70715) = 2.4 * 0.10185 = 0.24444 > 0.2440!
  have hsq5_lb : (2.236 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq5_ub : Real.sqrt 5 < (2.2361 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2_lb : (1.4142 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2_ub : Real.sqrt 2 < (1.41422 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc10_ub : Real.cos (Real.pi / 10) < (0.9511 : ℝ) := by
    nlinarith [hc10_sq, hsq5_ub, hc10_pos]
  nlinarith

/-! ### Existence of `d, θ₁, θ₂` (Lemma 2, `thm:inner_exist`) -/

private theorem exists_inner_d_in_Ioo {N t₂ : ℕ} (hN : 5 ≤ N)
    (ht₂ : Real.pi / 2 * Real.sqrt (rParam N) ≤ (t₂ : ℝ)) :
    ∃ d : ℝ, ((d ∈ Set.Ioo (1 / 5 : ℝ) (2 / 5) ∨ d ∈ Set.Ioo (2 / 5 : ℝ) (3 / 5)) ∧
      cosRatio d (4 / 5) (Real.pi / t₂) = 2 * (1 + 1 / ((N : ℝ) - 2))) := by
  have hr2 : 2 ≤ rParam N := two_le_rParam hN
  have ht2_ge3 : 3 ≤ t₂ := by
    have hsq2 : (1.41 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hpi3 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hr_le : Real.sqrt 2 ≤ Real.sqrt (rParam N) := Real.sqrt_le_sqrt (by exact_mod_cast hr2)
    have hgt2 : (2 : ℝ) < (t₂ : ℝ) := by nlinarith
    exact_mod_cast hgt2
  have ht2_pos : (0 : ℝ) < (t₂ : ℝ) := by positivity
  set x : ℝ := Real.pi / (t₂ : ℝ) with hx_def
  have hx0 : 0 < x := div_pos Real.pi_pos ht2_pos
  have hx_le3 : x ≤ Real.pi / 3 := by
    rw [hx_def]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast ht2_ge3)
  have hx1 : x < Real.pi / 2 := lt_of_le_of_lt hx_le3 (by linarith [Real.pi_pos])
  set rhs : ℝ := 2 * (1 + 1 / ((N : ℝ) - 2))
  -- Continuity of d ↦ cosRatio d (4/5) x
  have hcont : Continuous (fun d : ℝ ↦ cosRatio d (4 / 5) x) := by
    unfold cosRatio
    have hden : Real.cos ((4 / 5 : ℝ) * x) - Real.cos x ≠ 0 := by
      have hlt := Real.strictAntiOn_cos ⟨by nlinarith, by nlinarith [Real.pi_pos]⟩
        ⟨hx0.le, by linarith [Real.pi_pos]⟩ (by linarith : (4 / 5 : ℝ) * x < x)
      linarith
    exact Continuous.div (by fun_prop) continuous_const fun _ ↦ hden
  -- Lower bound at d = 1/5: (1 - (1/5)^2)/(1 - (4/5)^2) = 8/3 < cosRatio (1/5) (4/5) x
  have h02 : (8 / 3 : ℝ) < cosRatio (1 / 5) (4 / 5) x := by
    have h := limit_lt_cosRatio (a := 1 / 5) (b := 4 / 5) (by norm_num) (by norm_num)
      (by norm_num) hx0 hx1
    norm_num at h
    exact h
  -- Lower bound at d = 2/5: (1 - (2/5)^2)/(1 - (4/5)^2) = 7/3 < cosRatio (2/5) (4/5) x
  have h04_lb : (7 / 3 : ℝ) < cosRatio (2 / 5) (4 / 5) x := by
    have h := limit_lt_cosRatio (a := 2 / 5) (b := 4 / 5) (by norm_num) (by norm_num)
      (by norm_num) hx0 hx1
    norm_num at h
    exact h
  -- Upper bound at d = 3/5: cosRatio (3/5) (4/5) x < 2
  have h06 : cosRatio (3 / 5) (4 / 5) x < 2 := cosRatio_06_08_lt_two hx0 hx1
  -- Case split: N = 5, 6, 7, or N ≥ 8.
  have hcases : N = 5 ∨ N = 6 ∨ N = 7 ∨ 8 ≤ N := by omega
  rcases hcases with rfl | rfl | rfl | hN8
  · -- N = 5: rhs = 8/3; cosRatio(1/5) > 8/3 > 5/2 > cosRatio(2/5, x)
    have hrhs : rhs = 8 / 3 := by dsimp only [rhs]; norm_num
    have h04_ub : cosRatio (2 / 5) (4 / 5) x < rhs := by
      have hle := monotoneOn_cosRatio (a := 2 / 5) (b := 4 / 5) (by norm_num) (by norm_num)
        (by norm_num) ⟨hx0, hx1⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hx_le3
      have := cosRatio_04_08_pi_div_three_lt_25
      linarith
    have hmem : rhs ∈ Set.Ioo (cosRatio (2 / 5) (4 / 5) x) (cosRatio (1 / 5) (4 / 5) x) :=
      ⟨h04_ub, by linarith⟩
    have hivt := intermediate_value_Ioo' (by norm_num : (1 / 5 : ℝ) ≤ 2 / 5) hcont.continuousOn
    obtain ⟨d, hd, hdeq⟩ := hivt hmem
    exact ⟨d, Or.inl hd, hdeq⟩
  · -- N = 6: rhs = 5/2; cosRatio(1/5) > 8/3 > 5/2 > cosRatio(2/5, x)
    have hrhs : rhs = 5 / 2 := by dsimp only [rhs]; norm_num
    have h04_ub : cosRatio (2 / 5) (4 / 5) x < rhs := by
      have hle := monotoneOn_cosRatio (a := 2 / 5) (b := 4 / 5) (by norm_num) (by norm_num)
        (by norm_num) ⟨hx0, hx1⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hx_le3
      have := cosRatio_04_08_pi_div_three_lt_25
      linarith
    have hmem : rhs ∈ Set.Ioo (cosRatio (2 / 5) (4 / 5) x) (cosRatio (1 / 5) (4 / 5) x) :=
      ⟨h04_ub, by linarith⟩
    have hivt := intermediate_value_Ioo' (by norm_num : (1 / 5 : ℝ) ≤ 2 / 5) hcont.continuousOn
    obtain ⟨d, hd, hdeq⟩ := hivt hmem
    exact ⟨d, Or.inl hd, hdeq⟩
  · -- N = 7: rhs = 12/5; split t₂ = 3 vs t₂ ≥ 4
    have hrhs : rhs = 12 / 5 := by dsimp only [rhs]; norm_num
    rcases eq_or_lt_of_le ht2_ge3 with rfl | ht2_ge4
    · -- t₂ = 3: x = π/3, cosRatio(2/5, π/3) > 12/5 > 2 > cosRatio(3/5, π/3)
      have hx3 : x = Real.pi / 3 := by simp [hx_def]
      have hgt : rhs < cosRatio (2 / 5) (4 / 5) x := by
        rw [hrhs, hx3]; exact cosRatio_04_08_pi_div_three_gt_24
      have hmem : rhs ∈ Set.Ioo (cosRatio (3 / 5) (4 / 5) x) (cosRatio (2 / 5) (4 / 5) x) :=
        ⟨by linarith, hgt⟩
      have hivt := intermediate_value_Ioo' (by norm_num : (2 / 5 : ℝ) ≤ 3 / 5) hcont.continuousOn
      obtain ⟨d, hd, hdeq⟩ := hivt hmem
      exact ⟨d, Or.inr hd, hdeq⟩
    · -- t₂ ≥ 4: x ≤ π/4, cosRatio(2/5, x) ≤ cosRatio(2/5, π/4) < 12/5 < 8/3 < cosRatio(1/5, x)
      have hx_le4 : x ≤ Real.pi / 4 := by
        rw [hx_def]
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast ht2_ge4)
      have h04_ub : cosRatio (2 / 5) (4 / 5) x < rhs := by
        have hle := monotoneOn_cosRatio (a := 2 / 5) (b := 4 / 5) (by norm_num) (by norm_num)
          (by norm_num) ⟨hx0, hx1⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hx_le4
        have := cosRatio_04_08_pi_div_four_lt_24
        linarith
      have hmem : rhs ∈ Set.Ioo (cosRatio (2 / 5) (4 / 5) x) (cosRatio (1 / 5) (4 / 5) x) :=
        ⟨h04_ub, by linarith⟩
      have hivt := intermediate_value_Ioo' (by norm_num : (1 / 5 : ℝ) ≤ 2 / 5) hcont.continuousOn
      obtain ⟨d, hd, hdeq⟩ := hivt hmem
      exact ⟨d, Or.inl hd, hdeq⟩
  · -- N ≥ 8: rhs ∈ (2, 7/3], cosRatio(2/5, x) > 7/3 ≥ rhs > 2 > cosRatio(3/5, x)
    have hN2 : (6 : ℝ) ≤ (N : ℝ) - 2 := by
      have : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
      linarith
    have hrhs_gt : 2 < rhs := by
      dsimp only [rhs]
      have : (0 : ℝ) < 1 / ((N : ℝ) - 2) := by positivity
      linarith
    have hrhs_le : rhs ≤ 7 / 3 := by
      dsimp only [rhs]
      have : 1 / ((N : ℝ) - 2) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hN2
      linarith
    have hmem : rhs ∈ Set.Ioo (cosRatio (3 / 5) (4 / 5) x) (cosRatio (2 / 5) (4 / 5) x) :=
      ⟨by linarith, by linarith⟩
    have hivt := intermediate_value_Ioo' (by norm_num : (2 / 5 : ℝ) ≤ 3 / 5) hcont.continuousOn
    obtain ⟨d, hd, hdeq⟩ := hivt hmem
    exact ⟨d, Or.inr hd, hdeq⟩

/-- **Lemma 2 (`thm:inner_exist`), Existence Part**: When `N ≥ 5`, `c = 10`, and `t₂ : ℕ`
satisfies `t₂ ≥ (π / 2) √r` (with `r = ⌊N^(2/3)⌋`), there exist `d, θ₁, θ₂ : ℝ` satisfying
Eqs. (39), (40), (7) (`eq:first`, `eq:second`, `eq:inner_angle1`) with
`(θ₁ + θ₂) / 2 = π - d * (π / t₂)` and `10 * d * π` not an integer multiple of `2π`. -/
theorem exists_inner_angles {N t₂ : ℕ} (hN : 5 ≤ N)
    (ht₂ : Real.pi / 2 * Real.sqrt (rParam N) ≤ (t₂ : ℝ)) :
    ∃ d θ₁ θ₂ : ℝ,
      d ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ k : ℤ, 10 * d * Real.pi ≠ k * (2 * Real.pi)) ∧
      cosRatio d (1 - 2 / (10 : ℝ)) (Real.pi / t₂) = 2 * (1 + 1 / ((N : ℝ) - 2)) ∧
      Real.cos (d * (Real.pi / t₂)) - Real.cos (d * (Real.pi / t₂) + θ₁) =
        (Real.cos (d * (Real.pi / t₂)) - Real.cos (Real.pi / t₂)) /
          innerLambda N (rParam N) 2 ∧
      (θ₁ + θ₂) / 2 = Real.pi - d * (Real.pi / t₂) ∧
      innerCosPhi N (rParam N) 1 θ₁ θ₂ = -Real.cos ((1 - 2 / (10 : ℝ)) * (Real.pi / t₂)) ∧
      innerCosPhi N (rParam N) 2 θ₁ θ₂ = -Real.cos (Real.pi / t₂) := by
  obtain ⟨d, hd_cases, hfirst⟩ := exists_inner_d_in_Ioo hN ht₂
  have hd01 : d ∈ Set.Ioo (0 : ℝ) 1 := by
    rcases hd_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hnot_mult : ∀ k : ℤ, 10 * d * Real.pi ≠ k * (2 * Real.pi) := by
    intro k hk
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h10d : 10 * d = 2 * (k : ℝ) := by
      apply mul_right_cancel₀ hpi
      linarith
    rcases hd_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hk1 : (1 : ℝ) < (k : ℝ) := by linarith
      have hk2 : (k : ℝ) < 2 := by linarith
      have hk1' : (1 : ℤ) < k := by exact_mod_cast hk1
      have hk2' : k < 2 := by exact_mod_cast hk2
      omega
    · have hk1 : (2 : ℝ) < (k : ℝ) := by linarith
      have hk2 : (k : ℝ) < 3 := by linarith
      have hk1' : (2 : ℤ) < k := by exact_mod_cast hk1
      have hk2' : k < 3 := by exact_mod_cast hk2
      omega
  set r : ℕ := rParam N
  have hr2 : 2 ≤ r := two_le_rParam hN
  have hrlt : r + 2 < N := rParam_add_two_lt hN
  have hNr_pos : (0 : ℝ) < (N : ℝ) - r := by
    have : (r : ℝ) + 2 < (N : ℝ) := by exact_mod_cast hrlt
    linarith
  have ht2_ge3 : 3 ≤ t₂ := by
    have hsq2 : (1.41 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hpi3 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hr_le : Real.sqrt 2 ≤ Real.sqrt r := Real.sqrt_le_sqrt (by exact_mod_cast hr2)
    have hgt2 : (2 : ℝ) < (t₂ : ℝ) := by nlinarith
    exact_mod_cast hgt2
  have ht2_pos : (0 : ℝ) < (t₂ : ℝ) := by positivity
  set x : ℝ := Real.pi / (t₂ : ℝ) with hx_def
  have hx0 : 0 < x := div_pos Real.pi_pos ht2_pos
  have hx_le3 : x ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast ht2_ge3)
  have hx1 : x < Real.pi / 2 := lt_of_le_of_lt hx_le3 (by linarith [Real.pi_pos])
  -- Prove 0 < λ₂ and RHS of Eq. (40) lies in [0, 1] ⊆ [cos(dx) - 1, cos(dx) + 1].
  have hlam2_eq : innerLambda N r 2 = 2 * ((N : ℝ) - 1) / (((N : ℝ) - r) * ((r : ℝ) + 1)) := by
    unfold innerLambda; push_cast; ring
  have hlam2_pos : 0 < innerLambda N r 2 := by
    rw [hlam2_eq]
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    positivity
  set rhs2 : ℝ := (Real.cos (d * x) - Real.cos x) / innerLambda N r 2
  have hrhs2_pos : 0 < rhs2 := by
    refine div_pos ?_ hlam2_pos
    have hdx_lt : d * x < x := by nlinarith [hd01.2, hx0]
    have hlt := Real.strictAntiOn_cos
      ⟨by nlinarith [hd01.1, hx0], by nlinarith [hd01.2, hx1, Real.pi_pos]⟩
      ⟨hx0.le, by linarith [hx1, Real.pi_pos]⟩ hdx_lt
    linarith
  have hrhs2_le_one : rhs2 ≤ 1 := by
    dsimp only [rhs2]
    rw [div_le_one hlam2_pos]
    have hcd_le1 : Real.cos (d * x) ≤ 1 := Real.cos_le_one _
    have hN56 : N = 5 ∨ 6 ≤ N := by omega
    rcases hN56 with rfl | hN6
    · -- N = 5: r = 2, λ₂ = 8/9, cos(dx) - cos(x) ≤ 1 - cos(π/3) = 1/2 ≤ 8/9
      have hr5 : r = 2 := rParam_five
      have hlam : innerLambda 5 r 2 = 8 / 9 := by rw [hlam2_eq, hr5]; norm_num
      have hcx_ge : 1 / 2 ≤ Real.cos x := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn ⟨hx0.le, by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hx_le3
      linarith
    · -- N ≥ 6: r^2 > N implies 2 / r < λ₂, and 1 - cos x ≤ x^2 / 2 ≤ 2 / r!
      have hr2_gt : (N : ℝ) < (r : ℝ) ^ 2 := by exact_mod_cast lt_rParam_sq hN6
      have hlam_gt : 2 / (r : ℝ) < innerLambda N r 2 := by
        rw [hlam2_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h1_sub_cos : 1 - Real.cos x ≤ x ^ 2 / 2 := by
        linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
      have hx2_le : x ^ 2 / 2 ≤ 2 / (r : ℝ) := by
        have ht2_sq : (Real.pi / 2) ^ 2 * (r : ℝ) ≤ (t₂ : ℝ) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) ht₂ 2
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)] at hsq
          exact hsq
        rw [hx_def, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  -- Solve Eq. (40): cos(d*x + θ₁) = cos(d*x) - rhs2 ∈ [-1, 1]
  have hcos_dx_pos : 0 < Real.cos (d * x) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hd01.1, Real.pi_pos], by nlinarith [hd01.2]⟩
  have harg_mem : Real.cos (d * x) - rhs2 ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith, by linarith [Real.cos_le_one (d * x)]⟩
  let θ₁ : ℝ := Real.arccos (Real.cos (d * x) - rhs2) - d * x
  let θ₂ : ℝ := 2 * (Real.pi - d * x) - θ₁
  have hsec : Real.cos (d * x) - Real.cos (d * x + θ₁) = rhs2 := by
    have hadd : d * x + θ₁ = Real.arccos (Real.cos (d * x) - rhs2) := by dsimp only [θ₁]; ring
    rw [hadd, Real.cos_arccos harg_mem.1 harg_mem.2]
    ring
  have havg : (θ₁ + θ₂) / 2 = Real.pi - d * x := by dsimp only [θ₂]; ring
  -- Trig identity: 2 * sin(θ₁/2) * sin(θ₂/2) = cos(d*x) - cos(d*x + θ₁)
  have hprod_sin : 2 * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) =
      Real.cos (d * x) - Real.cos (d * x + θ₁) := by
    have hθ2_half : θ₂ / 2 = Real.pi - (d * x + θ₁ / 2) := by dsimp only [θ₂]; ring
    rw [hθ2_half, Real.sin_pi_sub]
    have hsub := Real.cos_sub (d * x + θ₁ / 2) (θ₁ / 2)
    have hadd := Real.cos_add (d * x + θ₁ / 2) (θ₁ / 2)
    have heq1 : (d * x + θ₁ / 2) - θ₁ / 2 = d * x := by ring
    have heq2 : (d * x + θ₁ / 2) + θ₁ / 2 = d * x + θ₁ := by ring
    rw [heq1] at hsub
    rw [heq2] at hadd
    linarith
  have hsin_eq : 2 * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) = rhs2 := by
    rw [hprod_sin, hsec]
  -- Verify Eq. (7) for i = 2 and i = 1!
  have hphi2 : innerCosPhi N r 2 θ₁ θ₂ = -Real.cos x := by
    unfold innerCosPhi
    rw [havg, Real.cos_pi_sub, hsin_eq]
    dsimp only [rhs2]
    rw [div_mul_cancel₀ _ hlam2_pos.ne']
    ring
  have hfirst' : cosRatio d (1 - 2 / (10 : ℝ)) x = 2 * (1 + 1 / ((N : ℝ) - 2)) := by
    convert hfirst using 2; norm_num
  have hphi1 : innerCosPhi N r 1 θ₁ θ₂ = -Real.cos ((1 - 2 / (10 : ℝ)) * x) := by
    have hN2_ne : (N : ℝ) - 2 ≠ 0 := by
      have : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hden_ne : ((N : ℝ) - r) * ((r : ℝ) + 1) ≠ 0 := by positivity
    have hlam1_eq : innerLambda N r 1 = (N : ℝ) / (((N : ℝ) - r) * ((r : ℝ) + 1)) := by
      unfold innerLambda; push_cast; ring
    have hdiff_eq : innerLambda N r 2 - innerLambda N r 1 =
        ((N : ℝ) - 2) / (((N : ℝ) - r) * ((r : ℝ) + 1)) := by
      rw [hlam2_eq, hlam1_eq]; ring
    have hratio : innerLambda N r 2 / (innerLambda N r 2 - innerLambda N r 1) =
        2 * (1 + 1 / ((N : ℝ) - 2)) := by
      rw [hdiff_eq, hlam2_eq, div_div_div_cancel_right₀ hden_ne]
      have h1 : 2 * (1 + 1 / ((N : ℝ) - 2)) = 2 * ((N : ℝ) - 1) / ((N : ℝ) - 2) := by
        field_simp [hN2_ne]; ring
      exact h1.symm
    have hden_cos_ne : Real.cos ((1 - 2 / (10 : ℝ)) * x) - Real.cos x ≠ 0 := by
      have hlt := Real.strictAntiOn_cos ⟨by nlinarith, by nlinarith [Real.pi_pos]⟩
        ⟨hx0.le, by linarith [Real.pi_pos]⟩ (by linarith : (1 - 2 / (10 : ℝ)) * x < x)
      linarith
    have hdiff_lam_ne : innerLambda N r 2 - innerLambda N r 1 ≠ 0 := by
      rw [hdiff_eq]
      have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by
        have : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      positivity
    have hcross : rhs2 * (innerLambda N r 2 - innerLambda N r 1) =
        Real.cos ((1 - 2 / (10 : ℝ)) * x) - Real.cos x := by
      dsimp only [rhs2]
      unfold cosRatio at hfirst'
      rw [← hratio] at hfirst'
      have hmul : (Real.cos (d * x) - Real.cos x) * (innerLambda N r 2 - innerLambda N r 1) =
          innerLambda N r 2 * (Real.cos ((1 - 2 / (10 : ℝ)) * x) - Real.cos x) := by
        have h1 := (div_eq_div_iff hden_cos_ne hdiff_lam_ne).mp hfirst'
        linarith
      rw [div_mul_eq_mul_div, hmul, mul_div_cancel_left₀ _ hlam2_pos.ne']
    unfold innerCosPhi at hphi2 ⊢
    rw [hsin_eq] at hphi2 ⊢
    linarith
  exact ⟨d, θ₁, θ₂, hd01, hnot_mult, hfirst', hsec, havg, hphi1, hphi2⟩

/-! ### Asymptotic limit `d(N) → √7 / 5` (Lemma 2, `thm:inner_exist`) -/

private theorem cos_taylor4_upper (t : ℝ) : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  wlog ht : 0 ≤ t generalizing t
  · have h := this (-t) (by linarith)
    rw [Real.cos_neg, neg_sq, show (-t) ^ 4 = t ^ 4 by ring] at h
    exact h
  have hsin : ∀ s : ℝ, 0 ≤ s → s - s ^ 3 / 6 ≤ Real.sin s := by
    intro s hs
    let g : ℝ → ℝ := fun u ↦ Real.sin u - (u - u ^ 3 / 6)
    have hdg : ∀ u, HasDerivAt g (Real.cos u - (1 - u ^ 2 / 2)) u := fun u ↦ by
      have h1 : HasDerivAt (fun v : ℝ ↦ v - v ^ 3 / 6) (1 - (3 : ℕ) * u ^ (3 - 1) / 6) u :=
        (hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)
      convert (Real.hasDerivAt_sin u).sub h1 using 1
      norm_num; ring
    have hmono : Monotone g := monotone_of_deriv_nonneg (fun u ↦ (hdg u).differentiableAt)
      fun u ↦ by
        rw [(hdg u).deriv]
        linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
    have h0 : g 0 ≤ g s := hmono hs
    simp only [g, Real.sin_zero] at h0
    linarith
  let f : ℝ → ℝ := fun u ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u
  have hdf : ∀ u, HasDerivAt f (Real.sin u - (u - u ^ 3 / 6)) u := fun u ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ 1 - v ^ 2 / 2 + v ^ 4 / 24)
        (0 - (2 : ℕ) * u ^ (2 - 1) / 2 + (4 : ℕ) * u ^ (4 - 1) / 24) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)
    convert h1.sub (Real.hasDerivAt_cos u) using 1
    norm_num; ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hdf u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hdf u).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        rw [(hdf u).deriv]
        have hu0 : 0 ≤ u := by rw [interior_Ici] at hu; exact hu.le
        linarith [hsin u hu0]
  have h0 : f 0 ≤ f t := hmono (le_refl (0 : ℝ)) ht ht
  simp only [f, Real.cos_zero] at h0
  linarith

/-- **Lemma 2 (`thm:inner_exist`), Asymptotic Part**: For any choice of `t₂(N) ≥ (π / 2) √r` and
`d(N) ∈ (0, 1)` solving Eq. (39) (`eq:first`) with `c = 10`, we have `d(N) → √7 / 5` as
`N → ∞`. -/
theorem tendsto_inner_d {t₂ : ℕ → ℕ} {d : ℕ → ℝ}
    (ht₂ : ∀ N, 5 ≤ N → Real.pi / 2 * Real.sqrt (rParam N) ≤ (t₂ N : ℝ))
    (hd_mem : ∀ N, 5 ≤ N → d N ∈ Set.Ioo (0 : ℝ) 1)
    (hfirst : ∀ N, 5 ≤ N →
      cosRatio (d N) (1 - 2 / (10 : ℝ)) (Real.pi / t₂ N) = 2 * (1 + 1 / ((N : ℝ) - 2))) :
    Tendsto d atTop (nhds (Real.sqrt 7 / 5)) := by
  -- Step 1: x_N = π / t₂ N → 0 as N → ∞.
  have hx_tendsto : Tendsto (fun N ↦ Real.pi / (t₂ N : ℝ)) atTop (nhds 0) := by
    have hr_tend : Tendsto (fun N ↦ (rParam N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_rParam_atTop
    have hsq_tend : Tendsto (fun N ↦ Real.sqrt (rParam N)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hr_tend
    have ht2_tend : Tendsto (fun N ↦ (t₂ N : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        (hsq_tend.const_mul_atTop (by positivity : (0 : ℝ) < Real.pi / 2))
      filter_upwards [eventually_ge_atTop 5] with N hN
      exact ht₂ N hN
    exact tendsto_const_nhds.div_atTop ht2_tend
  -- Step 2: 1 - d(N)^2 → 18/25 (= 2 * 9/25), i.e., d(N)^2 → 7/25!
  have hsq_tend : Tendsto (fun N ↦ d N ^ 2) atTop (nhds (7 / 25)) := by
    have hbound : ∀ᶠ N in atTop,
        |((1 - d N ^ 2) / (9 / 25) - 2 * (1 + 1 / ((N : ℝ) - 2)))| ≤
          4 * (Real.pi / (t₂ N : ℝ)) ^ 2 := by
      filter_upwards [eventually_ge_atTop 8,
        hx_tendsto.eventually
          (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with N hN hxb
      have hN5 : 5 ≤ N := by omega
      set x : ℝ := Real.pi / (t₂ N : ℝ)
      have hx_abs : |x| < 1 / 2 := by simpa [Real.dist_eq] using hxb
      have ht2_pos : (0 : ℝ) < (t₂ N : ℝ) := by
        have h1 := ht₂ N hN5
        have hr2 : 2 ≤ rParam N := two_le_rParam hN5
        have hsq_pos : (0 : ℝ) < Real.sqrt (rParam N) :=
          Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < rParam N))
        linarith [mul_pos (by positivity : (0 : ℝ) < Real.pi / 2) hsq_pos]
      have hx0 : 0 < x := div_pos Real.pi_pos ht2_pos
      have hx_lt : x < 1 / 2 := (abs_lt.mp hx_abs).2
      have hd := hd_mem N hN5
      have hhf := hfirst N hN5
      have h45 : (1 - 2 / (10 : ℝ)) = 4 / 5 := by norm_num
      rw [h45] at hhf
      set num : ℝ := Real.cos (d N * x) - Real.cos x
      set den : ℝ := Real.cos ((4 / 5 : ℝ) * x) - Real.cos x
      have hden_pos : 0 < den := by
        have hlt := Real.strictAntiOn_cos ⟨by nlinarith, by linarith [Real.pi_gt_d2]⟩
          ⟨hx0.le, by linarith [Real.pi_gt_d2]⟩ (by linarith : (4 / 5 : ℝ) * x < x)
        linarith
      -- Taylor bounds for num and den:
      have hnum_lb : (1 - d N ^ 2) * x ^ 2 / 2 - x ^ 4 / 24 ≤ num := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := d N * x)
        have h2 := cos_taylor4_upper x
        dsimp only [num]; nlinarith
      have hnum_ub : num ≤ (1 - d N ^ 2) * x ^ 2 / 2 + x ^ 4 / 24 := by
        have h1 := cos_taylor4_upper (d N * x)
        have h2 := Real.one_sub_sq_div_two_le_cos (x := x)
        have hd2 : d N ^ 2 ≤ 1 := by nlinarith [hd.1, hd.2]
        have hd4 : d N ^ 4 ≤ 1 := by nlinarith [sq_nonneg (d N)]
        dsimp only [num]; nlinarith [sq_nonneg (x ^ 2)]
      have hden_lb : (9 / 25 : ℝ) * x ^ 2 / 2 - x ^ 4 / 24 ≤ den := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := (4 / 5 : ℝ) * x)
        have h2 := cos_taylor4_upper x
        dsimp only [den]; nlinarith
      have hden_ub : den ≤ (9 / 25 : ℝ) * x ^ 2 / 2 + x ^ 4 / 24 := by
        have h1 := cos_taylor4_upper ((4 / 5 : ℝ) * x)
        have h2 := Real.one_sub_sq_div_two_le_cos (x := x)
        dsimp only [den]; nlinarith [sq_nonneg (x ^ 2)]
      -- From hhf: num = rhs * den where rhs ∈ (2, 7/3]
      set rhs : ℝ := 2 * (1 + 1 / ((N : ℝ) - 2))
      have hnum_eq : num = rhs * den := by
        dsimp only [cosRatio] at hhf
        exact (div_eq_iff hden_pos.ne').mp hhf
      have hrhs_le : rhs ≤ 7 / 3 := by
        dsimp only [rhs]
        have hN2 : (6 : ℝ) ≤ (N : ℝ) - 2 := by
          have : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        have : 1 / ((N : ℝ) - 2) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hN2
        linarith
      have hrhs_pos : 0 < rhs := by
        dsimp only [rhs]
        have : (0 : ℝ) < (N : ℝ) - 2 := by
          have : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        positivity
      -- Combine: |(1 - d^2) * x^2/2 - rhs * (9/25) * x^2/2| ≤ (1 + rhs) * x^4 / 24
      have hdiff_ub : (1 - d N ^ 2) * (x ^ 2 / 2) - rhs * ((9 / 25 : ℝ) * (x ^ 2 / 2)) ≤
          (1 + rhs) * (x ^ 4 / 24) := by
        nlinarith [hnum_lb, hden_ub, hnum_eq, hrhs_pos]
      have hdiff_lb : -(1 + rhs) * (x ^ 4 / 24) ≤
          (1 - d N ^ 2) * (x ^ 2 / 2) - rhs * ((9 / 25 : ℝ) * (x ^ 2 / 2)) := by
        nlinarith [hnum_ub, hden_lb, hnum_eq, hrhs_pos]
      have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
      have hscale_pos : 0 < (9 / 25 : ℝ) * (x ^ 2 / 2) := by positivity
      rw [abs_le]
      constructor
      · have h1 : -(4 * x ^ 2) * ((9 / 25 : ℝ) * (x ^ 2 / 2)) ≤
            -(1 + rhs) * (x ^ 4 / 24) := by
          nlinarith [hrhs_le, sq_nonneg (x ^ 2)]
        have h2 : (-(4 * x ^ 2)) * ((9 / 25 : ℝ) * (x ^ 2 / 2)) ≤
            ((1 - d N ^ 2) / (9 / 25) - rhs) * ((9 / 25 : ℝ) * (x ^ 2 / 2)) := by
          have heq : ((1 - d N ^ 2) / (9 / 25) - rhs) * ((9 / 25 : ℝ) * (x ^ 2 / 2)) =
              (1 - d N ^ 2) * (x ^ 2 / 2) - rhs * ((9 / 25 : ℝ) * (x ^ 2 / 2)) := by ring
          rw [heq]; linarith
        exact le_of_mul_le_mul_right h2 hscale_pos
      · have h1 : (1 + rhs) * (x ^ 4 / 24) ≤
            (4 * x ^ 2) * ((9 / 25 : ℝ) * (x ^ 2 / 2)) := by
          nlinarith [hrhs_le, sq_nonneg (x ^ 2)]
        have h2 : ((1 - d N ^ 2) / (9 / 25) - rhs) * ((9 / 25 : ℝ) * (x ^ 2 / 2)) ≤
            (4 * x ^ 2) * ((9 / 25 : ℝ) * (x ^ 2 / 2)) := by
          have heq : ((1 - d N ^ 2) / (9 / 25) - rhs) * ((9 / 25 : ℝ) * (x ^ 2 / 2)) =
              (1 - d N ^ 2) * (x ^ 2 / 2) - rhs * ((9 / 25 : ℝ) * (x ^ 2 / 2)) := by ring
          rw [heq]; linarith
        exact le_of_mul_le_mul_right h2 hscale_pos
    have hdiff_zero :
        Tendsto (fun N ↦ (1 - d N ^ 2) / (9 / 25) - 2 * (1 + 1 / ((N : ℝ) - 2)))
          atTop (nhds 0) := by
      refine squeeze_zero_norm' hbound ?_
      have h := (hx_tendsto.pow 2).const_mul 4
      simpa using h
    have hrhs_tend : Tendsto (fun N : ℕ ↦ 2 * (1 + 1 / ((N : ℝ) - 2))) atTop (nhds 2) := by
      have hN2 : Tendsto (fun N : ℕ ↦ (N : ℝ) - 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hinv : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) - 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hN2
      have h := (hinv.const_add 1).const_mul 2
      simpa using h
    have hq_tend : Tendsto (fun N ↦ (1 - d N ^ 2) / (9 / 25)) atTop (nhds 2) := by
      have h := hdiff_zero.add hrhs_tend
      simpa using h
    have h1d2 : Tendsto (fun N ↦ 1 - d N ^ 2) atTop (nhds (18 / 25)) := by
      have h := hq_tend.const_mul (9 / 25)
      convert h using 1
      · ext N; ring
      · norm_num
    have hd2 : Tendsto (fun N ↦ d N ^ 2) atTop (nhds (7 / 25)) := by
      have h := tendsto_const_nhds (x := (1 : ℝ)).sub h1d2
      convert h using 1
      · ext N; ring
      · norm_num
    exact hd2
  -- Step 3: Take √ of d(N)^2 → 7/25, since d(N) > 0 for N ≥ 5.
  have hsqrt := (Real.continuous_sqrt.tendsto (7 / 25)).comp hsq_tend
  have hlim : Real.sqrt (7 / 25) = Real.sqrt 7 / 5 := by
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 25 = 5 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hlim] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with N hN
  exact Real.sqrt_sq (hd_mem N hN).1.le

end Papers.arxiv_2211_05443
