module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import PaperLib.Analysis.SpecialFunctions.CosinePower

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Cosine-Power Beta Bounds, Gamma Parity Ratios, and Cyclic Interval Multiplicity

Analytic and combinatorial bounds for the $L^p(\mathbb{T})$ trigonometric large sieve inequality:

1. **Cosine-power Gamma ratio & strict chord comparison**: expresses
   $\int_{-\pi/2}^{\pi/2} (\cos t)^p\,dt$ via `Real.Gamma (p / 2)` and `Real.Gamma (p / 2 + 1 / 2)`
   for $p \ge 1$, proves the rescaled integral over $[-\pi/(2N), \pi/(2N)]$, establishes the even
   and odd integer Gamma-product identities ($p = 2l$ and $p = 2l + 1$), and proves the strict
   lower bound $\frac{\pi}{p + 1} < \int_{-\pi/2}^{\pi/2} (\cos t)^p\,dt$ via the linear chord
   $1 - \frac{2t}{\pi} < \cos t$ on $(0, \pi / 2)$.
2. **Cyclic spacing and interval multiplicity**: defines the cyclic minimum gap
   `Papers.arxiv_2209_12294.cyclicMinGap` for strictly increasing points in $(-\pi, \pi]$,
   the overlap count `Papers.arxiv_2209_12294.sigmaVal`, and proves that intervals of length
   $\pi / N$ centered at $\delta$-spaced points cover each point of
   $\mathbb{T} = \mathrm{AddCircle}(2\pi)$ at most $\sigma(\delta; N)$ times.

## Main declarations

* `Papers.arxiv_2209_12294.integral_cos_rpow_eq_gamma_ratio`: exact Gamma-ratio evaluation of
  $\int_{-\pi/2}^{\pi/2} (\cos t)^p\,dt$ for $p \ge 1$.
* `Papers.arxiv_2209_12294.integral_cos_mul_rpow_neg_pi_div_two_mul`: scaled cosine-power
  integral on $[-\pi/(2N), \pi/(2N)]$.
* `Papers.arxiv_2209_12294.gamma_ratio_even`, `Papers.arxiv_2209_12294.gamma_ratio_odd`:
  closed-form products for even and odd integer exponents $p = 2l$ and $p = 2l + 1$.
* `Papers.arxiv_2209_12294.pi_div_add_one_lt_integral_cos_rpow`,
  `Papers.arxiv_2209_12294.gamma_ratio_lt_add_one_div_pi`: strict chord bound for all $p \ge 1$.
* `Papers.arxiv_2209_12294.cyclicMinGap`, `Papers.arxiv_2209_12294.sigmaVal`,
  `Papers.arxiv_2209_12294.sum_intervalIntegral_le_sigmaVal_mul_integral`: cyclic spacing gap,
  $\sigma(\delta; N)$, and torus interval-covering multiplicity bound.
-/

public section

namespace Papers.arxiv_2209_12294

open scoped Real
open MeasureTheory Set

/-- Positive period witness `0 < 2π`. -/
local instance instFactTwoPiPosCosine : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Cosine-power Gamma identities and chord comparison -/

/-- For every `1 ≤ p`, the integral of `(Real.cos t) ^ p` over `[-π / 2, π / 2]` equals
`2 * √π * Γ(p / 2 + 1 / 2) / (p * Γ(p / 2))`. -/
theorem integral_cos_rpow_eq_gamma_ratio {p : ℝ} (hp : 1 ≤ p) :
    ∫ t in (-Real.pi / 2)..(Real.pi / 2), Real.cos t ^ p =
      2 * Real.sqrt Real.pi * Real.Gamma (p / 2 + 1 / 2) / (p * Real.Gamma (p / 2)) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_gt : -1 < p := by linarith
  have hp2_pos : 0 < p / 2 := div_pos hp_pos two_pos
  have hp2_ne : p / 2 ≠ 0 := hp2_pos.ne'
  have hGamma_pos : 0 < Real.Gamma (p / 2) := Real.Gamma_pos_of_pos hp2_pos
  rw [Real.integral_cos_rpow_neg_pi_div_two_pi_div_two hp_gt, ProbabilityTheory.beta,
    show (p + 1) / 2 = p / 2 + 1 / 2 by ring,
    show p / 2 + 1 / 2 + 1 / 2 = p / 2 + 1 by ring,
    Real.Gamma_one_half_eq, Real.Gamma_add_one hp2_ne]
  field_simp

/-- Reciprocal form of `integral_cos_rpow_eq_gamma_ratio` matching the constant in the $L^p$
large sieve inequality. -/
theorem inv_integral_cos_rpow_eq_gamma_ratio {p : ℝ} (hp : 1 ≤ p) :
    (∫ t in (-Real.pi / 2)..(Real.pi / 2), Real.cos t ^ p)⁻¹ =
      p / (2 * Real.sqrt Real.pi) * (Real.Gamma (p / 2) / Real.Gamma (p / 2 + 1 / 2)) := by
  rw [integral_cos_rpow_eq_gamma_ratio hp]
  field_simp

/-- Rescaled cosine-power integral on `[-(π / (2 * N)), π / (2 * N)]` for positive integer `N`. -/
theorem integral_cos_mul_rpow_neg_pi_div_two_mul {N : ℕ} (hN : 0 < N) (p : ℝ) :
    ∫ x in (-(Real.pi / (2 * N)))..(Real.pi / (2 * N)), |Real.cos ((N : ℝ) * x)| ^ p =
      (N : ℝ)⁻¹ * ∫ t in (-Real.pi / 2)..(Real.pi / 2), Real.cos t ^ p := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnonneg : ∀ x ∈ Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)),
      0 ≤ Real.cos ((N : ℝ) * x) := by
    intro x hx
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · calc -(Real.pi / 2) = (N : ℝ) * (-(Real.pi / (2 * N))) := by field_simp
        _ ≤ (N : ℝ) * x := mul_le_mul_of_nonneg_left hx.1 hN_pos.le
    · calc (N : ℝ) * x ≤ (N : ℝ) * (Real.pi / (2 * N)) := mul_le_mul_of_nonneg_left hx.2 hN_pos.le
        _ = Real.pi / 2 := by field_simp
  have hcongr : ∫ x in (-(Real.pi / (2 * N)))..(Real.pi / (2 * N)), |Real.cos ((N : ℝ) * x)| ^ p =
      ∫ x in (-(Real.pi / (2 * N)))..(Real.pi / (2 * N)), Real.cos ((N : ℝ) * x) ^ p := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (neg_le_self (by positivity))] at hx
    rw [abs_of_nonneg (hnonneg x hx)]
  rw [hcongr]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (a := -(Real.pi / (2 * N))) (b := Real.pi / (2 * N))
    (fun t : ℝ ↦ Real.cos t ^ p) hN_pos.ne'
  rw [show (N : ℝ) * -(Real.pi / (2 * N)) = -Real.pi / 2 by field_simp,
    show (N : ℝ) * (Real.pi / (2 * N)) = Real.pi / 2 by field_simp, smul_eq_mul] at hcomp
  exact hcomp

private lemma gamma_nat_add_half_eq_prod (l : ℕ) :
    Real.Gamma ((l : ℝ) + 1 / 2) =
      Real.sqrt Real.pi * (∏ m ∈ Finset.Icc 1 l, (2 * (m : ℝ) - 1)) / 2 ^ l := by
  induction l with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_add, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
      Finset.prod_empty, mul_one, pow_zero, div_one]
    exact Real.Gamma_one_half_eq
  | succ l ih =>
    have hne : (l : ℝ) + 1 / 2 ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, add_right_comm, Real.Gamma_add_one hne, ih,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ l + 1)]
    push_cast
    rw [pow_succ]
    field_simp
    ring

/-- Closed form of the Gamma ratio factor when `p = 2 * l` for a positive integer `l`. -/
theorem gamma_ratio_even {l : ℕ} (hl : 0 < l) :
    (2 * (l : ℝ)) / (2 * Real.sqrt Real.pi) *
        (Real.Gamma ((2 * (l : ℝ)) / 2) / Real.Gamma ((2 * (l : ℝ)) / 2 + 1 / 2)) =
      (2 * (l : ℝ)) * (2 ^ (l - 1) * ((l - 1).factorial : ℝ)) /
        (Real.pi * ∏ m ∈ Finset.Icc 1 l, (2 * (m : ℝ) - 1)) := by
  have hdiv : 2 * (l : ℝ) / 2 = (l : ℝ) := by ring
  have hGamma_l : Real.Gamma (l : ℝ) = ((l - 1).factorial : ℝ) := by
    have hl_eq : (l : ℝ) = ((l - 1 : ℕ) : ℝ) + 1 := by
      have := Nat.sub_add_cancel hl
      exact_mod_cast this.symm
    rw [hl_eq, Real.Gamma_nat_eq_factorial]
  have hprod_ne : (∏ m ∈ Finset.Icc 1 l, (2 * (m : ℝ) - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
    linarith
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hdiv, hGamma_l, gamma_nat_add_half_eq_prod]
  have hpow : (2 : ℝ) ^ l = 2 * 2 ^ (l - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ']
  rw [hpow]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  field_simp [hpi_ne, hprod_ne]
  nlinarith [hsq]

/-- Closed form of the Gamma ratio factor when `p = 2 * l + 1` for a nonnegative integer `l`. -/
theorem gamma_ratio_odd (l : ℕ) :
    (2 * (l : ℝ) + 1) / (2 * Real.sqrt Real.pi) *
        (Real.Gamma ((2 * (l : ℝ) + 1) / 2) / Real.Gamma ((2 * (l : ℝ) + 1) / 2 + 1 / 2)) =
      (2 * (l : ℝ) + 1) * (∏ m ∈ Finset.Icc 1 l, (2 * (m : ℝ) - 1)) /
        (2 ^ (l + 1) * (l.factorial : ℝ)) := by
  have h1 : (2 * (l : ℝ) + 1) / 2 = (l : ℝ) + 1 / 2 := by ring
  have h2 : (l : ℝ) + 1 / 2 + 1 / 2 = ((l + 1 : ℕ) : ℝ) := by push_cast; ring
  have hGamma_succ : Real.Gamma ((l + 1 : ℕ) : ℝ) = (l.factorial : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial l
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfac_ne : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [h1, h2, gamma_nat_add_half_eq_prod, hGamma_succ, pow_succ]
  field_simp [hpi_ne, hfac_ne]

private lemma hasDerivAt_one_sub_two_mul_div_pi (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 1 - 2 * y / Real.pi) (-2 / Real.pi) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - (2 / Real.pi) * y) (0 - (2 / Real.pi) * 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (2 / Real.pi))
  convert h1 using 1
  · ext y; ring
  · ring

private lemma one_sub_two_div_pi_mul_lt_cos {t : ℝ} (ht0 : 0 < t) (ht1 : t < Real.pi / 2) :
    1 - 2 * t / Real.pi < Real.cos t := by
  let h : ℝ → ℝ := fun x ↦ Real.cos x - (1 - 2 * x / Real.pi)
  let h' : ℝ → ℝ := fun x ↦ -Real.sin x + 2 / Real.pi
  have hderiv : ∀ x, HasDerivAt h (h' x) x := fun x ↦ by
    convert (Real.hasDerivAt_cos x).sub (hasDerivAt_one_sub_two_mul_div_pi x) using 1
    simp only [h']; ring
  have hanti : StrictAntiOn h' (Set.Icc 0 (Real.pi / 2)) := by
    intro x hx y hy hxy
    have hsin := Real.strictMonoOn_sin
      ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩ ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩ hxy
    simp only [h']
    linarith
  have hcont : Continuous h := by fun_prop
  by_contra! hle
  have hht : h t ≤ 0 := sub_nonpos.mpr hle
  obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope h h' ht0 hcont.continuousOn
    (fun x _ ↦ hderiv x)
  obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope h h' ht1 hcont.continuousOn
    (fun x _ ↦ hderiv x)
  have h0 : h 0 = 0 := by simp [h]
  have hpi2 : h (Real.pi / 2) = 0 := by
    simp only [h, Real.cos_pi_div_two]
    field_simp; ring
  have hc₁_le : h' c₁ ≤ 0 := by
    rw [hc₁_eq, h0, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg hht (sub_nonneg.mpr ht0.le)
  have hc₂_ge : 0 ≤ h' c₂ := by
    rw [hc₂_eq, hpi2, zero_sub]
    exact div_nonneg (neg_nonneg.mpr hht) (sub_pos.mpr ht1).le
  have hc₁_mem : c₁ ∈ Set.Icc 0 (Real.pi / 2) := ⟨hc₁.1.le, hc₁.2.le.trans ht1.le⟩
  have hc₂_mem : c₂ ∈ Set.Icc 0 (Real.pi / 2) := ⟨ht0.le.trans hc₂.1.le, hc₂.2.le⟩
  have hlt := hanti hc₁_mem hc₂_mem (hc₁.2.trans hc₂.1)
  linarith

/-- Strict lower bound `π / (p + 1) < ∫_{-π/2}^{π/2} cos(t)^p dt` for all `1 ≤ p`. -/
theorem pi_div_add_one_lt_integral_cos_rpow {p : ℝ} (hp : 1 ≤ p) :
    Real.pi / (p + 1) < ∫ t in (-Real.pi / 2)..(Real.pi / 2), Real.cos t ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp1_pos : 0 < p + 1 := by linarith
  have hpi2_pos : 0 < Real.pi / 2 := by positivity
  let f : ℝ → ℝ := fun t ↦ (1 - 2 * t / Real.pi) ^ p
  let g : ℝ → ℝ := fun t ↦ Real.cos t ^ p
  have hf_cont : ContinuousOn f (Set.Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ ?_
    right; exact hp_pos.le
  have hg_cont : ContinuousOn g (Set.Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun t _ ↦ ?_
    right; exact hp_pos.le
  have hle : ∀ t ∈ Set.Icc 0 (Real.pi / 2), f t ≤ g t := by
    intro t ht
    have hf_nn : 0 ≤ 1 - 2 * t / Real.pi := by
      have : 2 * t / Real.pi ≤ 1 := by
        rw [div_le_one Real.pi_pos]; linarith [ht.2]
      linarith
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [f, g]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp only [f, g, Real.cos_pi_div_two]
        have : 1 - 2 * (Real.pi / 2) / Real.pi = 0 := by field_simp; ring
        rw [this, Real.zero_rpow hp_pos.ne']
      · exact Real.rpow_le_rpow hf_nn (one_sub_two_div_pi_mul_lt_cos ht0 ht1).le hp_pos.le
  have hlt_pt : f (Real.pi / 4) < g (Real.pi / 4) := by
    have h0 : 0 < Real.pi / 4 := by positivity
    have h1 : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
    have hf_pos : 0 ≤ 1 - 2 * (Real.pi / 4) / Real.pi := by
      have : 2 * (Real.pi / 4) / Real.pi = 1 / 2 := by field_simp; ring
      linarith
    exact Real.rpow_lt_rpow hf_pos (one_sub_two_div_pi_mul_lt_cos h0 h1) hp_pos
  have hint_lt : ∫ t in (0 : ℝ)..(Real.pi / 2), f t <
      ∫ t in (0 : ℝ)..(Real.pi / 2), g t :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hpi2_pos hf_cont hg_cont (fun t ht ↦ hle t (Set.Ioc_subset_Icc_self ht))
      ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, hlt_pt⟩
  have hF_deriv : ∀ t ∈ Set.Icc 0 (Real.pi / 2),
      HasDerivAt (fun x : ℝ ↦ -(Real.pi / (2 * (p + 1))) * (1 - 2 * x / Real.pi) ^ (p + 1))
        (f t) t := by
    intro t _
    have hrpow : HasDerivAt (fun x : ℝ ↦ (1 - 2 * x / Real.pi) ^ (p + 1))
        ((p + 1) * (1 - 2 * t / Real.pi) ^ (p + 1 - 1) * (-2 / Real.pi)) t :=
      (Real.hasDerivAt_rpow_const (Or.inr (by linarith : 1 ≤ p + 1))).comp t
        (hasDerivAt_one_sub_two_mul_div_pi t)
    convert hrpow.const_mul (-(Real.pi / (2 * (p + 1)))) using 1
    simp only [f, add_sub_cancel_right]
    field_simp
  have hval_f : ∫ t in (0 : ℝ)..(Real.pi / 2), f t = Real.pi / (2 * (p + 1)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hF_deriv t (by simpa [Set.uIcc_of_le hpi2_pos.le] using ht))
      (hf_cont.intervalIntegrable_of_Icc hpi2_pos.le)]
    have htop : 1 - 2 * (Real.pi / 2) / Real.pi = 0 := by field_simp; ring
    have hbot : 1 - 2 * (0 : ℝ) / Real.pi = 1 := by ring
    rw [htop, hbot, Real.zero_rpow hp1_pos.ne', Real.one_rpow]
    ring
  rw [Real.integral_cos_rpow_zero_pi_div_two (by linarith : -1 < p), hval_f,
    show Real.pi / (2 * (p + 1)) = 1 / 2 * (Real.pi / (p + 1)) by field_simp] at hint_lt
  have htot := Real.integral_cos_rpow_neg_pi_div_two_pi_div_two (by linarith : -1 < p)
  rw [← htot] at hint_lt
  linarith

/-- Strict inequality `(p / (2 * √π)) * (Γ(p / 2) / Γ(p / 2 + 1 / 2)) < (p + 1) / π`
for all `1 ≤ p`. -/
theorem gamma_ratio_lt_add_one_div_pi {p : ℝ} (hp : 1 ≤ p) :
    p / (2 * Real.sqrt Real.pi) * (Real.Gamma (p / 2) / Real.Gamma (p / 2 + 1 / 2)) <
      (p + 1) / Real.pi := by
  have h1 := pi_div_add_one_lt_integral_cos_rpow hp
  have hpos : 0 < Real.pi / (p + 1) := by positivity
  have hinv := (inv_lt_inv₀ (hpos.trans h1) hpos).mpr h1
  rw [inv_integral_cos_rpow_eq_gamma_ratio hp, inv_div] at hinv
  exact hinv

/-! ### Cyclic spacing, `sigmaVal`, and torus covering multiplicity -/

/-- The cyclic spacing gaps for `r > 1` strictly increasing points `x : Fin r → ℝ` in `(-π, π]`:
`x (j + 1) - x j` for `j < r - 1`, and `2π - (x (r - 1) - x 0)` at `j = r - 1`. -/
noncomputable def cyclicGap (r : ℕ) (hr : 1 < r) (x : Fin r → ℝ) (j : Fin r) : ℝ :=
  if h : j.val + 1 < r then x ⟨j.val + 1, h⟩ - x j
  else 2 * Real.pi - (x ⟨r - 1, by omega⟩ - x ⟨0, by omega⟩)

/-- Definitional formula for `cyclicGap`. -/
theorem cyclicGap_def (r : ℕ) (hr : 1 < r) (x : Fin r → ℝ) (j : Fin r) :
    cyclicGap r hr x j =
      if h : j.val + 1 < r then x ⟨j.val + 1, h⟩ - x j
      else 2 * Real.pi - (x ⟨r - 1, by omega⟩ - x ⟨0, by omega⟩) := by
  rfl

/-- Minimum cyclic spacing `δ` of `r > 1` points `x` in `(-π, π]`. -/
noncomputable def cyclicMinGap {r : ℕ} (x : Fin r → ℝ) (hr : 1 < r) : ℝ :=
  Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (cyclicGap r hr x)

/-- Definitional formula for `cyclicMinGap`. -/
theorem cyclicMinGap_def {r : ℕ} (x : Fin r → ℝ) (hr : 1 < r) :
    cyclicMinGap x hr =
      Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (cyclicGap r hr x) := by
  rfl

/-- Each adjacent difference `x (j + 1) - x j` is at least `cyclicMinGap x hr`. -/
theorem cyclicMinGap_le_sub_succ {r : ℕ} {x : Fin r → ℝ} (hr : 1 < r) {j : ℕ}
    (hj : j + 1 < r) :
    cyclicMinGap x hr ≤ x ⟨j + 1, hj⟩ - x ⟨j, by omega⟩ := by
  have hle := Finset.inf'_le (cyclicGap r hr x) (Finset.mem_univ (⟨j, by omega⟩ : Fin r))
  simpa [cyclicMinGap_def, cyclicGap_def, hj] using hle

/-- The wrap-around gap `2π - (x (r - 1) - x 0)` is at least `cyclicMinGap x hr`. -/
theorem cyclicMinGap_le_wrap {r : ℕ} {x : Fin r → ℝ} (hr : 1 < r) :
    cyclicMinGap x hr ≤ 2 * Real.pi - (x ⟨r - 1, by omega⟩ - x ⟨0, by omega⟩) := by
  have hle := Finset.inf'_le (cyclicGap r hr x) (Finset.mem_univ (⟨r - 1, by omega⟩ : Fin r))
  have hnot : ¬ ((r - 1) + 1 < r) := by omega
  simpa [cyclicMinGap_def, cyclicGap_def, hnot] using hle

/-- The minimum cyclic gap of strictly increasing points in `(-π, π]` is strictly positive. -/
theorem cyclicMinGap_pos {r : ℕ} {x : Fin r → ℝ} (hr : 1 < r) (hx_mono : StrictMono x)
    (hx_mem : ∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi) :
    0 < cyclicMinGap x hr := by
  rw [cyclicMinGap_def]
  refine (Finset.lt_inf'_iff _).2 fun j _ ↦ ?_
  rw [cyclicGap_def]
  split_ifs with hj
  · exact sub_pos.mpr (hx_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
  · have h0 := (hx_mem ⟨0, by omega⟩).1
    have hlast := (hx_mem ⟨r - 1, by omega⟩).2
    linarith

/-- For any two distinct lifts `x i + 2π m` and `x j` on `ℝ`, if `x j < x i + 2π m` then
`x i + 2π m - x j ≥ cyclicMinGap x hr`. -/
private lemma cyclicMinGap_le_shift_sub {r : ℕ} {x : Fin r → ℝ} (hr : 1 < r)
    (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi)
    {i j : Fin r} {m : ℤ} (hlt : x j < x i + 2 * Real.pi * m) :
    cyclicMinGap x hr ≤ x i + 2 * Real.pi * m - x j := by
  have hgap_pos : 0 < cyclicMinGap x hr := cyclicMinGap_pos hr hx_mono hx_mem
  have hj_lo : -Real.pi < x j := (hx_mem j).1
  have hi_hi : x i ≤ Real.pi := (hx_mem i).2
  have hm_ge : 0 ≤ m := by
    by_contra! hm
    have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    have hpi : 2 * Real.pi * m ≤ -2 * Real.pi := by nlinarith [Real.pi_pos]
    linarith
  rcases eq_or_lt_of_le hm_ge with rfl | hm_pos
  · simp only [Int.cast_zero, mul_zero, add_zero] at hlt ⊢
    have hji : j < i := hx_mono.lt_iff_lt.mp hlt
    have hstep : ∀ b : ℕ, (hb : b < r) → ∀ a : ℕ, (ha : a < b) →
        cyclicMinGap x hr ≤ x ⟨b, hb⟩ - x ⟨a, by omega⟩ := by
      intro b
      induction b with
      | zero => intro _ a ha; omega
      | succ b ih =>
        intro hb a ha
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl | ha'
        · exact cyclicMinGap_le_sub_succ hr hb
        · have h1 := ih (by omega) a ha'
          have h2 := @cyclicMinGap_le_sub_succ r x hr b hb
          linarith
    exact hstep i.val i.isLt j.val hji
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hm_pos
    have h2pi : 2 * Real.pi ≤ 2 * Real.pi * m := by nlinarith [Real.pi_pos]
    have hwrap := cyclicMinGap_le_wrap (x := x) hr
    have hi0 : x ⟨0, by omega⟩ ≤ x i := hx_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hjl : x j ≤ x ⟨r - 1, by omega⟩ :=
      hx_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))
    linarith

/-- The multiplicity function `σ(δ; N)` defined as `π / (N * δ)` when `π / (N * δ) ∈ ℤ`, and
`1 + ⌊π / (N * δ)⌋` otherwise. -/
noncomputable def sigmaVal (δ : ℝ) (N : ℕ) : ℝ :=
  by classical
  exact if ∃ k : ℤ, Real.pi / ((N : ℝ) * δ) = k then Real.pi / ((N : ℝ) * δ)
  else 1 + Int.floor (Real.pi / ((N : ℝ) * δ))

/-- Definitional formula for `sigmaVal`. -/
theorem sigmaVal_def (δ : ℝ) (N : ℕ) :
    sigmaVal δ N =
      by classical
      exact if ∃ k : ℤ, Real.pi / ((N : ℝ) * δ) = k then Real.pi / ((N : ℝ) * δ)
      else 1 + Int.floor (Real.pi / ((N : ℝ) * δ)) := by
  rfl

/-- For `0 < δ` and `0 < N`, `sigmaVal δ N` equals the ceiling `⌈π / (N * δ)⌉₊ : ℝ`. -/
theorem sigmaVal_eq_natCeil {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 0 < N) :
    sigmaVal δ N = (Nat.ceil (Real.pi / ((N : ℝ) * δ)) : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set t : ℝ := Real.pi / ((N : ℝ) * δ)
  have ht_pos : 0 < t := by positivity
  rw [sigmaVal_def]
  split_ifs with hk
  · obtain ⟨k, hk⟩ := hk
    have hk_pos : 0 < k := by
      have : ((0 : ℤ) : ℝ) < (k : ℝ) := by simpa only [Int.cast_zero] using hk ▸ ht_pos
      exact Int.cast_lt.mp this
    lift k to ℕ using hk_pos.le
    dsimp only [t]
    rw [hk, Int.cast_natCast, Nat.ceil_natCast]
  · have hfloor_nn : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht_pos.le
    lift Int.floor t to ℕ using hfloor_nn with n hn
    have hlt : (n : ℝ) < t := by
      have hle := Int.floor_le t
      rw [← hn, Int.cast_natCast] at hle
      refine lt_of_le_of_ne hle fun h ↦ hk ⟨n, by simpa using h.symm⟩
    have hle : t ≤ (n : ℝ) + 1 := by
      have := Int.lt_floor_add_one t
      rw [← hn, Int.cast_natCast] at this
      exact this.le
    have hceil : Nat.ceil t = n + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]
      exact ⟨by push_cast; exact hlt, by push_cast; exact hle⟩
    rw [hceil, ← hn, Int.cast_natCast]
    push_cast; ring

/-- When `π / (N * δ) ∉ ℤ`, `sigmaVal δ N < 1 + π / (N * δ)`. -/
theorem sigmaVal_lt_one_add {δ : ℝ} {N : ℕ}
    (hnot : ¬ ∃ k : ℤ, Real.pi / ((N : ℝ) * δ) = k) :
    sigmaVal δ N < 1 + Real.pi / ((N : ℝ) * δ) := by
  classical
  simp only [sigmaVal_def, hnot, ↓reduceIte]
  have hle : (Int.floor (Real.pi / ((N : ℝ) * δ)) : ℝ) ≤ Real.pi / ((N : ℝ) * δ) :=
    Int.floor_le _
  have hne : (Int.floor (Real.pi / ((N : ℝ) * δ)) : ℝ) ≠ Real.pi / ((N : ℝ) * δ) := fun h ↦
    hnot ⟨_, h.symm⟩
  linarith [lt_of_le_of_ne hle hne]

private lemma card_separated_in_Ico {r : ℕ} {x : Fin r → ℝ} (hr : 1 < r)
    (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi)
    {N : ℕ} (hN : 0 < N) (y : ℝ) :
    by classical
    exact (Finset.univ.filter fun j : Fin r ↦
      (y : AddCircle (2 * Real.pi)) ∈
        ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
          Set.Ioc (x j - Real.pi / (2 * N)) (x j + Real.pi / (2 * N))).card ≤
      Nat.ceil (Real.pi / ((N : ℝ) * cyclicMinGap x hr)) := by
  classical
  set δ : ℝ := cyclicMinGap x hr
  have hδ : 0 < δ := cyclicMinGap_pos hr hx_mono hx_mem
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let S := Finset.univ.filter fun j : Fin r ↦
    (y : AddCircle (2 * Real.pi)) ∈
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Ioc (x j - Real.pi / (2 * N)) (x j + Real.pi / (2 * N))
  rcases S.eq_empty_or_nonempty with hS | hS
  · change S.card ≤ _
    rw [hS]; simp
  have hex_lift : ∀ j ∈ S, ∃ m : ℤ,
      x j + 2 * Real.pi * m ∈ Set.Ico (y - Real.pi / (2 * N)) (y + Real.pi / (2 * N)) := by
    intro j hj
    have hmem := (Finset.mem_filter.mp hj).2
    rcases hmem with ⟨u, hu, hu_eq⟩
    obtain ⟨m, hm⟩ := QuotientAddGroup.eq.mp hu_eq
    have huy : m • (2 * Real.pi) = -u + y := hm
    have hum : 2 * Real.pi * m = y - u := by
      rw [mul_comm, ← zsmul_eq_mul, huy, neg_add_eq_sub]
    refine ⟨m, ?_⟩
    have heq : x j + 2 * Real.pi * m = y + (x j - u) := by linarith
    rw [heq]
    constructor <;> linarith [hu.1, hu.2]
  choose mOf hmOf using hex_lift
  let z : Fin r → ℝ := fun j ↦ if hj : j ∈ S then x j + 2 * Real.pi * mOf j hj else 0
  have hz_inj : Set.InjOn z (S : Set (Fin r)) := by
    intro j₁ hj₁ j₂ hj₂ hz_eq
    have hj₁' : j₁ ∈ S := hj₁
    have hj₂' : j₂ ∈ S := hj₂
    simp only [z, hj₁', hj₂', ↓reduceDIte] at hz_eq
    have hcoe : (x j₁ : AddCircle (2 * Real.pi)) = (x j₂ : AddCircle (2 * Real.pi)) := by
      have h1 : ((x j₁ + 2 * Real.pi * mOf j₁ hj₁' : ℝ) : AddCircle (2 * Real.pi)) =
          (x j₁ : AddCircle (2 * Real.pi)) := by
        rw [AddCircle.coe_add, mul_comm (2 * Real.pi) _, ← zsmul_eq_mul, AddCircle.coe_zsmul,
          AddCircle.coe_period, smul_zero, add_zero]
      have h2 : ((x j₂ + 2 * Real.pi * mOf j₂ hj₂' : ℝ) : AddCircle (2 * Real.pi)) =
          (x j₂ : AddCircle (2 * Real.pi)) := by
        rw [AddCircle.coe_add, mul_comm (2 * Real.pi) _, ← zsmul_eq_mul, AddCircle.coe_zsmul,
          AddCircle.coe_period, smul_zero, add_zero]
      rw [← h1, ← h2, hz_eq]
    have hx_mem' : ∀ k, x k ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := fun k ↦
      ⟨(hx_mem k).1, by linarith [(hx_mem k).2]⟩
    have hIoc := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hx_mem' j₁) (hx_mem' j₂)).mp hcoe
    exact hx_mono.injective hIoc
  let Z := S.image z
  have hZ_card : Z.card = S.card := Finset.card_image_of_injOn hz_inj
  have hZ_ne : Z.Nonempty := hS.image z
  have hz_mem_Ico : ∀ w ∈ Z, w ∈ Set.Ico (y - Real.pi / (2 * N)) (y + Real.pi / (2 * N)) := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    simpa only [z, hj, ↓reduceDIte] using hmOf j hj
  have hz_sep : ∀ w₁ ∈ Z, ∀ w₂ ∈ Z, w₁ < w₂ → δ ≤ w₂ - w₁ := by
    intro w₁ hw₁ w₂ hw₂ hlt
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hw₂
    simp only [z, hj₁, hj₂, ↓reduceDIte] at hlt ⊢
    have hlt' : x j₁ < x j₂ + 2 * Real.pi * (mOf j₂ hj₂ - mOf j₁ hj₁ : ℤ) := by
      push_cast; linarith
    have hgap := cyclicMinGap_le_shift_sub hr hx_mono hx_mem hlt'
    push_cast at hgap
    linarith
  let L := Z.sort (· ≤ ·)
  have hL_len : L.length = Z.card := Z.length_sort (· ≤ ·)
  have hL_nodup : L.Nodup := Z.sort_nodup (· ≤ ·)
  have hL_le : L.Pairwise (· ≤ ·) := Z.pairwise_sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hL_le ⊢
    intro i j hi hj hij
    have hle := hL_le i j hi hj hij
    have hinj := List.nodup_iff_injective_getElem.mp hL_nodup
    have hne : L[i] ≠ L[j] := fun h ↦
      hij.ne (congrArg Fin.val (@hinj ⟨i, hi⟩ ⟨j, hj⟩ h))
    exact lt_of_le_of_ne hle hne
  have hL_mem : ∀ k (hk : k < L.length), L[k] ∈ Z := fun k hk ↦
    (Z.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
  have h_gap_sum : ∀ k (hk : k < L.length), (k : ℝ) * δ ≤ L[k] - L[0] := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < L.length := by omega
      have hstep : δ ≤ L[k + 1] - L[k] :=
        hz_sep _ (hL_mem k hk') _ (hL_mem (k + 1) hk)
          ((List.pairwise_iff_getElem.mp hL_sorted) k (k + 1) hk' hk (Nat.lt_succ_self k))
      have hprev := ih hk'
      push_cast; linarith
  have hZ_len_pos : 0 < L.length := by rw [hL_len]; exact Finset.card_pos.mpr hZ_ne
  have hlast_lt : ((Z.card - 1 : ℕ) : ℝ) * δ < Real.pi / N := by
    have h1 := h_gap_sum (L.length - 1) (by omega)
    have hmem0 := hz_mem_Ico L[0] (hL_mem 0 hZ_len_pos)
    have hmemN := hz_mem_Ico L[L.length - 1] (hL_mem (L.length - 1) (by omega))
    have hdiff : L[L.length - 1] - L[0] < Real.pi / N := by
      have h2pi : Real.pi / (2 * (N : ℝ)) + Real.pi / (2 * (N : ℝ)) = Real.pi / N := by ring
      linarith [hmem0.1, hmemN.2]
    have hlen_sub : ((L.length - 1 : ℕ) : ℝ) = ((Z.card - 1 : ℕ) : ℝ) := by rw [hL_len]
    rw [hlen_sub] at h1
    linarith
  have hcard_lt : ((S.card - 1 : ℕ) : ℝ) < Real.pi / ((N : ℝ) * δ) := by
    rw [← hZ_card, lt_div_iff₀ (mul_pos hN_pos hδ)]
    calc ((Z.card - 1 : ℕ) : ℝ) * ((N : ℝ) * δ)
        = (N : ℝ) * (((Z.card - 1 : ℕ) : ℝ) * δ) := by ring
      _ < (N : ℝ) * (Real.pi / N) := mul_lt_mul_of_pos_left hlast_lt hN_pos
      _ = Real.pi := by field_simp
  have hceil_gt : S.card - 1 < Nat.ceil (Real.pi / ((N : ℝ) * δ)) := Nat.lt_ceil.mpr hcard_lt
  change S.card ≤ Nat.ceil (Real.pi / ((N : ℝ) * δ))
  omega

/-- Circle interval-covering multiplicity bound: for `r > 1` strictly increasing points
`x : Fin r → ℝ` in `(-π, π]` with cyclic gap `δ = cyclicMinGap x hr`, and any nonnegative
continuous periodic function `F : AddCircle (2π) → ℝ`,
`∑ j : Fin r, ∫ y in (x j - π/(2N))..(x j + π/(2N)), F y ≤ σ(δ; N) * ∫ t, F t`. -/
theorem sum_intervalIntegral_le_sigmaVal_mul_integral {N : ℕ} (hN : 0 < N) {r : ℕ} (hr : 1 < r)
    {x : Fin r → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioc (-Real.pi) Real.pi)
    {δ : ℝ} (hδ : cyclicMinGap x hr = δ) {F : AddCircle (2 * Real.pi) → ℝ}
    (hF_cont : Continuous F) (hF_nn : ∀ t, 0 ≤ F t) :
    ∑ j : Fin r,
        ∫ y in (x j - Real.pi / (2 * N))..(x j + Real.pi / (2 * N)),
          F (y : AddCircle (2 * Real.pi)) ≤
      sigmaVal δ N * ∫ t : AddCircle (2 * Real.pi), F t := by
  classical
  have hδ_pos : 0 < δ := hδ ▸ cyclicMinGap_pos hr hx_mono hx_mem
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hhalf_nn : (0 : ℝ) ≤ Real.pi / (2 * N) := by positivity
  have hhalf_le : Real.pi / (2 * N) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, show (1 : ℝ) ≤ N from Nat.one_le_cast.mpr hN]
  let I : Fin r → Set ℝ := fun j ↦
    Set.Ioc (x j - Real.pi / (2 * N)) (x j + Real.pi / (2 * N))
  let A : Fin r → Set (AddCircle (2 * Real.pi)) := fun j ↦
    ((↑) : ℝ → AddCircle (2 * Real.pi)) '' I j
  have hsub : ∀ j, I j ⊆ Set.Ioc (x j - Real.pi) (x j - Real.pi + 2 * Real.pi) := fun j ↦
    Set.Ioc_subset_Ioc (by linarith) (by linarith)
  have hA_eq_pre : ∀ j, A j =
      (AddCircle.measurableEquivIoc (2 * Real.pi) (x j - Real.pi)) ⁻¹'
        (Subtype.val ⁻¹' I j) := fun j ↦ by
    ext t
    simp only [A, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change (AddCircle.equivIoc (2 * Real.pi) (x j - Real.pi) (y : AddCircle (2 * Real.pi)) :
          ℝ) ∈ I j
      rw [AddCircle.equivIoc_coe_eq (hsub j hy)]
      exact hy
    · intro ht
      refine ⟨(AddCircle.equivIoc (2 * Real.pi) (x j - Real.pi) t : ℝ), ht, ?_⟩
      exact AddCircle.coe_equivIoc
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦ by
    rw [hA_eq_pre j]
    exact (AddCircle.measurableEquivIoc (2 * Real.pi) (x j - Real.pi)).measurable
      (measurable_subtype_coe measurableSet_Ioc)
  have h_each : ∀ j : Fin r,
      ∫ y in (x j - Real.pi / (2 * N))..(x j + Real.pi / (2 * N)),
          F (y : AddCircle (2 * Real.pi)) =
        ∫ t : AddCircle (2 * Real.pi), (A j).indicator F t := by
    intro j
    have hle : x j - Real.pi / (2 * N) ≤ x j + Real.pi / (2 * N) := by linarith
    have h_lhs : ∫ y in I j, F (y : AddCircle (2 * Real.pi)) =
        ∫ y : ℝ, (I j).indicator (fun z ↦ F (z : AddCircle (2 * Real.pi))) y :=
      (MeasureTheory.integral_indicator measurableSet_Ioc).symm
    have h_rhs : ∫ y in Set.Ioc (x j - Real.pi) (x j - Real.pi + 2 * Real.pi),
          (A j).indicator F (y : AddCircle (2 * Real.pi)) =
        ∫ y : ℝ, (Set.Ioc (x j - Real.pi) (x j - Real.pi + 2 * Real.pi)).indicator
          (fun z ↦ (A j).indicator F (z : AddCircle (2 * Real.pi))) y :=
      (MeasureTheory.integral_indicator measurableSet_Ioc).symm
    rw [intervalIntegral.integral_of_le hle,
      ← AddCircle.integral_preimage (2 * Real.pi) (x j - Real.pi) ((A j).indicator F)]
    change (∫ y in I j, F (y : AddCircle (2 * Real.pi))) = _
    rw [h_lhs, h_rhs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hyI : y ∈ I j
    · have hyP := hsub j hyI
      rw [Set.indicator_of_mem hyI, Set.indicator_of_mem hyP,
        Set.indicator_of_mem (s := A j) ⟨y, hyI, rfl⟩]
    · rw [Set.indicator_of_notMem hyI]
      by_cases hyP : y ∈ Set.Ioc (x j - Real.pi) (x j - Real.pi + 2 * Real.pi)
      · have hnot : (y : AddCircle (2 * Real.pi)) ∉ A j := by
          rintro ⟨z, hz, hzy⟩
          have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hsub j hz) hyP).mp hzy
          exact hyI (heq ▸ hz)
        rw [Set.indicator_of_mem hyP, Set.indicator_of_notMem (s := A j) hnot]
      · rw [Set.indicator_of_notMem hyP]
  have hF_int : Integrable F (volume : Measure (AddCircle (2 * Real.pi))) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA_int : ∀ j : Fin r, Integrable ((A j).indicator F)
      (volume : Measure (AddCircle (2 * Real.pi))) := fun j ↦ hF_int.indicator (hA_meas j)
  have hsum_eq : ∑ j : Fin r,
        ∫ y in (x j - Real.pi / (2 * N))..(x j + Real.pi / (2 * N)),
          F (y : AddCircle (2 * Real.pi)) =
      ∫ t : AddCircle (2 * Real.pi), ∑ j : Fin r, (A j).indicator F t := by
    simp_rw [h_each]
    exact (integral_finsetSum Finset.univ fun j _ ↦ hA_int j).symm
  rw [hsum_eq, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono
    (integrable_finsetSum Finset.univ fun j _ ↦ hA_int j)
    (hF_int.const_mul (sigmaVal δ N)) fun t ↦ ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hcount : ∑ j : Fin r, (A j).indicator F (y : AddCircle (2 * Real.pi)) =
      ((Finset.univ.filter fun j : Fin r ↦
        (y : AddCircle (2 * Real.pi)) ∈ A j).card : ℝ) * F (y : AddCircle (2 * Real.pi)) := by
    simp_rw [Set.indicator_apply]
    rw [← Finset.sum_filter (p := fun j ↦ (y : AddCircle (2 * Real.pi)) ∈ A j)
      (f := fun _ ↦ F (y : AddCircle (2 * Real.pi)))]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hcount]
  refine mul_le_mul_of_nonneg_right ?_ (hF_nn _)
  have hcard := card_separated_in_Ico hr hx_mono hx_mem hN y
  have hceil_eq : (Nat.ceil (Real.pi / ((N : ℝ) * cyclicMinGap x hr)) : ℝ) = sigmaVal δ N := by
    rw [hδ, sigmaVal_eq_natCeil hδ_pos hN]
  exact (Nat.cast_le.mpr hcard).trans_eq hceil_eq

end Papers.arxiv_2209_12294
