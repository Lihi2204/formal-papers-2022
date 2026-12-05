module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Onorati, Brunero Liseo, "A Random
   Number Generator for the Kolmogorov Distribution", arXiv:2208.13598 (v1),
   https://arxiv.org/abs/2208.13598. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.RejectionSampling
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2208_13598.LawAndMixture

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Gamma Proposal Admissibility and Acceptance-Rejection Exactness (Props. 5–6)

Formalizes Section 3.2 (`\label{subsec3.2}`) and the Appendix of Onorati & Liseo
(`arXiv:2208.13598v1`): ratio identities Eqs. (8)–(9), Propositions 5–6 (uniform convergence,
exact argmax/peaks, tail limits, and proof-step discrepancy disproofs/repairs), and Gamma
proposal admissibility
and acceptance-rejection exactness for `kolmogorovMeasure` (`α > 0, β > 0`).

## Main declarations

* Eqs. (8)–(9): `kolmogorovPDF₁_div_gammaPDFReal`, `kolmogorovPDF₂_div_gammaPDFReal`.
* Prop. 5 / 3.2.1: `gammaUpperDom`, `gammaUpperDom_def`, `isMaxOn_gammaUpperDom_ge`,
  `isMaxOn_gammaUpperDom_lt`, `prop5_tendstoUniformlyOn_gammaUpperTerm`,
  `tendsto_kolmogorovPDF_div_gammaPDFReal_atTop`, `gammaUpperTerm_abs_succ_lt`,
  `gammaUpperTerm_abs_2_1_lt_1_1`, `not_gammaUpperTerm_abs_lt_succ`.
* Prop. 6 / 3.2.2: `gammaLowerDom`, `gammaLowerDom_def`, `gammaLowerTerm_le_gammaLowerDom`,
  `abs_gammaLowerTerm_le_gammaLowerDom`, `isMaxOn_gammaLowerDom`, `gammaLowerDom_at_peak`,
  `prop6_tendstoUniformlyOn_gammaLowerTerm`, `tendsto_kolmogorovPDF_div_gammaPDFReal_nhdsGT`,
  `gammaLowerTerm_abs_gt_paper_bound`, `gammaLowerTerm_abs_gt_paper_bound_at_four`,
  `not_abs_gammaLowerTerm_le_gammaLowerDom`.
* Admissibility & exactness: `gammaWeight`, `gammaWeight_def`, `gammaWeight_of_pos`,
  `gammaWeight_of_nonpos`, `gammaWeight_nonneg`, `measurable_gammaWeight`,
  `continuousOn_gammaWeight_Ioi`, `exists_isRejectionEnvelope_gamma`, `isAERejectionEnvelope_gamma`,
  `rejectionAcceptProb_gamma_eq`, `rejectionAcceptedLaw_gamma_eq_kolmogorovMeasure`.

## Source correspondence

* `main.tex`: §1.1 (138–153), §3 (296–299), §3.2 (499–543),
  Appendix (600–727).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2208_13598

private lemma rpow_div_sq {x : ℝ} (hx : 0 < x) {p q : ℝ} (hpq : p - 2 = q) :
    x ^ p / x ^ 2 = x ^ q := by
  rw [div_eq_mul_inv, ← Real.rpow_natCast x 2, ← Real.rpow_neg hx.le, ← Real.rpow_add hx, ← hpq]
  rfl

/-! ### 1. Series Ratio Identities for the Gamma Proposal (Eqs. (8)–(9)) -/

/-- **Eq. (8) integrand (`main.tex:506`)**: for `α > 0`, `β > 0`, and `x > 0`,
`kolmogorovPDF₁ x / gammaPDFReal α β x` equals
`(8 * Γ(α) / β^α) * ∑' k, gammaUpperTerm α β (k + 1) x`. -/
theorem kolmogorovPDF₁_div_gammaPDFReal {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    kolmogorovPDF₁ x / gammaPDFReal α β x =
      (8 * Real.Gamma α / β ^ α) * ∑' k : ℕ, gammaUpperTerm α β (k + 1) x := by
  rw [kolmogorovPDF₁_of_pos hx, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
  let S : ℝ := ∑' k : ℕ,
    (-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)
  have hfac : (8 * x * S) / (β ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(β * x))) =
      (8 * Real.Gamma α / β ^ α) * ((x / (x ^ (α - 1) * Real.exp (-(β * x)))) * S) := by
    field_simp [(Real.Gamma_pos_of_pos hα).ne', (Real.rpow_pos_of_pos hβ α).ne',
      (Real.rpow_pos_of_pos hx (α - 1)).ne', Real.exp_ne_zero (-(β * x))]
  rw [show (∑' k : ℕ, _) = S from rfl, hfac, ← tsum_mul_left]
  refine congrArg _ (tsum_congr fun k ↦ ?_)
  rw [gammaUpperTerm_def, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hxp : x / x ^ (α - 1) = x ^ (2 - α) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hx.le]; nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [show (x / (x ^ (α - 1) * Real.exp (-(β * x)))) *
      ((-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)) =
      (-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * (x / x ^ (α - 1)) *
        (Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2) * (Real.exp (-(β * x)))⁻¹) by ring,
    hxp, ← Real.exp_neg, neg_neg, ← Real.exp_add]

/-- **Eq. (9) integrand (`main.tex:509`)**: for `α > 0`, `β > 0`, and `x > 0`,
`kolmogorovPDF₂ x / gammaPDFReal α β x` equals
`(√(2 * π) * Γ(α) / β^α) * ∑' k, gammaLowerTerm α β (k + 1) x`. -/
theorem kolmogorovPDF₂_div_gammaPDFReal {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    kolmogorovPDF₂ x / gammaPDFReal α β x =
      (√(2 * Real.pi) * Real.Gamma α / β ^ α) * ∑' k : ℕ, gammaLowerTerm α β (k + 1) x := by
  rw [kolmogorovPDF₂_of_pos hx, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
  let S : ℝ := ∑' k : ℕ,
    ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
      Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2))
  have hfac : (√(2 * Real.pi) / x ^ 2 * S) /
        (β ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(β * x))) =
      (√(2 * Real.pi) * Real.Gamma α / β ^ α) *
        ((x ^ 2 * x ^ (α - 1) * Real.exp (-(β * x)))⁻¹ * S) := by
    field_simp [(Real.Gamma_pos_of_pos hα).ne', (Real.rpow_pos_of_pos hβ α).ne',
      (Real.rpow_pos_of_pos hx (α - 1)).ne', Real.exp_ne_zero (-(β * x)), hx.ne']
  rw [show (∑' k : ℕ, _) = S from rfl, hfac, ← tsum_mul_left]
  refine congrArg _ (tsum_congr fun k ↦ ?_)
  rw [gammaLowerTerm_def, Nat.cast_add, Nat.cast_one,
    show 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 by ring]
  have hxp : (x ^ 2 * x ^ (α - 1))⁻¹ = x ^ (-α - 1) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx, ← Real.rpow_neg hx.le]; congr 1; ring
  rw [show (x ^ 2 * x ^ (α - 1) * Real.exp (-(β * x)))⁻¹ *
      (((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2))) =
      ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) * (x ^ 2 * x ^ (α - 1))⁻¹ *
        (Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) *
          (Real.exp (-(β * x)))⁻¹) by ring,
    hxp, ← Real.exp_neg, neg_neg, ← Real.exp_add]

/-! ### 2. Proposition 5 / Prop. 3.2.1: Uniform Convergence on `[x₀, ∞)` and Upper-Tail Limit -/

/-- Dominating majorant `b_k(x)` from Proposition 3.2.1 (`main.tex:636-642`). -/
noncomputable def gammaUpperDom (α β x₀ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if 2 ≤ α then x₀ ^ (2 - α) * (k : ℝ) ^ 2 * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2 + β * x)
  else (k : ℝ) ^ 2 * x ^ (2 - α) * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2 + β * x)

/-- Definitional unfolding of `gammaUpperDom`. -/
theorem gammaUpperDom_def (α β x₀ : ℝ) (k : ℕ) (x : ℝ) :
    gammaUpperDom α β x₀ k x =
      if 2 ≤ α then x₀ ^ (2 - α) * (k : ℝ) ^ 2 * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2 + β * x)
      else (k : ℝ) ^ 2 * x ^ (2 - α) * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2 + β * x) := by
  rw [gammaUpperDom]

private lemma abs_gammaUpperTerm_eq (α β : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |gammaUpperTerm α β k x| =
      (k : ℝ) ^ 2 * x ^ (2 - α) * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2 + β * x) := by
  rw [gammaUpperTerm_def, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg hx _),
    abs_of_nonneg (Real.exp_pos _).le]

private lemma abs_gammaUpperTerm_le_gammaUpperDom (α β : ℝ) {x₀ x : ℝ} (hx₀ : 0 < x₀)
    (hx : x₀ ≤ x) (n : ℕ) : |gammaUpperTerm α β (n + 1) x| ≤ gammaUpperDom α β x₀ (n + 1) x := by
  rw [abs_gammaUpperTerm_eq α β (n + 1) (hx₀.le.trans hx), gammaUpperDom_def]
  split_ifs with hα
  · have hpow := Real.rpow_le_rpow_of_nonpos hx₀ hx (by linarith : 2 - α ≤ 0)
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg ((n + 1 : ℕ) : ℝ)]) (Real.exp_pos _).le
  · exact le_rfl

/-- Exact argmax of `gammaUpperDom α β x₀ (n + 1)` on `[x₀, ∞)` when `2 ≤ α` (`main.tex:654-660`).
-/
theorem isMaxOn_gammaUpperDom_ge {α : ℝ} (hα : 2 ≤ α) (β : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (n : ℕ) :
    IsMaxOn (gammaUpperDom α β x₀ (n + 1)) (Ici x₀)
      (max x₀ (β / (4 * ((n : ℝ) + 1) ^ 2))) := by
  intro x hx
  change gammaUpperDom α β x₀ (n + 1) x ≤
    gammaUpperDom α β x₀ (n + 1) (max x₀ (β / (4 * ((n : ℝ) + 1) ^ 2)))
  rw [gammaUpperDom_def, ite_eq_left hα, gammaUpperDom_def, ite_eq_left hα]; push_cast
  let c : ℝ := ((n : ℝ) + 1) ^ 2
  have hc : 0 < c := by positivity
  let p : ℝ := β / (4 * c)
  have hexp : ∀ y : ℝ, -2 * c * y ^ 2 + β * y = -2 * c * (y - p) ^ 2 + β ^ 2 / (8 * c) :=
    fun y ↦ by dsimp only [p]; field_simp [hc.ne']; ring
  have hsq : (max x₀ p - p) ^ 2 ≤ (x - p) ^ 2 := by
    rcases le_or_gt x₀ p with hle | hgt
    · rw [max_eq_right hle, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [max_eq_left hgt.le]; have hx' : x₀ ≤ x := hx; exact sq_le_sq' (by linarith) (by linarith)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  change -2 * c * x ^ 2 + β * x ≤ -2 * c * (max x₀ p) ^ 2 + β * max x₀ p
  rw [hexp x, hexp (max x₀ p)]; nlinarith

private lemma hasDerivAt_rpow_mul_exp_quad {d c : ℝ} (β : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ t ^ d * Real.exp (-2 * c * t ^ 2 + β * t))
      (y ^ (d - 1) * (d + β * y - 4 * c * y ^ 2) * Real.exp (-2 * c * y ^ 2 + β * y)) y := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ d) (d * y ^ (d - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  have h1 : HasDerivAt (fun t : ℝ ↦ -2 * c * t ^ 2) (-4 * c * y) y := by
    convert (hasDerivAt_pow 2 y).const_mul (-2 * c) using 1; ring
  have harg := h1.fun_add (by simpa using (hasDerivAt_id y).const_mul β)
  convert hp.mul harg.exp using 1
  have hyd : y ^ d = y ^ (d - 1) * y := by
    conv_lhs => rw [show d = (d - 1) + 1 by ring, Real.rpow_add hy, Real.rpow_one]
  rw [hyd]; ring

/-- Argmax of `gammaUpperDom α β x₀ (n + 1)` on `[x₀, ∞)` for `α < 2` (`main.tex:662-669`). -/
theorem isMaxOn_gammaUpperDom_lt {α : ℝ} (hα : α < 2) (β : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (n : ℕ) :
    IsMaxOn (gammaUpperDom α β x₀ (n + 1)) (Ici x₀)
      (max x₀ ((β + √(β ^ 2 + 16 * ((n : ℝ) + 1) ^ 2 * (2 - α))) /
        (8 * ((n : ℝ) + 1) ^ 2))) := by
  let c : ℝ := ((n : ℝ) + 1) ^ 2; let d : ℝ := 2 - α; let Δ : ℝ := β ^ 2 + 16 * c * d
  let r : ℝ := (β + √Δ) / (8 * c)
  have hc : 0 < c := by positivity
  have hd : 0 < d := sub_pos.mpr hα
  have hsqΔ : β ^ 2 < Δ := by dsimp only [Δ]; nlinarith
  have hΔ_pos : 0 < Δ := (sq_nonneg β).trans_lt hsqΔ
  have hβ_lt : |β| < √Δ := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg β) hsqΔ
  have hr_pos : 0 < r := div_pos (by linarith [neg_abs_le β]) (by positivity)
  have hid : ∀ y : ℝ, 16 * c * (d + β * y - 4 * c * y ^ 2) = Δ - (8 * c * y - β) ^ 2 :=
    fun y ↦ by dsimp only [Δ]; ring
  have hdiff : ∀ {y : ℝ}, 0 < y →
      HasDerivAt (fun t : ℝ ↦ t ^ d * Real.exp (-2 * c * t ^ 2 + β * t)) _ y :=
    fun hy ↦ hasDerivAt_rpow_mul_exp_quad β hy
  have hf_mono :
      MonotoneOn (fun y : ℝ ↦ y ^ d * Real.exp (-2 * c * y ^ 2 + β * y)) (Ioc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 r)
      (continuousOn_of_forall_continuousAt fun y hy ↦ (hdiff hy.1).continuousAt)
      (fun y hy ↦ (hdiff (interior_subset hy).1).differentiableAt.differentiableWithinAt)
      fun y hy ↦ ?_
    rw [interior_Ioc] at hy; rw [(hdiff hy.1).deriv]
    have hlo : -√Δ ≤ 8 * c * y - β := by
      linarith [le_abs_self β, mul_pos (by positivity : 0 < 8 * c) hy.1]
    have hhi : 8 * c * y - β ≤ √Δ := by
      have := (le_div_iff₀ (by positivity : 0 < 8 * c)).mp hy.2.le; linarith
    have hsq : (8 * c * y - β) ^ 2 ≤ Δ := by
      simpa [Real.sq_sqrt hΔ_pos.le] using sq_le_sq' hlo hhi
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hy.1.le _)
      (nonneg_of_mul_nonneg_right (by linarith [hid y] :
        0 ≤ 16 * c * (d + β * y - 4 * c * y ^ 2)) (by positivity))) (Real.exp_pos _).le
  have hf_anti :
      AntitoneOn (fun y : ℝ ↦ y ^ d * Real.exp (-2 * c * y ^ 2 + β * y)) (Ici r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici r)
      (continuousOn_of_forall_continuousAt fun y hy ↦ (hdiff (hr_pos.trans_le hy)).continuousAt)
      (fun y hy ↦
        (hdiff (hr_pos.trans_le (interior_subset hy))).differentiableAt.differentiableWithinAt)
      fun y hy ↦ ?_
    rw [interior_Ici] at hy; have hy_pos : 0 < y := hr_pos.trans hy; rw [(hdiff hy_pos).deriv]
    have hhi : √Δ ≤ 8 * c * y - β := by
      have := (div_le_iff₀ (by positivity : 0 < 8 * c)).mp hy.le; linarith
    have hsq : Δ ≤ (8 * c * y - β) ^ 2 := by
      simpa [Real.sq_sqrt hΔ_pos.le] using sq_le_sq' (by linarith [Real.sqrt_nonneg Δ]) hhi
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (Real.rpow_nonneg hy_pos.le _) (nonpos_of_mul_nonpos_right (by linarith [hid y] :
        16 * c * (d + β * y - 4 * c * y ^ 2) ≤ 0) (by positivity))) (Real.exp_pos _).le
  intro x hx
  change gammaUpperDom α β x₀ (n + 1) x ≤ gammaUpperDom α β x₀ (n + 1) (max x₀ r)
  rw [gammaUpperDom_def, ite_eq_right (not_le.mpr hα), gammaUpperDom_def,
    ite_eq_right (not_le.mpr hα)]; push_cast
  have hf_le : x ^ d * Real.exp (-2 * c * x ^ 2 + β * x) ≤
      (max x₀ r) ^ d * Real.exp (-2 * c * (max x₀ r) ^ 2 + β * max x₀ r) := by
    rcases le_or_gt x₀ r with hle | hgt
    · rw [max_eq_right hle]; rcases le_or_gt x r with hxr | hrx
      · exact hf_mono ⟨hx₀.trans_le hx, hxr⟩ ⟨hr_pos, le_rfl⟩ hxr
      · exact hf_anti le_rfl hrx.le hrx.le
    · rw [max_eq_left hgt.le]; exact hf_anti hgt.le (hgt.le.trans hx) hx
  simpa [c, d, mul_assoc] using mul_le_mul_of_nonneg_left hf_le hc.le

/-- **Proposition 5 / 3.2.1 (`\label{prop5}`, `main.tex:513-520`)**: for all `α, β : ℝ` and
`x₀ > 0`, `∑_{k=1}^∞ gammaUpperTerm α β k x` converges uniformly on `[x₀, ∞)`. -/
theorem prop5_tendstoUniformlyOn_gammaUpperTerm (α β : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    TendstoUniformlyOn (fun n x ↦ ∑ k ∈ Finset.range n, gammaUpperTerm α β (k + 1) x)
      (fun x ↦ ∑' k : ℕ, gammaUpperTerm α β (k + 1) x) atTop (Ici x₀) := by
  let B : ℕ → ℝ := fun n ↦
    if 2 ≤ α then gammaUpperDom α β x₀ (n + 1) (max x₀ (β / (4 * ((n : ℝ) + 1) ^ 2)))
    else gammaUpperDom α β x₀ (n + 1)
      (max x₀ ((β + √(β ^ 2 + 16 * ((n : ℝ) + 1) ^ 2 * (2 - α))) / (8 * ((n : ℝ) + 1) ^ 2)))
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have hsum := (summable_pow_mul_exp_neg_sq 2 (c := 2 * x₀ ^ 2) (by positivity)).mul_left
      (x₀ ^ (2 - α) * Real.exp (β * x₀))
    let K : ℝ := max (max 0 β / (4 * x₀)) ((2 * |β| + 4 * √(max (2 - α) 0)) / (8 * x₀))
    obtain ⟨M, hM⟩ := exists_nat_gt K
    refine hsum.tendsto_atTop_zero.congr' ?_
    filter_upwards [eventually_ge_atTop M] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hn_sq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hMn : K < (n : ℝ) + 1 :=
      lt_of_lt_of_le hM (by linarith [show (M : ℝ) ≤ n from Nat.cast_le.mpr hn])
    have hB_eq : B n = gammaUpperDom α β x₀ (n + 1) x₀ := by
      dsimp only [B]; split_ifs with hα
      · have h1 : max 0 β < ((n : ℝ) + 1) * (4 * x₀) :=
          (div_lt_iff₀ (by positivity)).mp (lt_of_le_of_lt (le_max_left _ _) hMn)
        rw [max_eq_left ((div_le_iff₀ (by positivity)).mpr (by nlinarith [le_max_right (0 : ℝ) β]))]
      · have hα_lt : α < 2 := not_le.mp hα
        have h2 : 2 * |β| + 4 * √(2 - α) < ((n : ℝ) + 1) * (8 * x₀) := by
          refine (div_lt_iff₀ (by positivity)).mp ?_
          rw [← max_eq_left (sub_nonneg.mpr hα_lt.le)]; exact lt_of_le_of_lt (le_max_right _ _) hMn
        have hsqrt : √(β ^ 2 + 16 * ((n : ℝ) + 1) ^ 2 * (2 - α)) ≤
            |β| + 4 * ((n : ℝ) + 1) * √(2 - α) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have h2α : (√(2 - α)) ^ 2 = 2 - α := Real.sq_sqrt (sub_nonneg.mpr hα_lt.le)
          nlinarith [sq_abs β, show 0 ≤ 8 * |β| * ((n : ℝ) + 1) * √(2 - α) by positivity]
        have hnum : β + √(β ^ 2 + 16 * ((n : ℝ) + 1) ^ 2 * (2 - α)) ≤
            x₀ * (8 * ((n : ℝ) + 1) ^ 2) := by
          have h3 : 2 * |β| ≤ 2 * |β| * ((n : ℝ) + 1) := by nlinarith [abs_nonneg β]
          nlinarith [le_abs_self β, show (0 : ℝ) < 8 * x₀ by positivity]
        rw [max_eq_left ((div_le_iff₀ (by positivity)).mpr hnum)]
    rw [hB_eq, gammaUpperDom_def]
    split_ifs <;> (push_cast; rw [show -2 * ((n : ℝ) + 1) ^ 2 * x₀ ^ 2 + β * x₀ =
      -(2 * x₀ ^ 2) * ((n : ℝ) + 1) ^ 2 + β * x₀ by ring, Real.exp_add]; ring)
  obtain ⟨N, hN⟩ := alternating_leibniz_tail_bound (c := fun x ↦ x ^ (2 - α) * Real.exp (β * x))
    hx₀ (fun x hx ↦ mul_nonneg (Real.rpow_nonneg (hx₀.le.trans hx) _) (Real.exp_pos _).le)
  refine tendstoUniformlyOn_of_tail_bound hB_lim ?_
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  have hx0 : 0 ≤ x := hx₀.le.trans hx
  have hterm : ∀ k : ℕ, gammaUpperTerm α β (k + 1) x = (-1 : ℝ) ^ k *
      ((x ^ (2 - α) * Real.exp (β * x)) * ((k : ℝ) + 1) ^ 2 *
        Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)) := fun k ↦ by
    rw [gammaUpperTerm_def, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      show -2 * ((k : ℝ) + 1) ^ 2 * x ^ 2 + β * x =
        β * x + -2 * ((k : ℝ) + 1) ^ 2 * x ^ 2 by ring, Real.exp_add]; ring
  simp_rw [hterm]; rw [abs_sub_comm]
  refine (hN n hn x hx).trans ?_
  rw [show (x ^ (2 - α) * Real.exp (β * x)) * ((n : ℝ) + 1) ^ 2 *
      Real.exp (-2 * ((n : ℝ) + 1) ^ 2 * x ^ 2) = |gammaUpperTerm α β (n + 1) x| by
    rw [hterm n, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity)]]
  refine (abs_gammaUpperTerm_le_gammaUpperDom α β hx₀ hx n).trans ?_
  dsimp only [B]; split_ifs with hα
  · exact isMaxOn_gammaUpperDom_ge hα β hx₀ n hx
  · exact isMaxOn_gammaUpperDom_lt (not_le.mp hα) β hx₀ n hx

/-- **Eq. (8) limit (`main.tex:506, 524-526`)**: for `α > 0` and `β > 0`,
`kolmogorovPDF x / gammaPDFReal α β x → 0` as `x → +∞`. -/
theorem tendsto_kolmogorovPDF_div_gammaPDFReal_atTop {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun x : ℝ ↦ kolmogorovPDF x / gammaPDFReal α β x) atTop (𝓝 0) := by
  have htsum : Tendsto (fun x : ℝ ↦ ∑' k : ℕ, gammaUpperTerm α β (k + 1) x) atTop (𝓝 0) := by
    refine tendsto_tsum_of_tendstoUniformlyOn_Ici
      (prop5_tendstoUniformlyOn_gammaUpperTerm α β zero_lt_one) fun k ↦ ?_
    simpa only [mul_zero] using ((tendsto_rpow_mul_exp_neg_sq_add_mul_atTop (2 - α) β
      (c := 2 * ((k : ℝ) + 1) ^ 2) (by positivity)).const_mul
        ((-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2)).congr fun x ↦ by
      rw [gammaUpperTerm_def, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        show -(2 * ((k : ℝ) + 1) ^ 2) * x ^ 2 + β * x =
          -2 * ((k : ℝ) + 1) ^ 2 * x ^ 2 + β * x by ring]; ring
  have hmul : Tendsto (fun x : ℝ ↦ (8 * Real.Gamma α / β ^ α) *
      ∑' k : ℕ, gammaUpperTerm α β (k + 1) x) atTop (𝓝 0) := by
    simpa only [mul_zero] using htsum.const_mul (8 * Real.Gamma α / β ^ α)
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [kolmogorovPDF_def, kolmogorovPDF₁_div_gammaPDFReal hα hβ hx]

/-- **Sharp repair of `main.tex:620`**: for `x > 0` and `k ≥ 1 / (x √2)`,
`|gammaUpperTerm α β (k + 1) x| < |gammaUpperTerm α β k x|`. -/
theorem gammaUpperTerm_abs_succ_lt (α β : ℝ) {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : 1 / (x * √2) ≤ (k : ℝ)) : |gammaUpperTerm α β (k + 1) x| < |gammaUpperTerm α β k x| := by
  rw [abs_gammaUpperTerm_eq α β (k + 1) hx.le, abs_gammaUpperTerm_eq α β k hx.le]
  have hanti := strictAntiOn_sq_mul_exp_neg_sq hx hk (by linarith : 1 / (x * √2) ≤ (k : ℝ) + 1)
    (by linarith : (k : ℝ) < (k : ℝ) + 1)
  push_cast
  simpa only [Real.exp_add, mul_assoc, mul_left_comm] using mul_lt_mul_of_pos_right hanti
    (mul_pos (Real.rpow_pos_of_pos hx (2 - α)) (Real.exp_pos (β * x)))

/-- Concrete counterexample witness for `main.tex:620`: at `α = β = x = k = 1`, `1 > 1 / (1 * √2)`
holds while `|gammaUpperTerm 1 1 2 1| < |gammaUpperTerm 1 1 1 1|`. -/
theorem gammaUpperTerm_abs_2_1_lt_1_1 :
    1 / ((1 : ℝ) * √2) < ((1 : ℕ) : ℝ) ∧ |gammaUpperTerm 1 1 2 1| < |gammaUpperTerm 1 1 1 1| := by
  have hgt : 1 / ((1 : ℝ) * √2) < ((1 : ℕ) : ℝ) := by
    rw [one_mul, Nat.cast_one, div_lt_one (Real.sqrt_pos.mpr two_pos), Real.lt_sqrt zero_le_one]
    norm_num
  exact ⟨hgt, gammaUpperTerm_abs_succ_lt 1 1 zero_lt_one hgt.le⟩

/-- **Proposition 5 / 3.2.1 proof erratum (`main.tex:620`)**: refutes the printed claim
`a_k(x) < a_{k+1}(x)` for `k > 1 / (x √2)` under `α > 0, β > 0, x > 0`. -/
theorem not_gammaUpperTerm_abs_lt_succ :
    ¬ ∀ α β x : ℝ, 0 < α → 0 < β → 0 < x → ∀ k : ℕ, 1 / (x * √2) < (k : ℝ) →
      |gammaUpperTerm α β k x| < |gammaUpperTerm α β (k + 1) x| := by
  intro h; obtain ⟨hgt, hlt⟩ := gammaUpperTerm_abs_2_1_lt_1_1
  exact not_lt_of_gt hlt (h 1 1 1 zero_lt_one zero_lt_one zero_lt_one 1 hgt)

/-! ### 3. Proposition 6 / Prop. 3.2.2: Uniform Convergence on `(0, x₀]` and Lower-Tail Limit -/

/-- Dominating majorant `a_k(x)` from the Appendix proof of Proposition 3.2.2 (`main.tex:693`). -/
noncomputable def gammaLowerDom (α β x₀ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2 / 4 * x ^ (-α - 3) *
    Real.exp (-((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2) + β * x₀)

/-- Definitional unfolding of `gammaLowerDom`. -/
theorem gammaLowerDom_def (α β x₀ : ℝ) (k : ℕ) (x : ℝ) :
    gammaLowerDom α β x₀ k x =
      (2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2 / 4 * x ^ (-α - 3) *
        Real.exp (-((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2) + β * x₀) := by
  rw [gammaLowerDom]

/-- Pointwise upper bound `gammaLowerTerm α β (k + 1) x ≤ gammaLowerDom α β x₀ (k + 1) x` on
`(0, x₀]` for `0 ≤ β`. Note that this holds even when `gammaLowerTerm` is negative. -/
theorem gammaLowerTerm_le_gammaLowerDom (α : ℝ) {β x₀ x : ℝ} (hβ : 0 ≤ β) (hx : x ∈ Ioc 0 x₀)
    (k : ℕ) : gammaLowerTerm α β (k + 1) x ≤ gammaLowerDom α β x₀ (k + 1) x := by
  have hx_pos : 0 < x := hx.1
  rw [gammaLowerTerm_def, gammaLowerDom_def, Nat.cast_add, Nat.cast_one,
    show 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 by ring]
  have hle : ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) * x ^ (-α - 1) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2) + β * x) ≤
      ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2)) * x ^ (-α - 1) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2) + β * x₀) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx_pos.le _))
      (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (Real.exp_pos _).le (by positivity)
  refine hle.trans_eq ?_
  rw [← rpow_div_sq hx_pos (by ring : (-α - 1) - 2 = -α - 3)]; ring

/-- **Sharp magnitude bound missing in `main.tex:697`**: when `0 ≤ β`, `x ∈ (0, x₀]`, and
`2 * x₀ ≤ (2 * k + 1) * π`, `|gammaLowerTerm α β (k + 1) x| ≤ gammaLowerDom α β x₀ (k + 1) x`.
-/
theorem abs_gammaLowerTerm_le_gammaLowerDom (α : ℝ) {β x₀ x : ℝ} (hβ : 0 ≤ β) (hx : x ∈ Ioc 0 x₀)
    {k : ℕ} (hk : 2 * x₀ ≤ (2 * (k : ℝ) + 1) * Real.pi) :
    |gammaLowerTerm α β (k + 1) x| ≤ gammaLowerDom α β x₀ (k + 1) x := by
  have hx_pos : 0 < x := hx.1
  have h2x : 2 * x ≤ (2 * (k : ℝ) + 1) * Real.pi := (by linarith [hx.2] : 2 * x ≤ 2 * x₀).trans hk
  have hfac : 0 ≤ (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1 := by
    rw [sub_nonneg, one_le_div (by positivity)]; nlinarith [sq_le_sq' (by linarith) h2x]
  have hnn : 0 ≤ gammaLowerTerm α β (k + 1) x := by
    rw [gammaLowerTerm_def, Nat.cast_add, Nat.cast_one,
      show 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 by ring]
    exact mul_nonneg (mul_nonneg hfac (Real.rpow_nonneg hx_pos.le _)) (Real.exp_pos _).le
  rw [abs_of_nonneg hnn]
  exact gammaLowerTerm_le_gammaLowerDom α hβ hx k

private lemma hasDerivAt_rpow_neg_mul_exp_inv_sq (m c : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ t ^ (-m) * Real.exp (-c / (8 * t ^ 2)))
      (y ^ (-m - 3) * (c / 4 - m * y ^ 2) * Real.exp (-c / (8 * y ^ 2))) y := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ (-m)) ((-m) * y ^ (-m - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  have harg : HasDerivAt (fun t : ℝ ↦ -c / (8 * t ^ 2)) (c / (4 * y ^ 3)) y := by
    have hpow := hasDerivAt_zpow (-2) y (Or.inl hy.ne')
    rw [← show (fun t : ℝ ↦ (-c / 8) * t ^ (-2 : ℤ)) = fun t ↦ -c / (8 * t ^ 2) by
      ext t; rw [zpow_neg, show (t ^ (2 : ℤ))⁻¹ = (t ^ 2)⁻¹ by norm_cast]; ring]
    convert hpow.const_mul (-c / 8) using 1
    rw [show (-2 : ℤ) - 1 = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast]
    push_cast; field_simp [hy.ne']; ring
  convert hp.mul harg.exp using 1
  have hy2 : y ^ (-m - 1) = y ^ (-m - 3) * y ^ 2 := by
    rw [← rpow_div_sq hy (by ring : (-m - 1) - 2 = -m - 3)]; field_simp [hy.ne']
  have hy3 : y ^ (-m) / y ^ 3 = y ^ (-m - 3) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast y 3, ← Real.rpow_neg hy.le, ← Real.rpow_add hy]; rfl
  rw [hy2, ← hy3]; ring

/-- Exact argmax of `gammaLowerDom α β x₀ (k + 1)` on `(0, x₀]` for `-3 < α` (`main.tex:705-710`).
-/
theorem isMaxOn_gammaLowerDom {α : ℝ} (hα : -3 < α) (β : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (k : ℕ) :
    IsMaxOn (gammaLowerDom α β x₀ (k + 1)) (Ioc 0 x₀)
      (min x₀ ((2 * (k : ℝ) + 1) * Real.pi / (2 * √(α + 3)))) := by
  let m : ℝ := α + 3; let c : ℝ := (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2
  let xp : ℝ := (2 * (k : ℝ) + 1) * Real.pi / (2 * √m)
  have hm : 0 < m := by linarith
  have hc : 0 < c := by positivity
  have hxp : 0 < xp := by positivity
  have hxp_sq : xp ^ 2 = c / (4 * m) := by
    dsimp only [xp, c]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hm.le]; ring
  have hdiff : ∀ {y : ℝ}, 0 < y →
      HasDerivAt (fun t : ℝ ↦ t ^ (-m) * Real.exp (-c / (8 * t ^ 2))) _ y :=
    fun hy ↦ hasDerivAt_rpow_neg_mul_exp_inv_sq m c hy
  have hf_mono : MonotoneOn (fun y : ℝ ↦ y ^ (-m) * Real.exp (-c / (8 * y ^ 2))) (Ioc 0 xp) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 xp)
      (continuousOn_of_forall_continuousAt fun y hy ↦ (hdiff hy.1).continuousAt)
      (fun y hy ↦ (hdiff (interior_subset hy).1).differentiableAt.differentiableWithinAt)
      fun y hy ↦ ?_
    rw [interior_Ioc] at hy; rw [(hdiff hy.1).deriv]
    have hsq : y ^ 2 ≤ c / (4 * m) := hxp_sq ▸ sq_le_sq' (by linarith [hy.1]) hy.2.le
    have hfac : 0 ≤ c / 4 - m * y ^ 2 := by
      have := (le_div_iff₀' (by positivity : 0 < 4 * m)).mp hsq; linarith
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hy.1.le _) hfac) (Real.exp_pos _).le
  have hf_anti : AntitoneOn (fun y : ℝ ↦ y ^ (-m) * Real.exp (-c / (8 * y ^ 2))) (Ici xp) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici xp)
      (continuousOn_of_forall_continuousAt fun y hy ↦ (hdiff (hxp.trans_le hy)).continuousAt)
      (fun y hy ↦
        (hdiff (hxp.trans_le (interior_subset hy))).differentiableAt.differentiableWithinAt)
      fun y hy ↦ ?_
    rw [interior_Ici] at hy; have hy_pos : 0 < y := hxp.trans hy; rw [(hdiff hy_pos).deriv]
    have hsq : c / (4 * m) ≤ y ^ 2 := hxp_sq ▸ sq_le_sq' (by linarith) hy.le
    have hfac : c / 4 - m * y ^ 2 ≤ 0 := by
      have := (div_le_iff₀' (by positivity : 0 < 4 * m)).mp hsq; linarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hy_pos.le _) hfac) (Real.exp_pos _).le
  have hdom_eq : ∀ y : ℝ, gammaLowerDom α β x₀ (k + 1) y =
      (c / 4 * Real.exp (β * x₀)) * (y ^ (-m) * Real.exp (-c / (8 * y ^ 2))) := fun y ↦ by
    rw [gammaLowerDom_def, Nat.cast_add, Nat.cast_one,
      show 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 by ring, Real.exp_add]
    dsimp only [c, m]; rw [show y ^ (-α - 3) = y ^ (-(α + 3)) by congr 1; ring]; ring
  intro x hx
  change gammaLowerDom α β x₀ (k + 1) x ≤ gammaLowerDom α β x₀ (k + 1) (min x₀ xp)
  rw [hdom_eq x, hdom_eq (min x₀ xp)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_or_gt xp x₀ with hle | hgt
  · rw [min_eq_right hle]; rcases le_or_gt x xp with hxxp | hxpx
    · exact hf_mono ⟨hx.1, hxxp⟩ ⟨hxp, le_rfl⟩ hxxp
    · exact hf_anti le_rfl hxpx.le hxpx.le
  · rw [min_eq_left hgt.le]; exact hf_mono ⟨hx.1, hx.2.trans hgt.le⟩ ⟨hx₀, hgt.le⟩ hx.2

/-- Exact peak value of `gammaLowerDom α β x₀ (k + 1)` at `((2 * k + 1) * π) / (2 * √(α + 3))`
(`main.tex:713`). -/
theorem gammaLowerDom_at_peak {α : ℝ} (hα : -3 < α) (β x₀ : ℝ) (k : ℕ) :
    gammaLowerDom α β x₀ (k + 1) ((2 * (k : ℝ) + 1) * Real.pi / (2 * √(α + 3))) =
      (2 * (k : ℝ) + 1) ^ (-α - 1) * Real.pi ^ (-α - 1) /
        (2 ^ (-α - 1) * (α + 3) ^ (-(α + 3) / 2)) * Real.exp (-(α + 3) / 2 + β * x₀) := by
  have hm : 0 < α + 3 := by linarith
  have hk_pos : 0 < 2 * (k : ℝ) + 1 := by positivity
  let xp : ℝ := (2 * (k : ℝ) + 1) * Real.pi / (2 * √(α + 3))
  rw [gammaLowerDom_def, Nat.cast_add, Nat.cast_one,
    show 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 by ring]
  have hexp : -((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * xp ^ 2) + β * x₀ =
      -(α + 3) / 2 + β * x₀ := by
    dsimp only [xp]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hm.le]
    field_simp [hk_pos.ne', Real.pi_pos.ne']; ring
  have hpow_xp : xp ^ (-α - 3) = ((2 * (k : ℝ) + 1) ^ (-α - 3) * Real.pi ^ (-α - 3)) /
      (2 ^ (-α - 3) * (α + 3) ^ (-(α + 3) / 2)) := by
    dsimp only [xp]
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hk_pos.le Real.pi_pos.le,
      Real.mul_rpow zero_le_two (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hm.le,
      show (1 / 2 : ℝ) * (-α - 3) = -(α + 3) / 2 by ring]
  have hpow : ∀ {a : ℝ}, 0 < a → a ^ (2 : ℕ) * a ^ (-α - 3) = a ^ (-α - 1) := fun {a} ha ↦ by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha]; congr 1; ring
  rw [hexp, hpow_xp,
    show (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 4 *
        ((2 * (k : ℝ) + 1) ^ (-α - 3) * Real.pi ^ (-α - 3) /
          (2 ^ (-α - 3) * (α + 3) ^ (-(α + 3) / 2))) * Real.exp (-(α + 3) / 2 + β * x₀) =
      ((2 * (k : ℝ) + 1) ^ (2 : ℕ) * (2 * (k : ℝ) + 1) ^ (-α - 3)) *
        (Real.pi ^ (2 : ℕ) * Real.pi ^ (-α - 3)) /
        ((2 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (-α - 3) * (α + 3) ^ (-(α + 3) / 2)) *
        Real.exp (-(α + 3) / 2 + β * x₀) by norm_num; ring,
    hpow hk_pos, hpow Real.pi_pos, hpow two_pos]

private lemma abs_gammaLowerTerm_mono_beta (α : ℝ) {β β' x : ℝ} (hβ : β ≤ β') (hx : 0 ≤ x)
    (k : ℕ) : |gammaLowerTerm α β k x| ≤ |gammaLowerTerm α β' k x| := by
  simp only [gammaLowerTerm_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

/-- **Proposition 6 / 3.2.2 (`\label{prop6}`, `main.tex:528-534`)**: for all `α, β : ℝ` and
`x₀ > 0`, `∑_{k=1}^∞ gammaLowerTerm α β k x` converges uniformly on `(0, x₀]`. -/
theorem prop6_tendstoUniformlyOn_gammaLowerTerm (α β : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    TendstoUniformlyOn (fun n x ↦ ∑ k ∈ Finset.range n, gammaLowerTerm α β (k + 1) x)
      (fun x ↦ ∑' k : ℕ, gammaLowerTerm α β (k + 1) x) atTop (Ioc 0 x₀) := by
  let β' : ℝ := max β 0; let u : ℕ → ℝ := fun k ↦ gammaLowerDom α β' x₀ (k + 1) x₀
  have hβ' : 0 ≤ β' := le_max_right β 0
  have hu : Summable u := by
    have hbase := (summable_odd_pow_mul_exp_neg_sq 2 (c := Real.pi ^ 2 / (8 * x₀ ^ 2))
      (by positivity)).mul_left (Real.pi ^ 2 / 4 * x₀ ^ (-α - 3) * Real.exp (β' * x₀))
    refine hbase.congr fun k ↦ ?_
    dsimp only [u]; rw [gammaLowerDom_def, Nat.cast_add, Nat.cast_one,
      show 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 by ring, Real.exp_add]; ring_nf
  refine tendstoUniformlyOn_tsum_nat_eventually hu ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (max (x₀ / Real.pi) (x₀ * √(max (α + 3) 0) / Real.pi))
  filter_upwards [eventually_ge_atTop K] with k hk x hx
  have hk_gt : max (x₀ / Real.pi) (x₀ * √(max (α + 3) 0) / Real.pi) < k :=
    lt_of_lt_of_le hK (Nat.cast_le.mpr hk)
  have hk_ge_pi : 2 * x₀ ≤ (2 * (k : ℝ) + 1) * Real.pi := by
    have h1 : x₀ < (k : ℝ) * Real.pi :=
      (div_lt_iff₀ Real.pi_pos).mp (lt_of_le_of_lt (le_max_left _ _) hk_gt)
    nlinarith [Real.pi_pos]
  rw [Real.norm_eq_abs]
  refine ((abs_gammaLowerTerm_mono_beta α (le_max_left β 0) hx.1.le (k + 1)).trans
    (abs_gammaLowerTerm_le_gammaLowerDom α hβ' hx hk_ge_pi)).trans ?_
  dsimp only [u]
  by_cases hα : -3 < α
  · have hm : 0 < α + 3 := by linarith
    have hpeak : x₀ ≤ (2 * (k : ℝ) + 1) * Real.pi / (2 * √(α + 3)) := by
      have h1 : x₀ * √(α + 3) < (k : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp (by
        rw [← max_eq_left hm.le]; exact lt_of_le_of_lt (le_max_right _ _) hk_gt)
      refine (le_div_iff₀ (by positivity)).mpr ?_; nlinarith [Real.pi_pos, Real.sqrt_pos.mpr hm]
    have hmax := isMaxOn_gammaLowerDom hα β' hx₀ k hx
    rwa [min_eq_left hpeak] at hmax
  · rw [gammaLowerDom_def, gammaLowerDom_def]; have hx_pos : 0 < x := hx.1
    have hdiv : (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2 * Real.pi ^ 2 / (8 * x₀ ^ 2) ≤
        (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2 * Real.pi ^ 2 / (8 * x ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [sq_le_sq' (by linarith) hx.2] : 8 * x ^ 2 ≤ 8 * x₀ ^ 2)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx_pos.le hx.2
      (by linarith)) (by positivity)) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity)
    rw [add_le_add_iff_right, neg_div, neg_div]; exact neg_le_neg hdiv

/-- **Eq. (9) limit (`main.tex:509, 539-541`)**: for `α > 0` and `β > 0`,
`kolmogorovPDF x / gammaPDFReal α β x → 0` as `x → 0⁺`. -/
theorem tendsto_kolmogorovPDF_div_gammaPDFReal_nhdsGT {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun x : ℝ ↦ kolmogorovPDF x / gammaPDFReal α β x) (𝓝[>] 0) (𝓝 0) := by
  have htsum : Tendsto (fun x : ℝ ↦ ∑' k : ℕ, gammaLowerTerm α β (k + 1) x) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_tsum_of_tendstoUniformlyOn_Ioc zero_lt_one
      (prop6_tendstoUniformlyOn_gammaLowerTerm α β zero_lt_one) fun k ↦ ?_
    let c : ℝ := (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2
    have h1 := (tendsto_rpow_mul_exp_neg_div_sq_add_mul_nhdsGT (-α - 3) β
      (c := c / 8) (by positivity)).const_mul (c / 4)
    have h2 := tendsto_rpow_mul_exp_neg_div_sq_add_mul_nhdsGT (-α - 1) β
      (c := c / 8) (by positivity)
    simpa only [mul_zero, sub_zero] using (h1.sub h2).congr' (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [gammaLowerTerm_def, Nat.cast_add, Nat.cast_one,
        show 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 by ring,
        ← rpow_div_sq hx (by ring : (-α - 1) - 2 = -α - 3),
        show -((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2) + β * x =
          -(c / 8) / x ^ 2 + β * x by dsimp only [c]; ring]
      dsimp only [c]; ring)
  have hmul : Tendsto (fun x : ℝ ↦ (√(2 * Real.pi) * Real.Gamma α / β ^ α) *
      ∑' k : ℕ, gammaLowerTerm α β (k + 1) x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using htsum.const_mul (√(2 * Real.pi) * Real.Gamma α / β ^ α)
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [kolmogorovPDF_eq_kolmogorovPDF₂, kolmogorovPDF₂_div_gammaPDFReal hα hβ hx]

/-- **Proposition 6 / 3.2.2 proof erratum (`main.tex:697, 721`)**: at `k = 1` and `x = x₀` for
any `4 ≤ x₀`, `gammaLowerDom α β x₀ 1 x₀ < |gammaLowerTerm α β 1 x₀|`. -/
theorem gammaLowerTerm_abs_gt_paper_bound (α β : ℝ) {x₀ : ℝ} (hx₀ : 4 ≤ x₀) :
    gammaLowerDom α β x₀ 1 x₀ < |gammaLowerTerm α β 1 x₀| := by
  have hx₀_pos : 0 < x₀ := by linarith
  rw [gammaLowerDom_def, gammaLowerTerm_def]; push_cast
  rw [show 2 * (1 : ℝ) - 1 = 1 by norm_num, one_pow, one_mul]
  have hfrac : Real.pi ^ 2 / (4 * x₀ ^ 2) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hlt : Real.pi ^ 2 / (4 * x₀ ^ 2) < |Real.pi ^ 2 / (4 * x₀ ^ 2) - 1| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hpos : 0 < x₀ ^ (-α - 1) * Real.exp (-Real.pi ^ 2 / (8 * x₀ ^ 2) + β * x₀) :=
    mul_pos (Real.rpow_pos_of_pos hx₀_pos _) (Real.exp_pos _)
  rw [show Real.pi ^ 2 / 4 * x₀ ^ (-α - 3) * Real.exp (-Real.pi ^ 2 / (8 * x₀ ^ 2) + β * x₀) =
      (Real.pi ^ 2 / (4 * x₀ ^ 2)) *
        (x₀ ^ (-α - 1) * Real.exp (-Real.pi ^ 2 / (8 * x₀ ^ 2) + β * x₀)) by
      rw [← rpow_div_sq hx₀_pos (by ring : (-α - 1) - 2 = -α - 3)]; ring,
    mul_assoc, abs_mul, abs_of_pos hpos]
  exact mul_lt_mul_of_pos_right hlt hpos

/-- Specialization of `gammaLowerTerm_abs_gt_paper_bound` at `x = 4, x₀ = 4`. -/
theorem gammaLowerTerm_abs_gt_paper_bound_at_four (α β : ℝ) :
    gammaLowerDom α β 4 1 4 < |gammaLowerTerm α β 1 4| :=
  gammaLowerTerm_abs_gt_paper_bound α β le_rfl

/-- Refutation of `|gammaLowerTerm α β k x| ≤ gammaLowerDom α β x₀ k x` across all standing
hypotheses (`α > 0, β > 0, x₀ > 0, 1 ≤ k, x ∈ Ioc 0 x₀`). -/
theorem not_abs_gammaLowerTerm_le_gammaLowerDom :
    ¬ ∀ α β x₀ : ℝ, 0 < α → 0 < β → 0 < x₀ → ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ioc 0 x₀,
      |gammaLowerTerm α β k x| ≤ gammaLowerDom α β x₀ k x := by
  intro h
  have h4 := h 1 1 4 zero_lt_one zero_lt_one (by norm_num) 1 le_rfl 4 ⟨by norm_num, le_rfl⟩
  exact not_lt_of_ge h4 (gammaLowerTerm_abs_gt_paper_bound_at_four 1 1)

/-! ### 4. Admissibility of the Gamma Proposal and Acceptance-Rejection Exactness -/

/-- Importance weight `f(x) / g(x)` of `kolmogorovPDF` against `gammaPDFReal α β` on `(0, ∞)`
(totalized to `0` on `(-∞, 0]`). -/
noncomputable def gammaWeight (α β x : ℝ) : ℝ :=
  if 0 < x then kolmogorovPDF x / gammaPDFReal α β x else 0

/-- Definitional unfolding of `gammaWeight`. -/
theorem gammaWeight_def (α β x : ℝ) :
    gammaWeight α β x = if 0 < x then kolmogorovPDF x / gammaPDFReal α β x else 0 := by
  rw [gammaWeight]

/-- On `(0, ∞)`, `gammaWeight α β x` equals `kolmogorovPDF x / gammaPDFReal α β x`. -/
@[simp, grind =]
theorem gammaWeight_of_pos {α β x : ℝ} (hx : 0 < x) :
    gammaWeight α β x = kolmogorovPDF x / gammaPDFReal α β x := by
  rw [gammaWeight_def, ite_eq_left hx]

/-- On `(-∞, 0]`, `gammaWeight α β x` vanishes. -/
@[simp, grind =]
theorem gammaWeight_of_nonpos {α β x : ℝ} (hx : x ≤ 0) : gammaWeight α β x = 0 := by
  rw [gammaWeight_def, ite_eq_right (not_lt.mpr hx)]

/-- Nonnegativity of `gammaWeight α β` for `α > 0, β > 0`. -/
theorem gammaWeight_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    0 ≤ gammaWeight α β x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [gammaWeight_of_nonpos hx]
  · rw [gammaWeight_of_pos hx]
    exact div_nonneg (kolmogorovPDF_nonneg x) (gammaPDFReal_nonneg hα hβ x)

/-- Measurability of `gammaWeight α β`. -/
@[fun_prop]
theorem measurable_gammaWeight (α β : ℝ) : Measurable (gammaWeight α β) :=
  Measurable.ite measurableSet_Ioi (measurable_kolmogorovPDF.div (measurable_gammaPDFReal α β))
    measurable_const

/-- Continuity of `gammaWeight α β` on `(0, ∞)` for `α > 0, β > 0`. -/
theorem continuousOn_gammaWeight_Ioi {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ContinuousOn (gammaWeight α β) (Ioi 0) :=
  ((continuousOn_kolmogorovPDF_Ioi.div (TauCeti.Probability.continuousOn_gammaPDFReal α β)
    fun _ hx ↦ (gammaPDFReal_pos hα hβ hx).ne')).congr fun _ hx ↦ gammaWeight_of_pos hx

/-- **Admissibility (`main.tex:296-299, 542`)**: for every `α > 0` and `β > 0`, there exists a
finite rejection envelope `M > 0` for `gammaWeight α β` on `(0, ∞)`. -/
theorem exists_isRejectionEnvelope_gamma {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ M : ℝ, IsRejectionEnvelope (Ioi 0) (gammaWeight α β) M := by
  have hball : ∀ {l : Filter ℝ}, Tendsto (fun x ↦ kolmogorovPDF x / gammaPDFReal α β x) l (𝓝 0) →
      ∀ᶠ x in l, |kolmogorovPDF x / gammaPDFReal α β x| < 1 := fun hf ↦
    (hf.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).mono fun _ hx ↦ by
      rwa [Real.dist_eq, sub_zero] at hx
  obtain ⟨a, ha_pos, ha_bd⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
    (hball (tendsto_kolmogorovPDF_div_gammaPDFReal_nhdsGT hα hβ))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
    (hball (tendsto_kolmogorovPDF_div_gammaPDFReal_atTop hα hβ))
  let b : ℝ := max (a + 1) b₀
  have hab : a < b := by dsimp only [b]; linarith [le_max_left (a + 1) b₀]
  have hmid : IsRejectionEnvelope (Icc a b) (gammaWeight α β)
      (supRejectionEnvelope (Icc a b) (gammaWeight α β)) := by
    refine isRejectionEnvelope_supRejectionEnvelope_of_isCompact isCompact_Icc
      ((continuousOn_gammaWeight_Ioi hα hβ).mono fun _ hx ↦ ha_pos.trans_le hx.1)
      ⟨a, left_mem_Icc.mpr hab.le, ?_⟩
    rw [gammaWeight_of_pos ha_pos]
    exact div_ne_zero (kolmogorovPDF_pos ha_pos).ne' (gammaPDFReal_pos hα hβ ha_pos).ne'
  refine ⟨max 1 (supRejectionEnvelope (Icc a b) (gammaWeight α β)),
    zero_lt_one.trans_le (le_max_left _ _), fun x (hx : 0 < x) ↦ ?_⟩
  rcases lt_or_ge x a with hxa | hax
  · rw [gammaWeight_of_pos hx]; exact (ha_bd ⟨hx, hxa⟩).le.trans (le_max_left _ _)
  · rcases le_or_gt x b with hxb | hbx
    · exact (hmid.2 x ⟨hax, hxb⟩).trans (le_max_right _ _)
    · rw [gammaWeight_of_pos hx]
      exact (hb₀ x ((le_max_right (a + 1) b₀).trans hbx.le)).le.trans (le_max_left _ _)

/-- Any pointwise envelope on `(0, ∞)` is a `gammaMeasure α β`-almost-everywhere envelope. -/
theorem isAERejectionEnvelope_gamma {α β M : ℝ}
    (hEnv : IsRejectionEnvelope (Ioi 0) (gammaWeight α β) M) :
    IsAERejectionEnvelope (gammaMeasure α β) (gammaWeight α β) M :=
  ⟨hEnv.1, (TauCeti.Probability.ae_pos_gammaMeasure α β).mono fun _ hx ↦ hEnv.2 _ hx⟩

private lemma gammaPDFReal_mul_abs_gammaWeight {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    gammaPDFReal α β x * |gammaWeight α β x| = kolmogorovPDF x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [gammaWeight_of_nonpos hx, abs_zero, mul_zero, kolmogorovPDF_of_nonpos hx]
  · rw [abs_of_nonneg (gammaWeight_nonneg hα hβ x), gammaWeight_of_pos hx,
      mul_div_cancel₀ _ (gammaPDFReal_pos hα hβ hx).ne']

/-- **Theoretical acceptance probability (`main.tex:138-153, 583-584`)**: for any valid
rejection envelope `M`, `rejectionAcceptProb (gammaMeasure α β) (gammaWeight α β) M = M⁻¹`. -/
theorem rejectionAcceptProb_gamma_eq {α β M : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hEnv : IsRejectionEnvelope (Ioi 0) (gammaWeight α β) M) :
    rejectionAcceptProb (gammaMeasure α β) (gammaWeight α β) M = M⁻¹ := by
  have : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  rw [rejectionAcceptProb_eq (measurable_gammaWeight α β) (isAERejectionEnvelope_gamma hEnv),
    TauCeti.Probability.integral_gammaMeasure_eq hα hβ]
  simp only [smul_eq_mul, gammaPDFReal_mul_abs_gammaWeight hα hβ,
    integral_kolmogorovPDF_eq_one, mul_one]

/-- **Acceptance-rejection exactness (`main.tex:138-153`)**: sampling from `gammaMeasure α β`
with acceptance weight `gammaWeight α β` and envelope `M` produces exact law `kolmogorovMeasure`. -/
theorem rejectionAcceptedLaw_gamma_eq_kolmogorovMeasure {α β M : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hEnv : IsRejectionEnvelope (Ioi 0) (gammaWeight α β) M) :
    rejectionAcceptedLaw (gammaMeasure α β) (gammaWeight α β) M = kolmogorovMeasure := by
  rw [rejectionAcceptedLaw_eq_rejectionTargetMeasure (measurable_gammaWeight α β)
    (isAERejectionEnvelope_gamma hEnv)]
  have hlint : ∀ s : Set ℝ, MeasurableSet s →
      ∫⁻ x in s, ENNReal.ofReal |gammaWeight α β x| ∂(gammaMeasure α β) =
        kolmogorovMeasure s := fun s hs ↦ by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      setLIntegral_withDensity_eq_setLIntegral_mul _
        (measurable_gammaPDFReal α β).ennreal_ofReal
        (by fun_prop : Measurable fun x ↦ ENNReal.ofReal |gammaWeight α β x|) hs,
      kolmogorovMeasure_def, withDensity_apply _ hs]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg hα hβ x),
      gammaPDFReal_mul_abs_gammaWeight hα hβ]
  have huniv : ∫⁻ x, ENNReal.ofReal |gammaWeight α β x| ∂(gammaMeasure α β) = 1 := by
    rw [← setLIntegral_univ, hlint univ MeasurableSet.univ, measure_univ]
  ext A hA
  rw [rejectionTargetMeasure_apply _ _ hA, huniv, inv_one, one_mul, hlint A hA]

end Papers.arxiv_2208_13598
