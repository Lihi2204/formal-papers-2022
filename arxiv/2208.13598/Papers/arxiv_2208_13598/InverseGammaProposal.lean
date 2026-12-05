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
public import Papers.arxiv_2208_13598.LawAndMixture
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Density

/-!
# Inverse-Gamma Proposal Admissibility and Rejection Sampling (Props. 3–4)

Formalization of Section 3.1 (`\label{subsec3.1}`) of Onorati & Liseo (`arXiv:2208.13598v1`):
Eqs. (6)–(7), Proposition 3 (`\label{prop3}`) with proof-step disproof (`main.tex:334`) and repair,
Proposition 4 (`\label{prop4}`) with proof-step disproofs (`main.tex:402, 430, 474`) and repair, and
admissibility / exactness of the `inverseGammaMeasure α β` rejection sampler (`α > 0, β > 0`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_13598

/-! ### 1. Series Ratio Identities for the Inverse-Gamma Proposal (Eqs. (6)–(7)) -/

private lemma invGammaUpperTerm_succ_eq (α β : ℝ) (k : ℕ) (x : ℝ) :
    invGammaUpperTerm α β (k + 1) x = (-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * x ^ (α + 2) *
      Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2 + β / x) := by
  rw [invGammaUpperTerm_def, Nat.add_sub_cancel]; push_cast; congr 2

private lemma invGammaLowerTerm_succ_eq (α β : ℝ) (k : ℕ) (x : ℝ) :
    invGammaLowerTerm α β (k + 1) x =
      ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) * x ^ (α - 1) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2) + β / x) := by
  rw [invGammaLowerTerm_def]; push_cast; congr 3 <;> ring

private lemma rpow_neg_two_mul {x : ℝ} (hx : 0 < x) (a : ℝ) : (x ^ 2)⁻¹ * x ^ a = x ^ (a - 2) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]; congr 1; ring

private lemma inv_four_sq_mul_rpow (a : ℝ) {x : ℝ} (hx : 0 < x) :
    (4 * x ^ 2)⁻¹ * x ^ (a - 1) = (4 : ℝ)⁻¹ * x ^ (a - 3) := by
  rw [mul_inv, mul_assoc, rpow_neg_two_mul hx]; congr 2; ring

/-- **Eq. (6) (`main.tex:314`)**: series ratio `kolmogorovPDF₁ / inverseGammaPDFReal`. -/
theorem kolmogorovPDF₁_div_inverseGammaPDFReal {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 < x) : kolmogorovPDF₁ x / inverseGammaPDFReal α β x =
      (8 * Real.Gamma α / β ^ α) * ∑' k : ℕ, invGammaUpperTerm α β (k + 1) x := by
  rw [kolmogorovPDF₁_of_pos hx, inverseGammaPDFReal_of_pos hα hβ hx]
  let S := ∑' k : ℕ,
    (-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)
  have hxpow : x / x ^ (-α - 1) = x ^ (α + 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, mul_comm, ← Real.rpow_add_one hx.ne']; congr 1; ring
  have hfac : (8 * x * S) / (β ^ α / Real.Gamma α * x ^ (-α - 1) * Real.exp (-β / x)) =
      (8 * Real.Gamma α / β ^ α) * ((x / x ^ (-α - 1) * Real.exp (β / x)) * S) := by
    rw [show -β / x = -(β / x) by ring, Real.exp_neg]
    field_simp [(Real.Gamma_pos_of_pos hα).ne', (Real.rpow_pos_of_pos hβ α).ne',
      (Real.rpow_pos_of_pos hx _).ne']
  rw [show (∑' k : ℕ, _) = S from rfl, hfac, ← tsum_mul_left, hxpow]
  exact congrArg _ (tsum_congr fun k ↦ by rw [invGammaUpperTerm_succ_eq, Real.exp_add]; ring_nf)

/-- **Eq. (7) (`main.tex:316`)**: series ratio `kolmogorovPDF₂ / inverseGammaPDFReal`. -/
theorem kolmogorovPDF₂_div_inverseGammaPDFReal {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 < x) : kolmogorovPDF₂ x / inverseGammaPDFReal α β x =
      (√(2 * Real.pi) * Real.Gamma α / β ^ α) * ∑' k : ℕ, invGammaLowerTerm α β (k + 1) x := by
  rw [kolmogorovPDF₂_of_pos hx, inverseGammaPDFReal_of_pos hα hβ hx]
  let S := ∑' k : ℕ, ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
    Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2))
  have hxpow : (x ^ 2 * x ^ (-α - 1))⁻¹ = x ^ (α - 1) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx, ← Real.rpow_neg hx.le]; congr 1; ring
  have hfac : (√(2 * Real.pi) / x ^ 2 * S) /
        (β ^ α / Real.Gamma α * x ^ (-α - 1) * Real.exp (-β / x)) =
      (√(2 * Real.pi) * Real.Gamma α / β ^ α) *
        (((x ^ 2 * x ^ (-α - 1))⁻¹ * Real.exp (β / x)) * S) := by
    rw [show -β / x = -(β / x) by ring, Real.exp_neg]
    field_simp [(Real.Gamma_pos_of_pos hα).ne', (Real.rpow_pos_of_pos hβ α).ne',
      (Real.rpow_pos_of_pos hx _).ne', hx.ne']
  rw [show (∑' k : ℕ, _) = S from rfl, hfac, ← tsum_mul_left, hxpow]
  exact congrArg _ (tsum_congr fun k ↦ by rw [invGammaLowerTerm_succ_eq, Real.exp_add]; ring_nf)

/-! ### 2. Proposition 3: Upper-Tail Uniform Convergence and Eq. (6) Limit -/

/-- Proposition 3 dominating term `b_k(x) = k² x^{α + 2} exp(-2 k² x² + β / x₀)`
(`main.tex:351`). -/
noncomputable def invGammaUpperDom (α β x₀ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (k : ℝ) ^ 2 * x ^ (α + 2) * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2 + β / x₀)

/-- Unfolding lemma for `invGammaUpperDom`. -/
theorem invGammaUpperDom_def (α β x₀ : ℝ) (k : ℕ) (x : ℝ) :
    invGammaUpperDom α β x₀ k x = (k : ℝ) ^ 2 * x ^ (α + 2) *
      Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2 + β / x₀) := by rw [invGammaUpperDom]

private lemma unimodal_Ioi_monotone_antitone {f : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hf : ∀ y > 0, DifferentiableAt ℝ f y)
    (hleft : ∀ y ∈ Ioo 0 m, 0 ≤ deriv f y) (hright : ∀ y ∈ Ioi m, deriv f y ≤ 0) :
    MonotoneOn f (Ioc 0 m) ∧ AntitoneOn f (Ici m) :=
  ⟨monotoneOn_of_deriv_nonneg (convex_Ioc 0 m)
      (fun y hy ↦ (hf y hy.1).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hf y (by rw [interior_Ioc] at hy; exact hy.1)).differentiableWithinAt)
      fun y hy ↦ hleft y (by rwa [interior_Ioc] at hy),
    antitoneOn_of_deriv_nonpos (convex_Ici m)
      (fun y hy ↦ (hf y (hm.trans_le hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hf y (hm.trans (by rwa [interior_Ici] at hy))).differentiableWithinAt)
      fun y hy ↦ hright y (by rwa [interior_Ici] at hy)⟩

private lemma hasDerivAt_rpow_mul_exp_neg_sq (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ a * Real.exp (-c * y ^ 2))
      (x ^ (a - 1) * (a - 2 * c * x ^ 2) * Real.exp (-c * x ^ 2)) x := by
  have hexp : HasDerivAt (fun y : ℝ ↦ -c * y ^ 2) (-2 * c * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (-c) using 1; ring
  have hxpow : x ^ a * x = x ^ (a - 1) * x ^ 2 := by
    rw [← Real.rpow_add_one hx.ne', ← Real.rpow_natCast x 2, ← Real.rpow_add hx]; congr 1; ring
  convert (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).mul hexp.exp using 1
  rw [mul_sub, sub_mul, mul_comm (x ^ (a - 1)) a,
    mul_left_comm (x ^ (a - 1)) (2 * c) (x ^ 2), ← hxpow]; ring_nf

private lemma rpow_mul_exp_neg_sq_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {x x₀ : ℝ}
    (hx : 0 < x) (hside : x₀ ≤ x) :
    x ^ a * Real.exp (-c * x ^ 2) ≤
      (max x₀ (√(a / (2 * c)))) ^ a * Real.exp (-c * (max x₀ (√(a / (2 * c)))) ^ 2) := by
  let m := √(a / (2 * c))
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (by positivity)
  have hm_sq : m ^ 2 = a / (2 * c) := Real.sq_sqrt (by positivity)
  obtain ⟨hmono, hanti⟩ := unimodal_Ioi_monotone_antitone hm_pos
    (fun y hy ↦ (hasDerivAt_rpow_mul_exp_neg_sq a c hy).differentiableAt)
    (fun y hy ↦ by
      have hsq := (le_div_iff₀' (by positivity)).mp (hm_sq ▸ sq_le_sq' (by linarith [hy.1]) hy.2.le)
      rw [(hasDerivAt_rpow_mul_exp_neg_sq a c hy.1).deriv]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hy.1.le _) (by linarith)) (Real.exp_pos _).le)
    (fun y hy ↦ by
      have hy0 := hm_pos.trans hy
      have hsq := (div_le_iff₀' (by positivity)).mp (hm_sq ▸ sq_le_sq' (by linarith) hy.le)
      rw [(hasDerivAt_rpow_mul_exp_neg_sq a c hy0).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hy0.le _) (by linarith))
        (Real.exp_pos _).le)
  rcases le_or_gt x₀ m with hle | hgt
  · rw [max_eq_right hle]
    exact (le_or_gt x m).elim (fun h ↦ hmono ⟨hx, h⟩ ⟨hm_pos, le_rfl⟩ h)
      fun h ↦ hanti le_rfl h.le h.le
  · rw [max_eq_left hgt.le]; exact hanti hgt.le (hgt.le.trans hside) hside

/-- **Argmax of `invGammaUpperDom` (`main.tex:367-374`)**: for `-2 < α`, `x₀ > 0`, the max on
`[x₀, ∞)` of `invGammaUpperDom α β x₀ (n + 1)` is `max x₀ (√(α + 2) / (2 * (n + 1)))`. -/
theorem isMaxOn_invGammaUpperDom {α : ℝ} (hα : -2 < α) (β : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (n : ℕ) :
    IsMaxOn (invGammaUpperDom α β x₀ (n + 1)) (Ici x₀)
      (max x₀ (√(α + 2) / (2 * ((n : ℝ) + 1)))) := by
  have hxp_eq : √(α + 2) / (2 * ((n : ℝ) + 1)) = √((α + 2) / (2 * (2 * ((n : ℝ) + 1) ^ 2))) := by
    rw [show (α + 2) / (2 * (2 * ((n : ℝ) + 1) ^ 2)) = (α + 2) / (2 * ((n : ℝ) + 1)) ^ 2 by ring,
      Real.sqrt_div (by linarith), Real.sqrt_sq (by positivity)]
  have h_eq : ∀ y : ℝ, invGammaUpperDom α β x₀ (n + 1) y = ((n : ℝ) + 1) ^ 2 * Real.exp (β / x₀) *
      (y ^ (α + 2) * Real.exp (-(2 * ((n : ℝ) + 1) ^ 2) * y ^ 2)) := fun y ↦ by
    rw [invGammaUpperDom_def]; push_cast; rw [Real.exp_add]; ring_nf
  intro x hx; change invGammaUpperDom α β x₀ (n + 1) x ≤ _; rw [h_eq, h_eq, hxp_eq]
  exact mul_le_mul_of_nonneg_left
    (rpow_mul_exp_neg_sq_le (by linarith) (by positivity) (hx₀.trans_le hx) hx) (by positivity)

private lemma abs_invGammaUpperTerm_eq (α β : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |invGammaUpperTerm α β k x| =
      (k : ℝ) ^ 2 * x ^ (α + 2) * Real.exp (-2 * (k : ℝ) ^ 2 * x ^ 2 + β / x) := by
  rw [invGammaUpperTerm_def, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg hx _),
    abs_of_nonneg (Real.exp_pos _).le]

private lemma abs_invGammaUpperTerm_le_invGammaUpperDom (α β : ℝ) {x₀ x : ℝ} (hx₀ : 0 < x₀)
    (hx : x₀ ≤ x) (n : ℕ) :
    |invGammaUpperTerm α β (n + 1) x| ≤ invGammaUpperDom α (max β 0) x₀ (n + 1) x := by
  have hx_pos : 0 < x := hx₀.trans_le hx
  rw [abs_invGammaUpperTerm_eq α β (n + 1) hx_pos.le, invGammaUpperDom_def]; push_cast
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith [div_le_div_of_nonneg_right (le_max_left β 0) hx_pos.le,
    div_le_div_of_nonneg_left (le_max_right β 0) hx₀ hx]

/-- **Proposition 3 (`\label{prop3}`, `main.tex:319-383`)**: for all `α, β : ℝ` and `x₀ > 0`,
`∑_{k=1}^∞ invGammaUpperTerm α β k x` converges uniformly on `[x₀, ∞)`. -/
theorem prop3_tendstoUniformlyOn_invGammaUpperTerm (α β : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    TendstoUniformlyOn (fun n x ↦ ∑ k ∈ Finset.range n, invGammaUpperTerm α β (k + 1) x)
      (fun x ↦ ∑' k : ℕ, invGammaUpperTerm α β (k + 1) x) atTop (Ici x₀) := by
  let β' : ℝ := max β 0
  let B : ℕ → ℝ := fun n ↦ if α + 2 ≤ 0 then invGammaUpperDom α β' x₀ (n + 1) x₀
    else invGammaUpperDom α β' x₀ (n + 1) (max x₀ (√(α + 2) / (2 * ((n : ℝ) + 1))))
  have hB_base : Tendsto (fun n : ℕ ↦ invGammaUpperDom α β' x₀ (n + 1) x₀) atTop (𝓝 0) :=
    ((summable_pow_mul_exp_neg_sq 2 (c := 2 * x₀ ^ 2) (by positivity)).mul_left
      (x₀ ^ (α + 2) * Real.exp (β' / x₀))).tendsto_atTop_zero.congr fun n ↦ by
      rw [invGammaUpperDom_def]; push_cast; rw [Real.exp_add]; ring_nf
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    by_cases hα : α + 2 ≤ 0
    · simpa [B, hα] using hB_base
    · obtain ⟨M, hM⟩ := exists_nat_gt (√(α + 2) / (2 * x₀))
      refine hB_base.congr' ?_; filter_upwards [eventually_ge_atTop M] with n hn
      have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * x₀)).mp (hM.trans_le (Nat.cast_le.mpr hn))
      simp only [B, ite_eq_right hα, max_eq_left
        ((div_le_iff₀ (by positivity)).mpr (by linarith) : √(α + 2) / (2 * ((n : ℝ) + 1)) ≤ x₀)]
  obtain ⟨N, hN⟩ := alternating_leibniz_tail_bound (c := fun x ↦ x ^ (α + 2) * Real.exp (β / x))
    hx₀ (fun x hx ↦ mul_nonneg (Real.rpow_nonneg (hx₀.trans_le hx).le _) (Real.exp_pos _).le)
  refine tendstoUniformlyOn_of_tail_bound hB_lim ?_
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  simp_rw [show ∀ k : ℕ, invGammaUpperTerm α β (k + 1) x = (-1 : ℝ) ^ k *
    ((x ^ (α + 2) * Real.exp (β / x)) * ((k : ℝ) + 1) ^ 2 *
      Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)) from fun k ↦ by
    rw [invGammaUpperTerm_succ_eq, Real.exp_add]; ring_nf]
  rw [abs_sub_comm]; refine (hN n hn x hx).trans ((le_of_eq ?_).trans
    ((abs_invGammaUpperTerm_le_invGammaUpperDom α β hx₀ hx n).trans ?_))
  · rw [abs_invGammaUpperTerm_eq α β (n + 1) (hx₀.trans_le hx).le, Real.exp_add]; push_cast; ring_nf
  · by_cases hα : α + 2 ≤ 0
    · simp only [B, ite_eq_left hα, invGammaUpperDom_def]; push_cast
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx₀ hx hα)
        (by positivity)) (Real.exp_le_exp.mpr (by
          nlinarith [sq_le_sq' (by linarith [hx₀, show x₀ ≤ x from hx]) hx,
            sq_nonneg ((n : ℝ) + 1)])) (Real.exp_pos _).le (by positivity)
    · simp only [B, ite_eq_right hα]; exact isMaxOn_invGammaUpperDom (by linarith) β' hx₀ n hx

/-- **Eq. (6) limit (`main.tex:314, 384-386`)**: `kolmogorovPDF x / g(x) → 0` as `x → +∞`. -/
theorem tendsto_kolmogorovPDF_div_inverseGammaPDFReal_atTop {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun x ↦ kolmogorovPDF x / inverseGammaPDFReal α β x) atTop (𝓝 0) := by
  have hsum_lim : Tendsto (fun x ↦ ∑' k : ℕ, invGammaUpperTerm α β (k + 1) x) atTop (𝓝 0) := by
    refine tendsto_tsum_of_tendstoUniformlyOn_Ici
      (prop3_tendstoUniformlyOn_invGammaUpperTerm α β zero_lt_one) fun k ↦ ?_
    have hk := (tendsto_rpow_mul_exp_neg_sq_add_div_atTop (α + 2) β
      (by positivity : 0 < 2 * ((k : ℝ) + 1) ^ 2)).const_mul ((-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2)
    rw [mul_zero] at hk; exact hk.congr fun x ↦ by rw [invGammaUpperTerm_succ_eq]; ring_nf
  have htot := hsum_lim.const_mul (8 * Real.Gamma α / β ^ α)
  rw [mul_zero] at htot; refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [kolmogorovPDF_def, kolmogorovPDF₁_div_inverseGammaPDFReal hα hβ hx]

/-- Witness refuting `main.tex:334`: `1 > 1 / (1 * √2)` yet `|h_2(1)| < |h_1(1)|`. -/
theorem invGammaUpperTerm_abs_two_lt_one :
    1 / ((1 : ℝ) * √2) < 1 ∧ |invGammaUpperTerm 1 1 2 1| < |invGammaUpperTerm 1 1 1 1| := by
  refine ⟨by rw [one_mul, div_lt_one (by positivity), Real.lt_sqrt (by norm_num)]; norm_num, ?_⟩
  rw [abs_invGammaUpperTerm_eq 1 1 2 zero_le_one, abs_invGammaUpperTerm_eq 1 1 1 zero_le_one]
  norm_num
  have hp : (2 : ℝ) ^ 6 < Real.exp 6 := by
    have : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h6 : (2 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := by gcongr
    rwa [← Real.exp_nat_mul, show (6 : ℕ) * (1 : ℝ) = 6 by norm_num] at h6
  have hmul := mul_lt_mul_of_pos_right (by linarith : (4 : ℝ) < Real.exp 6) (Real.exp_pos (-7))
  rwa [← Real.exp_add, show (6 : ℝ) + -7 = -1 by norm_num] at hmul

/-- **Proof-step disproof (`main.tex:334`)**: `a_k(x) < a_{k+1}(x)` for `k > 1 / (x √2)` is
false. -/
theorem not_invGammaUpperTerm_abs_lt_succ :
    ¬ (∀ (α β x₀ x : ℝ) (k : ℕ), 0 < α → 0 < β → 0 < x₀ → x₀ ≤ x → 1 ≤ k →
      1 / (x * √2) < (k : ℝ) →
        |invGammaUpperTerm α β k x| < |invGammaUpperTerm α β (k + 1) x|) := by
  intro h; have hc := h 1 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one le_rfl le_rfl
    (by simpa using invGammaUpperTerm_abs_two_lt_one.1)
  linarith [invGammaUpperTerm_abs_two_lt_one.2]

/-- **Sharp repair (`main.tex:334`)**: `|h_{k+1}(x)| < |h_k(x)|` when `1 / (x √2) ≤ k`. -/
theorem invGammaUpperTerm_abs_succ_lt (α β : ℝ) {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : 1 / (x * √2) ≤ (k : ℝ)) :
    |invGammaUpperTerm α β (k + 1) x| < |invGammaUpperTerm α β k x| := by
  have hanti := strictAntiOn_sq_mul_exp_neg_sq hx hk
    (le_trans hk (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)) (by linarith : (k : ℝ) < (k : ℝ) + 1)
  rw [abs_invGammaUpperTerm_eq α β (k + 1) hx.le, abs_invGammaUpperTerm_eq α β k hx.le,
    Real.exp_add, Real.exp_add]; push_cast
  convert mul_lt_mul_of_pos_left hanti
    (mul_pos (Real.rpow_pos_of_pos hx (α + 2)) (Real.exp_pos (β / x))) using 1 <;> ring_nf

/-! ### 3. Proposition 4: Lower-Tail Uniform Convergence and Eq. (7) Limit -/

/-- The Proposition 4 piecewise dominating term `b_k(x)` (`main.tex:421-426`). -/
noncomputable def invGammaLowerDom (α β x₀ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  let c : ℝ := (2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2
  if x₀ ≤ c / (8 * β) then (c / 4) * x ^ (α - 3) * Real.exp (β / x₀ - c / (8 * x₀ * x))
  else (c / 4) * x ^ (α - 3) * Real.exp (8 * β ^ 2 / c - β / x)

/-- Unfolding lemma for `invGammaLowerDom`. -/
theorem invGammaLowerDom_def (α β x₀ : ℝ) (k : ℕ) (x : ℝ) :
    invGammaLowerDom α β x₀ k x =
      let c : ℝ := (2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2
      if x₀ ≤ c / (8 * β) then (c / 4) * x ^ (α - 3) * Real.exp (β / x₀ - c / (8 * x₀ * x))
      else (c / 4) * x ^ (α - 3) * Real.exp (8 * β ^ 2 / c - β / x) := by rw [invGammaLowerDom]

/-- Pointwise upper bound `invGammaLowerTerm ≤ invGammaLowerDom` on `(0, x₀]` (`main.tex:428`). -/
theorem invGammaLowerTerm_le_invGammaLowerDom (α : ℝ) {β x₀ x : ℝ} (hβ : 0 < β) (hx₀ : 0 < x₀)
    (hx : x ∈ Ioc 0 x₀) (k : ℕ) :
    invGammaLowerTerm α β (k + 1) x ≤ invGammaLowerDom α β x₀ (k + 1) x := by
  have hx_pos : 0 < x := hx.1
  let c : ℝ := (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2
  have hc_pos : 0 < c := by positivity
  have hterm_le : invGammaLowerTerm α β (k + 1) x ≤
      (c / 4) * x ^ (α - 3) * Real.exp (-c / (8 * x ^ 2) + β / x) := by
    rw [invGammaLowerTerm_succ_eq, mul_assoc]
    refine (mul_le_mul_of_nonneg_right (show _ ≤ c / (4 * x ^ 2) by dsimp only [c]; linarith)
      (by positivity : 0 ≤ x ^ (α - 1) * Real.exp (-c / (8 * x ^ 2) + β / x))).trans_eq ?_
    rw [div_eq_mul_inv, mul_assoc, ← mul_assoc (4 * x ^ 2)⁻¹, inv_four_sq_mul_rpow α hx_pos]
    ring_nf
  refine hterm_le.trans ?_; rw [invGammaLowerDom_def]; dsimp only
  rw [show (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2 * Real.pi ^ 2 = c by dsimp only [c]; push_cast; ring]
  split_ifs with hcase <;> refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  · have hbr : β - c / (8 * x) ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ (by positivity)).mpr (by
      nlinarith [(le_div_iff₀ (by positivity : 0 < 8 * β)).mp hcase, hx.2]))
    have hmul := mul_le_mul_of_nonpos_left (inv_anti₀ hx_pos hx.2) hbr
    rwa [show (β - c / (8 * x)) * x⁻¹ = -c / (8 * x ^ 2) + β / x by field_simp [hx_pos.ne']; ring,
      show (β - c / (8 * x)) * x₀⁻¹ = β / x₀ - c / (8 * x₀ * x) by
        field_simp [hx₀.ne', hx_pos.ne']] at hmul
  · have hdiff : (8 * β ^ 2 / c - β / x) - (-c / (8 * x ^ 2) + β / x) =
        (8 * β * x - c) ^ 2 / (8 * c * x ^ 2) := by field_simp [hc_pos.ne', hx_pos.ne']; ring
    linarith [show 0 ≤ (8 * β * x - c) ^ 2 / (8 * c * x ^ 2) by positivity]

private lemma hasDerivAt_rpow_mul_exp_neg_div (a d : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ a * Real.exp (-d / y))
      (x ^ (a - 2) * (a * x + d) * Real.exp (-d / x)) x := by
  have hexp : HasDerivAt (fun y : ℝ ↦ -d / y) (d / x ^ 2) x := by
    convert (hasDerivAt_inv hx.ne').const_mul (-d) using 1 <;> [ext y; skip] <;> ring
  have hx1 : x ^ (a - 1) = x ^ (a - 2) * x := by rw [← Real.rpow_add_one hx.ne']; congr 1; ring
  have hx2 : x ^ a / x ^ 2 = x ^ (a - 2) := by rw [div_eq_mul_inv, mul_comm, rpow_neg_two_mul hx]
  convert (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).mul hexp.exp using 1
  rw [mul_add, add_mul, mul_left_comm (x ^ (a - 2)) a x, ← hx1, ← hx2]; ring_nf

private lemma rpow_mul_exp_neg_div_le_of_nonneg {a d x₀ x : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (hx : x ∈ Ioc 0 x₀) : x ^ a * Real.exp (-d / x) ≤ x₀ ^ a * Real.exp (-d / x₀) := by
  refine (monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun y hy ↦ (hasDerivAt_rpow_mul_exp_neg_div a d hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hasDerivAt_rpow_mul_exp_neg_div a d
      (by rwa [interior_Ioi] at hy)).differentiableAt.differentiableWithinAt)
    fun y hy ↦ by
      rw [interior_Ioi] at hy; rw [(hasDerivAt_rpow_mul_exp_neg_div a d hy).deriv]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hy.le _)
        (add_nonneg (mul_nonneg ha hy.le) hd.le)) (Real.exp_pos _).le) hx.1
    (hx.1.trans_le hx.2) hx.2

private lemma rpow_mul_exp_neg_div_le_of_neg {a d x₀ x : ℝ} (ha : a < 0) (hd : 0 < d)
    (hx₀ : 0 < x₀) (hx : x ∈ Ioc 0 x₀) :
    x ^ a * Real.exp (-d / x) ≤ (min x₀ (d / (-a))) ^ a * Real.exp (-d / min x₀ (d / (-a))) := by
  have hm : 0 < -a := neg_pos.mpr ha; have hxp_pos : 0 < d / (-a) := div_pos hd hm
  obtain ⟨hmono, hanti⟩ := unimodal_Ioi_monotone_antitone hxp_pos
    (fun y hy ↦ (hasDerivAt_rpow_mul_exp_neg_div a d hy).differentiableAt)
    (fun y hy ↦ by
      have hle := (le_div_iff₀' hm).mp hy.2.le
      rw [(hasDerivAt_rpow_mul_exp_neg_div a d hy.1).deriv]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hy.1.le _) (by linarith)) (Real.exp_pos _).le)
    (fun y hy ↦ by
      have hy0 := hxp_pos.trans hy; have hge := (div_le_iff₀' hm).mp hy.le
      rw [(hasDerivAt_rpow_mul_exp_neg_div a d hy0).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hy0.le _) (by linarith))
        (Real.exp_pos _).le)
  rcases le_or_gt x₀ (d / (-a)) with hle | hgt
  · rw [min_eq_left hle]; exact hmono ⟨hx.1, hx.2.trans hle⟩ ⟨hx₀, hle⟩ hx.2
  · rw [min_eq_right hgt.le]; exact (le_or_gt x (d / (-a))).elim
      (fun h ↦ hmono ⟨hx.1, h⟩ ⟨hxp_pos, le_rfl⟩ h) fun h ↦ hanti le_rfl h.le h.le

private lemma invGammaLowerDom_eq_const_mul {α β x₀ : ℝ} (hx₀ : 0 < x₀) (k : ℕ) (x : ℝ) :
    invGammaLowerDom α β x₀ (k + 1) x =
      if x₀ ≤ (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (8 * β) then
        ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 4 * Real.exp (β / x₀)) *
          (x ^ (α - 3) * Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (8 * x₀)) / x))
      else ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 4 *
          Real.exp (8 * β ^ 2 / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2))) *
        (x ^ (α - 3) * Real.exp (-β / x)) := by
  rw [invGammaLowerDom_def]; dsimp only
  rw [show (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2 * Real.pi ^ 2 =
    (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 by push_cast; ring]
  split_ifs
  · rw [show β / x₀ - (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (8 * x₀ * x) =
        β / x₀ + -((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (8 * x₀)) / x by
        field_simp [hx₀.ne']; ring, Real.exp_add]; ring
  · rw [Real.exp_sub, div_eq_mul_inv (Real.exp _), ← Real.exp_neg, neg_div]; ring

/-- **Prop. 4, Case 1 (`α ≥ 3`, `main.tex:441-450`)**: argmax on `(0, x₀]` is `x₀`. -/
theorem isMaxOn_invGammaLowerDom_of_three_le {α β x₀ : ℝ} (hα : 3 ≤ α) (hβ : 0 < β)
    (hx₀ : 0 < x₀) (k : ℕ) : IsMaxOn (invGammaLowerDom α β x₀ (k + 1)) (Ioc 0 x₀) x₀ := by
  intro x hx; change invGammaLowerDom α β x₀ (k + 1) x ≤ invGammaLowerDom α β x₀ (k + 1) x₀
  rw [invGammaLowerDom_eq_const_mul hx₀ k x, invGammaLowerDom_eq_const_mul hx₀ k x₀]
  split_ifs <;> refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  · exact rpow_mul_exp_neg_div_le_of_nonneg (sub_nonneg.mpr hα) (by positivity) hx
  · exact rpow_mul_exp_neg_div_le_of_nonneg (sub_nonneg.mpr hα) hβ hx

/-- **Prop. 4, Case 2 (`α < 3`, `β ≤ (3 - α) * x₀`, `main.tex:451-468`)**: 3-branch argmax. -/
theorem isMaxOn_invGammaLowerDom_of_lt_three_of_le {α β x₀ : ℝ} (hα : α < 3) (hβ : 0 < β)
    (hx₀ : 0 < x₀) (hcase : β ≤ (3 - α) * x₀) (k : ℕ) :
    IsMaxOn (invGammaLowerDom α β x₀ (k + 1)) (Ioc 0 x₀)
      (if x₀ ≤ (2 * (k : ℝ) + 1) * Real.pi / (2 * √(2 * (3 - α))) then x₀
      else if x₀ ≤ (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (8 * β) then
        (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (8 * (3 - α) * x₀)
      else β / (3 - α)) := by
  let c : ℝ := (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2; have hc : 0 < c := by positivity
  have hm : 0 < 3 - α := sub_pos.mpr hα; have ha : α - 3 < 0 := sub_neg.mpr hα
  have hthresh_iff : x₀ ≤ (2 * (k : ℝ) + 1) * Real.pi / (2 * √(2 * (3 - α))) ↔
      x₀ ≤ c / (8 * (3 - α) * x₀) := by
    have hsq : ((2 * (k : ℝ) + 1) * Real.pi / (2 * √(2 * (3 - α)))) ^ 2 = c / (8 * (3 - α)) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; dsimp only [c]; ring
    rw [← sq_le_sq₀ hx₀.le (by positivity), hsq, le_div_iff₀ (by positivity),
      le_div_iff₀ (by positivity)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  intro x hx; change invGammaLowerDom α β x₀ (k + 1) x ≤ _
  rw [invGammaLowerDom_eq_const_mul hx₀ k x, invGammaLowerDom_eq_const_mul hx₀ k _]
  by_cases hbr : x₀ ≤ (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (8 * β) <;>
    simp only [hbr, ↓reduceIte] <;> refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  · have hmax := rpow_mul_exp_neg_div_le_of_neg ha
      (d := (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (8 * x₀)) (by positivity) hx₀ hx
    rw [show (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (8 * x₀) / -(α - 3) =
        c / (8 * (3 - α) * x₀) by
      rw [show -(α - 3) = 3 - α by ring]; dsimp only [c]; field_simp [hx₀.ne', hm.ne']] at hmax
    by_cases h1 : x₀ ≤ (2 * (k : ℝ) + 1) * Real.pi / (2 * √(2 * (3 - α)))
    · rw [min_eq_left (hthresh_iff.mp h1)] at hmax; simpa only [h1, ↓reduceIte] using hmax
    · rw [min_eq_right (not_le.mp fun h ↦ h1 (hthresh_iff.mpr h)).le] at hmax
      simpa only [h1, hbr, ↓reduceIte] using hmax
  · have h1 : ¬ (x₀ ≤ (2 * (k : ℝ) + 1) * Real.pi / (2 * √(2 * (3 - α)))) := fun h ↦
      hbr ((hthresh_iff.mp h).trans
        (div_le_div_of_nonneg_left hc.le (by positivity) (by nlinarith)))
    have hmax := rpow_mul_exp_neg_div_le_of_neg ha hβ hx₀ hx
    rw [show -(α - 3) = 3 - α by ring, min_eq_right ((div_le_iff₀' hm).mpr hcase)] at hmax
    simpa only [h1, hbr, ↓reduceIte] using hmax

/-- **Prop. 4, Case 3 (`α < 3`, `(3 - α) * x₀ < β`, sharp repair of `main.tex:474`)**:
in both branches of `invGammaLowerDom`, the argmax on `(0, x₀]` is `x₀` (never `β / (3 - α)`). -/
theorem isMaxOn_invGammaLowerDom_of_lt_three_of_lt {α β x₀ : ℝ} (hα : α < 3) (hβ : 0 < β)
    (hx₀ : 0 < x₀) (hcase : (3 - α) * x₀ < β) (k : ℕ) :
    IsMaxOn (invGammaLowerDom α β x₀ (k + 1)) (Ioc 0 x₀) x₀ := by
  have ha : α - 3 < 0 := sub_neg.mpr hα
  have hm : 0 < 3 - α := sub_pos.mpr hα
  intro x hx; change invGammaLowerDom α β x₀ (k + 1) x ≤ invGammaLowerDom α β x₀ (k + 1) x₀
  rw [invGammaLowerDom_eq_const_mul hx₀ k x, invGammaLowerDom_eq_const_mul hx₀ k x₀]
  split_ifs with hbr <;> refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  · have hxp : x₀ ≤ (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (8 * x₀) / (-(α - 3)) := by
      rw [show -(α - 3) = 3 - α by ring, le_div_iff₀' hm, le_div_iff₀ (by positivity)]
      nlinarith [(le_div_iff₀ (by positivity : 0 < 8 * β)).mp hbr]
    exact (rpow_mul_exp_neg_div_le_of_neg ha (by positivity) hx₀ hx).trans_eq
      (by rw [min_eq_left hxp])
  · have hxp : x₀ ≤ β / (-(α - 3)) := by
      rw [show -(α - 3) = 3 - α by ring, le_div_iff₀' hm]; exact hcase.le
    exact (rpow_mul_exp_neg_div_le_of_neg ha hβ hx₀ hx).trans_eq (by rw [min_eq_left hxp])

/-- **Proposition 4 (`\label{prop4}`, `main.tex:389-492`)**: for all `α, β : ℝ` and `x₀ > 0`,
`∑_{k=1}^∞ invGammaLowerTerm α β k x` converges uniformly on `(0, x₀]`. -/
theorem prop4_tendstoUniformlyOn_invGammaLowerTerm (α β : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    TendstoUniformlyOn (fun n x ↦ ∑ k ∈ Finset.range n, invGammaLowerTerm α β (k + 1) x)
      (fun x ↦ ∑' k : ℕ, invGammaLowerTerm α β (k + 1) x) atTop (Ioc 0 x₀) := by
  let β' : ℝ := max β 1; have hβ' : 0 < β' := zero_lt_one.trans_le (le_max_right β 1)
  let u : ℕ → ℝ := fun k ↦ ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 4) * x₀ ^ (α - 3) *
    Real.exp (β' / x₀ - ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x₀ ^ 2))
  have hu : Summable u := ((summable_odd_pow_mul_exp_neg_sq 2 (c := Real.pi ^ 2 / (8 * x₀ ^ 2))
      (by positivity)).mul_left ((Real.pi ^ 2 / 4) * x₀ ^ (α - 3) * Real.exp (β' / x₀))).congr
    fun k ↦ by
      dsimp only [u]; rw [Real.exp_sub, div_eq_mul_inv (Real.exp _), ← Real.exp_neg]; ring_nf
  refine tendstoUniformlyOn_tsum_nat_eventually hu ?_
  let T : ℝ := max (2 * x₀ / Real.pi)
    (max (√(8 * β' * x₀) / Real.pi) (√(8 * max 1 (3 - α) * x₀ ^ 2) / Real.pi))
  obtain ⟨K, hK⟩ := exists_nat_gt T
  filter_upwards [eventually_ge_atTop K] with k hk x hx
  have hx_pos : 0 < x := hx.1
  have hkT : T < 2 * (k : ℝ) + 1 := by
    linarith [show (K : ℝ) ≤ k from Nat.cast_le.mpr hk, show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  let c : ℝ := (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2
  have hA_sq : ∀ {A : ℝ}, 0 ≤ A → A / Real.pi < 2 * (k : ℝ) + 1 → A ^ 2 ≤ c := fun hA hlt ↦
    (pow_le_pow_left₀ hA ((div_lt_iff₀ Real.pi_pos).mp hlt).le 2).trans_eq (by dsimp only [c]; ring)
  have h4x : 4 * x ^ 2 ≤ c := by
    have h1 := hA_sq (by positivity) ((le_max_left _ _).trans_lt hkT)
    nlinarith [sq_le_sq' (by linarith [hx_pos]) hx.2]
  have h2 : x₀ ≤ c / (8 * β') := by
    have h1 := hA_sq (Real.sqrt_nonneg _)
      (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hkT)
    rw [Real.sq_sqrt (by positivity)] at h1; exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hpre : 0 ≤ ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) * x ^ (α - 1) :=
    mul_nonneg (sub_nonneg.mpr ((one_le_div (by positivity : 0 < 4 * x ^ 2)).mpr h4x))
      (Real.rpow_nonneg hx_pos.le _)
  have hβ_le : |invGammaLowerTerm α β (k + 1) x| ≤ invGammaLowerTerm α β' (k + 1) x := by
    rw [invGammaLowerTerm_succ_eq, invGammaLowerTerm_succ_eq,
      abs_of_nonneg (mul_nonneg hpre (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [div_le_div_of_nonneg_right (le_max_left β 1) hx_pos.le])) hpre
  have hmax : invGammaLowerDom α β' x₀ (k + 1) x ≤ invGammaLowerDom α β' x₀ (k + 1) x₀ := by
    rcases le_or_gt 3 α with hα | hα
    · exact isMaxOn_invGammaLowerDom_of_three_le hα hβ' hx₀ k hx
    · rcases le_or_gt β' ((3 - α) * x₀) with hle | hlt
      · have h3 := hA_sq (Real.sqrt_nonneg _)
          (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hkT)
        rw [Real.sq_sqrt (by positivity)] at h3
        have hthresh : x₀ ≤ (2 * (k : ℝ) + 1) * Real.pi / (2 * √(2 * (3 - α))) := by
          have hm : 0 < 3 - α := sub_pos.mpr hα
          refine (sq_le_sq₀ hx₀.le (by positivity)).mp ?_
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
          nlinarith [le_max_right (1 : ℝ) (3 - α), sq_nonneg x₀]
        simpa only [hthresh, ↓reduceIte] using
          isMaxOn_iff.mp (isMaxOn_invGammaLowerDom_of_lt_three_of_le hα hβ' hx₀ hle k) x hx
      · exact isMaxOn_invGammaLowerDom_of_lt_three_of_lt hα hβ' hx₀ hlt k hx
  refine Real.norm_eq_abs _ ▸ (hβ_le.trans
    ((invGammaLowerTerm_le_invGammaLowerDom α hβ' hx₀ hx k).trans hmax)).trans_eq ?_
  rw [invGammaLowerDom_def, show (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2 * Real.pi ^ 2 = c by
    dsimp only [c]; push_cast; ring, ite_eq_left h2]
  dsimp only [u, c]; congr 2; field_simp [hx₀.ne']

/-- **Eq. (7) limit (`main.tex:316, 493-495`)**: `kolmogorovPDF x / g(x) → 0` as `x → 0⁺`. -/
theorem tendsto_kolmogorovPDF_div_inverseGammaPDFReal_nhdsGT {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) :
    Tendsto (fun x ↦ kolmogorovPDF x / inverseGammaPDFReal α β x) (𝓝[>] 0) (𝓝 0) := by
  have hsum_lim : Tendsto (fun x ↦ ∑' k : ℕ, invGammaLowerTerm α β (k + 1) x) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_tsum_of_tendstoUniformlyOn_Ioc zero_lt_one
      (prop4_tendstoUniformlyOn_invGammaLowerTerm α β zero_lt_one) fun k ↦ ?_
    let c : ℝ := (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8
    have hdiff := ((tendsto_rpow_mul_exp_neg_div_sq_add_div_nhdsGT (α - 3) β
      (by positivity : 0 < c)).const_mul ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 4)).sub
      (tendsto_rpow_mul_exp_neg_div_sq_add_div_nhdsGT (α - 1) β (by positivity : 0 < c))
    rw [mul_zero, sub_zero] at hdiff; refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [invGammaLowerTerm_succ_eq, sub_mul, sub_mul, one_mul,
      show -((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2) + β / x = -c / x ^ 2 + β / x by
        dsimp only [c]; ring]
    congr 1; rw [div_eq_mul_inv ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) (4 * x ^ 2),
      mul_assoc _ (4 * x ^ 2)⁻¹, inv_four_sq_mul_rpow α hx]; ring_nf
  have htot := hsum_lim.const_mul (√(2 * Real.pi) * Real.Gamma α / β ^ α)
  rw [mul_zero] at htot; refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [kolmogorovPDF_eq_kolmogorovPDF₂, kolmogorovPDF₂_div_inverseGammaPDFReal hα hβ hx]

/-- **Proof-step disproof (`main.tex:402, 430`)**: at `x = 4, k = 1`, `|h_1(4)| > a_1(4)`. -/
theorem invGammaLowerTerm_abs_gt_paper_bound (α β : ℝ) :
    ((2 * (1 : ℝ) - 1) ^ 2 * Real.pi ^ 2 / 4) * (4 : ℝ) ^ (α - 3) *
        Real.exp (-Real.pi ^ 2 / 128 + β / 4) <
      |invGammaLowerTerm α β 1 4| := by
  rw [invGammaLowerTerm_def]; push_cast
  have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hcoeff_neg : (2 * (1 : ℝ) - 1) ^ 2 * Real.pi ^ 2 / (4 * (4 : ℝ) ^ 2) - 1 < 0 := by linarith
  have hpow : (4 : ℝ) ^ (α - 1) = 16 * (4 : ℝ) ^ (α - 3) := by
    rw [show α - 1 = 2 + (α - 3) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 4),
      Real.rpow_two]; norm_num
  rw [show -((2 * (1 : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (8 * (4 : ℝ) ^ 2) + β / 4 =
      -Real.pi ^ 2 / 128 + β / 4 by ring, abs_mul, abs_mul, abs_of_neg hcoeff_neg,
    abs_of_nonneg (Real.rpow_nonneg (by norm_num) _), abs_of_nonneg (Real.exp_pos _).le, hpow]
  linarith [mul_lt_mul_of_pos_right (by linarith : (2 * (1 : ℝ) - 1) ^ 2 * Real.pi ^ 2 / 4 <
    -((2 * (1 : ℝ) - 1) ^ 2 * Real.pi ^ 2 / (4 * (4 : ℝ) ^ 2) - 1) * 16)
    (by positivity : 0 < (4 : ℝ) ^ (α - 3) * Real.exp (-Real.pi ^ 2 / 128 + β / 4))]

/-- Proof-step universal negation of `|h_k(x)| ≤ a_k(x)` (`main.tex:402, 430`). -/
theorem not_invGammaLowerTerm_abs_le_paper_bound :
    ¬ (∀ (α β x₀ x : ℝ) (k : ℕ), 0 < α → 0 < β → 0 < x₀ → x ∈ Ioc 0 x₀ → 1 ≤ k →
      |invGammaLowerTerm α β k x| ≤
        ((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2 / 4) * x ^ (α - 3) *
          Real.exp (-((2 * (k : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2) + β / x)) := by
  intro h
  have hbad := h 1 1 4 4 1 zero_lt_one zero_lt_one (by norm_num) ⟨by norm_num, le_rfl⟩ le_rfl
  have hgt := invGammaLowerTerm_abs_gt_paper_bound 1 1; norm_num at hbad hgt; linarith

/-- **Proof-step disproof (`main.tex:474`)**: in Case 3, `β / (3 - α) ∉ (0, x₀]` and argmax is
`x₀`. -/
theorem invGammaLowerDom_case3_argmax_outside_domain {α β x₀ : ℝ} (hα : α < 3) (hβ : 0 < β)
    (hx₀ : 0 < x₀) (hcase : (3 - α) * x₀ < β) (k : ℕ) :
    β / (3 - α) ∉ Ioc 0 x₀ ∧ IsMaxOn (invGammaLowerDom α β x₀ (k + 1)) (Ioc 0 x₀) x₀ := by
  refine ⟨fun hmem ↦ ?_, isMaxOn_invGammaLowerDom_of_lt_three_of_lt hα hβ hx₀ hcase k⟩
  linarith [(div_le_iff₀' (sub_pos.mpr hα)).mp hmem.2]

/-! ### 4. Admissibility of the Inverse-Gamma Proposal and Rejection Exactness -/

/-- Likelihood-ratio weight `kolmogorovPDF x / inverseGammaPDFReal α β x` (`0` for `x ≤ 0`). -/
noncomputable def invGammaWeight (α β x : ℝ) : ℝ :=
  if 0 < x then kolmogorovPDF x / inverseGammaPDFReal α β x else 0

/-- Unfolding lemma for `invGammaWeight`. -/
theorem invGammaWeight_def (α β x : ℝ) : invGammaWeight α β x =
    if 0 < x then kolmogorovPDF x / inverseGammaPDFReal α β x else 0 := by rw [invGammaWeight]

/-- On `(0, ∞)`, `invGammaWeight α β x` equals `kolmogorovPDF x / inverseGammaPDFReal α β x`. -/
@[simp, grind =] theorem invGammaWeight_of_pos {α β x : ℝ} (hx : 0 < x) :
    invGammaWeight α β x = kolmogorovPDF x / inverseGammaPDFReal α β x := by
  rw [invGammaWeight_def, ite_eq_left hx]

/-- On `(-∞, 0]`, `invGammaWeight α β x` is `0`. -/
@[simp, grind =] theorem invGammaWeight_of_nonpos {α β x : ℝ} (hx : x ≤ 0) :
    invGammaWeight α β x = 0 := by rw [invGammaWeight_def, ite_eq_right (not_lt.mpr hx)]

private theorem invGammaWeight_nonneg (α β x : ℝ) : 0 ≤ invGammaWeight α β x :=
  (le_or_gt x 0).elim (fun hx ↦ by rw [invGammaWeight_of_nonpos hx]) fun hx ↦ by
    rw [invGammaWeight_of_pos hx]; exact div_nonneg (kolmogorovPDF_nonneg x)
      (inverseGammaPDFReal_nonneg α β x)

private theorem measurable_invGammaWeight (α β : ℝ) : Measurable (invGammaWeight α β) :=
  Measurable.ite measurableSet_Ioi
    (measurable_kolmogorovPDF.div (measurable_inverseGammaPDFReal α β)) measurable_const

private theorem continuousOn_invGammaWeight_Ioi {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ContinuousOn (invGammaWeight α β) (Ioi 0) := by
  have hcont_ig : ContinuousOn (inverseGammaPDFReal α β) (Ioi 0) :=
    (continuousOn_of_forall_continuousAt fun x (hx : 0 < x) ↦
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx.ne'))).mul
        (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div continuousAt_id hx.ne'))).congr
      fun _ hx ↦ inverseGammaPDFReal_of_pos hα hβ hx
  refine (continuousOn_kolmogorovPDF_Ioi.div hcont_ig fun x (hx : 0 < x) ↦ ?_).congr
    fun _ hx ↦ invGammaWeight_of_pos hx
  rw [inverseGammaPDFReal_of_pos hα hβ hx]; have hG := Real.Gamma_pos_of_pos hα; positivity

private theorem inverseGammaPDFReal_mul_invGammaWeight {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : ℝ) : inverseGammaPDFReal α β x * invGammaWeight α β x = kolmogorovPDF x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [inverseGammaPDFReal_of_nonpos hx, kolmogorovPDF_of_nonpos hx, zero_mul]
  · have hg_pos : 0 < inverseGammaPDFReal α β x := by
      rw [inverseGammaPDFReal_of_pos hα hβ hx]; have hG := Real.Gamma_pos_of_pos hα; positivity
    rw [invGammaWeight_of_pos hx, mul_div_cancel₀ _ hg_pos.ne']

private theorem inverseGammaMeasure_eq_withDensity_ofReal (α β : ℝ) :
    inverseGammaMeasure α β =
      volume.withDensity fun x ↦ ENNReal.ofReal (inverseGammaPDFReal α β x) := by
  rw [inverseGammaMeasure_eq_withDensity α β]; congr 1; exact funext (inverseGammaPDF_eq_ofReal α β)

/-- **Admissibility (`main.tex:138-140, 296-299, 497`)**: finite envelope exists on `(0, ∞)`. -/
theorem exists_isRejectionEnvelope_invGamma {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ M : ℝ, IsRejectionEnvelope (Ioi 0) (invGammaWeight α β) M := by
  obtain ⟨a, ha_pos, ha_bd⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
    (((tendsto_kolmogorovPDF_div_inverseGammaPDFReal_nhdsGT hα hβ).eventually
      (Metric.ball_mem_nhds 0 zero_lt_one)).mono fun _ hx ↦ by rwa [Real.dist_eq, sub_zero] at hx)
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
    (((tendsto_kolmogorovPDF_div_inverseGammaPDFReal_atTop hα hβ).eventually
      (Metric.ball_mem_nhds 0 zero_lt_one)).mono fun _ hx ↦ by rwa [Real.dist_eq, sub_zero] at hx)
  let b : ℝ := max (a + 1) b₀
  have hab : a ≤ b := by dsimp only [b]; linarith [le_max_left (a + 1) b₀]
  have hmid := isRejectionEnvelope_supRejectionEnvelope_of_isCompact isCompact_Icc
    ((continuousOn_invGammaWeight_Ioi hα hβ).mono fun _ hx ↦ ha_pos.trans_le hx.1)
    ⟨a, ⟨le_rfl, hab⟩, by
      rw [invGammaWeight_of_pos ha_pos, inverseGammaPDFReal_of_pos hα hβ ha_pos]
      have hk := kolmogorovPDF_pos ha_pos; have hG := Real.Gamma_pos_of_pos hα; positivity⟩
  let M : ℝ := max 1 (supRejectionEnvelope (Icc a b) (invGammaWeight α β))
  refine ⟨M, zero_lt_one.trans_le (le_max_left _ _), fun x (hx : 0 < x) ↦ ?_⟩
  rcases lt_or_ge x a with hxa | hax
  · rw [invGammaWeight_of_pos hx]; exact (ha_bd ⟨hx, hxa⟩).le.trans (le_max_left _ _)
  · exact (le_or_gt x b).elim (fun hxb ↦ (hmid.2 x ⟨hax, hxb⟩).trans (le_max_right _ _))
      fun hbx ↦ by
        rw [invGammaWeight_of_pos hx]
        exact (hb₀ x ((le_max_right (a + 1) b₀).trans hbx.le)).le.trans (le_max_left _ _)

/-- An envelope on `(0, ∞)` is an a.e. envelope under `inverseGammaMeasure α β`. -/
theorem isAERejectionEnvelope_invGamma {α β M : ℝ}
    (hEnv : IsRejectionEnvelope (Ioi 0) (invGammaWeight α β) M) :
    IsAERejectionEnvelope (inverseGammaMeasure α β) (invGammaWeight α β) M :=
  ⟨hEnv.1, (ae_pos_inverseGammaMeasure α β).mono fun x hx ↦ hEnv.2 x hx⟩

/-- **Acceptance rate (`main.tex:140, 152, 497`)**: for `α > 0`, `β > 0`, and envelope `M` on
`(0, ∞)`, `rejectionAcceptProb (inverseGammaMeasure α β) (invGammaWeight α β) M = M⁻¹`. -/
theorem rejectionAcceptProb_invGamma_eq {α β M : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hEnv : IsRejectionEnvelope (Ioi 0) (invGammaWeight α β) M) :
    rejectionAcceptProb (inverseGammaMeasure α β) (invGammaWeight α β) M = M⁻¹ := by
  let _ : IsProbabilityMeasure (inverseGammaMeasure α β) :=
    isProbabilityMeasure_inverseGammaMeasure hα hβ
  rw [rejectionAcceptProb_eq (measurable_invGammaWeight α β) (isAERejectionEnvelope_invGamma hEnv)]
  have hint : ∫ x, |invGammaWeight α β x| ∂inverseGammaMeasure α β = 1 := by
    rw [inverseGammaMeasure_eq_withDensity_ofReal α β,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_inverseGammaPDFReal α β).aemeasurable
        (ae_of_all _ (inverseGammaPDFReal_nonneg α β))]
    simp_rw [smul_eq_mul, fun x ↦ abs_of_nonneg (invGammaWeight_nonneg α β x),
      inverseGammaPDFReal_mul_invGammaWeight hα hβ]
    exact integral_kolmogorovPDF_eq_one
  rw [hint, mul_one]

/-- **Von Neumann rejection-sampling exactness (`main.tex:142-152, 497`)**: accepted samples
from `inverseGammaMeasure α β` with weight `invGammaWeight α β` follow `kolmogorovMeasure`. -/
theorem rejectionAcceptedLaw_invGamma_eq_kolmogorovMeasure {α β M : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hEnv : IsRejectionEnvelope (Ioi 0) (invGammaWeight α β) M) :
    rejectionAcceptedLaw (inverseGammaMeasure α β) (invGammaWeight α β) M =
      kolmogorovMeasure := by
  rw [rejectionAcceptedLaw_eq_rejectionTargetMeasure (measurable_invGammaWeight α β)
    (isAERejectionEnvelope_invGamma hEnv)]
  have hmeas_w : Measurable fun x ↦ ENNReal.ofReal |invGammaWeight α β x| :=
    (continuous_abs.measurable.comp (measurable_invGammaWeight α β)).ennreal_ofReal
  have hdens : ∀ s : Set ℝ, MeasurableSet s →
      ∫⁻ x in s, ENNReal.ofReal |invGammaWeight α β x| ∂inverseGammaMeasure α β =
        kolmogorovMeasure s := fun s hs ↦ by
    rw [inverseGammaMeasure_eq_withDensity_ofReal α β,
      setLIntegral_withDensity_eq_setLIntegral_mul _
        (measurable_inverseGammaPDFReal α β).ennreal_ofReal hmeas_w hs,
      kolmogorovMeasure_def, withDensity_apply _ hs]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    dsimp only [Pi.mul_apply]; rw [abs_of_nonneg (invGammaWeight_nonneg α β x),
      ← ENNReal.ofReal_mul (inverseGammaPDFReal_nonneg α β x),
      inverseGammaPDFReal_mul_invGammaWeight hα hβ]
  have hZ : ∫⁻ x, ENNReal.ofReal |invGammaWeight α β x| ∂inverseGammaMeasure α β = 1 := by
    rw [← setLIntegral_univ, hdens univ MeasurableSet.univ, measure_univ]
  ext s hs; rw [rejectionTargetMeasure_apply _ _ hs, hZ, inv_one, one_mul, hdens s hs]

end Papers.arxiv_2208_13598
