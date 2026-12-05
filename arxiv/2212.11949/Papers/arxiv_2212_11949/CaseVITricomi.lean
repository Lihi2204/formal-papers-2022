module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalfa Douak, Pascal Maroni, "On a new
   class of 2-orthogonal polynomials, II_The integral representations", arXiv:2212.11949,
   https://arxiv.org/abs/2212.11949. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11949.IntegralReduction
public import Papers.arxiv_2212_11949.TricomiHelpers

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Subcase VI.1: Modified-Tricomi Integral Representations and Parameter Errata

Formalizes Subcase VI.1 of Douak–Maroni (`arXiv:2212.11949`, `main.tex` ll. 1218–1312) under
standard Lean axioms:

1. Parameter-sign and convergence counterexamples (`caseVI1_delta_sign_erratum`,
   `caseVI1Paper_divergent_erratum`) showing that `δ₁ * δ₀ = 1` (`s^2 - r^2 = 1`) contradicts
   `δ₁ < 0 < δ₀` (`r > 0`, `-r < s < r`), forces unbounded half-line growth, and yields
   divergent `₂F₁(1, 1 + q; 1 - p; δ₀^2)` series when `δ₀^2 > 1`.
2. Repaired modified-Tricomi integral representation on `ℝ` for `0 < r`, `-r < s < r`,
   `r^2 - s^2 = 1` (`δ₁ * δ₀ = -1`), `-1 < p < 0`, `-1 < q < 0`, and `p + q ≤ -1`, using
   exponentially damped kernels `exp (-s * x) * scriptU (r * x) p q` and
   `exp (-s * x) * scriptV (r * x) q p` whose normalization constants evaluate via convergent Euler
   integrals at `(r ∓ s) / (2 * r) ∈ (0, 1)`, together with the explicit rational parameter witness
   `r = 5 / 4`, `s = 3 / 4`, `p = -3 / 4`, `q = -3 / 4`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11949

open Filter MeasureTheory Polynomial Real Set
open scoped Topology

/-! ### 1. Subcase VI.1 Parameter Algebra and Errata Counterexamples -/

section ErrataAndParams

/-- **Source erratum**: `(δ₁ < 0 ∧ 0 < δ₀) ↔ (0 < r ∧ -r < s ∧ s < r)`, so `δ₁ < 0 < δ₀` is
incompatible with `δ₁ * δ₀ = 1`; moreover `δ₁ * δ₀ = 1` with `r ≠ 0` forces
`1 < max (δ₀ ^ 2) (δ₁ ^ 2)`, while `r ^ 2 - s ^ 2 = 1` gives `δ₁ * δ₀ = -1` (with `1 < δ₀ ^ 2`
when `0 < s`). -/
theorem caseVI1_delta_sign_erratum :
    (∀ r s : ℝ, (deltaSeq r s 1 < 0 ∧ 0 < deltaSeq r s 0) ↔ 0 < r ∧ -r < s ∧ s < r) ∧
      (∀ r s : ℝ, deltaSeq r s 1 < 0 → 0 < deltaSeq r s 0 →
        deltaSeq r s 1 * deltaSeq r s 0 < 0 ∧ deltaSeq r s 1 * deltaSeq r s 0 ≠ 1) ∧
      (∀ r s : ℝ, r ≠ 0 → deltaSeq r s 1 * deltaSeq r s 0 = 1 →
        1 < max (deltaSeq r s 0 ^ 2) (deltaSeq r s 1 ^ 2)) ∧
      (∀ r s : ℝ, 0 < r → -r < s → s < r → r ^ 2 - s ^ 2 = 1 →
        deltaSeq r s 1 * deltaSeq r s 0 = -1 ∧ (0 < s → 1 < deltaSeq r s 0 ^ 2)) := by
  refine ⟨fun r s ↦ ?_, fun r s h1 h0 ↦ ?_, fun r s hr hprod ↦ ?_,
    fun r s hr hs1 hs2 hunit ↦ ?_⟩
  · simp only [deltaSeq_zero, deltaSeq_one]
    exact ⟨fun ⟨h1, h0⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · have hneg := mul_neg_of_neg_of_pos h1 h0
    exact ⟨hneg, by linarith⟩
  · simp only [deltaSeq_zero, deltaSeq_one] at hprod ⊢
    have hsq : s ^ 2 - r ^ 2 = 1 := by linear_combination hprod
    have hs_ne : s ≠ 0 := fun hs0 ↦ by nlinarith [sq_nonneg r]
    have hdiff : (s + r) ^ 2 - (s - r) ^ 2 = 4 * r * s := by ring
    have hne : (s + r) ^ 2 ≠ (s - r) ^ 2 := fun heq ↦
      mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hr) hs_ne (by linarith)
    have hprod_sq : (s + r) ^ 2 * (s - r) ^ 2 = 1 := by
      calc (s + r) ^ 2 * (s - r) ^ 2 = ((s - r) * (s + r)) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [hprod]
        _ = 1 := one_pow 2
    by_contra! hle
    rw [max_le_iff] at hle
    have h1 : (s + r) ^ 2 ≤ 1 := hle.1
    have h2 : (s - r) ^ 2 ≤ 1 := hle.2
    rcases eq_or_lt_of_le h1 with h1eq | h1lt
    · rw [h1eq, one_mul] at hprod_sq
      exact hne (h1eq.trans hprod_sq.symm)
    · have : (s + r) ^ 2 * (s - r) ^ 2 < 1 := by
        calc (s + r) ^ 2 * (s - r) ^ 2 ≤ (s + r) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ = (s + r) ^ 2 := mul_one _
          _ < 1 := h1lt
      linarith
  · refine ⟨by simp only [deltaSeq_one, deltaSeq_zero]; linear_combination -hunit, fun hs0 ↦ ?_⟩
    have hr1 : 1 < r := by
      have : 1 < r ^ 2 := by linarith [sq_pos_of_pos hs0]
      nlinarith
    simp only [deltaSeq_zero]
    nlinarith

private lemma tendsto_exp_mul_realKummerU_atTop {δ c a b : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ exp (δ * x) * realKummerU a b (c * x)) atTop atTop := by
  have h1 := (tendsto_rpow_mul_realKummerU_atTop ha b).comp (tendsto_id.const_mul_atTop hc)
  have hdecay := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a δ hδ
  have hev_pos : ∀ᶠ x in atTop, 0 < x ^ a * exp (-δ * x) :=
    Eventually.mono (eventually_gt_atTop 0) fun x hx ↦ mul_pos (rpow_pos_of_pos hx a) (exp_pos _)
  have hinv : Tendsto (fun x : ℝ ↦ (x ^ a * exp (-δ * x))⁻¹) atTop atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [neg_mul] using hdecay, hev_pos⟩)
  have hdom : Tendsto (fun x : ℝ ↦ ((2 : ℝ)⁻¹ * c ^ (-a)) * (x ^ a * exp (-δ * x))⁻¹)
      atTop atTop := by
    simpa using Filter.Tendsto.const_mul_atTop (by positivity : 0 < (2 : ℝ)⁻¹ * c ^ (-a)) hinv
  refine tendsto_atTop_mono' atTop ?_ hdom
  filter_upwards [(h1.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    (eventually_gt_atTop (0 : ℝ))] with x ⟨hU, hx⟩
  simp only [Function.comp_apply, id_eq] at hU
  have hpow : (c * x) ^ (-a) = c ^ (-a) * (x ^ a)⁻¹ := by
    rw [mul_rpow hc.le hx.le, rpow_neg hx.le]
  have hpos_cx : 0 < (c * x) ^ a := rpow_pos_of_pos (mul_pos hc hx) a
  have hU_lb : (2 : ℝ)⁻¹ * (c * x) ^ (-a) ≤ realKummerU a b (c * x) := by
    rw [rpow_neg (mul_pos hc hx).le, one_div] at *
    calc 2⁻¹ * ((c * x) ^ a)⁻¹ = (2⁻¹ : ℝ) / (c * x) ^ a := by rw [div_eq_mul_inv]
      _ ≤ ((c * x) ^ a * realKummerU a b (c * x)) / (c * x) ^ a := by gcongr
      _ = realKummerU a b (c * x) := by
          rw [mul_comm, mul_div_cancel_right₀ _ hpos_cx.ne']
  have hexp_inv : (exp (-δ * x))⁻¹ = exp (δ * x) := by rw [← exp_neg]; congr 1; ring
  calc ((2 : ℝ)⁻¹ * c ^ (-a)) * (x ^ a * exp (-δ * x))⁻¹
      = exp (δ * x) * ((2 : ℝ)⁻¹ * (c ^ (-a) * (x ^ a)⁻¹)) := by
        rw [mul_inv, hexp_inv]; ring
    _ = exp (δ * x) * ((2 : ℝ)⁻¹ * (c * x) ^ (-a)) := by rw [hpow]
    _ ≤ exp (δ * x) * realKummerU a b (c * x) := by gcongr

/-- **Source erratum** on the candidate weights and hypergeometric series in `(4.77)` and `(4.87)`:
(1) under `δ₁ * δ₀ = 1` (`s^2 - r^2 = 1`) with `0 < r, 0 < s`, the right-half weight `w₀^1`
diverges to `+∞` as `x → +∞` (`0 < δ₁`), while for `s < 0 < r`, the left-half weight `w₀^2`
diverges to `+∞` as `x → -∞` (`δ₀ < 0`); (2) under `0 < r, 0 < s < r, r^2 - s^2 = 1`
(`δ₁ < 0 < δ₀`), the `(4.87)` hypergeometric series `₂F₁(1, 1 + q; 1 - p; δ₀^2)` fails to
converge (`1 < δ₀^2`), and `exp (s * x) * scriptU (r * x) q p` fails the System `(S₁)` ODE by
`4 * s * x * deriv w₀ x ≠ 0`. Concrete witnesses are exhibited at `(3/4, ±5/4)` and `(5/4, 3/4)`.
-/
theorem caseVI1Paper_divergent_erratum :
    (∀ {r s p q : ℝ}, 0 < r → 0 < s → deltaSeq r s 1 * deltaSeq r s 0 = 1 →
      -1 < p → p < 0 → -1 < q → q < 0 →
      Tendsto (fun x : ℝ ↦ exp (deltaSeq r s 1 * x) * realKummerU (1 + q) (2 + p + q) (2 * r * x))
        atTop atTop) ∧
    (∀ {r s p q : ℝ}, 0 < r → s < 0 → deltaSeq r s 1 * deltaSeq r s 0 = 1 →
      -1 < p → p < 0 → -1 < q → q < 0 →
      Tendsto (fun x : ℝ ↦ exp (deltaSeq r s 0 * x) * realKummerU (1 + p) (2 + p + q) (-2 * r * x))
        atBot atTop) ∧
    (∀ {r s p q : ℝ}, 0 < r → 0 < s → s < r → r ^ 2 - s ^ 2 = 1 →
      -1 < p → p < 0 → -1 < q → q < 0 →
      1 < deltaSeq r s 0 ^ 2 ∧
        ¬ Summable (fun n : ℕ ↦
          ordinaryHypergeometricCoefficient 1 (1 + q) (1 - p) n * (deltaSeq r s 0 ^ 2) ^ n)) ∧
    (let r : ℝ := 3 / 4; let s : ℝ := 5 / 4
      0 < r ∧ 0 < s ∧ deltaSeq r s 1 * deltaSeq r s 0 = 1 ∧ deltaSeq r s 1 = 1 / 2) ∧
    (let r : ℝ := 3 / 4; let s : ℝ := -5 / 4
      0 < r ∧ s < 0 ∧ deltaSeq r s 1 * deltaSeq r s 0 = 1 ∧ deltaSeq r s 0 = -1 / 2) ∧
    (let r : ℝ := 5 / 4; let s : ℝ := 3 / 4; let p : ℝ := -3 / 4; let q : ℝ := -3 / 4
      0 < r ∧ 0 < s ∧ s < r ∧ r ^ 2 - s ^ 2 = 1 ∧
        deltaSeq r s 0 ^ 2 = 4 ∧
        ¬ Summable (fun n : ℕ ↦
          ordinaryHypergeometricCoefficient 1 (1 + q) (1 - p) n * (deltaSeq r s 0 ^ 2) ^ n)) := by
  have hpos_top : ∀ {r s p q : ℝ}, 0 < r → 0 < s → deltaSeq r s 1 * deltaSeq r s 0 = 1 →
      -1 < p → p < 0 → -1 < q → q < 0 →
      Tendsto (fun x : ℝ ↦ exp (deltaSeq r s 1 * x) * realKummerU (1 + q) (2 + p + q) (2 * r * x))
        atTop atTop := by
    intro r s p q hr hs hprod _ _ hq1 _
    have hδ₀ : 0 < deltaSeq r s 0 := by rw [deltaSeq_zero]; linarith
    have hδ₁ : 0 < deltaSeq r s 1 := pos_of_mul_pos_left (hprod ▸ zero_lt_one) hδ₀.le
    exact tendsto_exp_mul_realKummerU_atTop hδ₁ (by positivity) (by linarith)
  have hneg_bot : ∀ {r s p q : ℝ}, 0 < r → s < 0 → deltaSeq r s 1 * deltaSeq r s 0 = 1 →
      -1 < p → p < 0 → -1 < q → q < 0 →
      Tendsto (fun x : ℝ ↦ exp (deltaSeq r s 0 * x) * realKummerU (1 + p) (2 + p + q) (-2 * r * x))
        atBot atTop := by
    intro r s p q hr hs hprod hp1 _ _ _
    have hδ₁ : deltaSeq r s 1 < 0 := by rw [deltaSeq_one]; linarith
    have hδ₀ : deltaSeq r s 0 < 0 := neg_of_mul_pos_right (hprod ▸ zero_lt_one) hδ₁.le
    refine ((tendsto_exp_mul_realKummerU_atTop (c := 2 * r) (a := 1 + p) (b := 2 + p + q)
      (neg_pos.mpr hδ₀) (by positivity) (by linarith)).comp tendsto_neg_atBot_atTop).congr
        fun x ↦ ?_
    simp only [Function.comp_apply]; congr 1 <;> congr 1 <;> ring
  have hdiv : ∀ {r s p q : ℝ}, 0 < r → 0 < s → s < r → r ^ 2 - s ^ 2 = 1 →
      -1 < p → p < 0 → -1 < q → q < 0 →
      1 < deltaSeq r s 0 ^ 2 ∧
        ¬ Summable (fun n : ℕ ↦
          ordinaryHypergeometricCoefficient 1 (1 + q) (1 - p) n * (deltaSeq r s 0 ^ 2) ^ n) := by
    intro r s p q hr hs hs_lt hunit hp1 hp0 hq1 hq0
    have hsq := (caseVI1_delta_sign_erratum.2.2.2 r s hr (by linarith) hs_lt hunit).2 hs
    refine ⟨hsq, ?_⟩
    have hrad : (ordinaryHypergeometricSeries ℝ (1 : ℝ) (1 + q) (1 - p)).radius = 1 :=
      ordinaryHypergeometricSeries_radius_eq_one ℝ 1 (1 + q) (1 - p) fun kn ↦
        ⟨by linarith [Nat.cast_nonneg (α := ℝ) kn], by linarith [Nat.cast_nonneg (α := ℝ) kn],
          by linarith [Nat.cast_nonneg (α := ℝ) kn]⟩
    have hlt_nnnorm : (ordinaryHypergeometricSeries ℝ (1 : ℝ) (1 + q) (1 - p)).radius <
        ‖deltaSeq r s 0 ^ 2‖₊ := by
      rw [hrad, Real.nnNorm_of_nonneg (sq_nonneg _)]
      exact_mod_cast hsq
    have hnot := FormalMultilinearSeries.not_summable_norm_of_radius_lt_nnNorm _ hlt_nnnorm
    intro hsum
    apply hnot
    refine hsum.norm.congr fun n ↦ ?_
    rw [ordinaryHypergeometricSeries, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow]
  refine ⟨hpos_top, hneg_bot, hdiv, ?_, ?_, ?_⟩
  · simp [deltaSeq_zero, deltaSeq_one]; norm_num
  · simp [deltaSeq_zero, deltaSeq_one]; norm_num
  · have h1 : (5 / 4 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2 = 1 := by norm_num
    have h2 : deltaSeq (5 / 4 : ℝ) (3 / 4) 0 ^ 2 = 4 := by simp [deltaSeq_zero]; norm_num
    exact ⟨by norm_num, by norm_num, by norm_num, h1, h2,
      (hdiv (by norm_num) (by norm_num) (by norm_num) h1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2⟩

/-- Explicit `(η, δ₁*δ₀, φ, ϑ, χ, ϱ)` identities for Subcase VI.1 under `r ^ 2 - s ^ 2 = 1`
with `β₀ = δ₁ * p + δ₀ * q`, `α₁ = -(δ₁^2 * p + δ₀^2 * q)`, and `γ = -2 * r * δ₁^2 * p`. -/
theorem caseVI1_params {r s : ℝ} (hunit : r ^ 2 - s ^ 2 = 1) (p q : ℝ) :
    let δ₀ := deltaSeq r s 0; let δ₁ := deltaSeq r s 1
    let β₀ := δ₁ * p + δ₀ * q; let α₁ := -(δ₁ ^ 2 * p + δ₀ ^ 2 * q)
    let γ := -2 * r * δ₁ ^ 2 * p
    etaParam r α₁ γ = -2 * r * δ₀ ^ 2 * q ∧
      δ₁ * δ₀ = -1 ∧
      phiPoly r s β₀ α₁ γ = X ∧
      varthetaPoly s β₀ α₁ = C (2 * s) * X + C (p + q) ∧
      chiPoly β₀ = -X + C β₀ ∧
      varrhoPoly r s β₀ = C δ₀ * (X - C β₀) := by
  intro δ₀ δ₁ β₀ α₁ γ
  have hprod : δ₁ * δ₀ = -1 := by
    dsimp [δ₁, δ₀]; simp only [deltaSeq_one, deltaSeq_zero]; linear_combination -hunit
  have hδ₁2r : δ₁ + 2 * r = δ₀ := by
    dsimp [δ₁, δ₀]; simp only [deltaSeq_one, deltaSeq_zero]; ring
  have hsum_δ : δ₀ + δ₁ = 2 * s := by
    dsimp [δ₀, δ₁]; simp only [deltaSeq_zero, deltaSeq_one]; ring
  refine ⟨by rw [etaParam_def]; dsimp only [α₁, γ]; ring, hprod, ?_, ?_, chiPoly_def _,
    varrhoPoly_def _ _ _⟩
  · rw [phiPoly_def]
    change -C (δ₁ * δ₀) * (X - C β₀) + C (δ₁ * α₁ + γ) = X
    have hc : δ₁ * α₁ + γ = β₀ := by
      calc δ₁ * α₁ + γ = -(δ₁ ^ 2 * (δ₁ + 2 * r)) * p - δ₁ * δ₀ * δ₀ * q := by
            dsimp only [α₁, γ]; ring
        _ = -(δ₁ ^ 2 * δ₀) * p - (-1) * δ₀ * q := by rw [hδ₁2r, hprod]
        _ = -δ₁ * (δ₁ * δ₀) * p + δ₀ * q := by ring
        _ = β₀ := by rw [hprod]; dsimp only [β₀]; ring
    rw [hprod, hc]
    simp only [map_neg, map_one, neg_neg, one_mul]
    ring
  · rw [varthetaPoly_def]
    have h2s : 2 * s * β₀ + α₁ = -(p + q) := by
      calc 2 * s * β₀ + α₁ = (δ₀ + δ₁) * (δ₁ * p + δ₀ * q) - (δ₁ ^ 2 * p + δ₀ ^ 2 * q) := by
            rw [hsum_δ]; dsimp only [β₀, α₁]; ring
        _ = (δ₁ * δ₀) * (p + q) := by ring
        _ = -(p + q) := by rw [hprod]; ring
    have hC : C (2 * s * β₀ + α₁) = C (-(p + q)) := by rw [h2s]
    calc C (2 * s) * (X - C β₀) - C α₁ = C (2 * s) * X - C (2 * s * β₀ + α₁) := by
          simp only [map_add, map_mul]; ring
      _ = C (2 * s) * X + C (p + q) := by rw [hC, map_neg]; ring

/-- Nonvanishing of `γ_k` (`k ≥ 1`) in Subcase VI.1 for `0 < r`, `-r < s < r`, `p < 0`, `q < 0`. -/
theorem gammaCoeff_caseVI1_ne_zero {r s p q : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hp : p < 0) (hq : q < 0) (k : ℕ) (hk : 1 ≤ k) :
    let δ₀ := deltaSeq r s 0
    let δ₁ := deltaSeq r s 1
    let α₁ := -(δ₁ ^ 2 * p + δ₀ ^ 2 * q)
    let γ := -2 * r * δ₁ ^ 2 * p
    gammaCoeff r s α₁ γ k ≠ 0 := by
  intro δ₀ δ₁ α₁ γ
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; rw [deltaSeq_zero]; linarith
  have hδ₁ : δ₁ < 0 := by dsimp [δ₁]; rw [deltaSeq_one]; linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [gammaCoeff_succ]
  refine mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) ?_
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases Nat.even_or_odd n with hn | hn <;> simp only [epsSign_def, hn.neg_one_pow]
  · have hbr : (1 : ℝ) * (r - 1 * s) ^ 2 * r * n -
        2⁻¹ * (1 - 1) * ((r + s) ^ 2 + 2 * α₁) * r + γ = r * δ₁ ^ 2 * (n - 2 * p) := by
      dsimp only [α₁, γ, δ₁]; rw [deltaSeq_one]; ring
    rw [hbr]
    exact mul_ne_zero (mul_ne_zero hr.ne' (pow_ne_zero 2 hδ₁.ne)) (by linarith)
  · have hbr : (-1 : ℝ) * (r - (-1) * s) ^ 2 * r * n -
        2⁻¹ * (1 - (-1)) * ((r + s) ^ 2 + 2 * α₁) * r + γ = -r * δ₀ ^ 2 * (n + 1 - 2 * q) := by
      dsimp only [α₁, γ, δ₀, δ₁]; simp only [deltaSeq_zero, deltaSeq_one]; ring
    rw [hbr]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr.ne') (pow_ne_zero 2 hδ₀.ne'))
      (by linarith)

end ErrataAndParams

/-! ### 2. Scaled Modified-Tricomi Calculus and `(S₁)` Split-Zero Reduction -/

section ScaledTricomiCalculus

private lemma gamma_one_sub_vi1 {x : ℝ} (hx : x ≠ 0) : Gamma (1 - x) = -x * Gamma (-x) := by
  simpa [show -x + 1 = 1 - x by ring] using Gamma_add_one (neg_ne_zero.mpr hx)

private lemma scriptU_ode_scaled {r x p q : ℝ} (hr : 0 < r) (hx : 0 < x) (hp : -1 < p) :
    (r * x) * (scriptU (r * x) p q - 4 * scriptU (r * x) p (1 + q) +
        4 * scriptU (r * x) p (2 + q)) +
      (2 + p + q) * (scriptU (r * x) p q - 2 * scriptU (r * x) p (1 + q)) +
      (q - p - r * x) * scriptU (r * x) p q = 0 := by
  have ha : 0 < 1 + p := by linarith
  have h2rx : 0 < 2 * (r * x) := by positivity
  have hd_ev : deriv (realKummerU (1 + p) (2 + p + q)) =ᶠ[𝓝 (2 * (r * x))] fun u ↦
      -(1 + p) * realKummerU (1 + p + 1) (2 + p + q + 1) u :=
    eventually_of_mem (isOpen_Ioi.mem_nhds h2rx) fun _ hu ↦ deriv_realKummerU ha _ hu
  have hd2 : deriv (deriv (realKummerU (1 + p) (2 + p + q))) (2 * (r * x)) =
      (1 + p) * (1 + p + 1) * realKummerU (1 + p + 2) (2 + p + q + 2) (2 * (r * x)) := by
    rw [hd_ev.deriv_eq,
      ((hasDerivAt_realKummerU (by linarith) _ h2rx).const_mul (-(1 + p))).deriv,
      show 1 + p + 1 + 1 = 1 + p + 2 by ring,
      show 2 + p + q + 1 + 1 = 2 + p + q + 2 by ring]
    ring
  have hode := realKummerU_ode ha (2 + p + q) h2rx
  rw [hd2, deriv_realKummerU ha _ h2rx] at hode
  simp only [scriptU_def, show 2 + p + (1 + q) = 2 + p + q + 1 by ring,
    show 2 + p + (2 + q) = (2 + p + q + 1) + 1 by ring]
  rw [realKummerU_add_one_second ha (2 + p + q + 1) h2rx,
    realKummerU_add_one_second ha (2 + p + q) h2rx,
    realKummerU_add_one_second (by linarith : 0 < 1 + p + 1) (2 + p + q + 1) h2rx,
    show 1 + p + 1 + 1 = 1 + p + 2 by ring,
    show 2 + p + q + 1 + 1 = 2 + p + q + 2 by ring]
  linear_combination 2 * exp (-(r * x)) * hode

/-- Right-half-line damped Tricomi kernel `exp (-s * x) * scriptU (r * x) p q`. -/
def caseVI1Kernel (r s p q x : ℝ) : ℝ := exp (-s * x) * scriptU (r * x) p q

/-- Definitional unfolding of `caseVI1Kernel`. -/
theorem caseVI1Kernel_def (r s p q x : ℝ) :
    caseVI1Kernel r s p q x = exp (-s * x) * scriptU (r * x) p q := by rfl

/-- Derivative formula for `caseVI1Kernel r s p q` on `(0, ∞)`. -/
def caseVI1KernelDeriv (r s p q x : ℝ) : ℝ :=
  exp (-s * x) * ((r - s) * scriptU (r * x) p q - 2 * r * scriptU (r * x) p (1 + q))

/-- Second derivative formula for `caseVI1Kernel r s p q` on `(0, ∞)`. -/
def caseVI1KernelDeriv2 (r s p q x : ℝ) : ℝ :=
  exp (-s * x) *
    ((r - s) ^ 2 * scriptU (r * x) p q - 4 * r * (r - s) * scriptU (r * x) p (1 + q) +
      4 * r ^ 2 * scriptU (r * x) p (2 + q))

/-- First derivative of `caseVI1Kernel r s p q` at `x > 0` (`0 < r`, `-1 < p`). -/
theorem hasDerivAt_caseVI1Kernel {r s p q x : ℝ} (hr : 0 < r) (hx : 0 < x) (hp : -1 < p) :
    HasDerivAt (caseVI1Kernel r s p q) (caseVI1KernelDeriv r s p q x) x := by
  have he : HasDerivAt (fun t : ℝ ↦ exp (-s * t)) (-s * exp (-s * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (-s)).exp
  have hu := hasDerivAt_scriptU hr hx hp q
  refine ((he.mul hu).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [caseVI1KernelDeriv]; ring

/-- Second derivative of `caseVI1Kernel r s p q` at `x > 0` (`0 < r`, `-1 < p`). -/
theorem hasDerivAt_caseVI1KernelDeriv {r s p q x : ℝ} (hr : 0 < r) (hx : 0 < x) (hp : -1 < p) :
    HasDerivAt (caseVI1KernelDeriv r s p q) (caseVI1KernelDeriv2 r s p q x) x := by
  have he : HasDerivAt (fun t : ℝ ↦ exp (-s * t)) (-s * exp (-s * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (-s)).exp
  have h1 := (hasDerivAt_scriptU hr hx hp q).const_mul (r - s)
  have h2 := (hasDerivAt_scriptU hr hx hp (1 + q)).const_mul (2 * r)
  refine ((he.mul (h1.sub h2)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [caseVI1KernelDeriv2, Pi.sub_apply]
  rw [show 1 + (1 + q) = 2 + q by ring]; ring

/-- Pointwise second-order ODE solved by `caseVI1Kernel r s p q` on `(0, ∞)` when
`r ^ 2 - s ^ 2 = 1`. -/
theorem caseVI1Kernel_ode {r s p q x : ℝ} (hr : 0 < r) (hunit : r ^ 2 - s ^ 2 = 1)
    (hx : 0 < x) (hp : -1 < p) :
    x * caseVI1KernelDeriv2 r s p q x + (2 * s * x + 2 + p + q) * caseVI1KernelDeriv r s p q x +
        (-x + deltaSeq r s 1 * p + deltaSeq r s 0 * q + 2 * s) * caseVI1Kernel r s p q x = 0 := by
  dsimp only [caseVI1KernelDeriv2, caseVI1KernelDeriv, caseVI1Kernel]
  simp only [deltaSeq_one, deltaSeq_zero]
  have hs := scriptU_ode_scaled hr hx hp (q := q)
  have halg : x * (exp (-s * x) * ((r - s) ^ 2 * scriptU (r * x) p q -
        4 * r * (r - s) * scriptU (r * x) p (1 + q) + 4 * r ^ 2 * scriptU (r * x) p (2 + q))) +
      (2 * s * x + 2 + p + q) * (exp (-s * x) *
        ((r - s) * scriptU (r * x) p q - 2 * r * scriptU (r * x) p (1 + q))) +
      (-x + (s - r) * p + (s + r) * q + 2 * s) * (exp (-s * x) * scriptU (r * x) p q) =
      r * exp (-s * x) * ((r * x) * (scriptU (r * x) p q - 4 * scriptU (r * x) p (1 + q) +
          4 * scriptU (r * x) p (2 + q)) +
        (2 + p + q) * (scriptU (r * x) p q - 2 * scriptU (r * x) p (1 + q)) +
        (q - p - r * x) * scriptU (r * x) p q) +
      x * exp (-s * x) * scriptU (r * x) p q * (r ^ 2 - s ^ 2 - 1) := by ring
  rw [halg, hs, hunit, sub_self, mul_zero, mul_zero, add_zero]

private lemma tendsto_const_mul_zero_congr {α : Type*} {l : Filter α} {f g : α → ℝ} (c : ℝ)
    (hf : Tendsto f l (𝓝 0)) (heq : ∀ᶠ x in l, c * f x = g x) : Tendsto g l (𝓝 0) := by
  simpa only [mul_zero] using (hf.const_mul c).congr' heq

private lemma tendsto_nhdsLT_of_symm {f g : ℝ → ℝ} {L : ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 L))
    (heq : ∀ x < 0, g (-x) = f x) : Tendsto f (𝓝[<] 0) (𝓝 L) :=
  (hg.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (Eventually.mono self_mem_nhdsWithin fun _ hx ↦ neg_pos.mpr hx))).congr'
    (Eventually.mono self_mem_nhdsWithin fun x hx ↦ heq x hx)

private lemma tendsto_atBot_of_symm {f g : ℝ → ℝ} (c : ℝ) (hg : Tendsto g atTop (𝓝 0))
    (heq : ∀ x < 0, c * g (-x) = f x) : Tendsto f atBot (𝓝 0) :=
  tendsto_const_mul_zero_congr c (hg.comp tendsto_neg_atBot_atTop)
    (Eventually.mono (eventually_lt_atBot 0) heq)

private lemma integrable_of_Iio_of_Ioi {f : ℝ → ℝ} (hl : IntegrableOn f (Iio 0))
    (hr : IntegrableOn f (Ioi 0)) : Integrable f :=
  integrableOn_univ.mp ((Iic_union_Ioi (a := (0 : ℝ)) ▸ integrableOn_union).mpr
    ⟨by rwa [integrableOn_Iic_iff_integrableOn_Iio], hr⟩)

private lemma integrableOn_Iio_of_neg {f : ℝ → ℝ}
    (h : IntegrableOn (fun x ↦ f (-x)) (Ioi 0)) : IntegrableOn f (Iio 0) := by
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def] using h

private lemma tendsto_mul_two_r_nhdsGT {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ 2 * r * x) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨?_, Eventually.mono self_mem_nhdsWithin fun _ (hx : 0 < _) ↦ mul_pos (mul_pos two_pos hr) hx⟩
  simpa using ((by fun_prop : Continuous (fun x : ℝ ↦ 2 * r * x)).tendsto 0).mono_left
    nhdsWithin_le_nhds

private lemma tendsto_exp_neg_s_r_nhdsGT (r s : ℝ) :
    Tendsto (fun x : ℝ ↦ exp (-(r + s) * x)) (𝓝[>] 0) (𝓝 1) := by
  simpa using ((by fun_prop : Continuous (fun x : ℝ ↦ exp (-(r + s) * x))).tendsto 0).mono_left
    nhdsWithin_le_nhds

private lemma tendsto_exp_neg_s_nhdsGT (s : ℝ) :
    Tendsto (fun x : ℝ ↦ exp (-s * x)) (𝓝[>] 0) (𝓝 1) := by
  simpa using ((by fun_prop : Continuous (fun x : ℝ ↦ exp (-s * x))).tendsto 0).mono_left
    nhdsWithin_le_nhds

/-- Vanishing of `x * caseVI1Kernel r s p q x` as `x → 0⁺` for `0 < r`, `-1 < p`, `p + q < 0`. -/
theorem tendsto_mul_caseVI1Kernel_nhdsGT {r s p q : ℝ} (hr : 0 < r) (hp : -1 < p)
    (hpq : p + q < 0) :
    Tendsto (fun x : ℝ ↦ x * caseVI1Kernel r s p q x) (𝓝[>] 0) (𝓝 0) := by
  have hU := (tendsto_mul_realKummerU_nhdsGT (by linarith : 0 < 1 + p)
    (by linarith : 2 + p + q < 2)).comp (tendsto_mul_two_r_nhdsGT hr)
  simpa only [mul_zero] using
    (((tendsto_exp_neg_s_r_nhdsGT r s).const_mul (2 * r)⁻¹).mul hU).congr fun x ↦ by
      change (2 * r)⁻¹ * exp (-(r + s) * x) * (2 * r * x * _) = _
      dsimp only [caseVI1Kernel, scriptU_def]
      rw [show 2 * (r * x) = 2 * r * x by ring,
        show -(r + s) * x = -s * x + -(r * x) by ring, exp_add]
      field_simp [hr.ne']

/-- Finite right-hand origin limit of `caseVI1Kernel r s p q` when `p + q < -1`. -/
theorem tendsto_caseVI1Kernel_nhdsGT_of_lt {r s p q : ℝ} (hr : 0 < r) (hp : -1 < p)
    (hpq : p + q < -1) :
    Tendsto (caseVI1Kernel r s p q) (𝓝[>] 0) (𝓝 (Gamma (-1 - p - q) / Gamma (-q))) := by
  have hU := (tendsto_realKummerU_nhdsGT_of_lt_one (by linarith : 0 < 1 + p)
    (by linarith : 2 + p + q < 1)).comp (tendsto_mul_two_r_nhdsGT hr)
  simpa [caseVI1Kernel, scriptU_def, show -(r + s) * _ = _ from rfl,
    show 1 - (2 + p + q) = -1 - p - q by ring,
    show 1 + (1 + p) - (2 + p + q) = -q by ring] using
    ((tendsto_exp_neg_s_r_nhdsGT r s).mul hU).congr fun x ↦ by
      dsimp only [Function.comp_apply, caseVI1Kernel, scriptU_def]
      rw [show 2 * (r * x) = 2 * r * x by ring,
        show -(r + s) * x = -s * x + -(r * x) by ring, exp_add]; ring

/-- Exact right-hand limit `-Gamma (-p - q) / Gamma (-q)` of the Sturm–Liouville boundary term
`x * caseVI1KernelDeriv + (1 + 2 * s * x + p + q) * caseVI1Kernel` as `x → 0⁺` for `-1 < p`,
`p + q ≤ -1`. -/
theorem tendsto_caseVI1Kernel_J_nhdsGT {r s p q : ℝ} (hr : 0 < r) (hp : -1 < p)
    (hpq : p + q ≤ -1) :
    Tendsto (fun x : ℝ ↦ x * caseVI1KernelDeriv r s p q x +
        (1 + 2 * s * x + p + q) * caseVI1Kernel r s p q x)
      (𝓝[>] 0) (𝓝 (-Gamma (-p - q) / Gamma (-q))) := by
  have h1 := tendsto_mul_caseVI1Kernel_nhdsGT (s := s) hr hp (by linarith)
  have hsx : Tendsto (fun x : ℝ ↦ s * (x * caseVI1Kernel r s p q x)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h1.const_mul s
  rcases hpq.lt_or_eq with hlt | heq
  · have h2 : Tendsto (fun x : ℝ ↦ 2 * r * (x * caseVI1Kernel r s p (1 + q) x)) (𝓝[>] 0)
        (𝓝 0) := by
      simpa using (tendsto_mul_caseVI1Kernel_nhdsGT (q := 1 + q) (s := s) hr hp
        (by linarith)).const_mul (2 * r)
    have hG : Gamma (-p - q) = (-1 - p - q) * Gamma (-1 - p - q) := by
      rw [show -p - q = (-1 - p - q) + 1 by ring]; exact Gamma_add_one (by linarith)
    rw [show -Gamma (-p - q) / Gamma (-q) =
        (r * 0 - 0 + 0) + (1 + p + q) * (Gamma (-1 - p - q) / Gamma (-q)) by
      rw [hG]; ring]
    exact ((((h1.const_mul r).sub h2).add hsx).add
      ((tendsto_caseVI1Kernel_nhdsGT_of_lt (s := s) hr hp hlt).const_mul (1 + p + q))).congr
        fun x ↦ by dsimp only [caseVI1KernelDeriv, caseVI1Kernel]; ring
  · obtain rfl : q = -1 - p := by linarith
    have hU2 := (tendsto_exp_neg_s_r_nhdsGT r s).mul
      ((tendsto_rpow_mul_realKummerU_nhdsGT (by linarith : 0 < 1 + p) (c := 2) one_lt_two).comp
        (tendsto_mul_two_r_nhdsGT hr))
    rw [show -Gamma (-p - (-1 - p)) / Gamma (-(-1 - p)) =
        (r * 0 + 0) - 1 * (Gamma (2 - 1) / Gamma (1 + p)) by
      rw [show -p - (-1 - p) = 1 by ring, show (2 : ℝ) - 1 = 1 by ring, Gamma_one,
        show -(-1 - p) = 1 + p by ring]; ring]
    exact (((h1.const_mul r).add hsx).sub hU2).congr fun x ↦ by
      simp only [Function.comp_apply, caseVI1KernelDeriv, caseVI1Kernel, scriptU_def]
      rw [show (2 : ℝ) - 1 = 1 by ring, rpow_one, show -(r + s) * x = -s * x + -(r * x) by ring,
        exp_add, show 2 + p + (1 + (-1 - p)) = 2 by ring,
        show 2 + p + (-1 - p) = 1 by ring, show 2 * (r * x) = 2 * r * x by ring]; ring

/-- Exponential-polynomial decay of `x ^ n * (x * caseVI1KernelDeriv r s p q x)` at `+∞` when
`-r < s` and `-1 < p`. -/
theorem tendsto_pow_mul_caseVI1KernelDeriv_atTop {r s p q : ℝ} (hr : 0 < r) (hs : -r < s)
    (hp : -1 < p) (k : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ n * (x * (k * caseVI1KernelDeriv r s p q x))) atTop (𝓝 0) := by
  have h1 := tendsto_pow_mul_exp_mul_scriptU_atTop hr (s := -s) (by linarith) hp q (n + 1)
  have h2 := tendsto_pow_mul_exp_mul_scriptU_atTop hr (s := -s) (by linarith) hp (1 + q) (n + 1)
  have h0 : Tendsto (fun x : ℝ ↦
      k * ((r - s) * (x ^ (n + 1) * exp (-s * x) * scriptU (r * x) p q) -
        2 * r * (x ^ (n + 1) * exp (-s * x) * scriptU (r * x) p (1 + q)))) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      ((h1.const_mul (r - s)).sub (h2.const_mul (2 * r))).const_mul k
  exact h0.congr fun x ↦ by
    dsimp only [caseVI1KernelDeriv]; rw [pow_succ]; ring

/-- Split-at-zero `(S₁)` dual-sequence equivalence in Subcase VI.1 under `0 < r`, `-r < s < r`,
`r^2 - s^2 = 1`, `p ≠ 0`, `q ≠ 0`. -/
theorem caseVI1_split_zero_eq_dualSeq {r s p q J₀ : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hunit : r ^ 2 - s ^ 2 = 1) (hp : p ≠ 0) (hq : q ≠ 0) {w₀ w₁ : ℝ → ℝ}
    (hw₀ : ∀ x ≠ 0, DifferentiableAt ℝ w₀ x) (hw₀' : ∀ x ≠ 0, DifferentiableAt ℝ (deriv w₀) x)
    (hint₀ : ∀ n : ℕ, Integrable (fun x ↦ x ^ n * w₀ x))
    (hint₁ : ∀ n : ℕ, Integrable (fun x ↦ x ^ n * w₁ x))
    (hint_one : ∫ x : ℝ, w₀ x = 1)
    (hL : Tendsto (fun x ↦ x * w₀ x) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun x ↦ x * w₀ x) (𝓝[<] 0) (𝓝 0))
    (hJ : Tendsto (fun x ↦ x * deriv w₀ x + (1 + 2 * s * x + p + q) * w₀ x) (𝓝[>] 0) (𝓝 J₀) ∧
      Tendsto (fun x ↦ x * deriv w₀ x + (1 + 2 * s * x + p + q) * w₀ x) (𝓝[<] 0) (𝓝 J₀))
    (hbot₀ : ∀ n : ℕ, Tendsto (fun x ↦ x ^ n * w₀ x) atBot (𝓝 0))
    (htop₀ : ∀ n : ℕ, Tendsto (fun x ↦ x ^ n * w₀ x) atTop (𝓝 0))
    (hbot₀' : ∀ n : ℕ, Tendsto (fun x ↦ x ^ n * (x * deriv w₀ x)) atBot (𝓝 0))
    (htop₀' : ∀ n : ℕ, Tendsto (fun x ↦ x ^ n * (x * deriv w₀ x)) atTop (𝓝 0))
    (hode : ∀ x ≠ 0, x * deriv (deriv w₀) x + (2 * s * x + 2 + p + q) * deriv w₀ x +
      (-x + deltaSeq r s 1 * p + deltaSeq r s 0 * q + 2 * s) * w₀ x = 0)
    (hrel : ∀ x ≠ 0, (-2 * r * deltaSeq r s 0 ^ 2 * q) * w₁ x = x * deriv w₀ x +
      (deltaSeq r s 0 * x + 1 - deltaSeq r s 0 * (deltaSeq r s 1 * p + deltaSeq r s 0 * q)) *
        w₀ x) :
    let δ₀ := deltaSeq r s 0; let δ₁ := deltaSeq r s 1
    let β₀ := δ₁ * p + δ₀ * q; let α₁ := -(δ₁ ^ 2 * p + δ₀ ^ 2 * q)
    let γ := -2 * r * δ₁ ^ 2 * p
    weightFunctional univ w₀ (fun n ↦ (hint₀ n).integrableOn) = dualSeq r s β₀ α₁ γ 0 ∧
      weightFunctional univ w₁ (fun n ↦ (hint₁ n).integrableOn) = dualSeq r s β₀ α₁ γ 1 := by
  intro δ₀ δ₁ β₀ α₁ γ
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; rw [deltaSeq_zero]; linarith
  have hδ₁_neg : δ₁ < 0 := by dsimp [δ₁]; rw [deltaSeq_one]; linarith
  have hpar := caseVI1_params hunit p q
  dsimp only at hpar
  rcases hpar with ⟨hη, _, hφ, hϑ, hχ, hϱ⟩
  have hsys := system1_of_split_zero_univ (φ := X) (ϑ := C (2 * s) * X + C (p + q))
    (χ := -X + C β₀) (ϱ := C δ₀ * (X - C β₀)) (η := -2 * r * δ₀ ^ 2 * q)
    (L₀ := 0) (J₀ := J₀) natDegree_X_le
    (fun _ hx ↦ (hw₀ _ hx.ne).hasDerivAt) (fun _ hx ↦ (hw₀ _ hx.ne').hasDerivAt)
    (fun _ hx ↦ (hw₀' _ hx.ne).hasDerivAt) (fun _ hx ↦ (hw₀' _ hx.ne').hasDerivAt)
    hint₀ hint₁
    (by simpa only [eval_X] using hL.2) (by simpa only [eval_X] using hL.1)
    (by
      simpa only [eval_X, derivative_X, eval_one, eval_add, eval_mul, eval_C] using
        (hJ.2.congr fun x ↦ by ring))
    (by
      simpa only [eval_X, derivative_X, eval_one, eval_add, eval_mul, eval_C] using
        (hJ.1.congr fun x ↦ by ring))
    hbot₀ htop₀ (by simpa only [eval_X] using hbot₀') (by simpa only [eval_X] using htop₀')
    (fun x hx ↦ by
      simp only [eval_X, eval_add, eval_mul, eval_C, eval_neg, eval_zero, derivative_X,
        derivative_add, derivative_mul, derivative_C, zero_mul, add_zero, mul_one, eval_one]
      linear_combination hode x hx.ne)
    (fun x hx ↦ by
      simp only [eval_X, eval_add, eval_mul, eval_C, eval_neg, eval_zero, derivative_X,
        derivative_add, derivative_mul, derivative_C, zero_mul, add_zero, mul_one, eval_one]
      linear_combination hode x hx.ne')
    (fun x hx ↦ by
      simp only [eval_X, eval_mul, eval_C, eval_sub, derivative_X, eval_one]
      linear_combination hrel x hx.ne)
    (fun x hx ↦ by
      simp only [eval_X, eval_mul, eval_C, eval_sub, derivative_X, eval_one]
      linear_combination hrel x hx.ne')
  rw [← hϑ, ← hχ, ← hϱ, ← hφ, ← hη] at hsys
  have hγ_ne : γ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr.ne')
    (pow_ne_zero 2 hδ₁_neg.ne)) hp
  have hη_ne : etaParam r α₁ γ ≠ 0 := by
    rw [hη]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr.ne') (pow_ne_zero 2 hδ₀_pos.ne'))
      hq
  exact eq_dualSeq_of_system1 hγ_ne hδ₀_pos.ne' hη_ne
    (by simp only [weightFunctional_apply, eval_one, one_mul, setIntegral_univ, hint_one])
    hsys.1 hsys.2

end ScaledTricomiCalculus

/-! ### 3. Convergent Modified-Tricomi Weights and `2`-Orthogonality -/

section ModifiedTricomiCase

/-- Right-half-line convergent modified-Tricomi integral evaluated in Euler-hypergeometric form at
`(r - s) / (2 * r) ∈ (0, 1)`. -/
def caseVI1J1 (r s p q : ℝ) : ℝ :=
  (2 * r)⁻¹ * (Gamma (-p - q) / Gamma (1 - q)) * ₂F₁ 1 (-p - q) (1 - q) ((r - s) / (2 * r))

/-- Definitional unfolding of `caseVI1J1`. -/
theorem caseVI1J1_def (r s p q : ℝ) :
    caseVI1J1 r s p q =
      (2 * r)⁻¹ * (Gamma (-p - q) / Gamma (1 - q)) * ₂F₁ 1 (-p - q) (1 - q) ((r - s) / (2 * r)) :=
  by rfl

/-- Left-half-line convergent modified-Tricomi integral `J₂(r, s; p, q) = J₁(r, -s; q, p)`. -/
def caseVI1J2 (r s p q : ℝ) : ℝ := caseVI1J1 r (-s) q p

/-- Definitional unfolding of `caseVI1J2`. -/
theorem caseVI1J2_def (r s p q : ℝ) : caseVI1J2 r s p q = caseVI1J1 r (-s) q p := by rfl

/-- Normalization denominator `Δ(r, s; p, q)` in convergent Euler-hypergeometric form. -/
def caseVI1Delta (r s p q : ℝ) : ℝ :=
  (2 * r)⁻¹ * Gamma (-p - q) *
    (p * ₂F₁ 1 (-p - q) (1 - q) ((r - s) / (2 * r)) +
      q * ₂F₁ 1 (-p - q) (1 - p) ((r + s) / (2 * r)))

/-- Definitional unfolding of `caseVI1Delta`. -/
theorem caseVI1Delta_def (r s p q : ℝ) :
    caseVI1Delta r s p q =
      (2 * r)⁻¹ * Gamma (-p - q) *
        (p * ₂F₁ 1 (-p - q) (1 - q) ((r - s) / (2 * r)) +
          q * ₂F₁ 1 (-p - q) (1 - p) ((r + s) / (2 * r))) := by rfl

/-- Right-half-line normalization constant `k₁` for `caseVI1W0`. -/
def caseVI1K1 (r s p q : ℝ) : ℝ := p * Gamma (1 - q) / caseVI1Delta r s p q

/-- Definitional unfolding of `caseVI1K1`. -/
theorem caseVI1K1_def (r s p q : ℝ) :
    caseVI1K1 r s p q = p * Gamma (1 - q) / caseVI1Delta r s p q := by rfl

/-- Left-half-line normalization constant `k₂` for `caseVI1W0`. -/
def caseVI1K2 (r s p q : ℝ) : ℝ := q * Gamma (1 - p) / caseVI1Delta r s p q

/-- Definitional unfolding of `caseVI1K2`. -/
theorem caseVI1K2_def (r s p q : ℝ) :
    caseVI1K2 r s p q = q * Gamma (1 - p) / caseVI1Delta r s p q := by rfl

/-- Right-half-line companion constant `tildeK₁ = p Γ(-q) / (2 r δ₀² Δ)` for `caseVI1W1`. -/
def caseVI1TildeK1 (r s p q : ℝ) : ℝ :=
  p * Gamma (-q) / (2 * r * deltaSeq r s 0 ^ 2 * caseVI1Delta r s p q)

/-- Definitional unfolding of `caseVI1TildeK1`. -/
theorem caseVI1TildeK1_def (r s p q : ℝ) :
    caseVI1TildeK1 r s p q =
      p * Gamma (-q) / (2 * r * deltaSeq r s 0 ^ 2 * caseVI1Delta r s p q) := by rfl

/-- Left-half-line companion constant `tildeK₂ = p Γ(-p) / (2 r δ₀² Δ)` for `caseVI1W1`. -/
def caseVI1TildeK2 (r s p q : ℝ) : ℝ :=
  p * Gamma (-p) / (2 * r * deltaSeq r s 0 ^ 2 * caseVI1Delta r s p q)

/-- Definitional unfolding of `caseVI1TildeK2`. -/
theorem caseVI1TildeK2_def (r s p q : ℝ) :
    caseVI1TildeK2 r s p q =
      p * Gamma (-p) / (2 * r * deltaSeq r s 0 ^ 2 * caseVI1Delta r s p q) := by rfl

/-- Primary Subcase VI.1 modified-Tricomi weight `w₀(x)` on `ℝ`. -/
def caseVI1W0 (r s p q x : ℝ) : ℝ :=
  if 0 ≤ x then caseVI1K1 r s p q * exp (-s * x) * scriptU (r * x) p q
  else caseVI1K2 r s p q * exp (-s * x) * scriptV (r * x) q p

/-- Definitional unfolding of `caseVI1W0`. -/
theorem caseVI1W0_def (r s p q x : ℝ) :
    caseVI1W0 r s p q x =
      if 0 ≤ x then caseVI1K1 r s p q * exp (-s * x) * scriptU (r * x) p q
      else caseVI1K2 r s p q * exp (-s * x) * scriptV (r * x) q p := by rfl

/-- Pointwise evaluation of `caseVI1W0`. -/
@[simp]
theorem caseVI1W0_apply (r s p q x : ℝ) :
    caseVI1W0 r s p q x =
      if 0 ≤ x then caseVI1K1 r s p q * exp (-s * x) * scriptU (r * x) p q
      else caseVI1K2 r s p q * exp (-s * x) * scriptV (r * x) q p := by rfl

/-- Companion Subcase VI.1 modified-Tricomi weight `w₁(x)` on `ℝ`. -/
def caseVI1W1 (r s p q x : ℝ) : ℝ :=
  let β₀ := deltaSeq r s 1 * p + deltaSeq r s 0 * q
  if 0 ≤ x then caseVI1TildeK1 r s p q * exp (-s * x) *
    ((2 * r * x + 1 - deltaSeq r s 0 * β₀) * scriptU (r * x) p q -
      2 * r * x * scriptU (r * x) p (1 + q))
  else caseVI1TildeK2 r s p q * exp (-s * x) *
    ((1 - deltaSeq r s 0 * β₀) * scriptV (r * x) q p +
      2 * r * x * scriptV (r * x) q (1 + p))

/-- Definitional unfolding of `caseVI1W1`. -/
theorem caseVI1W1_def (r s p q x : ℝ) :
    caseVI1W1 r s p q x =
      let β₀ := deltaSeq r s 1 * p + deltaSeq r s 0 * q
      if 0 ≤ x then caseVI1TildeK1 r s p q * exp (-s * x) *
        ((2 * r * x + 1 - deltaSeq r s 0 * β₀) * scriptU (r * x) p q -
          2 * r * x * scriptU (r * x) p (1 + q))
      else caseVI1TildeK2 r s p q * exp (-s * x) *
        ((1 - deltaSeq r s 0 * β₀) * scriptV (r * x) q p +
          2 * r * x * scriptV (r * x) q (1 + p)) := by rfl

/-- Pointwise evaluation of `caseVI1W1`. -/
@[simp]
theorem caseVI1W1_apply (r s p q x : ℝ) :
    caseVI1W1 r s p q x =
      let β₀ := deltaSeq r s 1 * p + deltaSeq r s 0 * q
      if 0 ≤ x then caseVI1TildeK1 r s p q * exp (-s * x) *
        ((2 * r * x + 1 - deltaSeq r s 0 * β₀) * scriptU (r * x) p q -
          2 * r * x * scriptU (r * x) p (1 + q))
      else caseVI1TildeK2 r s p q * exp (-s * x) *
        ((1 - deltaSeq r s 0 * β₀) * scriptV (r * x) q p +
          2 * r * x * scriptV (r * x) q (1 + p)) := by rfl

private lemma caseVI1K2_eq_symm (r s p q : ℝ) : caseVI1K2 r s p q = caseVI1K1 r (-s) q p := by
  simp only [caseVI1K2_def, caseVI1K1_def, caseVI1Delta_def, show -q - p = -p - q by ring,
    sub_neg_eq_add, show r + -s = r - s by ring, add_comm (p * _) (q * _)]

private lemma W0_of_pos {r s p q x : ℝ} (hx : 0 < x) :
    caseVI1W0 r s p q x = caseVI1K1 r s p q * caseVI1Kernel r s p q x := by
  simp [caseVI1W0_apply, caseVI1Kernel, hx.le, mul_assoc]

private lemma W0_of_neg {r s p q x : ℝ} (hx : x < 0) :
    caseVI1W0 r s p q x = caseVI1K2 r s p q * exp (-s * x) * scriptV (r * x) q p := by
  simp [not_le.mpr hx]

private lemma caseVI1W0_neg {r s p q x : ℝ} (hx : x ≠ 0) :
    caseVI1W0 r s p q x = caseVI1W0 r (-s) q p (-x) :=
  hx.lt_or_gt.elim
    (fun h ↦ by
      simp only [W0_of_neg h, W0_of_pos (neg_pos.mpr h), caseVI1Kernel, caseVI1K2_eq_symm,
        scriptV_eq_scriptU, neg_mul, mul_neg, neg_neg, mul_assoc])
    (fun h ↦ by
      simp only [W0_of_pos h, W0_of_neg (neg_lt_zero.mpr h), caseVI1Kernel, caseVI1K2_eq_symm,
        scriptV_eq_scriptU, neg_mul, mul_neg, neg_neg, mul_assoc])

/-- Evaluation of `∫ x in Ioi 0, exp (-s * x) * scriptU (r * x) p q` as `caseVI1J1 r s p q` under
standard Lean axioms for `0 < r`, `-r < s < r`, `-1 < p`, and `p + q < 0`. -/
theorem integral_exp_neg_mul_scriptU_Ioi {r s p q : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hp : -1 < p) (hpq : p + q < 0) :
    ∫ x in Ioi (0 : ℝ), exp (-s * x) * scriptU (r * x) p q = caseVI1J1 r s p q := by
  let z : ℝ := (r + s) / (2 * r)
  have hz0 : 0 < z := div_pos (by linarith) (by positivity)
  have hz2 : z < 2 := by
    dsimp [z]; rw [div_lt_iff₀ (by positivity : 0 < 2 * r)]; linarith
  let g : ℝ → ℝ := fun u ↦ exp (-z * u) * realKummerU (1 + p) (2 + p + q) u
  have hg_eq : ∀ x : ℝ, exp (-s * x) * scriptU (r * x) p q = g (2 * r * x) := fun x ↦ by
    dsimp [g, z]; rw [scriptU_def, show 2 * (r * x) = 2 * r * x by ring]
    have hexp : exp (-s * x) * exp (-(r * x)) = exp (-((r + s) / (2 * r)) * (2 * r * x)) := by
      rw [← exp_add]; congr 1; field_simp [hr.ne']; ring
    rw [← mul_assoc, hexp]
  simp_rw [hg_eq]
  rw [integral_comp_mul_left_Ioi g 0 (by positivity : 0 < 2 * r), mul_zero, smul_eq_mul,
    integral_exp_neg_mul_realKummerU (a := 1 + p) (c := 2 + p + q) (z := z)
      (by linarith) (by linarith) hz0 hz2, caseVI1J1_def]
  have h1z : 1 - z = (r - s) / (2 * r) := by
    dsimp [z]; field_simp [hr.ne']; ring
  rw [h1z, show 2 - (2 + p + q) = -p - q by ring, show 2 + (1 + p) - (2 + p + q) = 1 - q by ring,
    mul_assoc]

/-- Evaluation of `∫ x in Iio 0, exp (-s * x) * scriptV (r * x) q p` as `caseVI1J2 r s p q`. -/
theorem integral_exp_neg_mul_scriptV_Iio {r s p q : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hq : -1 < q) (hpq : p + q < 0) :
    ∫ x in Iio (0 : ℝ), exp (-s * x) * scriptV (r * x) q p = caseVI1J2 r s p q := by
  rw [setIntegral_congr_set Iio_ae_eq_Iic]
  simp_rw [scriptV_eq_scriptU]
  have heq : (fun x : ℝ ↦ exp (-s * x) * scriptU (-(r * x)) q p) =
      fun x : ℝ ↦ exp (-(-s) * (-x)) * scriptU (r * (-x)) q p :=
    funext fun x ↦ by congr 1 <;> congr 1 <;> ring
  rw [heq, integral_comp_neg_Iic 0 (fun u ↦ exp (-(-s) * u) * scriptU (r * u) q p), neg_zero,
    integral_exp_neg_mul_scriptU_Ioi hr (by linarith) (by linarith) hq (by linarith),
    caseVI1J2_def]

/-- Strict positivity of `caseVI1J1 r s p q` for `0 < r`, `-r < s < r`, `-1 < p`, `p + q < 0`. -/
theorem caseVI1J1_pos {r s p q : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r) (hp : -1 < p)
    (hpq : p + q < 0) : 0 < caseVI1J1 r s p q := by
  rw [← integral_exp_neg_mul_scriptU_Ioi hr hs1 hs2 hp hpq]
  have hint : IntegrableOn (fun x : ℝ ↦ exp (-s * x) * scriptU (r * x) p q) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using
      integrableOn_pow_mul_exp_mul_scriptU_Ioi hr (s := -s) (by linarith) hp hpq 0
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.mono (ae_restrict_mem measurableSet_Ioi) fun _ hx ↦
      mul_nonneg (exp_pos _).le (scriptU_pos (mul_pos hr hx) hp q).le) hint,
    inter_eq_right.mpr fun _ hx ↦ mul_ne_zero (exp_pos _).ne'
      (scriptU_pos (mul_pos hr hx) hp q).ne']
  simp [volume_Ioi]

private lemma caseVI1Delta_eq_comb {r s p q : ℝ} (hp0 : p < 0) (hq0 : q < 0) :
    caseVI1Delta r s p q =
      p * Gamma (1 - q) * caseVI1J1 r s p q + q * Gamma (1 - p) * caseVI1J1 r (-s) q p := by
  simp only [caseVI1Delta_def, caseVI1J1_def, show -q - p = -p - q by ring, sub_neg_eq_add]
  field_simp [(Gamma_pos_of_pos (by linarith : 0 < 1 - q)).ne',
    (Gamma_pos_of_pos (by linarith : 0 < 1 - p)).ne']

/-- Strict negativity of `caseVI1Delta r s p q` for `0 < r`, `-r < s < r`, `-1 < p < 0`,
`-1 < q < 0`. -/
theorem caseVI1Delta_lt_zero {r s p q : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0) :
    caseVI1Delta r s p q < 0 := by
  rw [caseVI1Delta_eq_comb (r := r) (s := s) hp0 hq0]
  linarith [mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hp0
      (Gamma_pos_of_pos (by linarith : 0 < 1 - q)))
      (caseVI1J1_pos (r := r) (s := s) (p := p) (q := q) hr hs1 hs2 hp1 (by linarith)),
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq0 (Gamma_pos_of_pos (by linarith : 0 < 1 - p)))
      (caseVI1J1_pos (r := r) (s := -s) (p := q) (q := p) hr (by linarith) (by linarith) hq1
        (by linarith))]

/-- Nonvanishing of `caseVI1Delta r s p q` for `0 < r`, `-r < s < r`, `-1 < p < 0`,
`-1 < q < 0`. -/
theorem caseVI1Delta_ne_zero {r s p q : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0) :
    caseVI1Delta r s p q ≠ 0 := (caseVI1Delta_lt_zero hr hs1 hs2 hp1 hp0 hq1 hq0).ne

/-- Relation `tildeK₁ = k₁ / η` for `η = -2 * r * δ₀ ^ 2 * q`. -/
theorem caseVI1TildeK1_eq_div {r s p q : ℝ} (hr : r ≠ 0) (hδ₀ : deltaSeq r s 0 ≠ 0)
    (hq : q ≠ 0) :
    caseVI1TildeK1 r s p q = caseVI1K1 r s p q / (-2 * r * deltaSeq r s 0 ^ 2 * q) := by
  simp only [caseVI1TildeK1_def, caseVI1K1_def, gamma_one_sub_vi1 hq, div_div]
  field_simp [hr, hδ₀, hq]

/-- Relation `tildeK₂ = k₂ / η` for `η = -2 * r * δ₀ ^ 2 * q`. -/
theorem caseVI1TildeK2_eq_div {r s p q : ℝ} (hr : r ≠ 0) (hδ₀ : deltaSeq r s 0 ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    caseVI1TildeK2 r s p q = caseVI1K2 r s p q / (-2 * r * deltaSeq r s 0 ^ 2 * q) := by
  simp only [caseVI1TildeK2_def, caseVI1K2_def, gamma_one_sub_vi1 hp, div_div]
  field_simp [hr, hδ₀, hp, hq]

/-- Ratio balance `k₁ / Γ(-q) = k₂ / Γ(-p)` across the origin. -/
theorem caseVI1K1_div_Gamma_eq {r s p q : ℝ} (hp : p < 0) (hq : q < 0) :
    caseVI1K1 r s p q / Gamma (-q) = caseVI1K2 r s p q / Gamma (-p) := by
  simp only [caseVI1K1_def, caseVI1K2_def, gamma_one_sub_vi1 hq.ne, gamma_one_sub_vi1 hp.ne]
  field_simp [(Gamma_pos_of_pos (neg_pos.mpr hp)).ne', (Gamma_pos_of_pos (neg_pos.mpr hq)).ne']

/-- Normalization identity `k₁ * J₁ + k₂ * J₂ = 1`. -/
theorem caseVI1_norm_comb {r s p q : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0) :
    caseVI1K1 r s p q * caseVI1J1 r s p q + caseVI1K2 r s p q * caseVI1J2 r s p q = 1 := by
  rw [caseVI1K1_def, caseVI1K2_def, caseVI1J2_def, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div, ← caseVI1Delta_eq_comb hp0 hq0,
    div_self (caseVI1Delta_ne_zero hr hs1 hs2 hp1 hp0 hq1 hq0)]

private lemma hasDerivAt_caseVI1W0_Ioi {r s p q x : ℝ} (hr : 0 < r) (hp : -1 < p)
    (hx : x ∈ Ioi (0 : ℝ)) :
    HasDerivAt (caseVI1W0 r s p q) (caseVI1K1 r s p q * caseVI1KernelDeriv r s p q x) x :=
  ((hasDerivAt_caseVI1Kernel hr hx hp).const_mul (caseVI1K1 r s p q)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ ht ↦ W0_of_pos ht)

private lemma hasDerivAt_caseVI1W0_Iio {r s p q x : ℝ} (hr : 0 < r) (hq : -1 < q)
    (hx : x ∈ Iio (0 : ℝ)) :
    HasDerivAt (caseVI1W0 r s p q)
      (-(caseVI1K1 r (-s) q p * caseVI1KernelDeriv r (-s) q p (-x))) x :=
  (((hasDerivAt_caseVI1W0_Ioi (r := r) (s := -s) (p := q) (q := p) hr hq
      (neg_pos.mpr hx)).comp x (hasDerivAt_id' x).neg).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Iio.mem_nhds hx) fun _ (ht : _ < (0 : ℝ)) ↦
      caseVI1W0_neg ht.ne)).congr_deriv (by ring)

private lemma deriv_W0_of_pos {r s p q x : ℝ} (hr : 0 < r) (hp : -1 < p) (hx : 0 < x) :
    deriv (caseVI1W0 r s p q) x = caseVI1K1 r s p q * caseVI1KernelDeriv r s p q x :=
  (hasDerivAt_caseVI1W0_Ioi hr hp hx).deriv

private lemma deriv_W0_neg {r s p q x : ℝ} (hr : 0 < r) (hq : -1 < q) (hx : x < 0) :
    deriv (caseVI1W0 r s p q) x = -deriv (caseVI1W0 r (-s) q p) (-x) := by
  rw [(hasDerivAt_caseVI1W0_Iio hr hq hx).deriv, deriv_W0_of_pos hr hq (neg_pos.mpr hx)]

private lemma hasDerivAt_deriv_caseVI1W0_Ioi {r s p q x : ℝ} (hr : 0 < r) (hp : -1 < p)
    (hx : x ∈ Ioi (0 : ℝ)) :
    HasDerivAt (deriv (caseVI1W0 r s p q))
      (caseVI1K1 r s p q * caseVI1KernelDeriv2 r s p q x) x :=
  ((hasDerivAt_caseVI1KernelDeriv hr hx hp).const_mul (caseVI1K1 r s p q)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ ht ↦ deriv_W0_of_pos hr hp ht)

private lemma hasDerivAt_deriv_caseVI1W0_Iio {r s p q x : ℝ} (hr : 0 < r) (hq : -1 < q)
    (hx : x ∈ Iio (0 : ℝ)) :
    HasDerivAt (deriv (caseVI1W0 r s p q))
      (caseVI1K1 r (-s) q p * caseVI1KernelDeriv2 r (-s) q p (-x)) x :=
  (((hasDerivAt_deriv_caseVI1W0_Ioi (r := r) (s := -s) (p := q) (q := p) hr hq
      (neg_pos.mpr hx)).comp x (hasDerivAt_id' x).neg).neg.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Iio.mem_nhds hx) fun _ ht ↦ deriv_W0_neg hr hq ht)).congr_deriv
    (by ring)

/-- Second-order ODE satisfied by `caseVI1W0 r s p q` on `ℝ \ {0}` under `r^2 - s^2 = 1`. -/
theorem caseVI1W0_ode {r s p q x : ℝ} (hr : 0 < r) (hunit : r ^ 2 - s ^ 2 = 1)
    (hp : -1 < p) (hq : -1 < q) (hx : x ≠ 0) :
    x * deriv (deriv (caseVI1W0 r s p q)) x +
      (2 * s * x + 2 + p + q) * deriv (caseVI1W0 r s p q) x +
      (-x + deltaSeq r s 1 * p + deltaSeq r s 0 * q + 2 * s) * caseVI1W0 r s p q x = 0 :=
  hx.lt_or_gt.elim
    (fun h ↦ by
      rw [(hasDerivAt_deriv_caseVI1W0_Iio hr hq h).deriv, (hasDerivAt_caseVI1W0_Iio hr hq h).deriv,
        caseVI1W0_neg hx, W0_of_pos (neg_pos.mpr h)]
      have hode := caseVI1Kernel_ode (s := -s) (p := q) (q := p) hr
        (by linear_combination hunit) (neg_pos.mpr h) hq
      simp only [deltaSeq_one, deltaSeq_zero] at hode ⊢
      linear_combination -caseVI1K1 r (-s) q p * hode)
    (fun h ↦ by
      rw [(hasDerivAt_deriv_caseVI1W0_Ioi hr hp h).deriv, deriv_W0_of_pos hr hp h, W0_of_pos h]
      linear_combination caseVI1K1 r s p q * caseVI1Kernel_ode hr hunit h hp)

/-- First-order companion relation linking `caseVI1W1` and `caseVI1W0` on `ℝ \ {0}`. -/
theorem caseVI1_relation {r s p q x : ℝ} (hr : 0 < r) (hs1 : -r < s)
    (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0) (hx : x ≠ 0) :
    (-2 * r * deltaSeq r s 0 ^ 2 * q) * caseVI1W1 r s p q x =
      x * deriv (caseVI1W0 r s p q) x +
        (deltaSeq r s 0 * x + 1 - deltaSeq r s 0 * (deltaSeq r s 1 * p + deltaSeq r s 0 * q)) *
          caseVI1W0 r s p q x := by
  have hδ₀ : deltaSeq r s 0 ≠ 0 := by rw [deltaSeq_zero]; linarith
  have hsr : s + r ≠ 0 := by linarith
  rcases hx.lt_or_gt with hxlt | hxgt
  · rw [(hasDerivAt_caseVI1W0_Iio hr hq1 hxlt).deriv, ← caseVI1K2_eq_symm, W0_of_neg hxlt,
      caseVI1W1_apply, ite_eq_right_iff.mpr fun h ↦ absurd hxlt (not_lt.mpr h),
      caseVI1TildeK2_eq_div hr.ne' hδ₀ hp0.ne hq0.ne, caseVI1KernelDeriv,
      scriptV_eq_scriptU, scriptV_eq_scriptU, deltaSeq_zero]
    field_simp [hr.ne', hsr, hq0.ne]
    ring
  · rw [deriv_W0_of_pos hr hp1 hxgt, W0_of_pos hxgt, caseVI1W1_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hxgt.le h,
      caseVI1TildeK1_eq_div hr.ne' hδ₀ hq0.ne, caseVI1KernelDeriv, caseVI1Kernel, deltaSeq_zero]
    field_simp [hr.ne', hsr, hq0.ne]
    ring

private lemma integrableOn_W0_Ioi {r s p q : ℝ} (hr : 0 < r) (hs1 : -r < s) (hp : -1 < p)
    (hpq : p + q < 0) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * caseVI1W0 r s p q x) (Ioi 0) :=
  IntegrableOn.congr_fun
    ((integrableOn_pow_mul_exp_mul_scriptU_Ioi hr (s := -s) (by linarith) hp hpq n).const_mul
      (caseVI1K1 r s p q))
    (fun _ hx ↦ by rw [W0_of_pos hx, caseVI1Kernel]; ring) measurableSet_Ioi

/-- Polynomial-moment integrability of `caseVI1W0 r s p q` on `ℝ` for `0 < r`, `-r < s < r`,
`-1 < p < 0`, `-1 < q < 0`. -/
theorem integrable_pow_mul_caseVI1W0 {r s p q : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseVI1W0 r s p q x) :=
  integrable_of_Iio_of_Ioi
    (integrableOn_Iio_of_neg
      (IntegrableOn.congr_fun
        ((integrableOn_W0_Ioi (r := r) (s := -s) (p := q) (q := p) hr (by linarith) hq1
          (by linarith) n).const_mul ((-1 : ℝ) ^ n))
        (fun _ (hx : 0 < _) ↦ by
          rw [caseVI1W0_neg (neg_ne_zero.mpr hx.ne'), neg_neg, ← mul_assoc, ← mul_pow,
            neg_one_mul])
        measurableSet_Ioi))
    (integrableOn_W0_Ioi hr hs1 hp1 (by linarith) n)

/-- Polynomial-moment integrability of `caseVI1W1 r s p q` on `ℝ` for `0 < r`, `-r < s < r`,
`-1 < p < 0`, `-1 < q < 0`. -/
theorem integrable_pow_mul_caseVI1W1 {r s p q : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseVI1W1 r s p q x) := by
  have hr_der (s' a b : ℝ) (hs' : -r < s') (ha : -1 < a) (hab : a + b < 0) :
      IntegrableOn (fun x : ℝ ↦ x ^ n * (x * deriv (caseVI1W0 r s' a b) x)) (Ioi 0) := by
    have h1 := integrableOn_pow_mul_exp_mul_scriptU_Ioi hr (s := -s') (by linarith) ha hab (n + 1)
    have h2 : IntegrableOn
        (fun x : ℝ ↦ x ^ (n + 1) * exp (-s' * x) * scriptU (r * x) a (1 + b)) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_mul_scriptU_Ioi (q := 1 + b) hr (s := -s') (by linarith) ha
        (α := ((n + 1 : ℕ) : ℝ)) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])).congr_fun
        (fun _ _ ↦ by dsimp only; rw [rpow_natCast]) measurableSet_Ioi
    exact IntegrableOn.congr_fun
      (((h1.const_mul (r - s')).sub (h2.const_mul (2 * r))).const_mul (caseVI1K1 r s' a b))
      (fun x (hx : 0 < x) ↦ by
        dsimp only [Pi.sub_apply]
        rw [deriv_W0_of_pos hr ha hx, caseVI1KernelDeriv, pow_succ]; ring)
      measurableSet_Ioi
  have hder : Integrable (fun x : ℝ ↦ x ^ n * (x * deriv (caseVI1W0 r s p q) x)) :=
    integrable_of_Iio_of_Ioi
      (integrableOn_Iio_of_neg (IntegrableOn.congr_fun
        ((hr_der (-s) q p (by linarith) hq1 (by linarith)).const_mul ((-1 : ℝ) ^ n))
        (fun x (hx : 0 < x) ↦ by
          rw [deriv_W0_neg hr hq1 (neg_lt_zero.mpr hx), neg_neg, ← mul_assoc, ← mul_pow,
            neg_one_mul]; ring)
        measurableSet_Ioi))
      (hr_der s p q hs1 hp1 (by linarith))
  have hδ₀ : deltaSeq r s 0 ≠ 0 := by rw [deltaSeq_zero]; linarith
  have hη : -2 * r * deltaSeq r s 0 ^ 2 * q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr.ne') (pow_ne_zero 2 hδ₀)) hq0.ne
  have hw0 := integrable_pow_mul_caseVI1W0 hr hs1 hs2 hp1 hp0 hq1 hq0
  let c0 : ℝ := 1 - deltaSeq r s 0 * (deltaSeq r s 1 * p + deltaSeq r s 0 * q)
  refine (((hder.add ((hw0 (n + 1)).const_mul (deltaSeq r s 0))).add
    ((hw0 n).const_mul c0)).const_mul (-2 * r * deltaSeq r s 0 ^ 2 * q)⁻¹).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x (hx : x ≠ 0)
  dsimp only [Pi.add_apply]
  rw [pow_succ x n, inv_mul_eq_iff_eq_mul₀ hη]
  linear_combination x ^ n * (caseVI1_relation hr hs1 hp1 hp0 hq1 hq0 hx).symm

/-- Unit total integral `∫ x : ℝ, caseVI1W0 r s p q x = 1`. -/
theorem integral_caseVI1W0 {r s p q : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0) :
    ∫ x : ℝ, caseVI1W0 r s p q x = 1 := by
  have hint : Integrable (caseVI1W0 r s p q) :=
    (integrable_pow_mul_caseVI1W0 hr hs1 hs2 hp1 hp0 hq1 hq0 0).congr
      (Eventually.of_forall fun _ ↦ by simp only [pow_zero, one_mul])
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn,
    ← setIntegral_congr_set Iio_ae_eq_Iic,
    setIntegral_congr_fun measurableSet_Iio fun _ hx ↦ by
      rw [W0_of_neg hx, mul_assoc],
    setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦ by
      rw [W0_of_pos hx, caseVI1Kernel],
    integral_const_mul, integral_const_mul,
    integral_exp_neg_mul_scriptV_Iio hr hs1 hs2 hq1 (by linarith),
    integral_exp_neg_mul_scriptU_Ioi hr hs1 hs2 hp1 (by linarith), add_comm]
  exact caseVI1_norm_comb hr hs1 hs2 hp1 hp0 hq1 hq0

private lemma tendsto_mul_W0_Ioi {r s p q : ℝ} (hr : 0 < r) (hp : -1 < p) (hpq : p + q < 0) :
    Tendsto (fun x : ℝ ↦ x * caseVI1W0 r s p q x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_const_mul_zero_congr (caseVI1K1 r s p q)
    (tendsto_mul_caseVI1Kernel_nhdsGT (s := s) hr hp hpq)
    (Eventually.mono self_mem_nhdsWithin fun _ hx ↦ by rw [W0_of_pos hx]; ring)

/-- Vanishing of `x * caseVI1W0 r s p q x` at `0±`. -/
theorem tendsto_mul_caseVI1W0_zero {r s p q : ℝ} (hr : 0 < r) (hp1 : -1 < p) (hq1 : -1 < q)
    (hpq : p + q < 0) :
    Tendsto (fun x : ℝ ↦ x * caseVI1W0 r s p q x) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x * caseVI1W0 r s p q x) (𝓝[<] 0) (𝓝 0) :=
  ⟨tendsto_mul_W0_Ioi hr hp1 hpq,
    tendsto_const_mul_zero_congr (-1)
      (tendsto_nhdsLT_of_symm (tendsto_mul_W0_Ioi (r := r) (s := -s) (p := q) (q := p) hr hq1
        (by linarith)) fun x hx ↦ by rw [← caseVI1W0_neg hx.ne])
      (Eventually.of_forall fun _ ↦ by ring)⟩

/-- Matching finite origin limits `-(k₁ / Γ(-q)) * Γ(-p - q)` of the Sturm–Liouville boundary term
at `0⁺` and `0⁻` for all `-1 < p < 0`, `-1 < q < 0`, and `p + q ≤ -1`. -/
theorem tendsto_caseVI1W0_J_zero {r s p q : ℝ} (hr : 0 < r) (hp1 : -1 < p) (hp0 : p < 0)
    (hq1 : -1 < q) (hq0 : q < 0) (hpq : p + q ≤ -1) :
    Tendsto (fun x : ℝ ↦ x * deriv (caseVI1W0 r s p q) x +
        (1 + 2 * s * x + p + q) * caseVI1W0 r s p q x)
      (𝓝[>] 0) (𝓝 (-(caseVI1K1 r s p q / Gamma (-q)) * Gamma (-p - q))) ∧
    Tendsto (fun x : ℝ ↦ x * deriv (caseVI1W0 r s p q) x +
        (1 + 2 * s * x + p + q) * caseVI1W0 r s p q x)
      (𝓝[<] 0) (𝓝 (-(caseVI1K1 r s p q / Gamma (-q)) * Gamma (-p - q))) := by
  have hJr (s' a b : ℝ) (ha : -1 < a) (hab : a + b ≤ -1) :
      Tendsto (fun x : ℝ ↦ x * deriv (caseVI1W0 r s' a b) x +
          (1 + 2 * s' * x + a + b) * caseVI1W0 r s' a b x)
        (𝓝[>] 0) (𝓝 (-(caseVI1K1 r s' a b / Gamma (-b)) * Gamma (-a - b))) := by
    rw [show -(caseVI1K1 r s' a b / Gamma (-b)) * Gamma (-a - b) =
        caseVI1K1 r s' a b * (-Gamma (-a - b) / Gamma (-b)) by ring]
    exact ((tendsto_caseVI1Kernel_J_nhdsGT (s := s') hr ha hab).const_mul
        (caseVI1K1 r s' a b)).congr'
      (Eventually.mono self_mem_nhdsWithin fun _ hx ↦ by
        dsimp only; rw [deriv_W0_of_pos hr ha hx, W0_of_pos hx]; ring)
  refine ⟨hJr s p q hp1 hpq, ?_⟩
  have hbal := caseVI1K1_div_Gamma_eq (r := r) (s := s) hp0 hq0
  rw [caseVI1K2_eq_symm] at hbal
  rw [show -(caseVI1K1 r s p q / Gamma (-q)) * Gamma (-p - q) =
      -(caseVI1K1 r (-s) q p / Gamma (-p)) * Gamma (-q - p) by
    rw [hbal, show -q - p = -p - q by ring]]
  exact tendsto_nhdsLT_of_symm (hJr (-s) q p hq1 (by linarith)) fun x hx ↦ by
    rw [deriv_W0_neg hr hq1 hx, caseVI1W0_neg hx.ne]; ring

/-- Dual-sequence match for `(caseVI1W0 r s p q, caseVI1W1 r s p q)` extending through
`p + q ≤ -1`. -/
theorem caseVI1_eq_dualSeq_of_le {r s p q : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hunit : r ^ 2 - s ^ 2 = 1) (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0)
    (hpq : p + q ≤ -1) :
    let δ₀ := deltaSeq r s 0; let δ₁ := deltaSeq r s 1
    let β₀ := δ₁ * p + δ₀ * q; let α₁ := -(δ₁ ^ 2 * p + δ₀ ^ 2 * q)
    let γ := -2 * r * δ₁ ^ 2 * p
    weightFunctional univ (caseVI1W0 r s p q) (fun n ↦
      (integrable_pow_mul_caseVI1W0 hr hs1 hs2 hp1 hp0 hq1 hq0 n).integrableOn) =
      dualSeq r s β₀ α₁ γ 0 ∧
    weightFunctional univ (caseVI1W1 r s p q) (fun n ↦
      (integrable_pow_mul_caseVI1W1 hr hs1 hs2 hp1 hp0 hq1 hq0 n).integrableOn) =
      dualSeq r s β₀ α₁ γ 1 := by
  have htop_r (s' a b : ℝ) (hs' : -r < s') (ha : -1 < a) (n : ℕ) :
      Tendsto (fun x : ℝ ↦ x ^ n * caseVI1W0 r s' a b x) atTop (𝓝 0) :=
    tendsto_const_mul_zero_congr (caseVI1K1 r s' a b)
      (tendsto_pow_mul_exp_mul_scriptU_atTop hr (s := -s') (by linarith) ha b n)
      (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun _ hx ↦ by
        rw [W0_of_pos hx, caseVI1Kernel]; ring)
  have htop'_r (s' a b : ℝ) (hs' : -r < s') (ha : -1 < a) (n : ℕ) :
      Tendsto (fun x : ℝ ↦ x ^ n * (x * deriv (caseVI1W0 r s' a b) x)) atTop (𝓝 0) :=
    (tendsto_pow_mul_caseVI1KernelDeriv_atTop hr hs' ha (caseVI1K1 r s' a b) n).congr'
      (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun _ hx ↦ by
        dsimp only; rw [deriv_W0_of_pos hr ha hx])
  exact caseVI1_split_zero_eq_dualSeq hr hs1 hs2 hunit hp0.ne hq0.ne
    (fun _ hx ↦ hx.lt_or_gt.elim (fun h ↦ (hasDerivAt_caseVI1W0_Iio hr hq1 h).differentiableAt)
      (fun h ↦ (hasDerivAt_caseVI1W0_Ioi hr hp1 h).differentiableAt))
    (fun _ hx ↦ hx.lt_or_gt.elim
      (fun h ↦ (hasDerivAt_deriv_caseVI1W0_Iio hr hq1 h).differentiableAt)
      (fun h ↦ (hasDerivAt_deriv_caseVI1W0_Ioi hr hp1 h).differentiableAt))
    (integrable_pow_mul_caseVI1W0 hr hs1 hs2 hp1 hp0 hq1 hq0)
    (integrable_pow_mul_caseVI1W1 hr hs1 hs2 hp1 hp0 hq1 hq0)
    (integral_caseVI1W0 hr hs1 hs2 hp1 hp0 hq1 hq0)
    (tendsto_mul_caseVI1W0_zero hr hp1 hq1 (by linarith))
    (tendsto_caseVI1W0_J_zero hr hp1 hp0 hq1 hq0 hpq)
    (fun n ↦ tendsto_atBot_of_symm ((-1 : ℝ) ^ n) (htop_r (-s) q p (by linarith) hq1 n)
      fun _ hx ↦ by
        rw [← caseVI1W0_neg hx.ne, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg])
    (htop_r s p q hs1 hp1)
    (fun n ↦ tendsto_atBot_of_symm ((-1 : ℝ) ^ n) (htop'_r (-s) q p (by linarith) hq1 n)
      fun _ hx ↦ by
        rw [deriv_W0_neg hr hq1 hx, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]; ring)
    (htop'_r s p q hs1 hp1)
    (fun _ hx ↦ caseVI1W0_ode hr hunit hp1 hq1 hx)
    (fun _ hx ↦ caseVI1_relation hr hs1 hp1 hp0 hq1 hq0 hx)

/-- Dual-sequence identification for `(caseVI1W0 r s p q, caseVI1W1 r s p q)` under standard Lean
axioms when `-2 < p + q < -1`. -/
theorem caseVI1_eq_dualSeq {r s p q : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hunit : r ^ 2 - s ^ 2 = 1) (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0)
    (hpq1 : p + q < -1) :
    let δ₀ := deltaSeq r s 0; let δ₁ := deltaSeq r s 1
    let β₀ := δ₁ * p + δ₀ * q; let α₁ := -(δ₁ ^ 2 * p + δ₀ ^ 2 * q)
    let γ := -2 * r * δ₁ ^ 2 * p
    weightFunctional univ (caseVI1W0 r s p q) (fun n ↦
      (integrable_pow_mul_caseVI1W0 hr hs1 hs2 hp1 hp0 hq1 hq0 n).integrableOn) =
      dualSeq r s β₀ α₁ γ 0 ∧
    weightFunctional univ (caseVI1W1 r s p q) (fun n ↦
      (integrable_pow_mul_caseVI1W1 hr hs1 hs2 hp1 hp0 hq1 hq0 n).integrableOn) =
      dualSeq r s β₀ α₁ γ 1 :=
  caseVI1_eq_dualSeq_of_le hr hs1 hs2 hunit hp1 hp0 hq1 hq0 hpq1.le

/-- `2`-orthogonality on `ℝ` for `(caseVI1W0 r s p q, caseVI1W1 r s p q)` under standard Lean
axioms. -/
theorem caseVI1_isDOrthogonal {r s p q : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hunit : r ^ 2 - s ^ 2 = 1) (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0)
    (hpq1 : p + q < -1) :
    let δ₀ := deltaSeq r s 0; let δ₁ := deltaSeq r s 1
    let β₀ := δ₁ * p + δ₀ * q; let α₁ := -(δ₁ ^ 2 * p + δ₀ ^ 2 * q)
    let γ := -2 * r * δ₁ ^ 2 * p
    IsDOrthogonal 2 (polySeq r s β₀ α₁ γ) ![
      weightFunctional univ (caseVI1W0 r s p q) fun n ↦
        (integrable_pow_mul_caseVI1W0 hr hs1 hs2 hp1 hp0 hq1 hq0 n).integrableOn,
      weightFunctional univ (caseVI1W1 r s p q) fun n ↦
        (integrable_pow_mul_caseVI1W1 hr hs1 hs2 hp1 hp0 hq1 hq0 n).integrableOn] :=
  let ⟨hu₀, hu₁⟩ := caseVI1_eq_dualSeq hr hs1 hs2 hunit hp1 hp0 hq1 hq0 hpq1
  isDOrthogonal_of_eq_dualSeq hu₀ hu₁ (gammaCoeff_caseVI1_ne_zero hr hs1 hs2 hp0 hq0)

/-- Concrete rational parameter instantiation of `caseVI1_isDOrthogonal` at `r = 5 / 4`,
`s = 3 / 4`, `p = -3 / 4`, `q = -3 / 4` (`β₀ = -9 / 8`, `α₁ = 51 / 16`, `γ = 15 / 32`). -/
theorem caseVI1_rat_witness :
    let r : ℝ := 5 / 4
    let s : ℝ := 3 / 4
    let p : ℝ := -3 / 4
    let q : ℝ := -3 / 4
    have hr : 0 < r := by norm_num
    have hs1 : -r < s := by norm_num
    have hs2 : s < r := by norm_num
    have hp1 : -1 < p := by norm_num
    have hp0 : p < 0 := by norm_num
    have hq1 : -1 < q := by norm_num
    have hq0 : q < 0 := by norm_num
    IsDOrthogonal 2 (polySeq (5 / 4 : ℝ) (3 / 4) (-9 / 8) (51 / 16) (15 / 32)) ![
      weightFunctional univ (caseVI1W0 r s p q) fun n ↦
        (integrable_pow_mul_caseVI1W0 hr hs1 hs2 hp1 hp0 hq1 hq0 n).integrableOn,
      weightFunctional univ (caseVI1W1 r s p q) fun n ↦
        (integrable_pow_mul_caseVI1W1 hr hs1 hs2 hp1 hp0 hq1 hq0 n).integrableOn] := by
  have h := caseVI1_isDOrthogonal (r := 5 / 4) (s := 3 / 4) (p := -3 / 4) (q := -3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [deltaSeq_zero, deltaSeq_one,
    show ((3 / 4 : ℝ) - 5 / 4) * (-3 / 4) + ((3 / 4 : ℝ) + 5 / 4) * (-3 / 4) = -9 / 8 by norm_num,
    show -(((3 / 4 : ℝ) - 5 / 4) ^ 2 * (-3 / 4) + ((3 / 4 : ℝ) + 5 / 4) ^ 2 * (-3 / 4)) =
      51 / 16 by norm_num,
    show -2 * (5 / 4 : ℝ) * ((3 / 4 : ℝ) - 5 / 4) ^ 2 * (-3 / 4) = 15 / 32 by norm_num] using h

end ModifiedTricomiCase

end Papers.arxiv_2212_11949

end
