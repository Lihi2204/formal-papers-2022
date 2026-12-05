module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_04858.HypergeometricSeries
public import Papers.arxiv_2211_04858.TypeIIZeros
public import TauCeti.Analysis.Complex.Conformal.Hurwitz

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.FieldTheory.Separable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Mehler–Heine Asymptotics and Smallest Zeros for Type II and Multiple Laguerre Polynomials

Formalizes Section 3.4 (first subsubsection: Proposition L618–634) of Van Assche and Wolfs,
*"Multiple orthogonal polynomials associated with the exponential integral"* (`arXiv:2211.04858`):

1. **Laplace–Bessel representation and unbounded positive zeros of `{}_0F_2`**:
   proves `laplace_hgSeries_0F2` expressing the Laplace-type integral of
   `{}_0F_2(-; a, b; -x t)` in terms of `Real.besselJ (a - 1) (2 * √x)`, and deduces
   `not_bddAbove_posZeros_0F2` via higher-order Laplace derivatives and Liouville energy bounds.
2. **Complex zero localization and multiplicity enumeration of `{}_0F_2`**:
   proves via Hurwitz's theorem (`TauCeti.hurwitz`) and Mehler–Heine convergence that all complex
   zeros of `z ↦ {}_0F_2(-; a, b; -c z)` (`a, b, c > 0`) lie in `(0, ∞)`, and defines the
   nondecreasing multiplicity-counted zero enumeration `posZeroWithMult₀F₂`.
3. **Mehler–Heine asymptotics and smallest-zero convergence (Proposition L618–634)**:
   proves locally uniform convergence on `ℂ` for `typeIIPoly` and `multiLaguerreII`, convergence of
   `N^2 * p_{j, N}` and `N^2 * l_{j, N}` to the zeros of `{}_0F_2`, and the ratio limit
   `p_{j, N} / l_{j, N} → q₁`.

## Main declarations

* `laplace_hgSeries_0F2`, `not_bddAbove_posZeros_0F2`.
* `hgSeries_0F2_pos_of_nonpos`, `mem_Ioi_of_hgSeriesC_0F2_eq_zero`, `posZeroWithMult₀F₂`,
  `posZeroWithMult₀F₂_pos`, `hgSeries_posZeroWithMult₀F₂`, `monotone_posZeroWithMult₀F₂`,
  `posZeroWithMult₀F₂_eq_mul_posZeroWithMult₀F₂_mul`.
* `tendstoLocallyUniformlyOn_typeIIPoly_mehlerHeine`,
  `tendstoLocallyUniformlyOn_multiLaguerreII_mehlerHeine`,
  `tendsto_typeIIZero_mehlerHeine`, `tendsto_multiLaguerreIIZero_mehlerHeine`,
  `tendsto_typeIIZero_div_multiLaguerreIIZero`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 3.4, Proposition (lines 618–628): `tendstoLocallyUniformlyOn_typeIIPoly_mehlerHeine`,
    `tendsto_typeIIZero_mehlerHeine`.
  - Section 3.4, lines 630–634: `tendstoLocallyUniformlyOn_multiLaguerreII_mehlerHeine`,
    `tendsto_multiLaguerreIIZero_mehlerHeine`, `tendsto_typeIIZero_div_multiLaguerreIIZero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Complex Filter Finset MeasureTheory Metric Polynomial Set
open scoped Nat Topology

/-! ### 1. Private Combinatorial, Analytic, and Bessel Helpers -/

section Helpers

private lemma ascPochhammer_eval_pos_of_pos {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_eval_ge_min {r : ℝ} (hr : 0 < r) (k : ℕ) :
    min r 1 ≤ (ascPochhammer ℝ k).eval r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ r + (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
        linarith
      exact ih.trans (le_mul_of_one_le_right (ascPochhammer_eval_pos_of_pos hr k).le hk1)

private lemma ascPochhammer_succ_eval_ge_mul_factorial {r : ℝ} (hr : 0 < r) (k : ℕ) :
    r * (k ! : ℝ) ≤ (ascPochhammer ℝ (k + 1)).eval r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ r + ((k + 1 : ℕ) : ℝ) := by linarith
    calc r * (((k + 1 : ℕ) : ℝ) * (k ! : ℝ))
        = (r * (k ! : ℝ)) * ((k + 1 : ℕ) : ℝ) := by ring
      _ ≤ (ascPochhammer ℝ (k + 1)).eval r * (r + ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul ih h1 (by positivity) (ascPochhammer_eval_pos_of_pos hr (k + 1)).le

private lemma ascPochhammer_eval_eq_prod_range {K : Type*} [CommRing K] (x : K) (r : ℕ) :
    (ascPochhammer K r).eval x = ∏ i ∈ range r, (x + (i : K)) := by
  induction r with
  | zero => simp
  | succ r ih => rw [ascPochhammer_succ_eval, prod_range_succ, ih]

private lemma abs_generalizedCoeff_0F2_le_exp_term {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, ∀ k : ℕ,
      |Hypergeometric.generalizedCoeff ![] ![a, b] u k| ≤ M * (ε * |u|) ^ k / (k ! : ℝ) := by
  have htend : Tendsto (fun m : ℕ ↦ ε⁻¹ ^ (m + 1) / (m ! : ℝ)) atTop (𝓝 0) := by
    have hsum : Summable (fun m : ℕ ↦ ε⁻¹ ^ m / (m ! : ℝ)) := by
      simpa [div_eq_mul_inv] using Real.summable_pow_div_factorial ε⁻¹
    have hsum1 : Summable (fun m : ℕ ↦ ε⁻¹ ^ (m + 1) / (m ! : ℝ)) :=
      (hsum.mul_left ε⁻¹).congr fun m ↦ by rw [pow_succ']; ring
    simpa [Nat.cofinite_eq_atTop] using hsum1.tendsto_cofinite_zero
  obtain ⟨B, hB⟩ := (isBounded_range_of_tendsto _ htend).subset_closedBall 0
  have hB_ge : ∀ m : ℕ, ε⁻¹ ^ (m + 1) / (m ! : ℝ) ≤ max B 1 := fun m ↦ by
    have hmem := hB (Set.mem_range_self m)
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hmem
    exact hmem.trans (le_max_left B 1)
  refine ⟨max 1 (max B 1 / (a * b)), by positivity, fun u k ↦ ?_⟩
  cases k with
  | zero =>
    simp only [Hypergeometric.generalizedCoeff_zero, abs_one, pow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one]
    exact le_max_left 1 _
  | succ m =>
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_zero, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpa : a * (m ! : ℝ) ≤ (ascPochhammer ℝ (m + 1)).eval a :=
      ascPochhammer_succ_eval_ge_mul_factorial ha m
    have hpb : b ≤ (ascPochhammer ℝ (m + 1)).eval b := by
      have h1 := ascPochhammer_succ_eval_ge_mul_factorial hb m
      have hm1 : (1 : ℝ) ≤ (m ! : ℝ) := by exact_mod_cast m.factorial_pos
      nlinarith
    have hfac : (0 : ℝ) < ((m + 1)! : ℝ) := by positivity
    have hden_pos : 0 < ((m + 1)! : ℝ) * (a * (m ! : ℝ) * b) := by positivity
    have hden_le : ((m + 1)! : ℝ) * (a * (m ! : ℝ) * b) ≤
        ((m + 1)! : ℝ) * ((ascPochhammer ℝ (m + 1)).eval a *
          (ascPochhammer ℝ (m + 1)).eval b) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hpa hpb hb.le (ascPochhammer_eval_pos_of_pos ha (m + 1)).le) hfac.le
    have habs : |1 * u ^ (m + 1) / (((m + 1)! : ℝ) * ((ascPochhammer ℝ (m + 1)).eval a *
          (ascPochhammer ℝ (m + 1)).eval b))| =
        |u| ^ (m + 1) / (((m + 1)! : ℝ) * ((ascPochhammer ℝ (m + 1)).eval a *
          (ascPochhammer ℝ (m + 1)).eval b)) := by
      rw [one_mul, abs_div, abs_pow,
        abs_of_pos (mul_pos hfac (mul_pos (ascPochhammer_eval_pos_of_pos ha (m + 1))
          (ascPochhammer_eval_pos_of_pos hb (m + 1))))]
    rw [habs]
    have hstep1 : |u| ^ (m + 1) / (((m + 1)! : ℝ) * ((ascPochhammer ℝ (m + 1)).eval a *
          (ascPochhammer ℝ (m + 1)).eval b)) ≤
        |u| ^ (m + 1) / (((m + 1)! : ℝ) * (a * (m ! : ℝ) * b)) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    refine hstep1.trans ?_
    have hBm : (m ! : ℝ)⁻¹ ≤ max B 1 * ε ^ (m + 1) := by
      have h1 := hB_ge m
      rw [inv_pow, div_eq_mul_inv, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hε (m + 1))]
        at h1
      simpa using h1
    have hBm2 : (a * (m ! : ℝ) * b)⁻¹ ≤ (max B 1 / (a * b)) * ε ^ (m + 1) := by
      calc (a * (m ! : ℝ) * b)⁻¹ = (a * b)⁻¹ * (m ! : ℝ)⁻¹ := by ring
        _ ≤ (a * b)⁻¹ * (max B 1 * ε ^ (m + 1)) := by gcongr
        _ = (max B 1 / (a * b)) * ε ^ (m + 1) := by ring
    calc |u| ^ (m + 1) / (((m + 1)! : ℝ) * (a * (m ! : ℝ) * b))
        = (a * (m ! : ℝ) * b)⁻¹ * |u| ^ (m + 1) / ((m + 1)! : ℝ) := by ring
      _ ≤ ((max B 1 / (a * b)) * ε ^ (m + 1)) * |u| ^ (m + 1) / ((m + 1)! : ℝ) := by gcongr
      _ ≤ max 1 (max B 1 / (a * b)) * (ε * |u|) ^ (m + 1) / ((m + 1)! : ℝ) := by
          rw [mul_pow, ← mul_assoc]; gcongr; exact le_max_right (1 : ℝ) _

private lemma abs_hgSeries_0F2_le_mul_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, |hgSeries ![] ![a, b] u| ≤ M * Real.exp (ε * |u|) := by
  obtain ⟨M, hM, hbound⟩ := abs_generalizedCoeff_0F2_le_exp_term ha hb hε
  refine ⟨M, hM, fun u ↦ ?_⟩
  have hsum_c : Summable (Hypergeometric.generalizedCoeff ![] ![a, b] u) :=
    summable_generalizedCoeff_of_le (by decide : 0 ≤ 2) (fun j k ↦ by
      fin_cases j
      · change a + (k : ℝ) ≠ 0; linarith [Nat.cast_nonneg (α := ℝ) k]
      · change b + (k : ℝ) ≠ 0; linarith [Nat.cast_nonneg (α := ℝ) k]) u
  have hsum_e : Summable (fun k : ℕ ↦ M * (ε * |u|) ^ k / (k ! : ℝ)) :=
    ((Real.summable_pow_div_factorial (ε * |u|)).mul_left M).congr fun k ↦ by ring
  rw [hgSeries_def]
  calc |∑' k : ℕ, Hypergeometric.generalizedCoeff ![] ![a, b] u k|
      ≤ ∑' k : ℕ, |Hypergeometric.generalizedCoeff ![] ![a, b] u k| :=
        norm_tsum_le_tsum_norm hsum_c.norm
    _ ≤ ∑' k : ℕ, M * (ε * |u|) ^ k / (k ! : ℝ) :=
        hsum_c.norm.tsum_le_tsum (fun k ↦ hbound u k) hsum_e
    _ = M * Real.exp (ε * |u|) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
        exact tsum_congr fun k ↦ by ring

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  have hgam : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) * (r * t) ^ (a - 1)) (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ (a - 1)) 0 hr).mpr
    rw [mul_zero] at h
    exact h (Real.GammaIntegral_convergent ha)
  have heq : EqOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t)))
      (fun t : ℝ ↦ r ^ (1 - a) * (Real.exp (-(r * t)) * (r * t) ^ (a - 1))) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    dsimp only
    rw [Real.mul_rpow hr.le ht0.le]
    calc t ^ (a - 1) * Real.exp (-(r * t))
        = (r ^ (1 - a) * r ^ (a - 1)) * (t ^ (a - 1) * Real.exp (-(r * t))) := by
            rw [← Real.rpow_add hr]; simp
      _ = r ^ (1 - a) * (Real.exp (-(r * t)) * (r ^ (a - 1) * t ^ (a - 1))) := by ring
  exact IntegrableOn.congr_fun (hgam.const_mul (r ^ (1 - a))) heq.symm measurableSet_Ioi

private lemma nonneg_of_generalizedCoeff_0F2_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ Hypergeometric.generalizedCoeff ![] ![a, b] x k := by
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_zero, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact div_nonneg (mul_nonneg zero_le_one (pow_nonneg hx k))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (ascPochhammer_eval_pos_of_pos ha k).le
      (ascPochhammer_eval_pos_of_pos hb k).le))

private lemma hgSeries_0F2_continuous {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (fun u : ℝ ↦ hgSeries ![] ![a, b] u) := by
  have hcd := contDiff_hgSeries (by decide : 0 ≤ 2) (a := ![]) (b := ![a, b]) fun j k ↦ by
    fin_cases j
    · change a + (k : ℝ) ≠ 0; linarith [Nat.cast_nonneg (α := ℝ) k]
    · change b + (k : ℝ) ≠ 0; linarith [Nat.cast_nonneg (α := ℝ) k]
  exact hcd.continuous

private lemma gamma_add_nat_eq_mul_ascPochhammer {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Real.Gamma (r + (k : ℝ)) = Real.Gamma r * (ascPochhammer ℝ k).eval r := by
  have hr_ne : ∀ m : ℕ, r ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := Real.Gamma_add_nat_div_Gamma_eq r hr_ne (n := k)
  rwa [div_eq_iff (Real.Gamma_pos_of_pos hr).ne', mul_comm] at h

end Helpers

/-! ### 2. Laplace–Bessel Representation of `{}_0F_2` -/

section LaplaceBessel

/-- **Laplace–Bessel integral identity**: for `a, b, x > 0`,
`∫_0^∞ t^{b-1} e^{-t} {}_0F_2(-; a, b; -x t) dt = Γ(b) Γ(a) x^{(1-a)/2} J_{a-1}(2 √x)`. -/
theorem laplace_hgSeries_0F2 {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), t ^ (b - 1) * Real.exp (-t) * hgSeries ![] ![a, b] (-(x * t)) =
      Real.Gamma b * Real.Gamma a * x ^ ((1 - a) / 2) * Real.besselJ (a - 1) (2 * √x) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun k t ↦
    t ^ (b - 1) * Real.exp (-t) * Hypergeometric.generalizedCoeff ![] ![a, b] (-(x * t)) k
  have hF_simp : ∀ k : ℕ, ∀ t ∈ Ioi (0 : ℝ),
      F k t = Hypergeometric.generalizedCoeff ![] ![a, b] (-x) k *
        (t ^ ((b + (k : ℝ)) - 1) * Real.exp (-(1 * t))) := by
    intro k t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    dsimp only [F]
    rw [generalizedCoeff_eq_one_mul_pow ![] ![a, b] (-(x * t)) k,
      generalizedCoeff_eq_one_mul_pow ![] ![a, b] (-x) k,
      show -(x * t) = (-x) * t by ring, mul_pow, ← Real.rpow_natCast t k, one_mul]
    have hpow : t ^ (b - 1) * t ^ (k : ℝ) = t ^ (b + (k : ℝ) - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    linear_combination Hypergeometric.generalizedCoeff ![] ![a, b] 1 k *
      (-x) ^ k * Real.exp (-t) * hpow
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := by
    intro k
    have hbk : 0 < b + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact IntegrableOn.congr_fun
      ((integrableOn_rpow_mul_exp_neg_mul_Ioi hbk zero_lt_one).const_mul _)
      (fun t ht ↦ (hF_simp k t ht).symm) measurableSet_Ioi
  have hF_norm : ∀ k : ℕ, ∫ t, ‖F k t‖ ∂μ =
      Real.Gamma b * Hypergeometric.generalizedCoeff ![] ![a, b] x k * (ascPochhammer ℝ k).eval b :=
    fun k ↦ by
    have hbk : 0 < b + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have heq : EqOn (fun t ↦ ‖F k t‖)
        (fun t ↦ |Hypergeometric.generalizedCoeff ![] ![a, b] (-x) k| *
          (t ^ ((b + (k : ℝ)) - 1) * Real.exp (-(1 * t)))) (Ioi 0) := by
      intro t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      dsimp only
      rw [Real.norm_eq_abs, hF_simp k t ht, abs_mul,
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.exp_pos _))]
    change ∫ t in Ioi (0 : ℝ), ‖F k t‖ = _
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hbk zero_lt_one, one_div_one, Real.one_rpow, one_mul,
      gamma_add_nat_eq_mul_ascPochhammer hb k]
    have habs : |Hypergeometric.generalizedCoeff ![] ![a, b] (-x) k| =
        Hypergeometric.generalizedCoeff ![] ![a, b] x k := by
      rw [generalizedCoeff_eq_one_mul_pow ![] ![a, b] (-x) k,
        generalizedCoeff_eq_one_mul_pow ![] ![a, b] x k, abs_mul, abs_pow, abs_neg,
        abs_of_pos hx, abs_of_nonneg (nonneg_of_generalizedCoeff_0F2_nonneg ha hb zero_le_one k)]
    rw [habs]; ring
  have hF_val : ∀ k : ℕ, ∫ t, F k t ∂μ =
      Real.Gamma b * Hypergeometric.generalizedCoeff ![] ![a] (-x) k := fun k ↦ by
    have hbk : 0 < b + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    change ∫ t in Ioi (0 : ℝ), F k t = _
    rw [setIntegral_congr_fun measurableSet_Ioi (hF_simp k), integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hbk zero_lt_one, one_div_one, Real.one_rpow, one_mul,
      gamma_add_nat_eq_mul_ascPochhammer hb k, Hypergeometric.generalizedCoeff_def,
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_zero, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpb : (ascPochhammer ℝ k).eval b ≠ 0 := (ascPochhammer_eval_pos_of_pos hb k).ne'
    field_simp [hpb]
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂μ) := by
    have h0F1 : Summable (Hypergeometric.generalizedCoeff ![] ![a] x) :=
      summable_generalizedCoeff_of_le (by decide : 0 ≤ 1) (fun j k ↦ by
        fin_cases j; change a + (k : ℝ) ≠ 0; linarith [Nat.cast_nonneg (α := ℝ) k]) x
    refine (h0F1.mul_left (Real.Gamma b)).congr fun k ↦ ?_
    rw [hF_norm k, Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpb : (ascPochhammer ℝ k).eval b ≠ 0 := (ascPochhammer_eval_pos_of_pos hb k).ne'
    field_simp [hpb]
  have htsum_eq : ∀ t : ℝ,
      t ^ (b - 1) * Real.exp (-t) * hgSeries ![] ![a, b] (-(x * t)) = ∑' k : ℕ, F k t := by
    intro t; rw [hgSeries_def, ← tsum_mul_left]
  simp_rw [htsum_eq]
  rw [← integral_tsum_of_summable_integral_norm hF_int hsum_norm]
  have hsum_val : HasSum (fun k : ℕ ↦ ∫ t, F k t ∂μ)
      (Real.Gamma b * Real.Gamma a * x ^ ((1 - a) / 2) * Real.besselJ (a - 1) (2 * √x)) := by
    have hbes := Complex.hasSum_besselJ ((a - 1 : ℝ) : ℂ) ((2 * √x : ℝ) : ℂ)
    rw [← Real.ofReal_besselJ_of_pos (a - 1) (by positivity)] at hbes
    have hbes_real : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (√x) ^ (2 * (j : ℝ) + (a - 1)) /
          ((j ! : ℝ) * Real.Gamma ((j : ℝ) + (a - 1) + 1)))
        (Real.besselJ (a - 1) (2 * √x)) := by
      refine (Complex.reCLM.hasSum hbes).congr_fun fun j ↦ ?_
      dsimp only [Complex.reCLM_apply]
      have hdiv : ((2 * √x : ℝ) : ℂ) / 2 = (√x : ℂ) := by push_cast; ring
      have hexp : (2 : ℂ) * (j : ℂ) + ((a - 1 : ℝ) : ℂ) =
          ((2 * (j : ℝ) + (a - 1) : ℝ) : ℂ) := by push_cast; ring
      have hgam_eq : Complex.Gamma ((j : ℂ) + ((a - 1 : ℝ) : ℂ) + 1) =
          ((Real.Gamma ((j : ℝ) + (a - 1) + 1) : ℝ) : ℂ) := by
        rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
      have hcast : (-1 : ℂ) ^ j * ((√x ^ (2 * (j : ℝ) + (a - 1)) : ℝ) : ℂ) /
            ((j ! : ℂ) * (Real.Gamma ((j : ℝ) + (a - 1) + 1) : ℂ)) =
          (((-1 : ℝ) ^ j * √x ^ (2 * (j : ℝ) + (a - 1)) /
            ((j ! : ℝ) * Real.Gamma ((j : ℝ) + (a - 1) + 1)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hdiv, hexp, ← Complex.ofReal_cpow (Real.sqrt_nonneg x), hgam_eq, hcast, Complex.ofReal_re]
    refine (hbes_real.mul_left (Real.Gamma b * Real.Gamma a * x ^ ((1 - a) / 2))).congr_fun
      fun k ↦ ?_
    rw [hF_val k, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_zero, Fin.prod_univ_one,
      Matrix.cons_val_zero]
    have hgam_a : Real.Gamma ((k : ℝ) + (a - 1) + 1) =
        Real.Gamma a * (ascPochhammer ℝ k).eval a := by
      rw [show (k : ℝ) + (a - 1) + 1 = a + (k : ℝ) by ring]
      exact gamma_add_nat_eq_mul_ascPochhammer ha k
    have hpow_sx : x ^ ((1 - a) / 2) * (√x) ^ (2 * (k : ℝ) + (a - 1)) = x ^ k := by
      rw [Real.sqrt_eq_rpow x, ← Real.rpow_mul hx.le, ← Real.rpow_add hx,
        show (1 - a) / 2 + 1 / 2 * (2 * (k : ℝ) + (a - 1)) = (k : ℝ) by ring, Real.rpow_natCast]
    have ha_pos : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hpa : (ascPochhammer ℝ k).eval a ≠ 0 := (ascPochhammer_eval_pos_of_pos ha k).ne'
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [hgam_a]
    calc Real.Gamma b * (1 * (-x) ^ k / ((k ! : ℝ) * (ascPochhammer ℝ k).eval a))
        = Real.Gamma b * (Real.Gamma a / Real.Gamma a) *
            ((-1 : ℝ) ^ k * x ^ k / ((k ! : ℝ) * (ascPochhammer ℝ k).eval a)) := by
            rw [div_self ha_pos, mul_one, one_mul, neg_eq_neg_one_mul, mul_pow]
      _ = Real.Gamma b * Real.Gamma a * x ^ ((1 - a) / 2) *
            ((-1 : ℝ) ^ k * (√x) ^ (2 * (k : ℝ) + (a - 1)) /
              ((k ! : ℝ) * (Real.Gamma a * (ascPochhammer ℝ k).eval a))) := by
            rw [← hpow_sx]; ring
  exact hsum_val.tsum_eq

end LaplaceBessel

/-! ### 3. Unbounded Positive Zeros of `{}_0F_2(-; a, b; -c x)` -/

section UnboundedZeros0F2

private def laplaceF₀F₂ (a b : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * u ^ (b + (m : ℝ) - 1) * hgSeries ![] ![a, b] (-u)

private lemma integrableOn_laplaceF₀F₂ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      Real.exp (-s * u) * u ^ (b + (m : ℝ) - 1) * hgSeries ![] ![a, b] (-u)) (Ioi 0) := by
  obtain ⟨M, hM, hbound⟩ := abs_hgSeries_0F2_le_mul_exp ha hb (half_pos hs)
  have hdom : IntegrableOn (fun u : ℝ ↦ M * (u ^ (b + (m : ℝ) - 1) * Real.exp (-(s / 2 * u))))
      (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (half_pos hs)).const_mul M
  have hcont : ContinuousOn (fun u : ℝ ↦
      Real.exp (-s * u) * u ^ (b + (m : ℝ) - 1) * hgSeries ![] ![a, b] (-u)) (Ioi 0) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (continuousOn_id.rpow_const fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne')).mul
      ((hgSeries_0F2_continuous ha hb).comp continuous_neg).continuousOn
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := mem_Ioi.mp hu
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
  have h1 := hbound (-u)
  rw [abs_neg, abs_of_pos hu0] at h1
  calc Real.exp (-s * u) * u ^ (b + (m : ℝ) - 1) * |hgSeries ![] ![a, b] (-u)|
      ≤ Real.exp (-s * u) * u ^ (b + (m : ℝ) - 1) * (M * Real.exp (s / 2 * u)) := by gcongr
    _ = M * (u ^ (b + (m : ℝ) - 1) * (Real.exp (-s * u) * Real.exp (s / 2 * u))) := by ring
    _ = M * (u ^ (b + (m : ℝ) - 1) * Real.exp (-(s / 2 * u))) := by
        rw [← Real.exp_add]; congr 3; ring

private lemma hasDerivAt_laplaceF₀F₂ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ)
    {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt (laplaceF₀F₂ a b m) (-laplaceF₀F₂ a b (m + 1) s₀) s₀ := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun s u ↦
    Real.exp (-s * u) * u ^ (b + (m : ℝ) - 1) * hgSeries ![] ![a, b] (-u)
  let F' : ℝ → ℝ → ℝ := fun s u ↦
    -(Real.exp (-s * u) * u ^ (b + ((m + 1 : ℕ) : ℝ) - 1) * hgSeries ![] ![a, b] (-u))
  let sSet : Set ℝ := Ioo (s₀ / 2) (2 * s₀)
  have hsSet : sSet ∈ 𝓝 s₀ := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨M, hM, hbound⟩ := abs_hgSeries_0F2_le_mul_exp ha hb (show 0 < s₀ / 4 by linarith)
  let bound : ℝ → ℝ := fun u ↦ M * (u ^ (b + ((m + 1 : ℕ) : ℝ) - 1) * Real.exp (-(s₀ / 4 * u)))
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) μ := by
    filter_upwards [eventually_gt_nhds hs₀]
    exact fun s hs ↦ (integrableOn_laplaceF₀F₂ ha hb m hs).aestronglyMeasurable
  have hF_int : Integrable (F s₀) μ := integrableOn_laplaceF₀F₂ ha hb m hs₀
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ :=
    (integrableOn_laplaceF₀F₂ ha hb (m + 1) hs₀).neg.aestronglyMeasurable
  have hbound_int : Integrable bound μ :=
    (integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)])
      (by linarith)).const_mul M
  have h_bound : ∀ᵐ u ∂μ, ∀ s ∈ sSet, ‖F' s u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
    have hu0 : 0 < u := mem_Ioi.mp hu
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
    have h1 := hbound (-u)
    rw [abs_neg, abs_of_pos hu0] at h1
    have hexp : Real.exp (-s * u) ≤ Real.exp (-(s₀ / 2) * u) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    calc Real.exp (-s * u) * u ^ (b + ((m + 1 : ℕ) : ℝ) - 1) * |hgSeries ![] ![a, b] (-u)|
        ≤ Real.exp (-(s₀ / 2) * u) * u ^ (b + ((m + 1 : ℕ) : ℝ) - 1) *
            (M * Real.exp (s₀ / 4 * u)) := by gcongr
      _ = M * (u ^ (b + ((m + 1 : ℕ) : ℝ) - 1) *
            (Real.exp (-(s₀ / 2) * u) * Real.exp (s₀ / 4 * u))) := by ring
      _ = M * (u ^ (b + ((m + 1 : ℕ) : ℝ) - 1) * Real.exp (-(s₀ / 4 * u))) := by
          rw [← Real.exp_add]; congr 3; ring
  have h_diff : ∀ᵐ u ∂μ, ∀ s ∈ sSet, HasDerivAt (F · u) (F' s u) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s _
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x * u)) (-u * Real.exp (-s * u)) s := by
      have hl : HasDerivAt (fun x : ℝ ↦ -x * u) (-u) s := by
        simpa using (hasDerivAt_id s).neg.mul_const u
      simpa [mul_comm] using hl.exp
    refine ((hexp.mul_const _).mul_const _).congr_deriv ?_
    have hpow : u * u ^ (b + (m : ℝ) - 1) = u ^ (b + ((m + 1 : ℕ) : ℝ) - 1) := by
      conv_lhs => arg 1; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu0]; congr 1; push_cast; ring
    dsimp only [F']
    linear_combination -Real.exp (-s * u) * hgSeries ![] ![a, b] (-u) * hpow
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hsSet hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  have hneg : ∫ u in Ioi (0 : ℝ), F' s₀ u = -laplaceF₀F₂ a b (m + 1) s₀ := by
    dsimp only [F', laplaceF₀F₂]; rw [integral_neg]
  change HasDerivAt (laplaceF₀F₂ a b m) (∫ u in Ioi (0 : ℝ), F' s₀ u) s₀ at hres
  rwa [hneg] at hres

private lemma laplaceF₀F₂_zero_eq_bessel {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    laplaceF₀F₂ a b 0 (4 / r ^ 2) =
      (Real.Gamma b * Real.Gamma a * 4 ^ (-b + (a - 1) / 2)) *
        r ^ (2 * b - a + 1 / 2) * (√r * Real.besselJ (a - 1) r) := by
  set s : ℝ := 4 / r ^ 2
  have hs : 0 < s := by positivity
  have heq : EqOn
      (fun u : ℝ ↦ Real.exp (-s * u) * u ^ (b + (0 : ℕ) - 1) * hgSeries ![] ![a, b] (-u))
      (fun u : ℝ ↦ s ^ (1 - b) * ((s * u) ^ (b - 1) * Real.exp (-(s * u)) *
        hgSeries ![] ![a, b] (-(s⁻¹ * (s * u))))) (Ioi 0) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    simp only [Nat.cast_zero, add_zero]
    rw [Real.mul_rpow hs.le hu0.le, show s⁻¹ * (s * u) = u by field_simp [hs.ne'],
      show s ^ (1 - b) * (s ^ (b - 1) * u ^ (b - 1) * Real.exp (-(s * u)) *
        hgSeries ![] ![a, b] (-u)) =
      (s ^ (1 - b) * s ^ (b - 1)) * (Real.exp (-s * u) * u ^ (b - 1) *
        hgSeries ![] ![a, b] (-u)) by ring, ← Real.rpow_add hs]
    simp
  rw [laplaceF₀F₂, setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_comp_mul_left_Ioi (fun t : ℝ ↦ t ^ (b - 1) * Real.exp (-t) *
      hgSeries ![] ![a, b] (-(s⁻¹ * t))) 0 hs, mul_zero, smul_eq_mul,
    laplace_hgSeries_0F2 ha hb (inv_pos.mpr hs)]
  have h2sq : 2 * √s⁻¹ = r := by
    rw [show s⁻¹ = (r / 2) ^ 2 by dsimp only [s]; field_simp [hr.ne']; ring,
      Real.sqrt_sq (by positivity)]
    ring
  have hpow : s ^ (1 - b) * s⁻¹ * (s⁻¹) ^ ((1 - a) / 2) * (√r)⁻¹ =
      4 ^ (-b + (a - 1) / 2) * r ^ (2 * b - a + 1 / 2) := by
    have hinv : s ^ (1 - b) * s⁻¹ = (s⁻¹) ^ b := by
      have hs1 : s ^ (1 - b) * s⁻¹ = s ^ (-b) := by
        rw [← Real.rpow_neg_one s, ← Real.rpow_add hs]; congr 1; ring
      rw [hs1, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
    have hs_inv : s⁻¹ = r ^ 2 / 4 := by dsimp only [s]; field_simp [hr.ne']
    rw [hinv, ← Real.rpow_add (inv_pos.mpr hs), hs_inv,
      Real.div_rpow (by positivity) (by norm_num),
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
      div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
      Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le]
    have hrpow : r ^ (((2 : ℕ) : ℝ) * (b + (1 - a) / 2)) * r ^ (-(1 / 2 : ℝ)) =
        r ^ (2 * b - a + 1 / 2) := by
      rw [← Real.rpow_add hr]; congr 1; norm_num; ring
    have h4pow : (4 : ℝ) ^ (-(b + (1 - a) / 2)) = 4 ^ (-b + (a - 1) / 2) := by
      congr 1; ring
    rw [mul_assoc, mul_left_comm (r ^ _), hrpow, h4pow]
  rw [h2sq]
  have hsrt : √r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  calc s ^ (1 - b) * (s⁻¹ * (Real.Gamma b * Real.Gamma a * (s⁻¹) ^ ((1 - a) / 2) *
          Real.besselJ (a - 1) r))
      = (Real.Gamma b * Real.Gamma a) *
          (s ^ (1 - b) * s⁻¹ * (s⁻¹) ^ ((1 - a) / 2) * (√r)⁻¹) *
          (√r * Real.besselJ (a - 1) r) := by field_simp [hsrt]
    _ = _ := by rw [hpow]; ring

private def laplacePolyPQ (α₀ γ : ℝ) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | m + 1 =>
    let (P, Q) := laplacePolyPQ α₀ γ m
    (C (1 / 8 : ℝ) * (C (α₀ + 3 * (m : ℝ)) * X * P - X ^ 2 * P.derivative +
        (C γ * X ^ 2 - 1) * Q),
     C (1 / 8 : ℝ) * (C (α₀ + 3 * (m : ℝ)) * X * Q - X ^ 2 * Q.derivative + P))

private lemma laplacePolyPQ_eval_zero (α₀ γ : ℝ) (k : ℕ) :
    ((laplacePolyPQ α₀ γ (2 * k)).1.eval 0 = (-1 : ℝ) ^ k / 8 ^ (2 * k) ∧
      (laplacePolyPQ α₀ γ (2 * k)).2.eval 0 = 0) ∧
    ((laplacePolyPQ α₀ γ (2 * k + 1)).1.eval 0 = 0 ∧
      (laplacePolyPQ α₀ γ (2 * k + 1)).2.eval 0 = (-1 : ℝ) ^ k / 8 ^ (2 * k + 1)) := by
  induction k with
  | zero => simp [laplacePolyPQ]
  | succ k ih =>
    rcases ih with ⟨-, ⟨h1, h2⟩⟩
    have h2k2_1 : (laplacePolyPQ α₀ γ (2 * (k + 1))).1.eval 0 =
        (-1 : ℝ) ^ (k + 1) / 8 ^ (2 * (k + 1)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, laplacePolyPQ]
      dsimp only
      simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X, eval_pow, eval_one,
        mul_zero, zero_mul, zero_sub, zero_pow two_ne_zero, sub_zero]
      rw [h2, pow_succ, pow_add]; ring
    have h2k2_2 : (laplacePolyPQ α₀ γ (2 * (k + 1))).2.eval 0 = 0 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, laplacePolyPQ]
      dsimp only
      simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X, eval_pow,
        mul_zero, zero_mul, zero_pow two_ne_zero, sub_zero]
      rw [h1]; ring
    have h2k3_1 : (laplacePolyPQ α₀ γ (2 * (k + 1) + 1)).1.eval 0 = 0 := by
      rw [laplacePolyPQ]; dsimp only
      simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X, eval_pow, eval_one,
        mul_zero, zero_mul, zero_sub, zero_pow two_ne_zero, sub_zero, h2k2_2, zero_add]
    have h2k3_2 : (laplacePolyPQ α₀ γ (2 * (k + 1) + 1)).2.eval 0 =
        (-1 : ℝ) ^ (k + 1) / 8 ^ (2 * (k + 1) + 1) := by
      rw [laplacePolyPQ]; dsimp only
      simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X, eval_pow,
        mul_zero, zero_mul, zero_pow two_ne_zero, sub_zero, h2k2_1, zero_add]
      rw [pow_succ, pow_add]; ring
    exact ⟨⟨h2k2_1, h2k2_2⟩, ⟨h2k3_1, h2k3_2⟩⟩

private lemma contDiffAt_sqrt_mul_besselJ (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (fun y : ℝ ↦ √y * Real.besselJ ν y) r := by
  have hsq : ContDiffAt ℝ 2 Real.sqrt r :=
    (Real.contDiffAt_rpow_const_of_ne (p := (1 / 2 : ℝ)) hr.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ Real.sqrt_eq_rpow y)
  have hb : ContDiffAt ℝ 2 (Real.besselJ ν) r :=
    ((Real.contDiffOn_besselJ ν).contDiffAt (Ioi_mem_nhds hr)).of_le (by simp)
  exact hsq.mul hb

private lemma laplaceF₀F₂_eq_poly_bessel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    ∀ {r : ℝ}, 0 < r →
      laplaceF₀F₂ a b m (4 / r ^ 2) =
        (Real.Gamma b * Real.Gamma a * 4 ^ (-b + (a - 1) / 2)) *
          r ^ (2 * b - a + 1 / 2 + 3 * (m : ℝ)) *
          ((laplacePolyPQ (2 * b - a + 1 / 2) ((4 * (a - 1) ^ 2 - 1) / 4) m).1.eval r⁻¹ *
            (√r * Real.besselJ (a - 1) r) +
          (laplacePolyPQ (2 * b - a + 1 / 2) ((4 * (a - 1) ^ 2 - 1) / 4) m).2.eval r⁻¹ *
            deriv (fun y : ℝ ↦ √y * Real.besselJ (a - 1) y) r) := by
  let α₀ : ℝ := 2 * b - a + 1 / 2
  let γ : ℝ := (4 * (a - 1) ^ 2 - 1) / 4
  let c₀ : ℝ := Real.Gamma b * Real.Gamma a * 4 ^ (-b + (a - 1) / 2)
  let u : ℝ → ℝ := fun y ↦ √y * Real.besselJ (a - 1) y
  induction m with
  | zero =>
    intro r hr
    simpa [α₀, γ, c₀, u, laplacePolyPQ] using laplaceF₀F₂_zero_eq_bessel ha hb hr
  | succ m ih =>
    intro r hr
    have hL : HasDerivAt (fun y : ℝ ↦ laplaceF₀F₂ a b m (4 / y ^ 2))
        (8 / r ^ 3 * laplaceF₀F₂ a b (m + 1) (4 / r ^ 2)) r := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 4 / y ^ 2) (-8 / r ^ 3) r := by
        have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * r) r := by
          simpa using hasDerivAt_pow 2 r
        refine (HasDerivAt.div (hasDerivAt_const r 4) hpow (pow_ne_zero 2 hr.ne')).congr_deriv ?_
        field_simp [hr.ne']; ring
      refine ((hasDerivAt_laplaceF₀F₂ ha hb m (by positivity)).comp r h1).congr_deriv ?_
      ring
    let P := (laplacePolyPQ α₀ γ m).1
    let Q := (laplacePolyPQ α₀ γ m).2
    have hcd : ContDiffAt ℝ 2 u r := contDiffAt_sqrt_mul_besselJ (a - 1) hr
    have hdu : HasDerivAt u (deriv u r) r := (hcd.differentiableAt (by decide)).hasDerivAt
    have hd2u : HasDerivAt (deriv u) ((γ * r⁻¹ ^ 2 - 1) * u r) r := by
      have hda : DifferentiableAt ℝ (deriv u) r :=
        (hcd.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
      have hode := Real.sqrt_mul_besselJ_liouville_ode (a - 1) hr
      rw [iteratedDeriv_succ, iteratedDeriv_one] at hode
      refine hda.hasDerivAt.congr_deriv ?_
      dsimp only [γ, u]
      linear_combination hode
    have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(r⁻¹ ^ 2)) r :=
      (hasDerivAt_inv hr.ne').congr_deriv (by rw [sq]; ring)
    have hP_deriv : HasDerivAt (fun y : ℝ ↦ P.eval y⁻¹) (P.derivative.eval r⁻¹ * -(r⁻¹ ^ 2)) r :=
      (Polynomial.hasDerivAt P r⁻¹).comp r hinv
    have hQ_deriv : HasDerivAt (fun y : ℝ ↦ Q.eval y⁻¹) (Q.derivative.eval r⁻¹ * -(r⁻¹ ^ 2)) r :=
      (Polynomial.hasDerivAt Q r⁻¹).comp r hinv
    have hpow_deriv : HasDerivAt (fun y : ℝ ↦ c₀ * y ^ (α₀ + 3 * (m : ℝ)))
        (c₀ * ((α₀ + 3 * (m : ℝ)) * r ^ (α₀ + 3 * (m : ℝ) - 1))) r :=
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul c₀
    have hR : HasDerivAt (fun y : ℝ ↦ c₀ * y ^ (α₀ + 3 * (m : ℝ)) *
        (P.eval y⁻¹ * u y + Q.eval y⁻¹ * deriv u y))
        (8 / r ^ 3 * (c₀ * r ^ (α₀ + 3 * ((m + 1 : ℕ) : ℝ)) *
          ((laplacePolyPQ α₀ γ (m + 1)).1.eval r⁻¹ * u r +
            (laplacePolyPQ α₀ γ (m + 1)).2.eval r⁻¹ * deriv u r))) r := by
      refine (hpow_deriv.mul ((hP_deriv.mul hdu).add (hQ_deriv.mul hd2u))).congr_deriv ?_
      have hr1 : r ^ (α₀ + 3 * (m : ℝ) - 1) = r ^ (α₀ + 3 * (m : ℝ)) * r⁻¹ := by
        conv_lhs => rw [show α₀ + 3 * (m : ℝ) - 1 = (α₀ + 3 * (m : ℝ)) + (-1 : ℝ) by ring]
        rw [Real.rpow_add hr, Real.rpow_neg_one]
      have hr3 : r ^ (α₀ + 3 * ((m + 1 : ℕ) : ℝ)) / r ^ 3 = r ^ (α₀ + 3 * (m : ℝ)) := by
        have hadd : α₀ + 3 * ((m + 1 : ℕ) : ℝ) = (α₀ + 3 * (m : ℝ)) + (3 : ℕ) := by push_cast; ring
        rw [hadd, Real.rpow_add hr, Real.rpow_natCast]
        field_simp [hr.ne']
      simp only [laplacePolyPQ, eval_mul, eval_sub, eval_add, eval_C, eval_X, eval_pow, eval_one,
        Pi.add_apply, Pi.mul_apply]
      rw [hr1, show 8 / r ^ 3 * (c₀ * r ^ (α₀ + 3 * ((m + 1 : ℕ) : ℝ)) *
          ((1 / 8 * ((α₀ + 3 * (m : ℝ)) * r⁻¹ * P.eval r⁻¹ - r⁻¹ ^ 2 * P.derivative.eval r⁻¹ +
              (γ * r⁻¹ ^ 2 - 1) * Q.eval r⁻¹)) * u r +
            (1 / 8 * ((α₀ + 3 * (m : ℝ)) * r⁻¹ * Q.eval r⁻¹ - r⁻¹ ^ 2 * Q.derivative.eval r⁻¹ +
              P.eval r⁻¹)) * deriv u r)) =
          c₀ * (r ^ (α₀ + 3 * ((m + 1 : ℕ) : ℝ)) / r ^ 3) *
            (((α₀ + 3 * (m : ℝ)) * r⁻¹ * P.eval r⁻¹ - r⁻¹ ^ 2 * P.derivative.eval r⁻¹ +
                (γ * r⁻¹ ^ 2 - 1) * Q.eval r⁻¹) * u r +
              ((α₀ + 3 * (m : ℝ)) * r⁻¹ * Q.eval r⁻¹ - r⁻¹ ^ 2 * Q.derivative.eval r⁻¹ +
                P.eval r⁻¹) * deriv u r) by ring, hr3]
      ring
    have hev : (fun y : ℝ ↦ laplaceF₀F₂ a b m (4 / y ^ 2)) =ᶠ[𝓝 r]
        fun y : ℝ ↦ c₀ * y ^ (α₀ + 3 * (m : ℝ)) *
          (P.eval y⁻¹ * u y + Q.eval y⁻¹ * deriv u y) :=
      eventually_of_mem (Ioi_mem_nhds hr) fun y hy ↦ ih hy
    have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR
    have hne : (8 / r ^ 3 : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne heq

private lemma bessel_liouville_energy_lower_bound {ν : ℝ} (hν : -1 < ν) :
    ∃ E₀ : ℝ, 0 < E₀ ∧ ∀ r : ℝ, Real.besselJOrderZero ν 1 ≤ r →
      E₀ ≤ (√r * Real.besselJ ν r) ^ 2 + deriv (fun y : ℝ ↦ √y * Real.besselJ ν y) r ^ 2 := by
  let u : ℝ → ℝ := fun y ↦ √y * Real.besselJ ν y
  let E : ℝ → ℝ := fun y ↦ u y ^ 2 + deriv u y ^ 2
  let γ : ℝ := (4 * ν ^ 2 - 1) / 4
  let Φ : ℝ → ℝ := fun y ↦ E y * Real.exp (-|γ| / y)
  have hΦ_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt Φ
      ((|γ| / r ^ 2 * E r + 2 * (γ / r ^ 2) * u r * deriv u r) * Real.exp (-|γ| / r)) r := by
    intro r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hcd : ContDiffAt ℝ 2 u r := contDiffAt_sqrt_mul_besselJ ν hr0
    have hdu : HasDerivAt u (deriv u r) r := (hcd.differentiableAt (by decide)).hasDerivAt
    have hd2u : HasDerivAt (deriv u) ((γ / r ^ 2 - 1) * u r) r := by
      have hda : DifferentiableAt ℝ (deriv u) r :=
        (hcd.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
      have hode := Real.sqrt_mul_besselJ_liouville_ode ν hr0
      rw [iteratedDeriv_succ, iteratedDeriv_one] at hode
      refine hda.hasDerivAt.congr_deriv ?_
      dsimp only [γ, u]
      linear_combination hode
    have hE : HasDerivAt E (2 * (γ / r ^ 2) * u r * deriv u r) r := by
      refine ((hdu.pow 2).add (hd2u.pow 2)).congr_deriv ?_
      ring
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-|γ| / y))
        ((|γ| / r ^ 2) * Real.exp (-|γ| / r)) r := by
      have hdiv : HasDerivAt (fun y : ℝ ↦ -|γ| / y) (|γ| / r ^ 2) r := by
        refine (HasDerivAt.div (hasDerivAt_const r (-|γ|)) (hasDerivAt_id r) hr0.ne').congr_deriv ?_
        simp [sq]
      exact hdiv.exp.congr_deriv (by ring)
    exact (hE.mul hexp).congr_deriv (by ring)
  have hmono : MonotoneOn Φ (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
      (fun r hr ↦ (hΦ_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hΦ_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    have hr0 : 0 < r := mem_Ioi.mp (interior_subset hr)
    rw [(hΦ_deriv r hr0).deriv]
    refine mul_nonneg ?_ (Real.exp_pos _).le
    have hsq : 0 ≤ |γ| * (u r ^ 2 + deriv u r ^ 2) + 2 * γ * u r * deriv u r := by
      have h1 : |2 * γ * u r * deriv u r| ≤ |γ| * (u r ^ 2 + deriv u r ^ 2) := by
        have h2 := two_mul_le_add_sq |u r| |deriv u r|
        rw [sq_abs, sq_abs] at h2
        calc |2 * γ * u r * deriv u r|
            = |γ| * (2 * |u r| * |deriv u r|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]; ring
          _ ≤ |γ| * (u r ^ 2 + deriv u r ^ 2) := by gcongr
      linarith [(abs_le.mp h1).1]
    have heq : |γ| / r ^ 2 * E r + 2 * (γ / r ^ 2) * u r * deriv u r =
        (|γ| * (u r ^ 2 + deriv u r ^ 2) + 2 * γ * u r * deriv u r) / r ^ 2 := by
      dsimp only [E]; ring
    rw [heq]
    exact div_nonneg hsq (sq_nonneg r)
  set R₀ : ℝ := Real.besselJOrderZero ν 1
  have hR₀_pos : 0 < R₀ := Real.besselJOrderZero_pos hν le_rfl
  have hdu_R₀ : deriv u R₀ ≠ 0 := by
    have hdu : HasDerivAt u
        (1 / (2 * √R₀) * Real.besselJ ν R₀ + √R₀ * deriv (Real.besselJ ν) R₀) R₀ :=
      (Real.hasDerivAt_sqrt hR₀_pos.ne').mul
        ((Real.contDiffOn_besselJ ν).contDiffAt (Ioi_mem_nhds hR₀_pos)
          |>.differentiableAt (by simp)).hasDerivAt
    rw [hdu.deriv, Real.besselJ_besselJOrderZero hν le_rfl, mul_zero, zero_add]
    exact mul_ne_zero (Real.sqrt_pos.mpr hR₀_pos).ne'
      (Real.deriv_besselJ_besselJOrderZero_ne_zero hν le_rfl)
  refine ⟨Φ R₀, mul_pos (by positivity) (Real.exp_pos _), fun r hr ↦ ?_⟩
  have hr0 : 0 < r := hR₀_pos.trans_le hr
  have h1 : Φ R₀ ≤ Φ r := hmono hR₀_pos hr0 hr
  have hexp_le : Real.exp (-|γ| / r) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg γ)) hr0.le
  calc Φ R₀ ≤ Φ r := h1
    _ = E r * Real.exp (-|γ| / r) := rfl
    _ ≤ E r * 1 := mul_le_mul_of_nonneg_left hexp_le (by dsimp only [E]; positivity)
    _ = E r := mul_one _

private lemma exists_interior_localMax_of_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hfa : f a = 0) (hfb : f b = 0)
    (hex : ∃ x ∈ Set.Ioo a b, 0 < f x) (hdiff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x) :
    ∃ c ∈ Set.Ioo a b, 0 < f c ∧ deriv f c = 0 := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hex
  obtain ⟨c, hcIcc, hcmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont
  have hcle : f x₀ ≤ f c := hcmax (Ioo_subset_Icc_self hx₀)
  have hca : c ≠ a := fun h ↦ by linarith [h ▸ hcle]
  have hcb : c ≠ b := fun h ↦ by linarith [h ▸ hcle]
  have hcIoo : c ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hcIcc.1 hca.symm, lt_of_le_of_ne hcIcc.2 hcb⟩
  exact ⟨c, hcIoo, hfx₀.trans_le hcle,
    (hcmax.isLocalMax (Icc_mem_nhds hcIoo.1 hcIoo.2)).hasDerivAt_eq_zero
      (hdiff c hcIoo).hasDerivAt⟩

private lemma exists_interior_localMin_of_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hfa : f a = 0) (hfb : f b = 0)
    (hex : ∃ x ∈ Set.Ioo a b, f x < 0) (hdiff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x) :
    ∃ c ∈ Set.Ioo a b, f c < 0 ∧ deriv f c = 0 := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hex
  obtain ⟨c, hcIoo, hneg, hderiv⟩ := exists_interior_localMax_of_pos hab hcont.neg
    (by simp [hfa]) (by simp [hfb]) ⟨x₀, hx₀, by simpa using hfx₀⟩
    fun x hx ↦ (hdiff x hx).neg
  exact ⟨c, hcIoo, by simpa using hneg, by simpa [deriv_neg] using hderiv⟩

private lemma exists_bessel_extrema_pair {ν : ℝ} (hν : -1 < ν) {n : ℕ} (hn : 1 ≤ n) :
    ∃ t_pos ∈ Set.Ioo (Real.besselJOrderZero ν n) (Real.besselJOrderZero ν (n + 2)),
      ∃ t_neg ∈ Set.Ioo (Real.besselJOrderZero ν n) (Real.besselJOrderZero ν (n + 2)),
        0 < √t_pos * Real.besselJ ν t_pos ∧
          deriv (fun y : ℝ ↦ √y * Real.besselJ ν y) t_pos = 0 ∧
        √t_neg * Real.besselJ ν t_neg < 0 ∧
          deriv (fun y : ℝ ↦ √y * Real.besselJ ν y) t_neg = 0 := by
  let u : ℝ → ℝ := fun y ↦ √y * Real.besselJ ν y
  set r₀ := Real.besselJOrderZero ν n
  set r₁ := Real.besselJOrderZero ν (n + 1)
  set r₂ := Real.besselJOrderZero ν (n + 2)
  have hr₀_pos : 0 < r₀ := Real.besselJOrderZero_pos hν hn
  have hr₀₁ : r₀ < r₁ := Real.strictMono_besselJOrderZero hν (Nat.lt_succ_self n)
  have hr₁₂ : r₁ < r₂ := Real.strictMono_besselJOrderZero hν (Nat.lt_succ_self (n + 1))
  have hr₁_pos : 0 < r₁ := hr₀_pos.trans hr₀₁
  have hu₀ : u r₀ = 0 := by dsimp only [u]; rw [Real.besselJ_besselJOrderZero hν hn, mul_zero]
  have hu₁ : u r₁ = 0 := by
    dsimp only [u]; rw [Real.besselJ_besselJOrderZero hν (by omega), mul_zero]
  have hu₂ : u r₂ = 0 := by
    dsimp only [u]; rw [Real.besselJ_besselJOrderZero hν (by omega), mul_zero]
  have hcont : ∀ (a b : ℝ), 0 < a → ContinuousOn u (Icc a b) := fun a b ha ↦
    Real.continuous_sqrt.continuousOn.mul
      ((Real.contDiffOn_besselJ ν).continuousOn.mono fun y hy ↦ ha.trans_le hy.1)
  have hdiff : ∀ (a b : ℝ), 0 < a → ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ u x := fun a b ha x hx ↦
    (contDiffAt_sqrt_mul_besselJ ν (ha.trans hx.1)).differentiableAt (by decide)
  have hdu₁ : HasDerivAt u (deriv u r₁) r₁ :=
    (contDiffAt_sqrt_mul_besselJ ν hr₁_pos).differentiableAt (by decide) |>.hasDerivAt
  have hd_ne : deriv u r₁ ≠ 0 := by
    have hdu : HasDerivAt u
        (1 / (2 * √r₁) * Real.besselJ ν r₁ + √r₁ * deriv (Real.besselJ ν) r₁) r₁ :=
      (Real.hasDerivAt_sqrt hr₁_pos.ne').mul
        ((Real.contDiffOn_besselJ ν).contDiffAt (Ioi_mem_nhds hr₁_pos)
          |>.differentiableAt (by simp)).hasDerivAt
    rw [hdu.deriv, Real.besselJ_besselJOrderZero hν (by omega), mul_zero, zero_add]
    exact mul_ne_zero (Real.sqrt_pos.mpr hr₁_pos).ne'
      (Real.deriv_besselJ_besselJOrderZero_ne_zero hν (by omega))
  let s : ℝ := if 0 < deriv u r₁ then 1 else -1
  have hs_ne : s ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
  have hds_pos : 0 < s * deriv u r₁ := by
    dsimp only [s]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) hd_ne]
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hdu₁.const_mul s)
  have hev : ∀ᶠ t in 𝓝[≠] r₁, 0 < slope (fun y ↦ s * u y) r₁ t := by
    have ht' : Tendsto (slope (fun y ↦ s * u y) r₁) (𝓝[≠] r₁) (𝓝 (s * deriv u r₁)) := by
      simpa using hslope
    exact ht'.eventually (Ioi_mem_nhds hds_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  set η : ℝ := min (δ / 2) (min ((r₁ - r₀) / 2) ((r₂ - r₁) / 2))
  have hη_pos : 0 < η := by positivity
  have hη_δ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hη_left : r₀ < r₁ - η := by
    linarith [min_le_right (δ / 2) (min ((r₁ - r₀) / 2) ((r₂ - r₁) / 2)),
      min_le_left ((r₁ - r₀) / 2) ((r₂ - r₁) / 2)]
  have hη_right : r₁ + η < r₂ := by
    linarith [min_le_right (δ / 2) (min ((r₁ - r₀) / 2) ((r₂ - r₁) / 2)),
      min_le_right ((r₁ - r₀) / 2) ((r₂ - r₁) / 2)]
  have hs1 : 0 < slope (fun y ↦ s * u y) r₁ (r₁ - η) :=
    hδ (by simpa [Real.dist_eq, abs_of_pos hη_pos] using hη_δ) (by simp [hη_pos.ne'])
  have hs2 : 0 < slope (fun y ↦ s * u y) r₁ (r₁ + η) :=
    hδ (by simpa [Real.dist_eq, abs_of_pos hη_pos] using hη_δ) (by simp [hη_pos.ne'])
  rw [slope_def_field, hu₁, mul_zero, sub_zero, sub_sub_cancel_left] at hs1
  rw [slope_def_field, hu₁, mul_zero, sub_zero, add_sub_cancel_left] at hs2
  have hu_left : s * u (r₁ - η) < 0 := by
    have h1 := mul_neg_of_neg_of_pos (by linarith : -η < 0) hs1
    rwa [mul_div_cancel₀ _ (by linarith : -η ≠ 0)] at h1
  have hu_right : 0 < s * u (r₁ + η) := by
    have h1 := mul_pos hη_pos hs2
    rwa [mul_div_cancel₀ _ hη_pos.ne'] at h1
  obtain ⟨c₁, hc₁, hsu₁, hd₁⟩ := exists_interior_localMin_of_neg hr₀₁
    ((hcont r₀ r₁ hr₀_pos).const_mul s) (by simp [hu₀]) (by simp [hu₁])
    ⟨r₁ - η, ⟨hη_left, by linarith⟩, hu_left⟩ fun x hx ↦ (hdiff r₀ r₁ hr₀_pos x hx).const_mul s
  obtain ⟨c₂, hc₂, hsu₂, hd₂⟩ := exists_interior_localMax_of_pos hr₁₂
    ((hcont r₁ r₂ hr₁_pos).const_mul s) (by simp [hu₁]) (by simp [hu₂])
    ⟨r₁ + η, ⟨by linarith, hη_right⟩, hu_right⟩ fun x hx ↦ (hdiff r₁ r₂ hr₁_pos x hx).const_mul s
  rw [deriv_const_mul_field] at hd₁ hd₂
  have hdu_c₁ : deriv u c₁ = 0 := (mul_eq_zero.mp hd₁).resolve_left hs_ne
  have hdu_c₂ : deriv u c₂ = 0 := (mul_eq_zero.mp hd₂).resolve_left hs_ne
  dsimp only [s] at hsu₁ hsu₂
  split_ifs at hsu₁ hsu₂
  · exact ⟨c₂, ⟨hr₀₁.trans hc₂.1, hc₂.2⟩, c₁, ⟨hc₁.1, hc₁.2.trans hr₁₂⟩,
      by linarith, hdu_c₂, by linarith, hdu_c₁⟩
  · exact ⟨c₁, ⟨hc₁.1, hc₁.2.trans hr₁₂⟩, c₂, ⟨hr₀₁.trans hc₂.1, hc₂.2⟩,
      by linarith, hdu_c₁, by linarith, hdu_c₂⟩

private lemma not_bddAbove_posZeros_0F2_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ BddAbove {u : ℝ | 0 < u ∧ hgSeries ![] ![a, b] (-u) = 0} := by
  rintro ⟨M₀, hM₀⟩
  set M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := lt_of_le_of_lt (le_max_right M₀ 0) (lt_add_one _)
  have hMM₀ : M₀ < M := lt_of_le_of_lt (le_max_left M₀ 0) (lt_add_one _)
  let f : ℝ → ℝ := fun u ↦ hgSeries ![] ![a, b] (-u)
  have hf_cont : Continuous f := (hgSeries_0F2_continuous ha hb).comp continuous_neg
  have hf_ne : ∀ u ≥ M, f u ≠ 0 := fun u hu hzu ↦ by
    have hle : u ≤ M₀ := hM₀ ⟨hM_pos.trans_le hu, hzu⟩
    linarith
  have hfM_ne : f M ≠ 0 := hf_ne M le_rfl
  let σ : ℝ := if 0 < f M then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_pos : ∀ u ≥ M, 0 < σ * f u := by
    intro u hu
    by_contra! hle
    have hM_pos' : 0 < σ * f M := by
      dsimp only [σ]; split_ifs with h
      · simpa using h
      · linarith [lt_of_le_of_ne (not_lt.mp h) hfM_ne]
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hu (hf_cont.continuousOn.const_mul σ)
      ⟨hle, hM_pos'.le⟩
    have hσ_ne : σ ≠ 0 := fun h ↦ by rw [h] at hσ_sq; norm_num at hσ_sq
    exact hf_ne c hc.1 ((mul_eq_zero.mp hfc).resolve_left hσ_ne)
  let α₀ : ℝ := 2 * b - a + 1 / 2
  let γ : ℝ := (4 * (a - 1) ^ 2 - 1) / 4
  let c₀ : ℝ := Real.Gamma b * Real.Gamma a * 4 ^ (-b + (a - 1) / 2)
  have hc₀_pos : 0 < c₀ := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (max (|α₀| / 6 + 1) 1)
  let m : ℕ := 4 * K
  have hm_ge : 1 ≤ m := by
    have : (1 : ℝ) < K := (le_max_right _ 1).trans_lt hK
    have : 1 ≤ K := by exact_mod_cast this.le
    omega
  have hexp_pos : 0 < α₀ + 3 * (m : ℝ) := by
    have hK1 : |α₀| / 6 + 1 < K := (le_max_left _ 1).trans_lt hK
    have hm_real : (m : ℝ) = 4 * (K : ℝ) := by push_cast [m]; ring
    rw [hm_real]; linarith [neg_abs_le α₀]
  have hbm_pos : 0 < b + (m : ℝ) - 1 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith
  obtain ⟨u₀, -, hu₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hM_pos.le) (hf_cont.abs.continuousOn)
  set M_f : ℝ := |f u₀|
  have hMf_bound : ∀ u ∈ Icc 0 M, |f u| ≤ M_f := fun u hu ↦ hu₀_max hu
  set C_neg : ℝ := (M ^ (b + (m : ℝ) - 1) * M_f) * M
  have h_lower : ∀ s > 0, -C_neg ≤ σ * laplaceF₀F₂ a b m s := by
    intro s hs
    have h1 : IntegrableOn (Set.indicator (Ioc 0 M)
        (fun _ : ℝ ↦ -(M ^ (b + (m : ℝ) - 1) * M_f))) (Ioi 0) :=
      ((integrableOn_const (C := -(M ^ (b + (m : ℝ) - 1) * M_f))
        (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc).integrableOn
    have h2 : IntegrableOn (fun u : ℝ ↦
        σ * (Real.exp (-s * u) * u ^ (b + (m : ℝ) - 1) * f u)) (Ioi 0) :=
      (integrableOn_laplaceF₀F₂ ha hb m hs).const_mul σ
    have hmono := setIntegral_mono_on h1 h2 measurableSet_Ioi fun u hu ↦ by
      have hu0 : 0 < u := mem_Ioi.mp hu
      by_cases huM : u ≤ M
      · have huIoc : u ∈ Ioc 0 M := ⟨hu0, huM⟩
        rw [Set.indicator_of_mem huIoc]
        have habs_f : |σ * f u| ≤ M_f := by
          rw [abs_mul, show |σ| = 1 by dsimp only [σ]; split_ifs <;> norm_num, one_mul]
          exact hMf_bound u ⟨hu0.le, huM⟩
        have hpow : u ^ (b + (m : ℝ) - 1) ≤ M ^ (b + (m : ℝ) - 1) :=
          Real.rpow_le_rpow hu0.le huM hbm_pos.le
        have hexp : Real.exp (-s * u) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
        have hprod : Real.exp (-s * u) * u ^ (b + (m : ℝ) - 1) * |σ * f u| ≤
            M ^ (b + (m : ℝ) - 1) * M_f := by
          calc Real.exp (-s * u) * u ^ (b + (m : ℝ) - 1) * |σ * f u|
              ≤ 1 * M ^ (b + (m : ℝ) - 1) * M_f := by gcongr
            _ = M ^ (b + (m : ℝ) - 1) * M_f := by ring
        have heq : σ * (Real.exp (-s * u) * u ^ (b + (m : ℝ) - 1) * f u) =
            Real.exp (-s * u) * u ^ (b + (m : ℝ) - 1) * (σ * f u) := by ring
        rw [heq]
        have hle := neg_abs_le (Real.exp (-s * u) * u ^ (b + (m : ℝ) - 1) * (σ * f u))
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.rpow_pos_of_pos hu0 _)] at hle
        linarith
      · have huNIoc : u ∉ Ioc 0 M := fun h ↦ huM h.2
        rw [Set.indicator_of_notMem huNIoc]
        have hpos := hσ_pos u (not_le.mp huM).le
        have heq : σ * (Real.exp (-s * u) * u ^ (b + (m : ℝ) - 1) * f u) =
            Real.exp (-s * u) * u ^ (b + (m : ℝ) - 1) * (σ * f u) := by ring
        rw [heq]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hu0 _).le) hpos.le
    have hint_val : ∫ u in Ioi (0 : ℝ), Set.indicator (Ioc 0 M)
        (fun _ : ℝ ↦ -(M ^ (b + (m : ℝ) - 1) * M_f)) u = -C_neg := by
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hM_pos.le, sub_zero]
      dsimp only [C_neg]; ring
    rw [hint_val] at hmono
    simpa only [laplaceF₀F₂, integral_const_mul] using hmono
  have hν : -1 < a - 1 := by linarith
  obtain ⟨E₀, hE₀_pos, hE₀⟩ := bessel_liouville_energy_lower_bound hν
  let P := (laplacePolyPQ α₀ γ m).1
  let Q := (laplacePolyPQ α₀ γ m).2
  have hPQ0 := (laplacePolyPQ_eval_zero α₀ γ (2 * K)).1
  have hP0_val : P.eval 0 = 1 / 8 ^ m := by
    have h1 : P.eval 0 = (laplacePolyPQ α₀ γ (2 * (2 * K))).1.eval 0 := by
      dsimp only [P, m]; congr 3; omega
    rw [h1, hPQ0.1, pow_mul, neg_one_sq, one_pow, show 2 * (2 * K) = m by omega]
  have hP0_pos : 0 < P.eval 0 := by rw [hP0_val]; positivity
  have hP_lim : Tendsto (fun r : ℝ ↦ P.eval r⁻¹) atTop (𝓝 (P.eval 0)) :=
    (contDiff_poly_eval P).continuous.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    (hP_lim.eventually (Ioi_mem_nhds (by linarith [hP0_pos] : P.eval 0 / 2 < P.eval 0)))
  set R_thresh : ℝ := max (Real.besselJOrderZero (a - 1) 1) (max R₁ 1)
  have hpow_lim : Tendsto (fun r : ℝ ↦ r ^ (α₀ + 3 * (m : ℝ))) atTop atTop :=
    tendsto_rpow_atTop hexp_pos
  set A : ℝ := c₀ * (P.eval 0 / 2) * √E₀
  have hA_pos : 0 < A := by positivity
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (hpow_lim.eventually (eventually_gt_atTop (C_neg / A)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Real.tendsto_besselJOrderZero_atTop hν).eventually (eventually_ge_atTop (max R_thresh R₂)))
  set n : ℕ := max N 1
  have hn : 1 ≤ n := le_max_right N 1
  have hr_ge : max R_thresh R₂ ≤ Real.besselJOrderZero (a - 1) n := hN n (le_max_left N 1)
  obtain ⟨t_pos, ht_pos, t_neg, ht_neg, hu_pos, hd_pos, hu_neg, hd_neg⟩ :=
    exists_bessel_extrema_pair hν hn
  have hr_n_ge_R1 : R₁ ≤ Real.besselJOrderZero (a - 1) n :=
    (le_max_left R₁ 1).trans ((le_max_right _ _).trans ((le_max_left R_thresh R₂).trans hr_ge))
  have hr_n_ge_R0 : Real.besselJOrderZero (a - 1) 1 ≤ Real.besselJOrderZero (a - 1) n :=
    (le_max_left _ _).trans ((le_max_left R_thresh R₂).trans hr_ge)
  have hr_n_ge_R2 : R₂ ≤ Real.besselJOrderZero (a - 1) n := (le_max_right R_thresh R₂).trans hr_ge
  have ht_pos_ge : ∀ t, Real.besselJOrderZero (a - 1) n < t →
      0 < t ∧ R₁ ≤ t ∧ Real.besselJOrderZero (a - 1) 1 ≤ t ∧ R₂ ≤ t := fun t ht ↦
    ⟨(Real.besselJOrderZero_pos hν hn).trans ht, hr_n_ge_R1.trans ht.le,
      hr_n_ge_R0.trans ht.le, hr_n_ge_R2.trans ht.le⟩
  have hEval_neg : ∀ t : ℝ, 0 < t → R₁ ≤ t → Real.besselJOrderZero (a - 1) 1 ≤ t → R₂ ≤ t →
      deriv (fun y : ℝ ↦ √y * Real.besselJ (a - 1) y) t = 0 →
      (√t * Real.besselJ (a - 1) t) * σ < 0 →
      σ * laplaceF₀F₂ a b m (4 / t ^ 2) < -C_neg := by
    intro t ht0 htR1 htR0 htR2 hdu hsign
    have hE := hE₀ t htR0
    rw [hdu, zero_pow two_ne_zero, add_zero] at hE
    have hsqrt_le : √E₀ ≤ |√t * Real.besselJ (a - 1) t| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hE
    have hneg_val : σ * (√t * Real.besselJ (a - 1) t) ≤ -√E₀ := by
      have habs : |σ * (√t * Real.besselJ (a - 1) t)| = |√t * Real.besselJ (a - 1) t| := by
        rw [abs_mul, show |σ| = 1 by dsimp only [σ]; split_ifs <;> norm_num, one_mul]
      have hneg' : σ * (√t * Real.besselJ (a - 1) t) < 0 := by rwa [mul_comm]
      rw [← habs, abs_of_neg hneg'] at hsqrt_le
      linarith
    have hP_ge : P.eval 0 / 2 ≤ P.eval t⁻¹ := (hR₁ t htR1).le
    have hpow_gt : C_neg / A < t ^ (α₀ + 3 * (m : ℝ)) := hR₂ t htR2
    have hrep := laplaceF₀F₂_eq_poly_bessel ha hb m ht0
    change laplaceF₀F₂ a b m (4 / t ^ 2) =
        c₀ * t ^ (α₀ + 3 * (m : ℝ)) * (P.eval t⁻¹ * (√t * Real.besselJ (a - 1) t) +
          Q.eval t⁻¹ * deriv (fun y : ℝ ↦ √y * Real.besselJ (a - 1) y) t) at hrep
    rw [hrep, hdu, mul_zero, add_zero]
    have hrew : σ * (c₀ * t ^ (α₀ + 3 * (m : ℝ)) * (P.eval t⁻¹ * (√t * Real.besselJ (a - 1) t))) =
        c₀ * t ^ (α₀ + 3 * (m : ℝ)) * P.eval t⁻¹ * (σ * (√t * Real.besselJ (a - 1) t)) := by ring
    rw [hrew]
    have h1 : c₀ * t ^ (α₀ + 3 * (m : ℝ)) * P.eval t⁻¹ * (σ * (√t * Real.besselJ (a - 1) t)) ≤
        c₀ * t ^ (α₀ + 3 * (m : ℝ)) * (P.eval 0 / 2) * (-√E₀) := by
      have ht_pow_pos : 0 < t ^ (α₀ + 3 * (m : ℝ)) := Real.rpow_pos_of_pos ht0 _
      have hP_pos : 0 < P.eval t⁻¹ := lt_of_lt_of_le (half_pos hP0_pos) hP_ge
      calc c₀ * t ^ (α₀ + 3 * (m : ℝ)) * P.eval t⁻¹ * (σ * (√t * Real.besselJ (a - 1) t))
          ≤ c₀ * t ^ (α₀ + 3 * (m : ℝ)) * P.eval t⁻¹ * (-√E₀) := by gcongr
        _ = -(c₀ * t ^ (α₀ + 3 * (m : ℝ)) * √E₀ * P.eval t⁻¹) := by ring
        _ ≤ -(c₀ * t ^ (α₀ + 3 * (m : ℝ)) * √E₀ * (P.eval 0 / 2)) := by gcongr
        _ = c₀ * t ^ (α₀ + 3 * (m : ℝ)) * (P.eval 0 / 2) * (-√E₀) := by ring
    have h2 : c₀ * t ^ (α₀ + 3 * (m : ℝ)) * (P.eval 0 / 2) * (-√E₀) =
        -(A * t ^ (α₀ + 3 * (m : ℝ))) := by
      dsimp only [A]; ring
    have h3 : C_neg < A * t ^ (α₀ + 3 * (m : ℝ)) := by
      rw [div_lt_iff₀ hA_pos] at hpow_gt; linarith
    linarith
  by_cases hσ_if : 0 < f M <;> simp only [σ, hσ_if, ↓reduceIte] at h_lower hEval_neg
  · obtain ⟨ht0, htR1, htR0, htR2⟩ := ht_pos_ge t_neg ht_neg.1
    have hcontra := hEval_neg t_neg ht0 htR1 htR0 htR2 hd_neg (by simpa using hu_neg)
    linarith [h_lower (4 / t_neg ^ 2) (by positivity)]
  · obtain ⟨ht0, htR1, htR0, htR2⟩ := ht_pos_ge t_pos ht_pos.1
    have hcontra := hEval_neg t_pos ht0 htR1 htR0 htR2 hd_pos (by linarith)
    linarith [h_lower (4 / t_pos ^ 2) (by positivity)]

/-- For `a, b, c > 0`, `{}_0F_2(-; a, b; -c x)` has an unbounded set of positive real zeros. -/
theorem not_bddAbove_posZeros_0F2 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ BddAbove {x : ℝ | 0 < x ∧ hgSeries ![] ![a, b] (-(c * x)) = 0} := by
  rintro ⟨M, hM⟩
  refine not_bddAbove_posZeros_0F2_one ha hb ⟨c * M, fun u hu ↦ ?_⟩
  have hmem : u / c ∈ {x : ℝ | 0 < x ∧ hgSeries ![] ![a, b] (-(c * x)) = 0} :=
    ⟨div_pos hu.1 hc, by simpa [mul_div_cancel₀ _ hc.ne'] using hu.2⟩
  have hle : u / c ≤ M := hM hmem
  rwa [div_le_iff₀ hc, mul_comm] at hle

end UnboundedZeros0F2

end Papers.arxiv_2211_04858

end
