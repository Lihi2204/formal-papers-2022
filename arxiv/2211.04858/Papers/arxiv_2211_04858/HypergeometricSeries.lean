module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Racah

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Generalized Hypergeometric Series, Entire Convergence, and DLMF 16.3.2

This module develops the real and complex generalized hypergeometric series `ₚF_q`, entire
convergence and smoothness for `p ≤ q`, and the DLMF 16.3.2 fractional-power differentiation
identity (in both scaled `c * t` and unscaled forms, for infinite series and terminating sums).

1. **Generalized hypergeometric series `hgSeries` / `hgSeriesC` and polynomial form `hgPoly`**:
   real and complex `ₚF_q` series over `Hypergeometric.generalizedCoeff`, complexification,
   negative-integer termination, entire convergence for `p ≤ q`, analyticity of `hgSeriesC`,
   termwise differentiation (`hasDerivAt_hgSeries`, `deriv_hgSeries`, `iteratedDeriv_hgSeries`,
   `contDiff_hgSeries`), and complex differentiation.
2. **DLMF 16.3.2 fractional-power differentiation formula**:
   `iteratedDeriv_rpow_mul_pow`, `iteratedDeriv_rpow_mul_poly`,
   `iteratedDeriv_rpow_mul_hgSeries_mul`, `iteratedDeriv_rpow_mul_hgSeries`,
   `iteratedDeriv_rpow_mul_terminatingGeneralized_mul`, and
   `iteratedDeriv_rpow_mul_terminatingGeneralized`.

## Main declarations

* `hgSeries`, `hgSeriesC`, `hgPoly`,
  `hgSeries_ofReal`, `generalizedCoeff_eq_one_mul_pow`,
  `contDiff_poly_eval`,
  `eval_hgPoly_eq_terminatingGeneralized`,
  `hgSeries_eq_terminatingGeneralized`,
  `hgSeries_eq_eval_hgPoly`.
* `ascPochhammer_eval_ne_zero`,
  `summable_generalizedCoeff_complex_of_le`,
  `summable_generalizedCoeff_of_le`,
  `analyticOnNhd_hgSeriesC`, `hasDerivAt_hgSeriesC`,
  `differentiable_hgSeriesC`, `hasDerivAt_hgSeries`,
  `differentiable_hgSeries`, `hasSum_hgSeries_deriv`,
  `deriv_hgSeries`, `contDiff_hgSeries`,
  `iteratedDeriv_hgSeries`.
* `iteratedDeriv_rpow_mul_pow`,
  `iteratedDeriv_rpow_mul_poly`,
  `iteratedDeriv_rpow_mul_hgSeries_mul`,
  `iteratedDeriv_rpow_mul_hgSeries`,
  `iteratedDeriv_rpow_mul_terminatingGeneralized_mul`,
  `iteratedDeriv_rpow_mul_terminatingGeneralized`.

## Source correspondence

* Van Assche–Wolfs, `arXiv:2211.04858`, `MOP_ExpInt_Rev.tex`:
  - Section 2.2 (Theorem `\label{I_2F2}`, Proposition `\label{I_diff_eq}`): `hgSeries`,
    `hgSeriesC`, `hgPoly`, entire convergence and smoothness for `p ≤ q`.
  - Section 3.2 (Theorem `\label{II_2F2}`, DLMF 16.3.2): `iteratedDeriv_rpow_mul_hgSeries_mul`,
    `iteratedDeriv_rpow_mul_hgSeries`, `iteratedDeriv_rpow_mul_terminatingGeneralized_mul`,
    `iteratedDeriv_rpow_mul_terminatingGeneralized`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter Finset Polynomial
open scoped Nat Topology

/-! ### 1. Generalized Hypergeometric Series, Entire Convergence, and Differentiation -/

section SeriesDefs

/-- The real generalized hypergeometric series `ₚF_q(a; b; x)`. -/
abbrev hgSeries {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (x : ℝ) : ℝ :=
  Hypergeometric.generalized a b x

/-- Definitional expansion of `hgSeries`. -/
theorem hgSeries_def {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (x : ℝ) :
    hgSeries a b x = ∑' k : ℕ, Hypergeometric.generalizedCoeff a b x k := rfl

/-- The complex generalized hypergeometric series `ₚF_q(a; b; z)`. -/
abbrev hgSeriesC {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (z : ℂ) : ℂ :=
  Hypergeometric.generalized a b z

/-- Definitional expansion of `hgSeriesC`. -/
theorem hgSeriesC_def {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (z : ℂ) :
    hgSeriesC a b z = ∑' k : ℕ, Hypergeometric.generalizedCoeff a b z k := rfl

/-- Origin evaluation `hgSeries a b 0 = 1`. -/
theorem hgSeries_zero {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) :
    hgSeries a b 0 = 1 :=
  Hypergeometric.generalized_zero a b

/-- Origin evaluation `hgSeriesC a b 0 = 1`. -/
theorem hgSeriesC_zero {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) :
    hgSeriesC a b 0 = 1 :=
  Hypergeometric.generalized_zero a b

/-- Casting a real generalized hypergeometric series to `ℂ` yields `hgSeriesC`. -/
theorem hgSeries_ofReal {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (x : ℝ) :
    ((hgSeries a b x : ℝ) : ℂ) =
      hgSeriesC (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)) (x : ℂ) := by
  rw [hgSeries_def, hgSeriesC_def, Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ Hypergeometric.map_generalizedCoeff Complex.ofRealHom a b x k

/-- Degree-`m` polynomial truncation `∑ k ≤ m, c_k(a; b; 1) X^k` of `ₚF_q`. -/
def hgPoly {p q : ℕ} (m : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) : ℝ[X] :=
  ∑ k ∈ range (m + 1), C (Hypergeometric.generalizedCoeff a b 1 k) * X ^ k

/-- Definitional expansion of `hgPoly`. -/
theorem hgPoly_def {p q : ℕ} (m : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    hgPoly m a b = ∑ k ∈ range (m + 1), C (Hypergeometric.generalizedCoeff a b 1 k) * X ^ k := rfl

/-- Factorization `c_k(a; b; z) = c_k(a; b; 1) * z ^ k` over any field. -/
theorem generalizedCoeff_eq_one_mul_pow {K : Type*} [Field K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) (k : ℕ) :
    Hypergeometric.generalizedCoeff a b z k =
      Hypergeometric.generalizedCoeff a b 1 k * z ^ k := by
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    one_pow, mul_one, mul_div_right_comm]

/-- Polynomial evaluation `t ↦ P.eval t` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_poly_eval (P : ℝ[X]) : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ P.eval t) := by
  have hfun : (fun t : ℝ ↦ P.eval t) =
      fun t ↦ ∑ k ∈ range (P.natDegree + 1), P.coeff k * t ^ k :=
    funext fun t ↦ Polynomial.eval_eq_sum_range t
  rw [hfun]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow k)

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ k ∈ s, f k).eval x = ∑ k ∈ s, (f k).eval x :=
  map_sum (evalRingHom x) f s

/-- Evaluating `hgPoly m a b` at `x` recovers `Hypergeometric.terminatingGeneralized m a b x`. -/
theorem eval_hgPoly_eq_terminatingGeneralized {p q : ℕ} (m : ℕ)
    (a : Fin p → ℝ) (b : Fin q → ℝ) (x : ℝ) :
    (hgPoly m a b).eval x = Hypergeometric.terminatingGeneralized m a b x := by
  rw [hgPoly_def, Hypergeometric.terminatingGeneralized_def, poly_eval_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, ← generalizedCoeff_eq_one_mul_pow]

/-- When `a i₀ = -(m : ℝ)`, `hgSeries a b x` terminates and equals `terminatingGeneralized`. -/
theorem hgSeries_eq_terminatingGeneralized {p q : ℕ} {m : ℕ} {a : Fin p → ℝ} (b : Fin q → ℝ)
    (x : ℝ) {i₀ : Fin p} (ha : a i₀ = -(m : ℝ)) :
    hgSeries a b x = Hypergeometric.terminatingGeneralized m a b x :=
  (Hypergeometric.terminatingGeneralized_eq_generalized b x ha).symm

/-- When `a i₀ = -(m : ℝ)`, `hgSeries a b x` agrees with `(hgPoly m a b).eval x`. -/
theorem hgSeries_eq_eval_hgPoly {p q : ℕ} {m : ℕ} {a : Fin p → ℝ} (b : Fin q → ℝ)
    (x : ℝ) {i₀ : Fin p} (ha : a i₀ = -(m : ℝ)) :
    hgSeries a b x = (hgPoly m a b).eval x := by
  rw [hgSeries_eq_terminatingGeneralized b x ha, eval_hgPoly_eq_terminatingGeneralized]

end SeriesDefs

section ConvergenceAndAnalyticity

/-- If `u + k ≠ 0` for all `k : ℕ`, then `(ascPochhammer K n).eval u ≠ 0` for every `n : ℕ`. -/
theorem ascPochhammer_eval_ne_zero {K : Type*} [Field K] {u : K}
    (hu : ∀ k : ℕ, u + (k : K) ≠ 0) (n : ℕ) : (ascPochhammer K n).eval u ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (hu n)

private lemma hgSeriesC_eq_gamma_prod_mul_regularizedHGFun {p q : ℕ}
    {a : Fin p → ℂ} {b : Fin q → ℂ} (hb : ∀ j (k : ℕ), b j + (k : ℂ) ≠ 0) (z : ℂ) :
    hgSeriesC a b z =
      (∏ j : Fin q, Complex.Gamma (b j)) *
        Complex.regularizedHGFun
          (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b)) z := by
  rw [hgSeriesC_def, Complex.regularizedHGFun, FormalMultilinearSeries.sum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← Hypergeometric.gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff a b z k hb]
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]; ring

/-- For `p ≤ q` and non-resonant complex lower parameters `b`, the series `ₚF_q(a; b; z)` is
summable at every `z : ℂ`. -/
theorem summable_generalizedCoeff_complex_of_le {p q : ℕ} (hpq : p ≤ q)
    {a : Fin p → ℂ} {b : Fin q → ℂ} (hb : ∀ j (k : ℕ), b j + (k : ℂ) ≠ 0) (z : ℂ) :
    Summable (Hypergeometric.generalizedCoeff a b z) := by
  have hcard : (Multiset.ofList (List.ofFn a)).card ≤ (Multiset.ofList (List.ofFn b)).card := by
    simpa using hpq
  have hrad : (Complex.regularizedHGFunSeries
      (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b))).radius = ⊤ :=
    Complex.radius_regularizedHGFunSeries_eq_top hcard
  have hmem : z ∈ Metric.eball (0 : ℂ) (Complex.regularizedHGFunSeries
      (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b))).radius := by
    rw [hrad]; simp
  refine (((Complex.regularizedHGFunSeries _ _).summable hmem).mul_left
    (∏ j : Fin q, Complex.Gamma (b j))).congr fun k ↦ ?_
  rw [← Hypergeometric.gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff a b z k hb]
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]; ring

/-- For `p ≤ q` and non-resonant real lower parameters `b`, the series `ₚF_q(a; b; x)` is
summable at every `x : ℝ`. -/
theorem summable_generalizedCoeff_of_le {p q : ℕ} (hpq : p ≤ q)
    {a : Fin p → ℝ} {b : Fin q → ℝ} (hb : ∀ j (k : ℕ), b j + (k : ℝ) ≠ 0) (x : ℝ) :
    Summable (Hypergeometric.generalizedCoeff a b x) := by
  have hbC : ∀ j (k : ℕ), (b j : ℂ) + (k : ℂ) ≠ 0 := fun j k h ↦
    hb j k (by exact_mod_cast h)
  have hC := summable_generalizedCoeff_complex_of_le hpq (a := fun i ↦ (a i : ℂ)) hbC (x : ℂ)
  rw [← Complex.summable_ofReal]
  exact hC.congr fun k ↦ (Hypergeometric.map_generalizedCoeff Complex.ofRealHom a b x k).symm

/-- For `p ≤ q` and non-resonant complex lower parameters `b`, `hgSeriesC a b` is entire. -/
theorem analyticOnNhd_hgSeriesC {p q : ℕ} (hpq : p ≤ q)
    {a : Fin p → ℂ} {b : Fin q → ℂ} (hb : ∀ j (k : ℕ), b j + (k : ℂ) ≠ 0) :
    AnalyticOnNhd ℂ (hgSeriesC a b) Set.univ := by
  have hcard : (Multiset.ofList (List.ofFn a)).card ≤ (Multiset.ofList (List.ofFn b)).card := by
    simpa using hpq
  have hfun : hgSeriesC a b = fun z ↦
      (∏ j : Fin q, Complex.Gamma (b j)) *
        Complex.regularizedHGFun
          (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b)) z :=
    funext fun z ↦ hgSeriesC_eq_gamma_prod_mul_regularizedHGFun hb z
  rw [hfun]
  exact analyticOnNhd_const.mul (Complex.analyticOnNhd_regularizedHGFun_of_card_le hcard)

private lemma summable_norm_generalizedCoeff_of_le {p q : ℕ} (hpq : p ≤ q)
    (a : Fin p → ℂ) {b : Fin q → ℂ} (hb : ∀ j (k : ℕ), b j + (k : ℂ) ≠ 0) (r : ℝ) :
    Summable fun k : ℕ ↦ ‖Hypergeometric.generalizedCoeff a b 1 k‖ * |r| ^ k := by
  have hcard : (Multiset.ofList (List.ofFn a)).card ≤ (Multiset.ofList (List.ofFn b)).card := by
    simpa using hpq
  have hrad : (Complex.regularizedHGFunSeries
      (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b))).radius = ⊤ :=
    Complex.radius_regularizedHGFunSeries_eq_top hcard
  have hmem : ((|r| : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) (Complex.regularizedHGFunSeries
      (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b))).radius := by
    rw [hrad]; simp
  have hnorm := ((Complex.regularizedHGFunSeries _ _).summable_norm_apply hmem).mul_left
    ‖∏ j : Fin q, Complex.Gamma (b j)‖
  refine hnorm.congr fun k ↦ ?_
  have hterm := Hypergeometric.gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff
    a b 1 k hb
  rw [one_pow, mul_one] at hterm
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_abs]
  rw [← mul_assoc, ← norm_mul, hterm]

private lemma ascPochhammer_succ_eq_mul_shift {K : Type*} [CommSemiring K] (a : K) (k : ℕ) :
    (ascPochhammer K (k + 1)).eval a = a * (ascPochhammer K k).eval (a + 1) := by
  rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]

private lemma generalizedCoeff_succ_eq_shift {K : Type*} [Field K] [CharZero K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) (k : ℕ) :
    ((k + 1 : K)) * Hypergeometric.generalizedCoeff a b 1 (k + 1) * z ^ k =
      ((∏ i : Fin p, a i) / ∏ j : Fin q, b j) *
        Hypergeometric.generalizedCoeff (fun i ↦ a i + 1) (fun j ↦ b j + 1) z k := by
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def]
  have hnum : (∏ i : Fin p, (ascPochhammer K (k + 1)).eval (a i)) =
      (∏ i : Fin p, a i) * ∏ i : Fin p, (ascPochhammer K k).eval (a i + 1) := by
    simp_rw [ascPochhammer_succ_eq_mul_shift, prod_mul_distrib]
  have hden : (∏ j : Fin q, (ascPochhammer K (k + 1)).eval (b j)) =
      (∏ j : Fin q, b j) * ∏ j : Fin q, (ascPochhammer K k).eval (b j + 1) := by
    simp_rw [ascPochhammer_succ_eq_mul_shift, prod_mul_distrib]
  have hfac : ((k + 1).factorial : K) = (k + 1 : K) * (k.factorial : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : (k + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [hnum, hden, hfac, one_pow, mul_one]
  by_cases hbj : (∏ j : Fin q, b j) = 0
  · simp [hbj]
  · field_simp [hk1, hbj]

private lemma hasDerivAt_pow_series_entire {c : ℕ → ℂ}
    (hc : ∀ R : ℝ, Summable fun k : ℕ ↦ ‖c k‖ * |R| ^ k) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∑' k : ℕ, c k * w ^ k)
      (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c (k + 1) * z ^ k) z := by
  set R : ℝ := ‖z‖ + 1 with hR_def
  set R' : ℝ := R + 1 with hR'_def
  have hR0 : 0 < R := by rw [hR_def]; positivity
  have hRR' : R < R' := by rw [hR'_def]; linarith
  have hR'0 : 0 < R' := hR0.trans hRR'
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, hR_def]; linarith
  have hsum_R' : Summable (fun k : ℕ ↦ ‖c k‖ * R' ^ k) := by
    simpa [abs_of_pos hR'0] using hc R'
  have htend0 : Tendsto (fun k : ℕ ↦ ‖c k‖ * R' ^ k) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hsum_R'.tendsto_cofinite_zero
  obtain ⟨C, hC_pos, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖c k‖ * R' ^ k ≤ C := by
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ htend0).subset_closedBall 0
    refine ⟨max B 1, by positivity, fun k ↦ ?_⟩
    have hk : ‖c k‖ * R' ^ k ≤ B := by
      have hmem := hB (Set.mem_range_self k)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)] at hmem
      exact hmem
    exact hk.trans (le_max_left _ _)
  let q : ℝ := R / R'
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hR'0).mpr hRR'
  let g : ℕ → ℂ → ℂ := fun k w ↦ c k * w ^ k
  let g' : ℕ → ℂ → ℂ := fun k w ↦ (k : ℂ) * c k * w ^ (k - 1)
  let u : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | n + 1 => (C / R') * ((n + 1 : ℝ) * q ^ n)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) * q ^ n) := by
      simpa only [pow_one] using
        summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hq0])
    have hgeom' : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * q ^ n) := by
      simpa [add_mul, one_mul] using hgeom.add (summable_geometric_of_lt_one hq0 hq1)
    exact hgeom'.mul_left (C / R')
  have hg_deriv : ∀ k w, w ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g k) (g' k w) w := fun k w _ ↦
    ((hasDerivAt_pow k w).const_mul (c k)).congr_deriv (by dsimp [g']; ring)
  have hg_bound : ∀ k w, w ∈ Metric.ball (0 : ℂ) R → ‖g' k w‖ ≤ u k := by
    intro k w hw; rw [Metric.mem_ball, dist_zero_right] at hw
    cases k with
    | zero => simp [g', u]
    | succ n =>
      dsimp only [g', u]
      rw [Nat.add_sub_cancel, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have h1 : ‖c (n + 1)‖ ≤ C / R' ^ (n + 1) := by
        rw [le_div_iff₀ (pow_pos hR'0 _)]; exact hC (n + 1)
      have h2 : ‖w‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg w) hw.le n
      calc ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ * ‖w‖ ^ n
          ≤ ((n + 1 : ℕ) : ℝ) * (C / R' ^ (n + 1)) * R ^ n := by gcongr
        _ = (C / R') * (((n : ℝ) + 1) * q ^ n) := by
            simp only [q, div_pow, pow_succ, Nat.cast_add, Nat.cast_one]; field_simp [hR'0.ne']
  have hg0 : Summable fun k : ℕ ↦ g k 0 := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp [g, zero_pow (Finset.notMem_singleton.mp hk)]
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R) (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self hR0) hg0 hzR
  have hsum_g' : Summable fun k : ℕ ↦ g' k z :=
    Summable.of_norm_bounded hu fun k ↦ hg_bound k z hzR
  have hshift : (∑' k : ℕ, g' k z) = ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c (k + 1) * z ^ k := by
    rw [hsum_g'.tsum_eq_zero_add]; simp [g']
  simpa only [g, hshift] using hd

/-- Termwise complex derivative of `hgSeriesC a b` for `p ≤ q` and non-resonant `b`. -/
theorem hasDerivAt_hgSeriesC {p q : ℕ} (hpq : p ≤ q)
    {a : Fin p → ℂ} {b : Fin q → ℂ} (hb : ∀ j (k : ℕ), b j + (k : ℂ) ≠ 0) (z : ℂ) :
    HasDerivAt (hgSeriesC a b)
      (((∏ i : Fin p, a i) / ∏ j : Fin q, b j) *
        hgSeriesC (fun i ↦ a i + 1) (fun j ↦ b j + 1) z) z := by
  have hd := hasDerivAt_pow_series_entire (summable_norm_generalizedCoeff_of_le hpq a hb) z
  have hfun : (fun w : ℂ ↦ ∑' k : ℕ, Hypergeometric.generalizedCoeff a b 1 k * w ^ k) =
      hgSeriesC a b := by
    funext w; rw [hgSeriesC_def]
    exact tsum_congr fun k ↦ (generalizedCoeff_eq_one_mul_pow a b w k).symm
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  rw [hgSeriesC_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  simpa only [Nat.cast_add, Nat.cast_one] using generalizedCoeff_succ_eq_shift a b z k

/-- For `p ≤ q` and non-resonant `b`, `hgSeriesC a b` is entire-differentiable on `ℂ`. -/
theorem differentiable_hgSeriesC {p q : ℕ} (hpq : p ≤ q)
    {a : Fin p → ℂ} {b : Fin q → ℂ} (hb : ∀ j (k : ℕ), b j + (k : ℂ) ≠ 0) :
    Differentiable ℂ (hgSeriesC a b) :=
  fun z ↦ (hasDerivAt_hgSeriesC hpq hb z).differentiableAt

/-- Termwise real derivative of `hgSeries a b` for `p ≤ q` and non-resonant `b`. -/
theorem hasDerivAt_hgSeries {p q : ℕ} (hpq : p ≤ q)
    {a : Fin p → ℝ} {b : Fin q → ℝ} (hb : ∀ j (k : ℕ), b j + (k : ℝ) ≠ 0) (x : ℝ) :
    HasDerivAt (hgSeries a b)
      (((∏ i : Fin p, a i) / ∏ j : Fin q, b j) *
        hgSeries (fun i ↦ a i + 1) (fun j ↦ b j + 1) x) x := by
  have hbC : ∀ j (k : ℕ), (b j : ℂ) + (k : ℂ) ≠ 0 := fun j k h ↦
    hb j k (by exact_mod_cast h)
  have hdC := (hasDerivAt_hgSeriesC hpq (a := fun i ↦ (a i : ℂ)) hbC (x : ℂ)).real_of_complex
  have hfun : (fun t : ℝ ↦ (hgSeriesC (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)) (t : ℂ)).re) =
      hgSeries a b := by
    funext t; rw [← hgSeries_ofReal, Complex.ofReal_re]
  rw [hfun] at hdC
  refine hdC.congr_deriv ?_
  have hshift : ((hgSeries (fun i ↦ a i + 1) (fun j ↦ b j + 1) x : ℝ) : ℂ) =
      hgSeriesC (fun i ↦ (a i : ℂ) + 1) (fun j ↦ (b j : ℂ) + 1) (x : ℂ) := by
    simpa using hgSeries_ofReal (fun i ↦ a i + 1) (fun j ↦ b j + 1) x
  have hcast : ((((∏ i : Fin p, a i) / ∏ j : Fin q, b j) *
      hgSeries (fun i ↦ a i + 1) (fun j ↦ b j + 1) x : ℝ) : ℂ) =
      ((∏ i : Fin p, (a i : ℂ)) / ∏ j : Fin q, (b j : ℂ)) *
        hgSeriesC (fun i ↦ (a i : ℂ) + 1) (fun j ↦ (b j : ℂ) + 1) (x : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_prod, hshift]
  rw [← hcast, Complex.ofReal_re]

/-- For `p ≤ q` and non-resonant `b`, `hgSeries a b` is differentiable everywhere on `ℝ`. -/
theorem differentiable_hgSeries {p q : ℕ} (hpq : p ≤ q)
    {a : Fin p → ℝ} {b : Fin q → ℝ} (hb : ∀ j (k : ℕ), b j + (k : ℝ) ≠ 0) :
    Differentiable ℝ (hgSeries a b) :=
  fun x ↦ (hasDerivAt_hgSeries hpq hb x).differentiableAt

/-- Explicit derivative formula for `hgSeries a b` when `p ≤ q` and `b` is non-resonant. -/
theorem deriv_hgSeries {p q : ℕ} (hpq : p ≤ q)
    {a : Fin p → ℝ} {b : Fin q → ℝ} (hb : ∀ j (k : ℕ), b j + (k : ℝ) ≠ 0) (x : ℝ) :
    deriv (hgSeries a b) x =
      ((∏ i : Fin p, a i) / ∏ j : Fin q, b j) *
        hgSeries (fun i ↦ a i + 1) (fun j ↦ b j + 1) x :=
  (hasDerivAt_hgSeries hpq hb x).deriv

/-- `HasSum` formula for `deriv (hgSeries a b) x` by termwise differentiation. -/
theorem hasSum_hgSeries_deriv {p q : ℕ} (hpq : p ≤ q)
    {a : Fin p → ℝ} {b : Fin q → ℝ} (hb : ∀ j (k : ℕ), b j + (k : ℝ) ≠ 0) (x : ℝ) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℝ)) * Hypergeometric.generalizedCoeff a b 1 (k + 1) * x ^ k)
      (deriv (hgSeries a b) x) := by
  have hb1 : ∀ j (k : ℕ), (b j + 1) + (k : ℝ) ≠ 0 := fun j k h ↦
    hb j (k + 1) (by push_cast; linear_combination h)
  rw [deriv_hgSeries hpq hb x, hgSeries_def]
  refine ((summable_generalizedCoeff_of_le hpq hb1 x).hasSum.mul_left
    ((∏ i : Fin p, a i) / ∏ j : Fin q, b j)).congr_fun fun k ↦ ?_
  exact generalizedCoeff_succ_eq_shift a b x k

/-- For `p ≤ q` and non-resonant `b`, `hgSeries a b` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_hgSeries {p q : ℕ} (hpq : p ≤ q)
    {a : Fin p → ℝ} {b : Fin q → ℝ} (hb : ∀ j (k : ℕ), b j + (k : ℝ) ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (hgSeries a b) := by
  have hbC : ∀ j (k : ℕ), (b j : ℂ) + (k : ℂ) ≠ 0 := fun j k h ↦
    hb j k (by exact_mod_cast h)
  have hC : ContDiff ℂ (⊤ : ℕ∞) (hgSeriesC (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ))) :=
    contDiffOn_univ.mp ((analyticOnNhd_hgSeriesC hpq hbC).contDiffOn uniqueDiffOn_univ)
  have hfun : (fun t : ℝ ↦ (hgSeriesC (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)) (t : ℂ)).re) =
      hgSeries a b := by
    funext t; rw [← hgSeries_ofReal, Complex.ofReal_re]
  rw [← hfun]
  exact hC.real_of_complex

/-- `m`-th derivative formula for `hgSeries a b` when `p ≤ q` and `b` is non-resonant. -/
theorem iteratedDeriv_hgSeries {p q : ℕ} (hpq : p ≤ q) (m : ℕ)
    {a : Fin p → ℝ} {b : Fin q → ℝ} (hb : ∀ j (k : ℕ), b j + (k : ℝ) ≠ 0) (x : ℝ) :
    iteratedDeriv m (hgSeries a b) x =
      ((∏ i : Fin p, (ascPochhammer ℝ m).eval (a i)) /
        ∏ j : Fin q, (ascPochhammer ℝ m).eval (b j)) *
        hgSeries (fun i ↦ a i + m) (fun j ↦ b j + m) x := by
  induction m generalizing a b x with
  | zero => simp
  | succ m ih =>
    have hb1 : ∀ j (k : ℕ), (b j + 1) + (k : ℝ) ≠ 0 := fun j k h ↦
      hb j (k + 1) (by push_cast; linear_combination h)
    rw [iteratedDeriv_succ']
    have hderiv : deriv (hgSeries a b) = fun t ↦
        ((∏ i : Fin p, a i) / ∏ j : Fin q, b j) *
          hgSeries (fun i ↦ a i + 1) (fun j ↦ b j + 1) t :=
      funext fun t ↦ deriv_hgSeries hpq hb t
    rw [hderiv, iteratedDeriv_const_mul_field, ih hb1 x]
    have hshift_a : (fun i : Fin p ↦ (a i + 1) + (m : ℝ)) = fun i ↦ a i + ((m + 1 : ℕ) : ℝ) := by
      funext i; push_cast; ring
    have hshift_b : (fun j : Fin q ↦ (b j + 1) + (m : ℝ)) = fun j ↦ b j + ((m + 1 : ℕ) : ℝ) := by
      funext j; push_cast; ring
    rw [hshift_a, hshift_b, ← mul_assoc]
    congr 1
    have hnum : (∏ i : Fin p, (ascPochhammer ℝ (m + 1)).eval (a i)) =
        (∏ i : Fin p, a i) * ∏ i : Fin p, (ascPochhammer ℝ m).eval (a i + 1) := by
      simp_rw [ascPochhammer_succ_eq_mul_shift, prod_mul_distrib]
    have hden : (∏ j : Fin q, (ascPochhammer ℝ (m + 1)).eval (b j)) =
        (∏ j : Fin q, b j) * ∏ j : Fin q, (ascPochhammer ℝ m).eval (b j + 1) := by
      simp_rw [ascPochhammer_succ_eq_mul_shift, prod_mul_distrib]
    rw [hnum, hden, div_mul_div_comm]

end ConvergenceAndAnalyticity

/-! ### 2. DLMF 16.3.2 Fractional-Power Differentiation Formula -/

section DLMF16_3_2

private lemma iteratedDeriv_rpow_eq_ascPochhammer (γ : ℝ) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ γ) x =
      (ascPochhammer ℝ m).eval (γ - m + 1) * x ^ (γ - m) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hev : iteratedDeriv m (fun t : ℝ ↦ t ^ γ) =ᶠ[𝓝 x]
        fun t ↦ (ascPochhammer ℝ m).eval (γ - m + 1) * t ^ (γ - m) :=
      Filter.eventually_of_mem (eventually_gt_nhds hx) fun _ ht ↦ ih ht
    rw [iteratedDeriv_succ, hev.deriv_eq,
      ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _).deriv]
    have hexp : γ - ((m + 1 : ℕ) : ℝ) = γ - m - 1 := by push_cast; ring
    have hpoch : (ascPochhammer ℝ (m + 1)).eval (γ - ((m + 1 : ℕ) : ℝ) + 1) =
        (ascPochhammer ℝ m).eval (γ - m + 1) * (γ - m) := by
      rw [ascPochhammer_succ_eq_mul_shift]
      have h1 : γ - ((m + 1 : ℕ) : ℝ) + 1 = γ - m := by push_cast; ring
      rw [h1, mul_comm]
    rw [hpoch, hexp]; ring

/-- **Monomial DLMF 16.3.2**: for `x > 0`,
`d^m/dx^m (x^γ * x^k) = (γ + k - m + 1)_m * x^(γ + k - m)`. -/
theorem iteratedDeriv_rpow_mul_pow (γ : ℝ) (k m : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ γ * t ^ k) x =
      (ascPochhammer ℝ m).eval (γ + k - m + 1) * x ^ (γ + k - m) := by
  have hev : (fun t : ℝ ↦ t ^ γ * t ^ k) =ᶠ[𝓝 x] fun t ↦ t ^ (γ + k) :=
    Filter.eventually_of_mem (eventually_gt_nhds hx) fun t ht ↦ by
      dsimp only
      rw [← Real.rpow_natCast t k, ← Real.rpow_add ht]
  rw [hev.iteratedDeriv_eq m, iteratedDeriv_rpow_eq_ascPochhammer (γ + k) m hx]

/-- **Polynomial DLMF 16.3.2**: for `x > 0` and any polynomial `P : ℝ[X]`,
`d^m/dx^m (x^γ * P(x)) = ∑ k ≤ deg P, P.coeff k * (γ + k - m + 1)_m * x^(γ + k - m)`. -/
theorem iteratedDeriv_rpow_mul_poly (γ : ℝ) (m : ℕ) (P : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ γ * P.eval t) x =
      ∑ k ∈ range (P.natDegree + 1),
        P.coeff k * (ascPochhammer ℝ m).eval (γ + k - m + 1) * x ^ (γ + k - m) := by
  have hfun : (fun t : ℝ ↦ t ^ γ * P.eval t) =
      fun t ↦ ∑ k ∈ range (P.natDegree + 1), P.coeff k * (t ^ γ * t ^ k) := by
    funext t
    rw [Polynomial.eval_eq_sum_range t, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  have hcd : ∀ k ∈ range (P.natDegree + 1),
      ContDiffAt ℝ m (fun t : ℝ ↦ P.coeff k * (t ^ γ * t ^ k)) x := fun k _ ↦
    contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hx.ne').mul (contDiffAt_id.pow k))
  rw [iteratedDeriv_fun_sum hcd]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_rpow_mul_pow γ k m hx, mul_assoc]

private lemma ascPochhammer_add_eval {K : Type*} [CommSemiring K] (a : K) (n m : ℕ) :
    (ascPochhammer K (n + m)).eval a =
      (ascPochhammer K n).eval a * (ascPochhammer K m).eval (a + n) := by
  rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]

private lemma ascPochhammer_shift_ratio (γ : ℝ) (m k : ℕ)
    (hγ : ∀ n : ℕ, (γ + 1 - m) + (n : ℝ) ≠ 0) :
    (ascPochhammer ℝ m).eval (γ + k - m + 1) =
      (ascPochhammer ℝ m).eval (γ - m + 1) *
        ((ascPochhammer ℝ k).eval (γ + 1) / (ascPochhammer ℝ k).eval (γ + 1 - m)) := by
  have hden : (ascPochhammer ℝ k).eval (γ + 1 - m) ≠ 0 := ascPochhammer_eval_ne_zero hγ k
  rw [mul_div_assoc', eq_div_iff hden]
  have hid1 : (ascPochhammer ℝ (m + k)).eval (γ + 1 - m) =
      (ascPochhammer ℝ m).eval (γ + 1 - m) * (ascPochhammer ℝ k).eval (γ + 1) := by
    rw [ascPochhammer_add_eval]; congr 2; ring
  have hid2 : (ascPochhammer ℝ (k + m)).eval (γ + 1 - m) =
      (ascPochhammer ℝ k).eval (γ + 1 - m) * (ascPochhammer ℝ m).eval (γ + 1 - m + k) :=
    ascPochhammer_add_eval (γ + 1 - m) k m
  rw [add_comm m k] at hid1
  have h1 : γ + k - m + 1 = γ + 1 - m + k := by ring
  have h2 : γ - m + 1 = γ + 1 - m := by ring
  rw [h1, h2]
  linear_combination hid1 - hid2

private lemma generalizedCoeff_cons_shift {p q : ℕ} (γ : ℝ) (m : ℕ)
    (a : Fin p → ℝ) (b : Fin q → ℝ) (x : ℝ) (k : ℕ)
    (hγ : ∀ n : ℕ, (γ + 1 - m) + (n : ℝ) ≠ 0) :
    (ascPochhammer ℝ m).eval (γ + k - m + 1) * Hypergeometric.generalizedCoeff a b x k =
      (ascPochhammer ℝ m).eval (γ - m + 1) *
        Hypergeometric.generalizedCoeff (Fin.cons (γ + 1) a) (Fin.cons (γ + 1 - m) b) x k := by
  rw [ascPochhammer_shift_ratio γ m k hγ, Hypergeometric.generalizedCoeff_def,
    Hypergeometric.generalizedCoeff_def, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hden : (ascPochhammer ℝ k).eval (γ + 1 - m) ≠ 0 := ascPochhammer_eval_ne_zero hγ k
  by_cases h0 : (k.factorial : ℝ) * ∏ j : Fin q, (ascPochhammer ℝ k).eval (b j) = 0
  · have h0' : (k.factorial : ℝ) * ((ascPochhammer ℝ k).eval (γ + 1 - m) *
        ∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) = 0 := by
      calc (k.factorial : ℝ) * ((ascPochhammer ℝ k).eval (γ + 1 - m) *
              ∏ j : Fin q, (ascPochhammer ℝ k).eval (b j))
          = (ascPochhammer ℝ k).eval (γ + 1 - m) *
              ((k.factorial : ℝ) * ∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) := by ring
        _ = 0 := by rw [h0, mul_zero]
    rw [h0, h0', div_zero, div_zero, mul_zero, mul_zero]
  · field_simp [hden, h0]

private lemma leibniz_rpow_mul_hgSeries_mul_step (γ c : ℝ) {p q : ℕ} (hpq : p ≤ q)
    {a : Fin p → ℝ} {b : Fin q → ℝ} (hb : ∀ j (k : ℕ), b j + (k : ℝ) ≠ 0)
    (hγ : ∀ k : ℕ, γ + (k : ℝ) ≠ 0) {x : ℝ} (hx : 0 < x) :
    deriv (fun t : ℝ ↦ t ^ γ * hgSeries a b (c * t)) x =
      γ * x ^ (γ - 1) * hgSeries (Fin.cons (γ + 1) a) (Fin.cons γ b) (c * x) := by
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ γ) (γ * x ^ (γ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd_lin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  have hd_hg : HasDerivAt (fun t : ℝ ↦ hgSeries a b (c * t))
      (deriv (hgSeries a b) (c * x) * c) x :=
    (differentiable_hgSeries hpq hb (c * x)).hasDerivAt.comp x hd_lin
  have hd_prod : HasDerivAt (fun t : ℝ ↦ t ^ γ * hgSeries a b (c * t))
      (γ * x ^ (γ - 1) * hgSeries a b (c * x) +
        x ^ γ * (deriv (hgSeries a b) (c * x) * c)) x :=
    hd_pow.mul hd_hg
  rw [hd_prod.deriv]
  set z : ℝ := c * x with hz_def
  have hsum_hg := summable_generalizedCoeff_of_le hpq (a := a) hb z
  have hsum_deriv : Summable fun k : ℕ ↦
      (k : ℝ) * Hypergeometric.generalizedCoeff a b z k := by
    have h1 := (hasSum_hgSeries_deriv hpq (a := a) hb z).summable.mul_left z
    have h2 : Summable fun k : ℕ ↦
        ((k : ℝ) + 1) * Hypergeometric.generalizedCoeff a b z (k + 1) :=
      h1.congr fun k ↦ by rw [generalizedCoeff_eq_one_mul_pow a b z (k + 1), pow_succ]; ring
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.cast_add, Nat.cast_one] using h2
  have hderiv_tsum : z * deriv (hgSeries a b) z =
      ∑' k : ℕ, (k : ℝ) * Hypergeometric.generalizedCoeff a b z k := by
    have h1 := ((hasSum_hgSeries_deriv hpq (a := a) hb z).mul_left z).tsum_eq.symm
    rw [hsum_deriv.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [h1]
    refine tsum_congr fun k ↦ ?_
    rw [generalizedCoeff_eq_one_mul_pow a b z (k + 1), pow_succ]
    push_cast; ring
  have hpow : x ^ γ * (deriv (hgSeries a b) z * c) =
      x ^ (γ - 1) * (z * deriv (hgSeries a b) z) := by
    have hxpow : x ^ γ = x ^ (γ - 1) * x := by
      conv_lhs => rw [show γ = (γ - 1) + 1 by ring]
      rw [Real.rpow_add hx, Real.rpow_one]
    rw [hxpow, hz_def]; ring
  rw [hpow, hderiv_tsum, hgSeries_def, hgSeries_def,
    ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (hsum_hg.mul_left (γ * x ^ (γ - 1)))
      (hsum_deriv.mul_left (x ^ (γ - 1)))]
  refine tsum_congr fun k ↦ ?_
  have hratio := generalizedCoeff_cons_shift γ 1 a b z k (by simpa using hγ)
  simp only [ascPochhammer_one, eval_X, Nat.cast_one, sub_add_cancel] at hratio
  have hterm : γ * Hypergeometric.generalizedCoeff a b z k +
      (k : ℝ) * Hypergeometric.generalizedCoeff a b z k =
      γ * Hypergeometric.generalizedCoeff (Fin.cons (γ + 1) a) (Fin.cons γ b) z k := by
    have hsub' : γ + 1 - 1 = γ := by ring
    rw [hsub'] at hratio
    linear_combination hratio
  linear_combination x ^ (γ - 1) * hterm

/-- **Scaled DLMF 16.3.2 for `hgSeries`**: for `p ≤ q`, any `c : ℝ`, non-resonant `b` and
`γ + 1 - m`, and `x > 0`, differentiating `t ↦ t^γ * ₚF_q(a; b; c * t)` `m` times yields
`(γ - m + 1)_m * x^(γ - m) * ₚ₊₁F_{q+1}(γ + 1, a; γ + 1 - m, b; c * x)`. -/
theorem iteratedDeriv_rpow_mul_hgSeries_mul {p q : ℕ} (hpq : p ≤ q) (γ c : ℝ) (m : ℕ)
    {a : Fin p → ℝ} {b : Fin q → ℝ} (hb : ∀ j (k : ℕ), b j + (k : ℝ) ≠ 0)
    (hγ : ∀ k : ℕ, (γ + 1 - m) + (k : ℝ) ≠ 0) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ γ * hgSeries a b (c * t)) x =
      (ascPochhammer ℝ m).eval (γ - m + 1) * x ^ (γ - m) *
        hgSeries (Fin.cons (γ + 1) a) (Fin.cons (γ + 1 - m) b) (c * x) := by
  induction m generalizing p q γ x with
  | zero =>
    simp only [iteratedDeriv_zero, ascPochhammer_zero, eval_one, Nat.cast_zero, sub_zero, one_mul]
    congr 1
    rw [hgSeries_def, hgSeries_def]
    refine tsum_congr fun k ↦ ?_
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hne : (ascPochhammer ℝ k).eval (γ + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero (by simpa using hγ) k
    have hmul : (k.factorial : ℝ) * ((ascPochhammer ℝ k).eval (γ + 1) *
        ∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) =
        (ascPochhammer ℝ k).eval (γ + 1) *
          ((k.factorial : ℝ) * ∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) := by ring
    rw [hmul, mul_assoc, mul_div_mul_left _ _ hne]
  | succ m ih =>
    have hγ1 : ∀ k : ℕ, γ + (k : ℝ) ≠ 0 := fun k h ↦
      hγ (k + m) (by push_cast; linear_combination h)
    have hγm : ∀ k : ℕ, ((γ - 1) + 1 - m) + (k : ℝ) ≠ 0 := fun k h ↦
      hγ k (by push_cast; linear_combination h)
    have hcons_b : ∀ j : Fin (q + 1), ∀ k : ℕ,
        (Fin.cons γ b : Fin (q + 1) → ℝ) j + (k : ℝ) ≠ 0 := by
      intro j k; refine Fin.cases ?_ ?_ j
      · simpa using hγ1 k
      · intro j'; simpa using hb j' k
    rw [iteratedDeriv_succ']
    have hev : deriv (fun t : ℝ ↦ t ^ γ * hgSeries a b (c * t)) =ᶠ[𝓝 x]
        fun t ↦ γ * (t ^ (γ - 1) * hgSeries (Fin.cons (γ + 1) a) (Fin.cons γ b) (c * t)) :=
      Filter.eventually_of_mem (eventually_gt_nhds hx) fun t ht ↦ by
        dsimp only
        rw [leibniz_rpow_mul_hgSeries_mul_step γ c hpq hb hγ1 ht]; ring
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field,
      ih (Nat.succ_le_succ hpq) (γ - 1) hcons_b hγm hx]
    have hexp : γ - 1 - (m : ℝ) = γ - ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    have hpoch : γ * (ascPochhammer ℝ m).eval (γ - 1 - m + 1) =
        (ascPochhammer ℝ (m + 1)).eval (γ - ((m + 1 : ℕ) : ℝ) + 1) := by
      rw [ascPochhammer_succ_eval]
      have h1 : γ - ((m + 1 : ℕ) : ℝ) + 1 = γ - 1 - m + 1 := by push_cast; ring
      have h2 : γ - 1 - m + 1 + m = γ := by ring
      rw [h1, h2]; ring
    have hcancel : hgSeries (Fin.cons (γ - 1 + 1) (Fin.cons (γ + 1) a))
        (Fin.cons (γ - 1 + 1 - m) (Fin.cons γ b)) (c * x) =
        hgSeries (Fin.cons (γ + 1) a) (Fin.cons (γ + 1 - ((m + 1 : ℕ) : ℝ)) b) (c * x) := by
      rw [hgSeries_def, hgSeries_def]
      refine tsum_congr fun k ↦ ?_
      rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def]
      simp_rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, sub_add_cancel]
      have hne : (ascPochhammer ℝ k).eval γ ≠ 0 := ascPochhammer_eval_ne_zero hγ1 k
      have hb_eq : γ - (m : ℝ) = γ + 1 - ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hb_eq]
      have hden_eq : (k.factorial : ℝ) *
          ((ascPochhammer ℝ k).eval (γ + 1 - ((m + 1 : ℕ) : ℝ)) *
            ((ascPochhammer ℝ k).eval γ * ∏ j : Fin q, (ascPochhammer ℝ k).eval (b j))) =
          (ascPochhammer ℝ k).eval γ *
            ((k.factorial : ℝ) *
              ((ascPochhammer ℝ k).eval (γ + 1 - ((m + 1 : ℕ) : ℝ)) *
                ∏ j : Fin q, (ascPochhammer ℝ k).eval (b j))) := by ring
      rw [hden_eq, mul_assoc, mul_div_mul_left _ _ hne]
    rw [hcancel, ← mul_assoc, ← mul_assoc, hpoch, hexp]

/-- **DLMF 16.3.2 for `hgSeries`**: for `p ≤ q`, non-resonant `b` and `γ + 1 - m`, and `x > 0`,
differentiating `t ↦ t^γ * ₚF_q(a; b; t)` `m` times yields
`(γ - m + 1)_m * x^(γ - m) * ₚ₊₁F_{q+1}(γ + 1, a; γ + 1 - m, b; x)`. -/
theorem iteratedDeriv_rpow_mul_hgSeries {p q : ℕ} (hpq : p ≤ q) (γ : ℝ) (m : ℕ)
    {a : Fin p → ℝ} {b : Fin q → ℝ} (hb : ∀ j (k : ℕ), b j + (k : ℝ) ≠ 0)
    (hγ : ∀ k : ℕ, (γ + 1 - m) + (k : ℝ) ≠ 0) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ γ * hgSeries a b t) x =
      (ascPochhammer ℝ m).eval (γ - m + 1) * x ^ (γ - m) *
        hgSeries (Fin.cons (γ + 1) a) (Fin.cons (γ + 1 - m) b) x := by
  simpa only [one_mul] using iteratedDeriv_rpow_mul_hgSeries_mul hpq γ 1 m hb hγ hx

/-- **Scaled DLMF 16.3.2 for terminating hypergeometric sums** (without requiring `p ≤ q` or
non-resonant `b`): for any `c : ℝ`, `x > 0`, and non-resonant `γ + 1 - m`, differentiating
`t ↦ t^γ * ∑_{k≤d} c_k(a; b; c * t)` `m` times yields
`(γ - m + 1)_m * x^(γ - m) * ∑_{k≤d} c_k(γ + 1, a; γ + 1 - m, b; c * x)`. -/
theorem iteratedDeriv_rpow_mul_terminatingGeneralized_mul {p q : ℕ} (d : ℕ) (γ c : ℝ) (m : ℕ)
    (a : Fin p → ℝ) (b : Fin q → ℝ)
    (hγ : ∀ k : ℕ, (γ + 1 - m) + (k : ℝ) ≠ 0) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m
        (fun t : ℝ ↦ t ^ γ * Hypergeometric.terminatingGeneralized d a b (c * t)) x =
      (ascPochhammer ℝ m).eval (γ - m + 1) * x ^ (γ - m) *
        Hypergeometric.terminatingGeneralized d
          (Fin.cons (γ + 1) a) (Fin.cons (γ + 1 - m) b) (c * x) := by
  have hfun : (fun t : ℝ ↦ t ^ γ * Hypergeometric.terminatingGeneralized d a b (c * t)) =
      fun t ↦ ∑ k ∈ range (d + 1),
        (Hypergeometric.generalizedCoeff a b 1 k * c ^ k) * (t ^ γ * t ^ k) := by
    funext t
    rw [Hypergeometric.terminatingGeneralized_def, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [generalizedCoeff_eq_one_mul_pow, mul_pow]; ring
  rw [hfun]
  have hcd : ∀ k ∈ range (d + 1), ContDiffAt ℝ m
      (fun t : ℝ ↦ (Hypergeometric.generalizedCoeff a b 1 k * c ^ k) * (t ^ γ * t ^ k)) x :=
    fun k _ ↦ contDiffAt_const.mul
      ((Real.contDiffAt_rpow_const_of_ne hx.ne').mul (contDiffAt_id.pow k))
  rw [iteratedDeriv_fun_sum hcd, Hypergeometric.terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_rpow_mul_pow γ k m hx]
  have hpow : x ^ (γ + k - m) = x ^ (γ - m) * x ^ k := by
    rw [← Real.rpow_natCast x k, ← Real.rpow_add hx]; congr 1; ring
  rw [hpow]
  have hshift := generalizedCoeff_cons_shift γ m a b (c * x) k hγ
  rw [generalizedCoeff_eq_one_mul_pow a b (c * x) k, mul_pow] at hshift
  linear_combination x ^ (γ - m) * hshift

/-- **DLMF 16.3.2 for terminating hypergeometric sums** (without requiring `p ≤ q` or non-resonant
`b`): for `x > 0` and non-resonant `γ + 1 - m`, differentiating `t ↦ t^γ * ∑_{k≤d} c_k(a; b; t)`
`m` times yields `(γ - m + 1)_m * x^(γ - m) * ∑_{k≤d} c_k(γ + 1, a; γ + 1 - m, b; x)`. -/
theorem iteratedDeriv_rpow_mul_terminatingGeneralized {p q : ℕ} (d : ℕ) (γ : ℝ) (m : ℕ)
    (a : Fin p → ℝ) (b : Fin q → ℝ)
    (hγ : ∀ k : ℕ, (γ + 1 - m) + (k : ℝ) ≠ 0) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ γ * Hypergeometric.terminatingGeneralized d a b t) x =
      (ascPochhammer ℝ m).eval (γ - m + 1) * x ^ (γ - m) *
        Hypergeometric.terminatingGeneralized d
          (Fin.cons (γ + 1) a) (Fin.cons (γ + 1 - m) b) x := by
  simpa only [one_mul] using
    iteratedDeriv_rpow_mul_terminatingGeneralized_mul d γ 1 m a b hγ hx

end DLMF16_3_2

end Papers.arxiv_2211_04858

end
