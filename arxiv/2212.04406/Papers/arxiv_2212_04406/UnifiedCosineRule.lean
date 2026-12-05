module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. F. Du Plessis, Xerxes D. Arsiwalla, "A
   Cosine Rule-Based Discrete Sectional Curvature for Graphs", arXiv:2212.04406,
   https://arxiv.org/abs/2212.04406v1, DOI: https://doi.org/10.1093/comnet/cnad022. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.Trigonometry.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Unified Cosine Rule, Constant-Curvature Specializations, and Strict Triangles

Formalization of the unified cosine rule across spherical, Euclidean, and hyperbolic geometries
(Section 2.1.1, Eqs. (8)–(12) of `main.tex`), complex continuation,
$K \to 0$ Euclidean limits, Erratum 1 disproof of the plus-sign hyperbolic law of cosines, and
strict triangle triples `Papers.arxiv_2212_04406.IsStrictTriangle`.

## Main declarations

- `Papers.arxiv_2212_04406.masterResidual`, `Papers.arxiv_2212_04406.unifiedCosRuleResidual`,
  `Papers.arxiv_2212_04406.unifiedCosRuleResidual_spherical_eq_zero_iff`,
  `Papers.arxiv_2212_04406.unifiedCosRuleResidual_hyperbolic_eq_zero_iff`,
  `Papers.arxiv_2212_04406.unifiedCosRuleResidual_eq_complex`,
  `Papers.arxiv_2212_04406.complex_cosRule_at_imag_eq_hyperbolic_minus`,
  `Papers.arxiv_2212_04406.tendsto_unifiedCosRuleResidual_div_zero`,
  `Papers.arxiv_2212_04406.unifiedCosRuleResidual_pi_div_two`,
  `Papers.arxiv_2212_04406.tendsto_masterResidual_div_zero`: unified cosine rule, master residual,
  constant-curvature
  specializations, complex continuation, and `K → 0` Euclidean limits.
- `Papers.arxiv_2212_04406.erratum_hyperbolic_law_of_cosines_sign_false`: counterexample on
  `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))` refuting the plus-sign hyperbolic cosine rule.
- `Papers.arxiv_2212_04406.IsStrictTriangle`,
  `Papers.arxiv_2212_04406.IsStrictTriangle.comm_legs`,
  `Papers.arxiv_2212_04406.IsStrictTriangle.scale`,
  `Papers.arxiv_2212_04406.isStrictTriangle_iff_mem_Ioo`: strict triangle triples and
  scaling/symmetry API.

## Source correspondence

Read against `main.tex`:
- Section `\ref{sec:Riem}`, Eqs. (8)–(12): `unifiedCosRuleResidual`,
  `masterResidual`, specializations, and `K → 0` limits.

## Formalization Notes

1. **Hyperbolic law of cosines sign (Eq. (10), line 142)**: disproved on
   `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))` (`erratum_hyperbolic_law_of_cosines_sign_false`)
   and via complex continuation (`complex_cosRule_at_imag_eq_hyperbolic_minus`); repaired with minus
   sign in `unifiedCosRuleResidual`.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2212_04406

/-! ### Unified cosine rule and master right-triangle residual -/

section Residuals

/-- Residual of the right-triangle master equation across nonnegative (`cos`) and negative
(`cosh`) sectional curvature values `x`. -/
noncomputable def masterResidual (a b c x : ℝ) : ℝ :=
  if 0 ≤ x then
    Real.cos (c * Real.sqrt x) - Real.cos (a * Real.sqrt x) * Real.cos (b * Real.sqrt x)
  else
    Real.cosh (c * Real.sqrt (-x)) - Real.cosh (a * Real.sqrt (-x)) * Real.cosh (b * Real.sqrt (-x))

lemma masterResidual_def (a b c x : ℝ) :
    masterResidual a b c x =
      if 0 ≤ x then
        Real.cos (c * Real.sqrt x) - Real.cos (a * Real.sqrt x) * Real.cos (b * Real.sqrt x)
      else
        Real.cosh (c * Real.sqrt (-x)) -
          Real.cosh (a * Real.sqrt (-x)) * Real.cosh (b * Real.sqrt (-x)) := by rfl

theorem masterResidual_of_nonneg {a b c x : ℝ} (hx : 0 ≤ x) :
    masterResidual a b c x =
      Real.cos (c * Real.sqrt x) - Real.cos (a * Real.sqrt x) * Real.cos (b * Real.sqrt x) := by
  simp [masterResidual_def, hx]

theorem masterResidual_of_neg {a b c x : ℝ} (hx : x < 0) :
    masterResidual a b c x =
      Real.cosh (c * Real.sqrt (-x)) -
        Real.cosh (a * Real.sqrt (-x)) * Real.cosh (b * Real.sqrt (-x)) := by
  simp [masterResidual_def, not_le.mpr hx]

@[simp, grind =]
theorem masterResidual_zero (a b c : ℝ) : masterResidual a b c 0 = 0 := by simp [masterResidual_def]

theorem masterResidual_sq (a b c t : ℝ) :
    masterResidual a b c (t ^ 2) = Real.cos (c * t) - Real.cos (a * t) * Real.cos (b * t) := by
  rw [masterResidual_of_nonneg (sq_nonneg t), Real.sqrt_sq_eq_abs]
  rcases le_total 0 t with ht | ht <;> simp [abs_of_nonneg, abs_of_nonpos, ht]
theorem masterResidual_neg_sq (a b c t : ℝ) :
    masterResidual a b c (-(t ^ 2)) =
      Real.cosh (c * t) - Real.cosh (a * t) * Real.cosh (b * t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [masterResidual_of_neg (neg_lt_zero.mpr (sq_pos_of_ne_zero ht)), neg_neg,
      Real.sqrt_sq_eq_abs]
    rcases le_total 0 t with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]
theorem masterResidual_comm_legs (a b c x : ℝ) :
    masterResidual a b c x = masterResidual b a c x := by
  rw [masterResidual_def, masterResidual_def]; split_ifs <;> ring
/-- Scale invariance of `masterResidual` under positive length rescaling `s > 0` and
inverse-square curvature rescaling `x / s ^ 2`. -/
theorem masterResidual_scale (a b c x : ℝ) {s : ℝ} (hs : 0 < s) :
    masterResidual (s * a) (s * b) (s * c) (x / s ^ 2) = masterResidual a b c x := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hmul (r y : ℝ) : s * r * (y / s) = r * y := by field_simp [hs.ne']
  by_cases hx : 0 ≤ x
  · rw [masterResidual_of_nonneg (div_nonneg hx hs2.le), masterResidual_of_nonneg hx,
      Real.sqrt_div hx, Real.sqrt_sq hs.le, hmul, hmul, hmul]
  · have hxn : x < 0 := not_le.mp hx
    rw [masterResidual_of_neg (div_neg_of_neg_of_pos hxn hs2), masterResidual_of_neg hxn,
      ← neg_div, Real.sqrt_div (neg_pos.mpr hxn).le, Real.sqrt_sq hs.le, hmul, hmul, hmul]
/-- Continuity of `masterResidual a b c` on all of `ℝ`. -/
theorem continuous_masterResidual (a b c : ℝ) : Continuous (masterResidual a b c) := by
  rw [show masterResidual a b c = fun x : ℝ ↦
      if 0 ≤ x then
        Real.cos (c * Real.sqrt x) - Real.cos (a * Real.sqrt x) * Real.cos (b * Real.sqrt x)
      else
        Real.cosh (c * Real.sqrt (-x)) -
          Real.cosh (a * Real.sqrt (-x)) * Real.cosh (b * Real.sqrt (-x)) from
    funext (masterResidual_def a b c)]
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id fun x hx ↦ by
    change 0 = x at hx; simp [← hx]

/-- Residual of the general-angle unified law of cosines across spherical (`K ≥ 0`) and hyperbolic
(`K < 0`, with the minus sign on the `sinh` product) constant-curvature geometries. -/
noncomputable def unifiedCosRuleResidual (a b c γ K : ℝ) : ℝ :=
  if 0 ≤ K then
    Real.cos (c * Real.sqrt K) - (Real.cos (a * Real.sqrt K) * Real.cos (b * Real.sqrt K) +
      Real.sin (a * Real.sqrt K) * Real.sin (b * Real.sqrt K) * Real.cos γ)
  else
    Real.cosh (c * Real.sqrt (-K)) -
      (Real.cosh (a * Real.sqrt (-K)) * Real.cosh (b * Real.sqrt (-K)) -
        Real.sinh (a * Real.sqrt (-K)) * Real.sinh (b * Real.sqrt (-K)) * Real.cos γ)

lemma unifiedCosRuleResidual_def (a b c γ K : ℝ) :
    unifiedCosRuleResidual a b c γ K =
      if 0 ≤ K then
        Real.cos (c * Real.sqrt K) - (Real.cos (a * Real.sqrt K) * Real.cos (b * Real.sqrt K) +
          Real.sin (a * Real.sqrt K) * Real.sin (b * Real.sqrt K) * Real.cos γ)
      else
        Real.cosh (c * Real.sqrt (-K)) -
          (Real.cosh (a * Real.sqrt (-K)) * Real.cosh (b * Real.sqrt (-K)) -
            Real.sinh (a * Real.sqrt (-K)) * Real.sinh (b * Real.sqrt (-K)) * Real.cos γ) := by rfl

theorem unifiedCosRuleResidual_of_nonneg {a b c γ K : ℝ} (hK : 0 ≤ K) :
    unifiedCosRuleResidual a b c γ K =
      Real.cos (c * Real.sqrt K) - (Real.cos (a * Real.sqrt K) * Real.cos (b * Real.sqrt K) +
        Real.sin (a * Real.sqrt K) * Real.sin (b * Real.sqrt K) * Real.cos γ) := by
  simp [unifiedCosRuleResidual_def, hK]

theorem unifiedCosRuleResidual_of_neg {a b c γ K : ℝ} (hK : K < 0) :
    unifiedCosRuleResidual a b c γ K =
      Real.cosh (c * Real.sqrt (-K)) -
        (Real.cosh (a * Real.sqrt (-K)) * Real.cosh (b * Real.sqrt (-K)) -
          Real.sinh (a * Real.sqrt (-K)) * Real.sinh (b * Real.sqrt (-K)) * Real.cos γ) := by
  simp [unifiedCosRuleResidual_def, not_le.mpr hK]

@[simp, grind =]
theorem unifiedCosRuleResidual_zero (a b c γ : ℝ) : unifiedCosRuleResidual a b c γ 0 = 0 := by
  simp [unifiedCosRuleResidual_def]

theorem unifiedCosRuleResidual_pi_div_two (a b c K : ℝ) :
    unifiedCosRuleResidual a b c (Real.pi / 2) K = masterResidual a b c K := by
  rw [unifiedCosRuleResidual_def, masterResidual_def, Real.cos_pi_div_two]; split_ifs <;> ring

/-- Spherical specialization (`K = 1 / R ^ 2`, `R > 0`) of `unifiedCosRuleResidual`. -/
theorem unifiedCosRuleResidual_spherical_eq_zero_iff (a b c γ : ℝ) {R : ℝ} (hR : 0 < R) :
    unifiedCosRuleResidual a b c γ (1 / R ^ 2) = 0 ↔
      Real.cos (c / R) =
        Real.cos (a / R) * Real.cos (b / R) + Real.sin (a / R) * Real.sin (b / R) * Real.cos γ := by
  rw [unifiedCosRuleResidual_of_nonneg (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_sq hR.le, mul_one_div, mul_one_div, mul_one_div, sub_eq_zero]

/-- Hyperbolic specialization (`K = -(1 / k ^ 2)`, `k > 0`) with repaired minus sign. -/
theorem unifiedCosRuleResidual_hyperbolic_eq_zero_iff (a b c γ : ℝ) {k : ℝ} (hk : 0 < k) :
    unifiedCosRuleResidual a b c γ (-(1 / k ^ 2)) = 0 ↔
      Real.cosh (c / k) = Real.cosh (a / k) * Real.cosh (b / k) -
        Real.sinh (a / k) * Real.sinh (b / k) * Real.cos γ := by
  rw [unifiedCosRuleResidual_of_neg (neg_lt_zero.mpr (by positivity)), neg_neg,
    Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hk.le, mul_one_div, mul_one_div,
    mul_one_div, sub_eq_zero]
private lemma complex_cosRule_mul_I (a b c γ t : ℝ) :
    Complex.cos ((c : ℂ) * ((t : ℂ) * Complex.I)) -
        (Complex.cos ((a : ℂ) * ((t : ℂ) * Complex.I)) *
            Complex.cos ((b : ℂ) * ((t : ℂ) * Complex.I)) +
          Complex.sin ((a : ℂ) * ((t : ℂ) * Complex.I)) *
            Complex.sin ((b : ℂ) * ((t : ℂ) * Complex.I)) * Complex.cos (γ : ℂ)) =
      ((Real.cosh (c * t) - (Real.cosh (a * t) * Real.cosh (b * t) -
        Real.sinh (a * t) * Real.sinh (b * t) * Real.cos γ) : ℝ) : ℂ) := by
  have hmul (r : ℝ) : (r : ℂ) * ((t : ℂ) * Complex.I) = ((r * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hmul, hmul, hmul, Complex.cos_mul_I, Complex.cos_mul_I, Complex.cos_mul_I,
    Complex.sin_mul_I, Complex.sin_mul_I]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_cosh, Complex.ofReal_sinh,
    Complex.ofReal_cos]
  have hI : Complex.I * Complex.I = -1 := by simp
  linear_combination -Complex.sinh (↑a * ↑t) * Complex.sinh (↑b * ↑t) * Complex.cos ↑γ * hI

/-- Complex unified cosine rule agreement for any complex square root `z` of `K`. -/
theorem unifiedCosRuleResidual_eq_complex (a b c γ K : ℝ) (z : ℂ) (hz : z ^ 2 = (K : ℂ)) :
    (unifiedCosRuleResidual a b c γ K : ℂ) =
      Complex.cos ((c : ℂ) * z) -
        (Complex.cos ((a : ℂ) * z) * Complex.cos ((b : ℂ) * z) +
          Complex.sin ((a : ℂ) * z) * Complex.sin ((b : ℂ) * z) * Complex.cos (γ : ℂ)) := by
  by_cases hK : 0 ≤ K
  · have hsq : z ^ 2 = ((Real.sqrt K : ℝ) : ℂ) ^ 2 := by
      rw [hz, ← Complex.ofReal_pow, Real.sq_sqrt hK]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
    · rw [unifiedCosRuleResidual_of_nonneg hK]; push_cast; rfl
    · rw [unifiedCosRuleResidual_of_nonneg hK]; push_cast
      simp only [mul_neg, Complex.cos_neg, Complex.sin_neg]; ring
  · have hKn : K < 0 := not_le.mp hK
    have hsq : z ^ 2 = (((Real.sqrt (-K) : ℝ) : ℂ) * Complex.I) ^ 2 := by
      rw [hz, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (neg_pos.mpr hKn).le]
      push_cast; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
    · rw [unifiedCosRuleResidual_of_neg hKn, complex_cosRule_mul_I]
    · rw [unifiedCosRuleResidual_of_neg hKn, ← complex_cosRule_mul_I]
      simp only [mul_neg, Complex.cos_neg, Complex.sin_neg]; ring

/-- Analytic continuation along `z = (1 / k) * I` yields the hyperbolic cosine rule with minus. -/
theorem complex_cosRule_at_imag_eq_hyperbolic_minus (a b c γ k : ℝ) :
    (Complex.cos ((c : ℂ) * (((1 / k : ℝ) : ℂ) * Complex.I)) =
      Complex.cos ((a : ℂ) * (((1 / k : ℝ) : ℂ) * Complex.I)) *
        Complex.cos ((b : ℂ) * (((1 / k : ℝ) : ℂ) * Complex.I)) +
      Complex.sin ((a : ℂ) * (((1 / k : ℝ) : ℂ) * Complex.I)) *
        Complex.sin ((b : ℂ) * (((1 / k : ℝ) : ℂ) * Complex.I)) * Complex.cos (γ : ℂ)) ↔
      Real.cosh (c / k) = Real.cosh (a / k) * Real.cosh (b / k) -
        Real.sinh (a / k) * Real.sinh (b / k) * Real.cos γ := by
  rw [← sub_eq_zero, complex_cosRule_mul_I, ← Complex.ofReal_zero, Complex.ofReal_inj,
    sub_eq_zero, mul_one_div, mul_one_div, mul_one_div]
section HyperbolicErratum
open TauCeti.Hyperboloid

/-- Counterexample on the unit hyperbolic plane `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))`
showing that a plus sign before the `sinh` term in the hyperbolic law of cosines is false for a
noncollinear triple, whereas the minus-sign law holds. -/
theorem erratum_hyperbolic_law_of_cosines_sign_false :
    ∃ p q r : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)),
      IsNoncollinearTriple p q r ∧
      Real.cosh (hyperboloidDist q r) =
        Real.cosh (hyperboloidDist p q) * Real.cosh (hyperboloidDist p r) -
          Real.sinh (hyperboloidDist p q) * Real.sinh (hyperboloidDist p r) *
            Real.cos (hyperboloidAngle p q r) ∧
      Real.cosh (hyperboloidDist q r) ≠
        Real.cosh (hyperboloidDist p q) * Real.cosh (hyperboloidDist p r) +
          Real.sinh (hyperboloidDist p q) * Real.sinh (hyperboloidDist p r) *
            Real.cos (hyperboloidAngle p q r) := by
  let p : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)) := parametrization 0
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let q := parametrization v₁; let r := parametrization v₂
  have hnorm1 : ‖v₁‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [v₁]
  have hnorm2 : ‖v₂‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [v₂]; norm_num
  have hinner : ⟪v₁, v₂⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [v₁, v₂]
  have hqp : q ≠ p := fun h ↦ by
    have hv : v₁ = 0 := by simpa [p, q] using congrArg parametrization.symm h
    rw [hv] at hnorm1; norm_num at hnorm1
  have hrp : r ≠ p := fun h ↦ by
    have hv : v₂ = 0 := by simpa [p, r] using congrArg parametrization.symm h
    rw [hv] at hnorm2; norm_num at hnorm2
  have hc_pq : Real.cosh (hyperboloidDist p q) = Real.sqrt 2 := by
    rw [cosh_hyperboloidDist]; simp [p, q, TauCeti.lorentzForm_apply, hnorm1]; norm_num
  have hc_pr : Real.cosh (hyperboloidDist p r) = Real.sqrt 3 := by
    rw [cosh_hyperboloidDist]; simp [p, r, TauCeti.lorentzForm_apply, hnorm2]; norm_num
  have hc_qr : Real.cosh (hyperboloidDist q r) = Real.sqrt 2 * Real.sqrt 3 - 1 := by
    rw [cosh_hyperboloidDist]
    simp [q, r, TauCeti.lorentzForm_apply, hnorm1, hnorm2, hinner]; norm_num
  have hlaw := cosh_hyperboloidDist_eq_first_law_of_cosines p q r
  have hcos_sq : hyperboloidCosAngle p q r ^ 2 < 1 := by
    have hs_pq : Real.sinh (hyperboloidDist p q) ^ 2 = 1 := by
      rw [Real.sinh_sq, hc_pq, Real.sq_sqrt (by norm_num)]; norm_num
    have hs_pr : Real.sinh (hyperboloidDist p r) ^ 2 = 2 := by
      rw [Real.sinh_sq, hc_pr, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hyperboloidCosAngle_eq_cosh, hc_pq, hc_pr, hc_qr, div_pow, mul_pow, hs_pq, hs_pr]; norm_num
  have habs : |hyperboloidCosAngle p q r| < 1 := by
    nlinarith [sq_abs (hyperboloidCosAngle p q r), abs_nonneg (hyperboloidCosAngle p q r)]
  have hmem : hyperboloidCosAngle p q r ∈ Icc (-1 : ℝ) 1 :=
    ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2.le⟩
  refine ⟨p, q, r, (isNoncollinearTriple_iff_angle_mem_Ioo p q r).mpr ⟨hqp, hrp, ?_, ?_⟩, hlaw,
    fun hplus ↦ by
      have hprod : Real.cosh (hyperboloidDist p q) * Real.cosh (hyperboloidDist p r) =
          Real.sqrt 2 * Real.sqrt 3 := by rw [hc_pq, hc_pr]
      linarith [hlaw, hplus, hprod, hc_qr]⟩
  · rw [hyperboloidAngle_def, ← Real.arccos_one]
    exact Real.strictAntiOn_arccos hmem ⟨by norm_num, le_rfl⟩ (abs_lt.mp habs).2
  · rw [hyperboloidAngle_def, ← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ hmem (abs_lt.mp habs).1

end HyperbolicErratum

/-! #### Zero-curvature limits recovering the Euclidean law of cosines -/

private lemma tendsto_sin_mul_div_zero (a : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.sin (a * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds a) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) a 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (a * 0)).comp (0 : ℝ) ((hasDerivAt_id' 0).const_mul a)
  simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero
private lemma tendsto_sinh_mul_div_zero (a : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.sinh (a * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds a) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sinh (a * t)) a 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sinh (a * 0)).comp (0 : ℝ) ((hasDerivAt_id' 0).const_mul a)
  simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero
private lemma tendsto_one_sub_cos_mul_div_sq_zero (a : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 - Real.cos (a * t)) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (a ^ 2 / 2)) := by
  have hlim := ((tendsto_sin_mul_div_zero (a / 2)).pow 2).const_mul 2
  rw [show 2 * (a / 2) ^ 2 = a ^ 2 / 2 by ring] at hlim
  refine hlim.congr fun t ↦ ?_
  have hcos : Real.cos (a * t) = 1 - 2 * Real.sin ((a / 2) * t) ^ 2 := by
    simpa [show 2 * ((a / 2) * t) = a * t by ring] using Real.cos_two_mul_eq_one_sub ((a / 2) * t)
  rw [hcos, div_pow]; ring
private lemma tendsto_cosh_mul_sub_one_div_sq_zero (a : ℝ) :
    Tendsto (fun t : ℝ ↦ (Real.cosh (a * t) - 1) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (a ^ 2 / 2)) := by
  have hlim := ((tendsto_sinh_mul_div_zero (a / 2)).pow 2).const_mul 2
  rw [show 2 * (a / 2) ^ 2 = a ^ 2 / 2 by ring] at hlim
  refine hlim.congr fun t ↦ ?_
  have hcosh : Real.cosh (a * t) = 1 + 2 * Real.sinh ((a / 2) * t) ^ 2 := by
    have h1 := Real.cosh_two_mul ((a / 2) * t); have h2 := Real.cosh_sq' ((a / 2) * t)
    rw [show 2 * ((a / 2) * t) = a * t by ring] at h1; linarith
  rw [hcosh, div_pow]; ring
private lemma tendsto_cont_within_zero {f : ℝ → ℝ} {s : Set ℝ} (y : ℝ)
    (hf : Continuous f) (h0 : f 0 = y) : Tendsto f (nhdsWithin 0 s) (nhds y) :=
  h0 ▸ (hf.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_cos_mul_cos_div_sq (a b : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 - Real.cos (a * t) * Real.cos (b * t)) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds ((a ^ 2 + b ^ 2) / 2)) := by
  have h1 := tendsto_one_sub_cos_mul_div_sq_zero a
  have h := (h1.add (tendsto_one_sub_cos_mul_div_sq_zero b)).sub
    (h1.mul (tendsto_cont_within_zero (f := fun t : ℝ ↦ 1 - Real.cos (b * t)) 0
      (by fun_prop) (by simp)))
  rw [show a ^ 2 / 2 + b ^ 2 / 2 - a ^ 2 / 2 * 0 = (a ^ 2 + b ^ 2) / 2 by ring] at h
  exact h.congr fun t ↦ by ring
private lemma tendsto_cosh_mul_cosh_sub_one_div_sq (a b : ℝ) :
    Tendsto (fun t : ℝ ↦ (Real.cosh (a * t) * Real.cosh (b * t) - 1) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds ((a ^ 2 + b ^ 2) / 2)) := by
  have h1 := tendsto_cosh_mul_sub_one_div_sq_zero a
  have h := (h1.add (tendsto_cosh_mul_sub_one_div_sq_zero b)).add
    (h1.mul (tendsto_cont_within_zero (f := fun t : ℝ ↦ Real.cosh (b * t) - 1) 0
      (by fun_prop) (by simp)))
  rw [show a ^ 2 / 2 + b ^ 2 / 2 + a ^ 2 / 2 * 0 = (a ^ 2 + b ^ 2) / 2 by ring] at h
  exact h.congr fun t ↦ by ring

/-- Zero-curvature limit of `unifiedCosRuleResidual a b c γ K / K` as `K → 0` (`K ≠ 0`),
recovering the Euclidean law of cosines `a² + b² - 2 a b cos γ - c² = 0`. -/
theorem tendsto_unifiedCosRuleResidual_div_zero (a b c γ : ℝ) :
    Tendsto (fun K : ℝ ↦ unifiedCosRuleResidual a b c γ K / K)
      (nhdsWithin 0 {0}ᶜ) (nhds ((a ^ 2 + b ^ 2 - 2 * a * b * Real.cos γ - c ^ 2) / 2)) := by
  set L := (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos γ - c ^ 2) / 2
  have hIoi_t : Tendsto (fun t : ℝ ↦
      (Real.cos (c * t) - (Real.cos (a * t) * Real.cos (b * t) +
        Real.sin (a * t) * Real.sin (b * t) * Real.cos γ)) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds L) := by
    have h := ((tendsto_one_sub_cos_mul_cos_div_sq a b).sub
      (tendsto_one_sub_cos_mul_div_sq_zero c)).sub
      (((tendsto_sin_mul_div_zero a).mul (tendsto_sin_mul_div_zero b)).mul
        (tendsto_const_nhds (x := Real.cos γ)))
    rw [show (a ^ 2 + b ^ 2) / 2 - c ^ 2 / 2 - a * b * Real.cos γ = L by simp only [L]; ring] at h
    exact h.congr fun t ↦ by ring
  have hIio_t : Tendsto (fun t : ℝ ↦
      (Real.cosh (c * t) - (Real.cosh (a * t) * Real.cosh (b * t) -
        Real.sinh (a * t) * Real.sinh (b * t) * Real.cos γ)) / (-(t ^ 2)))
      (nhdsWithin 0 {0}ᶜ) (nhds L) := by
    have h := ((tendsto_cosh_mul_cosh_sub_one_div_sq a b).sub
      (tendsto_cosh_mul_sub_one_div_sq_zero c)).sub
      (((tendsto_sinh_mul_div_zero a).mul (tendsto_sinh_mul_div_zero b)).mul
        (tendsto_const_nhds (x := Real.cos γ)))
    rw [show (a ^ 2 + b ^ 2) / 2 - c ^ 2 / 2 - a * b * Real.cos γ = L by simp only [L]; ring] at h
    exact h.congr fun t ↦ by rw [div_neg]; ring
  have hright : Tendsto (fun K : ℝ ↦ unifiedCosRuleResidual a b c γ K / K)
      (nhdsWithin 0 (Ioi 0)) (nhds L) := by
    have hs : Tendsto Real.sqrt (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_cont_within_zero 0 Real.continuous_sqrt Real.sqrt_zero) ?_
      filter_upwards [self_mem_nhdsWithin] with K hK; exact (Real.sqrt_pos.mpr hK).ne'
    refine (hIoi_t.comp hs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    simp only [Function.comp_apply, Real.sq_sqrt hK.le, unifiedCosRuleResidual_of_nonneg hK.le]
  have hleft : Tendsto (fun K : ℝ ↦ unifiedCosRuleResidual a b c γ K / K)
      (nhdsWithin 0 (Iio 0)) (nhds L) := by
    have hs : Tendsto (fun K : ℝ ↦ Real.sqrt (-K)) (nhdsWithin 0 (Iio 0)) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_cont_within_zero 0 (by fun_prop) (by simp)) ?_
      filter_upwards [self_mem_nhdsWithin] with K hK; exact (Real.sqrt_pos.mpr (neg_pos.mpr hK)).ne'
    refine (hIio_t.comp hs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    simp only [Function.comp_apply, Real.sq_sqrt (neg_pos.mpr hK).le, neg_neg,
      unifiedCosRuleResidual_of_neg hK]
  have hunion : ({0}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := by
    ext x
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi, ne_iff_lt_or_gt]
  rw [hunion, nhdsWithin_union]; exact hleft.sup hright

/-- Zero-curvature limit of `masterResidual a b c K / K` as `K → 0` (`K ≠ 0`). -/
theorem tendsto_masterResidual_div_zero (a b c : ℝ) :
    Tendsto (fun K : ℝ ↦ masterResidual a b c K / K)
      (nhdsWithin 0 {0}ᶜ) (nhds ((a ^ 2 + b ^ 2 - c ^ 2) / 2)) := by
  simpa [unifiedCosRuleResidual_pi_div_two, Real.cos_pi_div_two] using
    tendsto_unifiedCosRuleResidual_div_zero a b c (Real.pi / 2)
end Residuals

/-! ### Strict triangle triples and auxiliary analytic lemmas -/
section StrictTriangles

/-- A triple `(a, b, c)` of real lengths forms a **strict triangle** if all side lengths are
strictly positive and all three strict triangle inequalities hold. -/
def IsStrictTriangle (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ c < a + b ∧ b < a + c ∧ a < b + c

lemma isStrictTriangle_def (a b c : ℝ) :
    IsStrictTriangle a b c =
      (0 < a ∧ 0 < b ∧ 0 < c ∧ c < a + b ∧ b < a + c ∧ a < b + c) := by rfl
@[grind =]
theorem isStrictTriangle_iff {a b c : ℝ} :
    IsStrictTriangle a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ c < a + b ∧ b < a + c ∧ a < b + c := by exact Iff.rfl
/-- Classical decidability of `IsStrictTriangle` inherited from order decidability on `ℝ`. -/
noncomputable instance instDecidableIsStrictTriangle (a b c : ℝ) :
    Decidable (IsStrictTriangle a b c) :=
  decidable_of_iff (0 < a ∧ 0 < b ∧ 0 < c ∧ c < a + b ∧ b < a + c ∧ a < b + c)
    isStrictTriangle_iff.symm
theorem IsStrictTriangle.comm_legs {a b c : ℝ} (h : IsStrictTriangle a b c) :
    IsStrictTriangle b a c := by
  rcases isStrictTriangle_iff.mp h with ⟨ha, hb, hc, h1, h2, h3⟩
  exact isStrictTriangle_iff.mpr ⟨hb, ha, hc, by linarith, h3, h2⟩
theorem isStrictTriangle_comm_legs {a b c : ℝ} :
    IsStrictTriangle a b c ↔ IsStrictTriangle b a c :=
  ⟨IsStrictTriangle.comm_legs, IsStrictTriangle.comm_legs⟩
theorem IsStrictTriangle.scale {a b c s : ℝ} (hs : 0 < s) (h : IsStrictTriangle a b c) :
    IsStrictTriangle (s * a) (s * b) (s * c) := by
  rcases isStrictTriangle_iff.mp h with ⟨ha, hb, hc, h1, h2, h3⟩
  exact isStrictTriangle_iff.mpr
    ⟨mul_pos hs ha, mul_pos hs hb, mul_pos hs hc, by nlinarith, by nlinarith, by nlinarith⟩
theorem isStrictTriangle_scale_iff {a b c s : ℝ} (hs : 0 < s) :
    IsStrictTriangle (s * a) (s * b) (s * c) ↔ IsStrictTriangle a b c :=
  ⟨fun h ↦ by simpa [inv_mul_cancel_left₀ hs.ne'] using h.scale (inv_pos.mpr hs),
    IsStrictTriangle.scale hs⟩
/-- Characterization of `IsStrictTriangle a b c` for fixed positive legs `a, b` as membership
`c ∈ (|a - b|, a + b)`. -/
theorem isStrictTriangle_iff_mem_Ioo {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsStrictTriangle a b c ↔ c ∈ Ioo |a - b| (a + b) := by
  rw [isStrictTriangle_iff]
  refine ⟨fun ⟨_, _, _, h1, h2, h3⟩ ↦ ⟨abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩, h1⟩,
    fun ⟨habs, hlt⟩ ↦ ?_⟩
  rcases abs_sub_lt_iff.mp habs with ⟨h1, h2⟩
  exact ⟨ha, hb, lt_of_le_of_lt (abs_nonneg _) habs, hlt, by linarith, by linarith⟩

end StrictTriangles


end Papers.arxiv_2212_04406

end
