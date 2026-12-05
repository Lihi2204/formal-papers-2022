module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kaminaga, "Perturbation of
   discriminant for one-dimensional discrete Schr\"odinger operator with sparse periodic
   potential", arXiv:2211.03326 (v1), https://arxiv.org/abs/2211.03326. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03326.Defs
public import Papers.arxiv_2211_03326.ChebyshevDiscriminant
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# First-Order Taylor Expansions and Derivatives of the Sparse Discriminant

Formalizes Section 4 of Kaminaga (`arXiv:2211.03326v1`): derivative identities for the sparse
Hill discriminant $\Delta_L(E)$, trigonometric derivative representation on $(-2, 2)$, exact
derivatives and first-order Taylor expansions at the Chebyshev roots $\alpha_j$, $\beta_k$ and at
the band edges $E = \pm 2$ (with counterexamples and sharp repairs for the literal formulas in
`lem:Taylor`), divisibility of $2L T_L(E/2) - E U_{L-1}(E/2)$ by $E^2 - 4$, the $L = 3$ witness,
and the amplitude formula $\Delta_L(\alpha_j)$.

## Main declarations

- `hasDerivAt_discriminant`, `deriv_discriminant_eq_poly`,
  `deriv_discriminant_eq_chebyshev_deriv`, `sq_sub_four_mul_deriv_discriminant`,
  `deriv_discriminant_eq_div`, `deriv_discriminant_two_cos`: analytic and Chebyshev derivative
  formulas (`eq: ChevDeri2`, `eq:limit2`).
- `polynomial_taylor_one_isBigO`: first-order polynomial Taylor remainder bound.
- `discriminant_alphaRoot`, `deriv_discriminant_alphaRoot`, `hasDerivAt_discriminant_alphaRoot`,
  `discriminant_taylor_alphaRoot`, `lem_taylor_alpha_literal_false`: exact expansion at
  $\alpha_j$ and counterexample to literal `eq:alpha`.
- `deriv_discriminant_betaRoot`, `hasDerivAt_discriminant_betaRoot`,
  `discriminant_taylor_betaRoot`, `lem_taylor_beta_literal_false`: exact expansion at $\beta_k$
  and counterexample to literal `eq:beta`.
- `deriv_discriminant_two`, `hasDerivAt_discriminant_two`, `discriminant_taylor_two`,
  `lem_taylor_two_literal_false`: exact expansion at $E = 2$ and counterexample to literal
  `eq:2` / `eq:der2`.
- `deriv_discriminant_neg_two`, `hasDerivAt_discriminant_neg_two`,
  `discriminant_taylor_neg_two`, `lem_taylor_neg_two_literal_false`,
  `lem_taylor_der_neg_two_literal_false`: exact expansion at $E = -2$ and counterexamples to
  literal `eq:-2` and `eq:der-2`.
- `sq_sub_four_dvd_chebyshev_combo`, `chebyshev_combo_three`: Section 4 divisibility remark and
  $L = 3$ example.

## Source correspondence

Corresponds to `SparsePeriodicPotentialArXiv.tex`
(`arXiv:2211.03326v1`), Section 4 (`lem:Taylor`, `eq: ChevDeri2`, `eq:limit2`, `eq:alpha`,
`eq:beta`, `eq:2`, `eq:-2`, `eq:der2`, `eq:der-2`, and Remarks, lines 552–620).
-/

public section

noncomputable section

open scoped Topology
open Polynomial Polynomial.Chebyshev Filter Asymptotics

namespace Papers.arxiv_2211_03326

/-! ### Polynomial Derivative, (`eq: ChevDeri2`), and (`eq:limit2`) -/

/-- Analytic derivative of `discriminant L v` equals polynomial evaluation of
`(discriminantPoly L v).derivative`. -/
theorem hasDerivAt_discriminant (L : ℕ) (v E : ℂ) :
    HasDerivAt (discriminant L v) ((discriminantPoly L v).derivative.eval E) E := by
  have heq : (fun x : ℂ ↦ (discriminantPoly L v).eval x) = discriminant L v := by
    ext x
    exact eval_discriminantPoly L v x
  simpa only [heq] using (discriminantPoly L v).hasDerivAt E

/-- Pointwise derivative identity `deriv (discriminant L v) E = (discriminantPoly L v)'.eval E`. -/
theorem deriv_discriminant_eq_poly (L : ℕ) (v E : ℂ) :
    deriv (discriminant L v) E = (discriminantPoly L v).derivative.eval E :=
  (hasDerivAt_discriminant L v E).deriv

private lemma hasDerivAt_discriminant_chebyshev {L : ℕ} (hL : 1 ≤ L) (v E : ℂ) :
    HasDerivAt (discriminant L v)
      ((L : ℂ) * (U ℂ ((L - 1 : ℕ) : ℤ)).eval (E / 2) -
        (v / 2) * (Polynomial.derivative (U ℂ ((L - 1 : ℕ) : ℤ))).eval (E / 2)) E := by
  have hhalf : HasDerivAt (fun x : ℂ ↦ x / 2) (1 / 2 : ℂ) E := by
    simpa using (hasDerivAt_id E).div_const (2 : ℂ)
  have hT := (((T ℂ (L : ℤ)).hasDerivAt (E / 2)).comp E hhalf).const_mul (2 : ℂ)
  have hU := (((U ℂ ((L - 1 : ℕ) : ℤ)).hasDerivAt (E / 2)).comp E hhalf).const_mul v
  have hsub := (hT.sub hU).congr_of_eventuallyEq (Eventually.of_forall fun x ↦
    discriminant_eq_chebyshev hL v x)
  convert hsub using 1
  rw [derivative_T_nat ℂ hL]
  simp only [eval_mul, eval_natCast]
  ring

/-- Chebyshev derivative decomposition $\Delta_L'(E) = L U_{L-1}(E/2) - \frac{v}{2} U_{L-1}'(E/2)$
for $L \ge 1$. -/
theorem deriv_discriminant_eq_chebyshev_deriv {L : ℕ} (hL : 1 ≤ L) (v E : ℂ) :
    deriv (discriminant L v) E =
      (L : ℂ) * (U ℂ ((L - 1 : ℕ) : ℤ)).eval (E / 2) -
        (v / 2) * (Polynomial.derivative (U ℂ ((L - 1 : ℕ) : ℤ))).eval (E / 2) :=
  (hasDerivAt_discriminant_chebyshev hL v E).deriv

/-- Cleared-denominator identity for (`eq: ChevDeri2`), valid at all $E \in \mathbb{C}$
(including $E = \pm 2$) when $L \ge 1$. -/
theorem sq_sub_four_mul_deriv_discriminant {L : ℕ} (hL : 1 ≤ L) (v E : ℂ) :
    (E ^ 2 - 4) * deriv (discriminant L v) E =
      (E ^ 2 - 4) * ((L : ℂ) * (U ℂ ((L - 1 : ℕ) : ℤ)).eval (E / 2)) -
        v * (2 * (L : ℂ) * (T ℂ (L : ℤ)).eval (E / 2) -
          E * (U ℂ ((L - 1 : ℕ) : ℤ)).eval (E / 2)) := by
  rw [deriv_discriminant_eq_chebyshev_deriv hL v E]
  have hU := congrArg (Polynomial.eval (E / 2)) (sq_sub_one_mul_derivative_U ℂ (L - 1))
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_add, eval_natCast] at hU
  rw [show L - 1 + 1 = L by omega,
    show ((L - 1 : ℕ) : ℂ) + 1 = (L : ℂ) by rw [Nat.cast_sub hL]; push_cast; ring] at hU
  linear_combination (norm := ring) (-2 * v) * hU

/-- Rational Chebyshev derivative formula (`eq: ChevDeri2`): for $L \ge 1$ and $E \ne \pm 2$,
$\Delta_L'(E) = L U_{L-1}(E/2) - v \frac{2L T_L(E/2) - E U_{L-1}(E/2)}{E^2 - 4}$. -/
theorem deriv_discriminant_eq_div {L : ℕ} (hL : 1 ≤ L) (v : ℂ) {E : ℂ}
    (hE2 : E ≠ 2) (hEm2 : E ≠ -2) :
    deriv (discriminant L v) E =
      (L : ℂ) * (U ℂ ((L - 1 : ℕ) : ℤ)).eval (E / 2) -
        v * (2 * (L : ℂ) * (T ℂ (L : ℤ)).eval (E / 2) -
            E * (U ℂ ((L - 1 : ℕ) : ℤ)).eval (E / 2)) /
          (E ^ 2 - 4) := by
  have hne : E ^ 2 - 4 ≠ 0 := by
    rw [show E ^ 2 - 4 = (E - 2) * (E + 2) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hE2) (add_eq_zero_iff_eq_neg.not.mpr hEm2)
  apply mul_left_cancel₀ hne
  rw [sq_sub_four_mul_deriv_discriminant hL v E, mul_sub (E ^ 2 - 4), mul_div_cancel₀ _ hne]

/-- Trigonometric derivative identity (`eq:limit2`): for $L \ge 1$ and $\sin\theta \ne 0$,
$\Delta_L'(2\cos\theta) = L\frac{\sin(L\theta)}{\sin\theta} + v\frac{L\sin\theta\cos(L\theta) -
\cos\theta\sin(L\theta)}{2\sin^3\theta}$. -/
theorem deriv_discriminant_two_cos {L : ℕ} (hL : 1 ≤ L) (v : ℂ) {θ : ℝ}
    (hθ : Real.sin θ ≠ 0) :
    deriv (discriminant L v) ((2 * Real.cos θ : ℝ) : ℂ) =
      (L : ℂ) * ((Real.sin ((L : ℝ) * θ) / Real.sin θ : ℝ) : ℂ) +
        v * ((L : ℂ) * (Real.sin θ : ℂ) * (Real.cos ((L : ℝ) * θ) : ℂ) -
            (Real.cos θ : ℂ) * (Real.sin ((L : ℝ) * θ) : ℂ)) /
          (2 * (Real.sin θ : ℂ) ^ 3) := by
  have hE2 : ((2 * Real.cos θ : ℝ) : ℂ) ≠ 2 := fun h ↦ hθ <| by
    have hr := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.re_ofNat] at hr
    have hsq := Real.cos_sq_add_sin_sq θ
    rw [show Real.cos θ = 1 by linarith, one_pow] at hsq
    exact sq_eq_zero_iff.mp (by linarith)
  have hEm2 : ((2 * Real.cos θ : ℝ) : ℂ) ≠ -2 := fun h ↦ hθ <| by
    have hr := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.re_ofNat] at hr
    have hsq := Real.cos_sq_add_sin_sq θ
    rw [show Real.cos θ = -1 by linarith] at hsq
    exact sq_eq_zero_iff.mp (by linarith)
  rw [deriv_discriminant_eq_div hL v hE2 hEm2]
  have hhalf : ((2 * Real.cos θ : ℝ) : ℂ) / 2 = (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  have hT : (T ℂ (L : ℤ)).eval (Real.cos θ : ℂ) = (Real.cos ((L : ℝ) * θ) : ℂ) := by
    rw [← complex_ofReal_eval_T, T_real_cos_eq]
  have hU : (U ℂ ((L - 1 : ℕ) : ℤ)).eval (Real.cos θ : ℂ) =
      ((Real.sin ((L : ℝ) * θ) / Real.sin θ : ℝ) : ℂ) := by
    rw [← complex_ofReal_eval_U, U_real_cos_eq_div _ hθ]
    have hLc : (((L - 1 : ℕ) : ℝ) + 1) * θ = (L : ℝ) * θ := by
      rw [Nat.cast_sub hL]; push_cast; ring
    rw [hLc]
  have htrig : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hden : ((2 * Real.cos θ : ℝ) : ℂ) ^ 2 - 4 = -4 * (Real.sin θ : ℂ) ^ 2 := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination 4 * htrig
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  rw [hhalf, hT, hU, hden, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hsinC]
  ring

/-! ### General Polynomial Taylor Remainder and Angle Helpers -/

/-- First-order Taylor remainder bound for any complex polynomial $P \in \mathbb{C}[X]$:
$P(E) - (P(a) + P'(a)(E - a)) = O((E - a)^2)$ as $E \to a$. -/
theorem polynomial_taylor_one_isBigO (P : ℂ[X]) (a : ℂ) :
    (fun E : ℂ ↦ P.eval E - (P.eval a + P.derivative.eval a * (E - a))) =O[𝓝 a]
      fun E ↦ (E - a) ^ 2 := by
  let Q : ℂ[X] := P - (C (P.eval a) + C (P.derivative.eval a) * (X - C a))
  have hQ_root : Q.IsRoot a := by simp [Q]
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQ_root
  have hQ_deriv : Q.derivative = R + (X - C a) * R.derivative := by
    rw [hR, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  have hR_root : R.IsRoot a := by
    have h1 : Q.derivative = P.derivative - C (P.derivative.eval a) := by
      simp [Q, derivative_sub, derivative_add, derivative_mul]
    have hev := congrArg (Polynomial.eval a) (hQ_deriv.symm.trans h1)
    simpa [Polynomial.IsRoot] using hev
  obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.mpr hR_root
  have hQ_eq : Q = (X - C a) ^ 2 * S := by rw [hR, hS]; ring
  have hev_eq : ∀ E : ℂ,
      P.eval E - (P.eval a + P.derivative.eval a * (E - a)) = (E - a) ^ 2 * S.eval E :=
    fun E ↦ by simpa [Q] using congrArg (Polynomial.eval E) hQ_eq
  have hbd : ∀ᶠ E in 𝓝 a, ‖S.eval E‖ ≤ ‖S.eval a‖ + 1 :=
    (S.continuous.norm.continuousAt.eventually (gt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  refine Asymptotics.IsBigO.of_bound (‖S.eval a‖ + 1) ?_
  filter_upwards [hbd] with E hE
  rw [hev_eq E, norm_mul, mul_comm ‖(E - a) ^ 2‖]
  exact mul_le_mul_of_nonneg_right hE (norm_nonneg _)

private lemma not_polynomial_taylor_one_isBigO_of_ne (P : ℂ[X]) (a c : ℂ)
    (hc : c ≠ P.derivative.eval a) :
    ¬ ((fun E : ℂ ↦ P.eval E - (P.eval a + c * (E - a))) =O[𝓝 a] fun E ↦ (E - a) ^ 2) := by
  intro hbig
  have hdiff : (fun E : ℂ ↦ (P.derivative.eval a - c) * (E - a)) =O[𝓝 a]
      fun E ↦ (E - a) ^ 2 := by
    convert hbig.sub (polynomial_taylor_one_isBigO P a) using 1
    ext E; ring
  rw [Asymptotics.isBigO_iff'] at hdiff
  obtain ⟨M, hM_pos, hM⟩ := hdiff
  rw [Metric.eventually_nhds_iff] at hM
  obtain ⟨r, hr_pos, hr⟩ := hM
  have hcd_pos : 0 < ‖P.derivative.eval a - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc.symm)
  let δ : ℝ := min (r / 2) (‖P.derivative.eval a - c‖ / (2 * M))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hcd_pos (by linarith))
  have hdist : dist (a + (δ : ℂ)) a < r := by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hbound := hr hdist
  rw [add_sub_cancel_left, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hδ_pos.le] at hbound
  have hle : ‖P.derivative.eval a - c‖ ≤ M * δ := by nlinarith [hδ_pos]
  have hMδ : M * δ ≤ ‖P.derivative.eval a - c‖ / 2 := calc
    M * δ ≤ M * (‖P.derivative.eval a - c‖ / (2 * M)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
    _ = ‖P.derivative.eval a - c‖ / 2 := by field_simp [hM_pos.ne']
  linarith

private lemma discriminant_taylor_of_eq {L : ℕ} (v a val d : ℂ)
    (hval : discriminant L v a = val) (hd : deriv (discriminant L v) a = d) :
    (fun E : ℂ ↦ discriminant L v E - (val + d * (E - a))) =O[𝓝 a] fun E ↦ (E - a) ^ 2 := by
  have hP := polynomial_taylor_one_isBigO (discriminantPoly L v) a
  have hval' : (discriminantPoly L v).eval a = val := by rw [eval_discriminantPoly, hval]
  have hd' : (discriminantPoly L v).derivative.eval a = d := by
    rw [← deriv_discriminant_eq_poly, hd]
  rw [hval', hd'] at hP
  have hfun : (fun E : ℂ ↦ discriminant L v E - (val + d * (E - a))) =
      fun E : ℂ ↦ (discriminantPoly L v).eval E - (val + d * (E - a)) := by
    ext E; rw [eval_discriminantPoly]
  rwa [hfun]

private lemma not_discriminant_taylor_of_ne {L : ℕ} (v a val c : ℂ)
    (hval : discriminant L v a = val) (hc : c ≠ deriv (discriminant L v) a) :
    ¬ ((fun E : ℂ ↦ discriminant L v E - (val + c * (E - a))) =O[𝓝 a]
      fun E ↦ (E - a) ^ 2) := by
  have hval' : (discriminantPoly L v).eval a = val := by rw [eval_discriminantPoly, hval]
  have hc' : c ≠ (discriminantPoly L v).derivative.eval a := by
    rwa [← deriv_discriminant_eq_poly]
  have hnot := not_polynomial_taylor_one_isBigO_of_ne (discriminantPoly L v) a c hc'
  rw [hval'] at hnot
  have hfun : (fun E : ℂ ↦ discriminant L v E - (val + c * (E - a))) =
      fun E : ℂ ↦ (discriminantPoly L v).eval E - (val + c * (E - a)) := by
    ext E; rw [eval_discriminantPoly]
  rwa [hfun]

private lemma natCast_sub_one {L : ℕ} (hL : 1 ≤ L) : ((L - 1 : ℕ) : ℂ) = (L : ℂ) - 1 := by
  rw [Nat.cast_sub hL]; push_cast; ring

private lemma sin_alpha_angle_pos {L j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) :
    0 < Real.sin ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hjL' : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hjL
  have hpos : 0 < (2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ)) := by
    have : 0 < 2 * (j : ℝ) - 1 := by linarith
    positivity
  have hlt : (2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi hpos hlt

private lemma L_mul_alpha_angle {L j : ℕ} (hj : 1 ≤ j) (hL : 1 ≤ L) :
    (L : ℝ) * ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) =
      ((j - 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub hj]; push_cast; field_simp [hL0]; ring

private lemma sin_L_mul_alpha_angle {L j : ℕ} (hj : 1 ≤ j) (hL : 1 ≤ L) :
    Real.sin ((L : ℝ) * ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ)))) = (-1 : ℝ) ^ (j - 1) := by
  rw [L_mul_alpha_angle hj hL, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

private lemma cos_L_mul_alpha_angle {L j : ℕ} (hj : 1 ≤ j) (hL : 1 ≤ L) :
    Real.cos ((L : ℝ) * ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ)))) = 0 := by
  rw [L_mul_alpha_angle hj hL, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

private lemma sin_beta_angle_pos {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) :
    0 < Real.sin ((k : ℝ) * Real.pi / (L : ℝ)) := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkL' : (k : ℝ) < (L : ℝ) := by exact_mod_cast hkL
  have hlt : (k : ℝ) * Real.pi / (L : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hL]; nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt

private lemma L_mul_beta_angle {L k : ℕ} (hL : 1 ≤ L) :
    (L : ℝ) * ((k : ℝ) * Real.pi / (L : ℝ)) = (k : ℝ) * Real.pi := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hL0]

/-! ### Exact Derivatives and Taylor Expansions at $\alpha_j$ (`lem:Taylor`, Remark L613–619) -/

/-- Exact value of $\Delta_L(\alpha_j)$ for $1 \le j \le L$ (`lem:Taylor`, Remark L613–619):
$\Delta_L(\alpha_j) = \frac{v(-1)^j}{\sin\theta_j}$. -/
theorem discriminant_alphaRoot {L j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) (v : ℂ) :
    discriminant L v (alphaRoot L j) =
      v * (-1 : ℂ) ^ j /
        (Real.sin ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) : ℂ) := by
  have hL : 1 ≤ L := by omega
  set θ := (2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))
  have hsin : Real.sin θ ≠ 0 := (sin_alpha_angle_pos hj hjL).ne'
  rw [discriminant_eq_chebyshev hL, T_complex_eval_half_alphaRoot hj hjL, mul_zero, zero_sub]
  have hU : (U ℂ ((L - 1 : ℕ) : ℤ)).eval ((alphaRoot L j : ℂ) / 2) =
      ((-1 : ℂ) ^ (j - 1)) / (Real.sin θ : ℂ) := by
    rw [alphaRoot_def, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show 2 * (Real.cos θ : ℂ) / 2 = (Real.cos θ : ℂ) by ring,
      ← complex_ofReal_eval_U, U_real_cos_eq_div _ hsin]
    rw [show (((L - 1 : ℕ) : ℝ) + 1) * θ = (L : ℝ) * θ by
        rw [Nat.cast_sub hL]; push_cast; ring,
      sin_L_mul_alpha_angle hj hL, Complex.ofReal_div]
    simp only [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  have hpow : -((-1 : ℂ) ^ (j - 1)) = (-1 : ℂ) ^ j := by
    conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    ring
  rw [hU]
  calc -(v * ((-1 : ℂ) ^ (j - 1) / (Real.sin θ : ℂ)))
      = v * (-((-1 : ℂ) ^ (j - 1))) / (Real.sin θ : ℂ) := by ring
    _ = v * (-1 : ℂ) ^ j / (Real.sin θ : ℂ) := by rw [hpow]

/-- Exact derivative at $\alpha_j$ for $1 \le j \le L$ (repaired `eq:alpha`):
$\Delta_L'(\alpha_j) = (-1)^{j-1}\frac{2L\sin^2\theta_j - v\cos\theta_j}{2\sin^3\theta_j}$. -/
theorem deriv_discriminant_alphaRoot {L j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) (v : ℂ) :
    deriv (discriminant L v) (alphaRoot L j) =
      (-1 : ℂ) ^ (j - 1) *
        ((2 * (L : ℂ) *
              (Real.sin ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) : ℂ) ^ 2 -
            v * (Real.cos ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) : ℂ)) /
          (2 * (Real.sin ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) : ℂ) ^ 3)) := by
  have hL : 1 ≤ L := by omega
  set θ := (2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))
  have hsin : Real.sin θ ≠ 0 := (sin_alpha_angle_pos hj hjL).ne'
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [show (alphaRoot L j : ℂ) = ((2 * Real.cos θ : ℝ) : ℂ) by rw [alphaRoot_def]]
  rw [deriv_discriminant_two_cos hL v hsin, sin_L_mul_alpha_angle hj hL,
    cos_L_mul_alpha_angle hj hL]
  simp only [Complex.ofReal_div, Complex.ofReal_zero, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]
  field_simp [hsinC]
  ring

/-- `HasDerivAt` formulation of `deriv_discriminant_alphaRoot`. -/
theorem hasDerivAt_discriminant_alphaRoot {L j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) (v : ℂ) :
    HasDerivAt (discriminant L v)
      ((-1 : ℂ) ^ (j - 1) *
        ((2 * (L : ℂ) *
              (Real.sin ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) : ℂ) ^ 2 -
            v * (Real.cos ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) : ℂ)) /
          (2 * (Real.sin ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) : ℂ) ^ 3)))
      (alphaRoot L j) := by
  have h := hasDerivAt_discriminant L v (alphaRoot L j)
  rwa [← deriv_discriminant_eq_poly, deriv_discriminant_alphaRoot hj hjL v] at h

/-- Repaired first-order Taylor expansion at $\alpha_j$ (`lem:Taylor`, `eq:alpha`) for
$1 \le j \le L$. -/
theorem discriminant_taylor_alphaRoot {L j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) (v : ℂ) :
    (fun E : ℂ ↦ discriminant L v E -
        (v * (-1 : ℂ) ^ j /
            (Real.sin ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) : ℂ) +
          (-1 : ℂ) ^ (j - 1) *
            ((2 * (L : ℂ) *
                  (Real.sin ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) : ℂ) ^ 2 -
                v * (Real.cos ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) : ℂ)) /
              (2 * (Real.sin ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) : ℂ) ^ 3)) *
            (E - (alphaRoot L j : ℂ)))) =O[𝓝 (alphaRoot L j : ℂ)]
      fun E ↦ (E - (alphaRoot L j : ℂ)) ^ 2 :=
  discriminant_taylor_of_eq v (alphaRoot L j) _ _
    (discriminant_alphaRoot hj hjL v) (deriv_discriminant_alphaRoot hj hjL v)

/-- Disproof of the literal `eq:alpha` formula in `lem:Taylor` at $L = 2, j = 2, v = 0$: omitting
$(-1)^{j - 1}$ flips the sign of the nonzero linear coefficient and invalidates the $O((E -
\alpha_2)^2)$ remainder bound. -/
theorem lem_taylor_alpha_literal_false :
    (2 * (2 : ℂ) * (Real.sin ((2 * (2 : ℝ) - 1) * Real.pi / (2 * (2 : ℝ))) : ℂ) ^ 2 -
        (0 : ℂ) * (Real.cos ((2 * (2 : ℝ) - 1) * Real.pi / (2 * (2 : ℝ))) : ℂ)) /
      (2 * (Real.sin ((2 * (2 : ℝ) - 1) * Real.pi / (2 * (2 : ℝ))) : ℂ) ^ 3) ≠
        deriv (discriminant 2 0) (alphaRoot 2 2) ∧
    ¬ ((fun E : ℂ ↦ discriminant 2 0 E -
        ((0 : ℂ) * (-1 : ℂ) ^ 2 /
            (Real.sin ((2 * (2 : ℝ) - 1) * Real.pi / (2 * (2 : ℝ))) : ℂ) +
          ((2 * (2 : ℂ) *
                (Real.sin ((2 * (2 : ℝ) - 1) * Real.pi / (2 * (2 : ℝ))) : ℂ) ^ 2 -
              (0 : ℂ) * (Real.cos ((2 * (2 : ℝ) - 1) * Real.pi / (2 * (2 : ℝ))) : ℂ)) /
            (2 * (Real.sin ((2 * (2 : ℝ) - 1) * Real.pi / (2 * (2 : ℝ))) : ℂ) ^ 3)) *
            (E - (alphaRoot 2 2 : ℂ)))) =O[𝓝 (alphaRoot 2 2 : ℂ)]
        fun E ↦ (E - (alphaRoot 2 2 : ℂ)) ^ 2) := by
  set θ := (2 * (2 : ℝ) - 1) * Real.pi / (2 * (2 : ℝ))
  have hsinC : (Real.sin θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_alpha_angle_pos (by omega : 1 ≤ 2) (by omega : 2 ≤ 2)).ne'
  have hne : (2 * (2 : ℂ) * (Real.sin θ : ℂ) ^ 2 - (0 : ℂ) * (Real.cos θ : ℂ)) /
      (2 * (Real.sin θ : ℂ) ^ 3) ≠ deriv (discriminant 2 0) (alphaRoot 2 2) := by
    rw [deriv_discriminant_alphaRoot (by omega : 1 ≤ 2) (by omega : 2 ≤ 2) 0]
    intro heq
    rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one, neg_one_mul] at heq
    have hq : (2 * (2 : ℂ) * (Real.sin θ : ℂ) ^ 2 - (0 : ℂ) * (Real.cos θ : ℂ)) /
        (2 * (Real.sin θ : ℂ) ^ 3) = 0 := by linear_combination heq / 2
    simp only [zero_mul, sub_zero, div_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero,
      ne_eq, not_false_eq_true, pow_eq_zero_iff, false_or, or_self] at hq
    exact hsinC hq
  exact ⟨hne, not_discriminant_taylor_of_ne 0 (alphaRoot 2 2) _ _
    (discriminant_alphaRoot (by omega : 1 ≤ 2) (by omega : 2 ≤ 2) 0) hne⟩

/-! ### Exact Derivatives and Taylor Expansions at $\beta_k$ (`lem:Taylor`) -/

/-- Exact derivative at $\beta_k$ for $1 \le k < L$ (repaired `eq:beta`):
$\Delta_L'(\beta_k) = \frac{v L (-1)^k}{2\sin^2\phi_k}$. -/
theorem deriv_discriminant_betaRoot {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) (v : ℂ) :
    deriv (discriminant L v) (betaRoot L k) =
      v * (L : ℂ) * (-1 : ℂ) ^ k /
        (2 * (Real.sin ((k : ℝ) * Real.pi / (L : ℝ)) : ℂ) ^ 2) := by
  have hL : 1 ≤ L := by omega
  set φ := (k : ℝ) * Real.pi / (L : ℝ)
  have hsin : Real.sin φ ≠ 0 := (sin_beta_angle_pos hk hkL).ne'
  have hsinC : (Real.sin φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [show (betaRoot L k : ℂ) = ((2 * Real.cos φ : ℝ) : ℂ) by rw [betaRoot_def]]
  rw [deriv_discriminant_two_cos hL v hsin, L_mul_beta_angle hL, Real.sin_nat_mul_pi,
    Real.cos_nat_mul_pi]
  simp only [zero_div, Complex.ofReal_zero, mul_zero, zero_add, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, sub_zero]
  field_simp [hsinC]

/-- `HasDerivAt` formulation of `deriv_discriminant_betaRoot`. -/
theorem hasDerivAt_discriminant_betaRoot {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) (v : ℂ) :
    HasDerivAt (discriminant L v)
      (v * (L : ℂ) * (-1 : ℂ) ^ k /
        (2 * (Real.sin ((k : ℝ) * Real.pi / (L : ℝ)) : ℂ) ^ 2))
      (betaRoot L k) := by
  have h := hasDerivAt_discriminant L v (betaRoot L k)
  rwa [← deriv_discriminant_eq_poly, deriv_discriminant_betaRoot hk hkL v] at h

/-- Repaired first-order Taylor expansion at $\beta_k$ (`lem:Taylor`, `eq:beta`) for
$1 \le k < L$. -/
theorem discriminant_taylor_betaRoot {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) (v : ℂ) :
    (fun E : ℂ ↦ discriminant L v E -
        (2 * (-1 : ℂ) ^ k +
          (v * (L : ℂ) * (-1 : ℂ) ^ k /
            (2 * (Real.sin ((k : ℝ) * Real.pi / (L : ℝ)) : ℂ) ^ 2)) *
            (E - (betaRoot L k : ℂ)))) =O[𝓝 (betaRoot L k : ℂ)]
      fun E ↦ (E - (betaRoot L k : ℂ)) ^ 2 :=
  discriminant_taylor_of_eq v (betaRoot L k) _ _
    (discriminant_betaRoot hk hkL v) (deriv_discriminant_betaRoot hk hkL v)

/-- Disproof of the literal `eq:beta` formula in `lem:Taylor` at $L = 2, k = 1, v = 1$: the
literal coefficient $-1/2$ differs from $\Delta_2'(0) = -1$ and fails the $O((E - \beta_1)^2)$
remainder bound. -/
theorem lem_taylor_beta_literal_false :
    (1 : ℂ) * (-1 : ℂ) ^ 1 / (2 * (Real.sin ((1 : ℝ) * Real.pi / (2 : ℝ)) : ℂ) ^ 3) ≠
        deriv (discriminant 2 1) (betaRoot 2 1) ∧
    ¬ ((fun E : ℂ ↦ discriminant 2 1 E -
        (2 * (-1 : ℂ) ^ 1 +
          ((1 : ℂ) * (-1 : ℂ) ^ 1 /
            (2 * (Real.sin ((1 : ℝ) * Real.pi / (2 : ℝ)) : ℂ) ^ 3)) *
            (E - (betaRoot 2 1 : ℂ)))) =O[𝓝 (betaRoot 2 1 : ℂ)]
        fun E ↦ (E - (betaRoot 2 1 : ℂ)) ^ 2) := by
  have hne : (1 : ℂ) * (-1 : ℂ) ^ 1 / (2 * (Real.sin ((1 : ℝ) * Real.pi / (2 : ℝ)) : ℂ) ^ 3) ≠
      deriv (discriminant 2 1) (betaRoot 2 1) := by
    rw [deriv_discriminant_betaRoot (by omega : 1 ≤ 1) (by omega : 1 < 2) 1,
      show Real.sin ((1 : ℝ) * Real.pi / (2 : ℝ)) = 1 by rw [one_mul, Real.sin_pi_div_two]]
    norm_num
  exact ⟨hne, not_discriminant_taylor_of_ne 1 (betaRoot 2 1) _ _
    (discriminant_betaRoot (by omega : 1 ≤ 1) (by omega : 1 < 2) 1) hne⟩

/-! ### Exact Derivatives and Taylor Expansions at $E = 2$ and $E = -2$ (`lem:Taylor`) -/

private lemma derivative_U_sub_one_eval_one {L : ℕ} (hL : 1 ≤ L) :
    (Polynomial.derivative (U ℂ ((L - 1 : ℕ) : ℤ))).eval 1 =
      (L : ℂ) * ((L : ℂ) ^ 2 - 1) / 3 := by
  have hdU := Polynomial.Chebyshev.derivative_U_eval_one (R := ℂ) ((L - 1 : ℕ) : ℤ)
  rw [eq_div_iff (by norm_num : (3 : ℂ) ≠ 0), mul_comm _ 3, hdU]
  push_cast [natCast_sub_one hL]; ring

/-- Exact derivative at the right band edge $E = 2$ for $L \ge 1$ (repaired `eq:der2`):
$\Delta_L'(2) = L^2 - \frac{v}{6} L (L^2 - 1)$. -/
theorem deriv_discriminant_two {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    deriv (discriminant L v) 2 = (L : ℂ) ^ 2 - (v / 6) * (L : ℂ) * ((L : ℂ) ^ 2 - 1) := by
  rw [deriv_discriminant_eq_chebyshev_deriv hL v 2, show (2 : ℂ) / 2 = 1 by norm_num, U_eval_one,
    derivative_U_sub_one_eval_one hL]
  push_cast [natCast_sub_one hL]; ring

/-- `HasDerivAt` formulation of `deriv_discriminant_two`. -/
theorem hasDerivAt_discriminant_two {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    HasDerivAt (discriminant L v) ((L : ℂ) ^ 2 - (v / 6) * (L : ℂ) * ((L : ℂ) ^ 2 - 1)) 2 := by
  have h := hasDerivAt_discriminant L v 2
  rwa [← deriv_discriminant_eq_poly, deriv_discriminant_two hL v] at h

/-- Repaired first-order Taylor expansion at $E = 2$ (`lem:Taylor`, `eq:2`) for $L \ge 1$. -/
theorem discriminant_taylor_two {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    (fun E : ℂ ↦ discriminant L v E -
        (2 - (L : ℂ) * v +
          ((L : ℂ) ^ 2 - (v / 6) * (L : ℂ) * ((L : ℂ) ^ 2 - 1)) * (E - 2))) =O[𝓝 (2 : ℂ)]
      fun E ↦ (E - 2) ^ 2 :=
  discriminant_taylor_of_eq v 2 _ _
    (discriminant_two_eq hL v) (deriv_discriminant_two hL v)

/-- Disproof of the literal `eq:2` and `eq:der2` formulas in `lem:Taylor` at $L = 2, v = 1$:
$2^2 - \frac{1}{4}\cdot 2 (2^2 - 1) = \frac{5}{2} \ne 3 = \Delta_2'(2)$, and the literal Taylor
error is not $O((E - 2)^2)$. -/
theorem lem_taylor_two_literal_false :
    ((2 : ℂ) ^ 2 - (1 / 4 : ℂ) * 2 * ((2 : ℂ) ^ 2 - 1)) ≠ deriv (discriminant 2 1) 2 ∧
    ¬ ((fun E : ℂ ↦ discriminant 2 1 E -
        (2 - (2 : ℂ) * 1 +
          ((2 : ℂ) ^ 2 - (1 / 4 : ℂ) * 2 * ((2 : ℂ) ^ 2 - 1)) * (E - 2))) =O[𝓝 (2 : ℂ)]
        fun E ↦ (E - 2) ^ 2) := by
  have hne : ((2 : ℂ) ^ 2 - (1 / 4 : ℂ) * 2 * ((2 : ℂ) ^ 2 - 1)) ≠
      deriv (discriminant 2 1) 2 := by
    rw [deriv_discriminant_two (by omega : 1 ≤ 2) 1]; norm_num
  exact ⟨hne, not_discriminant_taylor_of_ne 1 2 _ _
    (discriminant_two_eq (by omega : 1 ≤ 2) 1) hne⟩

private lemma derivative_U_eval_neg_one (n : ℕ) :
    (Polynomial.derivative (U ℂ (n : ℤ))).eval (-1) =
      (-1 : ℂ) ^ (n + 1) * (Polynomial.derivative (U ℂ (n : ℤ))).eval 1 := by
  have hcomp : (U ℂ (n : ℤ)).comp (-X) = C ((-1 : ℂ) ^ n) * U ℂ (n : ℤ) :=
    Polynomial.funext fun x ↦ by simp [eval_comp, eval_neg, eval_X, eval_mul, U_neg_eval n x]
  have hderiv := congrArg Polynomial.derivative hcomp
  rw [derivative_comp, derivative_neg, derivative_X, neg_one_mul, derivative_C_mul] at hderiv
  have hev := congrArg (Polynomial.eval (1 : ℂ)) hderiv
  simp only [eval_neg, eval_comp, eval_X, eval_mul, eval_C] at hev
  rw [pow_succ']
  linear_combination -hev

/-- Exact derivative at the left band edge $E = -2$ for $L \ge 1$ (repaired `eq:der-2`):
$\Delta_L'(-2) = (-1)^{L-1}\left(L^2 + \frac{v}{6} L (L^2 - 1)\right)$. -/
theorem deriv_discriminant_neg_two {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    deriv (discriminant L v) (-2) =
      (-1 : ℂ) ^ (L - 1) * ((L : ℂ) ^ 2 + (v / 6) * (L : ℂ) * ((L : ℂ) ^ 2 - 1)) := by
  rw [deriv_discriminant_eq_chebyshev_deriv hL v (-2), show (-2 : ℂ) / 2 = -1 by norm_num,
    U_eval_neg_one, Int.cast_negOnePow_natCast, derivative_U_eval_neg_one,
    derivative_U_sub_one_eval_one hL, pow_succ]
  push_cast [natCast_sub_one hL]; ring

/-- `HasDerivAt` formulation of `deriv_discriminant_neg_two`. -/
theorem hasDerivAt_discriminant_neg_two {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    HasDerivAt (discriminant L v)
      ((-1 : ℂ) ^ (L - 1) * ((L : ℂ) ^ 2 + (v / 6) * (L : ℂ) * ((L : ℂ) ^ 2 - 1))) (-2) := by
  have h := hasDerivAt_discriminant L v (-2)
  rwa [← deriv_discriminant_eq_poly, deriv_discriminant_neg_two hL v] at h

/-- Repaired first-order Taylor expansion at $E = -2$ (`lem:Taylor`, `eq:-2`) for $L \ge 1$. -/
theorem discriminant_taylor_neg_two {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    (fun E : ℂ ↦ discriminant L v E -
        ((-1 : ℂ) ^ L * (2 + (L : ℂ) * v) +
          (-1 : ℂ) ^ (L - 1) * ((L : ℂ) ^ 2 + (v / 6) * (L : ℂ) * ((L : ℂ) ^ 2 - 1)) *
            (E + 2))) =O[𝓝 (-2 : ℂ)]
      fun E ↦ (E + 2) ^ 2 := by
  convert discriminant_taylor_of_eq v (-2) _ _
    (discriminant_neg_two_eq hL v) (deriv_discriminant_neg_two hL v) using 1 <;>
    (ext E; ring)

/-- Disproof of the literal `eq:-2` formula in `lem:Taylor` at $L = 2, v = 0$: $(-1)^2 \cdot 2^2
= 4 \ne -4 = \Delta_2'(-2)$, and the literal Taylor error is not $O((E + 2)^2)$. -/
theorem lem_taylor_neg_two_literal_false :
    (-1 : ℂ) ^ 2 * (2 : ℂ) ^ 2 ≠ deriv (discriminant 2 0) (-2) ∧
    ¬ ((fun E : ℂ ↦ discriminant 2 0 E -
        ((-1 : ℂ) ^ 2 * (2 + (2 : ℂ) * 0) +
          (-1 : ℂ) ^ 2 * (2 : ℂ) ^ 2 * (E + 2))) =O[𝓝 (-2 : ℂ)]
        fun E ↦ (E + 2) ^ 2) := by
  have hne : (-1 : ℂ) ^ 2 * (2 : ℂ) ^ 2 ≠ deriv (discriminant 2 0) (-2) := by
    rw [deriv_discriminant_neg_two (by omega : 1 ≤ 2) 0]; norm_num
  refine ⟨hne, ?_⟩
  convert not_discriminant_taylor_of_ne 0 (-2) _ _
    (discriminant_neg_two_eq (by omega : 1 ≤ 2) 0) hne using 1
  convert Iff.rfl using 2 <;> (ext E; ring)

/-- Disproof of the literal `eq:der-2` formula at $L = 2, v = 1$:
$(-1)^2 \cdot 2^2 - (-1)^1 \cdot \frac{1}{4}\cdot 2 (2^2 - 1) = \frac{11}{2} \ne -5 =
\Delta_2'(-2)$. -/
theorem lem_taylor_der_neg_two_literal_false :
    (-1 : ℂ) ^ 2 * (2 : ℂ) ^ 2 - (-1 : ℂ) ^ 1 * (1 / 4 : ℂ) * 2 * ((2 : ℂ) ^ 2 - 1) ≠
      deriv (discriminant 2 1) (-2) := by
  rw [deriv_discriminant_neg_two (by omega : 1 ≤ 2) 1]; norm_num

/-! ### Section 4 Remarks (Divisibility by $X^2 - 4$ and $L = 3$ Example) -/

/-- Section 4 remark (lines 608–611): for $L \ge 1$, $(X^2 - 4)$ divides
$2L T_L(X/2) - X U_{L-1}(X/2)$ in $\mathbb{C}[X]$. -/
theorem sq_sub_four_dvd_chebyshev_combo {L : ℕ} (hL : 1 ≤ L) :
    (X ^ 2 - 4 : ℂ[X]) ∣
      (2 * (L : ℂ[X]) * (T ℂ (L : ℤ)).comp (C (1 / 2 : ℂ) * X) -
        X * (U ℂ ((L - 1 : ℕ) : ℤ)).comp (C (1 / 2 : ℂ) * X)) := by
  set P := (Polynomial.derivative (U ℂ ((L - 1 : ℕ) : ℤ))).comp (C (1 / 2 : ℂ) * X)
  refine ⟨C (1 / 2 : ℂ) * P, ?_⟩
  have hU := congrArg (fun p : ℂ[X] ↦ p.comp (C (1 / 2 : ℂ) * X))
    (sq_sub_one_mul_derivative_U ℂ (L - 1))
  simp only [mul_comp, sub_comp, pow_comp, X_comp, one_comp, add_comp, natCast_comp] at hU
  rw [show L - 1 + 1 = L by omega,
    show ((L - 1 : ℕ) : ℂ[X]) + 1 = (L : ℂ[X]) by rw [Nat.cast_sub hL]; push_cast; ring] at hU
  have h2 : (2 : ℂ[X]) * C (1 / 2 : ℂ) = 1 := by
    rw [← C_ofNat (2 : ℕ), ← map_mul]; norm_num
  have h4 : C (1 / 2 : ℂ) ^ 2 * 2 = C (1 / 2 : ℂ) := by
    rw [← map_pow, ← C_ofNat (2 : ℕ), ← map_mul]; congr 1; norm_num
  have hmul := congrArg (2 * ·) hU
  calc 2 * (L : ℂ[X]) * (T ℂ (L : ℤ)).comp (C (1 / 2 : ℂ) * X) -
        X * (U ℂ ((L - 1 : ℕ) : ℤ)).comp (C (1 / 2 : ℂ) * X)
      = 2 * ((L : ℂ[X]) * (T ℂ (L : ℤ)).comp (C (1 / 2 : ℂ) * X) -
          C (1 / 2 : ℂ) * X * (U ℂ ((L - 1 : ℕ) : ℤ)).comp (C (1 / 2 : ℂ) * X)) := by
          linear_combination (norm := ring)
            (X * (U ℂ ((L - 1 : ℕ) : ℤ)).comp (C (1 / 2 : ℂ) * X)) * h2
    _ = 2 * (((C (1 / 2 : ℂ) * X) ^ 2 - 1) * P) := hmul.symm
    _ = (X ^ 2 - 4) * (C (1 / 2 : ℂ) * P) := by
          linear_combination (norm := ring) (X ^ 2 * P) * h4 + (2 * P) * h2

/-- Section 4 remark $L = 3$ example (line 610):
$2 \cdot 3\,T_3(E/2) - E\,U_2(E/2) = 2 E (E^2 - 4)$. -/
theorem chebyshev_combo_three (E : ℂ) :
    2 * 3 * (T ℂ 3).eval (E / 2) - E * (U ℂ 2).eval (E / 2) = 2 * E * (E ^ 2 - 4) := by
  rw [(T_small_eq ℂ).2.2.2, (U_small_eq ℂ).2.2.1]
  simp only [eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one]
  ring

end Papers.arxiv_2211_03326
