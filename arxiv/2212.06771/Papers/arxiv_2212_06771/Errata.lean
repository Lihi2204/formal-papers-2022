module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski, "Two
   types of the second Hankel determinant for the class $\mathcal{U}$ and the general class
   $\mathcal{S}$", arXiv:2212.06771, https://arxiv.org/abs/2212.06771. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06771.Defs
public import Papers.arxiv_2212_06771.ClassURepresentation

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Sqrt

/-!
# Intermediate Proof Adjustments, Witnesses, and Sharp Identities for `arXiv:2212.06771v1`

This module formalizes three intermediate proof adjustments in the compiled source of
`arXiv:2212.06771v1`, together with explicit witnesses, counterexamples, and sharp identities
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In each case
the main theorem of `arXiv:2212.06771v1` remains valid and is proved via the adjusted intermediate
estimate.

## Main declarations

* `Papers.arxiv_2212_06771.classUSchwarz_oddKoebeFun` and
  `Papers.arxiv_2212_06771.erratum_thm2_hankel4_sign_counterexample`: exhibits via `oddKoebeFun`
  that the expansion of $H_2(4)(f)$ when $a_2 = 0$ has `- c₁⁴` rather than `+ c₁⁴`, paired with
  the exact identity `Papers.arxiv_2212_06771.secondHankelDet_four_eq_of_a2_zero`.
* `Papers.arxiv_2212_06771.thm2G2`, `Papers.arxiv_2212_06771.deriv_thm2G2`,
  `Papers.arxiv_2212_06771.iteratedDeriv_two_thm2G2`,
  `Papers.arxiv_2212_06771.iteratedDeriv_three_thm2G2`,
  `Papers.arxiv_2212_06771.erratum_thm2_g2_second_deriv_counterexample`,
  `Papers.arxiv_2212_06771.erratum_thm2_g2_third_deriv_counterexample`, and
  `Papers.arxiv_2212_06771.erratum_thm2_g2_deriv_bound_on_unit`: records the exact derivatives
  $g_2'(t)$, $g_2''(t)$, and $g_2'''(t)$, notes that $g_2''(0) = 34 / 72 > 0$ and
  $g_2'''(1) = 29$, and directly establishes $0 < g_2'(t) < 4$ throughout $[0, 1]$.
* `Papers.arxiv_2212_06771.thm3bPaperHStar`,
  `Papers.arxiv_2212_06771.erratum_thm3b_termwise_counterexample`, and
  `Papers.arxiv_2212_06771.erratum_thm3b_hStar_lt_claimed`: records the witness at
  $x = y = 1/2$ where $3 x^2 y^2 > \frac{3}{15}(1 - x^2)^2$ and proves $h_*(x) < 4.89$ for all
  $x \in [0, 1]$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2212.06771v1`):

* `main.tex:277` (proof of Theorem 2): `classUSchwarz_oddKoebeFun`,
  `erratum_thm2_hankel4_sign_counterexample`, `secondHankelDet_four_eq_of_a2_zero`.
* `main.tex:309` (proof of Theorem 2): `thm2G2`, `deriv_thm2G2`, `iteratedDeriv_two_thm2G2`,
  `iteratedDeriv_three_thm2G2`, `erratum_thm2_g2_second_deriv_counterexample`,
  `erratum_thm2_g2_third_deriv_counterexample`, `erratum_thm2_g2_deriv_bound_on_unit`.
* `main.tex:473-478` (proof of Theorem 3(b)): `thm3bPaperHStar`,
  `erratum_thm3b_termwise_counterexample`, `erratum_thm3b_hStar_lt_claimed`.

## Formalization notes

* At `main.tex:277` (`arXiv:2212.06771v1`, proof of Theorem 2), the expansion of $H_2(4)(f)$ for
  $a_2 = 0$ writes `+ c_1^4` instead of `- c_1^4`; `secondHankelDet_four_eq_of_a2_zero`
  establishes the exact sign, and the triangle-inequality estimate in Theorem 2 remains valid.
* At `main.tex:309` (`arXiv:2212.06771v1`, proof of Theorem 2), $g_2''(t)$ and $g_2'''(t)$ are
  differentiated with shifted exponents, whereas the exact derivatives give $g_2''(0) = 34/72 > 0$
  and $0 < g_2'(t) < 4$ throughout $[0, 1]$, directly confirming that $g_2$ is strictly
  increasing on $[0, 1]$.
* At `main.tex:473-478` (`arXiv:2212.06771v1`, proof of Theorem 3(b)), the constraint
  $y \le \frac{1}{\sqrt{3}}\sqrt{1 - x^2}$ yields $3 x^2 y^2 \le x^2(1 - x^2)$ rather than
  $\frac{3}{15}(1 - x^2)^2$ (which does not hold at $x = y = 1/2$), and the auxiliary function
  $h_*$ satisfies $h_*(x) < 4.89$ on $[0, 1]$ rather than attaining $4.8986977\ldots$;
  Theorem 3(b) holds with the sharper bound $4.81$.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2212_06771

/-! ### Note 1: Sign of $c_1^4$ in $H_2(4)(f)$ when $a_2 = 0$ -/

/-- On the open unit disc `Metric.ball (0 : ℂ) 1`, the canonical Schwarz function
`classUSchwarz oddKoebeFun` agrees pointwise with `id`. -/
theorem classUSchwarz_oddKoebeFun :
    Set.EqOn (classUSchwarz oddKoebeFun) id (Metric.ball 0 1) := by
  intro z _hz
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [classUSchwarz_zero isClassU_oddKoebeFun, id_eq]
  · have hdiv := div_eq_repr_classUSchwarz isClassU_oddKoebeFun hz0
    have ha2 : Complex.taylorCoeffZero oddKoebeFun 2 = 0 :=
      taylorCoeffZero_oddKoebeFun_even 1
    rw [oddKoebeFun_apply, ha2, zero_mul, sub_zero] at hdiv
    have hquot : z / (z / (1 - z ^ 2)) = 1 - z ^ 2 := by
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hz0]
    rw [hquot] at hdiv
    have hmul : z * classUSchwarz oddKoebeFun z = z * z := by
      linear_combination hdiv
    exact mul_left_cancel₀ hz0 hmul

private lemma taylorCoeffZero_id (k : ℕ) :
    Complex.taylorCoeffZero (id : ℂ → ℂ) k = if k = 1 then 1 else 0 := by
  rcases k with _ | _ | k
  · simp [Complex.taylorCoeffZero_zero]
  · simp [Complex.taylorCoeffZero_one]
  · have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := deriv_id'
    have hd2 : deriv (deriv (id : ℂ → ℂ)) = (0 : ℂ → ℂ) := by
      ext _; rw [hd]; exact deriv_const _ _
    rw [Complex.taylorCoeffZero_def, iteratedDeriv_succ', iteratedDeriv_succ', hd2,
      iteratedDeriv_const_zero, zero_div]
    simp

/-- Taylor coefficients of `classUSchwarz oddKoebeFun` at `0`: $c_1 = 1$ and $c_k = 0$ for
all $k \ne 1$. -/
theorem taylorCoeffZero_classUSchwarz_oddKoebeFun (k : ℕ) :
    Complex.taylorCoeffZero (classUSchwarz oddKoebeFun) k = if k = 1 then 1 else 0 := by
  have hev : classUSchwarz oddKoebeFun =ᶠ[𝓝 0] id :=
    classUSchwarz_oddKoebeFun.eventuallyEq_of_mem
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [Complex.taylorCoeffZero_def, hev.iteratedDeriv_eq k, ← Complex.taylorCoeffZero_def]
  exact taylorCoeffZero_id k

/-- Exact expansion of $H_2(4)(f)$ for $f \in \mathcal{U}$ with $a_2 = 0$:
$H_2(4)(f) = c_2 c_4 + 2 c_1 c_2^2 - c_3^2 - 2 c_1^2 c_3 - c_1^4$. -/
theorem secondHankelDet_four_eq_of_a2_zero {f : ℂ → ℂ} (hf : IsClassU f)
    (ha2 : Complex.taylorCoeffZero f 2 = 0) :
    secondHankelDet f 4 =
      let c := Complex.taylorCoeffZero (classUSchwarz f)
      c 2 * c 4 + 2 * c 1 * c 2 ^ 2 - c 3 ^ 2 - 2 * c 1 ^ 2 * c 3 - c 1 ^ 4 := by
  dsimp only
  rw [secondHankelDet_four, taylorCoeffZero_four_eq_of_isClassU hf,
    taylorCoeffZero_five_eq_of_isClassU hf, taylorCoeffZero_six_eq_of_isClassU hf, ha2]
  ring

/-- Witness showing that the expansion of $H_2(4)(f)$ when $a_2 = 0$ has `- c₁⁴` rather than
`+ c₁⁴`: for `oddKoebeFun`, $H_2(4) = -1$ whereas the `+ c₁⁴` expression evaluates to `+1`. -/
theorem erratum_thm2_hankel4_sign_counterexample :
    ∃ f : ℂ → ℂ, IsClassU f ∧ Complex.taylorCoeffZero f 2 = 0 ∧
      secondHankelDet f 4 ≠
        let c := Complex.taylorCoeffZero (classUSchwarz f)
        c 2 * c 4 + 2 * c 1 * c 2 ^ 2 - c 3 ^ 2 - 2 * c 1 ^ 2 * c 3 + c 1 ^ 4 := by
  refine ⟨oddKoebeFun, isClassU_oddKoebeFun, taylorCoeffZero_oddKoebeFun_even 1, ?_⟩
  dsimp only
  rw [secondHankelDet_four_oddKoebeFun.1,
    taylorCoeffZero_classUSchwarz_oddKoebeFun 1,
    taylorCoeffZero_classUSchwarz_oddKoebeFun 2,
    taylorCoeffZero_classUSchwarz_oddKoebeFun 3,
    taylorCoeffZero_classUSchwarz_oddKoebeFun 4]
  norm_num

/-! ### Note 2: Derivatives and bounds of $g_2(t)$ on $[0, 1]$ -/

/-- Auxiliary sextic polynomial $g_2(t) = (17 t^6 - 12 t^5 + 38 t^4 - 24 t^3 + 17 t^2 + 36 t) / 72$
appearing in the upper bound for $|H_2(4)(f)|$ on $\mathcal{U}$ with $a_2 = 0$. -/
noncomputable def thm2G2 (t : ℝ) : ℝ :=
  (17 * t ^ 6 - 12 * t ^ 5 + 38 * t ^ 4 - 24 * t ^ 3 + 17 * t ^ 2 + 36 * t) / 72

/-- Definitional formula for `thm2G2`. -/
theorem thm2G2_def :
    thm2G2 = fun t : ℝ ↦
      (17 * t ^ 6 - 12 * t ^ 5 + 38 * t ^ 4 - 24 * t ^ 3 + 17 * t ^ 2 + 36 * t) / 72 := by
  ext t; rw [thm2G2]

/-- Pointwise evaluation of `thm2G2`. -/
@[simp, grind =]
theorem thm2G2_apply (t : ℝ) :
    thm2G2 t =
      (17 * t ^ 6 - 12 * t ^ 5 + 38 * t ^ 4 - 24 * t ^ 3 + 17 * t ^ 2 + 36 * t) / 72 := by
  rw [thm2G2]

private lemma hasDerivAt_thm2G2 (t : ℝ) :
    HasDerivAt thm2G2
      ((102 * t ^ 5 - 60 * t ^ 4 + 152 * t ^ 3 - 72 * t ^ 2 + 34 * t + 36) / 72) t := by
  rw [thm2G2_def]
  have h6 := (hasDerivAt_pow 6 t).const_mul (17 : ℝ)
  have h5 := (hasDerivAt_pow 5 t).const_mul (12 : ℝ)
  have h4 := (hasDerivAt_pow 4 t).const_mul (38 : ℝ)
  have h3 := (hasDerivAt_pow 3 t).const_mul (24 : ℝ)
  have h2 := (hasDerivAt_pow 2 t).const_mul (17 : ℝ)
  have h1 := (hasDerivAt_id t).const_mul (36 : ℝ)
  have hnum := ((((h6.sub h5).add h4).sub h3).add h2).add h1
  exact (hnum.div_const 72).congr_deriv (by ring)

/-- Exact first derivative of `thm2G2`. -/
theorem deriv_thm2G2 (t : ℝ) :
    deriv thm2G2 t =
      (102 * t ^ 5 - 60 * t ^ 4 + 152 * t ^ 3 - 72 * t ^ 2 + 34 * t + 36) / 72 :=
  (hasDerivAt_thm2G2 t).deriv

private lemma hasDerivAt_deriv_thm2G2 (t : ℝ) :
    HasDerivAt (deriv thm2G2)
      ((510 * t ^ 4 - 240 * t ^ 3 + 456 * t ^ 2 - 144 * t + 34) / 72) t := by
  have heq : deriv thm2G2 = fun s : ℝ ↦
      (102 * s ^ 5 - 60 * s ^ 4 + 152 * s ^ 3 - 72 * s ^ 2 + 34 * s + 36) / 72 :=
    funext deriv_thm2G2
  rw [heq]
  have h5 := (hasDerivAt_pow 5 t).const_mul (102 : ℝ)
  have h4 := (hasDerivAt_pow 4 t).const_mul (60 : ℝ)
  have h3 := (hasDerivAt_pow 3 t).const_mul (152 : ℝ)
  have h2 := (hasDerivAt_pow 2 t).const_mul (72 : ℝ)
  have h1 := (hasDerivAt_id t).const_mul (34 : ℝ)
  have hnum := ((((h5.sub h4).add h3).sub h2).add h1).add_const 36
  exact (hnum.div_const 72).congr_deriv (by ring)

/-- Exact second derivative of `thm2G2`. -/
theorem iteratedDeriv_two_thm2G2 (t : ℝ) :
    iteratedDeriv 2 thm2G2 t =
      (510 * t ^ 4 - 240 * t ^ 3 + 456 * t ^ 2 - 144 * t + 34) / 72 := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  exact (hasDerivAt_deriv_thm2G2 t).deriv

private lemma hasDerivAt_iteratedDeriv_two_thm2G2 (t : ℝ) :
    HasDerivAt (iteratedDeriv 2 thm2G2)
      ((2040 * t ^ 3 - 720 * t ^ 2 + 912 * t - 144) / 72) t := by
  have heq : iteratedDeriv 2 thm2G2 = fun s : ℝ ↦
      (510 * s ^ 4 - 240 * s ^ 3 + 456 * s ^ 2 - 144 * s + 34) / 72 :=
    funext iteratedDeriv_two_thm2G2
  rw [heq]
  have h4 := (hasDerivAt_pow 4 t).const_mul (510 : ℝ)
  have h3 := (hasDerivAt_pow 3 t).const_mul (240 : ℝ)
  have h2 := (hasDerivAt_pow 2 t).const_mul (456 : ℝ)
  have h1 := (hasDerivAt_id t).const_mul (144 : ℝ)
  have hnum := (((h4.sub h3).add h2).sub h1).add_const 34
  exact (hnum.div_const 72).congr_deriv (by ring)

/-- Exact third derivative of `thm2G2`. -/
theorem iteratedDeriv_three_thm2G2 (t : ℝ) :
    iteratedDeriv 3 thm2G2 t = (2040 * t ^ 3 - 720 * t ^ 2 + 912 * t - 144) / 72 := by
  rw [iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_thm2G2 t).deriv

/-- Comparison for the second derivative of $g_2$ at $0$: the exact value is $34 / 72 > 0$,
rather than $-48 / 72$ (which would correspond to $g_2''(0) < 0$). -/
theorem erratum_thm2_g2_second_deriv_counterexample :
    0 < iteratedDeriv 2 thm2G2 0 ∧ iteratedDeriv 2 thm2G2 0 ≠ (-48 : ℝ) / 72 := by
  rw [iteratedDeriv_two_thm2G2]
  norm_num

/-- Comparison for the third derivative of $g_2$ at $t = 1$: the exact value is
$2088 / 72 = 29$, whereas the shifted-exponent formula evaluates to $960 / 72$. -/
theorem erratum_thm2_g2_third_deriv_counterexample :
    iteratedDeriv 3 thm2G2 1 ≠ (1020 * (1 : ℝ) ^ 2 - 288 * 1 + 228) / 72 := by
  rw [iteratedDeriv_three_thm2G2]
  norm_num

/-- Sharp bounds $0 < g_2'(t) < 4$ for all $t \in [0, 1]$, directly establishing monotonicity of
$g_2$ on $[0, 1]$ (with $g_2'(t) < 4$, in contrast to the value $39.028\ldots$). -/
theorem erratum_thm2_g2_deriv_bound_on_unit :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < deriv thm2G2 t ∧ deriv thm2G2 t < 4 := by
  intro t ht
  rw [deriv_thm2G2]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have h54 : t ^ 5 ≤ t ^ 4 := by nlinarith [pow_nonneg ht0 4]
  have h32 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  have h41 : t ^ 4 ≤ 1 := by nlinarith [sq_nonneg t]
  have h21 : t ^ 2 ≤ 1 := by nlinarith
  have hquad : 0 ≤ 92 * t ^ 2 - 72 * t + 34 := by
    have hid : 92 * t ^ 2 - 72 * t + 34 = 2 * (6 * t - 3) ^ 2 + 20 * t ^ 2 + 16 := by ring
    rw [hid]
    positivity
  have hpos_num :
      0 < 102 * t ^ 5 - 60 * t ^ 4 + 152 * t ^ 3 - 72 * t ^ 2 + 34 * t + 36 := by
    have h1 : 0 ≤ 102 * t ^ 5 := by positivity
    have h2 : 92 * t ^ 3 ≤ 152 * t ^ 3 - 60 * t ^ 4 := by
      have hid : 152 * t ^ 3 - 60 * t ^ 4 - 92 * t ^ 3 = 60 * t ^ 3 * (1 - t) := by ring
      have hnn : 0 ≤ 60 * t ^ 3 * (1 - t) := by positivity
      linarith
    have h3 : 0 ≤ t * (92 * t ^ 2 - 72 * t + 34) := mul_nonneg ht0 hquad
    linarith
  constructor <;> linarith

/-! ### Note 3: Termwise bound and $h_*(x)$ upper bound on $[0, 1]$ -/

/-- Auxiliary function $h_*(x)$ written in the source paper as an upper bound for $\psi_2$. -/
noncomputable def thm3bPaperHStar (x : ℝ) : ℝ :=
  (6 / Real.sqrt 7) * Real.sqrt (1 - x ^ 2) + (12 / Real.sqrt 15) * x * (1 - x ^ 2) +
    (3 / 15) * (1 - x ^ 2) ^ 2 +
    (6 / (3 * Real.sqrt 3)) * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) +
    (2 / Real.sqrt 3) * x ^ 4 * Real.sqrt (1 - x ^ 2) +
    (2 / Real.sqrt 5) * x ^ 3 * Real.sqrt (1 - x ^ 2) + x ^ 6 + (4 / 5) * (1 - x ^ 2) ^ 2

/-- Definitional formula for `thm3bPaperHStar`. -/
theorem thm3bPaperHStar_def :
    thm3bPaperHStar = fun x : ℝ ↦
      (6 / Real.sqrt 7) * Real.sqrt (1 - x ^ 2) + (12 / Real.sqrt 15) * x * (1 - x ^ 2) +
        (3 / 15) * (1 - x ^ 2) ^ 2 +
        (6 / (3 * Real.sqrt 3)) * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) +
        (2 / Real.sqrt 3) * x ^ 4 * Real.sqrt (1 - x ^ 2) +
        (2 / Real.sqrt 5) * x ^ 3 * Real.sqrt (1 - x ^ 2) + x ^ 6 + (4 / 5) * (1 - x ^ 2) ^ 2 := by
  ext x; rw [thm3bPaperHStar]

/-- Pointwise evaluation of `thm3bPaperHStar`. -/
@[simp, grind =]
theorem thm3bPaperHStar_apply (x : ℝ) :
    thm3bPaperHStar x =
      (6 / Real.sqrt 7) * Real.sqrt (1 - x ^ 2) + (12 / Real.sqrt 15) * x * (1 - x ^ 2) +
        (3 / 15) * (1 - x ^ 2) ^ 2 +
        (6 / (3 * Real.sqrt 3)) * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) +
        (2 / Real.sqrt 3) * x ^ 4 * Real.sqrt (1 - x ^ 2) +
        (2 / Real.sqrt 5) * x ^ 3 * Real.sqrt (1 - x ^ 2) + x ^ 6 + (4 / 5) * (1 - x ^ 2) ^ 2 := by
  rw [thm3bPaperHStar]

/-- Witness at $x = 1/2$, $y = 1/2$ showing that $3 x^2 y^2 \le \frac{3}{15}(1 - x^2)^2$ does
not hold throughout the stated domain $0 \le x \le 1$, $0 \le y \le \frac{1}{\sqrt{3}}\sqrt{1 -
  x^2}$. -/
theorem erratum_thm3b_termwise_counterexample :
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ Real.sqrt (1 - x ^ 2) / Real.sqrt 3 ∧
      (3 / 15 : ℝ) * (1 - x ^ 2) ^ 2 < 3 * x ^ 2 * y ^ 2 := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [le_div_iff₀ hsqrt3]
  have hsq : (1 / 2 * Real.sqrt 3) ^ 2 ≤ (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hle : |1 / 2 * Real.sqrt 3| ≤ |Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)| := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _)] at hle

private lemma div_sqrt_le_of_sq_le {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hq : 0 < q)
    (h : a ^ 2 ≤ b * q ^ 2) : a / Real.sqrt b ≤ q := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [div_le_iff₀ hsb]
  have hsq : a ^ 2 ≤ (q * Real.sqrt b) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb.le]
    linarith
  have habs : |a| ≤ |q * Real.sqrt b| := sq_le_sq.mp hsq
  rwa [abs_of_nonneg ha, abs_of_nonneg (mul_nonneg hq.le hsb.le)] at habs

private lemma sqrt_le_lin {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    Real.sqrt u ≤ (c ^ 2 + u) / (2 * c) := by
  rw [le_div_iff₀ (by positivity)]
  have hsq : 0 ≤ (Real.sqrt u - c) ^ 2 := sq_nonneg _
  nlinarith [Real.sq_sqrt hu]

private noncomputable def hStarPoly (c x : ℝ) : ℝ :=
  let s := (c ^ 2 + (1 - x ^ 2)) / (2 * c)
  (227 / 100) * s + (31 / 10) * x * (1 - x ^ 2) + (1 - x ^ 2) ^ 2 +
    (231 / 200) * (1 - x ^ 2) * s + (231 / 200) * x ^ 4 * s +
    (9 / 10) * x ^ 3 * s + x ^ 6

private lemma thm3bPaperHStar_le_hStarPoly {c x : ℝ} (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    thm3bPaperHStar x ≤ hStarPoly c x := by
  have hu : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hs_nn : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have hs_le : Real.sqrt (1 - x ^ 2) ≤ (c ^ 2 + (1 - x ^ 2)) / (2 * c) := sqrt_le_lin hc hu
  have hc7 : 6 / Real.sqrt 7 ≤ (227 / 100 : ℝ) :=
    div_sqrt_le_of_sq_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc15 : 12 / Real.sqrt 15 ≤ (31 / 10 : ℝ) :=
    div_sqrt_le_of_sq_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 : 2 / Real.sqrt 3 ≤ (231 / 200 : ℝ) :=
    div_sqrt_le_of_sq_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3' : 6 / (3 * Real.sqrt 3) ≤ (231 / 200 : ℝ) := by
    rw [show (6 : ℝ) / (3 * Real.sqrt 3) = 2 / Real.sqrt 3 by ring]
    exact hc3
  have hc5 : 2 / Real.sqrt 5 ≤ (9 / 10 : ℝ) :=
    div_sqrt_le_of_sq_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (6 / Real.sqrt 7) * Real.sqrt (1 - x ^ 2) ≤
      (227 / 100 : ℝ) * ((c ^ 2 + (1 - x ^ 2)) / (2 * c)) :=
    mul_le_mul hc7 hs_le hs_nn (by norm_num)
  have h2 : (12 / Real.sqrt 15) * x * (1 - x ^ 2) ≤ (31 / 10 : ℝ) * x * (1 - x ^ 2) := by
    linarith [mul_le_mul_of_nonneg_right hc15 (mul_nonneg hx0 hu)]
  have h3 : (6 / (3 * Real.sqrt 3)) * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) ≤
      (231 / 200 : ℝ) * (1 - x ^ 2) * ((c ^ 2 + (1 - x ^ 2)) / (2 * c)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hc3' hu) hs_le hs_nn (by positivity)
  have h4 : (2 / Real.sqrt 3) * x ^ 4 * Real.sqrt (1 - x ^ 2) ≤
      (231 / 200 : ℝ) * x ^ 4 * ((c ^ 2 + (1 - x ^ 2)) / (2 * c)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hc3 (pow_nonneg hx0 4)) hs_le hs_nn (by positivity)
  have h5 : (2 / Real.sqrt 5) * x ^ 3 * Real.sqrt (1 - x ^ 2) ≤
      (9 / 10 : ℝ) * x ^ 3 * ((c ^ 2 + (1 - x ^ 2)) / (2 * c)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hc5 (pow_nonneg hx0 3)) hs_le hs_nn (by positivity)
  rw [thm3bPaperHStar_apply]
  dsimp only [hStarPoly]
  linarith

private lemma poly_lt_of_bernstein (a b : ℝ) (P : ℝ → ℝ)
    (k₀ k₁ k₂ k₃ k₄ k₅ k₆ M : ℝ) (hab : a < b)
    (hid : ∀ x, (b - a) ^ 6 * P x =
      k₀ * (b - x) ^ 6 + 6 * k₁ * (b - x) ^ 5 * (x - a) +
      15 * k₂ * (b - x) ^ 4 * (x - a) ^ 2 + 20 * k₃ * (b - x) ^ 3 * (x - a) ^ 3 +
      15 * k₄ * (b - x) ^ 2 * (x - a) ^ 4 + 6 * k₅ * (b - x) * (x - a) ^ 5 +
      k₆ * (x - a) ^ 6)
    (hk₀ : k₀ < M) (hk₁ : k₁ < M) (hk₂ : k₂ < M) (hk₃ : k₃ < M)
    (hk₄ : k₄ < M) (hk₅ : k₅ < M) (hk₆ : k₆ < M)
    {x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) : P x < M := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hu : 0 ≤ b - x := sub_nonneg.mpr hxb
  have hv : 0 ≤ x - a := sub_nonneg.mpr hax
  have hdiff : (b - a) ^ 6 * (M - P x) =
      (M - k₀) * (b - x) ^ 6 + 6 * (M - k₁) * (b - x) ^ 5 * (x - a) +
      15 * (M - k₂) * (b - x) ^ 4 * (x - a) ^ 2 +
      20 * (M - k₃) * (b - x) ^ 3 * (x - a) ^ 3 +
      15 * (M - k₄) * (b - x) ^ 2 * (x - a) ^ 4 +
      6 * (M - k₅) * (b - x) * (x - a) ^ 5 + (M - k₆) * (x - a) ^ 6 := by
    linear_combination -hid x
  have hpos : 0 < (b - a) ^ 6 * (M - P x) := by
    rw [hdiff]
    have d0 : 0 < M - k₀ := sub_pos.mpr hk₀; have d1 : 0 < M - k₁ := sub_pos.mpr hk₁
    have d2 : 0 < M - k₂ := sub_pos.mpr hk₂; have d3 : 0 < M - k₃ := sub_pos.mpr hk₃
    have d4 : 0 < M - k₄ := sub_pos.mpr hk₄; have d5 : 0 < M - k₅ := sub_pos.mpr hk₅
    have d6 : 0 < M - k₆ := sub_pos.mpr hk₆
    rcases lt_or_eq_of_le hxb with hlt | rfl
    · have hbu : 0 < b - x := sub_pos.mpr hlt; positivity
    · positivity
  have hlt : 0 < M - P x := (mul_pos_iff_of_pos_left (pow_pos hba_pos 6)).mp hpos
  linarith

private lemma hStarPoly_lt_left {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    hStarPoly (24 / 25) x < 4.89 := by
  refine poly_lt_of_bernstein 0 (1 / 4) (hStarPoly (24 / 25))
    (212537 / 48000) (218737 / 48000) (67184711 / 14400000) (364945021 / 76800000)
    (147912833 / 30720000) (1789450223 / 368640000) (319171031 / 65536000) (4.89 : ℝ)
    (by norm_num) (fun y ↦ by dsimp only [hStarPoly]; ring)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hx0 hx1

private lemma hStarPoly_lt_mid {x : ℝ} (hx0 : 1 / 4 ≤ x) (hx1 : x ≤ 1 / 2) :
    hStarPoly (24 / 25) x < 4.89 := by
  refine poly_lt_of_bernstein (1 / 4) (1 / 2) (hStarPoly (24 / 25))
    (319171031 / 65536000) (7204895503 / 1474560000) (3597002603 / 737280000)
    (992934219 / 204800000) (4419803383 / 921600000) (435257311 / 92160000)
    (23715411 / 5120000) (4.89 : ℝ)
    (by norm_num) (fun y ↦ by dsimp only [hStarPoly]; ring)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hx0 hx1

private lemma hStarPoly_lt_right {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    hStarPoly (3 / 4) x < 4.89 := by
  refine poly_lt_of_bernstein (1 / 2) 1 (hStarPoly (3 / 4))
    (118949 / 25600) (1019351 / 230400) (4748551 / 1152000) (120241 / 32000)
    (967231 / 288000) (85321 / 28800) (839 / 320) (4.89 : ℝ)
    (by norm_num) (fun y ↦ by dsimp only [hStarPoly]; ring)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hx0 hx1

/-- Upper bound on $h_*$ over $[0, 1]$: `thm3bPaperHStar x < 4.89` for every $x \in [0, 1]$
(so $h_*$ stays strictly below the reported numerical value $4.8986977\ldots$). -/
theorem erratum_thm3b_hStar_lt_claimed :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, thm3bPaperHStar x < (4.89 : ℝ) := by
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  rcases le_total x (1 / 4) with hxa | hxa
  · exact (thm3bPaperHStar_le_hStarPoly (c := 24 / 25) (by norm_num) hx0 hx1).trans_lt
      (hStarPoly_lt_left hx0 hxa)
  · rcases le_total x (1 / 2) with hxb | hxb
    · exact (thm3bPaperHStar_le_hStarPoly (c := 24 / 25) (by norm_num) hx0 hx1).trans_lt
        (hStarPoly_lt_mid hxa hxb)
    · exact (thm3bPaperHStar_le_hStarPoly (c := 3 / 4) (by norm_num) hx0 hx1).trans_lt
        (hStarPoly_lt_right hxb hx1)

end Papers.arxiv_2212_06771
