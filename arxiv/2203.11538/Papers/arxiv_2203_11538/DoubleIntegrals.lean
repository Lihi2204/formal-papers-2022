module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Kanduc, "Isoparametric singularity
   extraction technique for 3D potential problems in BEM", arXiv:2203.11538,
   https://arxiv.org/abs/2203.11538, DOI: https://doi.org/10.1016/j.cma.2022.115271. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2203_11538.Defs
public import Papers.arxiv_2203_11538.InnerIntegrals

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Analytical Double Integral Formulae and Proposition 16 Repairs (Appendix A.2, Part 2a)

Formalization of Appendix A.2 (Part 2a) of Kanduč (`arXiv:2203.11538`,
`BEM3D_singExtraction.tex`, lines 2197–2233, 2328–2329): integration by parts for
`I_{-1,0}^{(1)}` together with counterexamples and sharp repairs for Proposition 16 (`prn:I_pqr`)
on rectangular domains, using standard Lean axioms.

## Main declarations

- `hasDerivAt_innerAntiderivNegOneZero_y`, `hasDerivAt_pow_mul_innerAntiderivNegOneZero_y`,
  `innerAntiderivNegOneZero_triShift`, `hasDerivAt_triLog`, `hasDerivAt_pow_mul_triLog`:
  Exact `y`-derivatives and integration-by-parts identities for `I_{-1,0}^{(1)}`.
- `prop16_p_neg_one_disproof`, `prop16_zeta_lt_neg_two_disproof`: Counterexamples to the
  literal statement of Proposition 16 for `p = -1` and `ζ₀ < -2`.
- `logCoeff`, `oddPoly`, `doubleAntiderivBase`, `hasDerivAt_doubleAntideriv`,
  `rectIntegral_eq_doubleAntideriv`, `mixed_partial_doubleAntideriv`: Sharp repair of
  Proposition 16 under `ζ₀ ≥ -1` and lower bound `min (p + 2) (-1)`.
-/

public section

namespace Papers.arxiv_2203_11538

/-! ### 1. Integration by Parts for `I_{-1,0}^{(1)}` -/

/-- Derivative of `t ↦ quadR2 Q x t` at `(x, y) ≠ (0, 0)` equals `(b x + 2 c y) / (2 R)`. -/
theorem hasDerivAt_quadR2_y {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    HasDerivAt (fun t ↦ quadR2 Q x t) ((Q.b * x + 2 * Q.c * y) / (2 * quadR2 Q x y)) y := by
  rw [show (fun t ↦ quadR2 Q x t) = fun t ↦ quadR2 (formSwap Q) t x from
    funext fun t ↦ (formSwap_quadR2 Q t x).symm]
  have h := hasDerivAt_quadR2 hQ.swap (x := y) (y := x) hxy.symm
  rw [formSwap_a, formSwap_b, formSwap_quadR2] at h
  convert h using 2
  ring

/-- Partial `y`-derivative of `I_{-1,0}^{(1)}` equals `1 / (√a y) - x / (y R)` for `y ≠ 0`. -/
theorem hasDerivAt_innerAntiderivNegOneZero_y {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {x y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t ↦ innerAntiderivNegOneZero Q x t)
      (1 / (Real.sqrt Q.a * y) - x / (y * quadR2 Q x y)) y := by
  have hnz : x ≠ 0 ∨ y ≠ 0 := Or.inr hy
  have hR : quadR2 Q x y ≠ 0 := hQ.quadR2_ne_zero hnz
  have hsqa_pos : 0 < Real.sqrt Q.a := Real.sqrt_pos.mpr hQ.a_pos
  have hsqa_ne : Real.sqrt Q.a ≠ 0 := hsqa_pos.ne'
  have hsqa : Real.sqrt Q.a ^ 2 = Q.a := Real.sq_sqrt hQ.a_pos.le
  set arg : ℝ := 2 * Real.sqrt Q.a * quadR2 Q x y + 2 * Q.a * x + Q.b * y
  have harg_ne : arg ≠ 0 := (two_sqrt_a_quadR2_add_pos hQ (Or.inl hy)).ne'
  have harg : HasDerivAt
      (fun t ↦ 2 * Real.sqrt Q.a * quadR2 Q x t + 2 * Q.a * x + Q.b * t)
      (2 * Real.sqrt Q.a * ((Q.b * x + 2 * Q.c * y) / (2 * quadR2 Q x y)) + Q.b) y := by
    have h1 := ((hasDerivAt_quadR2_y hQ hnz).const_mul (2 * Real.sqrt Q.a)).fun_add
      (hasDerivAt_const y (2 * Q.a * x))
    convert h1.fun_add ((hasDerivAt_id' y).const_mul Q.b) using 1
    ring
  have hmul := (harg.log harg_ne).const_mul (1 / Real.sqrt Q.a)
  rw [show (fun t ↦ innerAntiderivNegOneZero Q x t) =
    fun t ↦ (1 / Real.sqrt Q.a) *
      Real.log (2 * Real.sqrt Q.a * quadR2 Q x t + 2 * Q.a * x + Q.b * t) from
    funext fun t ↦ innerAntiderivNegOneZero_def Q x t]
  convert hmul using 1
  have hRsq : quadR2 Q x y ^ 2 = Q.a * x ^ 2 + Q.b * x * y + Q.c * y ^ 2 := by
    rw [hQ.quadR2_sq, TauCeti.BinaryQuadraticForm.eval_def]
  have hid : (Real.sqrt Q.a * (Q.b * x + 2 * Q.c * y) + Q.b * quadR2 Q x y) * y =
      (quadR2 Q x y - Real.sqrt Q.a * x) * arg := by
    simp only [arg]
    linear_combination
      -2 * Real.sqrt Q.a * hRsq + 2 * x * quadR2 Q x y * hsqa
  rw [show 2 * Real.sqrt Q.a * quadR2 Q x y + 2 * Q.a * x + Q.b * y = arg from rfl]
  rw [show 1 / Real.sqrt Q.a *
        ((2 * Real.sqrt Q.a * ((Q.b * x + 2 * Q.c * y) / (2 * quadR2 Q x y)) + Q.b) / arg) =
      ((Real.sqrt Q.a * (Q.b * x + 2 * Q.c * y) + Q.b * quadR2 Q x y) * y) /
        (Real.sqrt Q.a * quadR2 Q x y * y * arg) by field_simp [hR, hsqa_ne, harg_ne, hy]]
  rw [hid]
  field_simp [hR, hsqa_ne, harg_ne, hy]

private lemma innerAntiderivNegOneZero_y_diff {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {x y : ℝ} (hxy : y ≠ 0 ∨ 0 < x) :
    ∃ d : ℝ, HasDerivAt (fun t ↦ innerAntiderivNegOneZero Q x t) d y := by
  rcases hxy with hy | hx
  · exact ⟨_, hasDerivAt_innerAntiderivNegOneZero_y hQ hy⟩
  · have hnz : x ≠ 0 ∨ y ≠ 0 := Or.inl hx.ne'
    have harg_ne : 2 * Real.sqrt Q.a * quadR2 Q x y + 2 * Q.a * x + Q.b * y ≠ 0 :=
      (two_sqrt_a_quadR2_add_pos hQ (Or.inr hx)).ne'
    have harg : HasDerivAt
        (fun t ↦ 2 * Real.sqrt Q.a * quadR2 Q x t + 2 * Q.a * x + Q.b * t)
        (2 * Real.sqrt Q.a * ((Q.b * x + 2 * Q.c * y) / (2 * quadR2 Q x y)) + Q.b) y := by
      have h1 := ((hasDerivAt_quadR2_y hQ hnz).const_mul (2 * Real.sqrt Q.a)).fun_add
        (hasDerivAt_const y (2 * Q.a * x))
      convert h1.fun_add ((hasDerivAt_id' y).const_mul Q.b) using 1
      ring
    refine ⟨1 / Real.sqrt Q.a *
      ((2 * Real.sqrt Q.a * ((Q.b * x + 2 * Q.c * y) / (2 * quadR2 Q x y)) + Q.b) /
        (2 * Real.sqrt Q.a * quadR2 Q x y + 2 * Q.a * x + Q.b * y)), ?_⟩
    rw [show (fun t ↦ innerAntiderivNegOneZero Q x t) =
      fun t ↦ (1 / Real.sqrt Q.a) *
        Real.log (2 * Real.sqrt Q.a * quadR2 Q x t + 2 * Q.a * x + Q.b * t) from
      funext fun t ↦ innerAntiderivNegOneZero_def Q x t]
    exact (harg.log harg_ne).const_mul (1 / Real.sqrt Q.a)

/-- Equality between `outerAntideriv Q (-1)` and `outerAntiderivNegOne Q`. -/
lemma outerAntideriv_neg_one (Q : TauCeti.BinaryQuadraticForm ℝ) (r : ℕ) (x y : ℝ) :
    outerAntideriv Q (-1) r x y = outerAntiderivNegOne Q r x y := by
  rw [outerAntideriv_def, innerAntideriv_neg_one, outerAntiderivNegOne_def]

/-- `y`-derivative of `outerAntideriv Q (-1) r x` under `x ≠ 0 ∨ 0 < y`. -/
lemma hasDerivAt_outerAntideriv_neg_one {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) (r : ℕ) {x y : ℝ} (hxy : x ≠ 0 ∨ 0 < y) :
    HasDerivAt (fun t ↦ outerAntideriv Q (-1) r x t) (quadR2 Q x y ^ (-1 : ℤ) * y ^ r) y := by
  rw [show (fun t ↦ outerAntideriv Q (-1) r x t) = fun t ↦ outerAntiderivNegOne Q r x t from
    funext fun t ↦ outerAntideriv_neg_one Q r x t]
  exact hasDerivAt_outerAntiderivNegOne hQ r hxy

/-- Integration-by-parts `y`-antiderivative for `y^k * I_{-1,0}^{(1)}(x, y)`. -/
theorem hasDerivAt_pow_mul_innerAntiderivNegOneZero_y {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) (k : ℕ) {x y : ℝ} (h1 : y ≠ 0 ∨ 0 < x) (h2 : x ≠ 0 ∨ 0 < y) :
    HasDerivAt
      (fun t ↦ t ^ (k + 1) / ((k : ℝ) + 1) * innerAntiderivNegOneZero Q x t -
        t ^ (k + 1) / (Real.sqrt Q.a * ((k : ℝ) + 1) ^ 2) +
        (x / ((k : ℝ) + 1)) * outerAntideriv Q (-1) k x t)
      (y ^ k * innerAntiderivNegOneZero Q x y) y := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hsqa : Real.sqrt Q.a ≠ 0 := (Real.sqrt_pos.mpr hQ.a_pos).ne'
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) / ((k : ℝ) + 1)) (y ^ k) y := by
    convert (hasDerivAt_pow (k + 1) y).div_const ((k : ℝ) + 1) using 1
    push_cast
    field_simp [hk1]
  have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) / (Real.sqrt Q.a * ((k : ℝ) + 1) ^ 2))
      (y ^ k / (Real.sqrt Q.a * ((k : ℝ) + 1))) y := by
    convert (hasDerivAt_pow (k + 1) y).div_const (Real.sqrt Q.a * ((k : ℝ) + 1) ^ 2) using 1
    push_cast
    field_simp [hk1, hsqa]
  have hI2 := (hasDerivAt_outerAntideriv_neg_one hQ k h2).const_mul (x / ((k : ℝ) + 1))
  by_cases hy : y = 0
  · subst hy
    have hx : 0 < x := h1.resolve_left (by simp)
    obtain ⟨d, hd⟩ := innerAntiderivNegOneZero_y_diff hQ h1
    have hmul := hp.fun_mul hd
    have hR0 : quadR2 Q x 0 = Real.sqrt Q.a * x := by
      rw [quadR2_def, TauCeti.BinaryQuadraticForm.eval_def]
      simp [Real.sqrt_mul hQ.a_pos.le, Real.sqrt_sq hx.le]
    convert (hmul.fun_sub hp2).fun_add hI2 using 1
    rw [zpow_neg_one, hR0, zero_pow (Nat.succ_ne_zero k), zero_div, zero_mul, add_zero]
    have hxne : x ≠ 0 := hx.ne'
    field_simp [hk1, hsqa, hxne]
    ring
  · have hI1 := hasDerivAt_innerAntiderivNegOneZero_y hQ hy (x := x)
    have hR : quadR2 Q x y ≠ 0 := hQ.quadR2_ne_zero (Or.inr hy)
    convert ((hp.fun_mul hI1).fun_sub hp2).fun_add hI2 using 1
    rw [zpow_neg_one, pow_succ]
    field_simp [hk1, hsqa, hy, hR]
    ring

/-- Substitution identity `I_{-1,0}^{(1)}(Q, 1 - t, t) = I_{-1,0}^{(1)}(triShiftForm Q, 1, t)`. -/
lemma innerAntiderivNegOneZero_triShift (Q : TauCeti.BinaryQuadraticForm ℝ) (t : ℝ) :
    innerAntiderivNegOneZero Q (1 - t) t = innerAntiderivNegOneZero (triShiftForm Q) 1 t := by
  rw [innerAntiderivNegOneZero_def, innerAntiderivNegOneZero_def, triShiftForm_a, triShiftForm_b,
    triShiftForm_quadR2]
  congr 2
  ring

/-- `y`-derivative of `t ↦ innerAntiderivNegOneZero Q (1 - t) t` for `y ≠ 0`. -/
theorem hasDerivAt_triLog {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) {y : ℝ}
    (hy : y ≠ 0) :
    HasDerivAt (fun t ↦ innerAntiderivNegOneZero Q (1 - t) t)
      (1 / (Real.sqrt Q.a * y) - 1 / (y * quadR2 (triShiftForm Q) 1 y)) y := by
  rw [show (fun t ↦ innerAntiderivNegOneZero Q (1 - t) t) =
    fun t ↦ innerAntiderivNegOneZero (triShiftForm Q) 1 t from
    funext fun t ↦ innerAntiderivNegOneZero_triShift Q t]
  simpa [triShiftForm_a] using hasDerivAt_innerAntiderivNegOneZero_y hQ.triShift (x := 1) hy

/-- Integration-by-parts `y`-antiderivative for `y^k * I_{-1,0}^{(1)}(Q, 1 - y, y)` for all `y`. -/
theorem hasDerivAt_pow_mul_triLog {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (k : ℕ) (y : ℝ) :
    HasDerivAt
      (fun t ↦ t ^ (k + 1) / ((k : ℝ) + 1) * innerAntiderivNegOneZero Q (1 - t) t -
        t ^ (k + 1) / (Real.sqrt Q.a * ((k : ℝ) + 1) ^ 2) +
        (1 / ((k : ℝ) + 1)) * outerAntideriv (triShiftForm Q) (-1) k 1 t)
      (y ^ k * innerAntiderivNegOneZero Q (1 - y) y) y := by
  rw [show (fun t ↦ t ^ (k + 1) / ((k : ℝ) + 1) * innerAntiderivNegOneZero Q (1 - t) t -
        t ^ (k + 1) / (Real.sqrt Q.a * ((k : ℝ) + 1) ^ 2) +
        (1 / ((k : ℝ) + 1)) * outerAntideriv (triShiftForm Q) (-1) k 1 t) =
    fun t ↦ t ^ (k + 1) / ((k : ℝ) + 1) * innerAntiderivNegOneZero (triShiftForm Q) 1 t -
      t ^ (k + 1) / (Real.sqrt (triShiftForm Q).a * ((k : ℝ) + 1) ^ 2) +
      ((1 : ℝ) / ((k : ℝ) + 1)) * outerAntideriv (triShiftForm Q) (-1) k 1 t from by
    ext t
    rw [innerAntiderivNegOneZero_triShift, triShiftForm_a]]
  rw [innerAntiderivNegOneZero_triShift]
  exact hasDerivAt_pow_mul_innerAntiderivNegOneZero_y hQ.triShift k
    (Or.inr zero_lt_one) (Or.inl one_ne_zero)

/-! ### 2. Proposition 16: Counterexamples and Sharp Repair -/

private lemma eq_of_hasDerivAt_Ioo {a b y expr' target' : ℝ} {F expr target : ℝ → ℝ}
    (hy : y ∈ Set.Ioo a b)
    (hF1 : ∀ t ∈ Set.Ioo a b, HasDerivAt F (expr t) t)
    (hF2 : ∀ t ∈ Set.Ioo a b, HasDerivAt F (target t) t)
    (h1 : HasDerivAt expr expr' y) (h2 : HasDerivAt target target' y) :
    expr' = target' := by
  have heq : Set.EqOn expr target (Set.Ioo a b) :=
    fun t ht ↦ (hF1 t ht).unique (hF2 t ht)
  have hev : target =ᶠ[nhds y] expr :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) fun _ ht ↦ (heq ht).symm
  exact ((h2.congr_of_eventuallyEq hev.symm).unique h1).symm

lemma stdForm_isPosDef :
    IsPosDefForm (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ) := by
  rw [isPosDefForm_iff, TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  norm_num

private lemma stdForm_quadR2 (x y : ℝ) :
    quadR2 (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ) x y = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [quadR2_def, TauCeti.BinaryQuadraticForm.eval_def]
  congr 1
  ring

private lemma stdForm_quadR2_34 :
    quadR2 (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ) 3 4 = 5 := by
  rw [stdForm_quadR2, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma stdForm_quadR2_43 :
    quadR2 (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ) 4 3 = 5 := by
  rw [stdForm_quadR2, show (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Counterexample to literal Proposition 16 at `p = -1, q = 0, r = 0`: the literal index
range `p + 2 ≤ pHat ≤ -1` is empty, leaving only `c₀ y I_{-1,0}^{(1)} + g(x) + h(y)`, which
cannot differentiate to `R^{-1}` on `(0, ∞)²`. -/
theorem prop16_p_neg_one_disproof :
    let Q : TauCeti.BinaryQuadraticForm ℝ := ⟨1, 0, 1⟩
    IsPosDefForm Q ∧
      ¬ ∃ (c₀ : ℝ) (g : ℝ → ℝ), ∀ x > 0, ∀ y > 0,
        HasDerivAt (fun t ↦ c₀ * t * quadR2 Q x t ^ (-1 : ℤ) + g x)
          (quadR2 Q x y ^ (-1 : ℤ)) y := by
  refine ⟨stdForm_isPosDef, ?_⟩
  rintro ⟨c₀, g, h⟩
  have hd : ∀ x > 0, ∀ y > 0,
      c₀ * (quadR2 ⟨1, 0, 1⟩ x y ^ (-1 : ℤ) - y ^ 2 * quadR2 ⟨1, 0, 1⟩ x y ^ (-3 : ℤ)) =
        quadR2 ⟨1, 0, 1⟩ x y ^ (-1 : ℤ) := by
    intro x hx y hy
    have hR : quadR2 ⟨1, 0, 1⟩ x y ≠ 0 := stdForm_isPosDef.quadR2_ne_zero (Or.inl hx.ne')
    have hy_deriv : HasDerivAt (fun t ↦ quadR2 ⟨1, 0, 1⟩ x t)
        (y / quadR2 ⟨1, 0, 1⟩ x y) y := by
      have hq := hasDerivAt_quadR2_y stdForm_isPosDef (x := x) (y := y) (Or.inl hx.ne')
      convert hq using 1
      ring
    have hz : HasDerivAt (fun t ↦ quadR2 ⟨1, 0, 1⟩ x t ^ (-1 : ℤ))
        (-y * quadR2 ⟨1, 0, 1⟩ x y ^ (-3 : ℤ)) y := by
      have hzp := (hasDerivAt_zpow (-1 : ℤ) _ (Or.inl hR)).comp y hy_deriv
      change HasDerivAt (fun t ↦ quadR2 ⟨1, 0, 1⟩ x t ^ (-1 : ℤ)) _ y at hzp
      convert hzp using 1
      have hsub : quadR2 ⟨1, 0, 1⟩ x y ^ ((-1 : ℤ) - 1) / quadR2 ⟨1, 0, 1⟩ x y =
          quadR2 ⟨1, 0, 1⟩ x y ^ (-3 : ℤ) := by
        rw [div_eq_mul_inv, ← zpow_sub_one₀ hR (-1 - 1),
          show ((-1 : ℤ) - 1 - 1 : ℤ) = -3 by decide]
      rw [← hsub]
      ring
    have hlhs : HasDerivAt (fun t ↦ c₀ * t * quadR2 ⟨1, 0, 1⟩ x t ^ (-1 : ℤ) + g x)
        (c₀ * (quadR2 ⟨1, 0, 1⟩ x y ^ (-1 : ℤ) - y ^ 2 * quadR2 ⟨1, 0, 1⟩ x y ^ (-3 : ℤ)))
        y := by
      have h1 := ((hasDerivAt_id' y).const_mul c₀).fun_mul hz
      convert h1.fun_add (hasDerivAt_const y (g x)) using 1
      ring
    exact hlhs.unique (h x hx y hy)
  have h1 := hd 3 (by norm_num) 4 (by norm_num)
  have h2 := hd 4 (by norm_num) 3 (by norm_num)
  rw [stdForm_quadR2_34] at h1
  rw [stdForm_quadR2_43] at h2
  norm_num at h1 h2
  linarith

/-- Mixed-partial `I_{-1,0}^{(1)} + g(x) + h(y)` form of `prop16_p_neg_one_disproof`. -/
theorem prop16_p_neg_one_mixed_partial_disproof :
    let Q : TauCeti.BinaryQuadraticForm ℝ := ⟨1, 0, 1⟩
    ¬ ∃ (c₀ : ℝ) (g h : ℝ → ℝ) (G : ℝ → ℝ → ℝ),
      ∀ x > 0, ∀ y > 0,
        HasDerivAt (fun s ↦ c₀ * y * innerAntiderivNegOneZero Q s y + g s + h y) (G x y) x ∧
          HasDerivAt (fun t ↦ G x t) (quadR2 Q x y ^ (-1 : ℤ)) y := by
  intro Q
  rintro ⟨c₀, g, h, G, hFG⟩
  refine prop16_p_neg_one_disproof.2 ⟨c₀, deriv g, fun x hx y hy ↦ ?_⟩
  have hEq : ∀ t > 0, G x t = c₀ * t * quadR2 ⟨1, 0, 1⟩ x t ^ (-1 : ℤ) + deriv g x := by
    intro t ht
    have hxI := ((hasDerivAt_innerAntiderivNegOneZero stdForm_isPosDef
      (Or.inl ht.ne')).const_mul (c₀ * t)).fun_add (hasDerivAt_const x (h t))
    have hF1 := (hFG x hx t ht).1
    have hdg : HasDerivAt g (G x t - c₀ * t * quadR2 ⟨1, 0, 1⟩ x t ^ (-1 : ℤ)) x := by
      convert hF1.fun_sub hxI using 1
      · ext s; dsimp only [Q]; ring
      · ring
    linarith [hdg.deriv]
  have hev : G x =ᶠ[nhds y] fun t ↦ c₀ * t * quadR2 ⟨1, 0, 1⟩ x t ^ (-1 : ℤ) + deriv g x :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) fun _ ht ↦ hEq _ ht
  exact (hFG x hx y hy).2.congr_of_eventuallyEq hev.symm

/-- Counterexample to literal Proposition 16 at `p = -3, q = 0, r = 0` (`ζ₀ = -3`): the
literal `rHat` range `0 ≤ rHat ≤ -1` is empty, leaving only
`c₀ y^{-1} I_{-1,0}^{(1)} + g(x) + h(y)`,
which cannot have mixed partial `R^{-3}` on `(0, ∞)²`. -/
theorem prop16_zeta_lt_neg_two_disproof :
    let Q : TauCeti.BinaryQuadraticForm ℝ := ⟨1, 0, 1⟩
    IsPosDefForm Q ∧
      ¬ ∃ (c₀ : ℝ) (g : ℝ → ℝ), ∀ x > 0, ∀ y > 0,
        HasDerivAt (fun t ↦ c₀ * t ^ (-1 : ℤ) * quadR2 Q x t ^ (-1 : ℤ) + g x)
          (quadR2 Q x y ^ (-3 : ℤ)) y := by
  refine ⟨stdForm_isPosDef, ?_⟩
  rintro ⟨c₀, g, h⟩
  have hd : ∀ x > 0, ∀ y > 0,
      c₀ * (-y ^ (-2 : ℤ) * quadR2 ⟨1, 0, 1⟩ x y ^ (-1 : ℤ) -
        quadR2 ⟨1, 0, 1⟩ x y ^ (-3 : ℤ)) = quadR2 ⟨1, 0, 1⟩ x y ^ (-3 : ℤ) := by
    intro x hx y hy
    have hR : quadR2 ⟨1, 0, 1⟩ x y ≠ 0 := stdForm_isPosDef.quadR2_ne_zero (Or.inl hx.ne')
    have hy_deriv : HasDerivAt (fun t ↦ quadR2 ⟨1, 0, 1⟩ x t)
        (y / quadR2 ⟨1, 0, 1⟩ x y) y := by
      have hq := hasDerivAt_quadR2_y stdForm_isPosDef (x := x) (y := y) (Or.inl hx.ne')
      convert hq using 1
      ring
    have hzR : HasDerivAt (fun t ↦ quadR2 ⟨1, 0, 1⟩ x t ^ (-1 : ℤ))
        (-y * quadR2 ⟨1, 0, 1⟩ x y ^ (-3 : ℤ)) y := by
      have hzp := (hasDerivAt_zpow (-1 : ℤ) _ (Or.inl hR)).comp y hy_deriv
      change HasDerivAt (fun t ↦ quadR2 ⟨1, 0, 1⟩ x t ^ (-1 : ℤ)) _ y at hzp
      convert hzp using 1
      have hsub : quadR2 ⟨1, 0, 1⟩ x y ^ ((-1 : ℤ) - 1) / quadR2 ⟨1, 0, 1⟩ x y =
          quadR2 ⟨1, 0, 1⟩ x y ^ (-3 : ℤ) := by
        rw [div_eq_mul_inv, ← zpow_sub_one₀ hR (-1 - 1),
          show ((-1 : ℤ) - 1 - 1 : ℤ) = -3 by decide]
      rw [← hsub]
      ring
    have hzy : HasDerivAt (fun t : ℝ ↦ t ^ (-1 : ℤ)) (-y ^ (-2 : ℤ)) y := by
      simpa using hasDerivAt_zpow (-1 : ℤ) y (Or.inl hy.ne')
    have hlhs : HasDerivAt (fun t ↦ c₀ * t ^ (-1 : ℤ) * quadR2 ⟨1, 0, 1⟩ x t ^ (-1 : ℤ) + g x)
        (c₀ * (-y ^ (-2 : ℤ) * quadR2 ⟨1, 0, 1⟩ x y ^ (-1 : ℤ) -
          quadR2 ⟨1, 0, 1⟩ x y ^ (-3 : ℤ))) y := by
      have h1 := (hzy.const_mul c₀).fun_mul hzR
      convert h1.fun_add (hasDerivAt_const y (g x)) using 1
      have hy1 : y ^ (-1 : ℤ) * y = 1 := by
        rw [← zpow_add_one₀ hy.ne']
        norm_num
      rw [show c₀ * y ^ (-1 : ℤ) * (-y * quadR2 ⟨1, 0, 1⟩ x y ^ (-3 : ℤ)) =
        -(c₀ * (y ^ (-1 : ℤ) * y) * quadR2 ⟨1, 0, 1⟩ x y ^ (-3 : ℤ)) by ring, hy1]
      ring
    exact hlhs.unique (h x hx y hy)
  have h1 := hd 3 (by norm_num) 4 (by norm_num)
  have h2 := hd 4 (by norm_num) 3 (by norm_num)
  rw [stdForm_quadR2_34] at h1
  rw [stdForm_quadR2_43] at h2
  norm_num at h1 h2
  linarith

/-- Mixed-partial `y^{-1} I_{-1,0}^{(1)} + g(x) + h(y)` form of
`prop16_zeta_lt_neg_two_disproof`. -/
theorem prop16_zeta_lt_neg_two_mixed_partial_disproof :
    let Q : TauCeti.BinaryQuadraticForm ℝ := ⟨1, 0, 1⟩
    ¬ ∃ (c₀ : ℝ) (g h : ℝ → ℝ) (G : ℝ → ℝ → ℝ),
      ∀ x > 0, ∀ y > 0,
        HasDerivAt (fun s ↦ c₀ * y ^ (-1 : ℤ) * innerAntiderivNegOneZero Q s y + g s + h y)
          (G x y) x ∧ HasDerivAt (fun t ↦ G x t) (quadR2 Q x y ^ (-3 : ℤ)) y := by
  intro Q
  rintro ⟨c₀, g, h, G, hFG⟩
  refine prop16_zeta_lt_neg_two_disproof.2 ⟨c₀, deriv g, fun x hx y hy ↦ ?_⟩
  have hEq : ∀ t > 0,
      G x t = c₀ * t ^ (-1 : ℤ) * quadR2 ⟨1, 0, 1⟩ x t ^ (-1 : ℤ) + deriv g x := by
    intro t ht
    have hxI := ((hasDerivAt_innerAntiderivNegOneZero stdForm_isPosDef
      (Or.inl ht.ne')).const_mul (c₀ * t ^ (-1 : ℤ))).fun_add (hasDerivAt_const x (h t))
    have hF1 := (hFG x hx t ht).1
    have hdg : HasDerivAt g (G x t - c₀ * t ^ (-1 : ℤ) * quadR2 ⟨1, 0, 1⟩ x t ^ (-1 : ℤ)) x := by
      convert hF1.fun_sub hxI using 1
      · ext s; dsimp only [Q]; ring
      · ring
    linarith [hdg.deriv]
  have hev : G x =ᶠ[nhds y]
      fun t ↦ c₀ * t ^ (-1 : ℤ) * quadR2 ⟨1, 0, 1⟩ x t ^ (-1 : ℤ) + deriv g x :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) fun _ ht ↦ hEq _ ht
  exact (hFG x hx y hy).2.congr_of_eventuallyEq hev.symm

/-- Repaired odd-exponent index set `{min (p + 2) (-1), ..., -1}` (odd integers). -/
def oddExponentSet (p : ℤ) : Finset ℤ :=
  (Finset.Icc (min (p + 2) (-1)) (-1)).filter fun k ↦ k % 2 = 1

lemma oddExponentSet_def (p : ℤ) :
    oddExponentSet p = (Finset.Icc (min (p + 2) (-1)) (-1)).filter fun k ↦ k % 2 = 1 := by rfl

lemma mem_oddExponentSet {p k : ℤ} :
    k ∈ oddExponentSet p ↔ min (p + 2) (-1) ≤ k ∧ k ≤ -1 ∧ Odd k := by
  rw [oddExponentSet_def, Finset.mem_filter, Finset.mem_Icc, ← Int.odd_iff]
  tauto

lemma oddExponentSet_subset_of_le {p₁ p₂ : ℤ} (h : p₁ ≤ p₂) :
    oddExponentSet p₂ ⊆ oddExponentSet p₁ := by
  intro k hk
  rw [mem_oddExponentSet] at hk ⊢
  exact ⟨le_trans (min_le_min_right (-1) (by omega)) hk.1, hk.2.1, hk.2.2⟩

/-- Scalar coefficient of `y^{ζ₀ + 1} I_{-1,0}^{(1)}` in the expansion of `y^r I_{p,q}^{(1)}`. -/
noncomputable def logCoeff (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ) : ℝ :=
  if p = -1 then innerCoeffRec Q q
  else match q with
    | 0 => 0
    | 1 => 0
    | q' + 2 =>
      (1 / Q.a) * logCoeff Q (p + 2) q' r -
        (Q.b / Q.a) * logCoeff Q p (q' + 1) (r + 1) -
        (Q.c / Q.a) * logCoeff Q p q' (r + 2)
termination_by q

/-- Homogeneous bivariate polynomial multiplying `R^{pHat}` in `y^r I_{p,q}^{(1)}`. -/
noncomputable def oddPoly (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ) (pHat : ℤ) :
    MvPolynomial (Fin 2) ℝ :=
  if p = -1 then
    if pHat = -1 then formPoly Q * MvPolynomial.X (1 : Fin 2) ^ r * innerPoly Q q else 0
  else match q with
    | 0 =>
      ∑ k ∈ Finset.range ((-p - 1).toNat / 2),
        if pHat = p + 2 + 2 * (k : ℤ) then
          MvPolynomial.C
            ((∏ j ∈ Finset.range k, coeffD Q (p + 2 * (j : ℤ))) *
              (∏ j ∈ Finset.range (k + 1), coeffE Q (p + 2 * (j : ℤ)))) *
            (MvPolynomial.C (2 * Q.a) * MvPolynomial.X (0 : Fin 2) +
              MvPolynomial.C Q.b * MvPolynomial.X (1 : Fin 2)) *
            MvPolynomial.X (1 : Fin 2) ^ (r - (2 + 2 * k))
        else 0
    | 1 =>
      (if pHat = p + 2 then
          MvPolynomial.C (1 / (Q.a * ((p : ℝ) + 2))) * MvPolynomial.X (1 : Fin 2) ^ r
        else 0) -
        MvPolynomial.C (Q.b / (2 * Q.a)) * oddPoly Q p 0 (r + 1) pHat
    | q' + 2 =>
      MvPolynomial.C (1 / Q.a) * oddPoly Q (p + 2) q' r pHat -
        MvPolynomial.C (Q.b / Q.a) * oddPoly Q p (q' + 1) (r + 1) pHat -
        MvPolynomial.C (Q.c / Q.a) * oddPoly Q p q' (r + 2) pHat
termination_by q

lemma oddPoly_neg_one (Q : TauCeti.BinaryQuadraticForm ℝ) (q r : ℕ) (pHat : ℤ) :
    oddPoly Q (-1) q r pHat =
      if pHat = -1 then formPoly Q * MvPolynomial.X (1 : Fin 2) ^ r * innerPoly Q q else 0 := by
  conv_lhs => rw [oddPoly.eq_def]
  simp

lemma oddPoly_zero_of_ne (Q : TauCeti.BinaryQuadraticForm ℝ) {p : ℤ} (hp : p ≠ -1)
    (r : ℕ) (pHat : ℤ) :
    oddPoly Q p 0 r pHat =
      ∑ k ∈ Finset.range ((-p - 1).toNat / 2),
        if pHat = p + 2 + 2 * (k : ℤ) then
          MvPolynomial.C
            ((∏ j ∈ Finset.range k, coeffD Q (p + 2 * (j : ℤ))) *
              (∏ j ∈ Finset.range (k + 1), coeffE Q (p + 2 * (j : ℤ)))) *
            (MvPolynomial.C (2 * Q.a) * MvPolynomial.X (0 : Fin 2) +
              MvPolynomial.C Q.b * MvPolynomial.X (1 : Fin 2)) *
            MvPolynomial.X (1 : Fin 2) ^ (r - (2 + 2 * k))
        else 0 := by
  conv_lhs => rw [oddPoly.eq_def]
  simp [hp]

lemma oddPoly_one_of_ne (Q : TauCeti.BinaryQuadraticForm ℝ) {p : ℤ} (hp : p ≠ -1)
    (r : ℕ) (pHat : ℤ) :
    oddPoly Q p 1 r pHat =
      (if pHat = p + 2 then
          MvPolynomial.C (1 / (Q.a * ((p : ℝ) + 2))) * MvPolynomial.X (1 : Fin 2) ^ r
        else 0) -
        MvPolynomial.C (Q.b / (2 * Q.a)) * oddPoly Q p 0 (r + 1) pHat := by
  conv_lhs => rw [oddPoly.eq_def]
  simp [hp]

lemma oddPoly_add_two_of_ne (Q : TauCeti.BinaryQuadraticForm ℝ) {p : ℤ} (hp : p ≠ -1)
    (q' r : ℕ) (pHat : ℤ) :
    oddPoly Q p (q' + 2) r pHat =
      MvPolynomial.C (1 / Q.a) * oddPoly Q (p + 2) q' r pHat -
        MvPolynomial.C (Q.b / Q.a) * oddPoly Q p (q' + 1) (r + 1) pHat -
        MvPolynomial.C (Q.c / Q.a) * oddPoly Q p q' (r + 2) pHat := by
  conv_lhs => rw [oddPoly.eq_def]
  simp [hp]

lemma logCoeff_neg_one (Q : TauCeti.BinaryQuadraticForm ℝ) (q r : ℕ) :
    logCoeff Q (-1) q r = innerCoeffRec Q q := by
  conv_lhs => rw [logCoeff.eq_def]
  simp

lemma logCoeff_zero_of_ne (Q : TauCeti.BinaryQuadraticForm ℝ) {p : ℤ} (hp : p ≠ -1) (r : ℕ) :
    logCoeff Q p 0 r = 0 := by
  conv_lhs => rw [logCoeff.eq_def]
  simp [hp]

lemma logCoeff_one_of_ne (Q : TauCeti.BinaryQuadraticForm ℝ) {p : ℤ} (hp : p ≠ -1) (r : ℕ) :
    logCoeff Q p 1 r = 0 := by
  conv_lhs => rw [logCoeff.eq_def]
  simp [hp]

lemma logCoeff_add_two_of_ne (Q : TauCeti.BinaryQuadraticForm ℝ) {p : ℤ} (hp : p ≠ -1)
    (q' r : ℕ) :
    logCoeff Q p (q' + 2) r =
      (1 / Q.a) * logCoeff Q (p + 2) q' r -
        (Q.b / Q.a) * logCoeff Q p (q' + 1) (r + 1) -
        (Q.c / Q.a) * logCoeff Q p q' (r + 2) := by
  conv_lhs => rw [logCoeff.eq_def]
  simp [hp]

/-- Each `oddPoly Q p q r pHat` is homogeneous of degree `(zetaParam p q r - pHat + 1).toNat`. -/
lemma isHomogeneous_oddPoly (Q : TauCeti.BinaryQuadraticForm ℝ) :
    ∀ (q : ℕ) (p : ℤ) (r : ℕ), p ≤ -1 → Odd p → -1 ≤ zetaParam p q r → ∀ pHat : ℤ,
      (oddPoly Q p q r pHat).IsHomogeneous (zetaParam p q r - pHat + 1).toNat := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro p r hp hodd hzeta pHat
    by_cases hp1 : p = -1
    · subst hp1
      rw [oddPoly_neg_one]
      split_ifs with hpHat
      · subst hpHat
        cases q with
        | zero =>
          simp [innerPoly_zero, MvPolynomial.isHomogeneous_zero]
        | succ q' =>
          have h1 : (formPoly Q * MvPolynomial.X (1 : Fin 2) ^ r).IsHomogeneous (2 + r) := by
            simpa using (isHomogeneous_formPoly Q).mul
              ((MvPolynomial.isHomogeneous_X (R := ℝ) (1 : Fin 2)).pow r)
          have h2 : (innerPoly Q (q' + 1)).IsHomogeneous q' := isHomogeneous_innerPoly Q q'
          have hm := h1.mul h2
          convert hm using 1
          rw [zetaParam_def]
          omega
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    · have hp3 : p ≤ -3 := by obtain ⟨m, rfl⟩ := hodd; omega
      match q with
      | 0 =>
        rw [oddPoly_zero_of_ne Q hp1]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        split_ifs with hpHat
        · subst hpHat
          have ⟨m, hm⟩ := hodd
          have h2k : 2 + 2 * k ≤ r := by
            have hk_le : k < (-m - 1).toNat := by
              rw [hm, show -(2 * m + 1) - 1 = ((2 * (-m - 1) : ℤ)) by omega] at hk
              have hnn : 0 ≤ -m - 1 := by omega
              rw [show (2 * (-m - 1) : ℤ) = ((2 * (-m - 1).toNat : ℕ) : ℤ) by omega,
                Int.toNat_natCast] at hk
              omega
            rw [zetaParam_def] at hzeta
            omega
          have hlin : (MvPolynomial.C (2 * Q.a) * MvPolynomial.X (0 : Fin 2) +
              MvPolynomial.C Q.b * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 :=
            (MvPolynomial.IsHomogeneous.C_mul
              (MvPolynomial.isHomogeneous_X (R := ℝ) (0 : Fin 2)) _).add
              (MvPolynomial.IsHomogeneous.C_mul
                (MvPolynomial.isHomogeneous_X (R := ℝ) (1 : Fin 2)) _)
          have hX : (MvPolynomial.X (1 : Fin 2) ^ (r - (2 + 2 * k)) :
              MvPolynomial (Fin 2) ℝ).IsHomogeneous (r - (2 + 2 * k)) := by
            simpa using (MvPolynomial.isHomogeneous_X (R := ℝ) (1 : Fin 2)).pow _
          have hm := (MvPolynomial.IsHomogeneous.C_mul hlin
            ((∏ j ∈ Finset.range k, coeffD Q (p + 2 * (j : ℤ))) *
              (∏ j ∈ Finset.range (k + 1), coeffE Q (p + 2 * (j : ℤ))))).mul hX
          convert hm using 1
          rw [zetaParam_def]
          omega
        · exact MvPolynomial.isHomogeneous_zero _ _ _
      | 1 =>
        rw [oddPoly_one_of_ne Q hp1]
        have h0 := ih 0 (by omega) p (r + 1) hp hodd
          (by rw [zetaParam_def] at hzeta ⊢; omega) pHat
        have h1 : (if pHat = p + 2 then
            MvPolynomial.C (1 / (Q.a * ((p : ℝ) + 2))) * MvPolynomial.X (1 : Fin 2) ^ r
          else 0).IsHomogeneous (zetaParam p 1 r - pHat + 1).toNat := by
          split_ifs with hpHat
          · subst hpHat
            have hX : (MvPolynomial.X (1 : Fin 2) ^ r :
                MvPolynomial (Fin 2) ℝ).IsHomogeneous r := by
              simpa using (MvPolynomial.isHomogeneous_X (R := ℝ) (1 : Fin 2)).pow r
            convert MvPolynomial.IsHomogeneous.C_mul hX _ using 1
            rw [zetaParam_def]
            omega
          · exact MvPolynomial.isHomogeneous_zero _ _ _
        refine h1.sub (MvPolynomial.IsHomogeneous.C_mul ?_ _)
        convert h0 using 1
        rw [zetaParam_def, zetaParam_def]
        omega
      | q' + 2 =>
        rw [oddPoly_add_two_of_ne Q hp1]
        have hp2_odd : Odd (p + 2) := by obtain ⟨m, rfl⟩ := hodd; exact ⟨m + 1, by ring⟩
        have hz1 : zetaParam (p + 2) q' r = zetaParam p (q' + 2) r := by
          rw [zetaParam_def, zetaParam_def]; push_cast; ring
        have hz2 : zetaParam p (q' + 1) (r + 1) = zetaParam p (q' + 2) r := by
          rw [zetaParam_def, zetaParam_def]; push_cast; ring
        have hz3 : zetaParam p q' (r + 2) = zetaParam p (q' + 2) r := by
          rw [zetaParam_def, zetaParam_def]; push_cast; ring
        have ih1 := ih q' (by omega) (p + 2) r (by omega) hp2_odd (by rw [hz1]; exact hzeta) pHat
        have ih2 := ih (q' + 1) (by omega) p (r + 1) hp hodd (by rw [hz2]; exact hzeta) pHat
        have ih3 := ih q' (by omega) p (r + 2) hp hodd (by rw [hz3]; exact hzeta) pHat
        rw [hz1] at ih1; rw [hz2] at ih2; rw [hz3] at ih3
        exact ((MvPolynomial.IsHomogeneous.C_mul ih1 _).sub
          (MvPolynomial.IsHomogeneous.C_mul ih2 _)).sub
          (MvPolynomial.IsHomogeneous.C_mul ih3 _)

/-- `oddPoly Q p q r pHat` vanishes outside `oddExponentSet p`. -/
lemma oddPoly_eq_zero_of_not_mem (Q : TauCeti.BinaryQuadraticForm ℝ) :
    ∀ (q : ℕ) (p : ℤ) (r : ℕ), p ≤ -1 → Odd p → ∀ {pHat : ℤ},
      pHat ∉ oddExponentSet p → oddPoly Q p q r pHat = 0 := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro p r hp hodd pHat hpHat
    by_cases hp1 : p = -1
    · subst hp1
      rw [oddPoly_neg_one]
      split_ifs with h
      · subst h
        exfalso
        exact hpHat (mem_oddExponentSet.mpr ⟨le_rfl, le_rfl, hodd⟩)
      · rfl
    · have hp3 : p ≤ -3 := by obtain ⟨m, rfl⟩ := hodd; omega
      match q with
      | 0 =>
        rw [oddPoly_zero_of_ne Q hp1]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        split_ifs with h
        · subst h
          exfalso
          apply hpHat
          rw [mem_oddExponentSet]
          obtain ⟨m, rfl⟩ := hodd
          have hkm : (k : ℤ) < -m - 1 := by
            have hnn : 0 ≤ -m - 1 := by omega
            rw [show -(2 * m + 1) - 1 = ((2 * (-m - 1).toNat : ℕ) : ℤ) by omega,
              Int.toNat_natCast] at hk
            omega
          refine ⟨?_, ?_, ⟨m + 1 + k, by ring⟩⟩ <;> omega
        · rfl
      | 1 =>
        rw [oddPoly_one_of_ne Q hp1, ih 0 (by omega) p (r + 1) hp hodd hpHat, mul_zero, sub_zero]
        split_ifs with h
        · subst h
          exfalso
          exact hpHat (mem_oddExponentSet.mpr
            ⟨min_le_left _ _, by omega, by obtain ⟨m, rfl⟩ := hodd; exact ⟨m + 1, by ring⟩⟩)
        · rfl
      | q' + 2 =>
        rw [oddPoly_add_two_of_ne Q hp1]
        have hp2_odd : Odd (p + 2) := by obtain ⟨m, rfl⟩ := hodd; exact ⟨m + 1, by ring⟩
        have hpHat2 : pHat ∉ oddExponentSet (p + 2) :=
          fun hmem ↦ hpHat (oddExponentSet_subset_of_le (by omega) hmem)
        rw [ih q' (by omega) (p + 2) r (by omega) hp2_odd hpHat2,
          ih (q' + 1) (by omega) p (r + 1) hp hodd hpHat,
          ih q' (by omega) p (r + 2) hp hodd hpHat]
        simp

/-- Polynomial decomposition of `y^r I_{p,q}^{(1)}` under `ζ₀ ≥ -1` and `y ≠ 0`. -/
theorem y_pow_mul_innerAntideriv_eq {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) :
    ∀ (q : ℕ) (p : ℤ) (r : ℕ), p ≤ -1 → Odd p → -1 ≤ zetaParam p q r → ∀ {x y : ℝ}, y ≠ 0 →
      y ^ r * innerAntideriv Q p q x y =
        logCoeff Q p q r * y ^ ((zetaParam p q r + 1).toNat) *
          innerAntiderivNegOneZero Q x y +
          ∑ pHat ∈ oddExponentSet p,
            quadR2 Q x y ^ pHat * MvPolynomial.eval ![x, y] (oddPoly Q p q r pHat) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro p r hp hodd hzeta x y hy
    by_cases hp1 : p = -1
    · subst hp1
      rw [innerAntideriv_neg_one, innerAntiderivNegOne_def, logCoeff_neg_one]
      have hset : oddExponentSet (-1) = {-1} := by
        ext k
        simp only [mem_oddExponentSet, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2, _⟩; omega
        · rintro rfl; exact ⟨le_rfl, le_rfl, by decide⟩
      rw [hset, Finset.sum_singleton, oddPoly_neg_one,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      have hR : quadR2 Q x y ≠ 0 := hQ.quadR2_ne_zero (Or.inr hy)
      have hR2 : quadR2 Q x y ^ (-1 : ℤ) * MvPolynomial.eval ![x, y] (formPoly Q) =
          quadR2 Q x y := by
        have hev : MvPolynomial.eval ![x, y] (formPoly Q) = quadR2 Q x y ^ 2 := by
          have := eval_formPoly Q (mkVec2 x y)
          simp only [mkVec2_apply_zero, mkVec2_apply_one] at this
          rw [show (fun i ↦ mkVec2 x y i) = ![x, y] from by
            ext i; fin_cases i <;> simp] at this
          rw [this, hQ.quadR2_sq]
        rw [hev, zpow_neg_one, inv_mul_eq_iff_eq_mul₀ hR]
        ring
      have hexp : (zetaParam (-1) q r + 1).toNat = q + r := by rw [zetaParam_def]; omega
      rw [hexp, mul_add]
      simp only [map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      conv_rhs => rw [← mul_assoc, ← mul_assoc, hR2]
      ring
    · have hp3 : p ≤ -3 := by obtain ⟨m, rfl⟩ := hodd; omega
      match q with
      | 0 =>
        rw [innerAntideriv_zero_of_ne_neg_one Q hp1, innerAntiderivOddNegZero_def,
          logCoeff_zero_of_ne Q hp1, zero_mul, zero_mul, zero_add]
        have hpoly : ∀ pHat ∈ oddExponentSet p,
            quadR2 Q x y ^ pHat * MvPolynomial.eval ![x, y] (oddPoly Q p 0 r pHat) =
              ∑ k ∈ Finset.range ((-p - 1).toNat / 2),
                if pHat = p + 2 + 2 * (k : ℤ) then
                  (∏ j ∈ Finset.range k, coeffD Q (p + 2 * (j : ℤ))) *
                    (∏ j ∈ Finset.range (k + 1), coeffE Q (p + 2 * (j : ℤ))) *
                    quadR2 Q x y ^ (p + 2 + 2 * (k : ℤ)) * (2 * Q.a * x + Q.b * y) *
                    y ^ (r : ℤ) * y ^ (p - (p + 2 + 2 * (k : ℤ)))
                else 0 := by
          intro pHat _
          rw [oddPoly_zero_of_ne Q hp1, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          split_ifs with h
          · subst h
            obtain ⟨m, rfl⟩ := hodd
            have h2k : 2 + 2 * k ≤ r := by
              have hk_le : k < (-m - 1).toNat := by
                have hnn : 0 ≤ -m - 1 := by omega
                rw [show -(2 * m + 1) - 1 = ((2 * (-m - 1).toNat : ℕ) : ℤ) by omega,
                  Int.toNat_natCast] at hk
                omega
              rw [zetaParam_def] at hzeta
              omega
            simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X, map_pow,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            have hyz : (y : ℝ) ^ (r - (2 + 2 * k)) =
                y ^ (r : ℤ) * y ^ (2 * m + 1 - (2 * m + 1 + 2 + 2 * (k : ℤ))) := by
              rw [← zpow_natCast, ← zpow_add₀ hy]
              congr 1
              omega
            rw [hyz]
            ring
          · simp
        rw [Finset.sum_congr rfl hpoly, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hmem : p + 2 + 2 * (k : ℤ) ∈ oddExponentSet p := by
          rw [mem_oddExponentSet]
          obtain ⟨m, rfl⟩ := hodd
          have hk_le : k < (-m - 1).toNat := by
            have hnn : 0 ≤ -m - 1 := by omega
            rw [show -(2 * m + 1) - 1 = ((2 * (-m - 1).toNat : ℕ) : ℤ) by omega,
              Int.toNat_natCast] at hk
            omega
          refine ⟨by omega, by omega, ⟨m + 1 + k, by ring⟩⟩
        rw [Finset.sum_ite_eq']
        simp [hmem, zpow_natCast]
        ring
      | 1 =>
        rw [innerAntideriv_one_of_ne_neg_one Q hp1, innerAntiderivOddNegOne_def,
          logCoeff_one_of_ne Q hp1, zero_mul, zero_mul, zero_add]
        have hih := ih 0 (by omega) p (r + 1) hp hodd
          (by rw [zetaParam_def] at hzeta ⊢; omega) (x := x) hy
        rw [innerAntideriv_zero_of_ne_neg_one Q hp1, logCoeff_zero_of_ne Q hp1,
          zero_mul, zero_mul, zero_add] at hih
        have hsplit : y ^ r * ((1 / (Q.a * ((p : ℝ) + 2))) * quadR2 Q x y ^ (p + 2) -
            (Q.b / (2 * Q.a)) * y * innerAntiderivOddNegZero Q p x y) =
            (1 / (Q.a * ((p : ℝ) + 2))) * y ^ r * quadR2 Q x y ^ (p + 2) -
            (Q.b / (2 * Q.a)) * (y ^ (r + 1) * innerAntiderivOddNegZero Q p x y) := by
          rw [pow_succ]; ring
        rw [hsplit, hih]
        have hp2_mem : p + 2 ∈ oddExponentSet p :=
          mem_oddExponentSet.mpr ⟨min_le_left _ _, by omega,
            by obtain ⟨m, rfl⟩ := hodd; exact ⟨m + 1, by ring⟩⟩
        simp_rw [oddPoly_one_of_ne Q hp1, map_sub, mul_sub, Finset.sum_sub_distrib,
          map_mul, MvPolynomial.eval_C]
        rw [show (∑ pHat ∈ oddExponentSet p, quadR2 Q x y ^ pHat *
            (Q.b / (2 * Q.a) * MvPolynomial.eval ![x, y] (oddPoly Q p 0 (r + 1) pHat))) =
            (Q.b / (2 * Q.a)) * ∑ pHat ∈ oddExponentSet p,
              quadR2 Q x y ^ pHat * MvPolynomial.eval ![x, y] (oddPoly Q p 0 (r + 1) pHat) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
        congr 1
        · rw [show (∑ pHat ∈ oddExponentSet p, quadR2 Q x y ^ pHat * MvPolynomial.eval ![x, y]
              (if pHat = p + 2 then
                MvPolynomial.C (1 / (Q.a * ((p : ℝ) + 2))) * MvPolynomial.X (1 : Fin 2) ^ r
              else 0)) =
            ∑ pHat ∈ oddExponentSet p,
              if pHat = p + 2 then
                quadR2 Q x y ^ pHat * (1 / (Q.a * ((p : ℝ) + 2)) * y ^ r)
              else 0 from Finset.sum_congr rfl fun pHat _ ↦ by split_ifs with h <;> simp [h]]
          rw [Finset.sum_ite_eq']
          simp [hp2_mem]; ring
      | q' + 2 =>
        rw [innerAntideriv_recurrence Q hp3, logCoeff_add_two_of_ne Q hp1]
        have hp2_odd : Odd (p + 2) := by obtain ⟨m, rfl⟩ := hodd; exact ⟨m + 1, by ring⟩
        have hz1 : zetaParam (p + 2) q' r = zetaParam p (q' + 2) r := by
          rw [zetaParam_def, zetaParam_def]; push_cast; ring
        have hz2 : zetaParam p (q' + 1) (r + 1) = zetaParam p (q' + 2) r := by
          rw [zetaParam_def, zetaParam_def]; push_cast; ring
        have hz3 : zetaParam p q' (r + 2) = zetaParam p (q' + 2) r := by
          rw [zetaParam_def, zetaParam_def]; push_cast; ring
        have ih1 := ih q' (by omega) (p + 2) r (by omega) hp2_odd (by rw [hz1]; exact hzeta) hy
          (x := x)
        have ih2 := ih (q' + 1) (by omega) p (r + 1) hp hodd (by rw [hz2]; exact hzeta) hy (x := x)
        have ih3 := ih q' (by omega) p (r + 2) hp hodd (by rw [hz3]; exact hzeta) hy (x := x)
        rw [hz1] at ih1; rw [hz2] at ih2; rw [hz3] at ih3
        have hstep : y ^ r * ((1 / Q.a) * innerAntideriv Q (p + 2) q' x y -
            (Q.b / Q.a) * y * innerAntideriv Q p (q' + 1) x y -
            (Q.c / Q.a) * y ^ 2 * innerAntideriv Q p q' x y) =
            (1 / Q.a) * (y ^ r * innerAntideriv Q (p + 2) q' x y) -
            (Q.b / Q.a) * (y ^ (r + 1) * innerAntideriv Q p (q' + 1) x y) -
            (Q.c / Q.a) * (y ^ (r + 2) * innerAntideriv Q p q' x y) := by
          rw [pow_succ, pow_add]; ring
        rw [hstep, ih1, ih2, ih3]
        have hsub1 : ∑ pHat ∈ oddExponentSet (p + 2),
              quadR2 Q x y ^ pHat * MvPolynomial.eval ![x, y] (oddPoly Q (p + 2) q' r pHat) =
            ∑ pHat ∈ oddExponentSet p,
              quadR2 Q x y ^ pHat * MvPolynomial.eval ![x, y] (oddPoly Q (p + 2) q' r pHat) := by
          refine Finset.sum_subset (oddExponentSet_subset_of_le (by omega)) fun pHat _ hpHat ↦ ?_
          rw [oddPoly_eq_zero_of_not_mem Q q' (p + 2) r (by omega) hp2_odd hpHat,
            map_zero, mul_zero]
        rw [hsub1]
        simp_rw [oddPoly_add_two_of_ne Q hp1, map_sub, mul_sub, Finset.sum_sub_distrib,
          map_mul, MvPolynomial.eval_C]
        rw [show (∑ pHat ∈ oddExponentSet p, quadR2 Q x y ^ pHat *
            ((1 / Q.a) * MvPolynomial.eval ![x, y] (oddPoly Q (p + 2) q' r pHat))) =
            (1 / Q.a) * ∑ pHat ∈ oddExponentSet p,
              quadR2 Q x y ^ pHat * MvPolynomial.eval ![x, y] (oddPoly Q (p + 2) q' r pHat) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
        rw [show (∑ pHat ∈ oddExponentSet p, quadR2 Q x y ^ pHat *
            ((Q.b / Q.a) * MvPolynomial.eval ![x, y] (oddPoly Q p (q' + 1) (r + 1) pHat))) =
            (Q.b / Q.a) * ∑ pHat ∈ oddExponentSet p,
              quadR2 Q x y ^ pHat * MvPolynomial.eval ![x, y] (oddPoly Q p (q' + 1) (r + 1) pHat) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
        rw [show (∑ pHat ∈ oddExponentSet p, quadR2 Q x y ^ pHat *
            ((Q.c / Q.a) * MvPolynomial.eval ![x, y] (oddPoly Q p q' (r + 2) pHat))) =
            (Q.c / Q.a) * ∑ pHat ∈ oddExponentSet p,
              quadR2 Q x y ^ pHat * MvPolynomial.eval ![x, y] (oddPoly Q p q' (r + 2) pHat) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
        ring

private lemma eval_eq_sum_homogeneous {H : MvPolynomial (Fin 2) ℝ} {D : ℕ}
    (hH : H.IsHomogeneous D) (x y : ℝ) :
    MvPolynomial.eval ![x, y] H =
      ∑ rHat ∈ Finset.range (D + 1),
        H.coeff (Finsupp.single (0 : Fin 2) (D - rHat) + Finsupp.single (1 : Fin 2) rHat) *
          x ^ (D - rHat) * y ^ rHat := by
  rw [MvPolynomial.eval_eq']
  have hsub : ∀ m ∈ H.support, (m 1) ∈ Finset.range (D + 1) := by
    intro m hm
    rw [Finset.mem_range]
    have hmdeg : m 0 + m 1 = D := by
      have h1 : m.degree = D := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp hm) (hH.coeff_eq_zero hne)
      rw [← Fin.sum_univ_two, ← Finset.sum_subset (Finset.subset_univ m.support)
        (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
      exact h1
    omega
  have hdecomp : ∀ m ∈ H.support,
      Finsupp.single (0 : Fin 2) (D - m 1) + Finsupp.single (1 : Fin 2) (m 1) = m := by
    intro m hm
    have hmdeg : m 0 + m 1 = D := by
      have h1 : m.degree = D := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp hm) (hH.coeff_eq_zero hne)
      rw [← Fin.sum_univ_two, ← Finset.sum_subset (Finset.subset_univ m.support)
        (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
      exact h1
    ext i
    fin_cases i <;> simp; omega
  rw [Finset.sum_subset (s₁ := H.support)
    (s₂ := Finset.image (fun rHat ↦ Finsupp.single (0 : Fin 2) (D - rHat) + Finsupp.single 1 rHat)
      (Finset.range (D + 1))) ?_ ?_]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun rHat _ ↦ ?_
      simp [Fin.prod_univ_two, mul_assoc]
    · intro r₁ _ r₂ _ h
      have h1 := DFunLike.congr_fun h 1
      simpa using h1
  · intro m hm
    rw [Finset.mem_image]
    exact ⟨m 1, hsub m hm, hdecomp m hm⟩
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

/-- Logarithmic coefficient `cLog` in the repaired Proposition 16 antiderivative. -/
noncomputable def cLog (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ) : ℝ :=
  logCoeff Q p q r / ((zetaParam p q r : ℝ) + 2)

lemma cLog_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ) :
    cLog Q p q r = logCoeff Q p q r / ((zetaParam p q r : ℝ) + 2) := by rfl

/-- Pure-`y` byproduct coefficient `-cLog / (√a (ζ₀ + 2))` canceled on rectangles. -/
noncomputable def cByprod (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ) : ℝ :=
  -cLog Q p q r / (Real.sqrt Q.a * ((zetaParam p q r : ℝ) + 2))

lemma cByprod_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ) :
    cByprod Q p q r = -cLog Q p q r / (Real.sqrt Q.a * ((zetaParam p q r : ℝ) + 2)) := by rfl

/-- Coefficient of `x^{ζ₀ - pHat - rHat + 1} I_{pHat, rHat}^{(2)}` in repaired
Proposition 16. -/
noncomputable def cOuter (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (pHat : ℤ) (rHat : ℕ) : ℝ :=
  let D := (zetaParam p q r - pHat + 1).toNat
  (oddPoly Q p q r pHat).coeff (Finsupp.single (0 : Fin 2) (D - rHat) + Finsupp.single 1 rHat) +
    if pHat = -1 ∧ rHat = (zetaParam p q r + 1).toNat then cLog Q p q r else 0

lemma cOuter_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ) (pHat : ℤ) (rHat : ℕ) :
    cOuter Q p q r pHat rHat =
      let D := (zetaParam p q r - pHat + 1).toNat
      (oddPoly Q p q r pHat).coeff (Finsupp.single (0 : Fin 2) (D - rHat) + Finsupp.single 1 rHat) +
        if pHat = -1 ∧ rHat = (zetaParam p q r + 1).toNat then cLog Q p q r else 0 := by rfl

/-- Repaired double antiderivative `F_{p,q,r}(x, y)` from Proposition 16 (modulo pure-`y`
byproduct `cByprod * y^{ζ₀ + 2}`). -/
noncomputable def doubleAntiderivBase (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    (q r : ℕ) (x y : ℝ) : ℝ :=
  cLog Q p q r * y ^ ((zetaParam p q r + 2).toNat) * innerAntiderivNegOneZero Q x y +
    ∑ pHat ∈ oddExponentSet p,
      ∑ rHat ∈ Finset.range ((zetaParam p q r - pHat + 1).toNat + 1),
        cOuter Q p q r pHat rHat * x ^ ((zetaParam p q r - pHat + 1).toNat - rHat) *
          outerAntideriv Q pHat rHat x y

lemma doubleAntiderivBase_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (x y : ℝ) :
    doubleAntiderivBase Q p q r x y =
      cLog Q p q r * y ^ ((zetaParam p q r + 2).toNat) * innerAntiderivNegOneZero Q x y +
        ∑ pHat ∈ oddExponentSet p,
          ∑ rHat ∈ Finset.range ((zetaParam p q r - pHat + 1).toNat + 1),
            cOuter Q p q r pHat rHat * x ^ ((zetaParam p q r - pHat + 1).toNat - rHat) *
              outerAntideriv Q pHat rHat x y := by rfl

/-- Exact `y`-antiderivative identity for the repaired Proposition 16 (`x ≠ 0`, `y ≠ 0`). -/
theorem hasDerivAt_doubleAntideriv {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {p : ℤ} (hp : p ≤ -1) (hodd : Odd p) (q r : ℕ) (hzeta : -1 ≤ zetaParam p q r)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    HasDerivAt
      (fun t ↦ doubleAntiderivBase Q p q r x t +
        cByprod Q p q r * t ^ ((zetaParam p q r + 2).toNat))
      (y ^ r * innerAntideriv Q p q x y) y := by
  set k : ℕ := (zetaParam p q r + 1).toNat
  have hk1 : k + 1 = (zetaParam p q r + 2).toNat := by omega
  have hk_real : (k : ℝ) + 1 = (zetaParam p q r : ℝ) + 2 := by
    have : ((k : ℕ) : ℤ) = zetaParam p q r + 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast (by omega : (k : ℤ) + 1 = zetaParam p q r + 2)
  have hzeta2_ne : (zetaParam p q r : ℝ) + 2 ≠ 0 := by
    have : (-1 : ℝ) ≤ zetaParam p q r := by exact_mod_cast hzeta
    linarith
  have hm1 : (-1 : ℤ) ∈ oddExponentSet p :=
    mem_oddExponentSet.mpr ⟨min_le_right _ _, le_rfl, by decide⟩
  have hsplit_sum : ∀ t : ℝ,
      ∑ pHat ∈ oddExponentSet p,
        ∑ rHat ∈ Finset.range ((zetaParam p q r - pHat + 1).toNat + 1),
          cOuter Q p q r pHat rHat * x ^ ((zetaParam p q r - pHat + 1).toNat - rHat) *
            outerAntideriv Q pHat rHat x t =
      (∑ pHat ∈ oddExponentSet p,
        ∑ rHat ∈ Finset.range ((zetaParam p q r - pHat + 1).toNat + 1),
          (oddPoly Q p q r pHat).coeff (Finsupp.single (0 : Fin 2)
            ((zetaParam p q r - pHat + 1).toNat - rHat) + Finsupp.single 1 rHat) *
            x ^ ((zetaParam p q r - pHat + 1).toNat - rHat) * outerAntideriv Q pHat rHat x t) +
        cLog Q p q r * x * outerAntideriv Q (-1) k x t := by
    intro t
    simp_rw [cOuter_def, add_mul, Finset.sum_add_distrib]
    congr 1
    have hinner : ∀ pHat ∈ oddExponentSet p,
        (∑ rHat ∈ Finset.range ((zetaParam p q r - pHat + 1).toNat + 1),
          (if pHat = -1 ∧ rHat = k then cLog Q p q r else 0) *
            x ^ ((zetaParam p q r - pHat + 1).toNat - rHat) * outerAntideriv Q pHat rHat x t) =
        if pHat = -1 then cLog Q p q r * x * outerAntideriv Q (-1) k x t else 0 := by
      intro pHat _
      split_ifs with hpHat
      · subst hpHat
        rw [show (zetaParam p q r - -1 + 1).toNat = k + 1 by omega]
        rw [show (∑ rHat ∈ Finset.range (k + 1 + 1),
            (if (-1 : ℤ) = -1 ∧ rHat = k then cLog Q p q r else 0) *
              x ^ (k + 1 - rHat) * outerAntideriv Q (-1) rHat x t) =
            ∑ rHat ∈ Finset.range (k + 1 + 1),
              if rHat = k then
                cLog Q p q r * x ^ (k + 1 - rHat) * outerAntideriv Q (-1) rHat x t
              else 0 from
          Finset.sum_congr rfl fun rHat _ ↦ by
            simp only [true_and, ite_mul, zero_mul]]
        have hmem_k : k ∈ Finset.range (k + 1 + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_ite_eq']
        simp [hmem_k, show k + 1 - k = 1 by omega]
      · exact Finset.sum_eq_zero fun rHat _ ↦ by simp [hpHat]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp [hm1]
  have hlog : HasDerivAt
      (fun t ↦ cLog Q p q r * t ^ (k + 1) * innerAntiderivNegOneZero Q x t +
        cByprod Q p q r * t ^ (k + 1) + cLog Q p q r * x * outerAntideriv Q (-1) k x t)
      (logCoeff Q p q r * y ^ k * innerAntiderivNegOneZero Q x y) y := by
    have hibp := (hasDerivAt_pow_mul_innerAntiderivNegOneZero_y hQ k (Or.inl hy)
      (Or.inl hx)).const_mul
      (logCoeff Q p q r)
    have hsqa : Real.sqrt Q.a ≠ 0 := (Real.sqrt_pos.mpr hQ.a_pos).ne'
    convert hibp using 1
    · ext t
      rw [cByprod_def, cLog_def, hk_real]
      field_simp [hzeta2_ne, hsqa]
      ring
    · ring
  have hpoly : HasDerivAt
      (fun t ↦ ∑ pHat ∈ oddExponentSet p,
        ∑ rHat ∈ Finset.range ((zetaParam p q r - pHat + 1).toNat + 1),
          (oddPoly Q p q r pHat).coeff (Finsupp.single (0 : Fin 2)
            ((zetaParam p q r - pHat + 1).toNat - rHat) + Finsupp.single 1 rHat) *
            x ^ ((zetaParam p q r - pHat + 1).toNat - rHat) * outerAntideriv Q pHat rHat x t)
      (∑ pHat ∈ oddExponentSet p,
        quadR2 Q x y ^ pHat * MvPolynomial.eval ![x, y] (oddPoly Q p q r pHat)) y := by
    refine HasDerivAt.fun_sum fun pHat hpHat ↦ ?_
    have hpHatm := mem_oddExponentSet.mp hpHat
    have heval := eval_eq_sum_homogeneous
      (isHomogeneous_oddPoly Q q p r hp hodd hzeta pHat) x y
    rw [heval, Finset.mul_sum]
    refine HasDerivAt.fun_sum fun rHat _ ↦ ?_
    have hd := (hasDerivAt_outerAntideriv hQ hpHatm.2.1 hpHatm.2.2 rHat hx (y := y)).const_mul
      ((oddPoly Q p q r pHat).coeff (Finsupp.single (0 : Fin 2)
        ((zetaParam p q r - pHat + 1).toNat - rHat) + Finsupp.single 1 rHat) *
        x ^ ((zetaParam p q r - pHat + 1).toNat - rHat))
    convert hd using 1
    ring
  rw [show (fun t ↦ doubleAntiderivBase Q p q r x t +
        cByprod Q p q r * t ^ ((zetaParam p q r + 2).toNat)) =
      fun t ↦ (cLog Q p q r * t ^ (k + 1) * innerAntiderivNegOneZero Q x t +
        cByprod Q p q r * t ^ (k + 1) + cLog Q p q r * x * outerAntideriv Q (-1) k x t) +
        ∑ pHat ∈ oddExponentSet p,
          ∑ rHat ∈ Finset.range ((zetaParam p q r - pHat + 1).toNat + 1),
            (oddPoly Q p q r pHat).coeff (Finsupp.single (0 : Fin 2)
              ((zetaParam p q r - pHat + 1).toNat - rHat) + Finsupp.single 1 rHat) *
              x ^ ((zetaParam p q r - pHat + 1).toNat - rHat) *
                outerAntideriv Q pHat rHat x t from by
    ext t
    rw [doubleAntiderivBase_def, hsplit_sum, hk1]
    ring]
  rw [y_pow_mul_innerAntideriv_eq hQ q p r hp hodd hzeta hy]
  exact hlog.fun_add hpoly

lemma continuousOn_y_pow_mul_innerAntideriv {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {p : ℤ} (hp : p ≤ -1) (hodd : Odd p) (q r : ℕ)
    (hzeta : -1 ≤ zetaParam p q r) {x : ℝ} (hx : x ≠ 0) {s : Set ℝ}
    (hs : ∀ y ∈ s, 0 < y) :
    ContinuousOn (fun y ↦ y ^ r * innerAntideriv Q p q x y) s := by
  have hlog_cont : ContinuousOn (fun y ↦ innerAntiderivNegOneZero Q x y) s := by
    intro y hy
    exact (hasDerivAt_innerAntiderivNegOneZero_y hQ (hs y hy).ne').continuousAt.continuousWithinAt
  have hR_cont : Continuous (fun y ↦ quadR2 Q x y) := by
    rw [show (fun y ↦ quadR2 Q x y) = fun y ↦ Real.sqrt (Q.a * x ^ 2 + Q.b * x * y + Q.c * y ^ 2)
      from funext fun y ↦ by rw [quadR2_def, TauCeti.BinaryQuadraticForm.eval_def]]
    fun_prop
  have hp_cont : ContinuousOn (fun y ↦
      logCoeff Q p q r * y ^ ((zetaParam p q r + 1).toNat) * innerAntiderivNegOneZero Q x y +
        ∑ pHat ∈ oddExponentSet p,
          quadR2 Q x y ^ pHat * MvPolynomial.eval ![x, y] (oddPoly Q p q r pHat)) s := by
    refine (((continuous_const.mul (continuous_pow _)).continuousOn.mul hlog_cont).add ?_)
    refine Continuous.continuousOn (continuous_finsetSum _ fun pHat _ ↦ ?_)
    refine (hR_cont.zpow₀ pHat fun _ ↦ Or.inl (hQ.quadR2_ne_zero (Or.inl hx))).mul ?_
    simp_rw [MvPolynomial.eval_eq']
    refine continuous_finsetSum _ fun m _ ↦ continuous_const.mul ?_
    simp_rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact continuous_const.mul (continuous_pow (m 1))
  exact hp_cont.congr fun y hy ↦ y_pow_mul_innerAntideriv_eq hQ q p r hp hodd hzeta (hs y hy).ne'

/-- Exact rectangle FTC formula for the repaired Proposition 16 (byproduct cancels). -/
theorem rectIntegral_eq_doubleAntideriv {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {p : ℤ} (hp : p ≤ -1) (hodd : Odd p) (q r : ℕ)
    (hzeta : -1 ≤ zetaParam p q r) {x₀ x₁ y₀ y₁ : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) :
    ∫ y in y₀..y₁, ∫ x in x₀..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r =
      doubleAntiderivBase Q p q r x₁ y₁ - doubleAntiderivBase Q p q r x₀ y₁ -
        doubleAntiderivBase Q p q r x₁ y₀ + doubleAntiderivBase Q p q r x₀ y₀ := by
  have hy_pos : ∀ y ∈ Set.uIcc y₀ y₁, 0 < y := fun y hy ↦
    lt_of_lt_of_le (lt_min hy₀ hy₁) (Set.mem_Icc.mp hy).1
  have hinner : Set.EqOn
      (fun y ↦ ∫ x in x₀..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r)
      (fun y ↦ y ^ r * innerAntideriv Q p q x₁ y - y ^ r * innerAntideriv Q p q x₀ y)
      (Set.uIcc y₀ y₁) := by
    intro y hy
    have hyne : y ≠ 0 := (hy_pos y hy).ne'
    dsimp only
    rw [intervalIntegral.integral_mul_const,
      integral_quadR2_pow_mul_pow hQ hp hodd q hyne x₀ x₁]
    ring
  rw [intervalIntegral.integral_congr hinner]
  have hi1 : IntervalIntegrable (fun y ↦ y ^ r * innerAntideriv Q p q x₁ y)
      MeasureTheory.volume y₀ y₁ :=
    (continuousOn_y_pow_mul_innerAntideriv hQ hp hodd q r hzeta hx₁.ne'
      hy_pos).intervalIntegrable
  have hi0 : IntervalIntegrable (fun y ↦ y ^ r * innerAntideriv Q p q x₀ y)
      MeasureTheory.volume y₀ y₁ :=
    (continuousOn_y_pow_mul_innerAntideriv hQ hp hodd q r hzeta hx₀.ne'
      hy_pos).intervalIntegrable
  rw [intervalIntegral.integral_sub hi1 hi0]
  have hF1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy ↦ hasDerivAt_doubleAntideriv hQ hp hodd q r hzeta hx₁.ne' (hy_pos y hy).ne') hi1
  have hF0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy ↦ hasDerivAt_doubleAntideriv hQ hp hodd q r hzeta hx₀.ne' (hy_pos y hy).ne') hi0
  rw [hF1, hF0]
  ring

/-- Mixed-partial verification of Proposition 16: for `x ≠ 0, y ≠ 0`, `G(x, y) = y^r I_{p,q}^{(1)}`
satisfies `∂_x G = R^p x^q y^r` and `∂_y (F + cByprod * y^{ζ₀ + 2}) = G`. -/
theorem mixed_partial_doubleAntideriv {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {p : ℤ} (hp : p ≤ -1) (hodd : Odd p) (q r : ℕ) (hzeta : -1 ≤ zetaParam p q r)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    let G : ℝ → ℝ → ℝ := fun s t ↦ t ^ r * innerAntideriv Q p q s t
    HasDerivAt (fun s ↦ G s y) (quadR2 Q x y ^ p * x ^ q * y ^ r) x ∧
      HasDerivAt (fun t ↦ doubleAntiderivBase Q p q r x t +
        cByprod Q p q r * t ^ ((zetaParam p q r + 2).toNat)) (G x y) y := by
  refine ⟨?_, hasDerivAt_doubleAntideriv hQ hp hodd q r hzeta hx hy⟩
  convert (hasDerivAt_innerAntideriv hQ hp hodd q hy).const_mul (y ^ r) using 1
  ring

end Papers.arxiv_2203_11538

end
