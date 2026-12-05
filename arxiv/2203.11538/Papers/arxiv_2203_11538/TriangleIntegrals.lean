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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_11538.DoubleIntegrals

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
# Triangular Outer Double Integrals and Corollary 17 Repairs (Appendix A.2, Part 2b)

Formalization of Corollary 17 of Kanduč (`arXiv:2203.11538`, `BEM3D_singExtraction.tex`,
lines 2334–2365): counterexamples and sharp repair of triangular outer
antiderivatives and definite triangular integrals via `triShiftForm Q`, using standard
Lean axioms.

## Main declarations

- `cor17_wrong_c_hat_disproof`, `cor17_missing_poly_disproof`: Counterexamples to the literal
  `ĉ := a + b + c` parameter and omitted pure-`y` polynomial term in Corollary 17.
- `substTriPoly`, `doubleAntiderivTri`, `hasDerivAt_doubleAntiderivTri`,
  `triSubIntegral_eq_doubleAntideriv`, `doubleAntiderivAtZero`,
  `triTruncIntegral_eq_doubleAntideriv`: Sharp repair of Corollary 17 via `triShiftForm Q`.
-/

public section

namespace Papers.arxiv_2203_11538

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

/-! ### 3. Corollary 17: Counterexamples and Sharp Repair -/

/-- Literal `Q_lit = ⟨1, -6, 9⟩` fails positive definiteness on `Q = ⟨1, -4, 12⟩`. -/
theorem cor17_wrong_c_hat_not_posDef :
    let Q : TauCeti.BinaryQuadraticForm ℝ := ⟨1, -4, 12⟩
    let Q_lit : TauCeti.BinaryQuadraticForm ℝ := ⟨1, -6, 9⟩
    IsPosDefForm Q ∧ ¬ IsPosDefForm Q_lit := by
  intro Q Q_lit
  dsimp only [Q, Q_lit]
  rw [isPosDefForm_iff, isPosDefForm_iff, TauCeti.BinaryQuadraticForm.discrim_def,
    TauCeti.BinaryQuadraticForm.discrim_def, discrim, discrim]
  norm_num

private lemma cor17_cex_quadR2 (y : ℝ) :
    quadR2 (⟨1, -4, 12⟩ : TauCeti.BinaryQuadraticForm ℝ) (1 - y) y =
      Real.sqrt (1 - 6 * y + 17 * y ^ 2) := by
  rw [quadR2_def, TauCeti.BinaryQuadraticForm.eval_def]
  congr 1
  ring

private lemma cor17_cex_isPosDef :
    IsPosDefForm (⟨1, -4, 12⟩ : TauCeti.BinaryQuadraticForm ℝ) :=
  cor17_wrong_c_hat_not_posDef.1

private lemma cor17_cex_target_eq {y : ℝ} (hy : y ≠ 0) :
    y ^ 2 * innerAntideriv ⟨1, -4, 12⟩ (-3) 0 (1 - y) y =
      (1 - 3 * y) / (8 * quadR2 ⟨1, -4, 12⟩ (1 - y) y) := by
  rw [innerAntideriv_zero_of_ne_neg_one _ (by decide), innerAntiderivOddNegZero_def]
  have h1 : ((-(-3 : ℤ) - 1).toNat / 2) = 1 := by decide
  rw [h1, Finset.sum_range_one, Finset.prod_range_zero, Finset.prod_range_one,
    coeffE_def]
  simp only [Nat.cast_zero, mul_zero, add_zero, one_mul]
  have hdiv : (-3 : ℤ) - (-3 + 2 + 0) = (-2 : ℤ) := by decide
  have hy2 : y ^ 2 * y ^ (-2 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hy]
    norm_num
  rw [show (-3 : ℤ) + 2 = -1 by decide, show (-3 : ℤ) - -1 = -2 by decide, zpow_neg_one]
  linear_combination ((2 * (1 - y) + -4 * y) * (16 * quadR2 ⟨1, -4, 12⟩ (1 - y) y)⁻¹) * hy2

private lemma cor17_cex_target_deriv {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) (1 / 3)) :
    HasDerivAt (fun t ↦ t ^ 2 * innerAntideriv ⟨1, -4, 12⟩ (-3) 0 (1 - t) t)
      (-y / quadR2 ⟨1, -4, 12⟩ (1 - y) y ^ 3) y := by
  have hR : quadR2 ⟨1, -4, 12⟩ (1 - y) y ≠ 0 :=
    cor17_cex_isPosDef.quadR2_ne_zero (Or.inr hy.1.ne')
  have hR_d : HasDerivAt (fun t ↦ quadR2 ⟨1, -4, 12⟩ (1 - t) t)
      ((-3 + 17 * y) / quadR2 ⟨1, -4, 12⟩ (1 - y) y) y := by
    rw [show (fun t ↦ quadR2 ⟨1, -4, 12⟩ (1 - t) t) =
      fun t ↦ quadR2 (triShiftForm ⟨1, -4, 12⟩) 1 t from
      funext fun t ↦ (triShiftForm_quadR2 _ t).symm]
    have h := hasDerivAt_quadR2_y cor17_cex_isPosDef.triShift (x := 1) (y := y) (Or.inl one_ne_zero)
    rw [triShiftForm_b, triShiftForm_c, triShiftForm_quadR2] at h
    convert h using 1
    ring
  have hquot : HasDerivAt (fun t ↦ (1 - 3 * t) / (8 * quadR2 ⟨1, -4, 12⟩ (1 - t) t))
      (-y / quadR2 ⟨1, -4, 12⟩ (1 - y) y ^ 3) y := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 - 3 * t) (-3) y := by
      convert (hasDerivAt_const y (1 : ℝ)).fun_sub ((hasDerivAt_id' y).const_mul 3) using 1
      ring
    convert hnum.div (hR_d.const_mul 8) (mul_ne_zero (by norm_num) hR) using 1
    have hRsq : quadR2 ⟨1, -4, 12⟩ (1 - y) y ^ 2 = 1 - 6 * y + 17 * y ^ 2 := by
      rw [cor17_cex_isPosDef.quadR2_sq, TauCeti.BinaryQuadraticForm.eval_def]
      ring
    field_simp [hR]
    linear_combination 3 * hRsq
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
  exact cor17_cex_target_eq ht.1.ne'

private lemma cor17_cex_log_second_deriv {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) (1 / 3)) :
    HasDerivAt
      (fun t ↦ innerAntiderivNegOneZero ⟨1, -4, 12⟩ (1 - t) t +
        (1 - 1 / quadR2 (triShiftForm ⟨1, -4, 12⟩) 1 t))
      (1 / y - 1 / (y * quadR2 ⟨1, -4, 12⟩ (1 - y) y) +
        (-3 + 17 * y) / quadR2 ⟨1, -4, 12⟩ (1 - y) y ^ 3) y := by
  have hR : quadR2 ⟨1, -4, 12⟩ (1 - y) y ≠ 0 :=
    cor17_cex_isPosDef.quadR2_ne_zero (Or.inr hy.1.ne')
  have hR_d : HasDerivAt (fun t ↦ quadR2 (triShiftForm ⟨1, -4, 12⟩) 1 t)
      ((-3 + 17 * y) / quadR2 ⟨1, -4, 12⟩ (1 - y) y) y := by
    have h := hasDerivAt_quadR2_y cor17_cex_isPosDef.triShift (x := 1) (y := y) (Or.inl one_ne_zero)
    rw [triShiftForm_b, triShiftForm_c, triShiftForm_quadR2] at h
    convert h using 1
    ring
  have hinv := (HasDerivAt.inv hR_d (by rw [triShiftForm_quadR2]; exact hR))
  have h1 := hasDerivAt_triLog cor17_cex_isPosDef hy.1.ne'
  have h2 := (hasDerivAt_const y (1 : ℝ)).fun_sub hinv
  convert h1.fun_add h2 using 1
  · ext t; simp [triShiftForm_quadR2, div_eq_mul_inv]
  · simp_rw [triShiftForm_quadR2]
    rw [Real.sqrt_one, one_mul]
    field_simp [hR, hy.1.ne']
    ring

private lemma cor17_cex_log_first_deriv {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t ↦ t * innerAntiderivNegOneZero ⟨1, -4, 12⟩ (1 - t) t)
      (innerAntiderivNegOneZero ⟨1, -4, 12⟩ (1 - y) y +
        (1 - 1 / quadR2 (triShiftForm ⟨1, -4, 12⟩) 1 y)) y := by
  have hR : quadR2 (triShiftForm ⟨1, -4, 12⟩) 1 y ≠ 0 :=
    cor17_cex_isPosDef.triShift.quadR2_ne_zero (Or.inl one_ne_zero)
  have hmul := (hasDerivAt_id' y).fun_mul (hasDerivAt_triLog cor17_cex_isPosDef hy)
  convert hmul using 1
  rw [show (⟨1, -4, 12⟩ : TauCeti.BinaryQuadraticForm ℝ).a = 1 from rfl, Real.sqrt_one, one_mul]
  field_simp [hy, hR]

/-- Concrete counterexample to literal `ĉ := a + b + c` in Corollary 17 using `outerAntideriv`:
for `Q = ⟨1, -4, 12⟩`, `Q_lit = ⟨1, -6, 9⟩`, even WITH `pHat = -1` and `c₁ y` included, no linear
combination differentiates to `y² I_{-3,0}^{(1)}|_{x=1-y}` on `(0, 1/3)`. -/
theorem cor17_wrong_c_hat_concrete_disproof :
    let Q : TauCeti.BinaryQuadraticForm ℝ := ⟨1, -4, 12⟩
    let Q_lit : TauCeti.BinaryQuadraticForm ℝ := ⟨1, -6, 9⟩
    ¬ ∃ (c₀ c₁ : ℝ) (d : ℕ → ℝ),
      ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 3),
        HasDerivAt
          (fun t ↦ c₀ * t * innerAntiderivNegOneZero Q (1 - t) t + c₁ * t +
            ∑ rHat ∈ Finset.range 3, d rHat * outerAntideriv Q_lit (-1) rHat 1 t)
          (y ^ 2 * innerAntideriv Q (-3) 0 (1 - y) y) y := by
  intro Q Q_lit
  rintro ⟨c₀, c₁, d, hF⟩
  dsimp only [Q, Q_lit] at hF
  have hlog0 : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 3),
      innerAntiderivNegOneZero (formSwap Q_lit) t 1 = 0 := by
    intro t ht
    have hR : quadR2 (formSwap Q_lit) t 1 = 1 - 3 * t := by
      rw [quadR2_def, TauCeti.BinaryQuadraticForm.eval_def, formSwap_a, formSwap_b, formSwap_c]
      have hnn : 0 ≤ 1 - 3 * t := by linarith [ht.2]
      rw [show (9 : ℝ) * t ^ 2 + -6 * t * 1 + 1 * 1 ^ 2 = (1 - 3 * t) ^ 2 by ring,
        Real.sqrt_sq hnn]
    rw [innerAntiderivNegOneZero_def, formSwap_a, formSwap_b, hR]
    have h0 : 2 * Real.sqrt 9 * (1 - 3 * t) + 2 * 9 * t + -6 * 1 = 0 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
    rw [h0, Real.log_zero, mul_zero]
  have hsum_eq : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 3),
      ∑ rHat ∈ Finset.range 3, d rHat * outerAntideriv Q_lit (-1) rHat 1 t =
        d 1 * ((1 - 3 * t) / 9) + d 2 * ((1 - 2 * t - 3 * t ^ 2) / 18) := by
    intro t ht
    have hR : quadR2 (formSwap Q_lit) t 1 = 1 - 3 * t := by
      rw [quadR2_def, TauCeti.BinaryQuadraticForm.eval_def, formSwap_a, formSwap_b, formSwap_c]
      rw [show (9 : ℝ) * t ^ 2 + -6 * t * 1 + 1 * 1 ^ 2 = (1 - 3 * t) ^ 2 by ring,
        Real.sqrt_sq (by linarith [ht.2])]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      outerAntideriv_neg_one, outerAntiderivNegOne_def, innerAntiderivNegOne_zero, hlog0 t ht,
      innerAntiderivNegOne_one, innerAntiderivNegOne_add_two, formSwap_a, formSwap_b,
      formSwap_c, hR]
    ring
  have hderiv1 : ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 3),
      HasDerivAt
        (fun t ↦ c₀ * t * innerAntiderivNegOneZero ⟨1, -4, 12⟩ (1 - t) t + c₁ * t +
          ∑ rHat ∈ Finset.range 3, d rHat * outerAntideriv Q_lit (-1) rHat 1 t)
        (c₀ * (innerAntiderivNegOneZero ⟨1, -4, 12⟩ (1 - y) y +
          (1 - 1 / quadR2 (triShiftForm ⟨1, -4, 12⟩) 1 y)) + c₁ +
          (-d 1 / 3 + d 2 * (-2 - 6 * y) / 18)) y := by
    intro y hy
    have hp : HasDerivAt (fun t ↦ d 1 * ((1 - 3 * t) / 9) + d 2 * ((1 - 2 * t - 3 * t ^ 2) / 18))
        (-d 1 / 3 + d 2 * (-2 - 6 * y) / 18) y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - 3 * t) / 9) (-1 / 3) y := by
        convert ((hasDerivAt_const y (1 : ℝ)).fun_sub
          ((hasDerivAt_id' y).const_mul 3)).div_const 9 using 1
        ring
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 - 2 * t - 3 * t ^ 2) / 18) ((-2 - 6 * y) / 18) y := by
        convert (((hasDerivAt_const y (1 : ℝ)).fun_sub
          ((hasDerivAt_id' y).const_mul 2)).fun_sub
          ((hasDerivAt_pow 2 y).const_mul 3)).div_const 18 using 1
        ring
      convert (h1.const_mul (d 1)).fun_add (h2.const_mul (d 2)) using 1
      ring
    have hev : (fun t ↦ c₀ * t * innerAntiderivNegOneZero ⟨1, -4, 12⟩ (1 - t) t + c₁ * t +
        ∑ rHat ∈ Finset.range 3, d rHat * outerAntideriv Q_lit (-1) rHat 1 t) =ᶠ[nhds y]
      fun t ↦ c₀ * (t * innerAntiderivNegOneZero ⟨1, -4, 12⟩ (1 - t) t) + c₁ * t +
        (d 1 * ((1 - 3 * t) / 9) + d 2 * ((1 - 2 * t - 3 * t ^ 2) / 18)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
      rw [hsum_eq t ht]
      ring
    have hsum_d := (((cor17_cex_log_first_deriv hy.1.ne').const_mul c₀).fun_add
      ((hasDerivAt_id' y).const_mul c₁)).fun_add hp
    simpa [mul_one] using hsum_d.congr_of_eventuallyEq hev
  have hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 3),
      c₀ * (1 / y - 1 / (y * quadR2 ⟨1, -4, 12⟩ (1 - y) y) +
        (-3 + 17 * y) / quadR2 ⟨1, -4, 12⟩ (1 - y) y ^ 3) - d 2 / 3 =
        -y / quadR2 ⟨1, -4, 12⟩ (1 - y) y ^ 3 := by
    intro y hy
    have hpoly_d : HasDerivAt (fun t ↦ c₁ + (-d 1 / 3 + d 2 * (-2 - 6 * t) / 18)) (-d 2 / 3) y := by
      have ht : HasDerivAt (fun t : ℝ ↦ -d 1 / 3 + d 2 * (-2 - 6 * t) / 18) (-d 2 / 3) y := by
        convert (((hasDerivAt_const y (-2 : ℝ)).fun_sub
          ((hasDerivAt_id' y).const_mul 6)).const_mul (d 2)).div_const 18 |>.const_add
          (-d 1 / 3) using 1
        ring
      convert (hasDerivAt_const y c₁).fun_add ht using 1
      ring
    have hexpr : HasDerivAt
        (fun t ↦ c₀ * (innerAntiderivNegOneZero ⟨1, -4, 12⟩ (1 - t) t +
            (1 - 1 / quadR2 (triShiftForm ⟨1, -4, 12⟩) 1 t)) +
          c₁ + (-d 1 / 3 + d 2 * (-2 - 6 * t) / 18))
        (c₀ * (1 / y - 1 / (y * quadR2 ⟨1, -4, 12⟩ (1 - y) y) +
            (-3 + 17 * y) / quadR2 ⟨1, -4, 12⟩ (1 - y) y ^ 3) - d 2 / 3) y := by
      convert ((cor17_cex_log_second_deriv hy).const_mul c₀).fun_add hpoly_d using 1
      · ext t; ring
      · ring
    exact eq_of_hasDerivAt_Ioo hy hderiv1 hF hexpr (cor17_cex_target_deriv hy)
  have e1 := hd2 (1 / 4) (by norm_num)
  have e2 := hd2 (2 / 13) (by norm_num)
  have e3 := hd2 (3 / 26) (by norm_num)
  have r1 : quadR2 ⟨1, -4, 12⟩ (1 - 1 / 4) (1 / 4) = 3 / 4 := by
    rw [cor17_cex_quadR2, show (1 - 6 * (1 / 4 : ℝ) + 17 * (1 / 4) ^ 2) = (3 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have r2 : quadR2 ⟨1, -4, 12⟩ (1 - 2 / 13) (2 / 13) = 9 / 13 := by
    rw [cor17_cex_quadR2,
      show (1 - 6 * (2 / 13 : ℝ) + 17 * (2 / 13) ^ 2) = (9 / 13) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have r3 : quadR2 ⟨1, -4, 12⟩ (1 - 3 / 26) (3 / 26) = 19 / 26 := by
    rw [cor17_cex_quadR2,
      show (1 - 6 * (3 / 26 : ℝ) + 17 * (3 / 26) ^ 2) = (19 / 26) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [r1] at e1; rw [r2] at e2; rw [r3] at e3
  norm_num at e1 e2 e3
  linarith

/-- Stronger abstract counterexample to literal `ĉ := a + b + c` in Corollary 17: even for ANY
antiderivative family `I_lit : ℕ → ℝ → ℝ` of `y^{rHat} R(Q_lit, (1, y))^{-1}` on `(0, 1/3)`,
and WITH `pHat = -1` and `c₁ y` included, no linear combination has derivative
`y² I_{-3,0}^{(1)}|_{x=1-y}`. -/
theorem cor17_wrong_c_hat_disproof :
    let Q : TauCeti.BinaryQuadraticForm ℝ := ⟨1, -4, 12⟩
    let Q_lit : TauCeti.BinaryQuadraticForm ℝ := ⟨1, -6, 9⟩
    ¬ ∃ (I_lit : ℕ → ℝ → ℝ) (c₀ c₁ : ℝ) (d : ℕ → ℝ),
      (∀ rHat ∈ Finset.range 3, ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 3),
        HasDerivAt (I_lit rHat) (quadR2 Q_lit 1 y ^ (-1 : ℤ) * y ^ rHat) y) ∧
      (∀ y ∈ Set.Ioo (0 : ℝ) (1 / 3),
        HasDerivAt
          (fun t ↦ c₀ * t * innerAntiderivNegOneZero Q (1 - t) t + c₁ * t +
            ∑ rHat ∈ Finset.range 3, d rHat * I_lit rHat t)
          (y ^ 2 * innerAntideriv Q (-3) 0 (1 - y) y) y) := by
  intro Q Q_lit
  rintro ⟨I_lit, c₀, c₁, d, hI, hF⟩
  dsimp only [Q, Q_lit] at hI hF
  have hR_lit : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 3), quadR2 ⟨1, -6, 9⟩ 1 t = 1 - 3 * t := by
    intro t ht
    rw [quadR2_def, TauCeti.BinaryQuadraticForm.eval_def]
    rw [show (1 : ℝ) * 1 ^ 2 + -6 * 1 * t + 9 * t ^ 2 = (1 - 3 * t) ^ 2 by ring,
      Real.sqrt_sq (by linarith [ht.2])]
  have hderiv1 : ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 3),
      HasDerivAt
        (fun t ↦ c₀ * t * innerAntiderivNegOneZero ⟨1, -4, 12⟩ (1 - t) t + c₁ * t +
          ∑ rHat ∈ Finset.range 3, d rHat * I_lit rHat t)
        (c₀ * (innerAntiderivNegOneZero ⟨1, -4, 12⟩ (1 - y) y +
          (1 - 1 / quadR2 (triShiftForm ⟨1, -4, 12⟩) 1 y)) + c₁ +
          (d 0 + d 1 * y + d 2 * y ^ 2) / (1 - 3 * y)) y := by
    intro y hy
    have hsum : HasDerivAt (fun t ↦ ∑ rHat ∈ Finset.range 3, d rHat * I_lit rHat t)
        ((d 0 + d 1 * y + d 2 * y ^ 2) / (1 - 3 * y)) y := by
      have hs := HasDerivAt.fun_sum fun rHat hrHat ↦ (hI rHat hrHat y hy).const_mul (d rHat)
      convert hs using 1
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        zpow_neg_one, pow_zero, pow_one]
      rw [hR_lit y hy]
      have h13 : 1 - 3 * y ≠ 0 := by linarith [hy.2]
      field_simp [h13]
    have hlog := (cor17_cex_log_first_deriv hy.1.ne').const_mul c₀
    convert (hlog.fun_add ((hasDerivAt_id' y).const_mul c₁)).fun_add hsum using 1
    · ext t; ring
    · ring
  have hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 3),
      c₀ * (1 / y - 1 / (y * quadR2 ⟨1, -4, 12⟩ (1 - y) y) +
        (-3 + 17 * y) / quadR2 ⟨1, -4, 12⟩ (1 - y) y ^ 3) +
        (3 * d 0 + d 1) * (1 / (1 - 3 * y) ^ 2) +
        d 2 * ((2 * y - 3 * y ^ 2) / (1 - 3 * y) ^ 2) =
        -y / quadR2 ⟨1, -4, 12⟩ (1 - y) y ^ 3 := by
    intro y hy
    have h13 : 1 - 3 * y ≠ 0 := by linarith [hy.2]
    have hrat : HasDerivAt (fun t ↦ (d 0 + d 1 * t + d 2 * t ^ 2) / (1 - 3 * t))
        (((3 * d 0 + d 1) + d 2 * (2 * y - 3 * y ^ 2)) / (1 - 3 * y) ^ 2) y := by
      have hnum : HasDerivAt (fun t : ℝ ↦ d 0 + d 1 * t + d 2 * t ^ 2)
          (d 1 + 2 * d 2 * y) y := by
        have h1 := (hasDerivAt_const y (d 0)).fun_add ((hasDerivAt_id' y).const_mul (d 1))
        convert h1.fun_add ((hasDerivAt_pow 2 y).const_mul (d 2)) using 1
        ring
      have hden : HasDerivAt (fun t : ℝ ↦ 1 - 3 * t) (-3) y := by
        convert (hasDerivAt_const y (1 : ℝ)).fun_sub ((hasDerivAt_id' y).const_mul 3) using 1
        ring
      convert hnum.div hden h13 using 1
      ring
    have hexpr : HasDerivAt
        (fun t ↦ c₀ * (innerAntiderivNegOneZero ⟨1, -4, 12⟩ (1 - t) t +
            (1 - 1 / quadR2 (triShiftForm ⟨1, -4, 12⟩) 1 t)) +
          c₁ + (d 0 + d 1 * t + d 2 * t ^ 2) / (1 - 3 * t))
        (c₀ * (1 / y - 1 / (y * quadR2 ⟨1, -4, 12⟩ (1 - y) y) +
            (-3 + 17 * y) / quadR2 ⟨1, -4, 12⟩ (1 - y) y ^ 3) +
          ((3 * d 0 + d 1) + d 2 * (2 * y - 3 * y ^ 2)) / (1 - 3 * y) ^ 2) y := by
      convert (((cor17_cex_log_second_deriv hy).const_mul c₀).fun_add
        (hasDerivAt_const y c₁)).fun_add hrat using 1
      ring
    have heq := eq_of_hasDerivAt_Ioo hy hderiv1 hF hexpr (cor17_cex_target_deriv hy)
    convert heq using 1
    field_simp [h13]
    ring
  have e1 := hd2 (1 / 4) (by norm_num)
  have e2 := hd2 (2 / 13) (by norm_num)
  have e3 := hd2 (3 / 26) (by norm_num)
  have e4 := hd2 (3 / 16) (by norm_num)
  have r1 : quadR2 ⟨1, -4, 12⟩ (1 - 1 / 4) (1 / 4) = 3 / 4 := by
    rw [cor17_cex_quadR2, show (1 - 6 * (1 / 4 : ℝ) + 17 * (1 / 4) ^ 2) = (3 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have r2 : quadR2 ⟨1, -4, 12⟩ (1 - 2 / 13) (2 / 13) = 9 / 13 := by
    rw [cor17_cex_quadR2,
      show (1 - 6 * (2 / 13 : ℝ) + 17 * (2 / 13) ^ 2) = (9 / 13) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have r3 : quadR2 ⟨1, -4, 12⟩ (1 - 3 / 26) (3 / 26) = 19 / 26 := by
    rw [cor17_cex_quadR2,
      show (1 - 6 * (3 / 26 : ℝ) + 17 * (3 / 26) ^ 2) = (19 / 26) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have r4 : quadR2 ⟨1, -4, 12⟩ (1 - 3 / 16) (3 / 16) = 11 / 16 := by
    rw [cor17_cex_quadR2,
      show (1 - 6 * (3 / 16 : ℝ) + 17 * (3 / 16) ^ 2) = (11 / 16) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [r1] at e1; rw [r2] at e2; rw [r3] at e3; rw [r4] at e4
  norm_num at e1 e2 e3 e4
  linarith

/-- Counterexample for the omitted pure-`y` monomial term `y^{ζ₀ + 2}` in literal Corollary 17:
at `Q = ⟨1, 0, 1⟩`, `p = -1, q = 0, r = 0`, even with `Q̂ = triShiftForm Q` and
`pHat = -1` included,
no combination without `y^{ζ₀ + 2}` differentiates to `I_{-1,0}^{(1)}|_{x=1-y}` on `(0, 1)`. -/
theorem cor17_missing_poly_disproof :
    let Q : TauCeti.BinaryQuadraticForm ℝ := ⟨1, 0, 1⟩
    let Qhat := triShiftForm Q
    ¬ ∃ (c₀ d₀ d₁ C : ℝ),
      ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt
          (fun t ↦ c₀ * t * innerAntiderivNegOneZero Q (1 - t) t +
            d₀ * outerAntideriv Qhat (-1) 0 1 t +
            d₁ * outerAntideriv Qhat (-1) 1 1 t + C)
          (innerAntideriv Q (-1) 0 (1 - y) y) y := by
  intro Q Qhat
  rintro ⟨c₀, d₀, d₁, C, hF⟩
  have hQhat : IsPosDefForm Qhat := stdForm_isPosDef.triShift
  have hQhat_R : ∀ y : ℝ, quadR2 Qhat 1 y = Real.sqrt (1 - 2 * y + 2 * y ^ 2) := by
    intro y
    rw [show Qhat = triShiftForm ⟨1, 0, 1⟩ from rfl, triShiftForm_quadR2, quadR2_def,
      TauCeti.BinaryQuadraticForm.eval_def]
    congr 1
    ring
  have hderiv1 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt
        (fun t ↦ c₀ * t * innerAntiderivNegOneZero Q (1 - t) t +
          d₀ * outerAntideriv Qhat (-1) 0 1 t + d₁ * outerAntideriv Qhat (-1) 1 1 t + C)
        (c₀ * (innerAntiderivNegOneZero Q (1 - y) y + (1 - 1 / quadR2 Qhat 1 y)) +
          (d₀ + d₁ * y) / quadR2 Qhat 1 y) y := by
    intro y hy
    have hR : quadR2 Qhat 1 y ≠ 0 := hQhat.quadR2_ne_zero (Or.inl one_ne_zero)
    have hlog : HasDerivAt (fun t ↦ c₀ * t * innerAntiderivNegOneZero Q (1 - t) t)
        (c₀ * (innerAntiderivNegOneZero Q (1 - y) y + (1 - 1 / quadR2 Qhat 1 y))) y := by
      have hm := (hasDerivAt_id' y).fun_mul (hasDerivAt_triLog stdForm_isPosDef hy.1.ne')
      have hdt := hm.const_mul c₀
      convert hdt using 1
      · ext t; ring
      · dsimp only [Q, Qhat]
        rw [Real.sqrt_one, one_mul]
        field_simp [hy.1.ne', hR]
    have hd0 :=
      (hasDerivAt_outerAntideriv_neg_one hQhat 0 (Or.inl one_ne_zero) (y := y)).const_mul d₀
    have hd1 :=
      (hasDerivAt_outerAntideriv_neg_one hQhat 1 (Or.inl one_ne_zero) (y := y)).const_mul d₁
    convert ((hlog.fun_add hd0).fun_add hd1).fun_add (hasDerivAt_const y C) using 1
    rw [zpow_neg_one, pow_zero, pow_one]
    ring
  have hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      c₀ * (1 / y - 1 / (y * quadR2 Qhat 1 y) + (-1 + 2 * y) / quadR2 Qhat 1 y ^ 3) +
        d₀ * ((1 - 2 * y) / quadR2 Qhat 1 y ^ 3) +
        d₁ * ((1 - y) / quadR2 Qhat 1 y ^ 3) =
        1 / y - 1 / (y * quadR2 Qhat 1 y) := by
    intro y hy
    have hR : quadR2 Qhat 1 y ≠ 0 := hQhat.quadR2_ne_zero (Or.inl one_ne_zero)
    have hR_d : HasDerivAt (fun t ↦ quadR2 Qhat 1 t) ((-1 + 2 * y) / quadR2 Qhat 1 y) y := by
      have h := hasDerivAt_quadR2_y hQhat (x := 1) (y := y) (Or.inl one_ne_zero)
      rw [triShiftForm_b, triShiftForm_c] at h
      convert h using 1
      ring
    have hinv := HasDerivAt.inv hR_d hR
    have h1 : HasDerivAt
        (fun t ↦ c₀ * (innerAntiderivNegOneZero Q (1 - t) t + (1 - 1 / quadR2 Qhat 1 t)))
        (c₀ * (1 / y - 1 / (y * quadR2 Qhat 1 y) + (-1 + 2 * y) / quadR2 Qhat 1 y ^ 3)) y := by
      have hsub := (hasDerivAt_const y (1 : ℝ)).fun_sub hinv
      have hadd := (hasDerivAt_triLog stdForm_isPosDef hy.1.ne').fun_add hsub
      convert hadd.const_mul c₀ using 1
      · ext t; simp only [Q, div_eq_mul_inv, one_mul]; rfl
      · dsimp only [Q, Qhat]
        rw [Real.sqrt_one, one_mul]
        field_simp [hR, hy.1.ne']
        ring
    have h2 : HasDerivAt (fun t ↦ (d₀ + d₁ * t) / quadR2 Qhat 1 t)
        (d₀ * ((1 - 2 * y) / quadR2 Qhat 1 y ^ 3) + d₁ * ((1 - y) / quadR2 Qhat 1 y ^ 3)) y := by
      have hnum : HasDerivAt (fun t : ℝ ↦ d₀ + d₁ * t) d₁ y := by
        convert (hasDerivAt_const y d₀).fun_add ((hasDerivAt_id' y).const_mul d₁) using 1
        ring
      have hRsq : quadR2 Qhat 1 y ^ 2 = 1 - 2 * y + 2 * y ^ 2 := by
        rw [hQhat.quadR2_sq, TauCeti.BinaryQuadraticForm.eval_def, triShiftForm_a,
          triShiftForm_b, triShiftForm_c]
        ring
      convert hnum.div hR_d hR using 1
      field_simp [hR]
      linear_combination -d₁ * hRsq
    have htarg : HasDerivAt (fun t ↦ innerAntideriv Q (-1) 0 (1 - t) t)
        (1 / y - 1 / (y * quadR2 Qhat 1 y)) y := by
      rw [show (fun t ↦ innerAntideriv Q (-1) 0 (1 - t) t) =
        fun t ↦ innerAntiderivNegOneZero Q (1 - t) t from funext fun t ↦ by
        rw [innerAntideriv_neg_one, innerAntiderivNegOne_zero]]
      convert hasDerivAt_triLog stdForm_isPosDef hy.1.ne' using 1
      dsimp only [Q, Qhat]
      rw [Real.sqrt_one, one_mul]
    have hF' : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt
          (fun s ↦ c₀ * s * innerAntiderivNegOneZero Q (1 - s) s +
            d₀ * outerAntideriv Qhat (-1) 0 1 s + d₁ * outerAntideriv Qhat (-1) 1 1 s + C)
          (innerAntideriv Q (-1) 0 (1 - t) t) t := hF
    have h12 : HasDerivAt
        (fun t ↦ c₀ * (innerAntiderivNegOneZero Q (1 - t) t + (1 - 1 / quadR2 Qhat 1 t)) +
          (d₀ + d₁ * t) / quadR2 Qhat 1 t)
        (c₀ * (1 / y - 1 / (y * quadR2 Qhat 1 y) + (-1 + 2 * y) / quadR2 Qhat 1 y ^ 3) +
          d₀ * ((1 - 2 * y) / quadR2 Qhat 1 y ^ 3) +
          d₁ * ((1 - y) / quadR2 Qhat 1 y ^ 3)) y := by
      convert h1.fun_add h2 using 1
      ring
    exact eq_of_hasDerivAt_Ioo hy hderiv1 hF' h12 htarg
  have e1 := hd2 (3 / 7) (by norm_num)
  have e2 := hd2 (4 / 7) (by norm_num)
  have e3 := hd2 (5 / 17) (by norm_num)
  have r1 : quadR2 Qhat 1 (3 / 7) = 5 / 7 := by
    rw [hQhat_R, show (1 - 2 * (3 / 7 : ℝ) + 2 * (3 / 7) ^ 2) = (5 / 7) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have r2 : quadR2 Qhat 1 (4 / 7) = 5 / 7 := by
    rw [hQhat_R, show (1 - 2 * (4 / 7 : ℝ) + 2 * (4 / 7) ^ 2) = (5 / 7) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have r3 : quadR2 Qhat 1 (5 / 17) = 13 / 17 := by
    rw [hQhat_R, show (1 - 2 * (5 / 17 : ℝ) + 2 * (5 / 17) ^ 2) = (13 / 17) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [r1] at e1; rw [r2] at e2; rw [r3] at e3
  norm_num at e1 e2 e3
  have hc₀ : c₀ = 1 := by linarith
  have hd₀ : d₀ = 1 := by linarith
  have hd₁ : d₁ = 0 := by linarith
  have h12 := (hderiv1 (1 / 2) (by norm_num)).unique (hF (1 / 2) (by norm_num))
  rw [hc₀, hd₀, hd₁, innerAntideriv_neg_one, innerAntiderivNegOne_zero] at h12
  have hR12 : quadR2 Qhat 1 (1 / 2) ≠ 0 := hQhat.quadR2_ne_zero (Or.inl one_ne_zero)
  field_simp [hR12] at h12
  ring_nf at h12
  linarith [hQhat.quadR2_pos (x := 1) (y := 1 / 2) (Or.inl one_ne_zero)]

/-- Univariate substitution `X₀ ↦ 1 - X`, `X₁ ↦ X` into a bivariate polynomial. -/
noncomputable def substTriPoly (H : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval ![1 - Polynomial.X, Polynomial.X] H

lemma substTriPoly_def (H : MvPolynomial (Fin 2) ℝ) :
    substTriPoly H = MvPolynomial.aeval ![1 - Polynomial.X, Polynomial.X] H := by rfl

lemma substTriPoly_eval (H : MvPolynomial (Fin 2) ℝ) (y : ℝ) :
    Polynomial.eval y (substTriPoly H) = MvPolynomial.eval ![1 - y, y] H := by
  rw [substTriPoly_def]
  induction H using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp [hp]
    · simp [hp]

lemma natDegree_substTriPoly_le {H : MvPolynomial (Fin 2) ℝ} {D : ℕ}
    (hH : H.IsHomogeneous D) : (substTriPoly H).natDegree ≤ D := by
  rw [substTriPoly_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hmdeg : m 0 + m 1 = D := by
    have h1 : m.degree = D := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hm) (hH.coeff_eq_zero hne)
    rw [← Fin.sum_univ_two, ← Finset.sum_subset (Finset.subset_univ m.support)
      (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
    exact h1
  rw [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  calc (Polynomial.C (H.coeff m) *
        ((1 - Polynomial.X : Polynomial ℝ) ^ m 0 * (Polynomial.X : Polynomial ℝ) ^ m 1)).natDegree
      ≤ ((1 - Polynomial.X : Polynomial ℝ) ^ m 0 *
          (Polynomial.X : Polynomial ℝ) ^ m 1).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
    _ ≤ ((1 - Polynomial.X : Polynomial ℝ) ^ m 0).natDegree +
          ((Polynomial.X : Polynomial ℝ) ^ m 1).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ m 0 * (1 - Polynomial.X : Polynomial ℝ).natDegree +
          m 1 * (Polynomial.X : Polynomial ℝ).natDegree :=
        Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
    _ ≤ m 0 * 1 + m 1 * 1 := by
        have h1 : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
          simp
        have h2 : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := Polynomial.natDegree_X_le
        exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = D := by omega

/-- Coefficient of `outerAntideriv (triShiftForm Q) pHat rHat 1 y` in repaired Corollary 17. -/
noncomputable def cTriPoly (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (pHat : ℤ) (rHat : ℕ) : ℝ :=
  (substTriPoly (oddPoly Q p q r pHat)).coeff rHat +
    if pHat = -1 ∧ rHat = (zetaParam p q r + 1).toNat then cLog Q p q r else 0

lemma cTriPoly_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ) (pHat : ℤ) (rHat : ℕ) :
    cTriPoly Q p q r pHat rHat =
      (substTriPoly (oddPoly Q p q r pHat)).coeff rHat +
        if pHat = -1 ∧ rHat = (zetaParam p q r + 1).toNat then cLog Q p q r else 0 := by rfl

/-- Repaired triangular outer antiderivative `F_{p,q,r}^{[t]}(y)` in Corollary 17. -/
noncomputable def doubleAntiderivTri (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    (q r : ℕ) (y : ℝ) : ℝ :=
  cLog Q p q r * y ^ ((zetaParam p q r + 2).toNat) * innerAntiderivNegOneZero Q (1 - y) y +
    cByprod Q p q r * y ^ ((zetaParam p q r + 2).toNat) +
    ∑ pHat ∈ oddExponentSet p,
      ∑ rHat ∈ Finset.range ((zetaParam p q r - pHat + 1).toNat + 1),
        cTriPoly Q p q r pHat rHat * outerAntideriv (triShiftForm Q) pHat rHat 1 y

lemma doubleAntiderivTri_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ) (y : ℝ) :
    doubleAntiderivTri Q p q r y =
      cLog Q p q r * y ^ ((zetaParam p q r + 2).toNat) * innerAntiderivNegOneZero Q (1 - y) y +
        cByprod Q p q r * y ^ ((zetaParam p q r + 2).toNat) +
        ∑ pHat ∈ oddExponentSet p,
          ∑ rHat ∈ Finset.range ((zetaParam p q r - pHat + 1).toNat + 1),
            cTriPoly Q p q r pHat rHat * outerAntideriv (triShiftForm Q) pHat rHat 1 y := by rfl

/-- Exact `y`-antiderivative identity for repaired Corollary 17 (`y ≠ 0`). -/
theorem hasDerivAt_doubleAntiderivTri {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {p : ℤ} (hp : p ≤ -1) (hodd : Odd p) (q r : ℕ) (hzeta : -1 ≤ zetaParam p q r)
    {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (doubleAntiderivTri Q p q r) (y ^ r * innerAntideriv Q p q (1 - y) y) y := by
  set k : ℕ := (zetaParam p q r + 1).toNat
  have hk1 : k + 1 = (zetaParam p q r + 2).toNat := by omega
  have hk_real : (k : ℝ) + 1 = (zetaParam p q r : ℝ) + 2 := by
    have : ((k : ℕ) : ℤ) = zetaParam p q r + 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast (by omega : (k : ℤ) + 1 = zetaParam p q r + 2)
  have hm1 : (-1 : ℤ) ∈ oddExponentSet p :=
    mem_oddExponentSet.mpr ⟨min_le_right _ _, le_rfl, by decide⟩
  have hsplit_sum : ∀ t : ℝ,
      ∑ pHat ∈ oddExponentSet p,
        ∑ rHat ∈ Finset.range ((zetaParam p q r - pHat + 1).toNat + 1),
          cTriPoly Q p q r pHat rHat * outerAntideriv (triShiftForm Q) pHat rHat 1 t =
      (∑ pHat ∈ oddExponentSet p,
        ∑ rHat ∈ Finset.range ((zetaParam p q r - pHat + 1).toNat + 1),
          (substTriPoly (oddPoly Q p q r pHat)).coeff rHat *
            outerAntideriv (triShiftForm Q) pHat rHat 1 t) +
        cLog Q p q r * outerAntideriv (triShiftForm Q) (-1) k 1 t := by
    intro t
    simp_rw [cTriPoly_def, add_mul, Finset.sum_add_distrib]
    congr 1
    have hinner : ∀ pHat ∈ oddExponentSet p,
        (∑ rHat ∈ Finset.range ((zetaParam p q r - pHat + 1).toNat + 1),
          (if pHat = -1 ∧ rHat = k then cLog Q p q r else 0) *
            outerAntideriv (triShiftForm Q) pHat rHat 1 t) =
        if pHat = -1 then cLog Q p q r * outerAntideriv (triShiftForm Q) (-1) k 1 t else 0 := by
      intro pHat _
      split_ifs with hpHat
      · subst hpHat
        rw [show (zetaParam p q r - -1 + 1).toNat = k + 1 by omega]
        rw [show (∑ rHat ∈ Finset.range (k + 1 + 1),
            (if (-1 : ℤ) = -1 ∧ rHat = k then cLog Q p q r else 0) *
              outerAntideriv (triShiftForm Q) (-1) rHat 1 t) =
            ∑ rHat ∈ Finset.range (k + 1 + 1),
              if rHat = k then cLog Q p q r * outerAntideriv (triShiftForm Q) (-1) rHat 1 t
              else 0 from
          Finset.sum_congr rfl fun rHat _ ↦ by
            simp only [true_and, ite_mul, zero_mul]]
        have hmem_k : k ∈ Finset.range (k + 1 + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_ite_eq']
        simp [hmem_k]
      · exact Finset.sum_eq_zero fun rHat _ ↦ by simp [hpHat]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp [hm1]
  have hlog : HasDerivAt
      (fun t ↦ cLog Q p q r * t ^ (k + 1) * innerAntiderivNegOneZero Q (1 - t) t +
        cByprod Q p q r * t ^ (k + 1) +
        cLog Q p q r * outerAntideriv (triShiftForm Q) (-1) k 1 t)
      (logCoeff Q p q r * y ^ k * innerAntiderivNegOneZero Q (1 - y) y) y := by
    have hibp := (hasDerivAt_pow_mul_triLog hQ k y).const_mul (logCoeff Q p q r)
    have hsqa : Real.sqrt Q.a ≠ 0 := (Real.sqrt_pos.mpr hQ.a_pos).ne'
    have hzeta2 : (zetaParam p q r : ℝ) + 2 ≠ 0 := by rw [← hk_real]; positivity
    convert hibp using 1
    · ext t
      rw [cByprod_def, cLog_def, hk_real]
      field_simp [hzeta2, hsqa]
      ring
    · ring
  have hpoly : HasDerivAt
      (fun t ↦ ∑ pHat ∈ oddExponentSet p,
        ∑ rHat ∈ Finset.range ((zetaParam p q r - pHat + 1).toNat + 1),
          (substTriPoly (oddPoly Q p q r pHat)).coeff rHat *
            outerAntideriv (triShiftForm Q) pHat rHat 1 t)
      (∑ pHat ∈ oddExponentSet p,
        quadR2 Q (1 - y) y ^ pHat * MvPolynomial.eval ![1 - y, y] (oddPoly Q p q r pHat)) y := by
    refine HasDerivAt.fun_sum fun pHat hpHat ↦ ?_
    have hpHatm := mem_oddExponentSet.mp hpHat
    have hdeg : (substTriPoly (oddPoly Q p q r pHat)).natDegree <
        (zetaParam p q r - pHat + 1).toNat + 1 :=
      Nat.lt_succ_of_le
        (natDegree_substTriPoly_le (isHomogeneous_oddPoly Q q p r hp hodd hzeta pHat))
    have hev := Polynomial.eval_eq_sum_range' hdeg y
    rw [substTriPoly_eval] at hev
    rw [hev, Finset.mul_sum, ← triShiftForm_quadR2]
    refine HasDerivAt.fun_sum fun rHat _ ↦ ?_
    have hd := (hasDerivAt_outerAntideriv hQ.triShift hpHatm.2.1 hpHatm.2.2 rHat
      one_ne_zero (y := y)).const_mul
      ((substTriPoly (oddPoly Q p q r pHat)).coeff rHat)
    convert hd using 1
    ring
  rw [show doubleAntiderivTri Q p q r =
      fun t ↦ (cLog Q p q r * t ^ (k + 1) * innerAntiderivNegOneZero Q (1 - t) t +
        cByprod Q p q r * t ^ (k + 1) +
        cLog Q p q r * outerAntideriv (triShiftForm Q) (-1) k 1 t) +
        ∑ pHat ∈ oddExponentSet p,
          ∑ rHat ∈ Finset.range ((zetaParam p q r - pHat + 1).toNat + 1),
            (substTriPoly (oddPoly Q p q r pHat)).coeff rHat *
              outerAntideriv (triShiftForm Q) pHat rHat 1 t from by
    ext t
    rw [doubleAntiderivTri_def, hsplit_sum, hk1]
    ring]
  rw [y_pow_mul_innerAntideriv_eq hQ q p r hp hodd hzeta hy]
  exact hlog.fun_add hpoly

private lemma continuousOn_y_pow_mul_innerAntideriv_tri {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {p : ℤ} (hp : p ≤ -1) (hodd : Odd p) (q r : ℕ)
    (hzeta : -1 ≤ zetaParam p q r) {s : Set ℝ} (hs : ∀ y ∈ s, 0 < y) :
    ContinuousOn (fun y ↦ y ^ r * innerAntideriv Q p q (1 - y) y) s := by
  have hlog_cont : ContinuousOn (fun y ↦ innerAntiderivNegOneZero Q (1 - y) y) s := by
    intro y hy
    exact (hasDerivAt_triLog hQ (hs y hy).ne').continuousAt.continuousWithinAt
  have hR_cont : Continuous (fun y ↦ quadR2 (triShiftForm Q) 1 y) := by
    rw [show (fun y ↦ quadR2 (triShiftForm Q) 1 y) =
      fun y ↦ Real.sqrt ((triShiftForm Q).a * 1 ^ 2 +
        (triShiftForm Q).b * 1 * y + (triShiftForm Q).c * y ^ 2)
      from funext fun y ↦ by rw [quadR2_def, TauCeti.BinaryQuadraticForm.eval_def]]
    fun_prop
  have hp_cont : ContinuousOn (fun y ↦
      logCoeff Q p q r * y ^ ((zetaParam p q r + 1).toNat) * innerAntiderivNegOneZero Q (1 - y) y +
        ∑ pHat ∈ oddExponentSet p,
          quadR2 (triShiftForm Q) 1 y ^ pHat *
            MvPolynomial.eval ![1 - y, y] (oddPoly Q p q r pHat)) s := by
    refine ((continuous_const.mul (continuous_pow _)).continuousOn.mul hlog_cont).add ?_
    refine Continuous.continuousOn (continuous_finsetSum _ fun pHat _ ↦ ?_)
    refine (hR_cont.zpow₀ pHat fun _ ↦
      Or.inl (hQ.triShift.quadR2_ne_zero (Or.inl one_ne_zero))).mul ?_
    simp_rw [MvPolynomial.eval_eq']
    refine continuous_finsetSum _ fun m _ ↦ continuous_const.mul ?_
    simp_rw [Fin.prod_univ_two]
    exact ((continuous_const.sub continuous_id).pow _).mul (continuous_pow _)
  refine hp_cont.congr fun y hy ↦ ?_
  dsimp only
  rw [y_pow_mul_innerAntideriv_eq hQ q p r hp hodd hzeta (hs y hy).ne', triShiftForm_quadR2]

/-- Definite sub-triangle integral identity `∫_{y₀}^{y₁} ∫_{x₀}^{1-y} R^p x^q y^r dx dy`. -/
theorem triSubIntegral_eq_doubleAntideriv {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {p : ℤ} (hp : p ≤ -1) (hodd : Odd p) (q r : ℕ)
    (hzeta : -1 ≤ zetaParam p q r) {x₀ y₀ y₁ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) :
    ∫ y in y₀..y₁, ∫ x in x₀..(1 - y), quadR2 Q x y ^ p * x ^ q * y ^ r =
      (doubleAntiderivTri Q p q r y₁ - doubleAntiderivBase Q p q r x₀ y₁ -
        cByprod Q p q r * y₁ ^ ((zetaParam p q r + 2).toNat)) -
      (doubleAntiderivTri Q p q r y₀ - doubleAntiderivBase Q p q r x₀ y₀ -
        cByprod Q p q r * y₀ ^ ((zetaParam p q r + 2).toNat)) := by
  have hy_pos : ∀ y ∈ Set.uIcc y₀ y₁, 0 < y := fun y hy ↦
    lt_of_lt_of_le (lt_min hy₀ hy₁) (Set.mem_Icc.mp hy).1
  have hinner : Set.EqOn
      (fun y ↦ ∫ x in x₀..(1 - y), quadR2 Q x y ^ p * x ^ q * y ^ r)
      (fun y ↦ y ^ r * innerAntideriv Q p q (1 - y) y - y ^ r * innerAntideriv Q p q x₀ y)
      (Set.uIcc y₀ y₁) := by
    intro y hy
    dsimp only
    rw [intervalIntegral.integral_mul_const,
      integral_quadR2_pow_mul_pow hQ hp hodd q (hy_pos y hy).ne' x₀ (1 - y)]
    ring
  rw [intervalIntegral.integral_congr hinner]
  have hi1 : IntervalIntegrable (fun y ↦ y ^ r * innerAntideriv Q p q (1 - y) y)
      MeasureTheory.volume y₀ y₁ :=
    (continuousOn_y_pow_mul_innerAntideriv_tri hQ hp hodd q r hzeta hy_pos).intervalIntegrable
  have hi0 : IntervalIntegrable (fun y ↦ y ^ r * innerAntideriv Q p q x₀ y)
      MeasureTheory.volume y₀ y₁ :=
    (continuousOn_y_pow_mul_innerAntideriv hQ hp hodd q r hzeta hx₀.ne' hy_pos).intervalIntegrable
  rw [intervalIntegral.integral_sub hi1 hi0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hasDerivAt_doubleAntiderivTri hQ hp hodd q r hzeta (hy_pos y hy).ne') hi1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hasDerivAt_doubleAntideriv hQ hp hodd q r hzeta hx₀.ne' (hy_pos y hy).ne') hi0]
  ring

/-- Closed-form `y`-antiderivative of `y^r I_{p,q}^{(1)}(0, y)` for `y > 0`. -/
noncomputable def doubleAntiderivAtZero (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    (q r : ℕ) (y : ℝ) : ℝ :=
  let k := (zetaParam p q r + 1).toNat
  let A₀ := logCoeff Q p q r / Real.sqrt Q.a
  let B₀ :=
    A₀ * Real.log (2 * Real.sqrt Q.a * Real.sqrt Q.c + Q.b) +
      ∑ pHat ∈ oddExponentSet p,
        Real.sqrt Q.c ^ pHat * MvPolynomial.eval ![0, 1] (oddPoly Q p q r pHat)
  (A₀ / ((k : ℝ) + 1)) * y ^ (k + 1) * Real.log y +
    ((B₀ - A₀ / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) * y ^ (k + 1)

lemma doubleAntiderivAtZero_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (y : ℝ) :
    doubleAntiderivAtZero Q p q r y =
      let k := (zetaParam p q r + 1).toNat
      let A₀ := logCoeff Q p q r / Real.sqrt Q.a
      let B₀ :=
        A₀ * Real.log (2 * Real.sqrt Q.a * Real.sqrt Q.c + Q.b) +
          ∑ pHat ∈ oddExponentSet p,
            Real.sqrt Q.c ^ pHat * MvPolynomial.eval ![0, 1] (oddPoly Q p q r pHat)
      (A₀ / ((k : ℝ) + 1)) * y ^ (k + 1) * Real.log y +
        ((B₀ - A₀ / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) * y ^ (k + 1) := by rfl

private lemma y_pow_mul_innerAntideriv_at_zero {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {p : ℤ} (hp : p ≤ -1) (hodd : Odd p) (q r : ℕ)
    (hzeta : -1 ≤ zetaParam p q r) {y : ℝ} (hy : 0 < y) :
    let k := (zetaParam p q r + 1).toNat
    let A₀ := logCoeff Q p q r / Real.sqrt Q.a
    let B₀ :=
      A₀ * Real.log (2 * Real.sqrt Q.a * Real.sqrt Q.c + Q.b) +
        ∑ pHat ∈ oddExponentSet p,
          Real.sqrt Q.c ^ pHat * MvPolynomial.eval ![0, 1] (oddPoly Q p q r pHat)
    y ^ r * innerAntideriv Q p q 0 y = A₀ * y ^ k * Real.log y + B₀ * y ^ k := by
  rw [y_pow_mul_innerAntideriv_eq hQ q p r hp hodd hzeta hy.ne']
  have hR0 : quadR2 Q 0 y = Real.sqrt Q.c * y := by
    rw [quadR2_def, TauCeti.BinaryQuadraticForm.eval_def]
    simp [Real.sqrt_mul hQ.c_pos.le, Real.sqrt_sq hy.le]
  have hpos : 0 < 2 * Real.sqrt Q.a * Real.sqrt Q.c + Q.b := by
    have hsq : Q.b ^ 2 < (2 * Real.sqrt Q.a * Real.sqrt Q.c) ^ 2 := by
      calc Q.b ^ 2 < 4 * Q.a * Q.c := by linarith [hQ.four_a_c_sub_b_sq_pos]
        _ = 4 * Real.sqrt Q.a ^ 2 * Real.sqrt Q.c ^ 2 := by
            rw [Real.sq_sqrt hQ.a_pos.le, Real.sq_sqrt hQ.c_pos.le]
        _ = (2 * Real.sqrt Q.a * Real.sqrt Q.c) ^ 2 := by ring
    by_contra h
    have hle : (2 * Real.sqrt Q.a * Real.sqrt Q.c) ^ 2 ≤ (-Q.b) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith [show (-Q.b) ^ 2 = Q.b ^ 2 by ring]
  have hlog : innerAntiderivNegOneZero Q 0 y =
      (1 / Real.sqrt Q.a) * (Real.log (2 * Real.sqrt Q.a * Real.sqrt Q.c + Q.b) + Real.log y) := by
    rw [innerAntiderivNegOneZero_def, hR0,
      show 2 * Real.sqrt Q.a * (Real.sqrt Q.c * y) + 2 * Q.a * 0 + Q.b * y =
        (2 * Real.sqrt Q.a * Real.sqrt Q.c + Q.b) * y by ring,
      Real.log_mul hpos.ne' hy.ne']
  have hsum : ∑ pHat ∈ oddExponentSet p,
        quadR2 Q 0 y ^ pHat * MvPolynomial.eval ![0, y] (oddPoly Q p q r pHat) =
      (∑ pHat ∈ oddExponentSet p,
        Real.sqrt Q.c ^ pHat * MvPolynomial.eval ![0, 1] (oddPoly Q p q r pHat)) *
        y ^ ((zetaParam p q r + 1).toNat) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun pHat hpHat ↦ ?_
    have hpHatm := mem_oddExponentSet.mp hpHat
    have hD : (zetaParam p q r - pHat + 1).toNat = ((zetaParam p q r - pHat + 1) : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    have hhom := eval_isHomogeneous_smul (isHomogeneous_oddPoly Q q p r hp hodd hzeta pHat) y
      (mkVec2 0 1)
    have hleft : (fun i ↦ (y • mkVec2 0 1) i) = ![0, y] := by
      ext i; fin_cases i <;> simp
    have hright : (fun i ↦ mkVec2 0 1 i) = ![0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hleft, hright] at hhom
    rw [hR0, mul_zpow, hhom, ← zpow_natCast, ← zpow_natCast]
    have hyz : y ^ pHat * y ^ (((zetaParam p q r - pHat + 1).toNat : ℕ) : ℤ) =
        y ^ (((zetaParam p q r + 1).toNat : ℕ) : ℤ) := by
      rw [← zpow_add₀ hy.ne', hD, Int.toNat_of_nonneg (by omega)]
      congr 1
      omega
    calc Real.sqrt Q.c ^ pHat * y ^ pHat *
          (y ^ (((zetaParam p q r - pHat + 1).toNat : ℕ) : ℤ) *
            MvPolynomial.eval ![0, 1] (oddPoly Q p q r pHat))
        = Real.sqrt Q.c ^ pHat * MvPolynomial.eval ![0, 1] (oddPoly Q p q r pHat) *
            (y ^ pHat * y ^ (((zetaParam p q r - pHat + 1).toNat : ℕ) : ℤ)) := by ring
      _ = _ := by rw [hyz]
  rw [hlog, hsum]
  ring

/-- `y`-derivative of `doubleAntiderivAtZero Q p q r` equals `y^r I_{p,q}^{(1)}(0, y)` (`y > 0`). -/
theorem hasDerivAt_doubleAntiderivAtZero {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {p : ℤ} (hp : p ≤ -1) (hodd : Odd p) (q r : ℕ)
    (hzeta : -1 ≤ zetaParam p q r) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (doubleAntiderivAtZero Q p q r) (y ^ r * innerAntideriv Q p q 0 y) y := by
  set k := (zetaParam p q r + 1).toNat
  set A₀ := logCoeff Q p q r / Real.sqrt Q.a
  set B₀ := A₀ * Real.log (2 * Real.sqrt Q.a * Real.sqrt Q.c + Q.b) +
    ∑ pHat ∈ oddExponentSet p,
      Real.sqrt Q.c ^ pHat * MvPolynomial.eval ![0, 1] (oddPoly Q p q r pHat)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ (A₀ / ((k : ℝ) + 1)) * t ^ (k + 1) * Real.log t)
      (A₀ * y ^ k * Real.log y + (A₀ / ((k : ℝ) + 1)) * y ^ k) y := by
    have hp := ((hasDerivAt_pow (k + 1) y).const_mul (A₀ / ((k : ℝ) + 1))).fun_mul
      (Real.hasDerivAt_log hy.ne')
    convert hp using 1
    push_cast
    rw [pow_succ]
    field_simp [hk1, hy.ne']
  have h2 : HasDerivAt (fun t : ℝ ↦ ((B₀ - A₀ / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) * t ^ (k + 1))
      ((B₀ - A₀ / ((k : ℝ) + 1)) * y ^ k) y := by
    convert (hasDerivAt_pow (k + 1) y).const_mul ((B₀ - A₀ / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) using 1
    push_cast
    field_simp [hk1]
  rw [show doubleAntiderivAtZero Q p q r =
    fun t ↦ (A₀ / ((k : ℝ) + 1)) * t ^ (k + 1) * Real.log t +
      ((B₀ - A₀ / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) * t ^ (k + 1) from
    funext fun t ↦ doubleAntiderivAtZero_def Q p q r t]
  rw [y_pow_mul_innerAntideriv_at_zero hQ hp hodd q r hzeta hy]
  convert h1.fun_add h2 using 1
  ring

/-- Definite truncated-triangle integral identity `∫_{y₀}^{y₁} ∫_{0}^{1-y} R^p x^q y^r dx dy`. -/
theorem triTruncIntegral_eq_doubleAntideriv {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {p : ℤ} (hp : p ≤ -1) (hodd : Odd p) (q r : ℕ)
    (hzeta : -1 ≤ zetaParam p q r) {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) :
    ∫ y in y₀..y₁, ∫ x in (0 : ℝ)..(1 - y), quadR2 Q x y ^ p * x ^ q * y ^ r =
      (doubleAntiderivTri Q p q r y₁ - doubleAntiderivTri Q p q r y₀) -
        (doubleAntiderivAtZero Q p q r y₁ - doubleAntiderivAtZero Q p q r y₀) := by
  have hy_pos : ∀ y ∈ Set.uIcc y₀ y₁, 0 < y := fun y hy ↦
    lt_of_lt_of_le (lt_min hy₀ hy₁) (Set.mem_Icc.mp hy).1
  have hinner : Set.EqOn
      (fun y ↦ ∫ x in (0 : ℝ)..(1 - y), quadR2 Q x y ^ p * x ^ q * y ^ r)
      (fun y ↦ y ^ r * innerAntideriv Q p q (1 - y) y - y ^ r * innerAntideriv Q p q 0 y)
      (Set.uIcc y₀ y₁) := by
    intro y hy
    dsimp only
    rw [intervalIntegral.integral_mul_const,
      integral_quadR2_pow_mul_pow hQ hp hodd q (hy_pos y hy).ne' 0 (1 - y)]
    ring
  rw [intervalIntegral.integral_congr hinner]
  have hi1 : IntervalIntegrable (fun y ↦ y ^ r * innerAntideriv Q p q (1 - y) y)
      MeasureTheory.volume y₀ y₁ :=
    (continuousOn_y_pow_mul_innerAntideriv_tri hQ hp hodd q r hzeta hy_pos).intervalIntegrable
  have hi0 : IntervalIntegrable (fun y ↦ y ^ r * innerAntideriv Q p q 0 y)
      MeasureTheory.volume y₀ y₁ := by
    set k := (zetaParam p q r + 1).toNat
    set A₀ := logCoeff Q p q r / Real.sqrt Q.a
    set B₀ := A₀ * Real.log (2 * Real.sqrt Q.a * Real.sqrt Q.c + Q.b) +
      ∑ pHat ∈ oddExponentSet p,
        Real.sqrt Q.c ^ pHat * MvPolynomial.eval ![0, 1] (oddPoly Q p q r pHat)
    have hc : ContinuousOn (fun y ↦ A₀ * y ^ k * Real.log y + B₀ * y ^ k) (Set.uIcc y₀ y₁) := by
      intro y hy
      have hl : ContinuousAt Real.log y := Real.continuousAt_log (hy_pos y hy).ne'
      exact (((continuous_const.mul (continuous_pow k)).continuousAt.mul hl).add
        (continuous_const.mul (continuous_pow k)).continuousAt).continuousWithinAt
    have hcont : ContinuousOn (fun y ↦ y ^ r * innerAntideriv Q p q 0 y) (Set.uIcc y₀ y₁) :=
      hc.congr fun y hy ↦ y_pow_mul_innerAntideriv_at_zero hQ hp hodd q r hzeta (hy_pos y hy)
    exact hcont.intervalIntegrable
  rw [intervalIntegral.integral_sub hi1 hi0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hasDerivAt_doubleAntiderivTri hQ hp hodd q r hzeta (hy_pos y hy).ne') hi1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hasDerivAt_doubleAntiderivAtZero hQ hp hodd q r hzeta (hy_pos y hy)) hi0]

end Papers.arxiv_2203_11538

end
