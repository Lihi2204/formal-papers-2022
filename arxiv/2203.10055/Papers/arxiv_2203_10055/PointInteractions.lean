module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Time evolution of
   superoscillations for the Schr\"odinger equation in $\mathbb{R}\setminus\{0\}$",
   arXiv:2203.10055 (v1), https://arxiv.org/abs/2203.10055. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10055.Defs
public import Papers.arxiv_2203_10055.PointInteractionKernel
public import Papers.arxiv_2203_10055.PointInteractionModel
import PaperLib.Analysis.SpecialFunctions.ComplexErfc
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Arbitrary Point Interactions at the Origin (Proposition 5.3)

This module completes the formalization of Subsection 5.2 (*Arbitrary point interactions*,
`main.tex:1030-1142`) of Peter Schlosser, *Time evolution of superoscillations for the Schrödinger
equation in `ℝ \ {0}`*, `arXiv:2203.10055v1`, verifying the transmission condition across all
matrix regimes (`Case I`, `Case II`, `Case III`), proving Proposition 5.3
(`prop_point_interaction_greensAssumptions`), and exhibiting a counterexample to the literal
Case I weight signs printed in `main.tex:1066`.

## Main declarations

* `Papers.«arxiv-2203.10055».prop_point_interaction_greensAssumptions`: Proposition 5.3.
* `Papers.«arxiv-2203.10055».not_satisfiesTransmission_pointInteractionGreenLiteralTypo`: formal
  counterexample refuting the literal Case I weight signs in `main.tex:1066`.

## Source correspondence

* `main.tex:1078-1142` (Proposition 5.3) — `prop_point_interaction_greensAssumptions`

## Formalization notes

In `main.tex:1066` (Case I, `Re(α) ≠ -cos ϕ`), `μ_±^{(x,y)}` is printed as
`+(ω_± / 2) (Θ(x y) + η^{(x,y)})`, missing the overall minus sign and the `-η^{(x,y)}` sign in
`μ_-^{(x,y)}`. Theorem `not_satisfiesTransmission_pointInteractionGreenLiteralTypo` proves the
literal Case I formula fails the transmission condition already at `ϕ = π / 2`, `α = 1`, `β = 0`.
-/

public section

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped Topology Real Interval Matrix ComplexConjugate

namespace Papers.arxiv_2203_10055

/-! ### Weight symmetry, norms, and matrix transmission across Cases I–III -/

private lemma pointMu_congr_signs (ϕ : ℝ) (α β : ℂ) {x₁ x₂ y₁ y₂ : ℝ}
    (hx : 0 < x₁ ↔ 0 < x₂) (hxn : x₁ < 0 ↔ x₂ < 0)
    (hy : 0 < y₁ ↔ 0 < y₂) (hyn : y₁ < 0 ↔ y₂ < 0) :
    pointMuPlus ϕ α β x₁ y₁ = pointMuPlus ϕ α β x₂ y₂ ∧
      pointMuMinus ϕ α β x₁ y₁ = pointMuMinus ϕ α β x₂ y₂ ∧
      pointMuZero ϕ α β x₁ y₁ = pointMuZero ϕ α β x₂ y₂ := by
  have hpos : 0 < x₁ * y₁ ↔ 0 < x₂ * y₂ := by simp only [mul_pos_iff, hx, hxn, hy, hyn]
  have hneg : x₁ * y₁ < 0 ↔ x₂ * y₂ < 0 := by simp only [mul_neg_iff, hx, hxn, hy, hyn]
  have hnpos : 0 < -(x₁ * y₁) ↔ 0 < -(x₂ * y₂) := by simpa only [neg_pos] using hneg
  simp only [pointMuPlus_def, pointMuMinus_def, pointMuZero_def, pointEta_def, heavisideStep_def,
    realSign_def, hx, hxn, hy, hyn, hpos, hneg, hnpos, and_self]

private lemma pointMu_sign_eq (ϕ : ℝ) (α β : ℂ) {x y : ℝ} (hx : x ≠ 0) :
    pointMuPlus ϕ α β x y =
        (if 0 < x then pointMuPlus ϕ α β 1 y else pointMuPlus ϕ α β (-1) y) ∧
      pointMuMinus ϕ α β x y =
        (if 0 < x then pointMuMinus ϕ α β 1 y else pointMuMinus ϕ α β (-1) y) ∧
      pointMuZero ϕ α β x y =
        (if 0 < x then pointMuZero ϕ α β 1 y else pointMuZero ϕ α β (-1) y) := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hm := pointMu_congr_signs ϕ α β (x₁ := x) (x₂ := -1) (y₁ := y) (y₂ := y)
      (by simp [not_lt.mpr h.le]) (by simp [h]) Iff.rfl Iff.rfl
    simp [not_lt.mpr h.le, hm]
  · have hp := pointMu_congr_signs ϕ α β (x₁ := x) (x₂ := 1) (y₁ := y) (y₂ := y)
      (by simp [h]) (by simp [not_lt.mpr h.le]) Iff.rfl Iff.rfl
    simp [h, hp]

private lemma pointMu_y_eq (ϕ : ℝ) (α β : ℂ) {x y : ℝ} (hy : y ≠ 0) :
    pointMuPlus ϕ α β x y =
        (if 0 < y then pointMuPlus ϕ α β x 1 else pointMuPlus ϕ α β x (-1)) ∧
      pointMuMinus ϕ α β x y =
        (if 0 < y then pointMuMinus ϕ α β x 1 else pointMuMinus ϕ α β x (-1)) ∧
      pointMuZero ϕ α β x y =
        (if 0 < y then pointMuZero ϕ α β x 1 else pointMuZero ϕ α β x (-1)) := by
  rcases lt_or_gt_of_ne hy with h | h
  · have hm := pointMu_congr_signs ϕ α β (x₁ := x) (x₂ := x) (y₁ := y) (y₂ := -1)
      Iff.rfl Iff.rfl (by simp [not_lt.mpr h.le]) (by simp [h])
    simp [not_lt.mpr h.le, hm]
  · have hp := pointMu_congr_signs ϕ α β (x₁ := x) (x₂ := x) (y₁ := y) (y₂ := 1)
      Iff.rfl Iff.rfl (by simp [h]) (by simp [not_lt.mpr h.le])
    simp [h, hp]

private lemma pointInteractionGreen_eq_combo (ϕ : ℝ) (α β : ℂ) (t : ℝ) {x y : ℝ} (hx : x ≠ 0) :
    pointInteractionGreen ϕ α β t x y =
      pointLinearCombo (pointOmegaPlus ϕ α) (pointOmegaMinus ϕ α)
        (pointMuPlus ϕ α β 1 y) (pointMuPlus ϕ α β (-1) y)
        (pointMuMinus ϕ α β 1 y) (pointMuMinus ϕ α β (-1) y)
        (pointMuZero ϕ α β 1 y) (pointMuZero ϕ α β (-1) y) t x ((|y| : ℝ) : ℂ) (y : ℂ) := by
  obtain ⟨hp, hm, hz⟩ := pointMu_sign_eq ϕ α β hx
  rw [pointInteractionGreen_def, pointLinearCombo_def, hp, hm, hz,
    pointKernelG1_def, pointKernelG1_def, pointKernelG0_def, pointKernelFree_def]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, div_eq_mul_inv, mul_assoc]; ring

private lemma pointInteractionGreen_eq_combo_of_x (ϕ : ℝ) (α β : ℂ) (t : ℝ) {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    pointInteractionGreen ϕ α β t x y =
      if 0 < y then
        pointLinearCombo (pointOmegaPlus ϕ α) (pointOmegaMinus ϕ α)
          (pointMuPlus ϕ α β 1 1) (pointMuPlus ϕ α β (-1) 1)
          (pointMuMinus ϕ α β 1 1) (pointMuMinus ϕ α β (-1) 1)
          (pointMuZero ϕ α β 1 1) (pointMuZero ϕ α β (-1) 1) t x (y : ℂ) (y : ℂ)
      else
        pointLinearCombo (pointOmegaPlus ϕ α) (pointOmegaMinus ϕ α)
          (pointMuPlus ϕ α β 1 (-1)) (pointMuPlus ϕ α β (-1) (-1))
          (pointMuMinus ϕ α β 1 (-1)) (pointMuMinus ϕ α β (-1) (-1))
          (pointMuZero ϕ α β 1 (-1)) (pointMuZero ϕ α β (-1) (-1)) t x ((-y : ℝ) : ℂ) (y : ℂ) := by
  have hsp := pointMu_y_eq ϕ α β (x := 1) hy
  have hsn := pointMu_y_eq ϕ α β (x := -1) hy
  rcases lt_or_gt_of_ne hy with hyn | hyp
  · rw [ite_eq_right (not_lt.mpr hyn.le), pointInteractionGreen_eq_combo ϕ α β t hx,
      abs_of_neg hyn]
    simp [not_lt.mpr hyn.le, hsp.1, hsp.2.1, hsp.2.2, hsn.1, hsn.2.1, hsn.2.2]
  · rw [ite_eq_left hyp, pointInteractionGreen_eq_combo ϕ α β t hx, abs_of_pos hyp]
    simp [hyp, hsp.1, hsp.2.1, hsp.2.2, hsn.1, hsn.2.1, hsn.2.2]

private lemma norm_pointEta_le_one {α β : ℂ} (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (x y : ℝ) :
    ‖pointEta α β x y‖ ≤ 1 := by
  by_cases h1 : |α.re| = 1
  · simp [pointEta_def, h1]
  · have hsq : α.re ^ 2 + α.im ^ 2 + ‖β‖ ^ 2 = 1 := by
      have ha : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      linarith [hαβ]
    have hre_lt : α.re ^ 2 < 1 := lt_of_le_of_ne
      (by nlinarith [sq_nonneg α.im, norm_nonneg β])
      (fun h ↦ h1 (by simpa [sq_eq_one_iff, abs_eq] using h))
    have hnum_le : ‖if 0 < x ∧ 0 < y then -(α.im : ℂ)
        else if 0 < x ∧ y < 0 then -Complex.I * conj β
        else if x < 0 ∧ 0 < y then Complex.I * β
        else if x < 0 ∧ y < 0 then (α.im : ℂ) else 0‖ ≤ Real.sqrt (1 - α.re ^ 2) := by
      have hαim : |α.im| ≤ Real.sqrt (1 - α.re ^ 2) :=
        Real.abs_le_sqrt (by nlinarith [sq_nonneg α.im, norm_nonneg β])
      have hβ : ‖β‖ ≤ Real.sqrt (1 - α.re ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg β)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg α.im])
      split_ifs <;> simp [hαim, hβ]
    rw [pointEta_def, ite_eq_right h1, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
    exact (mul_le_mul_of_nonneg_left hnum_le (by positivity)).trans_eq
      (inv_mul_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr hre_lt)).ne')

private lemma norm_pointMu_le (ϕ : ℝ) {α β : ℂ} (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (x y : ℝ) :
    ‖pointMuPlus ϕ α β x y‖ ≤ |pointOmegaPlus ϕ α| + 1 ∧
      ‖pointMuMinus ϕ α β x y‖ ≤ |pointOmegaMinus ϕ α| + 1 ∧
      ‖pointMuZero ϕ α β x y‖ ≤ 2 := by
  have heta := norm_pointEta_le_one hαβ x y
  have hth : ∀ u : ℝ, ‖(heavisideStep u : ℂ)‖ ≤ 1 := fun u ↦ by
    by_cases hu : 0 < u <;> simp [heavisideStep_def, hu]
  have hsgn : ‖(realSign (x * y) : ℂ)‖ ≤ 1 := by
    rcases lt_trichotomy (x * y) 0 with h | h | h <;> simp [realSign_def, h]
  refine ⟨?_, ?_, ?_⟩
  · rw [pointMuPlus_def]; split_ifs
    · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
      have hsum : ‖(heavisideStep (x * y) : ℂ) + pointEta α β x y‖ ≤ 2 :=
        (norm_add_le _ _).trans (by linarith [hth (x * y), heta])
      have hprod := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ |pointOmegaPlus ϕ α| / 2)
      linarith [abs_nonneg (pointOmegaPlus ϕ α)]
    · rw [norm_zero]; positivity
  · rw [pointMuMinus_def]; split_ifs
    · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
      have hdiff : ‖(heavisideStep (x * y) : ℂ) - pointEta α β x y‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [hth (x * y), heta])
      have hprod := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ |pointOmegaMinus ϕ α| / 2)
      linarith [abs_nonneg (pointOmegaMinus ϕ α)]
    · rw [norm_zero]; positivity
  · rw [pointMuZero_def]; split_ifs
    · exact hsgn.trans (by norm_num)
    · exact (norm_sub_le _ _).trans (by linarith [hth (-(x * y))])
    · norm_num

private lemma complex_re_add_im_parts (α : ℂ) :
    α = (α.re : ℂ) + Complex.I * (α.im : ℂ) ∧
      conj α = (α.re : ℂ) - Complex.I * (α.im : ℂ) :=
  ⟨by apply Complex.ext <;> simp, by apply Complex.ext <;> simp⟩

private lemma pointMatrix_dichotomy {ϕ : ℝ} (hϕ : ϕ ∈ Ico 0 Real.pi) {α β : ℂ}
    (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    let M := 1 - unitaryPointMatrix ϕ α β
    let N := Complex.I • (1 + unitaryPointMatrix ϕ α β)
    (M ≠ 0 ∧ N = 0 ∧ α.re = -Real.cos ϕ ∧ α.re = -1 ∧ ϕ = 0 ∧ α = -1 ∧ β = 0) ∨ N ≠ 0 := by
  intro M N
  have hexp_eq : Complex.exp (Complex.I * (ϕ : ℂ)) =
      (Real.cos ϕ : ℂ) + Complex.I * (Real.sin ϕ : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  set ar := α.re; set ai := α.im
  have hα_re : α = (ar : ℂ) + Complex.I * (ai : ℂ) := (complex_re_add_im_parts α).1
  have hconj_re : conj α = (ar : ℂ) - Complex.I * (ai : ℂ) := (complex_re_add_im_parts α).2
  have hαβ_real : ar ^ 2 + ai ^ 2 + β.re ^ 2 + β.im ^ 2 = 1 := by
    have ha : ‖α‖ ^ 2 = ar ^ 2 + ai ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hb : ‖β‖ ^ 2 = β.re ^ 2 + β.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    linarith [hαβ]
  by_cases hIII : ar = -Real.cos ϕ ∧ ar = -1
  · left
    have hcos1 : Real.cos ϕ = 1 := by linarith [hIII.1, hIII.2]
    have hϕ0 : ϕ = 0 := (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [hϕ.1, Real.pi_pos]) (by linarith [hϕ.2, Real.pi_pos])).mp hcos1
    have hsq : ai ^ 2 + β.re ^ 2 + β.im ^ 2 = 0 := by nlinarith [hIII.2, hαβ_real]
    have him : ai = 0 := by nlinarith [sq_nonneg ai, sq_nonneg β.re, sq_nonneg β.im]
    have hbre : β.re = 0 := by nlinarith [sq_nonneg ai, sq_nonneg β.re, sq_nonneg β.im]
    have hbim : β.im = 0 := by nlinarith [sq_nonneg ai, sq_nonneg β.re, sq_nonneg β.im]
    have hβ0 : β = 0 := Complex.ext hbre hbim
    have hα_eq : α = -1 := by rw [hα_re, hIII.2, him]; norm_num
    have hN0 : N = 0 := by
      dsimp only [N]; rw [unitaryPointMatrix_def, hϕ0, hα_eq, hβ0]; ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hM0 : M ≠ 0 := fun h ↦ by
      have h00 := congrFun (congrFun h 0) 0
      dsimp only [M] at h00; rw [unitaryPointMatrix_def, hϕ0, hα_eq] at h00; norm_num at h00
    exact ⟨hM0, hN0, hIII.1, hIII.2, hϕ0, hα_eq, hβ0⟩
  · right; intro hN
    have h1J : 1 + unitaryPointMatrix ϕ α β = 0 :=
      smul_right_injective _ Complex.I_ne_zero (by simpa [N] using hN)
    have h00 := congrFun (congrFun h1J 0) 0
    have h11 := congrFun (congrFun h1J 1) 1
    have h10 := congrFun (congrFun h1J 1) 0
    simp only [unitaryPointMatrix_def, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne Fin.zero_ne_one.symm, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, zero_add, Matrix.zero_apply]
      at h00 h11 h10
    have hexp0 : Complex.exp (Complex.I * (ϕ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hβ0 : β = 0 := mul_left_cancel₀ hexp0 (by simpa using h10)
    have hα_conj : α = conj α := mul_left_cancel₀ hexp0 (by linear_combination h00 - h11)
    have him0 : ai = 0 := by
      have h := congrArg Complex.im hα_conj; simp only [Complex.conj_im] at h; linarith
    have hre_sq : ar ^ 2 = 1 := by
      have hb0 : β.re = 0 ∧ β.im = 0 :=
        ⟨by simpa using congrArg Complex.re hβ0, by simpa using congrArg Complex.im hβ0⟩
      nlinarith [hαβ_real, him0, hb0.1, hb0.2]
    rcases sq_eq_one_iff.mp hre_sq with hpos1 | hneg1
    · have hα1 : α = 1 := by rw [hα_re, hpos1, him0]; norm_num
      rw [hα1, mul_one, hexp_eq] at h00
      have hcosm1 : Real.cos ϕ = -1 := by
        have hre : 1 + Real.cos ϕ = 0 := by
          have := congrArg Complex.re h00
          simpa [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re] using this
        linarith
      have hlt := Real.strictAntiOn_cos ⟨hϕ.1, hϕ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hϕ.2
      rw [Real.cos_pi, hcosm1] at hlt; exact lt_irrefl (-1 : ℝ) hlt
    · have hαm1 : α = -1 := by rw [hα_re, hneg1, him0]; norm_num
      rw [hαm1, mul_neg_one, hexp_eq] at h00
      have hre : 1 - Real.cos ϕ = 0 := by
        have := congrArg Complex.re h00
        simpa [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re,
          sub_eq_add_neg] using this
      exact hIII ⟨by linarith [hneg1], hneg1⟩

private lemma point_eig_caseI (ϕ : ℝ) (α : ℂ) {ω s : ℝ} (hden : Real.cos ϕ + α.re ≠ 0)
    (hω : ω = (-Real.sin ϕ + s) / (Real.cos ϕ + α.re)) (hs2 : s ^ 2 = 1 - α.re ^ 2) :
    (1 - Complex.I * (ω : ℂ)) + (1 + Complex.I * (ω : ℂ)) *
        Complex.exp (Complex.I * (ϕ : ℂ)) * (-(α.re : ℂ) + Complex.I * (s : ℂ)) = 0 := by
  have hdenC : (Real.cos ϕ : ℂ) + (α.re : ℂ) ≠ 0 := by exact_mod_cast hden
  have hexp : Complex.exp (Complex.I * (ϕ : ℂ)) =
      (Real.cos ϕ : ℂ) + Complex.I * (Real.sin ϕ : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hcs : (Real.cos ϕ : ℂ) ^ 2 + (Real.sin ϕ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ϕ
  have hsC : (s : ℂ) ^ 2 = 1 - (α.re : ℂ) ^ 2 := by exact_mod_cast hs2
  have hωC : ((Real.cos ϕ : ℂ) + (α.re : ℂ)) * (ω : ℂ) = -(Real.sin ϕ : ℂ) + (s : ℂ) := by
    have hr : (Real.cos ϕ + α.re) * ω = -Real.sin ϕ + s := by rw [mul_comm, (eq_div_iff hden).mp hω]
    exact_mod_cast hr
  apply mul_left_cancel₀ hdenC; rw [mul_zero, hexp]
  have hsplit : ((Real.cos ϕ : ℂ) + (α.re : ℂ)) * ((1 - Complex.I * (ω : ℂ)) +
      (1 + Complex.I * (ω : ℂ)) * ((Real.cos ϕ : ℂ) + Complex.I * (Real.sin ϕ : ℂ)) *
        (-(α.re : ℂ) + Complex.I * (s : ℂ))) =
      ((Real.cos ϕ : ℂ) + (α.re : ℂ) - Complex.I * (((Real.cos ϕ : ℂ) + (α.re : ℂ)) * (ω : ℂ))) +
      ((Real.cos ϕ : ℂ) + (α.re : ℂ) + Complex.I * (((Real.cos ϕ : ℂ) + (α.re : ℂ)) * (ω : ℂ))) *
        ((Real.cos ϕ : ℂ) + Complex.I * (Real.sin ϕ : ℂ)) *
        (-(α.re : ℂ) + Complex.I * (s : ℂ)) := by ring
  rw [hsplit, hωC]
  linear_combination Complex.I ^ 2 * (Complex.I * (Real.sin ϕ : ℂ) + (Real.cos ϕ : ℂ)) * hsC +
    (Complex.I * (s : ℂ) - (α.re : ℂ)) * hcs -
    (Complex.I * (Real.sin ϕ : ℂ) ^ 2 * (s : ℂ) +
      Complex.I * (Real.sin ϕ : ℂ) * (α.re : ℂ) ^ 2 - Complex.I * (Real.sin ϕ : ℂ) -
      (Real.sin ϕ : ℂ) ^ 2 * (α.re : ℂ) + (Real.cos ϕ : ℂ) * (α.re : ℂ) ^ 2 -
      (Real.cos ϕ : ℂ)) * Complex.I_sq

private lemma point_eig_caseII (ϕ : ℝ) (α : ℂ) {ω s : ℝ} (hαcos : α.re = -Real.cos ϕ)
    (hsin : Real.sin ϕ ≠ 0) (hω : ω = Real.cos ϕ / Real.sin ϕ) (hs : s = Real.sin ϕ) :
    (1 - Complex.I * (ω : ℂ)) + (1 + Complex.I * (ω : ℂ)) *
        Complex.exp (Complex.I * (ϕ : ℂ)) * (-(α.re : ℂ) + Complex.I * (s : ℂ)) = 0 := by
  have hsinC : (Real.sin ϕ : ℂ) ≠ 0 := by exact_mod_cast hsin
  have hexp : Complex.exp (Complex.I * (ϕ : ℂ)) =
      (Real.cos ϕ : ℂ) + Complex.I * (Real.sin ϕ : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hcs : (Real.cos ϕ : ℂ) ^ 2 + (Real.sin ϕ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ϕ
  have hωC : (Real.sin ϕ : ℂ) * (ω : ℂ) = (Real.cos ϕ : ℂ) := by
    have hr : Real.sin ϕ * ω = Real.cos ϕ := by rw [hω, mul_div_cancel₀ _ hsin]
    exact_mod_cast hr
  rw [hαcos, hs, hexp, Complex.ofReal_neg]; apply mul_left_cancel₀ hsinC; rw [mul_zero]
  have hsplit : (Real.sin ϕ : ℂ) * ((1 - Complex.I * (ω : ℂ)) + (1 + Complex.I * (ω : ℂ)) *
      ((Real.cos ϕ : ℂ) + Complex.I * (Real.sin ϕ : ℂ)) *
        (-(-(Real.cos ϕ : ℂ)) + Complex.I * (Real.sin ϕ : ℂ))) =
      ((Real.sin ϕ : ℂ) - Complex.I * ((Real.sin ϕ : ℂ) * (ω : ℂ))) +
      ((Real.sin ϕ : ℂ) + Complex.I * ((Real.sin ϕ : ℂ) * (ω : ℂ))) *
        ((Real.cos ϕ : ℂ) + Complex.I * (Real.sin ϕ : ℂ)) ^ 2 := by
    ring
  rw [hsplit, hωC]
  linear_combination (Real.sin ϕ : ℂ) * (Complex.I * (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ) +
    2 * (Real.cos ϕ : ℂ) ^ 2 + (Real.sin ϕ : ℂ) ^ 2) * Complex.I_sq +
    (Complex.I * (Real.cos ϕ : ℂ) - (Real.sin ϕ : ℂ)) * hcs

private lemma point_eig_vec (ϕ : ℝ) {α β : ℂ} (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (ω s : ℝ)
    (hs2 : s ^ 2 = 1 - α.re ^ 2)
    (hσ : (1 - Complex.I * (ω : ℂ)) + (1 + Complex.I * (ω : ℂ)) *
      Complex.exp (Complex.I * (ϕ : ℂ)) * (-(α.re : ℂ) + Complex.I * (s : ℂ)) = 0) :
    let M := 1 - unitaryPointMatrix ϕ α β
    let N := Complex.I • (1 + unitaryPointMatrix ϕ α β)
    (M - (ω : ℂ) • N) *ᵥ ![((s - α.im : ℝ) : ℂ), Complex.I * β] = 0 ∧
      (M - (ω : ℂ) • N) *ᵥ ![-Complex.I * conj β, ((s + α.im : ℝ) : ℂ)] = 0 := by
  intro M N
  set ar := α.re; set ai := α.im
  have hα_re : α = (ar : ℂ) + Complex.I * (ai : ℂ) := (complex_re_add_im_parts α).1
  have hconj_re : conj α = (ar : ℂ) - Complex.I * (ai : ℂ) := (complex_re_add_im_parts α).2
  have hβsq : β * conj β = ((s : ℂ) - (ai : ℂ)) * ((s : ℂ) + (ai : ℂ)) := by
    have h1 : ar ^ 2 + ai ^ 2 + ‖β‖ ^ 2 = 1 := by
      have ha : ‖α‖ ^ 2 = ar ^ 2 + ai ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      linarith [hαβ]
    have h1C : (ar : ℂ) ^ 2 + (ai : ℂ) ^ 2 + ((‖β‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h1
    have hsC : (s : ℂ) ^ 2 = 1 - (ar : ℂ) ^ 2 := by exact_mod_cast hs2
    have h2 : ((‖β‖ ^ 2 : ℝ) : ℂ) = β * conj β := by rw [Complex.mul_conj', Complex.ofReal_pow]
    rw [← h2]
    linear_combination -hsC + h1C
  refine ⟨?_, ?_⟩ <;> (ext i; fin_cases i <;>
    simp only [M, N, unitaryPointMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.one_apply_eq, Matrix.one_apply_ne Fin.zero_ne_one,
      Matrix.one_apply_ne Fin.zero_ne_one.symm, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Pi.zero_apply,
      Complex.ofReal_sub, Complex.ofReal_add] <;>
    (try rw [hconj_re]) <;> (try rw [hα_re]))
  · linear_combination (((s : ℂ) - (ai : ℂ)) * hσ) +
      (Complex.I * (1 + Complex.I * (ω : ℂ)) * Complex.exp (Complex.I * (ϕ : ℂ))) * hβsq
  · linear_combination (Complex.I * β * hσ) -
      ((1 + Complex.I * (ω : ℂ)) * Complex.exp (Complex.I * (ϕ : ℂ)) * β *
        ((s : ℂ) - (ai : ℂ))) * Complex.I_sq
  · linear_combination (-Complex.I * conj β * hσ) +
      ((1 + Complex.I * (ω : ℂ)) * Complex.exp (Complex.I * (ϕ : ℂ)) * conj β *
        ((s : ℂ) + (ai : ℂ))) * Complex.I_sq
  · linear_combination (((s : ℂ) + (ai : ℂ)) * hσ) +
      (Complex.I * (1 + Complex.I * (ω : ℂ)) * Complex.exp (Complex.I * (ϕ : ℂ))) * hβsq

private lemma point_eig_mu (ϕ : ℝ) {α β : ℂ} (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (ω s y : ℝ)
    (hy : y ≠ 0) (hs2 : s ^ 2 = 1 - α.re ^ 2)
    (hσ : (1 - Complex.I * (ω : ℂ)) + (1 + Complex.I * (ω : ℂ)) *
      Complex.exp (Complex.I * (ϕ : ℂ)) * (-(α.re : ℂ) + Complex.I * (s : ℂ)) = 0)
    {cP cN : ℂ}
    (hcP : cP = -(((ω / 2 : ℝ) : ℂ)) * ((heavisideStep y : ℂ) +
      (if |α.re| = 1 then 0 else ((1 / s : ℝ) : ℂ) *
        (if 0 < y then -(α.im : ℂ) else -Complex.I * conj β))))
    (hcN : cN = -(((ω / 2 : ℝ) : ℂ)) * ((heavisideStep (-y) : ℂ) +
      (if |α.re| = 1 then 0 else ((1 / s : ℝ) : ℂ) *
        (if 0 < y then Complex.I * β else (α.im : ℂ))))) :
    let M := 1 - unitaryPointMatrix ϕ α β
    let N := Complex.I • (1 + unitaryPointMatrix ϕ α β)
    (M - (ω : ℂ) • N) *ᵥ ![cP, cN] = 0 := by
  intro M N
  obtain ⟨hvP, hvN⟩ := point_eig_vec ϕ hαβ ω s hs2 hσ
  by_cases h1 : |α.re| = 1
  · have hre : α.re ^ 2 = 1 := by simpa [sq_eq_one_iff, abs_eq] using h1
    have hs0 : s = 0 := by nlinarith [hs2, hre]
    have hsq : α.im ^ 2 + ‖β‖ ^ 2 = 0 := by
      have ha : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      linarith [hαβ]
    have him : α.im = 0 := by nlinarith [sq_nonneg α.im, norm_nonneg β]
    have hβ0 : β = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg α.im, norm_nonneg β])
    rw [hs0, Complex.ofReal_zero] at hσ; obtain ⟨_, hconj_re⟩ := complex_re_add_im_parts α
    have hα_real : α = (α.re : ℂ) := Complex.ext rfl (by simpa using him)
    have hconj_real : conj α = (α.re : ℂ) := by
      rw [hconj_re, him, Complex.ofReal_zero, mul_zero, sub_zero]
    have hσ' : (1 - Complex.I * (ω : ℂ)) - (1 + Complex.I * (ω : ℂ)) *
        Complex.exp (Complex.I * (ϕ : ℂ)) * (α.re : ℂ) = 0 := by linear_combination hσ
    have hmat0 : M - (ω : ℂ) • N = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [M, N, unitaryPointMatrix_def, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, Fin.zero_eta, Fin.mk_one, Matrix.one_apply_eq,
          Matrix.one_apply_ne Fin.zero_ne_one, Matrix.one_apply_ne Fin.zero_ne_one.symm,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply,
          smul_eq_mul]
      · rw [hα_real]; linear_combination hσ'
      · simp [hβ0]
      · simp [hβ0]
      · rw [hconj_real]; linear_combination hσ'
    rw [hmat0, Matrix.zero_mulVec]
  · have hre_ne : α.re ^ 2 ≠ 1 := fun h ↦ h1 (by simpa [sq_eq_one_iff, abs_eq] using h)
    have hs_ne : s ≠ 0 := fun h ↦ hre_ne (by nlinarith [hs2, h])
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
    rcases lt_or_gt_of_ne hy with hyn | hyp
    · have hvec : ![cP, cN] = (-(((ω / 2 : ℝ) : ℂ)) / (s : ℂ)) •
          ![-Complex.I * conj β, ((s + α.im : ℝ) : ℂ)] := by
        rw [hcP, hcN, heavisideStep_of_nonpos hyn.le, heavisideStep_of_pos (neg_pos.mpr hyn)]
        ext i; fin_cases i <;>
          simp [h1, not_lt.mpr hyn.le, Complex.ofReal_div, Complex.ofReal_add] <;>
          field_simp [hsC]
      rw [hvec, Matrix.mulVec_smul, hvN, smul_zero]
    · have hvec : ![cP, cN] = (-(((ω / 2 : ℝ) : ℂ)) / (s : ℂ)) •
          ![((s - α.im : ℝ) : ℂ), Complex.I * β] := by
        rw [hcP, hcN, heavisideStep_of_pos hyp, heavisideStep_of_nonpos (neg_nonpos.mpr hyp.le)]
        ext i; fin_cases i
        · simp [h1, hyp, Complex.ofReal_div, Complex.ofReal_sub]; field_simp [hsC]; ring
        · simp [h1, hyp, Complex.ofReal_div, Complex.ofReal_sub]; field_simp [hsC]
      rw [hvec, Matrix.mulVec_smul, hvP, smul_zero]

private lemma point_transmission_combine (M N : Matrix (Fin 2) (Fin 2) ℂ) (ωP ωM : ℝ)
    {cP_pos cP_neg cM_pos cM_neg c0_pos c0_neg g1P g1M g0 sPos sNeg : ℂ}
    (h1P : (M - (ωP : ℂ) • N) *ᵥ ![cP_pos, cP_neg] = 0)
    (h1M : (M - (ωM : ℂ) • N) *ᵥ ![cM_pos, cM_neg] = 0)
    (h0 : M *ᵥ ![c0_pos + 1, c0_neg + 1] = N *ᵥ ![-2 * (cP_pos + cM_pos), -2 * (cP_neg + cM_neg)])
    (hsing : N *ᵥ ![sPos, sNeg] = 0) :
    M *ᵥ ![cP_pos * g1P + cM_pos * g1M + (c0_pos + 1) * g0,
        cP_neg * g1P + cM_neg * g1M + (c0_neg + 1) * g0] =
      N *ᵥ ![cP_pos * ((ωP : ℂ) * g1P - 2 * g0) + cM_pos * ((ωM : ℂ) * g1M - 2 * g0) + sPos * g0,
        -(-(cP_neg * ((ωP : ℂ) * g1P - 2 * g0) + cM_neg * ((ωM : ℂ) * g1M - 2 * g0) +
          sNeg * g0))] := by
  ext i
  have r1P := congrFun h1P i; have r1M := congrFun h1M i
  have r0 := congrFun h0 i; have rs := congrFun hsing i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Pi.zero_apply] at r1P r1M r0 rs ⊢
  linear_combination g1P * r1P + g1M * r1M + g0 * r0 - g0 * rs

private lemma point_caseI_II_row_eq {ϕ : ℝ} {α β : ℂ} (hϕ : ϕ ∈ Ico 0 Real.pi)
    (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (y : ℝ) (hy : y ≠ 0)
    {den : ℂ} (hden : den ≠ 0) {s : ℝ} (hs : s ^ 2 = 1 - α.re ^ 2)
    (hcases : (Real.cos ϕ + α.re ≠ 0 ∧ den = (Real.cos ϕ : ℂ) + (α.re : ℂ) ∧
        s = Real.sqrt (1 - α.re ^ 2)) ∨
      (α.re = -Real.cos ϕ ∧ den = (Real.sin ϕ : ℂ) ∧ s = Real.sin ϕ))
    (r1 r2 m1 m2 : ℂ)
    (hr1 : r1 = if α.re ≠ -Real.cos ϕ then (realSign y : ℂ) + 1
      else pointEta α β 1 y - (heavisideStep (-y) : ℂ) + 1)
    (hr2 : r2 = if α.re ≠ -Real.cos ϕ then -(realSign y : ℂ) + 1
      else pointEta α β (-1) y - (heavisideStep y : ℂ) + 1)
    (hm1 : m1 = (if α.re ≠ -Real.cos ϕ then -2 * ((Real.sin ϕ : ℂ) * (heavisideStep y : ℂ) -
        (s : ℂ) * pointEta α β 1 y) / den
      else (Real.cos ϕ : ℂ) * ((heavisideStep y : ℂ) + pointEta α β 1 y) / den))
    (hm2 : m2 = (if α.re ≠ -Real.cos ϕ then -2 * ((Real.sin ϕ : ℂ) * (heavisideStep (-y) : ℂ) -
        (s : ℂ) * pointEta α β (-1) y) / den
      else (Real.cos ϕ : ℂ) * ((heavisideStep (-y) : ℂ) + pointEta α β (-1) y) / den)) :
    (1 - unitaryPointMatrix ϕ α β) *ᵥ ![r1, r2] =
      (Complex.I • (1 + unitaryPointMatrix ϕ α β)) *ᵥ ![m1, m2] := by
  set ar := α.re; set ai := α.im
  have hα_re : α = (ar : ℂ) + Complex.I * (ai : ℂ) := (complex_re_add_im_parts α).1
  have hconj_re : conj α = (ar : ℂ) - Complex.I * (ai : ℂ) := (complex_re_add_im_parts α).2
  have hαβ_real : ar ^ 2 + ai ^ 2 + ‖β‖ ^ 2 = 1 := by
    have ha : ‖α‖ ^ 2 = ar ^ 2 + ai ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    linarith [hαβ]
  have hβsq : β * conj β = 1 - (ar : ℂ) ^ 2 - (ai : ℂ) ^ 2 := by
    have h : ((‖β‖ ^ 2 : ℝ) : ℂ) = β * conj β := by rw [Complex.mul_conj', Complex.ofReal_pow]
    rw [← h]; exact_mod_cast (by linarith [hαβ_real] : ‖β‖ ^ 2 = 1 - ar ^ 2 - ai ^ 2)
  have hexp_eq : Complex.exp (Complex.I * (ϕ : ℂ)) =
      (Real.cos ϕ : ℂ) + Complex.I * (Real.sin ϕ : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hcs : (Real.cos ϕ : ℂ) ^ 2 + (Real.sin ϕ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ϕ
  have hsqrt_eta : ∀ x : ℝ, (s : ℂ) * pointEta α β x y =
      if |ar| = 1 then 0 else if 0 < x ∧ 0 < y then -(ai : ℂ)
      else if 0 < x ∧ y < 0 then -Complex.I * conj β else if x < 0 ∧ 0 < y then Complex.I * β
      else if x < 0 ∧ y < 0 then (ai : ℂ) else 0 := fun x ↦ by
    dsimp only [ar, ai]
    rw [pointEta_def]
    by_cases h1 : |α.re| = 1
    · simp [h1]
    · have hs_ne : s ≠ 0 := fun hs0 ↦ h1 (by
        have hre : α.re ^ 2 = 1 := by nlinarith [hs, hs0]
        simpa [sq_eq_one_iff, abs_eq] using hre)
      have hs_mul : (s : ℂ) * ((1 / Real.sqrt (1 - α.re ^ 2) : ℝ) : ℂ) = 1 := by
        have hsr : s = Real.sqrt (1 - α.re ^ 2) := by
          rcases hcases with ⟨_, _, rfl⟩ | ⟨hre, _, rfl⟩
          · rfl
          · have hsin_pos : 0 < Real.sin ϕ := Real.sin_pos_of_mem_Ioo
              ⟨lt_of_le_of_ne hϕ.1 (fun h ↦ hs_ne (by simp [← h])), hϕ.2⟩
            rw [show α.re = -Real.cos ϕ from hre, neg_sq, ← Real.sin_sq ϕ,
              Real.sqrt_sq hsin_pos.le]
        rw [← hsr, Complex.ofReal_div, Complex.ofReal_one,
          mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hs_ne)]
      simp only [ite_eq_right h1]
      rw [← mul_assoc, hs_mul, one_mul]
  have h0lt1 : (0 : ℝ) < 1 := one_pos
  have hn0ltm1 : ¬((0 : ℝ) < -1) := by norm_num
  have hm1lt0 : (-1 : ℝ) < 0 := by norm_num
  rw [hr1, hr2, hm1, hm2]
  rcases hcases with ⟨hI', rfl, rfl⟩ | ⟨hI', rfl, rfl⟩
  · have hI : ar ≠ -Real.cos ϕ := fun h ↦ hI' (by linarith)
    simp only [hI, ne_eq, not_false_eq_true, ↓reduceIte]
    simp_rw [hsqrt_eta 1, hsqrt_eta (-1)]
    rcases lt_or_gt_of_ne hy with hyn | hyp <;> by_cases h1 : |ar| = 1
    · have hre : ar ^ 2 = 1 := by simpa [sq_eq_one_iff, abs_eq] using h1
      have him : ai = 0 := by nlinarith [sq_nonneg ai, norm_nonneg β, hαβ_real, hre]
      have hβ0 : β = 0 :=
        norm_eq_zero.mp (by nlinarith [sq_nonneg ai, norm_nonneg β, hαβ_real, hre])
      ext i; fin_cases i <;>
        simp only [unitaryPointMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.sub_apply, Matrix.add_apply, Fin.zero_eta, Fin.mk_one, Matrix.one_apply_eq,
          Matrix.one_apply_ne Fin.zero_ne_one, Matrix.one_apply_ne Fin.zero_ne_one.symm,
          Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, heavisideStep_of_nonpos hyn.le, heavisideStep_of_pos (neg_pos.mpr hyn),
          realSign_of_neg hyn, ite_eq_left h1] <;>
        (rw [hexp_eq]) <;> (try rw [hconj_re]) <;> (try rw [hα_re]) <;>
        simp only [him, hβ0, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
          mul_zero, add_zero, sub_zero, map_zero, neg_zero]
      · ring
      · have hreC : (ar : ℂ) ^ 2 = 1 := by exact_mod_cast hre
        field_simp [hden]
        linear_combination (2 * (ar : ℂ) * (Real.sin ϕ : ℂ) ^ 2) * Complex.I_sq -
          (2 * (ar : ℂ)) * hcs -
          (2 * ((Real.cos ϕ : ℂ) + Complex.I * (Real.sin ϕ : ℂ))) * hreC
    · ext i; fin_cases i <;>
        simp only [unitaryPointMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.sub_apply, Matrix.add_apply, Fin.zero_eta, Fin.mk_one, Matrix.one_apply_eq,
          Matrix.one_apply_ne Fin.zero_ne_one, Matrix.one_apply_ne Fin.zero_ne_one.symm,
          Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, heavisideStep_of_nonpos hyn.le, heavisideStep_of_pos (neg_pos.mpr hyn),
          realSign_of_neg hyn, ite_eq_right h1, h0lt1, hn0ltm1, hm1lt0, hyn,
          not_lt.mpr hyn.le, true_and, false_and, ↓reduceIte,
          Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg] <;>
        (rw [hexp_eq]) <;> (try rw [hconj_re]) <;> (try rw [hα_re]) <;> field_simp [hden]
      · linear_combination (2 * conj β * ((Complex.I ^ 2 * (ai : ℂ) * (Real.sin ϕ : ℂ) +
            Complex.I * (ai : ℂ) * (Real.cos ϕ : ℂ) + Complex.I * (ar : ℂ) * (Real.sin ϕ : ℂ) +
            (ar : ℂ) * (Real.cos ϕ : ℂ) - (Real.sin ϕ : ℂ) ^ 2 + 1))) * Complex.I_sq +
          (2 * conj β) * hcs
      · linear_combination (-2 * (Complex.I * (Real.sin ϕ : ℂ) + (Real.cos ϕ : ℂ))) * hβsq +
          (2 * (Complex.I * (ai : ℂ) - (ar : ℂ))) * hcs +
          (2 * (Complex.I * (ai : ℂ) ^ 2 * (Real.sin ϕ : ℂ) -
            Complex.I * (ai : ℂ) * (Real.sin ϕ : ℂ) ^ 2 +
            Complex.I * β * conj β * (Real.sin ϕ : ℂ) + (ai : ℂ) ^ 2 * (Real.cos ϕ : ℂ) +
            (ar : ℂ) * (Real.sin ϕ : ℂ) ^ 2 + β * conj β * (Real.cos ϕ : ℂ))) * Complex.I_sq
    · have hre : ar ^ 2 = 1 := by simpa [sq_eq_one_iff, abs_eq] using h1
      have him : ai = 0 := by nlinarith [sq_nonneg ai, norm_nonneg β, hαβ_real, hre]
      have hβ0 : β = 0 :=
        norm_eq_zero.mp (by nlinarith [sq_nonneg ai, norm_nonneg β, hαβ_real, hre])
      ext i; fin_cases i <;>
        simp only [unitaryPointMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.sub_apply, Matrix.add_apply, Fin.zero_eta, Fin.mk_one, Matrix.one_apply_eq,
          Matrix.one_apply_ne Fin.zero_ne_one, Matrix.one_apply_ne Fin.zero_ne_one.symm,
          Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, heavisideStep_of_pos hyp,
          heavisideStep_of_nonpos (neg_nonpos.mpr hyp.le), realSign_of_pos hyp,
          ite_eq_left h1] <;>
        (rw [hexp_eq]) <;> (try rw [hconj_re]) <;> (try rw [hα_re]) <;>
        simp only [him, hβ0, Complex.ofReal_zero, Complex.ofReal_one,
          mul_zero, add_zero, sub_zero, map_zero, neg_zero]
      · have hreC : (ar : ℂ) ^ 2 = 1 := by exact_mod_cast hre
        field_simp [hden]
        linear_combination (2 * (ar : ℂ) * (Real.sin ϕ : ℂ) ^ 2) * Complex.I_sq -
          (2 * (ar : ℂ)) * hcs -
          (2 * ((Real.cos ϕ : ℂ) + Complex.I * (Real.sin ϕ : ℂ))) * hreC
      · ring
    · ext i; fin_cases i <;>
        simp only [unitaryPointMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.sub_apply, Matrix.add_apply, Fin.zero_eta, Fin.mk_one, Matrix.one_apply_eq,
          Matrix.one_apply_ne Fin.zero_ne_one, Matrix.one_apply_ne Fin.zero_ne_one.symm,
          Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, heavisideStep_of_pos hyp,
          heavisideStep_of_nonpos (neg_nonpos.mpr hyp.le), realSign_of_pos hyp,
          ite_eq_right h1, h0lt1, hn0ltm1, hm1lt0, hyp, not_lt.mpr hyp.le,
          true_and, false_and, ↓reduceIte, Complex.ofReal_zero, Complex.ofReal_one] <;>
        (rw [hexp_eq]) <;> (try rw [hconj_re]) <;> (try rw [hα_re]) <;> field_simp [hden]
      · linear_combination (-2 * (Complex.I * (Real.sin ϕ : ℂ) + (Real.cos ϕ : ℂ))) * hβsq +
          (-2 * (Complex.I * (ai : ℂ) + (ar : ℂ))) * hcs +
          (2 * (Complex.I * (ai : ℂ) ^ 2 * (Real.sin ϕ : ℂ) +
            Complex.I * (ai : ℂ) * (Real.sin ϕ : ℂ) ^ 2 +
            Complex.I * β * conj β * (Real.sin ϕ : ℂ) + (ai : ℂ) ^ 2 * (Real.cos ϕ : ℂ) +
            (ar : ℂ) * (Real.sin ϕ : ℂ) ^ 2 + β * conj β * (Real.cos ϕ : ℂ))) * Complex.I_sq
      · linear_combination (2 * β * (Complex.I ^ 2 * (ai : ℂ) * (Real.sin ϕ : ℂ) +
            Complex.I * (ai : ℂ) * (Real.cos ϕ : ℂ) - Complex.I * (ar : ℂ) * (Real.sin ϕ : ℂ) -
            (ar : ℂ) * (Real.cos ϕ : ℂ) + (Real.sin ϕ : ℂ) ^ 2 - 1)) * Complex.I_sq -
          (2 * β) * hcs
  · have hsin_ne : Real.sin ϕ ≠ 0 := Complex.ofReal_ne_zero.mp hden
    have hsin_pos : 0 < Real.sin ϕ := Real.sin_pos_of_mem_Ioo
      ⟨lt_of_le_of_ne hϕ.1 (fun h ↦ hsin_ne (by simp [← h])), hϕ.2⟩
    have h1abs : |ar| ≠ 1 := fun h ↦ by
      have : ar ^ 2 = 1 := by simpa [sq_eq_one_iff, abs_eq] using h
      nlinarith [hs, hsin_pos]
    have hβsq_cos : β * conj β = 1 - (Real.cos ϕ : ℂ) ^ 2 - (ai : ℂ) ^ 2 := by
      rw [hβsq, show (ar : ℂ) = -(Real.cos ϕ : ℂ) by exact_mod_cast hI', neg_sq]
    have hη_eq : ∀ x : ℝ, pointEta α β x y = ((Real.sin ϕ : ℂ)⁻¹) *
        (if 0 < x ∧ 0 < y then -(ai : ℂ)
         else if 0 < x ∧ y < 0 then -Complex.I * conj β
         else if x < 0 ∧ 0 < y then Complex.I * β
         else if x < 0 ∧ y < 0 then (ai : ℂ) else 0) := fun x ↦ by
      have hmul_val := hsqrt_eta x
      rw [ite_eq_right h1abs] at hmul_val
      calc pointEta α β x y
          _ = ((Real.sin ϕ : ℂ)⁻¹) * ((Real.sin ϕ : ℂ) * pointEta α β x y) := by
            field_simp [hden]
          _ = _ := by rw [hmul_val]
    simp only [hI', ne_eq, not_true_eq_false, ↓reduceIte, hη_eq 1, hη_eq (-1)]
    rcases lt_or_gt_of_ne hy with hyn | hyp
    · ext i; fin_cases i <;>
        simp only [unitaryPointMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.sub_apply, Matrix.add_apply, Fin.zero_eta, Fin.mk_one, Matrix.one_apply_eq,
          Matrix.one_apply_ne Fin.zero_ne_one, Matrix.one_apply_ne Fin.zero_ne_one.symm,
          Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, heavisideStep_of_nonpos hyn.le, heavisideStep_of_pos (neg_pos.mpr hyn),
          h0lt1, hn0ltm1, hm1lt0, hyn, not_lt.mpr hyn.le,
          true_and, false_and, ↓reduceIte, Complex.ofReal_zero, Complex.ofReal_one] <;>
        (rw [hexp_eq]) <;> (try rw [hconj_re]) <;> (try rw [hα_re]) <;>
        rw [show ar = -Real.cos ϕ from hI', Complex.ofReal_neg] <;> field_simp [hden]
      · linear_combination (conj β * (Real.cos ϕ : ℂ) +
            Complex.I * (Real.sin ϕ : ℂ) * conj β) * hcs +
          (conj β * (Complex.I ^ 2 * (ai : ℂ) * (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ) +
            Complex.I * (ai : ℂ) * (Real.cos ϕ : ℂ) ^ 2 +
            Complex.I * (ai : ℂ) * (Real.sin ϕ : ℂ) ^ 2 -
            Complex.I * (Real.cos ϕ : ℂ) ^ 2 * (Real.sin ϕ : ℂ) +
            (ai : ℂ) * (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ) - (Real.cos ϕ : ℂ) ^ 3 +
            (Real.cos ϕ : ℂ))) * Complex.I_sq
      · linear_combination (-((Real.cos ϕ : ℂ) ^ 2 + (Real.sin ϕ : ℂ) ^ 2)) * hβsq_cos +
          (Complex.I * (ai : ℂ) * (Real.cos ϕ : ℂ) +
            Complex.I * (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ) - (ai : ℂ) * (Real.sin ϕ : ℂ) +
            (Real.cos ϕ : ℂ) ^ 2) * hcs +
          (Complex.I * (ai : ℂ) ^ 2 * (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ) +
            Complex.I * (ai : ℂ) * (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ) ^ 2 +
            Complex.I * β * conj β * (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ) +
            (ai : ℂ) ^ 2 * (Real.cos ϕ : ℂ) ^ 2 + (ai : ℂ) ^ 2 * (Real.sin ϕ : ℂ) ^ 2 +
            2 * (ai : ℂ) * (Real.cos ϕ : ℂ) ^ 2 * (Real.sin ϕ : ℂ) +
            (ai : ℂ) * (Real.sin ϕ : ℂ) ^ 3 + β * conj β * (Real.cos ϕ : ℂ) ^ 2 +
            β * conj β * (Real.sin ϕ : ℂ) ^ 2 +
            (Real.cos ϕ : ℂ) ^ 2 * (Real.sin ϕ : ℂ) ^ 2) * Complex.I_sq
    · ext i; fin_cases i <;>
        simp only [unitaryPointMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.sub_apply, Matrix.add_apply, Fin.zero_eta, Fin.mk_one, Matrix.one_apply_eq,
          Matrix.one_apply_ne Fin.zero_ne_one, Matrix.one_apply_ne Fin.zero_ne_one.symm,
          Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, heavisideStep_of_pos hyp,
          heavisideStep_of_nonpos (neg_nonpos.mpr hyp.le),
          h0lt1, hn0ltm1, hm1lt0, hyp, not_lt.mpr hyp.le,
          true_and, false_and, ↓reduceIte, Complex.ofReal_zero, Complex.ofReal_one] <;>
        (rw [hexp_eq]) <;> (try rw [hconj_re]) <;> (try rw [hα_re]) <;>
        rw [show ar = -Real.cos ϕ from hI', Complex.ofReal_neg] <;> field_simp [hden]
      · linear_combination (-((Real.cos ϕ : ℂ) ^ 2 + (Real.sin ϕ : ℂ) ^ 2)) * hβsq_cos +
          (-Complex.I * (ai : ℂ) * (Real.cos ϕ : ℂ) +
            Complex.I * (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ) + (ai : ℂ) * (Real.sin ϕ : ℂ) +
            (Real.cos ϕ : ℂ) ^ 2) * hcs +
          (Complex.I * (ai : ℂ) ^ 2 * (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ) -
            Complex.I * (ai : ℂ) * (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ) ^ 2 +
            Complex.I * β * conj β * (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ) +
            (ai : ℂ) ^ 2 * (Real.cos ϕ : ℂ) ^ 2 + (ai : ℂ) ^ 2 * (Real.sin ϕ : ℂ) ^ 2 -
            2 * (ai : ℂ) * (Real.cos ϕ : ℂ) ^ 2 * (Real.sin ϕ : ℂ) -
            (ai : ℂ) * (Real.sin ϕ : ℂ) ^ 3 + β * conj β * (Real.cos ϕ : ℂ) ^ 2 +
            β * conj β * (Real.sin ϕ : ℂ) ^ 2 +
            (Real.cos ϕ : ℂ) ^ 2 * (Real.sin ϕ : ℂ) ^ 2) * Complex.I_sq
      · linear_combination (-(β * (Complex.I * (Real.sin ϕ : ℂ) + (Real.cos ϕ : ℂ)))) * hcs +
          (β * (Complex.I ^ 2 * (ai : ℂ) * (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ) +
            Complex.I * (ai : ℂ) * (Real.cos ϕ : ℂ) ^ 2 +
            Complex.I * (ai : ℂ) * (Real.sin ϕ : ℂ) ^ 2 +
            Complex.I * (Real.cos ϕ : ℂ) ^ 2 * (Real.sin ϕ : ℂ) +
            (ai : ℂ) * (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ) +
            (Real.cos ϕ : ℂ) ^ 3 - (Real.cos ϕ : ℂ))) * Complex.I_sq

private lemma satisfiesTransmission_pointInteractionGreen {ϕ : ℝ} (hϕ : ϕ ∈ Ico 0 Real.pi)
    {α β : ℂ} (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) {t y : ℝ} (ht : 0 < t) (hy : y ≠ 0) :
    SatisfiesTransmission (1 - unitaryPointMatrix ϕ α β)
      (Complex.I • (1 + unitaryPointMatrix ϕ α β))
      (fun x ↦ pointInteractionGreen ϕ α β t x y) := by
  set M := 1 - unitaryPointMatrix ϕ α β
  set N := Complex.I • (1 + unitaryPointMatrix ϕ α β)
  let u := fun x ↦ pointInteractionGreen ϕ α β t x y
  let uc := fun x ↦ pointLinearCombo (pointOmegaPlus ϕ α) (pointOmegaMinus ϕ α)
    (pointMuPlus ϕ α β 1 y) (pointMuPlus ϕ α β (-1) y)
    (pointMuMinus ϕ α β 1 y) (pointMuMinus ϕ α β (-1) y)
    (pointMuZero ϕ α β 1 y) (pointMuZero ϕ α β (-1) y) t x ((|y| : ℝ) : ℂ) (y : ℂ)
  have hu_pos : u =ᶠ[𝓝[>] 0] uc :=
    eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦
      pointInteractionGreen_eq_combo ϕ α β t hx.ne'
  have hu_neg : u =ᶠ[𝓝[<] 0] uc :=
    eventually_nhdsWithin_of_forall fun x (hx : x < 0) ↦
      pointInteractionGreen_eq_combo ϕ α β t hx.ne
  have hdu_pos : deriv u =ᶠ[𝓝[>] 0] deriv uc := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds hx)
      fun s hs ↦ pointInteractionGreen_eq_combo ϕ α β t (ne_of_gt hs))
  have hdu_neg : deriv u =ᶠ[𝓝[<] 0] deriv uc := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Iio_mem_nhds hx)
      fun s hs ↦ pointInteractionGreen_eq_combo ϕ α β t (ne_of_lt hs))
  obtain ⟨hp, hn, hdp, hdn⟩ := tendsto_pointLinearCombo_zero_pm (ωP := pointOmegaPlus ϕ α)
    (ωM := pointOmegaMinus ϕ α) (cP_pos := pointMuPlus ϕ α β 1 y)
    (cP_neg := pointMuPlus ϕ α β (-1) y) (cM_pos := pointMuMinus ϕ α β 1 y)
    (cM_neg := pointMuMinus ϕ α β (-1) y) (c0_pos := pointMuZero ϕ α β 1 y)
    (c0_neg := pointMuZero ϕ α β (-1) y) ht y
  have hp' := hp.congr' hu_pos.symm; have hn' := hn.congr' hu_neg.symm
  have hdp' := hdp.congr' hdu_pos.symm; have hdn' := hdn.congr' hdu_neg.symm
  rcases pointMatrix_dichotomy hϕ hαβ with ⟨hM0, hN0, hαcos, hαm1, -, -, -⟩ | hN0
  · have hcos1 : Real.cos ϕ = 1 := by linarith
    have hc0 : pointMuPlus ϕ α β 1 y = 0 ∧ pointMuPlus ϕ α β (-1) y = 0 ∧
        pointMuMinus ϕ α β 1 y = 0 ∧ pointMuMinus ϕ α β (-1) y = 0 ∧
        pointMuZero ϕ α β 1 y = -1 ∧ pointMuZero ϕ α β (-1) y = -1 := by
      simp [pointMuPlus_def, pointMuMinus_def, pointMuZero_def, hαcos, hcos1]
    rw [satisfiesTransmission_def]; right; left
    refine ⟨hM0, hN0, 0, 0, ?_, ?_, ?_⟩
    · simpa [hc0.1, hc0.2.2.1, hc0.2.2.2.2.1] using hp'
    · simpa [hc0.2.1, hc0.2.2.2.1, hc0.2.2.2.2.2] using hn'
    · rw [show (![0, 0] : Fin 2 → ℂ) = 0 from by ext i; fin_cases i <;> simp,
        Matrix.mulVec_zero]
  · rw [satisfiesTransmission_def]; right; right
    refine ⟨hN0, _, _, _, _, hp', hn', hdp', hdn', ?_⟩
    set ar := α.re; set ai := α.im
    have hα_re : α = (ar : ℂ) + Complex.I * (ai : ℂ) := (complex_re_add_im_parts α).1
    have hconj_re : conj α = (ar : ℂ) - Complex.I * (ai : ℂ) := (complex_re_add_im_parts α).2
    have hαβ_real : ar ^ 2 + ai ^ 2 + ‖β‖ ^ 2 = 1 := by
      have ha : ‖α‖ ^ 2 = ar ^ 2 + ai ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      linarith [hαβ]
    have hα_le : ar ^ 2 ≤ 1 := by nlinarith [sq_nonneg ai, norm_nonneg β, hαβ_real]
    have hsq_r : Real.sqrt (1 - ar ^ 2) ^ 2 = 1 - ar ^ 2 := Real.sq_sqrt (by linarith)
    have hβsq : β * conj β = ((1 - ar ^ 2 - ai ^ 2 : ℝ) : ℂ) := by
      have h : ((‖β‖ ^ 2 : ℝ) : ℂ) = β * conj β := by rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [← h]; exact_mod_cast (by linarith [hαβ_real] : ‖β‖ ^ 2 = 1 - ar ^ 2 - ai ^ 2)
    have hexp_eq : Complex.exp (Complex.I * (ϕ : ℂ)) =
        (Real.cos ϕ : ℂ) + Complex.I * (Real.sin ϕ : ℂ) := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
    have hcs : (Real.cos ϕ : ℂ) ^ 2 + (Real.sin ϕ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq ϕ
    by_cases hI : ar ≠ -Real.cos ϕ
    · have hden : Real.cos ϕ + ar ≠ 0 := fun h ↦ hI (by linarith)
      have hdenC : (Real.cos ϕ : ℂ) + (ar : ℂ) ≠ 0 := by exact_mod_cast hden
      have hωP : pointOmegaPlus ϕ α =
          (-Real.sin ϕ + Real.sqrt (1 - ar ^ 2)) / (Real.cos ϕ + ar) := by
        simp [pointOmegaPlus_def, hI, ar]
      have hωM : pointOmegaMinus ϕ α =
          (-Real.sin ϕ - Real.sqrt (1 - ar ^ 2)) / (Real.cos ϕ + ar) := by
        simp [pointOmegaMinus_def, hI, ar]
      have hσP := point_eig_caseI ϕ α hden hωP hsq_r
      have hσM := point_eig_caseI ϕ α hden
        (ω := pointOmegaMinus ϕ α) (s := -Real.sqrt (1 - ar ^ 2))
        (by rw [hωM]; ring) (by rw [neg_sq]; exact hsq_r)
      have h1P : (M - (pointOmegaPlus ϕ α : ℂ) • N) *ᵥ
          ![pointMuPlus ϕ α β 1 y, pointMuPlus ϕ α β (-1) y] = 0 := by
        refine point_eig_mu ϕ hαβ (pointOmegaPlus ϕ α) (Real.sqrt (1 - ar ^ 2)) y hy hsq_r hσP
          ?_ ?_ <;> rcases lt_or_gt_of_ne hy with hyn | hyp
        · simp [pointMuPlus_def, hI, pointEta_def, not_lt.mpr hyn.le, hyn, ar]
        · simp [pointMuPlus_def, hI, pointEta_def, hyp, ar]
        · simp [pointMuPlus_def, hI, pointEta_def, show (-1 : ℝ) < 0 by norm_num,
            not_lt.mpr (by norm_num : (-1 : ℝ) ≤ 0), hyn, not_lt.mpr hyn.le, ar]
        · simp [pointMuPlus_def, hI, pointEta_def, show (-1 : ℝ) < 0 by norm_num,
            not_lt.mpr (by norm_num : (-1 : ℝ) ≤ 0), hyp, ar]
      have h1M : (M - (pointOmegaMinus ϕ α : ℂ) • N) *ᵥ
          ![pointMuMinus ϕ α β 1 y, pointMuMinus ϕ α β (-1) y] = 0 := by
        refine point_eig_mu ϕ hαβ (pointOmegaMinus ϕ α) (-Real.sqrt (1 - ar ^ 2)) y hy
          (by rw [neg_sq]; exact hsq_r) hσM ?_ ?_ <;> rcases lt_or_gt_of_ne hy with hyn | hyp
        · rw [pointMuMinus_def, ite_eq_left (show α.re ≠ -Real.cos ϕ from hI), pointEta_def]
          simp only [Complex.ofReal_div, Complex.ofReal_neg, div_neg, one_mul, hyn,
            not_lt.mpr hyn.le, one_pos, and_false, ↓reduceIte, true_and, ar]
          split_ifs <;> ring
        · rw [pointMuMinus_def, ite_eq_left (show α.re ≠ -Real.cos ϕ from hI), pointEta_def]
          simp only [Complex.ofReal_div, Complex.ofReal_neg, div_neg, one_mul, hyp, one_pos,
            and_self, ↓reduceIte, ar]
          split_ifs <;> ring
        · rw [pointMuMinus_def, ite_eq_left (show α.re ≠ -Real.cos ϕ from hI), pointEta_def]
          simp only [Complex.ofReal_div, Complex.ofReal_neg, div_neg, neg_one_mul, hyn,
            not_lt.mpr hyn.le, show (-1 : ℝ) < 0 by norm_num,
            not_lt.mpr (by norm_num : (-1 : ℝ) ≤ 0), false_and, ↓reduceIte, true_and, and_false,
            ar]
          split_ifs <;> ring
        · rw [pointMuMinus_def, ite_eq_left (show α.re ≠ -Real.cos ϕ from hI), pointEta_def]
          simp only [Complex.ofReal_div, Complex.ofReal_neg, div_neg, neg_one_mul, hyp,
            show (-1 : ℝ) < 0 by norm_num, not_lt.mpr (by norm_num : (-1 : ℝ) ≤ 0), false_and,
            true_and, ↓reduceIte, ar]
          split_ifs <;> ring
      have hc0p : pointMuZero ϕ α β 1 y = (realSign y : ℂ) := by simp [pointMuZero_def, hI, ar]
      have hc0n : pointMuZero ϕ α β (-1) y = -(realSign y : ℂ) := by
        rcases lt_or_gt_of_ne hy with hyn | hyp
        · simp [pointMuZero_def, hI, hyn, ar]
        · simp [pointMuZero_def, hI, hyp, ar]
      have hsing : N *ᵥ
          ![(-pointMuZero ϕ α β 1 y * ((|y| : ℝ) : ℂ) + (y : ℂ)) / (2 * Complex.I * (t : ℂ)),
            (-pointMuZero ϕ α β (-1) y * ((|y| : ℝ) : ℂ) - (y : ℂ)) /
              (2 * Complex.I * (t : ℂ))] = 0 := by
        have hvec0 :
            ![(-pointMuZero ϕ α β 1 y * ((|y| : ℝ) : ℂ) + (y : ℂ)) / (2 * Complex.I * (t : ℂ)),
              (-pointMuZero ϕ α β (-1) y * ((|y| : ℝ) : ℂ) - (y : ℂ)) /
                (2 * Complex.I * (t : ℂ))] = 0 := by
          rcases lt_or_gt_of_ne hy with hyn | hyp
          · ext i; fin_cases i <;>
              simp [hc0p, hc0n, abs_of_neg hyn, realSign_of_neg hyn]
          · ext i; fin_cases i <;>
              simp [hc0p, hc0n, abs_of_pos hyp, realSign_of_pos hyp]
        rw [hvec0, Matrix.mulVec_zero]
      have hη_cancel : ∀ (a b : ℂ),
          -(pointOmegaPlus ϕ α / 2 : ℝ) * (a + b) - (pointOmegaMinus ϕ α / 2 : ℝ) * (a - b) =
            ((Real.sin ϕ : ℂ) * a - (Real.sqrt (1 - ar ^ 2) : ℂ) * b) /
              ((Real.cos ϕ : ℂ) + (ar : ℂ)) := fun a b ↦ by
        rw [hωP, hωM]
        simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg,
          Complex.ofReal_ofNat]
        field_simp [hdenC]; ring
      have hpos_m : -2 * (pointMuPlus ϕ α β 1 y + pointMuMinus ϕ α β 1 y) =
          -2 * ((Real.sin ϕ : ℂ) * (heavisideStep y : ℂ) -
            (Real.sqrt (1 - ar ^ 2) : ℂ) * pointEta α β 1 y) /
            ((Real.cos ϕ : ℂ) + (ar : ℂ)) := by
        simp only [pointMuPlus_def, pointMuMinus_def, show α.re ≠ -Real.cos ϕ from hI,
          ne_eq, not_false_eq_true, true_or, ↓reduceIte, one_mul]
        linear_combination -2 * hη_cancel (heavisideStep y : ℂ) (pointEta α β 1 y)
      have hneg_m : -2 * (pointMuPlus ϕ α β (-1) y + pointMuMinus ϕ α β (-1) y) =
          -2 * ((Real.sin ϕ : ℂ) * (heavisideStep (-y) : ℂ) -
            (Real.sqrt (1 - ar ^ 2) : ℂ) * pointEta α β (-1) y) /
            ((Real.cos ϕ : ℂ) + (ar : ℂ)) := by
        simp only [pointMuPlus_def, pointMuMinus_def, show α.re ≠ -Real.cos ϕ from hI,
          ne_eq, not_false_eq_true, true_or, ↓reduceIte, neg_one_mul]
        linear_combination -2 * hη_cancel (heavisideStep (-y) : ℂ) (pointEta α β (-1) y)
      have h0 : M *ᵥ ![pointMuZero ϕ α β 1 y + 1, pointMuZero ϕ α β (-1) y + 1] =
          N *ᵥ ![-2 * (pointMuPlus ϕ α β 1 y + pointMuMinus ϕ α β 1 y),
            -2 * (pointMuPlus ϕ α β (-1) y + pointMuMinus ϕ α β (-1) y)] := by
        rw [hc0p, hc0n, hpos_m, hneg_m]
        exact point_caseI_II_row_eq hϕ hαβ y hy hdenC hsq_r (Or.inl ⟨hden, rfl, rfl⟩) _ _ _ _
          (by simp [show α.re ≠ -Real.cos ϕ from hI])
          (by simp [show α.re ≠ -Real.cos ϕ from hI])
          (by simp [show α.re ≠ -Real.cos ϕ from hI, ar])
          (by simp [show α.re ≠ -Real.cos ϕ from hI, ar])
      exact point_transmission_combine M N (pointOmegaPlus ϕ α) (pointOmegaMinus ϕ α) h1P h1M h0
        hsing
    · push Not at hI
      have hαm1 : ar ≠ -1 := fun h ↦ by
        have hcos1 : Real.cos ϕ = 1 := by linarith [hI, h]
        have hϕ0 : ϕ = 0 := (Real.cos_eq_one_iff_of_lt_of_lt
          (by linarith [hϕ.1, Real.pi_pos]) (by linarith [hϕ.2, Real.pi_pos])).mp hcos1
        have hsq : ai ^ 2 + ‖β‖ ^ 2 = 0 := by nlinarith [h, hαβ_real]
        have him : ai = 0 := by nlinarith [sq_nonneg ai, norm_nonneg β]
        have hβ0 : β = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ai, norm_nonneg β])
        have hα_eq : α = -1 := by rw [hα_re, h, him]; norm_num
        exact hN0 (by
          rw [unitaryPointMatrix_def, hϕ0, hα_eq, hβ0]
          ext i j; fin_cases i <;> fin_cases j <;> simp)
      have hcos_lt : Real.cos ϕ < 1 := lt_of_le_of_ne (Real.cos_le_one ϕ)
        (fun h ↦ hαm1 (by linarith [hI]))
      have hcosm1 : Real.cos ϕ ≠ -1 := fun h ↦ by
        have hlt := Real.strictAntiOn_cos ⟨hϕ.1, hϕ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hϕ.2
        rw [Real.cos_pi, h] at hlt; exact lt_irrefl (-1 : ℝ) hlt
      have hsin_sq_pos : 0 < Real.sin ϕ ^ 2 := by
        have h1 : Real.cos ϕ ^ 2 < 1 := by
          nlinarith [hcos_lt, lt_of_le_of_ne (Real.neg_one_le_cos ϕ) hcosm1.symm]
        linarith [Real.cos_sq_add_sin_sq ϕ]
      have hsin_ne : Real.sin ϕ ≠ 0 := fun h ↦ by simp [h] at hsin_sq_pos
      have hsinC : (Real.sin ϕ : ℂ) ≠ 0 := by exact_mod_cast hsin_ne
      have hsin_pos : 0 < Real.sin ϕ :=
        Real.sin_pos_of_mem_Ioo ⟨lt_of_le_of_ne hϕ.1 (fun h ↦ by simp [← h] at hsin_ne), hϕ.2⟩
      have hsqrt_sin : Real.sqrt (1 - ar ^ 2) = Real.sin ϕ := by
        rw [hI, neg_sq, ← Real.sin_sq ϕ, Real.sqrt_sq hsin_pos.le]
      have hωP : pointOmegaPlus ϕ α = Real.cos ϕ / Real.sin ϕ := by
        rw [pointOmegaPlus_def, ite_eq_right (not_not.mpr (show α.re = -Real.cos ϕ from hI)),
          ite_eq_left (show α.re ≠ -1 from hαm1)]
      have hs2 : Real.sin ϕ ^ 2 = 1 - ar ^ 2 := by rw [hI, neg_sq]; exact Real.sin_sq ϕ
      have hσP := point_eig_caseII ϕ α hI hsin_ne hωP rfl
      have h1abs : |ar| ≠ 1 := fun h ↦ by
        have : ar ^ 2 = 1 := by simpa [sq_eq_one_iff, abs_eq] using h
        nlinarith [hs2, hsin_sq_pos]
      have h1P : (M - (pointOmegaPlus ϕ α : ℂ) • N) *ᵥ
          ![pointMuPlus ϕ α β 1 y, pointMuPlus ϕ α β (-1) y] = 0 := by
        refine point_eig_mu ϕ hαβ (pointOmegaPlus ϕ α) (Real.sin ϕ) y hy hs2 hσP ?_ ?_ <;>
          rcases lt_or_gt_of_ne hy with hyn | hyp
        · simp [pointMuPlus_def, show α.re ≠ -1 from hαm1, pointEta_def, h1abs, hsqrt_sin,
            not_lt.mpr hyn.le, hyn, ar]
        · simp [pointMuPlus_def, show α.re ≠ -1 from hαm1, pointEta_def, h1abs, hsqrt_sin,
            hyp, ar]
        · simp [pointMuPlus_def, show α.re ≠ -1 from hαm1, pointEta_def, h1abs, hsqrt_sin,
            show (-1 : ℝ) < 0 by norm_num, not_lt.mpr (by norm_num : (-1 : ℝ) ≤ 0),
            hyn, not_lt.mpr hyn.le, ar]
        · simp [pointMuPlus_def, show α.re ≠ -1 from hαm1, pointEta_def, h1abs, hsqrt_sin,
            show (-1 : ℝ) < 0 by norm_num, not_lt.mpr (by norm_num : (-1 : ℝ) ≤ 0), hyp, ar]
      have hμM_pos : pointMuMinus ϕ α β 1 y = 0 := by simp [pointMuMinus_def, hI, ar]
      have hμM_neg : pointMuMinus ϕ α β (-1) y = 0 := by simp [pointMuMinus_def, hI, ar]
      have h1M : (M - (pointOmegaMinus ϕ α : ℂ) • N) *ᵥ
          ![pointMuMinus ϕ α β 1 y, pointMuMinus ϕ α β (-1) y] = 0 := by
        rw [hμM_pos, hμM_neg, show (![0, 0] : Fin 2 → ℂ) = 0 from by ext i; fin_cases i <;> simp,
          Matrix.mulVec_zero]
      have hc0p : pointMuZero ϕ α β 1 y = pointEta α β 1 y - (heavisideStep (-y) : ℂ) := by
        rw [pointMuZero_def, ite_eq_right (not_not.mpr (show α.re = -Real.cos ϕ from hI)),
          ite_eq_left (show α.re ≠ -1 from hαm1), one_mul]
      have hc0n : pointMuZero ϕ α β (-1) y = pointEta α β (-1) y - (heavisideStep y : ℂ) := by
        rw [pointMuZero_def, ite_eq_right (not_not.mpr (show α.re = -Real.cos ϕ from hI)),
          ite_eq_left (show α.re ≠ -1 from hαm1), neg_one_mul, neg_neg]
      have hsing : N *ᵥ
          ![(-pointMuZero ϕ α β 1 y * ((|y| : ℝ) : ℂ) + (y : ℂ)) / (2 * Complex.I * (t : ℂ)),
            (-pointMuZero ϕ α β (-1) y * ((|y| : ℝ) : ℂ) - (y : ℂ)) /
              (2 * Complex.I * (t : ℂ))] = 0 := by
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        have hβsq_sin : β * conj β = ((Real.sin ϕ : ℂ) - (ai : ℂ)) *
            ((Real.sin ϕ : ℂ) + (ai : ℂ)) := by
          rw [hβsq, hI]
          exact_mod_cast (by nlinarith [Real.cos_sq_add_sin_sq ϕ] :
            1 - (-Real.cos ϕ) ^ 2 - ai ^ 2 = (Real.sin ϕ - ai) * (Real.sin ϕ + ai))
        have hker : ∀ v₁ v₂ : ℂ,
            Complex.exp (Complex.I * (ϕ : ℂ)) * (-conj β * v₂ + α * v₁) + v₁ = 0 →
            Complex.exp (Complex.I * (ϕ : ℂ)) * (β * v₁ + conj α * v₂) + v₂ = 0 →
            N *ᵥ ![v₁, v₂] = 0 := fun v₁ v₂ hr1 hr2 ↦ by
          ext i; fin_cases i <;>
            simp only [N, unitaryPointMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              Matrix.smul_apply, Matrix.add_apply, Fin.zero_eta, Fin.mk_one, Matrix.one_apply_eq,
              Matrix.one_apply_ne Fin.zero_ne_one, Matrix.one_apply_ne Fin.zero_ne_one.symm,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
              Pi.zero_apply]
          · linear_combination Complex.I * hr1
          · linear_combination Complex.I * hr2
        rcases lt_or_gt_of_ne hy with hyn | hyp
        · have heta1 : pointEta α β 1 y = ((1 / Real.sin ϕ : ℝ) : ℂ) * (-Complex.I * conj β) := by
            rw [pointEta_def, ite_eq_right (show |α.re| ≠ 1 from h1abs), hsqrt_sin,
              ite_eq_right (fun h : (0 : ℝ) < 1 ∧ 0 < y ↦ not_lt.mpr hyn.le h.2),
              ite_eq_left ⟨one_pos, hyn⟩]
          have hetam1 : pointEta α β (-1) y = ((1 / Real.sin ϕ : ℝ) : ℂ) * (ai : ℂ) := by
            rw [pointEta_def, ite_eq_right (show |α.re| ≠ 1 from h1abs), hsqrt_sin,
              ite_eq_right (fun h : (0 : ℝ) < -1 ∧ 0 < y ↦ by norm_num at h),
              ite_eq_right (fun h : (0 : ℝ) < -1 ∧ y < 0 ↦ by norm_num at h),
              ite_eq_right (fun h : (-1 : ℝ) < 0 ∧ 0 < y ↦ not_lt.mpr hyn.le h.2),
              ite_eq_left ⟨by norm_num, hyn⟩]
          have hvecl : -pointMuZero ϕ α β 1 y * ((|y| : ℝ) : ℂ) + (y : ℂ) =
              -((y : ℂ) / (Real.sin ϕ : ℂ)) * Complex.I * conj β := by
            rw [hc0p, heta1, heavisideStep_of_pos (neg_pos.mpr hyn), abs_of_neg hyn]
            simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one]
            field_simp [hsinC]; ring
          have hvecr : -pointMuZero ϕ α β (-1) y * ((|y| : ℝ) : ℂ) - (y : ℂ) =
              ((y : ℂ) / (Real.sin ϕ : ℂ)) * ((ai : ℂ) - (Real.sin ϕ : ℂ)) := by
            rw [hc0n, hetam1, heavisideStep_of_nonpos hyn.le, abs_of_neg hyn]
            simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
              Complex.ofReal_zero]
            field_simp [hsinC]; ring
          rw [hvecl, hvecr]; apply hker <;> rw [hexp_eq] <;>
            (try rw [hconj_re]) <;> (try rw [hα_re]) <;>
            rw [show ar = -Real.cos ϕ from hI, Complex.ofReal_neg] <;>
            field_simp [hsinC, ht0, Complex.I_ne_zero]
          · linear_combination (Complex.I * (y : ℂ) * conj β) * hcs +
              (-(y : ℂ) * conj β * (Complex.I * (ai : ℂ) * (Real.sin ϕ : ℂ) +
                (ai : ℂ) * (Real.cos ϕ : ℂ) - (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ))) *
                Complex.I_sq
          · linear_combination (-Complex.I * (Real.cos ϕ : ℂ) + (Real.sin ϕ : ℂ)) *
              (y : ℂ) * hβsq_sin +
              ((y : ℂ) * (-(ai : ℂ) + (Real.sin ϕ : ℂ))) * hcs +
              (-(y : ℂ) * (Real.sin ϕ : ℂ) * ((ai : ℂ) ^ 2 - (ai : ℂ) * (Real.sin ϕ : ℂ) +
                β * conj β)) * Complex.I_sq
        · have heta1 : pointEta α β 1 y = ((1 / Real.sin ϕ : ℝ) : ℂ) * (-(ai : ℂ)) := by
            rw [pointEta_def, ite_eq_right (show |α.re| ≠ 1 from h1abs), hsqrt_sin,
              ite_eq_left ⟨one_pos, hyp⟩]
          have hetam1 : pointEta α β (-1) y = ((1 / Real.sin ϕ : ℝ) : ℂ) * (Complex.I * β) := by
            rw [pointEta_def, ite_eq_right (show |α.re| ≠ 1 from h1abs), hsqrt_sin,
              ite_eq_right (fun h : (0 : ℝ) < -1 ∧ 0 < y ↦ by norm_num at h),
              ite_eq_right (fun h : (0 : ℝ) < -1 ∧ y < 0 ↦ by norm_num at h),
              ite_eq_left ⟨by norm_num, hyp⟩]
          have hvecl : -pointMuZero ϕ α β 1 y * ((|y| : ℝ) : ℂ) + (y : ℂ) =
              ((y : ℂ) / (Real.sin ϕ : ℂ)) * ((ai : ℂ) + (Real.sin ϕ : ℂ)) := by
            rw [hc0p, heta1, heavisideStep_of_nonpos (neg_nonpos.mpr hyp.le), abs_of_pos hyp]
            simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_zero]
            field_simp [hsinC]; ring
          have hvecr : -pointMuZero ϕ α β (-1) y * ((|y| : ℝ) : ℂ) - (y : ℂ) =
              -((y : ℂ) / (Real.sin ϕ : ℂ)) * Complex.I * β := by
            rw [hc0n, hetam1, heavisideStep_of_pos hyp, abs_of_pos hyp]
            simp only [Complex.ofReal_div, Complex.ofReal_one]
            field_simp [hsinC]; ring
          rw [hvecl, hvecr]; apply hker <;> rw [hexp_eq] <;>
            (try rw [hconj_re]) <;> (try rw [hα_re]) <;>
            rw [show ar = -Real.cos ϕ from hI, Complex.ofReal_neg] <;>
            field_simp [hsinC, ht0, Complex.I_ne_zero]
          · linear_combination (Complex.I * (Real.cos ϕ : ℂ) - (Real.sin ϕ : ℂ)) *
              (y : ℂ) * hβsq_sin +
              ((y : ℂ) * (-(ai : ℂ) - (Real.sin ϕ : ℂ))) * hcs +
              ((y : ℂ) * (Real.sin ϕ : ℂ) * ((ai : ℂ) ^ 2 + (ai : ℂ) * (Real.sin ϕ : ℂ) +
                β * conj β)) * Complex.I_sq
          · linear_combination (Complex.I * (y : ℂ) * β) * hcs +
              ((y : ℂ) * β * (Complex.I * (ai : ℂ) * (Real.sin ϕ : ℂ) +
                (ai : ℂ) * (Real.cos ϕ : ℂ) + (Real.cos ϕ : ℂ) * (Real.sin ϕ : ℂ))) *
                Complex.I_sq
      have hpos_m : -2 * (pointMuPlus ϕ α β 1 y + pointMuMinus ϕ α β 1 y) =
          (Real.cos ϕ : ℂ) * ((heavisideStep y : ℂ) + pointEta α β 1 y) / (Real.sin ϕ : ℂ) := by
        rw [hμM_pos, pointMuPlus_def, ite_eq_left (Or.inr (show α.re ≠ -1 from hαm1)), hωP,
          Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
      have hneg_m : -2 * (pointMuPlus ϕ α β (-1) y + pointMuMinus ϕ α β (-1) y) =
          (Real.cos ϕ : ℂ) * ((heavisideStep (-y) : ℂ) + pointEta α β (-1) y) /
            (Real.sin ϕ : ℂ) := by
        rw [hμM_neg, pointMuPlus_def, ite_eq_left (Or.inr (show α.re ≠ -1 from hαm1)), hωP,
          Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
      have h0 : M *ᵥ ![pointMuZero ϕ α β 1 y + 1, pointMuZero ϕ α β (-1) y + 1] =
          N *ᵥ ![-2 * (pointMuPlus ϕ α β 1 y + pointMuMinus ϕ α β 1 y),
            -2 * (pointMuPlus ϕ α β (-1) y + pointMuMinus ϕ α β (-1) y)] := by
        rw [hc0p, hc0n, hpos_m, hneg_m]
        exact point_caseI_II_row_eq hϕ hαβ y hy hsinC hs2 (Or.inr ⟨hI, rfl, rfl⟩) _ _ _ _
          (by simp [show α.re = -Real.cos ϕ from hI])
          (by simp [show α.re = -Real.cos ϕ from hI])
          (by simp [show α.re = -Real.cos ϕ from hI])
          (by simp [show α.re = -Real.cos ϕ from hI])
      exact point_transmission_combine M N (pointOmegaPlus ϕ α) (pointOmegaMinus ϕ α) h1P h1M h0
        hsing

/-! ### Proposition 5.3 and Case I errata counterexample -/

/-- **Proposition 5.3** (`main.tex:1078-1142`): the point-interaction Green's function
`pointInteractionGreen ϕ α β` satisfies `SatisfiesGreensAssumptions ⊤ (fun _ _ ↦ 0)` with
interface matrices `M = 1 - J` and `N = i (1 + J)`. -/
theorem prop_point_interaction_greensAssumptions {ϕ : ℝ} (hϕ : ϕ ∈ Ico 0 Real.pi)
    {α β : ℂ} (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    SatisfiesGreensAssumptions ⊤ (fun _ _ ↦ 0) (1 - unitaryPointMatrix ϕ α β)
      (Complex.I • (1 + unitaryPointMatrix ϕ α β)) (pointInteractionGreen ϕ α β) := by
  rw [satisfiesGreensAssumptions_def]
  let ωP := pointOmegaPlus ϕ α; let ωM := pointOmegaMinus ϕ α
  let cPp := pointMuPlus ϕ α β 1 1; let cPn := pointMuPlus ϕ α β (-1) 1
  let cMp := pointMuMinus ϕ α β 1 1; let cMn := pointMuMinus ϕ α β (-1) 1
  let c0p := pointMuZero ϕ α β 1 1; let c0n := pointMuZero ϕ α β (-1) 1
  let dPp := pointMuPlus ϕ α β 1 (-1); let dPn := pointMuPlus ϕ α β (-1) (-1)
  let dMp := pointMuMinus ϕ α β 1 (-1); let dMn := pointMuMinus ϕ α β (-1) (-1)
  let d0p := pointMuZero ϕ α β 1 (-1); let d0n := pointMuZero ϕ α β (-1) (-1)
  let GP : ℝ → ℝ → ℂ → ℂ := fun t x z ↦ pointLinearCombo ωP ωM cPp cPn cMp cMn c0p c0n t x z z
  let GN : ℝ → ℝ → ℂ → ℂ :=
    fun t x z ↦ pointLinearCombo ωP ωM dPp dPn dMp dMn d0p d0n t x (-z) z
  let Gext : ℝ → ℝ → ℂ → ℂ := fun t x z ↦ if 0 ≤ z.re then GP t x z else GN t x z
  refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, Gext, fun t ↦ 1 / (4 * t),
    ?_, ?_⟩
  · rw [satisfiesGreensCoreOn_def]
    refine ⟨ENNReal.zero_lt_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _ x hx y hy
      dsimp only [Gext, GP, GN]; rw [pointInteractionGreen_eq_combo_of_x ϕ α β t hx hy]
      rcases lt_or_gt_of_ne hy with hyn | hyp
      · rw [ite_eq_right (not_lt.mpr hyn.le), ite_eq_right (by simpa using not_le.mpr hyn),
          ← Complex.ofReal_neg]
      · rw [ite_eq_left hyp, ite_eq_left (by simpa using hyp.le)]
    · intro t _ x _
      have hopenP : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hopenN : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
      have hdP : Differentiable ℂ (GP t x) := by
        simpa [GP] using differentiable_pointLinearCombo ωP ωM cPp cPn cMp cMn c0p c0n t x 1
      have hdN : Differentiable ℂ (GN t x) := by
        simpa [GN] using differentiable_pointLinearCombo ωP ωM dPp dPn dMp dMn d0p d0n t x (-1)
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rcases mem_doubleSector_iff.mp hz with hzP | hzN
        · have hev : Gext t x =ᶠ[𝓝 z] GP t x :=
            (Filter.eventually_of_mem (hopenP.mem_nhds
              (sectorPos_pi_div_four_re_pos_and_im_nonneg hzP).1)
              fun w hw ↦ ite_eq_left hw.le)
          exact hdP.continuous.continuousWithinAt.congr_of_eventuallyEq
            (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
        · have hev : Gext t x =ᶠ[𝓝 z] GN t x :=
            (Filter.eventually_of_mem (hopenN.mem_nhds (by
              simpa using (sectorPos_pi_div_four_re_pos_and_im_nonneg hzN).1))
              fun w hw ↦ ite_eq_right (not_le.mpr hw))
          exact hdN.continuous.continuousWithinAt.congr_of_eventuallyEq
            (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
      · rcases mem_doubleSector_iff.mp (interior_subset hz) with hzP | hzN
        · have hev : Gext t x =ᶠ[𝓝 z] GP t x :=
            (Filter.eventually_of_mem (hopenP.mem_nhds
              (sectorPos_pi_div_four_re_pos_and_im_nonneg hzP).1)
              fun w hw ↦ ite_eq_left hw.le)
          exact (hdP z).differentiableWithinAt.congr_of_eventuallyEq
            (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
        · have hev : Gext t x =ᶠ[𝓝 z] GN t x :=
            (Filter.eventually_of_mem (hopenN.mem_nhds (by
              simpa using (sectorPos_pi_div_four_re_pos_and_im_nonneg hzN).1))
              fun w hw ↦ ite_eq_right (not_le.mpr hw))
          exact (hdN z).differentiableWithinAt.congr_of_eventuallyEq
            (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
    · intro z _
      by_cases hre : 0 ≤ z.re
      · have heq : ∀ t x, Gext t x z = GP t x z := fun t x ↦ ite_eq_left hre
        simp_rw [heq]; obtain ⟨hac, hpde⟩ :=
          memAC12_and_schrodinger_pointLinearCombo ωP ωM cPp cPn cMp cMn c0p c0n z z
        exact ⟨hac, Eventually.of_forall fun p hp1 hp2 ↦ by
          rw [timeInterval_top] at hp1; simpa using hpde p.1 hp1 p.2 hp2⟩
      · have heq : ∀ t x, Gext t x z = GN t x z := fun t x ↦ ite_eq_right hre
        simp_rw [heq]; obtain ⟨hac, hpde⟩ :=
          memAC12_and_schrodinger_pointLinearCombo ωP ωM dPp dPn dMp dMn d0p d0n (-z) z
        exact ⟨hac, Eventually.of_forall fun p hp1 hp2 ↦ by
          rw [timeInterval_top] at hp1; simpa using hpde p.1 hp1 p.2 hp2⟩
    · intro y hy t ht; rw [timeInterval_top] at ht
      exact satisfiesTransmission_pointInteractionGreen hϕ hαβ ht hy
    · rw [isLocallyACOnReal_def, timeInterval_top]; intro x _ y _ hsub
      have hcd : ContDiffOn ℝ 1 (fun t : ℝ ↦ 1 / (4 * t)) (uIcc x y) := fun s hs ↦
        (contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
          (mul_ne_zero (by norm_num) (mem_Ioi.mp (hsub hs)).ne')).contDiffWithinAt
      exact hcd.absolutelyContinuousOnInterval
    · intro t ht; rw [timeInterval_top] at ht; have : 0 < t := ht; positivity
    · have hmul : Tendsto (fun t : ℝ ↦ 4 * t) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by
          simpa using ((by fun_prop : Continuous fun t : ℝ ↦ 4 * t).tendsto 0).mono_left
            nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using
            mul_pos (by norm_num) ht⟩
      exact (tendsto_inv_nhdsGT_zero.comp hmul).congr fun t ↦ by simp [one_div]
    · set K : ℝ := max |ωP| |ωM| + 2
      have hK1 : 1 ≤ K := by dsimp only [K]; linarith [abs_nonneg ωP, le_max_left |ωP| |ωM|]
      have hK_all : 1 ≤ K ∧ ‖cPp‖ ≤ K ∧ ‖cPn‖ ≤ K ∧ ‖cMp‖ ≤ K ∧ ‖cMn‖ ≤ K ∧
          ‖c0p‖ ≤ K ∧ ‖c0n‖ ≤ K ∧
          ‖dPp‖ ≤ K ∧ ‖dPn‖ ≤ K ∧ ‖dMp‖ ≤ K ∧ ‖dMn‖ ≤ K ∧ ‖d0p‖ ≤ K ∧ ‖d0n‖ ≤ K := by
        obtain ⟨hp1, hm1, hz1⟩ := norm_pointMu_le ϕ hαβ 1 1
        obtain ⟨hp2, hm2, hz2⟩ := norm_pointMu_le ϕ hαβ (-1) 1
        obtain ⟨hp3, hm3, hz3⟩ := norm_pointMu_le ϕ hαβ 1 (-1)
        obtain ⟨hp4, hm4, hz4⟩ := norm_pointMu_le ϕ hαβ (-1) (-1)
        have hP : |ωP| + 1 ≤ K := by dsimp only [K, ωP]; linarith [le_max_left |ωP| |ωM|]
        have hM : |ωM| + 1 ≤ K := by dsimp only [K, ωM]; linarith [le_max_right |ωP| |ωM|]
        have h2 : (2 : ℝ) ≤ K := by dsimp only [K]; linarith [abs_nonneg ωP, le_max_left |ωP| |ωM|]
        exact ⟨hK1, hp1.trans hP, hp2.trans hP, hm1.trans hM, hm2.trans hM, hz1.trans h2,
          hz2.trans h2, hp3.trans hP, hp4.trans hP, hm3.trans hM, hm4.trans hM, hz3.trans h2,
          hz4.trans h2⟩
      let A₀ : ℝ → ℝ → ℝ := pointBoundA0 ωP ωM K
      let A₁ : ℝ → ℝ → ℝ := pointBoundA1 ωP ωM K
      let A₂ : ℝ → ℝ → ℝ := pointBoundA2 ωP ωM K
      let B₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
      let B₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
      let B₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 2
      refine ⟨1, ⟨by norm_num, by norm_num⟩, A₀, A₁, A₂, B₀, B₁, B₂, ?_, ?_, ?_, ?_⟩
      · intro F hF
        have hcontL : ContinuousOn (fun p : ℝ × ℝ ↦ pointBoundL ωP ωM p.1)
            (timeInterval ⊤ ×ˢ puncturedReal) :=
          (continuousOn_pointBoundL ωP ωM).comp continuous_fst.continuousOn
            (fun p hp ↦ by simpa [timeInterval_top] using hp.1)
        have hcont_t : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (timeInterval ⊤ ×ˢ puncturedReal) :=
          continuous_fst.continuousOn
        have hcont_abs : ContinuousOn (fun p : ℝ × ℝ ↦ |p.2|) (timeInterval ⊤ ×ˢ puncturedReal) :=
          (continuous_abs.comp continuous_snd).continuousOn
        have ht_ne : ∀ p ∈ timeInterval ⊤ ×ˢ puncturedReal, p.1 ≠ 0 := fun p hp ↦
          (by simpa [timeInterval_top] using hp.1 : 0 < p.1).ne'
        simp only [mem_insert_iff, mem_singleton_iff] at hF
        rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
        · have hu0 : Function.uncurry A₀ = fun p : ℝ × ℝ ↦ 4 * K * pointBoundL ωP ωM p.1 :=
            funext fun p ↦ pointBoundA0_def ωP ωM K p.1 p.2
          refine ⟨hu0 ▸ continuousOn_const.mul hcontL, fun t _ x _ ↦ ?_⟩
          have := pointBoundL_nonneg ωP ωM t
          dsimp only [A₀]; rw [pointBoundA0_def]; positivity
        · have hu1 : Function.uncurry A₁ = fun p : ℝ × ℝ ↦
              2 * K * (max |ωP| |ωM| + 3 + 2 * (|p.2| + 1) / p.1) * pointBoundL ωP ωM p.1 :=
            funext fun p ↦ pointBoundA1_def ωP ωM K p.1 p.2
          refine ⟨hu1 ▸ (continuousOn_const.mul ((continuousOn_const.add
              ((continuousOn_const.mul (hcont_abs.add continuousOn_const)).div
                hcont_t ht_ne)))).mul hcontL, fun t ht x _ ↦ ?_⟩
          rw [timeInterval_top] at ht; have ht' : 0 < t := ht
          have := pointBoundL_nonneg ωP ωM t
          dsimp only [A₁]; rw [pointBoundA1_def]; positivity
        · have hu2 : Function.uncurry A₂ = fun p : ℝ × ℝ ↦
              2 * K * (3 * (1 / (2 * p.1) + (|p.2| ^ 2 + 2 * |p.2| + 2) / (4 * p.1 ^ 2)) +
                ((|p.2| + 1) / (2 * p.1)) * (2 * (max |ωP| |ωM| + 1) + 6 +
                  5 * ((|p.2| + 1) / (2 * p.1))) +
                (max |ωP| |ωM| + 1) ^ 2 + 2 * (max |ωP| |ωM| + 1)) * pointBoundL ωP ωM p.1 :=
            funext fun p ↦ by dsimp only [A₂, Function.uncurry]; rw [pointBoundA2_def]
          have hr1 : ContinuousOn (fun p : ℝ × ℝ ↦ (|p.2| + 1) / (2 * p.1))
              (timeInterval ⊤ ×ˢ puncturedReal) :=
            (hcont_abs.add continuousOn_const).div (continuousOn_const.mul hcont_t)
              fun p hp ↦ mul_ne_zero two_ne_zero (ht_ne p hp)
          have hr2 : ContinuousOn (fun p : ℝ × ℝ ↦
              1 / (2 * p.1) + (|p.2| ^ 2 + 2 * |p.2| + 2) / (4 * p.1 ^ 2))
              (timeInterval ⊤ ×ˢ puncturedReal) :=
            (continuousOn_const.div (continuousOn_const.mul hcont_t)
              fun p hp ↦ mul_ne_zero two_ne_zero (ht_ne p hp)).add
              ((((hcont_abs.pow 2).add (continuousOn_const.mul hcont_abs)).add
                continuousOn_const).div (continuousOn_const.mul (hcont_t.pow 2))
                fun p hp ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (ht_ne p hp)))
          refine ⟨hu2 ▸ (continuousOn_const.mul ((((continuousOn_const.mul hr2).add
              (hr1.mul (continuousOn_const.add (continuousOn_const.mul hr1)))).add
                continuousOn_const).add continuousOn_const)).mul hcontL, fun t ht x _ ↦ ?_⟩
          rw [timeInterval_top] at ht; have ht' : 0 < t := ht
          have := pointBoundL_nonneg ωP ωM t
          dsimp only [A₂]; rw [pointBoundA2_def]; positivity
        · exact ⟨continuousOn_const, fun _ _ _ _ ↦ le_rfl⟩
        · exact ⟨continuousOn_const, fun _ _ _ _ ↦ zero_le_one⟩
        · exact ⟨continuousOn_const, fun _ _ _ _ ↦ by norm_num⟩
      · intro t ht x hx z hz; rw [timeInterval_top] at ht
        rcases mem_doubleSector_iff.mp hz with hzP | hzN
        · have hre := (sectorPos_pi_div_four_re_pos_and_im_nonneg hzP).1.le
          have heq : ∀ s y, reducedGreensKernel (fun r ↦ 1 / (4 * r)) Gext s y z =
              reducedGreensKernel (fun r ↦ 1 / (4 * r))
                (fun r q ζ ↦ pointLinearCombo ωP ωM cPp cPn cMp cMn c0p c0n r q z ζ)
                s y z := fun s y ↦ by
            rw [reducedGreensKernel_def, reducedGreensKernel_def]
            dsimp only [Gext, GP]; rw [ite_eq_left hre]
          have hb := reducedKernel_pointLinearCombo_bounds ωP ωM cPp cPn cMp cMn c0p c0n K
            ⟨hK_all.1, hK_all.2.1, hK_all.2.2.1, hK_all.2.2.2.1, hK_all.2.2.2.2.1,
              hK_all.2.2.2.2.2.1, hK_all.2.2.2.2.2.2.1⟩
            ht hx (Or.inl ⟨rfl, sectorPos_pi_div_four_re_pos_and_im_nonneg hzP⟩)
          have hfn_t : (fun y ↦ reducedGreensKernel (fun r ↦ 1 / (4 * r)) Gext t y z) =
              fun y ↦ reducedGreensKernel (fun r ↦ 1 / (4 * r))
                (fun r q ζ ↦ pointLinearCombo ωP ωM cPp cPn cMp cMn c0p c0n r q z ζ) t y z :=
            funext (heq t)
          have hfn_x : (fun s ↦ reducedGreensKernel (fun r ↦ 1 / (4 * r)) Gext s x z) =
              fun s ↦ reducedGreensKernel (fun r ↦ 1 / (4 * r))
                (fun r q ζ ↦ pointLinearCombo ωP ωM cPp cPn cMp cMn c0p c0n r q z ζ) s x z :=
            funext fun s ↦ heq s x
          rw [heq t x, hfn_t, hfn_x]
          simpa [A₀, A₁, A₂, B₀, B₁, B₂] using hb
        · have hre : ¬ 0 ≤ z.re := by
            have := (sectorPos_pi_div_four_re_pos_and_im_nonneg hzN).1; simpa using this
          have heq : ∀ s y, reducedGreensKernel (fun r ↦ 1 / (4 * r)) Gext s y z =
              reducedGreensKernel (fun r ↦ 1 / (4 * r))
                (fun r q ζ ↦ pointLinearCombo ωP ωM dPp dPn dMp dMn d0p d0n r q (-z) ζ)
                s y z := fun s y ↦ by
            rw [reducedGreensKernel_def, reducedGreensKernel_def]
            dsimp only [Gext, GN]; rw [ite_eq_right hre]
          have hb := reducedKernel_pointLinearCombo_bounds ωP ωM dPp dPn dMp dMn d0p d0n K
            ⟨hK_all.1, hK_all.2.2.2.2.2.2.2.1, hK_all.2.2.2.2.2.2.2.2.1,
              hK_all.2.2.2.2.2.2.2.2.2.1, hK_all.2.2.2.2.2.2.2.2.2.2.1,
              hK_all.2.2.2.2.2.2.2.2.2.2.2.1, hK_all.2.2.2.2.2.2.2.2.2.2.2.2⟩
            ht hx (Or.inr ⟨rfl, sectorPos_pi_div_four_re_pos_and_im_nonneg hzN⟩)
          have hfn_t : (fun y ↦ reducedGreensKernel (fun r ↦ 1 / (4 * r)) Gext t y z) =
              fun y ↦ reducedGreensKernel (fun r ↦ 1 / (4 * r))
                (fun r q ζ ↦ pointLinearCombo ωP ωM dPp dPn dMp dMn d0p d0n r q (-z) ζ)
                t y z :=
            funext (heq t)
          have hfn_x : (fun s ↦ reducedGreensKernel (fun r ↦ 1 / (4 * r)) Gext s x z) =
              fun s ↦ reducedGreensKernel (fun r ↦ 1 / (4 * r))
                (fun r q ζ ↦ pointLinearCombo ωP ωM dPp dPn dMp dMn d0p d0n r q (-z) ζ)
                s x z :=
            funext fun s ↦ heq s x
          rw [heq t x, hfn_t, hfn_x]
          simpa [A₀, A₁, A₂, B₀, B₁, B₂] using hb
      · intro x _
        refine ⟨⟨4 * K * (2 * (TauCeti.Real.erfc (-|ωP|) * Real.exp (|ωP| ^ 2) +
            TauCeti.Real.erfc (-|ωM|) * Real.exp (|ωM| ^ 2)) + 1 / Real.sqrt Real.pi), ?_⟩,
          ⟨0, Eventually.of_forall fun _ ↦ le_rfl⟩⟩
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have ht_pos : 0 < t := ht.1
        have hsqrt4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hsqrt_a : Real.sqrt (1 / (4 * t)) = 1 / (2 * Real.sqrt t) := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
        have hlam_bd : ∀ ω : ℝ, ‖scaledErfcLambda ((ω * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ)‖ ≤
            TauCeti.Real.erfc (-|ω|) * Real.exp (|ω| ^ 2) := fun ω ↦ by
          refine (norm_scaledErfcLambda_le_of_re_ge (r := -|ω|) ?_).trans_eq (by rw [neg_sq])
          rw [Complex.ofReal_re]
          have hst_le : Real.sqrt t / Real.sqrt 2 ≤ 1 := by
            rw [div_le_one (Real.sqrt_pos.mpr two_pos)]
            exact Real.sqrt_le_sqrt (by linarith [ht.2])
          have hneg := mul_le_mul_of_nonneg_left (neg_abs_le ω)
            (by positivity : 0 ≤ Real.sqrt t / Real.sqrt 2)
          have hmag : -|ω| ≤ -|ω| * (Real.sqrt t / Real.sqrt 2) := by nlinarith [abs_nonneg ω]
          linarith [show ω * Real.sqrt t / Real.sqrt 2 = ω * (Real.sqrt t / Real.sqrt 2) by ring]
        have hL_le : pointBoundL ωP ωM t * (2 * Real.sqrt t) ≤
            2 * (TauCeti.Real.erfc (-|ωP|) * Real.exp (|ωP| ^ 2) +
              TauCeti.Real.erfc (-|ωM|) * Real.exp (|ωM| ^ 2)) + 1 / Real.sqrt Real.pi := by
          rw [pointBoundL_def]
          have h2 : (‖scaledErfcLambda ((ωP * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ)‖ +
              ‖scaledErfcLambda ((ωM * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ)‖) *
                (2 * Real.sqrt t) ≤
              (TauCeti.Real.erfc (-|ωP|) * Real.exp (|ωP| ^ 2) +
                TauCeti.Real.erfc (-|ωM|) * Real.exp (|ωM| ^ 2)) * 2 :=
            mul_le_mul (add_le_add (hlam_bd ωP) (hlam_bd ωM))
              (by linarith [Real.sqrt_le_one.mpr ht.2.le]) (by positivity)
              (add_nonneg ((norm_nonneg _).trans (hlam_bd ωP))
                ((norm_nonneg _).trans (hlam_bd ωM)))
          have hg : (1 / (2 * Real.sqrt (Real.pi * t))) * (2 * Real.sqrt t) =
              1 / Real.sqrt Real.pi := by
            rw [Real.sqrt_mul Real.pi_pos.le]
            field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr ht_pos).ne']
          linarith [add_mul (‖scaledErfcLambda ((ωP * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ)‖ +
            ‖scaledErfcLambda ((ωM * Real.sqrt t / Real.sqrt 2 : ℝ) : ℂ)‖)
            (1 / (2 * Real.sqrt (Real.pi * t))) (2 * Real.sqrt t), hg]
        dsimp only [A₀]; rw [pointBoundA0_def, hsqrt_a]
        calc 4 * K * pointBoundL ωP ωM t / (1 / (2 * Real.sqrt t))
            _ = 4 * K * (pointBoundL ωP ωM t * (2 * Real.sqrt t)) := by
              field_simp [(Real.sqrt_pos.mpr ht_pos).ne']
            _ ≤ 4 * K * (2 * (TauCeti.Real.erfc (-|ωP|) * Real.exp (|ωP| ^ 2) +
                TauCeti.Real.erfc (-|ωM|) * Real.exp (|ωM| ^ 2)) + 1 / Real.sqrt Real.pi) :=
              mul_le_mul_of_nonneg_left hL_le (by positivity)
      · intro t ht; rw [timeInterval_top] at ht; have ht' : 0 < t := ht
        rw [hasBoundaryCoeffBounds_def]
        rcases pointMatrix_dichotomy hϕ hαβ with ⟨hM0, hN0, _⟩ | hN0
        · right; left; exact ⟨hM0, hN0,
            ⟨A₀ t 0, Eventually.of_forall fun _ ↦ by
              dsimp only [A₀]; rw [pointBoundA0_def, pointBoundA0_def]⟩,
            ⟨0, Eventually.of_forall fun _ ↦ le_rfl⟩⟩
        · right; right; refine ⟨hN0,
            ⟨A₀ t 0, Eventually.of_forall fun _ ↦ by
              dsimp only [A₀]; rw [pointBoundA0_def, pointBoundA0_def]⟩,
            ⟨A₁ t 1, ?_⟩, ⟨0, Eventually.of_forall fun _ ↦ le_rfl⟩,
            ⟨1, Eventually.of_forall fun _ ↦ le_rfl⟩⟩
          filter_upwards [mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
            ⟨Ioo (-1 : ℝ) 1, Ioo_mem_nhds (by norm_num) (by norm_num),
              fun _ hx ↦ hx.1⟩] with x hx
          have hL0 : 0 ≤ pointBoundL ωP ωM t := pointBoundL_nonneg ωP ωM t
          have habs : |x| ≤ 1 := (abs_lt.mpr hx).le
          have hdiv : 2 * (|x| + 1) / t ≤ 2 * (|(1 : ℝ)| + 1) / t := by
            rw [abs_one]
            exact div_le_div_of_nonneg_right (by linarith [habs]) ht'.le
          dsimp only [A₁]; rw [pointBoundA1_def, pointBoundA1_def]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add_right hdiv _)
              (by dsimp only [K]; positivity)) hL0
  · intro x hx
    refine ⟨|x| + 1, by linarith [abs_nonneg x], fun φ hφ ↦ ?_⟩
    have hx₀ : 0 < |x| + 1 := by positivity
    have hsplit : ∀ t : ℝ,
        (∫ y in (- (|x| + 1))..(|x| + 1), pointInteractionGreen ϕ α β t x y * φ y) =
        (∫ y in (- (|x| + 1))..(|x| + 1), pointMuPlus ϕ α β x y *
          pointKernelG1 ωP t x ((|y| : ℝ) : ℂ) * φ y) +
        (∫ y in (- (|x| + 1))..(|x| + 1), pointMuMinus ϕ α β x y *
          pointKernelG1 ωM t x ((|y| : ℝ) : ℂ) * φ y) +
        (∫ y in (- (|x| + 1))..(|x| + 1), pointMuZero ϕ α β x y *
          pointKernelG0 t x ((|y| : ℝ) : ℂ) * φ y) +
        (∫ y in (- (|x| + 1))..(|x| + 1), pointKernelFree t x y * φ y) := fun t ↦ by
      have hi : ∀ (K : ℂ → ℂ) (μ : ℝ → ℂ), Continuous (fun y : ℝ ↦ K ((y : ℂ))) →
          (∀ y > 0, μ y = μ 1) → (∀ y < 0, μ y = μ (-1)) →
          IntervalIntegrable (fun y ↦ μ y * K ((|y| : ℝ) : ℂ) * φ y) volume
            (-(|x| + 1)) (|x| + 1) := fun K μ hK hpos hneg ↦ by
        have hKabs : Continuous (fun y : ℝ ↦ K ((|y| : ℝ) : ℂ)) := hK.comp continuous_abs
        have hcL : ContinuousOn (fun y ↦ μ (-1) * K ((|y| : ℝ) : ℂ) * φ y)
            (Icc (-(|x| + 1)) 0) :=
          (continuousOn_const.mul hKabs.continuousOn).mul
            (hφ.continuousOn.mono (Icc_subset_Icc_right hx₀.le))
        have hiL : IntervalIntegrable (fun y ↦ μ y * K ((|y| : ℝ) : ℂ) * φ y) volume
            (-(|x| + 1)) 0 := by
          refine hcL.intervalIntegrable_of_Icc (by linarith) |>.congr_ae ?_
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc,
            Set.uIoc_of_le (by linarith)]
          filter_upwards [show ∀ᵐ y : ℝ ∂volume, y ≠ 0 by rw [ae_iff]; simp] with y hy0 hy
          rw [hneg y (lt_of_le_of_ne hy.2 hy0)]
        have hcR : ContinuousOn (fun y ↦ μ 1 * K ((|y| : ℝ) : ℂ) * φ y) (Icc 0 (|x| + 1)) :=
          (continuousOn_const.mul hKabs.continuousOn).mul
            (hφ.continuousOn.mono (Icc_subset_Icc_left (by linarith)))
        have hiR : IntervalIntegrable (fun y ↦ μ y * K ((|y| : ℝ) : ℂ) * φ y) volume
            0 (|x| + 1) := by
          refine hcR.intervalIntegrable_of_Icc hx₀.le |>.congr_ae ?_
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hx₀.le]
          exact Filter.Eventually.of_forall fun y hy ↦ by rw [hpos y hy.1]
        exact hiL.trans hiR
      have hi1 := hi (pointKernelG1 ωP t x) (pointMuPlus ϕ α β x)
        ((differentiable_pointKernelG1 ωP t x).continuous.comp Complex.continuous_ofReal)
        (fun y hy ↦ by rw [(pointMu_y_eq ϕ α β hy.ne').1, ite_eq_left hy])
        (fun y hy ↦ by rw [(pointMu_y_eq ϕ α β hy.ne).1, ite_eq_right (not_lt.mpr hy.le)])
      have hi2 := hi (pointKernelG1 ωM t x) (pointMuMinus ϕ α β x)
        ((differentiable_pointKernelG1 ωM t x).continuous.comp Complex.continuous_ofReal)
        (fun y hy ↦ by rw [(pointMu_y_eq ϕ α β hy.ne').2.1, ite_eq_left hy])
        (fun y hy ↦ by rw [(pointMu_y_eq ϕ α β hy.ne).2.1, ite_eq_right (not_lt.mpr hy.le)])
      have hi3 := hi (pointKernelG0 t x) (pointMuZero ϕ α β x)
        ((differentiable_pointKernelG0 t x).continuous.comp Complex.continuous_ofReal)
        (fun y hy ↦ by rw [(pointMu_y_eq ϕ α β hy.ne').2.2, ite_eq_left hy])
        (fun y hy ↦ by rw [(pointMu_y_eq ϕ α β hy.ne).2.2, ite_eq_right (not_lt.mpr hy.le)])
      have hi4 : IntervalIntegrable (fun y ↦ pointKernelFree t x y * φ y) volume
          (-(|x| + 1)) (|x| + 1) :=
        ((((differentiable_pointKernelFree t x).continuous.comp
          Complex.continuous_ofReal).continuousOn).mul hφ.continuousOn).intervalIntegrable_of_Icc
          (by linarith)
      rw [← intervalIntegral.integral_add hi1 hi2,
        ← intervalIntegral.integral_add (hi1.add hi2) hi3,
        ← intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [pointInteractionGreen_def, pointKernelG1_def, pointKernelG1_def, pointKernelG0_def,
        pointKernelFree_def]
      simp only [Complex.ofReal_add, Complex.ofReal_sub, div_eq_mul_inv, mul_assoc]; ring
    simp_rw [hsplit]
    have h1 := tendsto_integral_mul_pointKernelG1 ωP hx hx₀
      (μ := pointMuPlus ϕ α β x) (cPos := pointMuPlus ϕ α β x 1) (cNeg := pointMuPlus ϕ α β x (-1))
      (fun y hy ↦ by rw [(pointMu_y_eq ϕ α β hy.ne').1, ite_eq_left hy])
      (fun y hy ↦ by rw [(pointMu_y_eq ϕ α β hy.ne).1, ite_eq_right (not_lt.mpr hy.le)]) hφ
    have h2 := tendsto_integral_mul_pointKernelG1 ωM hx hx₀
      (μ := pointMuMinus ϕ α β x) (cPos := pointMuMinus ϕ α β x 1)
      (cNeg := pointMuMinus ϕ α β x (-1))
      (fun y hy ↦ by rw [(pointMu_y_eq ϕ α β hy.ne').2.1, ite_eq_left hy])
      (fun y hy ↦ by rw [(pointMu_y_eq ϕ α β hy.ne).2.1, ite_eq_right (not_lt.mpr hy.le)]) hφ
    have h3 := tendsto_integral_mul_pointKernelG0 hx hx₀
      (μ := pointMuZero ϕ α β x) (cPos := pointMuZero ϕ α β x 1) (cNeg := pointMuZero ϕ α β x (-1))
      (fun y hy ↦ by rw [(pointMu_y_eq ϕ α β hy.ne').2.2, ite_eq_left hy])
      (fun y hy ↦ by rw [(pointMu_y_eq ϕ α β hy.ne).2.2, ite_eq_right (not_lt.mpr hy.le)]) hφ
    have h4 := tendsto_integral_pointKernelFree (by linarith [abs_nonneg x] : |x| < |x| + 1) hφ
    simpa using (((h1.add h2).add h3).add h4)

/-- Formal counterexample refuting the literal Case I weight formula in `main.tex:1066`: at
`ϕ = π / 2`, `α = 1`, `β = 0`, `t = 1`, `y = 1`, the literal expression violates
`SatisfiesTransmission`. -/
theorem not_satisfiesTransmission_pointInteractionGreenLiteralTypo :
    Real.pi / 2 ∈ Ico 0 Real.pi ∧ ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 ∧
      (1 : ℝ) ∈ timeInterval ⊤ ∧ (1 : ℝ) ≠ 0 ∧
      ¬ SatisfiesTransmission (1 - unitaryPointMatrix (Real.pi / 2) 1 0)
        (Complex.I • (1 + unitaryPointMatrix (Real.pi / 2) 1 0))
        (fun x ↦ pointInteractionGreenLiteralTypo (Real.pi / 2) 1 0 1 x 1) := by
  refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, by norm_num,
    by simp [zero_lt_one], one_ne_zero, fun h ↦ ?_⟩
  set M := 1 - unitaryPointMatrix (Real.pi / 2) 1 0
  set N := Complex.I • (1 + unitaryPointMatrix (Real.pi / 2) 1 0)
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have hM : M = (1 - Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp only [M]; rw [unitaryPointMatrix_def, hexp]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hN : N = (-1 + Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp only [N]; rw [unitaryPointMatrix_def, hexp]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> linear_combination Complex.I_sq
  have hN0 : N ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; rw [hN] at h00
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h00
    exact absurd (congrArg Complex.re h00) (by norm_num)
  have hM0 : M ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; rw [hM] at h00
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h00
    exact absurd (congrArg Complex.re h00) (by norm_num)
  rw [satisfiesTransmission_def] at h
  rcases h with ⟨hM', _⟩ | ⟨_, hN', _⟩ | ⟨_, uPos, uNeg, duPos, duNeg, hp, hn, hdp, hdn, heq⟩
  · exact hM0 hM'
  · exact hN0 hN'
  · let uc := fun x : ℝ ↦ pointLinearCombo (-1) (-1) (-1 / 2 : ℂ) 0 (-1 / 2 : ℂ) 0 1 (-1)
      1 x (1 : ℂ) (1 : ℂ)
    have hωP : pointOmegaPlus (Real.pi / 2) 1 = -1 := by
      simp [pointOmegaPlus_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hωM : pointOmegaMinus (Real.pi / 2) 1 = -1 := by
      simp [pointOmegaMinus_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have heta : ∀ x : ℝ, pointEta 1 0 x 1 = 0 := fun x ↦ by simp [pointEta_def]
    have huc : ∀ x ≠ 0, pointInteractionGreenLiteralTypo (Real.pi / 2) 1 0 1 x 1 = uc x :=
      fun x hx ↦ by
        rcases lt_or_gt_of_ne hx with hxn | hyp
        · simp [pointInteractionGreenLiteralTypo_def, pointLinearCombo_def, hωP, hωM, heta,
            pointMuZero_def, Real.cos_pi_div_two, not_lt.mpr hxn.le, hxn,
            heavisideStep_of_nonpos hxn.le, uc]
        · simp [pointInteractionGreenLiteralTypo_def, pointLinearCombo_def, hωP, hωM, heta,
            pointMuZero_def, Real.cos_pi_div_two, hyp, uc]
    have hu_pos : (fun x ↦ pointInteractionGreenLiteralTypo (Real.pi / 2) 1 0 1 x 1) =ᶠ[𝓝[>] 0]
        uc := eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ huc x hx.ne'
    have hdu_pos : deriv (fun x ↦ pointInteractionGreenLiteralTypo (Real.pi / 2) 1 0 1 x 1)
        =ᶠ[𝓝[>] 0] deriv uc := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun s hs ↦ huc s (ne_of_gt hs))
    obtain ⟨hp', _, hdp', _⟩ := tendsto_pointLinearCombo_zero_pm (ωP := -1) (ωM := -1)
      (cP_pos := (-1 / 2 : ℂ)) (cP_neg := 0) (cM_pos := (-1 / 2 : ℂ)) (cM_neg := 0)
      (c0_pos := 1) (c0_neg := -1) one_pos 1
    have huP := tendsto_nhds_unique hp (hp'.congr' (by simpa [uc] using hu_pos.symm))
    have hduP := tendsto_nhds_unique hdp (hdp'.congr' (by simpa [uc] using hdu_pos.symm))
    have hrow0 := congrFun heq 0
    rw [hM, hN] at hrow0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Fin.zero_ne_one, ↓reduceIte, mul_one, mul_zero] at hrow0
    rw [huP, hduP] at hrow0
    simp only [abs_one, Complex.ofReal_one, Complex.ofReal_neg] at hrow0
    set g0 : ℂ := pointKernelG0 1 0 1
    have hg0_eq : 4 * (1 - Complex.I) * g0 = 0 := by linear_combination hrow0
    have h4 : (4 * (1 - Complex.I) : ℂ) ≠ 0 := mul_ne_zero (by norm_num)
      (fun h ↦ absurd (congrArg Complex.re h) (by norm_num))
    exact pointKernelG0_ne_zero one_pos 0 1 ((mul_eq_zero.mp hg0_eq).resolve_left h4)

end Papers.arxiv_2203_10055
