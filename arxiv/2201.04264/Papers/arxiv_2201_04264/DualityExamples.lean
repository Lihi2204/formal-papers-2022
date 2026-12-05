module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Jiang, Rui Shen, Zhiqing Meng, Chuangyin Dang, "Optimization Condition and Algorithm of
Optimization with Convertible Nonconvex Function", arXiv:2201.04264 (staged source, 2022-01-11),
https://arxiv.org/abs/2201.04264. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import «Papers».arxiv_2201_04264.Duality

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lagrangian Duality: Nonconvex Counterexamples and Worked Example (Example 6)

Concrete nonconvex counterexamples witnessing the missing hypotheses in Corollary 3 and
Proposition 5(i), (iii), together with the explicit closed-form dual function and exact augmented
Lagrangian penalty analysis for Example 6.

## Main declarations

- **Nonconvex counterexamples**: `corollary4_counterexample`,
  `proposition5_i_iii_counterexample`.
- **Example 6**: `example6Fun`, `example6Form`, `example6Form_dualFun_eq`,
  `example6Form_dualFunPlus_eq`, `example6Form_optimal`.

## Source correspondence

Anchored to Section 4 (lines 749–768, 830–870) of `CNP2_arXiv.tex`
(`arXiv:2201.04264v1`):

- Corollary 3 (lines 749–754): `corollary4_counterexample` on the nonconvex exact differentiable
  form `doubleWellForm` representing `doubleWellFun`.
- Proposition 5(i), (iii) (lines 756–768): `proposition5_i_iii_counterexample` on the nonconvex
  exact differentiable form `doubleWellForm` representing `doubleWellFun`.
- Example 6 (lines 830–870): `example6Fun`, `example6Form`, `example6Form_dualFun_eq`,
  `example6Form_dualFunPlus_eq`, `example6Form_optimal`.

## Formalization notes

Two statement discrepancies in `arXiv:2201.04264v1` are witnessed on the nonconvex exact
differentiable convertible form `doubleWellForm` (`f(x) = (‖x‖² - 1)²`):

1. **Corollary 3 (lines 749–754)**: Only complementary slackness `\eqref{eq:d23}` is assumed,
   omitting gradient stationarity `\eqref{eq:d22}` (`∇ L = 0`); witnessed at `z* = 0`, `u* = 0`,
   `v* = 0` (`corollary4_counterexample`).
2. **Proposition 5(i), (iii) (lines 757–759, 763–765)**: Minimizing `L(·; u*, v*)` (resp. `L_+`)
   at `z*` does not imply that `(z*; u*, v*)` is a saddle point without primal feasibility and
   complementary slackness; witnessed at `z* = (2 e₀, 1)`, `u* = 0`, `v* = 0`
   (`proposition5_i_iii_counterexample`).
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2201_04264

section Counterexamples

private lemma doubleWellForm_dualFun_zero :
    doubleWellForm.dualFun 0 0 = (0 : EReal) := by
  refine le_antisymm ?_ ((doubleWellForm.le_dualFun_iff).2 fun z ↦ ?_)
  · have h0 := doubleWellForm.dualFun_le_lagrangian
      (pairLp (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))) 0 0
    simpa [ConvertibleForm.lagrangian_apply, doubleWellForm] using h0
  · norm_cast
    simp only [ConvertibleForm.lagrangian_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero]
    exact sq_nonneg _

/-- Counterexample on the genuinely nonconvex exact differentiable form `doubleWellForm`
(`f(x) = (‖x‖² - 1)²`) showing that global convexity of `L(·; u*, v*)`, feasibility
`z* ∈ exactSet doubleWellFun`, `0 ≤ u*`, and complementary slackness `u*ᵢ gᵢ(z*) = 0` do not imply
`L(z*; u*, v*) = θ(u*, v*)` or `g(z*) = θ(u*, v*)` without gradient stationarity at `z*`. -/
theorem corollary4_counterexample :
    let zStar : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := 0
    let uStar : Fin 1 → ℝ := 0
    let vStar : Fin 1 → ℝ := 0
    ¬ ConvexOn ℝ Set.univ doubleWellFun ∧
      doubleWellForm.IsExact doubleWellFun ∧
      doubleWellForm.IsDifferentiable ∧
      zStar ∈ doubleWellForm.exactSet doubleWellFun ∧
      (∀ i, 0 ≤ uStar i) ∧
      ConvexOn ℝ Set.univ (fun z ↦ doubleWellForm.lagrangian z uStar vStar) ∧
      (∀ i, uStar i * doubleWellForm.gIneq i zStar = 0) ∧
      (doubleWellForm.lagrangian zStar uStar vStar : EReal) ≠ doubleWellForm.dualFun uStar vStar ∧
      (doubleWellForm.g zStar : EReal) ≠ doubleWellForm.dualFun uStar vStar := by
  let zStar : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := 0
  let uStar : Fin 1 → ℝ := 0
  let vStar : Fin 1 → ℝ := 0
  have hprops := doubleWellForm_properties
  have hex : doubleWellForm.IsExact doubleWellFun := hprops.1
  have hdiff : doubleWellForm.IsDifferentiable := hprops.2.1.2.1
  have hnonconv : ¬ ConvexOn ℝ Set.univ doubleWellFun := hprops.2.2.1
  have hz_feas : zStar ∈ doubleWellForm.feasibleSet := by
    refine (doubleWellForm.mem_feasibleSet_iff).2 ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp [doubleWellForm, negNormSqForm, zStar]
    · simp [doubleWellForm, negNormSqForm, zStar]
  have hz_ex : zStar ∈ doubleWellForm.exactSet doubleWellFun :=
    hex.mem_exactSet_iff.2 hz_feas
  have hconvL : ConvexOn ℝ Set.univ (fun z ↦ doubleWellForm.lagrangian z uStar vStar) :=
    hex.represents.isConvex.1.congr fun z _ ↦ by
      simp [ConvertibleForm.lagrangian_apply, uStar, vStar]
  have hg1 : doubleWellForm.g zStar = 1 := by
    simp [doubleWellForm, zStar]
  have hL1 : doubleWellForm.lagrangian zStar uStar vStar = 1 := by
    simp [ConvertibleForm.lagrangian_apply, uStar, vStar, hg1]
  refine ⟨hnonconv, hex, hdiff, hz_ex, fun _ ↦ le_rfl, hconvL, fun _ ↦ by simp, ?_, ?_⟩
  · rw [hL1, doubleWellForm_dualFun_zero]; norm_num
  · rw [hg1, doubleWellForm_dualFun_zero]; norm_num

/-- Counterexample on the genuinely nonconvex exact differentiable form `doubleWellForm`
(`f(x) = (‖x‖² - 1)²`) showing that `(L(z*; u*, v*) : EReal) = θ(u*, v*)` (resp. `L_+`, `θ_+`) at
`0 ≤ u*, 0 ≤ v*` does not imply that `(z*; u*, v*)` is a saddle point of `L` or `L_+` without
primal feasibility and complementary slackness. -/
theorem proposition5_i_iii_counterexample :
    let zStar : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
      pairLp (EuclideanSpace.single 0 (2 : ℝ)) (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
    let uStar : Fin 1 → ℝ := 0
    let vStar : Fin 1 → ℝ := 0
    ¬ ConvexOn ℝ Set.univ doubleWellFun ∧
      doubleWellForm.IsExact doubleWellFun ∧
      doubleWellForm.IsDifferentiable ∧
      (∀ i, 0 ≤ uStar i) ∧
      (∀ j, 0 ≤ vStar j) ∧
      (doubleWellForm.lagrangian zStar uStar vStar : EReal) =
        doubleWellForm.dualFun uStar vStar ∧
      (doubleWellForm.lagrangianPlus zStar uStar vStar : EReal) =
        doubleWellForm.dualFunPlus uStar vStar ∧
      ¬ doubleWellForm.IsSaddlePoint zStar uStar vStar ∧
      ¬ doubleWellForm.IsSaddlePointPlus zStar uStar vStar := by
  let zStar : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    pairLp (EuclideanSpace.single 0 (2 : ℝ)) (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
  let uStar : Fin 1 → ℝ := 0
  let vStar : Fin 1 → ℝ := 0
  have hprops := doubleWellForm_properties
  have hex : doubleWellForm.IsExact doubleWellFun := hprops.1
  have hdiff : doubleWellForm.IsDifferentiable := hprops.2.1.2.1
  have hnonconv : ¬ ConvexOn ℝ Set.univ doubleWellFun := hprops.2.2.1
  have hL0 : doubleWellForm.lagrangian zStar uStar vStar = 0 := by
    simp [ConvertibleForm.lagrangian_apply, doubleWellForm, zStar, uStar, vStar]
  have heq : (doubleWellForm.lagrangian zStar uStar vStar : EReal) =
      doubleWellForm.dualFun uStar vStar := by
    rw [hL0, doubleWellForm_dualFun_zero]; rfl
  have heqPlus : (doubleWellForm.lagrangianPlus zStar uStar vStar : EReal) =
      doubleWellForm.dualFunPlus uStar vStar := by
    simpa only [ConvertibleForm.lagrangianPlus_apply, ConvertibleForm.lagrangian_apply,
      ConvertibleForm.dualFunPlus_apply, ConvertibleForm.dualFun_apply] using heq
  have hh_pos : doubleWellForm.hEq 0 zStar = 3 := by
    change ‖EuclideanSpace.single (0 : Fin 2) (2 : ℝ)‖ ^ 2 - (1 : ℝ) = 3
    have h2 : ‖(EuclideanSpace.single (0 : Fin 2) (2 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
      simp
    rw [h2]; norm_num
  have hL1 : doubleWellForm.lagrangian zStar 0 (fun _ ↦ 1) = 3 := by
    rw [ConvertibleForm.lagrangian_apply, Fin.sum_univ_one, Fin.sum_univ_one, hh_pos]
    simp [doubleWellForm, zStar]
  have hnot_sp : ¬ doubleWellForm.IsSaddlePoint zStar uStar vStar := by
    intro hs
    have hle := ((doubleWellForm.isSaddlePoint_iff).1 hs).2.1 0 (fun _ ↦ le_rfl) (fun _ ↦ 1)
    rw [hL1, hL0] at hle
    norm_num at hle
  have hnot_spp : ¬ doubleWellForm.IsSaddlePointPlus zStar uStar vStar := by
    intro hs
    have hle := ((doubleWellForm.isSaddlePointPlus_iff).1 hs).2.2.1
      0 (fun _ ↦ le_rfl) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    change doubleWellForm.lagrangian zStar 0 (fun _ ↦ 1) ≤
      doubleWellForm.lagrangian zStar uStar vStar at hle
    rw [hL1, hL0] at hle
    norm_num at hle
  exact ⟨hnonconv, hex, hdiff, fun _ ↦ le_rfl, fun _ ↦ le_rfl, heq, heqPlus, hnot_sp, hnot_spp⟩

/-! ### Example 6 -/

/-- Nonconvex and nonsmooth objective `x ↦ |x₀ * x₁| ^ (1 / 3) + x₀² + x₁²` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def example6Fun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |x 0 * x 1| ^ ((1 : ℝ) / 3) + x 0 ^ 2 + x 1 ^ 2

theorem example6Fun_def (x : EuclideanSpace ℝ (Fin 2)) :
    example6Fun x = |x 0 * x 1| ^ ((1 : ℝ) / 3) + x 0 ^ 2 + x 1 ^ 2 := rfl

/-- Convertible nonconvex form on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)` for
`example6Fun`. -/
noncomputable def example6Form :
    ConvertibleForm (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 4)) 1 4 where
  g z := sndLp z 3 + fstLp z 0 ^ 2 + fstLp z 1 ^ 2
  gIneq _ z := -sndLp z 3
  hEq j z := match j with
    | 0 => (1 / 2 : ℝ) * (fstLp z 0 + fstLp z 1) ^ 2 - sndLp z 0 - (1 / 2 : ℝ) * sndLp z 1
    | 1 => fstLp z 0 ^ 2 + fstLp z 1 ^ 2 - sndLp z 1
    | 2 => sndLp z 0 ^ 2 - sndLp z 2
    | 3 => sndLp z 3 ^ 6 - sndLp z 2

theorem example6Form_g (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))) :
    example6Form.g z = sndLp z 3 + fstLp z 0 ^ 2 + fstLp z 1 ^ 2 := rfl

theorem example6Form_gIneq (i : Fin 1)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))) :
    example6Form.gIneq i z = -sndLp z 3 := rfl

theorem example6Form_hEq_zero
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))) :
    example6Form.hEq 0 z =
      (1 / 2 : ℝ) * (fstLp z 0 + fstLp z 1) ^ 2 - sndLp z 0 - (1 / 2 : ℝ) * sndLp z 1 := rfl

theorem example6Form_hEq_one
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))) :
    example6Form.hEq 1 z = fstLp z 0 ^ 2 + fstLp z 1 ^ 2 - sndLp z 1 := rfl

theorem example6Form_hEq_two
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))) :
    example6Form.hEq 2 z = sndLp z 0 ^ 2 - sndLp z 2 := rfl

theorem example6Form_hEq_three
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))) :
    example6Form.hEq 3 z = sndLp z 3 ^ 6 - sndLp z 2 := rfl

private noncomputable def ex6AuxPoint (y0 y1 y2 y3 : ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) :=
  pairLp (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![y0, y1, y2, y3])

private lemma example6Form_lagrangian_aux (u : Fin 1 → ℝ) (v : Fin 4 → ℝ) (y0 y1 y2 y3 : ℝ) :
    example6Form.lagrangian (ex6AuxPoint y0 y1 y2 y3) u v =
      (1 - u 0) * y3 + v 0 * (-y0 - (1 / 2 : ℝ) * y1) + v 1 * (-y1) +
        v 2 * (y0 ^ 2 - y2) + v 3 * (y3 ^ 6 - y2) := by
  simp only [ConvertibleForm.lagrangian_apply, example6Form_g, example6Form_gIneq,
    Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Fin.sum_univ_four, example6Form_hEq_zero, example6Form_hEq_one, example6Form_hEq_two,
    example6Form_hEq_three, ex6AuxPoint, fstLp_pairLp, sndLp_pairLp, PiLp.zero_apply,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

private lemma example6Form_dualFun_eq_bot_of_ne {u : Fin 1 → ℝ} {v : Fin 4 → ℝ}
    (hne : ¬ (u 0 = 1 ∧ v = 0)) : example6Form.dualFun u v = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro C
  suffices h : ∃ z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)),
      example6Form.lagrangian z u v < C by
    obtain ⟨z, hz⟩ := h
    exact (example6Form.dualFun_le_lagrangian z u v).trans_lt (EReal.coe_lt_coe hz)
  by_cases hv23 : v 2 + v 3 ≠ 0
  · refine ⟨ex6AuxPoint 0 0 ((C - 1) / (-(v 2 + v 3))) 0, ?_⟩
    rw [example6Form_lagrangian_aux]
    have hneg : -(v 2 + v 3) ≠ 0 := neg_ne_zero.2 hv23
    calc
      (1 - u 0) * 0 + v 0 * (-0 - (1 / 2 : ℝ) * 0) + v 1 * (-0) +
          v 2 * (0 ^ 2 - (C - 1) / (-(v 2 + v 3))) +
          v 3 * (0 ^ 6 - (C - 1) / (-(v 2 + v 3)))
        = -(v 2 + v 3) * ((C - 1) / (-(v 2 + v 3))) := by ring
      _ = C - 1 := mul_div_cancel₀ _ hneg
      _ < C := by linarith
  · push Not at hv23
    by_cases hv3 : v 3 < 0
    · let t : ℝ := max 1 ((|1 - u 0| + |C| + 1) / (-v 3))
      have ht1 : 1 ≤ t := le_max_left _ _
      have ht_pos : 0 < t := zero_lt_one.trans_le ht1
      have ht_bound : (|1 - u 0| + |C| + 1) / (-v 3) ≤ t := le_max_right _ _
      have hv3t : |1 - u 0| + v 3 * t ≤ -|C| - 1 := by
        have hmul := mul_le_mul_of_nonneg_left ht_bound (neg_pos.2 hv3).le
        rw [mul_div_cancel₀ _ (neg_pos.2 hv3).ne'] at hmul
        linarith
      have ht6 : t ^ 2 ≤ t ^ 6 := by
        calc t ^ 2 = t ^ 2 * 1 := (mul_one _).symm
          _ ≤ t ^ 2 * t ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ ht1) (sq_nonneg t)
          _ = t ^ 6 := by ring
      refine ⟨ex6AuxPoint 0 0 0 t, ?_⟩
      rw [example6Form_lagrangian_aux]
      calc
        (1 - u 0) * t + v 0 * (-0 - (1 / 2 : ℝ) * 0) + v 1 * (-0) + v 2 * (0 ^ 2 - 0) +
            v 3 * (t ^ 6 - 0)
          = (1 - u 0) * t + v 3 * t ^ 6 := by ring
        _ ≤ |1 - u 0| * t + v 3 * t ^ 2 := add_le_add
            (mul_le_mul_of_nonneg_right (le_abs_self _) ht_pos.le)
            (mul_le_mul_of_nonpos_left ht6 hv3.le)
        _ = (|1 - u 0| + v 3 * t) * t := by ring
        _ ≤ (-|C| - 1) * t := mul_le_mul_of_nonneg_right hv3t ht_pos.le
        _ ≤ (-|C| - 1) * 1 := by
            have hneg : -|C| - 1 ≤ 0 := by linarith [abs_nonneg C]
            nlinarith
        _ < C := by linarith [neg_abs_le C]
    · by_cases hv2 : v 2 < 0
      · let t : ℝ := max 1 ((|v 0| + |C| + 1) / (-v 2))
        have ht1 : 1 ≤ t := le_max_left _ _
        have ht_pos : 0 < t := zero_lt_one.trans_le ht1
        have ht_bound : (|v 0| + |C| + 1) / (-v 2) ≤ t := le_max_right _ _
        have hv2t : |v 0| + v 2 * t ≤ -|C| - 1 := by
          have hmul := mul_le_mul_of_nonneg_left ht_bound (neg_pos.2 hv2).le
          rw [mul_div_cancel₀ _ (neg_pos.2 hv2).ne'] at hmul
          linarith
        refine ⟨ex6AuxPoint t 0 0 0, ?_⟩
        rw [example6Form_lagrangian_aux]
        calc
          (1 - u 0) * 0 + v 0 * (-t - (1 / 2 : ℝ) * 0) + v 1 * (-0) + v 2 * (t ^ 2 - 0) +
              v 3 * (0 ^ 6 - 0)
            = (-v 0) * t + v 2 * t ^ 2 := by ring
          _ ≤ |v 0| * t + v 2 * t ^ 2 := by
              have hle : -v 0 ≤ |v 0| := neg_le_abs (v 0)
              nlinarith
          _ = (|v 0| + v 2 * t) * t := by ring
          _ ≤ (-|C| - 1) * t := mul_le_mul_of_nonneg_right hv2t ht_pos.le
          _ ≤ (-|C| - 1) * 1 := by
              have hneg : -|C| - 1 ≤ 0 := by linarith [abs_nonneg C]
              nlinarith
          _ < C := by linarith [neg_abs_le C]
      · have hv20 : v 2 = 0 := by linarith
        have hv30 : v 3 = 0 := by linarith
        by_cases hu0 : u 0 ≠ 1
        · have h1u : 1 - u 0 ≠ 0 := sub_ne_zero.2 hu0.symm
          refine ⟨ex6AuxPoint 0 0 0 ((C - 1) / (1 - u 0)), ?_⟩
          rw [example6Form_lagrangian_aux, hv20, hv30]
          calc
            (1 - u 0) * ((C - 1) / (1 - u 0)) + v 0 * (-0 - (1 / 2 : ℝ) * 0) + v 1 * (-0) +
                0 * (0 ^ 2 - 0) + 0 * (((C - 1) / (1 - u 0)) ^ 6 - 0)
              = (1 - u 0) * ((C - 1) / (1 - u 0)) := by ring
            _ = C - 1 := mul_div_cancel₀ _ h1u
            _ < C := by linarith
        · push Not at hu0
          by_cases hv0 : v 0 ≠ 0
          · have hnv0 : -v 0 ≠ 0 := neg_ne_zero.2 hv0
            refine ⟨ex6AuxPoint ((C - 1) / (-v 0)) 0 0 0, ?_⟩
            rw [example6Form_lagrangian_aux, hu0, hv20, hv30]
            calc
              (1 - 1) * 0 + v 0 * (-((C - 1) / (-v 0)) - (1 / 2 : ℝ) * 0) + v 1 * (-0) +
                  0 * (((C - 1) / (-v 0)) ^ 2 - 0) + 0 * (0 ^ 6 - 0)
                = (-v 0) * ((C - 1) / (-v 0)) := by ring
              _ = C - 1 := mul_div_cancel₀ _ hnv0
              _ < C := by linarith
          · push Not at hv0
            by_cases hv1 : v 1 ≠ 0
            · have hnv1 : -v 1 ≠ 0 := neg_ne_zero.2 hv1
              refine ⟨ex6AuxPoint 0 ((C - 1) / (-v 1)) 0 0, ?_⟩
              rw [example6Form_lagrangian_aux, hu0, hv0, hv20, hv30]
              calc
                (1 - 1) * 0 + 0 * (-0 - (1 / 2 : ℝ) * ((C - 1) / (-v 1))) +
                    v 1 * (-((C - 1) / (-v 1))) + 0 * (0 ^ 2 - 0) + 0 * (0 ^ 6 - 0)
                  = (-v 1) * ((C - 1) / (-v 1)) := by ring
                _ = C - 1 := mul_div_cancel₀ _ hnv1
                _ < C := by linarith
            · push Not at hv1
              exfalso
              refine hne ⟨hu0, ?_⟩
              ext j; fin_cases j <;> simp [hv0, hv1, hv20, hv30]

/-- Explicit closed form for the dual function `θ` of `example6Form`:
`θ(u, v) = 0` if `u 0 = 1 ∧ v = 0`, and `⊥` otherwise. -/
theorem example6Form_dualFun_eq (u : Fin 1 → ℝ) (v : Fin 4 → ℝ) :
    example6Form.dualFun u v = if u 0 = 1 ∧ v = 0 then (0 : EReal) else ⊥ := by
  split_ifs with h
  · refine le_antisymm ?_ ((example6Form.le_dualFun_iff).2 fun z ↦ ?_)
    · have h0 := example6Form.dualFun_le_lagrangian
        (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))) u v
      simpa [ConvertibleForm.lagrangian_apply, example6Form_g, example6Form_gIneq, h.1, h.2]
        using h0
    · norm_cast
      simp only [ConvertibleForm.lagrangian_apply, example6Form_g, example6Form_gIneq,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, h.1, h.2,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
      linarith [sq_nonneg (fstLp z 0), sq_nonneg (fstLp z 1)]
  · exact example6Form_dualFun_eq_bot_of_ne h

/-- Explicit closed form for `θ_+` of `example6Form`:
`θ_+(u, v) = 0` if `u 0 = 1 ∧ v = 0`, and `⊥` otherwise. -/
theorem example6Form_dualFunPlus_eq (u : Fin 1 → ℝ) (v : Fin 4 → ℝ) :
    example6Form.dualFunPlus u v = if u 0 = 1 ∧ v = 0 then (0 : EReal) else ⊥ := by
  simpa only [ConvertibleForm.dualFunPlus_apply, ConvertibleForm.dualFun_apply,
    ConvertibleForm.lagrangianPlus_apply, ConvertibleForm.lagrangian_apply] using
    example6Form_dualFun_eq u v

/-- At `u* 0 = 1`, `v* = 0`, the origin `0` is feasible for `example6Form`, attains zero duality
gap `g 0 = θ_+(u*, v*) = θ(u*, v*) = 0`, and minimizes `A_+(·; u*, v*, ρ)` globally for every
`ρ > 0`. -/
theorem example6Form_optimal :
    let uStar : Fin 1 → ℝ := fun _ ↦ 1
    let vStar : Fin 4 → ℝ := 0
    (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))) ∈
        example6Form.feasibleSet ∧
      example6Form.g 0 = 0 ∧
      (example6Form.g 0 : EReal) = example6Form.dualFunPlus uStar vStar ∧
      (example6Form.g 0 : EReal) = example6Form.dualFun uStar vStar ∧
      ∀ ρ > 0, IsMinOn (fun z ↦ example6Form.augLagrangianPlus z uStar vStar ρ) Set.univ 0 := by
  let uStar : Fin 1 → ℝ := fun _ ↦ 1
  let vStar : Fin 4 → ℝ := 0
  have hz : (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))) ∈
      example6Form.feasibleSet := by
    refine (example6Form.mem_feasibleSet_iff).2 ⟨fun _ ↦ ?_, fun j ↦ ?_⟩
    · simp [example6Form_gIneq]
    · fin_cases j <;> simp [example6Form_hEq_zero, example6Form_hEq_one,
        example6Form_hEq_two, example6Form_hEq_three]
  have hg0 : example6Form.g 0 = 0 := by simp [example6Form_g]
  have hd : example6Form.dualFun uStar vStar = (0 : EReal) := by
    rw [example6Form_dualFun_eq]; simp [uStar, vStar]
  have hdp : example6Form.dualFunPlus uStar vStar = (0 : EReal) := by
    rw [example6Form_dualFunPlus_eq]; simp [uStar, vStar]
  have hmin : ∀ ρ > 0,
      IsMinOn (fun z ↦ example6Form.augLagrangianPlus z uStar vStar ρ) Set.univ 0 := by
    intro ρ hρ z _
    have hL : example6Form.lagrangianPlus 0 uStar vStar ≤
        example6Form.lagrangianPlus z uStar vStar := by
      have heq : (example6Form.lagrangianPlus 0 uStar vStar : EReal) =
          example6Form.dualFunPlus uStar vStar := by
        rw [hdp]
        simp [ConvertibleForm.lagrangianPlus_apply, example6Form_g, example6Form_gIneq,
          uStar, vStar]
      exact (example6Form.isMinOn_univ_iff_lagrangianPlus_eq_dualFunPlus.2 heq) (mem_univ z)
    have hA_le := example6Form.lagrangianPlus_le_augLagrangianPlus z uStar vStar hρ.le
    dsimp only
    rw [example6Form.augLagrangianPlus_of_mem_feasibleSet hz uStar vStar ρ]
    exact hL.trans hA_le
  exact ⟨hz, hg0, by rw [hg0, hdp]; rfl, by rw [hg0, hd]; rfl, hmin⟩

end Counterexamples

end Papers.arxiv_2201_04264
