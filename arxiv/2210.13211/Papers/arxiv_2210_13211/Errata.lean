module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Fakhr-dine Nhari, P. Sam
   Johnson, "Controlled continuous $g$-frames and their duals in Hilbert spaces",
   arXiv:2210.13211, https://arxiv.org/abs/2210.13211. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13211.Characterizations
public import PaperLib.Analysis.GeneralizedFrame.Shift

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Controlled Continuous $g$-Frames: Genuine-Carrier Source Counterexamples

This module formalizes genuine-carrier counterexamples on Hilbert spaces satisfying every standing
hypothesis of Mohamed Rossafi, Fakhr-dine Nhari, and P. Sam Johnson, *"Controlled continuous
$g$-frames and their duals in Hilbert spaces"* (`arXiv:2210.13211`), illustrating the hypotheses
used in the repaired theorems of the companion modules.

## Main declarations

- `errata_example_1_5_diagTrigOp`, `errata_example_1_5_trigFunctional_noncommute`: failure of the
  diagonal trigonometric family under commuting `P, Q ∈ GL⁺(H)` and of `trigFunctional` without
  `Commute P Q`.
- `errata_sec2_noncommute_real`, `errata_sec2_nonreal_complex`,
  `errata_thm_2_6_gframe_noncommute`: failure of controlled frame-operator positivity and
  commuting characterization equivalences (including `QP⁻¹` via `scalarGFamily`) without operator
  commutativity.
- `errata_thm_3_3_infinite_dim`, `errata_thm_3_4_real_polarization`: infinite-dimensional
  unilateral-shift failure of two-sided lower bounds and real-polarization failure of
  `S_{PΛΓQ} = 1`.
- `errata_thm_3_5_noncommute`, `errata_thm_3_5_noncommute_real`, `errata_thm_3_5_not_sigmaFinite`:
  failure of the synthesis-operator converse characterization of `(P, Q)`-controlled continuous
  $g$-Bessel families without commutativity (over `ℂ` and `ℝ`) and without `[SigmaFinite μ]`.
- `errata_thm_3_6_continuous_measure`, `errata_thm_3_7_canonical_noncommute`: failure of the
  pointwise delta-section left-inverse identity on measures with a continuous component and of the
  `T = 0` candidate `Γ_w = Λ_w S_{PΛP}^{-1} P` without `Commute P S_Λ`.

## Source correspondence

- `main.tex` L191–195 (Example 1.5): `errata_example_1_5_diagTrigOp`,
  `errata_example_1_5_trigFunctional_noncommute`.
- `main.tex` L189, L205–258, L295–326 (Section 1 `S_{PΛQ}`, Theorems 2.1–2.3, 2.6, 2.7):
  `errata_sec2_noncommute_real`, `errata_sec2_nonreal_complex`,
  `errata_thm_2_6_gframe_noncommute`.
- `main.tex` L347–407 (Theorems 3.3, 3.4(4)): `errata_thm_3_3_infinite_dim`,
  `errata_thm_3_4_real_polarization`.
- `main.tex` L408–498 (Theorems 3.5–3.7): `errata_thm_3_5_noncommute`,
  `errata_thm_3_5_noncommute_real`, `errata_thm_3_5_not_sigmaFinite`,
  `errata_thm_3_6_continuous_measure`, `errata_thm_3_7_canonical_noncommute`.

## Formalization Notes

Every theorem in this module provides a compiling genuine-carrier counterexample accompanying
`README.md#formalization-notes`, proved under standard Lean axioms.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2210_13211

/-! ### Private Two-Dimensional Operator and Measure Helpers -/

private def matFinTwo {𝕜 : Type*} [RCLike 𝕜] (a b c d : 𝕜) :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![a * x 0 + b * x 1, c * x 0 + d * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add] <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring }

@[simp]
private lemma matFinTwo_apply {𝕜 : Type*} [RCLike 𝕜] (a b c d : 𝕜)
    (x : EuclideanSpace 𝕜 (Fin 2)) :
    matFinTwo a b c d x = WithLp.toLp 2 ![a * x 0 + b * x 1, c * x 0 + d * x 1] := rfl

private lemma isSelfAdjoint_matFinTwo_real (a b d : ℝ) :
    IsSelfAdjoint (matFinTwo a b b d) := isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
  simp only [coe_coe, matFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private def finTwoFiberSeq (𝕜 Ω : Type*) [RCLike 𝕜] (n : ℕ) (_ : Ω) :
    EuclideanSpace 𝕜 (Fin 2) :=
  WithLp.toLp 2 (if n % 2 = 0 then ![(1 : 𝕜), 0] else ![(0 : 𝕜), 1])

private lemma isMeasurableFiberSeq_finTwo (𝕜 Ω : Type*) [RCLike 𝕜] [MeasurableSpace Ω] :
    InnerProductSpace.IsMeasurableFiberSeq 𝕜 (finTwoFiberSeq 𝕜 Ω) := by
  refine ⟨fun w x ↦ subset_closure ?_, fun _ _ ↦ by
    dsimp only [finTwoFiberSeq]; exact measurable_const⟩
  rw [show x = x 0 • finTwoFiberSeq 𝕜 Ω 0 w + x 1 • finTwoFiberSeq 𝕜 Ω 1 w by
    ext i; fin_cases i <;> simp [finTwoFiberSeq]]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

private lemma isMeasurableGFamily_const_finTwo {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (μ : Measure Ω)
    (T : H →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) :
    InnerProductSpace.IsMeasurableGFamily (finTwoFiberSeq 𝕜 Ω) μ (fun _ ↦ T) := fun f n ↦ by
  change AEStronglyMeasurable
    (fun _ : Ω ↦ ⟪WithLp.toLp 2 (if n % 2 = 0 then ![(1 : 𝕜), 0] else ![(0 : 𝕜), 1]), T f⟫_𝕜) μ
  exact aestronglyMeasurable_const

private lemma diagFinTwo_nonneg {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
    0 ≤ diagFinTwo d₀ d₁ := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [coe_coe, diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · simp only [reApplyInnerSelf_apply, RCLike.re_to_real, diagFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma isStrictlyPositive_one {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H] :
    _root_.IsStrictlyPositive (1 : H →L[𝕜] H) :=
  isStrictlyPositive_of_smul_one_le (by simp) zero_lt_one (by simp [one_smul])

private lemma isStrictlyPositive_diagFinTwo {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) :
    _root_.IsStrictlyPositive (diagFinTwo d₀ d₁) := by
  let m : ℝ := min d₀ d₁
  have hsa := (nonneg_iff_isPositive.mp (diagFinTwo_nonneg hd₀.le hd₁.le)).isSelfAdjoint
  refine isStrictlyPositive_of_smul_one_le hsa (lt_min hd₀ hd₁) ?_
  rw [ContinuousLinearMap.le_def, ← nonneg_iff_isPositive,
    show diagFinTwo d₀ d₁ - m • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) =
      diagFinTwo (d₀ - m) (d₁ - m) by ext x i; fin_cases i <;> simp <;> ring]
  exact diagFinTwo_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _))

private lemma cfcSqrt_nine_smul_one :
    CFC.sqrt ((9 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) =
      (3 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have h9 : 0 ≤ (9 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    simpa only [zero_smul] using real_smul_one_le_real_smul_one
      (𝕜 := ℝ) (H := EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) ≤ 9)
  have h3 : 0 ≤ (3 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    simpa only [zero_smul] using real_smul_one_le_real_smul_one
      (𝕜 := ℝ) (H := EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) ≤ 3)
  exact ((eq_cfcSqrt_iff h9).mpr ⟨h3, by ext x i; fin_cases i <;> simp <;> ring⟩).symm

private abbrev μIcc : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

private lemma integrable_const_Icc_zero_one {E : Type*} [NormedAddCommGroup E] (c : E) :
    Integrable (fun _ : ℝ ↦ c) μIcc := continuousOn_const.integrableOn_Icc

private lemma integral_const_Icc_zero_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : E) : (∫ _ : ℝ, c ∂μIcc) = c := by
  rw [μIcc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const]; simp

private lemma integral_linComb_trig_Icc (a b c : ℝ) :
    (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi),
      a * Real.cos w ^ 2 + b * (Real.cos w * Real.sin w) + c * Real.sin w ^ 2) =
      Real.pi * (a + c) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))
  have h1 : Integrable (fun w : ℝ ↦ a * Real.cos w ^ 2) μ :=
    ((Real.continuous_cos.pow 2).continuousOn.integrableOn_Icc).const_mul a
  have h2 : Integrable (fun w : ℝ ↦ b * (Real.cos w * Real.sin w)) μ :=
    ((Real.continuous_cos.mul Real.continuous_sin).continuousOn.integrableOn_Icc).const_mul b
  have h3 : Integrable (fun w : ℝ ↦ c * Real.sin w ^ 2) μ :=
    ((Real.continuous_sin.pow 2).continuousOn.integrableOn_Icc).const_mul c
  have h12 : Integrable (fun w : ℝ ↦ a * Real.cos w ^ 2 + b * (Real.cos w * Real.sin w)) μ :=
    h1.add h2
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcos : (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), Real.cos w ^ 2) = Real.pi := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2pi]; simp
  have hsin : (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), Real.sin w ^ 2) = Real.pi := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2pi]; simp
  have hcs : (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), Real.cos w * Real.sin w) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2pi,
      show (fun w : ℝ ↦ Real.cos w * Real.sin w) = fun w ↦ Real.sin w * Real.cos w by ext w; ring]
    simp
  change (∫ w, a * Real.cos w ^ 2 + b * (Real.cos w * Real.sin w) + c * Real.sin w ^ 2 ∂μ) =
    Real.pi * (a + c)
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul]
  change a * (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), Real.cos w ^ 2) +
      b * (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), Real.cos w * Real.sin w) +
      c * (∫ w in Set.Icc (0 : ℝ) (2 * Real.pi), Real.sin w ^ 2) = Real.pi * (a + c)
  rw [hcos, hcs, hsin]; ring

private lemma isStrictlyPositive_matFinTwo_ten_negNine :
    _root_.IsStrictlyPositive (matFinTwo (10 : ℝ) (-9) (-9) 10) := by
  have hsa := isSelfAdjoint_matFinTwo_real 10 (-9) 10
  refine isStrictlyPositive_of_smul_one_le hsa zero_lt_one ?_
  rw [ContinuousLinearMap.le_def, isPositive_def']
  refine ⟨hsa.sub (by simp [IsSelfAdjoint]), fun x ↦ ?_⟩
  simp only [reApplyInnerSelf_apply, RCLike.re_to_real, sub_apply, one_smul, one_apply_eq_self,
    matFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 0 - x 1)]

/-! ### Counterexamples to Section 1, Example 1.5 (`main.tex` L191–195) -/

/-- On `EuclideanSpace ℝ (Fin 2)` over `[0, 2π]` with restricted Lebesgue measure, there exist
commuting strictly positive operators `P, Q ∈ GL⁺(H)` such that `{P ∘L diagTrigOp w ∘L Q}_w` is
not a `(P, Q)`-controlled continuous $g$-frame. -/
theorem errata_example_1_5_diagTrigOp :
    ∃ P Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      _root_.IsStrictlyPositive P ∧ _root_.IsStrictlyPositive Q ∧ Commute P Q ∧
      ¬ IsControlledContinuousGFrame
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (2 * Real.pi)))
        P Q (fun w ↦ P.comp ((diagTrigOp w).comp Q)) := by
  let P := matFinTwo (2 : ℝ) (-2) (-2) 5; let Q := matFinTwo (5 : ℝ) 2 2 2
  have hPsa := isSelfAdjoint_matFinTwo_real 2 (-2) 5
  have hQsa := isSelfAdjoint_matFinTwo_real 5 2 2
  have h1leP : (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ P := by
    rw [ContinuousLinearMap.le_def, isPositive_def']
    refine ⟨hPsa.sub (by simp [IsSelfAdjoint]), fun x ↦ ?_⟩
    simp only [P, reApplyInnerSelf_apply, RCLike.re_to_real, sub_apply, one_smul,
      one_apply_eq_self, matFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; nlinarith [sq_nonneg (x 0 - 2 * x 1)]
  have h1leQ : (1 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ≤ Q := by
    rw [ContinuousLinearMap.le_def, isPositive_def']
    refine ⟨hQsa.sub (by simp [IsSelfAdjoint]), fun x ↦ ?_⟩
    simp only [Q, reApplyInnerSelf_apply, RCLike.re_to_real, sub_apply, one_smul,
      one_apply_eq_self, matFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; nlinarith [sq_nonneg (2 * x 0 + x 1)]
  have hPQ : Commute P Q := by
    change P ∘L Q = Q ∘L P; ext x i; fin_cases i <;> simp [P, Q, matFinTwo_apply] <;> ring
  refine ⟨P, Q, isStrictlyPositive_of_smul_one_le hPsa zero_lt_one h1leP,
    isStrictlyPositive_of_smul_one_le hQsa zero_lt_one h1leQ, hPQ, fun ⟨A, _, hframe⟩ ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hlo := hframe.lower_le f
  have heq : (fun w : ℝ ↦
      ⟪(P.comp ((diagTrigOp w).comp Q)) (Q f), (P.comp ((diagTrigOp w).comp Q)) (P f)⟫_ℝ) =
      fun w ↦ 720 * Real.cos w ^ 2 + 756 * (Real.cos w * Real.sin w) +
        (-1044) * Real.sin w ^ 2 := by
    ext w; simp only [P, Q, f, comp_apply, matFinTwo_apply, diagTrigOp_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [heq, RCLike.re_to_real] at hlo
  have hint_val := integral_linComb_trig_Icc 720 756 (-1044)
  change (∫ w, 720 * Real.cos w ^ 2 + 756 * (Real.cos w * Real.sin w) +
      (-1044) * Real.sin w ^ 2 ∂(volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) =
    Real.pi * (720 + (-1044)) at hint_val
  rw [hint_val] at hlo
  linarith [mul_nonneg hframe.lower_pos.le (sq_nonneg ‖f‖), Real.pi_pos]

/-- On `EuclideanSpace ℝ (Fin 2)` over `[0, 2π]` with restricted Lebesgue measure, there exist
non-commuting strictly positive operators `P, Q ∈ GL⁺(H)` for which the scalar family
`trigFunctional` is not a `(P, Q)`-controlled continuous $g$-frame. -/
theorem errata_example_1_5_trigFunctional_noncommute :
    ∃ P Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      _root_.IsStrictlyPositive P ∧ _root_.IsStrictlyPositive Q ∧ ¬ Commute P Q ∧
      ¬ IsControlledContinuousGFrame
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (2 * Real.pi)))
        P Q trigFunctional := by
  let P := diagFinTwo 1 100; let Q := matFinTwo (10 : ℝ) (-9) (-9) 10
  have hnotPQ : ¬ Commute P Q := fun hPQ ↦ by
    have h0 := congrArg (fun S ↦ (S (WithLp.toLp 2 ![1, 0])) 1) (show P ∘L Q = Q ∘L P from hPQ)
    simp [P, Q] at h0
  refine ⟨P, Q, isStrictlyPositive_diagFinTwo zero_lt_one (by norm_num),
    isStrictlyPositive_matFinTwo_ten_negNine, hnotPQ, fun ⟨A, _, hframe⟩ ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 1]
  have hlo := hframe.lower_le f
  have heq : (fun w : ℝ ↦ ⟪trigFunctional w (Q f), trigFunctional w (P f)⟫_ℝ) =
      fun w ↦ 205 * Real.cos w ^ 2 + 3925 * (Real.cos w * Real.sin w) +
        (-3500) * Real.sin w ^ 2 := by
    ext w; simp only [P, Q, f, diagFinTwo_apply, matFinTwo_apply, trigFunctional_apply,
      RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [heq, RCLike.re_to_real] at hlo
  have hint_val := integral_linComb_trig_Icc 205 3925 (-3500)
  change (∫ w, 205 * Real.cos w ^ 2 + 3925 * (Real.cos w * Real.sin w) +
      (-3500) * Real.sin w ^ 2 ∂(volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) =
    Real.pi * (205 + (-3500)) at hint_val
  rw [hint_val] at hlo
  linarith [mul_nonneg hframe.lower_pos.le (sq_nonneg ‖f‖), Real.pi_pos]

/-! ### Counterexamples to Section 1 (`S_{PΛQ}`) and Section 2 Without Operator Commutativity -/

/-- On `EuclideanSpace ℝ (Fin 2)` over `[0, 1]` with restricted Lebesgue measure, there exist
commuting strictly positive operators `P, Q ∈ GL⁺(H)` and a weakly measurable continuous $g$-frame
`Λ` such that `Λ` is `((PQ)^{1/2}, (PQ)^{1/2})`-controlled, `(PQ, 1)`-controlled, and
`(QP, 1)`-controlled, yet `S_{PΛQ}` is neither self-adjoint nor positive and `Λ` is not a
`(P, Q)`-controlled continuous $g$-frame. -/
theorem errata_sec2_noncommute_real :
    let H := EuclideanSpace ℝ (Fin 2); let μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    ∃ (e : ℕ → ℝ → H) (he : InnerProductSpace.IsMeasurableFiberSeq ℝ e)
      (P Q : H →L[ℝ] H) (Λ : ℝ → H →L[ℝ] H),
      _root_.IsStrictlyPositive P ∧ _root_.IsStrictlyPositive Q ∧ Commute P Q ∧
      InnerProductSpace.IsMeasurableGFamily e μ Λ ∧ InnerProductSpace.IsContinuousGFrame μ Λ ∧
      IsControlledContinuousGFrame μ (CFC.sqrt (P ∘L Q)) (CFC.sqrt (P ∘L Q)) Λ ∧
      IsControlledContinuousGFrame μ (P ∘L Q) 1 Λ ∧ IsControlledContinuousGFrame μ (Q ∘L P) 1 Λ ∧
      ¬ IsSelfAdjoint (controlledGFrameCLM he μ P Q Λ) ∧
      ¬ (controlledGFrameCLM he μ P Q Λ).IsPositive ∧
      ¬ IsControlledContinuousGFrame μ P Q Λ := by
  dsimp only
  let e := finTwoFiberSeq ℝ ℝ
  have he : InnerProductSpace.IsMeasurableFiberSeq ℝ e := isMeasurableFiberSeq_finTwo ℝ ℝ
  let P := diagFinTwo 1 9; let Q := diagFinTwo 9 1; let A_op := matFinTwo (1 : ℝ) (-1) 0 1
  let Λ : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ A_op
  have hP : _root_.IsStrictlyPositive P := isStrictlyPositive_diagFinTwo zero_lt_one (by norm_num)
  have hQ : _root_.IsStrictlyPositive Q := isStrictlyPositive_diagFinTwo (by norm_num) zero_lt_one
  have hPQ_eq : P ∘L Q = (9 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) := by
    ext x i; fin_cases i <;> simp [P, Q, diagFinTwo_apply]
  have hQP_eq : Q ∘L P = (9 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) := by
    ext x i; fin_cases i <;> simp [P, Q, diagFinTwo_apply]
  have hPQ : Commute P Q := by change P ∘L Q = Q ∘L P; rw [hPQ_eq, hQP_eq]
  have hmeas : InnerProductSpace.IsMeasurableGFamily e μIcc Λ :=
    isMeasurableGFamily_const_finTwo μIcc A_op
  have hA_bounds (x : EuclideanSpace ℝ (Fin 2)) :
      (1 / 3 : ℝ) * ‖x‖ ^ 2 ≤ ‖A_op x‖ ^ 2 ∧ ‖A_op x‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [A_op, matFinTwo_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨by nlinarith [sq_nonneg (2 * x 0 - 3 * x 1), sq_nonneg (x 1)],
      by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]⟩
  have hframe_Λ : InnerProductSpace.IsContinuousGFrameWithBounds μIcc Λ (1 / 3) 3 :=
    ⟨by norm_num, by norm_num, fun f ↦ ⟨integrable_const_Icc_zero_one (‖A_op f‖ ^ 2),
      by simpa only [Λ, integral_const_Icc_zero_one] using (hA_bounds f).1,
      by simpa only [Λ, integral_const_Icc_zero_one] using (hA_bounds f).2⟩⟩
  have hbess_Λ := hframe_Λ.isContinuousGFrame.isContinuousGBessel
  have hsqrt_PQ : CFC.sqrt (P ∘L Q) =
      (3 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [hPQ_eq]; exact cfcSqrt_nine_smul_one
  have hctrl_smul (a b : ℝ) (hab : a * b = 9) : IsControlledContinuousGFrame μIcc
      (a • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _))
      (b • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _)) Λ := by
    refine ⟨3, 27, hbess_Λ, by norm_num, by norm_num, fun f ↦ ?_⟩
    rw [show (fun w : ℝ ↦
      ⟪Λ w ((b • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _)) f),
        Λ w ((a • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _)) f)⟫_ℝ) =
      fun _ ↦ 9 * ‖A_op f‖ ^ 2 by
        ext w; simp only [Λ, smul_apply, one_apply_eq_self, map_smul, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        linarith [congrArg (· * ‖A_op f‖ ^ 2) hab]]
    refine ⟨integrable_const_Icc_zero_one _, rfl, ?_, ?_⟩
    · rw [RCLike.re_to_real, integral_const_Icc_zero_one]; linarith [(hA_bounds f).1]
    · rw [RCLike.re_to_real, integral_const_Icc_zero_one]; linarith [(hA_bounds f).2]
  have hctrl_sqrt :
      IsControlledContinuousGFrame μIcc (CFC.sqrt (P ∘L Q)) (CFC.sqrt (P ∘L Q)) Λ := by
    rw [hsqrt_PQ]; exact hctrl_smul 3 3 (by norm_num)
  have hctrl_9 : IsControlledContinuousGFrame μIcc
      ((9 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _)) 1 Λ := by
    simpa only [one_smul] using hctrl_smul 9 1 (by norm_num)
  have hinner_S (x y : EuclideanSpace ℝ (Fin 2)) :
      ⟪controlledGFrameCLM he μIcc P Q Λ x, y⟫_ℝ = ⟪A_op (P x), A_op (Q y)⟫_ℝ := by
    rw [controlledGFrameCLM_apply, ← Q.adjoint_inner_right, hQ.nonneg.isSelfAdjoint.adjoint_eq,
      InnerProductSpace.inner_contGFrameCLM_left,
      InnerProductSpace.inner_contGAnalysisCLM_apply he hmeas hbess_Λ hmeas hbess_Λ]
    simp only [Λ, integral_const_Icc_zero_one]
  have hnot_sa : ¬ IsSelfAdjoint (controlledGFrameCLM he μIcc P Q Λ) := fun hsa ↦ by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hsym : ⟪controlledGFrameCLM he μIcc P Q Λ e₀, e₁⟫_ℝ =
        ⟪controlledGFrameCLM he μIcc P Q Λ e₁, e₀⟫_ℝ :=
      (hsa.isSymmetric e₀ e₁).trans (real_inner_comm _ _)
    rw [hinner_S e₀ e₁, hinner_S e₁ e₀] at hsym
    simp only [A_op, P, Q, e₀, e₁, diagFinTwo_apply, matFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hsym
    norm_num at hsym
  let f₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hint_f₀ : (∫ w, ⟪Λ w (Q f₀), Λ w (P f₀)⟫_ℝ ∂μIcc) = -83 := by
    simp only [Λ, A_op, P, Q, f₀, diagFinTwo_apply, matFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, integral_const_Icc_zero_one]; norm_num
  have hnot_pos : ¬ (controlledGFrameCLM he μIcc P Q Λ).IsPositive := fun hpos ↦ by
    have hnn := hpos.2 f₀
    rw [reApplyInnerSelf_apply,
      re_inner_controlledGFrameCLM_self he hQ.nonneg.isSelfAdjoint hmeas hbess_Λ f₀,
      RCLike.re_to_real, hint_f₀] at hnn; linarith
  have hnot_ctrl : ¬ IsControlledContinuousGFrame μIcc P Q Λ := fun ⟨A_lo, _, hfr⟩ ↦ by
    have hlo := hfr.lower_le f₀; rw [RCLike.re_to_real, hint_f₀] at hlo
    linarith [mul_nonneg hfr.lower_pos.le (sq_nonneg ‖f₀‖)]
  exact ⟨e, he, P, Q, Λ, hP, hQ, hPQ, hmeas, hframe_Λ.isContinuousGFrame, hctrl_sqrt,
    hPQ_eq ▸ hctrl_9, hQP_eq ▸ hctrl_9, hnot_sa, hnot_pos, hnot_ctrl⟩

/-- On `EuclideanSpace ℂ (Fin 2)` over `[0, 1]` with restricted Lebesgue measure, there exist
commuting strictly positive operators `P, Q ∈ GL⁺(H)` (`Q = 1`) and a weakly measurable continuous
$g$-frame `Λ` whose controlled integral `∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_ℂ ∂μ` has non-zero imaginary
part, so `Λ` is not even a `(P, Q)`-controlled continuous $g$-Bessel family. -/
theorem errata_sec2_nonreal_complex :
    let H := EuclideanSpace ℂ (Fin 2); let μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    ∃ (e : ℕ → ℝ → H) (_he : InnerProductSpace.IsMeasurableFiberSeq ℂ e)
      (P Q : H →L[ℂ] H) (Λ : ℝ → H →L[ℂ] H),
      _root_.IsStrictlyPositive P ∧ _root_.IsStrictlyPositive Q ∧ Commute P Q ∧
      InnerProductSpace.IsMeasurableGFamily e μ Λ ∧ InnerProductSpace.IsContinuousGFrame μ Λ ∧
      (∃ f : H, RCLike.im (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_ℂ ∂μ) ≠ 0 ∧
        RCLike.im (∫ w, ⟪Λ w (P f), Λ w (Q f)⟫_ℂ ∂μ) ≠ 0) ∧
      ¬ IsControlledContinuousGBessel μ P Q Λ ∧ ¬ IsControlledContinuousGFrame μ P Q Λ := by
  dsimp only
  let e := finTwoFiberSeq ℂ ℝ
  have he : InnerProductSpace.IsMeasurableFiberSeq ℂ e := isMeasurableFiberSeq_finTwo ℂ ℝ
  let P := matFinTwo (1 : ℂ) 0 0 4; let A_op := matFinTwo (1 : ℂ) 1 0 1
  let Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
  let Λ : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun _ ↦ A_op
  have hPsa : IsSelfAdjoint P := isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    simp only [P, coe_coe, matFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, one_mul, zero_mul, add_zero, zero_add, map_mul, map_ofNat]; ring
  have h1leP : (1 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) ≤ P := by
    rw [ContinuousLinearMap.le_def, isPositive_def']
    refine ⟨hPsa.sub (by simp [IsSelfAdjoint]), fun z ↦ ?_⟩
    simp only [P, reApplyInnerSelf_apply, sub_apply, one_smul, one_apply_eq_self, matFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub,
      Pi.sub_apply, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      add_zero, zero_add, sub_self, star_zero, mul_zero]
    have hz : RCLike.re (z 1 * star (4 * z 1 - z 1)) = 3 * ((z 1).re ^ 2 + (z 1).im ^ 2) := by
      rw [show (4 : ℂ) * z 1 - z 1 = 3 * z 1 by ring, RCLike.re_to_complex, Complex.star_def]
      simp [Complex.mul_re, sq]; ring
    rw [hz]; positivity
  have hP := isStrictlyPositive_of_smul_one_le hPsa zero_lt_one h1leP
  have hmeas : InnerProductSpace.IsMeasurableGFamily e μIcc Λ :=
    isMeasurableGFamily_const_finTwo μIcc A_op
  have hframe_Λ : InnerProductSpace.IsContinuousGFrame μIcc Λ := by
    refine ⟨1 / 3, 3, by norm_num, by norm_num, fun z ↦ ?_⟩
    have hsq_lo : (‖z 0‖ - ‖z 1‖) ^ 2 ≤ ‖z 0 + z 1‖ ^ 2 := by
      rw [← sq_abs (‖z 0‖ - ‖z 1‖)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa only [sub_neg_eq_add, norm_neg] using abs_norm_sub_norm_le (z 0) (-z 1)) 2
    have hsq_hi : ‖z 0 + z 1‖ ^ 2 ≤ (‖z 0‖ + ‖z 1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (z 0) (z 1)) 2
    have hnorm_A : ‖A_op z‖ ^ 2 = ‖z 0 + z 1‖ ^ 2 + ‖z 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [A_op, matFinTwo_apply]
    have hnorm_z : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    refine ⟨integrable_const_Icc_zero_one (‖A_op z‖ ^ 2), ?_, ?_⟩
    · simp only [Λ, integral_const_Icc_zero_one, hnorm_A, hnorm_z]
      nlinarith [sq_nonneg (2 * ‖z 0‖ - 3 * ‖z 1‖), sq_nonneg ‖z 1‖]
    · simp only [Λ, integral_const_Icc_zero_one, hnorm_A, hnorm_z]
      nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖), sq_nonneg ‖z 0‖]
  let f : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]
  have hint_qp : (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_ℂ ∂μIcc) = 9 + 3 * Complex.I := by
    simp only [Λ, A_op, P, Q, f, one_apply_eq_self, matFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, integral_const_Icc_zero_one, Complex.star_def,
      map_add, map_one, map_zero, map_mul, Complex.conj_I]
    ring_nf; rw [Complex.I_sq]; ring
  have him_qp : RCLike.im (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_ℂ ∂μIcc) ≠ 0 := by
    rw [hint_qp, RCLike.im_to_complex]; simp
  have him_pq : RCLike.im (∫ w, ⟪Λ w (P f), Λ w (Q f)⟫_ℂ ∂μIcc) ≠ 0 := by
    rw [show (fun w : ℝ ↦ ⟪Λ w (P f), Λ w (Q f)⟫_ℂ) =
      fun w ↦ starRingEnd ℂ ⟪Λ w (Q f), Λ w (P f)⟫_ℂ by ext w; exact (inner_conj_symm _ _).symm,
      integral_conj, hint_qp, RCLike.im_to_complex]; simp
  have hnot_bess : ¬ IsControlledContinuousGBessel μIcc P Q Λ := fun ⟨_, hB⟩ ↦
    him_qp (hB.im_eq_zero f)
  exact ⟨e, he, P, Q, Λ, hP, isStrictlyPositive_one, Commute.one_right P, hmeas, hframe_Λ,
    ⟨f, him_qp, him_pq⟩, hnot_bess, fun hfr ↦ hnot_bess hfr.isControlledContinuousGBessel⟩

/-! ### Counterexample to Section 2, Theorem 2.6 Without `Commute P Q` (`main.tex` L295–312) -/

/-- On `EuclideanSpace ℝ (Fin 2)` over `(Fin 2, Measure.count)` with scalar fibers, there exist
non-commuting strictly positive operators `P, Q ∈ GL⁺(H)`, a continuous orthonormal basis `basis`
on `Ω_sub`, and a `(P, Q)`-controlled continuous $g$-frame `Λ` such that the induced family
`scalarGFamily ℝ (fun p ↦ P (inducedControlledSeq Λ basis p))` is not a
`(Q ∘L Ring.inverse P, 1)`-controlled continuous $g$-frame. -/
theorem errata_thm_2_6_gframe_noncommute :
    let H := EuclideanSpace ℝ (Fin 2)
    ∃ (P Q : H →L[ℝ] H) (Ω_sub : Fin 2 → Set (Fin 2)) (basis : Fin 2 → Fin 2 → ℝ)
      (Λ : Fin 2 → H →L[ℝ] ℝ),
      _root_.IsStrictlyPositive P ∧ _root_.IsStrictlyPositive Q ∧ ¬ Commute P Q ∧
      IsContinuousOrthonormalBasis (𝕜 := ℝ) Measure.count Ω_sub basis ∧
      MeasurableSet (inducedSubSet Ω_sub) ∧
      (∀ h : H, AEStronglyMeasurable (fun p ↦ ⟪inducedControlledSeq Λ basis p, h⟫_ℝ)
        (inducedSubMeasure Measure.count Ω_sub)) ∧
      IsControlledContinuousGFrame Measure.count P Q Λ ∧
      ¬ IsControlledContinuousGFrame (inducedSubMeasure Measure.count Ω_sub)
        (Q.comp (Ring.inverse P)) 1
        (InnerProductSpace.scalarGFamily ℝ (fun p ↦ P (inducedControlledSeq Λ basis p))) := by
  dsimp only
  let P := diagFinTwo 1 100; let Q := matFinTwo (10 : ℝ) (-9) (-9) 10
  let Ω_sub : Fin 2 → Set (Fin 2) := fun _ ↦ ({0} : Set (Fin 2))
  let basis : Fin 2 → Fin 2 → ℝ := fun _ v ↦ if v = 0 then 1 else 0
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 10]
  let Λ : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    InnerProductSpace.scalarGFamily ℝ fun w ↦ if w = 0 then v₀ else v₁
  have hP : _root_.IsStrictlyPositive P := isStrictlyPositive_diagFinTwo zero_lt_one (by norm_num)
  have hQ : _root_.IsStrictlyPositive Q := isStrictlyPositive_matFinTwo_ten_negNine
  have hnotPQ : ¬ Commute P Q := fun hPQ ↦ by
    have h0 := congrArg (fun S ↦ (S v₀) 1) (show P ∘L Q = Q ∘L P from hPQ); simp [P, Q, v₀] at h0
  have hcount_zero : (Measure.count : Measure (Fin 2)).restrict ({0} : Set (Fin 2)) =
      Measure.dirac 0 := by
    ext s hs; rw [Measure.restrict_apply hs, Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : Fin 2) ∈ s
    · rw [show s ∩ ({0} : Set (Fin 2)) = {0} by ext x; simp [h0]]; simp [h0]
    · rw [show s ∩ ({0} : Set (Fin 2)) = ∅ by ext x; simp [h0]]; simp [h0]
  have hbasis : IsContinuousOrthonormalBasis (𝕜 := ℝ) Measure.count Ω_sub basis := by
    refine ⟨fun _ ↦ trivial, fun _ x y ↦ ?_, fun _ v hv ↦ ?_, fun _ v₁ hv₁ v₂ hv₂ hne ↦ ?_⟩
    · simp only [Ω_sub, hcount_zero]
      refine ⟨integrable_dirac (by simp [basis, ENNReal.mul_lt_top]), ?_⟩
      rw [integral_dirac]; simp [basis, RCLike.inner_apply, mul_comm]
    · simp only [Ω_sub, mem_singleton_iff] at hv; subst hv; simp [basis]
    · simp only [Ω_sub, mem_singleton_iff] at hv₁ hv₂; exact False.elim (hne (hv₁.trans hv₂.symm))
  have hΛ_bess : InnerProductSpace.IsContinuousGBessel Measure.count Λ := by
    refine ⟨2, by norm_num, fun f ↦ ⟨Integrable.of_finite, ?_⟩⟩
    rw [integral_count, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Λ, v₀, v₁, InnerProductSpace.scalarGFamily_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.isValue, one_ne_zero,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
  have hctrl : IsControlledContinuousGFrame Measure.count P Q Λ := by
    refine ⟨1, 19, hΛ_bess, zero_lt_one, by norm_num, fun f ↦ ⟨Integrable.of_finite, rfl, ?_⟩⟩
    have hint_eq : (∫ w : Fin 2, ⟪Λ w (Q f), Λ w (P f)⟫_ℝ ∂Measure.count) =
        10 * f 0 ^ 2 - 18 * f 0 * f 1 + 10 * f 1 ^ 2 := by
      rw [integral_count, Fin.sum_univ_two]
      simp only [Λ, v₀, v₁, P, Q, InnerProductSpace.scalarGFamily_apply, diagFinTwo_apply,
        matFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero,
        Matrix.cons_val_one, ↓reduceIte, Fin.isValue, one_ne_zero]; ring
    rw [RCLike.re_to_real, hint_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    exact ⟨by nlinarith [sq_nonneg (f 0 - f 1)], by nlinarith [sq_nonneg (f 0 + f 1)]⟩
  let P_inv := diagFinTwo 1 (1 / 100)
  let uP : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ :=
    ⟨P, P_inv, by ext x i; fin_cases i <;> simp [P, P_inv],
      by ext x i; fin_cases i <;> simp [P, P_inv]⟩
  have hinvP : Ring.inverse P = P_inv := Ring.inverse_unit uP
  have hnot_ind : ¬ IsControlledContinuousGFrame (inducedSubMeasure Measure.count Ω_sub)
      (Q.comp (Ring.inverse P)) 1
      (InnerProductSpace.scalarGFamily ℝ (fun p ↦ P (inducedControlledSeq Λ basis p))) := by
    rintro ⟨A, _, hfr⟩
    let f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hlo := hfr.lower_le f
    let F : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2) := fun p ↦ P (inducedControlledSeq Λ basis p)
    have hF00 : F (0, 0) = WithLp.toLp 2 ![1, 0] := by
      refine ext_inner_right ℝ fun y ↦ ?_
      rw [show F (0, 0) = P ((Λ 0).adjoint (basis 0 0)) from rfl,
        ← P.adjoint_inner_right, hP.nonneg.isSelfAdjoint.adjoint_eq,
        ContinuousLinearMap.adjoint_inner_left]
      simp [Λ, v₀, basis, P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
    have hF10 : F (1, 0) = WithLp.toLp 2 ![0, 10] := by
      refine ext_inner_right ℝ fun y ↦ ?_
      rw [show F (1, 0) = P ((Λ 1).adjoint (basis 1 0)) from rfl,
        ← P.adjoint_inner_right, hP.nonneg.isSelfAdjoint.adjoint_eq,
        ContinuousLinearMap.adjoint_inner_left]
      simp [Λ, v₁, basis, P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]; ring
    let ν := inducedSubMeasure (Measure.count : Measure (Fin 2)) Ω_sub
    have hν_fin : IsFiniteMeasure ν := by
      refine ⟨?_⟩; change inducedSubMeasure (Measure.count : Measure (Fin 2)) Ω_sub Set.univ < ⊤
      rw [inducedSubMeasure_def, Measure.restrict_apply_univ]
      exact (measure_mono (Set.subset_univ _)).trans_lt
        (by rw [← Set.univ_prod_univ, Measure.prod_prod]; simp; norm_num)
    have hint_neg : (∫ p, ⟪InnerProductSpace.scalarGFamily ℝ F p ((1 : _ →L[ℝ] _) f),
        InnerProductSpace.scalarGFamily ℝ F p ((Q.comp (Ring.inverse P)) f)⟫_ℝ ∂ν) =
        -88009 / 100 := by
      rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_two]
      have hm0 : ∀ a : Fin 2, ν.real {(a, 0)} = 1 := fun a ↦ by
        have hm : ({(a, (0 : Fin 2))} : Set (Fin 2 × Fin 2)) ∩ inducedSubSet Ω_sub =
            {(a, 0)} := by ext p; simp [Ω_sub]
        rw [measureReal_def, show ν {(a, 0)} = _ from inducedSubMeasure_apply .of_discrete, hm,
          ← Set.singleton_prod_singleton, Measure.prod_prod]; simp
      have hm1 : ∀ a : Fin 2, ν.real {(a, 1)} = 0 := fun a ↦ by
        have hm : ({(a, (1 : Fin 2))} : Set (Fin 2 × Fin 2)) ∩ inducedSubSet Ω_sub = ∅ := by
          ext p; simp [Ω_sub]
        rw [measureReal_def, show ν {(a, 1)} = _ from inducedSubMeasure_apply .of_discrete, hm,
          measure_empty, ENNReal.toReal_zero]
      simp only [Fin.isValue, hm0, hm1, one_smul, zero_smul, add_zero,
        InnerProductSpace.scalarGFamily_apply, hF00, hF10, hinvP, P_inv, Q, f,
        one_apply_eq_self, comp_apply, diagFinTwo_apply, matFinTwo_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    change A * ‖f‖ ^ 2 ≤ RCLike.re (∫ p,
      ⟪InnerProductSpace.scalarGFamily ℝ F p ((1 : _ →L[ℝ] _) f),
        InnerProductSpace.scalarGFamily ℝ F p ((Q.comp (Ring.inverse P)) f)⟫_ℝ ∂ν) at hlo
    rw [RCLike.re_to_real, hint_neg] at hlo
    linarith [mul_nonneg hfr.lower_pos.le (sq_nonneg ‖f‖)]
  exact ⟨P, Q, Ω_sub, basis, Λ, hP, hQ, hnotPQ, hbasis, .of_discrete,
    fun _ ↦ Measurable.of_discrete.aestronglyMeasurable, hctrl, hnot_ind⟩

/-! ### Counterexample to Section 3, Theorem 3.3 in Infinite Dimensions (`main.tex` L347–368) -/

/-- On infinite-dimensional `lp (fun _ : ℕ ↦ ℂ) 2` over `(ℕ, Measure.count)` with `P = Q = 1`,
there exist weakly measurable `(P, P)`- and `(Q, Q)`-controlled continuous $g$-Bessel families
`Λ, Γ` with bound `1` whose mixed operator `S_{PΛΓQ}` is isometric (`‖S_{PΛΓQ} f‖ = ‖f‖`, hence
bounded below by `1`), yet `(S_{PΛΓQ})^*` is not bounded below and `Λ` is not a
`(P, P)`-controlled continuous $g$-frame. -/
theorem errata_thm_3_3_infinite_dim :
    let H := lp (fun _ : ℕ ↦ ℂ) 2; let e : ℕ → ℕ → ℂ := fun _ _ ↦ 1
    let he : InnerProductSpace.IsMeasurableFiberSeq ℂ e :=
      InnerProductSpace.isMeasurableFiberSeq_const_field
    ∃ (P Q : H →L[ℂ] H) (Λ Γ : ℕ → H →L[ℂ] ℂ),
      _root_.IsStrictlyPositive P ∧ _root_.IsStrictlyPositive Q ∧
      InnerProductSpace.IsMeasurableGFamily e Measure.count Λ ∧
      InnerProductSpace.IsMeasurableGFamily e Measure.count Γ ∧
      IsControlledContinuousGBesselWithBound Measure.count P P Λ 1 ∧
      IsControlledContinuousGBesselWithBound Measure.count Q Q Γ 1 ∧
      (∀ f : H, (1 : ℝ) * ‖f‖ ≤
        ‖(P.comp ((InnerProductSpace.contGMixedFrameCLM he Measure.count Λ Γ).comp Q)) f‖) ∧
      ¬ (∃ c : ℝ, 0 < c ∧ ∀ f : H, c * ‖f‖ ≤
        ‖(P.comp ((InnerProductSpace.contGMixedFrameCLM he
          Measure.count Λ Γ).comp Q)).adjoint f‖) ∧
      ¬ IsControlledContinuousGFrame Measure.count P P Λ := by
  intro H e he
  let P : H →L[ℂ] H := 1; let Q : H →L[ℂ] H := 1
  let Λ : ℕ → H →L[ℂ] ℂ :=
    InnerProductSpace.scalarGFamily ℂ (fun n ↦ lp.single 2 (n + 1) (1 : ℂ))
  let Γ : ℕ → H →L[ℂ] ℂ := InnerProductSpace.scalarGFamily ℂ (fun n ↦ lp.single 2 n (1 : ℂ))
  have hΛ_apply (n : ℕ) (f : H) : Λ n f = f (n + 1) := by
    rw [InnerProductSpace.scalarGFamily_apply, lp.inner_single_left]; simp
  have hΓ_apply (n : ℕ) (f : H) : Γ n f = f n := by
    rw [InnerProductSpace.scalarGFamily_apply, lp.inner_single_left]; simp
  have hΛ_m : InnerProductSpace.IsMeasurableGFamily e Measure.count Λ :=
    fun _ _ ↦ Measurable.of_discrete.aestronglyMeasurable
  have hΓ_m : InnerProductSpace.IsMeasurableGFamily e Measure.count Γ :=
    fun _ _ ↦ Measurable.of_discrete.aestronglyMeasurable
  have hΓ_sq (f : H) : Integrable (fun n : ℕ ↦ ‖f n‖ ^ 2) Measure.count ∧
      (∫ n, ‖f n‖ ^ 2 ∂Measure.count) = ‖f‖ ^ 2 := by
    have hsum : HasSum (fun n : ℕ ↦ ‖f n‖ ^ 2) (‖f‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
    have hint := integrable_count_iff.mpr
      ((summable_congr fun n ↦ Real.norm_of_nonneg (sq_nonneg _)).mpr hsum.summable)
    refine ⟨hint, ?_⟩
    rw [Measure.count, integral_sum_measure hint]; simp only [integral_dirac]; exact hsum.tsum_eq
  have hΓ_bess : IsControlledContinuousGBesselWithBound Measure.count Q Q Γ 1 := by
    refine isControlledContinuousGBesselWithBound_sq_of_bound isUnit_one zero_le_one fun f ↦ ?_
    rw [show (fun n : ℕ ↦ ‖Γ n (Q f)‖ ^ 2) = fun n ↦ ‖f n‖ ^ 2 by ext n; simp [Q, hΓ_apply],
      (hΓ_sq f).2, one_mul]; exact ⟨(hΓ_sq f).1, le_rfl⟩
  have hΛ_bess : IsControlledContinuousGBesselWithBound Measure.count P P Λ 1 := by
    refine isControlledContinuousGBesselWithBound_sq_of_bound isUnit_one zero_le_one fun f ↦ ?_
    let g := InnerProductSpace.lpLeftShift ℂ ℂ f
    rw [show (fun n : ℕ ↦ ‖Λ n (P f)‖ ^ 2) = fun n ↦ ‖g n‖ ^ 2 by
      ext n; simp [P, g, hΛ_apply, InnerProductSpace.lpLeftShift_apply], (hΓ_sq g).2, one_mul]
    exact ⟨(hΓ_sq g).1,
      pow_le_pow_left₀ (norm_nonneg g) (InnerProductSpace.norm_lpLeftShift_apply_le f) 2⟩
  have hS_eq : P.comp ((InnerProductSpace.contGMixedFrameCLM he Measure.count Λ Γ).comp Q) =
      InnerProductSpace.lpRightShift ℂ ℂ := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℂ fun g ↦ ?_
    simp only [P, Q, one_def, id_comp, comp_id]
    rw [InnerProductSpace.inner_contGMixedFrameCLM_left he hΛ_m hΛ_bess.isContinuousGBessel
      hΓ_m hΓ_bess.isContinuousGBessel f g, InnerProductSpace.inner_lpRightShift_left]
    have hinner_lp : HasSum (fun n : ℕ ↦ ⟪f n, (InnerProductSpace.lpLeftShift ℂ ℂ g) n⟫_ℂ)
        ⟪f, InnerProductSpace.lpLeftShift ℂ ℂ g⟫_ℂ := by
      simpa [RCLike.inner_apply] using
        lp.hasSum_inner (𝕜 := ℂ) f (InnerProductSpace.lpLeftShift ℂ ℂ g)
    rw [show (fun n : ℕ ↦ ⟪Γ n f, Λ n g⟫_ℂ) =
      fun n ↦ ⟪f n, (InnerProductSpace.lpLeftShift ℂ ℂ g) n⟫_ℂ by
        ext n; rw [hΓ_apply, hΛ_apply, InnerProductSpace.lpLeftShift_apply]]
    have hint := integrable_count_iff.mpr hinner_lp.summable.norm
    rw [Measure.count, integral_sum_measure hint]; simp only [integral_dirac]
    exact hinner_lp.tsum_eq
  let e₀ : H := lp.single 2 0 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by
    change ‖(lp.single 2 0 (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)‖ = 1
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have hnot_adj_below : ¬ (∃ c : ℝ, 0 < c ∧ ∀ f : H, c * ‖f‖ ≤
      ‖(P.comp ((InnerProductSpace.contGMixedFrameCLM he
        Measure.count Λ Γ).comp Q)).adjoint f‖) := fun ⟨c, hc, hbound⟩ ↦ by
    have he₀ := hbound e₀
    rw [hS_eq, InnerProductSpace.adjoint_lpRightShift,
      InnerProductSpace.lpLeftShift_single_zero, norm_zero, he₀_norm, mul_one] at he₀; linarith
  have hnot_frame : ¬ IsControlledContinuousGFrame Measure.count P P Λ := fun ⟨A, _, hfr⟩ ↦ by
    have hlo := hfr.lower_le e₀
    rw [show (fun n : ℕ ↦ ⟪Λ n (P e₀), Λ n (P e₀)⟫_ℂ) = 0 by
      ext n; simp [P, e₀, hΛ_apply, lp.single_apply],
      Pi.zero_def, integral_zero, map_zero, he₀_norm, one_pow, mul_one] at hlo
    linarith [hfr.lower_pos]
  exact ⟨P, Q, Λ, Γ, isStrictlyPositive_one, isStrictlyPositive_one, hΛ_m, hΓ_m, hΛ_bess,
    hΓ_bess, fun f ↦ by rw [hS_eq, InnerProductSpace.norm_lpRightShift_apply, one_mul],
    hnot_adj_below, hnot_frame⟩

/-! ### Counterexample to Section 3, Theorem 3.4(4) Over `ℝ` (`main.tex` L370–407) -/

/-- On `EuclideanSpace ℝ (Fin 2)` over `[0, 1]` with restricted Lebesgue measure and `P = Q = 1`,
there exist weakly measurable `(P, P)`- and `(Q, Q)`-controlled continuous $g$-Bessel families
`Λ, Γ` satisfying `(∫ w, ⟪Λ w (P f), Γ w (Q f)⟫_ℝ ∂μ) = ‖f‖ ^ 2` and
`(∫ w, ⟪Γ w (Q f), Λ w (P f)⟫_ℝ ∂μ) = ‖f‖ ^ 2` for every `f : H`, while the mixed operator
`S_{PΛΓQ}` is not equal to `1`. -/
theorem errata_thm_3_4_real_polarization :
    let H := EuclideanSpace ℝ (Fin 2); let μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    ∃ (e : ℕ → ℝ → H) (he : InnerProductSpace.IsMeasurableFiberSeq ℝ e)
      (P Q : H →L[ℝ] H) (Λ Γ : ℝ → H →L[ℝ] H),
      _root_.IsStrictlyPositive P ∧ _root_.IsStrictlyPositive Q ∧
      InnerProductSpace.IsMeasurableGFamily e μ Λ ∧
      InnerProductSpace.IsMeasurableGFamily e μ Γ ∧
      IsControlledContinuousGBessel μ P P Λ ∧ IsControlledContinuousGBessel μ Q Q Γ ∧
      (∀ f : H, (∫ w, ⟪Λ w (P f), Γ w (Q f)⟫_ℝ ∂μ) = ‖f‖ ^ 2 ∧
        (∫ w, ⟪Γ w (Q f), Λ w (P f)⟫_ℝ ∂μ) = ‖f‖ ^ 2) ∧
      P.comp ((InnerProductSpace.contGMixedFrameCLM he μ Λ Γ).comp Q) ≠ 1 := by
  dsimp only
  let e := finTwoFiberSeq ℝ ℝ
  have he : InnerProductSpace.IsMeasurableFiberSeq ℝ e := isMeasurableFiberSeq_finTwo ℝ ℝ
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 1
  let Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 1
  let Λ : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ 1
  let Γ : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ 1 + skewFinTwo
  have hΛ_m : InnerProductSpace.IsMeasurableGFamily e μIcc Λ :=
    isMeasurableGFamily_const_finTwo μIcc 1
  have hΓ_m : InnerProductSpace.IsMeasurableGFamily e μIcc Γ :=
    isMeasurableGFamily_const_finTwo μIcc (1 + skewFinTwo)
  have hΛ_bess : IsControlledContinuousGBesselWithBound μIcc P P Λ 1 := by
    refine isControlledContinuousGBesselWithBound_sq_of_bound isUnit_one zero_le_one fun f ↦ ?_
    simp only [Λ, one_apply_eq_self, one_mul]
    exact ⟨integrable_const_Icc_zero_one _, by rw [integral_const_Icc_zero_one]⟩
  have hΓ_bess : IsControlledContinuousGBesselWithBound μIcc Q Q Γ 2 := by
    refine isControlledContinuousGBesselWithBound_sq_of_bound isUnit_one (by norm_num) fun f ↦ ?_
    have hnorm_Γ : ‖(1 + skewFinTwo) f‖ ^ 2 = 2 * ‖f‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [add_apply, one_apply_eq_self, skewFinTwo_apply, WithLp.ofLp_add, Pi.add_apply,
        Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    simp only [Γ, one_apply_eq_self, hnorm_Γ]
    exact ⟨integrable_const_Icc_zero_one _, by rw [integral_const_Icc_zero_one]⟩
  have hquad (f : EuclideanSpace ℝ (Fin 2)) :
      (∫ w, ⟪Λ w (P f), Γ w (Q f)⟫_ℝ ∂μIcc) = ‖f‖ ^ 2 ∧
      (∫ w, ⟪Γ w (Q f), Λ w (P f)⟫_ℝ ∂μIcc) = ‖f‖ ^ 2 := by
    have hskew : ⟪f, (1 + skewFinTwo) f⟫_ℝ = ‖f‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [add_apply, one_apply_eq_self, skewFinTwo_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        WithLp.ofLp_add, Pi.add_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    refine ⟨by simp only [Λ, Γ, P, Q, one_apply_eq_self, hskew, integral_const_Icc_zero_one], ?_⟩
    simp only [Λ, Γ, P, Q, one_apply_eq_self]
    rw [show (fun w : ℝ ↦ ⟪(1 + skewFinTwo) f, f⟫_ℝ) = fun _ ↦ ‖f‖ ^ 2 by
      ext w; rw [real_inner_comm, hskew], integral_const_Icc_zero_one]
  have hne : P.comp ((InnerProductSpace.contGMixedFrameCLM he μIcc Λ Γ).comp Q) ≠ 1 :=
      fun heq ↦ by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have h01 : ⟪(P.comp ((InnerProductSpace.contGMixedFrameCLM he μIcc Λ Γ).comp Q)) e₀, e₁⟫_ℝ =
        ⟪(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) e₀, e₁⟫_ℝ := by rw [heq]
    simp only [P, Q, one_def, id_comp, comp_id, id_apply] at h01
    rw [InnerProductSpace.inner_contGMixedFrameCLM_left he hΛ_m hΛ_bess.isContinuousGBessel
      hΓ_m hΓ_bess.isContinuousGBessel e₀ e₁] at h01
    simp only [Λ, Γ, e₀, e₁, add_apply, one_apply_eq_self, skewFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      WithLp.ofLp_add, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      integral_const_Icc_zero_one] at h01
    norm_num at h01
  exact ⟨e, he, P, Q, Λ, Γ, isStrictlyPositive_one, isStrictlyPositive_one, hΛ_m, hΓ_m,
    ⟨1, hΛ_bess⟩, ⟨2, hΓ_bess⟩, hquad, hne⟩

/-! ### Counterexamples to Section 3, Theorem 3.5 (`main.tex` L408–425) -/

/-- On `EuclideanSpace ℂ (Fin 2)` over `[0, 1]` with restricted Lebesgue measure, there exist
commuting strictly positive operators `P, Q ∈ GL⁺(H)`, a weakly measurable continuous $g$-frame
`Λ`, and a bound `B ≥ 0` such that `controlledGSynthesisCLM he μ P Q Λ` satisfies
`‖T_{PΛQ}‖ ≤ √B` and the weak synthesis integral formula on all square-integrable sections, yet
`Λ` is not a `(P, Q)`-controlled continuous $g$-Bessel family. -/
theorem errata_thm_3_5_noncommute :
    let H := EuclideanSpace ℂ (Fin 2); let μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    ∃ (e : ℕ → ℝ → H) (he : InnerProductSpace.IsMeasurableFiberSeq ℂ e)
      (P Q : H →L[ℂ] H) (Λ : ℝ → H →L[ℂ] H) (B : ℝ),
      _root_.IsStrictlyPositive P ∧ _root_.IsStrictlyPositive Q ∧ Commute P Q ∧
      InnerProductSpace.IsMeasurableGFamily e μ Λ ∧
      0 ≤ B ∧ ‖controlledGSynthesisCLM he μ P Q Λ‖ ≤ Real.sqrt B ∧
      (∀ (s : ℝ → H) (hs : InnerProductSpace.IsSquareIntegrableFiberSection (𝕜 := ℂ) e μ s)
        (g : H), Integrable (fun w ↦ ⟪CFC.sqrt (P ∘L Q) ((Λ w).adjoint (s w)), g⟫_ℂ) μ ∧
        ⟪controlledGSynthesisCLM he μ P Q Λ
          (InnerProductSpace.FiberDirectIntegralL2.mk he μ s hs), g⟫_ℂ =
          ∫ w, ⟪CFC.sqrt (P ∘L Q) ((Λ w).adjoint (s w)), g⟫_ℂ ∂μ) ∧
      ¬ IsControlledContinuousGBesselWithBound μ P Q Λ B ∧
      ¬ IsControlledContinuousGBessel μ P Q Λ := by
  dsimp only
  obtain ⟨e, he, P, Q, Λ, hP, hQ, hPQ, hmeas, hfr, _, hnot_bess, _⟩ := errata_sec2_nonreal_complex
  let B : ℝ := ‖controlledGSynthesisCLM he μIcc P Q Λ‖ ^ 2
  obtain ⟨B₀, hB₀⟩ := hfr.isContinuousGBessel
  have hmeas' := hmeas.comp_right (CFC.sqrt (P ∘L Q))
  have hbess' := (hB₀.comp_right (CFC.sqrt (P ∘L Q))).isContinuousGBessel
  refine ⟨e, he, P, Q, Λ, B, hP, hQ, hPQ, hmeas, sq_nonneg _,
    le_of_eq (Real.sqrt_sq (norm_nonneg _)).symm, fun s hs g ↦ ?_,
    fun hB ↦ hnot_bess ⟨B, hB⟩, hnot_bess⟩
  rw [show (fun w ↦ ⟪CFC.sqrt (P ∘L Q) ((Λ w).adjoint (s w)), g⟫_ℂ) =
    fun w ↦ ⟪s w, ((Λ w).comp (CFC.sqrt (P ∘L Q))) g⟫_ℂ by funext w; rw [
      ← (CFC.sqrt (P ∘L Q)).adjoint_inner_right, adjoint_cfcSqrt, (Λ w).adjoint_inner_left,
      comp_apply]]
  exact ⟨he.integrable_inner hs (hmeas'.isSquareIntegrableFiberSection_apply hbess' g),
    InnerProductSpace.inner_contGSynthesisCLM_mk_left he hmeas' hbess' s hs g⟩

/-- On `EuclideanSpace ℝ (Fin 2)` over `[0, 1]` with restricted Lebesgue measure, there exist
commuting strictly positive operators `P, Q ∈ GL⁺(H)` and a weakly measurable continuous $g$-frame
`Λ` such that `controlledGSynthesisCLM he μ P Q Λ` has norm at most `√27` and satisfies the weak
synthesis integral formula, yet `Λ` is not `(P, Q)`-controlled continuous `27`-$g$-Bessel. -/
theorem errata_thm_3_5_noncommute_real :
    let H := EuclideanSpace ℝ (Fin 2); let μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    ∃ (e : ℕ → ℝ → H) (he : InnerProductSpace.IsMeasurableFiberSeq ℝ e)
      (P Q : H →L[ℝ] H) (Λ : ℝ → H →L[ℝ] H),
      _root_.IsStrictlyPositive P ∧ _root_.IsStrictlyPositive Q ∧ Commute P Q ∧
      InnerProductSpace.IsMeasurableGFamily e μ Λ ∧
      ‖controlledGSynthesisCLM he μ P Q Λ‖ ≤ Real.sqrt 27 ∧
      (∀ (s : ℝ → H) (hs : InnerProductSpace.IsSquareIntegrableFiberSection (𝕜 := ℝ) e μ s)
        (g : H), Integrable (fun w ↦ ⟪CFC.sqrt (P ∘L Q) ((Λ w).adjoint (s w)), g⟫_ℝ) μ ∧
        ⟪controlledGSynthesisCLM he μ P Q Λ
          (InnerProductSpace.FiberDirectIntegralL2.mk he μ s hs), g⟫_ℝ =
          ∫ w, ⟪CFC.sqrt (P ∘L Q) ((Λ w).adjoint (s w)), g⟫_ℝ ∂μ) ∧
      ¬ IsControlledContinuousGBesselWithBound μ P Q Λ 27 := by
  dsimp only
  let e := finTwoFiberSeq ℝ ℝ
  have he : InnerProductSpace.IsMeasurableFiberSeq ℝ e := isMeasurableFiberSeq_finTwo ℝ ℝ
  let P := diagFinTwo 1 9; let Q := diagFinTwo 9 1; let A_op := matFinTwo (1 : ℝ) 1 0 1
  let Λ : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ A_op
  have hP : _root_.IsStrictlyPositive P := isStrictlyPositive_diagFinTwo zero_lt_one (by norm_num)
  have hQ : _root_.IsStrictlyPositive Q := isStrictlyPositive_diagFinTwo (by norm_num) zero_lt_one
  have hPQ_eq : P ∘L Q = (9 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) := by
    ext x i; fin_cases i <;> simp [P, Q]
  have hQP_eq : Q ∘L P = (9 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) := by
    ext x i; fin_cases i <;> simp [P, Q]
  have hPQ : Commute P Q := by change P ∘L Q = Q ∘L P; rw [hPQ_eq, hQP_eq]
  have hmeas : InnerProductSpace.IsMeasurableGFamily e μIcc Λ :=
    isMeasurableGFamily_const_finTwo μIcc A_op
  have hsqrt_PQ : CFC.sqrt (P ∘L Q) =
      (3 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [hPQ_eq]; exact cfcSqrt_nine_smul_one
  have hbess27 : InnerProductSpace.IsContinuousGBesselWithBound μIcc
      (fun w ↦ (Λ w).comp (CFC.sqrt (P ∘L Q))) 27 := by
    refine ⟨by norm_num,
      fun x ↦ ⟨integrable_const_Icc_zero_one (‖A_op (CFC.sqrt (P ∘L Q) x)‖ ^ 2), ?_⟩⟩
    change (∫ _ : ℝ, ‖A_op (CFC.sqrt (P ∘L Q) x)‖ ^ 2 ∂μIcc) ≤ 27 * ‖x‖ ^ 2
    rw [hsqrt_PQ, integral_const_Icc_zero_one, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [A_op, smul_apply, one_apply_eq_self, matFinTwo_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]
  have hmeas' := hmeas.comp_right (CFC.sqrt (P ∘L Q))
  have hbess' := hbess27.isContinuousGBessel
  have hnot27 : ¬ IsControlledContinuousGBesselWithBound μIcc P Q Λ 27 := fun hB ↦ by
    let f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hle := hB.integral_le f
    have hint : (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_ℝ ∂μIcc) = 109 := by
      simp only [Λ, A_op, P, Q, f, diagFinTwo_apply, matFinTwo_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, integral_const_Icc_zero_one]; norm_num
    have hnorm : ‖f‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [f]; norm_num
    rw [RCLike.re_to_real, hint, hnorm] at hle; norm_num at hle
  refine ⟨e, he, P, Q, Λ, hP, hQ, hPQ, hmeas, hbess27.opNorm_contGSynthesisCLM_le he,
    fun s hs g ↦ ?_, hnot27⟩
  rw [show (fun w ↦ ⟪CFC.sqrt (P ∘L Q) ((Λ w).adjoint (s w)), g⟫_ℝ) =
    fun w ↦ ⟪s w, ((Λ w).comp (CFC.sqrt (P ∘L Q))) g⟫_ℝ by funext w; rw [
      ← (CFC.sqrt (P ∘L Q)).adjoint_inner_right, adjoint_cfcSqrt, (Λ w).adjoint_inner_left,
      comp_apply]]
  exact ⟨he.integrable_inner hs (hmeas'.isSquareIntegrableFiberSection_apply hbess' g),
    InnerProductSpace.inner_contGSynthesisCLM_mk_left he hmeas' hbess' s hs g⟩

/-- On `(Unit, ∞ • Measure.dirac ())` (not sigma-finite) with `H = ℝ` and `P = Q = 1`, there
exists a bounded operator `T` with `‖T‖ ≤ √0` satisfying the weak synthesis integral formula on
every square-integrable section, while `Λ _ = 1` is not `(P, Q)`-controlled continuous
$g$-Bessel. -/
theorem errata_thm_3_5_not_sigmaFinite :
    let μ : Measure Unit := (⊤ : ℝ≥0∞) • Measure.dirac (); let e : ℕ → Unit → ℝ := fun _ _ ↦ 1
    let he : InnerProductSpace.IsMeasurableFiberSeq ℝ e :=
      InnerProductSpace.isMeasurableFiberSeq_const_field
    ∃ (P Q : ℝ →L[ℝ] ℝ) (Λ : Unit → ℝ →L[ℝ] ℝ)
      (T : InnerProductSpace.FiberDirectIntegralL2 he μ →L[ℝ] ℝ),
      _root_.IsStrictlyPositive P ∧ _root_.IsStrictlyPositive Q ∧ Commute P Q ∧
      InnerProductSpace.IsMeasurableGFamily e μ Λ ∧ ‖T‖ ≤ Real.sqrt 0 ∧
      (∀ (s : Unit → ℝ) (hs : InnerProductSpace.IsSquareIntegrableFiberSection (𝕜 := ℝ) e μ s)
        (g : ℝ), Integrable (fun w ↦ ⟪CFC.sqrt (P ∘L Q) ((Λ w).adjoint (s w)), g⟫_ℝ) μ ∧
        ⟪T (InnerProductSpace.FiberDirectIntegralL2.mk he μ s hs), g⟫_ℝ =
          ∫ w, ⟪CFC.sqrt (P ∘L Q) ((Λ w).adjoint (s w)), g⟫_ℝ ∂μ) ∧
      ¬ IsControlledContinuousGBessel μ P Q Λ := by
  intro μ e he
  let P : ℝ →L[ℝ] ℝ := 1; let Q : ℝ →L[ℝ] ℝ := 1; let Λ : Unit → ℝ →L[ℝ] ℝ := fun _ ↦ 1
  have hs_zero (s : Unit → ℝ)
      (hs : InnerProductSpace.IsSquareIntegrableFiberSection (𝕜 := ℝ) e μ s) : s = 0 := by
    ext ⟨⟩; by_contra hne
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (|s ()| ^ 2) :=
      ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (abs_ne_zero.mpr hne))
    have hlt := hs.2.2; rw [HasFiniteIntegral] at hlt
    have htop : (∫⁻ w : Unit, ‖‖s w‖ ^ 2‖ₑ ∂μ) = ⊤ := by
      rw [lintegral_smul_measure, lintegral_dirac,
        Real.eNorm_eq_ofReal (sq_nonneg _), Real.norm_eq_abs]
      exact ENNReal.top_mul hpos.ne'
    exact absurd htop hlt.ne
  have hnot_bess : ¬ IsControlledContinuousGBessel μ P Q Λ := fun ⟨_, hB⟩ ↦ by
    have hlt := (hB.isContinuousGBessel.integrable (1 : ℝ)).2; rw [HasFiniteIntegral] at hlt
    have htop : (∫⁻ w : Unit, ‖‖Λ w (1 : ℝ)‖ ^ 2‖ₑ ∂μ) = ⊤ := by
      rw [lintegral_smul_measure, lintegral_dirac]; simp [Λ]
    exact absurd htop hlt.ne
  have hΛ_m : InnerProductSpace.IsMeasurableGFamily e μ Λ := fun f _ ↦ by
    change AEStronglyMeasurable (fun _ : Unit ↦ ⟪(1 : ℝ), f⟫_ℝ) μ
    exact aestronglyMeasurable_const
  refine ⟨P, Q, Λ, 0, isStrictlyPositive_one, isStrictlyPositive_one, Commute.one_right P, hΛ_m,
    by simp, fun s hs g ↦ ?_, hnot_bess⟩
  have hs0 := hs_zero s hs; subst hs0; simp

/-! ### Counterexample to Section 3, Theorem 3.6 on Non-Atomic Measures (`main.tex` L426–462) -/

/-- On `Ω = ℝ` with `μ = volume.restrict [0, 1] + Measure.dirac 2` and `H = ℝ`, `P = Q = 1`, there
exist a continuous orthonormal basis `basis` on `Ω_sub` and weakly measurable `(P, P)`- and
`(Q, Q)`-controlled continuous $g$-frames `Λ, Γ` with `P ∘L S_{Λ, Γ} ∘L Q = 1` and finite
singleton measures `μ {w} < ⊤`, yet no bounded left-inverse `U` of `T_{PΛP}^*` satisfies the
pointwise delta-section identity `Q ((Γ w).adjoint (basis w v)) = U (e_{w,v} δ_w)` for all `w` and
`v ∈ Ω_sub w`. -/
theorem errata_thm_3_6_continuous_measure :
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) + Measure.dirac (2 : ℝ)
    let e : ℕ → ℝ → ℝ := fun _ _ ↦ 1
    let he : InnerProductSpace.IsMeasurableFiberSeq ℝ e :=
      InnerProductSpace.isMeasurableFiberSeq_const_field
    ∃ (P Q : ℝ →L[ℝ] ℝ) (Ω_sub : ℝ → Set ℝ) (basis : ℝ → ℝ → ℝ) (Λ Γ : ℝ → ℝ →L[ℝ] ℝ),
      _root_.IsStrictlyPositive P ∧ _root_.IsStrictlyPositive Q ∧
      (∀ w : ℝ, MeasurableSet ({w} : Set ℝ) ∧ μ {w} < ⊤) ∧
      IsContinuousOrthonormalBasis (𝕜 := ℝ) μ Ω_sub basis ∧
      InnerProductSpace.IsMeasurableGFamily e μ Λ ∧
      InnerProductSpace.IsMeasurableGFamily e μ Γ ∧
      IsControlledContinuousGFrame μ P P Λ ∧ IsControlledContinuousGFrame μ Q Q Γ ∧
      P.comp ((InnerProductSpace.contGMixedFrameCLM he μ Λ Γ).comp Q) = 1 ∧
      ¬ ∃ (U : InnerProductSpace.FiberDirectIntegralL2 he μ →L[ℝ] ℝ),
        U.comp (controlledGAnalysisCLM he μ P P Λ) = 1 ∧
        ∀ (w v : ℝ) (_hv : v ∈ Ω_sub w)
          (hs : InnerProductSpace.IsSquareIntegrableFiberSection (𝕜 := ℝ) e μ
            (InnerProductSpace.fiberTrunc {w} (fun _ ↦ basis w v))),
          Q ((Γ w).adjoint (basis w v)) =
            U (InnerProductSpace.FiberDirectIntegralL2.mk he μ
              (InnerProductSpace.fiberTrunc {w} (fun _ ↦ basis w v)) hs) := by
  intro μ e he
  let P : ℝ →L[ℝ] ℝ := 1; let Q : ℝ →L[ℝ] ℝ := 1
  let Ω_sub : ℝ → Set ℝ := fun _ ↦ ({2} : Set ℝ); let basis : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let Λ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ 1
  let Γ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ (1 / 2 : ℝ) • (1 : ℝ →L[ℝ] ℝ)
  have hsing (w : ℝ) : MeasurableSet ({w} : Set ℝ) ∧ μ {w} < ⊤ := by
    refine ⟨measurableSet_singleton w, ?_⟩
    change μIcc {w} + Measure.dirac (2 : ℝ) {w} < ⊤
    exact ENNReal.add_lt_top.mpr ⟨(Measure.restrict_apply_le _ _).trans_lt (by simp), by
      rw [Measure.dirac_apply' _ (measurableSet_singleton w)]; by_cases hw : w = 2 <;> simp [hw]⟩
  have hμ_two : μ.restrict ({2} : Set ℝ) = Measure.dirac 2 := by
    change (μIcc + Measure.dirac (2 : ℝ)).restrict ({2} : Set ℝ) = Measure.dirac 2
    rw [Measure.restrict_add]
    have h1 : μIcc.restrict ({2} : Set ℝ) = 0 := by
      rw [Measure.restrict_eq_zero, Measure.restrict_apply (measurableSet_singleton 2),
        show ({2} : Set ℝ) ∩ Set.Icc (0 : ℝ) 1 = ∅ by
          ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_Icc, mem_empty_iff_false,
            iff_false]; rintro ⟨rfl, _, h⟩; linarith,
        measure_empty]
    have h2 : (Measure.dirac (2 : ℝ)).restrict ({2} : Set ℝ) = Measure.dirac 2 := by
      ext s hs; rw [Measure.restrict_apply hs, Measure.dirac_apply' _ (hs.inter
        (measurableSet_singleton 2)), Measure.dirac_apply' _ hs]
      by_cases h2s : (2 : ℝ) ∈ s <;> simp [Set.indicator, h2s]
    rw [h1, h2, zero_add]
  have hbasis : IsContinuousOrthonormalBasis (𝕜 := ℝ) μ Ω_sub basis := by
    refine ⟨fun _ ↦ measurableSet_singleton 2, fun _ x y ↦ ?_, fun _ _ _ ↦ by simp [basis],
      fun _ v₁ hv₁ v₂ hv₂ hne ↦ ?_⟩
    · simp only [Ω_sub, hμ_two]
      exact ⟨integrable_dirac (by simp [basis, ENNReal.mul_lt_top]), by
        rw [integral_dirac]; simp [basis, RCLike.inner_apply, mul_comm]⟩
    · simp only [Ω_sub, mem_singleton_iff] at hv₁ hv₂; exact False.elim (hne (hv₁.trans hv₂.symm))
  have hint_const (c : ℝ) : Integrable (fun _ : ℝ ↦ c) μ ∧ (∫ _ : ℝ, c ∂μ) = 2 * c := by
    have hi1 : Integrable (fun _ : ℝ ↦ c) μIcc := integrable_const_Icc_zero_one c
    have hi2 : Integrable (fun _ : ℝ ↦ c) (Measure.dirac (2 : ℝ)) := integrable_dirac (by simp)
    refine ⟨hi1.add_measure hi2, ?_⟩
    change (∫ _ : ℝ, c ∂(μIcc + Measure.dirac (2 : ℝ))) = 2 * c
    rw [integral_add_measure hi1 hi2, integral_const_Icc_zero_one, integral_dirac]; ring
  have hΛ_m : InnerProductSpace.IsMeasurableGFamily e μ Λ := fun f _ ↦ by
    change AEStronglyMeasurable (fun _ : ℝ ↦ ⟪(1 : ℝ), f⟫_ℝ) μ; exact aestronglyMeasurable_const
  have hΓ_m : InnerProductSpace.IsMeasurableGFamily e μ Γ := fun f _ ↦ by
    change AEStronglyMeasurable (fun _ : ℝ ↦ ⟪(1 : ℝ), (1 / 2 : ℝ) * f⟫_ℝ) μ
    exact aestronglyMeasurable_const
  have hΛ_fr : IsControlledContinuousGFrame μ P P Λ := by
    rw [isControlledContinuousGFrame_one_iff]
    refine ⟨2, 2, by norm_num, le_rfl, fun f ↦ ?_⟩; simp only [Λ, one_apply_eq_self]
    exact ⟨(hint_const (‖f‖ ^ 2)).1, (hint_const (‖f‖ ^ 2)).2.ge, (hint_const (‖f‖ ^ 2)).2.le⟩
  have hΓ_fr : IsControlledContinuousGFrame μ Q Q Γ := by
    rw [isControlledContinuousGFrame_one_iff]
    refine ⟨1 / 2, 1 / 2, by norm_num, le_rfl, fun f ↦ ?_⟩
    have hnorm : (fun w : ℝ ↦ ‖Γ w f‖ ^ 2) = fun _ ↦ (1 / 4 : ℝ) * ‖f‖ ^ 2 := by
      ext w; rw [show Γ w f = (1 / 2 : ℝ) • f from rfl, norm_smul,
        show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]; ring
    rw [hnorm]; obtain ⟨hi, hval⟩ := hint_const ((1 / 4 : ℝ) * ‖f‖ ^ 2)
    exact ⟨hi, by linarith, by linarith⟩
  have hdual : P.comp ((InnerProductSpace.contGMixedFrameCLM he μ Λ Γ).comp Q) = 1 := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
    simp only [P, Q, one_def, id_comp, comp_id, id_apply]
    rw [InnerProductSpace.inner_contGMixedFrameCLM_left he hΛ_m hΛ_fr.isContinuousGBessel
      hΓ_m hΓ_fr.isContinuousGBessel f g,
      show (fun w : ℝ ↦ ⟪Γ w f, Λ w g⟫_ℝ) = fun _ ↦ (1 / 2 : ℝ) * ⟪f, g⟫_ℝ by
        ext w; simp [Λ, Γ, RCLike.inner_apply]; ring, (hint_const _).2]; ring
  have hnot_U : ¬ ∃ (U : InnerProductSpace.FiberDirectIntegralL2 he μ →L[ℝ] ℝ),
      U.comp (controlledGAnalysisCLM he μ P P Λ) = 1 ∧
      ∀ (w v : ℝ) (_hv : v ∈ Ω_sub w)
        (hs : InnerProductSpace.IsSquareIntegrableFiberSection (𝕜 := ℝ) e μ
          (InnerProductSpace.fiberTrunc {w} (fun _ ↦ basis w v))),
        Q ((Γ w).adjoint (basis w v)) =
          U (InnerProductSpace.FiberDirectIntegralL2.mk he μ
            (InnerProductSpace.fiberTrunc {w} (fun _ ↦ basis w v)) hs) := by
    rintro ⟨U, _, hpt⟩
    let s₀ : ℝ → ℝ := InnerProductSpace.fiberTrunc {(0 : ℝ)} (fun _ ↦ basis 0 2)
    have hμ0 : μ {(0 : ℝ)} = 0 := by
      change μIcc {(0 : ℝ)} + Measure.dirac (2 : ℝ) {(0 : ℝ)} = 0
      rw [nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (by simp)),
        Measure.dirac_apply' _ (measurableSet_singleton 0)]; simp
    have hae0 : ∀ᵐ w ∂μ, (0 : ℝ) = s₀ w := by
      rw [ae_iff]
      exact measure_mono_null (fun w hw ↦ by by_contra hne; exact hw (by simp [s₀, hne])) hμ0
    have hs₀ := (InnerProductSpace.isSquareIntegrableFiberSection_zero (𝕜 := ℝ) e μ).congr hae0
    have hmk0 : InnerProductSpace.FiberDirectIntegralL2.mk he μ s₀ hs₀ = 0 := by
      rw [← InnerProductSpace.FiberDirectIntegralL2.mk_zero he μ,
        InnerProductSpace.FiberDirectIntegralL2.mk_eq_mk_iff]
      exact hae0.mono fun _ hx ↦ hx.symm
    have hval := hpt 0 2 (Set.mem_singleton 2) hs₀
    change Q ((Γ 0).adjoint (basis 0 2)) =
      U (InnerProductSpace.FiberDirectIntegralL2.mk he μ s₀ hs₀) at hval
    rw [hmk0, map_zero] at hval
    have hadj : ⟪Q ((Γ 0).adjoint (basis 0 2)), (1 : ℝ)⟫_ℝ = 1 / 2 := by
      simp only [Q, one_apply_eq_self, ContinuousLinearMap.adjoint_inner_left]
      simp [Γ, basis, RCLike.inner_apply]
    rw [hval, inner_zero_left] at hadj; norm_num at hadj
  exact ⟨P, Q, Ω_sub, basis, Λ, Γ, isStrictlyPositive_one, isStrictlyPositive_one, hsing, hbasis,
    hΛ_m, hΓ_m, hΛ_fr, hΓ_fr, hdual, hnot_U⟩

/-! ### Counterexample to Section 3, Theorem 3.7 Without `Commute P S_Λ` (`main.tex` L464–468) -/

/-- On `EuclideanSpace ℝ (Fin 2)` over `[0, 1]` with restricted Lebesgue measure, there exist a
strictly positive operator `P ∈ GL⁺(H)` and a weakly measurable `(P, P)`-controlled continuous
$g$-frame `Λ` whose controlled frame operator `S_{PΛP}` is invertible, yet the `T = 0` family
`Γ_w = Λ_w ∘L S_{PΛP}^{-1} ∘L P` satisfies `P ∘L S_{Λ, Γ} ≠ 1` (and hence is not a `P`-controlled
continuous dual $g$-frame of `Λ`). -/
theorem errata_thm_3_7_canonical_noncommute :
    let H := EuclideanSpace ℝ (Fin 2); let μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    ∃ (e : ℕ → ℝ → H) (he : InnerProductSpace.IsMeasurableFiberSeq ℝ e)
      (P : H →L[ℝ] H) (Λ : ℝ → H →L[ℝ] H),
      _root_.IsStrictlyPositive P ∧ InnerProductSpace.IsMeasurableGFamily e μ Λ ∧
      IsControlledContinuousGFrame μ P P Λ ∧ IsUnit (controlledGFrameCLM he μ P P Λ) ∧
      InnerProductSpace.IsMeasurableGFamily e μ
        (fun w ↦ (Λ w).comp ((Ring.inverse (controlledGFrameCLM he μ P P Λ)).comp P)) ∧
      IsControlledContinuousGBessel μ 1 1
        (fun w ↦ (Λ w).comp ((Ring.inverse (controlledGFrameCLM he μ P P Λ)).comp P)) ∧
      P.comp (InnerProductSpace.contGMixedFrameCLM he μ Λ
        (fun w ↦ (Λ w).comp ((Ring.inverse (controlledGFrameCLM he μ P P Λ)).comp P))) ≠ 1 := by
  dsimp only
  let e := finTwoFiberSeq ℝ ℝ
  have he : InnerProductSpace.IsMeasurableFiberSeq ℝ e := isMeasurableFiberSeq_finTwo ℝ ℝ
  let P := diagFinTwo 1 2; let A_op := matFinTwo (1 : ℝ) 1 0 1
  let Λ : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ A_op
  have hP : _root_.IsStrictlyPositive P := isStrictlyPositive_diagFinTwo zero_lt_one (by norm_num)
  have hmeas : InnerProductSpace.IsMeasurableGFamily e μIcc Λ :=
    isMeasurableGFamily_const_finTwo μIcc A_op
  have hbess_Λ : InnerProductSpace.IsContinuousGBesselWithBound μIcc Λ 3 := by
    refine ⟨by norm_num, fun x ↦ ⟨integrable_const_Icc_zero_one (‖A_op x‖ ^ 2), ?_⟩⟩
    dsimp only [Λ]
    rw [integral_const_Icc_zero_one, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [A_op, matFinTwo_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]
  have hframe : IsControlledContinuousGFrame μIcc P P Λ := by
    refine ⟨1 / 3, 10, hbess_Λ.isContinuousGBessel, by norm_num, by norm_num, fun x ↦ ?_⟩
    have hbounds : (1 / 3 : ℝ) * ‖x‖ ^ 2 ≤ ‖A_op (P x)‖ ^ 2 ∧
        ‖A_op (P x)‖ ^ 2 ≤ 10 * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [A_op, P, diagFinTwo_apply, matFinTwo_apply, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by nlinarith [sq_nonneg (2 * x 0 + 6 * x 1), sq_nonneg (x 1)],
        by nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]⟩
    rw [show (fun w : ℝ ↦ ⟪Λ w (P x), Λ w (P x)⟫_ℝ) = fun _ ↦ ‖A_op (P x)‖ ^ 2 by ext w; simp [Λ]]
    exact ⟨integrable_const_Icc_zero_one _, rfl,
      by simpa only [RCLike.re_to_real, integral_const_Icc_zero_one] using hbounds.1,
      by simpa only [RCLike.re_to_real, integral_const_Icc_zero_one] using hbounds.2⟩
  have hS_Λ : InnerProductSpace.contGFrameCLM he μIcc Λ = matFinTwo 1 1 1 2 := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
    rw [InnerProductSpace.inner_contGFrameCLM_left,
      InnerProductSpace.inner_contGAnalysisCLM_apply he hmeas hbess_Λ.isContinuousGBessel
        hmeas hbess_Λ.isContinuousGBessel]
    simp only [Λ, A_op, matFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      integral_const_Icc_zero_one]; ring
  have hS_P : controlledGFrameCLM he μIcc P P Λ = matFinTwo 1 2 2 8 := by
    rw [controlledGFrameCLM_def, hS_Λ]
    ext x i; fin_cases i <;> simp [P, diagFinTwo_apply, matFinTwo_apply]; ring
  let B_inv := matFinTwo (2 : ℝ) (-1 / 2) (-1 / 2) (1 / 4)
  let uS : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ :=
    ⟨matFinTwo 1 2 2 8, B_inv,
      by ext x i; fin_cases i <;> simp [B_inv, matFinTwo_apply] <;> ring,
      by ext x i; fin_cases i <;> simp [B_inv, matFinTwo_apply] <;> ring⟩
  have hinv_SP : Ring.inverse (controlledGFrameCLM he μIcc P P Λ) = B_inv := by
    rw [hS_P]; exact Ring.inverse_unit uS
  let Γ_paper := fun w ↦ (Λ w).comp ((Ring.inverse (controlledGFrameCLM he μIcc P P Λ)).comp P)
  have hΓ_m : InnerProductSpace.IsMeasurableGFamily e μIcc Γ_paper := hmeas.comp_right _
  have hΓ_bess : IsControlledContinuousGBessel μIcc 1 1 Γ_paper := by
    have hb := hbess_Λ.comp_right ((Ring.inverse (controlledGFrameCLM he μIcc P P Λ)).comp P)
    refine ⟨_, isControlledContinuousGBesselWithBound_sq_of_bound isUnit_one hb.nonneg fun x ↦ ?_⟩
    simpa only [one_apply_eq_self] using ⟨hb.integrable x, hb.integral_le x⟩
  have hne : P.comp (InnerProductSpace.contGMixedFrameCLM he μIcc Λ Γ_paper) ≠ 1 := fun heq ↦ by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have h01 : ⟪(P.comp (InnerProductSpace.contGMixedFrameCLM he μIcc Λ Γ_paper)) e₀, e₁⟫_ℝ =
        ⟪(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) e₀, e₁⟫_ℝ := by rw [heq]
    rw [comp_apply, ← P.adjoint_inner_right, hP.nonneg.isSelfAdjoint.adjoint_eq,
      InnerProductSpace.inner_contGMixedFrameCLM_left he hmeas hbess_Λ.isContinuousGBessel
        hΓ_m hΓ_bess.isContinuousGBessel e₀ (P e₁)] at h01
    simp only [Γ_paper, hinv_SP, B_inv, Λ, A_op, P, e₀, e₁, comp_apply, one_apply_eq_self,
      diagFinTwo_apply, matFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      integral_const_Icc_zero_one] at h01
    norm_num at h01
  exact ⟨e, he, P, Λ, hP, hmeas, hframe, ⟨uS, hS_P.symm⟩, hΓ_m, hΓ_bess, hne⟩

end Papers.arxiv_2210_13211
