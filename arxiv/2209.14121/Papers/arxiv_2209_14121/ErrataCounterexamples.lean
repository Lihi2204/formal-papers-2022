module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Heerten, Julia Krecklenberg, Christoph
   Thäle, "The proportion of triangles in a class of anisotropic Poisson line tessellations",
   arXiv:2209.14121v1, https://arxiv.org/abs/2209.14121v1, DOI: https://doi.org/10.1017/jpr.2023.45.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14121.Isotropic
public import Papers.arxiv_2209_14121.ThreeDirections
public import Papers.arxiv_2209_14121.EquiDirections

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Counterexamples and Four-Direction Tessellations

Standard-Lean-axiom counterexamples for intermediate formula discrepancies in
`Triangles_Final.tex` (`arXiv:2209.14121`), plus `G_4(p, q, r)`.

## Source correspondence

* Section 3 (`Triangles_Final.tex:663, 688, 696`): `uniform_density_linear_typo_not_prob`,
  `isotropic_reversed_limits_ne`, `printedSideLength₃`, `printedSideLength₃_def`,
  `printedSideLength₃_fails_closure`.
* Section 4.1 (`Triangles_Final.tex:801, 830`): `printed_threeDir_jointDensity_neg`,
  `printed_threeDir_case2_weight_ne`.
* Section 4.2 (`Triangles_Final.tex:870`): `printed_equiDir_marginal_ne`.
* Section 5 (Eq. (17), `Triangles_Final.tex:991-996`): `printedMilesIntegrand`,
  `printedMilesIntegrand_def`, `printed_milesIntegrand_k3_ne`.
* Section 1 (`Triangles_Final.tex:367-372`): `fourDirMeasure`, `fourDirMeasure_def`,
  `fourDirMeasure_apply`, `isProbabilityMeasure_fourDirMeasure`, `nonDegenerate_fourDirMeasure`,
  `fourDirMeasure_one_fourth_eq_equiDir`, `triangleProb_fourDir_one_fourth`,
  `printedFourDirFormula`, `printedFourDirFormula_def`, `printedFourDirFormula_ne`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2209_14121

/-! ### Erratum 1: Misprinted isotropic density `θ ↦ θ / π` (`Triangles_Final.tex:663`) -/

/-- The misprinted isotropic density `θ ↦ θ / π` (`Triangles_Final.tex:663`) integrates to
`π / 2` over `[0, π)` and therefore is not a probability density (`≠ 1`). -/
theorem uniform_density_linear_typo_not_prob :
    (∫ θ in Ico (0 : ℝ) Real.pi, θ / Real.pi) = Real.pi / 2 ∧
      (∫ θ in Ico (0 : ℝ) Real.pi, θ / Real.pi) ≠ 1 := by
  have heval : (∫ θ in Ico (0 : ℝ) Real.pi, θ / Real.pi) = Real.pi / 2 := by
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * Real.pi)) (θ / Real.pi) θ := fun θ _ ↦
      (((hasDerivAt_id θ).pow 2).div_const (2 * Real.pi)).congr_deriv
        (by simp only [id_eq]; field_simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.div_const Real.pi).intervalIntegrable 0 Real.pi)]; field_simp; ring
  exact ⟨heval, by rw [heval]; linarith [Real.pi_gt_three]⟩

/-! ### Erratum 2: Reversed inner limits in isotropic integral (`Triangles_Final.tex:688`) -/

/-- Reversing the inner integration limits in `Triangles_Final.tex:688` from `ϕ₁ - π` to `0`
against `0` to `ϕ₁ - π` negates `isotropicDoubleIntegral` to `-(2 - π² / 6)`, differing from
`triangleProb uniformDirectionalMeasure`. -/
theorem isotropic_reversed_limits_ne :
    (∫ ϕ₁ in Ioo (0 : ℝ) Real.pi, ((Real.pi - ϕ₁) / Real.pi) *
        ∫ ϕ₂ in (0 : ℝ)..(ϕ₁ - Real.pi),
          (Real.sin ϕ₁ * Real.sin ϕ₂ * Real.sin (ϕ₁ - ϕ₂)) /
            (Real.sin ϕ₂ - Real.sin ϕ₁ - Real.sin (ϕ₁ - ϕ₂))) = -(2 - Real.pi ^ 2 / 6) ∧
    (∫ ϕ₁ in Ioo (0 : ℝ) Real.pi, ((Real.pi - ϕ₁) / Real.pi) *
        ∫ ϕ₂ in (0 : ℝ)..(ϕ₁ - Real.pi),
          (Real.sin ϕ₁ * Real.sin ϕ₂ * Real.sin (ϕ₁ - ϕ₂)) /
            (Real.sin ϕ₂ - Real.sin ϕ₁ - Real.sin (ϕ₁ - ϕ₂))) ≠
      triangleProb uniformDirectionalMeasure := by
  have heval : (∫ ϕ₁ in Ioo (0 : ℝ) Real.pi, ((Real.pi - ϕ₁) / Real.pi) *
        ∫ ϕ₂ in (0 : ℝ)..(ϕ₁ - Real.pi),
          (Real.sin ϕ₁ * Real.sin ϕ₂ * Real.sin (ϕ₁ - ϕ₂)) /
            (Real.sin ϕ₂ - Real.sin ϕ₁ - Real.sin (ϕ₁ - ϕ₂))) = -(2 - Real.pi ^ 2 / 6) := by
    have hcongr : EqOn (fun ϕ₁ : ℝ ↦ ((Real.pi - ϕ₁) / Real.pi) * ∫ ϕ₂ in (0 : ℝ)..(ϕ₁ - Real.pi),
          (Real.sin ϕ₁ * Real.sin ϕ₂ * Real.sin (ϕ₁ - ϕ₂)) /
            (Real.sin ϕ₂ - Real.sin ϕ₁ - Real.sin (ϕ₁ - ϕ₂)))
        (fun ϕ₁ : ℝ ↦ -(((Real.pi - ϕ₁) / Real.pi) * ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) 0,
          (Real.sin ϕ₁ * Real.sin ϕ₂ * Real.sin (ϕ₁ - ϕ₂)) /
            (Real.sin ϕ₂ - Real.sin ϕ₁ - Real.sin (ϕ₁ - ϕ₂)))) (Ioo 0 Real.pi) :=
      fun _ hϕ₁ ↦ by
        dsimp only; rw [intervalIntegral.integral_symm,
          intervalIntegral.integral_of_le (by linarith [hϕ₁.2]), integral_Ioc_eq_integral_Ioo]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_neg,
      ← isotropicDoubleIntegral_def, isotropic_outer_integral_eval]
  exact ⟨heval, by rw [heval, miles_triangleProb_uniform]; nlinarith [Real.pi_lt_d2, Real.pi_pos]⟩

/-! ### Erratum 3: Misprinted third edge length Eq. (9) (`Triangles_Final.tex:696`) -/

/-- Misprinted third edge length in Eq. (9) (`Triangles_Final.tex:696`), with
`sideLength₂ z₁ ϕ₁ ϕ₂ * cos ϕ₁` in place of `z₁ * cos ϕ₁`. -/
@[expose] def printedSideLength₃ (z₁ ϕ₁ ϕ₂ : ℝ) : ℝ :=
  sideLength₂ z₁ ϕ₁ ϕ₂ * Real.cos ϕ₁ - z₁ * (Real.sin ϕ₁ / Real.sin ϕ₂) * Real.cos ϕ₂

lemma printedSideLength₃_def (z₁ ϕ₁ ϕ₂ : ℝ) :
    printedSideLength₃ z₁ ϕ₁ ϕ₂ =
      sideLength₂ z₁ ϕ₁ ϕ₂ * Real.cos ϕ₁ - z₁ * (Real.sin ϕ₁ / Real.sin ϕ₂) * Real.cos ϕ₂ := rfl

/-- At `(z₁, ϕ₁, ϕ₂) = (1, π / 3, -π / 6)`, `printedSideLength₃` fails triangle closure, whereas
repaired `sideLength₃` closes by `typicalTriangleClosure`. -/
theorem printedSideLength₃_fails_closure :
    typicalTriangleVertex₃ 1 (Real.pi / 3) (-(Real.pi / 6)) +
      printedSideLength₃ 1 (Real.pi / 3) (-(Real.pi / 6)) • dirVec (edgeAngle₃ 0) ≠ 0 := by
  have hclose := typicalTriangleClosure (z₁ := 1) (ϕ₁ := Real.pi / 3) (ϕ₂ := -(Real.pi / 6))
    (by rw [Real.sin_neg, Real.sin_pi_div_six]; norm_num)
  intro hbad
  have hcoord := congr_arg (fun v : Plane2 ↦ v 0) (add_left_cancel (hbad.trans hclose.symm))
  simp only [PiLp.smul_apply, smul_eq_mul, dirVec_def, Matrix.cons_val_zero,
    edgeAngle₃_def, zero_sub, Real.cos_neg, Real.cos_pi, mul_neg, mul_one, neg_inj] at hcoord
  rw [printedSideLength₃_def, sideLength₃_def, sideLength₂_def, Real.cos_pi_div_three,
    Real.sin_pi_div_three, Real.sin_neg, Real.sin_pi_div_six] at hcoord
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-! ### Erratum 4: Three-direction density sign & weight (`Triangles_Final.tex:801, 830`) -/

/-- Omitting absolute value bars in `sin(ϕ₀ - ϕ₁)` (`Triangles_Final.tex:801`) yields a negative
value for `ϕ₀ < ϕ₁`, witnessed at `(p, q, ϕ₀, ϕ₁) = (1 / 4, 1 / 4, 0, π / 3)`. -/
theorem printed_threeDir_jointDensity_neg :
    (2 / (Real.sqrt 3 * ((1 / 4 : ℝ) + 1 / 4 - (1 / 4) ^ 2 - (1 / 4) ^ 2 -
        (1 / 4) * (1 / 4)))) * Real.sin (0 - Real.pi / 3) < 0 := by
  rw [zero_sub, Real.sin_neg, Real.sin_pi_div_three]
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp; norm_num

/-- The misprinted Case 2 product weight `p(1 - p - q)p` (`Triangles_Final.tex:830`) differs from
`q(1 - p - q)p` at `(p, q) = (1 / 2, 1 / 4)`. -/
theorem printed_threeDir_case2_weight_ne :
    (1 / 2 : ℝ) * (1 - 1 / 2 - 1 / 4) * (1 / 2) ≠
      (1 / 4 : ℝ) * (1 - 1 / 2 - 1 / 4) * (1 / 2) := by norm_num

/-! ### Erratum 5: `k`-direction marginal density identity (`Triangles_Final.tex:870`) -/

/-- For `k = 3` and `ϕ₁ = π / 3`, the printed `ϕ₀`-integral in `Triangles_Final.tex:870` equals `1`
whereas its printed right-hand side equals `2`. -/
theorem printed_equiDir_marginal_ne :
    (2 * (3 : ℝ) / (Real.tan (Real.pi / 6))⁻¹) *
        ∫ ϕ₀ in Ico 0 (Real.pi - Real.pi / 3), Real.sin (Real.pi / 3 - ϕ₀) ∂equiDirMeasure 3 ≠
      (2 * ((Finset.range 3).filter
          (fun ℓ : ℕ ↦ (ℓ : ℝ) * Real.pi / 3 < Real.pi - Real.pi / 3)).card /
          (Real.tan (Real.pi / 6))⁻¹) * Real.sin (Real.pi / 3) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint : (∫ ϕ₀ in Ico 0 (Real.pi - Real.pi / 3),
        Real.sin (Real.pi / 3 - ϕ₀) ∂equiDirMeasure 3) = Real.sqrt 3 / 6 := by
    rw [← integral_indicator measurableSet_Ico, integral_equiDirMeasure 3 (by omega),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; push_cast
    rw [indicator_of_mem (⟨by positivity, by linarith⟩ :
          (0 : ℝ) * Real.pi / 3 ∈ Ico 0 (Real.pi - Real.pi / 3)),
      indicator_of_mem (⟨by positivity, by linarith⟩ :
          (1 : ℝ) * Real.pi / 3 ∈ Ico 0 (Real.pi - Real.pi / 3)),
      indicator_of_notMem (by simp only [mem_Ico, not_and_or, not_lt]; right; linarith)]
    simp only [zero_mul, zero_div, sub_zero, one_mul, sub_self, Real.sin_zero,
      Real.sin_pi_div_three]; ring
  have hfilt : (Finset.range 3).filter
      (fun ℓ : ℕ ↦ (ℓ : ℝ) * Real.pi / 3 < Real.pi - Real.pi / 3) = {0, 1} := by
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hℓ, hlt⟩ ↦ ?_, fun h ↦ by
      rcases h with rfl | rfl <;> exact ⟨by omega, by norm_num; linarith⟩⟩
    rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2) with rfl | rfl | rfl <;>
      [exact Or.inl rfl; exact Or.inr rfl; (norm_num at hlt; linarith)]
  rw [hint, hfilt, Finset.card_pair (by decide), Real.tan_pi_div_six, Real.sin_pi_div_three]
  intro heq; push_cast at heq
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'] at heq
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-! ### Erratum 6: Misprinted integrand Eq. (17) (`Triangles_Final.tex:991-996`) -/

/-- Misprinted unscaled integrand from Eq. (17) (`Triangles_Final.tex:991-996`). -/
@[expose] def printedMilesIntegrand (p : ℝ × ℝ × ℝ) : ℝ :=
  if p.1 < Real.pi - p.2.1 ∧ p.2.1 < p.2.2 then
    (Real.sin (p.1 - p.2.1) * Real.sin p.2.1 * Real.sin p.2.2 * Real.sin (p.2.1 - p.2.2)) /
      (Real.sin p.2.1 + Real.sin p.2.2 + Real.sin (p.2.1 - p.2.2))
  else 0

lemma printedMilesIntegrand_def (p : ℝ × ℝ × ℝ) :
    printedMilesIntegrand p =
      if p.1 < Real.pi - p.2.1 ∧ p.2.1 < p.2.2 then
        (Real.sin (p.1 - p.2.1) * Real.sin p.2.1 * Real.sin p.2.2 * Real.sin (p.2.1 - p.2.2)) /
          (Real.sin p.2.1 + Real.sin p.2.2 + Real.sin (p.2.1 - p.2.2))
      else 0 := rfl

private lemma printedMilesIntegrand_idx {i j r : ℕ} (hi : i < 3) (hj : j < 3) (hr : r < 3) :
    printedMilesIntegrand
        ((i : ℝ) * Real.pi / 3, (j : ℝ) * Real.pi / 3, (r : ℝ) * Real.pi / 3) =
      if i = 0 ∧ j = 1 ∧ r = 2 then 3 * Real.sqrt 3 / 8 else 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [printedMilesIntegrand_def]; dsimp only
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simp only [Nat.cast_zero, zero_mul, zero_div, Real.sin_zero, mul_zero, ite_self]
    rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  · by_cases hr2 : r = 2
    · subst hr2; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        simp only [Nat.cast_zero, zero_mul, zero_div, Nat.cast_one, one_mul, Nat.cast_ofNat]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, by linarith⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨trivial, trivial, trivial⟩ h, zero_sub,
          show Real.pi / 3 - 2 * Real.pi / 3 = -(Real.pi / 3) by ring,
          show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
          Real.sin_neg, Real.sin_pi_div_three]; field_simp [hsq3_pos.ne']; nlinarith
      · simp only [Nat.cast_one, one_mul, sub_self, Real.sin_zero, zero_mul, zero_div, ite_self]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      · simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
        rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.1],
          ite_eq_right_iff.mpr fun h ↦ by omega]
    · have hle : (r : ℝ) * Real.pi / 3 ≤ ((1 : ℕ) : ℝ) * Real.pi / 3 := by
        gcongr; exact_mod_cast (by omega : r ≤ 1)
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
        ite_eq_right_iff.mpr fun h ↦ by omega]
  · have hle : (r : ℝ) * Real.pi / 3 ≤ ((2 : ℕ) : ℝ) * Real.pi / 3 := by
      gcongr; exact_mod_cast (by omega : r ≤ 2)
    rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.2], ite_eq_right_iff.mpr fun h ↦ by omega]

/-- At `k = 3`, integrating `printedMilesIntegrand` (Eq. (17),
`Triangles_Final.tex:991-996`) against `(G_3 ⊗ G_3 ⊗ G_3)` yields `√3 / 6`, differing from
`triangleProb (equiDirMeasure 3) = 2 / 9`. -/
theorem printed_milesIntegrand_k3_ne :
    4 * (3 : ℝ) ^ 2 * (Real.tan (Real.pi / (2 * (3 : ℝ)))) ^ 2 *
        ∫ p in Ico 0 Real.pi ×ˢ Ico 0 Real.pi ×ˢ Ico 0 Real.pi,
          printedMilesIntegrand p
          ∂((equiDirMeasure 3).prod ((equiDirMeasure 3).prod (equiDirMeasure 3))) ≠
      triangleProb (equiDirMeasure 3) := by
  let μ := equiDirMeasure 3
  have : IsProbabilityMeasure μ := isProbabilityMeasure_equiDirMeasure 3 (by omega)
  let S : Set ℝ := {0, Real.pi / 3, 2 * Real.pi / 3}
  have hμ_null : μ (Sᶜ) = 0 := by
    rw [show μ = equiDirMeasure 3 from rfl, equiDirMeasure_apply, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]; push_cast; simp [S]
  have hμ_res : μ.restrict (Ico 0 Real.pi) = μ := by
    ext t ht; rw [Measure.restrict_apply ht]
    have hdiff : μ (t \ Ico 0 Real.pi) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) (nonDegenerate_equiDirMeasure 3 (by omega)).support_Ico
    conv_rhs => rw [← measure_inter_add_sdiff t measurableSet_Ico, hdiff, add_zero]
  have hprod_null : (μ.prod μ) ((S ×ˢ S)ᶜ) = 0 :=
    measure_mono_null (t := (Sᶜ ×ˢ univ) ∪ (univ ×ˢ Sᶜ))
      (fun _ hp ↦ by simp only [mem_compl_iff, mem_prod, not_and_or, mem_union, mem_univ,
        and_true, true_and] at hp ⊢; exact hp)
      (measure_union_null (by simp [Measure.prod_prod, hμ_null])
        (by simp [Measure.prod_prod, hμ_null]))
  have hprod3_null : (μ.prod (μ.prod μ)) ((S ×ˢ (S ×ˢ S))ᶜ) = 0 :=
    measure_mono_null (t := (Sᶜ ×ˢ univ) ∪ (univ ×ˢ (S ×ˢ S)ᶜ))
      (fun _ hp ↦ by simp only [mem_compl_iff, mem_prod, not_and_or, mem_union, mem_univ,
        and_true, true_and] at hp ⊢; tauto)
      (measure_union_null (by simp [Measure.prod_prod, hμ_null])
        (by simp [Measure.prod_prod, hprod_null]))
  have hmeas : Measurable printedMilesIntegrand :=
    let sm := Real.continuous_sin.measurable
    Measurable.ite
      ((measurableSet_lt measurable_fst (measurable_const.sub measurable_snd.fst)).inter
        (measurableSet_lt measurable_snd.fst measurable_snd.snd))
      ((((sm.comp (measurable_fst.sub measurable_snd.fst)).mul (sm.comp measurable_snd.fst)).mul
        (sm.comp measurable_snd.snd)).mul
        (sm.comp (measurable_snd.fst.sub measurable_snd.snd)) |>.div
        (((sm.comp measurable_snd.fst).add (sm.comp measurable_snd.snd)).add
          (sm.comp (measurable_snd.fst.sub measurable_snd.snd)))) measurable_const
  have hbound : ∀ {a b c : ℝ}, a ∈ S → b ∈ S → c ∈ S → ‖printedMilesIntegrand (a, b, c)‖ ≤ 1 := by
    have hidx : ∀ x ∈ S, ∃ i : ℕ, i < 3 ∧ x = (i : ℝ) * Real.pi / 3 := fun x hx ↦ by
      rcases hx with rfl | rfl | rfl <;> [exact ⟨0, by omega, by ring⟩;
        exact ⟨1, by omega, by ring⟩; exact ⟨2, by omega, by ring⟩]
    rintro a b c ha hb hc; rcases hidx a ha with ⟨i, hi, rfl⟩
    rcases hidx b hb with ⟨j, hj, rfl⟩; rcases hidx c hc with ⟨r, hr, rfl⟩
    rw [printedMilesIntegrand_idx hi hj hr, Real.norm_eq_abs]; split_ifs
    · rw [abs_of_nonneg (by positivity), div_le_one (by norm_num)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    · simp
  have hint3 : Integrable printedMilesIntegrand (μ.prod (μ.prod μ)) :=
    Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable
      (ae_iff.mpr (measure_mono_null (t := (S ×ˢ (S ×ˢ S))ᶜ)
        (fun _ hp hm ↦ hp (by simpa using hbound hm.1 hm.2.1 hm.2.2)) hprod3_null))
  have hint_prod : (∫ p in Ico 0 Real.pi ×ˢ Ico 0 Real.pi ×ˢ Ico 0 Real.pi,
      printedMilesIntegrand p ∂(μ.prod (μ.prod μ))) = Real.sqrt 3 / 72 := by
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, hμ_res, integral_prod _ hint3]
    have hμ_ae : (fun ϕ₀ ↦ ∫ q, printedMilesIntegrand (ϕ₀, q) ∂(μ.prod μ)) =ᵐ[μ]
        (fun ϕ₀ ↦ (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, (1 / 3 : ℝ) * ∑ r ∈ Finset.range 3,
          printedMilesIntegrand (ϕ₀, (j : ℝ) * Real.pi / 3, (r : ℝ) * Real.pi / 3)) :=
      ae_iff.mpr (measure_mono_null (t := Sᶜ) (fun ϕ₀ hne ↦ show ϕ₀ ∈ Sᶜ from fun hϕ₀ ↦ hne (by
        have hint2 : Integrable (fun q : ℝ × ℝ ↦ printedMilesIntegrand (ϕ₀, q)) (μ.prod μ) :=
          Integrable.mono' (integrable_const (1 : ℝ))
            (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (ae_iff.mpr (measure_mono_null (t := (S ×ˢ S)ᶜ)
              (fun _ hq hm ↦ hq (by simpa using hbound hϕ₀ hm.1 hm.2)) hprod_null))
        dsimp only; rw [integral_prod _ hint2, integral_equiDirMeasure 3 (by omega)]
        push_cast; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [integral_equiDirMeasure 3 (by omega)]; push_cast; rfl)) hμ_null)
    rw [integral_congr_ae hμ_ae, integral_equiDirMeasure 3 (by omega)]; push_cast
    rw [Finset.sum_congr rfl fun i hi ↦ congrArg ((1 / 3 : ℝ) * ·) (Finset.sum_congr rfl
      fun j hj ↦ congrArg ((1 / 3 : ℝ) * ·) (Finset.sum_congr rfl fun r hr ↦
        printedMilesIntegrand_idx (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
          (Finset.mem_range.mp hr)))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  change 4 * (3 : ℝ) ^ 2 * (Real.tan (Real.pi / (2 * (3 : ℝ)))) ^ 2 *
      (∫ p in Ico 0 Real.pi ×ˢ Ico 0 Real.pi ×ˢ Ico 0 Real.pi,
        printedMilesIntegrand p ∂(μ.prod (μ.prod μ))) ≠ triangleProb (equiDirMeasure 3)
  rw [hint_prod, show Real.pi / (2 * (3 : ℝ)) = Real.pi / 6 by ring, Real.tan_pi_div_six,
    triangleProb_equiDir_three]
  intro heq; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'] at heq
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-! ### Erratum 7: Four-direction distribution `G_4(p, q, r)` (`Triangles_Final.tex:368-372`) -/

/-- Four-direction distribution
`G_4(p, q, r) = p δ_0 + q δ_{π/4} + r δ_{π/2} + (1 - p - q - r) δ_{3π/4}` on `[0, π)`
(`Triangles_Final.tex:367`). -/
@[expose] def fourDirMeasure (p q r : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac (Real.pi / 4) +
    ENNReal.ofReal r • Measure.dirac (Real.pi / 2) +
    ENNReal.ofReal (1 - p - q - r) • Measure.dirac (3 * Real.pi / 4)

lemma fourDirMeasure_def (p q r : ℝ) :
    fourDirMeasure p q r =
      ENNReal.ofReal p • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac (Real.pi / 4) +
        ENNReal.ofReal r • Measure.dirac (Real.pi / 2) +
        ENNReal.ofReal (1 - p - q - r) • Measure.dirac (3 * Real.pi / 4) := rfl

@[simp]
lemma fourDirMeasure_apply (p q r : ℝ) (s : Set ℝ) :
    fourDirMeasure p q r s =
      ENNReal.ofReal p * Measure.dirac 0 s + ENNReal.ofReal q * Measure.dirac (Real.pi / 4) s +
        ENNReal.ofReal r * Measure.dirac (Real.pi / 2) s +
        ENNReal.ofReal (1 - p - q - r) * Measure.dirac (3 * Real.pi / 4) s := by
  simp [fourDirMeasure_def, add_apply, smul_apply, smul_eq_mul]

instance instIsFiniteMeasureFourDirMeasure (p q r : ℝ) :
    IsFiniteMeasure (fourDirMeasure p q r) := by
  refine ⟨?_⟩
  rw [fourDirMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply,
    mul_one]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩,
        ENNReal.ofReal_lt_top⟩,
      ENNReal.ofReal_lt_top⟩

/-- `fourDirMeasure p q r` is a probability measure when `0 < p`, `0 < q`, `0 < r`, and
`p + q + r < 1`. -/
theorem isProbabilityMeasure_fourDirMeasure {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpqr : p + q + r < 1) : IsProbabilityMeasure (fourDirMeasure p q r) := by
  refine ⟨?_⟩; rw [fourDirMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add hp.le hq.le, ← ENNReal.ofReal_add (by linarith) hr.le,
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    show p + q + r + (1 - p - q - r) = 1 by ring, ENNReal.ofReal_one]

/-- `fourDirMeasure p q r` is a non-degenerate directional distribution on `[0, π)` when
`0 < p`, `0 < q`, `0 < r`, and `p + q + r < 1`. -/
theorem nonDegenerate_fourDirMeasure {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpqr : p + q + r < 1) : NonDegenerateDirectionalMeasure (fourDirMeasure p q r) where
  isProbability := isProbabilityMeasure_fourDirMeasure hp hq hr hpqr
  support_Ico := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [fourDirMeasure_apply]; simp only [Measure.dirac_apply' _ measurableSet_Ico.compl]
    rw [indicator_of_notMem (by simp [hpi]),
      indicator_of_notMem (by simp; constructor <;> linarith),
      indicator_of_notMem (by simp; constructor <;> linarith),
      indicator_of_notMem (by simp; constructor <;> linarith)]; simp
  atom_lt_one θ _ := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [fourDirMeasure_apply]; simp only [Measure.dirac_apply' _ (measurableSet_singleton θ),
      mem_singleton_iff, indicator_apply, Pi.one_apply]
    split_ifs <;> try linarith
    all_goals simp [show p < 1 by linarith, show q < 1 by linarith, show r < 1 by linarith,
      show 1 - p - q - r < 1 by linarith]

/-- At equal weights `(1 / 4, 1 / 4, 1 / 4)`, `fourDirMeasure` coincides with `equiDirMeasure 4`. -/
theorem fourDirMeasure_one_fourth_eq_equiDir :
    fourDirMeasure (1 / 4) (1 / 4) (1 / 4) = equiDirMeasure 4 := by
  rw [fourDirMeasure_def, equiDirMeasure_def,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, zero_div, one_mul,
    show 1 - (1 / 4 : ℝ) - 1 / 4 - 1 / 4 = 1 / 4 by norm_num,
    show (2 : ℝ) * Real.pi / 4 = Real.pi / 2 by ring, smul_add, add_assoc]

/-- Exact triangle probability at equal weights:
`triangleProb (fourDirMeasure (1 / 4) (1 / 4) (1 / 4)) = 4 * (5 * √2 - 7)`. -/
theorem triangleProb_fourDir_one_fourth :
    triangleProb (fourDirMeasure (1 / 4) (1 / 4) (1 / 4)) = 4 * (5 * Real.sqrt 2 - 7) := by
  have hfeq : triangleProb (fourDirMeasure (1 / 4) (1 / 4) (1 / 4)) =
      triangleProb (equiDirMeasure 4) := by
    congr 1
    exact fourDirMeasure_one_fourth_eq_equiDir
  rw [hfeq, triangleProb_equiDir_four]

/-- Printed four-direction triangle probability formula from `Triangles_Final.tex:369-371`. -/
@[expose] def printedFourDirFormula (p q r : ℝ) : ℝ :=
  (2 * p /
    (Real.sqrt 2 * p + 2 * q + Real.sqrt 2 * r - Real.sqrt 2 * p ^ 2 - 2 * q ^ 2 -
      Real.sqrt 2 * r ^ 2 - 2 * p * q + (2 - 2 * Real.sqrt 2) * p * r - 2 * q * r)) *
    ((3 * q * r) / (2 + p * (-2 + Real.sqrt 2) - q + r * (-2 + Real.sqrt 2)) +
      (3 * Real.sqrt 2 * q * (1 - p - q - r)) /
        (2 + (-2 + Real.sqrt 2) * p + r * (-2 + 2 * Real.sqrt 2)) +
      (2 * r * Real.sqrt 2 * (1 - p - q - r)) /
        (Real.sqrt 2 + p * (2 - Real.sqrt 2) + Real.sqrt 2 * q + r * (2 - Real.sqrt 2)))

lemma printedFourDirFormula_def (p q r : ℝ) :
    printedFourDirFormula p q r =
      (2 * p /
        (Real.sqrt 2 * p + 2 * q + Real.sqrt 2 * r - Real.sqrt 2 * p ^ 2 - 2 * q ^ 2 -
          Real.sqrt 2 * r ^ 2 - 2 * p * q + (2 - 2 * Real.sqrt 2) * p * r - 2 * q * r)) *
        ((3 * q * r) / (2 + p * (-2 + Real.sqrt 2) - q + r * (-2 + Real.sqrt 2)) +
          (3 * Real.sqrt 2 * q * (1 - p - q - r)) /
            (2 + (-2 + Real.sqrt 2) * p + r * (-2 + 2 * Real.sqrt 2)) +
          (2 * r * Real.sqrt 2 * (1 - p - q - r)) /
            (Real.sqrt 2 + p * (2 - Real.sqrt 2) + Real.sqrt 2 * q + r * (2 - Real.sqrt 2))) := rfl

private lemma integrable_dirac_smul (c x : ℝ) (f : ℝ → ℝ) :
    Integrable f (ENNReal.ofReal c • Measure.dirac x) := by
  have : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac x) := ⟨by simp [ENNReal.ofReal_lt_top]⟩
  exact (integrable_const (f x)).congr (Filter.EventuallyEq.symm (ae_iff.mpr
    (measure_mono_null (t := ({x} : Set ℝ)ᶜ) (fun _ hθ hx ↦ hθ (congrArg f hx)) (by simp))))

private lemma integrable_four_dirac (a b c d x₁ x₂ x₃ x₄ : ℝ) (g : ℝ → ℝ) :
    Integrable g (ENNReal.ofReal a • Measure.dirac x₁ + ENNReal.ofReal b • Measure.dirac x₂ +
      ENNReal.ofReal c • Measure.dirac x₃ + ENNReal.ofReal d • Measure.dirac x₄) :=
  (((integrable_dirac_smul a x₁ g).add_measure (integrable_dirac_smul b x₂ g)).add_measure
    (integrable_dirac_smul c x₃ g)).add_measure (integrable_dirac_smul d x₄ g)

private lemma integral_four_dirac_sum {a b c d x₁ x₂ x₃ x₄ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (g : ℝ → ℝ) :
    (∫ θ, g θ ∂(ENNReal.ofReal a • Measure.dirac x₁ + ENNReal.ofReal b • Measure.dirac x₂ +
        ENNReal.ofReal c • Measure.dirac x₃ + ENNReal.ofReal d • Measure.dirac x₄)) =
      a * g x₁ + b * g x₂ + c * g x₃ + d * g x₄ := by
  have h1 := integrable_dirac_smul a x₁ g; have h2 := integrable_dirac_smul b x₂ g
  have h3 := integrable_dirac_smul c x₃ g; have h4 := integrable_dirac_smul d x₄ g
  rw [integral_add_measure ((h1.add_measure h2).add_measure h3) h4,
    integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hd]

private lemma setIntegral_fourDirMeasure {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpqr : p + q + r ≤ 1) {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ θ in s, f θ ∂(fourDirMeasure p q r)) = p * s.indicator f 0 +
      q * s.indicator f (Real.pi / 4) + r * s.indicator f (Real.pi / 2) +
      (1 - p - q - r) * s.indicator f (3 * Real.pi / 4) := by
  rw [← integral_indicator hs, fourDirMeasure_def, integral_four_dirac_sum hp hq hr (by linarith)]

private lemma ind_Ioo_pi4 (a b c : ℤ) {x : ℝ} (hx : x = (c : ℝ) * Real.pi / 4) (f : ℝ → ℝ) :
    (Ioo ((a : ℝ) * Real.pi / 4) ((b : ℝ) * Real.pi / 4)).indicator f x =
      if a < c ∧ c < b then f x else 0 := by
  have hiff : x ∈ Ioo ((a : ℝ) * Real.pi / 4) ((b : ℝ) * Real.pi / 4) ↔ a < c ∧ c < b := by
    rw [hx]; simp only [mem_Ioo, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4),
      mul_lt_mul_iff_left₀ Real.pi_pos, Int.cast_lt]
  split_ifs with h <;> simp [hiff, h]

private lemma setIntegral_periodicFourDirMeasure_Ioo {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hpqr : p + q + r ≤ 1) (a b : ℤ) {x y : ℝ}
    (hx : x = (a : ℝ) * Real.pi / 4) (hy : y = (b : ℝ) * Real.pi / 4) (f : ℝ → ℝ) :
    (∫ θ in Ioo x y, f θ ∂(periodicDirectionalMeasure (fourDirMeasure p q r))) =
      p * (if a < 0 ∧ 0 < b then f 0 else 0) + q * (if a < 1 ∧ 1 < b then f (Real.pi / 4) else 0) +
        r * (if a < 2 ∧ 2 < b then f (Real.pi / 2) else 0) +
        (1 - p - q - r) * (if a < 3 ∧ 3 < b then f (3 * Real.pi / 4) else 0) +
        p * (if a < -4 ∧ -4 < b then f (-Real.pi) else 0) +
        q * (if a < -3 ∧ -3 < b then f (-(3 * Real.pi / 4)) else 0) +
        r * (if a < -2 ∧ -2 < b then f (-(Real.pi / 2)) else 0) +
        (1 - p - q - r) * (if a < -1 ∧ -1 < b then f (-(Real.pi / 4)) else 0) := by
  subst hx hy; have hpi : 0 < Real.pi := Real.pi_pos
  have hr_dir : ∀ z ∈ Ico (0 : ℝ) Real.pi,
      (Measure.dirac z).restrict (Ico 0 Real.pi) = Measure.dirac z := fun z hz ↦ by
    ext t ht; rw [Measure.restrict_apply ht, Measure.dirac_apply' _ (ht.inter measurableSet_Ico),
      Measure.dirac_apply' _ ht]; by_cases hzt : z ∈ t <;> simp [hzt, hz]
  have hm : Measurable (fun θ : ℝ ↦ θ - Real.pi) := measurable_id.sub measurable_const
  have hm_dir : ∀ z : ℝ, (Measure.dirac z).map (fun θ ↦ θ - Real.pi) =
      Measure.dirac (z - Real.pi) := fun z ↦ by
    ext t ht; rw [Measure.map_apply hm ht, Measure.dirac_apply' _ (hm ht),
      Measure.dirac_apply' _ ht]; by_cases hzt : z - Real.pi ∈ t <;> simp [hzt]
  have hrest : (fourDirMeasure p q r).restrict (Ico 0 Real.pi) = fourDirMeasure p q r := by
    simp only [fourDirMeasure_def, Measure.restrict_add, Measure.restrict_smul]
    rw [hr_dir _ ⟨le_rfl, hpi⟩, hr_dir _ ⟨by linarith, by linarith⟩,
      hr_dir _ ⟨by linarith, by linarith⟩, hr_dir _ ⟨by linarith, by linarith⟩]
  have hmap : (fourDirMeasure p q r).map (fun θ ↦ θ - Real.pi) =
      ENNReal.ofReal p • Measure.dirac (-Real.pi) +
        ENNReal.ofReal q • Measure.dirac (-(3 * Real.pi / 4)) +
        ENNReal.ofReal r • Measure.dirac (-(Real.pi / 2)) +
        ENNReal.ofReal (1 - p - q - r) • Measure.dirac (-(Real.pi / 4)) := by
    simp only [fourDirMeasure_def, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
      hm_dir, show (0 : ℝ) - Real.pi = -Real.pi by ring,
      show Real.pi / 4 - Real.pi = -(3 * Real.pi / 4) by ring,
      show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring,
      show 3 * Real.pi / 4 - Real.pi = -(Real.pi / 4) by ring]
  rw [← integral_indicator measurableSet_Ioo, periodicDirectionalMeasure_def, hrest,
    integral_add_measure (by rw [fourDirMeasure_def]; exact integrable_four_dirac _ _ _ _ _ _ _ _ _)
      (by rw [hmap]; exact integrable_four_dirac _ _ _ _ _ _ _ _ _),
    integral_indicator measurableSet_Ioo,
    setIntegral_fourDirMeasure hp hq hr hpqr measurableSet_Ioo f, hmap,
    integral_four_dirac_sum hp hq hr (by linarith),
    ind_Ioo_pi4 a b 0 (by ring), ind_Ioo_pi4 a b 1 (by ring), ind_Ioo_pi4 a b 2 (by ring),
    ind_Ioo_pi4 a b 3 (by ring), ind_Ioo_pi4 a b (-4) (by push_cast; ring),
    ind_Ioo_pi4 a b (-3) (by push_cast; ring), ind_Ioo_pi4 a b (-2) (by push_cast; ring),
    ind_Ioo_pi4 a b (-1) (by push_cast; ring)]; ring

private lemma sin_three_pi_div_four : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]

private lemma fourDir_leaf_lb {lam a b den : ℝ} (hden : 0 < den)
    (hlam : 20 / 3 < lam) (hnd : 3 * den < 10 * (a * b)) : (2 : ℝ) < lam * a * b / den := by
  rw [mul_assoc, lt_div_iff₀ hden]; have hpos : 0 < a * b := by { nlinarith }; nlinarith

/-- Counterexample refuting the printed four-direction formula `printedFourDirFormula`
(`Triangles_Final.tex:369-371`) at `(p, q, r) = (1 / 8, 1 / 4, 1 / 4)`. -/
theorem printedFourDirFormula_ne :
    printedFourDirFormula (1 / 8) (1 / 4) (1 / 4) ≠
      triangleProb (fourDirMeasure (1 / 8) (1 / 4) (1 / 4)) := by
  let μ := fourDirMeasure (1 / 8) (1 / 4) (1 / 4)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlo : (141 / 100 : ℝ) < Real.sqrt 2 := by nlinarith only [hsq2, hsqrt2_pos]
  have hhi : Real.sqrt 2 < 142 / 100 := by nlinarith only [hsq2, hsqrt2_pos]
  have hprinted_lt : printedFourDirFormula (1 / 8) (1 / 4) (1 / 4) < 19 / 90 := by
    have hpf : printedFourDirFormula (1 / 8) (1 / 4) (1 / 4) =
        ((1 / 4 : ℝ) / ((16 + 15 * Real.sqrt 2) / 64)) * ((3 / 16) / (1 + 3 * Real.sqrt 2 / 8) +
          (9 * Real.sqrt 2 / 32) / (5 / 4 + 5 * Real.sqrt 2 / 8) +
          (3 * Real.sqrt 2 / 16) / (3 / 4 + 7 * Real.sqrt 2 / 8)) := by
      rw [printedFourDirFormula_def]; ring
    have hpre : (1 / 4 : ℝ) / ((16 + 15 * Real.sqrt 2) / 64) < 4 / 9 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hlo]
    have ht1 : (3 / 16 : ℝ) / (1 + 3 * Real.sqrt 2 / 8) < 1 / 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hlo]
    have ht2 : (9 * Real.sqrt 2 / 32) / (5 / 4 + 5 * Real.sqrt 2 / 8) < 1 / 5 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hhi]
    have ht3 : (3 * Real.sqrt 2 / 16) / (3 / 4 + 7 * Real.sqrt 2 / 8) < 3 / 20 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hhi]
    rw [hpf]; nlinarith only [hpre, ht1, ht2, ht3,
      show 0 ≤ (1 / 4 : ℝ) / ((16 + 15 * Real.sqrt 2) / 64) by positivity,
      show 0 ≤ (3 / 16 : ℝ) / (1 + 3 * Real.sqrt 2 / 8) + (9 * Real.sqrt 2 / 32) /
        (5 / 4 + 5 * Real.sqrt 2 / 8) + (3 * Real.sqrt 2 / 16) / (3 / 4 + 7 * Real.sqrt 2 / 8) by
        positivity]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmem0 : (0 : ℝ) ∈ Ico 0 Real.pi := ⟨le_rfl, hpi⟩
  have hmem1 : Real.pi / 4 ∈ Ico 0 Real.pi := ⟨by linarith, by linarith⟩
  have hmem2 : Real.pi / 2 ∈ Ico 0 Real.pi := ⟨by linarith, by linarith⟩
  have hmem3 : 3 * Real.pi / 4 ∈ Ico 0 Real.pi := ⟨by linarith, by linarith⟩
  have hsi : ∀ f : ℝ → ℝ, (∫ θ in Ico 0 Real.pi, f θ ∂μ) = (1 / 8 : ℝ) * f 0 +
      (1 / 4) * f (Real.pi / 4) + (1 / 4) * f (Real.pi / 2) + (3 / 8) * f (3 * Real.pi / 4) :=
    fun f ↦ by
      rw [setIntegral_fourDirMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        measurableSet_Ico, indicator_of_mem hmem0, indicator_of_mem hmem1,
        indicator_of_mem hmem2, indicator_of_mem hmem3]; norm_num
  have hdi_ex : ∀ θ : ℝ, directionalIntensity μ θ = (1 / 8 : ℝ) * |Real.sin θ| +
      (1 / 4) * |Real.sin (θ - Real.pi / 4)| + (1 / 4) * |Real.sin (θ - Real.pi / 2)| +
      (3 / 8) * |Real.sin (θ - 3 * Real.pi / 4)| := fun θ ↦ by
    rw [directionalIntensity_def, hsi, sub_zero]
  have hlam0 : directionalIntensity μ 0 = (4 + 5 * Real.sqrt 2) / 16 := by
    rw [hdi_ex, Real.sin_zero, abs_zero, zero_sub, zero_sub, zero_sub, Real.sin_neg, Real.sin_neg,
      Real.sin_neg, abs_neg, abs_neg, abs_neg, Real.sin_pi_div_four, Real.sin_pi_div_two,
      sin_three_pi_div_four, abs_one, abs_of_nonneg (by positivity)]; ring
  have hlam1 : directionalIntensity μ (Real.pi / 4) = (6 + 3 * Real.sqrt 2) / 16 := by
    rw [hdi_ex, sub_self, Real.sin_zero, abs_zero,
      show Real.pi / 4 - Real.pi / 2 = -(Real.pi / 4) by ring,
      show Real.pi / 4 - 3 * Real.pi / 4 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_neg,
      abs_neg, abs_neg, Real.sin_pi_div_four, Real.sin_pi_div_two, abs_one,
      abs_of_nonneg (by positivity)]; ring
  have hlam2 : directionalIntensity μ (Real.pi / 2) = (2 + 5 * Real.sqrt 2) / 16 := by
    rw [hdi_ex, sub_self, Real.sin_zero, abs_zero,
      show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring,
      show Real.pi / 2 - 3 * Real.pi / 4 = -(Real.pi / 4) by ring, Real.sin_neg, abs_neg,
      Real.sin_pi_div_four, Real.sin_pi_div_two, abs_one, abs_of_nonneg (by positivity)]; ring
  have hlam3 : directionalIntensity μ (3 * Real.pi / 4) = (4 + 3 * Real.sqrt 2) / 16 := by
    rw [hdi_ex, sub_self, Real.sin_zero, abs_zero,
      show 3 * Real.pi / 4 - Real.pi / 4 = Real.pi / 2 by ring,
      show 3 * Real.pi / 4 - Real.pi / 2 = Real.pi / 4 by ring, sin_three_pi_div_four,
      Real.sin_pi_div_four, Real.sin_pi_div_two, abs_one, abs_of_nonneg (by positivity)]; ring
  have hjlam : jointIntersectionIntensity μ = (16 + 15 * Real.sqrt 2) / 64 := by
    rw [jointIntersectionIntensity_def, hsi, hlam0, hlam1, hlam2, hlam3]; ring
  have htrue_gt : (19 / 90 : ℝ) < triangleProb μ := by
    let F : ℝ → ℝ → ℝ → ℝ := fun ϕ₀ ϕ₁ ϕ₂ ↦ if ϕ₀ < ϕ₁ then
      (4 / jointIntersectionIntensity μ) * Real.sin (ϕ₁ - ϕ₀) * Real.sin (ϕ₁ - ϕ₂) /
        unitTriangleWeightedPerimeter μ ϕ₀ ϕ₁ ϕ₂ else 0
    rw [triangleProb_eq_integral
        (nonDegenerate_fourDirMeasure (p := 1 / 8) (q := 1 / 4) (r := 1 / 4)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      triangleProbIntegral_def]
    change (19 / 90 : ℝ) < ∫ ϕ₀ in Ico 0 Real.pi, ∫ ϕ₁ in Ico 0 Real.pi,
      ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀, F ϕ₀ ϕ₁ ϕ₂ ∂(periodicDirectionalMeasure μ) ∂μ ∂μ
    rw [hsi]; simp_rw [hsi]; dsimp only [μ]
    have hzero : ∀ ϕ₀ ϕ₁ : ℝ, ϕ₁ ≤ ϕ₀ → (∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀, F ϕ₀ ϕ₁ ϕ₂
        ∂(periodicDirectionalMeasure (fourDirMeasure (1 / 8) (1 / 4) (1 / 4)))) = 0 :=
      fun _ _ hle ↦ integral_eq_zero_of_ae (Filter.Eventually.of_forall fun _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hle))
    have hper := setIntegral_periodicFourDirMeasure_Ioo (p := 1 / 8) (q := 1 / 4) (r := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [hzero 0 0 le_rfl, hzero (Real.pi / 4) 0 (by linarith), hzero (Real.pi / 4) _ le_rfl,
      hzero (Real.pi / 2) 0 (by linarith), hzero (Real.pi / 2) (Real.pi / 4) (by linarith),
      hzero (Real.pi / 2) _ le_rfl, hzero (3 * Real.pi / 4) 0 (by linarith),
      hzero (3 * Real.pi / 4) (Real.pi / 4) (by linarith),
      hzero (3 * Real.pi / 4) (Real.pi / 2) (by linarith), hzero (3 * Real.pi / 4) _ le_rfl,
      hper (-3) 0 (by push_cast; ring) (by simp), hper (-2) 0 (by push_cast; ring) (by simp),
      hper (-1) 0 (by push_cast; ring) (by simp), hper (-2) 1 (by push_cast; ring) (by simp),
      hper (-1) 1 (by push_cast; ring) (by simp),
      hper (-1) 2 (by push_cast; ring) (by push_cast; ring)]
    norm_num; dsimp only [F]; simp only [unitTriangleWeightedPerimeter_def]
    have hlt : (0 : ℝ) < Real.pi / 4 ∧ (0 : ℝ) < Real.pi / 2 ∧ Real.pi / 4 < Real.pi / 2 ∧
        Real.pi / 4 < 3 * Real.pi / 4 ∧ Real.pi / 2 < 3 * Real.pi / 4 :=
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    simp only [hlt.1, hlt.2.1, hlt.2.2.1, hlt.2.2.2.1, hlt.2.2.2.2, ↓reduceIte,
      sub_zero, zero_sub, sub_neg_eq_add]
    have hle : ∀ θ : ℝ, directionalIntensity μ (edgeAngle₃ θ) = directionalIntensity μ θ :=
      fun θ ↦ by rw [edgeAngle₃_def, ← directionalIntensity_add_pi, sub_add_cancel]
    have hlm : ∀ θ : ℝ, directionalIntensity μ (-θ) = directionalIntensity μ (Real.pi - θ) :=
      fun θ ↦ by rw [← directionalIntensity_add_pi]; congr 1; ring
    have hs2_1 : sideLength₂ 1 (Real.pi / 4) (-(Real.pi / 4)) = 1 := by
      rw [sideLength₂_def, Real.sin_neg, Real.sin_pi_div_four]; field_simp [hsqrt2_pos.ne']
    have hs3_1 : sideLength₃ 1 (Real.pi / 4) (-(Real.pi / 4)) = Real.sqrt 2 := by
      rw [sideLength₃_def, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sin_neg, Real.cos_neg,
        Real.sin_pi_div_four, Real.cos_pi_div_four]; field_simp [hsqrt2_pos.ne']; ring
    have hs2_2 : sideLength₂ 1 (Real.pi / 4) (-(Real.pi / 2)) = Real.sqrt 2 / 2 := by
      rw [sideLength₂_def, Real.sin_neg, Real.sin_pi_div_four, Real.sin_pi_div_two]; ring
    have hs3_2 : sideLength₃ 1 (Real.pi / 4) (-(Real.pi / 2)) = Real.sqrt 2 / 2 := by
      rw [sideLength₃_def, Real.cos_pi_div_four, Real.cos_neg, Real.cos_pi_div_two]; ring
    have hs2_3 : sideLength₂ 1 (Real.pi / 2) (-(Real.pi / 4)) = Real.sqrt 2 := by
      rw [sideLength₂_def, Real.sin_neg, Real.sin_pi_div_two, Real.sin_pi_div_four]
      field_simp [hsqrt2_pos.ne']; linarith
    have hs3_3 : sideLength₃ 1 (Real.pi / 2) (-(Real.pi / 4)) = 1 := by
      rw [sideLength₃_def, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_neg, Real.cos_neg,
        Real.sin_pi_div_four, Real.cos_pi_div_four]; field_simp [hsqrt2_pos.ne']; ring
    simp only [hle, hlm, show Real.pi - Real.pi / 4 = 3 * Real.pi / 4 by ring,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
      show -(Real.pi / 4) - Real.pi / 4 = -(Real.pi / 2) by ring,
      show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring,
      show 3 * Real.pi / 4 - Real.pi / 4 = Real.pi / 2 by ring,
      show 3 * Real.pi / 4 - Real.pi / 2 = Real.pi / 4 by ring,
      show Real.pi / 4 - Real.pi / 2 = -(Real.pi / 4) by ring,
      show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring,
      show Real.pi / 4 + Real.pi / 2 = 3 * Real.pi / 4 by ring,
      show Real.pi / 2 + Real.pi / 4 = 3 * Real.pi / 4 by ring,
      hjlam, hlam0, hlam1, hlam2, hlam3, hs2_1, hs3_1, hs2_2, hs3_2, hs2_3, hs3_3,
      Real.sin_pi_div_four, Real.sin_pi_div_two, sin_three_pi_div_four]
    have hfac : (20 / 3 : ℝ) < 4 / ((16 + 15 * Real.sqrt 2) / 64) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith only [hhi]
    refine lt_trans (by norm_num : (19 / 90 : ℝ) <
        (1 / 8) * ((1 / 4) * ((1 / 4) * 2 + (3 / 8) * 2) + (1 / 4) * ((3 / 8) * 2)) +
        (1 / 4) * ((1 / 4) * ((1 / 8) * 2 + (3 / 8) * 2) + (3 / 8) * ((1 / 8) * 2)) +
        (1 / 4) * ((3 / 8) * ((1 / 8) * 2 + (1 / 4) * 2))) ?_
    repeat' first | apply add_lt_add | (apply mul_lt_mul_of_pos_left; swap; norm_num)
    all_goals exact fourDir_leaf_lb (by positivity) hfac (by nlinarith only [hsq2, hlo, hhi])
  linarith only [hprinted_lt, htrue_gt]

end Papers.arxiv_2209_14121
