module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Koebe's theorem for trinomials with fold symmetry", arXiv:2206.01697v1,
   https://arxiv.org/abs/2206.01697. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01697.BoundaryAnalysis

import Mathlib.Topology.Order.IntermediateValue

/-!
# Curve $\Gamma_3^+$ Analysis and Main Koebe Theorem for Fold-Symmetric Trinomials

Completes Section 3.5.3 (curve `Γ₃⁺` across all four regimes `T = 1`, `T = 2`, `T ∈ {3, 4, 5, 6}`,
and `T ≥ 7`) and proves Section 4 Theorem 4.1: for every `1 ≤ T`, the Koebe
radius of the family `foldSchlichtTrinomialSet T` of normalized real `T`-fold symmetric schlicht
trinomials `z + a z^(1 + T) + b z^(1 + 2T)` is `4 cos²(π(1 + T) / (2 + 3T))`, attained at the
extremal trinomial `B^{(T)}(z) = z + a₀ z^(1 + T) + b₀ z^(1 + 2T)` in the main direction
`e^{iπ/T}`, uniquely among `a ≥ 0` and up to the axial reflection `a ↦ -a` (rotation by `e^{iπ/T}`)
across all real coefficients, formalized under standard Lean axioms.

## Main declarations

* `existsUnique_specialDirThreshold`, `specialDirThreshold`: unique threshold `t̃ ∈ (t*, π / 2)` on
  `Γ₃⁺` where `μ(A(t̃), B(t̃)) = 1`.
* `boundaryDistSq_ge_koebeRadius_sq_on_gamma3Plus`: exact lower bound and uniqueness along `Γ₃⁺`
  (Section 3.5.3).
* `boundaryDistSq_ge_koebeRadius_sq`, `boundaryDistSq_eq_koebeRadius_sq_iff`: global minimum of
  `Φ(a, b, φ)` on `univalenceDomain T × [0, π / T]`.
* `extremalTrinomial_mem_foldSchlichtTrinomialSet`, `koebeRadius_foldTrinomial_ge`,
  `koebeRadius_extremalTrinomial`, `familyKoebeRadius_foldSchlichtTrinomialSet`,
  `koebeRadius_foldTrinomial_eq_iff`, `koebeRadius_foldTrinomial_eq_iff_of_nonneg`: Koebe radius
  and extremizer uniqueness characterizations.
* `theorem_4_1_main`: Section 4 Theorem 4.1.
* `inf_norm_extremalTrinomial_closedBall_eq_zero`, `neg_extremalTrinomial_distinct_extremizer`,
  `extremalCoeffs_no_specialDirection`: compiling witnesses documenting statement discrepancies in
  Section 4.

## Source correspondence

Formalizes Sections 3.5.3 and 4 (Theorem 4.1) of
`koebe.tex`.

## Formalization Notes

* Section 4 Theorem 4.1 writes `\min_{z \in \bar{\mathbb{D}}} |F(z)|` instead of
  the unit circle `|z| = 1`; since `F(0) = 0`, the minimum over `\bar{\mathbb{D}}` is `0`
  (`inf_norm_extremalTrinomial_closedBall_eq_zero`).
* Abstract and Section 1 state that `B^{(T)}` is the unique extremizer, following Section 2's
  restriction to `a ≥ 0`; over all real `(a, b) ∈ U_T`, `(-a₀, b₀)` yields a second distinct
  extremizer obtained by rotating `B^{(T)}` by `e^{iπ/T}`
  (`neg_extremalTrinomial_distinct_extremizer`).
* Section 4's summary bullet states that `(a₀, b₀)` has a special direction `φ̂`, whereas by
  Appendix Lemma 5.4 `μ(a₀, b₀) > 1` so no special direction exists at `(a₀, b₀)`
  (`extremalCoeffs_no_specialDirection`).
-/

public section

open Filter Metric Set
open scoped Real Topology

namespace Papers.arxiv_2206_01697

/-! ### 1. Section 3.5.3: Special-Direction Threshold on `Γ₃⁺` -/

private lemma specialDirParam_curve_eq (α t : ℝ) :
    specialDirParam (curveACont α t) (curveBCont α t) =
      (if t = 0 then 4 * α / (3 - α) else
        (2 * Real.sin (2 * (1 - α) * t) - 2 * (1 - α) * Real.sin (2 * t)) /
          ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))) *
        (1 + if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else
          ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
            ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))) /
        (4 * if t = 0 then (4 * α / (3 - α) - α) / (2 - α) else
          ((1 + α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((1 + α) * t)) /
            ((3 - α) * Real.sin ((1 - α) * t) - (1 - α) * Real.sin ((3 - α) * t))) := by
  rw [specialDirParam_def, curveACont_def, curveBCont_def, curveA_def, curveB_def, curveU_def,
    curveV_def, curveW_def]

/-- Strict decrease of `t ↦ specialDirParam (curveACont (foldAlpha T) t)
(curveBCont (foldAlpha T) t)` on `[0, π / 2]`. -/
theorem specialDirParam_curve_strictAntiOn {T : ℕ} (hT : 1 ≤ T) :
    StrictAntiOn
      (fun t ↦ specialDirParam (curveACont (foldAlpha T) t) (curveBCont (foldAlpha T) t))
      (Set.Icc 0 (Real.pi / 2)) := by
  have hα : foldAlpha T ∈ Set.Ioo (0 : ℝ) 1 := ⟨foldAlpha_pos T, foldAlpha_lt_one hT⟩
  have hfn : (fun t ↦ specialDirParam (curveACont (foldAlpha T) t) (curveBCont (foldAlpha T) t)) =
      fun t ↦
        (if t = 0 then 4 * foldAlpha T / (3 - foldAlpha T) else
          (2 * Real.sin (2 * (1 - foldAlpha T) * t) - 2 * (1 - foldAlpha T) * Real.sin (2 * t)) /
            ((3 - foldAlpha T) * Real.sin ((1 - foldAlpha T) * t) -
              (1 - foldAlpha T) * Real.sin ((3 - foldAlpha T) * t))) *
          (1 + if t = 0 then (4 * foldAlpha T / (3 - foldAlpha T) - foldAlpha T) / (2 - foldAlpha T)
            else ((1 + foldAlpha T) * Real.sin ((1 - foldAlpha T) * t) -
                (1 - foldAlpha T) * Real.sin ((1 + foldAlpha T) * t)) /
              ((3 - foldAlpha T) * Real.sin ((1 - foldAlpha T) * t) -
                (1 - foldAlpha T) * Real.sin ((3 - foldAlpha T) * t))) /
          (4 * if t = 0 then (4 * foldAlpha T / (3 - foldAlpha T) - foldAlpha T) / (2 - foldAlpha T)
            else ((1 + foldAlpha T) * Real.sin ((1 - foldAlpha T) * t) -
                (1 - foldAlpha T) * Real.sin ((1 + foldAlpha T) * t)) /
              ((3 - foldAlpha T) * Real.sin ((1 - foldAlpha T) * t) -
                (1 - foldAlpha T) * Real.sin ((3 - foldAlpha T) * t))) := by
    ext t; exact specialDirParam_curve_eq (foldAlpha T) t
  rw [hfn]
  exact curveMu_strictAntiOn hα

/-- Positivity of `curveACont (foldAlpha T) t` and `curveBCont (foldAlpha T) t` on `[0, π / 2]`. -/
theorem curveACont_curveBCont_pos {T : ℕ} (hT : 1 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    0 < curveACont (foldAlpha T) t ∧ 0 < curveBCont (foldAlpha T) t := by
  have hα : foldAlpha T ∈ Set.Ioo (0 : ℝ) 1 := ⟨foldAlpha_pos T, foldAlpha_lt_one hT⟩
  rw [curveACont_eq_univalenceCurveA, curveBCont_eq_univalenceCurveB]
  exact ⟨univalenceCurveA_pos hα ht, univalenceCurveB_pos hα ht⟩

/-- At the critical parameter `t* = π / (3 - α)`, `specialDirParam (extremalCoeffA T)
(extremalCoeffB T) > 1`. -/
theorem specialDirParam_extremalCoeffs_gt_one {T : ℕ} (hT : 1 ≤ T) :
    1 < specialDirParam (extremalCoeffA T) (extremalCoeffB T) := by
  set α : ℝ := foldAlpha T
  have hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨foldAlpha_pos T, foldAlpha_le_half hT⟩
  rw [specialDirParam_def, extremalCoeffA_eq_alpha_sin_sq T, extremalCoeffB_eq_alpha_sin_sq T]
  exact (lemma_5_4_mu_tStar_gt_one hα).2

/-- Existence and uniqueness of the threshold `t̃ ∈ (π / (3 - α), π / 2)` on `Γ₃⁺` at which
`μ(A(t̃), B(t̃)) = 1`. -/
theorem existsUnique_specialDirThreshold {T : ℕ} (hT : 1 ≤ T) :
    ∃! tTilde : ℝ,
      tTilde ∈ Set.Ioo (Real.pi / (3 - foldAlpha T)) (Real.pi / 2) ∧
        specialDirParam (curveACont (foldAlpha T) tTilde)
          (curveBCont (foldAlpha T) tTilde) = 1 := by
  set α : ℝ := foldAlpha T
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨foldAlpha_pos T, foldAlpha_lt_one hT⟩
  have hα_le : α ≤ 1 / 2 := foldAlpha_le_half hT
  set tStar : ℝ := Real.pi / (3 - α)
  have htStar_pos : 0 < tStar := div_pos Real.pi_pos (by linarith)
  have htStar_lt : tStar < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  set μf : ℝ → ℝ := fun t ↦ specialDirParam (curveACont α t) (curveBCont α t)
  have hcontA : ContinuousOn (curveACont α) (Set.Icc 0 (Real.pi / 2)) := by
    have : curveACont α = univalenceCurveA α := funext (curveACont_eq_univalenceCurveA α)
    rw [this]; exact continuousOn_univalenceCurveA hα_Ioo
  have hcontB : ContinuousOn (curveBCont α) (Set.Icc 0 (Real.pi / 2)) := by
    have : curveBCont α = univalenceCurveB α := funext (curveBCont_eq_univalenceCurveB α)
    rw [this]; exact continuousOn_univalenceCurveB hα_Ioo
  have hcontμ : ContinuousOn μf (Set.Icc tStar (Real.pi / 2)) := by
    have hsub : Set.Icc tStar (Real.pi / 2) ⊆ Set.Icc 0 (Real.pi / 2) :=
      Set.Icc_subset_Icc htStar_pos.le le_rfl
    have hEq : Set.EqOn μf (fun t ↦ curveACont α t * (1 + curveBCont α t) / (4 * curveBCont α t))
        (Set.Icc tStar (Real.pi / 2)) := fun t _ ↦ specialDirParam_def _ _
    refine ContinuousOn.congr ?_ hEq
    exact ((hcontA.mono hsub).mul (continuousOn_const.add (hcontB.mono hsub))).div
      (continuousOn_const.mul (hcontB.mono hsub)) fun t ht ↦
        mul_ne_zero four_ne_zero (curveACont_curveBCont_pos hT (hsub ht)).2.ne'
  have hμ_tStar : 1 < μf tStar := by
    dsimp [μf, tStar]
    rw [curveACont_pi_div_three_sub hT, curveBCont_pi_div_three_sub hT]
    exact specialDirParam_extremalCoeffs_gt_one hT
  have hμ_pi2 : μf (Real.pi / 2) < 1 := by
    dsimp [μf]
    rw [← suffridgeCoeffA_eq_curveACont_pi_div_two hT,
      ← suffridgeCoeffB_eq_curveBCont_pi_div_two hT]
    exact (abs_lt.mp (specialDirParam_on_gamma1 hT (suffridgeCoeffs_mem_gamma1Set hT)).2).2
  obtain ⟨tTilde, htTilde_Icc, hμ_eq⟩ :=
    intermediate_value_Icc' htStar_lt.le hcontμ ⟨hμ_pi2.le, hμ_tStar.le⟩
  have htTilde_Ioo : tTilde ∈ Set.Ioo tStar (Real.pi / 2) :=
    ⟨lt_of_le_of_ne htTilde_Icc.1 fun h ↦ by rw [← h] at hμ_eq; linarith,
     lt_of_le_of_ne htTilde_Icc.2 fun h ↦ by rw [h] at hμ_eq; linarith⟩
  refine ⟨tTilde, ⟨htTilde_Ioo, hμ_eq⟩, ?_⟩
  rintro t' ⟨ht'_Ioo, hμ'⟩
  have hanti := specialDirParam_curve_strictAntiOn hT
  exact hanti.injOn ⟨htStar_pos.le.trans ht'_Ioo.1.le, ht'_Ioo.2.le⟩
    ⟨htStar_pos.le.trans htTilde_Ioo.1.le, htTilde_Ioo.2.le⟩ (hμ'.trans hμ_eq.symm)

/-- The unique threshold `t̃ ∈ (π / (3 - α), π / 2)` on `Γ₃⁺` with `μ(A(t̃), B(t̃)) = 1`
(totalized to `0` for `T = 0`). -/
noncomputable def specialDirThreshold (T : ℕ) : ℝ :=
  if hT : 1 ≤ T then (existsUnique_specialDirThreshold hT).choose else 0

/-- Membership `specialDirThreshold T ∈ (π / (3 - foldAlpha T), π / 2)` for `1 ≤ T`. -/
theorem specialDirThreshold_mem_Ioo {T : ℕ} (hT : 1 ≤ T) :
    specialDirThreshold T ∈ Set.Ioo (Real.pi / (3 - foldAlpha T)) (Real.pi / 2) := by
  simp only [specialDirThreshold, hT, ↓reduceDIte]
  exact (existsUnique_specialDirThreshold hT).choose_spec.1.1

/-- Characterization `μ(A(t̃), B(t̃)) = 1` at `t̃ = specialDirThreshold T` for `1 ≤ T`. -/
theorem specialDirParam_specialDirThreshold {T : ℕ} (hT : 1 ≤ T) :
    specialDirParam (curveACont (foldAlpha T) (specialDirThreshold T))
      (curveBCont (foldAlpha T) (specialDirThreshold T)) = 1 := by
  simp only [specialDirThreshold, hT, ↓reduceDIte]
  exact (existsUnique_specialDirThreshold hT).choose_spec.1.2

/-- On `[0, t̃]`, no special direction exists on `Γ₃⁺` (`μ(A(t), B(t)) ≥ 1`). -/
theorem one_le_specialDirParam_of_le_threshold {T : ℕ} (hT : 1 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (specialDirThreshold T)) :
    1 ≤ specialDirParam (curveACont (foldAlpha T) t) (curveBCont (foldAlpha T) t) := by
  have hmem := specialDirThreshold_mem_Ioo hT
  have htStar_pos : 0 < Real.pi / (3 - foldAlpha T) :=
    div_pos Real.pi_pos (by linarith [foldAlpha_le_half hT])
  rw [← specialDirParam_specialDirThreshold hT]
  exact (specialDirParam_curve_strictAntiOn hT).antitoneOn
    ⟨ht.1, ht.2.trans hmem.2.le⟩ ⟨htStar_pos.le.trans hmem.1.le, hmem.2.le⟩ ht.2

/-- On `(t̃, π / 2]`, `0 < μ(A(t), B(t)) < 1` so a unique special direction exists on `Γ₃⁺`. -/
theorem specialDirParam_mem_Ioo_of_gt_threshold {T : ℕ} (hT : 1 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Ioc (specialDirThreshold T) (Real.pi / 2)) :
    specialDirParam (curveACont (foldAlpha T) t) (curveBCont (foldAlpha T) t) ∈
      Set.Ioo (0 : ℝ) 1 := by
  have hmem := specialDirThreshold_mem_Ioo hT
  have htStar_pos : 0 < Real.pi / (3 - foldAlpha T) :=
    div_pos Real.pi_pos (by linarith [foldAlpha_le_half hT])
  have ht_Icc : t ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨htStar_pos.le.trans (hmem.1.le.trans ht.1.le), ht.2⟩
  obtain ⟨ha_pos, hb_pos⟩ := curveACont_curveBCont_pos hT ht_Icc
  refine ⟨?_, ?_⟩
  · rw [specialDirParam_def]; positivity
  · rw [← specialDirParam_specialDirThreshold hT]
    exact (specialDirParam_curve_strictAntiOn hT)
      ⟨htStar_pos.le.trans hmem.1.le, hmem.2.le⟩ ht_Icc ht.1

/-! ### 2. Section 3.5.3: Special-Direction Lower Bound on `(t̃, π / 2]` for All `T ≥ 1` -/

private lemma specialDirVal_at_threshold_gt_koebe {T : ℕ} (hT : 1 ≤ T) :
    trinomialKoebeRadius T ^ 2 <
      specialDirVal (curveACont (foldAlpha T) (specialDirThreshold T))
        (curveBCont (foldAlpha T) (specialDirThreshold T)) := by
  set α : ℝ := foldAlpha T
  set tTilde : ℝ := specialDirThreshold T
  have hmem := specialDirThreshold_mem_Ioo hT
  have htStar_pos : 0 < Real.pi / (3 - α) :=
    div_pos Real.pi_pos (by linarith [foldAlpha_le_half hT])
  have htTilde_Icc : tTilde ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨htStar_pos.le.trans hmem.1.le, hmem.2.le⟩
  have hb_pos := (curveACont_curveBCont_pos hT htTilde_Icc).2
  rw [specialDirVal_eq_mainDirDistSq_sub _ hb_pos.ne', specialDirParam_specialDirThreshold hT,
    sub_self, zero_pow two_ne_zero, mul_zero, sub_zero]
  have hpt_mem : (curveACont α tTilde, curveBCont α tTilde) ∈ univalenceDomain T :=
    gamma3PlusSet_subset_univalenceDomain hT
      (by rw [gamma3PlusSet_def]; exact ⟨tTilde, htTilde_Icc, rfl⟩)
  have hne : (curveACont α tTilde, curveBCont α tTilde) ≠ (extremalCoeffA T, extremalCoeffB T) := by
    intro hEq
    have hA_eq : curveACont α tTilde = curveACont α (Real.pi / (3 - α)) := by
      rw [curveACont_pi_div_three_sub hT]; exact congrArg Prod.fst hEq
    have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨foldAlpha_pos T, foldAlpha_lt_one hT⟩
    rw [curveACont_eq_univalenceCurveA, curveACont_eq_univalenceCurveA] at hA_eq
    have ht_eq := (strictMonoOn_univalenceCurveA hα_Ioo).injOn htTilde_Icc
      ⟨htStar_pos.le, hmem.1.le.trans hmem.2.le⟩ hA_eq
    exact hmem.1.ne' ht_eq
  exact (mainDirDistSq_ge_extremal hT hpt_mem).2 hne

private lemma specialDirVal_gt_koebeRadius_sq_T1 {t : ℝ}
    (ht : t ∈ Set.Ioc (specialDirThreshold 1) (Real.pi / 2)) :
    trinomialKoebeRadius 1 ^ 2 <
      specialDirVal (curveACont (foldAlpha 1) t) (curveBCont (foldAlpha 1) t) := by
  have hα_eq : foldAlpha 1 = 1 / 2 := by rw [foldAlpha_def]; norm_num
  have hmem := specialDirThreshold_mem_Ioo (T := 1) le_rfl
  have htStar_pos : 0 < Real.pi / (3 - foldAlpha 1) := by rw [hα_eq]; positivity
  have htTilde_Icc : specialDirThreshold 1 ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨htStar_pos.le.trans hmem.1.le, hmem.2.le⟩
  have ht_Icc : t ∈ Set.Icc 0 (Real.pi / 2) := ⟨htTilde_Icc.1.trans ht.1.le, ht.2⟩
  have hα_Ioo : foldAlpha 1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨foldAlpha_pos 1, foldAlpha_lt_one le_rfl⟩
  have hformula {s : ℝ} (hs : s ∈ Set.Icc 0 (Real.pi / 2)) :
      specialDirVal (curveACont (foldAlpha 1) s) (curveBCont (foldAlpha 1) s) =
        curveBCont (foldAlpha 1) s * (1 - curveBCont (foldAlpha 1) s) ^ 2 := by
    have hb_pos := (curveACont_curveBCont_pos (T := 1) le_rfl hs).2
    rw [specialDirVal_def]
    refine phiSpecial_eq_of_ellipse hb_pos.ne' ?_
    rw [hα_eq, curveACont_def, curveBCont_def, curveA_def, curveB_def, curveU_def, curveV_def,
      curveW_def]
    exact curveACont_sq_add_four_sub_half_sq_of_alpha_half hs
  have hB_lt : curveBCont (foldAlpha 1) (specialDirThreshold 1) < curveBCont (foldAlpha 1) t := by
    rw [curveBCont_eq_univalenceCurveB, curveBCont_eq_univalenceCurveB]
    exact (strictMonoOn_univalenceCurveB hα_Ioo) htTilde_Icc ht_Icc ht.1
  have hB_le : curveBCont (foldAlpha 1) t ≤ 1 / 3 := by
    have hpi2 : curveBCont (foldAlpha 1) (Real.pi / 2) = 1 / 3 := by
      rw [← suffridgeCoeffB_eq_curveBCont_pi_div_two (T := 1) le_rfl, suffridgeCoeffB_def, hα_eq]
      norm_num
    rw [← hpi2, curveBCont_eq_univalenceCurveB, curveBCont_eq_univalenceCurveB]
    exact (strictMonoOn_univalenceCurveB hα_Ioo).monotoneOn ht_Icc ⟨by positivity, le_rfl⟩ ht.2
  have hmono := strictMonoOn_mul_one_sub_sq
    ⟨(curveACont_curveBCont_pos (T := 1) le_rfl htTilde_Icc).2.le, hB_lt.le.trans hB_le⟩
    ⟨(curveACont_curveBCont_pos (T := 1) le_rfl ht_Icc).2.le, hB_le⟩ hB_lt
  rw [hformula ht_Icc]
  exact (specialDirVal_at_threshold_gt_koebe (T := 1) le_rfl).trans
    ((hformula htTilde_Icc).symm ▸ hmono)

private lemma specialDirVal_gt_koebeRadius_sq_T2 {t : ℝ}
    (ht : t ∈ Set.Ioc (specialDirThreshold 2) (Real.pi / 2)) :
    trinomialKoebeRadius 2 ^ 2 <
      specialDirVal (curveACont (foldAlpha 2) t) (curveBCont (foldAlpha 2) t) := by
  have hT : 1 ≤ 2 := by decide
  have hα_eq : foldAlpha 2 = 1 / 3 := by rw [foldAlpha_def]; norm_num
  have hmem := specialDirThreshold_mem_Ioo hT
  have htStar_pos : 0 < Real.pi / (3 - foldAlpha 2) := by rw [hα_eq]; positivity
  have htTilde_Icc : specialDirThreshold 2 ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨htStar_pos.le.trans hmem.1.le, hmem.2.le⟩
  have ht_Icc : t ∈ Set.Icc 0 (Real.pi / 2) := ⟨htTilde_Icc.1.trans ht.1.le, ht.2⟩
  have hα_Ioo : foldAlpha 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨foldAlpha_pos 2, foldAlpha_lt_one hT⟩
  have hformula {s : ℝ} (hs : s ∈ Set.Icc 0 (Real.pi / 2)) :
      specialDirVal (curveACont (foldAlpha 2) s) (curveBCont (foldAlpha 2) s) =
        (1 - curveBCont (foldAlpha 2) s) ^ 2 *
          (3 / 4 * curveBCont (foldAlpha 2) s +
            Real.sqrt (curveBCont (foldAlpha 2) s * (1 - curveBCont (foldAlpha 2) s))) := by
    obtain ⟨ha_pos, hb_pos⟩ := curveACont_curveBCont_pos hT hs
    rw [specialDirVal_def]
    refine phiSpecial_eq_of_alpha_third_curve ha_pos.le hb_pos ?_
    rw [hα_eq, curveACont_def, curveBCont_def, curveA_def, curveB_def, curveU_def, curveV_def,
      curveW_def]
    exact curveACont_add_curveBCont_sq_of_alpha_third hs
  have hB_lt : curveBCont (foldAlpha 2) (specialDirThreshold 2) < curveBCont (foldAlpha 2) t := by
    rw [curveBCont_eq_univalenceCurveB, curveBCont_eq_univalenceCurveB]
    exact (strictMonoOn_univalenceCurveB hα_Ioo) htTilde_Icc ht_Icc ht.1
  have hB_le : curveBCont (foldAlpha 2) t ≤ 1 / 5 := by
    have hpi2 : curveBCont (foldAlpha 2) (Real.pi / 2) = 1 / 5 := by
      rw [← suffridgeCoeffB_eq_curveBCont_pi_div_two hT, suffridgeCoeffB_def, hα_eq]
      norm_num
    rw [← hpi2, curveBCont_eq_univalenceCurveB, curveBCont_eq_univalenceCurveB]
    exact (strictMonoOn_univalenceCurveB hα_Ioo).monotoneOn ht_Icc ⟨by positivity, le_rfl⟩ ht.2
  have hmono := strictMonoOn_alpha_third_phiSpecial
    ⟨(curveACont_curveBCont_pos hT htTilde_Icc).2.le, hB_lt.le.trans hB_le⟩
    ⟨(curveACont_curveBCont_pos hT ht_Icc).2.le, hB_le⟩ hB_lt
  rw [hformula ht_Icc]
  exact (specialDirVal_at_threshold_gt_koebe hT).trans ((hformula htTilde_Icc).symm ▸ hmono)

private lemma specialDirVal_gt_koebeRadius_sq_T_ge_7 {T : ℕ} (hT7 : 7 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Ioc (specialDirThreshold T) (Real.pi / 2)) :
    trinomialKoebeRadius T ^ 2 <
      specialDirVal (curveACont (foldAlpha T) t) (curveBCont (foldAlpha T) t) := by
  have hT : 1 ≤ T := by omega
  set α : ℝ := foldAlpha T
  have hα_pos : 0 < α := foldAlpha_pos T
  have hα_le8 : α ≤ 1 / 8 := by
    dsimp [α]; rw [foldAlpha_def]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 8 ≤ 1 + T))
  have hα_Ioc : α ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hα_pos, hα_le8.trans (by norm_num)⟩
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_le8.trans_lt (by norm_num)⟩
  have hmem := specialDirThreshold_mem_Ioo hT
  have htStar_pos : 0 < Real.pi / (3 - α) := div_pos Real.pi_pos (by linarith [hα_le8])
  have ht_Icc : t ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨htStar_pos.le.trans (hmem.1.le.trans ht.1.le), ht.2⟩
  set a : ℝ := curveACont α t
  set b : ℝ := curveBCont α t
  obtain ⟨ha_pos, hb_pos⟩ := curveACont_curveBCont_pos hT ht_Icc
  have hμ_lt1 : specialDirParam a b < 1 := (specialDirParam_mem_Ioo_of_gt_threshold hT ht).2
  set aMax : ℝ := 2 / (2 - α) * Real.sin (Real.pi * α / 2)
  have ha_le_aMax : a ≤ aMax := by
    have hpi2 : curveACont α (Real.pi / 2) = aMax := by
      rw [← suffridgeCoeffA_eq_curveACont_pi_div_two hT, suffridgeCoeffA_def]
    rw [← hpi2]; dsimp [a]
    rw [curveACont_eq_univalenceCurveA, curveACont_eq_univalenceCurveA]
    exact (strictMonoOn_univalenceCurveA hα_Ioo).monotoneOn ht_Icc ⟨by positivity, le_rfl⟩ ht.2
  have haMax_le2 : aMax ≤ 2 := by
    have h2α : 0 < 2 - α := by linarith [hα_le8]
    have hsin : Real.sin (Real.pi * α / 2) ≤ 1 := Real.sin_le_one _
    have hle : 2 / (2 - α) * Real.sin (Real.pi * α / 2) ≤ 2 / (2 - α) := by
      simpa using mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ 2 / (2 - α))
    have hle2 : 2 / (2 - α) ≤ 2 / (15 / 8) :=
      div_le_div_of_nonneg_left zero_le_two (by norm_num) (by linarith [hα_le8])
    linarith
  have ha_le_2sqrt2 : a ≤ 2 * Real.sqrt 2 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith [ha_le_aMax, haMax_le2]
  have h4ma : 0 < 4 - a := by linarith [ha_le_aMax, haMax_le2]
  have h4mMax : 0 < 4 - aMax := by linarith [haMax_le2]
  have hb_ge : a / (4 - a) ≤ b := by
    rw [specialDirParam_def, div_lt_one (by positivity)] at hμ_lt1
    rw [div_le_iff₀ h4ma]; linarith
  have h2sqrt : 2 * Real.sqrt 2 * b ≤ a := by
    dsimp [a, b]
    rw [curveACont_def, curveBCont_def, curveA_def, curveB_def, curveU_def, curveV_def, curveW_def]
    exact two_sqrt_two_mul_curveBCont_le_curveACont hα_Ioc ht_Icc
  have hb_mem : b ∈ Set.Ioc 0 (a / (2 * Real.sqrt 2)) :=
    ⟨hb_pos, (le_div_iff₀' (by positivity)).mpr h2sqrt⟩
  have hstep1 : specialDirVal a (a / (4 - a)) ≤ specialDirVal a b := by
    rw [specialDirVal_def, specialDirVal_def]
    exact (phiSpecial_strictMonoOn_b ha_le_2sqrt2).monotoneOn
      ⟨div_pos ha_pos h4ma, hb_ge.trans hb_mem.2⟩ hb_mem hb_ge
  have hval_a : specialDirVal a (a / (4 - a)) = ((2 - a) ^ 2 / (4 - a)) ^ 2 := by
    rw [specialDirVal_def]; field_simp [ha_pos.ne', h4ma.ne']; ring
  have hquad_decr : (2 - aMax) ^ 2 / (4 - aMax) ≤ (2 - a) ^ 2 / (4 - a) := by
    rw [div_le_div_iff₀ h4mMax h4ma]
    have hdiff : (2 - a) ^ 2 * (4 - aMax) - (2 - aMax) ^ 2 * (4 - a) =
        (aMax - a) * ((2 - a) * (2 - aMax) + 2 * ((2 - a) + (2 - aMax))) := by ring
    have h1 : 0 ≤ 2 - aMax := by linarith
    have h2 : 0 ≤ 2 - a := by linarith
    have h3 : 0 ≤ aMax - a := by linarith
    nlinarith [mul_nonneg h3 (by nlinarith : 0 ≤ (2 - a) * (2 - aMax) + 2 * ((2 - a) + (2 - aMax)))]
  have hstep2 : ((2 - aMax) ^ 2 / (4 - aMax)) ^ 2 ≤ ((2 - a) ^ 2 / (4 - a)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (sq_nonneg _) h4mMax.le) hquad_decr 2
  have hrew : (2 - aMax) ^ 2 / (4 - aMax) =
      2 * (2 - α - Real.sin (Real.pi * α / 2)) ^ 2 /
        ((2 - α) * (4 - 2 * α - Real.sin (Real.pi * α / 2))) := by
    dsimp [aMax]
    have h2α : 2 - α ≠ 0 := by linarith [hα_le8]
    have h42α : 4 - 2 * α - Real.sin (Real.pi * α / 2) ≠ 0 := by
      have := Real.sin_le_one (Real.pi * α / 2); linarith [hα_le8]
    have hnum : 2 - 2 / (2 - α) * Real.sin (Real.pi * α / 2) =
        2 * (2 - α - Real.sin (Real.pi * α / 2)) / (2 - α) := by field_simp [h2α]
    have hden : 4 - 2 / (2 - α) * Real.sin (Real.pi * α / 2) =
        2 * (4 - 2 * α - Real.sin (Real.pi * α / 2)) / (2 - α) := by field_simp [h2α]; ring
    rw [hnum, hden]; field_simp [h2α, h42α]
  rw [trinomialKoebeRadius_eq_alpha]
  have hL6 := lemma_5_6_large_T_bound_halfArg_sq (α := α) ⟨hα_pos, hα_le8⟩
  rw [← hrew] at hL6
  exact hL6.trans_le (hstep2.trans (hval_a ▸ hstep1))

/-- Special-direction lower bound on the upper arc `(t̃, π / 2]` of `Γ₃⁺` for every `1 ≤ T`:
`trinomialKoebeRadius T ^ 2 < specialDirVal (curveACont (foldAlpha T) t)
(curveBCont (foldAlpha T) t)`. -/
theorem specialDirVal_gt_koebeRadius_sq_of_gt_threshold {T : ℕ} (hT : 1 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Ioc (specialDirThreshold T) (Real.pi / 2)) :
    trinomialKoebeRadius T ^ 2 <
      specialDirVal (curveACont (foldAlpha T) t) (curveBCont (foldAlpha T) t) := by
  by_cases h1 : T = 1
  · subst h1; exact specialDirVal_gt_koebeRadius_sq_T1 ht
  · by_cases h2 : T = 2
    · subst h2; exact specialDirVal_gt_koebeRadius_sq_T2 ht
    · by_cases h7 : 7 ≤ T
      · exact specialDirVal_gt_koebeRadius_sq_T_ge_7 h7 ht
      · have hα_mem : foldAlpha T ∈ ({1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ) := by
          have hT_cases : T = 3 ∨ T = 4 ∨ T = 5 ∨ T = 6 := by omega
          rcases hT_cases with rfl | rfl | rfl | rfl <;>
            simp [foldAlpha_def] <;> norm_num
        have hmem := specialDirThreshold_mem_Ioo hT
        have ht_Ioc : t ∈ Set.Ioc (Real.pi / (3 - foldAlpha T)) (Real.pi / 2) :=
          ⟨hmem.1.trans ht.1, ht.2⟩
        have ht_ne : t ≠ 0 :=
          ((div_pos Real.pi_pos (by linarith [foldAlpha_le_half hT])).trans ht_Ioc.1).ne'
        have hμ_le : specialDirParam (curveACont (foldAlpha T) t) (curveBCont (foldAlpha T) t) ≤ 1
            := (specialDirParam_mem_Ioo_of_gt_threshold hT ht).2.le
        rw [specialDirParam_def, curveACont_def, curveBCont_def, curveA_def, curveB_def,
          curveU_def, curveV_def, curveW_def] at hμ_le
        simp only [ht_ne, ↓reduceIte] at hμ_le
        rw [trinomialKoebeRadius_eq_alpha, specialDirVal_def, curveACont_def, curveBCont_def,
          curveA_def, curveB_def, curveU_def, curveV_def, curveW_def]
        simp only [ht_ne, ↓reduceIte]
        exact section_3_5_3_finite_cases hα_mem ht_Ioc hμ_le

/-- Complete Curve `Γ₃⁺` lower bound and uniqueness: for every `(a, b) ∈ Γ₃⁺` and
`φ ∈ [0, π / T]`, `trinomialKoebeRadius T ^ 2 ≤ boundaryDistSq T a b φ`, with strict inequality
unless `(a, b) = (extremalCoeffA T, extremalCoeffB T)` and `φ = π / T`. -/
theorem boundaryDistSq_ge_koebeRadius_sq_on_gamma3Plus {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ gamma3PlusSet T) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / (T : ℝ))) :
    trinomialKoebeRadius T ^ 2 ≤ boundaryDistSq T a b φ ∧
      (((a, b) ≠ (extremalCoeffA T, extremalCoeffB T) ∨ φ ≠ Real.pi / (T : ℝ)) →
        trinomialKoebeRadius T ^ 2 < boundaryDistSq T a b φ) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hmemU := gamma3PlusSet_subset_univalenceDomain hT hab
  rw [gamma3PlusSet_def] at hab
  rcases hab with ⟨t, ht, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  set α : ℝ := foldAlpha T
  obtain ⟨ha_pos, hb_pos⟩ := curveACont_curveBCont_pos hT ht
  rcases le_or_gt t (specialDirThreshold T) with hle | hgt
  · have hμ := one_le_specialDirParam_of_le_threshold hT ⟨ht.1, hle⟩
    have hH_le : mainDirDistSq (curveACont α t) (curveBCont α t) ≤
        boundaryDistSq T (curveACont α t) (curveBCont α t) φ :=
      mainDirDistSq_le_boundaryDistSq_of_one_le_specialDirParam T _ hb_pos hμ φ
    have hmain := mainDirDistSq_ge_extremal hT hmemU
    refine ⟨hmain.1.trans hH_le, fun hne ↦ ?_⟩
    rcases hne with hpt_ne | hφ_ne
    · exact (hmain.2 hpt_ne).trans_le hH_le
    · by_cases hpt_eq : (curveACont α t, curveBCont α t) = (extremalCoeffA T, extremalCoeffB T)
      · rcases Prod.mk.inj hpt_eq with ⟨ha_eq, hb_eq⟩
        have hb0_pos : 0 < extremalCoeffB T := hb_eq ▸ hb_pos
        rw [ha_eq, hb_eq]
        have hμ_gt : 1 < specialDirParam (extremalCoeffA T) (extremalCoeffB T) :=
          specialDirParam_extremalCoeffs_gt_one hT
        rw [boundaryDistSq_eq_mainDirDistSq_add T (extremalCoeffA T) hb0_pos.ne' φ,
          mainDirDistSq_extremalCoeffs]
        rw [specialDirParam_def] at hμ_gt
        have hφ_lt : φ < Real.pi / (T : ℝ) := lt_of_le_of_ne hφ.2 hφ_ne
        have harg_lt : (T : ℝ) * φ / 2 < Real.pi / 2 := by
          have : (T : ℝ) * φ < Real.pi := by
            rw [← mul_div_cancel₀ Real.pi hT_pos.ne']
            exact mul_lt_mul_of_pos_left hφ_lt hT_pos
          linarith
        have harg_nn : 0 ≤ (T : ℝ) * φ / 2 :=
          div_nonneg (mul_nonneg hT_pos.le hφ.1) zero_le_two
        have hcos_pos : 0 < Real.cos ((T : ℝ) * φ / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩
        have hsin_le : Real.sin ((T : ℝ) * φ / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
        have hterm_pos : 0 < 16 * extremalCoeffB T * Real.cos ((T : ℝ) * φ / 2) ^ 2 *
            (extremalCoeffA T * (1 + extremalCoeffB T) / (4 * extremalCoeffB T) -
              Real.sin ((T : ℝ) * φ / 2) ^ 2) :=
          mul_pos (mul_pos (by positivity) (sq_pos_of_pos hcos_pos)) (by linarith)
        linarith
      · exact (hmain.2 hpt_eq).trans_le hH_le
  · have hlt := (specialDirVal_gt_koebeRadius_sq_of_gt_threshold hT ⟨hgt, ht.2⟩).trans_le
      (specialDirVal_le_boundaryDistSq T _ hb_pos φ)
    exact ⟨hlt.le, fun _ ↦ hlt⟩

/-! ### 3. Section 4: Global Minimum, Koebe Radius, and Theorem 4.1 -/

/-- Global lower bound on `univalenceDomain T × ℝ`: for every `(a, b) ∈ univalenceDomain T` and
every `φ : ℝ`, `trinomialKoebeRadius T ^ 2 ≤ boundaryDistSq T a b φ`. -/
theorem boundaryDistSq_ge_koebeRadius_sq {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ univalenceDomain T) (φ : ℝ) :
    trinomialKoebeRadius T ^ 2 ≤ boundaryDistSq T a b φ := by
  obtain ⟨a', b', φ', hbd, hφ', hle⟩ := exists_boundary_curve_le_boundaryDistSq hT hab φ
  have hge : trinomialKoebeRadius T ^ 2 ≤ boundaryDistSq T a' b' φ' := by
    rcases hbd with h1 | h2 | h3
    · exact (boundaryDistSq_gt_koebeRadius_sq_on_gamma1 hT h1 φ').le
    · exact (boundaryDistSq_gt_koebeRadius_sq_on_gamma2Plus hT h2 φ').le
    · exact (boundaryDistSq_ge_koebeRadius_sq_on_gamma3Plus hT h3 hφ').1
  exact hge.trans hle

/-- Exact characterization of all global minimizers `(a, b, φ) ∈ univalenceDomain T × [0, π / T]`
of `boundaryDistSq T`: precisely `(a₀, b₀, π / T)` and its axial reflection `(-a₀, b₀, 0)`. -/
theorem boundaryDistSq_eq_koebeRadius_sq_iff {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ univalenceDomain T) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / (T : ℝ))) :
    boundaryDistSq T a b φ = trinomialKoebeRadius T ^ 2 ↔
      ((a, b) = (extremalCoeffA T, extremalCoeffB T) ∧ φ = Real.pi / (T : ℝ)) ∨
        ((a, b) = (-extremalCoeffA T, extremalCoeffB T) ∧ φ = 0) := by
  have hnonneg_case {x y ψ : ℝ} (hxy : (x, y) ∈ univalenceDomain T) (hx : 0 ≤ x)
      (hψ : ψ ∈ Set.Icc 0 (Real.pi / (T : ℝ)))
      (heq : boundaryDistSq T x y ψ = trinomialKoebeRadius T ^ 2) :
      (x, y) = (extremalCoeffA T, extremalCoeffB T) ∧ ψ = Real.pi / (T : ℝ) := by
    have hmin : IsMinOn (fun p : ℝ × ℝ ↦ boundaryDistSq T p.1 p.2 ψ)
        (univalenceDomain T) (x, y) := fun p hp ↦ by
      change boundaryDistSq T x y ψ ≤ boundaryDistSq T p.1 p.2 ψ
      rw [heq]; exact boundaryDistSq_ge_koebeRadius_sq hT hp ψ
    have hf := mem_frontier_of_isMinOn_boundaryDistSq hT ψ hxy hmin
    have hbd := mem_boundary_curves_of_mem_frontier_univalenceDomain hT hf
    rw [abs_of_nonneg hx] at hbd
    rcases hbd with h1 | h2 | h3
    · exact absurd heq (boundaryDistSq_gt_koebeRadius_sq_on_gamma1 hT h1 ψ).ne'
    · exact absurd heq (boundaryDistSq_gt_koebeRadius_sq_on_gamma2Plus hT h2 ψ).ne'
    · by_contra hnot
      push Not at hnot
      have hne : (x, y) ≠ (extremalCoeffA T, extremalCoeffB T) ∨ ψ ≠ Real.pi / (T : ℝ) := by
        by_cases h1 : (x, y) = (extremalCoeffA T, extremalCoeffB T)
        · exact Or.inr (hnot h1)
        · exact Or.inl h1
      exact ((boundaryDistSq_ge_koebeRadius_sq_on_gamma3Plus hT h3 hψ).2 hne).ne' heq
  constructor
  · intro heq
    rcases le_or_gt 0 a with ha | ha
    · exact Or.inl (hnonneg_case hab ha hφ heq)
    · have hneg_mem : (-a, b) ∈ univalenceDomain T :=
        (neg_fst_mem_univalenceDomain_iff hT a b).mpr hab
      have hψ_mem : Real.pi / (T : ℝ) - φ ∈ Set.Icc 0 (Real.pi / (T : ℝ)) :=
        ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
      have hneg_eq : boundaryDistSq T (-a) b (Real.pi / (T : ℝ) - φ) =
          trinomialKoebeRadius T ^ 2 := by
        rw [boundaryDistSq_neg_a hT a b]; exact heq
      obtain ⟨hpt, hψ⟩ := hnonneg_case hneg_mem (by linarith) hψ_mem hneg_eq
      rcases Prod.mk.inj hpt with ⟨ha_eq, hb_eq⟩
      exact Or.inr ⟨Prod.ext (by linarith) hb_eq, by linarith⟩
  · rintro (⟨hpt, rfl⟩ | ⟨hpt, rfl⟩)
    · rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
      rw [boundaryDistSq_pi_div hT, mainDirDistSq_extremalCoeffs]
    · rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
      rw [show (0 : ℝ) = Real.pi / (T : ℝ) - Real.pi / (T : ℝ) by ring,
        boundaryDistSq_neg_a hT, boundaryDistSq_pi_div hT, mainDirDistSq_extremalCoeffs]

/-- The extremal trinomial `extremalTrinomial T` belongs to `foldSchlichtTrinomialSet T`. -/
theorem extremalTrinomial_mem_foldSchlichtTrinomialSet {T : ℕ} (hT : 1 ≤ T) :
    extremalTrinomial T ∈ foldSchlichtTrinomialSet T := by
  rw [mem_foldSchlichtTrinomialSet_iff_exists_mem_univalenceDomain]
  exact ⟨(extremalCoeffA T, extremalCoeffB T), extremalCoeffs_mem_univalenceDomain hT,
    extremalTrinomial_def T⟩

/-- Every `T`-fold symmetric schlicht trinomial has Koebe radius at least `trinomialKoebeRadius T`.
-/
theorem koebeRadius_foldTrinomial_ge {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ univalenceDomain T) :
    trinomialKoebeRadius T ≤ Complex.koebeRadius (foldTrinomial T a b '' Metric.ball 0 1) :=
  le_koebeRadius_foldTrinomial_of_le_boundaryDistSq hT hab
    fun φ _ ↦ boundaryDistSq_ge_koebeRadius_sq hT hab φ

/-- Exact Koebe radius of the extremal trinomial `extremalTrinomial T`. -/
theorem koebeRadius_extremalTrinomial {T : ℕ} (hT : 1 ≤ T) :
    Complex.koebeRadius (extremalTrinomial T '' Metric.ball 0 1) = trinomialKoebeRadius T := by
  rw [extremalTrinomial_def]
  have hge := koebeRadius_foldTrinomial_ge hT (extremalCoeffs_mem_univalenceDomain hT)
  have hsq : Complex.koebeRadius
        (foldTrinomial T (extremalCoeffA T) (extremalCoeffB T) '' Metric.ball 0 1) ^ 2 ≤
      trinomialKoebeRadius T ^ 2 := by
    have h := koebeRadius_foldTrinomial_sq_le_boundaryDistSq
      (extremalCoeffs_mem_univalenceDomain hT) (Real.pi / (T : ℝ))
    rwa [boundaryDistSq_pi_div hT, mainDirDistSq_extremalCoeffs] at h
  have hle : Complex.koebeRadius
        (foldTrinomial T (extremalCoeffA T) (extremalCoeffB T) '' Metric.ball 0 1) ≤
      trinomialKoebeRadius T :=
    le_of_sq_le_sq hsq (trinomialKoebeRadius_pos hT).le
  exact le_antisymm hle hge

/-- Exact Koebe radius of the family `foldSchlichtTrinomialSet T` for every `1 ≤ T`:
`familyKoebeRadius (foldSchlichtTrinomialSet T) = 4 cos²(π(1 + T) / (2 + 3T))`. -/
theorem familyKoebeRadius_foldSchlichtTrinomialSet {T : ℕ} (hT : 1 ≤ T) :
    familyKoebeRadius (foldSchlichtTrinomialSet T) = trinomialKoebeRadius T := by
  refine le_antisymm ?_ ?_
  · rw [← koebeRadius_extremalTrinomial hT]
    exact familyKoebeRadius_le_of_mem (extremalTrinomial_mem_foldSchlichtTrinomialSet hT)
  · refine le_familyKoebeRadius_of_forall (foldSchlichtTrinomialSet_nonempty T) fun F hF ↦ ?_
    rw [mem_foldSchlichtTrinomialSet_iff_exists_mem_univalenceDomain] at hF
    rcases hF with ⟨⟨a, b⟩, hab, rfl⟩
    exact koebeRadius_foldTrinomial_ge hT hab

/-- Exact classification of all extremizers `(a, b) ∈ univalenceDomain T`: a trinomial achieves
the minimal Koebe radius `trinomialKoebeRadius T` iff `(a, b) = (a₀, b₀)` or `(a, b) = (-a₀, b₀)`.
-/
theorem koebeRadius_foldTrinomial_eq_iff {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ univalenceDomain T) :
    Complex.koebeRadius (foldTrinomial T a b '' Metric.ball 0 1) = trinomialKoebeRadius T ↔
      (a, b) = (extremalCoeffA T, extremalCoeffB T) ∨
        (a, b) = (-extremalCoeffA T, extremalCoeffB T) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  constructor
  · intro hrad
    have hcont : Continuous (fun φ : ℝ ↦ boundaryDistSq T a b φ) := by
      have : (fun φ : ℝ ↦ boundaryDistSq T a b φ) = fun φ : ℝ ↦
          1 + a ^ 2 + b ^ 2 + 2 * a * (1 + b) * Real.cos ((T : ℝ) * φ) +
            2 * b * Real.cos (2 * (T : ℝ) * φ) := by
        ext φ; exact boundaryDistSq_def T a b φ
      rw [this]; fun_prop
    obtain ⟨φ₀, hφ₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ Real.pi / (T : ℝ))) hcont.continuousOn
    have hge_sq : trinomialKoebeRadius T ^ 2 ≤ boundaryDistSq T a b φ₀ :=
      boundaryDistSq_ge_koebeRadius_sq hT hab φ₀
    have hle_sq : boundaryDistSq T a b φ₀ ≤ trinomialKoebeRadius T ^ 2 := by
      have hsq_nonneg : 0 ≤ Real.sqrt (boundaryDistSq T a b φ₀) := Real.sqrt_nonneg _
      have hle_rad : Real.sqrt (boundaryDistSq T a b φ₀) ≤ trinomialKoebeRadius T := by
        rw [← hrad]
        refine le_koebeRadius_foldTrinomial_of_le_boundaryDistSq hT hab fun φ hφ ↦ ?_
        rw [Real.sq_sqrt (boundaryDistSq_nonneg T a b φ₀)]
        exact hmin hφ
      have hsq := pow_le_pow_left₀ hsq_nonneg hle_rad 2
      rwa [Real.sq_sqrt (boundaryDistSq_nonneg T a b φ₀)] at hsq
    have heq := le_antisymm hle_sq hge_sq
    rcases (boundaryDistSq_eq_koebeRadius_sq_iff hT hab hφ₀).mp heq with ⟨hpt, _⟩ | ⟨hpt, _⟩
    · exact Or.inl hpt
    · exact Or.inr hpt
  · rintro (hpt | hpt)
    · rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
      simpa [extremalTrinomial_def] using koebeRadius_extremalTrinomial hT
    · rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
      have hge := koebeRadius_foldTrinomial_ge hT (neg_extremalCoeffs_mem_univalenceDomain hT)
      have hsq := koebeRadius_foldTrinomial_sq_le_boundaryDistSq
        (neg_extremalCoeffs_mem_univalenceDomain hT) 0
      rw [show (0 : ℝ) = Real.pi / (T : ℝ) - Real.pi / (T : ℝ) by ring,
        boundaryDistSq_neg_a hT, boundaryDistSq_pi_div hT, mainDirDistSq_extremalCoeffs] at hsq
      exact le_antisymm (le_of_sq_le_sq hsq (trinomialKoebeRadius_pos hT).le) hge

/-- Uniqueness of the extremizer among trinomials with `0 ≤ a`:
`(extremalCoeffA T, extremalCoeffB T)` is the unique point with `0 ≤ a` attaining
`trinomialKoebeRadius T`. -/
theorem koebeRadius_foldTrinomial_eq_iff_of_nonneg {T : ℕ} (hT : 1 ≤ T) {a b : ℝ}
    (hab : (a, b) ∈ univalenceDomain T) (ha : 0 ≤ a) :
    Complex.koebeRadius (foldTrinomial T a b '' Metric.ball 0 1) = trinomialKoebeRadius T ↔
      (a, b) = (extremalCoeffA T, extremalCoeffB T) := by
  rw [koebeRadius_foldTrinomial_eq_iff hT hab]
  constructor
  · rintro (h | h)
    · exact h
    · exfalso
      have ha0_pos : 0 < extremalCoeffA T := by
        rw [← curveACont_pi_div_three_sub hT]
        exact (curveACont_curveBCont_pos hT ⟨div_nonneg Real.pi_pos.le
          (by linarith [foldAlpha_le_half hT]), div_le_div_of_nonneg_left Real.pi_pos.le two_pos
            (by linarith [foldAlpha_le_half hT])⟩).1
      have hfst : a = -extremalCoeffA T := congrArg Prod.fst h
      linarith
  · exact Or.inl

/-- **Koebe Quarter Theorem for `T`-Fold Symmetric Trinomials:** for every `1 ≤ T`, the extremal
trinomial `B^{(T)}(z) = z + a₀ z^{1+T} + b₀ z^{1+2T}` belongs to `foldSchlichtTrinomialSet T`,
satisfies `‖F z‖ ≥ 4 cos²(π(1 + T) / (2 + 3T))` for every `F ∈ foldSchlichtTrinomialSet T` and
every `z ∈ Metric.sphere (0 : ℂ) 1` with equality at `F = B^{(T)}` and `z = e^{iπ/T}`, gives the
exact family Koebe radius `familyKoebeRadius (foldSchlichtTrinomialSet T) =`
`4 cos²(π(1 + T) / (2 + 3T))`, and achieves that radius uniquely up to the axial reflection
`a ↦ -a` (rotation by `e^{iπ/T}`). -/
theorem theorem_4_1_main {T : ℕ} (hT : 1 ≤ T) :
    extremalTrinomial T ∈ foldSchlichtTrinomialSet T ∧
      (∀ F ∈ foldSchlichtTrinomialSet T, ∀ z ∈ Metric.sphere (0 : ℂ) 1,
        trinomialKoebeRadius T ≤ ‖F z‖) ∧
      ‖extremalTrinomial T (Complex.exp (Real.pi * Complex.I / (T : ℂ)))‖ =
        trinomialKoebeRadius T ∧
      trinomialKoebeRadius T =
        4 * Real.cos (Real.pi * (1 + (T : ℝ)) / (2 + 3 * (T : ℝ))) ^ 2 ∧
      familyKoebeRadius (foldSchlichtTrinomialSet T) = trinomialKoebeRadius T ∧
      (∀ F ∈ foldSchlichtTrinomialSet T,
        Complex.koebeRadius (F '' Metric.ball 0 1) = trinomialKoebeRadius T ↔
          F = extremalTrinomial T ∨
            F = foldTrinomial T (-extremalCoeffA T) (extremalCoeffB T)) := by
  refine ⟨extremalTrinomial_mem_foldSchlichtTrinomialSet hT, ?_,
    norm_extremalTrinomial_exp_pi_div hT, trinomialKoebeRadius_def T,
    familyKoebeRadius_foldSchlichtTrinomialSet hT, ?_⟩
  · intro F hF z hz
    rw [mem_foldSchlichtTrinomialSet_iff_exists_mem_univalenceDomain] at hF
    rcases hF with ⟨⟨a, b⟩, hab, rfl⟩
    have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
    have hzeq : z = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
      simpa [hz1] using (Complex.norm_mul_exp_arg_mul_I z).symm
    have hsq : trinomialKoebeRadius T ^ 2 ≤ ‖foldTrinomial T a b z‖ ^ 2 := by
      rw [hzeq, ← boundaryDistSq_eq_norm_sq]
      exact boundaryDistSq_ge_koebeRadius_sq hT hab (Complex.arg z)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  · intro F hF
    rw [mem_foldSchlichtTrinomialSet_iff_exists_mem_univalenceDomain] at hF
    rcases hF with ⟨⟨a, b⟩, hab, rfl⟩
    rw [koebeRadius_foldTrinomial_eq_iff hT hab, extremalTrinomial_def]
    have hcoeff_inj : ∀ a₁ b₁ a₂ b₂ : ℝ,
        foldTrinomial T a₁ b₁ = foldTrinomial T a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
      intro a₁ b₁ a₂ b₂ heq
      have h1 := congrFun heq (1 : ℂ)
      have hm1 := congrFun heq (Complex.exp (Real.pi * Complex.I / (T : ℂ)))
      rw [foldTrinomial_apply, foldTrinomial_apply] at h1
      simp only [one_pow, mul_one] at h1
      rw [foldTrinomial_exp_pi_div_mul_I hT, foldTrinomial_exp_pi_div_mul_I hT] at hm1
      have hm1r : 1 - a₁ + b₁ = 1 - a₂ + b₂ :=
        Complex.ofReal_injective (mul_left_cancel₀ (Complex.exp_ne_zero _) hm1)
      have h1r := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at h1r
      exact ⟨by linarith, by linarith⟩
    constructor
    · rintro (h | h) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · obtain ⟨ha, hb⟩ := hcoeff_inj _ _ _ _ h; exact Or.inl (Prod.ext ha hb)
      · obtain ⟨ha, hb⟩ := hcoeff_inj _ _ _ _ h; exact Or.inr (Prod.ext ha hb)

/-! ### 4. Compiling Errata Witnesses for Section 4 -/

/-- Closed-disk counterexample witness: `0` lies in the closed unit disk
`Metric.closedBall (0 : ℂ) 1` and `‖extremalTrinomial T 0‖ = 0 < trinomialKoebeRadius T`, so the
positive Koebe minimum is over the unit circle `Metric.sphere 0 1`, not `Metric.closedBall 0 1`. -/
theorem inf_norm_extremalTrinomial_closedBall_eq_zero {T : ℕ} (hT : 1 ≤ T) :
    (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 ∧
      ‖extremalTrinomial T 0‖ = 0 ∧
      0 < trinomialKoebeRadius T := by
  refine ⟨Metric.mem_closedBall_self zero_le_one, ?_, trinomialKoebeRadius_pos hT⟩
  rw [extremalTrinomial_def, foldTrinomial_zero, norm_zero]

/-- Erratum witness for uniqueness over all real coefficients: `(-a₀, b₀)` defines a distinct
trinomial in `foldSchlichtTrinomialSet T` (obtained by rotating `B^{(T)}` by `e^{iπ/T}`) that
attains the exact same minimal Koebe radius `trinomialKoebeRadius T`. -/
theorem neg_extremalTrinomial_distinct_extremizer {T : ℕ} (hT : 1 ≤ T) :
    foldTrinomial T (-extremalCoeffA T) (extremalCoeffB T) ∈ foldSchlichtTrinomialSet T ∧
      foldTrinomial T (-extremalCoeffA T) (extremalCoeffB T) ≠ extremalTrinomial T ∧
      Complex.koebeRadius
        (foldTrinomial T (-extremalCoeffA T) (extremalCoeffB T) '' Metric.ball 0 1) =
          trinomialKoebeRadius T := by
  have hmem : foldTrinomial T (-extremalCoeffA T) (extremalCoeffB T) ∈
      foldSchlichtTrinomialSet T := by
    rw [mem_foldSchlichtTrinomialSet_iff_exists_mem_univalenceDomain]
    exact ⟨(-extremalCoeffA T, extremalCoeffB T), neg_extremalCoeffs_mem_univalenceDomain hT, rfl⟩
  have ha0_pos : 0 < extremalCoeffA T := by
    rw [← curveACont_pi_div_three_sub hT]
    exact (curveACont_curveBCont_pos hT ⟨div_nonneg Real.pi_pos.le
      (by linarith [foldAlpha_le_half hT]), div_le_div_of_nonneg_left Real.pi_pos.le two_pos
        (by linarith [foldAlpha_le_half hT])⟩).1
  have hne : foldTrinomial T (-extremalCoeffA T) (extremalCoeffB T) ≠ extremalTrinomial T := by
    intro heq
    have h1 := congrArg Complex.re (congrFun heq (1 : ℂ))
    rw [extremalTrinomial_def, foldTrinomial_apply, foldTrinomial_apply] at h1
    simp only [one_pow, mul_one, Complex.add_re, Complex.one_re, Complex.ofReal_re] at h1
    linarith
  have hrad := (koebeRadius_foldTrinomial_eq_iff hT
    (neg_extremalCoeffs_mem_univalenceDomain hT)).mpr (Or.inr rfl)
  exact ⟨hmem, hne, hrad⟩

/-- Since `μ(a₀, b₀) > 1`, the extremal pair `(extremalCoeffA T, extremalCoeffB T)` admits no
special direction and attains its boundary modulus minimum in the main direction `π / T`. -/
theorem extremalCoeffs_no_specialDirection {T : ℕ} (hT : 1 ≤ T) (φ : ℝ) :
    ¬ IsSpecialDirection T (extremalCoeffA T) (extremalCoeffB T) φ := by
  intro hsp
  have hb0_pos : 0 < extremalCoeffB T := by
    rw [← curveBCont_pi_div_three_sub hT]
    exact (curveACont_curveBCont_pos hT ⟨div_nonneg Real.pi_pos.le
      (by linarith [foldAlpha_le_half hT]), div_le_div_of_nonneg_left Real.pi_pos.le two_pos
        (by linarith [foldAlpha_le_half hT])⟩).2
  have hlt := (isSpecialDirection_iff.mp hsp).2.2
  rw [boundaryDistSq_pi_div hT] at hlt
  exact hlt.not_ge (mainDirDistSq_le_boundaryDistSq_of_one_le_specialDirParam T _ hb0_pos
    (specialDirParam_extremalCoeffs_gt_one hT).le φ)

end Papers.arxiv_2206_01697
