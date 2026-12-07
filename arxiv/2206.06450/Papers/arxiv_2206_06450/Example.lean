module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Hong, "On several properties of
   uniformly optimal search plans", arXiv:2206.06450 (v2), https://arxiv.org/abs/2206.06450.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2206_06450.Properties
public import Papers.arxiv_2206_06450.Setup

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# First-Quadrant Exponential Target Example

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
worked two-dimensional search model in Section 4 of Liang Hong (2022), *On several properties of
uniformly optimal search plans* (`arXiv:2206.06450v2`), together with explicit disproofs of two
closed-form typographical discrepancies in the source text:

1. **First-quadrant exponential target density**: `ex1PDF`, `ex1PDF_def`, `ex1PDF_apply_pos`,
   `ex1PDF_apply_of_not`, `ex1PDF_nonneg`, and `isTargetPDF_ex1`.
2. **Inverse marginal attractiveness and total effort**: `ex1_invMarginalAttractiveness_eq`,
   `ex1_totalEffort_eq`, `ex1_totalEffort_eq_zero_of_gt`, and `ex1_invTotalEffort_eq`.
3. **Uniformly optimal search plan**: `ex1_stoneSearchPlan_eq` and
   `ex1_stoneSearchPlan_isUniformlyOptimal`.
4. **Detection probability and asymptotic certainty**: `ex1_detectionProb_eq`,
   `ex1_detectionProb_tendsto_one`, and `ex1_detectionProb_paper_typo_ne`.
5. **Searched region measure, complement prior mass, and posterior density**:
   `ex1_searchedRegion_volume_eq`, `ex1_compl_prior_integral_eq`, `ex1_posteriorDenom_eq`,
   `ex1_posteriorDensity_eq`, `ex1_posteriorDensity_tendsto_zero`, and
   `ex1_posteriorDensity_paper_typo_ne`.
6. **Additional effort density and parameter specializations**: `ex1_additionalEffort_eq`,
   `ex1_fig1_T10`, `ex1_fig1_T50`, `ex1_fig2_T10`, `ex1_fig2_T50`, and
   `ex1_fig2_flattening_spreading`.

## Source correspondence

Read against `MOR2022-035_Rv1.tex` (Section 4, `\label{example1}`):

- **Target density**: `Papers.«arxiv-2206.06450».ex1PDF`,
  `Papers.«arxiv-2206.06450».isTargetPDF_ex1`.
- **Total effort and generalized inverse**:
  `Papers.«arxiv-2206.06450».ex1_invMarginalAttractiveness_eq`,
  `Papers.«arxiv-2206.06450».ex1_totalEffort_eq`,
  `Papers.«arxiv-2206.06450».ex1_totalEffort_eq_zero_of_gt`,
  `Papers.«arxiv-2206.06450».ex1_invTotalEffort_eq`.
- **Uniformly optimal search plan (`\label{eq:unif}`)**:
  `Papers.«arxiv-2206.06450».ex1_stoneSearchPlan_eq`,
  `Papers.«arxiv-2206.06450».ex1_stoneSearchPlan_isUniformlyOptimal`.
- **Detection probability**: `Papers.«arxiv-2206.06450».ex1_detectionProb_eq`,
  `Papers.«arxiv-2206.06450».ex1_detectionProb_tendsto_one`,
  `Papers.«arxiv-2206.06450».ex1_detectionProb_paper_typo_ne`.
- **Searched region and posterior target density**:
  `Papers.«arxiv-2206.06450».ex1_searchedRegion_volume_eq`,
  `Papers.«arxiv-2206.06450».ex1_compl_prior_integral_eq`,
  `Papers.«arxiv-2206.06450».ex1_posteriorDenom_eq`,
  `Papers.«arxiv-2206.06450».ex1_posteriorDensity_eq`,
  `Papers.«arxiv-2206.06450».ex1_posteriorDensity_tendsto_zero`,
  `Papers.«arxiv-2206.06450».ex1_posteriorDensity_paper_typo_ne`.
- **Additional effort density and plotted parameter cases (`W = 1`, `v = 5`, `T ∈ {10, 50}`)**:
  `Papers.«arxiv-2206.06450».ex1_additionalEffort_eq`,
  `Papers.«arxiv-2206.06450».ex1_fig1_T10`, `Papers.«arxiv-2206.06450».ex1_fig1_T50`,
  `Papers.«arxiv-2206.06450».ex1_fig2_T10`, `Papers.«arxiv-2206.06450».ex1_fig2_T50`,
  `Papers.«arxiv-2206.06450».ex1_fig2_flattening_spreading`.

## Formalization notes

- **Detection probability formula (Section 4)**: the final term in the displayed formula for
  `P[φ⋆(·, T)]` writes `-(1/2)(6WvT)^{2/3} e^{-(6WvT)^{2/3}}` in place of
  `-(1/2)(6WvT)^{2/3} e^{-(6WvT)^{1/3}}`. Formalized and disproved in
  `Papers.«arxiv-2206.06450».ex1_detectionProb_paper_typo_ne`.
- **Posterior target density outside the searched region (Section 4)**: for `x₁ + x₂ > (6WvT)^{1/3}`
  (with `x₁, x₂ > 0`), the unnormalized numerator `(1 - d(x, φ⋆(x, T))) π(x) = e^{-(x₁ + x₂)}` is
  divided by `Z_T = (1 + (6WvT)^{1/3} + (1/2)(6WvT)^{2/3}) e^{-(6WvT)^{1/3}}`, yielding
  `e^{-(x₁ + x₂ - (6WvT)^{1/3})}` rather than `e^{-(x₁ + x₂)}` in the numerator. Formalized and
  disproved in `Papers.«arxiv-2206.06450».ex1_posteriorDensity_paper_typo_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2206_06450

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Target probability density -/

section TargetPDF

/-- First-quadrant exponential target probability density `π(x₁, x₂) = exp(-(x₁ + x₂))` for
`x₁ > 0` and `x₂ > 0`, and `0` otherwise. -/
noncomputable def ex1PDF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < x 0 ∧ 0 < x 1 then Real.exp (-(x 0 + x 1)) else 0

/-- Definitional unfolding of `ex1PDF`. -/
theorem ex1PDF_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex1PDF x = if 0 < x 0 ∧ 0 < x 1 then Real.exp (-(x 0 + x 1)) else 0 :=
  rfl

/-- Evaluation of `ex1PDF` on the open first quadrant `0 < x 0 ∧ 0 < x 1`. -/
@[simp]
theorem ex1PDF_apply_pos {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) (hx1 : 0 < x 1) :
    ex1PDF x = Real.exp (-(x 0 + x 1)) := by
  rw [ex1PDF_def]
  exact ite_eq_left ⟨hx0, hx1⟩

/-- Evaluation of `ex1PDF` outside the open first quadrant. -/
@[simp]
theorem ex1PDF_apply_of_not {x : EuclideanSpace ℝ (Fin 2)} (hx : ¬ (0 < x 0 ∧ 0 < x 1)) :
    ex1PDF x = 0 := by
  rw [ex1PDF_def]
  exact ite_eq_right hx

/-- Pointwise nonnegativity of `ex1PDF`. -/
theorem ex1PDF_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ex1PDF x := by
  rw [ex1PDF_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem measurable_ex1PDF : Measurable ex1PDF := by
  have h0 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have h1 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1} :=
    (measurableSet_lt measurable_const h0).inter (measurableSet_lt measurable_const h1)
  exact Measurable.ite hset (h0.add h1).neg.exp measurable_const

/-- `ex1PDF` is a target probability density on `(Set.univ, volume)`. -/
theorem isTargetPDF_ex1 : Optimization.IsTargetPDF Set.univ volume ex1PDF := by
  refine Optimization.IsTargetPDF.of_measurable measurable_ex1PDF (fun x _ ↦ ex1PDF_nonneg x) ?_
  rw [setIntegral_univ]
  have hprod :
      (∫ x : EuclideanSpace ℝ (Fin 2), ex1PDF x) =
        ∫ p : ℝ × ℝ, (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator
          (fun q : ℝ × ℝ ↦ Real.exp (-q.1) * Real.exp (-q.2)) p := by
    rw [← volume_preserving_euclideanFin2Equiv.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [ex1PDF_def, euclideanFin2Equiv_apply, Set.indicator_apply, Set.mem_prod,
      Set.mem_Ioi]
    split_ifs
    · rw [← Real.exp_add]
      congr 1
      ring
    · rfl
  rw [hprod, integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
    Measure.volume_eq_prod,
    setIntegral_prod_mul (fun u : ℝ ↦ Real.exp (-u)) (fun v : ℝ ↦ Real.exp (-v))
      (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)),
    integral_exp_neg_Ioi_zero, mul_one]

end TargetPDF

/-! ### 2. Inverse marginal attractiveness and total effort -/

section TotalEffort

private theorem measurableSet_triangle (c : ℝ) :
    MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ c} := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have h3 : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ c} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  exact h1.inter (h2.inter h3)

private theorem integral_triangle_eq {g : ℝ × ℝ → ℝ} (hg : Continuous g) {c : ℝ} (hc : 0 ≤ c) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
        if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c then g (x 0, x 1) else 0) =
      ∫ u in (0 : ℝ)..c, ∫ v in (0 : ℝ)..(c - u), g (u, v) := by
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ c}
  have hT_meas : MeasurableSet T := measurableSet_triangle c
  have hequiv :
      (∫ x : EuclideanSpace ℝ (Fin 2),
          if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c then g (x 0, x 1) else 0) =
        ∫ p : ℝ × ℝ, T.indicator g p := by
    rw [← volume_preserving_euclideanFin2Equiv.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [euclideanFin2Equiv_apply, Set.indicator_apply, mem_ofPred_eq, T]
  have hT_sub : T ⊆ Set.Icc 0 c ×ˢ Set.Icc 0 c := by
    rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    exact ⟨⟨hu.le, by linarith⟩, ⟨hv.le, by linarith⟩⟩
  have hint_box : IntegrableOn g (Set.Icc 0 c ×ˢ Set.Icc 0 c) :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_ind : Integrable (T.indicator g) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hint_box.mono_set hT_sub).integrable_indicator hT_meas
  rw [hequiv, Measure.volume_eq_prod, integral_prod _ hint_ind]
  have hinner :
      (fun u : ℝ ↦ ∫ v : ℝ, T.indicator g (u, v)) =
        (Set.Ioc 0 c).indicator (fun u : ℝ ↦ ∫ v in (0 : ℝ)..(c - u), g (u, v)) := by
    ext u
    by_cases hu : u ∈ Set.Ioc 0 c
    · rw [Set.indicator_of_mem hu]
      have hslice : (fun v : ℝ ↦ T.indicator g (u, v)) =
          (Set.Ioc 0 (c - u)).indicator (fun v : ℝ ↦ g (u, v)) := by
        ext v
        simp only [Set.indicator_apply, mem_ofPred_eq, Set.mem_Ioc, T]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ⟨h1.2.1, by linarith [h1.2.2]⟩ h2
        · exact absurd ⟨hu.1, h2.1, by linarith [h2.2]⟩ h1
        · rfl
      rw [hslice, integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2)]
    · rw [Set.indicator_of_notMem hu]
      have hzero : ∀ v : ℝ, T.indicator g (u, v) = 0 := by
        intro v
        refine Set.indicator_of_notMem ?_ g
        rintro ⟨hu_pos, hv_pos, huv⟩
        exact hu ⟨hu_pos, by linarith⟩
      simp_rw [hzero, integral_zero]
  rw [hinner, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hc]

private theorem cube_rpow_one_third {y : ℝ} (hy : 0 ≤ y) :
    (y ^ (1 / 3 : ℝ)) ^ 3 = y := by
  calc
    (y ^ (1 / 3 : ℝ)) ^ 3 = (y ^ (1 / 3 : ℝ)) ^ ((3 : ℕ) : ℝ) :=
      (Real.rpow_natCast _ 3).symm
    _ = y ^ ((1 / 3 : ℝ) * 3) := (Real.rpow_mul hy (1 / 3) 3).symm
    _ = y ^ (1 : ℝ) := by norm_num
    _ = y := Real.rpow_one y

/-- Closed-form inverse marginal attractiveness for `ex1PDF` and unit-rate exponential detection
when `0 < lam`. -/
theorem ex1_invMarginalAttractiveness_eq (x : EuclideanSpace ℝ (Fin 2)) {lam : ℝ}
    (hlam : 0 < lam) :
    Optimization.invMarginalAttractiveness (Optimization.expDetectionDeriv 1) ex1PDF x lam =
      if 0 < x 0 ∧ 0 < x 1 ∧ lam ≤ Real.exp (-(x 0 + x 1)) then
        -Real.log lam - (x 0 + x 1)
      else 0 := by
  rw [Optimization.invMarginalAttractiveness_expDetection zero_lt_one (ex1PDF_nonneg x) hlam]
  by_cases hquad : 0 < x 0 ∧ 0 < x 1
  · rw [ex1PDF_apply_pos hquad.1 hquad.2, one_mul]
    have hiff : lam ≤ Real.exp (-(x 0 + x 1)) ↔
        0 < x 0 ∧ 0 < x 1 ∧ lam ≤ Real.exp (-(x 0 + x 1)) :=
      ⟨fun h ↦ ⟨hquad.1, hquad.2, h⟩, fun h ↦ h.2.2⟩
    simp_rw [← hiff]
    split_ifs
    · rw [Real.log_exp]
      ring
    · rfl
  · rw [ex1PDF_apply_of_not hquad, mul_zero]
    have hnot1 : ¬ lam ≤ (0 : ℝ) := not_le.mpr hlam
    have hnot2 : ¬ (0 < x 0 ∧ 0 < x 1 ∧ lam ≤ Real.exp (-(x 0 + x 1))) :=
      fun h ↦ hquad ⟨h.1, h.2.1⟩
    rw [ite_eq_right hnot1, ite_eq_right hnot2]

/-- Closed-form total effort `Q(lam)` for `ex1PDF` and unit-rate exponential detection when
`0 < lam ≤ 1`. -/
theorem ex1_totalEffort_eq {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ 1) :
    Optimization.totalEffort Set.univ volume (Optimization.expDetectionDeriv 1) ex1PDF lam =
      -(1 / 6) * (Real.log lam) ^ 3 := by
  let L : ℝ := -Real.log lam
  have hL_nn : 0 ≤ L := by
    dsimp [L]
    linarith [Real.log_nonpos hlam.le hle]
  have hpoint :
      ∀ x : EuclideanSpace ℝ (Fin 2),
        Optimization.invMarginalAttractiveness (Optimization.expDetectionDeriv 1) ex1PDF x lam =
          if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ L then L - (x 0 + x 1) else 0 := by
    intro x
    rw [ex1_invMarginalAttractiveness_eq x hlam]
    have hexp_iff : lam ≤ Real.exp (-(x 0 + x 1)) ↔ x 0 + x 1 ≤ L := by
      rw [← Real.log_le_log_iff hlam (Real.exp_pos _), Real.log_exp]
      dsimp [L]
      constructor <;> intro h <;> linarith
    simp_rw [hexp_iff]
    split_ifs <;> dsimp [L]
  rw [Optimization.totalEffort_def, setIntegral_univ]
  simp_rw [hpoint]
  have hcont : Continuous fun p : ℝ × ℝ ↦ L - (p.1 + p.2) := by fun_prop
  rw [integral_triangle_eq hcont hL_nn]
  have hinner :
      ∀ u : ℝ, (∫ v in (0 : ℝ)..(L - u), L - (u + v)) = (L - u) ^ 2 / 2 := by
    intro u
    have hderiv : ∀ v ∈ Set.uIcc 0 (L - u),
        HasDerivAt (fun t : ℝ ↦ (L - u) * t - t ^ 2 / 2) (L - (u + v)) v := by
      intro v _
      have hd1 : HasDerivAt (fun t : ℝ ↦ (L - u) * t) (L - u) v := by
        simpa using (hasDerivAt_id v).const_mul (L - u)
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * v) / 2) v := by
        simpa using (hasDerivAt_pow 2 v).div_const 2
      convert hd1.sub hd2 using 1
      ring
    have hint : IntervalIntegrable (fun v : ℝ ↦ L - (u + v)) volume 0 (L - u) :=
      (by fun_prop : Continuous fun v : ℝ ↦ L - (u + v)).intervalIntegrable 0 (L - u)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  simp_rw [hinner]
  have hderiv_outer : ∀ u ∈ Set.uIcc 0 L,
      HasDerivAt (fun t : ℝ ↦ -(L - t) ^ 3 / 6) ((L - u) ^ 2 / 2) u := by
    intro u _
    have hlin : HasDerivAt (fun t : ℝ ↦ L - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub L
    have hpow : HasDerivAt (fun t : ℝ ↦ (L - t) ^ 3) (3 * (L - u) ^ 2 * (-1)) u :=
      hlin.pow 3
    convert hpow.neg.div_const 6 using 1
    ring
  have hint_outer : IntervalIntegrable (fun u : ℝ ↦ (L - u) ^ 2 / 2) volume 0 L :=
    (by fun_prop : Continuous fun u : ℝ ↦ (L - u) ^ 2 / 2).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_outer hint_outer]
  dsimp [L]
  ring

/-- When `1 < lam`, the total effort `Q(lam)` for `ex1PDF` vanishes. -/
theorem ex1_totalEffort_eq_zero_of_gt {lam : ℝ} (hgt : 1 < lam) :
    Optimization.totalEffort Set.univ volume (Optimization.expDetectionDeriv 1) ex1PDF lam = 0 := by
  have hlam : 0 < lam := zero_lt_one.trans hgt
  rw [Optimization.totalEffort_def, setIntegral_univ]
  have hzero :
      ∀ x : EuclideanSpace ℝ (Fin 2),
        Optimization.invMarginalAttractiveness (Optimization.expDetectionDeriv 1) ex1PDF x lam =
          0 := by
    intro x
    rw [ex1_invMarginalAttractiveness_eq x hlam]
    refine ite_eq_right ?_
    rintro ⟨hx0, hx1, hle⟩
    have hexp_lt : Real.exp (-(x 0 + x 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  simp_rw [hzero, integral_zero]

/-- Closed-form generalized inverse `Q⁻¹(B)` for `ex1PDF` and unit-rate exponential detection
when `0 < B`. -/
theorem ex1_invTotalEffort_eq {B : ℝ} (hB : 0 < B) :
    Optimization.invTotalEffort Set.univ volume (Optimization.expDetectionDeriv 1) ex1PDF B =
      Real.exp (-((6 * B) ^ (1 / 3 : ℝ))) := by
  let c : ℝ := (6 * B) ^ (1 / 3 : ℝ)
  let lam : ℝ := Real.exp (-c)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hlam_le : lam ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc_nn)
  have hQ :
      Optimization.totalEffort Set.univ volume (Optimization.expDetectionDeriv 1) ex1PDF lam =
        B := by
    rw [ex1_totalEffort_eq hlam_pos hlam_le]
    dsimp [lam]
    rw [Real.log_exp]
    have hcube : c ^ 3 = 6 * B := cube_rpow_one_third (by positivity)
    calc
      -(1 / 6) * (-c) ^ 3 = (1 / 6) * c ^ 3 := by ring
      _ = (1 / 6) * (6 * B) := by rw [hcube]
      _ = B := by ring
  exact Optimization.invTotalEffort_eq_of_eq MeasurableSet.univ
    (Optimization.isRegularDetection_expDetection Set.univ zero_lt_one)
    isTargetPDF_ex1 hlam_pos hB hQ

end TotalEffort

/-! ### 3. Uniformly optimal search plan -/

section SearchPlan

/-- Closed-form Stone uniformly optimal search plan `φ⋆(x, T)` for `ex1PDF`, unit-rate exponential
detection, and linear effort budget `E(t) = W * v * t` at `T ≥ 0`. -/
theorem ex1_stoneSearchPlan_eq {W v T : ℝ} (hW : 0 < W) (hv : 0 < v) (hT : 0 ≤ T)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
        ex1PDF (fun t ↦ W * v * t) x T =
      if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ (6 * W * v * T) ^ (1 / 3 : ℝ) then
        (6 * W * v * T) ^ (1 / 3 : ℝ) - (x 0 + x 1)
      else 0 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · rw [Optimization.stoneSearchPlan_apply_nonpos (by simp)]
    have hzero : (6 * W * v * (0 : ℝ)) ^ (1 / 3 : ℝ) = 0 := by
      rw [mul_zero, Real.zero_rpow (by norm_num)]
    rw [hzero]
    refine (ite_eq_right ?_).symm
    rintro ⟨hx0, hx1, hle⟩
    linarith
  · have hET : 0 < W * v * T := by positivity
    have hmul : 6 * (W * v * T) = 6 * W * v * T := by ring
    rw [stoneTheorem21_formula hET, ex1_invTotalEffort_eq hET, hmul,
      ex1_invMarginalAttractiveness_eq x (Real.exp_pos _), Real.log_exp, neg_neg]
    simp only [Real.exp_le_exp, neg_le_neg_iff]

/-- Uniform optimality of the Stone search plan for `ex1PDF`, unit-rate exponential detection, and
linear effort budget `E(t) = W * v * t` when `0 < W` and `0 < v`. -/
theorem ex1_stoneSearchPlan_isUniformlyOptimal {W v : ℝ} (hW : 0 < W) (hv : 0 < v) :
    Optimization.IsUniformlyOptimal Set.univ volume (Optimization.expDetection 1)
      ex1PDF (fun t ↦ W * v * t)
      (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
        ex1PDF (fun t ↦ W * v * t)) := by
  refine stoneTheorem21_uniformlyOptimal MeasurableSet.univ
    (Optimization.isRegularDetection_expDetection Set.univ zero_lt_one) isTargetPDF_ex1 ?_ ?_
  · intro t₁ _ t₂ _ hle
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg hW.le hv.le)
  · intro t ht
    exact mul_nonneg (mul_nonneg hW.le hv.le) ht

end SearchPlan

/-! ### 4. Detection probability, asymptotic certainty, and closed-form discrepancy -/

section DetectionProbability

private theorem integral_triangle_exp_neg {c : ℝ} (hc : 0 ≤ c) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
        if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c then Real.exp (-(x 0 + x 1)) else 0) =
      1 - Real.exp (-c) - c * Real.exp (-c) := by
  have hcont : Continuous fun p : ℝ × ℝ ↦ Real.exp (-(p.1 + p.2)) := by fun_prop
  rw [integral_triangle_eq hcont hc]
  have hinner :
      ∀ u : ℝ, (∫ v in (0 : ℝ)..(c - u), Real.exp (-(u + v))) =
        Real.exp (-u) - Real.exp (-c) := by
    intro u
    have hderiv : ∀ v ∈ Set.uIcc 0 (c - u),
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-(u + t))) (Real.exp (-(u + v))) v := by
      intro v _
      have hlin : HasDerivAt (fun t : ℝ ↦ -(u + t)) (-1) v :=
        ((hasDerivAt_id v).const_add u).neg
      convert hlin.exp.neg using 1
      ring
    have hint : IntervalIntegrable (fun v : ℝ ↦ Real.exp (-(u + v))) volume 0 (c - u) :=
      (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-(u + v))).intervalIntegrable 0 (c - u)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hadd : -(u + (c - u)) = -c := by ring
    have hzero : -(u + 0) = -u := by ring
    rw [hadd, hzero]
    ring
  simp_rw [hinner]
  have hderiv_outer : ∀ u ∈ Set.uIcc 0 c,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t) - t * Real.exp (-c))
        (Real.exp (-u) - Real.exp (-c)) u := by
    intro u _
    have hd1 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-u)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -1 * t) (-1 * 1) u := (hasDerivAt_id u).const_mul (-1)
      have h2 :
          HasDerivAt (fun t : ℝ ↦ -1 * Real.exp (-1 * t))
            (-1 * (Real.exp (-1 * u) * (-1 * 1))) u :=
        h1.exp.const_mul (-1)
      simpa only [neg_mul, one_mul, mul_neg, mul_one, neg_neg] using h2
    have hd2 : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-c)) (Real.exp (-c)) u := by
      simpa using (hasDerivAt_id u).mul_const (Real.exp (-c))
    exact hd1.sub hd2
  have hint_outer : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u) - Real.exp (-c)) volume 0 c :=
    (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u) - Real.exp (-c)).intervalIntegrable 0 c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_outer hint_outer]
  simp only [neg_zero, Real.exp_zero, zero_mul]
  ring

private theorem integral_triangle_one {c : ℝ} (hc : 0 ≤ c) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
        if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c then (1 : ℝ) else 0) =
      (1 / 2) * c ^ 2 := by
  rw [integral_triangle_eq continuous_const hc]
  have hinner : ∀ u : ℝ, (∫ _ in (0 : ℝ)..(c - u), (1 : ℝ)) = c - u := by
    intro u
    simp
  simp_rw [hinner]
  have hderiv : ∀ u ∈ Set.uIcc 0 c,
      HasDerivAt (fun t : ℝ ↦ c * t - t ^ 2 / 2) (c - u) u := by
    intro u _
    have hd1 : HasDerivAt (fun t : ℝ ↦ c * t) c u := by
      simpa using (hasDerivAt_id u).const_mul c
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * u) / 2) u := by
      simpa using (hasDerivAt_pow 2 u).div_const 2
    convert hd1.sub hd2 using 1
    ring
  have hint : IntervalIntegrable (fun u : ℝ ↦ c - u) volume 0 c :=
    (by fun_prop : Continuous fun u : ℝ ↦ c - u).intervalIntegrable 0 c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Closed-form detection probability `P[φ⋆(·, T)]` at time `T ≥ 0` for `ex1PDF`, unit-rate
exponential detection, and linear effort budget `E(t) = W * v * t`. -/
theorem ex1_detectionProb_eq {W v T : ℝ} (hW : 0 < W) (hv : 0 < v) (hT : 0 ≤ T) :
    Optimization.detectionProb Set.univ volume (Optimization.expDetection 1) ex1PDF
        (fun x ↦ Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          ex1PDF (fun t ↦ W * v * t) x T) =
      1 - Real.exp (-((6 * W * v * T) ^ (1 / 3 : ℝ))) -
        (6 * W * v * T) ^ (1 / 3 : ℝ) * Real.exp (-((6 * W * v * T) ^ (1 / 3 : ℝ))) -
        (1 / 2) * ((6 * W * v * T) ^ (1 / 3 : ℝ)) ^ 2 *
          Real.exp (-((6 * W * v * T) ^ (1 / 3 : ℝ))) := by
  let c : ℝ := (6 * W * v * T) ^ (1 / 3 : ℝ)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  rw [Optimization.detectionProb_def, setIntegral_univ]
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c then Real.exp (-(x 0 + x 1)) else 0
  let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c then Real.exp (-c) else 0
  have hpoint :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Optimization.expDetection 1 x
            (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
              ex1PDF (fun t ↦ W * v * t) x T) * ex1PDF x) =
        f₁ - f₂ := by
    ext x
    dsimp [f₁, f₂]
    rw [ex1_stoneSearchPlan_eq hW hv hT x, Optimization.expDetection_apply]
    split_ifs with hcond
    · rw [ex1PDF_apply_pos hcond.1 hcond.2.1]
      have hexp :
          Real.exp (-1 * (c - (x 0 + x 1))) * Real.exp (-(x 0 + x 1)) = Real.exp (-c) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        (1 - Real.exp (-1 * (c - (x 0 + x 1)))) * Real.exp (-(x 0 + x 1))
          = Real.exp (-(x 0 + x 1)) -
              Real.exp (-1 * (c - (x 0 + x 1))) * Real.exp (-(x 0 + x 1)) := by ring
        _ = Real.exp (-(x 0 + x 1)) - Real.exp (-c) := by rw [hexp]
    · simp
  have hcont_box1 : Continuous fun p : ℝ × ℝ ↦ Real.exp (-(p.1 + p.2)) := by fun_prop
  have hint_box1 : IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-(p.1 + p.2)))
      (Set.Icc 0 c ×ˢ Set.Icc 0 c) :=
    hcont_box1.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  let Tset : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ c}
  have hT_meas : MeasurableSet Tset := measurableSet_triangle c
  have hT_sub : Tset ⊆ Set.Icc 0 c ×ˢ Set.Icc 0 c := by
    rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    exact ⟨⟨hu.le, by linarith⟩, ⟨hv.le, by linarith⟩⟩
  have hf₁_int : Integrable f₁ := by
    have hind : Integrable (Tset.indicator fun p : ℝ × ℝ ↦ Real.exp (-(p.1 + p.2))) :=
      (hint_box1.mono_set hT_sub).integrable_indicator hT_meas
    have hcomp :
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (Tset.indicator fun p : ℝ × ℝ ↦ Real.exp (-(p.1 + p.2))) (euclideanFin2Equiv x)) :=
      (volume_preserving_euclideanFin2Equiv.integrable_comp_emb
        euclideanFin2Equiv.measurableEmbedding).mpr hind
    refine hcomp.congr (ae_of_all _ fun x ↦ ?_)
    simp only [euclideanFin2Equiv_apply, Set.indicator_apply, mem_ofPred_eq, f₁, Tset]
  have hf₂_int : Integrable f₂ := by
    have hint_box2 : IntegrableOn (fun _ : ℝ × ℝ ↦ Real.exp (-c))
        (Set.Icc 0 c ×ˢ Set.Icc 0 c) :=
      continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hind : Integrable (Tset.indicator fun _ : ℝ × ℝ ↦ Real.exp (-c)) :=
      (hint_box2.mono_set hT_sub).integrable_indicator hT_meas
    have hcomp :
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (Tset.indicator fun _ : ℝ × ℝ ↦ Real.exp (-c)) (euclideanFin2Equiv x)) :=
      (volume_preserving_euclideanFin2Equiv.integrable_comp_emb
        euclideanFin2Equiv.measurableEmbedding).mpr hind
    refine hcomp.congr (ae_of_all _ fun x ↦ ?_)
    simp only [euclideanFin2Equiv_apply, Set.indicator_apply, mem_ofPred_eq, f₂, Tset]
  have hf₂_eq :
      (∫ x : EuclideanSpace ℝ (Fin 2), f₂ x) =
        Real.exp (-c) * ∫ x : EuclideanSpace ℝ (Fin 2),
          if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c then (1 : ℝ) else 0 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp [f₂]
    split_ifs <;> ring
  rw [hpoint]
  change (∫ x : EuclideanSpace ℝ (Fin 2), f₁ x - f₂ x) = _
  rw [integral_sub hf₁_int hf₂_int, integral_triangle_exp_neg hc_nn, hf₂_eq,
    integral_triangle_one hc_nn]
  dsimp [c]
  ring

/-- Asymptotic certainty of detection `P[φ⋆(·, T)] → 1` as `T → ∞` for `ex1PDF`, unit-rate
exponential detection, and linear effort budget `E(t) = W * v * t`. -/
theorem ex1_detectionProb_tendsto_one {W v : ℝ} (hW : 0 < W) (hv : 0 < v) :
    Tendsto
      (fun T ↦ Optimization.detectionProb Set.univ volume (Optimization.expDetection 1) ex1PDF
        (fun x ↦ Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          ex1PDF (fun t ↦ W * v * t) x T))
      atTop (𝓝 1) := by
  refine theorem_3_1_expDetection MeasurableSet.univ zero_lt_one isTargetPDF_ex1 ?_
  simpa [mul_assoc] using tendsto_id.const_mul_atTop (mul_pos hW hv)

/-- Strict inequality showing that the true detection probability is strictly less than the
unshifted-exponent expression when `1 < 6 * W * v * T`. -/
theorem ex1_detectionProb_lt_paper_typo {W v T : ℝ} (hW : 0 < W) (hv : 0 < v) (hT : 0 < T)
    (hgt : 1 < 6 * W * v * T) :
    Optimization.detectionProb Set.univ volume (Optimization.expDetection 1) ex1PDF
        (fun x ↦ Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          ex1PDF (fun t ↦ W * v * t) x T) <
      1 - Real.exp (-((6 * W * v * T) ^ (1 / 3 : ℝ))) -
        (6 * W * v * T) ^ (1 / 3 : ℝ) * Real.exp (-((6 * W * v * T) ^ (1 / 3 : ℝ))) -
        (1 / 2) * ((6 * W * v * T) ^ (1 / 3 : ℝ)) ^ 2 *
          Real.exp (-(((6 * W * v * T) ^ (1 / 3 : ℝ)) ^ 2)) := by
  rw [ex1_detectionProb_eq hW hv hT.le]
  let c : ℝ := (6 * W * v * T) ^ (1 / 3 : ℝ)
  have hc_gt : 1 < c := Real.one_lt_rpow hgt (by norm_num)
  have hc_sq : c < c ^ 2 := by nlinarith
  have hexp_lt : Real.exp (-c ^ 2) < Real.exp (-c) := Real.exp_lt_exp.mpr (by linarith)
  have hterm_lt : (1 / 2) * c ^ 2 * Real.exp (-c ^ 2) < (1 / 2) * c ^ 2 * Real.exp (-c) :=
    mul_lt_mul_of_pos_left hexp_lt (by positivity)
  change 1 - Real.exp (-c) - c * Real.exp (-c) - (1 / 2) * c ^ 2 * Real.exp (-c) <
    1 - Real.exp (-c) - c * Real.exp (-c) - (1 / 2) * c ^ 2 * Real.exp (-c ^ 2)
  linarith

/-- Disproof of the unshifted-exponent detection probability formula whenever
`1 < 6 * W * v * T`. -/
theorem ex1_detectionProb_paper_typo_ne {W v T : ℝ} (hW : 0 < W) (hv : 0 < v) (hT : 0 < T)
    (hgt : 1 < 6 * W * v * T) :
    1 - Real.exp (-((6 * W * v * T) ^ (1 / 3 : ℝ))) -
        (6 * W * v * T) ^ (1 / 3 : ℝ) * Real.exp (-((6 * W * v * T) ^ (1 / 3 : ℝ))) -
        (1 / 2) * ((6 * W * v * T) ^ (1 / 3 : ℝ)) ^ 2 *
          Real.exp (-(((6 * W * v * T) ^ (1 / 3 : ℝ)) ^ 2)) ≠
      Optimization.detectionProb Set.univ volume (Optimization.expDetection 1) ex1PDF
        (fun x ↦ Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          ex1PDF (fun t ↦ W * v * t) x T) :=
  (ex1_detectionProb_lt_paper_typo hW hv hT hgt).ne'

/-- Concrete counterexample witness (`W = 1`, `v = 5`, `T = 10`) disproving the unshifted-exponent
detection probability formula. -/
theorem ex1_detectionProb_paper_typo_witness :
    1 - Real.exp (-((6 * (1 : ℝ) * 5 * 10) ^ (1 / 3 : ℝ))) -
        (6 * (1 : ℝ) * 5 * 10) ^ (1 / 3 : ℝ) *
          Real.exp (-((6 * (1 : ℝ) * 5 * 10) ^ (1 / 3 : ℝ))) -
        (1 / 2) * ((6 * (1 : ℝ) * 5 * 10) ^ (1 / 3 : ℝ)) ^ 2 *
          Real.exp (-(((6 * (1 : ℝ) * 5 * 10) ^ (1 / 3 : ℝ)) ^ 2)) ≠
      Optimization.detectionProb Set.univ volume (Optimization.expDetection 1) ex1PDF
        (fun x ↦ Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          ex1PDF (fun t ↦ (1 : ℝ) * 5 * t) x 10) :=
  ex1_detectionProb_paper_typo_ne zero_lt_one (by norm_num) (by norm_num) (by norm_num)

end DetectionProbability

/-! ### 5. Searched region, posterior density, and closed-form discrepancy -/

section PosteriorDensity

private theorem searchedRegion_ex1_eq {W v T : ℝ} (hW : 0 < W) (hv : 0 < v) (hT : 0 < T) :
    Optimization.searchedRegion Set.univ volume (Optimization.expDetectionDeriv 1)
        ex1PDF (fun t ↦ W * v * t) T =
      {x : EuclideanSpace ℝ (Fin 2) |
        0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ (6 * W * v * T) ^ (1 / 3 : ℝ)} := by
  have hET : 0 < W * v * T := by positivity
  have hmul : 6 * (W * v * T) = 6 * W * v * T := by ring
  ext x
  rw [Optimization.mem_searchedRegion_iff, Optimization.marginalAttractiveness_apply,
    Optimization.expDetectionDeriv_apply]
  simp only [Set.mem_univ, true_and, mul_zero, Real.exp_zero, mul_one,
    ex1_invTotalEffort_eq hET, hmul, mem_ofPred_eq]
  by_cases hquad : 0 < x 0 ∧ 0 < x 1
  · rw [ex1PDF_apply_pos hquad.1 hquad.2, Real.exp_le_exp, neg_le_neg_iff]
    exact ⟨fun h ↦ ⟨hquad.1, hquad.2, h⟩, fun h ↦ h.2.2⟩
  · rw [ex1PDF_apply_of_not hquad]
    have hnot1 : ¬ Real.exp (-((6 * W * v * T) ^ (1 / 3 : ℝ))) ≤ 0 :=
      not_le.mpr (Real.exp_pos _)
    have hnot2 : ¬ (0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ (6 * W * v * T) ^ (1 / 3 : ℝ)) :=
      fun h ↦ hquad ⟨h.1, h.2.1⟩
    simp only [hnot1, hnot2]

private theorem measurableSet_searchedRegion_ex1 :
    ∀ {W v T : ℝ},
      MeasurableSet (Optimization.searchedRegion Set.univ volume
        (Optimization.expDetectionDeriv 1) ex1PDF (fun t ↦ W * v * t) T) := by
  intro W v T
  refine Optimization.measurableSet_searchedRegion MeasurableSet.univ volume ?_ measurable_ex1PDF
    (fun t ↦ W * v * t) T
  simp

/-- Closed-form Lebesgue measure of the searched region `D_T` for `ex1PDF`, unit-rate exponential
detection, and linear effort budget `E(t) = W * v * t` when `0 < W`, `0 < v`, and `0 < T`. -/
theorem ex1_searchedRegion_volume_eq {W v T : ℝ} (hW : 0 < W) (hv : 0 < v) (hT : 0 < T) :
    volume (Optimization.searchedRegion Set.univ volume (Optimization.expDetectionDeriv 1)
        ex1PDF (fun t ↦ W * v * t) T) =
      ENNReal.ofReal ((1 / 2) * ((6 * W * v * T) ^ (1 / 3 : ℝ)) ^ 2) := by
  let c : ℝ := (6 * W * v * T) ^ (1 / 3 : ℝ)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  let D : Set (EuclideanSpace ℝ (Fin 2)) :=
    Optimization.searchedRegion Set.univ volume (Optimization.expDetectionDeriv 1)
      ex1PDF (fun t ↦ W * v * t) T
  have hD_eq : D = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c} :=
    searchedRegion_ex1_eq hW hv hT
  have hD_meas : MeasurableSet D := measurableSet_searchedRegion_ex1
  let B : Set (EuclideanSpace ℝ (Fin 2)) := euclideanFin2Equiv ⁻¹' (Set.Icc 0 c ×ˢ Set.Icc 0 c)
  have hD_sub : D ⊆ B := by
    intro x hx
    rw [hD_eq] at hx
    dsimp only [mem_ofPred_eq] at hx
    simp only [B, Set.mem_preimage, euclideanFin2Equiv_apply, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨hx.1.le, by linarith [hx.1, hx.2.1, hx.2.2]⟩,
      ⟨hx.2.1.le, by linarith [hx.1, hx.2.1, hx.2.2]⟩⟩
  have hB_vol : volume B = ENNReal.ofReal c * ENNReal.ofReal c := by
    dsimp [B]
    rw [volume_preserving_euclideanFin2Equiv.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
  have hD_lt_top : volume D < ⊤ := by
    calc
      volume D ≤ volume B := measure_mono hD_sub
      _ = ENNReal.ofReal c * ENNReal.ofReal c := hB_vol
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hreal_eq : (volume D).toReal = (1 / 2) * c ^ 2 := by
    have hconst : (volume D).toReal = ∫ _ in D, (1 : ℝ) ∂volume := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_one]
    have hind :
        (∫ _ in D, (1 : ℝ) ∂volume) =
          ∫ x : EuclideanSpace ℝ (Fin 2),
            if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c then (1 : ℝ) else 0 := by
      rw [← integral_indicator hD_meas]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      rw [hD_eq]
      simp [Set.indicator_apply]
    rw [hconst, hind, integral_triangle_one hc_nn]
  rw [← ENNReal.ofReal_toReal hD_lt_top.ne, hreal_eq]

/-- Closed-form prior probability mass `∫_{X \ D_T} π(x) dx` on the unsearched complement when
`0 < W`, `0 < v`, and `0 < T`. -/
theorem ex1_compl_prior_integral_eq {W v T : ℝ} (hW : 0 < W) (hv : 0 < v) (hT : 0 < T) :
    (∫ x in Set.univ \ Optimization.searchedRegion Set.univ volume
        (Optimization.expDetectionDeriv 1) ex1PDF (fun t ↦ W * v * t) T,
      ex1PDF x ∂volume) =
      (1 + (6 * W * v * T) ^ (1 / 3 : ℝ)) * Real.exp (-((6 * W * v * T) ^ (1 / 3 : ℝ))) := by
  let c : ℝ := (6 * W * v * T) ^ (1 / 3 : ℝ)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  let D : Set (EuclideanSpace ℝ (Fin 2)) :=
    Optimization.searchedRegion Set.univ volume (Optimization.expDetectionDeriv 1)
      ex1PDF (fun t ↦ W * v * t) T
  have hD_eq : D = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c} :=
    searchedRegion_ex1_eq hW hv hT
  have hD_meas : MeasurableSet D := measurableSet_searchedRegion_ex1
  have hint_all : Integrable ex1PDF := by
    simpa [integrableOn_univ] using isTargetPDF_ex1.integrableOn
  have hsplit := integral_add_compl hD_meas hint_all
  have htot : ∫ x : EuclideanSpace ℝ (Fin 2), ex1PDF x = 1 := by
    simpa [setIntegral_univ] using isTargetPDF_ex1.integral_eq_one
  have hD_int : (∫ x in D, ex1PDF x) = 1 - Real.exp (-c) - c * Real.exp (-c) := by
    rw [← integral_indicator hD_meas]
    have hcongr :
        (∫ x : EuclideanSpace ℝ (Fin 2), D.indicator ex1PDF x) =
          ∫ x : EuclideanSpace ℝ (Fin 2),
            if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c then Real.exp (-(x 0 + x 1)) else 0 := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      rw [hD_eq, Set.indicator_apply]
      simp only [mem_ofPred_eq]
      split_ifs with hcond
      · exact ex1PDF_apply_pos hcond.1 hcond.2.1
      · rfl
    rw [hcongr, integral_triangle_exp_neg hc_nn]
  have hcompl_eq : Set.univ \ D = Dᶜ := by
    ext x
    simp
  change (∫ x in Set.univ \ D, ex1PDF x) = _
  rw [hcompl_eq]
  linarith

/-- Closed-form non-detection denominator `Z_T` at time `T > 0` for `ex1PDF`, unit-rate exponential
detection, and linear effort budget `E(t) = W * v * t`. -/
theorem ex1_posteriorDenom_eq {W v T : ℝ} (hW : 0 < W) (hv : 0 < v) (hT : 0 < T) :
    Optimization.posteriorDenom Set.univ volume (Optimization.expDetection 1) ex1PDF
        (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          ex1PDF (fun t ↦ W * v * t)) T =
      (1 + (6 * W * v * T) ^ (1 / 3 : ℝ) + (1 / 2) * ((6 * W * v * T) ^ (1 / 3 : ℝ)) ^ 2) *
        Real.exp (-((6 * W * v * T) ^ (1 / 3 : ℝ))) := by
  have hd := Optimization.isRegularDetection_expDetection
    (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) zero_lt_one
  have hE_mono : MonotoneOn (fun t : ℝ ↦ W * v * t) (Set.Ici 0) := by
    intro t₁ _ t₂ _ hle
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg hW.le hv.le)
  have hE_nn : ∀ t ≥ 0, 0 ≤ W * v * t :=
    fun t ht ↦ mul_nonneg (mul_nonneg hW.le hv.le) ht
  have hbudget := Optimization.stoneSearchPlan_isBudgetSearchPlan
    MeasurableSet.univ hd isTargetPDF_ex1 hE_mono hE_nn
  rw [Optimization.posteriorDenom_eq_one_sub MeasurableSet.univ hd isTargetPDF_ex1
      hbudget.isSearchPlan hT.le,
    ex1_detectionProb_eq hW hv hT.le]
  ring

/-- Closed-form Bayesian posterior target density `π_T(x)` given non-detection by time `T > 0` for
`ex1PDF`, unit-rate exponential detection, and linear effort budget `E(t) = W * v * t`. -/
theorem ex1_posteriorDensity_eq {W v T : ℝ} (hW : 0 < W) (hv : 0 < v) (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.posteriorDensity Set.univ volume (Optimization.expDetection 1) ex1PDF
        (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          ex1PDF (fun t ↦ W * v * t)) T x =
      if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ (6 * W * v * T) ^ (1 / 3 : ℝ) then
        1 / (1 + (6 * W * v * T) ^ (1 / 3 : ℝ) + (1 / 2) * ((6 * W * v * T) ^ (1 / 3 : ℝ)) ^ 2)
      else if 0 < x 0 ∧ 0 < x 1 ∧ (6 * W * v * T) ^ (1 / 3 : ℝ) < x 0 + x 1 then
        Real.exp (-(x 0 + x 1 - (6 * W * v * T) ^ (1 / 3 : ℝ))) /
          (1 + (6 * W * v * T) ^ (1 / 3 : ℝ) + (1 / 2) * ((6 * W * v * T) ^ (1 / 3 : ℝ)) ^ 2)
      else 0 := by
  let c : ℝ := (6 * W * v * T) ^ (1 / 3 : ℝ)
  rw [Optimization.posteriorDensity_apply, ex1_posteriorDenom_eq hW hv hT,
    ex1_stoneSearchPlan_eq hW hv hT.le x, Optimization.expDetection_apply]
  change
    ((1 - (1 - Real.exp (-1 * (if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c then
        c - (x 0 + x 1) else 0)))) * ex1PDF x) /
      ((1 + c + (1 / 2) * c ^ 2) * Real.exp (-c)) =
    if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c then
      1 / (1 + c + (1 / 2) * c ^ 2)
    else if 0 < x 0 ∧ 0 < x 1 ∧ c < x 0 + x 1 then
      Real.exp (-(x 0 + x 1 - c)) / (1 + c + (1 / 2) * c ^ 2)
    else 0
  have hexp_ne : Real.exp (-c) ≠ 0 := (Real.exp_pos _).ne'
  split_ifs with h1 h2
  · rw [ex1PDF_apply_pos h1.1 h1.2.1]
    have hmul :
        Real.exp (-1 * (c - (x 0 + x 1))) * Real.exp (-(x 0 + x 1)) = Real.exp (-c) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      ((1 - (1 - Real.exp (-1 * (c - (x 0 + x 1))))) * Real.exp (-(x 0 + x 1))) /
          ((1 + c + (1 / 2) * c ^ 2) * Real.exp (-c))
        = (Real.exp (-1 * (c - (x 0 + x 1))) * Real.exp (-(x 0 + x 1))) /
            ((1 + c + (1 / 2) * c ^ 2) * Real.exp (-c)) := by ring
      _ = Real.exp (-c) / ((1 + c + (1 / 2) * c ^ 2) * Real.exp (-c)) := by rw [hmul]
      _ = 1 / (1 + c + (1 / 2) * c ^ 2) := by field_simp
  · rw [ex1PDF_apply_pos h2.1 h2.2.1]
    simp only [mul_zero, Real.exp_zero, sub_self, sub_zero, one_mul]
    have hdiv :
        Real.exp (-(x 0 + x 1)) / Real.exp (-c) = Real.exp (-(x 0 + x 1 - c)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [← hdiv]
    field_simp
  · have hnot : ¬ (0 < x 0 ∧ 0 < x 1) := by
      rintro ⟨hx0, hx1⟩
      rcases le_or_gt (x 0 + x 1) c with hle | hgt
      · exact h1 ⟨hx0, hx1, hle⟩
      · exact h2 ⟨hx0, hx1, hgt⟩
    rw [ex1PDF_apply_of_not hnot, mul_zero, zero_div]

/-- Pointwise vanishing `π_T(x) → 0` as `T → ∞` for every `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem ex1_posteriorDensity_tendsto_zero {W v : ℝ} (hW : 0 < W) (hv : 0 < v) :
    ∀ x : EuclideanSpace ℝ (Fin 2),
      Tendsto
        (fun T ↦ Optimization.posteriorDensity Set.univ volume (Optimization.expDetection 1)
          ex1PDF (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
            ex1PDF (fun t ↦ W * v * t)) T x)
        atTop (𝓝 0) := by
  intro x
  by_cases hquad : 0 < x 0 ∧ 0 < x 1
  · let c : ℝ → ℝ := fun T ↦ (6 * W * v * T) ^ (1 / 3 : ℝ)
    let denom : ℝ → ℝ := fun T ↦ 1 + c T + (1 / 2) * (c T) ^ 2
    have hc_tend : Tendsto c atTop atTop := by
      have hlin : Tendsto (fun T : ℝ ↦ 6 * W * v * T) atTop atTop :=
        tendsto_id.const_mul_atTop (mul_pos (mul_pos (by norm_num) hW) hv)
      exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hlin
    have hdenom_tend : Tendsto denom atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hc_tend
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hc_nn : 0 ≤ c T := Real.rpow_nonneg (by positivity) _
      dsimp [denom]
      nlinarith
    have hinv_tend : Tendsto (fun T ↦ (denom T)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hdenom_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_tend ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [ex1_posteriorDensity_eq hW hv hT x]
      have hc_nn : 0 ≤ c T := Real.rpow_nonneg (by positivity) _
      have hdenom_pos : 0 < denom T := by
        dsimp [denom]
        positivity
      change 0 ≤ if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c T then 1 / denom T
        else if 0 < x 0 ∧ 0 < x 1 ∧ c T < x 0 + x 1 then Real.exp (-(x 0 + x 1 - c T)) / denom T
        else 0
      split_ifs
      · exact div_nonneg zero_le_one hdenom_pos.le
      · exact div_nonneg (Real.exp_pos _).le hdenom_pos.le
      · exact le_rfl
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [ex1_posteriorDensity_eq hW hv hT x, ← one_div]
      have hc_nn : 0 ≤ c T := Real.rpow_nonneg (by positivity) _
      have hdenom_pos : 0 < denom T := by
        dsimp [denom]
        positivity
      change (if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c T then 1 / denom T
        else if 0 < x 0 ∧ 0 < x 1 ∧ c T < x 0 + x 1 then Real.exp (-(x 0 + x 1 - c T)) / denom T
        else 0) ≤ 1 / denom T
      split_ifs with h1 h2
      · exact le_rfl
      · have hexp_le : Real.exp (-(x 0 + x 1 - c T)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [h2.2.2])
        exact div_le_div_of_nonneg_right hexp_le hdenom_pos.le
      · exact div_nonneg zero_le_one hdenom_pos.le
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [ex1_posteriorDensity_eq hW hv hT x]
    have hnot1 : ¬ (0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ (6 * W * v * T) ^ (1 / 3 : ℝ)) :=
      fun h ↦ hquad ⟨h.1, h.2.1⟩
    have hnot2 : ¬ (0 < x 0 ∧ 0 < x 1 ∧ (6 * W * v * T) ^ (1 / 3 : ℝ) < x 0 + x 1) :=
      fun h ↦ hquad ⟨h.1, h.2.1⟩
    rw [ite_eq_right hnot1, ite_eq_right hnot2]

/-- Strict inequality showing that outside the searched region (`0 < x 0`, `0 < x 1`,
`(6 * W * v * T) ^ (1 / 3 : ℝ) < x 0 + x 1`), the unshifted exponential numerator expression
is strictly less than the true posterior density when `0 < W`, `0 < v`, and `0 < T`. -/
theorem ex1_posteriorDensity_paper_typo_lt {W v T : ℝ} (hW : 0 < W) (hv : 0 < v) (hT : 0 < T)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (hgt : (6 * W * v * T) ^ (1 / 3 : ℝ) < x 0 + x 1) :
    Real.exp (-(x 0 + x 1)) /
        (1 + (6 * W * v * T) ^ (1 / 3 : ℝ) + (1 / 2) * ((6 * W * v * T) ^ (1 / 3 : ℝ)) ^ 2) <
      Optimization.posteriorDensity Set.univ volume (Optimization.expDetection 1) ex1PDF
        (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          ex1PDF (fun t ↦ W * v * t)) T x := by
  rw [ex1_posteriorDensity_eq hW hv hT x]
  let c : ℝ := (6 * W * v * T) ^ (1 / 3 : ℝ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hnot1 : ¬ (0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c) := fun h ↦ by linarith [h.2.2]
  have hcond2 : 0 < x 0 ∧ 0 < x 1 ∧ c < x 0 + x 1 := ⟨hx0, hx1, hgt⟩
  change Real.exp (-(x 0 + x 1)) / (1 + c + (1 / 2) * c ^ 2) <
    if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ c then 1 / (1 + c + (1 / 2) * c ^ 2)
    else if 0 < x 0 ∧ 0 < x 1 ∧ c < x 0 + x 1 then
      Real.exp (-(x 0 + x 1 - c)) / (1 + c + (1 / 2) * c ^ 2)
    else 0
  rw [ite_eq_right hnot1, ite_eq_left hcond2]
  have hexp_lt : Real.exp (-(x 0 + x 1)) < Real.exp (-(x 0 + x 1 - c)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hdenom_pos : 0 < 1 + c + (1 / 2) * c ^ 2 := by positivity
  exact div_lt_div_of_pos_right hexp_lt hdenom_pos

/-- Disproof of the unshifted exponential numerator expression for the posterior density outside
the searched region whenever `0 < W`, `0 < v`, `0 < T`, `0 < x 0`, `0 < x 1`, and
`(6 * W * v * T) ^ (1 / 3 : ℝ) < x 0 + x 1`. -/
theorem ex1_posteriorDensity_paper_typo_ne {W v T : ℝ} (hW : 0 < W) (hv : 0 < v) (hT : 0 < T)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (hgt : (6 * W * v * T) ^ (1 / 3 : ℝ) < x 0 + x 1) :
    Real.exp (-(x 0 + x 1)) /
        (1 + (6 * W * v * T) ^ (1 / 3 : ℝ) + (1 / 2) * ((6 * W * v * T) ^ (1 / 3 : ℝ)) ^ 2) ≠
      Optimization.posteriorDensity Set.univ volume (Optimization.expDetection 1) ex1PDF
        (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          ex1PDF (fun t ↦ W * v * t)) T x :=
  (ex1_posteriorDensity_paper_typo_lt hW hv hT hx0 hx1 hgt).ne

/-- Concrete counterexample witness (`W = 1`, `v = 5`, `T = 10`, `x = (4, 4)`) disproving the
unshifted exponential numerator expression for the posterior density outside the searched region. -/
theorem ex1_posteriorDensity_paper_typo_witness :
    let x : EuclideanSpace ℝ (Fin 2) := euclideanFin2Equiv.symm (4, 4)
    Real.exp (-(x 0 + x 1)) /
        (1 + (6 * (1 : ℝ) * 5 * 10) ^ (1 / 3 : ℝ) +
          (1 / 2) * ((6 * (1 : ℝ) * 5 * 10) ^ (1 / 3 : ℝ)) ^ 2) ≠
      Optimization.posteriorDensity Set.univ volume (Optimization.expDetection 1) ex1PDF
        (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          ex1PDF (fun t ↦ (1 : ℝ) * 5 * t)) 10 x := by
  intro x
  have hx0 : 0 < x 0 := by simp [x]
  have hx1 : 0 < x 1 := by simp [x]
  have hgt : (6 * (1 : ℝ) * 5 * 10) ^ (1 / 3 : ℝ) < x 0 + x 1 := by
    have hsum : x 0 + x 1 = 8 := by
      simp [x]
      norm_num
    rw [hsum]
    have hlt : (6 * (1 : ℝ) * 5 * 10) ^ (1 / 3 : ℝ) < ((8 : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    have hcube : ((8 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 8 := by
      rw [← Real.rpow_natCast (8 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  exact ex1_posteriorDensity_paper_typo_ne zero_lt_one (by norm_num) (by norm_num) hx0 hx1 hgt

end PosteriorDensity

/-! ### 6. Additional effort density and plotted parameter specializations -/

section AdditionalEffortAndPlots

/-- Closed-form three-piece decomposition of the additional effort density `φ⋆_T(x, t)` over
`[T, T + t]` for `ex1PDF`, unit-rate exponential detection, and linear effort budget
`E(s) = W * v * s` when `0 < W`, `0 < v`, `0 < T`, and `0 ≤ t`. -/
theorem ex1_additionalEffort_eq {W v T t : ℝ} (hW : 0 < W) (hv : 0 < v) (hT : 0 < T)
    (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.additionalEffort
        (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          ex1PDF (fun s ↦ W * v * s))
        T t x =
      if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ (6 * W * v * T) ^ (1 / 3 : ℝ) then
        (6 * W * v * (T + t)) ^ (1 / 3 : ℝ) - (6 * W * v * T) ^ (1 / 3 : ℝ)
      else if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ (6 * W * v * (T + t)) ^ (1 / 3 : ℝ) then
        (6 * W * v * (T + t)) ^ (1 / 3 : ℝ) - (x 0 + x 1)
      else 0 := by
  have hTt : 0 ≤ T + t := add_nonneg hT.le ht
  rw [Optimization.additionalEffort_apply,
    ex1_stoneSearchPlan_eq hW hv hTt x,
    ex1_stoneSearchPlan_eq hW hv hT.le x]
  have hc_mono : (6 * W * v * T) ^ (1 / 3 : ℝ) ≤ (6 * W * v * (T + t)) ^ (1 / 3 : ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    nlinarith [mul_pos hW hv]
  split_ifs with h1 h2 h2
  · ring
  · ring
  · exact absurd ⟨h2.1, h2.2.1, h2.2.2.trans hc_mono⟩ h1
  · ring

/-- Specialization of the uniformly optimal search plan for `W = 1`, `v = 5`, and `T = 10`. -/
theorem ex1_fig1_T10 (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
        ex1PDF (fun t ↦ (1 : ℝ) * 5 * t) x 10 =
      if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ (300 : ℝ) ^ (1 / 3 : ℝ) then
        (300 : ℝ) ^ (1 / 3 : ℝ) - (x 0 + x 1)
      else 0 := by
  have h := ex1_stoneSearchPlan_eq (W := 1) (v := 5) (T := 10)
    zero_lt_one (by norm_num) (by norm_num) x
  have h300 : (6 * (1 : ℝ) * 5 * 10) = 300 := by norm_num
  rwa [h300] at h

/-- Specialization of the uniformly optimal search plan for `W = 1`, `v = 5`, and `T = 50`. -/
theorem ex1_fig1_T50 (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
        ex1PDF (fun t ↦ (1 : ℝ) * 5 * t) x 50 =
      if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ (1500 : ℝ) ^ (1 / 3 : ℝ) then
        (1500 : ℝ) ^ (1 / 3 : ℝ) - (x 0 + x 1)
      else 0 := by
  have h := ex1_stoneSearchPlan_eq (W := 1) (v := 5) (T := 50)
    zero_lt_one (by norm_num) (by norm_num) x
  have h1500 : (6 * (1 : ℝ) * 5 * 50) = 1500 := by norm_num
  rwa [h1500] at h

/-- Specialization of the posterior target density for `W = 1`, `v = 5`, and `T = 10`. -/
theorem ex1_fig2_T10 (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.posteriorDensity Set.univ volume (Optimization.expDetection 1) ex1PDF
        (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          ex1PDF (fun t ↦ (1 : ℝ) * 5 * t)) 10 x =
      if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ (300 : ℝ) ^ (1 / 3 : ℝ) then
        1 / (1 + (300 : ℝ) ^ (1 / 3 : ℝ) + (1 / 2) * ((300 : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
      else if 0 < x 0 ∧ 0 < x 1 ∧ (300 : ℝ) ^ (1 / 3 : ℝ) < x 0 + x 1 then
        Real.exp (-(x 0 + x 1 - (300 : ℝ) ^ (1 / 3 : ℝ))) /
          (1 + (300 : ℝ) ^ (1 / 3 : ℝ) + (1 / 2) * ((300 : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
      else 0 := by
  have h := ex1_posteriorDensity_eq (W := 1) (v := 5) (T := 10)
    zero_lt_one (by norm_num) (by norm_num) x
  have h300 : (6 * (1 : ℝ) * 5 * 10) = 300 := by norm_num
  rwa [h300] at h

/-- Specialization of the posterior target density for `W = 1`, `v = 5`, and `T = 50`. -/
theorem ex1_fig2_T50 (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.posteriorDensity Set.univ volume (Optimization.expDetection 1) ex1PDF
        (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          ex1PDF (fun t ↦ (1 : ℝ) * 5 * t)) 50 x =
      if 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 ≤ (1500 : ℝ) ^ (1 / 3 : ℝ) then
        1 / (1 + (1500 : ℝ) ^ (1 / 3 : ℝ) + (1 / 2) * ((1500 : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
      else if 0 < x 0 ∧ 0 < x 1 ∧ (1500 : ℝ) ^ (1 / 3 : ℝ) < x 0 + x 1 then
        Real.exp (-(x 0 + x 1 - (1500 : ℝ) ^ (1 / 3 : ℝ))) /
          (1 + (1500 : ℝ) ^ (1 / 3 : ℝ) + (1 / 2) * ((1500 : ℝ) ^ (1 / 3 : ℝ)) ^ 2)
      else 0 := by
  have h := ex1_posteriorDensity_eq (W := 1) (v := 5) (T := 50)
    zero_lt_one (by norm_num) (by norm_num) x
  have h1500 : (6 * (1 : ℝ) * 5 * 50) = 1500 := by norm_num
  rwa [h1500] at h

/-- Spreading of the searched region and flattening of the posterior plateau between `T = 10`
and `T = 50` when `W = 1` and `v = 5`. -/
theorem ex1_fig2_flattening_spreading :
    Optimization.searchedRegion Set.univ volume (Optimization.expDetectionDeriv 1)
        ex1PDF (fun t ↦ (1 : ℝ) * 5 * t) 10 ⊆
      Optimization.searchedRegion Set.univ volume (Optimization.expDetectionDeriv 1)
        ex1PDF (fun t ↦ (1 : ℝ) * 5 * t) 50 ∧
    1 / (1 + (1500 : ℝ) ^ (1 / 3 : ℝ) + (1 / 2) * ((1500 : ℝ) ^ (1 / 3 : ℝ)) ^ 2) <
      1 / (1 + (300 : ℝ) ^ (1 / 3 : ℝ) + (1 / 2) * ((300 : ℝ) ^ (1 / 3 : ℝ)) ^ 2) := by
  have h300 : (6 * (1 : ℝ) * 5 * 10) = 300 := by norm_num
  have h1500 : (6 * (1 : ℝ) * 5 * 50) = 1500 := by norm_num
  have hc_lt : (300 : ℝ) ^ (1 / 3 : ℝ) < (1500 : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hc300_pos : 0 < (300 : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [searchedRegion_ex1_eq zero_lt_one (by norm_num) (by norm_num), h300] at hx
    rw [searchedRegion_ex1_eq zero_lt_one (by norm_num) (by norm_num), h1500]
    exact ⟨hx.1, hx.2.1, hx.2.2.trans hc_lt.le⟩
  · have hdenom_lt :
        1 + (300 : ℝ) ^ (1 / 3 : ℝ) + (1 / 2) * ((300 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
          1 + (1500 : ℝ) ^ (1 / 3 : ℝ) + (1 / 2) * ((1500 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
      have hsq : ((300 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < ((1500 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
        nlinarith
      linarith
    exact one_div_lt_one_div_of_lt (by positivity) hdenom_lt

end AdditionalEffortAndPlots

end Papers.arxiv_2206_06450
