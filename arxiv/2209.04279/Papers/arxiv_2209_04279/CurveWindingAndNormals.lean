module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Waters and Matthew Cherrie, "The normal map as a vector field", arXiv:2209.04279,
https://arxiv.org/abs/2209.04279 (Balkan Journal of Geometry and its Applications, 2022).
Original paper copyright (c) 2022 Thomas Waters and Matthew Cherrie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_04279.FiniteCriticalPoints

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2209_04279.PoleIndices
import Papers.arxiv_2209_04279.Preliminaries

/-!
# Section 3.4 & Section 5: Normal Segments, Signed-Curvature Winding Formula, and Theorem 4

Formalization of the curve winding index formula in Section 3.4 (Theorem 4, Equation (5))
and its Section 5 signed-curvature generalization (line 176) of *The normal map as a vector field*
(`arXiv:2209.04279`):

* **Normal segments & negative-`ρ` critical sets**: defines `isNormalSegment` (`ρ < 1/κ(s)`),
  `negNormalSegmentSet` (`m_p`), and signed-curvature negative-`ρ` critical sets
  `negRhoCritMinSet` (`m⁺_p`) and `negRhoCritMaxSet` (`m⁻_p`).
* **Signed-curvature winding formula (`signed_curvature_winding_index`)**: applies
  `ballDegree_eq_sum_planarPoincareIndex` on a small disk around the south pole, Theorem 2
  (`i_S = 1 - r^α`), and the southern-hemisphere Lemma 1 (`lemma_one_relCircleDegree_proj_south`)
  to prove `w^α_p = r^α - (m⁺_p - m⁻_p)`.
* **Theorem 4 (`theorem_four_curve_winding`, Equation (5))**: specializes the signed-curvature
  formula to positively curved curves (`0 < κ(s)`), where `m⁻_p = 0` and `m⁺_p = m_p`, yielding
  `w^α_p = r^α - m_p`.

## Main declarations

* `Papers.arxiv_2209_04279.isNormalSegment`,
  `Papers.arxiv_2209_04279.negNormalSegmentSet`,
  `Papers.arxiv_2209_04279.negRhoCritMinSet`,
  `Papers.arxiv_2209_04279.negRhoCritMaxSet`.
* `Papers.arxiv_2209_04279.signed_curvature_winding_index`,
  `Papers.arxiv_2209_04279.theorem_four_curve_winding`.

## Source correspondence

* `normal_map_vector_field.tex` (`arXiv:2209.04279`, Section 3
  line 113, Theorem 4, Equation (5), and Section 5 line 176).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex EuclideanGeometry Filter Metric Real Set Topology
open scoped ContDiff EuclideanSpace RealInnerProductSpace

namespace Papers.arxiv_2209_04279

/-! ### Section 3.4 & Section 5: Normal Segments and Curve Winding Index -/

section NormalSegmentsAndTheoremFour

/-- A point `(s, ρ)` lies on a **normal segment** of `α` when `ρ < 1 / κ(s)`. -/
def isNormalSegment (α : ℝ → EuclideanSpace ℝ (Fin 2)) (s ρ : ℝ) : Prop :=
  ρ < (planarSignedCurvature α s)⁻¹

theorem isNormalSegment_def (α : ℝ → EuclideanSpace ℝ (Fin 2)) (s ρ : ℝ) :
    isNormalSegment α s ρ ↔ ρ < (planarSignedCurvature α s)⁻¹ := by exact Iff.rfl

/-- Normal segments with `ρ < 0` through `p` on `[0, L) × ℝ`. -/
def negNormalSegmentSet (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q ∈ normalCentreSet L α p | q 1 < 0}

theorem negNormalSegmentSet_def (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    negNormalSegmentSet L α p = {q ∈ normalCentreSet L α p | q 1 < 0} := by rfl

/-- Normal segments with `ρ < 0` through `p` originating at local minima of `D²_p`
(`0 < 1 - ρ κ(s)`). -/
def negRhoCritMinSet (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q ∈ normalCritMinSet L α p | q 1 < 0}

theorem negRhoCritMinSet_def (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    negRhoCritMinSet L α p = {q ∈ normalCritMinSet L α p | q 1 < 0} := by rfl

/-- Normal segments with `ρ < 0` through `p` originating at local maxima of `D²_p`
(`1 - ρ κ(s) < 0`). -/
def negRhoCritMaxSet (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q ∈ normalCritMaxSet L α p | q 1 < 0}

theorem negRhoCritMaxSet_def (L : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    negRhoCritMaxSet L α p = {q ∈ normalCritMaxSet L α p | q 1 < 0} := by rfl

theorem negRhoCritMaxSet_eq_empty_of_pos {L : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hκ : ∀ s, 0 < planarSignedCurvature α s) (p : EuclideanSpace ℝ (Fin 2)) :
    negRhoCritMaxSet L α p = ∅ := by
  ext q
  simp only [negRhoCritMaxSet_def, normalCritMaxSet_def, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro ⟨_, hq1⟩ hneg
  have hprod : q 1 * planarSignedCurvature α (q 0) < 0 :=
    mul_neg_of_neg_of_pos hneg (hκ (q 0))
  linarith

theorem negRhoCritMinSet_eq_negNormalSegmentSet_of_pos {L : ℝ}
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} (hκ : ∀ s, 0 < planarSignedCurvature α s)
    (p : EuclideanSpace ℝ (Fin 2)) :
    negRhoCritMinSet L α p = negNormalSegmentSet L α p := by
  ext q
  simp only [negRhoCritMinSet_def, negNormalSegmentSet_def,
    normalCentreSet_eq_normalCritMinSet hκ p]

private lemma shift_into_Ico {L : ℝ} (hL : 0 < L) (s : ℝ) :
    ∃ k : ℤ, s - k * L ∈ Set.Ico (0 : ℝ) L := by
  refine ⟨⌊s / L⌋, ?_, ?_⟩
  · have h1 := (mul_le_mul_iff_left₀ hL).2 (Int.floor_le (s / L))
    rw [div_mul_cancel₀ _ hL.ne'] at h1
    linarith
  · have h1 := (mul_lt_mul_iff_left₀ hL).2 (Int.lt_floor_add_one (s / L))
    rw [add_mul, one_mul, div_mul_cancel₀ _ hL.ne'] at h1
    linarith

private lemma finset_fold_min_pos {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ S, 0 < f x) :
    0 < S.fold min 1 f ∧ ∀ x ∈ S, S.fold min 1 f ≤ f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a s)
    obtain ⟨hpos_s, hle_s⟩ := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.fold_insert ha]
    refine ⟨lt_min ha_pos hpos_s, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle_s x hxs)

private lemma clm_fin2_apply_curve
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    A v = WithLp.toLp 2
      ![(A (WithLp.toLp 2 ![1, 0])) 0 * v 0 + (A (WithLp.toLp 2 ![0, 1])) 0 * v 1,
        (A (WithLp.toLp 2 ![1, 0])) 1 * v 0 + (A (WithLp.toLp 2 ![0, 1])) 1 * v 1] := by
  have hv : v = v 0 • WithLp.toLp 2 ![1, 0] + v 1 • WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  ext i; fin_cases i <;> simp [mul_comm]

private lemma clm_fin2_det_curve
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    A.det = (A (WithLp.toLp 2 ![1, 0])) 0 * (A (WithLp.toLp 2 ![0, 1])) 1 -
      (A (WithLp.toLp 2 ![0, 1])) 0 * (A (WithLp.toLp 2 ![1, 0])) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hrepr (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : b.repr v i = v i := by
    simp [b, EuclideanSpace.basisFun_repr]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hrepr, hb0, hb1]

private noncomputable def clEquivOfDetNeZeroCurve
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hdet : A.det ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let a := (A (WithLp.toLp 2 ![1, 0])) 0
  let b₁ := (A (WithLp.toLp 2 ![0, 1])) 0
  let c := (A (WithLp.toLp 2 ![1, 0])) 1
  let d := (A (WithLp.toLp 2 ![0, 1])) 1
  let Δ := a * d - b₁ * c
  have hΔ : Δ ≠ 0 := by rwa [clm_fin2_det_curve] at hdet
  let invCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (((d / Δ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 -
        (b₁ / Δ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
          (WithLp.toLp 2 ![1, 0])) +
    (((-c / Δ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        (a / Δ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
          (WithLp.toLp 2 ![0, 1]))
  { toFun := A
    invFun := invCLM
    map_add' := A.map_add
    map_smul' := A.map_smul
    left_inv := fun v ↦ by
      rw [clm_fin2_apply_curve A v]
      ext i; fin_cases i <;>
        · simp [invCLM, a, b₁, c, d]
          field_simp [hΔ]
          ring
    right_inv := fun w ↦ by
      rw [clm_fin2_apply_curve A (invCLM w)]
      ext i; fin_cases i <;>
        · simp [invCLM, a, b₁, c, d]
          field_simp [hΔ]
          ring
    continuous_toFun := A.continuous
    continuous_invFun := invCLM.continuous }

private lemma circleDegree_eq_of_not_antipodal_curve (f g : C(Circle, Circle))
    (hne : ∀ z : Circle, (f z : ℂ) + (g z : ℂ) ≠ 0) :
    f.circleDegree = g.circleDegree := by
  let M (p : unitInterval × Circle) : ℂ :=
    (1 - (p.1 : ℝ)) • (f p.2 : ℂ) + (p.1 : ℝ) • (g p.2 : ℂ)
  have hM_ne (p : unitInterval × Circle) : M p ≠ 0 := by
    intro h0
    have h1 : (1 - (p.1 : ℝ)) • (f p.2 : ℂ) = -((p.1 : ℝ) • (g p.2 : ℂ)) :=
      eq_neg_of_add_eq_zero_left h0
    have hnorm := congrArg norm h1
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2), Circle.norm_coe, mul_one,
      norm_neg, norm_smul, Real.norm_of_nonneg p.1.2.1, Circle.norm_coe, mul_one] at hnorm
    have ht : (p.1 : ℝ) = 1 / 2 := by linarith
    have hsum : (f p.2 : ℂ) + (g p.2 : ℂ) = 0 := by
      have h2 : ((1 / 2 : ℝ)) • ((f p.2 : ℂ) + (g p.2 : ℂ)) = 0 := by
        calc
          ((1 / 2 : ℝ)) • ((f p.2 : ℂ) + (g p.2 : ℂ))
            = (1 - (p.1 : ℝ)) • (f p.2 : ℂ) + (p.1 : ℝ) • (g p.2 : ℂ) := by
              rw [ht, smul_add]; norm_num
          _ = 0 := h0
      exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
    exact hne p.2 hsum
  have hM_cont : Continuous M :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (f.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (g.continuous.comp continuous_snd)))
  let H : ContinuousMap (unitInterval × Circle) Circle :=
    normalizeCircleMap M hM_cont hM_ne
  refine ContinuousMap.circleDegree_eq_of_homotopic ⟨⟨H, fun z ↦ ?_, fun z ↦ ?_⟩⟩
  · apply Circle.ext
    change ((normalizeCircleMap M hM_cont hM_ne (0, z) : Circle) : ℂ) = (f z : ℂ)
    rw [coe_normalizeCircleMap_apply]
    simp [M]
  · apply Circle.ext
    change ((normalizeCircleMap M hM_cont hM_ne (1, z) : Circle) : ℂ) = (g z : ℂ)
    rw [coe_normalizeCircleMap_apply]
    simp [M]

/-- Signed-curvature winding formula: for any `C²`, `L`-periodic (`0 < L`), unit-speed planar
curve `α` avoiding `p` whose normal map `planarNormalMap α p` has only nondegenerate critical
points (`1 - ρ κ(s) ≠ 0` at zeros),
`w^α_p = r^α - ((negRhoCritMinSet L α p).ncard - (negRhoCritMaxSet L α p).ncard)`. -/
theorem signed_curvature_winding_index {L : ℝ} (hL : 0 < L)
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} (hα : ContDiff ℝ 2 α) (hper : Function.Periodic α L)
    (hunit : ∀ s, ‖deriv α s‖ = 1)
    {p : EuclideanSpace ℝ (Fin 2)} (hp_curve : ∀ s, α s ≠ p)
    (hnondeg : ∀ q : EuclideanSpace ℝ (Fin 2), planarNormalMap α p q = 0 →
      1 - q 1 * planarSignedCurvature α (q 0) ≠ 0) :
    let hα1 := hα.of_le (by norm_num)
    let hreg := fun s ↦ norm_ne_zero_iff.1 (by rw [hunit s]; exact one_ne_zero)
    windingIndex hL α hα.continuous hper p hp_curve =
      rotationIndex hL α hα1 hper hreg -
        (((negRhoCritMinSet L α p).ncard : ℤ) - ((negRhoCritMaxSet L α p).ncard : ℤ)) := by
  intro hα1 hreg
  obtain ⟨hidx_min, hidx_max, hfin_crit, _, _, _⟩ :=
    signed_curvature_finite_critical_points hL hα hper hunit hnondeg
  let aC := periodicToCircle hL α hα.continuous hper
  let nC := periodicToCircle hL (planarUnitNormal α) (continuous_planarUnitNormal hα1 hreg)
    (periodic_planarUnitNormal hα1 hper)
  choose zmin _ hzmin using (isCompact_univ (X := Circle)).exists_isMinOn
    (Set.univ_nonempty (α := Circle))
    (continuous_norm.comp
      (aC.continuous.sub (continuous_const : Continuous fun _ : Circle ↦ p))).continuousOn
  let dMin : ℝ := ‖aC zmin - p‖
  have hdMin_pos : 0 < dMin := by
    obtain ⟨s, hs⟩ := circleParam_surjective hL zmin
    have h1 : aC zmin = α s := by rw [← hs]; exact periodicToCircle_circleParam hL _ _ _ s
    dsimp [dMin]
    rw [h1]
    exact norm_pos_iff.2 (sub_ne_zero.2 (hp_curve s))
  have hdMin_le : ∀ s : ℝ, dMin ≤ ‖α s - p‖ := fun s ↦ by
    have h1 := hzmin (Set.mem_univ (circleParam L s))
    change dMin ≤ ‖aC (circleParam L s) - p‖ at h1
    rwa [periodicToCircle_circleParam] at h1
  let Sneg : Finset (EuclideanSpace ℝ (Fin 2)) :=
    hfin_crit.toFinset.filter fun q ↦ q 1 < 0
  have hSneg_coe : (Sneg : Set (EuclideanSpace ℝ (Fin 2))) =
      {q ∈ normalCritSet L α p | q 1 < 0} := by
    ext q; simp [Sneg, hfin_crit.mem_toFinset]
  obtain ⟨hfold_pos, hfold_le⟩ := finset_fold_min_pos Sneg (fun q ↦ |q 1|) fun q hq ↦ by
    rw [← Finset.mem_coe, hSneg_coe] at hq
    exact abs_pos.2 hq.2.ne
  let ε : ℝ := min (dMin / 2) ((Sneg.fold min 1 (fun q ↦ |q 1|)) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hdMin_pos) (half_pos hfold_pos)
  have hε_lt_dMin : ε < dMin := (min_le_left _ _).trans_lt (half_lt_self hdMin_pos)
  have hε_lt_crit : ∀ q ∈ Sneg, ε < |q 1| := fun q hq ↦
    (min_le_right _ _).trans_lt ((half_lt_self hfold_pos).trans_le (hfold_le q hq))
  let r : ℝ := (Real.sqrt (1 + ε ^ 2))⁻¹
  have hr_pos : 0 < r := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hr_lt : r < 1 := by
    dsimp [r]
    rw [inv_lt_one_iff₀]
    right
    rw [Real.lt_sqrt (by norm_num), one_pow]
    linarith [sq_pos_of_pos hε_pos]
  let gS : ℂ → ℂ := fun z ↦ euclideanFin2EquivComplex
    (southProjectedField hL α hα1 hper hreg p (euclideanFin2EquivComplex.symm z))
  have hgS_cont : Continuous gS :=
    euclideanFin2EquivComplex.continuous.comp
      ((continuous_southProjectedField hL α hα1 hper hreg p).comp
        euclideanFin2EquivComplex.symm.continuous)
  have hgS_zero : gS 0 = 0 := by simp [gS, southProjectedField_zero]
  let φS : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun q ↦ euclideanFin2EquivComplex (cylinderToPlaneSouth L q)
  have hφS_inj : Set.InjOn φS Sneg := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe] at hq₁ hq₂
    rw [← Finset.mem_coe, hSneg_coe] at hq₁ hq₂
    have hcyl : cylinderToPlaneSouth L q₁ = cylinderToPlaneSouth L q₂ :=
      euclideanFin2EquivComplex.injective heq
    have hnorm_eq : ‖cylinderToPlaneSouth L q₁‖ = ‖cylinderToPlaneSouth L q₂‖ := by rw [hcyl]
    rw [norm_cylinderToPlaneSouth, norm_cylinderToPlaneSouth] at hnorm_eq
    have hsq_eq : 1 + (q₁ 1) ^ 2 = 1 + (q₂ 1) ^ 2 := by
      have hinv := inv_injective hnorm_eq
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hinv
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have hq1_eq : q₁ 1 = q₂ 1 := by
      have hq1_neg := hq₁.2
      have hq2_neg := hq₂.2
      nlinarith
    have hcos_eq : Real.cos (2 * π * q₁ 0 / L) = Real.cos (2 * π * q₂ 0 / L) := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcyl
      simp only [cylinderToPlaneSouth_def, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
        hq1_eq] at h0
      exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne') h0
    have hsin_eq : Real.sin (2 * π * q₁ 0 / L) = Real.sin (2 * π * q₂ 0 / L) := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcyl
      simp only [cylinderToPlaneSouth_def, PiLp.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, smul_eq_mul, hq1_eq] at h1
      have hneg := mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne') h1
      linarith
    have hcp_eq : circleParam L (q₁ 0) = circleParam L (q₂ 0) := by
      apply Circle.ext
      rw [circleParam_def, circleParam_def, Circle.coe_exp, Circle.coe_exp,
        Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      apply Complex.ext <;> simp [hcos_eq, hsin_eq]
    have hs_eq : q₁ 0 = q₂ 0 :=
      circleParam_injOn_Ico hL hq₁.1.1 hq₂.1.1 hcp_eq
    ext i; fin_cases i
    · exact hs_eq
    · exact hq1_eq
  let Z : Finset ℂ := insert 0 (Sneg.image φS)
  have hzero_not_mem : (0 : ℂ) ∉ Sneg.image φS := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro q _ h0
    have hnorm := congrArg norm h0
    simp only [φS, euclideanFin2EquivComplex.norm_map, norm_zero] at hnorm
    exact (norm_cylinderToPlaneSouth_pos L q).ne' hnorm
  have hZ_mem : ∀ z ∈ Z, gS z = 0 ∧ ‖z‖ < r := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz_im
    · exact ⟨hgS_zero, by simpa using hr_pos⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz_im
      have hq_lt := hε_lt_crit q hq
      rw [← Finset.mem_coe, hSneg_coe] at hq
      refine ⟨?_, ?_⟩
      · have hV0 : southProjectedField hL α hα1 hper hreg p (cylinderToPlaneSouth L q) = 0 := by
          rw [southProjectedField_cylinderToPlaneSouth hL α hα1 hper hreg p hq.2, hq.1.2, map_zero,
            smul_zero]
        simpa [gS, φS] using congrArg euclideanFin2EquivComplex hV0
      · simp only [φS, euclideanFin2EquivComplex.norm_map, norm_cylinderToPlaneSouth]
        dsimp [r]
        rw [inv_lt_inv₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity)),
          Real.sqrt_lt_sqrt_iff (by positivity)]
        have hsq : ε ^ 2 < (q 1) ^ 2 :=
          sq_lt_sq.2 (by rwa [abs_of_pos hε_pos])
        linarith
  have hZ_complete : ∀ z : ℂ, gS z = 0 → ‖z‖ ≤ r → z ∈ Z := by
    intro z hgz hzr
    by_cases hz0 : z = 0
    · exact Finset.mem_insert.2 (Or.inl hz0)
    · apply Finset.mem_insert.2 ∘ Or.inr
      let w : EuclideanSpace ℝ (Fin 2) := euclideanFin2EquivComplex.symm z
      have hw_ne : w ≠ 0 :=
        fun h ↦ hz0 (by simpa [w] using congrArg euclideanFin2EquivComplex h)
      have hw_norm_le : ‖w‖ ≤ r := by simpa [w] using hzr
      have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
      let ρw : ℝ := -(Real.sqrt (1 - ‖w‖ ^ 2) / ‖w‖)
      have hρw_neg : ρw < 0 := by
        have hsr_pos : 0 < Real.sqrt (1 - ‖w‖ ^ 2) :=
          Real.sqrt_pos.2 (by nlinarith [hw_norm_le, hr_lt])
        exact neg_lt_zero.2 (div_pos hsr_pos hw_norm_pos)
      obtain ⟨s, hs⟩ := circleParam_surjective hL
        (Circle.conjHomeomorph (unitCircleOfNeZero z hz0))
      obtain ⟨kInt, hs₀_mem⟩ := shift_into_Ico hL s
      let s₀ : ℝ := s - kInt * L
      have hs₀_cp : circleParam L s₀ = circleParam L s := by
        have hper_cp : Function.Periodic (circleParam L) L := circleParam_add_period hL
        have h1 : circleParam L (s₀ + kInt * L) = circleParam L s₀ := hper_cp.int_mul kInt s₀
        have heq : s₀ + kInt * L = s := by dsimp [s₀]; ring
        rw [heq] at h1
        exact h1.symm
      let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s₀, ρw]
      have hw_eq : w = cylinderToPlaneSouth L q := by
        have hsr_w : Real.sqrt (1 + ρw ^ 2) = ‖w‖⁻¹ := by
          rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (inv_nonneg.2 hw_norm_pos.le),
            Real.sq_sqrt (by positivity), inv_pow]
          dsimp [ρw]
          rw [neg_sq, div_pow, Real.sq_sqrt (by nlinarith [hw_norm_le, hr_lt])]
          field_simp [hw_norm_pos.ne']
          ring
        ext i
        have hz_eq := congrArg (fun u : Circle ↦ (u : ℂ)) (hs₀_cp.trans hs).symm
        rw [Circle.coe_conjHomeomorph_apply, coe_unitCircleOfNeZero] at hz_eq
        fin_cases i
        · change w 0 = _
          have hre := congrArg Complex.re hz_eq
          simp only [Complex.conj_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, circleParam_def, Circle.coe_exp,
            Complex.exp_ofReal_mul_I_re] at hre
          simp only [cylinderToPlaneSouth_def, q, Fin.zero_eta, Matrix.cons_val_zero,
            Matrix.cons_val_one, hsr_w, inv_inv, PiLp.smul_apply, smul_eq_mul]
          have hw0 : z.re = w 0 := rfl
          rw [← hw0]
          have : ‖z‖ = ‖w‖ := by simp [w]
          rw [this] at hre
          field_simp [hw_norm_pos.ne'] at hre ⊢
          linarith
        · change w 1 = _
          have him := congrArg Complex.im hz_eq
          simp only [Complex.conj_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, circleParam_def, Circle.coe_exp,
            Complex.exp_ofReal_mul_I_im] at him
          simp only [cylinderToPlaneSouth_def, q, Fin.mk_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, hsr_w, inv_inv, PiLp.smul_apply, smul_eq_mul]
          have hw1 : z.im = w 1 := rfl
          rw [← hw1]
          have : ‖z‖ = ‖w‖ := by simp [w]
          rw [this] at him
          field_simp [hw_norm_pos.ne'] at him ⊢
          linarith
      have hV0 : southProjectedField hL α hα1 hper hreg p w = 0 :=
        euclideanFin2EquivComplex.injective (by simpa [gS, w] using hgz)
      rw [hw_eq, southProjectedField_cylinderToPlaneSouth hL α hα1 hper hreg p hρw_neg,
        smul_eq_zero] at hV0
      have hF0 : planarNormalMap α p q = 0 := by
        rcases hV0 with hnorm0 | hlin0
        · exact absurd hnorm0 (norm_cylinderToPlaneSouth_pos L _).ne'
        · have hdet_ne := (det_cylinderToPlaneSouthFDeriv_pos hL (q := q) hρw_neg).ne'
          let e := clEquivOfDetNeZeroCurve (cylinderToPlaneSouthFDeriv L q) hdet_ne
          calc
            planarNormalMap α p q
              = e.symm (e (planarNormalMap α p q)) := (e.symm_apply_apply _).symm
            _ = e.symm 0 := congrArg e.symm hlin0
            _ = 0 := map_zero e.symm
      refine Finset.mem_image.2 ⟨q, ?_, ?_⟩
      · rw [← Finset.mem_coe, hSneg_coe]
        exact ⟨⟨hs₀_mem, hF0⟩, hρw_neg⟩
      · exact euclideanFin2EquivComplex.symm.injective (by simpa [φS, w] using hw_eq.symm)
  have hgr_ne : ∀ z : Circle, gS (r • (z : ℂ)) ≠ 0 := by
    intro z h0
    have hmem := hZ_complete (r • (z : ℂ)) h0 (by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, Circle.norm_coe, mul_one])
    have hlt := (hZ_mem (r • (z : ℂ)) hmem).2
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, Circle.norm_coe, mul_one] at hlt
    exact lt_irrefl r hlt
  let u' : C(Circle, Circle) :=
    normalizeCircleMap (fun z : Circle ↦ gS (r • (z : ℂ)))
      (hgS_cont.comp ((continuous_const : Continuous fun _ : Circle ↦ r).smul
        (continuous_subtype_val : Continuous fun z : Circle ↦ (z : ℂ)))) hgr_ne
  have hball := ballDegree_eq_sum_planarPoincareIndex hgS_cont hr_pos hZ_mem hZ_complete u'
    (fun w ↦ by simp [u', coe_normalizeCircleMap_apply])
  rw [Finset.sum_insert hzero_not_mem, Finset.sum_image hφS_inj] at hball
  let SnegMin : Finset (EuclideanSpace ℝ (Fin 2)) :=
    Sneg.filter fun q ↦ 0 < 1 - q 1 * planarSignedCurvature α (q 0)
  let SnegMax : Finset (EuclideanSpace ℝ (Fin 2)) :=
    Sneg.filter fun q ↦ ¬ 0 < 1 - q 1 * planarSignedCurvature α (q 0)
  have hSnegMin_coe : (SnegMin : Set (EuclideanSpace ℝ (Fin 2))) = negRhoCritMinSet L α p := by
    ext q
    have hq_iff : q ∈ Sneg ↔ q ∈ normalCritSet L α p ∧ q 1 < 0 := by
      rw [← Finset.mem_coe, hSneg_coe]; rfl
    simp only [SnegMin, Finset.mem_coe, Finset.mem_filter, hq_iff, negRhoCritMinSet_def,
      normalCritMinSet_def, Set.mem_ofPred_eq]
    tauto
  have hSnegMax_coe : (SnegMax : Set (EuclideanSpace ℝ (Fin 2))) = negRhoCritMaxSet L α p := by
    ext q
    have hq_iff : q ∈ Sneg ↔ q ∈ normalCritSet L α p ∧ q 1 < 0 := by
      rw [← Finset.mem_coe, hSneg_coe]; rfl
    simp only [SnegMax, Finset.mem_coe, Finset.mem_filter, hq_iff, negRhoCritMaxSet_def,
      normalCritMaxSet_def, Set.mem_ofPred_eq, not_lt]
    refine ⟨fun ⟨⟨hq_crit, hq1⟩, hle⟩ ↦ ⟨⟨hq_crit, lt_of_le_of_ne hle (hnondeg q hq_crit.2)⟩, hq1⟩,
      fun ⟨⟨hq_crit, hlt⟩, hq1⟩ ↦ ⟨⟨hq_crit, hq1⟩, le_of_lt hlt⟩⟩
  have hSneg_sum :
      ∑ q ∈ Sneg, planarPoincareIndex gS hgS_cont (φS q) =
        ((negRhoCritMinSet L α p).ncard : ℤ) - ((negRhoCritMaxSet L α p).ncard : ℤ) := by
    have hidx_q : ∀ q ∈ Sneg, planarPoincareIndex gS hgS_cont (φS q) =
        planarPoincareIndexR2 (planarNormalMap α p)
          (continuous_planarNormalMap hα1 hreg p) q := by
      intro q hq
      rw [← Finset.mem_coe, hSneg_coe] at hq
      have hdet_q : (planarNormalMapFDeriv α q).det ≠ 0 := by
        rw [det_planarNormalMapFDeriv_of_norm_deriv_eq_one (hunit (q 0))]
        exact hnondeg q hq.1.2
      have h1 := planarPoincareIndexR2_southProjectedField_of_crit hL α hα hper hreg p q
        hq.2 hq.1.2 hdet_q
      simpa [planarPoincareIndexR2_def, gS, φS] using h1
    rw [Finset.sum_congr rfl hidx_q, ← Finset.sum_filter_add_sum_filter_not Sneg
      (fun q ↦ 0 < 1 - q 1 * planarSignedCurvature α (q 0))]
    have hmin_sum : ∑ q ∈ SnegMin, planarPoincareIndexR2 (planarNormalMap α p)
        (continuous_planarNormalMap hα1 hreg p) q = (SnegMin.card : ℤ) := by
      have h1 := Finset.sum_congr rfl fun q (hq : q ∈ SnegMin) ↦
        hidx_min q (by rw [← Finset.mem_coe, hSnegMin_coe] at hq; exact hq.1)
      rw [h1, Finset.sum_const]
      simp
    have hmax_sum : ∑ q ∈ SnegMax, planarPoincareIndexR2 (planarNormalMap α p)
        (continuous_planarNormalMap hα1 hreg p) q = -(SnegMax.card : ℤ) := by
      have h1 := Finset.sum_congr rfl fun q (hq : q ∈ SnegMax) ↦
        hidx_max q (by rw [← Finset.mem_coe, hSnegMax_coe] at hq; exact hq.1)
      rw [h1, Finset.sum_const]
      simp
    change ∑ q ∈ SnegMin, _ + ∑ q ∈ SnegMax, _ = _
    rw [hmin_sum, hmax_sum, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset, hSnegMin_coe,
      hSnegMax_coe]
    ring
  have hiS_zero : planarPoincareIndex gS hgS_cont 0 = 1 - rotationIndex hL α hα1 hper hreg := by
    have h1 := (theorem_two_pole_indices hL α hα1 hper hreg p).2
    simpa [planarPoincareIndexR2_def, gS] using h1
  rw [hiS_zero, hSneg_sum] at hball
  let γS : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![s, -ε]
  have hγS_cont : Continuous γS := by
    have heq : γS = fun s ↦
        s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          (-ε) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext s i; fin_cases i <;> simp [γS, EuclideanSpace.basisFun_apply]
    rw [heq]
    exact (continuous_id.smul continuous_const).add continuous_const
  have hγS_per : ∀ s, γS (s + L) = WithLp.toLp 2 ![γS s 0 + L, γS s 1] := fun s ↦ by
    ext i; fin_cases i <;> simp [γS]
  have hγS_neg : ∀ s, γS s 1 < 0 := fun _ ↦ neg_lt_zero.2 hε_pos
  have hF_norm_pos : ∀ s : ℝ, 0 < ‖planarNormalMap α p (γS s)‖ := by
    intro s
    have htri := norm_sub_norm_le (α s - p) (ε • planarUnitNormal α s)
    have heq : (α s - p) - ε • planarUnitNormal α s = planarNormalMap α p (γS s) := by
      simp [planarNormalMap_apply, γS]
      abel
    rw [heq, norm_smul, Real.norm_of_nonneg hε_pos.le, norm_planarUnitNormal (hreg s), mul_one]
      at htri
    have hd := hdMin_le s
    linarith
  have hFS_ne : ∀ z : Circle, circleNormalMap hL α hα1 hper hreg p z (-ε) ≠ 0 := by
    intro z h0
    obtain ⟨s, rfl⟩ := circleParam_surjective hL z
    rw [circleNormalMap_circleParam] at h0
    have hpos := hF_norm_pos s
    rw [h0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  let uS : C(Circle, Circle) :=
    normalizePlanarCircleMap (fun z : Circle ↦ circleNormalMap hL α hα1 hper hreg p z (-ε))
      (by
        have heq : (fun z : Circle ↦ circleNormalMap hL α hα1 hper hreg p z (-ε)) =
            fun z : Circle ↦ aC z - p + (-ε) • nC z := by
          ext z; simp only [circleNormalMap_def]; dsimp only [aC, nC]; abel_nf
        rw [heq]
        exact (aC.continuous.sub continuous_const).add
          ((continuous_const : Continuous fun _ : Circle ↦ -ε).smul nC.continuous))
      hFS_ne
  let u'Conj : C(Circle, Circle) :=
    ⟨fun z ↦ u' (Circle.conjHomeomorph z), u'.continuous.comp Circle.conjHomeomorph.continuous⟩
  let h'S : C(Circle, Circle) :=
    ContinuousMap.const Circle
        (unitCircleOfNeZero (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero)) *
      (Circle.conjHomeomorph : C(Circle, Circle))
  let k : C(Circle, Circle) := ⟨fun _ ↦ 1, continuous_const⟩
  have hu'Conj_deg : u'Conj.circleDegree = -u'.circleDegree := by
    have heq : u'Conj = u'.comp (Circle.conjHomeomorph : C(Circle, Circle)) := rfl
    rw [heq, ContinuousMap.circleDegree_comp, ContinuousMap.circleDegree_conjHomeomorph,
      mul_neg_one]
  have hu'Conj_rel : u'Conj.circleDegree = relCircleDegree u'Conj k := by
    rw [relCircleDegree_def]
    congr 1
    ext z
    simp [k]
  have hh'Sk : relCircleDegree h'S k = -1 := by
    rw [relCircleDegree_def]
    have hmul : h'S / k = h'S := by
      ext z
      change ((h'S z : Circle) : ℂ) / ((k z : Circle) : ℂ) = (h'S z : ℂ)
      simp [k]
    rw [hmul, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const,
      ContinuousMap.circleDegree_conjHomeomorph, zero_add]
  have hconj_val : ∀ s : ℝ, (Circle.conjHomeomorph (circleParam L s) : ℂ) =
      Real.cos (2 * π * s / L) - Real.sin (2 * π * s / L) * Complex.I := fun s ↦ by
    rw [Circle.coe_conjHomeomorph_apply, circleParam_def, Circle.coe_exp,
      Complex.exp_ofReal_mul_I, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  have hlem1S := lemma_one_relCircleDegree_proj_south hL hL γS hγS_cont hγS_per hγS_neg uS k
    u'Conj h'S
    (fun s ↦ by
      have hcyl_eq : euclideanFin2EquivComplex.symm
          (r • (Circle.conjHomeomorph (circleParam L s) : ℂ)) =
          cylinderToPlaneSouth L (γS s) := by
        rw [hconj_val s]
        ext i; fin_cases i <;>
          simp [cylinderToPlaneSouth_def, γS, r, -Complex.ofReal_cos, -Complex.ofReal_sin]
      have hu_arg : euclideanFin2EquivComplex.symm (uS (circleParam L s) : ℂ) =
          (‖planarNormalMap α p (γS s)‖⁻¹ : ℝ) • planarNormalMap α p (γS s) := by
        rw [coe_normalizePlanarCircleMap_apply, circleNormalMap_circleParam,
          map_smul, LinearIsometryEquiv.symm_apply_apply]
      have hV_eq : gS (r • (Circle.conjHomeomorph (circleParam L s) : ℂ)) =
          r * euclideanFin2EquivComplex
            (cylinderToPlaneSouthFDeriv L (γS s) (planarNormalMap α p (γS s))) := by
        dsimp only [gS]
        rw [hcyl_eq, southProjectedField_cylinderToPlaneSouth hL α hα1 hper hreg p
          (neg_lt_zero.2 hε_pos), norm_cylinderToPlaneSouth, map_smul, Complex.real_smul]
        congr 1
        simp [γS, r]
      have hA_eq : cylinderToPlaneSouthFDeriv L (γS s)
          (euclideanFin2EquivComplex.symm (uS (circleParam L s) : ℂ)) =
          (‖planarNormalMap α p (γS s)‖⁻¹ : ℝ) •
            cylinderToPlaneSouthFDeriv L (γS s) (planarNormalMap α p (γS s)) := by
        rw [hu_arg, map_smul]
      change (u' (Circle.conjHomeomorph (circleParam L s)) : ℂ) = _
      rw [coe_normalizeCircleMap_apply, hV_eq, hA_eq, map_smul, norm_smul, norm_mul,
        Complex.norm_of_nonneg hr_pos.le,
        Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        euclideanFin2EquivComplex.norm_map,
        mul_inv, mul_inv, Complex.real_smul, Complex.real_smul]
      push_cast
      have hn1 : ‖planarNormalMap α p (γS s)‖ ≠ 0 := (hF_norm_pos s).ne'
      have hn2 : ‖cylinderToPlaneSouthFDeriv L (γS s) (planarNormalMap α p (γS s))‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        intro h0
        have hdet_ne := (det_cylinderToPlaneSouthFDeriv_pos hL (hγS_neg s)).ne'
        let e := clEquivOfDetNeZeroCurve (cylinderToPlaneSouthFDeriv L (γS s)) hdet_ne
        have hF0 : planarNormalMap α p (γS s) = 0 := by
          calc
            planarNormalMap α p (γS s)
              = e.symm (e (planarNormalMap α p (γS s))) := (e.symm_apply_apply _).symm
            _ = e.symm 0 := congrArg e.symm h0
            _ = 0 := map_zero e.symm
        rw [hF0, norm_zero] at hn1; exact hn1 rfl
      field_simp [hr_pos.ne', hn1, hn2]
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, one_div,
        mul_inv_cancel₀ hn1, Complex.ofReal_one, one_mul])
    (fun s ↦ by
      have hk_arg : euclideanFin2EquivComplex.symm (k (circleParam L s) : ℂ) =
          EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
        ext i; fin_cases i <;> simp [k, EuclideanSpace.basisFun_apply]
      have hAe0 : cylinderToPlaneSouthFDeriv L (γS s) (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
          ((2 * π / L) * r) •
            WithLp.toLp 2 ![-Real.sin (2 * π * s / L), -Real.cos (2 * π * s / L)] := by
        ext i; fin_cases i <;>
          simp [cylinderToPlaneSouthFDeriv_apply, γS, r, EuclideanSpace.basisFun_apply]
      have hc_pos : 0 < (2 * π / L) * r := mul_pos (div_pos Real.two_pi_pos hL) hr_pos
      have hvec_norm : ‖(WithLp.toLp 2 ![-Real.sin (2 * π * s / L), -Real.cos (2 * π * s / L)] :
          EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
          sq_abs]
        linear_combination Real.sin_sq_add_cos_sq (2 * π * s / L)
      rw [hk_arg, hAe0, norm_smul, Real.norm_of_nonneg hc_pos.le, hvec_norm, mul_one,
        map_smul, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one, one_mul]
      change (unitCircleOfNeZero (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero) : ℂ) *
          (Circle.conjHomeomorph (circleParam L s) : ℂ) = _
      rw [coe_unitCircleOfNeZero, norm_neg, norm_I, inv_one, one_smul, hconj_val s]
      apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin])
  have huSk : relCircleDegree uS k = uS.circleDegree := by
    rw [relCircleDegree_def]
    congr 1
    ext z
    simp [k]
  have huS_eq_wα : uS.circleDegree = windingIndex hL α hα.continuous hper p hp_curve := by
    let wMap : C(Circle, Circle) :=
      normalizePlanarCircleMap (fun z : Circle ↦ aC z - p)
        (aC.continuous.sub continuous_const) fun z h0 ↦ by
          obtain ⟨s, rfl⟩ := circleParam_surjective hL z
          rw [periodicToCircle_circleParam] at h0
          exact hp_curve s (sub_eq_zero.1 h0)
    have hwMap_deg : wMap.circleDegree = windingIndex hL α hα.continuous hper p hp_curve := by
      rw [windingIndex_eq_circleDegree_normalize hL α hα.continuous hper p hp_curve]
    rw [← hwMap_deg]
    refine circleDegree_eq_of_not_antipodal_curve uS wMap fun z ↦ ?_
    intro hant
    have hsum_zero : (uS z : ℂ) + (wMap z : ℂ) = 0 := hant
    obtain ⟨s, rfl⟩ := circleParam_surjective hL z
    rw [coe_normalizePlanarCircleMap_apply, coe_normalizePlanarCircleMap_apply,
      circleNormalMap_circleParam, periodicToCircle_circleParam] at hsum_zero
    have hvec_zero : (‖planarNormalMap α p (WithLp.toLp 2 ![s, -ε])‖⁻¹ : ℝ) •
        planarNormalMap α p (WithLp.toLp 2 ![s, -ε]) +
        (‖α s - p‖⁻¹ : ℝ) • (α s - p) = 0 :=
      euclideanFin2EquivComplex.injective (by simpa using hsum_zero)
    have hF_neg : planarNormalMap α p (WithLp.toLp 2 ![s, -ε]) =
        (-(‖planarNormalMap α p (WithLp.toLp 2 ![s, -ε])‖ / ‖α s - p‖)) • (α s - p) := by
      have h1 : (‖planarNormalMap α p (WithLp.toLp 2 ![s, -ε])‖⁻¹ : ℝ) •
          planarNormalMap α p (WithLp.toLp 2 ![s, -ε]) =
          -((‖α s - p‖⁻¹ : ℝ) • (α s - p)) := eq_neg_of_add_eq_zero_left hvec_zero
      calc
        planarNormalMap α p (WithLp.toLp 2 ![s, -ε])
          = ‖planarNormalMap α p (WithLp.toLp 2 ![s, -ε])‖ •
              ((‖planarNormalMap α p (WithLp.toLp 2 ![s, -ε])‖⁻¹ : ℝ) •
                planarNormalMap α p (WithLp.toLp 2 ![s, -ε])) := by
            rw [smul_smul, mul_inv_cancel₀ (hF_norm_pos s).ne', one_smul]
        _ = (-(‖planarNormalMap α p (WithLp.toLp 2 ![s, -ε])‖ / ‖α s - p‖)) • (α s - p) := by
            rw [h1, smul_neg, smul_smul, div_eq_mul_inv, neg_smul]
    have hdiff : planarNormalMap α p (WithLp.toLp 2 ![s, -ε]) - (α s - p) =
        (-ε) • planarUnitNormal α s := by
      simp [planarNormalMap_apply]
    have hnorm_diff : ‖planarNormalMap α p (WithLp.toLp 2 ![s, -ε]) - (α s - p)‖ = ε := by
      rw [hdiff, norm_smul, norm_neg, Real.norm_of_nonneg hε_pos.le,
        norm_planarUnitNormal (hreg s), mul_one]
    have hnorm_diff2 : ‖planarNormalMap α p (WithLp.toLp 2 ![s, -ε]) - (α s - p)‖ =
        ‖planarNormalMap α p (WithLp.toLp 2 ![s, -ε])‖ + ‖α s - p‖ := by
      have hsub : planarNormalMap α p (WithLp.toLp 2 ![s, -ε]) - (α s - p) =
          (-(‖planarNormalMap α p (WithLp.toLp 2 ![s, -ε])‖ / ‖α s - p‖ + 1)) • (α s - p) := by
        calc
          planarNormalMap α p (WithLp.toLp 2 ![s, -ε]) - (α s - p)
            = (-(‖planarNormalMap α p (WithLp.toLp 2 ![s, -ε])‖ / ‖α s - p‖)) • (α s - p) -
                (α s - p) := congrArg (fun v ↦ v - (α s - p)) hF_neg
          _ = (-(‖planarNormalMap α p (WithLp.toLp 2 ![s, -ε])‖ / ‖α s - p‖ + 1)) • (α s - p) := by
              module
      have hne : ‖α s - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hp_curve s))
      have hpos : 0 < ‖planarNormalMap α p (WithLp.toLp 2 ![s, -ε])‖ / ‖α s - p‖ + 1 := by
        have := div_pos (hF_norm_pos s) (norm_pos_iff.2 (sub_ne_zero.2 (hp_curve s)))
        linarith
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hpos, add_mul,
        div_mul_cancel₀ _ hne, one_mul]
    have hd := hdMin_le s
    have hF_nn := norm_nonneg (planarNormalMap α p (WithLp.toLp 2 ![s, -ε]))
    linarith
  have hneg_eq :
      -u'.circleDegree = windingIndex hL α hα.continuous hper p hp_curve + (-1) := by
    rw [← hu'Conj_deg, hu'Conj_rel, lemma_one_relCircleDegree_add u'Conj k h'S, hlem1S, huSk,
      huS_eq_wα, hh'Sk]
  linarith

/-- For a closed, unit-speed, `C²`, `L`-periodic (`0 < L`) plane curve `α` with positive
curvature (`0 < κ(s)`) avoiding `p` and whose evolute avoids `p`,
`w^α_p = r^α - m_p`, where `m_p = (negNormalSegmentSet L α p).ncard` is the number of normal
segments with `ρ < 0` through `p`. -/
theorem theorem_four_curve_winding {L : ℝ} (hL : 0 < L)
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} (hα : ContDiff ℝ 2 α) (hper : Function.Periodic α L)
    (hunit : ∀ s, ‖deriv α s‖ = 1)
    (hκ : ∀ s, 0 < planarSignedCurvature α s)
    {p : EuclideanSpace ℝ (Fin 2)} (hp_curve : ∀ s, α s ≠ p) (hp_ev : ∀ s, planarEvolute α s ≠ p) :
    let hα1 := hα.of_le (by norm_num)
    let hreg := fun s ↦ norm_ne_zero_iff.1 (by rw [hunit s]; exact one_ne_zero)
    windingIndex hL α hα.continuous hper p hp_curve =
      rotationIndex hL α hα1 hper hreg - ((negNormalSegmentSet L α p).ncard : ℤ) := by
  intro hα1 hreg
  have hnondeg : ∀ q : EuclideanSpace ℝ (Fin 2), planarNormalMap α p q = 0 →
      1 - q 1 * planarSignedCurvature α (q 0) ≠ 0 := by
    intro q hcrit hzero
    have hmul : q 1 * planarSignedCurvature α (q 0) = 1 := by linarith
    have hrho : q 1 = (planarSignedCurvature α (q 0))⁻¹ := eq_inv_of_mul_eq_one_left hmul
    have hq_eq : q = WithLp.toLp 2 ![q 0, (planarSignedCurvature α (q 0))⁻¹] := by
      ext i; fin_cases i
      · rfl
      · exact hrho
    rw [hq_eq, planarNormalMap_eq_planarEvolute_sub] at hcrit
    exact hp_ev (q 0) (sub_eq_zero.1 hcrit)
  have hmain := signed_curvature_winding_index hL hα hper hunit hp_curve hnondeg
  rw [negRhoCritMaxSet_eq_empty_of_pos hκ p,
    negRhoCritMinSet_eq_negNormalSegmentSet_of_pos hκ p, Set.ncard_empty] at hmain
  simpa using hmain

end NormalSegmentsAndTheoremFour

end Papers.arxiv_2209_04279
