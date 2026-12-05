module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.RedundancyAndTraditional
public import Papers.arxiv_2207_07865.SectionClassification
import Mathlib.Tactic.FinCases

/-!
# Section 6.4.1: Non-Steep Parabolas, Counterexample, and Sharp Repairs

This module formalizes the general Section 6.4.1 (`taxicab-conic-sections.tex:1494`) analysis of
non-steep cone-slice parabolas in *A new perspective on taxicab conic sections* (`arXiv:2207.07865`)
under standard Lean axioms.

## Main declarations

* `transSteepParabolaA`, `transSteepParabola_a`, `transSteepParabolaSection`: counterexample
  parameters `A = (1, 4, 1)`, `a = (1, 0, 1)`, `κ = 1`, proving that `a` is transitionally steep
  (not steep), `C ∩ S` is a focus-directrix parabola with parallel rays in direction `(0, 1, 0)`
  and non-vertical edge slopes `-5 / 8` and `3 / 8` differing by `1`, together with
  `not_forall_not_steep_parabola_slope_diff_ne_one`.
* `shallow_parabola_slope_diff_eq_inv`, `shallow_parabola_nonvacuity_witness`: sharp general
  formula for `0`-dominant shallow lines (`Dominates a 0`, i.e., `1 + |a 1| < |a 0|`) yielding a
  parabola with vertical parallel rays along `x₁`: on the finite-vertex side of `ρ^2` (where
  `0 ≤ σ · (x 1 - (a 1 / a 0) * x 0)` with `σ = (if σa * A 1 < 0 then 1 else -1)`), the two
  non-vertical edges across `x 0 = a 0` have slopes `m₁, m₂` with `|m₂ - m₁| = 1 / |a 0| < 1`
  (`≠ 1`), witnessed by `A = (1, 4, 1)`, `a = (2, 0, 1)`, `κ = 1`.
* `axis_shallow_parabola_slope_diff_eq_abs`, `axis_shallow_parabola_nonvacuity_witness`: sharp
  general formula for axis-aligned `1`-dominant shallow lines (`a 0 = 0`, `1 < |a 1|`) yielding
  a parabola with vertical parallel rays along `x₁`: on the finite-vertex side of `ρ^0`
  (`0 ≤ σ · (x 1 - a 1)`), the two non-vertical edges across `x 0 = 0` have slopes `m₁, m₂` with
  `|m₂ - m₁| = |a 1| > 1` (`≠ 1`), witnessed by `A = (0, 2, 1)`, `a = (0, 2, 1)`, `κ = 1 / 2`.
* `intermediate_parabola_vertex_counts`, `intermediate_parabola_five_vertices_of_unique_inf`,
  `intermediate_parabola_five_vertices`, `intermediate_parabola_five_vertices_witness`: for any
  intermediate non-horizontal line `a`, any nondegenerate parabola has at least `4` finite vertices
  and at most `2` infinite vertices (`5` finite and `1` infinite whenever a unique active
  reference line carries an infinite vertex), witnessed concretely by `a = (3 / 4, 3 / 4, 1)`,
  `A = (1 / 4, 1, 1)`, `κ = 1`.

## Source correspondence

* Section 6.4.1 (`taxicab-conic-sections.tex:1494`): counterexample to the literal
  "if `ℓ` is not steep" slope-difference-not-1 remark and sharp general repairs for genuinely
  shallow (`0`-dominant and axis-aligned `1`-dominant) and intermediate defining lines.

## Formalization notes

* `taxicab-conic-sections.tex:1494`: see `Papers/arxiv_2207_07865/README.md`
  (`## Formalization Notes`, item 3) for the transitionally steep counterexample and sharp general
  repairs formalized in this module.
-/

public section

namespace Papers.arxiv_2207_07865

open Metric Set

section SharedHelpers

private lemma isConnected_closedRay_local (p v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsConnected (closedRay p v) := by
  have heq : closedRay p v = (fun t : ℝ ↦ p + t • v) '' Ici 0 := by
    ext x; simp only [mem_closedRay_iff, mem_image, mem_Ici]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩⟩
  rw [heq]; exact isConnected_Ici.image _ (by fun_prop)

private lemma isConnected_segment_local (p q : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsConnected (segment ℝ p q) :=
  ⟨⟨p, left_mem_segment ℝ p q⟩, (convex_segment p q).isPreconnected⟩

/-- On any connected nondegenerate non-horizontal cone section, `coneLinearVal A x` has the
same sign as `coneLinearVal A a` at every point `x ∈ C(ℓ_a, P_A, κ) ∩ S`. -/
private lemma sign_coneLinearVal_eq_on_nonhyperbola {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {κ : ℝ} (ha2 : a 2 = 1) (hA : A ≠ 0) (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    (hconn : IsConnected (taxicabCone a A κ ∩ slicingPlane))
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∈ taxicabCone a A κ ∩ slicingPlane) :
    (if 0 < coneLinearVal A a then (1 : ℝ) else -1) * coneLinearVal A x = |coneLinearVal A x| := by
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  have hq : 0 < planeMaxNorm A / κ := div_pos hM hκ
  let σa : ℝ := if 0 < coneLinearVal A a then 1 else -1
  have hσa_ne : σa ≠ 0 := by dsimp [σa]; split_ifs <;> norm_num
  have hσa_pos : 0 < σa * coneLinearVal A a := by
    rcases lt_or_gt_of_ne hD with hn | hp
    · rw [show σa = -1 from ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hn.le)),
        neg_one_mul]
      linarith
    · rw [show σa = 1 from ite_eq_left_iff.mpr (fun h ↦ absurd hp h), one_mul]; exact hp
  have hs_L_ne : ∀ y ∈ taxicabCone a A κ ∩ slicingPlane, coneLinearVal A y ≠ 0 := fun y hy hz ↦ by
    obtain ⟨i₁, i₂, d₁, d₂, hadj, t₁, t₂, ht₁, ht₂, rfl⟩ :=
      exists_activeWedge_mem_of_mem_slicingPlane ha2 hy.2
    have hc := mem_taxicabCone_iff.mp hy.1
    rw [infDist_activeWedge ha2 hadj ht₁ ht₂, infDist_taxicabPlane_eq_div_planeMaxNorm hA,
      hz, abs_zero, zero_div, mul_zero] at hc
    have ht0 : t₁ = 0 ∧ t₂ = 0 := ⟨by linarith, by linarith⟩
    simp only [ht0.1, ht0.2, zero_smul, add_zero] at hz
    exact hD hz
  have hact_seed : ∃ i₀ : Fin 3, IsActiveRefLine a i₀ := by
    by_cases h2 : IsActiveRefLine a 2
    · exact ⟨2, h2⟩
    · refine ⟨0, ?_⟩
      rw [isActiveRefLine_of_z_eq_one_iff ha2] at h2 ⊢; push Not at h2
      obtain ⟨k, hk, hk2⟩ := h2
      rw [← hk2] at hk
      intro m hm hm0
      rw [← hm0] at hm
      exact hm.1 hk
  obtain ⟨i₀, hact0⟩ := hact_seed
  let s₀ : Bool := decide (coneLinearVal A (refDirection a i₀) ≤ 0)
  have hsub0 : 0 < planeMaxNorm A / κ - signReal s₀ * coneLinearVal A (refDirection a i₀) := by
    rcases le_or_gt (coneLinearVal A (refDirection a i₀)) 0 with h | h <;>
      simp [s₀, h, not_le.mpr] <;> linarith
  have hfin0 : IsFiniteVertex a A κ i₀ s₀ := by
    rw [isFiniteVertex_def, vertexDenom_def]
    intro hz
    have hmul : signReal s₀ * (signReal s₀ * (planeMaxNorm A / κ) -
        coneLinearVal A (refDirection a i₀)) = 0 := by rw [hz, mul_zero]
    rw [mul_sub, ← mul_assoc, signReal_mul_self, one_mul] at hmul
    linarith
  have hv_mem : nonhorizontalVertex a A κ i₀ s₀ ∈ taxicabCone a A κ ∩ slicingPlane :=
    ⟨nonhorizontalVertex_mem_taxicabCone ha2 hA hκ hact0 hdeg hfin0,
      nonhorizontalVertex_mem_slicingPlane ha2 κ i₀ s₀⟩
  have hv_pos : 0 < σa * coneLinearVal A (nonhorizontalVertex a A κ i₀ s₀) := by
    rw [coneLinearVal_nonhorizontalVertex κ i₀ s₀ hfin0, vertexDenom_def]
    have hden_eq : signReal s₀ * (planeMaxNorm A / κ) - coneLinearVal A (refDirection a i₀) =
        signReal s₀ *
          (planeMaxNorm A / κ - signReal s₀ * coneLinearVal A (refDirection a i₀)) := by
      rw [mul_sub, ← mul_assoc, signReal_mul_self, one_mul]
    rw [hden_eq, show σa * (coneLinearVal A a * (signReal s₀ * (planeMaxNorm A / κ)) /
        (signReal s₀ * (planeMaxNorm A / κ - signReal s₀ * coneLinearVal A (refDirection a i₀)))) =
        (σa * coneLinearVal A a) * (planeMaxNorm A / κ) /
          (planeMaxNorm A / κ - signReal s₀ * coneLinearVal A (refDirection a i₀)) by
        field_simp [signReal_ne_zero s₀]]
    exact div_pos (mul_pos hσa_pos hq) hsub0
  have hcont : Continuous fun y : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ σa * coneLinearVal A y := by
    have : (fun y : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ σa * coneLinearVal A y) =
        fun y ↦ σa * (A 0 * y 0 + A 1 * y 1 + A 2 * y 2) := rfl
    rw [this]; fun_prop
  have hpos_x : 0 < σa * coneLinearVal A x := hconn.isPreconnected.subset_left_of_subset_union
    (isOpen_lt continuous_const hcont) (isOpen_lt hcont continuous_const)
    (disjoint_left.mpr fun _ (h1 : 0 < _) (h2 : _ < 0) ↦ lt_asymm h1 h2)
    (fun y hy ↦ (lt_or_gt_of_ne (mul_ne_zero hσa_ne (hs_L_ne y hy))).symm)
    ⟨_, hv_mem, hv_pos⟩ hx
  have hneg_x_false : ∀ {r : ℝ}, 0 < σa * r → σa * r = |r| := by
    intro r hr
    by_cases hDa : 0 < coneLinearVal A a
    · simp only [σa, hDa, ↓reduceIte, one_mul] at hr ⊢
      exact (abs_of_pos hr).symm
    · simp only [σa, hDa, ↓reduceIte, neg_one_mul] at hr ⊢
      exact (abs_of_neg (by linarith)).symm
  exact hneg_x_false hpos_x

end SharedHelpers

section TransitionallySteepCounterexample

/-- Defining plane `A = (1, 4, 1)` for the transitionally steep counterexample to
`taxicab-conic-sections.tex:1494`. -/
def transSteepParabolaA : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := mkVec3 1 4 1

theorem transSteepParabolaA_def : transSteepParabolaA = mkVec3 1 4 1 := by rfl

/-- Transitionally steep defining line `a = (1, 0, 1)` (`|a 0| + |a 1| = 1`, not steep). -/
def transSteepParabola_a : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := mkVec3 1 0 1

theorem transSteepParabola_a_def : transSteepParabola_a = mkVec3 1 0 1 := by rfl

/-- Cone-slice section `C(ℓ_{(1,0,1)}, P_{(1,4,1)}, 1) ∩ S`. -/
noncomputable def transSteepParabolaSection : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  taxicabCone transSteepParabola_a transSteepParabolaA 1 ∩ slicingPlane

theorem transSteepParabolaSection_def :
    transSteepParabolaSection =
      taxicabCone transSteepParabola_a transSteepParabolaA 1 ∩ slicingPlane := by rfl

private lemma mem_transSteepParabolaSection_iff {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ transSteepParabolaSection ↔
      x 2 = 1 ∧ 4 * (|x 0 - 1| + |x 1|) = |x 0 + 4 * x 1 + 1| := by
  have ha2 : transSteepParabola_a 2 = 1 := by simp [transSteepParabola_a_def]
  have ha_le : |transSteepParabola_a 0| + |transSteepParabola_a 1| ≤ 1 := by
    simp [transSteepParabola_a_def]
  have hAne : transSteepParabolaA ≠ 0 := fun hz ↦ by
    have := congrArg (· 0) hz; simp [transSteepParabolaA_def] at this
  have hM : planeMaxNorm transSteepParabolaA = 4 := by
    rw [planeMaxNorm_def, transSteepParabolaA_def]; norm_num
  rw [transSteepParabolaSection_def, mem_inter_iff, mem_taxicabCone_iff, mem_slicingPlane_iff]
  refine ⟨fun ⟨hxC, hx2⟩ ↦ ⟨hx2, ?_⟩, fun ⟨hx2, heq⟩ ↦ ⟨?_, hx2⟩⟩
  · rw [infDist_taxicabLine_eq_dist_of_steepOrTrans ha2 ha_le hx2,
      infDist_taxicabPlane_eq hAne, hM, dist_taxicab_fin3, transSteepParabola_a_def,
      transSteepParabolaA_def, hx2] at hxC
    simp only [mkVec3_zero, mkVec3_one, mkVec3_two, sub_zero, sub_self, abs_zero, add_zero,
      one_mul, mul_one] at hxC
    linarith
  · rw [infDist_taxicabLine_eq_dist_of_steepOrTrans ha2 ha_le hx2,
      infDist_taxicabPlane_eq hAne, hM, dist_taxicab_fin3, transSteepParabola_a_def,
      transSteepParabolaA_def, hx2]
    simp only [mkVec3_zero, mkVec3_one, mkVec3_two, sub_zero, sub_self, abs_zero, add_zero,
      one_mul, mul_one]
    linarith

/-- Explicit 4-piece union decomposition of `transSteepParabolaSection`: two vertical rays in
direction `(0, 1, 0)` at `x 0 = 3 / 5` and `x 0 = 5 / 3`, joined by two segments meeting at
`(1, -1 / 4, 1)` with slopes `-5 / 8` and `3 / 8`. -/
theorem transSteepParabolaSection_eq_union :
    transSteepParabolaSection =
      closedRay (mkVec3 (3 / 5) 0 1) (mkVec3 0 1 0) ∪
      segment ℝ (mkVec3 (3 / 5) 0 1) (mkVec3 1 (-1 / 4) 1) ∪
      segment ℝ (mkVec3 1 (-1 / 4) 1) (mkVec3 (5 / 3) 0 1) ∪
      closedRay (mkVec3 (5 / 3) 0 1) (mkVec3 0 1 0) := by
  ext x
  rw [mem_transSteepParabolaSection_iff]
  simp only [mem_union, mem_closedRay_iff, segment_eq_image, mem_image, mem_Icc]
  constructor
  · rintro ⟨hx2, heq⟩
    rcases le_total 0 (x 1) with hy | hy <;> rcases le_total (x 0) 1 with hx | hx
    · rw [abs_of_nonneg hy, abs_of_nonpos (by linarith : x 0 - 1 ≤ 0)] at heq
      rcases le_total 0 (x 0 + 4 * x 1 + 1) with hlin | hlin
      · rw [abs_of_nonneg hlin] at heq
        refine Or.inl (Or.inl (Or.inl ⟨x 1, hy, ?_⟩))
        ext i; fin_cases i <;> simp [hx2]; linarith
      · rw [abs_of_nonpos hlin] at heq; linarith
    · rw [abs_of_nonneg hy, abs_of_nonneg (by linarith : 0 ≤ x 0 - 1)] at heq
      rcases le_total 0 (x 0 + 4 * x 1 + 1) with hlin | hlin
      · rw [abs_of_nonneg hlin] at heq
        refine Or.inr ⟨x 1, hy, ?_⟩
        ext i; fin_cases i <;> simp [hx2]; linarith
      · rw [abs_of_nonpos hlin] at heq; linarith
    · rw [abs_of_nonpos hy, abs_of_nonpos (by linarith : x 0 - 1 ≤ 0)] at heq
      rcases le_total 0 (x 0 + 4 * x 1 + 1) with hlin | hlin
      · rw [abs_of_nonneg hlin] at heq
        refine Or.inl (Or.inl (Or.inr ⟨5 / 2 * (x 0 - 3 / 5), ⟨by linarith, by linarith⟩, ?_⟩))
        ext i; fin_cases i <;> simp [hx2] <;> linarith
      · rw [abs_of_nonpos hlin] at heq; linarith
    · rw [abs_of_nonpos hy, abs_of_nonneg (by linarith : 0 ≤ x 0 - 1)] at heq
      rcases le_total 0 (x 0 + 4 * x 1 + 1) with hlin | hlin
      · rw [abs_of_nonneg hlin] at heq
        refine Or.inl (Or.inr ⟨3 / 2 * (x 0 - 1), ⟨by linarith, by linarith⟩, ?_⟩)
        ext i; fin_cases i <;> simp [hx2] <;> linarith
      · rw [abs_of_nonpos hlin] at heq; linarith
  · rintro (((⟨t, ht, rfl⟩ | ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩) | ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩) | ⟨t, ht, rfl⟩) <;>
      refine ⟨by simp, ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_zero, mkVec3_one]
    · rw [abs_of_nonpos (by linarith : (3 / 5 + t * 0) - 1 ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ 0 + t * 1),
        abs_of_nonneg (by linarith : 0 ≤ (3 / 5 + t * 0) + 4 * (0 + t * 1) + 1)]; ring
    · rw [abs_of_nonpos (by linarith : ((1 - θ) * (3 / 5) + θ * 1) - 1 ≤ 0),
        abs_of_nonpos (by linarith : (1 - θ) * 0 + θ * (-1 / 4) ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ ((1 - θ) * (3 / 5) + θ * 1) +
          4 * ((1 - θ) * 0 + θ * (-1 / 4)) + 1)]; ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ ((1 - θ) * 1 + θ * (5 / 3)) - 1),
        abs_of_nonpos (by linarith : (1 - θ) * (-1 / 4) + θ * 0 ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ ((1 - θ) * 1 + θ * (5 / 3)) +
          4 * ((1 - θ) * (-1 / 4) + θ * 0) + 1)]; ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ (5 / 3 + t * 0) - 1),
        abs_of_nonneg (by linarith : 0 ≤ 0 + t * 1),
        abs_of_nonneg (by linarith : 0 ≤ (5 / 3 + t * 0) + 4 * (0 + t * 1) + 1)]; ring

/-- Counterexample to the literal remark in `taxicab-conic-sections.tex:1494`: for the
transitionally steep (non-steep) line `a = (1, 0, 1)`, plane `A = (1, 4, 1)`, and `κ = 1`, the
cone slice is a nondegenerate focus-directrix parabola whose vertical parallel rays lie in direction
`(0, 1, 0)` and whose two non-vertical edges have slopes `-5 / 8` and `3 / 8`, differing by `1`.
-/
theorem transSteepParabola_counterexample :
    let a := transSteepParabola_a
    let A := transSteepParabolaA
    let κ : ℝ := 1
    let m₁ : ℝ := -5 / 8
    let m₂ : ℝ := 3 / 8
    a 2 = 1 ∧ ¬ IsSteepLine a ∧ IsTransitionalLine a ∧ A ≠ 0 ∧ 0 < κ ∧
      IsNondegenerateCone A a ∧
      IsParabolaSection (taxicabCone a A κ ∩ slicingPlane) ∧
      taxicabCone a A κ ∩ slicingPlane = focusDirectrixConic a (planeSliceLine A) κ ∧
      (∀ t : ℝ, 0 ≤ t → mkVec3 (3 / 5) 0 1 + t • mkVec3 0 1 0 ∈
        taxicabCone a A κ ∩ slicingPlane) ∧
      (∀ t : ℝ, 0 ≤ t → mkVec3 (5 / 3) 0 1 + t • mkVec3 0 1 0 ∈
        taxicabCone a A κ ∩ slicingPlane) ∧
      (∀ x ∈ taxicabCone a A κ ∩ slicingPlane, x 1 ≤ 0 →
        (x 0 ≤ a 0 → x 1 = m₁ * (x 0 - 1) - 1 / 4) ∧
        (a 0 ≤ x 0 → x 1 = m₂ * (x 0 - 1) - 1 / 4)) ∧
      m₂ - m₁ = 1 := by
  intro a A κ m₁ m₂
  have ha2 : a 2 = 1 := by simp [a, transSteepParabola_a_def]
  have hns : ¬ IsSteepLine a := by
    rw [isSteepLine_iff_of_z_eq_one ha2]
    dsimp [a]; rw [transSteepParabola_a_def]; norm_num
  have htr : IsTransitionalLine a :=
    (isTransitionalLine_iff_of_z_eq_one ha2).mpr
      (Or.inl (by dsimp [a]; rw [transSteepParabola_a_def]; simp))
  have hAne : A ≠ 0 := fun hz ↦ by
    have := congrArg (· 0) hz; simp [A, transSteepParabolaA_def] at this
  have hdeg : IsNondegenerateCone A a := by
    rw [isNondegenerateCone_def]
    dsimp [a, A]; rw [transSteepParabolaA_def, transSteepParabola_a_def]; norm_num
  have hpar : IsParabolaSection (taxicabCone a A κ ∩ slicingPlane) := by
    change IsParabolaSection transSteepParabolaSection
    rw [isParabolaSection_def, transSteepParabolaSection_eq_union]
    constructor
    · intro hbdd
      obtain ⟨C, hC⟩ := isBounded_iff.mp hbdd
      let t : ℝ := max 0 (C + 1)
      have ht0 : 0 ≤ t := le_max_left _ _
      have hdist : dist (mkVec3 (5 / 3) t 1) (mkVec3 (5 / 3) 0 1) = t := by
        rw [dist_taxicab_fin3]; simp [abs_of_nonneg ht0]
      have hle := hC (x := mkVec3 (5 / 3) t 1) (y := mkVec3 (5 / 3) 0 1)
        (Or.inr ⟨t, ht0, by ext i; fin_cases i <;> simp⟩)
        (Or.inr (left_mem_closedRay _ _))
      rw [hdist] at hle
      linarith [le_max_right (0 : ℝ) (C + 1)]
    · exact (((isConnected_closedRay_local (mkVec3 (3 / 5) 0 1) (mkVec3 0 1 0)).union
        ⟨mkVec3 (3 / 5) 0 1, left_mem_closedRay _ _, left_mem_segment ℝ _ _⟩
        (isConnected_segment_local (mkVec3 (3 / 5) 0 1) (mkVec3 1 (-1 / 4) 1))).union
        ⟨mkVec3 1 (-1 / 4) 1, Or.inr (right_mem_segment ℝ _ _), left_mem_segment ℝ _ _⟩
        (isConnected_segment_local (mkVec3 1 (-1 / 4) 1) (mkVec3 (5 / 3) 0 1))).union
        ⟨mkVec3 (5 / 3) 0 1, Or.inr (right_mem_segment ℝ _ _), left_mem_closedRay _ _⟩
        (isConnected_closedRay_local (mkVec3 (5 / 3) 0 1) (mkVec3 0 1 0))
  have hfd : taxicabCone a A κ ∩ slicingPlane = focusDirectrixConic a (planeSliceLine A) κ := by
    refine taxicabCone_inter_slicingPlane_eq_focusDirectrixConic ?_ ha2 ?_ κ
    · exact Or.inl ((isSteepPlane_iff_of_z_eq_one (by simp [A, transSteepParabolaA_def])).mpr
        (by dsimp [A]; rw [transSteepParabolaA_def]; simp))
    · dsimp [a]; rw [transSteepParabola_a_def]; simp
  have hslope : ∀ x ∈ taxicabCone a A κ ∩ slicingPlane, x 1 ≤ 0 →
      (x 0 ≤ a 0 → x 1 = m₁ * (x 0 - 1) - 1 / 4) ∧
      (a 0 ≤ x 0 → x 1 = m₂ * (x 0 - 1) - 1 / 4) := by
    intro x hx hx1
    obtain ⟨_, heq⟩ := mem_transSteepParabolaSection_iff.mp hx
    rw [abs_of_nonpos hx1] at heq
    have hlin : 0 ≤ x 0 + 4 * x 1 + 1 := by
      by_contra hlt; push Not at hlt
      rw [abs_of_nonpos hlt.le] at heq
      rcases le_total (x 0) 1 with h0 | h0 <;>
        [rw [abs_of_nonpos (by linarith)] at heq; rw [abs_of_nonneg (by linarith)] at heq] <;>
        linarith
    rw [abs_of_nonneg hlin] at heq
    have ha0 : a 0 = 1 := by simp [a, transSteepParabola_a_def]
    refine ⟨fun hx0 ↦ ?_, fun hx0 ↦ ?_⟩
    · rw [abs_of_nonpos (by linarith : x 0 - 1 ≤ 0)] at heq
      dsimp [m₁]; linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ x 0 - 1)] at heq
      dsimp [m₂]; linarith
  have hm_diff : m₂ - m₁ = 1 := by dsimp [m₁, m₂]; ring
  refine ⟨ha2, hns, htr, hAne, zero_lt_one, hdeg, hpar, hfd, ?_, ?_, hslope, hm_diff⟩
  · intro t ht
    change _ ∈ transSteepParabolaSection
    rw [transSteepParabolaSection_eq_union]
    exact Or.inl (Or.inl (Or.inl ⟨t, ht, rfl⟩))
  · intro t ht
    change _ ∈ transSteepParabolaSection
    rw [transSteepParabolaSection_eq_union]
    exact Or.inr ⟨t, ht, rfl⟩

/-- Formal refutation of the literal universal claim in `taxicab-conic-sections.tex:1494`:
not every non-steep nondegenerate focus-directrix cone-slice parabola with parallel rays in
direction `(0, 1, 0)` has non-vertical edge slopes whose difference has magnitude `≠ 1`. -/
theorem not_forall_not_steep_parabola_slope_diff_ne_one :
    ¬ ∀ (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
      (xL v₀ xR : PiLp 1 (fun _ : Fin 3 ↦ ℝ)),
      a 2 = 1 → ¬ IsSteepLine a → A ≠ 0 → 0 < κ → IsNondegenerateCone A a →
      IsParabolaSection (taxicabCone a A κ ∩ slicingPlane) →
      taxicabCone a A κ ∩ slicingPlane = focusDirectrixConic a (planeSliceLine A) κ →
      xL 0 < v₀ 0 → v₀ 0 < xR 0 →
      taxicabCone a A κ ∩ slicingPlane =
        closedRay xL (mkVec3 0 1 0) ∪ segment ℝ xL v₀ ∪
          segment ℝ v₀ xR ∪ closedRay xR (mkVec3 0 1 0) →
      |(xR 1 - v₀ 1) / (xR 0 - v₀ 0) - (v₀ 1 - xL 1) / (v₀ 0 - xL 0)| ≠ 1 := by
  intro hall
  obtain ⟨ha2, hns, _, hAne, hκ, hdeg, hpar, hfd, _⟩ := transSteepParabola_counterexample
  exact (hall transSteepParabola_a transSteepParabolaA 1
    (mkVec3 (3 / 5) 0 1) (mkVec3 1 (-1 / 4) 1) (mkVec3 (5 / 3) 0 1)
    ha2 hns hAne hκ hdeg hpar hfd
    (by simp only [mkVec3_zero]; norm_num)
    (by simp only [mkVec3_zero]; norm_num)
    (transSteepParabolaSection_def.symm.trans transSteepParabolaSection_eq_union))
    (by simp only [mkVec3_zero, mkVec3_one]; norm_num)

end TransitionallySteepCounterexample

section ShallowZeroDominantRepair

private lemma hasActiveDistCoord_zero_of_dominates {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hdom : Dominates a 0) :
    HasActiveDistCoord a 0 ∧ ∀ i : Fin 3, IsActiveRefLine a i ↔ i = 1 ∨ i = 2 := by
  have h2n : ¬ (Dominates a 2 ∨ TransitionallyDominates a 2) := fun h ↦ h.elim
    (fun hd ↦ not_dominates_of_dominates_ne hdom (by decide) hd)
    (fun htd ↦ not_transitionallyDominates_of_dominates hdom htd)
  have hk0 : HasActiveDistCoord a 0 := ⟨h2n, Or.inl hdom⟩
  refine ⟨hk0, fun i ↦ ?_⟩
  rw [isActiveRefLine_of_hasActiveDistCoord ha2 hk0 i]
  fin_cases i <;> decide

private lemma one_lt_abs_zero_of_dominates {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hdom : Dominates a 0) : 1 < |a 0| ∧ a 0 ≠ 0 := by
  have hf0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by ext m; fin_cases m <;> simp
  rw [dominates_def, hf0, Finset.sum_pair (by decide), ha2, abs_one] at hdom
  have hgt : 1 < |a 0| := by linarith [abs_nonneg (a 1)]
  exact ⟨hgt, abs_pos.mp (by positivity)⟩

/-- Sharp general repair for `0`-dominant shallow defining lines (`Dominates a 0`, i.e.,
`1 + |a 1| < |a 0|`): whenever `A ≠ 0`, `κ > 0`, `IsNondegenerateCone A a`, `|A 1| = M / κ`
(making one vertex on `ρ^1` infinite and giving parallel vertical rays in direction `±(0, 1, 0)`),
and `|A 0 + (a 1 / a 0) * A 1| < (M / κ) / |a 0|` (making `v^{2±}` finite on the same side of
`P^S`), the conic section is a parabola whose two non-vertical edges across `x 0 = a 0` (on the
finite-vertex side `0 ≤ σ · (x 1 - (a 1 / a 0) * x 0)` of `ρ^2`, where `σ * (σa * A 1) = -q`)
have exact slopes `m₁, m₂` satisfying `m₂ - m₁ = -σ / |a 0|` and `|m₂ - m₁| = 1 / |a 0| < 1`
(hence `≠ 1`). -/
theorem shallow_parabola_slope_diff_eq_inv {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κ : ℝ}
    (ha2 : a 2 = 1) (hdom : Dominates a 0) (hA : A ≠ 0) (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a)
    (hpar_ray : |A 1| = planeMaxNorm A / κ)
    (hfinite2 : |A 0 + (a 1 / a 0) * A 1| < (planeMaxNorm A / κ) / |a 0|) :
    let q := planeMaxNorm A / κ
    let σa : ℝ := if 0 < coneLinearVal A a then 1 else -1
    let σ : ℝ := if σa * A 1 < 0 then 1 else -1
    let denomL : ℝ := σa * (A 0 + (a 1 / a 0) * A 1) + q / |a 0|
    let denomR : ℝ := σa * (A 0 + (a 1 / a 0) * A 1) - q / |a 0|
    let m₁ : ℝ := a 1 / a 0 + σ * denomL / (2 * q)
    let m₂ : ℝ := a 1 / a 0 + σ * denomR / (2 * q)
    let y0 : ℝ := a 1 + σ * (σa * coneLinearVal A a) / (2 * q)
    1 < |a 0| ∧ a 0 ≠ 0 ∧
      IsParabolaSection (taxicabCone a A κ ∩ slicingPlane) ∧
      (∀ (s : Bool), IsInfiniteVertex a A κ 1 s ↔ A 1 = signReal s * q) ∧
      (∃ s : Bool, IsInfiniteVertex a A κ 1 s ∧ IsFiniteVertex a A κ 1 (!s) ∧
        IsFiniteVertex a A κ 2 true ∧ IsFiniteVertex a A κ 2 false) ∧
      σ * (σa * A 1) = -q ∧
      (∀ x ∈ taxicabCone a A κ ∩ slicingPlane,
        0 ≤ σ * (x 1 - (a 1 / a 0) * x 0) →
        (x 0 ≤ a 0 → x 1 = m₁ * (x 0 - a 0) + y0) ∧
        (a 0 ≤ x 0 → x 1 = m₂ * (x 0 - a 0) + y0)) ∧
      (∀ t : ℝ, 0 ≤ t →
        nonhorizontalVertex a A κ 2 true + t • mkVec3 0 (-σ) 0 ∈
          taxicabCone a A κ ∩ slicingPlane) ∧
      (∀ t : ℝ, 0 ≤ t →
        nonhorizontalVertex a A κ 2 false + t • mkVec3 0 (-σ) 0 ∈
          taxicabCone a A κ ∩ slicingPlane) ∧
      |m₂ - m₁| = 1 / |a 0| ∧ |m₂ - m₁| < 1 ∧ m₂ - m₁ ≠ 1 := by
  intro q σa σ denomL denomR m₁ m₂ y0
  obtain ⟨ha0_gt, ha0_ne⟩ := one_lt_abs_zero_of_dominates ha2 hdom
  obtain ⟨hk0, hact_iff⟩ := hasActiveDistCoord_zero_of_dominates ha2 hdom
  have ha_ne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  have hq : 0 < q := div_pos hM hκ
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  have h2_lt : |coneLinearVal A (refDirection a 2)| < q := by
    rw [coneLinearVal_refDirection]
    have hmul : |A 0 * a 0 + A 1 * a 1| = |a 0| * |A 0 + (a 1 / a 0) * A 1| := by
      rw [← abs_mul]; congr 1; field_simp [ha0_ne]
    rw [hmul, ← lt_div_iff₀' (abs_pos.mpr ha0_ne)]
    exact hfinite2
  have hinf1 : ∃ s : Bool, IsInfiniteVertex a A κ 1 s :=
    (exists_isInfiniteVertex_iff hA hκ 1).mpr (by rwa [coneLinearVal_refDirection])
  obtain ⟨sInf, hsInf⟩ := hinf1
  have hfin1_opp : IsFiniteVertex a A κ 1 (!sInf) := isInfiniteVertex_not_opp hA hκ hsInf
  have hfin2_both : IsFiniteVertex a A κ 2 true ∧ IsFiniteVertex a A κ 2 false :=
    (isFiniteVertex_both_iff hA hκ 2).mpr h2_lt.ne
  have hno_opp : ∀ i : Fin 3, IsActiveRefLine a i →
      ¬ (IsFiniteVertex a A κ i true ∧ IsFiniteVertex a A κ i false ∧
        OppositeSidesOfSlicePlane A (nonhorizontalVertex a A κ i true)
          (nonhorizontalVertex a A κ i false)) := by
    intro i hi ⟨hT, hF, hopp⟩
    have hlt := (oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hT hF).mp hopp
    rcases (hact_iff i).mp hi with rfl | rfl
    · rw [coneLinearVal_refDirection] at hlt; linarith
    · linarith
  have hpar : IsParabolaSection (taxicabCone a A κ ∩ slicingPlane) :=
    (isParabolaSection_iff ha2 hA hκ hdeg).mpr
      ⟨hno_opp, 1, (hact_iff 1).mpr (Or.inl rfl), sInf, hsInf⟩
  have hA1_ne : A 1 ≠ 0 := abs_pos.mp (hpar_ray ▸ hq)
  have hσa_ne : σa ≠ 0 := by dsimp [σa]; split_ifs <;> norm_num
  have hσa_abs_val : |σa| = 1 := by dsimp [σa]; split_ifs <;> norm_num
  have hσa_abs : σa * coneLinearVal A a = |coneLinearVal A a| := by
    rcases lt_or_gt_of_ne hD with hn | hp
    · simp [σa, not_lt.mpr hn.le, abs_of_neg hn]
    · simp [σa, hp, abs_of_pos hp]
  have hσa_pos : 0 < σa * coneLinearVal A a := by rw [hσa_abs]; exact abs_pos.mpr hD
  have hσ_eq : σ * (σa * A 1) = -q := by
    have h1 : |σa * A 1| = q := by rw [abs_mul, hσa_abs_val, one_mul, hpar_ray]
    have hne0 : σa * A 1 ≠ 0 := mul_ne_zero hσa_ne hA1_ne
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · simp only [σ, hneg, ↓reduceIte, one_mul]; rw [abs_of_neg hneg] at h1; linarith
    · simp only [σ, not_lt.mpr hpos.le, ↓reduceIte, neg_one_mul]; rw [abs_of_pos hpos] at h1
      linarith
  have hσ_sq : σ * σ = 1 := by dsimp [σ]; split_ifs <;> ring
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hA1_eq : σa * A 1 = -(σ * q) := by
    have h := congrArg (fun z ↦ σ * z) hσ_eq
    rw [← mul_assoc, hσ_sq, one_mul] at h; linarith
  have hmem_eq : ∀ {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)},
      x ∈ taxicabCone a A κ ∩ slicingPlane ↔
        x 2 = 1 ∧ q * (|x 1 - (a 1 / a 0) * x 0| + |1 - x 0 / a 0|) =
          |coneLinearVal A x| := fun {x} ↦ by
    have hdL := (infDist_taxicabLine_of_dominates_or_transitionallyDominates ha_ne
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
      (Or.inl hdom) x).2.2.1
    rw [mem_inter_iff, mem_taxicabCone_iff, mem_slicingPlane_iff]
    refine ⟨fun ⟨hxC, hx2⟩ ↦ ⟨hx2, ?_⟩, fun ⟨hx2, heq⟩ ↦ ⟨?_, hx2⟩⟩
    · rw [hdL, hx2, ha2, one_div, mul_comm (a 0)⁻¹ (x 0), ← div_eq_mul_inv,
        infDist_taxicabPlane_eq_div_planeMaxNorm hA] at hxC
      have hmul := congrArg (fun z ↦ q * z) hxC
      dsimp [q] at hmul ⊢; field_simp [hM.ne', hκ.ne'] at hmul ⊢; linarith
    · rw [hdL, hx2, ha2, one_div, mul_comm (a 0)⁻¹ (x 0), ← div_eq_mul_inv,
        infDist_taxicabPlane_eq_div_planeMaxNorm hA]
      have hmul := congrArg (fun z ↦ (κ / planeMaxNorm A) * z) heq
      dsimp [q] at hmul; field_simp [hM.ne', hκ.ne'] at hmul ⊢; linarith
  have hinf_iff : ∀ s : Bool, IsInfiniteVertex a A κ 1 s ↔ A 1 = signReal s * q := fun s ↦ by
    rw [isInfiniteVertex_def, vertexDenom_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h]; ring⟩
  have hslope : ∀ x ∈ taxicabCone a A κ ∩ slicingPlane,
      0 ≤ σ * (x 1 - (a 1 / a 0) * x 0) →
      (x 0 ≤ a 0 → x 1 = m₁ * (x 0 - a 0) + y0) ∧
      (a 0 ≤ x 0 → x 1 = m₂ * (x 0 - a 0) + y0) := by
    intro x hx hside
    have hsign := sign_coneLinearVal_eq_on_nonhyperbola ha2 hA hκ hdeg hpar.2 hx
    have hcone := (hmem_eq.mp hx).2
    rw [← hsign] at hcone
    have hxL : coneLinearVal A x =
        coneLinearVal A a + A 0 * (x 0 - a 0) + A 1 * (x 1 - a 1) := by
      simp only [coneLinearVal_def, mem_slicingPlane_iff.mp hx.2, ha2]; ring
    rw [hxL] at hcone
    have h_abs1 : |x 1 - (a 1 / a 0) * x 0| = σ * (x 1 - (a 1 / a 0) * x 0) := by
      calc |x 1 - (a 1 / a 0) * x 0| = |σ| * |x 1 - (a 1 / a 0) * x 0| := by rw [hσ_abs, one_mul]
        _ = |σ * (x 1 - (a 1 / a 0) * x 0)| := (abs_mul _ _).symm
        _ = σ * (x 1 - (a 1 / a 0) * x 0) := abs_of_nonneg hside
    have hx1_decomp : σa * A 1 * (x 1 - a 1) =
        -(q * σ * (x 1 - (a 1 / a 0) * x 0)) + (σa * A 1 * (a 1 / a 0)) * (x 0 - a 0) := by
      rw [hA1_eq]; field_simp [ha0_ne]; ring
    have h2q : 2 * q ≠ 0 := by linarith
    have halg : 2 * q * σ * (x 1 - (a 1 / a 0) * x 0) =
        σa * coneLinearVal A a + (σa * (A 0 + (a 1 / a 0) * A 1)) * (x 0 - a 0) -
          q * |1 - x 0 / a 0| := by
      have hsub : σa * (coneLinearVal A a + A 0 * (x 0 - a 0) + A 1 * (x 1 - a 1)) =
          σa * coneLinearVal A a + (σa * A 0) * (x 0 - a 0) +
            (-(q * σ * (x 1 - (a 1 / a 0) * x 0)) + (σa * A 1 * (a 1 / a 0)) * (x 0 - a 0)) := by
        rw [← hx1_decomp]; ring
      rw [h_abs1, hsub] at hcone
      calc 2 * q * σ * (x 1 - (a 1 / a 0) * x 0) =
            q * (σ * (x 1 - (a 1 / a 0) * x 0) + |1 - x 0 / a 0|) +
              q * σ * (x 1 - (a 1 / a 0) * x 0) - q * |1 - x 0 / a 0| := by ring
        _ = (σa * coneLinearVal A a + (σa * A 0) * (x 0 - a 0) +
              (-(q * σ * (x 1 - (a 1 / a 0) * x 0)) + (σa * A 1 * (a 1 / a 0)) * (x 0 - a 0))) +
              q * σ * (x 1 - (a 1 / a 0) * x 0) - q * |1 - x 0 / a 0| := by rw [hcone]
        _ = σa * coneLinearVal A a + (σa * (A 0 + (a 1 / a 0) * A 1)) * (x 0 - a 0) -
              q * |1 - x 0 / a 0| := by ring
    have h1x_eq : |1 - x 0 / a 0| = |x 0 - a 0| / |a 0| := by
      rw [show 1 - x 0 / a 0 = -(x 0 - a 0) / a 0 by field_simp [ha0_ne]; ring,
        abs_div, abs_neg]
    rw [h1x_eq] at halg
    have hsolve : ∀ c : ℝ,
        2 * q * σ * (x 1 - (a 1 / a 0) * x 0) =
          σa * coneLinearVal A a + c * (x 0 - a 0) →
        x 1 = (a 1 / a 0 + σ * c / (2 * q)) * (x 0 - a 0) + y0 := by
      intro c heq
      have hstep := congrArg (fun z ↦ σ * z) heq
      have hmul_id : σ * (2 * q * σ * (x 1 - (a 1 / a 0) * x 0)) =
          2 * q * (x 1 - (a 1 / a 0) * x 0) := by
        calc σ * (2 * q * σ * (x 1 - (a 1 / a 0) * x 0)) =
              2 * q * (σ * σ) * (x 1 - (a 1 / a 0) * x 0) := by ring
          _ = 2 * q * (x 1 - (a 1 / a 0) * x 0) := by rw [hσ_sq, mul_one]
      rw [hmul_id] at hstep
      have hval : 2 * q * (x 1 - (a 1 / a 0) * x 0) =
          σ * (σa * coneLinearVal A a) + (σ * c) * (x 0 - a 0) := by
        linarith
      have hx1_eq : x 1 = (a 1 / a 0) * x 0 + σ * (σa * coneLinearVal A a) / (2 * q) +
          (σ * c / (2 * q)) * (x 0 - a 0) := by
        field_simp [h2q] at hval ⊢; linarith
      rw [hx1_eq]; dsimp [y0]; field_simp [ha0_ne, h2q]; ring
    refine ⟨fun hx0 ↦ hsolve denomL ?_, fun hx0 ↦ hsolve denomR ?_⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hx0)] at halg
      rw [halg]; dsimp [denomL]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hx0)] at halg
      rw [halg]; dsimp [denomR]; ring
  have hray_of_v2 : ∀ s : Bool, ∀ t : ℝ, 0 ≤ t →
      nonhorizontalVertex a A κ 2 s + t • mkVec3 0 (-σ) 0 ∈ taxicabCone a A κ ∩ slicingPlane := by
    intro s t ht
    have hfin2 : IsFiniteVertex a A κ 2 s := by cases s <;> [exact hfin2_both.2; exact hfin2_both.1]
    have hv_mem : nonhorizontalVertex a A κ 2 s ∈ taxicabCone a A κ ∩ slicingPlane :=
      ⟨nonhorizontalVertex_mem_taxicabCone ha2 hA hκ ((hact_iff 2).mpr (Or.inr rfl)) hdeg hfin2,
        nonhorizontalVertex_mem_slicingPlane ha2 κ 2 s⟩
    have hv_eq := hmem_eq.mp hv_mem
    have hv_sign := sign_coneLinearVal_eq_on_nonhyperbola ha2 hA hκ hdeg hpar.2 hv_mem
    have hv_ref := mem_refLine_two_iff.mp (nonhorizontalVertex_mem_refLine (A := A) ha2 κ 2 s)
    have hv1_eq : nonhorizontalVertex a A κ 2 s 1 =
        (a 1 / a 0) * nonhorizontalVertex a A κ 2 s 0 := by
      field_simp [ha0_ne]; linarith [hv_ref.1]
    have hv_Lpos : 0 < σa * coneLinearVal A (nonhorizontalVertex a A κ 2 s) := by
      rw [coneLinearVal_nonhorizontalVertex κ 2 s hfin2, vertexDenom_two]
      have hden_eq : signReal s * q - (A 0 * a 0 + A 1 * a 1) =
          signReal s * (q - signReal s * (A 0 * a 0 + A 1 * a 1)) := by
        rw [mul_sub, ← mul_assoc, signReal_mul_self, one_mul]
      have hden_pos : 0 < q - signReal s * (A 0 * a 0 + A 1 * a 1) := by
        have := le_abs_self (signReal s * (A 0 * a 0 + A 1 * a 1))
        rw [abs_mul, abs_signReal, one_mul] at this
        rw [coneLinearVal_refDirection] at h2_lt; linarith
      rw [hden_eq, show σa * (coneLinearVal A a * (signReal s * q) /
          (signReal s * (q - signReal s * (A 0 * a 0 + A 1 * a 1)))) =
          (σa * coneLinearVal A a) * q / (q - signReal s * (A 0 * a 0 + A 1 * a 1)) by
        field_simp [signReal_ne_zero s]]
      exact div_pos (mul_pos hσa_pos hq) hden_pos
    have hpt_S : (nonhorizontalVertex a A κ 2 s + t • mkVec3 0 (-σ) 0) 2 = 1 := by
      simp [hv_eq.1]
    refine hmem_eq.mpr ⟨hpt_S, ?_⟩
    have hpt_0 : (nonhorizontalVertex a A κ 2 s + t • mkVec3 0 (-σ) 0) 0 =
        nonhorizontalVertex a A κ 2 s 0 := by simp
    have hpt_1 : (nonhorizontalVertex a A κ 2 s + t • mkVec3 0 (-σ) 0) 1 =
        nonhorizontalVertex a A κ 2 s 1 - t * σ := by simp; ring
    have hv1_zero : nonhorizontalVertex a A κ 2 s 1 -
        (a 1 / a 0) * nonhorizontalVertex a A κ 2 s 0 = 0 := sub_eq_zero.mpr hv1_eq
    have hline_v : q * |1 - nonhorizontalVertex a A κ 2 s 0 / a 0| =
        σa * coneLinearVal A (nonhorizontalVertex a A κ 2 s) := by
      have h := hv_eq.2
      rw [hv1_zero, abs_zero, zero_add, ← hv_sign] at h
      exact h
    have hline_pt : |nonhorizontalVertex a A κ 2 s 1 - t * σ -
          (a 1 / a 0) * nonhorizontalVertex a A κ 2 s 0| = t := by
      rw [sub_right_comm, hv1_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg ht,
        hσ_abs, mul_one]
    have hL_pt : coneLinearVal A (nonhorizontalVertex a A κ 2 s + t • mkVec3 0 (-σ) 0) =
        coneLinearVal A (nonhorizontalVertex a A κ 2 s) - (t * σ) * A 1 := by
      rw [coneLinearVal_add, coneLinearVal_smul, coneLinearVal_def A (mkVec3 0 (-σ) 0)]
      simp only [mkVec3_zero, mkVec3_one, mkVec3_two]; ring
    have hσa_pt : σa * coneLinearVal A (nonhorizontalVertex a A κ 2 s + t • mkVec3 0 (-σ) 0) =
        σa * coneLinearVal A (nonhorizontalVertex a A κ 2 s) + t * q := by
      rw [hL_pt, show σa * (coneLinearVal A (nonhorizontalVertex a A κ 2 s) - (t * σ) * A 1) =
        σa * coneLinearVal A (nonhorizontalVertex a A κ 2 s) - t * (σ * (σa * A 1)) by ring,
        hσ_eq]; ring
    have hσa_pt_pos : 0 <
        σa * coneLinearVal A (nonhorizontalVertex a A κ 2 s + t • mkVec3 0 (-σ) 0) := by
      rw [hσa_pt]; nlinarith
    have hL_abs_pt : |coneLinearVal A (nonhorizontalVertex a A κ 2 s + t • mkVec3 0 (-σ) 0)| =
        σa * coneLinearVal A (nonhorizontalVertex a A κ 2 s) + t * q := by
      have hpos_abs := abs_of_pos hσa_pt_pos
      rw [abs_mul, hσa_abs_val, one_mul] at hpos_abs
      rw [hpos_abs, hσa_pt]
    rw [hpt_0, hpt_1, hline_pt, hL_abs_pt, mul_add, hline_v]; ring
  have hdiff_abs : |m₂ - m₁| = 1 / |a 0| := by
    have hm_diff : m₂ - m₁ = -σ / |a 0| := by
      dsimp [m₂, m₁, denomR, denomL]
      field_simp [hq.ne', (abs_pos.mpr ha0_ne).ne']
      ring
    rw [hm_diff, abs_div, abs_neg, abs_abs, hσ_abs]
  have hdiff_lt : |m₂ - m₁| < 1 := by
    rw [hdiff_abs, div_lt_one (abs_pos.mpr ha0_ne)]; exact ha0_gt
  have hdiff_ne : m₂ - m₁ ≠ 1 := fun heq ↦ by
    have := congrArg abs heq; rw [abs_one] at this; linarith
  exact ⟨ha0_gt, ha0_ne, hpar, hinf_iff, ⟨sInf, hsInf, hfin1_opp, hfin2_both⟩, hσ_eq,
    hslope, hray_of_v2 true, hray_of_v2 false, hdiff_abs, hdiff_lt, hdiff_ne⟩

/-- Non-vacuity witness for `shallow_parabola_slope_diff_eq_inv` using the Section 6.4.1
example `A = (1, 4, 1)`, `a = (2, 0, 1)`, `κ = 1` (`m₁ = -3 / 8`, `m₂ = 1 / 8`,
`1 / |a 0| = 1 / 2`). -/
theorem shallow_parabola_nonvacuity_witness :
    let a := nearMiss_a
    let A := nearMissA
    let κ : ℝ := 1
    a 2 = 1 ∧ Dominates a 0 ∧ A ≠ 0 ∧ 0 < κ ∧ IsNondegenerateCone A a ∧
      |A 1| = planeMaxNorm A / κ ∧
      |A 0 + (a 1 / a 0) * A 1| < (planeMaxNorm A / κ) / |a 0| ∧
      IsParabolaSection (taxicabCone a A κ ∩ slicingPlane) ∧
      |(1 / 8 : ℝ) - (-3 / 8)| = 1 / |a 0| ∧
      |(1 / 8 : ℝ) - (-3 / 8)| < 1 := by
  intro a A κ
  have ha2 : a 2 = 1 := by simp [a, nearMiss_a_def]
  have hdom : Dominates a 0 := by
    have hf0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by ext m; fin_cases m <;> simp
    rw [dominates_def, hf0, Finset.sum_pair (by decide)]
    dsimp [a]; rw [nearMiss_a_def]; norm_num
  have hA : A ≠ 0 := fun hz ↦ by have := congrArg (· 0) hz; simp [A, nearMissA_def] at this
  have hdeg : IsNondegenerateCone A a := by
    rw [isNondegenerateCone_def]; dsimp [A, a]; rw [nearMissA_def, nearMiss_a_def]; norm_num
  have hM : planeMaxNorm A = 4 := by
    rw [planeMaxNorm_def]; dsimp [A]; rw [nearMissA_def]; norm_num
  have hray : |A 1| = planeMaxNorm A / κ := by
    rw [hM]; dsimp [A, κ]; rw [nearMissA_def]; norm_num
  have hfin2 : |A 0 + (a 1 / a 0) * A 1| < (planeMaxNorm A / κ) / |a 0| := by
    rw [hM]; dsimp [A, a, κ]; rw [nearMissA_def, nearMiss_a_def]; norm_num
  have hrep := shallow_parabola_slope_diff_eq_inv ha2 hdom hA zero_lt_one hdeg hray hfin2
  exact ⟨ha2, hdom, hA, zero_lt_one, hdeg, hray, hfin2, hrep.2.2.1,
    by dsimp [a]; rw [nearMiss_a_def]; norm_num, by norm_num⟩

end ShallowZeroDominantRepair

section AxisShallowOneDominantRepair

private lemma hasActiveDistCoord_one_of_axis_shallow {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha0 : a 0 = 0) (ha2 : a 2 = 1) (ha1 : 1 < |a 1|) :
    HasActiveDistCoord a 1 ∧ ∀ i : Fin 3, IsActiveRefLine a i ↔ i = 0 ∨ i = 2 := by
  have hf1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by ext m; fin_cases m <;> simp
  have hdom1 : Dominates a 1 := by
    rw [dominates_def, hf1, Finset.sum_pair (by decide), ha0, ha2, abs_zero, abs_one, zero_add]
    exact ha1
  have h2n : ¬ (Dominates a 2 ∨ TransitionallyDominates a 2) := fun h ↦ h.elim
    (fun hd ↦ not_dominates_of_dominates_ne hdom1 (by decide) hd)
    (fun htd ↦ not_transitionallyDominates_of_dominates hdom1 htd)
  have h0n : ¬ (Dominates a 0 ∨ TransitionallyDominates a 0) := fun h ↦ h.elim
    (fun hd ↦ not_dominates_of_dominates_ne hdom1 (by decide) hd)
    (fun htd ↦ not_transitionallyDominates_of_dominates hdom1 htd)
  have hk1 : HasActiveDistCoord a 1 := ⟨h2n, h0n, Or.inl hdom1⟩
  refine ⟨hk1, fun i ↦ ?_⟩
  rw [isActiveRefLine_of_hasActiveDistCoord ha2 hk1 i]
  fin_cases i <;> decide

/-- Sharp general repair for axis-aligned `1`-dominant shallow defining lines (`a 0 = 0`,
`1 < |a 1|`, `a 2 = 1`): here `d(x, ℓ_a) = |x 0| + |1 - x 1 / a 1|`, active reference lines are
`ρ^0` (`x 1 = a 1`) and `ρ^2` (`x 0 = 0`), and vertical parallel rays in direction `±(0, 1, 0)`
arise when `|A 1| = (M / κ) / |a 1|` (one of `v^{2±}` at infinity) while `|A 0| < M / κ` (both
`v^{0±}` finite on the same side of `P^S`). On the finite-vertex side `0 ≤ σ · (x 1 - a 1)` of
`ρ^0`, the two non-vertical edges meeting across `x 0 = 0` have slopes `m₁, m₂` with
`|m₂ - m₁| = |a 1| > 1` (hence `≠ 1`). -/
theorem axis_shallow_parabola_slope_diff_eq_abs {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κ : ℝ}
    (ha0 : a 0 = 0) (ha2 : a 2 = 1) (ha1 : 1 < |a 1|) (hA : A ≠ 0) (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a)
    (hpar_ray : |A 1| = (planeMaxNorm A / κ) / |a 1|)
    (hfinite0 : |A 0| < planeMaxNorm A / κ) :
    let q := planeMaxNorm A / κ
    let σa : ℝ := if 0 < coneLinearVal A a then 1 else -1
    let σ : ℝ := if σa * A 1 < 0 then 1 else -1
    let m₁ : ℝ := σ * (σa * A 0 + q) * |a 1| / (2 * q)
    let m₂ : ℝ := σ * (σa * A 0 - q) * |a 1| / (2 * q)
    let y0 : ℝ := a 1 + σ * (σa * coneLinearVal A a) * |a 1| / (2 * q)
    1 < |a 1| ∧ a 1 ≠ 0 ∧
      IsParabolaSection (taxicabCone a A κ ∩ slicingPlane) ∧
      (∃ s : Bool, IsInfiniteVertex a A κ 2 s ∧ IsFiniteVertex a A κ 2 (!s) ∧
        IsFiniteVertex a A κ 0 true ∧ IsFiniteVertex a A κ 0 false) ∧
      σ * (σa * A 1) = -q / |a 1| ∧
      (∀ x ∈ taxicabCone a A κ ∩ slicingPlane,
        0 ≤ σ * (x 1 - a 1) →
        (x 0 ≤ 0 → x 1 = m₁ * x 0 + y0) ∧
        (0 ≤ x 0 → x 1 = m₂ * x 0 + y0)) ∧
      (∀ t : ℝ, 0 ≤ t →
        nonhorizontalVertex a A κ 0 true + t • mkVec3 0 (-σ) 0 ∈
          taxicabCone a A κ ∩ slicingPlane) ∧
      (∀ t : ℝ, 0 ≤ t →
        nonhorizontalVertex a A κ 0 false + t • mkVec3 0 (-σ) 0 ∈
          taxicabCone a A κ ∩ slicingPlane) ∧
      |m₂ - m₁| = |a 1| ∧ 1 < |m₂ - m₁| ∧ |m₂ - m₁| ≠ 1 := by
  intro q σa σ m₁ m₂ y0
  have ha1_ne : a 1 ≠ 0 := abs_pos.mp (by positivity)
  have ha_ne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  obtain ⟨hk1, hact_iff⟩ := hasActiveDistCoord_one_of_axis_shallow ha0 ha2 ha1
  have hdom1 : Dominates a 1 :=
    (dominates_or_transitionallyDominates_of_hasActiveDistCoord hk1).elim
    id (fun htd ↦ False.elim (by
      have hf1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by ext m; fin_cases m <;> simp
      rw [transitionallyDominates_def, hf1, Finset.sum_pair (by decide), ha0, ha2, abs_zero,
        abs_one, zero_add] at htd
      linarith))
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  have hq : 0 < q := div_pos hM hκ
  have hD : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  have h2_eq : |coneLinearVal A (refDirection a 2)| = q := by
    rw [coneLinearVal_refDirection, ha0, mul_zero, zero_add, abs_mul, hpar_ray]
    dsimp [q]; field_simp [(abs_pos.mpr ha1_ne).ne']
  have hinf2 : ∃ s : Bool, IsInfiniteVertex a A κ 2 s :=
    (exists_isInfiniteVertex_iff hA hκ 2).mpr h2_eq
  obtain ⟨sInf, hsInf⟩ := hinf2
  have hfin2_opp : IsFiniteVertex a A κ 2 (!sInf) := isInfiniteVertex_not_opp hA hκ hsInf
  have hfin0_both : IsFiniteVertex a A κ 0 true ∧ IsFiniteVertex a A κ 0 false :=
    (isFiniteVertex_both_iff hA hκ 0).mpr (by rw [coneLinearVal_refDirection]; exact hfinite0.ne)
  have hno_opp : ∀ i : Fin 3, IsActiveRefLine a i →
      ¬ (IsFiniteVertex a A κ i true ∧ IsFiniteVertex a A κ i false ∧
        OppositeSidesOfSlicePlane A (nonhorizontalVertex a A κ i true)
          (nonhorizontalVertex a A κ i false)) := by
    intro i hi ⟨hT, hF, hopp⟩
    have hlt := (oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hT hF).mp hopp
    rcases (hact_iff i).mp hi with rfl | rfl
    · rw [coneLinearVal_refDirection] at hlt; linarith
    · linarith
  have hpar : IsParabolaSection (taxicabCone a A κ ∩ slicingPlane) :=
    (isParabolaSection_iff ha2 hA hκ hdeg).mpr
      ⟨hno_opp, 2, (hact_iff 2).mpr (Or.inr rfl), sInf, hsInf⟩
  have hA1_ne : A 1 ≠ 0 := abs_pos.mp (hpar_ray ▸ div_pos hq (abs_pos.mpr ha1_ne))
  have hσa_ne : σa ≠ 0 := by dsimp [σa]; split_ifs <;> norm_num
  have hσa_abs_val : |σa| = 1 := by dsimp [σa]; split_ifs <;> norm_num
  have hσa_abs : σa * coneLinearVal A a = |coneLinearVal A a| := by
    rcases lt_or_gt_of_ne hD with hn | hp
    · simp [σa, not_lt.mpr hn.le, abs_of_neg hn]
    · simp [σa, hp, abs_of_pos hp]
  have hσa_pos : 0 < σa * coneLinearVal A a := by rw [hσa_abs]; exact abs_pos.mpr hD
  have hσ_eq : σ * (σa * A 1) = -q / |a 1| := by
    have h1 : |σa * A 1| = q / |a 1| := by rw [abs_mul, hσa_abs_val, one_mul, hpar_ray]
    have hne0 : σa * A 1 ≠ 0 := mul_ne_zero hσa_ne hA1_ne
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · simp only [σ, hneg, ↓reduceIte, one_mul]; rw [abs_of_neg hneg] at h1
      rw [neg_div]; linarith
    · simp only [σ, not_lt.mpr hpos.le, ↓reduceIte, neg_one_mul]; rw [abs_of_pos hpos] at h1
      rw [neg_div]; linarith
  have hσ_sq : σ * σ = 1 := by dsimp [σ]; split_ifs <;> ring
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hA1_eq : σa * A 1 = -(σ * (q / |a 1|)) := by
    have h := congrArg (fun z ↦ σ * z) hσ_eq
    rw [← mul_assoc, hσ_sq, one_mul] at h; rw [h]; ring
  have hmem_eq : ∀ {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)},
      x ∈ taxicabCone a A κ ∩ slicingPlane ↔
        x 2 = 1 ∧ q * (|x 0| + |1 - x 1 / a 1|) = |coneLinearVal A x| := fun {x} ↦ by
    have hdL := (infDist_taxicabLine_of_dominates_or_transitionallyDominates ha_ne
      (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
      (Or.inl hdom1) x).2.2.1
    rw [mem_inter_iff, mem_taxicabCone_iff, mem_slicingPlane_iff]
    refine ⟨fun ⟨hxC, hx2⟩ ↦ ⟨hx2, ?_⟩, fun ⟨hx2, heq⟩ ↦ ⟨?_, hx2⟩⟩
    · rw [hdL, hx2, ha0, ha2, zero_div, zero_mul, sub_zero, one_div,
        mul_comm (a 1)⁻¹ (x 1), ← div_eq_mul_inv,
          infDist_taxicabPlane_eq_div_planeMaxNorm hA] at hxC
      have hmul := congrArg (fun z ↦ q * z) hxC
      dsimp [q] at hmul ⊢; field_simp [hM.ne', hκ.ne'] at hmul ⊢; linarith
    · rw [hdL, hx2, ha0, ha2, zero_div, zero_mul, sub_zero, one_div,
        mul_comm (a 1)⁻¹ (x 1), ← div_eq_mul_inv, infDist_taxicabPlane_eq_div_planeMaxNorm hA]
      have hmul := congrArg (fun z ↦ (κ / planeMaxNorm A) * z) heq
      dsimp [q] at hmul; field_simp [hM.ne', hκ.ne'] at hmul ⊢; linarith
  have hslope : ∀ x ∈ taxicabCone a A κ ∩ slicingPlane,
      0 ≤ σ * (x 1 - a 1) →
      (x 0 ≤ 0 → x 1 = m₁ * x 0 + y0) ∧
      (0 ≤ x 0 → x 1 = m₂ * x 0 + y0) := by
    intro x hx hside
    have hsign := sign_coneLinearVal_eq_on_nonhyperbola ha2 hA hκ hdeg hpar.2 hx
    have hcone := (hmem_eq.mp hx).2
    rw [← hsign] at hcone
    have hxL : coneLinearVal A x =
        coneLinearVal A a + A 0 * x 0 + A 1 * (x 1 - a 1) := by
      simp only [coneLinearVal_def, mem_slicingPlane_iff.mp hx.2, ha0, ha2]; ring
    rw [hxL] at hcone
    have h_abs1 : |1 - x 1 / a 1| = (σ * (x 1 - a 1)) / |a 1| := by
      rw [show 1 - x 1 / a 1 = -(x 1 - a 1) / a 1 by field_simp [ha1_ne]; ring,
        abs_div, abs_neg]
      calc |x 1 - a 1| / |a 1| = (|σ| * |x 1 - a 1|) / |a 1| := by rw [hσ_abs, one_mul]
        _ = |σ * (x 1 - a 1)| / |a 1| := by rw [← abs_mul]
        _ = (σ * (x 1 - a 1)) / |a 1| := by rw [abs_of_nonneg hside]
    rw [h_abs1] at hcone
    have hA1_term : σa * A 1 * (x 1 - a 1) = -(q / |a 1|) * (σ * (x 1 - a 1)) := by
      rw [show σa * A 1 * (x 1 - a 1) = (σa * A 1) * (x 1 - a 1) by ring, hA1_eq]; ring
    have halg : 2 * q * σ * (x 1 - a 1) / |a 1| =
        σa * coneLinearVal A a + (σa * A 0) * x 0 - q * |x 0| := by
      have hsub : σa * (coneLinearVal A a + A 0 * x 0 + A 1 * (x 1 - a 1)) =
          σa * coneLinearVal A a + (σa * A 0) * x 0 + (-(q / |a 1|) * (σ * (x 1 - a 1))) := by
        rw [← hA1_term]; ring
      rw [hsub] at hcone
      calc 2 * q * σ * (x 1 - a 1) / |a 1| =
            q * (|x 0| + σ * (x 1 - a 1) / |a 1|) +
              q * σ * (x 1 - a 1) / |a 1| - q * |x 0| := by ring
        _ = (σa * coneLinearVal A a + (σa * A 0) * x 0 +
              (-(q / |a 1|) * (σ * (x 1 - a 1)))) +
              q * σ * (x 1 - a 1) / |a 1| - q * |x 0| := by rw [hcone]
        _ = σa * coneLinearVal A a + (σa * A 0) * x 0 - q * |x 0| := by ring
    have h2q : 2 * q ≠ 0 := by linarith
    have hsolve : ∀ c : ℝ,
        2 * q * σ * (x 1 - a 1) / |a 1| = σa * coneLinearVal A a + c * x 0 →
        x 1 = (σ * c * |a 1| / (2 * q)) * x 0 + y0 := by
      intro c heq
      have hstep := congrArg (fun z ↦ σ * |a 1| * z) heq
      have hmul_id : σ * |a 1| * (2 * q * σ * (x 1 - a 1) / |a 1|) =
          2 * q * (x 1 - a 1) := by
        calc σ * |a 1| * (2 * q * σ * (x 1 - a 1) / |a 1|) =
              2 * q * (σ * σ) * (|a 1| / |a 1|) * (x 1 - a 1) := by ring
          _ = 2 * q * (x 1 - a 1) := by
              rw [hσ_sq, div_self (abs_pos.mpr ha1_ne).ne', mul_one, mul_one]
      rw [hmul_id] at hstep
      have hval : 2 * q * (x 1 - a 1) =
          σ * (σa * coneLinearVal A a) * |a 1| + (σ * c * |a 1|) * x 0 := by
        linarith
      dsimp [y0]; field_simp [h2q] at hval ⊢; linarith
    refine ⟨fun hx0 ↦ hsolve (σa * A 0 + q) ?_, fun hx0 ↦ hsolve (σa * A 0 - q) ?_⟩
    · rw [abs_of_nonpos hx0] at halg
      rw [halg]; ring
    · rw [abs_of_nonneg hx0] at halg
      rw [halg]; ring
  have hray_of_v0 : ∀ s : Bool, ∀ t : ℝ, 0 ≤ t →
      nonhorizontalVertex a A κ 0 s + t • mkVec3 0 (-σ) 0 ∈ taxicabCone a A κ ∩ slicingPlane := by
    intro s t ht
    have hfin0 : IsFiniteVertex a A κ 0 s := by cases s <;> [exact hfin0_both.2; exact hfin0_both.1]
    have hv_mem : nonhorizontalVertex a A κ 0 s ∈ taxicabCone a A κ ∩ slicingPlane :=
      ⟨nonhorizontalVertex_mem_taxicabCone ha2 hA hκ ((hact_iff 0).mpr (Or.inl rfl)) hdeg hfin0,
        nonhorizontalVertex_mem_slicingPlane ha2 κ 0 s⟩
    have hv_eq := hmem_eq.mp hv_mem
    have hv_sign := sign_coneLinearVal_eq_on_nonhyperbola ha2 hA hκ hdeg hpar.2 hv_mem
    have hv_ref := (mem_refLine_zero_iff_of_z_eq_one ha2).mp
      (nonhorizontalVertex_mem_refLine (A := A) ha2 κ 0 s)
    have hv_Lpos : 0 < σa * coneLinearVal A (nonhorizontalVertex a A κ 0 s) := by
      rw [coneLinearVal_nonhorizontalVertex κ 0 s hfin0, vertexDenom_zero]
      have hden_eq : signReal s * q - A 0 = signReal s * (q - signReal s * A 0) := by
        rw [mul_sub, ← mul_assoc, signReal_mul_self, one_mul]
      have hden_pos : 0 < q - signReal s * A 0 := by
        have := le_abs_self (signReal s * A 0)
        rw [abs_mul, abs_signReal, one_mul] at this; linarith
      rw [hden_eq, show σa * (coneLinearVal A a * (signReal s * q) /
          (signReal s * (q - signReal s * A 0))) =
          (σa * coneLinearVal A a) * q / (q - signReal s * A 0) by
        field_simp [signReal_ne_zero s]]
      exact div_pos (mul_pos hσa_pos hq) hden_pos
    have hpt_S : (nonhorizontalVertex a A κ 0 s + t • mkVec3 0 (-σ) 0) 2 = 1 := by
      simp [hv_eq.1]
    refine hmem_eq.mpr ⟨hpt_S, ?_⟩
    have hpt_0 : (nonhorizontalVertex a A κ 0 s + t • mkVec3 0 (-σ) 0) 0 =
        nonhorizontalVertex a A κ 0 s 0 := by simp
    have hpt_1 : (nonhorizontalVertex a A κ 0 s + t • mkVec3 0 (-σ) 0) 1 = a 1 - t * σ := by
      simp [hv_ref.1]; ring
    have hv_q0 : q * |nonhorizontalVertex a A κ 0 s 0| =
        σa * coneLinearVal A (nonhorizontalVertex a A κ 0 s) := by
      have h := hv_eq.2
      rw [hv_ref.1, div_self ha1_ne, sub_self, abs_zero, add_zero, ← hv_sign] at h
      exact h
    have hline_pt : |1 - (a 1 - t * σ) / a 1| = t / |a 1| := by
      rw [show 1 - (a 1 - t * σ) / a 1 = (t * σ) / a 1 by field_simp [ha1_ne]; ring,
        abs_div, abs_mul, abs_of_nonneg ht, hσ_abs, mul_one]
    have hL_pt : coneLinearVal A (nonhorizontalVertex a A κ 0 s + t • mkVec3 0 (-σ) 0) =
        coneLinearVal A (nonhorizontalVertex a A κ 0 s) - (t * σ) * A 1 := by
      rw [coneLinearVal_add, coneLinearVal_smul, coneLinearVal_def A (mkVec3 0 (-σ) 0)]
      simp only [mkVec3_zero, mkVec3_one, mkVec3_two]; ring
    have hσa_pt : σa * coneLinearVal A (nonhorizontalVertex a A κ 0 s + t • mkVec3 0 (-σ) 0) =
        σa * coneLinearVal A (nonhorizontalVertex a A κ 0 s) + t * (q / |a 1|) := by
      rw [hL_pt, show σa * (coneLinearVal A (nonhorizontalVertex a A κ 0 s) - (t * σ) * A 1) =
        σa * coneLinearVal A (nonhorizontalVertex a A κ 0 s) - t * (σ * (σa * A 1)) by ring,
        hσ_eq]; ring
    have hσa_pt_pos : 0 <
        σa * coneLinearVal A (nonhorizontalVertex a A κ 0 s + t • mkVec3 0 (-σ) 0) := by
      rw [hσa_pt]; positivity
    have hL_abs_pt : |coneLinearVal A (nonhorizontalVertex a A κ 0 s + t • mkVec3 0 (-σ) 0)| =
        σa * coneLinearVal A (nonhorizontalVertex a A κ 0 s) + t * (q / |a 1|) := by
      have hpos_abs := abs_of_pos hσa_pt_pos
      rw [abs_mul, hσa_abs_val, one_mul] at hpos_abs
      rw [hpos_abs, hσa_pt]
    rw [hpt_0, hpt_1, hline_pt, hL_abs_pt, mul_add, hv_q0]; ring
  have hm_sub : m₂ - m₁ = -σ * |a 1| := by
    dsimp [m₂, m₁]
    field_simp [hq.ne']
    ring
  have hdiff_abs : |m₂ - m₁| = |a 1| := by
    rw [hm_sub, abs_mul, abs_neg, hσ_abs, one_mul, abs_abs]
  exact ⟨ha1, ha1_ne, hpar, ⟨sInf, hsInf, hfin2_opp, hfin0_both⟩, hσ_eq,
    hslope, hray_of_v0 true, hray_of_v0 false, hdiff_abs, by rw [hdiff_abs]; exact ha1,
    by rw [hdiff_abs]; exact ha1.ne'⟩

/-- Non-vacuity witness for `axis_shallow_parabola_slope_diff_eq_abs`:
`a = (0, 2, 1)`, `A = (0, 2, 1)`, `κ = 1 / 2` yields a parabola with `m₂ - m₁ = 1 - (-1) = 2` and
`|m₂ - m₁| = |a 1| = 2 > 1`. -/
theorem axis_shallow_parabola_nonvacuity_witness :
    let a := mkVec3 0 2 1
    let A := mkVec3 0 2 1
    let κ : ℝ := 1 / 2
    a 0 = 0 ∧ a 2 = 1 ∧ 1 < |a 1| ∧ A ≠ 0 ∧ 0 < κ ∧ IsNondegenerateCone A a ∧
      |A 1| = (planeMaxNorm A / κ) / |a 1| ∧ |A 0| < planeMaxNorm A / κ ∧
      IsParabolaSection (taxicabCone a A κ ∩ slicingPlane) ∧
      |(1 : ℝ) - (-1 : ℝ)| = |a 1| := by
  intro a A κ
  have hA : A ≠ 0 := fun hz ↦ by have := congrArg (· 1) hz; simp [A] at this
  have hκ : 0 < κ := by dsimp [κ]; norm_num
  have hdeg : IsNondegenerateCone A a := by
    rw [isNondegenerateCone_def]; dsimp [A, a]; norm_num
  have hM : planeMaxNorm A = 2 := by
    rw [planeMaxNorm_def]; dsimp [A]; norm_num
  have hray : |A 1| = (planeMaxNorm A / κ) / |a 1| := by
    rw [hM]; dsimp [A, a, κ]; norm_num
  have hfin0 : |A 0| < planeMaxNorm A / κ := by
    rw [hM]; dsimp [A, κ]; norm_num
  have ha1 : 1 < |a 1| := by dsimp [a]; norm_num
  have hrep := axis_shallow_parabola_slope_diff_eq_abs (a := a) (A := A) (κ := κ)
    rfl rfl ha1 hA hκ hdeg hray hfin0
  exact ⟨rfl, rfl, ha1, hA, hκ, hdeg, hray, hfin0, hrep.2.2.1,
    by dsimp [a]; norm_num⟩

end AxisShallowOneDominantRepair

section IntermediateLineParabolas

private lemma abs_add_ne_one_of_intermediate {u v : ℝ}
    (h1 : 1 < |u| + |v|) (h2 : |u| < |v| + 1) (h3 : |v| < |u| + 1) :
    |u + v| ≠ 1 := by
  intro heq
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv] at h1
    rw [abs_of_nonneg (add_nonneg hu hv)] at heq; linarith
  · rw [abs_of_nonneg hu, abs_of_nonpos hv] at h2 h3
    rcases le_total 0 (u + v) with h | h <;>
      [rw [abs_of_nonneg h] at heq; rw [abs_of_nonpos h] at heq] <;> linarith
  · rw [abs_of_nonpos hu, abs_of_nonneg hv] at h2 h3
    rcases le_total 0 (u + v) with h | h <;>
      [rw [abs_of_nonneg h] at heq; rw [abs_of_nonpos h] at heq] <;> linarith
  · rw [abs_of_nonpos hu, abs_of_nonpos hv] at h1
    rw [abs_of_nonpos (add_nonpos hu hv)] at heq; linarith

/-- For an intermediate non-horizontal line `a` (`a 2 = 1`, `IsIntermediateLine a`), all three
reference lines `ρ^0, ρ^1, ρ^2` are active (`6` `(i, s) : Fin 3 × Bool` vertices total), on each
reference line `i` at most one sign `s` can be infinite, and not all three reference lines can
simultaneously carry an infinite vertex (because intermediate lines satisfy
`1 < |a 0| + |a 1|` and `||a 0| - |a 1|| < 1`, preventing `|±a 0 ± a 1| = 1`). Hence any
nondegenerate parabola has between `1` and `2` infinite vertices and between `4` and `5` finite
vertices among the `6` active vertices. -/
theorem intermediate_parabola_vertex_counts {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κ : ℝ}
    (ha2 : a 2 = 1) (hi : IsIntermediateLine a) (hA : A ≠ 0) (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a)
    (hpar : IsParabolaSection (taxicabCone a A κ ∩ slicingPlane)) :
    let infSet : Set (Fin 3 × Bool) := {p | IsInfiniteVertex a A κ p.1 p.2}
    let finSet : Set (Fin 3 × Bool) := {p | IsFiniteVertex a A κ p.1 p.2}
    (∀ i : Fin 3, IsActiveRefLine a i) ∧
      (∀ i : Fin 3, |coneLinearVal A (refDirection a i)| ≤ planeMaxNorm A / κ) ∧
      1 ≤ infSet.ncard ∧ infSet.ncard ≤ 2 ∧
      4 ≤ finSet.ncard ∧ finSet.ncard ≤ 5 ∧
      infSet.ncard + finSet.ncard = 6 := by
  classical
  intro infSet finSet
  have ha2_ne : a 2 ≠ 0 := by simp [ha2]
  have hact : ∀ i : Fin 3, IsActiveRefLine a i := isActiveRefLine_of_intermediate ha2_ne hi
  obtain ⟨hno_opp, i₀, _, s₀, hs0⟩ := (isParabolaSection_iff ha2 hA hκ hdeg).mp hpar
  have hle_all : ∀ i : Fin 3, |coneLinearVal A (refDirection a i)| ≤ planeMaxNorm A / κ := by
    intro i
    by_contra hlt; push Not at hlt
    obtain ⟨hft, hff⟩ := (isFiniteVertex_both_iff hA hκ i).mpr hlt.ne'
    exact hno_opp i (hact i) ⟨hft, hff,
      (oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hft hff).mpr hlt⟩
  have hM : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  have hq : 0 < planeMaxNorm A / κ := div_pos hM hκ
  have hnot_both : ∀ i : Fin 3,
      ¬ (IsInfiniteVertex a A κ i true ∧ IsInfiniteVertex a A κ i false) :=
    fun i ⟨hT, hF⟩ ↦ isInfiniteVertex_not_opp hA hκ hT hF
  have hnot_all_inf : ¬ (∀ i : Fin 3, ∃ s : Bool, IsInfiniteVertex a A κ i s) := by
    intro hall
    have h0 := (exists_isInfiniteVertex_iff hA hκ 0).mp (hall 0)
    have h1 := (exists_isInfiniteVertex_iff hA hκ 1).mp (hall 1)
    have h2 := (exists_isInfiniteVertex_iff hA hκ 2).mp (hall 2)
    rw [coneLinearVal_refDirection] at h0 h1 h2
    dsimp only at h0 h1 h2
    have htri := (isIntermediateLine_iff_of_z_eq_one ha2).mp hi
    rcases (abs_eq hq.le).mp h0 with hA0 | hA0 <;>
      rcases (abs_eq hq.le).mp h1 with hA1 | hA1
    · rw [hA0, hA1, show planeMaxNorm A / κ * a 0 + planeMaxNorm A / κ * a 1 =
          (planeMaxNorm A / κ) * (a 0 + a 1) by ring, abs_mul, abs_of_pos hq] at h2
      exact abs_add_ne_one_of_intermediate htri.1 htri.2.1 htri.2.2
        (mul_left_cancel₀ hq.ne' (by linarith))
    · rw [hA0, hA1, show planeMaxNorm A / κ * a 0 + -(planeMaxNorm A / κ) * a 1 =
          (planeMaxNorm A / κ) * (a 0 + (-a 1)) by ring, abs_mul, abs_of_pos hq] at h2
      have htri' : 1 < |a 0| + |-a 1| ∧ |a 0| < |-a 1| + 1 ∧ |-a 1| < |a 0| + 1 := by
        simpa [abs_neg] using htri
      exact abs_add_ne_one_of_intermediate htri'.1 htri'.2.1 htri'.2.2
        (mul_left_cancel₀ hq.ne' (by linarith))
    · rw [hA0, hA1, show -(planeMaxNorm A / κ) * a 0 + planeMaxNorm A / κ * a 1 =
          (planeMaxNorm A / κ) * (-a 0 + a 1) by ring, abs_mul, abs_of_pos hq] at h2
      have htri' : 1 < |-a 0| + |a 1| ∧ |-a 0| < |a 1| + 1 ∧ |a 1| < |-a 0| + 1 := by
        simpa [abs_neg] using htri
      exact abs_add_ne_one_of_intermediate htri'.1 htri'.2.1 htri'.2.2
        (mul_left_cancel₀ hq.ne' (by linarith))
    · rw [hA0, hA1, show -(planeMaxNorm A / κ) * a 0 + -(planeMaxNorm A / κ) * a 1 =
          (-(planeMaxNorm A / κ)) * (a 0 + a 1) by ring, abs_mul, abs_neg, abs_of_pos hq] at h2
      exact abs_add_ne_one_of_intermediate htri.1 htri.2.1 htri.2.2
        (mul_left_cancel₀ hq.ne' (by linarith))
  have hsum_card : infSet.ncard + finSet.ncard = 6 := by
    have hdisj : Disjoint infSet finSet :=
      Set.disjoint_iff.mpr fun p ⟨h1, h2⟩ ↦ h2 h1
    have hunion : infSet ∪ finSet = Set.univ := by
      ext p; simp only [infSet, finSet, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact eq_or_ne (vertexDenom a A κ p.1 p.2) 0
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion,
      Set.ncard_univ (Fin 3 × Bool), Nat.card_eq_fintype_card]
    decide
  have hinf_ge : 1 ≤ infSet.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨(i₀, s₀), hs0⟩
  have hinf_le : infSet.ncard ≤ 2 := by
    have hex_i : ∃ k : Fin 3, ∀ s : Bool, ¬ IsInfiniteVertex a A κ k s := by
      by_contra hnot; push Not at hnot; exact hnot_all_inf hnot
    obtain ⟨k, hk⟩ := hex_i
    have hle_sub := Set.ncard_le_ncard_of_injOn (s := infSet) (fun p : Fin 3 × Bool ↦ p.1)
      (fun p hp ↦ show p.1 ∈ {i : Fin 3 | i ≠ k} from fun hpk ↦
        hk p.2 (hpk ▸ (hp : IsInfiniteVertex a A κ p.1 p.2)))
      (fun ⟨i₁, s₁⟩ h1 ⟨i₂, s₂⟩ h2 heq ↦ by
        dsimp only at heq; subst heq
        have hs_eq : s₁ = s₂ := by
          cases s₁ <;> cases s₂
          · rfl
          · exact False.elim (hnot_both i₁ ⟨h2, h1⟩)
          · exact False.elim (hnot_both i₁ ⟨h1, h2⟩)
          · rfl
        subst hs_eq; rfl)
      (Set.toFinite _)
    have hcard_sub : ({i : Fin 3 | i ≠ k} : Set (Fin 3)).ncard = 2 := by
      have hset : ({i : Fin 3 | i ≠ k} : Set (Fin 3)) =
          (Finset.univ.erase k : Finset (Fin 3)) := by
        ext i; simp
      rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ k)]
      decide
    linarith
  refine ⟨hact, hle_all, hinf_ge, hinf_le, by omega, by omega, hsum_card⟩

/-- Generic 5-vertex theorem for intermediate-line parabolas: whenever a unique `(i₀, s₀)` among
the `6` active vertices is infinite (i.e., `|coneLinearVal A (refDirection a j)| < M / κ` for the
other two active reference lines `j ≠ i₀`), the intermediate-line parabola has exact counts of
`5` finite vertices and `1` infinite vertex. -/
theorem intermediate_parabola_five_vertices_of_unique_inf {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κ : ℝ}
    (ha2 : a 2 = 1) (hi : IsIntermediateLine a) (hA : A ≠ 0) (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) {i₀ : Fin 3} {s₀ : Bool}
    (hinf : IsInfiniteVertex a A κ i₀ s₀)
    (hlt : ∀ j : Fin 3, j ≠ i₀ → |coneLinearVal A (refDirection a j)| < planeMaxNorm A / κ) :
    let infSet : Set (Fin 3 × Bool) := {p | IsInfiniteVertex a A κ p.1 p.2}
    let finSet : Set (Fin 3 × Bool) := {p | IsFiniteVertex a A κ p.1 p.2}
    (∀ i : Fin 3, IsActiveRefLine a i) ∧
      IsParabolaSection (taxicabCone a A κ ∩ slicingPlane) ∧
      infSet = {(i₀, s₀)} ∧
      infSet.ncard = 1 ∧
      finSet.ncard = 5 := by
  classical
  intro infSet finSet
  have ha2_ne : a 2 ≠ 0 := by simp [ha2]
  have hact : ∀ i : Fin 3, IsActiveRefLine a i := isActiveRefLine_of_intermediate ha2_ne hi
  have hfin_opp : IsFiniteVertex a A κ i₀ (!s₀) := isInfiniteVertex_not_opp hA hκ hinf
  have hfin_other : ∀ j : Fin 3, j ≠ i₀ →
      IsFiniteVertex a A κ j true ∧ IsFiniteVertex a A κ j false := fun j hj ↦
    (isFiniteVertex_both_iff hA hκ j).mpr (hlt j hj).ne
  have hpar : IsParabolaSection (taxicabCone a A κ ∩ slicingPlane) := by
    rw [isParabolaSection_iff ha2 hA hκ hdeg]
    refine ⟨fun i _ ⟨hT, hF, hopp⟩ ↦ ?_, i₀, hact i₀, s₀, hinf⟩
    have hgt := (oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hT hF).mp hopp
    by_cases hij : i = i₀
    · subst hij
      have h_eq := (exists_isInfiniteVertex_iff hA hκ i).mp ⟨s₀, hinf⟩
      linarith
    · linarith [hlt i hij]
  have hinf_eq : infSet = {(i₀, s₀)} := by
    ext ⟨i, s⟩
    simp only [infSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hij : i = i₀
      · subst hij
        refine ⟨rfl, ?_⟩
        by_contra hne
        have hopp : s = !s₀ := by cases s <;> cases s₀ <;> simp_all
        subst hopp; exact hfin_opp h
      · exfalso
        have hf := hfin_other i hij
        cases s <;> [exact hf.2 h; exact hf.1 h]
    · rintro ⟨rfl, rfl⟩; exact hinf
  have hcounts := intermediate_parabola_vertex_counts ha2 hi hA hκ hdeg hpar
  have hinf_card : infSet.ncard = 1 := by rw [hinf_eq, Set.ncard_singleton]
  have hsum : infSet.ncard + finSet.ncard = 6 := hcounts.2.2.2.2.2.2
  exact ⟨hact, hpar, hinf_eq, hinf_card, by omega⟩

/-- Generic 5-vertex theorem matching the strip geometry (`unitSphereVertex` / `a` boundary
condition): if `a` is intermediate (`a 2 = 1`) and `C(ℓ_a, P_A, κ) ∩ S` is a nondegenerate parabola
with at most one of `e^{0±}, e^{1±}, a` on `∂Q_{A, κ}` (i.e., `|coneLinearVal A (refDirection a j)|`
`< M / κ` for all `j ≠ i₀`), then all `3` reference lines are active and the parabola has exact
count of `5` finite vertices and `1` infinite vertex. -/
theorem intermediate_parabola_five_vertices {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κ : ℝ}
    (ha2 : a 2 = 1) (hi : IsIntermediateLine a) (hA : A ≠ 0) (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a)
    (hpar : IsParabolaSection (taxicabCone a A κ ∩ slicingPlane))
    (hunique : ∃ i₀ : Fin 3, ∀ j : Fin 3, j ≠ i₀ →
      |coneLinearVal A (refDirection a j)| < planeMaxNorm A / κ) :
    let infSet : Set (Fin 3 × Bool) := {p | IsInfiniteVertex a A κ p.1 p.2}
    let finSet : Set (Fin 3 × Bool) := {p | IsFiniteVertex a A κ p.1 p.2}
    (∀ i : Fin 3, IsActiveRefLine a i) ∧ infSet.ncard = 1 ∧ finSet.ncard = 5 := by
  intro infSet finSet
  obtain ⟨i₀, hi₀⟩ := hunique
  obtain ⟨_, j₀, _, s₀, hs0⟩ := (isParabolaSection_iff ha2 hA hκ hdeg).mp hpar
  have hji : j₀ = i₀ := by
    by_contra hne
    have hf := (isFiniteVertex_both_iff hA hκ j₀).mpr (hi₀ j₀ hne).ne
    cases s₀ <;> [exact hf.2 hs0; exact hf.1 hs0]
  subst hji
  have h5 := intermediate_parabola_five_vertices_of_unique_inf ha2 hi hA hκ hdeg hs0 hi₀
  exact ⟨h5.1, h5.2.2.2.1, h5.2.2.2.2⟩

/-- Concrete non-vacuity witness for `intermediate_parabola_five_vertices`:
`a = (3 / 4, 3 / 4, 1)` (intermediate), `A = (1 / 4, 1, 1)`, `κ = 1` gives `M / κ = 1`,
`|A 0| = 1 / 4 < 1`, `|A 1| = 1`, `|A 0 * a 0 + A 1 * a 1| = 15 / 16 < 1`, so `v^{1+}` is the
unique infinite vertex and all `5` remaining active vertices are pairwise distinct finite vertices
of the parabola. -/
theorem intermediate_parabola_five_vertices_witness :
    let a := mkVec3 (3 / 4) (3 / 4) 1
    let A := mkVec3 (1 / 4) 1 1
    let κ : ℝ := 1
    let infSet : Set (Fin 3 × Bool) := {p | IsInfiniteVertex a A κ p.1 p.2}
    let finSet : Set (Fin 3 × Bool) := {p | IsFiniteVertex a A κ p.1 p.2}
    let verts : Fin 5 → PiLp 1 (fun _ : Fin 3 ↦ ℝ)
      | 0 => nonhorizontalVertex a A κ 0 true
      | 1 => nonhorizontalVertex a A κ 0 false
      | 2 => nonhorizontalVertex a A κ 1 false
      | 3 => nonhorizontalVertex a A κ 2 true
      | 4 => nonhorizontalVertex a A κ 2 false
    a 2 = 1 ∧ IsIntermediateLine a ∧ A ≠ 0 ∧ 0 < κ ∧ IsNondegenerateCone A a ∧
      (∀ i : Fin 3, IsActiveRefLine a i) ∧
      IsParabolaSection (taxicabCone a A κ ∩ slicingPlane) ∧
      infSet = {(1, true)} ∧ infSet.ncard = 1 ∧ finSet.ncard = 5 ∧
      (∀ k : Fin 5, verts k ∈ taxicabCone a A κ ∩ slicingPlane) ∧
      Function.Injective verts := by
  intro a A κ infSet finSet verts
  have ha2 : a 2 = 1 := rfl
  have hi : IsIntermediateLine a :=
    (isIntermediateLine_iff_of_z_eq_one ha2).mpr (by simp [a]; norm_num)
  have hA : A ≠ 0 := fun hz ↦ by have := congrArg (· 1) hz; simp [A] at this
  have hdeg : IsNondegenerateCone A a := by
    rw [isNondegenerateCone_def]; simp [A, a]; norm_num
  have hM : planeMaxNorm A = 1 := by rw [planeMaxNorm_def]; simp [A]; norm_num
  have hinf : IsInfiniteVertex a A κ 1 true := by
    rw [isInfiniteVertex_def, vertexDenom_one, signReal_true, hM]; simp [A, κ]
  have hlt : ∀ j : Fin 3, j ≠ 1 → |coneLinearVal A (refDirection a j)| < planeMaxNorm A / κ := by
    intro j hj
    rw [hM, coneLinearVal_refDirection]
    fin_cases j <;> simp [A, a, κ] at hj ⊢ <;> norm_num
  have h5 := intermediate_parabola_five_vertices_of_unique_inf ha2 hi hA zero_lt_one hdeg hinf hlt
  have hfin_k : ∀ k : Fin 5, verts k ∈ taxicabCone a A κ ∩ slicingPlane := by
    have hmem : ∀ i s, IsFiniteVertex a A κ i s →
        nonhorizontalVertex a A κ i s ∈ taxicabCone a A κ ∩ slicingPlane := fun i s hf ↦
      ⟨nonhorizontalVertex_mem_taxicabCone ha2 hA zero_lt_one (h5.1 i) hdeg hf,
        nonhorizontalVertex_mem_slicingPlane ha2 κ i s⟩
    have hf0 : IsFiniteVertex a A κ 0 true ∧ IsFiniteVertex a A κ 0 false :=
      (isFiniteVertex_both_iff hA zero_lt_one 0).mpr (hlt 0 (by decide)).ne
    have hf1F : IsFiniteVertex a A κ 1 false := isInfiniteVertex_not_opp hA zero_lt_one hinf
    have hf2 : IsFiniteVertex a A κ 2 true ∧ IsFiniteVertex a A κ 2 false :=
      (isFiniteVertex_both_iff hA zero_lt_one 2).mpr (hlt 2 (by decide)).ne
    intro k; fin_cases k
    · exact hmem 0 true hf0.1
    · exact hmem 0 false hf0.2
    · exact hmem 1 false hf1F
    · exact hmem 2 true hf2.1
    · exact hmem 2 false hf2.2
  have hinj : Function.Injective verts := by
    have hv_val : ∀ k : Fin 5, verts k = match k with
        | 0 => mkVec3 (10 / 3) (3 / 4) 1
        | 1 => mkVec3 (-4 / 5) (3 / 4) 1
        | 2 => mkVec3 (3 / 4) (-7 / 32) 1
        | 3 => mkVec3 24 24 1
        | 4 => mkVec3 0 0 1 := by
      intro k
      fin_cases k
      · change nonhorizontalVertex a A κ 0 true = _
        rw [nonhorizontalVertex_def, coneLinearVal_def, vertexDenom_zero, hM]
        ext i; fin_cases i <;> simp [a, A, κ]; norm_num
      · change nonhorizontalVertex a A κ 0 false = _
        rw [nonhorizontalVertex_def, coneLinearVal_def, vertexDenom_zero, hM]
        ext i; fin_cases i <;> simp [a, A, κ]; norm_num
      · change nonhorizontalVertex a A κ 1 false = _
        rw [nonhorizontalVertex_def, coneLinearVal_def, vertexDenom_one, hM]
        ext i; fin_cases i <;> simp [a, A, κ]; norm_num
      · change nonhorizontalVertex a A κ 2 true = _
        rw [nonhorizontalVertex_def, coneLinearVal_def, vertexDenom_two, hM]
        ext i; fin_cases i <;> simp [a, A, κ] <;> norm_num
      · change nonhorizontalVertex a A κ 2 false = _
        rw [nonhorizontalVertex_def, coneLinearVal_def, vertexDenom_two, hM]
        ext i; fin_cases i <;> simp [a, A, κ] <;> norm_num
    intro i j hij
    have h0 := congrArg (· 0) hij
    rw [hv_val i, hv_val j] at h0
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact False.elim (by
          dsimp only at h0
          simp only [mkVec3_zero] at h0
          norm_num at h0)
  exact ⟨ha2, hi, hA, zero_lt_one, hdeg, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2,
    hfin_k, hinj⟩

end IntermediateLineParabolas

end Papers.arxiv_2207_07865
