module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.SectionConstruction
import Mathlib.Tactic.FinCases

/-!
# Sections 6.3–6.4: Redundancy of Conic Sections and Traditional Taxicab Conics

This module formalizes Sections 6.3 and 6.4 of *A new perspective on taxicab conic sections*
(`arXiv:2207.07865`) under standard Lean axioms.

## Main declarations

* `AreSimilarSections`, `homothetyEquiv`, `translateEquiv`: similarity of conic sections in
  `(ℝ³, d)` as an equivalence relation, together with homothety and translation constructors.
* `vertexDev`, `vertexDev_ratio_steepLine`, `steeplinethm`, `steeplinethm_nonvacuity_witness`,
  `not_areSimilarSections_nonsteep_transitional`: Section 6.3.1,
  including steep/transitionally-steep similarity, a non-vacuity witness, and a negative witness
  for non-steep transitional lines.
* `ParallelSlicePlanes`, `parallelFlipSign`, `vertexDev_ratio_parallelPlanes_steepOrTrans`,
  `vertexDev_ratio_parallelPlanes_shallowOrTrans`, `parallelPlanes_similar_steepOrTrans`,
  `parallelPlanes_similar_shallowOrTrans_of_ne_zero_zero`,
  `parallelPlanes_similar_shallowOrTrans_of_ne_zero_one`, `parallelplanethm_nonhorizontal`,
  `parallelplanethm_horizontal`, `parallelplanethm`, `parallelplanethm_nonvacuity_witness`:
  Section 6.3.2.
* `sliceAffineLine`, `focusDirectrixConic`, `taxicabCone_inter_slicingPlane_eq_sphere`,
  `infDist_taxicabPlane_eq_infDist_planeSliceLine`,
  `infDist_taxicabLine_eq_dist_of_steepOrTrans`,
  `taxicabCone_inter_slicingPlane_eq_focusDirectrixConic`,
  `exists_taxicabCone_eq_focusDirectrixConic_of_steep`,
  `exists_taxicabCone_translate_focusDirectrixConic`: Section 6.4, realizing traditional
  taxicab circles and focus-directrix conic sections as slices of cones.
* `nearMissA`, `nearMiss_a`, `nearMissSection`, `nearMissSection_eq_union`,
  `isParabolaSection_nearMissSection`, `focusDirectrixParabola_edge_slopes_diff_one`,
  `nearMissSection_ne_focusDirectrixConic`: Section 6.4.1, showing that the cone-slice parabola
  for `A = (1, 4, 1)`, `a = (2, 0, 1)`, `κ = 1` is not a focus-directrix parabola for any focus
  or directrix.

## Source correspondence

* Section 6.3.1: `vertexDev`, `vertexDev_ratio_steepLine`,
  `steeplinethm`, `steeplinethm_nonvacuity_witness`,
  `not_areSimilarSections_nonsteep_transitional`.
* Section 6.3.2: `ParallelSlicePlanes`, `parallelFlipSign`,
  `vertexDev_ratio_parallelPlanes_steepOrTrans`,
  `vertexDev_ratio_parallelPlanes_shallowOrTrans`, `parallelPlanes_similar_steepOrTrans`,
  `parallelPlanes_similar_shallowOrTrans_of_ne_zero_zero`,
  `parallelPlanes_similar_shallowOrTrans_of_ne_zero_one`, `parallelplanethm_nonhorizontal`,
  `parallelplanethm_horizontal`, `parallelplanethm`, `parallelplanethm_nonvacuity_witness`.
* Section 6.4: `taxicabCone_inter_slicingPlane_eq_sphere`, `focusDirectrixConic`,
  `infDist_taxicabPlane_eq_infDist_planeSliceLine`,
  `infDist_taxicabLine_eq_dist_of_steepOrTrans`,
  `taxicabCone_inter_slicingPlane_eq_focusDirectrixConic`,
  `exists_taxicabCone_eq_focusDirectrixConic_of_steep`,
  `exists_taxicabCone_translate_focusDirectrixConic`.
* Section 6.4.1 (Near misses): `nearMissA`, `nearMiss_a`, `nearMissSection`,
  `nearMissSection_eq_union`, `isParabolaSection_nearMissSection`, `sliceAffineLine`,
  `focusDirectrixParabola_edge_slopes_diff_one`, `nearMissSection_ne_focusDirectrixConic`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_07865

open Metric Set
open scoped ENNReal

section Similarity

/-- Two subsets `S₁, S₂ ⊆ ℝ³` are similar in the taxicab metric if there is a bijection `f` of
`ℝ³` scaling all taxicab distances by a positive factor `c > 0` with `f '' S₁ = S₂`. -/
def AreSimilarSections (S₁ S₂ : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) : Prop :=
  ∃ (c : ℝ) (f : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ≃ PiLp 1 (fun _ : Fin 3 ↦ ℝ)),
    0 < c ∧ (∀ x y, dist (f x) (f y) = c * dist x y) ∧ f '' S₁ = S₂

theorem areSimilarSections_def (S₁ S₂ : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) :
    AreSimilarSections S₁ S₂ ↔
      ∃ (c : ℝ) (f : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ≃ PiLp 1 (fun _ : Fin 3 ↦ ℝ)),
        0 < c ∧ (∀ x y, dist (f x) (f y) = c * dist x y) ∧ f '' S₁ = S₂ := by rfl

theorem AreSimilarSections.refl (S : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) :
    AreSimilarSections S S :=
  ⟨1, Equiv.refl _, one_pos, fun _ _ ↦ by simp, by simp⟩

theorem AreSimilarSections.symm {S₁ S₂ : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))}
    (h : AreSimilarSections S₁ S₂) : AreSimilarSections S₂ S₁ := by
  obtain ⟨c, f, hc, hdist, himg⟩ := h
  refine ⟨c⁻¹, f.symm, inv_pos.mpr hc, ?_, by rw [← himg, Equiv.symm_image_image]⟩
  intro x y
  have hmul := hdist (f.symm x) (f.symm y)
  simp only [Equiv.apply_symm_apply] at hmul
  rw [hmul, inv_mul_cancel_left₀ hc.ne']

theorem AreSimilarSections.trans {S₁ S₂ S₃ : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))}
    (h₁₂ : AreSimilarSections S₁ S₂) (h₂₃ : AreSimilarSections S₂ S₃) :
    AreSimilarSections S₁ S₃ := by
  obtain ⟨c₁, f₁, hc₁, hdist₁, himg₁⟩ := h₁₂
  obtain ⟨c₂, f₂, hc₂, hdist₂, himg₂⟩ := h₂₃
  refine ⟨c₂ * c₁, f₁.trans f₂, mul_pos hc₂ hc₁,
    fun x y ↦ by simp only [Equiv.trans_apply, hdist₂, hdist₁, mul_assoc],
    by rw [Equiv.coe_trans, Set.image_comp, himg₁, himg₂]⟩

/-- Homothety bijection `x ↦ p + r • (x - q)` on `(ℝ³, d)` for `r ≠ 0`. -/
noncomputable def homothetyEquiv (p q : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (r : ℝ) (hr : r ≠ 0) :
    PiLp 1 (fun _ : Fin 3 ↦ ℝ) ≃ PiLp 1 (fun _ : Fin 3 ↦ ℝ) where
  toFun x := p + r • (x - q)
  invFun y := q + r⁻¹ • (y - p)
  left_inv x := by
    dsimp only
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul, add_sub_cancel]
  right_inv y := by
    dsimp only
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]

theorem homothetyEquiv_def (p q : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (r : ℝ) (hr : r ≠ 0) :
    (homothetyEquiv p q r hr : PiLp 1 (fun _ : Fin 3 ↦ ℝ) → PiLp 1 (fun _ : Fin 3 ↦ ℝ)) =
      fun x ↦ p + r • (x - q) := by rfl

@[simp]
theorem homothetyEquiv_apply (p q : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (r : ℝ) (hr : r ≠ 0)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    homothetyEquiv p q r hr x = p + r • (x - q) := by rfl

@[simp]
theorem homothetyEquiv_symm_apply (p q : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (r : ℝ) (hr : r ≠ 0)
    (y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    (homothetyEquiv p q r hr).symm y = q + r⁻¹ • (y - p) := by rfl

theorem dist_homothetyEquiv (p q : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (r : ℝ) (hr : r ≠ 0)
    (x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    dist (homothetyEquiv p q r hr x) (homothetyEquiv p q r hr y) = |r| * dist x y := by
  rw [homothetyEquiv_apply, homothetyEquiv_apply, dist_add_left, dist_smul_taxicab, dist_sub_right]

theorem areSimilarSections_of_homothety {S₁ S₂ : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))}
    (p q : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) {r : ℝ} (hr : r ≠ 0)
    (hmem : ∀ x, x ∈ S₁ ↔ p + r • (x - q) ∈ S₂) :
    AreSimilarSections S₁ S₂ := by
  refine ⟨|r|, homothetyEquiv p q r hr, abs_pos.mpr hr, dist_homothetyEquiv p q r hr, ?_⟩
  ext y
  rw [Equiv.image_eq_preimage_symm, mem_preimage, hmem]
  have h := (homothetyEquiv p q r hr).apply_symm_apply y
  rw [homothetyEquiv_apply] at h; rw [h]

/-- Translation bijection `x ↦ x + v` on `(ℝ³, d)`. -/
def translateEquiv (v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    PiLp 1 (fun _ : Fin 3 ↦ ℝ) ≃ PiLp 1 (fun _ : Fin 3 ↦ ℝ) where
  toFun x := x + v
  invFun y := y - v
  left_inv x := add_sub_cancel_right x v
  right_inv y := sub_add_cancel y v

theorem translateEquiv_def (v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    (translateEquiv v : PiLp 1 (fun _ : Fin 3 ↦ ℝ) → PiLp 1 (fun _ : Fin 3 ↦ ℝ)) =
      fun x ↦ x + v := by rfl

@[simp]
theorem translateEquiv_apply (v x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    translateEquiv v x = x + v := by rfl

@[simp]
theorem translateEquiv_symm_apply (v y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    (translateEquiv v).symm y = y - v := by rfl

theorem dist_translateEquiv (v x y : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    dist (translateEquiv v x) (translateEquiv v y) = 1 * dist x y := by
  simp [dist_add_right]

theorem areSimilarSections_of_translate {S₁ S₂ : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))}
    (v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (hmem : ∀ x, x ∈ S₁ ↔ x + v ∈ S₂) :
    AreSimilarSections S₁ S₂ := by
  refine ⟨1, translateEquiv v, one_pos, dist_translateEquiv v, ?_⟩
  ext y
  rw [Equiv.image_eq_preimage_symm, mem_preimage, hmem, translateEquiv_symm_apply, sub_add_cancel]

end Similarity

section SteepLines

/-- Signed vertex deviation `r_a^{i s} = coneLinearVal A a / vertexDenom a A κ i s` along
reference line `ρ^i` from `a`. -/
noncomputable def vertexDev (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (i : Fin 3) (s : Bool) : ℝ :=
  coneLinearVal A a / vertexDenom a A κ i s

theorem vertexDev_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (i : Fin 3) (s : Bool) :
    vertexDev a A κ i s = coneLinearVal A a / vertexDenom a A κ i s := by rfl

theorem nonhorizontalVertex_eq_add_vertexDev (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (i : Fin 3) (s : Bool) :
    nonhorizontalVertex a A κ i s = a + vertexDev a A κ i s • refDirection a i := by
  rw [nonhorizontalVertex_def, vertexDev_def]

/-- Vertex deviation ratio identity for two steep or transitionally steep defining lines with a
common defining plane: for `i ∈ {0, 1}` and `s : Bool`,
`r_a^{i s} / r_b^{i s} = coneLinearVal A a / coneLinearVal A b`. -/
theorem vertexDev_ratio_steepLine {a b A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κ : ℝ}
    {i : Fin 3} (hi : i = 0 ∨ i = 1) (s : Bool)
    (hfin : IsFiniteVertex a A κ i s) (hdegb : IsNondegenerateCone A b) :
    vertexDev a A κ i s / vertexDev b A κ i s = coneLinearVal A a / coneLinearVal A b := by
  have hDb : coneLinearVal A b ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A b).mp hdegb
  have hden_eq : vertexDenom b A κ i s = vertexDenom a A κ i s := by
    rcases hi with rfl | rfl <;> simp only [vertexDenom_zero, vertexDenom_one]
  rw [vertexDev_def, vertexDev_def, hden_eq]
  have hden : vertexDenom a A κ i s ≠ 0 := hfin
  field_simp [hden, hDb]

/-- For a steep or transitionally steep defining line (`a 2 = 1`, `|a 0| + |a 1| ≤ 1`), the
taxicab distance from any point `x ∈ S` to `ℓ_a` equals `dist x a`. -/
theorem infDist_taxicabLine_eq_dist_of_steepOrTrans {a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (ha : |a 0| + |a 1| ≤ 1) (hx : x ∈ slicingPlane) :
    Metric.infDist x (taxicabLine a) = dist x a := by
  have ha_ne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  have hdom : Dominates a 2 ∨ TransitionallyDominates a 2 := by
    rcases lt_or_eq_of_le ha with hlt | heq
    · exact Or.inl ((isSteepLine_iff_of_z_eq_one ha2).mpr hlt)
    · exact dominates_or_transitionallyDominates_of_hasActiveDistCoord
        (hasActiveDistCoord_two_of_transitionallySteep ha2 heq)
  have hres := infDist_taxicabLine_of_dominates_or_transitionallyDominates ha_ne
    (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
    hdom x
  rw [hres.2.2.1, dist_taxicab_fin3, ha2, mem_slicingPlane_iff.mp hx, div_one, div_one, mul_one,
    mul_one, sub_self, abs_zero, add_zero]

/-- Steep-line similarity theorem (including transitionally steep lines): if `a` and `b`
represent steep or transitionally steep lines (`a 2 = b 2 = 1`, `|a 0| + |a 1| ≤ 1`,
`|b 0| + |b 1| ≤ 1`), `A ≠ 0`, and neither cone is degenerate, then `C(ℓ_a, P_A, κ) ∩ S` and
`C(ℓ_b, P_A, κ) ∩ S` are similar via homothety. -/
theorem steeplinethm {a b A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κ : ℝ}
    (ha2 : a 2 = 1) (hb2 : b 2 = 1)
    (ha : |a 0| + |a 1| ≤ 1) (hb : |b 0| + |b 1| ≤ 1)
    (hA : A ≠ 0) (hdega : IsNondegenerateCone A a) (hdegb : IsNondegenerateCone A b) :
    AreSimilarSections (taxicabCone a A κ ∩ slicingPlane) (taxicabCone b A κ ∩ slicingPlane) := by
  have hDa : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdega
  have hDb : coneLinearVal A b ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A b).mp hdegb
  let r : ℝ := coneLinearVal A b / coneLinearVal A a
  have hr : r ≠ 0 := div_ne_zero hDb hDa
  have hr_abs : 0 < |r| := abs_pos.mpr hr
  refine areSimilarSections_of_homothety b a hr fun x ↦ ?_
  have hS : x ∈ slicingPlane ↔ b + r • (x - a) ∈ slicingPlane := by
    simp only [mem_slicingPlane_iff, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, ha2, hb2]
    refine ⟨fun hx ↦ by rw [hx]; ring, fun h ↦ ?_⟩
    have hmul : r * (x 2 - 1) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hr]
  have hdist : dist (b + r • (x - a)) b = |r| * dist x a := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  have hlin : coneLinearVal A (b + r • (x - a)) = r * coneLinearVal A x := by
    rw [coneLinearVal_add, coneLinearVal_smul, sub_eq_add_neg, coneLinearVal_add,
      ← neg_one_smul ℝ a, coneLinearVal_smul]
    dsimp [r]; field_simp [hDa]; ring
  simp only [mem_inter_iff]
  refine ⟨fun ⟨hxC, hxS⟩ ↦ ⟨?_, hS.mp hxS⟩, fun ⟨hyC, hyS⟩ ↦ ⟨?_, hS.mpr hyS⟩⟩
  · rw [mem_taxicabCone_iff, infDist_taxicabLine_eq_dist_of_steepOrTrans ha2 ha hxS,
      infDist_taxicabPlane_eq_div_planeMaxNorm hA] at hxC
    rw [mem_taxicabCone_iff, infDist_taxicabLine_eq_dist_of_steepOrTrans hb2 hb (hS.mp hxS),
      infDist_taxicabPlane_eq_div_planeMaxNorm hA, hdist, hlin, abs_mul, hxC]
    ring
  · have hxS := hS.mpr hyS
    rw [mem_taxicabCone_iff, infDist_taxicabLine_eq_dist_of_steepOrTrans hb2 hb hyS,
      infDist_taxicabPlane_eq_div_planeMaxNorm hA, hdist, hlin, abs_mul] at hyC
    rw [mem_taxicabCone_iff, infDist_taxicabLine_eq_dist_of_steepOrTrans ha2 ha hxS,
      infDist_taxicabPlane_eq_div_planeMaxNorm hA]
    exact mul_left_cancel₀ hr_abs.ne' (by rw [hyC]; ring)

/-- Concrete joint-hypothesis non-vacuity witness for `steeplinethm`. -/
theorem steeplinethm_nonvacuity_witness :
    let a := mkVec3 0 0 1
    let b := mkVec3 (1 / 2) 0 1
    let A := mkVec3 1 0 2
    a 2 = 1 ∧ b 2 = 1 ∧ IsSteepLine a ∧ IsSteepLine b ∧
      |a 0| + |a 1| ≤ 1 ∧ |b 0| + |b 1| ≤ 1 ∧ A ≠ 0 ∧
      IsNondegenerateCone A a ∧ IsNondegenerateCone A b ∧
      AreSimilarSections (taxicabCone a A 1 ∩ slicingPlane)
        (taxicabCone b A 1 ∩ slicingPlane) := by
  intro a b A
  have ha : |a 0| + |a 1| ≤ 1 := by simp [a]
  have hb : |b 0| + |b 1| ≤ 1 := by simp [b]; norm_num
  have hA : A ≠ 0 := fun hz ↦ by have := congrArg (· 0) hz; simp [A] at this
  have hdega : IsNondegenerateCone A a := by simp [isNondegenerateCone_def, A, a]
  have hdegb : IsNondegenerateCone A b := by simp [isNondegenerateCone_def, A, b]; norm_num
  refine ⟨rfl, rfl, (isSteepLine_iff_of_z_eq_one rfl).mpr (by simp [a]),
    (isSteepLine_iff_of_z_eq_one rfl).mpr (by simp [b]; norm_num), ha, hb, hA, hdega, hdegb,
    steeplinethm rfl rfl ha hb hA hdega hdegb⟩

private lemma nonsteepTrans_mem_iff {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ taxicabCone (mkVec3 2 1 1) (mkVec3 0 0 1) 1 ∩ slicingPlane ↔
      x 2 = 1 ∧ |x 1 - x 0 / 2| + |1 - x 0 / 2| = 1 := by
  let b := mkVec3 2 1 1
  have hb_ne : b ≠ 0 := fun hz ↦ by have := congrArg (· 2) hz; simp [b] at this
  have htd : TransitionallyDominates b 0 := by
    have hf0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by ext i; fin_cases i <;> simp
    rw [transitionallyDominates_def, hf0, Finset.sum_pair (by decide)]
    simp [b]; norm_num
  have hd := (infDist_taxicabLine_of_dominates_or_transitionallyDominates hb_ne
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    (Or.inr htd) x).2.2.1
  have hA_ne : mkVec3 0 0 1 ≠ 0 := fun hz ↦ by have := congrArg (· 2) hz; simp at this
  have hM : planeMaxNorm (mkVec3 0 0 1) = 1 := by rw [planeMaxNorm_def]; simp
  rw [mem_inter_iff, mem_taxicabCone_iff, mem_slicingPlane_iff, hd,
    infDist_taxicabPlane_eq hA_ne, hM]
  simp only [b, mkVec3_zero, mkVec3_one, mkVec3_two, zero_mul, zero_add, one_mul, div_one]
  have hhalf : (1 : ℝ) / 2 * x 0 = x 0 / 2 := by ring
  rw [hhalf]
  exact ⟨fun ⟨h1, hx2⟩ ↦ ⟨hx2, by rwa [hx2, abs_one] at h1⟩,
    fun ⟨hx2, h1⟩ ↦ ⟨by rwa [hx2, abs_one], hx2⟩⟩

private lemma nonsteepTrans_bounds {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hx : x ∈ taxicabCone (mkVec3 2 1 1) (mkVec3 0 0 1) 1 ∩ slicingPlane) :
    x 2 = 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 := by
  obtain ⟨hx2, heq⟩ := nonsteepTrans_mem_iff.mp hx
  have hx0 : |1 - x 0 / 2| ≤ 1 := by linarith [abs_nonneg (x 1 - x 0 / 2)]
  have hx1 : |x 1 - 1| ≤ 1 := by
    calc |x 1 - 1| = |(x 1 - x 0 / 2) - (1 - x 0 / 2)| := by ring_nf
      _ ≤ |x 1 - x 0 / 2| + |1 - x 0 / 2| := abs_sub _ _
      _ = 1 := heq
  rw [abs_le] at hx0 hx1
  exact ⟨hx2, by linarith, by linarith, by linarith, by linarith⟩

/-- Section 6.3.1 negative transitional non-similarity (`taxicab-conic-sections.tex:1310`):
for `a = (1, 0, 1)` (transitionally steep), `b = (2, 1, 1)` (non-steep transitional),
`A = (0, 0, 1)`, and `κ = 1`, both lines are transitional and non-steep with nondegenerate cones,
yet `C(ℓ_a, P_A, 1) ∩ S` and `C(ℓ_b, P_A, 1) ∩ S` are not similar. -/
theorem not_areSimilarSections_nonsteep_transitional :
    let a := mkVec3 1 0 1
    let b := mkVec3 2 1 1
    let A := mkVec3 0 0 1
    a 2 = 1 ∧ b 2 = 1 ∧
      IsTransitionalLine a ∧ ¬ IsSteepLine a ∧
      IsTransitionalLine b ∧ ¬ IsSteepLine b ∧
      A ≠ 0 ∧ IsNondegenerateCone A a ∧ IsNondegenerateCone A b ∧
      ¬ AreSimilarSections (taxicabCone a A 1 ∩ slicingPlane)
        (taxicabCone b A 1 ∩ slicingPlane) := by
  intro a b A
  have ha_t : IsTransitionalLine a :=
    (isTransitionalLine_iff_of_z_eq_one rfl).mpr (Or.inl (by simp [a]))
  have hb_t : IsTransitionalLine b :=
    (isTransitionalLine_iff_of_z_eq_one rfl).mpr (Or.inr (Or.inl (by simp [b]; norm_num)))
  have ha_ns : ¬ IsSteepLine a := by rw [isSteepLine_iff_of_z_eq_one rfl]; simp [a]
  have hb_ns : ¬ IsSteepLine b := by rw [isSteepLine_iff_of_z_eq_one rfl]; simp [b]
  have hA : A ≠ 0 := fun hz ↦ by have := congrArg (· 2) hz; simp [A] at this
  have hdega : IsNondegenerateCone A a := by simp [isNondegenerateCone_def, A, a]
  have hdegb : IsNondegenerateCone A b := by simp [isNondegenerateCone_def, A, b]
  refine ⟨rfl, rfl, ha_t, ha_ns, hb_t, hb_ns, hA, hdega, hdegb, ?_⟩
  rintro ⟨c, f, hc, hdist, himg⟩
  have hmem_b : ∀ p, p ∈ taxicabCone a A 1 ∩ slicingPlane →
      f p ∈ taxicabCone b A 1 ∩ slicingPlane := fun p hp ↦ himg ▸ mem_image_of_mem f hp
  have ha_sph : taxicabCone a A 1 ∩ slicingPlane = Metric.sphere a 1 ∩ slicingPlane := by
    have hM : planeMaxNorm A = 1 := by rw [planeMaxNorm_def]; simp [A]
    ext x
    simp only [mem_inter_iff, mem_taxicabCone_iff, Metric.mem_sphere]
    refine ⟨fun ⟨hxC, hxS⟩ ↦ ⟨?_, hxS⟩, fun ⟨hxS_sp, hxS⟩ ↦ ⟨?_, hxS⟩⟩
    · rw [infDist_taxicabLine_eq_dist_of_steepOrTrans rfl (by simp [a]) hxS,
        infDist_taxicabPlane_eq hA, hM] at hxC
      simpa [A, mem_slicingPlane_iff.mp hxS] using hxC
    · rw [infDist_taxicabLine_eq_dist_of_steepOrTrans rfl (by simp [a]) hxS,
        infDist_taxicabPlane_eq hA, hM]
      simpa [A, mem_slicingPlane_iff.mp hxS] using hxS_sp
  let p₁ := mkVec3 2 0 1
  let p₂ := mkVec3 0 0 1
  let p₃ := mkVec3 1 1 1
  have hp1 : p₁ ∈ taxicabCone a A 1 ∩ slicingPlane := by
    rw [ha_sph]; exact ⟨by rw [mem_sphere, dist_taxicab_fin3]; simp [a, p₁]; norm_num, rfl⟩
  have hp2 : p₂ ∈ taxicabCone a A 1 ∩ slicingPlane := by
    rw [ha_sph]; exact ⟨by rw [mem_sphere, dist_taxicab_fin3]; simp [a, p₂], rfl⟩
  have hp3 : p₃ ∈ taxicabCone a A 1 ∩ slicingPlane := by
    rw [ha_sph]; exact ⟨by rw [mem_sphere, dist_taxicab_fin3]; simp [a, p₃], rfl⟩
  have hd12 : dist p₁ p₂ = 2 := by rw [dist_taxicab_fin3]; simp [p₁, p₂]
  have hd13 : dist p₁ p₃ = 2 := by rw [dist_taxicab_fin3]; simp [p₁, p₃]; norm_num
  have hd23 : dist p₂ p₃ = 2 := by rw [dist_taxicab_fin3]; simp [p₂, p₃]; norm_num
  have hdiam_b : ∀ u v, u ∈ taxicabCone b A 1 ∩ slicingPlane →
      v ∈ taxicabCone b A 1 ∩ slicingPlane → dist u v ≤ 6 := fun u v hu hv ↦ by
    obtain ⟨hu2, hu0n, hu0u, hu1n, hu1u⟩ := nonsteepTrans_bounds hu
    obtain ⟨hv2, hv0n, hv0u, hv1n, hv1u⟩ := nonsteepTrans_bounds hv
    rw [dist_taxicab_fin3, hu2, hv2, sub_self, abs_zero, add_zero]
    have h0 : |u 0 - v 0| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : |u 1 - v 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hq0 : mkVec3 0 0 1 ∈ taxicabCone b A 1 ∩ slicingPlane :=
    nonsteepTrans_mem_iff.mpr ⟨rfl, by simp⟩
  have hq1 : mkVec3 4 2 1 ∈ taxicabCone b A 1 ∩ slicingPlane :=
    nonsteepTrans_mem_iff.mpr ⟨rfl, by simp; norm_num⟩
  obtain ⟨r₀, hr0, hfr0⟩ := himg.symm ▸ hq0
  obtain ⟨r₁, hr1, hfr1⟩ := himg.symm ▸ hq1
  have hr_diam : dist r₀ r₁ ≤ 2 := by
    rw [ha_sph] at hr0 hr1
    calc dist r₀ r₁ ≤ dist r₀ a + dist a r₁ := dist_triangle r₀ a r₁
      _ = dist r₀ a + dist r₁ a := by rw [dist_comm a r₁]
      _ = 2 := by rw [mem_sphere.mp hr0.1, mem_sphere.mp hr1.1]; norm_num
  have hq_dist : dist (mkVec3 0 0 1) (mkVec3 4 2 1) = 6 := by
    rw [dist_taxicab_fin3]; simp; norm_num
  have hc_ge : 3 ≤ c := by
    have h1 : 6 ≤ c * 2 := by
      calc 6 = dist (f r₀) (f r₁) := by rw [hfr0, hfr1, hq_dist]
        _ = c * dist r₀ r₁ := hdist r₀ r₁
        _ ≤ c * 2 := mul_le_mul_of_nonneg_left hr_diam hc.le
    linarith
  have hfx0_eq : ∀ u v, u ∈ taxicabCone b A 1 ∩ slicingPlane →
      v ∈ taxicabCone b A 1 ∩ slicingPlane → dist u v = 6 → |u 0 - v 0| = 4 := by
    intro u v hu hv hduv
    obtain ⟨hu2, hu0n, hu0u, hu1n, hu1u⟩ := nonsteepTrans_bounds hu
    obtain ⟨hv2, hv0n, hv0u, hv1n, hv1u⟩ := nonsteepTrans_bounds hv
    rw [dist_taxicab_fin3, hu2, hv2, sub_self, abs_zero, add_zero] at hduv
    have h0 : |u 0 - v 0| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : |u 1 - v 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hc_eq : c = 3 := by
    have hle : c * 2 ≤ 6 := by
      calc c * 2 = dist (f p₁) (f p₂) := by rw [hdist, hd12]
        _ ≤ 6 := hdiam_b _ _ (hmem_b p₁ hp1) (hmem_b p₂ hp2)
    linarith
  have h012 := hfx0_eq _ _ (hmem_b p₁ hp1) (hmem_b p₂ hp2) (by rw [hdist, hd12, hc_eq]; norm_num)
  have h013 := hfx0_eq _ _ (hmem_b p₁ hp1) (hmem_b p₃ hp3) (by rw [hdist, hd13, hc_eq]; norm_num)
  have h023 := hfx0_eq _ _ (hmem_b p₂ hp2) (hmem_b p₃ hp3) (by rw [hdist, hd23, hc_eq]; norm_num)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 4)).mp h012 with h12 | h12 <;>
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 4)).mp h013 with h13 | h13 <;>
    rw [show f p₂ 0 - f p₃ 0 = (f p₁ 0 - f p₃ 0) - (f p₁ 0 - f p₂ 0) by ring, h12, h13] at h023 <;>
    norm_num at h023

end SteepLines

section ParallelSlicePlanes

/-- Defining planes `P_A` and `P_B` have parallel intersections `P_A^S ∥ P_B^S` with `S`:
neither is horizontal and `A 0 * B 1 = A 1 * B 0`. -/
def ParallelSlicePlanes (A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  ¬ IsHorizontalPlane A ∧ ¬ IsHorizontalPlane B ∧ A 0 * B 1 = A 1 * B 0

theorem parallelSlicePlanes_def (A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    ParallelSlicePlanes A B ↔
      ¬ IsHorizontalPlane A ∧ ¬ IsHorizontalPlane B ∧ A 0 * B 1 = A 1 * B 0 := by rfl

/-- Parallel slicing-plane intersections yield a nonzero scalar `lam` with
`B 0 = lam * A 0` and `B 1 = lam * A 1`. -/
theorem parallelSlicePlanes_exists_ratio {A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : A ≠ 0) (hB : B ≠ 0) (hpar : ParallelSlicePlanes A B) :
    ∃ lam : ℝ, lam ≠ 0 ∧ B 0 = lam * A 0 ∧ B 1 = lam * A 1 := by
  obtain ⟨hnhA, hnhB, hdet⟩ := hpar
  have hA01 : A 0 ≠ 0 ∨ A 1 ≠ 0 := by
    by_contra h; push Not at h; exact hnhA ⟨hA, h.1, h.2⟩
  have hB01 : B 0 ≠ 0 ∨ B 1 ≠ 0 := by
    by_contra h; push Not at h; exact hnhB ⟨hB, h.1, h.2⟩
  rcases hA01 with hA0 | hA1
  · have hB0 : B 0 ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hdet
      exact hB01.elim (· h0) (· ((mul_eq_zero.mp hdet).resolve_left hA0))
    exact ⟨B 0 / A 0, div_ne_zero hB0 hA0, by field_simp [hA0], by field_simp [hA0]; linarith⟩
  · have hB1 : B 1 ≠ 0 := fun h1 ↦ by
      rw [h1, mul_zero] at hdet
      exact hB01.elim (· ((mul_eq_zero.mp hdet.symm).resolve_left hA1)) (· h1)
    exact ⟨B 1 / A 1, div_ne_zero hB1 hA1, by field_simp [hA1]; linarith, by field_simp [hA1]⟩

/-- Sign-matching map `s_B` for parallel slice-plane intersections: keeps `s` if `0 < lam`,
flips `s` if `lam < 0`. -/
noncomputable def parallelFlipSign (lam : ℝ) (s : Bool) : Bool :=
  if 0 < lam then s else !s

theorem parallelFlipSign_def (lam : ℝ) (s : Bool) :
    parallelFlipSign lam s = if 0 < lam then s else !s := by rfl

private lemma signReal_parallelFlipSign_mul_abs {lam : ℝ} (hlam : lam ≠ 0) (s : Bool) :
    signReal (parallelFlipSign lam s) * |lam| = lam * signReal s := by
  rw [parallelFlipSign_def]
  split_ifs with hpos
  · rw [abs_of_pos hpos]; ring
  · have hneg : lam < 0 := lt_of_le_of_ne (not_lt.mp hpos) hlam
    rw [signReal_not, abs_of_neg hneg]; ring

private lemma coneLinearVal_refDirection_parallel {a A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {lam : ℝ} (h0 : B 0 = lam * A 0) (h1 : B 1 = lam * A 1) (i : Fin 3) :
    coneLinearVal B (refDirection a i) = lam * coneLinearVal A (refDirection a i) := by
  fin_cases i <;> simp only [coneLinearVal_refDirection, h0, h1]
  ring

private lemma planeMaxNorm_eq_max_xy_of_steepOrTrans {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (h : IsSteepPlane A ∨ IsTransitionalPlane A) :
    planeMaxNorm A = max (|A 0|) (|A 1|) := by
  have hle : |A 2| ≤ max (|A 0|) (|A 1|) := h.elim (·.2.le) (·.2.symm.le)
  rw [planeMaxNorm_def]
  rcases le_total (|A 1|) (|A 2|) with h12 | h21
  · rw [max_eq_right h12]
    rcases le_total (|A 0|) (|A 1|) with h01 | h10
    · rw [max_eq_right h01] at hle ⊢
      rw [← le_antisymm h12 hle, max_eq_right h01]
    · rw [max_eq_left h10] at hle ⊢; exact max_eq_left hle
  · rw [max_eq_left h21]

private lemma planeMaxNorm_eq_one_of_shallowOrTrans {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA2 : A 2 = 1) (h : IsShallowPlane A ∨ IsTransitionalPlane A) :
    planeMaxNorm A = 1 := by
  have hle : max (|A 0|) (|A 1|) ≤ 1 := by
    rcases h with hs | ht
    · rw [isShallowPlane_iff_of_z_eq_one hA2] at hs; exact max_le hs.1.le hs.2.le
    · rw [isTransitionalPlane_iff_of_z_eq_one hA2] at ht; exact ht.le
  rw [planeMaxNorm_def, hA2, abs_one]
  exact le_antisymm (max_le ((le_max_left _ _).trans hle)
    (max_le ((le_max_right _ _).trans hle) le_rfl))
    (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma planeMaxNorm_parallel_steepOrTrans {A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : IsSteepPlane A ∨ IsTransitionalPlane A)
    (hB : IsSteepPlane B ∨ IsTransitionalPlane B)
    {lam : ℝ} (h0 : B 0 = lam * A 0) (h1 : B 1 = lam * A 1) :
    planeMaxNorm B = |lam| * planeMaxNorm A := by
  rw [planeMaxNorm_eq_max_xy_of_steepOrTrans hA, planeMaxNorm_eq_max_xy_of_steepOrTrans hB,
    h0, h1, abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg lam)]

private lemma vertexDev_ratio_parallel_core {a A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κA κB lam : ℝ}
    (hlam : lam ≠ 0) (h0 : B 0 = lam * A 0) (h1 : B 1 = lam * A 1)
    (hscale : planeMaxNorm B / κB = |lam| * (planeMaxNorm A / κA))
    (hdegB : IsNondegenerateCone B a) {i : Fin 3} {s : Bool}
    (hfin : IsFiniteVertex a A κA i s) :
    vertexDev a A κA i s / vertexDev a B κB i (parallelFlipSign lam s) =
      (coneLinearVal A a / coneLinearVal B a) * lam := by
  have hDB : coneLinearVal B a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero B a).mp hdegB
  have hden : vertexDenom a A κA i s ≠ 0 := hfin
  have hdenB : vertexDenom a B κB i (parallelFlipSign lam s) = lam * vertexDenom a A κA i s := by
    rw [vertexDenom_def, vertexDenom_def, hscale, coneLinearVal_refDirection_parallel h0 h1 i,
      ← mul_assoc, signReal_parallelFlipSign_mul_abs hlam s]
    ring
  rw [vertexDev_def, vertexDev_def, hdenB]
  field_simp [hden, hDB, hlam]

/-- Vertex deviation ratio identity for two steep or transitional planes with parallel slicing
intersections: when `B 0 = lam * A 0`, `B 1 = lam * A 1` (`lam ≠ 0`), setting `κ_B = κ_A` yields
`r_A^{i s} / r_B^{i s_B} = (coneLinearVal A a / coneLinearVal B a) * lam` for all `i ∈ {0, 1, 2}`
and `s : Bool`. -/
theorem vertexDev_ratio_parallelPlanes_steepOrTrans {a A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {κA lam : ℝ} (hA : IsSteepPlane A ∨ IsTransitionalPlane A)
    (hB : IsSteepPlane B ∨ IsTransitionalPlane B)
    (hlam : lam ≠ 0) (h0 : B 0 = lam * A 0) (h1 : B 1 = lam * A 1)
    (hdegB : IsNondegenerateCone B a) (i : Fin 3) (s : Bool)
    (hfin : IsFiniteVertex a A κA i s) :
    vertexDev a A κA i s / vertexDev a B κA i (parallelFlipSign lam s) =
      (coneLinearVal A a / coneLinearVal B a) * lam :=
  vertexDev_ratio_parallel_core hlam h0 h1
    (by rw [planeMaxNorm_parallel_steepOrTrans hA hB h0 h1, mul_div_assoc]) hdegB hfin

/-- Vertex deviation ratio identity for two shallow or transitional planes with parallel slicing
intersections: when `A 2 = B 2 = 1` and `B 0 = lam * A 0`, `B 1 = lam * A 1` (`lam ≠ 0`), setting
`κ_B = |lam|⁻¹ * κ_A` yields `(coneLinearVal A a / coneLinearVal B a) * lam` for all
`i ∈ {0, 1, 2}` and `s : Bool`. -/
theorem vertexDev_ratio_parallelPlanes_shallowOrTrans {a A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {κA lam : ℝ} (hA2 : A 2 = 1) (hB2 : B 2 = 1)
    (hA : IsShallowPlane A ∨ IsTransitionalPlane A)
    (hB : IsShallowPlane B ∨ IsTransitionalPlane B)
    (hlam : lam ≠ 0) (h0 : B 0 = lam * A 0) (h1 : B 1 = lam * A 1)
    (hdegB : IsNondegenerateCone B a) (i : Fin 3) (s : Bool)
    (hfin : IsFiniteVertex a A κA i s) :
    vertexDev a A κA i s / vertexDev a B (|lam|⁻¹ * κA) i (parallelFlipSign lam s) =
      (coneLinearVal A a / coneLinearVal B a) * lam := by
  have hscale : planeMaxNorm B / (|lam|⁻¹ * κA) = |lam| * (planeMaxNorm A / κA) := by
    rw [planeMaxNorm_eq_one_of_shallowOrTrans hA2 hA,
      planeMaxNorm_eq_one_of_shallowOrTrans hB2 hB]
    have habs : |lam| ≠ 0 := abs_ne_zero.mpr hlam
    field_simp [habs]
  exact vertexDev_ratio_parallel_core hlam h0 h1 hscale hdegB hfin

private lemma infEDist_homothety_taxicabLine_le {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {r : ℝ}
    (hr : r ≠ 0) (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Metric.infEDist (a + r • (x - a)) (taxicabLine a) ≤
      ENNReal.ofReal |r| * Metric.infEDist x (taxicabLine a) := by
  have hr_pos : 0 < |r| := abs_pos.mpr hr
  have hne0 : ENNReal.ofReal |r| ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hntop : ENNReal.ofReal |r| ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv : (ENNReal.ofReal |r|)⁻¹ * Metric.infEDist (a + r • (x - a)) (taxicabLine a) ≤
      Metric.infEDist x (taxicabLine a) := by
    rw [Metric.le_infEDist]
    rintro y ⟨t, rfl⟩
    let s : ℝ := 1 + r * (t - 1)
    have hs_eq : linePoint a s = a + r • (linePoint a t - a) := by
      rw [linePoint_def, linePoint_def]; dsimp [s]; module
    have hle : Metric.infEDist (a + r • (x - a)) (taxicabLine a) ≤
        ENNReal.ofReal |r| * edist x (linePoint a t) := by
      refine (Metric.infEDist_le_edist_of_mem (linePoint_mem_taxicabLine a s)).trans_eq ?_
      rw [hs_eq, edist_dist, edist_dist, dist_add_left, dist_smul_taxicab, dist_sub_right,
        ENNReal.ofReal_mul hr_pos.le]
    calc (ENNReal.ofReal |r|)⁻¹ * Metric.infEDist (a + r • (x - a)) (taxicabLine a)
      _ ≤ (ENNReal.ofReal |r|)⁻¹ * (ENNReal.ofReal |r| * edist x (linePoint a t)) :=
          mul_le_mul_right hle _
      _ = edist x (linePoint a t) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hntop, one_mul]
  calc Metric.infEDist (a + r • (x - a)) (taxicabLine a)
    _ = ENNReal.ofReal |r| *
          ((ENNReal.ofReal |r|)⁻¹ * Metric.infEDist (a + r • (x - a)) (taxicabLine a)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hntop, one_mul]
    _ ≤ ENNReal.ofReal |r| * Metric.infEDist x (taxicabLine a) := mul_le_mul_right hinv _

private lemma infDist_homothety_taxicabLine {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {r : ℝ} (hr : r ≠ 0)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Metric.infDist (a + r • (x - a)) (taxicabLine a) = |r| * Metric.infDist x (taxicabLine a) := by
  have hr_pos : 0 < |r| := abs_pos.mpr hr
  have hne0 : ENNReal.ofReal |r| ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hntop : ENNReal.ofReal |r| ≠ ⊤ := ENNReal.ofReal_ne_top
  have hed : Metric.infEDist (a + r • (x - a)) (taxicabLine a) =
      ENNReal.ofReal |r| * Metric.infEDist x (taxicabLine a) := by
    refine le_antisymm (infEDist_homothety_taxicabLine_le hr x) ?_
    have h1 := infEDist_homothety_taxicabLine_le (a := a) (inv_ne_zero hr) (a + r • (x - a))
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul, add_sub_cancel, abs_inv,
      ENNReal.ofReal_inv_of_pos hr_pos] at h1
    calc ENNReal.ofReal |r| * Metric.infEDist x (taxicabLine a)
      _ ≤ ENNReal.ofReal |r| *
            ((ENNReal.ofReal |r|)⁻¹ * Metric.infEDist (a + r • (x - a)) (taxicabLine a)) :=
          mul_le_mul_right h1 _
      _ = Metric.infEDist (a + r • (x - a)) (taxicabLine a) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hntop, one_mul]
  rw [Metric.infDist, Metric.infDist, hed, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr_pos.le]

private lemma infDist_translate_along_line {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (t : ℝ)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Metric.infDist (x + t • a) (taxicabLine a) = Metric.infDist x (taxicabLine a) := by
  have hed : Metric.infEDist (x + t • a) (taxicabLine a) = Metric.infEDist x (taxicabLine a) := by
    refine le_antisymm ?_ ?_
    · rw [Metric.le_infEDist]
      rintro y ⟨s, rfl⟩
      refine (Metric.infEDist_le_edist_of_mem (linePoint_mem_taxicabLine a (s + t))).trans_eq ?_
      rw [show linePoint a (s + t) = linePoint a s + t • a by
        rw [linePoint_def, linePoint_def, add_smul], edist_dist, edist_dist, dist_add_right]
    · rw [Metric.le_infEDist]
      rintro y ⟨s, rfl⟩
      refine (Metric.infEDist_le_edist_of_mem (linePoint_mem_taxicabLine a (s - t))).trans_eq ?_
      rw [show linePoint a s = linePoint a (s - t) + t • a by
        rw [linePoint_def, linePoint_def, sub_smul, sub_add_cancel],
        edist_dist, edist_dist, dist_add_right]
  rw [Metric.infDist, Metric.infDist, hed]

private lemma plane_scale_cancel {MA MB κA κB lam v : ℝ} (hMA : MA ≠ 0) (hκA : κA ≠ 0)
    (hlam : lam ≠ 0) (hscale : MB / κB = |lam| * (MA / κA)) :
    κB * (|lam| * v / MB) = κA * (v / MA) := by
  have habs : |lam| ≠ 0 := abs_ne_zero.mpr hlam
  have hinv : κB / MB = (|lam| * (MA / κA))⁻¹ := by rw [← hscale, inv_div]
  calc κB * (|lam| * v / MB) = (κB / MB) * (|lam| * v) := by ring
    _ = (|lam| * (MA / κA))⁻¹ * (|lam| * v) := by rw [hinv]
    _ = κA * (v / MA) := by field_simp [habs, hMA, hκA]

private lemma parallelPlanes_similar_nonhorizontal_core {a A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {κA κB lam : ℝ} (ha2 : a 2 = 1) (hA : A ≠ 0) (hB : B ≠ 0) (hκA : 0 < κA)
    (hlam : lam ≠ 0) (h0 : B 0 = lam * A 0) (h1 : B 1 = lam * A 1)
    (hscale : planeMaxNorm B / κB = |lam| * (planeMaxNorm A / κA))
    (hdegA : IsNondegenerateCone A a) (hdegB : IsNondegenerateCone B a) :
    AreSimilarSections (taxicabCone a A κA ∩ slicingPlane)
      (taxicabCone a B κB ∩ slicingPlane) := by
  have hDA : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdegA
  have hDB : coneLinearVal B a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero B a).mp hdegB
  have hMA : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  let r : ℝ := coneLinearVal B a / (lam * coneLinearVal A a)
  have hr : r ≠ 0 := div_ne_zero hDB (mul_ne_zero hlam hDA)
  refine areSimilarSections_of_homothety a a hr fun x ↦ ?_
  have hS : x ∈ slicingPlane ↔ a + r • (x - a) ∈ slicingPlane := by
    simp only [mem_slicingPlane_iff, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, ha2]
    refine ⟨fun hx ↦ by rw [hx]; ring, fun h ↦ ?_⟩
    linarith [(mul_eq_zero.mp (by linarith : r * (x 2 - 1) = 0)).resolve_left hr]
  have hplane : x ∈ slicingPlane →
      κB * Metric.infDist (a + r • (x - a)) (taxicabPlane B) =
        |r| * (κA * Metric.infDist x (taxicabPlane A)) := by
    intro hxS
    have hBsub : coneLinearVal B (x - a) = lam * (coneLinearVal A x - coneLinearVal A a) := by
      simp only [coneLinearVal_def, PiLp.sub_apply, h0, h1, mem_slicingPlane_iff.mp hxS, ha2]
      ring
    have hlin : coneLinearVal B (a + r • (x - a)) = (r * lam) * coneLinearVal A x := by
      rw [coneLinearVal_add, coneLinearVal_smul, hBsub]; dsimp [r]; field_simp [hlam, hDA]; ring
    rw [infDist_taxicabPlane_eq_div_planeMaxNorm hB, infDist_taxicabPlane_eq_div_planeMaxNorm hA,
      hlin, abs_mul, abs_mul]
    calc κB * (|r| * |lam| * |coneLinearVal A x| / planeMaxNorm B)
      _ = |r| * (κB * (|lam| * |coneLinearVal A x| / planeMaxNorm B)) := by ring
      _ = |r| * (κA * (|coneLinearVal A x| / planeMaxNorm A)) := by
          rw [plane_scale_cancel hMA.ne' hκA.ne' hlam hscale]
  simp only [mem_inter_iff]
  refine ⟨fun ⟨hxC, hxS⟩ ↦ ⟨?_, hS.mp hxS⟩, fun ⟨hyC, hyS⟩ ↦ ⟨?_, hS.mpr hyS⟩⟩
  · rw [mem_taxicabCone_iff, infDist_homothety_taxicabLine hr x, hplane hxS,
      mem_taxicabCone_iff.mp hxC]
  · have hxS := hS.mpr hyS
    rw [mem_taxicabCone_iff, infDist_homothety_taxicabLine hr x, hplane hxS] at hyC
    exact mul_left_cancel₀ (abs_pos.mpr hr).ne' hyC

private lemma parallelPlanes_similar_horizontal_core {a A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {κA κB lam : ℝ} (ha : IsHorizontalLine a) (hA : A ≠ 0) (hB : B ≠ 0) (hκA : 0 < κA)
    (hlam : lam ≠ 0) (h0 : B 0 = lam * A 0) (h1 : B 1 = lam * A 1)
    (hscale : planeMaxNorm B / κB = |lam| * (planeMaxNorm A / κA))
    (hdegA : IsNondegenerateCone A a) :
    AreSimilarSections (taxicabCone a A κA ∩ slicingPlane)
      (taxicabCone a B κB ∩ slicingPlane) := by
  have hDA : coneLinearVal A a ≠ 0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdegA
  have hMA : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  let t : ℝ := (lam * A 2 - B 2) / (lam * coneLinearVal A a)
  refine areSimilarSections_of_translate (t • a) fun x ↦ ?_
  have hS : x ∈ slicingPlane ↔ x + t • a ∈ slicingPlane := by simp [mem_slicingPlane_iff, ha.2]
  have hplane : x ∈ slicingPlane →
      κB * Metric.infDist (x + t • a) (taxicabPlane B) =
        κA * Metric.infDist x (taxicabPlane A) := by
    intro hxS
    have hBa : coneLinearVal B a = lam * coneLinearVal A a := by
      simp only [coneLinearVal_def, h0, h1, ha.2, mul_zero, add_zero]; ring
    have hBx : coneLinearVal B x = lam * coneLinearVal A x + (B 2 - lam * A 2) := by
      simp only [coneLinearVal_def, h0, h1, mem_slicingPlane_iff.mp hxS, mul_one]; ring
    have hlin : coneLinearVal B (x + t • a) = lam * coneLinearVal A x := by
      rw [coneLinearVal_add, coneLinearVal_smul, hBa, hBx]; dsimp [t]; field_simp [hlam, hDA]; ring
    rw [infDist_taxicabPlane_eq_div_planeMaxNorm hB, infDist_taxicabPlane_eq_div_planeMaxNorm hA,
      hlin, abs_mul, plane_scale_cancel hMA.ne' hκA.ne' hlam hscale]
  simp only [mem_inter_iff]
  refine ⟨fun ⟨hxC, hxS⟩ ↦ ⟨?_, hS.mp hxS⟩, fun ⟨hyC, hyS⟩ ↦ ⟨?_, hS.mpr hyS⟩⟩
  · rw [mem_taxicabCone_iff, infDist_translate_along_line t x, hplane hxS,
      mem_taxicabCone_iff.mp hxC]
  · rw [mem_taxicabCone_iff, infDist_translate_along_line t x, hplane (hS.mpr hyS)] at hyC
    exact hyC

private lemma parallelPlanes_similar_of_scale {a A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {κA κB lam : ℝ} (ha : a ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hκA : 0 < κA)
    (hlam : lam ≠ 0) (h0 : B 0 = lam * A 0) (h1 : B 1 = lam * A 1)
    (hscale : planeMaxNorm B / κB = |lam| * (planeMaxNorm A / κA))
    (hdegA : IsNondegenerateCone A a) (hdegB : IsNondegenerateCone B a) :
    AreSimilarSections (taxicabCone a A κA ∩ slicingPlane)
      (taxicabCone a B κB ∩ slicingPlane) := by
  by_cases ha2 : a 2 = 0
  · exact parallelPlanes_similar_horizontal_core ⟨ha, ha2⟩ hA hB hκA hlam h0 h1 hscale hdegA
  · let a' : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := (a 2)⁻¹ • a
    have ha'2 : a' 2 = 1 := by simp [a', inv_mul_cancel₀ ha2]
    have hdegA' : IsNondegenerateCone A a' := by
      rw [isNondegenerateCone_iff_coneLinearVal_ne_zero, coneLinearVal_smul]
      exact mul_ne_zero (inv_ne_zero ha2)
        ((isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdegA)
    have hdegB' : IsNondegenerateCone B a' := by
      rw [isNondegenerateCone_iff_coneLinearVal_ne_zero, coneLinearVal_smul]
      exact mul_ne_zero (inv_ne_zero ha2)
        ((isNondegenerateCone_iff_coneLinearVal_ne_zero B a).mp hdegB)
    have hsim := parallelPlanes_similar_nonhorizontal_core ha'2 hA hB hκA hlam h0 h1 hscale
      hdegA' hdegB'
    rwa [taxicabCone_smul_line κA (inv_ne_zero ha2),
      taxicabCone_smul_line κB (inv_ne_zero ha2)] at hsim

/-- Case 1 of Theorem `\label{parallelplanethm}`: when both `P_A` and `P_B` are steep or
transitional with `P_A^S ∥ P_B^S`, `κ_B = κ_A` yields similar conic sections. -/
theorem parallelPlanes_similar_steepOrTrans {a A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κA : ℝ}
    (ha : a ≠ 0) (hA : IsSteepPlane A ∨ IsTransitionalPlane A)
    (hB : IsSteepPlane B ∨ IsTransitionalPlane B)
    (hpar : ParallelSlicePlanes A B) (hκA : 0 < κA)
    (hdegA : IsNondegenerateCone A a) (hdegB : IsNondegenerateCone B a) :
    AreSimilarSections (taxicabCone a A κA ∩ slicingPlane)
      (taxicabCone a B κA ∩ slicingPlane) := by
  have hAne : A ≠ 0 := hA.elim (·.1) (·.1)
  have hBne : B ≠ 0 := hB.elim (·.1) (·.1)
  obtain ⟨lam, hlam, h0, h1⟩ := parallelSlicePlanes_exists_ratio hAne hBne hpar
  exact parallelPlanes_similar_of_scale ha hAne hBne hκA hlam h0 h1
    (by rw [planeMaxNorm_parallel_steepOrTrans hA hB h0 h1, mul_div_assoc]) hdegA hdegB

/-- Case 2 of Theorem `\label{parallelplanethm}`: when both `P_A` and `P_B` are shallow or
transitional with `A 2 = B 2 = 1`, `P_A^S ∥ P_B^S`, and `A 0 ≠ 0`, setting
`κ_B = |A 0 / B 0| * κ_A` yields similar conic sections. -/
theorem parallelPlanes_similar_shallowOrTrans_of_ne_zero_zero
    {a A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κA : ℝ}
    (ha : a ≠ 0) (hA2 : A 2 = 1) (hB2 : B 2 = 1)
    (hA : IsShallowPlane A ∨ IsTransitionalPlane A)
    (hB : IsShallowPlane B ∨ IsTransitionalPlane B)
    (hpar : ParallelSlicePlanes A B) (hA0 : A 0 ≠ 0) (hκA : 0 < κA)
    (hdegA : IsNondegenerateCone A a) (hdegB : IsNondegenerateCone B a) :
    AreSimilarSections (taxicabCone a A κA ∩ slicingPlane)
      (taxicabCone a B (|A 0 / B 0| * κA) ∩ slicingPlane) := by
  have hAne : A ≠ 0 := hA.elim (·.1) (·.1)
  have hBne : B ≠ 0 := hB.elim (·.1) (·.1)
  obtain ⟨lam, hlam, h0, h1⟩ := parallelSlicePlanes_exists_ratio hAne hBne hpar
  have hinv : |A 0 / B 0| = |lam|⁻¹ := by
    rw [show lam = B 0 / A 0 by rw [h0, mul_div_cancel_right₀ _ hA0], abs_div, abs_div, inv_div]
  have hscale : planeMaxNorm B / (|A 0 / B 0| * κA) = |lam| * (planeMaxNorm A / κA) := by
    rw [planeMaxNorm_eq_one_of_shallowOrTrans hA2 hA,
      planeMaxNorm_eq_one_of_shallowOrTrans hB2 hB, hinv]
    have habs : |lam| ≠ 0 := abs_ne_zero.mpr hlam
    field_simp [habs]
  exact parallelPlanes_similar_of_scale ha hAne hBne hκA hlam h0 h1 hscale hdegA hdegB

/-- Case 2 of Theorem `\label{parallelplanethm}` (symmetric coordinate version): when both `P_A`
and `P_B` are shallow or transitional with `A 2 = B 2 = 1`, `P_A^S ∥ P_B^S`, and `A 1 ≠ 0`,
setting `κ_B = |A 1 / B 1| * κ_A` yields similar conic sections. -/
theorem parallelPlanes_similar_shallowOrTrans_of_ne_zero_one
    {a A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κA : ℝ}
    (ha : a ≠ 0) (hA2 : A 2 = 1) (hB2 : B 2 = 1)
    (hA : IsShallowPlane A ∨ IsTransitionalPlane A)
    (hB : IsShallowPlane B ∨ IsTransitionalPlane B)
    (hpar : ParallelSlicePlanes A B) (hA1 : A 1 ≠ 0) (hκA : 0 < κA)
    (hdegA : IsNondegenerateCone A a) (hdegB : IsNondegenerateCone B a) :
    AreSimilarSections (taxicabCone a A κA ∩ slicingPlane)
      (taxicabCone a B (|A 1 / B 1| * κA) ∩ slicingPlane) := by
  have hAne : A ≠ 0 := hA.elim (·.1) (·.1)
  have hBne : B ≠ 0 := hB.elim (·.1) (·.1)
  obtain ⟨lam, hlam, h0, h1⟩ := parallelSlicePlanes_exists_ratio hAne hBne hpar
  have hinv : |A 1 / B 1| = |lam|⁻¹ := by
    rw [show lam = B 1 / A 1 by rw [h1, mul_div_cancel_right₀ _ hA1], abs_div, abs_div, inv_div]
  have hscale : planeMaxNorm B / (|A 1 / B 1| * κA) = |lam| * (planeMaxNorm A / κA) := by
    rw [planeMaxNorm_eq_one_of_shallowOrTrans hA2 hA,
      planeMaxNorm_eq_one_of_shallowOrTrans hB2 hB, hinv]
    have habs : |lam| ≠ 0 := abs_ne_zero.mpr hlam
    field_simp [habs]
  exact parallelPlanes_similar_of_scale ha hAne hBne hκA hlam h0 h1 hscale hdegA hdegB

/-- Theorem `\label{parallelplanethm}` in full generality (covering both non-horizontal and
horizontal defining lines `a ≠ 0`): if `P_A^S ∥ P_B^S` and neither cone is degenerate, there
exists `κ_B > 0` such that `C(ℓ_a, P_A, κ_A) ∩ S` and `C(ℓ_a, P_B, κ_B) ∩ S` are similar. -/
theorem parallelplanethm {a A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κA : ℝ}
    (ha : a ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hpar : ParallelSlicePlanes A B)
    (hκA : 0 < κA) (hdegA : IsNondegenerateCone A a) (hdegB : IsNondegenerateCone B a) :
    ∃ κB > 0, AreSimilarSections (taxicabCone a A κA ∩ slicingPlane)
      (taxicabCone a B κB ∩ slicingPlane) := by
  obtain ⟨lam, hlam, h0, h1⟩ := parallelSlicePlanes_exists_ratio hA hB hpar
  have hMA : 0 < planeMaxNorm A := (planeMaxNorm_pos_iff A).mpr hA
  have hMB : 0 < planeMaxNorm B := (planeMaxNorm_pos_iff B).mpr hB
  have habs : 0 < |lam| := abs_pos.mpr hlam
  let κB : ℝ := planeMaxNorm B / (|lam| * planeMaxNorm A) * κA
  have hκB : 0 < κB := mul_pos (div_pos hMB (mul_pos habs hMA)) hκA
  have hscale : planeMaxNorm B / κB = |lam| * (planeMaxNorm A / κA) := by
    dsimp [κB]; field_simp [hMA.ne', hMB.ne', habs.ne', hκA.ne']
  exact ⟨κB, hκB, parallelPlanes_similar_of_scale ha hA hB hκA hlam h0 h1 hscale hdegA hdegB⟩

/-- Theorem `\label{parallelplanethm}` specialized to a non-horizontal defining line (`a 2 = 1`).
-/
theorem parallelplanethm_nonhorizontal {a A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κA : ℝ}
    (ha2 : a 2 = 1) (hA : A ≠ 0) (hB : B ≠ 0) (hpar : ParallelSlicePlanes A B)
    (hκA : 0 < κA) (hdegA : IsNondegenerateCone A a) (hdegB : IsNondegenerateCone B a) :
    ∃ κB > 0, AreSimilarSections (taxicabCone a A κA ∩ slicingPlane)
      (taxicabCone a B κB ∩ slicingPlane) :=
  parallelplanethm (fun hz ↦ by simp [hz] at ha2) hA hB hpar hκA hdegA hdegB

/-- Theorem `\label{parallelplanethm}` specialized to a horizontal defining line. -/
theorem parallelplanethm_horizontal {a A B : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κA : ℝ}
    (ha : IsHorizontalLine a) (hA : A ≠ 0) (hB : B ≠ 0) (hpar : ParallelSlicePlanes A B)
    (hκA : 0 < κA) (hdegA : IsNondegenerateCone A a) (hdegB : IsNondegenerateCone B a) :
    ∃ κB > 0, AreSimilarSections (taxicabCone a A κA ∩ slicingPlane)
      (taxicabCone a B κB ∩ slicingPlane) :=
  parallelplanethm ha.1 hA hB hpar hκA hdegA hdegB

/-- Concrete joint-hypothesis non-vacuity witness for `parallelplanethm`. -/
theorem parallelplanethm_nonvacuity_witness :
    let a := mkVec3 0 0 1
    let A := mkVec3 1 0 2
    let B := mkVec3 2 0 1
    a ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧ ParallelSlicePlanes A B ∧ (0 : ℝ) < 1 ∧
      IsNondegenerateCone A a ∧ IsNondegenerateCone B a ∧
      ∃ κB > 0, AreSimilarSections (taxicabCone a A 1 ∩ slicingPlane)
        (taxicabCone a B κB ∩ slicingPlane) := by
  intro a A B
  have ha : a ≠ 0 := fun hz ↦ by have := congrArg (· 2) hz; simp [a] at this
  have hA : A ≠ 0 := fun hz ↦ by have := congrArg (· 0) hz; simp [A] at this
  have hB : B ≠ 0 := fun hz ↦ by have := congrArg (· 0) hz; simp [B] at this
  have hnhA : ¬ IsHorizontalPlane A := fun h ↦ by
    have := h.2.1; simp [A] at this
  have hnhB : ¬ IsHorizontalPlane B := fun h ↦ by
    have := h.2.1; simp [B] at this
  have hpar : ParallelSlicePlanes A B := ⟨hnhA, hnhB, by simp [A, B]⟩
  have hdegA : IsNondegenerateCone A a := by simp [isNondegenerateCone_def, A, a]
  have hdegB : IsNondegenerateCone B a := by simp [isNondegenerateCone_def, B, a]
  exact ⟨ha, hA, hB, hpar, zero_lt_one, hdegA, hdegB,
    parallelplanethm ha hA hB hpar zero_lt_one hdegA hdegB⟩

end ParallelSlicePlanes

section TraditionalConics

/-- An affine line `{x ∈ S | B₀ * x 0 + B₁ * x 1 + c = 0}` inside the slicing plane `S`. -/
def sliceAffineLine (B₀ B₁ c : ℝ) : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x ∈ slicingPlane | B₀ * x 0 + B₁ * x 1 + c = 0}

theorem sliceAffineLine_def (B₀ B₁ c : ℝ) :
    sliceAffineLine B₀ B₁ c = {x ∈ slicingPlane | B₀ * x 0 + B₁ * x 1 + c = 0} := by rfl

@[simp]
theorem mem_sliceAffineLine_iff {B₀ B₁ c : ℝ} {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ sliceAffineLine B₀ B₁ c ↔ x ∈ slicingPlane ∧ B₀ * x 0 + B₁ * x 1 + c = 0 := by rfl

theorem planeSliceLine_eq_sliceAffineLine (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    planeSliceLine A = sliceAffineLine (A 0) (A 1) (A 2) := by
  ext x
  simp only [mem_planeSliceLine_iff, mem_sliceAffineLine_iff, mem_slicingPlane_iff]
  exact ⟨fun ⟨h, hx2⟩ ↦ ⟨hx2, by rwa [hx2, mul_one] at h⟩,
    fun ⟨hx2, h⟩ ↦ ⟨by rwa [hx2, mul_one], hx2⟩⟩

/-- Exact 2D taxicab distance from `x ∈ S` to any affine line `B₀ * x 0 + B₁ * x 1 + c = 0`
in `S` with `(B₀, B₁) ≠ (0, 0)`. -/
theorem infDist_sliceAffineLine {B₀ B₁ c : ℝ} (hB : B₀ ≠ 0 ∨ B₁ ≠ 0)
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∈ slicingPlane) :
    Metric.infDist x (sliceAffineLine B₀ B₁ c) =
      |B₀ * x 0 + B₁ * x 1 + c| / max (|B₀|) (|B₁|) := by
  have hx2 : x 2 = 1 := mem_slicingPlane_iff.mp hx
  have hMpos : 0 < max (|B₀|) (|B₁|) := hB.elim
    (fun h0 ↦ lt_of_lt_of_le (abs_pos.mpr h0) (le_max_left _ _))
    (fun h1 ↦ lt_of_lt_of_le (abs_pos.mpr h1) (le_max_right _ _))
  have hed : Metric.infEDist x (sliceAffineLine B₀ B₁ c) =
      ENNReal.ofReal (|B₀ * x 0 + B₁ * x 1 + c| / max (|B₀|) (|B₁|)) := by
    refine le_antisymm ?_ ?_
    · rcases le_total (|B₀|) (|B₁|) with h01 | h10
      · have hM : max (|B₀|) (|B₁|) = |B₁| := max_eq_right h01
        have hB1 : B₁ ≠ 0 := abs_pos.mp (hM ▸ hMpos)
        let y := mkVec3 (x 0) (x 1 - (B₀ * x 0 + B₁ * x 1 + c) / B₁) 1
        have hy : y ∈ sliceAffineLine B₀ B₁ c :=
          ⟨rfl, by simp only [y, mkVec3_zero, mkVec3_one]; field_simp [hB1]; ring⟩
        refine (Metric.infEDist_le_edist_of_mem hy).trans_eq ?_
        rw [edist_dist, dist_taxicab_fin3]
        simp only [y, mkVec3_zero, mkVec3_one, mkVec3_two, sub_self, abs_zero, zero_add,
          hx2, add_zero, sub_sub_cancel, abs_div, hM]
      · have hM : max (|B₀|) (|B₁|) = |B₀| := max_eq_left h10
        have hB0 : B₀ ≠ 0 := abs_pos.mp (hM ▸ hMpos)
        let y := mkVec3 (x 0 - (B₀ * x 0 + B₁ * x 1 + c) / B₀) (x 1) 1
        have hy : y ∈ sliceAffineLine B₀ B₁ c :=
          ⟨rfl, by simp only [y, mkVec3_zero, mkVec3_one]; field_simp [hB0]; ring⟩
        refine (Metric.infEDist_le_edist_of_mem hy).trans_eq ?_
        rw [edist_dist, dist_taxicab_fin3]
        simp only [y, mkVec3_zero, mkVec3_one, mkVec3_two, sub_self, abs_zero, add_zero,
          hx2, sub_sub_cancel, abs_div, hM]
    · rw [Metric.le_infEDist]
      rintro y ⟨hyS, hylin⟩
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀' hMpos, dist_taxicab_fin3, hx2, mem_slicingPlane_iff.mp hyS, sub_self,
        abs_zero, add_zero]
      rw [show B₀ * x 0 + B₁ * x 1 + c = B₀ * (x 0 - y 0) + B₁ * (x 1 - y 1) by linarith]
      calc |B₀ * (x 0 - y 0) + B₁ * (x 1 - y 1)|
        _ ≤ |B₀| * |x 0 - y 0| + |B₁| * |x 1 - y 1| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ max (|B₀|) (|B₁|) * (|x 0 - y 0| + |x 1 - y 1|) := by
            nlinarith [le_max_left (|B₀|) (|B₁|), le_max_right (|B₀|) (|B₁|),
              abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]
  rw [Metric.infDist, hed, ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hMpos.le)]

/-- Focus-directrix taxicab conic section in the slicing plane `S`:
`{x ∈ S | dist x f = κ * infDist x L}`. -/
noncomputable def focusDirectrixConic (f : PiLp 1 (fun _ : Fin 3 ↦ ℝ))
    (L : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) (κ : ℝ) : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x ∈ slicingPlane | dist x f = κ * Metric.infDist x L}

theorem focusDirectrixConic_def (f : PiLp 1 (fun _ : Fin 3 ↦ ℝ))
    (L : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) (κ : ℝ) :
    focusDirectrixConic f L κ = {x ∈ slicingPlane | dist x f = κ * Metric.infDist x L} := by rfl

@[simp]
theorem mem_focusDirectrixConic_iff {f x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {L : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))} {κ : ℝ} :
    x ∈ focusDirectrixConic f L κ ↔
      x ∈ slicingPlane ∧ dist x f = κ * Metric.infDist x L := by rfl

/-- Section 6.4 (two-foci circle): when `P_A` is horizontal and `ℓ_a` is steep (or transitionally
steep), `C(ℓ_a, P_A, κ) ∩ S` is the taxicab circle `sphere a κ ∩ S`. -/
theorem taxicabCone_inter_slicingPlane_eq_sphere {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hAh : IsHorizontalPlane A) (ha2 : a 2 = 1) (ha : |a 0| + |a 1| ≤ 1) (κ : ℝ) :
    taxicabCone a A κ ∩ slicingPlane = Metric.sphere a κ ∩ slicingPlane := by
  have hA2 : A 2 ≠ 0 := fun h2 ↦ hAh.1 (by ext i; fin_cases i <;> simp [hAh.2.1, hAh.2.2, h2])
  have hM : planeMaxNorm A = |A 2| := by simp [planeMaxNorm_def, hAh.2.1, hAh.2.2]
  ext x
  simp only [mem_inter_iff, mem_taxicabCone_iff, Metric.mem_sphere]
  refine ⟨fun ⟨hxC, hxS⟩ ↦ ⟨?_, hxS⟩, fun ⟨hxS_sp, hxS⟩ ↦ ⟨?_, hxS⟩⟩
  · rw [infDist_taxicabLine_eq_dist_of_steepOrTrans ha2 ha hxS,
      infDist_taxicabPlane_eq hAh.1, hAh.2.1, hAh.2.2, mem_slicingPlane_iff.mp hxS, hM] at hxC
    simpa [div_self (abs_ne_zero.mpr hA2)] using hxC
  · rw [infDist_taxicabLine_eq_dist_of_steepOrTrans ha2 ha hxS,
      infDist_taxicabPlane_eq hAh.1, hAh.2.1, hAh.2.2, mem_slicingPlane_iff.mp hxS, hM]
    simpa [div_self (abs_ne_zero.mpr hA2)] using hxS_sp

/-- Section 6.4: when `P_A` is steep or transitional, the 3D distance from any `x ∈ S` to `P_A`
equals the 2D taxicab distance in `S` from `x` to `P^S`. -/
theorem infDist_taxicabPlane_eq_infDist_planeSliceLine {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : IsSteepPlane A ∨ IsTransitionalPlane A)
    {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∈ slicingPlane) :
    Metric.infDist x (taxicabPlane A) = Metric.infDist x (planeSliceLine A) := by
  have hAne : A ≠ 0 := hA.elim (·.1) (·.1)
  have hM := planeMaxNorm_eq_max_xy_of_steepOrTrans hA
  have hMpos : 0 < max (|A 0|) (|A 1|) := hM ▸ (planeMaxNorm_pos_iff A).mpr hAne
  have hA01 : A 0 ≠ 0 ∨ A 1 ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2, abs_zero, max_self] at hMpos; exact lt_irrefl 0 hMpos
  rw [planeSliceLine_eq_sliceAffineLine, infDist_sliceAffineLine hA01 hx,
    infDist_taxicabPlane_eq hAne, hM, mem_slicingPlane_iff.mp hx, mul_one]

/-- Section 6.4: when `P_A` is steep or transitional and `ℓ_a` is steep or transitionally steep,
`C(ℓ_a, P_A, κ) ∩ S` coincides with the focus-directrix conic section with focus `a`, directrix
`P^S`, and eccentricity `κ`. -/
theorem taxicabCone_inter_slicingPlane_eq_focusDirectrixConic {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA : IsSteepPlane A ∨ IsTransitionalPlane A) (ha2 : a 2 = 1) (ha : |a 0| + |a 1| ≤ 1)
    (κ : ℝ) :
    taxicabCone a A κ ∩ slicingPlane = focusDirectrixConic a (planeSliceLine A) κ := by
  ext x
  simp only [mem_inter_iff, mem_taxicabCone_iff, mem_focusDirectrixConic_iff]
  refine ⟨fun ⟨hxC, hxS⟩ ↦ ⟨hxS, ?_⟩, fun ⟨hxS, hxF⟩ ↦ ⟨?_, hxS⟩⟩
  · rwa [infDist_taxicabLine_eq_dist_of_steepOrTrans ha2 ha hxS,
      infDist_taxicabPlane_eq_infDist_planeSliceLine hA hxS] at hxC
  · rwa [infDist_taxicabLine_eq_dist_of_steepOrTrans ha2 ha hxS,
      infDist_taxicabPlane_eq_infDist_planeSliceLine hA hxS]

/-- Section 6.4 existential focus-directrix realization (steep case): whenever `f ∈ S` gives a
steep line (`|f 0| + |f 1| < 1`), `(B₀, B₁) ≠ (0, 0)` with `|c| < max (|B₀|) (|B₁|)` gives a
steep plane, and `f ∉ L`, the focus-directrix conic is realized by a steep-line, steep-plane
nondegenerate cone. -/
theorem exists_taxicabCone_eq_focusDirectrixConic_of_steep
    {f : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hfS : f ∈ slicingPlane) (hf_steep : |f 0| + |f 1| < 1)
    {B₀ B₁ c : ℝ} (hB : (B₀, B₁) ≠ (0, 0)) (hc : |c| < max (|B₀|) (|B₁|))
    (hfL : f ∉ sliceAffineLine B₀ B₁ c) (κ : ℝ) :
    ∃ a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ),
      a 2 = 1 ∧ IsSteepLine a ∧ IsSteepPlane A ∧ IsNondegenerateCone A a ∧
      taxicabCone a A κ ∩ slicingPlane = focusDirectrixConic f (sliceAffineLine B₀ B₁ c) κ := by
  let A := mkVec3 B₀ B₁ c
  have hB01 : B₀ ≠ 0 ∨ B₁ ≠ 0 := by
    by_contra h; push Not at h; exact hB (Prod.ext h.1 h.2)
  have hAne : A ≠ 0 := fun hz ↦ hB01.elim
    (fun h0 ↦ h0 (by simpa [A] using congrArg (· 0) hz))
    (fun h1 ↦ h1 (by simpa [A] using congrArg (· 1) hz))
  have hAs : IsSteepPlane A := ⟨hAne, hc⟩
  have hfs : IsSteepLine f := (isSteepLine_iff_of_z_eq_one hfS).mpr hf_steep
  have hdeg : IsNondegenerateCone A f := by
    rw [isNondegenerateCone_def, mem_slicingPlane_iff.mp hfS, mul_one]
    exact fun h0 ↦ hfL ⟨hfS, h0⟩
  refine ⟨f, A, hfS, hfs, hAs, hdeg, ?_⟩
  rw [taxicabCone_inter_slicingPlane_eq_focusDirectrixConic (Or.inl hAs) hfS hf_steep.le κ,
    planeSliceLine_eq_sliceAffineLine]
  rfl

/-- Section 6.4 translated focus-directrix realization: for any `f ∈ S` and any affine line `L`
entering the open unit taxicab disk around `f` (`|B₀ * f 0 + B₁ * f 1 + c| < max (|B₀|) (|B₁|)`),
the focus-directrix conic is a translate of a steep-line, steep-plane nondegenerate cone slice. -/
theorem exists_taxicabCone_translate_focusDirectrixConic
    {f : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hfS : f ∈ slicingPlane)
    {B₀ B₁ c : ℝ} (hB : (B₀, B₁) ≠ (0, 0))
    (hc : |B₀ * f 0 + B₁ * f 1 + c| < max (|B₀|) (|B₁|))
    (hfL : f ∉ sliceAffineLine B₀ B₁ c) (κ : ℝ) :
    ∃ v a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ),
      a 2 = 1 ∧ IsSteepLine a ∧ IsSteepPlane A ∧ IsNondegenerateCone A a ∧
      (translateEquiv v) '' (taxicabCone a A κ ∩ slicingPlane) =
        focusDirectrixConic f (sliceAffineLine B₀ B₁ c) κ := by
  let v := mkVec3 (f 0) (f 1) 0
  let a := mkVec3 0 0 1
  let c' := B₀ * f 0 + B₁ * f 1 + c
  let A := mkVec3 B₀ B₁ c'
  have hB01 : B₀ ≠ 0 ∨ B₁ ≠ 0 := by
    by_contra h; push Not at h; exact hB (Prod.ext h.1 h.2)
  have hAne : A ≠ 0 := fun hz ↦ hB01.elim
    (fun h0 ↦ h0 (by simpa [A] using congrArg (· 0) hz))
    (fun h1 ↦ h1 (by simpa [A] using congrArg (· 1) hz))
  have has : IsSteepLine a := (isSteepLine_iff_of_z_eq_one rfl).mpr (by simp [a])
  have hAs : IsSteepPlane A := ⟨hAne, hc⟩
  have hdeg : IsNondegenerateCone A a := by
    rw [isNondegenerateCone_def]
    simp only [A, a, mkVec3_zero, mkVec3_one, mkVec3_two, mul_zero, zero_add, mul_one]
    exact fun h0 ↦ hfL ⟨hfS, h0⟩
  refine ⟨v, a, A, rfl, has, hAs, hdeg, ?_⟩
  rw [taxicabCone_inter_slicingPlane_eq_focusDirectrixConic (Or.inl hAs) rfl (by simp [a]) κ,
    planeSliceLine_eq_sliceAffineLine]
  simp only [A, mkVec3_zero, mkVec3_one, mkVec3_two]
  have hf2 : f 2 = 1 := mem_slicingPlane_iff.mp hfS
  have hv_eq : a + v = f := by ext i; fin_cases i <;> simp [a, v, hf2]
  have hmap : ∀ y, y ∈ slicingPlane → y + v ∈ slicingPlane := fun y hyS ↦ by
    simp [mem_slicingPlane_iff, mem_slicingPlane_iff.mp hyS, v]
  have hdist_eq : ∀ y, dist (y + v) f = dist y a := fun y ↦ by
    rw [← hv_eq, dist_add_right]
  have hinf_eq : ∀ y, y ∈ slicingPlane →
      Metric.infDist (y + v) (sliceAffineLine B₀ B₁ c) =
        Metric.infDist y (sliceAffineLine B₀ B₁ c') := fun y hyS ↦ by
    rw [infDist_sliceAffineLine hB01 (hmap y hyS), infDist_sliceAffineLine hB01 hyS]
    simp only [PiLp.add_apply, v, mkVec3_zero, mkVec3_one, c']
    congr 1; ring_nf
  ext x
  simp only [mem_image, mem_focusDirectrixConic_iff, translateEquiv_apply]
  constructor
  · rintro ⟨y, ⟨hyS, hyF⟩, rfl⟩
    refine ⟨hmap y hyS, ?_⟩
    rwa [hdist_eq y, hinf_eq y hyS]
  · rintro ⟨hxS, hxF⟩
    have hxvS : x - v ∈ slicingPlane := by simp [mem_slicingPlane_iff.mp hxS, v]
    refine ⟨x - v, ⟨hxvS, ?_⟩, sub_add_cancel x v⟩
    rw [← hdist_eq (x - v), ← hinf_eq (x - v) hxvS, sub_add_cancel]
    exact hxF

end TraditionalConics

section NearMisses

/-- Defining plane parameter `A = (1, 4, 1)` for the Section 6.4.1 near-miss parabola. -/
def nearMissA : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := mkVec3 1 4 1

theorem nearMissA_def : nearMissA = mkVec3 1 4 1 := by rfl

/-- Defining line parameter `a = (2, 0, 1)` for the Section 6.4.1 near-miss parabola. -/
def nearMiss_a : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := mkVec3 2 0 1

theorem nearMiss_a_def : nearMiss_a = mkVec3 2 0 1 := by rfl

/-- The Section 6.4.1 near-miss conic section `C(ℓ_{(2,0,1)}, P_{(1,4,1)}, 1) ∩ S`. -/
noncomputable def nearMissSection : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  taxicabCone nearMiss_a nearMissA 1 ∩ slicingPlane

theorem nearMissSection_def :
    nearMissSection = taxicabCone nearMiss_a nearMissA 1 ∩ slicingPlane := by rfl

private lemma mem_nearMissSection_iff_eq {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ nearMissSection ↔
      x 2 = 1 ∧ 4 * |x 1| + 2 * |2 - x 0| = |x 0 + 4 * x 1 + 1| := by
  have ha_ne : nearMiss_a ≠ 0 := fun h ↦ by
    have := congrArg (· 0) h; simp [nearMiss_a_def] at this
  have hA_ne : nearMissA ≠ 0 := fun h ↦ by
    have := congrArg (· 0) h; simp [nearMissA_def] at this
  have hdom : Dominates nearMiss_a 0 := by
    have hf : Finset.univ.erase (0 : Fin 3) = {1, 2} := by ext i; fin_cases i <;> simp
    rw [dominates_def, hf, Finset.sum_pair (by decide), nearMiss_a_def]; norm_num
  have hM : planeMaxNorm nearMissA = 4 := by rw [planeMaxNorm_def, nearMissA_def]; norm_num
  have hdL := (infDist_taxicabLine_of_dominates_or_transitionallyDominates ha_ne
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    (Or.inl hdom) x).2.2.1
  have h4 : 4 * |1 - 1 / 2 * x 0| = 2 * |2 - x 0| := by
    calc 4 * |1 - 1 / 2 * x 0| = 2 * (|(2 : ℝ)| * |1 - 1 / 2 * x 0|) := by norm_num; ring
      _ = 2 * |2 * (1 - 1 / 2 * x 0)| := by rw [abs_mul]
      _ = 2 * |2 - x 0| := by ring_nf
  rw [nearMissSection_def, mem_inter_iff, mem_taxicabCone_iff, mem_slicingPlane_iff]
  refine ⟨fun ⟨hxC, hx2⟩ ↦ ⟨hx2, ?_⟩, fun ⟨hx2, heq⟩ ↦ ⟨?_, hx2⟩⟩
  · rw [hdL, infDist_taxicabPlane_eq hA_ne, hM, nearMiss_a_def, nearMissA_def, hx2] at hxC
    simp only [mkVec3_zero, mkVec3_one, mkVec3_two, zero_div, zero_mul, sub_zero, one_mul,
      mul_one] at hxC
    linarith
  · rw [hdL, infDist_taxicabPlane_eq hA_ne, hM, nearMiss_a_def, nearMissA_def, hx2]
    simp only [mkVec3_zero, mkVec3_one, mkVec3_two, zero_div, zero_mul, sub_zero, one_mul,
      mul_one]
    linarith

/-- Explicit 4-piece characterization of `nearMissSection`: two vertical rays at `x 0 = 1` and
`x 0 = 5` (`0 ≤ x 1`) joined by segments `[(1, 0, 1), (2, -3/8, 1)]` (slope `-3/8`) and
`[(2, -3/8, 1), (5, 0, 1)]` (slope `1/8`). -/
theorem nearMissSection_eq_union :
    nearMissSection =
      closedRay (mkVec3 1 0 1) (mkVec3 0 1 0) ∪
      segment ℝ (mkVec3 1 0 1) (mkVec3 2 (-3 / 8) 1) ∪
      segment ℝ (mkVec3 2 (-3 / 8) 1) (mkVec3 5 0 1) ∪
      closedRay (mkVec3 5 0 1) (mkVec3 0 1 0) := by
  ext x
  rw [mem_nearMissSection_iff_eq]
  simp only [mem_union, mem_closedRay_iff, segment_eq_image, mem_image, mem_Icc]
  constructor
  · rintro ⟨hx2, heq⟩
    rcases le_total 0 (x 1) with hy | hy <;> rcases le_total (x 0) 2 with hx | hx
    · rw [abs_of_nonneg hy, abs_of_nonneg (by linarith : 0 ≤ 2 - x 0)] at heq
      rcases le_total 0 (x 0 + 4 * x 1 + 1) with hlin | hlin
      · rw [abs_of_nonneg hlin] at heq
        refine Or.inl (Or.inl (Or.inl ⟨x 1, hy, by ext i; fin_cases i <;> simp [hx2]; linarith⟩))
      · rw [abs_of_nonpos hlin] at heq; linarith
    · rw [abs_of_nonneg hy, abs_of_nonpos (by linarith : 2 - x 0 ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ x 0 + 4 * x 1 + 1)] at heq
      exact Or.inr ⟨x 1, hy, by ext i; fin_cases i <;> simp [hx2]; linarith⟩
    · rw [abs_of_nonpos hy, abs_of_nonneg (by linarith : 0 ≤ 2 - x 0)] at heq
      rcases le_total 0 (x 0 + 4 * x 1 + 1) with hlin | hlin
      · rw [abs_of_nonneg hlin] at heq
        refine Or.inl (Or.inl (Or.inr ⟨x 0 - 1, ⟨by linarith, by linarith⟩, ?_⟩))
        ext i; fin_cases i <;> simp [hx2] <;> linarith
      · rw [abs_of_nonpos hlin] at heq; linarith
    · rw [abs_of_nonpos hy, abs_of_nonpos (by linarith : 2 - x 0 ≤ 0)] at heq
      rcases le_total 0 (x 0 + 4 * x 1 + 1) with hlin | hlin
      · rw [abs_of_nonneg hlin] at heq
        refine Or.inl (Or.inr ⟨(x 0 - 2) / 3, ⟨by linarith, by linarith⟩, ?_⟩)
        ext i; fin_cases i <;> simp [hx2] <;> linarith
      · rw [abs_of_nonpos hlin] at heq; linarith
  · rintro (((⟨t, ht, rfl⟩ | ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩) | ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩) | ⟨t, ht, rfl⟩) <;>
      refine ⟨by simp, ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_zero, mkVec3_one]
    · rw [abs_of_nonneg (by linarith : 0 ≤ 0 + t * 1),
        abs_of_nonneg (by linarith : 0 ≤ 2 - (1 + t * 0)),
        abs_of_nonneg (by linarith : 0 ≤ 1 + t * 0 + 4 * (0 + t * 1) + 1)]; ring
    · rw [abs_of_nonpos (by linarith : (1 - θ) * 0 + θ * (-3 / 8) ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ 2 - ((1 - θ) * 1 + θ * 2)),
        abs_of_nonneg (by linarith : 0 ≤ (1 - θ) * 1 + θ * 2 +
          4 * ((1 - θ) * 0 + θ * (-3 / 8)) + 1)]; ring
    · rw [abs_of_nonpos (by linarith : (1 - θ) * (-3 / 8) + θ * 0 ≤ 0),
        abs_of_nonpos (by linarith : 2 - ((1 - θ) * 2 + θ * 5) ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ (1 - θ) * 2 + θ * 5 +
          4 * ((1 - θ) * (-3 / 8) + θ * 0) + 1)]; ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ 0 + t * 1),
        abs_of_nonpos (by linarith : 2 - (5 + t * 0) ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ 5 + t * 0 + 4 * (0 + t * 1) + 1)]; ring

private lemma isConnected_closedRay (p v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsConnected (closedRay p v) := by
  have heq : closedRay p v = (fun t : ℝ ↦ p + t • v) '' Set.Ici 0 := by
    ext x; simp only [mem_closedRay_iff, mem_image, mem_Ici]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩⟩
  rw [heq]; exact isConnected_Ici.image _ (by fun_prop)

private lemma isConnected_segment (p q : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsConnected (segment ℝ p q) :=
  ⟨⟨p, left_mem_segment ℝ p q⟩, (convex_segment p q).isPreconnected⟩

/-- The Section 6.4.1 near-miss conic section is a parabola (unbounded and connected). -/
theorem isParabolaSection_nearMissSection : IsParabolaSection nearMissSection := by
  rw [isParabolaSection_def, nearMissSection_eq_union]
  constructor
  · intro hbdd
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
    let t : ℝ := max 0 (C + 1)
    have ht0 : 0 ≤ t := le_max_left _ _
    have hdist : dist (mkVec3 1 t 1) (mkVec3 1 0 1) = t := by
      rw [dist_taxicab_fin3]; simp [abs_of_nonneg ht0]
    have hle := hC (x := mkVec3 1 t 1) (y := mkVec3 1 0 1)
      (Or.inl (Or.inl (Or.inl ⟨t, ht0, by ext i; fin_cases i <;> simp⟩)))
      (Or.inl (Or.inl (Or.inl (left_mem_closedRay _ _))))
    rw [hdist] at hle
    linarith [le_max_right (0 : ℝ) (C + 1)]
  · exact (((isConnected_closedRay (mkVec3 1 0 1) (mkVec3 0 1 0)).union
      ⟨mkVec3 1 0 1, left_mem_closedRay _ _, left_mem_segment ℝ _ _⟩
      (isConnected_segment (mkVec3 1 0 1) (mkVec3 2 (-3 / 8) 1))).union
      ⟨mkVec3 2 (-3 / 8) 1, Or.inr (right_mem_segment ℝ _ _), left_mem_segment ℝ _ _⟩
      (isConnected_segment (mkVec3 2 (-3 / 8) 1) (mkVec3 5 0 1))).union
      ⟨mkVec3 5 0 1, Or.inr (right_mem_segment ℝ _ _), left_mem_closedRay _ _⟩
      (isConnected_closedRay (mkVec3 5 0 1) (mkVec3 0 1 0))

private lemma focusDirectrix_parabola_eq_of_le {B₀ B₁ c : ℝ} {f x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hfS : f ∈ slicingPlane) (hB1 : B₁ ≠ 0) (hle : |B₀| ≤ |B₁|)
    (hx : x ∈ focusDirectrixConic f (sliceAffineLine B₀ B₁ c) 1) :
    let m := -B₀ / B₁
    let b := -c / B₁
    let D := f 1 - (m * f 0 + b)
    |x 0 - f 0| + |x 1 - f 1| = |(x 1 - f 1) - m * (x 0 - f 0) + D| := by
  intro m b D
  have hdist : dist x f = Metric.infDist x (sliceAffineLine B₀ B₁ c) := by
    simpa [one_mul] using hx.2
  rw [dist_taxicab_fin3, mem_slicingPlane_iff.mp hx.1, mem_slicingPlane_iff.mp hfS, sub_self,
    abs_zero, add_zero, infDist_sliceAffineLine (Or.inr hB1) hx.1, max_eq_right hle,
    ← abs_div] at hdist
  have hlin : (B₀ * x 0 + B₁ * x 1 + c) / B₁ = (x 1 - f 1) - m * (x 0 - f 0) + D := by
    dsimp [m, b, D]; field_simp [hB1]; ring
  rwa [hlin] at hdist

private lemma focusDirectrix_sign_eq {m D u v : ℝ} (hm : |m| ≤ 1)
    (heq : |u| + |v| = |v - m * u + D|) :
    (0 < D → |u| + |v| = v - m * u + D) ∧
    (D < 0 → |u| + |v| = -(v - m * u + D)) := by
  have hmu : |m * u| ≤ |u| := by
    rw [abs_mul]; linarith [mul_le_mul_of_nonneg_right hm (abs_nonneg u)]
  have hmu_le : m * u ≤ |u| := (le_abs_self _).trans hmu
  have hmu_ge : -|u| ≤ m * u := by linarith [neg_abs_le (m * u)]
  refine ⟨fun hD ↦ ?_, fun hD ↦ ?_⟩
  · rcases le_total 0 (v - m * u + D) with hpos | hneg
    · rwa [abs_of_nonneg hpos] at heq
    · rw [abs_of_nonpos hneg] at heq; linarith [neg_abs_le v]
  · rcases le_total 0 (v - m * u + D) with hpos | hneg
    · rw [abs_of_nonneg hpos] at heq; linarith [le_abs_self v]
    · rwa [abs_of_nonpos hneg] at heq

/-- Section 6.4.1 reader exercise: for any focus-directrix parabola with focus `f ∈ S` and
directrix `L = sliceAffineLine B₀ B₁ c` satisfying `|B₀| ≤ |B₁|`, `B₁ ≠ 0`, `f ∉ L` (so its
parallel edges are in the `x₁` direction), the two non-vertical edges have slopes `(m - 1) / 2`
and `(m + 1) / 2` (where `m = -B₀ / B₁`), which differ by `1`. -/
theorem focusDirectrixParabola_edge_slopes_diff_one {B₀ B₁ c : ℝ}
    {f : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hfS : f ∈ slicingPlane)
    (hB1 : B₁ ≠ 0) (hle : |B₀| ≤ |B₁|) (hfL : f ∉ sliceAffineLine B₀ B₁ c) :
    let m := -B₀ / B₁
    let b := -c / B₁
    let D := f 1 - (m * f 0 + b)
    D ≠ 0 ∧
      ((m + 1) / 2) - ((m - 1) / 2) = 1 ∧
      (0 < D → ∀ x ∈ focusDirectrixConic f (sliceAffineLine B₀ B₁ c) 1, x 1 ≤ f 1 →
        (x 0 ≤ f 0 → x 1 = ((m - 1) / 2) * (x 0 - f 0) + (f 1 - D / 2)) ∧
        (f 0 ≤ x 0 → x 1 = ((m + 1) / 2) * (x 0 - f 0) + (f 1 - D / 2))) ∧
      (D < 0 → ∀ x ∈ focusDirectrixConic f (sliceAffineLine B₀ B₁ c) 1, f 1 ≤ x 1 →
        (x 0 ≤ f 0 → x 1 = ((m + 1) / 2) * (x 0 - f 0) + (f 1 - D / 2)) ∧
        (f 0 ≤ x 0 → x 1 = ((m - 1) / 2) * (x 0 - f 0) + (f 1 - D / 2))) := by
  intro m b D
  have hm : |m| ≤ 1 := by
    dsimp [m]; rw [abs_div, abs_neg]; exact (div_le_one (abs_pos.mpr hB1)).mpr hle
  have hD : D ≠ 0 := fun h0 ↦ hfL ⟨hfS, by
    have hmul : B₁ * D = B₀ * f 0 + B₁ * f 1 + c := by dsimp [D, m, b]; field_simp [hB1]; ring
    linarith [mul_eq_zero_of_right B₁ h0]⟩
  refine ⟨hD, by ring, ?_, ?_⟩
  · intro hDpos x hx hx1
    have heq := (focusDirectrix_sign_eq hm
      (focusDirectrix_parabola_eq_of_le hfS hB1 hle hx)).1 hDpos
    rw [abs_of_nonpos (sub_nonpos.mpr hx1)] at heq
    exact ⟨fun hx0 ↦ by rw [abs_of_nonpos (sub_nonpos.mpr hx0)] at heq; linarith,
      fun hx0 ↦ by rw [abs_of_nonneg (sub_nonneg.mpr hx0)] at heq; linarith⟩
  · intro hDneg x hx hx1
    have heq := (focusDirectrix_sign_eq hm
      (focusDirectrix_parabola_eq_of_le hfS hB1 hle hx)).2 hDneg
    rw [abs_of_nonneg (sub_nonneg.mpr hx1)] at heq
    exact ⟨fun hx0 ↦ by rw [abs_of_nonpos (sub_nonpos.mpr hx0)] at heq; linarith,
      fun hx0 ↦ by rw [abs_of_nonneg (sub_nonneg.mpr hx0)] at heq; linarith⟩

private lemma nearMissSection_y_ge {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∈ nearMissSection) :
    -3 / 8 ≤ x 1 := by
  have heq := (mem_nearMissSection_iff_eq.mp hx).2
  rcases le_total 0 (x 1) with hy | hy
  · linarith
  · rw [abs_of_nonpos hy] at heq
    have h2 : x 0 - 2 ≤ |2 - x 0| := by linarith [neg_abs_le (2 - x 0)]
    have h2' : 2 - x 0 ≤ |2 - x 0| := le_abs_self (2 - x 0)
    rcases le_total 0 (x 0 + 4 * x 1 + 1) with hlin | hlin
    · rw [abs_of_nonneg hlin] at heq; linarith [abs_nonneg (2 - x 0)]
    · rw [abs_of_nonpos hlin] at heq; linarith [abs_nonneg (2 - x 0)]

/-- Section 6.4.1 main theorem: the cone-slice parabola `nearMissSection` (for `A = (1, 4, 1)`,
`a = (2, 0, 1)`, `κ = 1`) is not a focus-directrix parabola for any focus `f ∈ S` and any
directrix `L = sliceAffineLine B₀ B₁ c` (`(B₀, B₁) ≠ (0, 0)`, `f ∉ L`). -/
theorem nearMissSection_ne_focusDirectrixConic {f : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {B₀ B₁ c : ℝ} (hfS : f ∈ slicingPlane) (hB : (B₀, B₁) ≠ (0, 0))
    (hfL : f ∉ sliceAffineLine B₀ B₁ c) :
    nearMissSection ≠ focusDirectrixConic f (sliceAffineLine B₀ B₁ c) 1 := by
  intro heq_set
  have hB01 : B₀ ≠ 0 ∨ B₁ ≠ 0 := by
    by_contra h; push Not at h; exact hB (Prod.ext h.1 h.2)
  have hMpos : 0 < max (|B₀|) (|B₁|) := hB01.elim
    (fun h0 ↦ lt_of_lt_of_le (abs_pos.mpr h0) (le_max_left _ _))
    (fun h1 ↦ lt_of_lt_of_le (abs_pos.mpr h1) (le_max_right _ _))
  have hrayL : ∀ y : ℝ, 0 ≤ y → mkVec3 1 y 1 ∈ focusDirectrixConic f (sliceAffineLine B₀ B₁ c) 1 :=
    fun y hy ↦ by
      rw [← heq_set, nearMissSection_eq_union]
      exact Or.inl (Or.inl (Or.inl ⟨y, hy, by ext i; fin_cases i <;> simp⟩))
  have hrayR : ∀ y : ℝ, 0 ≤ y → mkVec3 5 y 1 ∈ focusDirectrixConic f (sliceAffineLine B₀ B₁ c) 1 :=
    fun y hy ↦ by
      rw [← heq_set, nearMissSection_eq_union]
      exact Or.inr ⟨y, hy, by ext i; fin_cases i <;> simp⟩
  have hle : |B₀| ≤ |B₁| := by
    by_contra hgt; push Not at hgt
    have hM : max (|B₀|) (|B₁|) = |B₀| := max_eq_left hgt.le
    have hdiff : 0 < |B₀| - |B₁| := sub_pos.mpr hgt
    let y := max 0 (max (f 1) ((|B₀ + c| + |B₀| * |f 1| + |B₀|) / (|B₀| - |B₁|)))
    have hy0 : 0 ≤ y := le_max_left _ _
    have hyf : f 1 ≤ y := (le_max_left _ _).trans (le_max_right _ _)
    have hybig : (|B₀ + c| + |B₀| * |f 1| + |B₀|) / (|B₀| - |B₁|) ≤ y :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hmem := hrayL y hy0
    have hd : dist (mkVec3 1 y 1) f = Metric.infDist (mkVec3 1 y 1) (sliceAffineLine B₀ B₁ c) := by
      simpa [one_mul] using hmem.2
    rw [dist_taxicab_fin3, infDist_sliceAffineLine hB01 hmem.1, hM] at hd
    simp only [mkVec3_zero, mkVec3_one, mkVec3_two, mem_slicingPlane_iff.mp hfS, sub_self,
      abs_zero, add_zero, mul_one] at hd
    rw [abs_of_nonneg (sub_nonneg.mpr hyf)] at hd
    have hmul : |B₀| * (|1 - f 0| + (y - f 1)) = |B₀ + B₁ * y + c| := by
      rw [hd]; field_simp [(hM ▸ hMpos).ne']
    have hup : |B₀ + B₁ * y + c| ≤ |B₀ + c| + |B₁| * y := by
      calc |B₀ + B₁ * y + c| = |(B₀ + c) + B₁ * y| := by ring_nf
        _ ≤ |B₀ + c| + |B₁ * y| := abs_add_le _ _
        _ = |B₀ + c| + |B₁| * y := by rw [abs_mul, abs_of_nonneg hy0]
    have hy_mul : |B₀ + c| + |B₀| * |f 1| + |B₀| ≤ (|B₀| - |B₁|) * y := by
      linarith [(div_le_iff₀ hdiff).mp hybig]
    nlinarith [abs_nonneg (1 - f 0), le_abs_self (f 1)]
  have hB1 : B₁ ≠ 0 := abs_pos.mp (lt_of_lt_of_le hMpos (max_le hle le_rfl))
  let m := -B₀ / B₁
  let b := -c / B₁
  let D := f 1 - (m * f 0 + b)
  have hm : |m| ≤ 1 := by
    dsimp [m]; rw [abs_div, abs_neg]; exact (div_le_one (abs_pos.mpr hB1)).mpr hle
  have hD_ne : D ≠ 0 := fun h0 ↦ hfL ⟨hfS, by
    have hmul : B₁ * D = B₀ * f 0 + B₁ * f 1 + c := by dsimp [D, m, b]; field_simp [hB1]; ring
    linarith [mul_eq_zero_of_right B₁ h0]⟩
  have hD_pos : 0 < D := by
    rcases lt_or_gt_of_ne hD_ne with hDneg | hDpos
    · exfalso
      let y := max 0 (max (f 1) (m + b + 1))
      have hymb : m + b + 1 ≤ y := (le_max_right _ _).trans (le_max_right _ _)
      have heq := (focusDirectrix_sign_eq hm
        (focusDirectrix_parabola_eq_of_le hfS hB1 hle (hrayL y (le_max_left _ _)))).2 hDneg
      simp only [mkVec3_zero, mkVec3_one] at heq
      rw [show (y - f 1) - m * (1 - f 0) + D = y - (m + b) by dsimp [D]; ring] at heq
      linarith [abs_nonneg (1 - f 0), abs_nonneg (y - f 1)]
    · exact hDpos
  have heq_of_mem : ∀ x ∈ focusDirectrixConic f (sliceAffineLine B₀ B₁ c) 1,
      |x 0 - f 0| + |x 1 - f 1| = (x 1 - f 1) - m * (x 0 - f 0) + D := fun x hx ↦
    (focusDirectrix_sign_eq hm (focusDirectrix_parabola_eq_of_le hfS hB1 hle hx)).1 hD_pos
  have hL_eq : |1 - f 0| + m * (1 - f 0) = D := by
    have h := heq_of_mem (mkVec3 1 (max 0 (f 1)) 1) (hrayL _ (le_max_left _ _))
    simp only [mkVec3_zero, mkVec3_one] at h
    rw [abs_of_nonneg (sub_nonneg.mpr (le_max_right 0 (f 1)))] at h; linarith
  have hR_eq : |5 - f 0| + m * (5 - f 0) = D := by
    have h := heq_of_mem (mkVec3 5 (max 0 (f 1)) 1) (hrayR _ (le_max_left _ _))
    simp only [mkVec3_zero, mkVec3_one] at h
    rw [abs_of_nonneg (sub_nonneg.mpr (le_max_right 0 (f 1)))] at h; linarith
  have hf0_gt1 : 1 < f 0 := by
    by_contra hle1; push Not at hle1
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - f 0)] at hL_eq
    rw [abs_of_nonneg (by linarith : 0 ≤ 5 - f 0)] at hR_eq
    have h1m : 1 + m = 0 := by linarith
    have : (1 + m) * (1 - f 0) = D := by linarith
    rw [h1m, zero_mul] at this; linarith
  have hf0_lt5 : f 0 < 5 := by
    by_contra hge5; push Not at hge5
    rw [abs_of_nonpos (by linarith : 1 - f 0 ≤ 0)] at hL_eq
    rw [abs_of_nonpos (by linarith : 5 - f 0 ≤ 0)] at hR_eq
    have h1m : 1 - m = 0 := by linarith
    have : (1 - m) * (f 0 - 5) = D := by linarith
    rw [h1m, zero_mul] at this; linarith
  have hL_lin : (1 - m) * (f 0 - 1) = D := by
    rw [abs_of_nonpos (by linarith : 1 - f 0 ≤ 0)] at hL_eq; linarith
  have hR_lin : (1 + m) * (5 - f 0) = D := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 5 - f 0)] at hR_eq; linarith
  have h1m_pos : 0 < 1 - m := by nlinarith
  have h1p_pos : 0 < 1 + m := by nlinarith
  have hf1_eq : f 1 = 0 := by
    have h10_eq := heq_of_mem _ (hrayL 0 le_rfl)
    simp only [mkVec3_zero, mkVec3_one] at h10_eq
    have hf1_nn : 0 ≤ f 1 := by
      by_contra hneg; push Not at hneg
      have hmem_f1 : mkVec3 1 (f 1) 1 ∈ focusDirectrixConic f (sliceAffineLine B₀ B₁ c) 1 := by
        refine ⟨rfl, ?_⟩
        rw [one_mul, dist_taxicab_fin3, infDist_sliceAffineLine hB01 rfl, max_eq_right hle]
        simp only [mkVec3_zero, mkVec3_one, mkVec3_two, mem_slicingPlane_iff.mp hfS, sub_self,
          abs_zero, add_zero, ← abs_div]
        have hlin : (B₀ * 1 + B₁ * f 1 + c) / B₁ = D - m * (1 - f 0) := by
          dsimp [D, m, b]; field_simp [hB1]; ring
        rw [hlin, show D - m * (1 - f 0) = |1 - f 0| by linarith [hL_eq], abs_abs]
      have hnm := (mem_nearMissSection_iff_eq.mp (heq_set.symm ▸ hmem_f1)).2
      simp only [mkVec3_zero, mkVec3_one] at hnm
      rw [abs_of_neg hneg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 - 1)] at hnm
      rcases le_total 0 (1 + 4 * f 1 + 1) with hlin | hlin <;>
        [rw [abs_of_nonneg hlin] at hnm; rw [abs_of_nonpos hlin] at hnm] <;> linarith
    rw [abs_of_nonpos (by linarith : 0 - f 1 ≤ 0)] at h10_eq; linarith
  have hlow_mem : mkVec3 (f 0) (-D / 2) 1 ∈ focusDirectrixConic f (sliceAffineLine B₀ B₁ c) 1 := by
    refine ⟨rfl, ?_⟩
    rw [one_mul, dist_taxicab_fin3, infDist_sliceAffineLine hB01 rfl, max_eq_right hle]
    simp only [mkVec3_zero, mkVec3_one, mkVec3_two, mem_slicingPlane_iff.mp hfS, sub_self,
      abs_zero, zero_add, add_zero, hf1_eq, sub_zero, ← abs_div]
    have hlin : (B₀ * f 0 + B₁ * (-D / 2) + c) / B₁ = D / 2 := by
      dsimp [D, m, b]; rw [hf1_eq]; field_simp [hB1]; ring
    rw [hlin, abs_of_nonpos (by linarith : -D / 2 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ D / 2)]
    ring
  have hD_le : D ≤ 3 / 4 := by
    have hge := nearMissSection_y_ge (heq_set.symm ▸ hlow_mem)
    simp only [mkVec3_one] at hge; linarith
  have hv1_eq := heq_of_mem _ (by
    rw [← heq_set, nearMissSection_eq_union]
    exact Or.inl (Or.inl (Or.inr (right_mem_segment ℝ _ _))))
  simp only [mkVec3_zero, mkVec3_one, hf1_eq, sub_zero] at hv1_eq
  rw [abs_of_nonpos (by norm_num : (-3 / 8 : ℝ) ≤ 0)] at hv1_eq
  have hD_eq : D = 3 / 4 := by
    rcases le_total 0 (2 - f 0) with h2 | h2
    · rw [abs_of_nonneg h2] at hv1_eq; nlinarith
    · rw [abs_of_nonpos h2] at hv1_eq; nlinarith
  have hf0_eq : f 0 = 2 := by
    rcases le_total 0 (2 - f 0) with h2 | h2 <;>
      [rw [abs_of_nonneg h2] at hv1_eq; rw [abs_of_nonpos h2] at hv1_eq]
    · rcases mul_eq_zero.mp (by linarith : (1 + m) * (2 - f 0) = 0) with h0 | h0 <;> linarith
    · rcases mul_eq_zero.mp (by linarith : (1 - m) * (f 0 - 2) = 0) with h0 | h0 <;> linarith
  rw [hf0_eq, hD_eq] at hL_lin hR_lin
  linarith

end NearMisses

end Papers.arxiv_2207_07865
