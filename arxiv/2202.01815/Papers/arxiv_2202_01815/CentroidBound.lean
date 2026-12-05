module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Lassak, "Position of the centroid of a planar convex body", arXiv:2202.01815 (v1),
https://arxiv.org/abs/2202.01815. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import «Papers».arxiv_2202_01815.HeptagonGeometry

import Mathlib.Tactic

/-!
# Vertical Centroid Upper Bound $\mathrm{cen}_y(A) \le 4 / 21$ (Parts 2–8)

This module formalizes Parts 2–8 of Section 2 of Marek Lassak, *Position of the centroid of a
planar convex body* (`arXiv:2202.01815v1`):

- Convexity of the symmetric heptagon $G(w, z)$ via its seven supporting half-planes
  (`lassakHeptagon_eq_halfspaces`, `convex_lassakHeptagon`).
- Piece-removal moment monotonicity (`cenY_le_of_sdiff_bound`, `heptagon_sdiff_moment_ge`,
  `outerCapRight_moment_le`).
- Parts 2–7 upper bound $\mathrm{cen}_y(A) \le 4/21$ for $w \in [w_0, 2]$
  (`cenY_le_four_div_21_of_ge_w0`).
- Part 8 upper bound $\mathrm{cen}_y(A) \le 4/21$ for $w \in [1, w_0]$
  (`cenY_le_four_div_21_of_le_w0`).

## Main declarations

- `Papers.«arxiv-2202.01815».convex_lassakHeptagon`:
  convexity of $G(w, z)$ for $w \in [1, 2]$ and $z \in [0, 1]$.
- `Papers.«arxiv-2202.01815».cenY_le_four_div_21_of_ge_w0`:
  Parts 2–7 upper bound $\mathrm{cen}_y(A) \le 4/21$ for $w \in [w_0, 2]$.
- `Papers.«arxiv-2202.01815».cenY_le_four_div_21_of_le_w0`:
  Part 8 upper bound $\mathrm{cen}_y(A) \le 4/21$ for $w \in [1, w_0]$.

## Source correspondence

- `arXivCentroid.tex` (`arXiv:2202.01815v1`, Section 2, Parts 2–8).
-/

public section
noncomputable section

open Convex MeasureTheory Set
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2202_01815

/-! ### Helper lemmas for piece removal and planar triangle moment bounds -/

private lemma cenY_le_of_sdiff_bound {G A : Set (EuclideanSpace ℝ (Fin 2))}
    (hG_cpt : IsCompact G) (hA : IsConvexBody A) (hAG : A ⊆ G)
    (h_int : cenY G * volume.real (G \ A) ≤ ∫ x in (G \ A), x 1) :
    cenY A ≤ cenY G := by
  let V : Set (EuclideanSpace ℝ (Fin 2)) := G \ A
  have hV_sub : V ⊆ G := Set.sdiff_subset
  have hV_meas : NullMeasurableSet V volume :=
    (hG_cpt.isClosed.measurableSet.diff hA.measurableSet).nullMeasurableSet
  have h_volA : 0 < volume.real A :=
    ENNReal.toReal_pos
      ((isOpen_interior.measure_pos volume hA.nonempty_interior).trans_le
        (measure_mono interior_subset)).ne'
      hA.isCompact.measure_lt_top.ne
  have hsdiff : G \ V = A := Set.sdiff_sdiff_cancel_left hAG
  rw [← hsdiff]
  have hcommG : (∫ x in G, x) 1 = ∫ x in G, x 1 :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).integral_comp_comm
      (continuous_id.continuousOn.integrableOn_compact hG_cpt)).symm
  have hV_cond : volume.real V = 0 ∨
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap (centroid G) ≤
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap (centroid V) := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ volume.real V) with h0 | hpos
    · exact Or.inl h0.symm
    · right
      have hcommV : (∫ x in V, x) 1 = ∫ x in V, x 1 :=
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).integral_comp_comm
          ((continuous_id.continuousOn.integrableOn_compact hG_cpt).mono_set hV_sub)).symm
      have h1 : cenY G ≤ (volume.real V)⁻¹ * ∫ x in V, x 1 := by
        rw [measureReal_def, le_inv_mul_iff₀ hpos]
        simpa [V, measureReal_def, mul_comm] using h_int
      simpa [cenY_def, centroid_def, PiLp.smul_apply, smul_eq_mul, hcommV] using h1
  have hlin := linearMap_centroid_sdiff_le
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap (cenY G)
    hV_sub hV_meas hG_cpt.measure_lt_top.ne
    (continuous_id.continuousOn.integrableOn_compact hG_cpt) (hsdiff ▸ h_volA)
    (by simp [cenY_def, centroid_def, PiLp.smul_apply, smul_eq_mul, hcommG])
    hV_cond
  simpa [cenY_def] using hlin

private lemma setIntegral_secondCoord_ge_of_const_le {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hSm : MeasurableSet S) (hSfin : volume S ≠ ⊤)
    (hSint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) S)
    {c : ℝ} (hc : ∀ p ∈ S, c ≤ p 1) :
    c * volume.real S ≤ ∫ x in S, x 1 := by
  have h_le := setIntegral_mono_on (integrableOn_const hSfin) hSint hSm hc
  simpa [setIntegral_const, smul_eq_mul, mul_comm] using h_le

private lemma proj1_integrableOn_subset_compact {S K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (hSK : S ⊆ K) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) S :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous.continuousOn.integrableOn_compact
    hK).mono_set hSK

private lemma topCapTriangle_y_ge_one {w : ℝ} (hw : 1 ≤ w) :
    ∀ p ∈ topCapTriangle w, 1 ≤ p 1 := by
  intro p hp
  have hsub : topCapTriangle w ⊆ {q : EuclideanSpace ℝ (Fin 2) | 1 ≤ q 1} := by
    refine convexHull_min ?_ ?_
    · rintro _ (rfl | rfl | rfl) <;> simp [canonicalHexagonVertices_def, apexPoint_def, hw]
    · intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
  exact hsub hp

private lemma wingRight_sdiff_moment_ge {w z : ℝ} (hw : w ∈ Set.Ioo (1 : ℝ) 2)
    (hz : z ∈ Set.Ioc (0 : ℝ) 1) {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsConvexBody A)
    (hHA : canonicalHexagon ⊆ A) :
    (2 / 3 : ℝ) * (z * ((2 - 2 * w) / w) + 1) *
        volume.real (wingTriangleRight w z \ A) ≤
      ∫ x in (wingTriangleRight w z \ A), x 1 := by
  have hw0 : w ≠ 0 := by linarith [hw.1]
  have hdet : (canonicalHexagonVertices 0 0 - canonicalHexagonVertices 5 0) *
      (wingControlRight w z 1 - canonicalHexagonVertices 5 1) -
      (wingControlRight w z 0 - canonicalHexagonVertices 5 0) *
      (canonicalHexagonVertices 0 1 - canonicalHexagonVertices 5 1) < 0 := by
    have heq : (canonicalHexagonVertices 0 0 - canonicalHexagonVertices 5 0) *
        (wingControlRight w z 1 - canonicalHexagonVertices 5 1) -
        (wingControlRight w z 0 - canonicalHexagonVertices 5 0) *
        (canonicalHexagonVertices 0 1 - canonicalHexagonVertices 5 1) =
        -(2 * z * (2 - w) / w) := by
      simp [canonicalHexagonVertices_def, wingControlRight_def]; field_simp [hw0]; ring
    rw [heq, Left.neg_neg_iff]
    exact div_pos (mul_pos (by linarith [hz.1]) (sub_pos.mpr hw.2)) (by linarith [hw.1])
  have hind := det_triangleRayAffineEquiv (canonicalHexagonVertices 5)
    (canonicalHexagonVertices 0) (wingControlRight w z) hdet.ne
  have hp1_nonneg : 0 ≤ wingControlRight w z 1 := by
    simp only [wingControlRight_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (2 - 2 * w) / w ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hw.1]) (by linarith [hw.1])
    have h2 : 1 * ((2 - 2 * w) / w) ≤ z * ((2 - 2 * w) / w) :=
      mul_le_mul_of_nonpos_right hz.2 h1
    have h3 : 0 ≤ (2 - w) / w := div_nonneg (sub_nonneg.mpr hw.2.le) (by linarith [hw.1])
    have h4 : 1 * ((2 - 2 * w) / w) + 1 = (2 - w) / w := by field_simp [hw0]; ring
    linarith
  have hp1_le_one : wingControlRight w z 1 ≤ 1 := by
    simp only [wingControlRight_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : z * ((2 - 2 * w) / w) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hz.1.le (div_nonpos_of_nonpos_of_nonneg (by linarith [hw.1])
        (by linarith [hw.1]))
    linarith
  have h_hull_eq : convexHull ℝ {canonicalHexagonVertices 5, canonicalHexagonVertices 0,
      wingControlRight w z} = wingTriangleRight w z := by
    rw [wingTriangleRight_def]; congr 1; ext x; simp; tauto
  have h_tri := triangle_sdiff_secondCoord_ge hind
    (by simp [canonicalHexagonVertices_def]) (by simp [canonicalHexagonVertices_def]) hp1_nonneg
    hA.measurableSet hA.convex (hHA (subset_convexHull ℝ _ ⟨5, rfl⟩))
  rw [h_hull_eq] at h_tri
  have hmin : min (canonicalHexagonVertices 0 1) (wingControlRight w z 1) =
      z * ((2 - 2 * w) / w) + 1 := by
    have ha1 : canonicalHexagonVertices 0 1 = 1 := by simp [canonicalHexagonVertices_def]
    rw [ha1, min_eq_right hp1_le_one]
    simp [wingControlRight_def]
  rwa [hmin] at h_tri

private lemma wingLeft_sdiff_moment_ge {w z : ℝ} (hw : w ∈ Set.Ioo (1 : ℝ) 2)
    (hz : z ∈ Set.Ioc (0 : ℝ) 1) {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsConvexBody A)
    (hHA : canonicalHexagon ⊆ A) (hsym : horizReflect '' A = A) :
    (2 / 3 : ℝ) * (z * ((2 - 2 * w) / w) + 1) *
        volume.real (wingTriangleLeft w z \ A) ≤
      ∫ x in (wingTriangleLeft w z \ A), x 1 := by
  have himg : horizReflect '' (wingTriangleLeft w z \ A) = wingTriangleRight w z \ A := by
    rw [Set.image_sdiff horizReflect.injective, hsym]
    congr 1
    rw [wingTriangleLeft_eq_image, ← Set.image_comp]
    ext x
    simp only [Set.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      convert hy using 1
      ext j; fin_cases j <;> simp [horizReflect_apply]
    · intro hx
      exact ⟨x, hx, by ext j; fin_cases j <;> simp [horizReflect_apply]⟩
  let e := horizReflect.toHomeomorph.toMeasurableEquiv
  have hpre : horizReflect '' (wingTriangleLeft w z \ A) =
      e.symm ⁻¹' (wingTriangleLeft w z \ A) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    have hsym_eq : e.symm x = horizReflect x := by ext j; fin_cases j <;> rfl
    rw [hsym_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      convert hy using 1
      ext j; fin_cases j <;> simp [horizReflect_apply]
    · intro hx
      exact ⟨horizReflect x, hx, by ext j; fin_cases j <;> simp [horizReflect_apply]⟩
  have hvol_eq : volume.real (wingTriangleLeft w z \ A) =
      volume.real (wingTriangleRight w z \ A) := by
    have hmp_e : MeasurePreserving e volume volume := horizReflect.measurePreserving
    rw [← himg, hpre, measureReal_def, measureReal_def, hmp_e.symm.measure_preimage_equiv]
  have hint_eq : ∫ x in (wingTriangleLeft w z \ A), x 1 =
      ∫ x in (wingTriangleRight w z \ A), x 1 := by
    have hmp := horizReflect.measurePreserving
    have hemb := horizReflect.toHomeomorph.measurableEmbedding
    have hint := hmp.setIntegral_preimage_emb hemb (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
      (wingTriangleLeft w z \ A)
    have hpre2 : (horizReflect : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        (wingTriangleLeft w z \ A) = wingTriangleRight w z \ A := by
      rw [← himg]
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hx
        exact ⟨horizReflect x, hx, by ext j; fin_cases j <;> simp [horizReflect_apply]⟩
      · rintro ⟨y, hy, h⟩
        convert hy using 1
        have h' := congr_arg horizReflect h
        ext j; fin_cases j <;> simp [horizReflect_apply] at h' ⊢ <;> linarith
    rw [hpre2] at hint
    simpa [horizReflect_apply] using hint.symm
  rw [hvol_eq, hint_eq]
  exact wingRight_sdiff_moment_ge hw hz hA hHA

private lemma heptagon_sdiff_moment_ge {w z : ℝ} (hw : w ∈ Set.Ioo (1 : ℝ) 2)
    (hz : z ∈ Set.Ioc (0 : ℝ) 1) {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsConvexBody A)
    (hHA : canonicalHexagon ⊆ A) (hsym : horizReflect '' A = A)
    (hmu : (2 / 3 : ℝ) * (z * ((2 - 2 * w) / w) + 1) ≥ heptagonCenY w z)
    (hmu_le_one : heptagonCenY w z ≤ 1) :
    heptagonCenY w z * volume.real (lassakHeptagon w z \ A) ≤
      ∫ x in (lassakHeptagon w z \ A), x 1 := by
  let V : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![topCapTriangle w \ A, wingTriangleRight w z \ A, wingTriangleLeft w z \ A]
  have hV_union : lassakHeptagon w z \ A = ⋃ i ∈ (Finset.univ : Finset (Fin 3)), V i := by
    ext p
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [huniv]
    simp only [lassakHeptagon_def, Set.mem_sdiff, mem_union, Set.mem_iUnion, Finset.mem_insert,
      Finset.mem_singleton, exists_prop, V]
    constructor
    · rintro ⟨((hpHex | hpTop) | hpR) | hpL, hpA⟩
      · exact absurd (hHA hpHex) hpA
      · exact ⟨0, Or.inl rfl, hpTop, hpA⟩
      · exact ⟨1, Or.inr (Or.inl rfl), hpR, hpA⟩
      · exact ⟨2, Or.inr (Or.inr rfl), hpL, hpA⟩
    · rintro ⟨i, rfl | rfl | rfl, h, hpA⟩
      · exact ⟨Or.inl (Or.inl (Or.inr h)), hpA⟩
      · exact ⟨Or.inl (Or.inr h), hpA⟩
      · exact ⟨Or.inr h, hpA⟩
  have h_wr_xy : ∀ p ∈ wingTriangleRight w z, 2 ≤ p 0 + p 1 ∧ p 1 ≤ 1 := by
    intro p hp
    have hw0 : w ≠ 0 := by linarith [hw.1]
    have hsub : wingTriangleRight w z ⊆
        {q : EuclideanSpace ℝ (Fin 2) | 2 ≤ q 0 + q 1 ∧ q 1 ≤ 1} := by
      refine convexHull_min ?_ ?_
      · rintro _ (rfl | rfl | rfl)
        · simp [canonicalHexagonVertices_def]; norm_num
        · simp [canonicalHexagonVertices_def]
        · simp only [wingControlRight_def, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
          have h1 : 0 ≤ z * (4 - 2 * w) / w :=
            div_nonneg (mul_nonneg hz.1.le (by linarith [hw.2])) (by linarith [hw.1])
          have h2 : z * ((2 - 2 * w) / w) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hz.1.le
              (div_nonpos_of_nonpos_of_nonneg (by linarith [hw.1]) (by linarith [hw.1]))
          have heq : z * (2 / w) + 1 + (z * ((2 - 2 * w) / w) + 1) = 2 + z * (4 - 2 * w) / w := by
            field_simp [hw0]; ring
          exact ⟨by linarith, by linarith⟩
      · intro x hx y hy a b ha hb hab
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
    exact hsub hp
  have h_wl_xy : ∀ p ∈ wingTriangleLeft w z, 2 ≤ -p 0 + p 1 ∧ p 1 ≤ 1 := by
    intro p hp
    rw [wingTriangleLeft_eq_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simpa [horizReflect_apply] using h_wr_xy q hq
  have hker_ne : LinearMap.ker (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap ≠ ⊤ := by
    intro h
    have hm : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈
        LinearMap.ker (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap :=
      h.symm ▸ Submodule.mem_top
    simp at hm
  have hV_disj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).Pairwise
      (fun i j ↦ volume (V i ∩ V j) = 0) := by
    have hnull_y0 : volume {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} = 0 :=
      Measure.addHaar_submodule volume _ hker_ne
    have hnull_y1 : volume {p : EuclideanSpace ℝ (Fin 2) | p 1 = 1} = 0 := by
      have heq_vadd : {p : EuclideanSpace ℝ (Fin 2) | p 1 = 1} =
          (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) +ᵥ
            {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} := by
        ext p
        simp only [mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
          PiLp.sub_apply, Matrix.cons_val_one, sub_eq_zero]
        rfl
      rw [heq_vadd, measure_vadd]
      exact hnull_y0
    intro i _ j _ hij
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    · refine measure_mono_null (fun (p : EuclideanSpace ℝ (Fin 2)) ⟨hp0, hp1⟩ ↦ ?_) hnull_y1
      exact le_antisymm (h_wr_xy p hp1.1).2 (topCapTriangle_y_ge_one hw.1.le p hp0.1)
    · refine measure_mono_null (fun (p : EuclideanSpace ℝ (Fin 2)) ⟨hp0, hp2⟩ ↦ ?_) hnull_y1
      exact le_antisymm (h_wl_xy p hp2.1).2 (topCapTriangle_y_ge_one hw.1.le p hp0.1)
    · refine measure_mono_null (fun (p : EuclideanSpace ℝ (Fin 2)) ⟨hp1, hp0⟩ ↦ ?_) hnull_y1
      exact le_antisymm (h_wr_xy p hp1.1).2 (topCapTriangle_y_ge_one hw.1.le p hp0.1)
    · refine measure_mono_null (fun (p : EuclideanSpace ℝ (Fin 2)) ⟨hp1, hp2⟩ ↦ ?_) hnull_y1
      have h1 := (h_wr_xy p hp1.1).1
      have h2 := (h_wr_xy p hp1.1).2
      have h3 := (h_wl_xy p hp2.1).1
      exact le_antisymm h2 (by linarith)
    · refine measure_mono_null (fun (p : EuclideanSpace ℝ (Fin 2)) ⟨hp2, hp0⟩ ↦ ?_) hnull_y1
      exact le_antisymm (h_wl_xy p hp2.1).2 (topCapTriangle_y_ge_one hw.1.le p hp0.1)
    · refine measure_mono_null (fun (p : EuclideanSpace ℝ (Fin 2)) ⟨hp2, hp1⟩ ↦ ?_) hnull_y1
      have h1 := (h_wr_xy p hp1.1).1
      have h2 := (h_wr_xy p hp1.1).2
      have h3 := (h_wl_xy p hp2.1).1
      exact le_antisymm h2 (by linarith)
  have hV_cpt : ∀ i : Fin 3, ∃ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K ∧ V i ⊆ K := by
    intro i; fin_cases i <;>
      exact ⟨_, (Set.toFinite _).isCompact_convexHull ℝ, Set.sdiff_subset⟩
  have hV_meas : ∀ i ∈ (Finset.univ : Finset (Fin 3)), MeasurableSet (V i) := by
    intro i _
    fin_cases i <;>
      exact ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet.diff hA.measurableSet
  have hV_fin : ∀ i ∈ (Finset.univ : Finset (Fin 3)), volume (V i) ≠ ⊤ := by
    intro i _
    fin_cases i <;>
      exact ne_top_of_le_ne_top ((Set.toFinite _).isCompact_convexHull ℝ).measure_lt_top.ne
        (measure_mono Set.sdiff_subset)
  have hV_int : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (V i) := by
    intro i _
    obtain ⟨K, hKc, hsubK⟩ := hV_cpt i
    exact proj1_integrableOn_subset_compact hKc hsubK
  have h0 : heptagonCenY w z * volume.real (V 0) ≤ ∫ x in V 0, x 1 :=
    setIntegral_secondCoord_ge_of_const_le (hV_meas 0 (Finset.mem_univ 0))
      (hV_fin 0 (Finset.mem_univ 0)) (hV_int 0 (Finset.mem_univ 0))
      fun p hp ↦ hmu_le_one.trans (topCapTriangle_y_ge_one hw.1.le p hp.1)
  have h1 : heptagonCenY w z * volume.real (V 1) ≤ ∫ x in V 1, x 1 :=
    (mul_le_mul_of_nonneg_right hmu ENNReal.toReal_nonneg).trans
      (wingRight_sdiff_moment_ge hw hz hA hHA)
  have h2 : heptagonCenY w z * volume.real (V 2) ≤ ∫ x in V 2, x 1 :=
    (mul_le_mul_of_nonneg_right hmu ENNReal.toReal_nonneg).trans
      (wingLeft_sdiff_moment_ge hw hz hA hHA hsym)
  rw [hV_union, measureReal_biUnion_eq_sum Finset.univ
      (fun i hi ↦ (hV_meas i hi).nullMeasurableSet) hV_fin hV_disj,
    setIntegral_biUnion_eq_sum Finset.univ
      (fun i hi ↦ (hV_meas i hi).nullMeasurableSet) hV_disj hV_int,
    Fin.sum_univ_three, Fin.sum_univ_three, mul_add, mul_add]
  linarith

/-! ### Convexity of `lassakHeptagon w z` via its 7 supporting half-planes -/

private lemma mem_convex_of_three_pts_cb {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x y z : E} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    a • x + b • y + c • z ∈ S := by
  by_cases hbc : b + c = 0
  · have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have ha1 : a = 1 := by linarith
    simpa [hb0, hc0, ha1] using hx
  · have hpos : 0 < b + c := lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm hbc)
    have h1 : a + (b + c) = 1 := by linarith
    have h2 : b / (b + c) + c / (b + c) = 1 := by field_simp [hpos.ne']
    have hyz : (b / (b + c)) • y + (c / (b + c)) • z ∈ S :=
      hS hy hz (div_nonneg hb hpos.le) (div_nonneg hc hpos.le) h2
    have heq : a • x + b • y + c • z =
        a • x + (b + c) • ((b / (b + c)) • y + (c / (b + c)) • z) := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
        mul_div_cancel₀ _ hpos.ne', add_assoc]
    rw [heq]
    exact hS hx hyz ha hpos.le h1

/-- Characterization of `lassakHeptagon w z` as the intersection of its seven closed supporting
half-planes. -/
theorem lassakHeptagon_eq_halfspaces {w z : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    lassakHeptagon w z = {p : EuclideanSpace ℝ (Fin 2) |
      -1 ≤ p 1 ∧ p 0 - p 1 ≤ 2 ∧ -p 0 - p 1 ≤ 2 ∧
      (w - 1) * p 0 + p 1 ≤ w ∧ -(w - 1) * p 0 + p 1 ≤ w ∧
      (w - 2 * z * (w - 1)) * p 0 + (w - 2 * z) * p 1 ≤ 2 * (w - 2 * z * (w - 1)) ∧
      -(w - 2 * z * (w - 1)) * p 0 + (w - 2 * z) * p 1 ≤ 2 * (w - 2 * z * (w - 1))} := by
  have hw0 : w ≠ 0 := by linarith [hw.1]
  have hw_pos : 0 < w := by linarith [hw.1]
  have hwz_nonneg : 0 ≤ w - 2 * z * (w - 1) := by nlinarith [hw.1, hw.2, hz.1, hz.2]
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {p |
    -1 ≤ p 1 ∧ p 0 - p 1 ≤ 2 ∧ -p 0 - p 1 ≤ 2 ∧
    (w - 1) * p 0 + p 1 ≤ w ∧ -(w - 1) * p 0 + p 1 ≤ w ∧
    (w - 2 * z * (w - 1)) * p 0 + (w - 2 * z) * p 1 ≤ 2 * (w - 2 * z * (w - 1)) ∧
    -(w - 2 * z * (w - 1)) * p 0 + (w - 2 * z) * p 1 ≤ 2 * (w - 2 * z * (w - 1))}
  have hH_conv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    simp only [H, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [hx.1, hy.1]
    · nlinarith [hx.2.1, hy.2.1]
    · nlinarith [hx.2.2.1, hy.2.2.1]
    · nlinarith [hx.2.2.2.1, hy.2.2.2.1]
    · nlinarith [hx.2.2.2.2.1, hy.2.2.2.2.1]
    · nlinarith [hx.2.2.2.2.2.1, hy.2.2.2.2.2.1]
    · nlinarith [hx.2.2.2.2.2.2, hy.2.2.2.2.2.2]
  have hp1_mem : wingControlRight w z ∈ H := by
    let x0 : ℝ := z * (2 / w) + 1
    let y0 : ℝ := z * ((2 - 2 * w) / w) + 1
    have hx0 : w * x0 = 2 * z + w := by dsimp [x0]; field_simp [hw0]
    have hy0 : w * y0 = w + 2 * z - 2 * z * w := by dsimp [y0]; field_simp [hw0]; ring
    simp only [H, mem_ofPred_eq, wingControlRight_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    change -1 ≤ y0 ∧ x0 - y0 ≤ 2 ∧ -x0 - y0 ≤ 2 ∧
      (w - 1) * x0 + y0 ≤ w ∧ -(w - 1) * x0 + y0 ≤ w ∧
      (w - 2 * z * (w - 1)) * x0 + (w - 2 * z) * y0 ≤ 2 * (w - 2 * z * (w - 1)) ∧
      -(w - 2 * z * (w - 1)) * x0 + (w - 2 * z) * y0 ≤ 2 * (w - 2 * z * (w - 1))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine le_of_mul_le_mul_left ?_ hw_pos
      nlinarith [hw.1, hw.2, hz.1, hz.2, hy0]
    · refine le_of_mul_le_mul_left ?_ hw_pos
      nlinarith [hw.1, hw.2, hz.1, hz.2, hx0, hy0]
    · refine le_of_mul_le_mul_left ?_ hw_pos
      nlinarith [hw.1, hw.2, hz.1, hz.2, hx0, hy0]
    · refine le_of_mul_le_mul_left ?_ hw_pos
      have heq : w * ((w - 1) * x0 + y0) = (w - 1) * (w * x0) + w * y0 := by ring
      rw [heq, hx0, hy0]; nlinarith [hw.1, hw.2, hz.1, hz.2]
    · refine le_of_mul_le_mul_left ?_ hw_pos
      have heq : w * (-(w - 1) * x0 + y0) = -(w - 1) * (w * x0) + w * y0 := by ring
      rw [heq, hx0, hy0]; nlinarith [hw.1, hw.2, hz.1, hz.2]
    · refine le_of_mul_le_mul_left ?_ hw_pos
      have heq : w * ((w - 2 * z * (w - 1)) * x0 + (w - 2 * z) * y0) =
          (w - 2 * z * (w - 1)) * (w * x0) + (w - 2 * z) * (w * y0) := by ring
      rw [heq, hx0, hy0]; nlinarith [hw.1, hw.2, hz.1, hz.2]
    · refine le_of_mul_le_mul_left ?_ hw_pos
      have heq : w * (-(w - 2 * z * (w - 1)) * x0 + (w - 2 * z) * y0) =
          -(w - 2 * z * (w - 1)) * (w * x0) + (w - 2 * z) * (w * y0) := by ring
      rw [heq, hx0, hy0]; nlinarith [hw.1, hw.2, hz.1, hz.2]
  have hp2_mem : wingControlLeft w z ∈ H := by
    have h1 := hp1_mem
    simp only [H, mem_ofPred_eq, wingControlRight_def, wingControlLeft_def, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 ⊢
    exact ⟨h1.1, by linarith [h1.2.2.1], by linarith [h1.2.1],
      by linarith [h1.2.2.2.2.1], by linarith [h1.2.2.2.1],
      by linarith [h1.2.2.2.2.2.2], by linarith [h1.2.2.2.2.2.1]⟩
  have hhex_mem : ∀ k : Fin 6, canonicalHexagonVertices k ∈ H := by
    intro k
    simp only [H, mem_ofPred_eq]
    fin_cases k <;>
      (dsimp [canonicalHexagonVertices_def];
       refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [hw.1, hw.2, hz.1, hz.2])
  apply Subset.antisymm
  · rintro p (((hpHex | hpTop) | hpR) | hpL)
    · refine convexHull_min ?_ hH_conv hpHex
      rintro _ ⟨k, rfl⟩
      exact hhex_mem k
    · refine convexHull_min ?_ hH_conv hpTop
      rintro _ (rfl | rfl | rfl)
      · exact hhex_mem 0
      · simp only [H, mem_ofPred_eq, apexPoint_def, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [hw.1, hw.2, hz.1, hz.2]
      · exact hhex_mem 1
    · refine convexHull_min ?_ hH_conv hpR
      rintro _ (rfl | rfl | rfl)
      · exact hhex_mem 0
      · exact hhex_mem 5
      · exact hp1_mem
    · refine convexHull_min ?_ hH_conv hpL
      rintro _ (rfl | rfl | rfl)
      · exact hhex_mem 1
      · exact hhex_mem 2
      · exact hp2_mem
  · intro p hp
    simp only [mem_ofPred_eq] at hp
    by_cases hy1 : p 1 ≤ 1
    · by_cases hxyR : p 0 + p 1 ≤ 2
      · by_cases hxyL : -p 0 + p 1 ≤ 2
        · left; left; left
          rw [mem_canonicalHexagon_iff, abs_le, abs_le, abs_le]
          exact ⟨⟨hp.1, hy1⟩, ⟨by linarith [hp.2.2.1], hxyR⟩,
            ⟨by linarith [hxyL], hp.2.1⟩⟩
        · push Not at hxyL
          right
          have hrefl_mem : horizReflect p ∈ H := by
            simp only [H, mem_ofPred_eq, horizReflect_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            exact ⟨hp.1, by linarith [hp.2.2.1], by linarith [hp.2.1],
              by linarith [hp.2.2.2.2.1], by linarith [hp.2.2.2.1],
              by linarith [hp.2.2.2.2.2.2], by linarith [hp.2.2.2.2.2.1]⟩
          have hw_lt2 : w < 2 := by
            by_contra hge
            have hw2 : w = 2 := le_antisymm hw.2 (not_lt.mp hge)
            rw [hw2] at hp; linarith [hp.2.2.2.2.1]
          have hz_pos : 0 < z := by
            by_contra hle
            have hz0 : z = 0 := le_antisymm (not_lt.mp hle) hz.1
            rw [hz0] at hp; nlinarith [hp.2.2.2.2.2.2, hw_pos]
          have hden_pos : 0 < 2 * z * (2 - w) := by nlinarith [sub_pos.mpr hw_lt2]
          let q := horizReflect p
          have hq : q ∈ H := hrefl_mem
          have hq_xy : 2 < q 0 + q 1 := by
            simp only [q, horizReflect_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
            linarith [hxyL]
          let a : ℝ := (2 * (w - 2 * z * (w - 1)) - (w - 2 * z * (w - 1)) * q 0 -
            (w - 2 * z) * q 1) / (2 * z * (2 - w))
          let b : ℝ := (w - (w - 1) * q 0 - q 1) / (2 - w)
          let c : ℝ := w * (q 0 + q 1 - 2) / (2 * z * (2 - w))
          have hq_eq : q = a • canonicalHexagonVertices 0 + b • canonicalHexagonVertices 5 +
              c • wingControlRight w z := by
            ext j; fin_cases j <;>
              (simp [a, b, c, canonicalHexagonVertices_def, wingControlRight_def];
               field_simp [hw0, hden_pos.ne']; ring)
          have hq_wr : q ∈ wingTriangleRight w z := by
            rw [hq_eq]
            exact mem_convex_of_three_pts_cb (convex_convexHull ℝ _)
              (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
              (subset_convexHull ℝ _ (by simp))
              (div_nonneg (by linarith [hq.2.2.2.2.2.1]) hden_pos.le)
              (div_nonneg (by linarith [hq.2.2.2.1]) (sub_nonneg.mpr hw_lt2.le))
              (div_nonneg (mul_nonneg hw_pos.le (by linarith)) hden_pos.le)
              (by dsimp [a, b, c]; field_simp [hden_pos.ne']; ring)
          rw [wingTriangleLeft_eq_image]
          refine ⟨q, hq_wr, ?_⟩
          ext j; fin_cases j <;> simp [q, horizReflect_apply]
      · push Not at hxyR
        left; right
        have hw_lt2 : w < 2 := by
          by_contra hge
          have hw2 : w = 2 := le_antisymm hw.2 (not_lt.mp hge)
          rw [hw2] at hp; linarith [hp.2.2.2.1]
        have hz_pos : 0 < z := by
          by_contra hle
          have hz0 : z = 0 := le_antisymm (not_lt.mp hle) hz.1
          rw [hz0] at hp; nlinarith [hp.2.2.2.2.2.1, hw_pos]
        have hden_pos : 0 < 2 * z * (2 - w) := by nlinarith [sub_pos.mpr hw_lt2]
        let a : ℝ := (2 * (w - 2 * z * (w - 1)) - (w - 2 * z * (w - 1)) * p 0 -
          (w - 2 * z) * p 1) / (2 * z * (2 - w))
        let b : ℝ := (w - (w - 1) * p 0 - p 1) / (2 - w)
        let c : ℝ := w * (p 0 + p 1 - 2) / (2 * z * (2 - w))
        have hp_eq : p = a • canonicalHexagonVertices 0 + b • canonicalHexagonVertices 5 +
            c • wingControlRight w z := by
          ext j; fin_cases j <;>
            (simp [a, b, c, canonicalHexagonVertices_def, wingControlRight_def];
             field_simp [hw0, hden_pos.ne']; ring)
        rw [hp_eq]
        exact mem_convex_of_three_pts_cb (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (div_nonneg (by linarith [hp.2.2.2.2.2.1]) hden_pos.le)
          (div_nonneg (by linarith [hp.2.2.2.1]) (sub_nonneg.mpr hw_lt2.le))
          (div_nonneg (mul_nonneg hw_pos.le (by linarith)) hden_pos.le)
          (by dsimp [a, b, c]; field_simp [hden_pos.ne']; ring)
    · push Not at hy1
      left; left; right
      have h4 : (w - 1) * p 0 + p 1 ≤ w := hp.2.2.2.1
      have h5 : -(w - 1) * p 0 + p 1 ≤ w := hp.2.2.2.2.1
      have hw_gt1 : 1 < w := by linarith only [hy1, h4, h5]
      have hw1_pos : 0 < w - 1 := sub_pos.mpr hw_gt1
      let a : ℝ := ((w - 1) - (p 1 - 1) + (w - 1) * p 0) / (2 * (w - 1))
      let b : ℝ := (p 1 - 1) / (w - 1)
      let c : ℝ := ((w - 1) - (p 1 - 1) - (w - 1) * p 0) / (2 * (w - 1))
      have hp_eq : p = a • canonicalHexagonVertices 0 + b • apexPoint w +
          c • canonicalHexagonVertices 1 := by
        ext j; fin_cases j <;>
          (simp [a, b, c, canonicalHexagonVertices_def, apexPoint_def];
            field_simp [hw1_pos.ne']; ring)
      rw [hp_eq]
      exact mem_convex_of_three_pts_cb (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
        (div_nonneg (by linarith only [h5]) (by linarith only [hw1_pos]))
        (div_nonneg (by linarith only [hy1]) hw1_pos.le)
        (div_nonneg (by linarith only [h4]) (by linarith only [hw1_pos]))
        (by dsimp [a, b, c]; field_simp [hw1_pos.ne']; ring)

/-- Convexity of the symmetric heptagon $G(w, z)$ for all $w \in [1, 2]$ and $z \in [0, 1]$. -/
theorem convex_lassakHeptagon {w z : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Convex ℝ (lassakHeptagon w z) := by
  rw [lassakHeptagon_eq_halfspaces hw hz]
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  have hrhs : (a + b) * (2 * (w - 2 * z * (w - 1))) = 2 * (w - 2 * z * (w - 1)) := by
    rw [hab, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [hx.1, hy.1, hab]
  · nlinarith [hx.2.1, hy.2.1, hab]
  · nlinarith [hx.2.2.1, hy.2.2.1, hab]
  · nlinarith [hx.2.2.2.1, hy.2.2.2.1, hab]
  · nlinarith [hx.2.2.2.2.1, hy.2.2.2.2.1, hab]
  · have h1 := mul_le_mul_of_nonneg_left hx.2.2.2.2.2.1 ha
    have h2 := mul_le_mul_of_nonneg_left hy.2.2.2.2.2.1 hb
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hx.2.2.2.2.2.2 ha
    have h2 := mul_le_mul_of_nonneg_left hy.2.2.2.2.2.2 hb
    linarith

private lemma volume_linear_eq_zero (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {p : EuclideanSpace ℝ (Fin 2) | a * p 0 + b * p 1 = c} = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    a • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).toLinearMap +
    b • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap
  have hL : LinearMap.ker L ≠ ⊤ := by
    intro h
    rcases hab with ha | hb
    · have hm : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ LinearMap.ker L :=
        h.symm ▸ Submodule.mem_top
      simp [L, ha] at hm
    · have hm : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ LinearMap.ker L :=
        h.symm ▸ Submodule.mem_top
      simp [L, hb] at hm
  have heq_set : {p : EuclideanSpace ℝ (Fin 2) | a * p 0 + b * p 1 = c} =
      {p : EuclideanSpace ℝ (Fin 2) | L p = c} := by
    ext p; simp [L]
  rw [heq_set]
  by_cases h_ne : ∃ v : EuclideanSpace ℝ (Fin 2), L v = c
  · obtain ⟨v, rfl⟩ := h_ne
    have heq : {p : EuclideanSpace ℝ (Fin 2) | L p = L v} =
        v +ᵥ (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext p
      simp only [mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe,
        LinearMap.mem_ker, map_add, map_neg]
      constructor <;> intro h <;> linarith
    rw [heq, measure_vadd]
    exact Measure.addHaar_submodule volume (LinearMap.ker L) hL
  · push Not at h_ne
    have hemp : {p : EuclideanSpace ℝ (Fin 2) | L p = c} = ∅ := by ext p; simp [h_ne p]
    rw [hemp, measure_empty]

private lemma outerCapRight_moment_le {w z : ℝ} (hw : w ∈ Set.Ioo (1 : ℝ) 2)
    (hz : z ∈ Set.Ioc (0 : ℝ) 1) {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsConvexBody A)
    (hHA : canonicalHexagon ⊆ A) :
    ∫ x in (A ∩ outerCapTriangleRight w z), x 1 ≤
      (2 / 3 : ℝ) * (z * ((2 - 2 * w) / w) + 1) *
        volume.real (A ∩ outerCapTriangleRight w z) := by
  have hw0 : w ≠ 0 := by linarith [hw.1]
  rcases eq_or_lt_of_le hz.2 with rfl | hz_lt1
  · have hsub : A ∩ outerCapTriangleRight w 1 ⊆
        {p : EuclideanSpace ℝ (Fin 2) | 1 * p 0 + (-1) * p 1 = 2} := by
      intro p ⟨_, hp⟩
      have htri : outerCapTriangleRight w 1 ⊆
          {q : EuclideanSpace ℝ (Fin 2) | 1 * q 0 + (-1) * q 1 = 2} := by
        refine convexHull_min ?_ ?_
        · rintro _ (rfl | rfl | rfl)
          · simp [wingControlRight_def]; field_simp [hw0]; ring
          · simp [canonicalHexagonVertices_def]
          · simp [wingTipRight_def]; field_simp [hw0]; ring
        · intro x hx y hy a b ha hb hab
          simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
          linear_combination a * hx + b * hy + 2 * hab
      exact htri hp
    have hvol0 : volume (A ∩ outerCapTriangleRight w 1) = 0 :=
      measure_mono_null hsub (volume_linear_eq_zero 1 (-1) 2 (Or.inl one_ne_zero))
    simp [measureReal_def, hvol0]
  · have heq : (wingControlRight w z 0 - canonicalHexagonVertices 5 0) *
        (wingTipRight w 1 - canonicalHexagonVertices 5 1) -
        (wingTipRight w 0 - canonicalHexagonVertices 5 0) *
        (wingControlRight w z 1 - canonicalHexagonVertices 5 1) =
        -(2 * (1 - z) * (2 - w) / w) := by
      simp [canonicalHexagonVertices_def, wingControlRight_def, wingTipRight_def];
      field_simp [hw0]; ring
    have hdet : (wingControlRight w z 0 - canonicalHexagonVertices 5 0) *
        (wingTipRight w 1 - canonicalHexagonVertices 5 1) -
        (wingTipRight w 0 - canonicalHexagonVertices 5 0) *
        (wingControlRight w z 1 - canonicalHexagonVertices 5 1) < 0 := by
      rw [heq, Left.neg_neg_iff]
      exact div_pos (mul_pos (by linarith) (sub_pos.mpr hw.2)) (by linarith [hw.1])
    have hind := det_triangleRayAffineEquiv (canonicalHexagonVertices 5)
      (wingControlRight w z) (wingTipRight w) hdet.ne
    have hm1_nonneg : 0 ≤ wingTipRight w 1 := by
      simp only [wingTipRight_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact div_nonneg (sub_nonneg.mpr hw.2.le) (by linarith [hw.1])
    have hm1_le_p1 : wingTipRight w 1 ≤ wingControlRight w z 1 := by
      simp only [wingTipRight_def, wingControlRight_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (2 - 2 * w) / w ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hw.1]) (by linarith [hw.1])
      have h2 : 1 * ((2 - 2 * w) / w) ≤ z * ((2 - 2 * w) / w) :=
        mul_le_mul_of_nonpos_right hz.2 h1
      have h3 : (2 - w) / w = 1 * ((2 - 2 * w) / w) + 1 := by field_simp [hw0]; ring
      linarith
    have hp1_nonneg : 0 ≤ wingControlRight w z 1 := hm1_nonneg.trans hm1_le_p1
    have h_hull_eq : convexHull ℝ {canonicalHexagonVertices 5, wingControlRight w z,
        wingTipRight w} = outerCapTriangleRight w z := by
      rw [outerCapTriangleRight_def]
      congr 1
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have ha6_mem : canonicalHexagonVertices 5 ∈ A ∩ outerCapTriangleRight w z :=
      ⟨hHA (subset_convexHull ℝ _ ⟨5, rfl⟩),
       subset_convexHull ℝ _ (Or.inr (Or.inl rfl))⟩
    have h_tri := triangle_subset_secondCoord_le hind
      (by simp [canonicalHexagonVertices_def]) hp1_nonneg hm1_nonneg
      (hA.measurableSet.inter ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet)
      (hA.convex.inter (convex_convexHull ℝ _))
      (Set.inter_subset_right.trans_eq h_hull_eq.symm) ha6_mem
    have h_hull_eq2 : convexHull ℝ {wingControlRight w z, canonicalHexagonVertices 5,
        wingTipRight w} = outerCapTriangleRight w z := rfl
    rw [h_hull_eq2, max_eq_left hm1_le_p1] at h_tri
    simpa [wingControlRight_def] using h_tri

/-! ### Parts 2–7 ($w \in [w_0, 2]$) and Part 8 ($w \in [1, w_0]$) -/

/-- Parts 2–7: for $w \in [w_0, 2]$, every symmetric upper-truncated body $A$ with supporting
apex parameter $w$ satisfies $\mathrm{cen}_y(A) \le 4 / 21$. -/
theorem cenY_le_four_div_21_of_ge_w0 {w : ℝ} (hw : w ∈ Set.Icc lassakW0 2)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsConvexBody A) (hHA : canonicalHexagon ⊆ A)
    (hsub : A ⊆ canonicalHexagon ∪ starTriangle 0 ∪ starTriangle 1 ∪ starTriangle 2)
    (hsym : horizReflect '' A = A)
    (hL : ∀ p ∈ A, (w - 1) * p 0 + p 1 ≤ w ∧ -(w - 1) * p 0 + p 1 ≤ w) :
    cenY A ≤ 4 / 21 := by
  have hw_gt : 1 < w := lt_of_lt_of_le (by linarith [lassakW0_gt]) hw.1
  have hw_icc : w ∈ Set.Icc (1 : ℝ) 2 := ⟨hw_gt.le, hw.2⟩
  have hw_ioc : w ∈ Set.Ioc (1 : ℝ) 2 := ⟨hw_gt, hw.2⟩
  let z : ℝ := lassakZw w
  have hz_mem : z ∈ Set.Icc (5 / 7 : ℝ) 1 :=
    ⟨lassakZw_ge_five_sevenths hw_ioc, (lassakZw_le_one_iff hw_ioc).mpr hw.1⟩
  have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hz_mem.1], hz_mem.2⟩
  have hz_pos : 0 < z := by linarith [hz_mem.1]
  have hG_cpt : IsCompact (lassakHeptagon w z) :=
    ((isConvexBody_canonicalHexagon.1.isCompact.union
      ((Set.toFinite _).isCompact_convexHull ℝ)).union
      ((Set.toFinite _).isCompact_convexHull ℝ)).union
      ((Set.toFinite _).isCompact_convexHull ℝ)
  obtain ⟨_, hcenG⟩ := cenY_lassakHeptagon_eq hw_icc hz01
  have hcenG_le : cenY (lassakHeptagon w z) ≤ 4 / 21 := hcenG ▸ heptagonCenY_lassakZw_le hw
  rcases eq_or_lt_of_le hw.2 with rfl | hw_lt2
  · have hwR : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → wingTriangleRight 2 t ⊆ canonicalHexagon := by
      intro t ht
      refine convexHull_min ?_ isConvexBody_canonicalHexagon.1.convex
      rintro _ (rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ ⟨0, rfl⟩
      · exact subset_convexHull ℝ _ ⟨5, rfl⟩
      · rw [mem_canonicalHexagon_iff, abs_le, abs_le, abs_le]
        simp only [wingControlRight_def, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩,
          ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩,
          ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
    have hwL : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → wingTriangleLeft 2 t ⊆ canonicalHexagon := by
      intro t ht
      rw [wingTriangleLeft_eq_image]
      rintro _ ⟨q, hq, rfl⟩
      have hq' := (mem_canonicalHexagon_iff q).mp (hwR t ht hq)
      rw [mem_canonicalHexagon_iff]
      simp only [horizReflect_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have habs1 : |-(q 0) + q 1| = |q 0 - q 1| := by
        rw [← abs_neg]
        congr 1; ring
      have habs2 : |-(q 0) - q 1| = |q 0 + q 1| := by
        rw [← abs_neg]
        congr 1; ring
      rw [habs1, habs2]
      exact ⟨hq'.1, hq'.2.2, hq'.2.1⟩
    have hP_eq : lassakPentagon 2 = lassakHeptagon 2 z := by
      ext p
      simp only [lassakPentagon_def, lassakHeptagon_def, mem_union]
      constructor
      · rintro (((h | h) | h) | h)
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inl (Or.inl (hwR 1 ⟨zero_le_one, le_rfl⟩ h)))
        · exact Or.inl (Or.inl (Or.inl (hwL 1 ⟨zero_le_one, le_rfl⟩ h)))
      · rintro (((h | h) | h) | h)
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inl (Or.inl (hwR z hz01 h)))
        · exact Or.inl (Or.inl (Or.inl (hwL z hz01 h)))
    have hAG : A ⊆ lassakHeptagon 2 z := hP_eq ▸ subset_lassakPentagon hw_icc hsub hL
    have h_sdiff_y : ∀ p ∈ lassakHeptagon 2 z \ A, cenY (lassakHeptagon 2 z) ≤ p 1 := by
      intro p ⟨hpG, hpA⟩
      have hp_top : p ∈ topCapTriangle 2 := by
        rcases hpG with ((hpHex | hpTop) | hpR) | hpL
        · exact absurd (hHA hpHex) hpA
        · exact hpTop
        · exact absurd (hHA (hwR z hz01 hpR)) hpA
        · exact absurd (hHA (hwL z hz01 hpL)) hpA
      linarith [topCapTriangle_y_ge_one (by norm_num : (1 : ℝ) ≤ 2) p hp_top]
    have h_int := setIntegral_secondCoord_ge_of_const_le
      (hG_cpt.isClosed.measurableSet.diff hA.measurableSet)
      (ne_top_of_le_ne_top hG_cpt.measure_lt_top.ne (measure_mono Set.sdiff_subset))
      (proj1_integrableOn_subset_compact hG_cpt Set.sdiff_subset) h_sdiff_y
    exact (cenY_le_of_sdiff_bound hG_cpt hA hAG h_int).trans hcenG_le
  · have hw0 : w ≠ 0 := by linarith
    have hw_ioo : w ∈ Set.Ioo (1 : ℝ) 2 := ⟨hw_gt, hw_lt2⟩
    have hz_ioc : z ∈ Set.Ioc (0 : ℝ) 1 := ⟨hz_pos, hz_mem.2⟩
    have h_env : (2 / 3 : ℝ) * (z * ((2 - 2 * w) / w) + 1) = heptagonCenY w z := by
      dsimp [z]
      have h1 := two_thirds_p1Y_eq_heptagonCenY hw_ioo
      have h2 : lassakZw w * ((2 - 2 * w) / w) = lassakZw w * (2 - 2 * w) / w := by ring
      rw [h2, h1]
    have hHG : canonicalHexagon ⊆ lassakHeptagon w z := fun p hp ↦ Or.inl (Or.inl (Or.inl hp))
    have hG_sym : horizReflect '' lassakHeptagon w z = lassakHeptagon w z := by
      have hrefl_mem : ∀ p ∈ lassakHeptagon w z, horizReflect p ∈ lassakHeptagon w z := by
        intro p hp
        rw [lassakHeptagon_eq_halfspaces hw_icc hz01] at hp ⊢
        simp only [mem_ofPred_eq, horizReflect_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hp ⊢
        exact ⟨hp.1, by linarith [hp.2.2.1], by linarith [hp.2.1],
          by linarith [hp.2.2.2.2.1], by linarith [hp.2.2.2.1],
          by linarith [hp.2.2.2.2.2.2], by linarith [hp.2.2.2.2.2.1]⟩
      ext p
      refine ⟨fun ⟨q, hq, h⟩ ↦ h ▸ hrefl_mem q hq, fun hp ↦ ⟨horizReflect p, hrefl_mem p hp, ?_⟩⟩
      ext j; fin_cases j <;> simp [horizReflect_apply]
    let A' : Set (EuclideanSpace ℝ (Fin 2)) := A ∩ lassakHeptagon w z
    have hA' : IsConvexBody A' :=
      ⟨hA.convex.inter (convex_lassakHeptagon hw_icc hz01),
       hA.isCompact.inter hG_cpt,
       (isConvexBody_canonicalHexagon.1.nonempty_interior).mono
         (interior_mono (Set.subset_inter hHA hHG))⟩
    have hsymA' : horizReflect '' A' = A' := by
      rw [Set.image_inter horizReflect.injective, hsym, hG_sym]
    have hmu_le_one : heptagonCenY w z ≤ 1 := by
      dsimp [z]
      exact (heptagonCenY_lassakZw_le hw).trans (by norm_num)
    have hA'_sdiff := heptagon_sdiff_moment_ge hw_ioo hz_ioc hA'
      (Set.subset_inter hHA hHG) hsymA' (by rw [h_env]) hmu_le_one
    rw [← hcenG] at hA'_sdiff
    have hcenA'_le : cenY A' ≤ 4 / 21 :=
      (cenY_le_of_sdiff_bound hG_cpt hA' Set.inter_subset_right hA'_sdiff).trans hcenG_le
    let V : Set (EuclideanSpace ℝ (Fin 2)) := A \ A'
    let KR : Set (EuclideanSpace ℝ (Fin 2)) := A ∩ outerCapTriangleRight w z
    let VR : Set (EuclideanSpace ℝ (Fin 2)) := V ∩ outerCapTriangleRight w z
    let VL : Set (EuclideanSpace ℝ (Fin 2)) := V ∩ outerCapTriangleLeft w z
    have hV_eq_diff : V = A \ lassakHeptagon w z := by
      ext p; simp [V, A']
    have hV_union : V = VR ∪ VL := by
      apply Subset.antisymm
      · intro p hp
        have hp' : p ∈ A ∧ p ∉ lassakHeptagon w z := by rwa [hV_eq_diff] at hp
        have hpP : p ∈ lassakHeptagon w 1 := subset_lassakPentagon hw_icc hsub hL hp'.1
        have hz_lt1 : z < 1 := by
          by_contra hge
          have hz1 : z = 1 := le_antisymm hz_mem.2 (not_lt.mp hge)
          exact hp'.2 (hz1 ▸ hpP)
        rcases hpP with ((hpHex | hpTop) | hpR1) | hpL1
        · exact absurd (Or.inl (Or.inl (Or.inl hpHex))) hp'.2
        · exact absurd (Or.inl (Or.inl (Or.inr hpTop))) hp'.2
        · rcases wingRight_one_subset_union hw_icc ⟨hz_pos, hz_lt1⟩ hpR1 with hpRz | hpOR
          · exact absurd (Or.inl (Or.inr hpRz)) hp'.2
          · exact Or.inl ⟨hp, hpOR⟩
        · have hrefl_p : horizReflect p ∈ wingTriangleRight w 1 := by
            rw [wingTriangleLeft_eq_image] at hpL1
            obtain ⟨q, hq, h⟩ := hpL1
            have hpq : horizReflect p = q := by
              rw [← h]; ext j; fin_cases j <;> simp [horizReflect_apply]
            rwa [hpq]
          rcases wingRight_one_subset_union hw_icc ⟨hz_pos, hz_lt1⟩ hrefl_p with hpRz | hpOR
          · exfalso; apply hp'.2; right
            rw [wingTriangleLeft_eq_image]
            refine ⟨horizReflect p, hpRz, ?_⟩
            ext j; fin_cases j <;> simp [horizReflect_apply]
          · right; refine ⟨hp, ?_⟩
            rw [outerCapTriangleLeft_eq_image]
            refine ⟨horizReflect p, hpOR, ?_⟩
            ext j; fin_cases j <;> simp [horizReflect_apply]
      · exact Set.union_subset Set.inter_subset_left Set.inter_subset_left
    have hOR_x : ∀ p ∈ outerCapTriangleRight w z, 1 ≤ p 0 := by
      intro p hp
      have hsub_x : outerCapTriangleRight w z ⊆ {q : EuclideanSpace ℝ (Fin 2) | 1 ≤ q 0} := by
        refine convexHull_min ?_ ?_
        · rintro _ (rfl | rfl | rfl)
          · simp only [mem_ofPred_eq, wingControlRight_def, Matrix.cons_val_zero]
            have : 0 ≤ z * (2 / w) := mul_nonneg hz_pos.le (div_nonneg (by norm_num) (by linarith))
            linarith
          · simp [canonicalHexagonVertices_def]
          · simp only [mem_ofPred_eq, wingTipRight_def, Matrix.cons_val_zero]
            have : 1 ≤ (2 + w) / w := by rw [le_div_iff₀ (by linarith)]; linarith
            linarith
        · intro x hx y hy a b ha hb hab
          simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
          nlinarith
      exact hsub_x hp
    have hOL_x : ∀ p ∈ outerCapTriangleLeft w z, p 0 ≤ -1 := by
      intro p hp
      rw [outerCapTriangleLeft_eq_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      simp only [horizReflect_apply, Matrix.cons_val_zero]
      linarith [hOR_x q hq]
    have hVR_VL_disj : Disjoint VR VL := by
      rw [Set.disjoint_left]
      intro p hpR hpL
      linarith [hOR_x p hpR.2, hOL_x p hpL.2]
    have hKR_sdiff_null : volume (KR \ VR) = 0 := by
      have ha_pos : 0 < w - 2 * z * (w - 1) := by nlinarith [hw_ioo.1, hw_ioo.2, hz_ioc.1, hz_ioc.2]
      have hsub_line : KR \ VR ⊆ {p : EuclideanSpace ℝ (Fin 2) |
          (w - 2 * z * (w - 1)) * p 0 + (w - 2 * z) * p 1 = 2 * (w - 2 * z * (w - 1))} := by
        intro p ⟨hpKR, hp_notVR⟩
        have hpG : p ∈ lassakHeptagon w z := by
          by_contra hp_notG
          exact hp_notVR ⟨⟨hpKR.1, fun hpA' ↦ hp_notG hpA'.2⟩, hpKR.2⟩
        have hle := ((lassakHeptagon_eq_halfspaces hw_icc hz01 ▸ hpG).2.2.2.2.2.1)
        have hge : 2 * (w - 2 * z * (w - 1)) ≤
            (w - 2 * z * (w - 1)) * p 0 + (w - 2 * z) * p 1 := by
          have htri : outerCapTriangleRight w z ⊆ {q : EuclideanSpace ℝ (Fin 2) |
              2 * (w - 2 * z * (w - 1)) ≤
                (w - 2 * z * (w - 1)) * q 0 + (w - 2 * z) * q 1} := by
            refine convexHull_min ?_ ?_
            · rintro _ (rfl | rfl | rfl)
              · simp only [mem_ofPred_eq, wingControlRight_def, Matrix.cons_val_zero,
                  Matrix.cons_val_one]
                apply le_of_eq
                field_simp [hw0]; ring
              · have hv5 : canonicalHexagonVertices 5 = !₂[(2 : ℝ), 0] := rfl
                rw [hv5]
                simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
                linarith
              · simp only [mem_ofPred_eq, wingTipRight_def, Matrix.cons_val_zero,
                  Matrix.cons_val_one]
                refine le_of_mul_le_mul_left ?_ (by linarith : 0 < w)
                have heq1 : ((w - 2 * z * (w - 1)) * ((2 + w) / w) +
                    (w - 2 * z) * ((2 - w) / w)) * w =
                    w * (2 * (w - 2 * z * (w - 1))) + 2 * w * (2 - w) * (1 - z) := by
                  field_simp [hw0]; ring
                have heq2 : w * ((w - 2 * z * (w - 1)) * ((2 + w) / w) +
                    (w - 2 * z) * ((2 - w) / w)) =
                    w * (2 * (w - 2 * z * (w - 1))) + 2 * w * (2 - w) * (1 - z) := by
                  linarith [heq1, show w * ((w - 2 * z * (w - 1)) * ((2 + w) / w) +
                    (w - 2 * z) * ((2 - w) / w)) = ((w - 2 * z * (w - 1)) * ((2 + w) / w) +
                    (w - 2 * z) * ((2 - w) / w)) * w by ring]
                rw [heq2]
                have hpos3 : 0 ≤ 2 * w * (2 - w) * (1 - z) :=
                  mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hw_ioo.2.le))
                    (sub_nonneg.mpr hz_ioc.2)
                linarith
            · intro x hx y hy a b ha hb hab
              simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
              nlinarith
          exact htri hpKR.2
        exact le_antisymm hle hge
      exact measure_mono_null hsub_line
        (volume_linear_eq_zero _ _ _ (Or.inl ha_pos.ne'))
    have hVR_sub_KR : VR ⊆ KR := Set.inter_subset_inter_left _ Set.sdiff_subset
    have hVR_vol : volume.real VR = volume.real KR := by
      rw [measureReal_def, measureReal_def, ← Set.sdiff_sdiff_cancel_left hVR_sub_KR,
        measure_sdiff_null hKR_sdiff_null]
    have hVR_int_eq : ∫ x in VR, x 1 = ∫ x in KR, x 1 := by
      refine setIntegral_congr_set ?_
      rw [ae_eq_set]
      exact ⟨measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ False.elim (hp2 (hVR_sub_KR hp1))) measure_empty,
        hKR_sdiff_null⟩
    have hVR_bound : ∫ x in VR, x 1 ≤ (4 / 21) * volume.real VR := by
      rw [hVR_int_eq, hVR_vol]
      have h1 := outerCapRight_moment_le hw_ioo hz_ioc hA hHA
      rw [h_env] at h1
      exact h1.trans
        (mul_le_mul_of_nonneg_right (heptagonCenY_lassakZw_le hw) ENNReal.toReal_nonneg)
    have hVL_eq_img : VL = horizReflect '' VR := by
      have hV_sym : horizReflect '' V = V := by
        rw [hV_eq_diff, Set.image_sdiff horizReflect.injective, hsym, hG_sym]
      calc VL = (horizReflect '' V) ∩ outerCapTriangleLeft w z := by rw [hV_sym]
        _ = (horizReflect '' V) ∩ (horizReflect '' outerCapTriangleRight w z) := by
            rw [outerCapTriangleLeft_eq_image]
        _ = horizReflect '' VR := (Set.image_inter horizReflect.injective).symm
    let e := horizReflect.toHomeomorph.toMeasurableEquiv
    have hVL_pre : horizReflect '' VR = e.symm ⁻¹' VR := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      have hsym_eq : e.symm x = horizReflect x := by ext j; fin_cases j <;> rfl
      rw [hsym_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩
        convert hy using 1
        ext j; fin_cases j <;> simp [horizReflect_apply]
      · intro hx
        exact ⟨horizReflect x, hx, by ext j; fin_cases j <;> simp [horizReflect_apply]⟩
    have hVL_vol : volume.real VL = volume.real VR := by
      have hmp_e : MeasurePreserving e volume volume := horizReflect.measurePreserving
      rw [hVL_eq_img, hVL_pre, measureReal_def, measureReal_def,
        hmp_e.symm.measure_preimage_equiv]
    have hVL_int_eq : ∫ x in VL, x 1 = ∫ x in VR, x 1 := by
      have hmp := horizReflect.measurePreserving
      have hemb := horizReflect.toHomeomorph.measurableEmbedding
      have hint := hmp.setIntegral_preimage_emb hemb (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) VR
      have hpre2 : (horizReflect : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ⁻¹' VR =
          VL := by
        rw [hVL_eq_img]
        ext x
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · intro hx
          exact ⟨horizReflect x, hx, by ext j; fin_cases j <;> simp [horizReflect_apply]⟩
        · rintro ⟨y, hy, h⟩
          convert hy using 1
          have h' := congr_arg horizReflect h
          ext j; fin_cases j <;> simp [horizReflect_apply] at h' ⊢ <;> linarith
      rw [hpre2] at hint
      simpa [horizReflect_apply] using hint
    have hVL_bound : ∫ x in VL, x 1 ≤ (4 / 21) * volume.real VL := by
      rw [hVL_int_eq, hVL_vol]; exact hVR_bound
    have hVL_meas : MeasurableSet VL :=
      (hA.measurableSet.diff hA'.measurableSet).inter
        ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet
    have hVR_fin : volume VR ≠ ⊤ :=
      ne_top_of_le_ne_top hA.isCompact.measure_lt_top.ne
        (measure_mono (Set.inter_subset_left.trans Set.sdiff_subset))
    have hVL_fin : volume VL ≠ ⊤ :=
      ne_top_of_le_ne_top hA.isCompact.measure_lt_top.ne
        (measure_mono (Set.inter_subset_left.trans Set.sdiff_subset))
    have hV_bound : ∫ x in V, x 1 ≤ (4 / 21) * volume.real V := by
      rw [hV_union, setIntegral_union hVR_VL_disj hVL_meas
          (proj1_integrableOn_subset_compact hA.isCompact
            (Set.inter_subset_left.trans Set.sdiff_subset))
          (proj1_integrableOn_subset_compact hA.isCompact
            (Set.inter_subset_left.trans Set.sdiff_subset)),
        measureReal_union hVR_VL_disj hVL_meas hVR_fin hVL_fin, mul_add]
      linarith
    have hA_eq_union : (⋃ i ∈ (Finset.univ : Finset (Fin 2)), (![A', V] i)) = A := by
      ext p
      simp only [Finset.mem_univ, Set.mem_iUnion, exists_prop, true_and, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hV_eq_diff]
      exact Set.ext_iff.mp (Set.inter_union_sdiff A (lassakHeptagon w z)) p
    have h_volA : 0 < volume.real A :=
      ENNReal.toReal_pos
        ((isOpen_interior.measure_pos volume hA.nonempty_interior).trans_le
          (measure_mono interior_subset)).ne'
        hA.isCompact.measure_lt_top.ne
    have h_volA' : 0 < volume.real A' :=
      ENNReal.toReal_pos
        ((isOpen_interior.measure_pos volume hA'.nonempty_interior).trans_le
          (measure_mono interior_subset)).ne'
        hA'.isCompact.measure_lt_top.ne
    have hintA' : ∫ x in A', x 1 ≤ (4 / 21) * volume.real A' := by
      have h1 : (volume.real A')⁻¹ * (∫ x in A', x) 1 ≤ 4 / 21 := by
        simpa [cenY_def, centroid_def, PiLp.smul_apply, smul_eq_mul] using hcenA'_le
      have hcomm : (∫ x in A', x) 1 = ∫ x in A', x 1 :=
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).integral_comp_comm
          (continuous_id.continuousOn.integrableOn_compact hA'.isCompact)).symm
      rw [hcomm, inv_mul_le_iff₀ h_volA', mul_comm] at h1
      exact h1
    have h_final := linearMap_centroid_biUnion_le (Finset.univ : Finset (Fin 2)) (B := ![A', V])
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap (4 / 21 : ℝ)
      (fun i _ ↦ by
        fin_cases i
        · exact hA'.measurableSet.nullMeasurableSet
        · exact (hA.measurableSet.diff hA'.measurableSet).nullMeasurableSet)
      (fun i _ ↦ by
        fin_cases i
        · exact hA'.isCompact.measure_lt_top.ne
        · exact ne_top_of_le_ne_top hA.isCompact.measure_lt_top.ne (measure_mono Set.sdiff_subset))
      (fun i _ j _ hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ False.elim (hp2.2 hp1)) measure_empty
        · exact measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ False.elim (hp1.2 hp2)) measure_empty
        · exact absurd rfl hij)
      (fun i _ ↦ by
        fin_cases i
        · exact continuous_id.continuousOn.integrableOn_compact hA'.isCompact
        · exact (continuous_id.continuousOn.integrableOn_compact hA.isCompact).mono_set
            Set.sdiff_subset)
      (hA_eq_union ▸ h_volA)
      (fun i _ ↦ by
        fin_cases i
        · simpa using hintA'
        · simpa using hV_bound)
    rw [hA_eq_union] at h_final
    simpa [cenY_def] using h_final

/-- Part 8: for $w \in [1, w_0]$, every symmetric upper-truncated body $A$ with supporting
apex parameter $w$ satisfies $\mathrm{cen}_y(A) \le 4 / 21$. -/
theorem cenY_le_four_div_21_of_le_w0 {w : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) lassakW0)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsConvexBody A) (hHA : canonicalHexagon ⊆ A)
    (hsub : A ⊆ canonicalHexagon ∪ starTriangle 0 ∪ starTriangle 1 ∪ starTriangle 2)
    (hsym : horizReflect '' A = A)
    (hL : ∀ p ∈ A, (w - 1) * p 0 + p 1 ≤ w ∧ -(w - 1) * p 0 + p 1 ≤ w) :
    cenY A ≤ 4 / 21 := by
  have hw_le2 : w ≤ 2 := hw.2.trans (by linarith [lassakW0_lt])
  have hw_icc : w ∈ Set.Icc (1 : ℝ) 2 := ⟨hw.1, hw_le2⟩
  rcases eq_or_lt_of_le hw.1 with rfl | hw_gt1
  · have hAP : A ⊆ lassakPentagon 1 := subset_lassakPentagon hw_icc hsub hL
    have hP_vol : volume.real (lassakPentagon 1) = 8 := by
      have h1 := (cenY_lassakHeptagon_eq hw_icc ⟨zero_le_one, le_rfl⟩).1
      rw [lassakPentagon_def, h1, heptagonDelta_def]
      field_simp; ring
    have hP_cpt : IsCompact (lassakPentagon 1) :=
      ((isConvexBody_canonicalHexagon.1.isCompact.union
        ((Set.toFinite _).isCompact_convexHull ℝ)).union
        ((Set.toFinite _).isCompact_convexHull ℝ)).union
        ((Set.toFinite _).isCompact_convexHull ℝ)
    have hAP_sdiff_sub : A \ canonicalHexagon ⊆
        (A ∩ starTriangle 0) ∪ (A ∩ starTriangle 2) := by
      intro p ⟨hpA, hpNotH⟩
      rcases hsub hpA with ((hpH | hp0) | hp1) | hp2
      · exact absurd hpH hpNotH
      · exact Or.inl ⟨hpA, hp0⟩
      · exfalso; apply hpNotH
        have hp1' := mem_starTriangle_coord_bounds hp1
        simp only [Fin.reduceEq, false_and, true_and, or_false, false_or] at hp1'
        rw [mem_canonicalHexagon_iff, abs_le, abs_le, abs_le]
        exact ⟨⟨by linarith [hp1'.1], by linarith [(hL p hpA).2]⟩,
          ⟨by linarith [hp1'.2.2], by linarith [hp1'.2.1]⟩,
          ⟨by linarith [hp1'.2.1], by linarith [hp1'.2.2]⟩⟩
      · exact Or.inr ⟨hpA, hp2⟩
    have h_sdiff_ae : A \ canonicalHexagon =ᵐ[volume]
        (A ∩ starTriangle 0) ∪ (A ∩ starTriangle 2) := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ False.elim (hp2 (hAP_sdiff_sub hp1)))
        measure_empty, ?_⟩
      have hsub_lines : ((A ∩ starTriangle 0) ∪ (A ∩ starTriangle 2)) \ (A \ canonicalHexagon) ⊆
          {p : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) * p 0 + 1 * p 1 = 2} ∪
            {p : EuclideanSpace ℝ (Fin 2) | (-1 : ℝ) * p 0 + 1 * p 1 = 2} := by
        rintro p ⟨⟨hpA, hp0⟩ | ⟨hpA, hp2⟩, hpNotDiff⟩
        · have hpH : p ∈ canonicalHexagon := by
            by_contra hpNotH; exact hpNotDiff ⟨hpA, hpNotH⟩
          have hpH' := (mem_canonicalHexagon_iff p).mp hpH
          have hp0' := mem_starTriangle_coord_bounds hp0
          simp only [Fin.reduceEq, false_and, true_and, or_false] at hp0'
          have hxy : p 0 + p 1 ≤ 2 := (abs_le.mp hpH'.2.1).2
          left; simp only [mem_ofPred_eq]; linarith [hp0'.1]
        · have hpH : p ∈ canonicalHexagon := by
            by_contra hpNotH; exact hpNotDiff ⟨hpA, hpNotH⟩
          have hpH' := (mem_canonicalHexagon_iff p).mp hpH
          have hp2' := mem_starTriangle_coord_bounds hp2
          simp only [Fin.reduceEq, false_and, true_and, or_false, false_or] at hp2'
          have hxy : -p 0 + p 1 ≤ 2 := by
            have := (abs_le.mp hpH'.2.2).1
            linarith
          right; simp only [mem_ofPred_eq]; linarith [hp2'.1]
      exact measure_mono_null hsub_lines
        (measure_union_null (volume_linear_eq_zero 1 1 2 (Or.inl one_ne_zero))
          (volume_linear_eq_zero (-1) 1 2 (Or.inr one_ne_zero)))
    have h_star0_moment : ∫ x in (A ∩ starTriangle 0), x 1 ≤
        (2 / 3 : ℝ) * volume.real (A ∩ starTriangle 0) := by
      have hind := det_triangleRayAffineEquiv (canonicalHexagonVertices 5)
        (canonicalHexagonVertices 0) (outerStarVertices 0) (by
          simp [canonicalHexagonVertices_def, outerStarVertices_def]; norm_num)
      have h_hull_eq : convexHull ℝ {canonicalHexagonVertices 5, canonicalHexagonVertices 0,
          outerStarVertices 0} = starTriangle 0 := by
        rw [starTriangle_def]
        congr 1
        ext x
        simp only [Fin.zero_add, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      have ha6_mem : canonicalHexagonVertices 5 ∈ A ∩ starTriangle 0 :=
        ⟨hHA (subset_convexHull ℝ _ ⟨5, rfl⟩), subset_convexHull ℝ _ (by simp)⟩
      have h_tri := triangle_subset_secondCoord_le hind
        (by simp [canonicalHexagonVertices_def])
        (by simp [canonicalHexagonVertices_def])
        (by simp [outerStarVertices_def])
        (hA.measurableSet.inter ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet)
        (hA.convex.inter (convex_convexHull ℝ _))
        (Set.inter_subset_right.trans_eq h_hull_eq.symm) ha6_mem
      have hmax : max (canonicalHexagonVertices 0 1) (outerStarVertices 0 1) = 1 := by
        simp [canonicalHexagonVertices_def, outerStarVertices_def]
      rwa [hmax, mul_one] at h_tri
    have h_star2_moment : ∫ x in (A ∩ starTriangle 2), x 1 ≤
        (2 / 3 : ℝ) * volume.real (A ∩ starTriangle 2) := by
      have hind := det_triangleRayAffineEquiv (canonicalHexagonVertices 2)
        (canonicalHexagonVertices 1) (outerStarVertices 2) (by
          simp [canonicalHexagonVertices_def, outerStarVertices_def]; norm_num)
      have h_hull_eq : convexHull ℝ {canonicalHexagonVertices 2, canonicalHexagonVertices 1,
          outerStarVertices 2} = starTriangle 2 := by
        rw [starTriangle_def]
        congr 1
        ext x
        have h25 : (2 : Fin 6) + 5 = 1 := by decide
        simp only [h25, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      have ha3_mem : canonicalHexagonVertices 2 ∈ A ∩ starTriangle 2 :=
        ⟨hHA (subset_convexHull ℝ _ ⟨2, rfl⟩), subset_convexHull ℝ _ (by simp)⟩
      have h_tri := triangle_subset_secondCoord_le hind
        (by simp [canonicalHexagonVertices_def])
        (by simp [canonicalHexagonVertices_def])
        (by simp [outerStarVertices_def])
        (hA.measurableSet.inter ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet)
        (hA.convex.inter (convex_convexHull ℝ _))
        (Set.inter_subset_right.trans_eq h_hull_eq.symm) ha3_mem
      have hmax : max (canonicalHexagonVertices 1 1) (outerStarVertices 2 1) = 1 := by
        simp [canonicalHexagonVertices_def, outerStarVertices_def]
      rwa [hmax, mul_one] at h_tri
    have h_disj02 : Disjoint (A ∩ starTriangle 0) (A ∩ starTriangle 2) := by
      rw [Set.disjoint_left]
      intro p hp0 hp2
      have h1 := mem_starTriangle_coord_bounds hp0.2
      have h2 := mem_starTriangle_coord_bounds hp2.2
      simp only [Fin.reduceEq, false_and, true_and, or_false, false_or] at h1 h2
      linarith [h1.1, h2.1]
    have h_meas2 : MeasurableSet (A ∩ starTriangle 2) :=
      hA.measurableSet.inter ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet
    have h_fin0 : volume (A ∩ starTriangle 0) ≠ ⊤ :=
      ne_top_of_le_ne_top hA.isCompact.measure_lt_top.ne (measure_mono Set.inter_subset_left)
    have h_fin2 : volume (A ∩ starTriangle 2) ≠ ⊤ :=
      ne_top_of_le_ne_top hA.isCompact.measure_lt_top.ne (measure_mono Set.inter_subset_left)
    have h_sdiff_int_le : ∫ x in (A \ canonicalHexagon), x 1 ≤
        (2 / 3 : ℝ) * volume.real (A \ canonicalHexagon) := by
      rw [setIntegral_congr_set h_sdiff_ae, measureReal_def, measure_congr h_sdiff_ae,
        ← measureReal_def, setIntegral_union h_disj02 h_meas2
          (proj1_integrableOn_subset_compact hA.isCompact Set.inter_subset_left)
          (proj1_integrableOn_subset_compact hA.isCompact Set.inter_subset_left),
        measureReal_union h_disj02 h_meas2 h_fin0 h_fin2, mul_add]
      linarith
    have h_sdiff_sub_P : A \ canonicalHexagon ⊆ lassakPentagon 1 \ canonicalHexagon :=
      Set.sdiff_subset_sdiff_left hAP
    have h_sdiff_vol_le : volume.real (A \ canonicalHexagon) ≤ 2 := by
      have hP_sdiff_vol : volume.real (lassakPentagon 1 \ canonicalHexagon) = 2 := by
        rw [measureReal_def, measure_sdiff (hHA.trans hAP)
          isConvexBody_canonicalHexagon.1.measurableSet.nullMeasurableSet
          isConvexBody_canonicalHexagon.1.isCompact.measure_lt_top.ne,
          ENNReal.toReal_sub_of_le (measure_mono (hHA.trans hAP)) hP_cpt.measure_lt_top.ne,
          ← measureReal_def, ← measureReal_def, hP_vol, volumeReal_canonicalHexagon]
        norm_num
      rw [← hP_sdiff_vol, measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top hP_cpt.measure_lt_top.ne
        (measure_mono Set.sdiff_subset)) (measure_mono h_sdiff_sub_P)
    have h_int_H0 : ∫ x in canonicalHexagon, x 1 = 0 := by
      have h0 : cenY canonicalHexagon = 0 := isConvexBody_canonicalHexagon.2
      have h1 : (volume.real canonicalHexagon)⁻¹ * (∫ x in canonicalHexagon, x) 1 = 0 := by
        simpa [cenY_def, centroid_def, PiLp.smul_apply, smul_eq_mul] using h0
      have hcomm : (∫ x in canonicalHexagon, x) 1 = ∫ x in canonicalHexagon, x 1 :=
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).integral_comp_comm
          (continuous_id.continuousOn.integrableOn_compact
            isConvexBody_canonicalHexagon.1.isCompact)).symm
      rw [hcomm, mul_eq_zero, inv_eq_zero, volumeReal_canonicalHexagon] at h1
      exact h1.resolve_left (by norm_num)
    have h_meas_sdiff : MeasurableSet (A \ canonicalHexagon) :=
      hA.measurableSet.diff isConvexBody_canonicalHexagon.1.measurableSet
    have h_fin_sdiff : volume (A \ canonicalHexagon) ≠ ⊤ :=
      ne_top_of_le_ne_top hA.isCompact.measure_lt_top.ne (measure_mono Set.sdiff_subset)
    have hA_union_H : canonicalHexagon ∪ (A \ canonicalHexagon) = A :=
      Set.union_sdiff_cancel hHA
    have h_volA_eq : volume.real A = 6 + volume.real (A \ canonicalHexagon) := by
      rw [← hA_union_H, measureReal_union disjoint_sdiff_self_right h_meas_sdiff
        isConvexBody_canonicalHexagon.1.isCompact.measure_lt_top.ne h_fin_sdiff,
        volumeReal_canonicalHexagon, hA_union_H]
    have h_intA_eq : ∫ x in A, x 1 = ∫ x in (A \ canonicalHexagon), x 1 := by
      rw [← hA_union_H, setIntegral_union disjoint_sdiff_self_right h_meas_sdiff
        (proj1_integrableOn_subset_compact isConvexBody_canonicalHexagon.1.isCompact Subset.rfl)
        (proj1_integrableOn_subset_compact hA.isCompact Set.sdiff_subset),
        h_int_H0, zero_add, hA_union_H]
    have h_volA_pos : 0 < volume.real A := by
      have : 0 ≤ volume.real (A \ canonicalHexagon) := ENNReal.toReal_nonneg
      linarith
    have hcommA : (∫ x in A, x) 1 = ∫ x in A, x 1 :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).integral_comp_comm
        (continuous_id.continuousOn.integrableOn_compact hA.isCompact)).symm
    have h_le_sixth : cenY A ≤ 1 / 6 := by
      rw [cenY_def, centroid_def, PiLp.smul_apply, smul_eq_mul, hcommA, h_intA_eq,
        inv_mul_le_iff₀ h_volA_pos, h_volA_eq]
      have : 0 ≤ volume.real (A \ canonicalHexagon) := ENNReal.toReal_nonneg
      linarith
    exact h_le_sixth.trans (by norm_num)
  · have hw_ioo : w ∈ Set.Ioo (1 : ℝ) 2 := ⟨hw_gt1, lt_of_le_of_lt hw.2 (by linarith [lassakW0_lt])⟩
    have hAP : A ⊆ lassakHeptagon w 1 := subset_lassakPentagon hw_icc hsub hL
    have hP_cpt : IsCompact (lassakHeptagon w 1) :=
      ((isConvexBody_canonicalHexagon.1.isCompact.union
        ((Set.toFinite _).isCompact_convexHull ℝ)).union
        ((Set.toFinite _).isCompact_convexHull ℝ)).union
        ((Set.toFinite _).isCompact_convexHull ℝ)
    obtain ⟨_, hcenP⟩ := cenY_lassakHeptagon_eq hw_icc ⟨zero_le_one, le_rfl⟩
    have hcenP_le : cenY (lassakHeptagon w 1) ≤ 4 / 21 :=
      hcenP ▸ heptagonCenY_one_le hw_icc
    have hmu : (2 / 3 : ℝ) * (1 * ((2 - 2 * w) / w) + 1) ≥ heptagonCenY w 1 := by
      have heq : (2 / 3 : ℝ) * (1 * ((2 - 2 * w) / w) + 1) = (2 / 3 : ℝ) * ((2 - w) / w) := by
        have hw0 : w ≠ 0 := by linarith
        field_simp [hw0]; ring
      rw [ge_iff_le, heq]
      exact heptagonCenY_one_le_two_thirds_m1 hw
    have h_sdiff := heptagon_sdiff_moment_ge hw_ioo ⟨zero_lt_one, le_rfl⟩ hA hHA hsym hmu
      ((heptagonCenY_one_le hw_icc).trans (by norm_num))
    rw [← hcenP] at h_sdiff
    exact (cenY_le_of_sdiff_bound hP_cpt hA hAP h_sdiff).trans hcenP_le

end Papers.arxiv_2202_01815
