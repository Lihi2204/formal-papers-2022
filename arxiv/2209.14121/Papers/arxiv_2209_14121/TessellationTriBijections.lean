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

public import Papers.arxiv_2209_14121.TessellationBijections

import Mathlib.MeasureTheory.Measure.Count

/-!
# Deterministic Triangle–Triple Bijection

Under `GoodLineConfig ω`, this module establishes `GoodLineConfig.encard_triangles_with_lexMin_eq`:
triangle cells of `ω` whose `(y, x)`-lexicographic minimum lies in `[0, 1]²` are in bijection with
admissible triples `(L₀, L₁, L₂)` of lines of `ω` such that no other line of `ω` hits any side
of the triangle.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2209_14121

/-! ### Triangle–triple bijection -/

/-- Closed triangle cell formed by `(q₀, q₁, q₂)` with vertices `lineInter q₀ q₁`,
`triVertex₂ q₀ q₁ q₂`, `triVertex₃ q₀ q₁ q₂`. -/
@[expose] def triCell (q₀ q₁ q₂ : ℝ × ℝ) : Set Plane2 :=
  convexHull ℝ ({lineInter q₀ q₁, triVertex₂ q₀ q₁ q₂, triVertex₃ q₀ q₁ q₂} : Set Plane2)

/-- `0/1`-valued indicator for admissible triples `(q₀, q₁, q₂)` whose open triangle boundary
has no further hitting lines in `ω`. -/
@[expose] def admissibleTriIndicator (ω : Measure (ℝ × ℝ)) (q₀ q₁ q₂ : ℝ × ℝ) : ℝ≥0∞ :=
  {q₂' : ℝ × ℝ | admissibleTriTriple q₀ q₁ q₂' ∧
      ω (triangleAllSidesHittingLines (lineInter q₀ q₁) (triVertex₂ q₀ q₁ q₂')
          (triVertex₃ q₀ q₁ q₂') \ {q₀, q₁, q₂'}) = 0}.indicator (1 : ℝ × ℝ → ℝ≥0∞) q₂

lemma admissibleTriIndicator_def (ω : Measure (ℝ × ℝ)) (q₀ q₁ q₂ : ℝ × ℝ) :
    admissibleTriIndicator ω q₀ q₁ q₂ =
      {q₂' : ℝ × ℝ | admissibleTriTriple q₀ q₁ q₂' ∧
          ω (triangleAllSidesHittingLines (lineInter q₀ q₁) (triVertex₂ q₀ q₁ q₂')
              (triVertex₃ q₀ q₁ q₂') \ {q₀, q₁, q₂'}) = 0}.indicator
        (1 : ℝ × ℝ → ℝ≥0∞) q₂ := rfl

private lemma not_mem_segmentHittingLines_of_not_mem {L : PlanarLine} {x u₁ u₂ : Plane2}
    (hu₁_not : u₁ ∉ lineSet L) (hu₂_not : u₂ ∉ lineSet L)
    (hu₁_hp : u₁ ∈ halfPlaneOf L x) (hu₂_hp : u₂ ∈ halfPlaneOf L x) :
    (L.angle, L.dist) ∉ segmentHittingLines u₁ u₂ := by
  intro hhit
  rcases hhit with ⟨_, s, hs, hs_eq⟩
  have heq0 : (1 - s) * (⟪u₁, normalVec L.angle⟫_ℝ - L.dist) +
      s * (⟪u₂, normalVec L.angle⟫_ℝ - L.dist) = 0 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hs_eq
    linarith
  rw [halfPlaneOf_def] at hu₁_hp hu₂_hp
  split_ifs at hu₁_hp hu₂_hp
  · have h1 : ⟪u₁, normalVec L.angle⟫_ℝ - L.dist < 0 :=
      sub_lt_zero.mpr (lt_of_le_of_ne hu₁_hp hu₁_not)
    have h2 : ⟪u₂, normalVec L.angle⟫_ℝ - L.dist < 0 :=
      sub_lt_zero.mpr (lt_of_le_of_ne hu₂_hp hu₂_not)
    have hle1 : (1 - s) * (⟪u₁, normalVec L.angle⟫_ℝ - L.dist) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) h1.le
    have hle2 : s * (⟪u₂, normalVec L.angle⟫_ℝ - L.dist) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs.1 h2.le
    by_cases hs0 : s = 0
    · subst hs0; linarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      nlinarith [mul_pos hs_pos (neg_pos.mpr h2)]
  · have h1 : 0 < ⟪u₁, normalVec L.angle⟫_ℝ - L.dist :=
      sub_pos.mpr (lt_of_le_of_ne hu₁_hp (Ne.symm hu₁_not))
    have h2 : 0 < ⟪u₂, normalVec L.angle⟫_ℝ - L.dist :=
      sub_pos.mpr (lt_of_le_of_ne hu₂_hp (Ne.symm hu₂_not))
    have hge1 : 0 ≤ (1 - s) * (⟪u₁, normalVec L.angle⟫_ℝ - L.dist) :=
      mul_nonneg (sub_nonneg.mpr hs.2) h1.le
    have hge2 : 0 ≤ s * (⟪u₂, normalVec L.angle⟫_ℝ - L.dist) := mul_nonneg hs.1 h2.le
    by_cases hs0 : s = 0
    · subst hs0; linarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      nlinarith [mul_pos hs_pos h2]

private lemma GoodLineConfig.triCell_spec {ω : Measure (ℝ × ℝ)} (_hω : GoodLineConfig ω)
    {L₀ L₁ L₂ : PlanarLine} (hL₀ : L₀ ∈ linesOf ω) (hL₁ : L₁ ∈ linesOf ω) (hL₂ : L₂ ∈ linesOf ω)
    (hadm : admissibleTriTriple (L₀.angle, L₀.dist) (L₁.angle, L₁.dist) (L₂.angle, L₂.dist))
    (hvoid : ∀ L ∈ linesOf ω, L ≠ L₀ → L ≠ L₁ → L ≠ L₂ →
      (L.angle, L.dist) ∉ triangleAllSidesHittingLines
        (lineInter (L₀.angle, L₀.dist) (L₁.angle, L₁.dist))
        (triVertex₂ (L₀.angle, L₀.dist) (L₁.angle, L₁.dist) (L₂.angle, L₂.dist))
        (triVertex₃ (L₀.angle, L₀.dist) (L₁.angle, L₁.dist) (L₂.angle, L₂.dist))) :
    let q₀ := (L₀.angle, L₀.dist)
    let q₁ := (L₁.angle, L₁.dist)
    let q₂ := (L₂.angle, L₂.dist)
    triCell q₀ q₁ q₂ ∈ tessellationCells ω ∧ IsTriangle (triCell q₀ q₁ q₂) ∧
      IsLexMin (triCell q₀ q₁ q₂) (lineInter q₀ q₁) := by
  classical
  intro q₀ q₁ q₂
  set v₁ := lineInter q₀ q₁
  set v₂ := triVertex₂ q₀ q₁ q₂
  set v₃ := triVertex₃ q₀ q₁ q₂
  set Δ := triCell q₀ q₁ q₂
  set z₁ := triSideLen₁ q₀ q₁ q₂
  set z₃ := triSideLen₃ q₀ q₁ q₂
  have hz₁ : 0 < z₁ := hadm.2.2.2.2.2.2
  have hz₃ : 0 < z₃ := triSideLen₃_pos hadm
  have h01 : q₀.1 < q₁.1 := hadm.2.2.2.1
  have h2_not : q₂.1 ∉ Icc q₀.1 q₁.1 := hadm.2.2.2.2.1
  have hϕ₂ := triAngle₂_mem_Ioo hadm.1 hadm.2.1 hadm.2.2.1 h01 h2_not
  have hsin01 : 0 < Real.sin (q₁.1 - q₀.1) := sin_sub_pos_of_Ico hadm.1.1 h01 hadm.2.1.2
  have hsin12 : 0 < Real.sin (q₁.1 - triAngle₂ q₀ q₂) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hϕ₂.2]) (by linarith [hϕ₂.1])
  have hv₂_sub : v₂ - v₁ = z₁ • dirVec q₁.1 := by
    dsimp only [v₂, v₁, z₁]; rw [triVertex₂_def]; abel
  have hv₃_sub : v₃ - v₁ = z₃ • dirVec q₀.1 := by
    dsimp only [v₃, v₁, z₃]; rw [triVertex₃_def]; abel
  have hnc : ¬ Collinear ℝ ({v₁, v₂, v₃} : Set Plane2) :=
    nonCollinear_of_dirVec_basis hz₁ hz₃ hadm.1.1 h01 hadm.2.1.2 hv₂_sub hv₃_sub
  have hv1_0 : ⟪v₁, normalVec q₀.1⟫_ℝ = q₀.2 := inner_lineInter_left hsin01.ne'
  have hv1_1 : ⟪v₁, normalVec q₁.1⟫_ℝ = q₁.2 := inner_lineInter_right hsin01.ne'
  have hv2_12 := triVertex₂_mem_L₁_and_L₂ hadm
  have hv3_02 := triVertex₃_mem_L₀_and_L₂ hadm
  have hv2_1 : ⟪v₂, normalVec q₁.1⟫_ℝ = q₁.2 := hv2_12.1
  have hv3_0 : ⟪v₃, normalVec q₀.1⟫_ℝ = q₀.2 := hv3_02.1
  have hv2_0 : q₀.2 < ⟪v₂, normalVec q₀.1⟫_ℝ := by
    have : v₂ = v₁ + z₁ • dirVec q₁.1 := rfl
    rw [this, inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', hv1_0]
    linarith [mul_pos hz₁ hsin01]
  have hv3_1 : ⟪v₃, normalVec q₁.1⟫_ℝ < q₁.2 := by
    have : v₃ = v₁ + z₃ • dirVec q₀.1 := rfl
    rw [this, inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', hv1_1,
      show q₀.1 - q₁.1 = -(q₁.1 - q₀.1) by ring, Real.sin_neg]
    linarith [mul_pos hz₃ hsin01]
  have hv2_2 : ⟪v₂, normalVec (triAngle₂ q₀ q₂)⟫_ℝ = triDist₂ q₀ q₂ :=
    (mem_lineSet_tri_iff (q₀ := q₀) hadm.2.2.1 v₂).mp hv2_12.2
  have hv3_2 : ⟪v₃, normalVec (triAngle₂ q₀ q₂)⟫_ℝ = triDist₂ q₀ q₂ :=
    (mem_lineSet_tri_iff (q₀ := q₀) hadm.2.2.1 v₃).mp hv3_02.2
  have hv1_2 : ⟪v₁, normalVec (triAngle₂ q₀ q₂)⟫_ℝ < triDist₂ q₀ q₂ := by
    have hmul : z₁ * Real.sin (q₁.1 - triAngle₂ q₀ q₂) =
        triDist₂ q₀ q₂ - ⟪v₁, normalVec (triAngle₂ q₀ q₂)⟫_ℝ := by
      dsimp only [z₁]; rw [triSideLen₁_def]; exact div_mul_cancel₀ _ hsin12.ne'
    linarith [mul_pos hz₁ hsin12]
  let x_mid : Plane2 := (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂ + (1 / 3 : ℝ) • v₃
  have hx_mem_Δ : x_mid ∈ Δ :=
    mem_convexHull_triple_iff.mpr ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num,
      by norm_num, rfl⟩
  have hx0 : q₀.2 < ⟪x_mid, normalVec q₀.1⟫_ℝ := by
    dsimp [x_mid]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hv1_0, hv3_0]
    linarith
  have hx1 : ⟪x_mid, normalVec q₁.1⟫_ℝ < q₁.2 := by
    dsimp [x_mid]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hv1_1, hv2_1]
    linarith
  have hx2 : ⟪x_mid, normalVec (triAngle₂ q₀ q₂)⟫_ℝ < triDist₂ q₀ q₂ := by
    dsimp [x_mid]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hv2_2, hv3_2]
    linarith
  have hx2_not : x_mid ∉ lineSet L₂ := by
    rw [mem_lineSet_tri_iff (q₀ := q₀) hadm.2.2.1]
    exact hx2.ne
  have hx_not : ∀ L ∈ linesOf ω, x_mid ∉ lineSet L := by
    intro L hL hxL
    by_cases h0 : L = L₀
    · subst L; rw [mem_lineSet_iff] at hxL; linarith
    · by_cases h1 : L = L₁
      · subst L; rw [mem_lineSet_iff] at hxL; linarith
      · by_cases h2 : L = L₂
        · subst L; exact hx2_not hxL
        · have hdisj := convexHull_disjoint_lineSet_of_not_mem_allSides (hvoid L hL h0 h1 h2)
          exact Set.disjoint_left.mp hdisj hx_mem_Δ hxL
  have hnv_pi : ∀ θ : ℝ, normalVec (θ - Real.pi) = -normalVec θ := fun θ ↦ by
    ext i; fin_cases i <;> simp [normalVec_def]
  have hΔ_sub : ∀ y ∈ Δ, y ∈ cellAt ω x_mid := by
    intro y hy
    rcases mem_convexHull_triple_iff.mp hy with ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
    refine mem_iInter₂.mpr fun L hL ↦ ?_
    by_cases h0 : L = L₀
    · rw [h0]
      rw [halfPlaneOf_iff_nonneg hx0]
      change q₀.2 ≤ ⟪a • v₁ + b • v₂ + c • v₃, normalVec q₀.1⟫_ℝ
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hv1_0, hv3_0]
      nlinarith [mul_nonneg hb (sub_nonneg.mpr hv2_0.le),
        show (a + b + c) * q₀.2 = q₀.2 by rw [hsum, one_mul]]
    · by_cases h1 : L = L₁
      · rw [h1]
        rw [halfPlaneOf_iff_le hx1]
        change ⟪a • v₁ + b • v₂ + c • v₃, normalVec q₁.1⟫_ℝ ≤ q₁.2
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, hv1_1, hv2_1]
        nlinarith [mul_nonneg hc (sub_nonneg.mpr hv3_1.le),
          show (a + b + c) * q₁.2 = q₁.2 by rw [hsum, one_mul]]
      · by_cases h2 : L = L₂
        · rw [h2]
          rw [halfPlaneOf_def]
          rw [triAngle₂_def, triDist₂_def] at hx2 hv1_2 hv2_2 hv3_2
          split_ifs at hx2 hv1_2 hv2_2 hv3_2 with hlt
          · have hx2' : ⟪x_mid, normalVec L₂.angle⟫_ℝ ≤ L₂.dist := hx2.le
            simp only [hx2', ↓reduceIte]
            change ⟪a • v₁ + b • v₂ + c • v₃, normalVec q₂.1⟫_ℝ ≤ q₂.2
            rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
              real_inner_smul_left, hv2_2, hv3_2]
            nlinarith [mul_nonneg ha (sub_nonneg.mpr hv1_2.le),
              show (a + b + c) * q₂.2 = q₂.2 by rw [hsum, one_mul]]
          · have hx2' : L₂.dist < ⟪x_mid, normalVec L₂.angle⟫_ℝ := by
              rw [hnv_pi, inner_neg_right] at hx2
              linarith
            simp only [not_le_of_gt hx2', ↓reduceIte]
            change q₂.2 ≤ ⟪a • v₁ + b • v₂ + c • v₃, normalVec q₂.1⟫_ℝ
            rw [hnv_pi, inner_neg_right] at hv1_2 hv2_2 hv3_2
            have hv1_ge : q₂.2 ≤ ⟪v₁, normalVec q₂.1⟫_ℝ := by linarith
            rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
              real_inner_smul_left]
            nlinarith [mul_nonneg ha (sub_nonneg.mpr hv1_ge),
              show (a + b + c) * q₂.2 = q₂.2 by rw [hsum, one_mul], hv2_2, hv3_2]
        · have hdisj := convexHull_disjoint_lineSet_of_not_mem_allSides (hvoid L hL h0 h1 h2)
          have hmem : a • v₁ + b • v₂ + c • v₃ ∈ Δ :=
            mem_convexHull_triple_iff.mpr ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
          have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
              ((1 - t) • x_mid + t • (a • v₁ + b • v₂ + c • v₃)) ∉ lineSet L :=
            fun t ht hLmem ↦
              Set.disjoint_left.mp hdisj
                (convex_convexHull ℝ {v₁, v₂, v₃} hx_mem_Δ hmem
                  (sub_nonneg.mpr ht.2) ht.1 (by ring))
                hLmem
          let f : ℝ → ℝ := fun t ↦
            ⟪(1 - t) • x_mid + t • (a • v₁ + b • v₂ + c • v₃), normalVec L.angle⟫_ℝ - L.dist
          have hf_cont : Continuous f :=
            ((Continuous.add ((continuous_const.sub continuous_id).smul continuous_const)
              (continuous_id.smul continuous_const)).inner continuous_const).sub continuous_const
          have hf_ne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 :=
            fun t ht h0' ↦ hseg t ht (sub_eq_zero.mp h0')
          have hf0 : f 0 = ⟪x_mid, normalVec L.angle⟫_ℝ - L.dist := by simp [f]
          have hf1 : f 1 = ⟪a • v₁ + b • v₂ + c • v₃, normalVec L.angle⟫_ℝ - L.dist := by simp [f]
          rw [halfPlaneOf_def]
          split_ifs with hx_le
          · change ⟪a • v₁ + b • v₂ + c • v₃, normalVec L.angle⟫_ℝ ≤ L.dist
            have hf0_lt : f 0 < 0 := lt_of_le_of_ne (by linarith) (hf_ne 0 ⟨le_rfl, zero_le_one⟩)
            by_contra! hgt
            obtain ⟨t, ht, hft⟩ :=
              intermediate_value_Icc zero_le_one hf_cont.continuousOn ⟨hf0_lt.le, by linarith⟩
            exact hf_ne t ht hft
          · change L.dist ≤ ⟪a • v₁ + b • v₂ + c • v₃, normalVec L.angle⟫_ℝ
            have hf0_gt : 0 < f 0 := by
              have : L.dist < ⟪x_mid, normalVec L.angle⟫_ℝ := not_le.mp hx_le
              linarith
            by_contra! hlt'
            obtain ⟨t, ht, hft⟩ :=
              intermediate_value_Icc' zero_le_one hf_cont.continuousOn ⟨by linarith, hf0_gt.le⟩
            exact hf_ne t ht hft
  have hcell_sub : cellAt ω x_mid ⊆ Δ := by
    intro y hy
    have hy0 : q₀.2 ≤ ⟪y, normalVec q₀.1⟫_ℝ :=
      (halfPlaneOf_iff_nonneg hx0 y).mp (mem_iInter₂.mp hy L₀ hL₀)
    have hy1 : ⟪y, normalVec q₁.1⟫_ℝ ≤ q₁.2 :=
      (halfPlaneOf_iff_le hx1 y).mp (mem_iInter₂.mp hy L₁ hL₁)
    have hy2 : ⟪y, normalVec (triAngle₂ q₀ q₂)⟫_ℝ ≤ triDist₂ q₀ q₂ := by
      have hyL2 := mem_iInter₂.mp hy L₂ hL₂
      rw [halfPlaneOf_def] at hyL2
      rw [triAngle₂_def, triDist₂_def] at hx2 ⊢
      split_ifs at hx2 ⊢
      · have hx2' : ⟪x_mid, normalVec q₂.1⟫_ℝ ≤ q₂.2 := hx2.le
        change y ∈ if ⟪x_mid, normalVec q₂.1⟫_ℝ ≤ q₂.2 then _ else _ at hyL2
        simp only [hx2', ↓reduceIte] at hyL2
        exact hyL2
      · have hx2' : ¬ (⟪x_mid, normalVec q₂.1⟫_ℝ ≤ q₂.2) := by
          rw [hnv_pi, inner_neg_right] at hx2
          linarith
        change y ∈ if ⟪x_mid, normalVec q₂.1⟫_ℝ ≤ q₂.2 then _ else _ at hyL2
        simp only [not_le_of_gt (not_le.mp hx2'), ↓reduceIte] at hyL2
        rw [hnv_pi, inner_neg_right]
        linarith [show q₂.2 ≤ ⟪y, normalVec q₂.1⟫_ℝ from hyL2]
    let β : ℝ := ⟪y - v₁, normalVec q₀.1⟫_ℝ / (z₁ * Real.sin (q₁.1 - q₀.1))
    let c : ℝ := ⟪y - v₁, normalVec q₁.1⟫_ℝ / (-z₃ * Real.sin (q₁.1 - q₀.1))
    have hβ_nn : 0 ≤ β := by
      refine div_nonneg ?_ (mul_pos hz₁ hsin01).le
      rw [inner_sub_left, hv1_0]; linarith
    have hc_nn : 0 ≤ c := by
      have hnum : ⟪y - v₁, normalVec q₁.1⟫_ℝ ≤ 0 := by rw [inner_sub_left, hv1_1]; linarith
      have hden : -z₃ * Real.sin (q₁.1 - q₀.1) < 0 := by nlinarith [mul_pos hz₃ hsin01]
      exact div_nonneg_of_nonpos hnum hden.le
    have hy_eq : y = (1 - β - c) • v₁ + β • v₂ + c • v₃ := by
      have hlin : (1 - β - c) • v₁ + β • v₂ + c • v₃ =
          v₁ + β • (v₂ - v₁) + c • (v₃ - v₁) := by module
      rw [hlin, hv₂_sub, hv₃_sub]
      refine lineInter_eq_of_inner (q₀ := (q₀.1, ⟪y, normalVec q₀.1⟫_ℝ))
        (q₁ := (q₁.1, ⟪y, normalVec q₁.1⟫_ℝ)) hsin01.ne' rfl rfl |>.trans ?_
      symm
      refine lineInter_eq_of_inner (q₀ := (q₀.1, ⟪y, normalVec q₀.1⟫_ℝ))
        (q₁ := (q₁.1, ⟪y, normalVec q₁.1⟫_ℝ)) hsin01.ne' ?_ ?_
      · rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left, inner_dirVec_normalVec'',
          inner_dirVec_normalVec'', sub_self, Real.sin_zero, mul_zero, mul_zero, add_zero, hv1_0]
        have hmul : β * (z₁ * Real.sin (q₁.1 - q₀.1)) = ⟪y - v₁, normalVec q₀.1⟫_ℝ :=
          div_mul_cancel₀ _ (mul_pos hz₁ hsin01).ne'
        rw [inner_sub_left, hv1_0] at hmul
        linarith
      · rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left, inner_dirVec_normalVec'',
          inner_dirVec_normalVec'', sub_self, Real.sin_zero, mul_zero, mul_zero, add_zero, hv1_1,
          show q₀.1 - q₁.1 = -(q₁.1 - q₀.1) by ring, Real.sin_neg]
        have hmul : c * (-z₃ * Real.sin (q₁.1 - q₀.1)) = ⟪y - v₁, normalVec q₁.1⟫_ℝ :=
          div_mul_cancel₀ _ (by nlinarith [mul_pos hz₃ hsin01])
        rw [inner_sub_left, hv1_1] at hmul
        linarith
    have ha_nn : 0 ≤ 1 - β - c := by
      have hid : triDist₂ q₀ q₂ - ⟪y, normalVec (triAngle₂ q₀ q₂)⟫_ℝ =
          (1 - β - c) * (triDist₂ q₀ q₂ - ⟪v₁, normalVec (triAngle₂ q₀ q₂)⟫_ℝ) := by
        calc
          triDist₂ q₀ q₂ - ⟪y, normalVec (triAngle₂ q₀ q₂)⟫_ℝ
            = triDist₂ q₀ q₂ - ⟪(1 - β - c) • v₁ + β • v₂ + c • v₃,
                normalVec (triAngle₂ q₀ q₂)⟫_ℝ := by rw [← hy_eq]
          _ = triDist₂ q₀ q₂ - ((1 - β - c) * ⟪v₁, normalVec (triAngle₂ q₀ q₂)⟫_ℝ +
                β * triDist₂ q₀ q₂ + c * triDist₂ q₀ q₂) := by
            rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
              real_inner_smul_left, hv2_2, hv3_2]
          _ = (1 - β - c) * (triDist₂ q₀ q₂ - ⟪v₁, normalVec (triAngle₂ q₀ q₂)⟫_ℝ) := by ring
      have hpos : 0 < triDist₂ q₀ q₂ - ⟪v₁, normalVec (triAngle₂ q₀ q₂)⟫_ℝ := sub_pos.mpr hv1_2
      nlinarith [sub_nonneg.mpr hy2]
    exact mem_convexHull_triple_iff.mpr
      ⟨1 - β - c, β, c, ha_nn, hβ_nn, hc_nn, by ring, hy_eq.symm⟩
  have hcell_eq : cellAt ω x_mid = Δ := Subset.antisymm hcell_sub hΔ_sub
  refine ⟨⟨x_mid, hx_not, hcell_eq.symm⟩, ⟨v₁, v₂, v₃, hnc, rfl⟩,
    subset_convexHull _ _ (by simp [v₁]), ?_⟩
  intro y hy
  rcases mem_convexHull_triple_iff.mp hy with ⟨a, b, c, ha, hb, hc, _, rfl⟩
  have hsub : a • v₁ + b • v₂ + c • v₃ - v₁ = (c * z₃) • dirVec q₀.1 + (b * z₁) • dirVec q₁.1 := by
    calc
      a • v₁ + b • v₂ + c • v₃ - v₁
        = (a + b + c - 1) • v₁ + b • (v₂ - v₁) + c • (v₃ - v₁) := by module
      _ = b • (z₁ • dirVec q₁.1) + c • (z₃ • dirVec q₀.1) := by
        rw [‹a + b + c = 1›, sub_self, zero_smul, zero_add, hv₂_sub, hv₃_sub]
      _ = (c * z₃) • dirVec q₀.1 + (b * z₁) • dirVec q₁.1 := by module
  exact lexLE_sub_of_lexLE_zero (hsub ▸ cone_lexLE_of_dirVec hadm.1.1 h01 hadm.2.1.2
    (mul_nonneg hc hz₃.le) (mul_nonneg hb hz₁.le))

private lemma exists_triple_of_triangle_lexMin {ω : Measure (ℝ × ℝ)} (hω : GoodLineConfig ω)
    {c : Set Plane2} (hc : c ∈ tessellationCells ω) (htri : IsTriangle c)
    {v₁ : Plane2} (hmin : IsLexMin c v₁) (hv₁_sq : v₁ ∈ unitSquare) :
    ∃ L₀ ∈ linesOf ω, ∃ L₁ ∈ linesOf ω, ∃ L₂ ∈ linesOf ω,
      admissibleTriTriple (L₀.angle, L₀.dist) (L₁.angle, L₁.dist) (L₂.angle, L₂.dist) ∧
      (∀ L ∈ linesOf ω, L ≠ L₀ → L ≠ L₁ → L ≠ L₂ →
        (L.angle, L.dist) ∉ triangleAllSidesHittingLines
          (lineInter (L₀.angle, L₀.dist) (L₁.angle, L₁.dist))
          (triVertex₂ (L₀.angle, L₀.dist) (L₁.angle, L₁.dist) (L₂.angle, L₂.dist))
          (triVertex₃ (L₀.angle, L₀.dist) (L₁.angle, L₁.dist) (L₂.angle, L₂.dist))) ∧
      c = triCell (L₀.angle, L₀.dist) (L₁.angle, L₁.dist) (L₂.angle, L₂.dist) := by
  classical
  obtain ⟨L₀, hL₀, L₁, hL₁, h01, hv₁_inter, hc_pair, hS_only⟩ :=
    hω.exists_pair_of_cell_lexMin hc hmin
  rcases htri with ⟨u₁, u₂, u₃, hnc_u, hc_hull⟩
  have hv₁_mem_u : v₁ = u₁ ∨ v₁ = u₂ ∨ v₁ = u₃ := by
    rw [hc_hull] at hmin
    exact hmin.mem_triple_of_convexHull
  have ⟨w₂, w₃, hnc_w, hc_w⟩ :
      ∃ w₂ w₃ : Plane2, ¬ Collinear ℝ ({v₁, w₂, w₃} : Set Plane2) ∧
        c = convexHull ℝ ({v₁, w₂, w₃} : Set Plane2) := by
    rcases hv₁_mem_u with h1 | h1 | h1
    · rw [← h1] at hc_hull hnc_u
      exact ⟨u₂, u₃, hnc_u, hc_hull⟩
    · rw [← h1] at hc_hull hnc_u
      refine ⟨u₁, u₃, fun hcol ↦ hnc_u ?_, ?_⟩
      · rwa [Set.insert_comm u₁ v₁ {u₃}]
      · rw [hc_hull, Set.insert_comm u₁ v₁ {u₃}]
    · rw [← h1] at hc_hull hnc_u
      refine ⟨u₁, u₂, fun hcol ↦ hnc_u ?_, ?_⟩
      · rwa [Set.pair_comm u₂ v₁, Set.insert_comm u₁ v₁ {u₂}]
      · rw [hc_hull, Set.pair_comm u₂ v₁, Set.insert_comm u₁ v₁ {u₂}]
  let q₀ := (L₀.angle, L₀.dist)
  let q₁ := (L₁.angle, L₁.dist)
  have hsin01 : 0 < Real.sin (q₁.1 - q₀.1) :=
    sin_sub_pos_of_Ico L₀.angle_nonneg h01 L₁.angle_lt_pi
  have hv1_0 : ⟪v₁, normalVec q₀.1⟫_ℝ = q₀.2 := by
    rw [hv₁_inter]; exact inner_lineInter_left hsin01.ne'
  have hv1_1 : ⟪v₁, normalVec q₁.1⟫_ℝ = q₁.2 := by
    rw [hv₁_inter]; exact inner_lineInter_right hsin01.ne'
  have hw2_cell : w₂ ∈ pairCell ω L₀ L₁ := by
    rw [← hc_pair, hc_w]; exact subset_convexHull _ _ (by simp)
  have hw3_cell : w₃ ∈ pairCell ω L₀ L₁ := by
    rw [← hc_pair, hc_w]; exact subset_convexHull _ _ (by simp)
  have hw2_0 : q₀.2 ≤ ⟪w₂, normalVec q₀.1⟫_ℝ := (mem_pairCell_iff.mp hw2_cell).1.1
  have hw2_1 : ⟪w₂, normalVec q₁.1⟫_ℝ ≤ q₁.2 := (mem_pairCell_iff.mp hw2_cell).1.2
  have hw3_0 : q₀.2 ≤ ⟪w₃, normalVec q₀.1⟫_ℝ := (mem_pairCell_iff.mp hw3_cell).1.1
  have hw3_1 : ⟪w₃, normalVec q₁.1⟫_ℝ ≤ q₁.2 := (mem_pairCell_iff.mp hw3_cell).1.2
  have hS_fin : ∀ L ∈ linesOf ω, v₁ ∈ lineSet L → L ∈ ({L₀, L₁} : Finset PlanarLine) :=
    fun L hL hvL ↦ by rcases hS_only L hL hvL with rfl | rfl <;> simp
  obtain ⟨r, hr_pos, _, hr_disj⟩ := hω.exists_ball_disjoint_other_lines v₁ {L₀, L₁} hS_fin
  let t : ℝ := r / 2
  have ht_pos : 0 < t := by positivity
  have hray1_mem : v₁ + t • dirVec q₁.1 ∈ c := by
    rw [hc_pair, mem_pairCell_iff]
    refine ⟨⟨?_, ?_⟩, fun L hL h0 h1 ↦ ?_⟩
    · rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', hv1_0]
      linarith [mul_pos ht_pos hsin01]
    · rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', sub_self, Real.sin_zero,
        mul_zero, add_zero, hv1_1]
    · have hnotS : L ∉ ({L₀, L₁} : Finset PlanarLine) := by simp [h0, h1]
      have hball : v₁ + t • dirVec q₁.1 ∈ Metric.ball v₁ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le, dirVec_norm_one, mul_one]
        dsimp [t]; linarith
      rw [← hv₁_inter, ← halfPlaneOf_eq_of_ball_disjoint hball (hr_disj L hL hnotS)]
      exact mem_halfPlaneOf_self L _
  have hray0_mem : v₁ + t • dirVec q₀.1 ∈ c := by
    rw [hc_pair, mem_pairCell_iff]
    refine ⟨⟨?_, ?_⟩, fun L hL h0 h1 ↦ ?_⟩
    · rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', sub_self, Real.sin_zero,
        mul_zero, add_zero, hv1_0]
    · rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', hv1_1,
        show q₀.1 - q₁.1 = -(q₁.1 - q₀.1) by ring, Real.sin_neg]
      linarith [mul_pos ht_pos hsin01]
    · have hnotS : L ∉ ({L₀, L₁} : Finset PlanarLine) := by simp [h0, h1]
      have hball : v₁ + t • dirVec q₀.1 ∈ Metric.ball v₁ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le, dirVec_norm_one, mul_one]
        dsimp [t]; linarith
      rw [← hv₁_inter, ← halfPlaneOf_eq_of_ball_disjoint hball (hr_disj L hL hnotS)]
      exact mem_halfPlaneOf_self L _
  have hL1_hit : w₂ ∈ lineSet L₁ ∨ w₃ ∈ lineSet L₁ := by
    rw [hc_w] at hray1_mem
    rcases mem_convexHull_triple_iff.mp hray1_mem with ⟨a, b, c', ha, hb, hc', hsum, heq⟩
    have hinn : ⟪v₁ + t • dirVec q₁.1, normalVec q₁.1⟫_ℝ = q₁.2 := by
      rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', sub_self, Real.sin_zero,
        mul_zero, add_zero, hv1_1]
    have hsum_inn : a * q₁.2 + b * ⟪w₂, normalVec q₁.1⟫_ℝ + c' * ⟪w₃, normalVec q₁.1⟫_ℝ = q₁.2 := by
      calc
        a * q₁.2 + b * ⟪w₂, normalVec q₁.1⟫_ℝ + c' * ⟪w₃, normalVec q₁.1⟫_ℝ
          = ⟪a • v₁ + b • w₂ + c' • w₃, normalVec q₁.1⟫_ℝ := by
          rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_smul_left, hv1_1]
        _ = q₁.2 := by rw [heq]; exact hinn
    have hcomb :
        b * (q₁.2 - ⟪w₂, normalVec q₁.1⟫_ℝ) + c' * (q₁.2 - ⟪w₃, normalVec q₁.1⟫_ℝ) = 0 := by
      calc
        _ = (a + b + c') * q₁.2 - (a * q₁.2 + b * ⟪w₂, normalVec q₁.1⟫_ℝ +
              c' * ⟪w₃, normalVec q₁.1⟫_ℝ) := by ring
        _ = 0 := by rw [hsum, one_mul, hsum_inn, sub_self]
    have hb_nn : 0 ≤ b * (q₁.2 - ⟪w₂, normalVec q₁.1⟫_ℝ) := mul_nonneg hb (sub_nonneg.mpr hw2_1)
    have hc_nn : 0 ≤ c' * (q₁.2 - ⟪w₃, normalVec q₁.1⟫_ℝ) := mul_nonneg hc' (sub_nonneg.mpr hw3_1)
    by_cases hb0 : b = 0
    · have hc_ne : c' ≠ 0 := by
        intro hc0
        have ha1 : a = 1 := by linarith
        subst hb0 hc0 ha1
        have h0' : v₁ + t • dirVec q₁.1 = v₁ := by simpa using heq.symm
        have hnorm : ‖t • dirVec q₁.1‖ = 0 := by
          rw [show t • dirVec q₁.1 = (v₁ + t • dirVec q₁.1) - v₁ by abel, h0', sub_self, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, dirVec_norm_one, mul_one] at hnorm
        linarith
      right
      have hc0' : c' * (q₁.2 - ⟪w₃, normalVec q₁.1⟫_ℝ) = 0 := by linarith
      exact eq_of_sub_eq_zero ((mul_eq_zero.mp hc0').resolve_left hc_ne) |>.symm
    · left
      have hb0' : b * (q₁.2 - ⟪w₂, normalVec q₁.1⟫_ℝ) = 0 := by linarith
      exact eq_of_sub_eq_zero ((mul_eq_zero.mp hb0').resolve_left hb0) |>.symm
  have hL0_hit : w₂ ∈ lineSet L₀ ∨ w₃ ∈ lineSet L₀ := by
    rw [hc_w] at hray0_mem
    rcases mem_convexHull_triple_iff.mp hray0_mem with ⟨a, b, c', ha, hb, hc', hsum, heq⟩
    have hinn : ⟪v₁ + t • dirVec q₀.1, normalVec q₀.1⟫_ℝ = q₀.2 := by
      rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', sub_self, Real.sin_zero,
        mul_zero, add_zero, hv1_0]
    have hsum_inn : a * q₀.2 + b * ⟪w₂, normalVec q₀.1⟫_ℝ + c' * ⟪w₃, normalVec q₀.1⟫_ℝ = q₀.2 := by
      calc
        a * q₀.2 + b * ⟪w₂, normalVec q₀.1⟫_ℝ + c' * ⟪w₃, normalVec q₀.1⟫_ℝ
          = ⟪a • v₁ + b • w₂ + c' • w₃, normalVec q₀.1⟫_ℝ := by
          rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_smul_left, hv1_0]
        _ = q₀.2 := by rw [heq]; exact hinn
    have hcomb :
        b * (⟪w₂, normalVec q₀.1⟫_ℝ - q₀.2) + c' * (⟪w₃, normalVec q₀.1⟫_ℝ - q₀.2) = 0 := by
      calc
        _ = (a * q₀.2 + b * ⟪w₂, normalVec q₀.1⟫_ℝ + c' * ⟪w₃, normalVec q₀.1⟫_ℝ) -
              (a + b + c') * q₀.2 := by ring
        _ = 0 := by rw [hsum, one_mul, hsum_inn, sub_self]
    have hb_nn : 0 ≤ b * (⟪w₂, normalVec q₀.1⟫_ℝ - q₀.2) := mul_nonneg hb (sub_nonneg.mpr hw2_0)
    have hc_nn : 0 ≤ c' * (⟪w₃, normalVec q₀.1⟫_ℝ - q₀.2) := mul_nonneg hc' (sub_nonneg.mpr hw3_0)
    by_cases hb0 : b = 0
    · have hc_ne : c' ≠ 0 := by
        intro hc0
        have ha1 : a = 1 := by linarith
        subst hb0 hc0 ha1
        have h0' : v₁ + t • dirVec q₀.1 = v₁ := by simpa using heq.symm
        have hnorm : ‖t • dirVec q₀.1‖ = 0 := by
          rw [show t • dirVec q₀.1 = (v₁ + t • dirVec q₀.1) - v₁ by abel, h0', sub_self, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, dirVec_norm_one, mul_one] at hnorm
        linarith
      right
      have hc0' : c' * (⟪w₃, normalVec q₀.1⟫_ℝ - q₀.2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hc0').resolve_left hc_ne)
    · left
      have hb0' : b * (⟪w₂, normalVec q₀.1⟫_ℝ - q₀.2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hb0').resolve_left hb0)
  have hw2_ne : w₂ ≠ v₁ := fun h ↦ hnc_w (by
    rw [h, Set.insert_idem]
    exact collinear_pair ℝ _ _)
  have hw3_ne : w₃ ≠ v₁ := fun h ↦ hnc_w (by
    rw [h, Set.pair_comm w₂ v₁, Set.insert_idem]
    exact collinear_pair ℝ _ _)
  have ⟨v₂, v₃, hv2_L1, hv3_L0, hv2_0_ge, hv3_1_le, hnc_v, hc_v⟩ :
      ∃ v₂ v₃ : Plane2, v₂ ∈ lineSet L₁ ∧ v₃ ∈ lineSet L₀ ∧
        q₀.2 ≤ ⟪v₂, normalVec q₀.1⟫_ℝ ∧ ⟪v₃, normalVec q₁.1⟫_ℝ ≤ q₁.2 ∧
        ¬ Collinear ℝ ({v₁, v₂, v₃} : Set Plane2) ∧
          c = convexHull ℝ ({v₁, v₂, v₃} : Set Plane2) := by
    rcases hL1_hit with hw2_L1 | hw3_L1
    · have hw3_L0 : w₃ ∈ lineSet L₀ := by
        rcases hL0_hit with hw2_L0 | hw3_L0
        · exfalso
          exact hw2_ne (lineInter_eq_of_mem h01.ne hw2_L0 hw2_L1 |>.trans hv₁_inter.symm)
        · exact hw3_L0
      exact ⟨w₂, w₃, hw2_L1, hw3_L0, hw2_0, hw3_1, hnc_w, hc_w⟩
    · have hw2_L0 : w₂ ∈ lineSet L₀ := by
        rcases hL0_hit with hw2_L0 | hw3_L0
        · exact hw2_L0
        · exfalso
          exact hw3_ne (lineInter_eq_of_mem h01.ne hw3_L0 hw3_L1 |>.trans hv₁_inter.symm)
      refine ⟨w₃, w₂, hw3_L1, hw2_L0, hw3_0, hw2_1, fun hcol ↦ hnc_w ?_, ?_⟩
      · rwa [Set.pair_comm w₂ w₃]
      · rw [hc_w, Set.pair_comm w₂ w₃]
  have hv2_ne : v₂ ≠ v₁ := fun h ↦ hnc_v (by
    rw [h, Set.insert_idem]
    exact collinear_pair ℝ _ _)
  have hv3_ne : v₃ ≠ v₁ := fun h ↦ hnc_v (by
    rw [h, Set.pair_comm v₂ v₁, Set.insert_idem]
    exact collinear_pair ℝ _ _)
  let z₁ : ℝ := ⟪v₂ - v₁, normalVec q₀.1⟫_ℝ / Real.sin (q₁.1 - q₀.1)
  let z₃ : ℝ := ⟪v₃ - v₁, normalVec q₁.1⟫_ℝ / (-Real.sin (q₁.1 - q₀.1))
  have hz₁_pos : 0 < z₁ := by
    have hnn : 0 ≤ ⟪v₂ - v₁, normalVec q₀.1⟫_ℝ := by rw [inner_sub_left, hv1_0]; linarith
    have hne0 : ⟪v₂ - v₁, normalVec q₀.1⟫_ℝ ≠ 0 := fun h0 ↦
      hv2_ne (lineInter_eq_of_mem h01.ne (by
        rw [mem_lineSet_iff]
        change ⟪v₂, normalVec q₀.1⟫_ℝ = q₀.2
        rw [← hv1_0]
        exact sub_eq_zero.mp (by rw [← inner_sub_left]; exact h0))
        hv2_L1 |>.trans hv₁_inter.symm)
    exact div_pos (lt_of_le_of_ne hnn hne0.symm) hsin01
  have hz₃_pos : 0 < z₃ := by
    have hnp : ⟪v₃ - v₁, normalVec q₁.1⟫_ℝ ≤ 0 := by rw [inner_sub_left, hv1_1]; linarith
    have hne0 : ⟪v₃ - v₁, normalVec q₁.1⟫_ℝ ≠ 0 := fun h0 ↦
      hv3_ne (lineInter_eq_of_mem h01.ne hv3_L0 (by
        rw [mem_lineSet_iff]
        change ⟪v₃, normalVec q₁.1⟫_ℝ = q₁.2
        rw [← hv1_1]
        exact sub_eq_zero.mp (by rw [← inner_sub_left]; exact h0))
        |>.trans hv₁_inter.symm)
    exact div_pos_of_neg_of_neg (lt_of_le_of_ne hnp hne0) (neg_lt_zero.mpr hsin01)
  have hv2_eq : v₂ = v₁ + z₁ • dirVec q₁.1 := by
    refine lineInter_eq_of_inner (q₀ := (q₀.1, ⟪v₂, normalVec q₀.1⟫_ℝ)) (q₁ := (q₁.1, q₁.2))
      hsin01.ne' rfl hv2_L1 |>.trans ?_
    symm
    refine lineInter_eq_of_inner (q₀ := (q₀.1, ⟪v₂, normalVec q₀.1⟫_ℝ)) (q₁ := (q₁.1, q₁.2))
      hsin01.ne' ?_ ?_
    · rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', hv1_0]
      have : z₁ * Real.sin (q₁.1 - q₀.1) = ⟪v₂ - v₁, normalVec q₀.1⟫_ℝ :=
        div_mul_cancel₀ _ hsin01.ne'
      rw [inner_sub_left, hv1_0] at this; linarith
    · rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', sub_self, Real.sin_zero,
        mul_zero, add_zero, hv1_1]
  have hv3_eq : v₃ = v₁ + z₃ • dirVec q₀.1 := by
    refine lineInter_eq_of_inner (q₀ := (q₀.1, q₀.2)) (q₁ := (q₁.1, ⟪v₃, normalVec q₁.1⟫_ℝ))
      hsin01.ne' hv3_L0 rfl |>.trans ?_
    symm
    refine lineInter_eq_of_inner (q₀ := (q₀.1, q₀.2)) (q₁ := (q₁.1, ⟪v₃, normalVec q₁.1⟫_ℝ))
      hsin01.ne' ?_ ?_
    · rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', sub_self, Real.sin_zero,
        mul_zero, add_zero, hv1_0]
    · rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', hv1_1,
        show q₀.1 - q₁.1 = -(q₁.1 - q₀.1) by ring, Real.sin_neg]
      have : z₃ * (-Real.sin (q₁.1 - q₀.1)) = ⟪v₃ - v₁, normalVec q₁.1⟫_ℝ :=
        div_mul_cancel₀ _ (neg_ne_zero.mpr hsin01.ne')
      rw [inner_sub_left, hv1_1] at this; linarith
  let m : Plane2 := (1 / 2 : ℝ) • v₂ + (1 / 2 : ℝ) • v₃
  have hm_cell : m ∈ c := by
    rw [hc_v]
    exact mem_convexHull_triple_iff.mpr ⟨0, 1 / 2, 1 / 2, le_rfl, by norm_num, by norm_num,
      by norm_num, by simp [m]⟩
  rcases hc with ⟨x, _, rfl⟩
  have hm_exists : ∃ L₂ ∈ linesOf ω, m ∈ lineSet L₂ := by
    by_contra hnone
    push Not at hnone
    obtain ⟨rm, hrm_pos, _, hrm_disj⟩ :=
      hω.exists_ball_disjoint_other_lines m ∅ fun L hL hmL ↦ False.elim (hnone L hL hmL)
    let w : Plane2 := (v₂ - v₁) + (v₃ - v₁)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h0' : ⟪w, normalVec q₀.1⟫_ℝ = 0 := by rw [hw0, inner_zero_left]
      dsimp [w] at h0'
      rw [inner_add_left, hv2_eq, hv3_eq, add_sub_cancel_left, add_sub_cancel_left,
        real_inner_smul_left, real_inner_smul_left, inner_dirVec_normalVec'',
        inner_dirVec_normalVec'', sub_self, Real.sin_zero, mul_zero, add_zero] at h0'
      linarith [mul_pos hz₁_pos hsin01]
    let ε : ℝ := rm / (2 * ‖w‖)
    have hε_pos : 0 < ε := div_pos hrm_pos (mul_pos two_pos (norm_pos_iff.mpr hw_ne))
    let m' : Plane2 := m + ε • w
    have hm'_ball : m' ∈ Metric.ball m rm := by
      rw [Metric.mem_ball, dist_eq_norm, show m' - m = ε • w by dsimp [m']; abel,
        norm_smul, Real.norm_of_nonneg hε_pos.le, show ε * ‖w‖ = rm / 2 by
          dsimp [ε]; field_simp [norm_pos_iff.mpr hw_ne]]
      linarith
    have hm'_cell : m' ∈ cellAt ω x := by
      refine mem_iInter₂.mpr fun L hL ↦ ?_
      have hm_hp : m ∈ halfPlaneOf L x := mem_iInter₂.mp hm_cell L hL
      rw [← halfPlaneOf_eq_of_mem_same_side (hnone L hL) (mem_halfPlaneOf_self L m) hm_hp,
        ← halfPlaneOf_eq_of_ball_disjoint hm'_ball (hrm_disj L hL (Finset.notMem_empty _))]
      exact mem_halfPlaneOf_self L m'
    rw [hc_v] at hm'_cell
    rcases mem_convexHull_triple_iff.mp hm'_cell with ⟨a, b, c', ha, hb, hc', hsum, heq⟩
    have hm'_inn0 : ⟪m' - v₁, normalVec q₀.1⟫_ℝ = (1 / 2 + ε) * z₁ * Real.sin (q₁.1 - q₀.1) := by
      have hm'_eq :
          m' - v₁ = (1 / 2 + ε) • (z₁ • dirVec q₁.1) + (1 / 2 + ε) • (z₃ • dirVec q₀.1) := by
        dsimp [m', m, w]; rw [hv2_eq, hv3_eq]; module
      rw [hm'_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, inner_dirVec_normalVec'',
        inner_dirVec_normalVec'', sub_self, Real.sin_zero, mul_zero, mul_zero, add_zero]
      ring
    have hm'_inn0' : ⟪m' - v₁, normalVec q₀.1⟫_ℝ = b * z₁ * Real.sin (q₁.1 - q₀.1) := by
      have hm'_eq : m' - v₁ = b • (z₁ • dirVec q₁.1) + c' • (z₃ • dirVec q₀.1) := by
        calc
          m' - v₁ = (a • v₁ + b • v₂ + c' • v₃) - v₁ := by rw [← heq]
          _ = (a + b + c' - 1) • v₁ + b • (v₂ - v₁) + c' • (v₃ - v₁) := by module
          _ = b • (z₁ • dirVec q₁.1) + c' • (z₃ • dirVec q₀.1) := by
            rw [hsum, sub_self, zero_smul, zero_add, hv2_eq, hv3_eq, add_sub_cancel_left,
              add_sub_cancel_left]
      rw [hm'_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, inner_dirVec_normalVec'',
        inner_dirVec_normalVec'', sub_self, Real.sin_zero, mul_zero, mul_zero, add_zero]
      ring
    have hb_eq : b = 1 / 2 + ε := by
      have hsub : (b - (1 / 2 + ε)) * (z₁ * Real.sin (q₁.1 - q₀.1)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (mul_pos hz₁_pos hsin01).ne')
    have hm'_inn1 : ⟪m' - v₁, normalVec q₁.1⟫_ℝ = -(1 / 2 + ε) * z₃ * Real.sin (q₁.1 - q₀.1) := by
      have hm'_eq :
          m' - v₁ = (1 / 2 + ε) • (z₁ • dirVec q₁.1) + (1 / 2 + ε) • (z₃ • dirVec q₀.1) := by
        dsimp [m', m, w]; rw [hv2_eq, hv3_eq]; module
      rw [hm'_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, inner_dirVec_normalVec'',
        inner_dirVec_normalVec'', sub_self, Real.sin_zero, mul_zero, mul_zero, zero_add,
        show q₀.1 - q₁.1 = -(q₁.1 - q₀.1) by ring, Real.sin_neg]
      ring
    have hm'_inn1' : ⟪m' - v₁, normalVec q₁.1⟫_ℝ = -c' * z₃ * Real.sin (q₁.1 - q₀.1) := by
      have hm'_eq : m' - v₁ = b • (z₁ • dirVec q₁.1) + c' • (z₃ • dirVec q₀.1) := by
        calc
          m' - v₁ = (a • v₁ + b • v₂ + c' • v₃) - v₁ := by rw [← heq]
          _ = (a + b + c' - 1) • v₁ + b • (v₂ - v₁) + c' • (v₃ - v₁) := by module
          _ = b • (z₁ • dirVec q₁.1) + c' • (z₃ • dirVec q₀.1) := by
            rw [hsum, sub_self, zero_smul, zero_add, hv2_eq, hv3_eq, add_sub_cancel_left,
              add_sub_cancel_left]
      rw [hm'_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, inner_dirVec_normalVec'',
        inner_dirVec_normalVec'', sub_self, Real.sin_zero, mul_zero, mul_zero, zero_add,
        show q₀.1 - q₁.1 = -(q₁.1 - q₀.1) by ring, Real.sin_neg]
      ring
    have hc'_eq : c' = 1 / 2 + ε := by
      have hsub : (c' - (1 / 2 + ε)) * (z₃ * Real.sin (q₁.1 - q₀.1)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (mul_pos hz₃_pos hsin01).ne')
    linarith
  obtain ⟨L₂, hL₂, hmL₂⟩ := hm_exists
  have hv2_mem_c : v₂ ∈ cellAt ω x := by rw [hc_v]; exact subset_convexHull _ _ (by simp)
  have hv3_mem_c : v₃ ∈ cellAt ω x := by rw [hc_v]; exact subset_convexHull _ _ (by simp)
  have hv23_L2 : v₂ ∈ lineSet L₂ ∧ v₃ ∈ lineSet L₂ := by
    have hv2_hp : v₂ ∈ halfPlaneOf L₂ x := mem_iInter₂.mp hv2_mem_c L₂ hL₂
    have hv3_hp : v₃ ∈ halfPlaneOf L₂ x := mem_iInter₂.mp hv3_mem_c L₂ hL₂
    rw [mem_lineSet_iff] at hmL₂
    dsimp [m] at hmL₂
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hmL₂
    rw [halfPlaneOf_def] at hv2_hp hv3_hp
    split_ifs at hv2_hp hv3_hp
    · change ⟪v₂, normalVec L₂.angle⟫_ℝ ≤ L₂.dist at hv2_hp
      change ⟪v₃, normalVec L₂.angle⟫_ℝ ≤ L₂.dist at hv3_hp
      exact ⟨by rw [mem_lineSet_iff]; linarith, by rw [mem_lineSet_iff]; linarith⟩
    · change L₂.dist ≤ ⟪v₂, normalVec L₂.angle⟫_ℝ at hv2_hp
      change L₂.dist ≤ ⟪v₃, normalVec L₂.angle⟫_ℝ at hv3_hp
      exact ⟨by rw [mem_lineSet_iff]; linarith, by rw [mem_lineSet_iff]; linarith⟩
  obtain ⟨hv2_L2, hv3_L2⟩ := hv23_L2
  have h2_not_Icc : L₂.angle ∉ Icc q₀.1 q₁.1 := by
    intro hIcc
    have heq_inn : ⟪v₂ - v₁, normalVec L₂.angle⟫_ℝ = ⟪v₃ - v₁, normalVec L₂.angle⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left, hv2_L2, hv3_L2]
    rw [hv2_eq, hv3_eq, add_sub_cancel_left, add_sub_cancel_left, real_inner_smul_left,
      real_inner_smul_left, inner_dirVec_normalVec'', inner_dirVec_normalVec''] at heq_inn
    have hs1 : 0 ≤ Real.sin (q₁.1 - L₂.angle) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hIcc.2)
        (by linarith [hIcc.1, L₀.angle_nonneg, L₁.angle_lt_pi])
    have hs0 : Real.sin (q₀.1 - L₂.angle) ≤ 0 := by
      rw [show q₀.1 - L₂.angle = -(L₂.angle - q₀.1) by ring, Real.sin_neg, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hIcc.1)
        (by linarith [hIcc.2, L₀.angle_nonneg, L₁.angle_lt_pi])
    have h0' : z₁ * Real.sin (q₁.1 - L₂.angle) = 0 := by
      have hge : 0 ≤ z₁ * Real.sin (q₁.1 - L₂.angle) := mul_nonneg hz₁_pos.le hs1
      have hle : z₃ * Real.sin (q₀.1 - L₂.angle) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hz₃_pos.le hs0
      linarith
    have hs1_0 : Real.sin (q₁.1 - L₂.angle) = 0 := (mul_eq_zero.mp h0').resolve_left hz₁_pos.ne'
    have hs0_0 : Real.sin (q₀.1 - L₂.angle) = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hz₃_pos.ne'
    have h1_eq : L₂.angle = q₁.1 := by
      by_contra hne
      have : 0 < Real.sin (q₁.1 - L₂.angle) := Real.sin_pos_of_pos_of_lt_pi
        (lt_of_le_of_ne (sub_nonneg.mpr hIcc.2) (sub_ne_zero.mpr (Ne.symm hne)).symm)
        (by linarith [hIcc.1, L₀.angle_nonneg, L₁.angle_lt_pi])
      linarith
    have h0_eq : L₂.angle = q₀.1 := by
      by_contra hne
      have : 0 < Real.sin (L₂.angle - q₀.1) := Real.sin_pos_of_pos_of_lt_pi
        (lt_of_le_of_ne (sub_nonneg.mpr hIcc.1) (sub_ne_zero.mpr hne).symm)
        (by linarith [hIcc.2, L₀.angle_nonneg, L₁.angle_lt_pi])
      rw [show q₀.1 - L₂.angle = -(L₂.angle - q₀.1) by ring, Real.sin_neg] at hs0_0
      linarith
    linarith
  let q₂ := (L₂.angle, L₂.dist)
  have hL₂_mem : q₂.1 ∈ Ico 0 Real.pi := ⟨L₂.angle_nonneg, L₂.angle_lt_pi⟩
  have hϕ₂ := triAngle₂_mem_Ioo ⟨L₀.angle_nonneg, L₀.angle_lt_pi⟩ ⟨L₁.angle_nonneg, L₁.angle_lt_pi⟩
    hL₂_mem h01 h2_not_Icc
  have hsin12 : 0 < Real.sin (q₁.1 - triAngle₂ q₀ q₂) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hϕ₂.2]) (by linarith [hϕ₂.1])
  have hsin02 : 0 < Real.sin (q₀.1 - triAngle₂ q₀ q₂) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hϕ₂.2]) (by linarith [hϕ₂.1])
  have hz₁_eq : triSideLen₁ q₀ q₁ q₂ = z₁ := by
    have hv2_tri : ⟪v₂, normalVec (triAngle₂ q₀ q₂)⟫_ℝ = triDist₂ q₀ q₂ :=
      (mem_lineSet_tri_iff (q₀ := q₀) hL₂_mem v₂).mp hv2_L2
    rw [hv2_eq, inner_add_left, real_inner_smul_left, inner_dirVec_normalVec''] at hv2_tri
    rw [triSideLen₁_def, ← hv₁_inter, ← hv2_tri]
    ring_nf
    rw [mul_assoc, mul_inv_cancel₀ hsin12.ne', mul_one]
  have hadm : admissibleTriTriple q₀ q₁ q₂ :=
    ⟨⟨L₀.angle_nonneg, L₀.angle_lt_pi⟩, ⟨L₁.angle_nonneg, L₁.angle_lt_pi⟩, hL₂_mem, h01,
      h2_not_Icc, hv₁_inter ▸ hv₁_sq, hz₁_eq ▸ hz₁_pos⟩
  have hz₃_eq : triSideLen₃ q₀ q₁ q₂ = z₃ := by
    have hv3_tri : ⟪v₃, normalVec (triAngle₂ q₀ q₂)⟫_ℝ = triDist₂ q₀ q₂ :=
      (mem_lineSet_tri_iff (q₀ := q₀) hL₂_mem v₃).mp hv3_L2
    rw [hv3_eq, inner_add_left, real_inner_smul_left, inner_dirVec_normalVec''] at hv3_tri
    have hv2_tri : ⟪v₂, normalVec (triAngle₂ q₀ q₂)⟫_ℝ = triDist₂ q₀ q₂ :=
      (mem_lineSet_tri_iff (q₀ := q₀) hL₂_mem v₂).mp hv2_L2
    rw [hv2_eq, inner_add_left, real_inner_smul_left, inner_dirVec_normalVec''] at hv2_tri
    rw [triSideLen₃_def, hz₁_eq]
    have hdiff :
        z₁ * Real.sin (q₁.1 - triAngle₂ q₀ q₂) = z₃ * Real.sin (q₀.1 - triAngle₂ q₀ q₂) := by
      linarith
    rw [hdiff, mul_div_cancel_right₀ _ hsin02.ne']
  have hv₂_def : triVertex₂ q₀ q₁ q₂ = v₂ := by
    rw [triVertex₂_def, hz₁_eq, ← hv₁_inter, hv2_eq]
  have hv₃_def : triVertex₃ q₀ q₁ q₂ = v₃ := by
    rw [triVertex₃_def, hz₃_eq, ← hv₁_inter, hv3_eq]
  have hL₀₁ : L₀ ≠ L₁ := fun h ↦ by rw [h] at h01; exact lt_irrefl _ h01
  have hL₀₂ : L₀ ≠ L₂ := fun h ↦ h2_not_Icc (by
    dsimp [q₀, q₁]; rw [← h]; exact ⟨le_rfl, h01.le⟩)
  have hL₁₂ : L₁ ≠ L₂ := fun h ↦ h2_not_Icc (by
    dsimp [q₀, q₁]; rw [← h]; exact ⟨h01.le, le_rfl⟩)
  have hvoid : ∀ L ∈ linesOf ω, L ≠ L₀ → L ≠ L₁ → L ≠ L₂ →
      (L.angle, L.dist) ∉ triangleAllSidesHittingLines (lineInter q₀ q₁)
        (triVertex₂ q₀ q₁ q₂) (triVertex₃ q₀ q₁ q₂) := by
    intro L hL h0 h1 h2 hmem
    rw [← hv₁_inter, hv₂_def, hv₃_def] at hmem
    have hv1_not : v₁ ∉ lineSet L := fun hvL ↦ by
      rcases hS_only L hL hvL with rfl | rfl <;> [exact h0 rfl; exact h1 rfl]
    have hv2_not : v₂ ∉ lineSet L := fun hvL ↦ by
      have hempty := hω.no_three_concurrent L₁ hL₁ L₂ hL₂ L hL hL₁₂ h1.symm h2.symm
      have hpt : v₂ ∈ lineSet L₁ ∩ lineSet L₂ ∩ lineSet L := ⟨⟨hv2_L1, hv2_L2⟩, hvL⟩
      rw [hempty] at hpt; exact hpt
    have hv3_not : v₃ ∉ lineSet L := fun hvL ↦ by
      have hempty := hω.no_three_concurrent L₀ hL₀ L₂ hL₂ L hL hL₀₂ h0.symm h2.symm
      have hpt : v₃ ∈ lineSet L₀ ∩ lineSet L₂ ∩ lineSet L := ⟨⟨hv3_L0, hv3_L2⟩, hvL⟩
      rw [hempty] at hpt; exact hpt
    have hv1_mem_c : v₁ ∈ cellAt ω x := by rw [hc_v]; exact subset_convexHull _ _ (by simp)
    have hv1_hp : v₁ ∈ halfPlaneOf L x := mem_iInter₂.mp hv1_mem_c L hL
    have hv2_hp : v₂ ∈ halfPlaneOf L x := mem_iInter₂.mp hv2_mem_c L hL
    have hv3_hp : v₃ ∈ halfPlaneOf L x := mem_iInter₂.mp hv3_mem_c L hL
    rcases mem_triangleAllSidesHittingLines_iff.mp hmem with h12 | h23 | h31
    · exact not_mem_segmentHittingLines_of_not_mem hv1_not hv2_not hv1_hp hv2_hp h12
    · exact not_mem_segmentHittingLines_of_not_mem hv2_not hv3_not hv2_hp hv3_hp h23
    · exact not_mem_segmentHittingLines_of_not_mem hv3_not hv1_not hv3_hp hv1_hp h31
  refine ⟨L₀, hL₀, L₁, hL₁, L₂, hL₂, hadm, hvoid, ?_⟩
  rw [hc_v, triCell, ← hv₁_inter, hv₂_def, hv₃_def]

lemma GoodLineConfig.encard_triangles_with_lexMin_eq {ω : Measure (ℝ × ℝ)}
    (hω : GoodLineConfig ω) :
    {c ∈ tessellationCells ω | IsTriangle c ∧ ∃ v, IsLexMin c v ∧ v ∈ unitSquare}.encard =
      ∫⁻ q₀, ∫⁻ q₁, ∫⁻ q₂, admissibleTriIndicator ω q₀ q₁ q₂ ∂ω ∂ω ∂ω := by
  classical
  let P_tri : PlanarLine × PlanarLine × PlanarLine → Prop := fun t ↦
    t.1 ∈ linesOf ω ∧ t.2.1 ∈ linesOf ω ∧ t.2.2 ∈ linesOf ω ∧
      admissibleTriTriple (t.1.angle, t.1.dist) (t.2.1.angle, t.2.1.dist)
        (t.2.2.angle, t.2.2.dist) ∧
      ∀ L ∈ linesOf ω, L ≠ t.1 → L ≠ t.2.1 → L ≠ t.2.2 →
        (L.angle, L.dist) ∉ triangleAllSidesHittingLines
          (lineInter (t.1.angle, t.1.dist) (t.2.1.angle, t.2.1.dist))
          (triVertex₂ (t.1.angle, t.1.dist) (t.2.1.angle, t.2.1.dist) (t.2.2.angle, t.2.2.dist))
          (triVertex₃ (t.1.angle, t.1.dist) (t.2.1.angle, t.2.1.dist) (t.2.2.angle, t.2.2.dist))
  have hbij : Set.BijOn
      (fun t : PlanarLine × PlanarLine × PlanarLine ↦
        triCell (t.1.angle, t.1.dist) (t.2.1.angle, t.2.1.dist) (t.2.2.angle, t.2.2.dist))
      {t : PlanarLine × PlanarLine × PlanarLine | P_tri t}
      {c ∈ tessellationCells ω | IsTriangle c ∧ ∃ v, IsLexMin c v ∧ v ∈ unitSquare} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨L₀, L₁, L₂⟩ ⟨hL₀, hL₁, hL₂, hadm, hvoid⟩
      obtain ⟨hc, htri, hmin⟩ := hω.triCell_spec hL₀ hL₁ hL₂ hadm hvoid
      exact ⟨hc, htri, _, hmin, hadm.2.2.2.2.2.1⟩
    · rintro ⟨L₀, L₁, L₂⟩ ⟨hL₀, hL₁, hL₂, hadm, hvoid⟩
        ⟨L₀', L₁', L₂'⟩ ⟨hL₀', hL₁', hL₂', hadm', hvoid'⟩ heq
      obtain ⟨_, _, hmin⟩ := hω.triCell_spec hL₀ hL₁ hL₂ hadm hvoid
      obtain ⟨_, _, hmin'⟩ := hω.triCell_spec hL₀' hL₁' hL₂' hadm' hvoid'
      dsimp only at heq
      rw [heq] at hmin
      have hv_eq := hmin.eq hmin'
      have h01 := hadm.2.2.2.1
      have h01' := hadm'.2.2.2.1
      have hne' : L₀' ≠ L₁' := fun h ↦ by rw [h] at h01'; exact lt_irrefl _ h01'
      have h0_mem : lineInter (L₀'.angle, L₀'.dist) (L₁'.angle, L₁'.dist) ∈ lineSet L₀ := by
        rw [← hv_eq]; exact lineInter_mem_left h01.ne
      have h1_mem : lineInter (L₀'.angle, L₀'.dist) (L₁'.angle, L₁'.dist) ∈ lineSet L₁ := by
        rw [← hv_eq]; exact lineInter_mem_right h01.ne
      have h0'_mem : lineInter (L₀'.angle, L₀'.dist) (L₁'.angle, L₁'.dist) ∈ lineSet L₀' :=
        lineInter_mem_left h01'.ne
      have h1'_mem : lineInter (L₀'.angle, L₀'.dist) (L₁'.angle, L₁'.dist) ∈ lineSet L₁' :=
        lineInter_mem_right h01'.ne
      have hL₀₁_ne : L₀ ≠ L₁ := fun h ↦ by rw [h] at h01; exact lt_irrefl _ h01
      have hin0 : L₀' = L₀ ∨ L₀' = L₁ := by
        by_contra hnot
        push Not at hnot
        have hempty := hω.no_three_concurrent L₀ hL₀ L₁ hL₁ L₀' hL₀' hL₀₁_ne
          (Ne.symm hnot.1) (Ne.symm hnot.2)
        have hmem : lineInter (L₀'.angle, L₀'.dist) (L₁'.angle, L₁'.dist) ∈
            lineSet L₀ ∩ lineSet L₁ ∩ lineSet L₀' := ⟨⟨h0_mem, h1_mem⟩, h0'_mem⟩
        rw [hempty] at hmem; exact hmem
      have hin1 : L₁' = L₀ ∨ L₁' = L₁ := by
        by_contra hnot
        push Not at hnot
        have hempty := hω.no_three_concurrent L₀ hL₀ L₁ hL₁ L₁' hL₁' hL₀₁_ne
          (Ne.symm hnot.1) (Ne.symm hnot.2)
        have hmem : lineInter (L₀'.angle, L₀'.dist) (L₁'.angle, L₁'.dist) ∈
            lineSet L₀ ∩ lineSet L₁ ∩ lineSet L₁' := ⟨⟨h0_mem, h1_mem⟩, h1'_mem⟩
        rw [hempty] at hmem; exact hmem
      have h0_eq : L₀ = L₀' := by
        rcases hin0 with rfl | rfl <;> rcases hin1 with h1 | h1
        · exact absurd h1.symm hne'
        · rfl
        · rw [h1] at h01'; linarith
        · exact absurd h1.symm hne'
      have h1_eq : L₁ = L₁' := by
        rcases hin0 with rfl | rfl <;> rcases hin1 with h1 | h1
        · exact absurd h1.symm hne'
        · exact h1.symm
        · rw [h1] at h01'; linarith
        · exact absurd h1.symm hne'
      subst h0_eq h1_eq
      set q₀ := (L₀.angle, L₀.dist)
      set q₁ := (L₁.angle, L₁.dist)
      set q₂ := (L₂.angle, L₂.dist)
      set q₂' := (L₂'.angle, L₂'.dist)
      set v₁ := lineInter q₀ q₁
      set v₂ := triVertex₂ q₀ q₁ q₂
      set v₃ := triVertex₃ q₀ q₁ q₂
      set v₂' := triVertex₂ q₀ q₁ q₂'
      set v₃' := triVertex₃ q₀ q₁ q₂'
      have hsin01 : 0 < Real.sin (q₁.1 - q₀.1) :=
        sin_sub_pos_of_Ico L₀.angle_nonneg h01 L₁.angle_lt_pi
      have hv1_0 : ⟪v₁, normalVec q₀.1⟫_ℝ = q₀.2 := inner_lineInter_left hsin01.ne'
      have hv1_1 : ⟪v₁, normalVec q₁.1⟫_ℝ = q₁.2 := inner_lineInter_right hsin01.ne'
      have hz₁_le : ∀ {z z' : ℝ} {u₃' : Plane2}, 0 < z → 0 < z' →
          ⟪u₃', normalVec q₁.1⟫_ℝ < q₁.2 →
          v₁ + z • dirVec q₁.1 ∈ convexHull ℝ ({v₁, v₁ + z' • dirVec q₁.1, u₃'} : Set Plane2) →
          z ≤ z' := by
        intro z z' u₃' hz _ hu₃' hmem
        rcases mem_convexHull_triple_iff.mp hmem with ⟨a, b, c, ha, hb, hc, hsum, hcomb⟩
        have hc0 : c = 0 := by
          have hinn : q₁.2 = (a + b) * q₁.2 + c * ⟪u₃', normalVec q₁.1⟫_ℝ := by
            calc
              q₁.2 = ⟪v₁ + z • dirVec q₁.1, normalVec q₁.1⟫_ℝ := by
                rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', sub_self,
                  Real.sin_zero, mul_zero, add_zero, hv1_1]
              _ = ⟪a • v₁ + b • (v₁ + z' • dirVec q₁.1) + c • u₃', normalVec q₁.1⟫_ℝ := by
                rw [hcomb]
              _ = a * q₁.2 + b * q₁.2 + c * ⟪u₃', normalVec q₁.1⟫_ℝ := by
                rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
                  real_inner_smul_left, hv1_1, inner_add_left, real_inner_smul_left,
                  inner_dirVec_normalVec'', sub_self, Real.sin_zero, mul_zero, add_zero, hv1_1]
              _ = (a + b) * q₁.2 + c * ⟪u₃', normalVec q₁.1⟫_ℝ := by ring
          have hsub0 : c * (q₁.2 - ⟪u₃', normalVec q₁.1⟫_ℝ) = 0 := by
            calc
              c * (q₁.2 - ⟪u₃', normalVec q₁.1⟫_ℝ)
                = (a + b + c) * q₁.2 - ((a + b) * q₁.2 + c * ⟪u₃', normalVec q₁.1⟫_ℝ) := by ring
              _ = 0 := by rw [hsum, one_mul, ← hinn, sub_self]
          exact (mul_eq_zero.mp hsub0).resolve_right (sub_pos.mpr hu₃').ne'
        subst hc0
        have hb1 : b ≤ 1 := by linarith
        have hinn0 : z * Real.sin (q₁.1 - q₀.1) = b * z' * Real.sin (q₁.1 - q₀.1) := by
          have h1' :
              ⟪v₁ + z • dirVec q₁.1, normalVec q₀.1⟫_ℝ = q₀.2 + z * Real.sin (q₁.1 - q₀.1) := by
            rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', hv1_0]
          have h2' : ⟪a • v₁ + b • (v₁ + z' • dirVec q₁.1) + (0 : ℝ) • u₃', normalVec q₀.1⟫_ℝ =
              q₀.2 + b * z' * Real.sin (q₁.1 - q₀.1) := by
            rw [zero_smul, add_zero, inner_add_left, real_inner_smul_left, real_inner_smul_left,
              hv1_0, inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', hv1_0]
            linear_combination q₀.2 * hsum
          rw [← hcomb] at h1'; linarith
        have hz_eq : z = b * z' := by
          have := sub_eq_zero.mpr hinn0
          rw [show z * Real.sin (q₁.1 - q₀.1) - b * z' * Real.sin (q₁.1 - q₀.1) =
            (z - b * z') * Real.sin (q₁.1 - q₀.1) by ring] at this
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hsin01.ne')
        nlinarith
      have hv3_1 : ⟪v₃, normalVec q₁.1⟫_ℝ < q₁.2 := by
        change ⟪v₁ + triSideLen₃ q₀ q₁ q₂ • dirVec q₀.1, normalVec q₁.1⟫_ℝ < q₁.2
        rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', hv1_1,
          show q₀.1 - q₁.1 = -(q₁.1 - q₀.1) by ring, Real.sin_neg]
        linarith [mul_pos (triSideLen₃_pos hadm) hsin01]
      have hv3'_1 : ⟪v₃', normalVec q₁.1⟫_ℝ < q₁.2 := by
        change ⟪v₁ + triSideLen₃ q₀ q₁ q₂' • dirVec q₀.1, normalVec q₁.1⟫_ℝ < q₁.2
        rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', hv1_1,
          show q₀.1 - q₁.1 = -(q₁.1 - q₀.1) by ring, Real.sin_neg]
        linarith [mul_pos (triSideLen₃_pos hadm') hsin01]
      have hv2_mem' : v₂ ∈ triCell q₀ q₁ q₂' := by
        rw [← heq]; exact subset_convexHull _ _ (by simp [v₂])
      have hv2'_mem : v₂' ∈ triCell q₀ q₁ q₂ := by
        rw [heq]; exact subset_convexHull _ _ (by simp [v₂'])
      have hz₁_eq : triSideLen₁ q₀ q₁ q₂ = triSideLen₁ q₀ q₁ q₂' := le_antisymm
        (hz₁_le hadm.2.2.2.2.2.2 hadm'.2.2.2.2.2.2 hv3'_1 hv2_mem')
        (hz₁_le hadm'.2.2.2.2.2.2 hadm.2.2.2.2.2.2 hv3_1 hv2'_mem)
      have hv2_eq : v₂ = v₂' := by simp only [v₂, v₂', triVertex₂_def, hz₁_eq]
      have hz₃_le : ∀ {z z' : ℝ} {u₂' : Plane2}, 0 < z → 0 < z' →
          q₀.2 < ⟪u₂', normalVec q₀.1⟫_ℝ →
          v₁ + z • dirVec q₀.1 ∈ convexHull ℝ ({v₁, u₂', v₁ + z' • dirVec q₀.1} : Set Plane2) →
          z ≤ z' := by
        intro z z' u₂' hz _ hu₂' hmem
        rcases mem_convexHull_triple_iff.mp hmem with ⟨a, b, c, ha, hb, hc, hsum, hcomb⟩
        have hb0 : b = 0 := by
          have hinn : q₀.2 = (a + c) * q₀.2 + b * ⟪u₂', normalVec q₀.1⟫_ℝ := by
            calc
              q₀.2 = ⟪v₁ + z • dirVec q₀.1, normalVec q₀.1⟫_ℝ := by
                rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', sub_self,
                  Real.sin_zero, mul_zero, add_zero, hv1_0]
              _ = ⟪a • v₁ + b • u₂' + c • (v₁ + z' • dirVec q₀.1), normalVec q₀.1⟫_ℝ := by
                rw [hcomb]
              _ = a * q₀.2 + b * ⟪u₂', normalVec q₀.1⟫_ℝ + c * q₀.2 := by
                rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
                  real_inner_smul_left, hv1_0, inner_add_left, real_inner_smul_left,
                  inner_dirVec_normalVec'', sub_self, Real.sin_zero, mul_zero, add_zero, hv1_0]
              _ = (a + c) * q₀.2 + b * ⟪u₂', normalVec q₀.1⟫_ℝ := by ring
          have hsub0 : b * (⟪u₂', normalVec q₀.1⟫_ℝ - q₀.2) = 0 := by
            calc
              b * (⟪u₂', normalVec q₀.1⟫_ℝ - q₀.2)
                = ((a + c) * q₀.2 + b * ⟪u₂', normalVec q₀.1⟫_ℝ) - (a + b + c) * q₀.2 := by ring
              _ = 0 := by rw [← hinn, hsum, one_mul, sub_self]
          exact (mul_eq_zero.mp hsub0).resolve_right (sub_pos.mpr hu₂').ne'
        subst hb0
        have hc1 : c ≤ 1 := by linarith
        have hinn1 : -z * Real.sin (q₁.1 - q₀.1) = -c * z' * Real.sin (q₁.1 - q₀.1) := by
          have h1' :
              ⟪v₁ + z • dirVec q₀.1, normalVec q₁.1⟫_ℝ = q₁.2 - z * Real.sin (q₁.1 - q₀.1) := by
            rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', hv1_1,
              show q₀.1 - q₁.1 = -(q₁.1 - q₀.1) by ring, Real.sin_neg]
            ring
          have h2' : ⟪a • v₁ + (0 : ℝ) • u₂' + c • (v₁ + z' • dirVec q₀.1), normalVec q₁.1⟫_ℝ =
              q₁.2 - c * z' * Real.sin (q₁.1 - q₀.1) := by
            rw [zero_smul, add_zero, inner_add_left, real_inner_smul_left, real_inner_smul_left,
              hv1_1, inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', hv1_1,
              show q₀.1 - q₁.1 = -(q₁.1 - q₀.1) by ring, Real.sin_neg]
            linear_combination q₁.2 * hsum
          rw [← hcomb] at h1'; linarith
        have hz_eq : z = c * z' := by
          have := sub_eq_zero.mpr hinn1
          rw [show -z * Real.sin (q₁.1 - q₀.1) - -c * z' * Real.sin (q₁.1 - q₀.1) =
            -(z - c * z') * Real.sin (q₁.1 - q₀.1) by ring] at this
          have := (mul_eq_zero.mp this).resolve_right hsin01.ne'
          linarith
        nlinarith
      have hv2_0 : q₀.2 < ⟪v₂, normalVec q₀.1⟫_ℝ := by
        change q₀.2 < ⟪v₁ + triSideLen₁ q₀ q₁ q₂ • dirVec q₁.1, normalVec q₀.1⟫_ℝ
        rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', hv1_0]
        linarith [mul_pos hadm.2.2.2.2.2.2 hsin01]
      have hv2'_0 : q₀.2 < ⟪v₂', normalVec q₀.1⟫_ℝ := by
        change q₀.2 < ⟪v₁ + triSideLen₁ q₀ q₁ q₂' • dirVec q₁.1, normalVec q₀.1⟫_ℝ
        rw [inner_add_left, real_inner_smul_left, inner_dirVec_normalVec'', hv1_0]
        linarith [mul_pos hadm'.2.2.2.2.2.2 hsin01]
      have hv3_mem' : v₃ ∈ triCell q₀ q₁ q₂' := by
        rw [← heq]; exact subset_convexHull _ _ (by simp [v₃])
      have hv3'_mem : v₃' ∈ triCell q₀ q₁ q₂ := by
        rw [heq]; exact subset_convexHull _ _ (by simp [v₃'])
      have hz₃_eq : triSideLen₃ q₀ q₁ q₂ = triSideLen₃ q₀ q₁ q₂' := le_antisymm
        (hz₃_le (triSideLen₃_pos hadm) (triSideLen₃_pos hadm') hv2'_0 hv3_mem')
        (hz₃_le (triSideLen₃_pos hadm') (triSideLen₃_pos hadm) hv2_0 hv3'_mem)
      have hv3_eq : v₃ = v₃' := by simp only [v₃, v₃', triVertex₃_def, hz₃_eq]
      have hv23_ne : v₂ ≠ v₃ := by
        intro heq23
        have h1' : ⟪v₂, normalVec q₁.1⟫_ℝ = ⟪v₃, normalVec q₁.1⟫_ℝ := by rw [heq23]
        have hv2_1 : ⟪v₂, normalVec q₁.1⟫_ℝ = q₁.2 := (triVertex₂_mem_L₁_and_L₂ hadm).1
        linarith
      have hL2_eq : L₂ = L₂' := eq_of_two_points_mem_lineSet hv23_ne
        (triVertex₂_mem_L₁_and_L₂ hadm).2 (triVertex₃_mem_L₀_and_L₂ hadm).2
        (hv2_eq ▸ (triVertex₂_mem_L₁_and_L₂ hadm').2)
        (hv3_eq ▸ (triVertex₃_mem_L₀_and_L₂ hadm').2)
      subst hL2_eq; rfl
    · rintro c ⟨hc, htri, v₁, hmin, hv₁_sq⟩
      obtain ⟨L₀, hL₀, L₁, hL₁, L₂, hL₂, hadm, hvoid, hc_eq⟩ :=
        exists_triple_of_triangle_lexMin hω hc htri hmin hv₁_sq
      exact ⟨(L₀, L₁, L₂), ⟨hL₀, hL₁, hL₂, hadm, hvoid⟩, hc_eq.symm⟩
  have _ := hω.countable_linesOf
  have hind_eq : ∀ q₀ q₁ q₂ : ℝ × ℝ,
      admissibleTriIndicator ω q₀ q₁ q₂ =
        if admissibleTriTriple q₀ q₁ q₂ ∧
            ∀ L : linesOf ω, (L.1.angle, L.1.dist) = q₀ ∨ (L.1.angle, L.1.dist) = q₁ ∨
              (L.1.angle, L.1.dist) = q₂ ∨
              (L.1.angle, L.1.dist) ∉ triangleAllSidesHittingLines (lineInter q₀ q₁)
                (triVertex₂ q₀ q₁ q₂) (triVertex₃ q₀ q₁ q₂)
        then 1 else 0 := by
    intro q₀ q₁ q₂
    rw [admissibleTriIndicator_def, indicator_apply]
    simp only [mem_ofPred_eq, Pi.one_apply]
    have hm_set : MeasurableSet (triangleAllSidesHittingLines (lineInter q₀ q₁)
        (triVertex₂ q₀ q₁ q₂) (triVertex₃ q₀ q₁ q₂) \ {q₀, q₁, q₂}) :=
      (measurableSet_triangleAllSidesHittingLines _ _ _).diff
        ((measurableSet_singleton _).union ((measurableSet_singleton _).union
          (measurableSet_singleton _)))
    have hiff :
        (admissibleTriTriple q₀ q₁ q₂ ∧
          ω (triangleAllSidesHittingLines (lineInter q₀ q₁)
              (triVertex₂ q₀ q₁ q₂) (triVertex₃ q₀ q₁ q₂) \ {q₀, q₁, q₂}) = 0) ↔
        (admissibleTriTriple q₀ q₁ q₂ ∧
          ∀ L : linesOf ω, (L.1.angle, L.1.dist) = q₀ ∨ (L.1.angle, L.1.dist) = q₁ ∨
            (L.1.angle, L.1.dist) = q₂ ∨
            (L.1.angle, L.1.dist) ∉ triangleAllSidesHittingLines (lineInter q₀ q₁)
              (triVertex₂ q₀ q₁ q₂) (triVertex₃ q₀ q₁ q₂)) := by
      rw [hω.apply_eq_zero_iff hm_set]
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_and, not_or]
      constructor
      · rintro ⟨hadm, h⟩
        refine ⟨hadm, fun L ↦ ?_⟩
        by_cases hmem : (L.1.angle, L.1.dist) ∈ triangleAllSidesHittingLines (lineInter q₀ q₁)
            (triVertex₂ q₀ q₁ q₂) (triVertex₃ q₀ q₁ q₂)
        · by_cases h0 : (L.1.angle, L.1.dist) = q₀
          · exact Or.inl h0
          · by_cases h1 : (L.1.angle, L.1.dist) = q₁
            · exact Or.inr (Or.inl h1)
            · by_cases h2 : (L.1.angle, L.1.dist) = q₂
              · exact Or.inr (Or.inr (Or.inl h2))
              · exfalso; exact h L.1 L.2 hmem h0 h1 h2
        · exact Or.inr (Or.inr (Or.inr hmem))
      · rintro ⟨hadm, h⟩
        refine ⟨hadm, fun L hL hmem h0 h1 h2 ↦ ?_⟩
        rcases h ⟨L, hL⟩ with e | e | e | hn
        · exact h0 e
        · exact h1 e
        · exact h2 e
        · exact hn hmem
    by_cases hA : admissibleTriTriple q₀ q₁ q₂ ∧
        ω (triangleAllSidesHittingLines (lineInter q₀ q₁)
            (triVertex₂ q₀ q₁ q₂) (triVertex₃ q₀ q₁ q₂) \ {q₀, q₁, q₂}) = 0
    · simp only [hA, hiff.mp hA, implies_true, and_self, ↓reduceIte]
    · simp only [hA, mt hiff.mpr hA, ↓reduceIte]
  have hm_triple : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦
      admissibleTriIndicator ω p.1 p.2.1 p.2.2 := by
    have heq : (fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦
          admissibleTriIndicator ω p.1 p.2.1 p.2.2) =
        fun p ↦ if admissibleTriTriple p.1 p.2.1 p.2.2 ∧
            ∀ L : linesOf ω, (L.1.angle, L.1.dist) = p.1 ∨ (L.1.angle, L.1.dist) = p.2.1 ∨
              (L.1.angle, L.1.dist) = p.2.2 ∨
              (L.1.angle, L.1.dist) ∉ triangleAllSidesHittingLines (lineInter p.1 p.2.1)
                (triVertex₂ p.1 p.2.1 p.2.2) (triVertex₃ p.1 p.2.1 p.2.2)
          then 1 else 0 := by
      ext p; exact hind_eq p.1 p.2.1 p.2.2
    rw [heq]
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [Set.ofPred_and]
    refine measurableSet_admissibleTriTriple.inter ?_
    rw [show {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
          ∀ L : linesOf ω, (L.1.angle, L.1.dist) = p.1 ∨ (L.1.angle, L.1.dist) = p.2.1 ∨
            (L.1.angle, L.1.dist) = p.2.2 ∨
            (L.1.angle, L.1.dist) ∉ triangleAllSidesHittingLines (lineInter p.1 p.2.1)
              (triVertex₂ p.1 p.2.1 p.2.2) (triVertex₃ p.1 p.2.1 p.2.2)} =
        ⋂ L : linesOf ω,
          ({p | p.1 = (L.1.angle, L.1.dist)} ∪
           {p | p.2.1 = (L.1.angle, L.1.dist)} ∪
           {p | p.2.2 = (L.1.angle, L.1.dist)} ∪
           ((fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦
              ((L.1.angle, L.1.dist), (lineInter p.1 p.2.1,
                (triVertex₂ p.1 p.2.1 p.2.2, triVertex₃ p.1 p.2.1 p.2.2)))) ⁻¹'
              {z | z.1 ∈ triangleAllSidesHittingLines z.2.1 z.2.2.1 z.2.2.2})ᶜ) by
      ext p
      simp only [mem_iInter, mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq, or_assoc]
      refine forall_congr' fun L ↦ ?_
      rw [eq_comm, eq_comm (a := p.2.1), eq_comm (a := p.2.2)]]
    refine MeasurableSet.iInter fun L ↦ ?_
    have hm_map : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ↦
        ((L.1.angle, L.1.dist), (lineInter p.1 p.2.1,
          (triVertex₂ p.1 p.2.1 p.2.2, triVertex₃ p.1 p.2.1 p.2.2))) :=
      measurable_const.prodMk
        ((measurable_lineInter_of measurable_fst measurable_snd.fst).prodMk
        (measurable_triVertex₂.prodMk measurable_triVertex₃))
    exact ((((measurableSet_singleton _).preimage measurable_fst).union
      ((measurableSet_singleton _).preimage measurable_snd.fst)).union
      ((measurableSet_singleton _).preimage measurable_snd.snd)).union
      (hm_map measurableSet_mem_triangleAllSidesHittingLines_joint).compl
  have hint_eq :
      (∫⁻ q₀, ∫⁻ q₁, ∫⁻ q₂, admissibleTriIndicator ω q₀ q₁ q₂ ∂ω ∂ω ∂ω) =
      ({t : PlanarLine × PlanarLine × PlanarLine | P_tri t}.encard : ℝ≥0∞) := by
    have h2 : ∀ q₀ q₁ : ℝ × ℝ,
        (∫⁻ q₂, admissibleTriIndicator ω q₀ q₁ q₂ ∂ω) =
        ∑' L₂ : linesOf ω, admissibleTriIndicator ω q₀ q₁ (L₂.1.angle, L₂.1.dist) := fun q₀ q₁ ↦
      hω.lintegral_eq_tsum
        (hm_triple.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    simp_rw [h2]
    have hm1 : ∀ q₀ : ℝ × ℝ, Measurable fun q₁ : ℝ × ℝ ↦
        ∑' L₂ : linesOf ω, admissibleTriIndicator ω q₀ q₁ (L₂.1.angle, L₂.1.dist) := fun q₀ ↦ by
      simp_rw [tsum_eq_iSup_sum]
      exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun L₂ _ ↦
        hm_triple.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have h1 : ∀ q₀ : ℝ × ℝ,
        (∫⁻ q₁, ∑' L₂ : linesOf ω, admissibleTriIndicator ω q₀ q₁ (L₂.1.angle, L₂.1.dist) ∂ω) =
        ∑' L₁ : linesOf ω, ∑' L₂ : linesOf ω,
          admissibleTriIndicator ω q₀ (L₁.1.angle, L₁.1.dist) (L₂.1.angle, L₂.1.dist) := fun q₀ ↦
      hω.lintegral_eq_tsum (hm1 q₀)
    simp_rw [h1]
    have hm0 : Measurable fun q₀ : ℝ × ℝ ↦
        ∑' L₁ : linesOf ω, ∑' L₂ : linesOf ω,
          admissibleTriIndicator ω q₀ (L₁.1.angle, L₁.1.dist) (L₂.1.angle, L₂.1.dist) := by
      simp_rw [tsum_eq_iSup_sum]
      refine Measurable.iSup fun s₁ ↦ Finset.measurable_sum s₁ fun L₁ _ ↦ ?_
      refine Measurable.iSup fun s₂ ↦ Finset.measurable_sum s₂ fun L₂ _ ↦ ?_
      exact hm_triple.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
    rw [hω.lintegral_eq_tsum hm0]
    have htsum :
        (∑' L₀ : linesOf ω, ∑' L₁ : linesOf ω, ∑' L₂ : linesOf ω,
          admissibleTriIndicator ω (L₀.1.angle, L₀.1.dist) (L₁.1.angle, L₁.1.dist)
            (L₂.1.angle, L₂.1.dist)) =
        ∑' t : PlanarLine × PlanarLine × PlanarLine,
          if t ∈ {t | P_tri t} then (1 : ℝ≥0∞) else 0 := by
      have hprod1 : ∀ L₀ : linesOf ω,
          (∑' L₁ : linesOf ω, ∑' L₂ : linesOf ω,
            admissibleTriIndicator ω (L₀.1.angle, L₀.1.dist) (L₁.1.angle, L₁.1.dist)
              (L₂.1.angle, L₂.1.dist)) =
          ∑' p : linesOf ω × linesOf ω,
            admissibleTriIndicator ω (L₀.1.angle, L₀.1.dist) (p.1.1.angle, p.1.1.dist)
              (p.2.1.angle, p.2.1.dist) := fun L₀ ↦
        (tsum_prod' (f := fun p : linesOf ω × linesOf ω ↦
          admissibleTriIndicator ω (L₀.1.angle, L₀.1.dist) (p.1.1.angle, p.1.1.dist)
            (p.2.1.angle, p.2.1.dist))).symm
      simp_rw [hprod1]
      rw [← tsum_prod' (f := fun p : linesOf ω × (linesOf ω × linesOf ω) ↦
        admissibleTriIndicator ω (p.1.1.angle, p.1.1.dist) (p.2.1.1.angle, p.2.1.1.dist)
          (p.2.2.1.angle, p.2.2.1.dist))]
      refine tsum_eq_tsum_of_ne_zero_bij
        (fun t ↦
          have ht : P_tri t.1 := by
            simpa only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
              not_not, mem_ofPred_eq] using t.2
          (⟨t.1.1, ht.1⟩, (⟨t.1.2.1, ht.2.1⟩, ⟨t.1.2.2, ht.2.2.1⟩))) ?_ ?_ ?_
      · intro a b hab
        ext1
        exact Prod.ext (congrArg (fun z ↦ z.1.1) hab)
          (Prod.ext (congrArg (fun z ↦ z.2.1.1) hab) (congrArg (fun z ↦ z.2.2.1) hab))
      · intro x hx
        simp only [Function.mem_support, ne_eq, hind_eq, ite_eq_right_iff, one_ne_zero, imp_false,
          not_not] at hx
        refine ⟨⟨(x.1.1, x.2.1.1, x.2.2.1), ?_⟩, by ext <;> rfl⟩
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
          not_not, mem_ofPred_eq, P_tri]
        refine ⟨x.1.2, x.2.1.2, x.2.2.2, hx.1, fun L hL h0 h1 h2 hmem ↦ ?_⟩
        rcases hx.2 ⟨L, hL⟩ with e | e | e | hn
        · exact h0 (by ext <;> [exact congrArg Prod.fst e; exact congrArg Prod.snd e])
        · exact h1 (by ext <;> [exact congrArg Prod.fst e; exact congrArg Prod.snd e])
        · exact h2 (by ext <;> [exact congrArg Prod.fst e; exact congrArg Prod.snd e])
        · exact hn hmem
      · intro t
        have ht : P_tri t.1 := by
          simpa only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
            not_not, mem_ofPred_eq] using t.2
        have h1 : ∀ L : linesOf ω,
            (L.1.angle, L.1.dist) = (t.1.1.angle, t.1.1.dist) ∨
              (L.1.angle, L.1.dist) = (t.1.2.1.angle, t.1.2.1.dist) ∨
              (L.1.angle, L.1.dist) = (t.1.2.2.angle, t.1.2.2.dist) ∨
              (L.1.angle, L.1.dist) ∉ triangleAllSidesHittingLines
                (lineInter (t.1.1.angle, t.1.1.dist) (t.1.2.1.angle, t.1.2.1.dist))
                (triVertex₂ (t.1.1.angle, t.1.1.dist) (t.1.2.1.angle, t.1.2.1.dist)
                  (t.1.2.2.angle, t.1.2.2.dist))
                (triVertex₃ (t.1.1.angle, t.1.1.dist) (t.1.2.1.angle, t.1.2.1.dist)
                  (t.1.2.2.angle, t.1.2.2.dist)) := by
          intro L
          by_cases h0 : L.1 = t.1.1
          · left; simp [h0]
          · by_cases h1' : L.1 = t.1.2.1
            · right; left; simp [h1']
            · by_cases h2' : L.1 = t.1.2.2
              · right; right; left; simp [h2']
              · right; right; right; exact ht.2.2.2.2 L.1 L.2 h0 h1' h2'
        have h2 : t.1 ∈ {t | P_tri t} := mem_ofPred_eq.mpr ht
        rw [hind_eq]
        simp only [ht.2.2.2.1, h1, h2, implies_true, and_self, ↓reduceIte]
    rw [htsum, tsum_ite_one_eq_encard]
  rw [← hbij.injOn.encard_image, hbij.image_eq] at hint_eq
  exact hint_eq.symm

end Papers.arxiv_2209_14121
