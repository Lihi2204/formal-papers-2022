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

public import Papers.arxiv_2209_14121.TypicalTriangle

import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic

/-!
# George (1987) Stochastic Construction and Equivalence with Palm Typical Cell

This module formalizes George (1987)'s stochastic construction of the typical cell
`Δ ∩ ⋂_{L ∈ X''} L⁺` (`Eq. (7)` in `Triangles_Final.tex:656-659`), characterizes exactly when the
constructed cell remains a triangle (`georgeTypicalCell_isTriangle_iff`), and proves that its
triangle probability equals both the triple-integral formula and the Palm typical-cell triangle
probability `triangleProb G` (`Eq. (6)` in `Triangles_Final.tex:322, 560-563`).

## Main declarations

* `Papers.arxiv_2209_14121.georgeThinnedLines`: the thinned line configuration `X''` removing
  lines hitting the first edge `[0, v₂]`.
* `Papers.arxiv_2209_14121.georgeTypicalCell`: George (1987)'s random polygon
  `Δ ∩ ⋂_{L ∈ X''} L⁺`.
* `Papers.arxiv_2209_14121.georgeTypicalCell_isTriangle_iff`: exact characterization
  `IsTriangle (georgeTypicalCell v₂ v₃ ω') ↔ ω' (triangleTwoSideHittingLines v₂ v₃ 0) = 0`.
* `Papers.arxiv_2209_14121.georgeTriangleProbWithIntensity`,
  `Papers.arxiv_2209_14121.georgeTriangleProb`,
  `Papers.arxiv_2209_14121.georgeTriangleProbWithIntensity_eq`,
  `Papers.arxiv_2209_14121.georgeTriangleProb_eq_triangleProb`: evaluation of George (1987)'s
  stochastic construction and proof of `Eq. (7) = Eq. (6)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2209_14121

/-- Thinned line configuration `X''` obtained by removing from `ω'` all lines hitting the first
segment `[0, v₂]` (`Triangles_Final.tex:655-659`). -/
@[expose] def georgeThinnedLines (v₂ : Plane2) (ω' : Measure (ℝ × ℝ)) : Set PlanarLine :=
  {L ∈ linesOf ω' | (L.angle, L.dist) ∉ segmentHittingLines 0 v₂}

lemma georgeThinnedLines_def (v₂ : Plane2) (ω' : Measure (ℝ × ℝ)) :
    georgeThinnedLines v₂ ω' =
      {L ∈ linesOf ω' | (L.angle, L.dist) ∉ segmentHittingLines 0 v₂} := rfl

/-- George (1987)'s stochastic-construction cell `Δ ∩ ⋂_{L ∈ X''} L⁺` for the triangle
`Δ = conv{0, v₂, v₃}` (`Eq. (7)`, `Triangles_Final.tex:656-659`). -/
@[expose] def georgeTypicalCell (v₂ v₃ : Plane2) (ω' : Measure (ℝ × ℝ)) : Set Plane2 :=
  typicalCellFromTriangle (convexHull ℝ ({0, v₂, v₃} : Set Plane2)) (georgeThinnedLines v₂ ω')

lemma georgeTypicalCell_def (v₂ v₃ : Plane2) (ω' : Measure (ℝ × ℝ)) :
    georgeTypicalCell v₂ v₃ ω' =
      typicalCellFromTriangle (convexHull ℝ ({0, v₂, v₃} : Set Plane2))
        (georgeThinnedLines v₂ ω') := rfl

private lemma segmentHittingLines_symm (a b : Plane2) :
    segmentHittingLines a b = segmentHittingLines b a := by
  ext p
  simp only [mem_segmentHittingLines_iff, uIcc_comm]

private lemma finite_hitting_closedBall_of_integerValued {ω' : Measure (ℝ × ℝ)}
    (hlf : IsLocallyFiniteMeasure ω') (hint : ω'.IsIntegerValued) (x : Plane2) (r : ℝ) :
    {L ∈ linesOf ω' | (lineSet L ∩ Metric.closedBall x r).Nonempty}.Finite := by
  let R : ℝ := ‖x‖ + max r 0
  let B : Set (ℝ × ℝ) := Icc 0 Real.pi ×ˢ Icc (-R) R
  have hB_lt : ω' B < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hsub : ∀ L ∈ {L ∈ linesOf ω' | (lineSet L ∩ Metric.closedBall x r).Nonempty},
      (L.angle, L.dist) ∈ B := by
    rintro L ⟨_, y, hyL, hyB⟩
    refine ⟨⟨L.angle_nonneg, L.angle_lt_pi.le⟩, ?_⟩
    have hnorm_y : ‖y‖ ≤ R := by
      have h1 : ‖y - x‖ ≤ r := mem_closedBall_iff_norm.mp hyB
      calc
        ‖y‖ = ‖x + (y - x)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + max r 0 := add_le_add le_rfl (h1.trans (le_max_left _ _))
    have hnorm_n : ‖normalVec L.angle‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [normalVec_def]
    rw [mem_lineSet_iff] at hyL
    refine abs_le.mp ?_
    rw [← hyL]
    calc
      |⟪y, normalVec L.angle⟫_ℝ| ≤ ‖y‖ * ‖normalVec L.angle‖ := abs_real_inner_le_norm _ _
      _ = ‖y‖ := by rw [hnorm_n, mul_one]
      _ ≤ R := hnorm_y
  have hdec := hint.eq_sum_smul_dirac (X := ℝ × ℝ)
  have hpt_ge : ∀ x : ω'.positiveSingletons, (x : ℝ × ℝ) ∈ B → 1 ≤ ω' {(x : ℝ × ℝ)} :=
    fun x hxB ↦ by
      have hx_ne : ω' {(x : ℝ × ℝ)} ≠ 0 := (Measure.mem_positiveSingletons_iff ω' x.1).mp x.2
      have hx_lt : ω' {(x : ℝ × ℝ)} < ⊤ :=
        lt_of_le_of_lt (measure_mono (singleton_subset_iff.mpr hxB)) hB_lt
      obtain ⟨n, hn⟩ := hint.exists_eq_natCast (measurableSet_singleton (x : ℝ × ℝ)) hx_lt
      rw [hn] at hx_ne ⊢
      have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ hx_ne (by simp [h])
      exact_mod_cast hn0
  have hB_eq : ω' B = ∑' x : ω'.positiveSingletons, ω' {x.1} * (Measure.dirac x.1 B) := by
    conv_lhs => rw [hdec]
    rw [Measure.sum_apply _ hB_meas]
    simp [smul_apply, smul_eq_mul]
  have hfin_supp : {x : ω'.positiveSingletons | (x : ℝ × ℝ) ∈ B}.Finite := by
    by_contra hinf
    obtain ⟨n, hn_top⟩ := ENNReal.exists_nat_gt hB_lt.ne
    obtain ⟨s, hs⟩ := @Infinite.exists_subset_card_eq _ (Set.infinite_coe_iff.mpr hinf) n
    let t : Finset ω'.positiveSingletons := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have ht_card : t.card = n := by simp [t, hs]
    have ht_le : (n : ℝ≥0∞) ≤ ω' B := by
      rw [hB_eq]
      calc
        (n : ℝ≥0∞) = ∑ x ∈ t, (1 : ℝ≥0∞) := by simp [ht_card]
        _ ≤ ∑ x ∈ t, ω' {x.1} * Measure.dirac x.1 B := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          simp only [t, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
          rcases hx with ⟨⟨x', hx'⟩, _, rfl⟩
          simp only [mem_ofPred_eq] at hx'
          rw [Measure.dirac_apply' _ hB_meas, indicator_of_mem hx', Pi.one_apply, mul_one]
          exact hpt_ge x' hx'
        _ ≤ ∑' x : ω'.positiveSingletons, ω' {x.1} * Measure.dirac x.1 B := sum_le_tsum t
    exact absurd (lt_of_le_of_lt ht_le hn_top) (lt_irrefl _)
  have hmap_inj : Set.InjOn (fun L : PlanarLine ↦ (L.angle, L.dist))
      {L ∈ linesOf ω' | (lineSet L ∩ Metric.closedBall x r).Nonempty} :=
    fun L₁ _ L₂ _ h ↦ PlanarLine.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine Set.Finite.of_finite_image ?_ hmap_inj
  refine (hfin_supp.image Subtype.val).subset ?_
  rintro q ⟨L, hL, rfl⟩
  refine ⟨⟨(L.angle, L.dist), (Measure.mem_positiveSingletons_iff ω' _).mpr hL.1⟩, ?_, rfl⟩
  exact hsub L hL

private lemma sum_three_eq_zero_of_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x + y + z = 0) : x = 0 ∧ y = 0 ∧ z = 0 :=
  ⟨by linarith only [hx, hy, hz, hsum],
   by linarith only [hx, hy, hz, hsum],
   by linarith only [hx, hy, hz, hsum]⟩

private lemma originHalfPlane_eps_step {v₂ v₃ : Plane2} {ω' : Measure (ℝ × ℝ)}
    (havoid : ∀ L ∈ linesOf ω', L.dist ≠ 0 ∧ v₂ ∉ lineSet L ∧ v₃ ∉ lineSet L)
    {L' : PlanarLine} (hL' : L' ∈ georgeThinnedLines v₂ ω') :
    ∃ δ > 0, δ ≤ (1 / 2 : ℝ) ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
      ε • v₃ ∈ originHalfPlane L' ∧ ((1 - ε) • v₂ + ε • v₃) ∈ originHalfPlane L' := by
  obtain ⟨hd', hv2_not', _⟩ := havoid L' hL'.1
  rw [mem_lineSet_iff] at hv2_not'
  have hv2_hp' : v₂ ∈ originHalfPlane L' :=
    mem_originHalfPlane_of_not_mem_segmentHittingLines hd' hL'.2
  rw [originHalfPlane_def] at hv2_hp' ⊢
  let c3 : ℝ := |⟪v₃, normalVec L'.angle⟫_ℝ| + |⟪v₂, normalVec L'.angle⟫_ℝ| + 1
  have hc3_pos : 0 < c3 := by positivity
  split_ifs at hv2_hp' ⊢ with h0
  · have hd_pos : 0 < L'.dist := lt_of_le_of_ne h0 hd'.symm
    have hv2_lt : ⟪v₂, normalVec L'.angle⟫_ℝ < L'.dist := lt_of_le_of_ne hv2_hp' hv2_not'
    let δ := min (1 / 2 : ℝ)
      (min (L'.dist / c3) ((L'.dist - ⟪v₂, normalVec L'.angle⟫_ℝ) / c3))
    refine ⟨δ, lt_min (by norm_num) (lt_min (div_pos hd_pos hc3_pos)
      (div_pos (sub_pos.mpr hv2_lt) hc3_pos)), min_le_left _ _, fun ε hε0 hεδ ↦ ?_⟩
    have h1 : ε ≤ L'.dist / c3 := hεδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ε ≤ (L'.dist - ⟪v₂, normalVec L'.angle⟫_ℝ) / c3 :=
      hεδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hle1 : ε * ⟪v₃, normalVec L'.angle⟫_ℝ ≤ L'.dist := by
      have hcv : |⟪v₃, normalVec L'.angle⟫_ℝ| ≤ c3 := by
        dsimp only [c3]; linarith [abs_nonneg ⟪v₂, normalVec L'.angle⟫_ℝ]
      have := mul_le_mul_of_nonneg_left hcv hε0
      nlinarith [le_abs_self ⟪v₃, normalVec L'.angle⟫_ℝ, (le_div_iff₀ hc3_pos).mp h1]
    have hle2 : (1 - ε) * ⟪v₂, normalVec L'.angle⟫_ℝ +
        ε * ⟪v₃, normalVec L'.angle⟫_ℝ ≤ L'.dist := by
      have hdif : ⟪v₃, normalVec L'.angle⟫_ℝ - ⟪v₂, normalVec L'.angle⟫_ℝ ≤ c3 := by
        dsimp only [c3]
        linarith [le_abs_self ⟪v₃, normalVec L'.angle⟫_ℝ,
          neg_le_abs ⟪v₂, normalVec L'.angle⟫_ℝ]
      have := mul_le_mul_of_nonneg_left hdif hε0
      nlinarith [(le_div_iff₀ hc3_pos).mp h2]
    refine ⟨?_, ?_⟩
    · change ⟪ε • v₃, normalVec L'.angle⟫_ℝ ≤ L'.dist
      simpa [inner_smul_left] using hle1
    · change ⟪(1 - ε) • v₂ + ε • v₃, normalVec L'.angle⟫_ℝ ≤ L'.dist
      simpa [inner_add_left, inner_smul_left] using hle2
  · have hd_neg : L'.dist < 0 := lt_of_le_of_ne (le_of_not_ge h0) hd'
    have hv2_gt : L'.dist < ⟪v₂, normalVec L'.angle⟫_ℝ :=
      lt_of_le_of_ne hv2_hp' (Ne.symm hv2_not')
    let δ := min (1 / 2 : ℝ)
      (min ((-L'.dist) / c3) ((⟪v₂, normalVec L'.angle⟫_ℝ - L'.dist) / c3))
    refine ⟨δ, lt_min (by norm_num) (lt_min (div_pos (neg_pos.mpr hd_neg) hc3_pos)
      (div_pos (sub_pos.mpr hv2_gt) hc3_pos)), min_le_left _ _, fun ε hε0 hεδ ↦ ?_⟩
    have h1 : ε ≤ (-L'.dist) / c3 := hεδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ε ≤ (⟪v₂, normalVec L'.angle⟫_ℝ - L'.dist) / c3 :=
      hεδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hge1 : L'.dist ≤ ε * ⟪v₃, normalVec L'.angle⟫_ℝ := by
      have hcv : |⟪v₃, normalVec L'.angle⟫_ℝ| ≤ c3 := by
        dsimp only [c3]; linarith [abs_nonneg ⟪v₂, normalVec L'.angle⟫_ℝ]
      have := mul_le_mul_of_nonneg_left hcv hε0
      nlinarith [neg_le_abs ⟪v₃, normalVec L'.angle⟫_ℝ, (le_div_iff₀ hc3_pos).mp h1]
    have hge2 : L'.dist ≤ (1 - ε) * ⟪v₂, normalVec L'.angle⟫_ℝ +
        ε * ⟪v₃, normalVec L'.angle⟫_ℝ := by
      have hdif : ⟪v₂, normalVec L'.angle⟫_ℝ - ⟪v₃, normalVec L'.angle⟫_ℝ ≤ c3 := by
        dsimp only [c3]
        linarith [le_abs_self ⟪v₂, normalVec L'.angle⟫_ℝ,
          neg_le_abs ⟪v₃, normalVec L'.angle⟫_ℝ]
      have := mul_le_mul_of_nonneg_left hdif hε0
      nlinarith [(le_div_iff₀ hc3_pos).mp h2]
    refine ⟨?_, ?_⟩
    · change L'.dist ≤ ⟪ε • v₃, normalVec L'.angle⟫_ℝ
      simpa [inner_smul_left] using hge1
    · change L'.dist ≤ ⟪(1 - ε) • v₂ + ε • v₃, normalVec L'.angle⟫_ℝ
      simpa [inner_add_left, inner_smul_left] using hge2

private lemma georgeTypicalCell_twoSide_zero_of_isTriangle {v₂ v₃ : Plane2}
    {ω' : Measure (ℝ × ℝ)} (hnc : ¬ Collinear ℝ ({0, v₂, v₃} : Set Plane2))
    (hlf : IsLocallyFiniteMeasure ω') (hint : ω'.IsIntegerValued)
    (havoid : ∀ L ∈ linesOf ω', L.dist ≠ 0 ∧ v₂ ∉ lineSet L ∧ v₃ ∉ lineSet L)
    (htri : IsTriangle (georgeTypicalCell v₂ v₃ ω')) :
    ω' (triangleTwoSideHittingLines v₂ v₃ 0) = 0 := by
  let S := triangleTwoSideHittingLines v₂ v₃ 0
  let Δ := convexHull ℝ ({0, v₂, v₃} : Set Plane2)
  let K := georgeTypicalCell v₂ v₃ ω'
  have hv_mem_hp : ∀ L ∈ georgeThinnedLines v₂ ω',
      (0 : Plane2) ∈ originHalfPlane L ∧ v₂ ∈ originHalfPlane L := fun L hL ↦
    ⟨zero_mem_originHalfPlane L,
      mem_originHalfPlane_of_not_mem_segmentHittingLines (havoid L hL.1).1 hL.2⟩
  by_contra hne
  have hdec := hint.eq_sum_smul_dirac (X := ℝ × ℝ)
  have hS_meas : MeasurableSet S := measurableSet_triangleTwoSideHittingLines v₂ v₃ 0
  have hS_eq : ω' S = ∑' x : ω'.positiveSingletons, ω' {x.1} * Measure.dirac x.1 S := by
    conv_lhs => rw [hdec]
    rw [Measure.sum_apply _ hS_meas]
    simp [smul_apply, smul_eq_mul]
  rw [hS_eq] at hne
  obtain ⟨x, hx_ne⟩ : ∃ x : ω'.positiveSingletons,
      ω' {x.1} * Measure.dirac x.1 S ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (tsum_eq_zero_iff.mpr hall)
  have hx_S : x.1 ∈ S := by
    by_contra hnot
    simp [Measure.dirac_apply' _ hS_meas, hnot] at hx_ne
  have hx_Ico : x.1.1 ∈ Ico 0 Real.pi := hx_S.1.1.1
  let L : PlanarLine := ⟨x.1.1, hx_Ico.1, hx_Ico.2, x.1.2⟩
  have hL_mem : L ∈ linesOf ω' := (Measure.mem_positiveSingletons_iff ω' x.1).mp x.2
  have hL_S : (L.angle, L.dist) ∈ S := hx_S
  have hL_thin : L ∈ georgeThinnedLines v₂ ω' := ⟨hL_mem, hL_S.2⟩
  have hv3_not_hp : v₃ ∉ originHalfPlane L := by
    have h03 : (L.angle, L.dist) ∈ segmentHittingLines 0 v₃ := by
      rw [segmentHittingLines_symm]
      exact hL_S.1.2
    rw [mem_segmentHittingLines_iff, inner_zero_left] at h03
    obtain ⟨hd0, _, hv3_not⟩ := havoid L hL_mem
    rw [mem_lineSet_iff] at hv3_not
    rw [originHalfPlane_def]
    split_ifs with h0
    · have hd_pos : 0 < L.dist := lt_of_le_of_ne h0 hd0.symm
      change ¬ ⟪v₃, normalVec L.angle⟫_ℝ ≤ L.dist
      intro hle
      have hmem := h03.2
      have hle_max : L.dist ≤ max (0 : ℝ) ⟪v₃, normalVec L.angle⟫_ℝ := hmem.2
      rcases max_choice (0 : ℝ) ⟪v₃, normalVec L.angle⟫_ℝ with hmax | hmax
      · rw [hmax] at hle_max; linarith
      · rw [hmax] at hle_max; exact hv3_not (le_antisymm hle hle_max)
    · have hd_neg : L.dist < 0 := lt_of_le_of_ne (le_of_not_ge h0) hd0
      change ¬ L.dist ≤ ⟪v₃, normalVec L.angle⟫_ℝ
      intro hle
      have hmem := h03.2
      have hmin_le : min (0 : ℝ) ⟪v₃, normalVec L.angle⟫_ℝ ≤ L.dist := hmem.1
      rcases min_choice (0 : ℝ) ⟪v₃, normalVec L.angle⟫_ℝ with hmin | hmin
      · rw [hmin] at hmin_le; linarith
      · rw [hmin] at hmin_le; exact hv3_not (le_antisymm hmin_le hle)
  have hv3_not_K : v₃ ∉ K := by
    intro hv3K
    change v₃ ∈ Δ ∩ ⋂ L' ∈ georgeThinnedLines v₂ ω', originHalfPlane L' at hv3K
    exact hv3_not_hp (mem_iInter₂.mp hv3K.2 L hL_thin)
  let R : ℝ := max ‖v₂‖ ‖v₃‖ + 1
  let F_fin : Set PlanarLine :=
    {L' ∈ linesOf ω' | (lineSet L' ∩ Metric.closedBall 0 R).Nonempty}
  have hF_finite : F_fin.Finite := finite_hitting_closedBall_of_integerValued hlf hint 0 R
  have hΔ_sub_ball : Δ ⊆ Metric.closedBall 0 R := by
    refine convexHull_min ?_ (convex_closedBall 0 R)
    intro y hy
    rw [mem_closedBall_zero_iff]
    rcases hy with rfl | hy | hy
    · simp only [norm_zero]; dsimp only [R]; positivity
    · rw [hy]; exact (le_max_left ‖v₂‖ ‖v₃‖).trans (by linarith)
    · rw [hy]; exact (le_max_right ‖v₂‖ ‖v₃‖).trans (by linarith)
  have hdelta_L : ∀ L' : PlanarLine, L' ∈ georgeThinnedLines v₂ ω' →
      ∃ δ > 0, δ ≤ (1 / 2 : ℝ) ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
        ε • v₃ ∈ originHalfPlane L' ∧ ((1 - ε) • v₂ + ε • v₃) ∈ originHalfPlane L' :=
    fun L' hL' ↦ originHalfPlane_eps_step havoid hL'
  classical
  let δ : PlanarLine → ℝ := fun L' ↦
    if h : L' ∈ georgeThinnedLines v₂ ω' then (hdelta_L L' h).choose else 1 / 2
  let S_ε : Finset ℝ := insert (1 / 2 : ℝ) (hF_finite.toFinset.image δ)
  let ε : ℝ := S_ε.min' (Finset.insert_nonempty _ _)
  have hε0 : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · norm_num
    · rcases Finset.mem_image.mp hr with ⟨L', hL', rfl⟩
      by_cases hth : L' ∈ georgeThinnedLines v₂ ω'
      · simp only [δ, hth, ↓reduceDIte]; exact (hdelta_L L' hth).choose_spec.1
      · simp only [δ, hth, ↓reduceDIte]; norm_num
  have hε_half : ε ≤ 1 / 2 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hε_mem : ∀ L' ∈ georgeThinnedLines v₂ ω',
      ε • v₃ ∈ originHalfPlane L' ∧ ((1 - ε) • v₂ + ε • v₃) ∈ originHalfPlane L' := by
    intro L' hL'
    by_cases hF : L' ∈ F_fin
    · have hle_δ : ε ≤ δ L' := Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hF_finite.mem_toFinset.mpr hF)))
      simp only [δ, hL', ↓reduceDIte] at hle_δ
      exact (hdelta_L L' hL').choose_spec.2.2 ε hε0.le hle_δ
    · have hdisj : Disjoint (lineSet L') (Metric.closedBall 0 R) :=
        Set.disjoint_left.mpr fun y hyL hyB ↦ hF ⟨hL'.1, y, hyL, hyB⟩
      have h0Δ : (0 : Plane2) ∈ Δ :=
        subset_convexHull ℝ ({0, v₂, v₃} : Set Plane2) (by simp)
      have hΔ_hp : ∀ y ∈ Δ, y ∈ originHalfPlane L' := fun y hyΔ ↦ by
        obtain ⟨hd', _, _⟩ := havoid L' hL'.1
        rw [originHalfPlane_def]
        split_ifs with h0
        · have hd_pos : 0 < L'.dist := lt_of_le_of_ne h0 hd'.symm
          change ⟪y, normalVec L'.angle⟫_ℝ ≤ L'.dist
          by_contra! hgt
          let t : ℝ := L'.dist / ⟪y, normalVec L'.angle⟫_ℝ
          have ht0 : 0 ≤ t := (div_pos hd_pos (hd_pos.trans hgt)).le
          have ht1 : t ≤ 1 := (div_le_one (hd_pos.trans hgt)).mpr hgt.le
          have hty_Δ : t • y ∈ Δ := by
            simpa using (convex_convexHull ℝ ({0, v₂, v₃} : Set Plane2))
              h0Δ hyΔ (sub_nonneg.mpr ht1) ht0 (by ring)
          have hty_L : t • y ∈ lineSet L' := by
            rw [mem_lineSet_iff, inner_smul_left, conj_trivial]
            dsimp only [t]; field_simp [(hd_pos.trans hgt).ne']
          exact Set.disjoint_left.mp hdisj hty_L (hΔ_sub_ball hty_Δ)
        · have hd_neg : L'.dist < 0 := lt_of_le_of_ne (le_of_not_ge h0) hd'
          change L'.dist ≤ ⟪y, normalVec L'.angle⟫_ℝ
          by_contra! hlt
          let t : ℝ := L'.dist / ⟪y, normalVec L'.angle⟫_ℝ
          have ht0 : 0 ≤ t := (div_pos_of_neg_of_neg hd_neg (hlt.trans hd_neg)).le
          have ht1 : t ≤ 1 := by
            rw [div_le_one_of_neg (hlt.trans hd_neg)]; exact hlt.le
          have hty_Δ : t • y ∈ Δ := by
            simpa using (convex_convexHull ℝ ({0, v₂, v₃} : Set Plane2))
              h0Δ hyΔ (sub_nonneg.mpr ht1) ht0 (by ring)
          have hty_L : t • y ∈ lineSet L' := by
            rw [mem_lineSet_iff, inner_smul_left, conj_trivial]
            dsimp only [t]; field_simp [(hlt.trans hd_neg).ne]
          exact Set.disjoint_left.mp hdisj hty_L (hΔ_sub_ball hty_Δ)
      refine ⟨hΔ_hp (ε • v₃) ?_, hΔ_hp ((1 - ε) • v₂ + ε • v₃) ?_⟩
      · exact mem_convexHull_triple_iff.mpr ⟨1 - ε, 0, ε, by linarith, le_rfl, hε0.le,
          by ring, by simp⟩
      · exact mem_convexHull_triple_iff.mpr ⟨0, 1 - ε, ε, le_rfl, by linarith, hε0.le,
          by ring, by simp⟩
  let a : Plane2 := ε • v₃
  let b : Plane2 := (1 - ε) • v₂ + ε • v₃
  have h0K : (0 : Plane2) ∈ K :=
    ⟨subset_convexHull ℝ _ (by simp), mem_iInter₂.mpr fun L' hL' ↦ (hv_mem_hp L' hL').1⟩
  have hv2K : v₂ ∈ K :=
    ⟨subset_convexHull ℝ _ (by simp), mem_iInter₂.mpr fun L' hL' ↦ (hv_mem_hp L' hL').2⟩
  have haK : a ∈ K :=
    ⟨mem_convexHull_triple_iff.mpr ⟨1 - ε, 0, ε, by linarith, le_rfl, hε0.le, by ring,
      by simp [a]⟩, mem_iInter₂.mpr fun L' hL' ↦ (hε_mem L' hL').1⟩
  have hbK : b ∈ K :=
    ⟨mem_convexHull_triple_iff.mpr ⟨0, 1 - ε, ε, le_rfl, by linarith, hε0.le, by ring,
      by simp [b]⟩, mem_iInter₂.mpr fun L' hL' ↦ (hε_mem L' hL').2⟩
  have hK_sub_Δ : K ⊆ Δ := inter_subset_left
  let det : ℝ := v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0
  have hdet : det ≠ 0 := by
    intro hdet0
    apply hnc
    by_cases hv2_0 : v₂ = 0
    · rw [hv2_0]
      simpa [insert_eq_of_mem] using collinear_pair ℝ (0 : Plane2) v₃
    · have hcol : ∃ r : ℝ, v₃ = r • v₂ := by
        by_cases h0 : v₂ 0 ≠ 0
        · refine ⟨v₃ 0 / v₂ 0, PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
          · simp; field_simp [h0]
          · simp; field_simp [h0]; linarith [hdet0]
        · have h1 : v₂ 1 ≠ 0 := fun hv21 ↦ hv2_0 (PiLp.ext (Fin.forall_fin_two.mpr
            ⟨not_not.mp h0, hv21⟩))
          refine ⟨v₃ 1 / v₂ 1, PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
          · simp; field_simp [h1]; linarith [hdet0]
          · simp; field_simp [h1]
      obtain ⟨r, rfl⟩ := hcol
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨0, v₂, fun y hy ↦ ?_⟩
      rcases hy with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨r, by simp⟩
  have hv2_ne0 : v₂ ≠ 0 := fun hv20 ↦ by simp [det, hv20] at hdet
  let α₂ : Plane2 → ℝ := fun x ↦ (x 0 * v₃ 1 - x 1 * v₃ 0) / det
  let α₃ : Plane2 → ℝ := fun x ↦ (v₂ 0 * x 1 - v₂ 1 * x 0) / det
  have hdecomp : ∀ x : Plane2, x = α₂ x • v₂ + α₃ x • v₃ := fun x ↦ by
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α₂, α₃]
      field_simp [hdet]; dsimp only [det]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α₂, α₃]
      field_simp [hdet]; dsimp only [det]; ring
  have hα₂_v₂ : α₂ v₂ = 1 := by simp [α₂, det, div_self hdet]
  have hα₃_v₂ : α₃ v₂ = 0 := by
    dsimp only [α₃]; rw [mul_comm (v₂ 0) (v₂ 1), sub_self, zero_div]
  have hα₂_v₃ : α₂ v₃ = 0 := by
    dsimp only [α₂]; rw [mul_comm (v₃ 0) (v₃ 1), sub_self, zero_div]
  have hα₃_v₃ : α₃ v₃ = 1 := by simp [α₃, det, div_self hdet]
  have hα₂_add : ∀ x y : Plane2, α₂ (x + y) = α₂ x + α₂ y := fun x y ↦ by
    simp only [α₂, PiLp.add_apply]; ring
  have hα₃_add : ∀ x y : Plane2, α₃ (x + y) = α₃ x + α₃ y := fun x y ↦ by
    simp only [α₃, PiLp.add_apply]; ring
  have hα₂_smul : ∀ (c : ℝ) (x : Plane2), α₂ (c • x) = c * α₂ x := fun c x ↦ by
    simp only [α₂, PiLp.smul_apply, smul_eq_mul]; ring
  have hα₃_smul : ∀ (c : ℝ) (x : Plane2), α₃ (c • x) = c * α₃ x := fun c x ↦ by
    simp only [α₃, PiLp.smul_apply, smul_eq_mul]; ring
  have hα_Δ : ∀ x ∈ Δ, 0 ≤ α₂ x ∧ 0 ≤ α₃ x ∧ α₂ x + α₃ x ≤ 1 := by
    intro x hx
    obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcsum, rfl⟩ := mem_convexHull_triple_iff.mp hx
    have h2 : α₂ (c₀ • (0 : Plane2) + c₁ • v₂ + c₂ • v₃) = c₁ := by
      simp [hα₂_add, hα₂_smul, hα₂_v₂, hα₂_v₃, α₂]
    have h3 : α₃ (c₀ • (0 : Plane2) + c₁ • v₂ + c₂ • v₃) = c₂ := by
      simp [hα₃_add, hα₃_smul, hα₃_v₂, hα₃_v₃, α₃]
    rw [h2, h3]
    exact ⟨hc₁, hc₂, by linarith only [hc₀, hcsum]⟩
  obtain ⟨u₁, u₂, u₃, _, hK_eq⟩ := htri
  have hK_eq' : K = convexHull ℝ ({u₁, u₂, u₃} : Set Plane2) := hK_eq
  have hu_Δ : u₁ ∈ Δ ∧ u₂ ∈ Δ ∧ u₃ ∈ Δ :=
    ⟨hK_sub_Δ (hK_eq' ▸ subset_convexHull ℝ _ (by simp)),
     hK_sub_Δ (hK_eq' ▸ subset_convexHull ℝ _ (by simp)),
     hK_sub_Δ (hK_eq' ▸ subset_convexHull ℝ _ (by simp))⟩
  have h0_mem : (0 : Plane2) = u₁ ∨ 0 = u₂ ∨ 0 = u₃ := by
    rw [hK_eq'] at h0K
    obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, htsum, ht0⟩ := mem_convexHull_triple_iff.mp h0K
    have h2sum : t₁ * α₂ u₁ + t₂ * α₂ u₂ + t₃ * α₂ u₃ = 0 := by
      have := congrArg α₂ ht0
      simpa [hα₂_add, hα₂_smul, α₂] using this
    have h3sum : t₁ * α₃ u₁ + t₂ * α₃ u₂ + t₃ * α₃ u₃ = 0 := by
      have := congrArg α₃ ht0
      simpa [hα₃_add, hα₃_smul, α₃] using this
    have hα1 := hα_Δ u₁ hu_Δ.1
    have hα2 := hα_Δ u₂ hu_Δ.2.1
    have hα3 := hα_Δ u₃ hu_Δ.2.2
    have hpick : ∀ t : ℝ, ∀ u ∈ Δ, 0 < t → t * α₂ u = 0 → t * α₃ u = 0 →
        (0 : Plane2) = u := by
      intro t u _ htpos htu2 htu3
      have h2z : α₂ u = 0 := (mul_eq_zero.mp htu2).resolve_left htpos.ne'
      have h3z : α₃ u = 0 := (mul_eq_zero.mp htu3).resolve_left htpos.ne'
      rw [hdecomp u, h2z, h3z, zero_smul, zero_smul, add_zero]
    have hprod2 : t₁ * α₂ u₁ = 0 ∧ t₂ * α₂ u₂ = 0 ∧ t₃ * α₂ u₃ = 0 :=
      sum_three_eq_zero_of_nonneg (mul_nonneg ht₁ hα1.1) (mul_nonneg ht₂ hα2.1)
        (mul_nonneg ht₃ hα3.1) h2sum
    have hprod3 : t₁ * α₃ u₁ = 0 ∧ t₂ * α₃ u₂ = 0 ∧ t₃ * α₃ u₃ = 0 :=
      sum_three_eq_zero_of_nonneg (mul_nonneg ht₁ hα1.2.1) (mul_nonneg ht₂ hα2.2.1)
        (mul_nonneg ht₃ hα3.2.1) h3sum
    by_cases ht1p : 0 < t₁
    · exact Or.inl (hpick t₁ u₁ hu_Δ.1 ht1p hprod2.1 hprod3.1)
    · by_cases ht2p : 0 < t₂
      · exact Or.inr (Or.inl (hpick t₂ u₂ hu_Δ.2.1 ht2p hprod2.2.1 hprod3.2.1))
      · have ht3p : 0 < t₃ := by linarith only [not_lt.mp ht1p, not_lt.mp ht2p, htsum]
        exact Or.inr (Or.inr (hpick t₃ u₃ hu_Δ.2.2 ht3p hprod2.2.2 hprod3.2.2))
  have hv2_mem : v₂ = u₁ ∨ v₂ = u₂ ∨ v₂ = u₃ := by
    rw [hK_eq'] at hv2K
    obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, htsum, htv2⟩ := mem_convexHull_triple_iff.mp hv2K
    have h2sum : t₁ * α₂ u₁ + t₂ * α₂ u₂ + t₃ * α₂ u₃ = 1 := by
      have := congrArg α₂ htv2
      simpa [hα₂_add, hα₂_smul, hα₂_v₂] using this
    have hα1 := hα_Δ u₁ hu_Δ.1
    have hα2 := hα_Δ u₂ hu_Δ.2.1
    have hα3 := hα_Δ u₃ hu_Δ.2.2
    have hpick : ∀ t : ℝ, ∀ u ∈ Δ, 0 < t → t * (1 - α₂ u) = 0 → v₂ = u := by
      intro t u huΔ htpos htu
      have h21 : α₂ u = 1 := by linarith only [(mul_eq_zero.mp htu).resolve_left htpos.ne']
      have h30 : α₃ u = 0 := by linarith only [h21, (hα_Δ u huΔ).2.1, (hα_Δ u huΔ).2.2]
      rw [hdecomp u, h21, h30, one_smul, zero_smul, add_zero]
    have hrem : t₁ * (1 - α₂ u₁) + t₂ * (1 - α₂ u₂) + t₃ * (1 - α₂ u₃) = 0 := by
      linarith only [htsum, h2sum]
    have hprod : t₁ * (1 - α₂ u₁) = 0 ∧ t₂ * (1 - α₂ u₂) = 0 ∧ t₃ * (1 - α₂ u₃) = 0 :=
      sum_three_eq_zero_of_nonneg
        (mul_nonneg ht₁ (by linarith only [hα1.2.2, hα1.2.1]))
        (mul_nonneg ht₂ (by linarith only [hα2.2.2, hα2.2.1]))
        (mul_nonneg ht₃ (by linarith only [hα3.2.2, hα3.2.1])) hrem
    by_cases ht1p : 0 < t₁
    · exact Or.inl (hpick t₁ u₁ hu_Δ.1 ht1p hprod.1)
    · by_cases ht2p : 0 < t₂
      · exact Or.inr (Or.inl (hpick t₂ u₂ hu_Δ.2.1 ht2p hprod.2.1))
      · have ht3p : 0 < t₃ := by linarith only [not_lt.mp ht1p, not_lt.mp ht2p, htsum]
        exact Or.inr (Or.inr (hpick t₃ u₃ hu_Δ.2.2 ht3p hprod.2.2))
  obtain ⟨w, hwK, hK_eq_w⟩ : ∃ w ∈ Δ, K = convexHull ℝ ({0, v₂, w} : Set Plane2) := by
    have hperm_ab : ∀ x y z : Plane2, ({x, y, z} : Set Plane2) = {y, x, z} :=
      fun _ _ _ ↦ Set.insert_comm _ _ _
    have hperm_bc : ∀ x y z : Plane2, ({x, y, z} : Set Plane2) = {x, z, y} :=
      fun _ y z ↦ by rw [Set.pair_comm y z]
    rcases h0_mem with h0 | h0 | h0 <;> rcases hv2_mem with h2 | h2 | h2
    · exact absurd (h2.trans h0.symm) hv2_ne0
    · exact ⟨u₃, hu_Δ.2.2, by rw [hK_eq', ← h0, ← h2]⟩
    · refine ⟨u₂, hu_Δ.2.1, ?_⟩
      rw [hK_eq', ← h0, ← h2, hperm_bc]
    · refine ⟨u₃, hu_Δ.2.2, ?_⟩
      rw [hK_eq', ← h0, ← h2, hperm_ab]
    · exact absurd (h2.trans h0.symm) hv2_ne0
    · refine ⟨u₁, hu_Δ.1, ?_⟩
      rw [hK_eq', ← h0, ← h2, hperm_ab, hperm_bc]
    · refine ⟨u₂, hu_Δ.2.1, ?_⟩
      rw [hK_eq', ← h0, ← h2, hperm_bc, hperm_ab]
    · refine ⟨u₁, hu_Δ.1, ?_⟩
      rw [hK_eq', ← h0, ← h2, hperm_bc, hperm_ab, hperm_bc]
    · exact absurd (h2.trans h0.symm) hv2_ne0
  have hw_α := hα_Δ w hwK
  have hα2_w : α₂ w = 0 := by
    rw [hK_eq_w] at haK
    obtain ⟨s₀, s₂, sw, hs₀, hs₂, hsw, hssum, hsa⟩ := mem_convexHull_triple_iff.mp haK
    have h3 : sw * α₃ w = ε := by
      have := congrArg α₃ hsa
      simpa [a, hα₃_add, hα₃_smul, hα₃_v₂, hα₃_v₃, α₃] using this
    have h2 : s₂ + sw * α₂ w = 0 := by
      have := congrArg α₂ hsa
      simpa [a, hα₂_add, hα₂_smul, hα₂_v₂, hα₂_v₃, α₂] using this
    have hsw_pos : 0 < sw := by
      by_contra! hle
      have hsw0 : sw = 0 := le_antisymm hle hsw
      rw [hsw0, zero_mul] at h3
      exact absurd h3 hε0.ne
    have hmul0 : sw * α₂ w = 0 :=
      (sum_three_eq_zero_of_nonneg hs₂ (mul_nonneg hsw hw_α.1) le_rfl
        (by linarith only [h2])).2.1
    exact (mul_eq_zero.mp hmul0).resolve_left hsw_pos.ne'
  have hα3_w : α₃ w = 1 := by
    rw [hK_eq_w] at hbK
    obtain ⟨r₀, r₂, rw', hr₀, hr₂, hrw, hrsum, hrb⟩ := mem_convexHull_triple_iff.mp hbK
    have h3 : rw' * α₃ w = ε := by
      have := congrArg α₃ hrb
      simpa [b, hα₃_add, hα₃_smul, hα₃_v₂, hα₃_v₃, α₃] using this
    have h2 : r₂ + rw' * α₂ w = 1 - ε := by
      have := congrArg α₂ hrb
      simpa [b, hα₂_add, hα₂_smul, hα₂_v₂, hα₂_v₃, α₂] using this
    have hrw_pos : 0 < rw' := by
      by_contra! hle
      have hrw0 : rw' = 0 := le_antisymm hle hrw
      rw [hrw0, zero_mul] at h3
      exact absurd h3 hε0.ne
    rw [hα2_w, mul_zero, add_zero] at h2
    have hsum1 : r₀ + rw' * (1 - α₃ w) = 0 := by linarith only [hrsum, h2, h3]
    have hmul0 : rw' * (1 - α₃ w) = 0 :=
      (sum_three_eq_zero_of_nonneg hr₀
        (mul_nonneg hrw (by linarith only [hw_α.2.2, hw_α.1])) le_rfl
        (by linarith only [hsum1])).2.1
    have h1m : 1 - α₃ w = 0 := (mul_eq_zero.mp hmul0).resolve_left hrw_pos.ne'
    linarith only [h1m]
  have hw_eq_v3 : w = v₃ := by rw [hdecomp w, hα2_w, hα3_w, zero_smul, one_smul, zero_add]
  have hv3_in_K : v₃ ∈ K := by
    rw [hK_eq_w, ← hw_eq_v3]
    exact subset_convexHull ℝ _ (by simp)
  exact hv3_not_K hv3_in_K

/-- Exact characterization of when George (1987)'s stochastic construction
`georgeTypicalCell v₂ v₃ ω'` yields a triangle: it is a triangle if and only if no line of `ω'`
meets sides `[v₂, v₃]` and `[v₃, 0]` without hitting `[0, v₂]`
(`Eq. (7)`, `Triangles_Final.tex:656-659`). -/
theorem georgeTypicalCell_isTriangle_iff {v₂ v₃ : Plane2} {ω' : Measure (ℝ × ℝ)}
    (hnc : ¬ Collinear ℝ ({0, v₂, v₃} : Set Plane2))
    (hlf : IsLocallyFiniteMeasure ω') (hint : ω'.IsIntegerValued)
    (havoid : ∀ L ∈ linesOf ω', L.dist ≠ 0 ∧ v₂ ∉ lineSet L ∧ v₃ ∉ lineSet L) :
    IsTriangle (georgeTypicalCell v₂ v₃ ω') ↔ ω' (triangleTwoSideHittingLines v₂ v₃ 0) = 0 := by
  let S := triangleTwoSideHittingLines v₂ v₃ 0
  let Δ := convexHull ℝ ({0, v₂, v₃} : Set Plane2)
  let K := georgeTypicalCell v₂ v₃ ω'
  have hnot_mem_S_of_zero : ω' S = 0 → ∀ L ∈ linesOf ω', (L.angle, L.dist) ∉ S :=
    fun h0 L hL hmem ↦ hL (le_antisymm ((measure_mono (singleton_subset_iff.mpr hmem)).trans h0.le)
      bot_le)
  have hv_mem_hp : ∀ L ∈ georgeThinnedLines v₂ ω',
      (0 : Plane2) ∈ originHalfPlane L ∧ v₂ ∈ originHalfPlane L := fun L hL ↦
    ⟨zero_mem_originHalfPlane L,
      mem_originHalfPlane_of_not_mem_segmentHittingLines (havoid L hL.1).1 hL.2⟩
  constructor
  · exact georgeTypicalCell_twoSide_zero_of_isTriangle hnc hlf hint havoid
  · intro h0
    have havoid_full : ∀ L ∈ georgeThinnedLines v₂ ω',
        L.dist ≠ 0 ∧ (L.angle, L.dist) ∉ segmentHittingLines 0 v₂ ∧
          (L.angle, L.dist) ∉ segmentHittingLines 0 v₃ := by
      intro L hL
      refine ⟨(havoid L hL.1).1, hL.2, fun h03 ↦ ?_⟩
      have hv30 : (L.angle, L.dist) ∈ segmentHittingLines v₃ 0 := by
        rw [segmentHittingLines_symm]; exact h03
      obtain ⟨hd, hv2_not, hv3_not⟩ := havoid L hL.1
      rw [mem_lineSet_iff] at hv2_not hv3_not
      have hnotS : (L.angle, L.dist) ∉ S := hnot_mem_S_of_zero h0 L hL.1
      have h23_not : (L.angle, L.dist) ∉ segmentHittingLines v₂ v₃ := fun h23 ↦
        hnotS ⟨⟨h23, hv30⟩, hL.2⟩
      rw [mem_segmentHittingLines_iff, inner_zero_left] at h03
      rw [mem_segmentHittingLines_iff] at h23_not
      have h2_not : (L.angle, L.dist) ∉ segmentHittingLines 0 v₂ := hL.2
      rw [mem_segmentHittingLines_iff, inner_zero_left] at h2_not
      have hIco : L.angle ∈ Ico 0 Real.pi := ⟨L.angle_nonneg, L.angle_lt_pi⟩
      have hnu02 : L.dist ∉ uIcc 0 ⟪v₂, normalVec L.angle⟫_ℝ := fun h ↦ h2_not ⟨hIco, h⟩
      have hnu23 : L.dist ∉ uIcc ⟪v₂, normalVec L.angle⟫_ℝ ⟪v₃, normalVec L.angle⟫_ℝ :=
        fun h ↦ h23_not ⟨hIco, h⟩
      have h03' := h03.2
      rcases lt_or_gt_of_ne hd with hneg | hpos
      · have hv2_gt : L.dist < ⟪v₂, normalVec L.angle⟫_ℝ := by
          by_contra! hle
          exact hnu02 (uIcc_of_ge (hle.trans hneg.le) ▸ ⟨hle, hneg.le⟩)
        have hv3_lt : ⟪v₃, normalVec L.angle⟫_ℝ < L.dist := by
          rcases min_choice (0 : ℝ) ⟪v₃, normalVec L.angle⟫_ℝ with hmin | hmin
          · have h1 := h03'.1; rw [hmin] at h1; linarith
          · have h1 := h03'.1; rw [hmin] at h1; exact lt_of_le_of_ne h1 hv3_not
        exact hnu23 (uIcc_of_ge (hv3_lt.le.trans hv2_gt.le) ▸ ⟨hv3_lt.le, hv2_gt.le⟩)
      · have hv2_lt : ⟪v₂, normalVec L.angle⟫_ℝ < L.dist := by
          by_contra! hle
          exact hnu02 (uIcc_of_le (hpos.le.trans hle) ▸ ⟨hpos.le, hle⟩)
        have hv3_gt : L.dist < ⟪v₃, normalVec L.angle⟫_ℝ := by
          rcases max_choice (0 : ℝ) ⟪v₃, normalVec L.angle⟫_ℝ with hmax | hmax
          · have h2 := h03'.2; rw [hmax] at h2; linarith
          · have h2 := h03'.2; rw [hmax] at h2; exact lt_of_le_of_ne h2 (Ne.symm hv3_not)
        exact hnu23 (uIcc_of_le (hv2_lt.le.trans hv3_gt.le) ▸ ⟨hv2_lt.le, hv3_gt.le⟩)
    rw [georgeTypicalCell_def, typicalCellFromTriangle_eq_self havoid_full]
    exact ⟨0, v₂, v₃, hnc, rfl⟩

/-- George (1987)'s stochastic-construction triangle probability `p_3(γ, G)` computed directly
from the event `IsTriangle (georgeTypicalCell Δ X'')` (`Eq. (7)`, `Triangles_Final.tex:656-659`). -/
@[expose] def georgeTriangleProbWithIntensity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X' : Ω → Measure (ℝ × ℝ)) (γ : ℝ) (G : Measure ℝ) : ℝ :=
  ∫ ϕ₀ in Ico 0 Real.pi,
    ∫ ϕ₁ in Ico 0 Real.pi,
      ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀,
        if ϕ₀ < ϕ₁ then
          (2 / jointIntersectionIntensity G) *
            Real.sin (ϕ₁ - ϕ₀) * (Real.sin (ϕ₁ - ϕ₂) / directionalIntensity G ϕ₁) *
              ∫ z₁ in Ioi (0 : ℝ),
                (γ * directionalIntensity G ϕ₁) * Real.exp (-γ * directionalIntensity G ϕ₁ * z₁) *
                  P.real {ω' | IsTriangle (georgeTypicalCell
                    (typicalTriangleVertex₂ z₁ ϕ₁)
                    (typicalTriangleVertex₂ z₁ ϕ₁ +
                      sideLength₂ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) • dirVec ϕ₂)
                    (X' ω'))}
        else 0 ∂(periodicDirectionalMeasure G) ∂G ∂G

lemma georgeTriangleProbWithIntensity_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X' : Ω → Measure (ℝ × ℝ)) (γ : ℝ) (G : Measure ℝ) :
    georgeTriangleProbWithIntensity P X' γ G =
      ∫ ϕ₀ in Ico 0 Real.pi,
        ∫ ϕ₁ in Ico 0 Real.pi,
          ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀,
            if ϕ₀ < ϕ₁ then
              (2 / jointIntersectionIntensity G) *
                Real.sin (ϕ₁ - ϕ₀) * (Real.sin (ϕ₁ - ϕ₂) / directionalIntensity G ϕ₁) *
                  ∫ z₁ in Ioi (0 : ℝ),
                    (γ * directionalIntensity G ϕ₁) *
                      Real.exp (-γ * directionalIntensity G ϕ₁ * z₁) *
                      P.real {ω' | IsTriangle (georgeTypicalCell
                        (typicalTriangleVertex₂ z₁ ϕ₁)
                        (typicalTriangleVertex₂ z₁ ϕ₁ +
                          sideLength₂ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) • dirVec ϕ₂)
                        (X' ω'))}
            else 0 ∂(periodicDirectionalMeasure G) ∂G ∂G := rfl

/-- Unit-intensity George (1987) stochastic-construction triangle probability (`Eq. (7)`). -/
@[expose] def georgeTriangleProb (G : Measure ℝ) [IsFiniteMeasure G] : ℝ :=
  georgeTriangleProbWithIntensity (lineIntensityMeasure 1 G).poissonLaw id 1 G

lemma georgeTriangleProb_def (G : Measure ℝ) [IsFiniteMeasure G] :
    georgeTriangleProb G =
      georgeTriangleProbWithIntensity (lineIntensityMeasure 1 G).poissonLaw id 1 G := rfl

private lemma ae_not_mem_lineSet_of_point {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X' : Ω → Measure (ℝ × ℝ)} {γ : ℝ} {G : Measure ℝ}
    (hX' : IsStationaryPoissonLineProcess P X' γ G) (v : Plane2) :
    ∀ᵐ ω' ∂P, ∀ L ∈ linesOf (X' ω'), v ∉ lineSet L := by
  let S : Set (ℝ × ℝ) := {q | q.1 ∈ Ico 0 Real.pi ∧ ⟪v, normalVec q.1⟫_ℝ = q.2}
  have hS_meas : MeasurableSet S := by
    have hm : Measurable fun q : ℝ × ℝ ↦ ⟪v, normalVec q.1⟫_ℝ - q.2 := by
      simp only [normalVec_def, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
      fun_prop
    rw [show S = (Prod.fst ⁻¹' Ico 0 Real.pi) ∩
        ((fun q : ℝ × ℝ ↦ ⟪v, normalVec q.1⟫_ℝ - q.2) ⁻¹' {0}) by
      ext q; simp [S, sub_eq_zero]]
    exact (measurableSet_Ico.preimage measurable_fst).inter
      ((measurableSet_singleton (0 : ℝ)).preimage hm)
  have hS_zero : lineIntensityMeasure γ G S = 0 := by
    rw [lineIntensityMeasure_def, smul_apply, smul_eq_mul, Measure.prod_apply hS_meas]
    have hsec : ∀ θ : ℝ, volume (Prod.mk θ ⁻¹' S) = 0 := fun θ ↦ by
      refine measure_mono_null (t := ({⟪v, normalVec θ⟫_ℝ} : Set ℝ)) (fun d hd ↦ ?_)
        Real.volume_singleton
      exact hd.2.symm
    simp_rw [hsec, lintegral_zero, mul_zero]
  filter_upwards [((isStationaryPoissonLineProcess_iff _ _ _ _).mp hX').ae_eq_zero hS_zero]
    with ω' hω' L hL hvL
  have hmem : (L.angle, L.dist) ∈ S := ⟨⟨L.angle_nonneg, L.angle_lt_pi⟩, hvL⟩
  exact hL (le_antisymm ((measure_mono (singleton_subset_iff.mpr hmem)).trans hω'.le) bot_le)

/-- For any stationary Poisson line process `X'` with intensity `γ > 0` and non-degenerate
directional distribution `G`, `georgeTriangleProbWithIntensity P X' γ G` evaluates to
`triangleProbWithIntensity γ G` (`Eq. (7)`). -/
theorem georgeTriangleProbWithIntensity_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X' : Ω → Measure (ℝ × ℝ)} {γ : ℝ} (hγ : 0 < γ)
    {G : Measure ℝ} (hG : NonDegenerateDirectionalMeasure G)
    (hX' : IsStationaryPoissonLineProcess P X' γ G) :
    georgeTriangleProbWithIntensity P X' γ G = triangleProbWithIntensity γ G := by
  have := hG.isProbability
  rw [georgeTriangleProbWithIntensity_def, triangleProbWithIntensity_def]
  refine setIntegral_congr_fun measurableSet_Ico fun ϕ₀ hϕ₀ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ico fun ϕ₁ hϕ₁ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun ϕ₂ hϕ₂ ↦ ?_
  split_ifs with hlt
  · congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun z₁ hz₁ ↦ ?_
    let v₂ := typicalTriangleVertex₂ z₁ ϕ₁
    let v₃ := typicalTriangleVertex₂ z₁ ϕ₁ + sideLength₂ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) • dirVec ϕ₂
    have hz₃ : 0 < sideLength₃ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) :=
      sideLength₃_pos (ϕ₂ := ϕ₂ - ϕ₀) hz₁ (sub_pos.mpr hlt) (by linarith [hϕ₂.1])
        (by linarith [hϕ₂.2])
    have hv2_eq : v₂ - 0 = z₁ • dirVec ϕ₁ := by
      dsimp only [v₂]
      rw [sub_zero, typicalTriangleVertex₂_def]
    have hv3_eq : v₃ - 0 = sideLength₃ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) • dirVec ϕ₀ := by
      have hsin : Real.sin (ϕ₂ - ϕ₀) ≠ 0 := by
        have hpos : 0 < Real.sin (-(ϕ₂ - ϕ₀)) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hϕ₂.2]) (by linarith [hϕ₀.1, hϕ₁.2, hϕ₂.1])
        rw [Real.sin_neg] at hpos; linarith
      have hclose := typicalTriangleClosure_general (z₁ := z₁) (ϕ₀ := ϕ₀) (ϕ₁ := ϕ₁) (ϕ₂ := ϕ₂)
        hsin
      have hdir : dirVec (edgeAngle₃ ϕ₀) = -dirVec ϕ₀ := by
        rw [edgeAngle₃_def]
        refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
          simp [dirVec_def, Real.cos_sub_pi, Real.sin_sub_pi]
      rw [hdir, smul_neg] at hclose
      have hv3_sum : v₃ + -(sideLength₃ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) • dirVec ϕ₀) = 0 := by
        simpa [v₃, typicalTriangleVertex₂_def, add_assoc] using hclose
      rw [sub_zero]
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hv3_sum)
    have hnc : ¬ Collinear ℝ ({0, v₂, v₃} : Set Plane2) :=
      nonCollinear_of_dirVec_basis hz₁ hz₃ hϕ₀.1 hlt hϕ₁.2 hv2_eq hv3_eq
    have hae_iff : {ω' | IsTriangle (georgeTypicalCell v₂ v₃ (X' ω'))} =ᵐ[P]
        {ω' | X' ω' (triangleTwoSideHittingLines v₂ v₃ 0) = 0} := by
      filter_upwards [ae_goodLineConfig hX', ae_not_mem_lineSet_of_point hX' 0,
        ae_not_mem_lineSet_of_point hX' v₂, ae_not_mem_lineSet_of_point hX' v₃]
        with ω' hω' h0 hv2 hv3
      have havoid : ∀ L ∈ linesOf (X' ω'), L.dist ≠ 0 ∧ v₂ ∉ lineSet L ∧ v₃ ∉ lineSet L :=
        fun L hL ↦ ⟨fun hd ↦ h0 L hL (by simp [mem_lineSet_iff, hd]), hv2 L hL, hv3 L hL⟩
      have _ := hω'.isLocallyFinite
      exact georgeTypicalCell_isTriangle_iff hnc hω'.isLocallyFinite hω'.isIntegerValued havoid
    have hv32_eq : v₃ - v₂ = sideLength₂ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) • dirVec ϕ₂ := by
      dsimp only [v₂, v₃]; abel
    have h0v3_eq : (0 : Plane2) - v₃ =
        sideLength₃ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) • dirVec (edgeAngle₃ ϕ₀) := by
      have hv3_eq' : v₃ = sideLength₃ z₁ (ϕ₁ - ϕ₀) (ϕ₂ - ϕ₀) • dirVec ϕ₀ := by
        simpa [sub_zero] using hv3_eq
      rw [zero_sub, hv3_eq', edgeAngle₃_def]
      have hdir : dirVec (ϕ₀ - Real.pi) = -dirVec ϕ₀ := by
        refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
          simp [dirVec_def, Real.cos_sub_pi, Real.sin_sub_pi]
      rw [hdir, smul_neg]
    have hvoid := measureReal_zero_triangleTwoSideHitting hγ.le hX'
      (sideLength₂_pos (ϕ₂ := ϕ₂ - ϕ₀) hz₁ (sub_pos.mpr hlt) (by linarith [hϕ₀.1, hϕ₁.2])
        (by linarith [hϕ₂.1]) (by linarith [hϕ₂.2])).le
      hz₃.le hz₁.le hv32_eq h0v3_eq hv2_eq
    congr 1
    rw [measureReal_def, measure_congr hae_iff, ← measureReal_def]
    exact hvoid
  · rfl

/-- George (1987)'s stochastic-construction triangle probability equals the Palm typical-cell
triangle probability (`Eq. (7) = Eq. (6)`, `Triangles_Final.tex:560-563, 656-659`). -/
theorem georgeTriangleProb_eq_triangleProb {G : Measure ℝ} [IsFiniteMeasure G]
    (hG : NonDegenerateDirectionalMeasure G) :
    georgeTriangleProb G = triangleProb G := by
  rw [georgeTriangleProb_def,
    georgeTriangleProbWithIntensity_eq one_pos hG (isStationaryPoissonLineProcess_poissonLaw 1 G),
    triangleProbWithIntensity_eq_triangleProb one_pos hG]

end Papers.arxiv_2209_14121
