module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Du, Xin Yang Lu, Chong Wang, "The
   Average Distance Problem with Perimeter-to-Area Ratio Penalization", arXiv:2201.10100,
   https://arxiv.org/abs/2201.10100, DOI: https://doi.org/10.1137/21m1422987. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10100.PreliminaryEstimates

import Papers.arxiv_2201_10100.ChordCut
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Double-Triangle Incircle Inequality, Inner-Disk Bound, and Uniform Perimeter Estimate

Double-triangle incircle construction (`fig11.png` and `fig12.png`), quantitative inner-disk
containment (`exists_closedBall_subset_of_mem_planarAdmissibleSet`), geometric lower bound
`\eqref{p claim1}` (`averageDistTerm_ge_area_rpow_div_perimeter_rpow`), uniform eventual perimeter
upper bound `perimeterUpperBoundConst` along minimizing sequences and on minimizers, and the
critical-exponent AM-GM lower bound for `generalizedPenalizedEnergy`
(`ratio.tex`, `arXiv:2201.10100`).

## Main declarations

- `exists_closedBall_subset_of_mem_planarAdmissibleSet`,
  `averageDistTerm_ge_area_rpow_div_perimeter_rpow`
- `perimeterUpperBoundConst`, `eventually_perimeter_le_of_isMinimizingSeq`,
  `perimeter_le_of_isEnergyMinimizer`
- `generalizedPenalizedEnergy_ge_two_mul_const`

## Source correspondence

- Section 2 (Lemma , `\eqref{p-1}`, `\eqref{p claim1}`, Figures
   and
  , Remark ,
  lines 423–609)
- Section 4 (critical-exponent AM-GM lower bound for `\eqref{generalized energy}`, lines 1326–1329)

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2201_10100

open Convex

private lemma euclideanHausdorffMeasure_two_eq_volume (s : Set (EuclideanSpace ℝ (Fin 2))) :
    μHE[2] s = volume s := by
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-! ### 3. Double-Triangle Incircle Inequality, Inner-Disk Bound, and Perimeter Estimate -/

section DoubleTriangleAndPerimeter

private noncomputable def euclFinTwoToProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma euclFinTwoToProd_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclFinTwoToProd x = (x 0, x 1) := by
  simp [euclFinTwoToProd]

private lemma measurePreserving_euclFinTwoToProd :
    MeasurePreserving euclFinTwoToProd volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

private lemma volume_euclFinTwo_eq_prod (s : Set (EuclideanSpace ℝ (Fin 2))) :
    volume s = volume (euclFinTwoToProd '' s) := by
  rw [← measurePreserving_euclFinTwoToProd.map_eq, MeasurableEquiv.map_apply,
    MeasurableEquiv.preimage_image]

private lemma image_euclFinTwoToProd_rect (a₀ b₀ a₁ b₁ : ℝ) :
    euclFinTwoToProd ''
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁} =
      Icc a₀ b₀ ×ˢ Icc a₁ b₁ := by
  ext ⟨u, v⟩
  simp only [mem_image, mem_ofPred_eq, mem_prod]
  refine ⟨?_, fun ⟨hu, hv⟩ ↦
    ⟨WithLp.toLp 2 ![u, v], ⟨hu, hv⟩, by simp [euclFinTwoToProd_apply]⟩⟩
  rintro ⟨x, ⟨hx0, hx1⟩, hxy⟩
  rw [euclFinTwoToProd_apply, Prod.mk.injEq] at hxy
  exact ⟨hxy.1 ▸ hx0, hxy.2 ▸ hx1⟩

private lemma volume_rect_eq {a₀ b₀ : ℝ} (h₀ : a₀ ≤ b₀) (a₁ b₁ : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁} =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁)) := by
  rw [volume_euclFinTwo_eq_prod, image_euclFinTwoToProd_rect, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (sub_nonneg.mpr h₀)]

private noncomputable def frameMap (A e₁ u : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![⟪z - A, e₁⟫, ⟪z - A, u⟫]

private lemma isometry_frameMap (A : EuclideanSpace ℝ (Fin 2))
    {e₁ u : EuclideanSpace ℝ (Fin 2)}
    (hexp : ∀ w : EuclideanSpace ℝ (Fin 2), w = ⟪w, e₁⟫ • e₁ + ⟪w, u⟫ • u)
    (he₁ : ‖e₁‖ = 1) (hu : ‖u‖ = 1) (horth : ⟪e₁, u⟫ = 0) :
    Isometry (frameMap A e₁ u) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsub : x - y = (x - A) - (y - A) := by abel
  have hlhs : ‖frameMap A e₁ u x - frameMap A e₁ u y‖ ^ 2 =
      ⟪x - y, e₁⟫ ^ 2 + ⟪x - y, u⟫ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [frameMap, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, hsub, inner_sub_left]
  rw [hlhs]
  conv_rhs => rw [hexp (x - y)]
  rw [norm_add_sq_real, norm_smul, norm_smul, he₁, hu, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right, horth]
  ring

private lemma convexHull_triple_eq (A B P : EuclideanSpace ℝ (Fin 2)) :
    convexHull ℝ ({A, B, P} : Set (EuclideanSpace ℝ (Fin 2))) =
      {z | ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₁ + c₂ + c₃ = 1 ∧
        z = c₁ • A + c₂ • B + c₃ • P} := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₁ + c₂ + c₃ = 1 ∧
      z = c₁ • A + c₂ • B + c₃ • P}
  have hsub_S : ({A, B, P} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S := by
    rintro z (rfl | rfl | rfl)
    · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
  have hconv_S : Convex ℝ S := by
    rintro x ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hsum_a, rfl⟩
      y ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hsum_b, rfl⟩ s t hs ht hst
    refine ⟨s * a₁ + t * b₁, s * a₂ + t * b₂, s * a₃ + t * b₃,
      by positivity, by positivity, by positivity,
      by linear_combination s * hsum_a + t * hsum_b + hst, by module⟩
  refine Subset.antisymm (convexHull_min hsub_S hconv_S) ?_
  rintro z ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hsum, rfl⟩
  have hA : A ∈ convexHull ℝ ({A, B, P} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have hB : B ∈ convexHull ℝ ({A, B, P} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have hP : P ∈ convexHull ℝ ({A, B, P} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  rcases eq_or_lt_of_le (add_nonneg hc₂ hc₃) with h23_zero | h23_pos
  · have hc₂0 : c₂ = 0 := by linarith
    have hc₃0 : c₃ = 0 := by linarith
    have hc₁1 : c₁ = 1 := by linarith
    simpa [hc₁1, hc₂0, hc₃0] using hA
  · set w := c₂ + c₃
    have hw_ne : w ≠ 0 := h23_pos.ne'
    let q := (c₂ / w) • B + (c₃ / w) • P
    have hq : q ∈ convexHull ℝ ({A, B, P} : Set (EuclideanSpace ℝ (Fin 2))) :=
      (convex_convexHull ℝ _) hB hP (div_nonneg hc₂ h23_pos.le) (div_nonneg hc₃ h23_pos.le)
        (by rw [← add_div]; exact div_self hw_ne)
    have hcomb : c₁ • A + c₂ • B + c₃ • P = c₁ • A + w • q := by
      dsimp [q]
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw_ne, mul_div_cancel₀ _ hw_ne,
        ← add_assoc]
    rw [hcomb]
    exact (convex_convexHull ℝ _) hA hq hc₁ h23_pos.le (by dsimp [w]; linarith)

private lemma volume_real_triangle_eq {A B P e₁ u : EuclideanSpace ℝ (Fin 2)} {D p₀ h : ℝ}
    (hD : 0 < D) (hh : 0 < h)
    (hexp : ∀ w : EuclideanSpace ℝ (Fin 2), w = ⟪w, e₁⟫ • e₁ + ⟪w, u⟫ • u)
    (he₁ : ‖e₁‖ = 1) (hu : ‖u‖ = 1) (horth : ⟪e₁, u⟫ = 0)
    (hBA : B - A = D • e₁) (hPA : P - A = p₀ • e₁ + h • u) :
    volume.real (convexHull ℝ ({A, B, P} : Set (EuclideanSpace ℝ (Fin 2)))) = D * h / 2 := by
  set T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {A, B, P}
  have horth' : ⟪u, e₁⟫ = 0 := by rw [real_inner_comm, horth]
  have hiso : Isometry (frameMap A e₁ u) := isometry_frameMap A hexp he₁ hu horth
  have hvol_frame : volume T = volume (frameMap A e₁ u '' T) := by
    rw [← euclideanHausdorffMeasure_two_eq_volume,
      ← euclideanHausdorffMeasure_two_eq_volume,
      hiso.euclideanHausdorffMeasure_image]
  set Tprod : Set (ℝ × ℝ) :=
    {q | q.2 ∈ Icc 0 h ∧ q.1 ∈ Icc (q.2 / h * p₀) (q.2 / h * p₀ + D * (1 - q.2 / h))}
  have himg_eq : euclFinTwoToProd '' (frameMap A e₁ u '' T) = Tprod := by
    ext ⟨s, t⟩
    simp only [mem_image, T, convexHull_triple_eq, mem_ofPred_eq, Tprod]
    constructor
    · rintro ⟨_, ⟨z, ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hsum, rfl⟩, rfl⟩, hst⟩
      rw [euclFinTwoToProd_apply, Prod.mk.injEq] at hst
      have hzA : c₁ • A + c₂ • B + c₃ • P - A = (c₂ * D + c₃ * p₀) • e₁ + (c₃ * h) • u := by
        calc c₁ • A + c₂ • B + c₃ • P - A
            = c₁ • A + c₂ • B + c₃ • P - (c₁ + c₂ + c₃) • A := by rw [hsum, one_smul]
          _ = c₂ • (B - A) + c₃ • (P - A) := by module
          _ = c₂ • (D • e₁) + c₃ • (p₀ • e₁ + h • u) := by rw [hBA, hPA]
          _ = (c₂ * D + c₃ * p₀) • e₁ + (c₃ * h) • u := by module
      have hs_eq : s = c₂ * D + c₃ * p₀ := by
        have h0 : ⟪c₁ • A + c₂ • B + c₃ • P - A, e₁⟫ = s := hst.1
        rw [hzA, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he₁, horth'] at h0
        linarith
      have ht_eq : t = c₃ * h := by
        have h1 : ⟪c₁ • A + c₂ • B + c₃ • P - A, u⟫ = t := hst.2
        rw [hzA, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          horth, real_inner_self_eq_norm_sq, hu] at h1
        linarith
      have hc₃_le : c₃ ≤ 1 := by linarith
      have hc₃_div : t / h = c₃ := by rw [ht_eq, mul_div_cancel_right₀ _ hh.ne']
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [hc₃_div]
      have hc₂_le : c₂ ≤ 1 - c₃ := by linarith
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨⟨ht0, hth⟩, hs0, hs1⟩
      set c₃ : ℝ := t / h
      set c₂ : ℝ := (s - c₃ * p₀) / D
      set c₁ : ℝ := 1 - c₂ - c₃
      have hc₃_nn : 0 ≤ c₃ := div_nonneg ht0 hh.le
      have hc₂_nn : 0 ≤ c₂ := div_nonneg (sub_nonneg.mpr hs0) hD.le
      have hc₁_nn : 0 ≤ c₁ := by
        have hc₂_le : c₂ ≤ 1 - c₃ := (div_le_iff₀ hD).mpr (by linarith)
        dsimp [c₁]; linarith
      set z : EuclideanSpace ℝ (Fin 2) := c₁ • A + c₂ • B + c₃ • P
      refine ⟨frameMap A e₁ u z, ⟨z, ⟨c₁, c₂, c₃, hc₁_nn, hc₂_nn, hc₃_nn, by ring, rfl⟩, rfl⟩, ?_⟩
      have hzA : z - A = s • e₁ + t • u := by
        have h1 : c₂ * D + c₃ * p₀ = s := by dsimp [c₂]; field_simp; ring
        have h2 : c₃ * h = t := div_mul_cancel₀ t hh.ne'
        calc z - A = c₁ • A + c₂ • B + c₃ • P - (c₁ + c₂ + c₃) • A := by
              have hsum : c₁ + c₂ + c₃ = 1 := by ring
              rw [hsum, one_smul]
          _ = c₂ • (B - A) + c₃ • (P - A) := by module
          _ = (c₂ * D + c₃ * p₀) • e₁ + (c₃ * h) • u := by rw [hBA, hPA]; module
          _ = s • e₁ + t • u := by rw [h1, h2]
      rw [euclFinTwoToProd_apply, Prod.mk.injEq]
      simp only [frameMap, Matrix.cons_val_zero, Matrix.cons_val_one, hzA, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, he₁, hu, horth, horth']
      exact ⟨by ring, by ring⟩
  have hTprod_closed : IsClosed Tprod := by
    have hc1 : Continuous fun q : ℝ × ℝ ↦ q.2 := continuous_snd
    have hc2 : Continuous fun q : ℝ × ℝ ↦ q.2 / h * p₀ := (continuous_snd.div_const h).mul
      continuous_const
    have hc3 : Continuous fun q : ℝ × ℝ ↦ q.2 / h * p₀ + D * (1 - q.2 / h) :=
      hc2.add (continuous_const.mul (continuous_const.sub (continuous_snd.div_const h)))
    exact ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const)).inter
      ((isClosed_le hc2 continuous_fst).inter (isClosed_le continuous_fst hc3))
  have hvol_Tprod : volume Tprod = ENNReal.ofReal (D * h / 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hTprod_closed.measurableSet]
    have hslice : ∀ t : ℝ, volume ((fun s : ℝ ↦ (s, t)) ⁻¹' Tprod) =
        (Icc (0 : ℝ) h).indicator (fun t ↦ ENNReal.ofReal (D * (1 - t / h))) t := by
      intro t
      by_cases ht : t ∈ Icc (0 : ℝ) h
      · rw [indicator_of_mem ht]
        have hpre : (fun s : ℝ ↦ (s, t)) ⁻¹' Tprod =
            Icc (t / h * p₀) (t / h * p₀ + D * (1 - t / h)) := by
          ext s
          simp only [Tprod, mem_preimage, mem_ofPred_eq]
          exact ⟨fun hmem ↦ hmem.2, fun hmem ↦ ⟨ht, hmem⟩⟩
        rw [hpre, Real.volume_Icc, add_sub_cancel_left]
      · rw [indicator_of_notMem ht]
        have hpre : (fun s : ℝ ↦ (s, t)) ⁻¹' Tprod = ∅ := by
          ext s
          simp only [Tprod, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun hmem ↦ ht hmem.1
        rw [hpre, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc]
    have hint : IntegrableOn (fun t : ℝ ↦ D * (1 - t / h)) (Icc 0 h) volume :=
      (continuous_const.mul (continuous_const.sub (continuous_id.div_const h))).continuousOn
        |>.integrableOn_compact isCompact_Icc
    have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 h)] fun t : ℝ ↦ D * (1 - t / h) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hle1 : t / h ≤ 1 := (div_le_one hh).mpr ht.2
      exact mul_nonneg hD.le (sub_nonneg.mpr hle1)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le]
    have heq_fn : (∫ t in (0 : ℝ)..h, D * (1 - t / h)) =
        ∫ t in (0 : ℝ)..h, (D - D / h * t) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [heq_fn, intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 h)
      ((by fun_prop : Continuous fun t : ℝ ↦ D / h * t).intervalIntegrable 0 h),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    congr 1
    simp only [sub_zero, smul_eq_mul, zero_pow two_ne_zero]
    field_simp
    ring
  rw [Measure.real, hvol_frame, volume_euclFinTwo_eq_prod, himg_eq, hvol_Tprod,
    ENNReal.toReal_ofReal (by positivity)]

private lemma closedBall_incenter_subset_triangle {A B P e₁ u : EuclideanSpace ℝ (Fin 2)}
    {D p₀ h : ℝ} (hD : 0 < D) (hh : 0 < h)
    (hexp : ∀ w : EuclideanSpace ℝ (Fin 2), w = ⟪w, e₁⟫ • e₁ + ⟪w, u⟫ • u)
    (he₁ : ‖e₁‖ = 1) (hu : ‖u‖ = 1) (horth : ⟪e₁, u⟫ = 0)
    (hBA : B - A = D • e₁) (hPA : P - A = p₀ • e₁ + h • u) :
    let a := ‖P - B‖
    let b := ‖P - A‖
    let L := a + b + D
    let O := L⁻¹ • (a • A + b • B + D • P)
    let r := D * h / L
    closedBall O r ⊆ convexHull ℝ ({A, B, P} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro a b L O r z hz
  have ha_nn : 0 ≤ a := norm_nonneg _
  have hb_nn : 0 ≤ b := norm_nonneg _
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hr_pos : 0 < r := div_pos (mul_pos hD hh) hL_pos
  have hb_sq : p₀ ^ 2 + h ^ 2 = b ^ 2 := by
    dsimp [b]
    rw [hPA, norm_add_sq_real, norm_smul, norm_smul, he₁, hu, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, horth]
    ring
  have ha_sq : (p₀ - D) ^ 2 + h ^ 2 = a ^ 2 := by
    dsimp [a]
    have hPB : P - B = (p₀ - D) • e₁ + h • u := by
      calc P - B = (P - A) - (B - A) := by abel
        _ = (p₀ - D) • e₁ + h • u := by rw [hPA, hBA]; module
    rw [hPB, norm_add_sq_real, norm_smul, norm_smul, he₁, hu, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, horth]
    ring
  set s : ℝ := ⟪z - A, e₁⟫
  set t : ℝ := ⟪z - A, u⟫
  set sO : ℝ := D * (b + p₀) / L
  have hOA : O - A = sO • e₁ + r • u := by
    have hL_ne : L ≠ 0 := hL_pos.ne'
    calc O - A = L⁻¹ • (a • A + b • B + D • P) - L⁻¹ • ((a + b + D) • A) := by
          dsimp [O, L]; rw [inv_smul_smul₀ hL_ne]
      _ = L⁻¹ • (b • (B - A) + D • (P - A)) := by module
      _ = L⁻¹ • (b • (D • e₁) + D • (p₀ • e₁ + h • u)) := by rw [hBA, hPA]
      _ = (L⁻¹ * (D * (b + p₀))) • e₁ + (L⁻¹ * (D * h)) • u := by module
      _ = sO • e₁ + r • u := by dsimp [sO, r]; rw [div_eq_inv_mul, div_eq_inv_mul]
  have hzO : z - O = (s - sO) • e₁ + (t - r) • u := by
    calc z - O = (z - A) - (O - A) := by abel
      _ = (s • e₁ + t • u) - (sO • e₁ + r • u) := by rw [← hexp (z - A), hOA]
      _ = (s - sO) • e₁ + (t - r) • u := by module
  have hball_sq : (s - sO) ^ 2 + (t - r) ^ 2 ≤ r ^ 2 := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hnsq : ‖z - O‖ ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hz 2
    have hexp_sq : ‖z - O‖ ^ 2 = (s - sO) ^ 2 + (t - r) ^ 2 := by
      rw [hzO, norm_add_sq_real, norm_smul, norm_smul, he₁, hu, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, horth]
      ring
    linarith
  have ht_nn : 0 ≤ t := by
    have htr_sq : (t - r) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (s - sO)]
    linarith [(abs_le_of_sq_le_sq' htr_sq hr_pos.le).1]
  have hs_lower : 0 ≤ s * h - t * p₀ := by
    have hident : s * h - t * p₀ = r * b + ((s - sO) * h - (t - r) * p₀) := by
      dsimp [sO, r]; have := hL_pos.ne'; field_simp; ring
    have hcs_sq : ((s - sO) * h - (t - r) * p₀) ^ 2 ≤ (r * b) ^ 2 := by
      calc ((s - sO) * h - (t - r) * p₀) ^ 2
          ≤ ((s - sO) ^ 2 + (t - r) ^ 2) * (p₀ ^ 2 + h ^ 2) := by
            nlinarith [sq_nonneg ((s - sO) * p₀ + (t - r) * h)]
        _ ≤ r ^ 2 * b ^ 2 := by rw [hb_sq]; gcongr
        _ = (r * b) ^ 2 := by ring
    have habs := abs_le_of_sq_le_sq' hcs_sq (mul_nonneg hr_pos.le hb_nn)
    linarith [habs.1]
  have hs_upper : 0 ≤ D * h - s * h + t * (p₀ - D) := by
    have hident : D * h - s * h + t * (p₀ - D) =
        r * a + (-(s - sO) * h + (t - r) * (p₀ - D)) := by
      dsimp [sO, r, L]; have := hL_pos.ne'; field_simp; ring
    have hcs_sq : (-(s - sO) * h + (t - r) * (p₀ - D)) ^ 2 ≤ (r * a) ^ 2 := by
      calc (-(s - sO) * h + (t - r) * (p₀ - D)) ^ 2
          ≤ ((s - sO) ^ 2 + (t - r) ^ 2) * ((p₀ - D) ^ 2 + h ^ 2) := by
            nlinarith [sq_nonneg ((s - sO) * (p₀ - D) + (t - r) * h)]
        _ ≤ r ^ 2 * a ^ 2 := by rw [ha_sq]; gcongr
        _ = (r * a) ^ 2 := by ring
    have habs := abs_le_of_sq_le_sq' hcs_sq (mul_nonneg hr_pos.le ha_nn)
    linarith [habs.1]
  rw [convexHull_triple_eq]
  set c₃ : ℝ := t / h
  set c₂ : ℝ := (s * h - t * p₀) / (D * h)
  set c₁ : ℝ := (D * h - s * h + t * (p₀ - D)) / (D * h)
  have hDh_pos : 0 < D * h := mul_pos hD hh
  have hsum : c₁ + c₂ + c₃ = 1 := by
    dsimp [c₁, c₂, c₃]; have := hD.ne'; have := hh.ne'; field_simp; ring
  refine ⟨c₁, c₂, c₃, div_nonneg hs_upper hDh_pos.le, div_nonneg hs_lower hDh_pos.le,
    div_nonneg ht_nn hh.le, hsum, ?_⟩
  have hc₂D : c₂ * D + c₃ * p₀ = s := by
    dsimp [c₂, c₃]; have := hD.ne'; have := hh.ne'; field_simp; ring
  have hc₃h : c₃ * h = t := div_mul_cancel₀ t hh.ne'
  calc z = A + (z - A) := (add_sub_cancel A z).symm
    _ = A + (s • e₁ + t • u) := by rw [← hexp (z - A)]
    _ = (c₁ + c₂ + c₃) • A + ((c₂ * D + c₃ * p₀) • e₁ + (c₃ * h) • u) := by
          rw [hsum, one_smul, hc₂D, hc₃h]
    _ = c₁ • A + c₂ • (A + D • e₁) + c₃ • (A + (p₀ • e₁ + h • u)) := by module
    _ = c₁ • A + c₂ • B + c₃ • P := by
          rw [← hBA, ← hPA, add_sub_cancel, add_sub_cancel]

private lemma exists_inscribed_triangle_data {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω ∈ planarAdmissibleSet) :
    ∃ (A B P O : EuclideanSpace ℝ (Fin 2)) (h r : ℝ),
      let D := Metric.diam Ω
      let T := convexHull ℝ ({A, B, P} : Set (EuclideanSpace ℝ (Fin 2)))
      0 < h ∧ (μHE[2] Ω).toReal ≤ 2 * D * h ∧ h / 3 ≤ r ∧
        T ⊆ Ω ∧ closedBall O r ⊆ T ∧ volume.real T = D * h / 2 := by
  have hcomp : IsCompact Ω := isCompact_of_mem_planarAdmissibleSet hΩ
  have hconv : Convex ℝ Ω := convex_of_mem_planarAdmissibleSet hΩ
  have hne : Ω.Nonempty := nonempty_of_mem_planarAdmissibleSet hΩ
  have hbd : Bornology.IsBounded Ω := isBounded_of_mem_planarAdmissibleSet hΩ
  set D : ℝ := Metric.diam Ω
  have hD_pos : 0 < D := diam_pos_of_mem_planarAdmissibleSet hΩ
  obtain ⟨⟨A, B⟩, ⟨hA, hB⟩, hmax_AB⟩ :=
    (hcomp.prod hcomp).exists_isMaxOn (hne.prod hne) continuous_dist.continuousOn
  have hdist_AB : dist A B = D := by
    refine le_antisymm (dist_le_diam_of_mem hbd hA hB) ?_
    exact Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦
      isMaxOn_iff.mp hmax_AB (x, y) ⟨hx, hy⟩
  have hBA_norm : ‖B - A‖ = D := by rw [← dist_eq_norm, dist_comm, hdist_AB]
  have hv_ne : B - A ≠ 0 := norm_ne_zero_iff.mp (hBA_norm.trans_gt hD_pos).ne'
  set e₁ : EuclideanSpace ℝ (Fin 2) := D⁻¹ • (B - A)
  set u₀ : EuclideanSpace ℝ (Fin 2) := perpUnit (B - A)
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le), hBA_norm,
      inv_mul_cancel₀ hD_pos.ne']
  have hu₀_norm : ‖u₀‖ = 1 := norm_perpUnit hv_ne
  have horth₀ : ⟪e₁, u₀⟫ = 0 := by
    rw [real_inner_smul_left, inner_self_perpUnit, mul_zero]
  have hexp₀ : ∀ w : EuclideanSpace ℝ (Fin 2), w = ⟪w, e₁⟫ • e₁ + ⟪w, u₀⟫ • u₀ := by
    intro w
    simpa [e₁, u₀, hBA_norm] using eq_inner_smul_add_inner_perpUnit_smul hv_ne w
  have hBA_eq : B - A = D • e₁ := by
    dsimp [e₁]; rw [smul_inv_smul₀ hD_pos.ne']
  have hcoord0 : ∀ z ∈ Ω, ⟪z - A, e₁⟫ ∈ Icc 0 D := by
    intro z hz
    have hzA : ‖z - A‖ ≤ D := dist_eq_norm z A ▸ dist_le_diam_of_mem hbd hz hA
    have hzB : ‖z - B‖ ≤ D := dist_eq_norm z B ▸ dist_le_diam_of_mem hbd hz hB
    refine ⟨?_, (real_inner_le_norm (z - A) e₁).trans (by rw [he₁_norm, mul_one]; exact hzA)⟩
    have hdiff : z - B = (z - A) - D • e₁ := by rw [← hBA_eq]; abel
    have hsqB : ‖z - B‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzB 2
    rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hD_pos.le, he₁_norm, mul_one,
      real_inner_smul_right] at hsqB
    nlinarith [sq_nonneg ‖z - A‖]
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ⟪z - A, u₀⟫
  have hφ_cont : Continuous φ := (continuous_id.sub continuous_const).inner continuous_const
  obtain ⟨P₁, hP₁_mem, hP₁_max⟩ := hcomp.exists_isMaxOn hne hφ_cont.continuousOn
  obtain ⟨P₂, hP₂_mem, hP₂_min⟩ := hcomp.exists_isMinOn hne hφ_cont.continuousOn
  set h₁ : ℝ := φ P₁
  set h₂ : ℝ := -φ P₂
  have hφA : φ A = 0 := by simp [φ]
  have hh₁_nn : 0 ≤ h₁ := hφA ▸ isMaxOn_iff.mp hP₁_max A hA
  have hh₂_nn : 0 ≤ h₂ := neg_nonneg.mpr (hφA ▸ isMinOn_iff.mp hP₂_min A hA)
  have harea_le : (μHE[2] Ω).toReal ≤ D * (h₁ + h₂) := by
    have hiso : Isometry (frameMap A e₁ u₀) := isometry_frameMap A hexp₀ he₁_norm hu₀_norm horth₀
    have hsub_rect : frameMap A e₁ u₀ '' Ω ⊆
        {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc 0 D ∧ y 1 ∈ Icc (-h₂) h₁} := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨hcoord0 z hz, ?_⟩
      simp only [frameMap, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨neg_le.mp (neg_le_neg (isMinOn_iff.mp hP₂_min z hz)),
        isMaxOn_iff.mp hP₁_max z hz⟩
    have hvol_le : μHE[2] Ω ≤ ENNReal.ofReal (D * (h₁ + h₂)) := by
      calc μHE[2] Ω = μHE[2] (frameMap A e₁ u₀ '' Ω) :=
            (hiso.euclideanHausdorffMeasure_image _).symm
        _ = volume (frameMap A e₁ u₀ '' Ω) := euclideanHausdorffMeasure_two_eq_volume _
        _ ≤ volume {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc 0 D ∧ y 1 ∈ Icc (-h₂) h₁} :=
            measure_mono hsub_rect
        _ = ENNReal.ofReal ((D - 0) * (h₁ - -h₂)) :=
            volume_rect_eq hD_pos.le (-h₂) h₁
        _ = ENNReal.ofReal (D * (h₁ + h₂)) := by ring_nf
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at hreal
  have hA_pos : 0 < (μHE[2] Ω).toReal := area_pos_of_mem_planarAdmissibleSet hΩ
  set h : ℝ := max h₁ h₂
  have hh_sum : h₁ + h₂ ≤ 2 * h := by
    dsimp [h]; linarith [le_max_left h₁ h₂, le_max_right h₁ h₂]
  have hh_pos : 0 < h := by nlinarith
  have harea_le_2Dh : (μHE[2] Ω).toReal ≤ 2 * D * h := by nlinarith
  -- Choose `(P, u)` achieving height `h` above `AB`.
  have hex_Pu : ∃ (P : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)),
      P ∈ Ω ∧ ‖u‖ = 1 ∧ ⟪e₁, u⟫ = 0 ∧
        (∀ w : EuclideanSpace ℝ (Fin 2), w = ⟪w, e₁⟫ • e₁ + ⟪w, u⟫ • u) ∧
        ⟪P - A, u⟫ = h := by
    rcases le_total h₂ h₁ with hh_cmp | hh_cmp
    · exact ⟨P₁, u₀, hP₁_mem, hu₀_norm, horth₀, hexp₀, (max_eq_left hh_cmp).symm⟩
    · refine ⟨P₂, -u₀, hP₂_mem, by rw [norm_neg, hu₀_norm],
        by rw [inner_neg_right, horth₀, neg_zero],
        fun w ↦ by simp only [inner_neg_right, smul_neg, neg_smul, neg_neg]; exact hexp₀ w, ?_⟩
      rw [inner_neg_right, show -⟪P₂ - A, u₀⟫ = h₂ from rfl]
      dsimp [h]
      exact (max_eq_right hh_cmp).symm
  obtain ⟨P, u, hP_mem, hu_norm, horth, hexp, hPA_u⟩ := hex_Pu
  set p₀ : ℝ := ⟪P - A, e₁⟫
  have hPA_eq : P - A = p₀ • e₁ + h • u := by
    conv_lhs => rw [hexp (P - A)]
    rw [hPA_u]
  set a : ℝ := ‖P - B‖
  set b : ℝ := ‖P - A‖
  set L : ℝ := a + b + D
  set O : EuclideanSpace ℝ (Fin 2) := L⁻¹ • (a • A + b • B + D • P)
  set r : ℝ := D * h / L
  have ha_le : a ≤ D := by dsimp [a]; rw [← dist_eq_norm]; exact dist_le_diam_of_mem hbd hP_mem hB
  have hb_le : b ≤ D := by dsimp [b]; rw [← dist_eq_norm]; exact dist_le_diam_of_mem hbd hP_mem hA
  have hL_pos : 0 < L := by dsimp [L]; linarith [norm_nonneg (P - B), norm_nonneg (P - A)]
  have hL_le : L ≤ 3 * D := by dsimp [L]; linarith
  have hr_ge : h / 3 ≤ r := by
    calc h / 3 = D * h / (3 * D) := by field_simp
      _ ≤ D * h / L := div_le_div_of_nonneg_left (by positivity) hL_pos hL_le
  set T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {A, B, P}
  have hT_sub : T ⊆ Ω := convexHull_min
    (by rintro z (rfl | rfl | rfl) <;> assumption) hconv
  refine ⟨A, B, P, O, h, r, hh_pos, harea_le_2Dh, hr_ge, hT_sub,
    closedBall_incenter_subset_triangle hD_pos hh_pos hexp he₁_norm hu_norm horth hBA_eq hPA_eq,
    volume_real_triangle_eq hD_pos hh_pos hexp he₁_norm hu_norm horth hBA_eq hPA_eq⟩

/-- Quantitative inner-disk containment for admissible planar convex sets: every
`Ω ∈ planarAdmissibleSet` contains a closed ball of radius
`(μHE[2] Ω).toReal / (6 * (μHE[1] (frontier Ω)).toReal)`. -/
theorem exists_closedBall_subset_of_mem_planarAdmissibleSet
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω ∈ planarAdmissibleSet) :
    ∃ c : EuclideanSpace ℝ (Fin 2),
      Metric.closedBall c ((μHE[2] Ω).toReal / (6 * (μHE[1] (frontier Ω)).toReal)) ⊆ Ω := by
  obtain ⟨A, B, P, O, h, r, hh_pos, harea_le, hr_ge, hT_sub, hball_sub, -⟩ :=
    exists_inscribed_triangle_data hΩ
  refine ⟨O, (closedBall_subset_closedBall ?_).trans (hball_sub.trans hT_sub)⟩
  set D : ℝ := Metric.diam Ω
  set perim : ℝ := (μHE[1] (frontier Ω)).toReal
  have hD_pos : 0 < D := diam_pos_of_mem_planarAdmissibleSet hΩ
  have hperim_pos : 0 < perim := perimeter_pos_of_mem_planarAdmissibleSet hΩ
  have h2D_le : 2 * D ≤ perim := two_mul_diam_le_perimeter_of_mem_planarAdmissibleSet hΩ
  have hD_le : D ≤ perim := by linarith
  calc (μHE[2] Ω).toReal / (6 * perim)
      ≤ (2 * D * h) / (6 * D) := by
        refine (div_le_div_of_nonneg_right harea_le (by positivity)).trans ?_
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = h / 3 := by field_simp; ring
    _ ≤ r := hr_ge

/-- Double-triangle lower bound on the average boundary-distance term: for `0 ≤ p` and every
`Ω ∈ planarAdmissibleSet`,
`3 ^ (-p) * 2 ^ (-p - 4) * (μHE[2] Ω).toReal ^ (p + 1) / (μHE[1] (frontier Ω)).toReal ^ p ≤
averageDistTerm p Ω`. -/
theorem averageDistTerm_ge_area_rpow_div_perimeter_rpow {p : ℝ} (hp : 0 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω ∈ planarAdmissibleSet) :
    3 ^ (-p) * 2 ^ (-p - 4) * (μHE[2] Ω).toReal ^ (p + 1) / (μHE[1] (frontier Ω)).toReal ^ p ≤
      averageDistTerm p Ω := by
  obtain ⟨A, B, P, O, h, r, hh_pos, harea_le, hr_ge, hT_sub, hball_sub, hvol_T⟩ :=
    exists_inscribed_triangle_data hΩ
  have hconv : Convex ℝ Ω := convex_of_mem_planarAdmissibleSet hΩ
  have hcomp : IsCompact Ω := isCompact_of_mem_planarAdmissibleSet hΩ
  set D : ℝ := Metric.diam Ω
  have hD_pos : 0 < D := diam_pos_of_mem_planarAdmissibleSet hΩ
  have hr_pos : 0 < r := (div_pos hh_pos (by norm_num)).trans_le hr_ge
  set T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {A, B, P}
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ (1 / 2 : ℝ) • O + (1 / 2 : ℝ) • y
  set Thalf : Set (EuclideanSpace ℝ (Fin 2)) := ψ '' T
  have hO_mem : O ∈ Ω := hT_sub (hball_sub (mem_closedBall_self hr_pos.le))
  have hThalf_sub : Thalf ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    exact hconv hO_mem (hT_sub hy) (by norm_num) (by norm_num) (by norm_num)
  have hT_comp : IsCompact T :=
    ((finite_singleton P).insert B |>.insert A).isCompact_convexHull ℝ
  have hThalf_meas : MeasurableSet Thalf :=
    (hT_comp.image (f := ψ) (by dsimp [ψ]; fun_prop)).measurableSet
  have hThalf_eq : Thalf = (1 / 2 : ℝ) • O +ᵥ ((1 / 2 : ℝ) • T) := by
    ext x; simp [Thalf, ψ, mem_vadd_set, vadd_eq_add, mem_smul_set]
  have hvol_Thalf : volume.real Thalf = D * h / 8 := by
    rw [hThalf_eq, Measure.real, measure_vadd,
      Measure.addHaar_smul volume (1 / 2 : ℝ) T, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ← Measure.real, hvol_T]
    norm_num
    ring
  have hinf_ge : ∀ x ∈ Thalf, h / 6 ≤ infDist x (frontier Ω) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy_mem : y ∈ Ω := hT_sub hy
    have hball_int : ball (ψ y) (r / 2) ⊆ interior Ω := by
      refine interior_maximal (fun z hz ↦ ?_) isOpen_ball
      rw [mem_ball, dist_eq_norm] at hz
      let w : EuclideanSpace ℝ (Fin 2) := O + (2 : ℝ) • (z - ψ y)
      have hw_ball : w ∈ closedBall O r := by
        rw [mem_closedBall, dist_eq_norm]
        have hsub : w - O = (2 : ℝ) • (z - ψ y) := add_sub_cancel_left O _
        rw [hsub, norm_smul, Real.norm_of_nonneg zero_le_two]
        linarith
      have hw_mem : w ∈ Ω := hT_sub (hball_sub hw_ball)
      have hz_eq : z = (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • y := by
        dsimp [w, ψ]; module
      rw [hz_eq]
      exact hconv hw_mem hy_mem (by norm_num) (by norm_num) (by norm_num)
    have hr2_le : r / 2 ≤ infDist (ψ y) (frontier Ω) :=
      (le_infDist (frontier_nonempty_of_mem_planarAdmissibleSet hΩ)).mpr fun q hq ↦ by
        by_contra hlt
        push Not at hlt
        rw [dist_comm] at hlt
        exact hq.2 (hball_int hlt)
    linarith
  have hint_Ω := integrableOn_infDist_frontier_rpow hp hcomp
  have hint_const : IntegrableOn (fun _ ↦ (h / 6) ^ p) Thalf volume :=
    integrableOn_const (hs := ((measure_mono hThalf_sub).trans_lt hcomp.measure_lt_top).ne)
  have hint_ge : 3 ^ (-p) * 2 ^ (-p - 3) * D * h ^ (p + 1) ≤ averageDistTerm p Ω := by
    calc 3 ^ (-p) * 2 ^ (-p - 3) * D * h ^ (p + 1)
        = (D * h / 8) * (h / 6) ^ p := by
          have hh6 : h / 6 = 3⁻¹ * (2⁻¹ * h) := by ring
          rw [hh6, Real.mul_rpow (by norm_num) (by positivity),
            Real.mul_rpow (by norm_num) hh_pos.le,
            Real.inv_rpow (by norm_num), Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num),
            Real.rpow_add_one hh_pos.ne']
          have h2pow : (2 : ℝ) ^ (-p - 3) = (2 : ℝ) ^ (-p) / 8 := by
            rw [sub_eq_add_neg, Real.rpow_add two_pos,
              show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
            norm_num
            ring
          rw [h2pow]
          ring
      _ = ∫ _ in Thalf, (h / 6) ^ p := by rw [setIntegral_const, smul_eq_mul, hvol_Thalf]
      _ ≤ ∫ x in Thalf, infDist x (frontier Ω) ^ p :=
          setIntegral_mono_on hint_const (hint_Ω.mono_set hThalf_sub) hThalf_meas
            fun x hx ↦ Real.rpow_le_rpow (by positivity) (hinf_ge x hx) hp
      _ ≤ ∫ x in Ω, infDist x (frontier Ω) ^ p :=
          setIntegral_mono_set hint_Ω
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg infDist_nonneg p)
            (Eventually.of_forall hThalf_sub)
      _ = averageDistTerm p Ω := (averageDistTerm_def p Ω).symm
  set area : ℝ := (μHE[2] Ω).toReal
  set perim : ℝ := (μHE[1] (frontier Ω)).toReal
  have harea_pos : 0 < area := area_pos_of_mem_planarAdmissibleSet hΩ
  have hperim_pos : 0 < perim := perimeter_pos_of_mem_planarAdmissibleSet hΩ
  have h2D_le : 2 * D ≤ perim := two_mul_diam_le_perimeter_of_mem_planarAdmissibleSet hΩ
  have hquot_le : area ^ (p + 1) / perim ^ p ≤ 2 * D * h ^ (p + 1) := by
    calc area ^ (p + 1) / perim ^ p
        ≤ (2 * D * h) ^ (p + 1) / (2 * D) ^ p := by
          refine div_le_div₀ (by positivity)
            (Real.rpow_le_rpow harea_pos.le harea_le (by positivity))
            (Real.rpow_pos_of_pos (by positivity) p)
            (Real.rpow_le_rpow (by positivity) h2D_le hp)
      _ = (2 * D) ^ (p + 1) * h ^ (p + 1) / (2 * D) ^ p := by
          rw [Real.mul_rpow (by positivity) hh_pos.le]
      _ = 2 * D * h ^ (p + 1) := by
          rw [Real.rpow_add_one (by positivity), mul_assoc,
            mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (by positivity) p).ne']
  have hconst_eq : 3 ^ (-p) * 2 ^ (-p - 4) * (2 * D * h ^ (p + 1)) =
      3 ^ (-p) * 2 ^ (-p - 3) * D * h ^ (p + 1) := by
    have h2 : (2 : ℝ) ^ (-p - 4) * 2 = (2 : ℝ) ^ (-p - 3) := by
      rw [← Real.rpow_add_one two_pos.ne']; congr 1; ring
    calc 3 ^ (-p) * 2 ^ (-p - 4) * (2 * D * h ^ (p + 1))
        = 3 ^ (-p) * (2 ^ (-p - 4) * 2) * D * h ^ (p + 1) := by ring
      _ = 3 ^ (-p) * 2 ^ (-p - 3) * D * h ^ (p + 1) := by rw [h2]
  calc 3 ^ (-p) * 2 ^ (-p - 4) * area ^ (p + 1) / perim ^ p
      = 3 ^ (-p) * 2 ^ (-p - 4) * (area ^ (p + 1) / perim ^ p) := mul_div_assoc _ _ _
    _ ≤ 3 ^ (-p) * 2 ^ (-p - 4) * (2 * D * h ^ (p + 1)) :=
        mul_le_mul_of_nonneg_left hquot_le (by positivity)
    _ = 3 ^ (-p) * 2 ^ (-p - 3) * D * h ^ (p + 1) := hconst_eq
    _ ≤ averageDistTerm p Ω := hint_ge

/-- Uniform boundary perimeter upper-bound constant $C_3(p, \lambda)$ for minimizing sequences and
energy minimizers. -/
noncomputable def perimeterUpperBoundConst (p lam : ℝ) : ℝ :=
  3 ^ p * 2 ^ (p + 4) * ratioUpperBoundConst p lam ^ (p + 1) *
    (2 * Real.pi / (p ^ 2 + 3 * p + 2) + 2 * lam + 1)

/-- Definitional unfolding of `perimeterUpperBoundConst`. -/
theorem perimeterUpperBoundConst_def (p lam : ℝ) :
    perimeterUpperBoundConst p lam =
      3 ^ p * 2 ^ (p + 4) * ratioUpperBoundConst p lam ^ (p + 1) *
        (2 * Real.pi / (p ^ 2 + 3 * p + 2) + 2 * lam + 1) := (rfl)

/-- Positivity of `perimeterUpperBoundConst p lam` when `0 ≤ p` and `0 < lam`. -/
theorem perimeterUpperBoundConst_pos {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam) :
    0 < perimeterUpperBoundConst p lam := by
  rw [perimeterUpperBoundConst_def]
  have hC2 : 0 < ratioUpperBoundConst p lam := ratioUpperBoundConst_pos hp hlam
  positivity

/-- For `0 ≤ p` and `0 < lam`, every minimizing sequence `Ωseq` eventually satisfies the uniform
boundary perimeter bound `(μHE[1] (frontier (Ωseq n))).toReal ≤ perimeterUpperBoundConst p lam`. -/
theorem eventually_perimeter_le_of_isMinimizingSeq {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsMinimizingSeq p lam Ωseq) :
    ∀ᶠ n in Filter.atTop,
      (μHE[1] (frontier (Ωseq n))).toReal ≤ perimeterUpperBoundConst p lam := by
  filter_upwards [hmin.eventually_energy_le_unitDisk_add_one hp hlam.le,
    eventually_area_ge_and_ratio_le_of_isMinimizingSeq hp hlam hmin] with n hn_E hpair
  have hΩn : Ωseq n ∈ planarAdmissibleSet := hmin.mem_planarAdmissibleSet n
  set A : ℝ := (μHE[2] (Ωseq n)).toReal
  set P : ℝ := (μHE[1] (frontier (Ωseq n))).toReal
  set C₂ : ℝ := ratioUpperBoundConst p lam
  set M : ℝ := 2 * Real.pi / (p ^ 2 + 3 * p + 2) + 2 * lam + 1
  have hA_pos : 0 < A := area_pos_of_mem_planarAdmissibleSet hΩn
  have hP_pos : 0 < P := perimeter_pos_of_mem_planarAdmissibleSet hΩn
  have hC₂_pos : 0 < C₂ := ratioUpperBoundConst_pos hp hlam
  have hP_le_C₂A : P ≤ C₂ * A := by
    have hn_ratio := hpair.2
    rw [perimeterAreaRatio_def] at hn_ratio
    exact (div_le_iff₀ hA_pos).mp hn_ratio
  have hinv_le : C₂⁻¹ ≤ A / P := by
    rw [inv_eq_one_div, div_le_div_iff₀ hC₂_pos hP_pos, one_mul, mul_comm]
    exact hP_le_C₂A
  have hrpow_le : (C₂ ^ (p + 1))⁻¹ ≤ A ^ (p + 1) / P ^ (p + 1) := by
    calc (C₂ ^ (p + 1))⁻¹ = C₂⁻¹ ^ (p + 1) := (Real.inv_rpow hC₂_pos.le (p + 1)).symm
      _ ≤ (A / P) ^ (p + 1) := Real.rpow_le_rpow (inv_nonneg.mpr hC₂_pos.le) hinv_le (by positivity)
      _ = A ^ (p + 1) / P ^ (p + 1) := Real.div_rpow hA_pos.le hP_pos.le (p + 1)
  have hclaim := averageDistTerm_ge_area_rpow_div_perimeter_rpow hp hΩn
  have havg_le_M : averageDistTerm p (Ωseq n) ≤ M := by
    calc averageDistTerm p (Ωseq n)
        ≤ averageDistTerm p (Ωseq n) + lam * perimeterAreaRatio (Ωseq n) :=
          le_add_of_nonneg_right (mul_nonneg hlam.le (perimeterAreaRatio_nonneg _))
      _ = penalizedAvgDistEnergy p lam (Ωseq n) := (penalizedAvgDistEnergy_def _ _ _).symm
      _ ≤ M := hn_E
  set K : ℝ := 3 ^ p * 2 ^ (p + 4) * C₂ ^ (p + 1)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hK_inv : K⁻¹ = 3 ^ (-p) * 2 ^ (-p - 4) * (C₂ ^ (p + 1))⁻¹ := by
    dsimp [K]
    rw [mul_inv, mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num),
      show -(p + 4) = -p - 4 by ring]
  have hKP_le : K⁻¹ * P ≤ M := by
    calc K⁻¹ * P
        = 3 ^ (-p) * 2 ^ (-p - 4) * ((C₂ ^ (p + 1))⁻¹ * P) := by rw [hK_inv]; ring
      _ ≤ 3 ^ (-p) * 2 ^ (-p - 4) * (A ^ (p + 1) / P ^ (p + 1) * P) := by
          gcongr
      _ = 3 ^ (-p) * 2 ^ (-p - 4) * A ^ (p + 1) / P ^ p := by
          rw [Real.rpow_add_one hP_pos.ne']
          have := hP_pos.ne'
          have := (Real.rpow_pos_of_pos hP_pos p).ne'
          field_simp
      _ ≤ averageDistTerm p (Ωseq n) := hclaim
      _ ≤ M := havg_le_M
  rw [perimeterUpperBoundConst_def]
  calc P = K * (K⁻¹ * P) := by rw [mul_inv_cancel_left₀ hK_pos.ne']
    _ ≤ K * M := mul_le_mul_of_nonneg_left hKP_le hK_pos.le

/-- Every energy minimizer `Ω` for `0 ≤ p` and `0 < lam` satisfies
`(μHE[1] (frontier Ω)).toReal ≤ perimeterUpperBoundConst p lam`. -/
theorem perimeter_le_of_isEnergyMinimizer {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsEnergyMinimizer p lam Ω) :
    (μHE[1] (frontier Ω)).toReal ≤ perimeterUpperBoundConst p lam :=
  ((eventually_perimeter_le_of_isMinimizingSeq hp hlam
    (hmin.isMinimizingSeq_const hp hlam.le)).exists).choose_spec

/-- AM-GM lower bound for `generalizedPenalizedEnergy p C p (p + 1)` at
`C = 3 ^ (-p) * 2 ^ (-p - 4)`: for `0 ≤ p` and every `Ω ∈ planarAdmissibleSet`,
`2 * C ≤ generalizedPenalizedEnergy p C p (p + 1) Ω`. -/
theorem generalizedPenalizedEnergy_ge_two_mul_const {p : ℝ} (hp : 0 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω ∈ planarAdmissibleSet) :
    let C := 3 ^ (-p) * 2 ^ (-p - 4)
    2 * C ≤ generalizedPenalizedEnergy p C p (p + 1) Ω := by
  intro C
  have hC_pos : 0 < C := by dsimp [C]; positivity
  set A : ℝ := (μHE[2] Ω).toReal
  set P : ℝ := (μHE[1] (frontier Ω)).toReal
  have hA_pos : 0 < A := area_pos_of_mem_planarAdmissibleSet hΩ
  have hP_pos : 0 < P := perimeter_pos_of_mem_planarAdmissibleSet hΩ
  set x : ℝ := A ^ (p + 1) / P ^ p
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_inv : P ^ p / A ^ (p + 1) = x⁻¹ := (inv_div _ _).symm
  have hamgm : 2 ≤ x + x⁻¹ := by
    have hsq : 2 * x ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (x - 1)]
    calc 2 = 2 * x / x := (mul_div_cancel_right₀ 2 hx_pos.ne').symm
      _ ≤ (x ^ 2 + 1) / x := div_le_div_of_nonneg_right hsq hx_pos.le
      _ = x + x⁻¹ := by rw [add_div, sq, mul_div_cancel_right₀ x hx_pos.ne', one_div]
  have hclaim : C * x ≤ averageDistTerm p Ω := by
    dsimp [C, x]
    rw [← mul_div_assoc]
    exact averageDistTerm_ge_area_rpow_div_perimeter_rpow hp hΩ
  rw [generalizedPenalizedEnergy_def, mul_div_assoc, hx_inv]
  calc 2 * C = C * 2 := mul_comm 2 C
    _ ≤ C * (x + x⁻¹) := mul_le_mul_of_nonneg_left hamgm hC_pos.le
    _ = C * x + C * x⁻¹ := mul_add C x x⁻¹
    _ ≤ averageDistTerm p Ω + C * x⁻¹ := by gcongr

end DoubleTriangleAndPerimeter

end Papers.arxiv_2201_10100
