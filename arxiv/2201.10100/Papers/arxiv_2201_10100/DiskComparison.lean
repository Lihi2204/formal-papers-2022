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

public import Papers.arxiv_2201_10100.Defs

import PaperLib.Geometry.Convex.Blaschke
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2201_10100.Existence
import Papers.arxiv_2201_10100.HalfPlaneCut
import Papers.arxiv_2201_10100.PreliminaryEstimates
import Papers.arxiv_2201_10100.Scaling
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Rectangle-versus-Disk Energy Comparison and Full-Sequence Translational Counterexample

Strict energy comparison at `(p, lam) = (10, 1)` showing that the rectangle
`[0, 16 / 5] × [0, 8 / 5]` has strictly smaller energy (`< 193 / 100`) than every closed disk in
`ℝ²` (`> 196 / 100`), so no closed disk minimizes `penalizedAvgDistEnergy 10 1`; and construction of
an alternating minimizing sequence at `(10, 1)` admitting no full-sequence translational limit in
`symmDiffDist` (`ratio.tex`, `arXiv:2201.10100`).

## Main declarations

- `rect_mem_planarAdmissibleSet`, `penalizedAvgDistEnergy_ten_one_rect_lt`,
  `minPenalizedAvgDistEnergy_ten_one_lt`, `penalizedAvgDistEnergy_ten_one_closedBall_gt`,
  `not_isEnergyMinimizer_ten_one_closedBall`
- `exists_isMinimizingSeq_ten_one_not_exists_vadd_tendsto_symmDiffDist`

## Source correspondence

- Section 3 (counterexample to full-sequence convergence without subsequence extraction in Lemma
  , lines 748–752)
- Section 4 (discussion of whether disks minimize `E_{p,\lambda}` across parameter regimes,
  lines 1330–1331)

## Formalization Notes

- Refutes full-sequence translational convergence in Lemma 3.3
  (, lines 748–752) via
  `exists_isMinimizingSeq_ten_one_not_exists_vadd_tendsto_symmDiffDist` (see
  `README.md#formalization-notes`, Item 2).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2201_10100

open Convex

private lemma euclideanHausdorffMeasure_two_eq_volume (s : Set (EuclideanSpace ℝ (Fin 2))) :
    μHE[2] s = volume s := by
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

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


/-! ### 1. Strict Rectangle-versus-Disk Energy Comparison at `(p, lam) = (10, 1)` -/

section RectVsDisk

private lemma norm_pair_sub (u₁ v₁ u₂ v₂ : ℝ) :
    ‖(WithLp.toLp 2 ![u₁, v₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![u₂, v₂]‖ =
      Real.sqrt ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]

/-- Every nondegenerate axis-aligned closed rectangle `[a₀, b₀] × [a₁, b₁]` (`a₀ < b₀`, `a₁ < b₁`)
in `EuclideanSpace ℝ (Fin 2)` belongs to `planarAdmissibleSet`. -/
theorem rect_mem_planarAdmissibleSet {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁} ∈
      planarAdmissibleSet := by
  set R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁}
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv
  let box : Fin 2 → Set ℝ := ![Icc a₀ b₀, Icc a₁ b₁]
  have hR_eq : R = e ⁻¹' Set.pi univ box := by
    ext x
    have he : e x = x.ofLp := rfl
    simp only [R, he, mem_ofPred_eq, mem_preimage, mem_univ_pi]
    refine ⟨fun ⟨hx0, hx1⟩ i ↦ ?_, fun h ↦ ⟨h 0, h 1⟩⟩
    fin_cases i <;> assumption
  have hcomp : IsCompact R := by
    rw [hR_eq]
    have hbox_comp : ∀ i : Fin 2, IsCompact (box i) := fun i ↦ by
      fin_cases i <;> exact isCompact_Icc
    simpa [e.image_symm_eq_preimage] using (isCompact_univ_pi hbox_comp).image e.symm.continuous
  have hconv : Convex ℝ R := by
    rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ u v hu hv huv
    exact ⟨convex_Icc a₀ b₀ hx0 hy0 hu hv huv, convex_Icc a₁ b₁ hx1 hy1 hu hv huv⟩
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Ioo a₀ b₀ ∧ x 1 ∈ Set.Ioo a₁ b₁}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
  have hU_sub : U ⊆ R := fun _ ⟨hx0, hx1⟩ ↦ ⟨Ioo_subset_Icc_self hx0, Ioo_subset_Icc_self hx1⟩
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(a₀ + b₀) / 2, (a₁ + b₁) / 2]
  have hm_U : m ∈ U := by
    simp only [U, m, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [mem_planarAdmissibleSet_iff_isConvexBody, isConvexBody_iff]
  exact ⟨hconv, hcomp, ⟨m, interior_maximal hU_sub hU_open hm_U⟩⟩

private lemma mem_vert_segment {c a₁ b₁ : ℝ} (h₁ : a₁ < b₁) {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 = c) (hx1 : x 1 ∈ Icc a₁ b₁) :
    x ∈ segment ℝ (WithLp.toLp 2 ![c, a₁]) (WithLp.toLp 2 ![c, b₁]) := by
  have hH_pos : 0 < b₁ - a₁ := sub_pos.mpr h₁
  set t : ℝ := (x 1 - a₁) / (b₁ - a₁)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx1.1) hH_pos.le
  have ht1 : t ≤ 1 := (div_le_one hH_pos).mpr (sub_le_sub_right hx1.2 a₁)
  refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, ?_⟩
  ext i; fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
      smul_eq_mul, hx0]; ring
  · simp only [Fin.isValue, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul, t]
    have := hH_pos.ne'; field_simp; ring

private lemma mem_horiz_segment {a₀ b₀ c : ℝ} (h₀ : a₀ < b₀) {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 ∈ Icc a₀ b₀) (hx1 : x 1 = c) :
    x ∈ segment ℝ (WithLp.toLp 2 ![a₀, c]) (WithLp.toLp 2 ![b₀, c]) := by
  have hW_pos : 0 < b₀ - a₀ := sub_pos.mpr h₀
  set t : ℝ := (x 0 - a₀) / (b₀ - a₀)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx0.1) hW_pos.le
  have ht1 : t ≤ 1 := (div_le_one hW_pos).mpr (sub_le_sub_right hx0.2 a₀)
  refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, ?_⟩
  ext i; fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
      smul_eq_mul, t]
    have := hW_pos.ne'; field_simp; ring
  · simp only [Fin.isValue, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul, hx1]; ring

private lemma perimeter_rect_le {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    (μHE[1] (frontier
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁})).toReal ≤
      2 * ((b₀ - a₀) + (b₁ - a₁)) := by
  set R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁}
  let v₀₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a₀, a₁]
  let v₁₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![b₀, a₁]
  let v₀₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a₀, b₁]
  let v₁₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![b₀, b₁]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Ioo a₀ b₀ ∧ x 1 ∈ Set.Ioo a₁ b₁}
  have hU_int : U ⊆ interior R := interior_maximal
    (fun _ ⟨hx0, hx1⟩ ↦ ⟨Ioo_subset_Icc_self hx0, Ioo_subset_Icc_self hx1⟩)
    ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)))
  have hR_closed : IsClosed R :=
    (isCompact_of_mem_planarAdmissibleSet (rect_mem_planarAdmissibleSet h₀ h₁)).isClosed
  have hfr_sub : frontier R ⊆
      (segment ℝ v₀₀ v₁₀ ∪ segment ℝ v₀₁ v₁₁) ∪ (segment ℝ v₀₀ v₀₁ ∪ segment ℝ v₁₀ v₁₁) := by
    intro x hx
    have hxR : x ∈ R := hR_closed.frontier_subset hx
    have hx_notU : x ∉ U := fun hxU ↦ hx.2 (hU_int hxU)
    have hcases : x 0 = a₀ ∨ x 0 = b₀ ∨ x 1 = a₁ ∨ x 1 = b₁ := by
      by_contra hnone; push Not at hnone
      exact hx_notU ⟨⟨lt_of_le_of_ne hxR.1.1 hnone.1.symm, lt_of_le_of_ne hxR.1.2 hnone.2.1⟩,
        ⟨lt_of_le_of_ne hxR.2.1 hnone.2.2.1.symm, lt_of_le_of_ne hxR.2.2 hnone.2.2.2⟩⟩
    rcases hcases with hx0 | hx0 | hx1 | hx1
    · exact Or.inr (Or.inl (mem_vert_segment h₁ hx0 hxR.2))
    · exact Or.inr (Or.inr (mem_vert_segment h₁ hx0 hxR.2))
    · exact Or.inl (Or.inl (mem_horiz_segment h₀ hxR.1 hx1))
    · exact Or.inl (Or.inr (mem_horiz_segment h₀ hxR.1 hx1))
  have hn1 : ‖v₁₀ - v₀₀‖ = b₀ - a₀ := by
    rw [norm_pair_sub]; simp [sub_self, Real.sqrt_sq (sub_nonneg.mpr h₀.le)]
  have hn2 : ‖v₁₁ - v₀₁‖ = b₀ - a₀ := by
    rw [norm_pair_sub]; simp [sub_self, Real.sqrt_sq (sub_nonneg.mpr h₀.le)]
  have hn3 : ‖v₀₁ - v₀₀‖ = b₁ - a₁ := by
    rw [norm_pair_sub]; simp [sub_self, Real.sqrt_sq (sub_nonneg.mpr h₁.le)]
  have hn4 : ‖v₁₁ - v₁₀‖ = b₁ - a₁ := by
    rw [norm_pair_sub]; simp [sub_self, Real.sqrt_sq (sub_nonneg.mpr h₁.le)]
  have hmeas_le : μHE[1] (frontier R) ≤ ENNReal.ofReal (2 * ((b₀ - a₀) + (b₁ - a₁))) := by
    calc μHE[1] (frontier R)
        ≤ μHE[1] ((segment ℝ v₀₀ v₁₀ ∪ segment ℝ v₀₁ v₁₁) ∪
            (segment ℝ v₀₀ v₀₁ ∪ segment ℝ v₁₀ v₁₁)) := measure_mono hfr_sub
      _ ≤ (μHE[1] (segment ℝ v₀₀ v₁₀) + μHE[1] (segment ℝ v₀₁ v₁₁)) +
            (μHE[1] (segment ℝ v₀₀ v₀₁) + μHE[1] (segment ℝ v₁₀ v₁₁)) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
      _ = (ENNReal.ofReal (b₀ - a₀) + ENNReal.ofReal (b₀ - a₀)) +
            (ENNReal.ofReal (b₁ - a₁) + ENNReal.ofReal (b₁ - a₁)) := by
          simp_rw [euclideanHausdorffMeasure_one_segment, hn1, hn2, hn3, hn4]
      _ = ENNReal.ofReal (2 * ((b₀ - a₀) + (b₁ - a₁))) := by
          have hW : 0 ≤ b₀ - a₀ := sub_nonneg.mpr h₀.le
          have hH : 0 ≤ b₁ - a₁ := sub_nonneg.mpr h₁.le
          rw [← ENNReal.ofReal_add hW hW, ← ENNReal.ofReal_add hH hH,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
  rwa [ENNReal.toReal_ofReal (by linarith)] at hreal

/-- At `(p, lam) = (10, 1)`, the closed rectangle `[0, 16 / 5] × [0, 8 / 5]` in
`EuclideanSpace ℝ (Fin 2)` has penalized energy strictly less than `193 / 100`. -/
theorem penalizedAvgDistEnergy_ten_one_rect_lt :
    penalizedAvgDistEnergy 10 1
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 (16 / 5) ∧ x 1 ∈ Set.Icc 0 (8 / 5)} <
      193 / 100 := by
  set R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Icc 0 (16 / 5) ∧ x 1 ∈ Set.Icc 0 (8 / 5)}
  have hR_mem : R ∈ planarAdmissibleSet :=
    rect_mem_planarAdmissibleSet (by norm_num) (by norm_num)
  have hR_comp : IsCompact R := isCompact_of_mem_planarAdmissibleSet hR_mem
  have harea : (μHE[2] R).toReal = 128 / 25 := by
    rw [euclideanHausdorffMeasure_two_eq_volume,
      volume_rect_eq (by norm_num : (0 : ℝ) ≤ 16 / 5) 0 (8 / 5),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hperim : (μHE[1] (frontier R)).toReal ≤ 48 / 5 :=
    (perimeter_rect_le (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have hratio : perimeterAreaRatio R ≤ 15 / 8 := by rw [perimeterAreaRatio_def, harea]; linarith
  have hbot_fr : ∀ s ∈ Icc (0 : ℝ) (16 / 5),
      (WithLp.toLp 2 ![s, 0] : EuclideanSpace ℝ (Fin 2)) ∈ frontier R := fun s hs ↦ by
    refine ⟨subset_closure ⟨hs, ⟨le_rfl, by norm_num⟩⟩, fun hint ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
    have hz_R : (WithLp.toLp 2 ![s, -(δ / 2)] : EuclideanSpace ℝ (Fin 2)) ∈ R :=
      interior_subset (hδ_ball (by
        rw [mem_ball, dist_eq_norm, norm_pair_sub]
        simp only [sub_self, zero_pow two_ne_zero, sub_zero, zero_add, neg_sq,
          Real.sqrt_sq (half_pos hδ_pos).le]; linarith))
    linarith [show -(δ / 2) ≥ 0 from hz_R.2.1]
  have htop_fr : ∀ s ∈ Icc (0 : ℝ) (16 / 5),
      (WithLp.toLp 2 ![s, 8 / 5] : EuclideanSpace ℝ (Fin 2)) ∈ frontier R := fun s hs ↦ by
    refine ⟨subset_closure ⟨hs, ⟨by norm_num, le_rfl⟩⟩, fun hint ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
    have hz_R : (WithLp.toLp 2 ![s, 8 / 5 + δ / 2] : EuclideanSpace ℝ (Fin 2)) ∈ R :=
      interior_subset (hδ_ball (by
        rw [mem_ball, dist_eq_norm, norm_pair_sub]
        simp only [sub_self, zero_pow two_ne_zero, add_sub_cancel_left, zero_add,
          Real.sqrt_sq (half_pos hδ_pos).le]; linarith))
    linarith [show 8 / 5 + δ / 2 ≤ 8 / 5 from hz_R.2.2]
  let g : ℝ → ℝ := fun y ↦ min y (8 / 5 - y) ^ 10
  have hg_cont : Continuous g :=
    (continuous_id.min (continuous_const.sub continuous_id)).pow 10
  have hpt_le : ∀ x ∈ R, infDist x (frontier R) ^ (10 : ℝ) ≤ g (x 1) := by
    intro x hx
    have hx_eq : x = WithLp.toLp 2 ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    have h1 : infDist x (frontier R) ≤ x 1 := by
      refine (infDist_le_dist_of_mem (hbot_fr (x 0) hx.1)).trans_eq ?_
      have hdist : dist x (WithLp.toLp 2 ![x 0, 0]) =
          ‖(WithLp.toLp 2 ![x 0, x 1] : EuclideanSpace ℝ (Fin 2)) -
            WithLp.toLp 2 ![x 0, 0]‖ := by rw [dist_eq_norm, ← hx_eq]
      rw [hdist, norm_pair_sub]; simp [sub_self, Real.sqrt_sq hx.2.1]
    have h2 : infDist x (frontier R) ≤ 8 / 5 - x 1 := by
      refine (infDist_le_dist_of_mem (htop_fr (x 0) hx.1)).trans_eq ?_
      have hdist : dist x (WithLp.toLp 2 ![x 0, 8 / 5]) =
          ‖(WithLp.toLp 2 ![x 0, x 1] : EuclideanSpace ℝ (Fin 2)) -
            WithLp.toLp 2 ![x 0, 8 / 5]‖ := by rw [dist_eq_norm, ← hx_eq]
      have hsub : (x 1 - 8 / 5) ^ 2 = (8 / 5 - x 1) ^ 2 := by ring
      rw [hdist, norm_pair_sub, sub_self, zero_pow two_ne_zero, zero_add, hsub,
        Real.sqrt_sq (sub_nonneg.mpr hx.2.2)]
    rw [show (10 : ℝ) = (10 : ℕ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ infDist_nonneg (le_min h1 h2) 10
  have hint_lhs : IntegrableOn (fun x ↦ infDist x (frontier R) ^ (10 : ℝ)) R volume :=
    integrableOn_infDist_frontier_rpow (by norm_num) hR_comp
  have hint_rhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ g (x 1)) R volume :=
    (hg_cont.comp (PiLp.continuous_apply 2 _ 1)).continuousOn.integrableOn_compact hR_comp
  have havg_le_int : averageDistTerm 10 R ≤ ∫ x in R, g (x 1) := by
    rw [averageDistTerm_def]
    exact setIntegral_mono_on hint_lhs hint_rhs hR_comp.measurableSet hpt_le
  have hint_prod_eval : (∫ x in R, g (x 1)) =
      (16 / 5 : ℝ) * ∫ y in Icc (0 : ℝ) (8 / 5), g y := by
    have hmp := measurePreserving_euclFinTwoToProd.setIntegral_image_emb
      euclFinTwoToProd.measurableEmbedding (fun p : ℝ × ℝ ↦ g p.2) R
    rw [image_euclFinTwoToProd_rect] at hmp
    have hmp' : (∫ x in R, g (x 1)) =
        ∫ p in Icc (0 : ℝ) (16 / 5) ×ˢ Icc (0 : ℝ) (8 / 5), g p.2 := by
      rw [hmp]
      exact setIntegral_congr_fun hR_comp.measurableSet fun x _ ↦ by rw [euclFinTwoToProd_apply]
    have hint_p : IntegrableOn (fun p : ℝ × ℝ ↦ g p.2)
        (Icc (0 : ℝ) (16 / 5) ×ˢ Icc (0 : ℝ) (8 / 5)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hg_cont.comp continuous_snd).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [hmp', Measure.volume_eq_prod, setIntegral_prod _ hint_p]
    simp only [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 16 / 5),
      sub_zero, smul_eq_mul]
  have hint_1d : (∫ y in Icc (0 : ℝ) (8 / 5), g y) = 2 * (4 / 5) ^ 11 / 11 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 8 / 5),
      ← intervalIntegral.integral_add_adjacent_intervals
        (b := (4 / 5 : ℝ)) (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
    have hleft : (∫ y in (0 : ℝ)..(4 / 5), g y) = (4 / 5) ^ 11 / 11 := by
      have hcongr : (∫ y in (0 : ℝ)..(4 / 5), g y) = ∫ y in (0 : ℝ)..(4 / 5), y ^ 10 := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 5)] at hy
        dsimp [g]
        rw [min_eq_left (by linarith [hy.2])]
      rw [hcongr, integral_pow]
      norm_num
    have hright : (∫ y in (4 / 5 : ℝ)..(8 / 5), g y) = (4 / 5) ^ 11 / 11 := by
      have hcongr : (∫ y in (4 / 5 : ℝ)..(8 / 5), g y) =
          ∫ y in (4 / 5 : ℝ)..(8 / 5), (8 / 5 - y) ^ 10 := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le (by norm_num : (4 / 5 : ℝ) ≤ 8 / 5)] at hy
        dsimp [g]
        rw [min_eq_right (by linarith [hy.1])]
      have hsub := intervalIntegral.integral_comp_sub_left (a := (4 / 5 : ℝ)) (b := 8 / 5)
        (fun u : ℝ ↦ u ^ 10) (8 / 5)
      rw [hcongr, hsub, sub_self, show (8 / 5 : ℝ) - 4 / 5 = 4 / 5 by norm_num, integral_pow]
      norm_num
    rw [hleft, hright]
    ring
  rw [penalizedAvgDistEnergy_def, one_mul]
  have havg_bound : averageDistTerm 10 R ≤ (16 / 5 : ℝ) * (2 * (4 / 5) ^ 11 / 11) := by
    rwa [hint_prod_eval, hint_1d] at havg_le_int
  calc averageDistTerm 10 R + perimeterAreaRatio R
      ≤ (16 / 5 : ℝ) * (2 * (4 / 5) ^ 11 / 11) + 15 / 8 := add_le_add havg_bound hratio
    _ < 193 / 100 := by norm_num

/-- At `(p, lam) = (10, 1)`, the infimum energy `minPenalizedAvgDistEnergy 10 1` over
`planarAdmissibleSet` is strictly less than `193 / 100`. -/
theorem minPenalizedAvgDistEnergy_ten_one_lt :
    minPenalizedAvgDistEnergy 10 1 < 193 / 100 :=
  (minPenalizedAvgDistEnergy_le_of_mem (by norm_num) zero_le_one
    (rect_mem_planarAdmissibleSet (by norm_num : (0 : ℝ) < 16 / 5)
      (by norm_num : (0 : ℝ) < 8 / 5))).trans_lt penalizedAvgDistEnergy_ten_one_rect_lt

/-- At `(p, lam) = (10, 1)`, every closed disk `Metric.closedBall c r` of positive radius `0 < r`
has penalized energy strictly greater than `196 / 100`. -/
theorem penalizedAvgDistEnergy_ten_one_closedBall_gt (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) :
    196 / 100 < penalizedAvgDistEnergy 10 1 (Metric.closedBall c r) := by
  rw [penalizedAvgDistEnergy_closedBall c hr (by norm_num)]
  have hrpow12 : r ^ (10 + 2 : ℝ) = r ^ 12 := by
    rw [show (10 + 2 : ℝ) = (12 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hrpow12, show (10 : ℝ) ^ 2 + 3 * 10 + 2 = 132 by norm_num, mul_one]
  set t : ℝ := (19 / 21) * r
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hr_eq : r = (21 / 19) * t := by dsimp [t]; ring
  have hpoly_nn : 0 ≤ t ^ 13 - 13 * t + 12 := by
    have hfac : t ^ 13 - 13 * t + 12 =
        (t - 1) ^ 2 * (t ^ 11 + 2 * t ^ 10 + 3 * t ^ 9 + 4 * t ^ 8 + 5 * t ^ 7 +
          6 * t ^ 6 + 7 * t ^ 5 + 8 * t ^ 4 + 9 * t ^ 3 + 10 * t ^ 2 + 11 * t + 12) := by ring
    rw [hfac]
    positivity
  have hamgm13 : 13 ≤ t ^ 12 + 12 / t := by
    have hdiv : 0 ≤ (t ^ 13 - 13 * t + 12) / t := div_nonneg hpoly_nn ht_pos.le
    have hexp : (t ^ 13 - 13 * t + 12) / t = t ^ 12 - 13 + 12 / t := by
      have := ht_pos.ne'; field_simp
    linarith
  have hpi : (157 / 50 : ℝ) < Real.pi := by
    linarith [Real.pi_gt_d2]
  have hcoeff : (19 / 126 : ℝ) ≤ (157 / 3300 : ℝ) * (21 / 19) ^ 12 := by norm_num
  have hr12_pos : 0 < r ^ 12 := pow_pos hr 12
  calc (196 / 100 : ℝ)
      < 247 / 126 := by norm_num
    _ = (19 / 126) * 13 := by norm_num
    _ ≤ (19 / 126) * (t ^ 12 + 12 / t) := by gcongr
    _ = (19 / 126) * t ^ 12 + 2 / ((21 / 19) * t) := by
        have := ht_pos.ne'; field_simp; ring
    _ ≤ ((157 / 3300 : ℝ) * (21 / 19) ^ 12) * t ^ 12 + 2 / ((21 / 19) * t) := by gcongr
    _ = (157 / 3300 : ℝ) * r ^ 12 + 2 / r := by rw [hr_eq]; ring
    _ < 2 * Real.pi * r ^ 12 / 132 + 2 / r := by
        have hlt : (157 / 3300 : ℝ) * r ^ 12 < 2 * Real.pi * r ^ 12 / 132 := by
          have h1 : (157 / 3300 : ℝ) < 2 * Real.pi / 132 := by linarith
          calc (157 / 3300 : ℝ) * r ^ 12 < (2 * Real.pi / 132) * r ^ 12 :=
                mul_lt_mul_of_pos_right h1 hr12_pos
            _ = 2 * Real.pi * r ^ 12 / 132 := by ring
        linarith

/-- At `(p, lam) = (10, 1)`, no closed ball `Metric.closedBall c r` (for any center `c` and any real
radius `r`) minimizes `penalizedAvgDistEnergy 10 1` over `planarAdmissibleSet`. -/
theorem not_isEnergyMinimizer_ten_one_closedBall (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ¬ IsEnergyMinimizer 10 1 (Metric.closedBall c r) := by
  intro hmin
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hne := nonempty_of_mem_planarAdmissibleSet hmin.mem_planarAdmissibleSet
    rw [closedBall_eq_empty.mpr hr_neg] at hne
    exact not_nonempty_empty hne
  · have hsing : closedBall c 0 = {c} := closedBall_zero
    exact singleton_notMem_planarAdmissibleSet c (hsing ▸ hmin.mem_planarAdmissibleSet)
  · have hle := hmin.le_of_mem
      (rect_mem_planarAdmissibleSet (by norm_num : (0 : ℝ) < 16 / 5)
        (by norm_num : (0 : ℝ) < 8 / 5))
    linarith [penalizedAvgDistEnergy_ten_one_closedBall_gt c hr_pos,
      penalizedAvgDistEnergy_ten_one_rect_lt]

end RectVsDisk


/-! ### 2. Counterexample to Full-Sequence Convergence Modulo Translations -/

section Counterexample

private noncomputable def centroid2D (S : Set (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  (volume.real S)⁻¹ • ∫ y in S, y

private lemma centroid2D_vadd {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ∈ planarAdmissibleSet) (v : EuclideanSpace ℝ (Fin 2)) :
    centroid2D (v +ᵥ S) = v + centroid2D S := by
  have hcomp : IsCompact S := isCompact_of_mem_planarAdmissibleSet hS
  have hvol_pos : 0 < volume.real S := by
    rw [measureReal_def, ← euclideanHausdorffMeasure_two_eq_volume]
    exact area_pos_of_mem_planarAdmissibleSet hS
  have himg : (v + ·) '' S = v +ᵥ S := by
    ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ v) S volume :=
    integrableOn_const (hs := hcomp.measure_lt_top.ne)
  have hint_id : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) S volume :=
    continuous_id.continuousOn.integrableOn_compact hcomp
  have hint_eq : (∫ y in v +ᵥ S, y) = volume.real S • v + ∫ x in S, x := by
    rw [← himg, (measurePreserving_add_left volume v).setIntegral_image_emb
      (Homeomorph.addLeft v).toMeasurableEquiv.measurableEmbedding (fun y ↦ y) S,
      integral_add hint_const hint_id, setIntegral_const]
  have hvol_vadd : volume.real (v +ᵥ S) = volume.real S := by
    rw [measureReal_def, measure_vadd, ← measureReal_def]
  dsimp [centroid2D]
  rw [hvol_vadd, hint_eq, smul_add, inv_smul_smul₀ hvol_pos.ne']

private lemma centroid2D_image_linearIsometryEquiv
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    centroid2D (Q '' S) = Q (centroid2D S) := by
  have hvol : volume.real (Q '' S) = volume.real S := by
    rw [measureReal_def, ← euclideanHausdorffMeasure_two_eq_volume,
      Q.isometry.euclideanHausdorffMeasure_image,
      euclideanHausdorffMeasure_two_eq_volume, ← measureReal_def]
  have hint : (∫ y in Q '' S, y) = Q (∫ x in S, x) := by
    rw [Q.measurePreserving.setIntegral_image_emb
      Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun y ↦ y) S]
    exact Q.toLinearIsometry.integral_comp_comm _
  dsimp [centroid2D]
  rw [hvol, hint, map_smul]

private noncomputable def householderLinearIsometryEquiv {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ≠ 0) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ z - (2 * ⟪w, z⟫ / ‖w‖ ^ 2) • w
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hf_add : ∀ x y, f (x + y) = f x + f y := fun x y ↦ by
    dsimp [f]; rw [inner_add_right, mul_add, add_div, add_smul]; abel
  have hf_smul : ∀ (r : ℝ) x, f (r • x) = r • f x := fun r x ↦ by
    dsimp [f]; rw [real_inner_smul_right]
    rw [show 2 * (r * ⟪w, x⟫) / ‖w‖ ^ 2 = r * (2 * ⟪w, x⟫ / ‖w‖ ^ 2) by ring, mul_smul, smul_sub]
  have hf_inv : ∀ z, f (f z) = z := fun z ↦ by
    dsimp [f]
    have hinner : ⟪w, z - (2 * ⟪w, z⟫ / ‖w‖ ^ 2) • w⟫ = -⟪w, z⟫ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have := hw_pos.ne'; field_simp; ring
    rw [hinner, show 2 * -⟪w, z⟫ / ‖w‖ ^ 2 = -(2 * ⟪w, z⟫ / ‖w‖ ^ 2) by ring, neg_smul,
      sub_neg_eq_add, sub_add_cancel]
  have hf_norm : ∀ z, ‖f z‖ = ‖z‖ := fun z ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    dsimp [f]
    set c : ℝ := 2 * ⟪w, z⟫ / ‖w‖ ^ 2
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm w z]
    dsimp [c]; have := hw_pos.ne'; field_simp; ring
  { toFun := f, map_add' := hf_add, map_smul' := hf_smul,
    invFun := f, left_inv := hf_inv, right_inv := hf_inv, norm_map' := hf_norm }

private lemma exists_linearIsometryEquiv_map_eq {x₀ y : EuclideanSpace ℝ (Fin 2)}
    (hnorm : ‖y‖ = ‖x₀‖) :
    ∃ Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), Q x₀ = y := by
  by_cases hxy : x₀ = y
  · exact ⟨LinearIsometryEquiv.refl ℝ _, hxy⟩
  · have hw : x₀ - y ≠ 0 := sub_ne_zero.mpr hxy
    refine ⟨householderLinearIsometryEquiv hw, ?_⟩
    change x₀ - (2 * ⟪x₀ - y, x₀⟫ / ‖x₀ - y‖ ^ 2) • (x₀ - y) = y
    have hw_pos : 0 < ‖x₀ - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    have hnum : 2 * ⟪x₀ - y, x₀⟫ = ‖x₀ - y‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm y x₀, hnorm]
      ring
    rw [hnum, div_self hw_pos.ne', one_smul, sub_sub_cancel]

private lemma exists_linearIsometryEquiv_image_ne_vadd_of_not_closedBall
    {K₀ : Set (EuclideanSpace ℝ (Fin 2))} (hK₀ : K₀ ∈ planarAdmissibleSet)
    (hcent : centroid2D K₀ = 0) (hnot_ball : ∀ r : ℝ, K₀ ≠ Metric.closedBall 0 r) :
    ∃ Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ v : EuclideanSpace ℝ (Fin 2), Q '' K₀ ≠ v +ᵥ K₀ := by
  by_contra h_all
  push Not at h_all
  have hQ_inv : ∀ Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), Q '' K₀ = K₀ := by
    intro Q
    obtain ⟨v, hv⟩ := h_all Q
    have h1 := congrArg centroid2D hv
    rw [centroid2D_image_linearIsometryEquiv, centroid2D_vadd hK₀, hcent, map_zero, add_zero] at h1
    subst h1
    simpa using hv
  have hcomp : IsCompact K₀ := isCompact_of_mem_planarAdmissibleSet hK₀
  have hconv : Convex ℝ K₀ := convex_of_mem_planarAdmissibleSet hK₀
  have hne : K₀.Nonempty := nonempty_of_mem_planarAdmissibleSet hK₀
  obtain ⟨x₀, hx₀, hx₀_max⟩ := hcomp.exists_isMaxOn hne continuous_norm.continuousOn
  set R : ℝ := ‖x₀‖
  have hK₀_sub : K₀ ⊆ closedBall 0 R := fun x hx ↦
    mem_closedBall_zero_iff.mpr (isMaxOn_iff.mp hx₀_max x hx)
  have hR_pos : 0 < R := by
    rcases (norm_nonneg x₀).eq_or_lt with h0 | hpos
    · exfalso
      have hzero : ∀ x ∈ K₀, x = 0 := fun x hx ↦
        norm_le_zero_iff.mp (h0 ▸ isMaxOn_iff.mp hx₀_max x hx)
      have hsing : K₀ = {0} := Subset.antisymm
        (fun x hx ↦ Set.mem_singleton_iff.mpr (hzero x hx))
        (by obtain ⟨p, hp⟩ := hne
            rintro _ rfl
            exact hzero p hp ▸ hp)
      exact singleton_zero_notMem_planarAdmissibleSet (hsing ▸ hK₀)
    · exact hpos
  have hsph_sub : sphere (0 : EuclideanSpace ℝ (Fin 2)) R ⊆ K₀ := by
    intro y hy
    obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_map_eq (mem_sphere_zero_iff_norm.mp hy)
    rw [← hQ_inv Q]
    exact ⟨x₀, hx₀, hQ⟩
  have hball_sub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ⊆ K₀ := by
    intro z hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    let u : EuclideanSpace ℝ (Fin 2) :=
      if z = 0 then EuclideanSpace.single 0 1 else perpUnit z
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; split_ifs with hz0 <;> [simp; exact norm_perpUnit hz0]
    have hzu : ⟪z, u⟫ = 0 := by
      dsimp [u]; split_ifs with hz0 <;> [simp [hz0]; exact inner_self_perpUnit z]
    set t : ℝ := Real.sqrt (R ^ 2 - ‖z‖ ^ 2)
    have ht_sq : t ^ 2 = R ^ 2 - ‖z‖ ^ 2 :=
      Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg z) hzR 2))
    have hp_sph : z + t • u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
      rw [mem_sphere_zero_iff_norm]
      refine (sq_eq_sq₀ (norm_nonneg _) hR_pos.le).mp ?_
      rw [norm_add_sq_real, real_inner_smul_right, hzu, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, hu_norm, one_pow, mul_one, mul_zero, mul_zero, add_zero, ht_sq, add_sub_cancel]
    have hq_sph : z - t • u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) R := by
      rw [mem_sphere_zero_iff_norm]
      refine (sq_eq_sq₀ (norm_nonneg _) hR_pos.le).mp ?_
      rw [norm_sub_sq_real, real_inner_smul_right, hzu, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, hu_norm, one_pow, mul_one, mul_zero, mul_zero, sub_zero, ht_sq, add_sub_cancel]
    have hmid : (1 / 2 : ℝ) • (z + t • u) + (1 / 2 : ℝ) • (z - t • u) = z := by module
    rw [← hmid]
    exact hconv (hsph_sub hp_sph) (hsph_sub hq_sph) (by norm_num) (by norm_num) (by norm_num)
  exact hnot_ball R (Subset.antisymm hK₀_sub hball_sub)

private lemma hausdorffDist_vadd_le_norm (u v : EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Metric.hausdorffDist (u +ᵥ S) (v +ᵥ S) ≤ ‖u - v‖ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine hausdorffDist_le_of_mem_dist (norm_nonneg _) ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨v + s, ⟨s, hs, rfl⟩, ?_⟩
      simp [vadd_eq_add, dist_eq_norm]
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨u + s, ⟨s, hs, rfl⟩, ?_⟩
      simp [vadd_eq_add, dist_eq_norm, norm_sub_rev]

private lemma exists_eq_vadd_of_tendsto_hausdorffDist
    {S Ω : Set (EuclideanSpace ℝ (Fin 2))} (hS : S ∈ planarAdmissibleSet)
    (hΩ : Ω ∈ planarAdmissibleSet) {y : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hhd : Filter.Tendsto (fun k ↦ Metric.hausdorffDist (y k +ᵥ S) Ω) Filter.atTop (𝓝 0)) :
    ∃ v : EuclideanSpace ℝ (Fin 2), Ω = v +ᵥ S := by
  obtain ⟨s₀, hs₀⟩ := nonempty_of_mem_planarAdmissibleSet hS
  obtain ⟨M, hΩ_M⟩ := (isBounded_of_mem_planarAdmissibleSet hΩ).subset_closedBall 0
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hhd.eventually (gt_mem_nhds zero_lt_one))
  set B : ℝ := 1 + max M 0 + ‖s₀‖
  have hmem_B : ∀ m : ℕ, y (m + N) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) B := by
    intro m
    have hdm : hausdorffDist (y (m + N) +ᵥ S) Ω < 1 := hN (m + N) (Nat.le_add_left N m)
    have hSm : y (m + N) +ᵥ S ∈ planarAdmissibleSet :=
      (vadd_mem_planarAdmissibleSet (y (m + N))).mpr hS
    have hfin : hausdorffEDist (y (m + N) +ᵥ S) Ω ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded
        (nonempty_of_mem_planarAdmissibleSet hSm) (nonempty_of_mem_planarAdmissibleSet hΩ)
        (isBounded_of_mem_planarAdmissibleSet hSm) (isBounded_of_mem_planarAdmissibleSet hΩ)
    have hys₀ : y (m + N) + s₀ ∈ y (m + N) +ᵥ S := ⟨s₀, hs₀, rfl⟩
    obtain ⟨w, hwΩ, hdist⟩ := exists_dist_lt_of_hausdorffDist_lt hys₀ hdm hfin
    have hw_norm : ‖w‖ ≤ max M 0 :=
      (mem_closedBall_zero_iff.mp (hΩ_M hwΩ)).trans (le_max_left M 0)
    rw [dist_eq_norm] at hdist
    rw [mem_closedBall_zero_iff]
    have htri : ‖y (m + N)‖ ≤ ‖y (m + N) + s₀ - w‖ + ‖w‖ + ‖s₀‖ := by
      calc ‖y (m + N)‖ = ‖(y (m + N) + s₀ - w) + w - s₀‖ := by abel_nf
        _ ≤ ‖(y (m + N) + s₀ - w) + w‖ + ‖s₀‖ := norm_sub_le _ _
        _ ≤ ‖y (m + N) + s₀ - w‖ + ‖w‖ + ‖s₀‖ := by gcongr; exact norm_add_le _ _
    dsimp [B]
    linarith
  obtain ⟨v, _, φ, hφ, hv_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) B).tendsto_subseq hmem_B
  refine ⟨v, ?_⟩
  have hvS : v +ᵥ S ∈ planarAdmissibleSet := (vadd_mem_planarAdmissibleSet v).mpr hS
  have hfin_vΩ : hausdorffEDist (v +ᵥ S) Ω ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded
      (nonempty_of_mem_planarAdmissibleSet hvS) (nonempty_of_mem_planarAdmissibleSet hΩ)
      (isBounded_of_mem_planarAdmissibleSet hvS) (isBounded_of_mem_planarAdmissibleSet hΩ)
  have hhd_zero : hausdorffDist (v +ᵥ S) Ω = 0 := by
    refine le_antisymm ?_ hausdorffDist_nonneg
    have hsub_top : Tendsto (fun j ↦ φ j + N) atTop atTop :=
      StrictMono.tendsto_atTop fun a b hab ↦ Nat.add_lt_add_right (hφ hab) N
    have hrhs_zero : Tendsto
        (fun j ↦ ‖v - y (φ j + N)‖ + hausdorffDist (y (φ j + N) +ᵥ S) Ω) atTop (𝓝 0) := by
      have hn : Tendsto (fun j ↦ ‖v - y (φ j + N)‖) atTop (𝓝 0) := by
        simpa [dist_eq_norm, norm_sub_rev] using tendsto_iff_dist_tendsto_zero.mp hv_lim
      simpa using hn.add (hhd.comp hsub_top)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_zero (Eventually.of_forall fun j ↦ ?_)
    have hj_mem : y (φ j + N) +ᵥ S ∈ planarAdmissibleSet :=
      (vadd_mem_planarAdmissibleSet (y (φ j + N))).mpr hS
    have hfin1 : hausdorffEDist (v +ᵥ S) (y (φ j + N) +ᵥ S) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded
        (nonempty_of_mem_planarAdmissibleSet hvS) (nonempty_of_mem_planarAdmissibleSet hj_mem)
        (isBounded_of_mem_planarAdmissibleSet hvS) (isBounded_of_mem_planarAdmissibleSet hj_mem)
    dsimp only
    linarith [hausdorffDist_triangle (u := Ω) hfin1,
      hausdorffDist_vadd_le_norm v (y (φ j + N)) S]
  exact ((isClosed_of_mem_planarAdmissibleSet hvS).hausdorffDist_zero_iff_eq
    (isClosed_of_mem_planarAdmissibleSet hΩ) hfin_vΩ).mp hhd_zero |>.symm

/-- **Counterexample to unconditional full-sequence convergence modulo translations**: at
`(p, lam) = (10, 1)`, there exists a minimizing sequence `Ωseq` of `penalizedAvgDistEnergy 10 1` in
`planarAdmissibleSet` for which no admissible set `Ω ∈ planarAdmissibleSet` and no sequence of
translation vectors `x : ℕ → EuclideanSpace ℝ (Fin 2)` satisfy
`symmDiffDist (x n +ᵥ Ωseq n) Ω → 0` along the full sequence. -/
theorem exists_isMinimizingSeq_ten_one_not_exists_vadd_tendsto_symmDiffDist :
    ∃ Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2)),
      IsMinimizingSeq 10 1 Ωseq ∧
        ¬ ∃ Ω ∈ planarAdmissibleSet, ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
          Filter.Tendsto (fun n ↦ symmDiffDist (x n +ᵥ Ωseq n) Ω) Filter.atTop (𝓝 0) := by
  obtain ⟨Ω₀, hΩ₀_min, -, -⟩ := exists_isEnergyMinimizer (p := 10) (lam := 1) (by norm_num)
    zero_lt_one
  set K₀ : Set (EuclideanSpace ℝ (Fin 2)) := -centroid2D Ω₀ +ᵥ Ω₀
  have hK₀_min : IsEnergyMinimizer 10 1 K₀ :=
    (isEnergyMinimizer_vadd_iff (-centroid2D Ω₀)).mpr hΩ₀_min
  have hK₀_mem : K₀ ∈ planarAdmissibleSet := hK₀_min.mem_planarAdmissibleSet
  have hK₀_cent : centroid2D K₀ = 0 := by
    rw [centroid2D_vadd hΩ₀_min.mem_planarAdmissibleSet, neg_add_cancel]
  have hK₀_not_ball : ∀ r : ℝ, K₀ ≠ Metric.closedBall 0 r := fun r hEq ↦
    not_isEnergyMinimizer_ten_one_closedBall 0 r (hEq ▸ hK₀_min)
  obtain ⟨Q, hQ_ne⟩ :=
    exists_linearIsometryEquiv_image_ne_vadd_of_not_closedBall hK₀_mem hK₀_cent hK₀_not_ball
  have hQK₀_eq : (Q : _ → _) '' K₀ = (Q.toAffineIsometryEquiv : _ → _) '' K₀ := rfl
  have hQK₀_min : IsEnergyMinimizer 10 1 (Q '' K₀) := by
    rw [hQK₀_eq]
    exact (isEnergyMinimizer_image_affineIsometryEquiv_iff Q.toAffineIsometryEquiv).mpr hK₀_min
  have hQK₀_mem : Q '' K₀ ∈ planarAdmissibleSet := hQK₀_min.mem_planarAdmissibleSet
  let Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n ↦ if Even n then K₀ else Q '' K₀
  have hseq_min : IsMinimizingSeq 10 1 Ωseq := by
    rw [isMinimizingSeq_iff]
    refine ⟨fun n ↦ by dsimp [Ωseq]; split_ifs <;> assumption, ?_⟩
    have heq : ∀ n, penalizedAvgDistEnergy 10 1 (Ωseq n) = minPenalizedAvgDistEnergy 10 1 := by
      intro n; dsimp [Ωseq]; split_ifs
      · exact hK₀_min.energy_eq_min (by norm_num) zero_le_one
      · exact hQK₀_min.energy_eq_min (by norm_num) zero_le_one
    simp_rw [heq]; exact tendsto_const_nhds
  refine ⟨Ωseq, hseq_min, ?_⟩
  rintro ⟨Ω, hΩ, x, hd⟩
  have hshift_mem : ∀ n, x n +ᵥ Ωseq n ∈ planarAdmissibleSet := fun n ↦
    (vadd_mem_planarAdmissibleSet (x n)).mpr (hseq_min.mem_planarAdmissibleSet n)
  have hhd : Tendsto (fun n ↦ Metric.hausdorffDist (x n +ᵥ Ωseq n) Ω) atTop (𝓝 0) :=
    (tendsto_hausdorffDist_iff_tendsto_symmDiffDist hshift_mem hΩ).mpr hd
  have h2k_top : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    StrictMono.tendsto_atTop fun a b hab ↦ by omega
  have h2k1_top : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    StrictMono.tendsto_atTop fun a b hab ↦ by omega
  have hhd_even : Tendsto (fun k ↦ Metric.hausdorffDist (x (2 * k) +ᵥ K₀) Ω) atTop (𝓝 0) := by
    refine (hhd.comp h2k_top).congr fun k ↦ ?_
    have hev : Even (2 * k) := even_two_mul k
    simp [Ωseq, hev]
  have hhd_odd :
      Tendsto (fun k ↦ Metric.hausdorffDist (x (2 * k + 1) +ᵥ (Q '' K₀)) Ω) atTop (𝓝 0) := by
    refine (hhd.comp h2k1_top).congr fun k ↦ ?_
    have hodd : ¬ Even (2 * k + 1) := Nat.not_even_bit1 k
    simp [Ωseq, hodd]
  obtain ⟨v₀, hv₀⟩ := exists_eq_vadd_of_tendsto_hausdorffDist hK₀_mem hΩ hhd_even
  obtain ⟨v₁, hv₁⟩ := exists_eq_vadd_of_tendsto_hausdorffDist hQK₀_mem hΩ hhd_odd
  have heq : Q '' K₀ = (-v₁ + v₀) +ᵥ K₀ := by
    calc Q '' K₀ = -v₁ +ᵥ (v₁ +ᵥ (Q '' K₀)) := (neg_vadd_vadd v₁ _).symm
      _ = -v₁ +ᵥ (v₀ +ᵥ K₀) := by rw [← hv₁, ← hv₀]
      _ = (-v₁ + v₀) +ᵥ K₀ := vadd_vadd (-v₁) v₀ K₀
  exact hQ_ne (-v₁ + v₀) heq

end Counterexample

end Papers.arxiv_2201_10100
