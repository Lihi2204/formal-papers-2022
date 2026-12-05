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

import Papers.arxiv_2201_10100.BoundaryRegularity
import Papers.arxiv_2201_10100.Scaling
import TauCeti.Analysis.BoundedVariation.Isoperimetric
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Isoperimetric Area Bound, Closed-Disk Energy, and Uniform Ratio Estimates

Sharp planar isoperimetric inequality on `planarAdmissibleSet`, area lower bound `\eqref{a}`,
exact closed-disk evaluation of `averageDistTerm` and `penalizedAvgDistEnergy` (`\eqref{inf E}`),
and uniform eventual area lower bounds (`areaLowerBoundConst`) and perimeter-to-area ratio upper
bounds (`ratioUpperBoundConst`) along minimizing sequences and on energy minimizers
(`ratio.tex`, `arXiv:2201.10100`).

## Main declarations

- `planar_isoperimetric_of_mem_planarAdmissibleSet`,
  `two_mul_sqrt_pi_div_sqrt_area_le_perimeterAreaRatio`,
  `area_ge_four_pi_lam_sq_div_energy_sq`
- `averageDistTerm_closedBall`, `penalizedAvgDistEnergy_closedBall`,
  `penalizedAvgDistEnergy_closedBall_one`, `minPenalizedAvgDistEnergy_le_unitDisk`
- `areaLowerBoundConst`, `ratioUpperBoundConst`,
  `eventually_area_ge_and_ratio_le_of_isMinimizingSeq`,
  `area_ge_of_isEnergyMinimizer`, `perimeterAreaRatio_le_of_isEnergyMinimizer`

## Source correspondence

- Section 2 (, area lower bound `\eqref{a}`, unit-disk energy `\eqref{inf E}`,
  Corollary , `\eqref{a1-1}`, `\eqref{a1-2}`, lines 359–410)

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2201_10100

open Convex

section
variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-! ### 1. Planar Isoperimetric Inequality and Area Lower Bound -/

section Isoperimetric

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

private lemma euclideanHausdorffMeasure_two_eq_volume (s : Set (EuclideanSpace ℝ (Fin 2))) :
    μHE[2] s = volume s := by
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-- Sharp planar isoperimetric inequality on `planarAdmissibleSet`: for every admissible
planar convex body `Ω`, `4 * Real.pi * (μHE[2] Ω).toReal ≤ (μHE[1] (frontier Ω)).toReal ^ 2`. -/
theorem planar_isoperimetric_of_mem_planarAdmissibleSet (hΩ : Ω ∈ planarAdmissibleSet) :
    4 * Real.pi * (μHE[2] Ω).toReal ≤ (μHE[1] (frontier Ω)).toReal ^ 2 := by
  have hnm : NullMeasurableSet Ω volume :=
    (measurableSet_of_mem_planarAdmissibleSet hΩ).nullMeasurableSet
  have hvol_fin : volume Ω ≠ ⊤ := by
    rw [← euclideanHausdorffMeasure_two_eq_volume]
    exact area_ne_top_of_mem_planarAdmissibleSet hΩ
  have hiso := hnm.finrank_pow_mul_volume_ball_mul_volume_pow_le_perimeter_pow_of_two_le hvol_fin
    (by rw [finrank_euclideanSpace_fin])
  have hper_eq : TauCeti.perimeter volume ⊤ Ω = μHE[1] (frontier Ω) := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
      rw [finrank_euclideanSpace_fin]
    rw [← hfin, (convex_of_mem_planarAdmissibleSet
      hΩ).perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior
      (nonempty_interior_of_mem_planarAdmissibleSet hΩ)]
  have hball : volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = ENNReal.ofReal Real.pi := by
    simp [InnerProductSpace.volume_ball_of_dim_even (E := EuclideanSpace ℝ (Fin 2)) (k := 1)]
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one, hball,
    ← euclideanHausdorffMeasure_two_eq_volume, hper_eq] at hiso
  have hper_fin : μHE[1] (frontier Ω) ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top (perimeter_lt_top_of_mem_planarAdmissibleSet hΩ).ne
  have hreal := ENNReal.toReal_mono hper_fin hiso
  rw [ENNReal.toReal_pow] at hreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal Real.pi_pos.le] at hreal
  linarith

/-- For every `Ω ∈ planarAdmissibleSet`, the perimeter-to-area ratio is bounded below by that of a
disk of equal area: `2 * Real.sqrt Real.pi / Real.sqrt (μHE[2] Ω).toReal ≤ perimeterAreaRatio Ω`. -/
theorem two_mul_sqrt_pi_div_sqrt_area_le_perimeterAreaRatio (hΩ : Ω ∈ planarAdmissibleSet) :
    2 * Real.sqrt Real.pi / Real.sqrt (μHE[2] Ω).toReal ≤ perimeterAreaRatio Ω := by
  set A : ℝ := (μHE[2] Ω).toReal
  set P : ℝ := (μHE[1] (frontier Ω)).toReal
  have hA_pos : 0 < A := area_pos_of_mem_planarAdmissibleSet hΩ
  have hP_pos : 0 < P := perimeter_pos_of_mem_planarAdmissibleSet hΩ
  have hiso : 4 * Real.pi * A ≤ P ^ 2 := planar_isoperimetric_of_mem_planarAdmissibleSet hΩ
  have hsq : (2 * Real.sqrt Real.pi * Real.sqrt A) ^ 2 ≤ P ^ 2 := by
    calc (2 * Real.sqrt Real.pi * Real.sqrt A) ^ 2
        = 4 * Real.sqrt Real.pi ^ 2 * Real.sqrt A ^ 2 := by ring
      _ = 4 * Real.pi * A := by rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hA_pos.le]
      _ ≤ P ^ 2 := hiso
  have hle_P : 2 * Real.sqrt Real.pi * Real.sqrt A ≤ P :=
    le_of_sq_le_sq hsq hP_pos.le
  rw [perimeterAreaRatio_def]
  change 2 * Real.sqrt Real.pi / Real.sqrt A ≤ P / A
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hA_pos) hA_pos]
  calc 2 * Real.sqrt Real.pi * A
      = (2 * Real.sqrt Real.pi * Real.sqrt A) * Real.sqrt A := by
          rw [mul_assoc (2 * Real.sqrt Real.pi), Real.mul_self_sqrt hA_pos.le]
    _ ≤ P * Real.sqrt A := mul_le_mul_of_nonneg_right hle_P (Real.sqrt_nonneg A)

/-- Isoperimetric area lower bound in terms of the penalized energy: for `0 ≤ p`, `0 < lam`, and
`Ω ∈ planarAdmissibleSet`,
`4 * Real.pi * lam ^ 2 / penalizedAvgDistEnergy p lam Ω ^ 2 ≤ (μHE[2] Ω).toReal`. -/
theorem area_ge_four_pi_lam_sq_div_energy_sq {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    (hΩ : Ω ∈ planarAdmissibleSet) :
    4 * Real.pi * lam ^ 2 / penalizedAvgDistEnergy p lam Ω ^ 2 ≤ (μHE[2] Ω).toReal := by
  set A : ℝ := (μHE[2] Ω).toReal
  set E : ℝ := penalizedAvgDistEnergy p lam Ω
  have hA_pos : 0 < A := area_pos_of_mem_planarAdmissibleSet hΩ
  have hE_pos : 0 < E := penalizedAvgDistEnergy_pos_of_mem_planarAdmissibleSet hp hlam hΩ
  have hratio := two_mul_sqrt_pi_div_sqrt_area_le_perimeterAreaRatio hΩ
  have hle_E : lam * (2 * Real.sqrt Real.pi / Real.sqrt A) ≤ E := by
    calc lam * (2 * Real.sqrt Real.pi / Real.sqrt A)
        ≤ lam * perimeterAreaRatio Ω := mul_le_mul_of_nonneg_left hratio hlam.le
      _ ≤ averageDistTerm p Ω + lam * perimeterAreaRatio Ω :=
          le_add_of_nonneg_left (averageDistTerm_nonneg p Ω)
      _ = E := (penalizedAvgDistEnergy_def p lam Ω).symm
  have hmul : 2 * lam * Real.sqrt Real.pi ≤ E * Real.sqrt A := by
    have h1 : lam * (2 * Real.sqrt Real.pi) / Real.sqrt A ≤ E := by
      simpa only [mul_div_assoc] using hle_E
    linarith [(div_le_iff₀ (Real.sqrt_pos.mpr hA_pos)).mp h1]
  rw [div_le_iff₀ (sq_pos_of_pos hE_pos)]
  calc 4 * Real.pi * lam ^ 2
      = (2 * lam * Real.sqrt Real.pi) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
    _ ≤ (E * Real.sqrt A) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmul 2
    _ = A * E ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hA_pos.le]; ring

end Isoperimetric

/-! ### 2. Closed-Disk Energy and Uniform Area and Ratio Bounds -/

section ClosedDiskAndCorollary

private lemma infDist_sphere_zero_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    infDist x (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 1 - ‖x‖ := by
  rw [mem_closedBall_zero_iff] at hx
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [e₀]
  refine le_antisymm ?_ ((le_infDist ⟨e₀, he₀⟩).mpr fun y hy ↦ ?_)
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact (infDist_le_dist_of_mem he₀).trans_eq (by simp [e₀])
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
      have hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hle_inv : 1 - ‖x‖⁻¹ ≤ 0 := sub_nonpos.mpr ((one_le_inv₀ hnorm_pos).mpr hx)
      calc infDist x (sphere 0 1) ≤ dist x u := infDist_le_dist_of_mem hu
        _ = ‖(1 - ‖x‖⁻¹) • x‖ := by rw [dist_eq_norm, sub_smul, one_smul]
        _ = |1 - ‖x‖⁻¹| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = 1 - ‖x‖ := by
            rw [abs_of_nonpos hle_inv]
            have := hnorm_pos.ne'
            field_simp
            ring
  · rw [mem_sphere_zero_iff_norm] at hy
    have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
      simpa only [add_sub_cancel] using norm_add_le x (y - x)
    rw [hy, ← dist_eq_norm, dist_comm] at htri
    linarith

private lemma averageDistTerm_closedBall_zero_one {p : ℝ} (hp : 0 ≤ p) :
    averageDistTerm p (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      2 * Real.pi / (p ^ 2 + 3 * p + 2) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
  let U : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 - ‖x‖) ^ p
  have hfr : frontier B = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    frontier_closedBall 0 one_ne_zero
  have hg_cont : ContinuousOn g B := by
    refine ContinuousOn.rpow_const (continuousOn_const.sub continuous_norm.continuousOn) ?_
    intro x _; exact Or.inr hp
  have hg_int_B : IntegrableOn g B volume := hg_cont.integrableOn_compact (isCompact_closedBall 0 1)
  have hg_int_U : IntegrableOn g U volume := hg_int_B.mono_set ball_subset_closedBall
  have hBU_ae : U =ᵐ[volume] B := by
    refine ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty], ?_⟩
    dsimp [B, U]
    rw [closedBall_sdiff_ball, Measure.addHaar_sphere]
  have hterm_eq : averageDistTerm p B = ∫ x in U, g x := by
    rw [averageDistTerm_def, hfr]
    calc ∫ x in B, infDist x (sphere 0 1) ^ p
        = ∫ x in B, g x := setIntegral_congr_fun measurableSet_closedBall fun x hx ↦ by
            dsimp [g]; rw [infDist_sphere_zero_one hx]
      _ = ∫ x in U, g x := (setIntegral_congr_set hBU_ae).symm
  have hpolar := TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere
    (0 : EuclideanSpace ℝ (Fin 2)) 1 hg_int_U
  rw [finrank_euclideanSpace_fin, show 2 - 1 = 1 from rfl] at hpolar
  have hsph_eval : ∀ s ∈ Ioo (0 : ℝ) 1,
      (∫ y in sphere (0 : EuclideanSpace ℝ (Fin 2)) s, g y ∂μHE[1]) =
        2 * Real.pi * (s * (1 - s) ^ p) := by
    intro s hs
    have hcongr : ∫ y in sphere (0 : EuclideanSpace ℝ (Fin 2)) s, g y ∂μHE[1] =
        ∫ _ in sphere (0 : EuclideanSpace ℝ (Fin 2)) s, (1 - s) ^ p ∂μHE[1] :=
      setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
        dsimp [g]; rw [mem_sphere_zero_iff_norm.mp hy]
    rw [hcongr, setIntegral_const, Measure.real, smul_eq_mul,
      ← frontier_closedBall 0 hs.1.ne', perimeter_closedBall_eq 0 hs.1]
    ring
  rw [hterm_eq, hpolar, setIntegral_congr_fun measurableSet_Ioo hsph_eval,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul]
  have hsub_var : (∫ s in (0 : ℝ)..1, s * (1 - s) ^ p) =
      ∫ u in (0 : ℝ)..1, (u ^ p - u ^ (p + 1)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun u ↦ (1 - u) * u ^ p) 1
    rw [sub_self, sub_zero] at hcomp
    calc (∫ s in (0 : ℝ)..1, s * (1 - s) ^ p)
        = ∫ s in (0 : ℝ)..1, (1 - (1 - s)) * (1 - s) ^ p := by simp
      _ = ∫ u in (0 : ℝ)..1, (1 - u) * u ^ p := hcomp
      _ = ∫ u in (0 : ℝ)..1, (u ^ p - u ^ (p + 1)) := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [uIcc_of_le zero_le_one] at hu
          rw [sub_mul, one_mul, ← Real.rpow_one_add' hu.1 (by linarith), add_comm 1 p]
  have hp1_gt : -1 < p := by linarith
  have hp2_gt : -1 < p + 1 := by linarith
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ u ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp1_gt
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (p + 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp2_gt
  rw [hsub_var, intervalIntegral.integral_sub hint1 hint2,
    integral_rpow (Or.inl hp1_gt), integral_rpow (Or.inl hp2_gt),
    Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
    Real.one_rpow, Real.one_rpow]
  have hp1_ne : p + 1 ≠ 0 := by linarith
  have hp2_ne : p + 1 + 1 ≠ 0 := by linarith
  have hquad_ne : p ^ 2 + 3 * p + 2 ≠ 0 := by nlinarith
  field_simp
  ring

private lemma closedBall_eq_vadd_smul_unit (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    closedBall c r = c +ᵥ (r • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  ext x
  simp only [mem_closedBall, dist_eq_norm, sub_zero, mem_vadd_set, vadd_eq_add, mem_smul_set]
  refine ⟨fun hx ↦ ⟨r • (r⁻¹ • (x - c)), ⟨r⁻¹ • (x - c), ?_, rfl⟩, ?_⟩, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_le_iff₀ hr).mpr (by linarith)
  · rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hu

/-- Exact average boundary-distance integral on a planar closed disk of radius `r > 0`: for
`0 ≤ p`,
`averageDistTerm p (Metric.closedBall c r) = 2 * Real.pi * r ^ (p + 2) / (p ^ 2 + 3 * p + 2)`. -/
theorem averageDistTerm_closedBall (c : EuclideanSpace ℝ (Fin 2)) {r p : ℝ} (hr : 0 < r)
    (hp : 0 ≤ p) :
    averageDistTerm p (Metric.closedBall c r) =
      2 * Real.pi * r ^ (p + 2) / (p ^ 2 + 3 * p + 2) := by
  rw [closedBall_eq_vadd_smul_unit c hr, averageDistTerm_vadd, averageDistTerm_smul hr,
    averageDistTerm_closedBall_zero_one hp]
  ring

/-- Exact penalized average-distance energy of a planar closed disk of radius `r > 0` for
`0 ≤ p`. -/
theorem penalizedAvgDistEnergy_closedBall (c : EuclideanSpace ℝ (Fin 2)) {r p lam : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) :
    penalizedAvgDistEnergy p lam (Metric.closedBall c r) =
      2 * Real.pi * r ^ (p + 2) / (p ^ 2 + 3 * p + 2) + 2 * lam / r := by
  rw [penalizedAvgDistEnergy_def, averageDistTerm_closedBall c hr hp,
    perimeterAreaRatio_closedBall c hr]
  ring

/-- Exact penalized average-distance energy of a planar unit closed disk (`r = 1`) for `0 ≤ p`. -/
theorem penalizedAvgDistEnergy_closedBall_one (c : EuclideanSpace ℝ (Fin 2)) {p lam : ℝ}
    (hp : 0 ≤ p) :
    penalizedAvgDistEnergy p lam (Metric.closedBall c 1) =
      2 * Real.pi / (p ^ 2 + 3 * p + 2) + 2 * lam := by
  rw [penalizedAvgDistEnergy_closedBall c zero_lt_one hp, Real.one_rpow, mul_one, div_one]

/-- Upper bound on the infimum energy `minPenalizedAvgDistEnergy p lam` obtained by testing against
the closed unit disk for `0 ≤ p` and `0 ≤ lam`. -/
theorem minPenalizedAvgDistEnergy_le_unitDisk {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 ≤ lam) :
    minPenalizedAvgDistEnergy p lam ≤ 2 * Real.pi / (p ^ 2 + 3 * p + 2) + 2 * lam :=
  (minPenalizedAvgDistEnergy_le_of_mem hp hlam
    (closedBall_mem_planarAdmissibleSet 0 zero_lt_one)).trans_eq
    (penalizedAvgDistEnergy_closedBall_one 0 hp)

/-- Uniform area lower-bound constant
$C_1(p, \lambda) = 4 \pi \lambda^2 (2 \pi / (p^2 + 3 p + 2) + 2 \lambda + 1)^{-2}$ for minimizing
sequences and energy minimizers. -/
noncomputable def areaLowerBoundConst (p lam : ℝ) : ℝ :=
  4 * Real.pi * lam ^ 2 * (2 * Real.pi / (p ^ 2 + 3 * p + 2) + 2 * lam + 1) ^ (-2 : ℝ)

/-- Definitional unfolding of `areaLowerBoundConst`. -/
theorem areaLowerBoundConst_def (p lam : ℝ) :
    areaLowerBoundConst p lam =
      4 * Real.pi * lam ^ 2 * (2 * Real.pi / (p ^ 2 + 3 * p + 2) + 2 * lam + 1) ^ (-2 : ℝ) :=
  (rfl)

/-- Division representation of `areaLowerBoundConst`. -/
theorem areaLowerBoundConst_eq_div (p lam : ℝ) :
    areaLowerBoundConst p lam =
      4 * Real.pi * lam ^ 2 / (2 * Real.pi / (p ^ 2 + 3 * p + 2) + 2 * lam + 1) ^ 2 := by
  rw [areaLowerBoundConst_def, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
    zpow_neg, zpow_ofNat, ← div_eq_mul_inv]

/-- At zero penalty weight `lam = 0`, `areaLowerBoundConst p 0` vanishes. -/
@[simp, grind =]
theorem areaLowerBoundConst_zero_right (p : ℝ) : areaLowerBoundConst p 0 = 0 := by
  simp [areaLowerBoundConst_def]

/-- Positivity of `areaLowerBoundConst p lam` when `0 ≤ p` and `0 < lam`. -/
theorem areaLowerBoundConst_pos {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam) :
    0 < areaLowerBoundConst p lam := by
  rw [areaLowerBoundConst_eq_div]
  have hden : 0 < 2 * Real.pi / (p ^ 2 + 3 * p + 2) + 2 * lam + 1 := by positivity
  positivity

/-- Uniform perimeter-to-area ratio upper-bound constant
$C_2(p, \lambda) = \lambda^{-1} (2 \pi / (p^2 + 3 p + 2) + 2 \lambda + 1)$ for minimizing sequences
and energy minimizers. -/
noncomputable def ratioUpperBoundConst (p lam : ℝ) : ℝ :=
  lam⁻¹ * (2 * Real.pi / (p ^ 2 + 3 * p + 2) + 2 * lam + 1)

/-- Definitional unfolding of `ratioUpperBoundConst`. -/
theorem ratioUpperBoundConst_def (p lam : ℝ) :
    ratioUpperBoundConst p lam =
      lam⁻¹ * (2 * Real.pi / (p ^ 2 + 3 * p + 2) + 2 * lam + 1) := (rfl)

/-- At zero penalty weight `lam = 0`, `ratioUpperBoundConst p 0` vanishes by totalization of
`0⁻¹`. -/
@[simp, grind =]
theorem ratioUpperBoundConst_zero_right (p : ℝ) : ratioUpperBoundConst p 0 = 0 := by
  simp [ratioUpperBoundConst_def]

/-- Positivity of `ratioUpperBoundConst p lam` when `0 ≤ p` and `0 < lam`. -/
theorem ratioUpperBoundConst_pos {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam) :
    0 < ratioUpperBoundConst p lam := by
  rw [ratioUpperBoundConst_def]
  positivity

/-- Along any minimizing sequence for `0 ≤ p` and `0 ≤ lam`, the penalized energy is eventually at
most `2 * π / (p ^ 2 + 3 * p + 2) + 2 * lam + 1`. -/
theorem IsMinimizingSeq.eventually_energy_le_unitDisk_add_one {p lam : ℝ} (hp : 0 ≤ p)
    (hlam : 0 ≤ lam)
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsMinimizingSeq p lam Ωseq) :
    ∀ᶠ n in Filter.atTop,
      penalizedAvgDistEnergy p lam (Ωseq n) ≤ 2 * Real.pi / (p ^ 2 + 3 * p + 2) + 2 * lam + 1 := by
  have hlt : minPenalizedAvgDistEnergy p lam <
      minPenalizedAvgDistEnergy p lam + 1 := lt_add_one _
  filter_upwards [hmin.tendsto_energy.eventually (gt_mem_nhds hlt)] with n hn
  linarith [minPenalizedAvgDistEnergy_le_unitDisk hp hlam]

/-- For `0 ≤ p` and `0 < lam`, every minimizing sequence `Ωseq` eventually satisfies the uniform
area lower bound `areaLowerBoundConst p lam ≤ (μHE[2] (Ωseq n)).toReal` and the uniform
perimeter-to-area ratio upper bound `perimeterAreaRatio (Ωseq n) ≤ ratioUpperBoundConst p lam`. -/
theorem eventually_area_ge_and_ratio_le_of_isMinimizingSeq {p lam : ℝ} (hp : 0 ≤ p)
    (hlam : 0 < lam) {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))}
    (hmin : IsMinimizingSeq p lam Ωseq) :
    ∀ᶠ n in Filter.atTop,
      areaLowerBoundConst p lam ≤ (μHE[2] (Ωseq n)).toReal ∧
        perimeterAreaRatio (Ωseq n) ≤ ratioUpperBoundConst p lam := by
  filter_upwards [hmin.eventually_energy_le_unitDisk_add_one hp hlam.le] with n hn
  have hΩn : Ωseq n ∈ planarAdmissibleSet := hmin.mem_planarAdmissibleSet n
  have hE_pos : 0 < penalizedAvgDistEnergy p lam (Ωseq n) :=
    penalizedAvgDistEnergy_pos_of_mem_planarAdmissibleSet hp hlam hΩn
  set M : ℝ := 2 * Real.pi / (p ^ 2 + 3 * p + 2) + 2 * lam + 1
  constructor
  · rw [areaLowerBoundConst_eq_div]
    refine (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hE_pos)
      (pow_le_pow_left₀ hE_pos.le hn 2)).trans ?_
    exact area_ge_four_pi_lam_sq_div_energy_sq hp hlam hΩn
  · rw [ratioUpperBoundConst_def]
    have hlam_ratio : lam * perimeterAreaRatio (Ωseq n) ≤ M := by
      calc lam * perimeterAreaRatio (Ωseq n)
          ≤ averageDistTerm p (Ωseq n) + lam * perimeterAreaRatio (Ωseq n) :=
            le_add_of_nonneg_left (averageDistTerm_nonneg p (Ωseq n))
        _ = penalizedAvgDistEnergy p lam (Ωseq n) := (penalizedAvgDistEnergy_def _ _ _).symm
        _ ≤ M := hn
    calc perimeterAreaRatio (Ωseq n)
        = lam⁻¹ * (lam * perimeterAreaRatio (Ωseq n)) := by rw [inv_mul_cancel_left₀ hlam.ne']
      _ ≤ lam⁻¹ * M := mul_le_mul_of_nonneg_left hlam_ratio (inv_nonneg.mpr hlam.le)

/-- The constant sequence at an energy minimizer `Ω` is a minimizing sequence. -/
theorem IsEnergyMinimizer.isMinimizingSeq_const {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 ≤ lam)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsEnergyMinimizer p lam Ω) :
    IsMinimizingSeq p lam (fun _ : ℕ ↦ Ω) := by
  rw [isMinimizingSeq_iff]
  refine ⟨fun _ ↦ hmin.mem_planarAdmissibleSet, ?_⟩
  simp only [hmin.energy_eq_min hp hlam]
  exact tendsto_const_nhds

/-- Every energy minimizer `Ω` for `0 ≤ p` and `0 < lam` satisfies
`areaLowerBoundConst p lam ≤ (μHE[2] Ω).toReal`. -/
theorem area_ge_of_isEnergyMinimizer {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsEnergyMinimizer p lam Ω) :
    areaLowerBoundConst p lam ≤ (μHE[2] Ω).toReal :=
  ((eventually_area_ge_and_ratio_le_of_isMinimizingSeq hp hlam
    (hmin.isMinimizingSeq_const hp hlam.le)).exists).choose_spec.1

/-- Every energy minimizer `Ω` for `0 ≤ p` and `0 < lam` satisfies
`perimeterAreaRatio Ω ≤ ratioUpperBoundConst p lam`. -/
theorem perimeterAreaRatio_le_of_isEnergyMinimizer {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsEnergyMinimizer p lam Ω) :
    perimeterAreaRatio Ω ≤ ratioUpperBoundConst p lam :=
  ((eventually_area_ge_and_ratio_le_of_isMinimizingSeq hp hlam
    (hmin.isMinimizingSeq_const hp hlam.le)).exists).choose_spec.2

end ClosedDiskAndCorollary

end

end Papers.arxiv_2201_10100
