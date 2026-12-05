module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Harpreet
   S. Dhillon, "Matern Cluster Process with Holes at the Cluster Centers", arXiv:2210.06065
   (v1), https://arxiv.org/abs/2210.06065. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_06065.Defs

import PaperLib.Geometry.Euclidean.RevolutionVolume
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# 3D Sphere-Sphere Intersection Volume and Conditional Distance CDFs

Exact 3D Lebesgue volume derivations for Appendices A and B of `arXiv:2210.06065v1`, proved under
standard Lean axioms on `E3 := EuclideanSpace ℝ (Fin 3)`:

* **3D ball, sphere, and spherical shell volumes**: exact `volume.real` formulas for open balls
  `Metric.ball x r`, closed balls `Metric.closedBall x r`, nullity of spheres
  `Metric.closedBall x r \ Metric.ball x r`, and spherical annuli
  `Metric.ball x R \ Metric.ball x r₀`.
* **Orthogonal rotation invariance**: alignment of any nonzero center `x : E3` with
  `EuclideanSpace.single 2 ‖x‖` via an orthonormal basis extension and
  `LinearIsometryEquiv.measurePreserving`.
* **3D sphere-sphere intersection volume (`sphereInterVol`)**: exact volume of
  `Metric.closedBall (0 : E3) r ∩ Metric.closedBall x R` and
  `Metric.ball (0 : E3) r ∩ Metric.ball x R` in the overlap regime
  `|R - ‖x‖| ≤ r ≤ R + ‖x‖`, proved via `EuclideanGeometry.solidOfRevolution` split at the
  radical plane $z_0 = (\|\mathbf{x}\|^2 + r^2 - R^2) / (2\|\mathbf{x}\|)$ (Eq. (26)).
* **Connection to `mcpCondCdf` and `mcphUpperCondCdf`**: exact identification of the normalized
  ball-ball and ball-annulus intersection volumes with `mcpCondCdf` and `mcphUpperCondCdf`, and
  the multi-hole thinning upper bound `volume_real_ball_inter_thinned_le_mcphUpperCondCdf`.

## Main declarations

* `Papers.«arxiv-2210.06065».volume_real_ball_three`
* `Papers.«arxiv-2210.06065».volume_real_closedBall_three`
* `Papers.«arxiv-2210.06065».volume_closedBall_sdiff_ball_three_eq_zero`
* `Papers.«arxiv-2210.06065».volume_real_annulus_three`
* `Papers.«arxiv-2210.06065».volume_real_closedBall_inter_closedBall_single_two`
* `Papers.«arxiv-2210.06065».volume_real_closedBall_inter_closedBall_eq_sphereInterVol`
* `Papers.«arxiv-2210.06065».volume_real_ball_inter_ball_eq_sphereInterVol`
* `Papers.«arxiv-2210.06065».volume_real_ball_inter_ball_div_eq_mcpCondCdf`
* `Papers.«arxiv-2210.06065».volume_real_ball_inter_annulus_div_eq_mcphUpperCondCdf`
* `Papers.«arxiv-2210.06065».volume_real_ball_inter_thinned_le_mcphUpperCondCdf`

## Source correspondence

* `MCPHole_Arxiv.tex` (`arXiv:2210.06065v1`):
  - Appendix A (Eqs. (25)–(27), lines 428–473) & Theorem 1 (`\label{thm:MCP}`, lines 205–229):
    `volume_real_closedBall_inter_closedBall_eq_sphereInterVol`,
    `volume_real_ball_inter_ball_eq_sphereInterVol`,
    `volume_real_ball_inter_ball_div_eq_mcpCondCdf`.
  - Appendix B (`\label{appendix:B}`, Eqs. (29)–(34), lines 475–568) & Theorem 2
    (`\label{thm:MCP-H-UpperBound}`, lines 235–302):
    `volume_real_ball_inter_annulus_div_eq_mcphUpperCondCdf`,
    `volume_real_ball_inter_thinned_le_mcphUpperCondCdf`.
-/

public section

open EuclideanGeometry Filter Function MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_06065

noncomputable section

/-! ### 1. 3D Ball, Sphere, and Annulus Volume Formulas -/

/-- Exact 3D Lebesgue volume of an open ball `Metric.ball x r` in `E3` for `0 ≤ r`. -/
theorem volume_real_ball_three (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = (4 / 3) * Real.pi * r ^ 3 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ← ENNReal.ofReal_pow hr, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Exact 3D Lebesgue volume of a closed ball `Metric.closedBall x r` in `E3` for `0 ≤ r`. -/
theorem volume_real_closedBall_three (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = (4 / 3) * Real.pi * r ^ 3 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ← ENNReal.ofReal_pow hr, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Every open ball `Metric.ball x r` in `E3` has finite 3D Lebesgue measure. -/
private theorem volume_ball_three_ne_top (x : E3) (r : ℝ) :
    volume (Metric.ball x r) ≠ ⊤ := by
  rw [EuclideanSpace.volume_ball_fin_three]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

/-- Every closed ball `Metric.closedBall x r` in `E3` has finite 3D Lebesgue measure. -/
private theorem volume_closedBall_three_ne_top (x : E3) (r : ℝ) :
    volume (Metric.closedBall x r) ≠ ⊤ := by
  rw [EuclideanSpace.volume_closedBall_fin_three]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

/-- Every 2-sphere `Metric.closedBall x r \ Metric.ball x r` in `E3` has 3D Lebesgue measure
zero. -/
theorem volume_closedBall_sdiff_ball_three_eq_zero (x : E3) (r : ℝ) :
    volume (Metric.closedBall x r \ Metric.ball x r) = 0 := by
  rw [measure_sdiff Metric.ball_subset_closedBall Metric.isOpen_ball.nullMeasurableSet
      (volume_ball_three_ne_top x r),
    EuclideanSpace.volume_closedBall_fin_three, EuclideanSpace.volume_ball_fin_three, tsub_self]

/-- Exact 3D Lebesgue volume of a spherical shell `Metric.ball x R \ Metric.ball x r₀` in `E3`
for `0 ≤ r₀ ≤ R`. -/
theorem volume_real_annulus_three (x : E3) {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ ≤ R) :
    volume.real (Metric.ball x R \ Metric.ball x r₀) =
      (4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3) := by
  rw [measureReal_sdiff (Metric.ball_subset_ball hR) Metric.isOpen_ball.measurableSet
      (volume_ball_three_ne_top x R),
    volume_real_ball_three x (hr₀.trans hR), volume_real_ball_three x hr₀]
  ring

/-- The open-ball intersection `Metric.ball 0 r ∩ Metric.ball x R` and closed-ball intersection
`Metric.closedBall 0 r ∩ Metric.closedBall x R` in `E3` have equal 3D Lebesgue measure. -/
theorem volume_ball_inter_ball_eq_closedBall (x : E3) (r R : ℝ) :
    volume (Metric.ball (0 : E3) r ∩ Metric.ball x R) =
      volume (Metric.closedBall (0 : E3) r ∩ Metric.closedBall x R) := by
  have hsub : Metric.ball (0 : E3) r ∩ Metric.ball x R ⊆
      Metric.closedBall (0 : E3) r ∩ Metric.closedBall x R :=
    inter_subset_inter Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  have hnull : volume ((Metric.closedBall (0 : E3) r ∩ Metric.closedBall x R) \
      (Metric.ball (0 : E3) r ∩ Metric.ball x R)) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_)
      (measure_union_null (volume_closedBall_sdiff_ball_three_eq_zero 0 r)
        (volume_closedBall_sdiff_ball_three_eq_zero x R))
    by_cases hy1 : y ∈ Metric.ball (0 : E3) r
    · exact Or.inr ⟨hy.1.2, fun hy2 ↦ hy.2 ⟨hy1, hy2⟩⟩
    · exact Or.inl ⟨hy.1.1, hy1⟩
  have hfin : volume (Metric.ball (0 : E3) r ∩ Metric.ball x R) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_three_ne_top 0 r) (measure_mono inter_subset_left)
  have hmeas : NullMeasurableSet (Metric.ball (0 : E3) r ∩ Metric.ball x R) volume :=
    (Metric.isOpen_ball.inter Metric.isOpen_ball).nullMeasurableSet
  have hdiff := measure_sdiff hsub hmeas hfin
  rw [hnull] at hdiff
  exact (measure_mono hsub).antisymm (tsub_eq_zero_iff_le.mp hdiff.symm)

/-- Real-valued equality between open-ball and closed-ball intersection volumes in `E3`. -/
theorem volume_real_ball_inter_ball_eq_closedBall (x : E3) (r R : ℝ) :
    volume.real (Metric.ball (0 : E3) r ∩ Metric.ball x R) =
      volume.real (Metric.closedBall (0 : E3) r ∩ Metric.closedBall x R) := by
  rw [measureReal_def, measureReal_def, volume_ball_inter_ball_eq_closedBall]

/-! ### 2. Orthogonal Rotation Invariance in `E3` -/

/-- Existence of a linear isometry equivalence `T : E3 ≃ₗᵢ[ℝ] E3` mapping
`EuclideanSpace.single 2 ‖x‖` to `x` for any nonzero `x : E3`. -/
private theorem exists_linearIsometryEquiv_single_two {x : E3} (hx : x ≠ 0) :
    ∃ T : E3 ≃ₗᵢ[ℝ] E3, T (EuclideanSpace.single 2 ‖x‖) = x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let u : E3 := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnx]
  let s : Set (Fin 3) := {2}
  have hortho : Orthonormal ℝ (s.domRestrict (fun _ : Fin 3 ↦ u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : Fin 3) = 2 := i.2
    have hj : (j : Fin 3) = 2 := j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp [hu_norm]
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ E3 = Fintype.card (Fin 3))
  refine ⟨b.repr.symm, ?_⟩
  have hsingle : EuclideanSpace.single (2 : Fin 3) ‖x‖ = ‖x‖ • EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp
  rw [hsingle, map_smul, b.repr_symm_single, hb 2 (mem_singleton 2)]
  simp [u, smul_smul, mul_inv_cancel₀ hnx]

/-- Rotation invariance of the 3D ball-ball intersection volume: aligning `x` with the
$e_2$-axis preserves `volume.real (Metric.closedBall 0 r ∩ Metric.closedBall x R)`. -/
private theorem volume_real_closedBall_inter_closedBall_rotate {x : E3} (hx : x ≠ 0)
    (r R : ℝ) :
    volume.real (Metric.closedBall (0 : E3) r ∩ Metric.closedBall x R) =
      volume.real (Metric.closedBall (0 : E3) r ∩
        Metric.closedBall (EuclideanSpace.single 2 ‖x‖) R) := by
  obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_single_two hx
  have hpre : T ⁻¹' (Metric.closedBall (0 : E3) r ∩ Metric.closedBall x R) =
      Metric.closedBall (0 : E3) r ∩ Metric.closedBall (EuclideanSpace.single 2 ‖x‖) R := by
    ext y
    simp only [mem_preimage, mem_inter_iff, Metric.mem_closedBall]
    have hd0 : dist (T y) 0 = dist y 0 := by
      simpa only [map_zero] using T.isometry.dist_eq y 0
    have hdx : dist (T y) x = dist y (EuclideanSpace.single 2 ‖x‖) := by
      simpa only [hT] using T.isometry.dist_eq y (EuclideanSpace.single 2 ‖x‖)
    rw [hd0, hdx]
  have hmeas : NullMeasurableSet (Metric.closedBall (0 : E3) r ∩ Metric.closedBall x R) volume :=
    (Metric.isClosed_closedBall.inter Metric.isClosed_closedBall).nullMeasurableSet
  rw [measureReal_def, measureReal_def, ← hpre, T.measurePreserving.measure_preimage hmeas]

/-! ### 3. Exact 3D Sphere-Sphere Intersection Volume (Appendix A) -/

/-- Exact radical-plane splitting of `Metric.closedBall 0 r ∩ Metric.closedBall (single 2 v) R`
into two `solidOfRevolution` spherical caps at $z_0 = (v^2 + r^2 - R^2) / (2 v)$. -/
private theorem closedBall_inter_single_two_eq_union {v r R : ℝ} (hv : 0 < v)
    (hlo : |R - v| ≤ r) (hhi : r ≤ R + v) :
    Metric.closedBall (0 : E3) r ∩ Metric.closedBall (EuclideanSpace.single 2 v) R =
      solidOfRevolution
          (planarRadialShell (v - R) ((v ^ 2 + r ^ 2 - R ^ 2) / (2 * v))
            (fun _ ↦ 0) (fun z ↦ √(R ^ 2 - (z - v) ^ 2))) ∪
        solidOfRevolution
          (planarRadialShell ((v ^ 2 + r ^ 2 - R ^ 2) / (2 * v)) r
            (fun _ ↦ 0) (fun z ↦ √(r ^ 2 - z ^ 2))) := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hlo
  have hRv_le : R - v ≤ r := (le_abs_self _).trans hlo
  have hvR_le : v - R ≤ r := by linarith [neg_le_abs (R - v)]
  have hR : 0 ≤ R := by linarith
  set z₀ : ℝ := (v ^ 2 + r ^ 2 - R ^ 2) / (2 * v)
  have hz₀_ge_vR : v - R ≤ z₀ := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hz₀_le_vR : z₀ ≤ v + R := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hz₀_ge_nr : -r ≤ z₀ := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hz₀_le_r : z₀ ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  ext y
  have hnorm0 : ‖y‖ ^ 2 = (y 0 ^ 2 + y 1 ^ 2) + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hnormx : ‖y - EuclideanSpace.single 2 v‖ ^ 2 = (y 0 ^ 2 + y 1 ^ 2) + (y 2 - v) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  simp only [mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, sub_zero, mem_union,
    mem_solidOfRevolution_iff, mem_planarRadialShell_iff, mem_Icc]
  constructor
  · rintro ⟨hy0, hyx⟩
    have hy0_sq : (y 0 ^ 2 + y 1 ^ 2) + y 2 ^ 2 ≤ r ^ 2 := by
      rw [← hnorm0]; exact pow_le_pow_left₀ (norm_nonneg _) hy0 2
    have hyx_sq : (y 0 ^ 2 + y 1 ^ 2) + (y 2 - v) ^ 2 ≤ R ^ 2 := by
      rw [← hnormx]; exact pow_le_pow_left₀ (norm_nonneg _) hyx 2
    rcases le_or_gt (y 2) z₀ with hle | hgt
    · left
      have hz_lo : v - R ≤ y 2 := by
        have hsq : (y 2 - v) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
        nlinarith [abs_le_of_sq_le_sq' hsq hR]
      refine ⟨⟨hz_lo, hle⟩, sqrt_nonneg _, ?_⟩
      exact Real.sqrt_le_sqrt (by linarith)
    · right
      have hz_hi : y 2 ≤ r := by
        have hsq : y 2 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
        nlinarith [abs_le_of_sq_le_sq' hsq hr]
      refine ⟨⟨hgt.le, hz_hi⟩, sqrt_nonneg _, ?_⟩
      exact Real.sqrt_le_sqrt (by linarith)
  · rintro (⟨⟨hz_lo, hz_hi⟩, _, hrho⟩ | ⟨⟨hz_lo, hz_hi⟩, _, hrho⟩)
    · have hrad : 0 ≤ R ^ 2 - (y 2 - v) ^ 2 := by
        have h1 : 0 ≤ R - (y 2 - v) := by linarith [hz_hi.trans hz₀_le_vR]
        have h2 : 0 ≤ R + (y 2 - v) := by linarith
        nlinarith
      have hrho_sq : y 0 ^ 2 + y 1 ^ 2 ≤ R ^ 2 - (y 2 - v) ^ 2 := by
        have := pow_le_pow_left₀ (sqrt_nonneg _) hrho 2
        rwa [sq_sqrt (by positivity), sq_sqrt hrad] at this
      have hyx_sq : ‖y - EuclideanSpace.single 2 v‖ ^ 2 ≤ R ^ 2 := by linarith
      have hy0_sq : ‖y‖ ^ 2 ≤ r ^ 2 := by
        have hcmp : y 2 ^ 2 - r ^ 2 ≤ (y 2 - v) ^ 2 - R ^ 2 := by
          have : 2 * v * y 2 ≤ 2 * v * z₀ := mul_le_mul_of_nonneg_left hz_hi (by positivity)
          have hz₀_mul : 2 * v * z₀ = v ^ 2 + r ^ 2 - R ^ 2 :=
            mul_div_cancel₀ _ (by positivity)
          linarith
        linarith
      exact ⟨by nlinarith [norm_nonneg y],
        by nlinarith [norm_nonneg (y - EuclideanSpace.single 2 v)]⟩
    · have hrad : 0 ≤ r ^ 2 - y 2 ^ 2 := by
        have h1 : 0 ≤ r - y 2 := by linarith
        have h2 : 0 ≤ r + y 2 := by linarith [hz₀_ge_nr.trans hz_lo]
        nlinarith
      have hrho_sq : y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 - y 2 ^ 2 := by
        have := pow_le_pow_left₀ (sqrt_nonneg _) hrho 2
        rwa [sq_sqrt (by positivity), sq_sqrt hrad] at this
      have hy0_sq : ‖y‖ ^ 2 ≤ r ^ 2 := by linarith
      have hyx_sq : ‖y - EuclideanSpace.single 2 v‖ ^ 2 ≤ R ^ 2 := by
        have hcmp : (y 2 - v) ^ 2 - R ^ 2 ≤ y 2 ^ 2 - r ^ 2 := by
          have : 2 * v * z₀ ≤ 2 * v * y 2 := mul_le_mul_of_nonneg_left hz_lo (by positivity)
          have hz₀_mul : 2 * v * z₀ = v ^ 2 + r ^ 2 - R ^ 2 :=
            mul_div_cancel₀ _ (by positivity)
          linarith
        linarith
      exact ⟨by nlinarith [norm_nonneg y],
        by nlinarith [norm_nonneg (y - EuclideanSpace.single 2 v)]⟩

/-- Exact 3D intersection volume of `Metric.closedBall 0 r` and
`Metric.closedBall (EuclideanSpace.single 2 v) R` in the overlap regime `|R - v| ≤ r ≤ R + v`. -/
theorem volume_real_closedBall_inter_closedBall_single_two (v r R : ℝ) (hv : 0 < v)
    (hlo : |R - v| ≤ r) (hhi : r ≤ R + v) :
    volume.real (Metric.closedBall (0 : E3) r ∩
      Metric.closedBall (EuclideanSpace.single 2 v) R) = sphereInterVol v r R := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hlo
  have hRv_le : R - v ≤ r := (le_abs_self _).trans hlo
  have hvR_le : v - R ≤ r := by linarith [neg_le_abs (R - v)]
  have hR : 0 ≤ R := by linarith
  set z₀ : ℝ := (v ^ 2 + r ^ 2 - R ^ 2) / (2 * v)
  have hz₀_ge_vR : v - R ≤ z₀ := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hz₀_le_vR : z₀ ≤ v + R := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hz₀_ge_nr : -r ≤ z₀ := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hz₀_le_r : z₀ ≤ r := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  let K₁ : Set E3 := solidOfRevolution
    (planarRadialShell (v - R) z₀ (fun _ ↦ 0) (fun z ↦ √(R ^ 2 - (z - v) ^ 2)))
  let K₂ : Set E3 := solidOfRevolution
    (planarRadialShell z₀ r (fun _ ↦ 0) (fun z ↦ √(r ^ 2 - z ^ 2)))
  rw [closedBall_inter_single_two_eq_union hv hlo hhi]
  have hK₁_fin : volume K₁ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (volume_closedBall_three_ne_top 0 r) (measure_mono fun y hy ↦ ?_)
    have hunion : y ∈ K₁ ∪ K₂ := Or.inl hy
    rw [← closedBall_inter_single_two_eq_union hv hlo hhi] at hunion
    exact hunion.1
  have hK₂_fin : volume K₂ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (volume_closedBall_three_ne_top 0 r) (measure_mono fun y hy ↦ ?_)
    have hunion : y ∈ K₁ ∪ K₂ := Or.inr hy
    rw [← closedBall_inter_single_two_eq_union hv hlo hhi] at hunion
    exact hunion.1
  have hK₂_meas : MeasurableSet K₂ := by
    have hD : MeasurableSet (planarRadialShell z₀ r (fun _ ↦ 0) (fun z ↦ √(r ^ 2 - z ^ 2))) :=
      (isClosed_planarRadialShell continuous_const (by fun_prop)).measurableSet
    have hcont : Continuous fun y : E3 ↦ (√(y 0 ^ 2 + y 1 ^ 2), y 2) := by
      refine Continuous.prodMk ?_ (PiLp.continuous_apply 2 _ 2)
      exact Continuous.sqrt ((PiLp.continuous_apply 2 _ 0).pow 2 |>.add
        ((PiLp.continuous_apply 2 _ 1).pow 2))
    exact hD.preimage hcont.measurable
  have hK_inter_null : volume (K₁ ∩ K₂) = 0 := by
    let φ : E3 ≃ᵐ ℝ × (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)
    have hmp : MeasurePreserving φ volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
        (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)
    have hsub : K₁ ∩ K₂ ⊆ φ ⁻¹' (({z₀} : Set ℝ) ×ˢ (univ : Set (Fin 2 → ℝ))) := by
      rintro y ⟨hy1, hy2⟩
      exact ⟨le_antisymm hy1.1.2 hy2.1.1, mem_univ _⟩
    refine measure_mono_null hsub ?_
    have hnull_set :
        NullMeasurableSet (({z₀} : Set ℝ) ×ˢ (univ : Set (Fin 2 → ℝ))) volume :=
      ((measurableSet_singleton z₀).prod MeasurableSet.univ).nullMeasurableSet
    rw [hmp.measure_preimage hnull_set,
      Measure.volume_eq_prod (α := ℝ) (β := Fin 2 → ℝ), Measure.prod_prod,
      Real.volume_singleton, zero_mul]
  have hK₁_vol : volume.real K₁ = Real.pi * ∫ z in (v - R)..z₀, (R ^ 2 - (z - v) ^ 2) := by
    rw [measureReal_solidOfRevolution_planarRadialShell hz₀_ge_vR continuous_const
      (by fun_prop) (fun _ _ ↦ le_rfl) (fun _ _ ↦ sqrt_nonneg _)]
    congr 1
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hz₀_ge_vR] at hz
    have hrad : 0 ≤ R ^ 2 - (z - v) ^ 2 := by
      have h1 : 0 ≤ R - (z - v) := by linarith [hz.2.trans hz₀_le_vR]
      have h2 : 0 ≤ R + (z - v) := by linarith [hz.1]
      nlinarith
    rw [sq_sqrt hrad, zero_pow two_ne_zero, sub_zero]
  have hK₂_vol : volume.real K₂ = Real.pi * ∫ z in z₀..r, (r ^ 2 - z ^ 2) := by
    rw [measureReal_solidOfRevolution_planarRadialShell hz₀_le_r continuous_const
      (by fun_prop) (fun _ _ ↦ le_rfl) (fun _ _ ↦ sqrt_nonneg _)]
    congr 1
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hz₀_le_r] at hz
    have hrad : 0 ≤ r ^ 2 - z ^ 2 := by
      have h1 : 0 ≤ r - z := by linarith [hz.2]
      have h2 : 0 ≤ r + z := by linarith [hz₀_ge_nr.trans hz.1]
      nlinarith
    rw [sq_sqrt hrad, zero_pow two_ne_zero, sub_zero]
  have hint₁ : (∫ z in (v - R)..z₀, (R ^ 2 - (z - v) ^ 2)) =
      (R ^ 2 * z₀ - (z₀ - v) ^ 3 / 3) - (R ^ 2 * (v - R) - ((v - R) - v) ^ 3 / 3) := by
    have hderiv : ∀ z ∈ uIcc (v - R) z₀,
        HasDerivAt (fun t : ℝ ↦ R ^ 2 * t - (t - v) ^ 3 / 3) (R ^ 2 - (z - v) ^ 2) z := by
      intro z _
      have hd1 : HasDerivAt (fun t : ℝ ↦ R ^ 2 * t) (R ^ 2 * 1) z :=
        (hasDerivAt_id z).const_mul (R ^ 2)
      have hd2 : HasDerivAt (fun t : ℝ ↦ t - v) (1 - 0) z :=
        (hasDerivAt_id z).sub (hasDerivAt_const z v)
      have hd3 : HasDerivAt (fun t : ℝ ↦ (t - v) ^ 3 / 3)
          ((3 * (z - v) ^ (3 - 1) * (1 - 0)) / 3) z :=
        (hd2.pow 3).div_const 3
      convert hd1.sub hd3 using 1
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ R ^ 2 - (t - v) ^ 2).intervalIntegrable (v - R) z₀)
  have hint₂ : (∫ z in z₀..r, (r ^ 2 - z ^ 2)) =
      (r ^ 2 * r - r ^ 3 / 3) - (r ^ 2 * z₀ - z₀ ^ 3 / 3) := by
    have hderiv : ∀ z ∈ uIcc z₀ r,
        HasDerivAt (fun t : ℝ ↦ r ^ 2 * t - t ^ 3 / 3) (r ^ 2 - z ^ 2) z := by
      intro z _
      have hd1 : HasDerivAt (fun t : ℝ ↦ r ^ 2 * t) (r ^ 2 * 1) z :=
        (hasDerivAt_id z).const_mul (r ^ 2)
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) ((3 * z ^ (3 - 1) * 1) / 3) z :=
        ((hasDerivAt_id z).pow 3).div_const 3
      convert hd1.sub hd2 using 1
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ r ^ 2 - t ^ 2).intervalIntegrable z₀ r)
  have hunion_vol : volume (K₁ ∪ K₂) = volume K₁ + volume K₂ := by
    have h := measure_union_add_inter (μ := volume) K₁ hK₂_meas
    rwa [hK_inter_null, add_zero] at h
  rw [measureReal_def, hunion_vol, ENNReal.toReal_add hK₁_fin hK₂_fin,
    ← measureReal_def, ← measureReal_def, hK₁_vol, hK₂_vol, hint₁, hint₂, sphereInterVol_def]
  dsimp only [z₀]
  field_simp [hv.ne']
  ring

/-- **3D Sphere-Sphere Intersection Volume (Appendix A, Eq. (26), `MCPHole_Arxiv.tex:446`).**
For any center `x : E3` with `0 < ‖x‖` and radii `r, R` in the overlap regime
`|R - ‖x‖| ≤ r ≤ R + ‖x‖`, the 3D Lebesgue volume of
`Metric.closedBall (0 : E3) r ∩ Metric.closedBall x R` equals `sphereInterVol ‖x‖ r R`. -/
theorem volume_real_closedBall_inter_closedBall_eq_sphereInterVol {x : E3} {r R : ℝ}
    (hx : 0 < ‖x‖) (hlo : |R - ‖x‖| ≤ r) (hhi : r ≤ R + ‖x‖) :
    volume.real (Metric.closedBall (0 : E3) r ∩ Metric.closedBall x R) =
      sphereInterVol ‖x‖ r R := by
  rw [volume_real_closedBall_inter_closedBall_rotate (norm_pos_iff.mp hx) r R,
    volume_real_closedBall_inter_closedBall_single_two ‖x‖ r R hx hlo hhi]

/-- Open-ball version of `volume_real_closedBall_inter_closedBall_eq_sphereInterVol`:
`volume.real (Metric.ball (0 : E3) r ∩ Metric.ball x R) = sphereInterVol ‖x‖ r R`. -/
theorem volume_real_ball_inter_ball_eq_sphereInterVol {x : E3} {r R : ℝ}
    (hx : 0 < ‖x‖) (hlo : |R - ‖x‖| ≤ r) (hhi : r ≤ R + ‖x‖) :
    volume.real (Metric.ball (0 : E3) r ∩ Metric.ball x R) = sphereInterVol ‖x‖ r R := by
  rw [volume_real_ball_inter_ball_eq_closedBall,
    volume_real_closedBall_inter_closedBall_eq_sphereInterVol hx hlo hhi]

/-! ### 4. Connection to `mcpCondCdf` and `mcphUpperCondCdf` -/

/-- Normalized 3D ball-ball intersection volume equals `mcpCondCdf R ‖x‖ r` for all `0 < R`,
`0 ≤ r`, and `x : E3` (Appendix A, Eqs. (25) and (27), `MCPHole_Arxiv.tex:437, 457`). -/
theorem volume_real_ball_inter_ball_div_eq_mcpCondCdf {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (x : E3) :
    volume.real (Metric.ball (0 : E3) r ∩ Metric.ball x R) / ((4 / 3) * Real.pi * R ^ 3) =
      mcpCondCdf R ‖x‖ r := by
  have hden_ne : (4 / 3) * Real.pi * R ^ 3 ≠ 0 := by positivity
  rw [mcpCondCdf_def]
  split_ifs with hv hr_neg hr_in hr_ov hr_out_lo hr_out_ov
  · linarith
  · have hsub : Metric.ball (0 : E3) r ⊆ Metric.ball x R := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [Metric.mem_ball]
      calc dist y x ≤ dist y 0 + dist 0 x := dist_triangle y 0 x
        _ = ‖y‖ + ‖x‖ := by simp [dist_zero_right, dist_zero_left]
        _ < R := by linarith
    rw [inter_eq_left.mpr hsub, volume_real_ball_three 0 hr]
    field_simp [hden_ne]
  · have hv_pos : 0 < ‖x‖ := by linarith
    have hlo : |R - ‖x‖| ≤ r := by rw [abs_of_nonneg (by linarith)]; linarith
    rw [volume_real_ball_inter_ball_eq_sphereInterVol hv_pos hlo hr_ov.le]
  · have hsub : Metric.ball x R ⊆ Metric.ball (0 : E3) r := by
      intro y hy
      rw [Metric.mem_ball] at hy
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖y‖ = dist y 0 := (dist_zero_right y).symm
        _ ≤ dist y x + dist x 0 := dist_triangle y x 0
        _ < r := by
          have hdx : dist x 0 = ‖x‖ := dist_zero_right x
          linarith
    rw [inter_eq_right.mpr hsub, volume_real_ball_three x hR.le, div_self hden_ne]
  · have hdisj : Disjoint (Metric.ball (0 : E3) r) (Metric.ball x R) := by
      rw [Set.disjoint_left]
      intro y hy0 hyx
      rw [Metric.mem_ball, dist_zero_right] at hy0
      rw [Metric.mem_ball] at hyx
      have htri : ‖x‖ ≤ ‖y‖ + dist y x := by
        calc ‖x‖ = dist 0 x := (dist_zero_left x).symm
          _ ≤ dist 0 y + dist y x := dist_triangle 0 y x
          _ = ‖y‖ + dist y x := by simp [dist_zero_left]
      linarith
    rw [hdisj.inter_eq, measureReal_empty, zero_div]
  · have hv_pos : 0 < ‖x‖ := by linarith
    have hlo : |R - ‖x‖| ≤ r := by rw [abs_of_neg (by linarith)]; linarith
    rw [volume_real_ball_inter_ball_eq_sphereInterVol hv_pos hlo hr_out_ov.le]
  · have hsub : Metric.ball x R ⊆ Metric.ball (0 : E3) r := by
      intro y hy
      rw [Metric.mem_ball] at hy
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖y‖ = dist y 0 := (dist_zero_right y).symm
        _ ≤ dist y x + dist x 0 := dist_triangle y x 0
        _ < r := by
          have hdx : dist x 0 = ‖x‖ := dist_zero_right x
          linarith
    rw [inter_eq_right.mpr hsub, volume_real_ball_three x hR.le, div_self hden_ne]

/-- Reduction helper for `if P then a else b` when `P` holds. -/
private theorem ite_of_true {P : Prop} [Decidable P] {a b : ℝ} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Reduction helper for `if P then a else b` when `¬ P` holds. -/
private theorem ite_of_false {P : Prop} [Decidable P] {a b : ℝ} (h : ¬ P) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-- Nonzero denominator helper `R ^ 3 - r₀ ^ 3 ≠ 0` for `0 < r₀ < R`. -/
private theorem sub_cube_ne_zero {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R) :
    R ^ 3 - r₀ ^ 3 ≠ 0 := by
  have : r₀ ^ 3 < R ^ 3 := pow_lt_pow_left₀ hR hr₀.le (by decide)
  linarith

/-- Algebraic identity equating the difference of weighted `mcpCondCdf` values at radii `R`
and `r₀` with `mcphUpperCondCdf` when `v < r₀` (Appendix B, Cases 1 and 2). -/
private theorem mcpCondCdf_diff_eq_mcphUpperCondCdf_lt_r₀ {R r₀ v r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hv_lt : v < r₀) (hr : 0 ≤ r) :
    (((4 / 3) * Real.pi * R ^ 3) * mcpCondCdf R v r -
        ((4 / 3) * Real.pi * r₀ ^ 3) * mcpCondCdf r₀ v r) /
      ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3)) =
    mcphUpperCondCdf R r₀ v r := by
  rw [mcpCondCdf_def, mcpCondCdf_def, mcphUpperCondCdf_def]
  dsimp only
  by_cases hv1 : v < min r₀ ((R - r₀) / 2)
  · have hv_lt_mid : v < (R - r₀) / 2 := lt_of_lt_of_le hv1 (min_le_right _ _)
    rw [ite_of_true hv1]
    rcases lt_or_ge r (r₀ - v) with hr1 | hr1 <;>
      [skip; rcases lt_or_ge r (r₀ + v) with hr2 | hr2 <;>
        [skip; rcases lt_or_ge r (R - v) with hr3 | hr3 <;>
          [skip; rcases lt_or_ge r (R + v) with hr4 | hr4]]] <;>
      · repeat first | rw [ite_of_true (by linarith)] | rw [ite_of_false (by linarith)]
        field_simp [Real.pi_ne_zero, (hr₀.trans hR).ne', hr₀.ne', sub_cube_ne_zero hr₀ hR]
        first | done | ring
  · have hv_ge_mid : (R - r₀) / 2 ≤ v := by
      by_contra hlt
      exact hv1 (lt_min hv_lt (not_le.mp hlt))
    rw [ite_of_false hv1, ite_of_true hv_lt]
    rcases lt_or_ge r (r₀ - v) with hr1 | hr1 <;>
      [skip; rcases lt_or_ge r (R - v) with hr2 | hr2 <;>
        [skip; rcases lt_or_ge r (r₀ + v) with hr3 | hr3 <;>
          [skip; rcases lt_or_ge r (R + v) with hr4 | hr4]]] <;>
      · repeat first | rw [ite_of_true (by linarith)] | rw [ite_of_false (by linarith)]
        field_simp [Real.pi_ne_zero, (hr₀.trans hR).ne', hr₀.ne', sub_cube_ne_zero hr₀ hR]
        first | done | ring

/-- Algebraic identity equating the difference of weighted `mcpCondCdf` values at radii `R`
and `r₀` with `mcphUpperCondCdf` when `r₀ ≤ v < R` (Appendix B, Cases 3–5). -/
private theorem mcpCondCdf_diff_eq_mcphUpperCondCdf_mid {R r₀ v r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hv_ge : r₀ ≤ v) (hv_lt_R : v < R) (hr : 0 ≤ r) :
    (((4 / 3) * Real.pi * R ^ 3) * mcpCondCdf R v r -
        ((4 / 3) * Real.pi * r₀ ^ 3) * mcpCondCdf r₀ v r) /
      ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3)) =
    mcphUpperCondCdf R r₀ v r := by
  have hv1 : ¬ v < min r₀ ((R - r₀) / 2) := not_lt.mpr ((min_le_left _ _).trans hv_ge)
  have hv2 : ¬ v < r₀ := not_lt.mpr hv_ge
  rw [mcpCondCdf_def, mcpCondCdf_def, mcphUpperCondCdf_def]
  dsimp only
  by_cases hv3 : v < max r₀ ((R - r₀) / 2)
  · have hv_lt_mid : v < (R - r₀) / 2 := by
      rcases lt_max_iff.mp hv3 with h | h
      · exact absurd h hv2
      · exact h
    rw [ite_of_false hv1, ite_of_false hv2, ite_of_true hv3]
    rcases eq_or_lt_of_le hv_ge with hv_eq_r₀ | hv_gt_r₀ <;>
      (rcases lt_or_ge r (v - r₀) with hr1 | hr1 <;>
        [skip; rcases lt_or_ge r (v + r₀) with hr2 | hr2 <;>
          [skip; rcases lt_or_ge r (R - v) with hr3 | hr3 <;>
            [skip; rcases lt_or_ge r (R + v) with hr4 | hr4]]] <;>
        · repeat first | rw [ite_of_true (by linarith)] | rw [ite_of_false (by linarith)]
          field_simp [Real.pi_ne_zero, (hr₀.trans hR).ne', hr₀.ne', sub_cube_ne_zero hr₀ hR]
          first | done | ring)
  · by_cases hv4 : v < (R + r₀) / 2
    · have hv_ge_mid : (R - r₀) / 2 ≤ v := (le_max_right _ _).trans (not_lt.mp hv3)
      rw [ite_of_false hv1, ite_of_false hv2, ite_of_false hv3, ite_of_true hv4]
      rcases eq_or_lt_of_le hv_ge with hv_eq_r₀ | hv_gt_r₀ <;>
        (rcases lt_or_ge r (v - r₀) with hr1 | hr1 <;>
          [skip; rcases lt_or_ge r (R - v) with hr2 | hr2 <;>
            [skip; rcases lt_or_ge r (v + r₀) with hr3 | hr3 <;>
              [skip; rcases lt_or_ge r (R + v) with hr4 | hr4]]] <;>
          · repeat first | rw [ite_of_true (by linarith)] | rw [ite_of_false (by linarith)]
            field_simp [Real.pi_ne_zero, (hr₀.trans hR).ne', hr₀.ne', sub_cube_ne_zero hr₀ hR]
            first | done | ring)
    · have hv_ge_mid2 : (R + r₀) / 2 ≤ v := not_lt.mp hv4
      rw [ite_of_false hv1, ite_of_false hv2, ite_of_false hv3, ite_of_false hv4,
        ite_of_true hv_lt_R]
      rcases eq_or_lt_of_le hv_ge with hv_eq_r₀ | hv_gt_r₀ <;>
        (rcases lt_or_ge r (R - v) with hr1 | hr1 <;>
          [skip; rcases lt_or_ge r (v - r₀) with hr2 | hr2 <;>
            [skip; rcases lt_or_ge r (v + r₀) with hr3 | hr3 <;>
              [skip; rcases lt_or_ge r (R + v) with hr4 | hr4]]] <;>
          · repeat first | rw [ite_of_true (by linarith)] | rw [ite_of_false (by linarith)]
            field_simp [Real.pi_ne_zero, (hr₀.trans hR).ne', hr₀.ne', sub_cube_ne_zero hr₀ hR]
            first | done | ring)

/-- Algebraic identity equating the difference of weighted `mcpCondCdf` values at radii `R`
and `r₀` with `mcphUpperCondCdf` when `R ≤ v` (Appendix B, Case 6). -/
private theorem mcpCondCdf_diff_eq_mcphUpperCondCdf_ge_R {R r₀ v r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hv_ge_R : R ≤ v) (hr : 0 ≤ r) :
    (((4 / 3) * Real.pi * R ^ 3) * mcpCondCdf R v r -
        ((4 / 3) * Real.pi * r₀ ^ 3) * mcpCondCdf r₀ v r) /
      ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3)) =
    mcphUpperCondCdf R r₀ v r := by
  have hv_gt_r₀ : r₀ < v := lt_of_lt_of_le hR hv_ge_R
  have hv1 : ¬ v < min r₀ ((R - r₀) / 2) := not_lt.mpr ((min_le_left _ _).trans hv_gt_r₀.le)
  have hv2 : ¬ v < r₀ := not_lt.mpr hv_gt_r₀.le
  have hv3 : ¬ v < max r₀ ((R - r₀) / 2) :=
    not_lt.mpr (max_le hv_gt_r₀.le (by linarith))
  have hv4 : ¬ v < (R + r₀) / 2 := not_lt.mpr (by linarith)
  have hv5 : ¬ v < R := not_lt.mpr hv_ge_R
  rw [mcpCondCdf_def, mcpCondCdf_def, mcphUpperCondCdf_def]
  dsimp only
  rw [ite_of_false hv1, ite_of_false hv2, ite_of_false hv3, ite_of_false hv4, ite_of_false hv5]
  rcases eq_or_lt_of_le hv_ge_R with hv_eq_R | hv_gt_R <;>
    (rcases lt_or_ge r (v - R) with hr1 | hr1 <;>
      [skip; rcases lt_or_ge r (v - r₀) with hr2 | hr2 <;>
        [skip; rcases lt_or_ge r (v + r₀) with hr3 | hr3 <;>
          [skip; rcases lt_or_ge r (R + v) with hr4 | hr4]]] <;>
      · repeat first | rw [ite_of_true (by linarith)] | rw [ite_of_false (by linarith)]
        field_simp [Real.pi_ne_zero, (hr₀.trans hR).ne', hr₀.ne', sub_cube_ne_zero hr₀ hR]
        first | done | ring)

/-- Algebraic identity equating the difference of weighted `mcpCondCdf` values at radii `R`
and `r₀` with the six-regime `mcphUpperCondCdf` formula. -/
private theorem mcpCondCdf_diff_eq_mcphUpperCondCdf {R r₀ v r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hr : 0 ≤ r) :
    (((4 / 3) * Real.pi * R ^ 3) * mcpCondCdf R v r -
        ((4 / 3) * Real.pi * r₀ ^ 3) * mcpCondCdf r₀ v r) /
      ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3)) =
    mcphUpperCondCdf R r₀ v r := by
  rcases lt_or_ge v r₀ with hv_lt | hv_ge
  · exact mcpCondCdf_diff_eq_mcphUpperCondCdf_lt_r₀ hr₀ hR hv_lt hr
  · rcases lt_or_ge v R with hv_lt_R | hv_ge_R
    · exact mcpCondCdf_diff_eq_mcphUpperCondCdf_mid hr₀ hR hv_ge hv_lt_R hr
    · exact mcpCondCdf_diff_eq_mcphUpperCondCdf_ge_R hr₀ hR hv_ge_R hr

/-- Normalized 3D ball-annulus intersection volume equals `mcphUpperCondCdf R r₀ ‖x‖ r` across
all six radial regimes (Appendix B, Cases 1–6, Eqs. (29)–(34), `MCPHole_Arxiv.tex:484–558`). -/
theorem volume_real_ball_inter_annulus_div_eq_mcphUpperCondCdf {R r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hr : 0 ≤ r) (x : E3) :
    volume.real (Metric.ball (0 : E3) r ∩ (Metric.ball x R \ Metric.ball x r₀)) /
        ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3)) =
      mcphUpperCondCdf R r₀ ‖x‖ r := by
  have hR_pos : 0 < R := hr₀.trans hR
  have hden_R : (4 / 3) * Real.pi * R ^ 3 ≠ 0 := by positivity
  have hden_r₀ : (4 / 3) * Real.pi * r₀ ^ 3 ≠ 0 := by positivity
  have hset : Metric.ball (0 : E3) r ∩ (Metric.ball x R \ Metric.ball x r₀) =
      (Metric.ball (0 : E3) r ∩ Metric.ball x R) \
        (Metric.ball (0 : E3) r ∩ Metric.ball x r₀) := by
    ext y; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
  have hsub : Metric.ball (0 : E3) r ∩ Metric.ball x r₀ ⊆
      Metric.ball (0 : E3) r ∩ Metric.ball x R :=
    inter_subset_inter_right (Metric.ball (0 : E3) r) (Metric.ball_subset_ball hR.le)
  have hfin_R : volume (Metric.ball (0 : E3) r ∩ Metric.ball x R) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_three_ne_top 0 r) (measure_mono inter_subset_left)
  have hmeas : MeasurableSet (Metric.ball (0 : E3) r ∩ Metric.ball x r₀) :=
    Metric.isOpen_ball.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hvol_R : volume.real (Metric.ball (0 : E3) r ∩ Metric.ball x R) =
      ((4 / 3) * Real.pi * R ^ 3) * mcpCondCdf R ‖x‖ r := by
    rw [← volume_real_ball_inter_ball_div_eq_mcpCondCdf hR_pos hr x]
    field_simp [hden_R]
  have hvol_r₀ : volume.real (Metric.ball (0 : E3) r ∩ Metric.ball x r₀) =
      ((4 / 3) * Real.pi * r₀ ^ 3) * mcpCondCdf r₀ ‖x‖ r := by
    rw [← volume_real_ball_inter_ball_div_eq_mcpCondCdf hr₀ hr x]
    field_simp [hden_r₀]
  rw [hset, measureReal_sdiff hsub hmeas hfin_R, hvol_R, hvol_r₀]
  exact mcpCondCdf_diff_eq_mcphUpperCondCdf hr₀ hR hr

/-- Self-hole domination bound (Section III, `MCPHole_Arxiv.tex:234`): removing exclusion balls
around any parent set `S` containing `x` yields a normalized intersection volume at most
`mcphUpperCondCdf R r₀ ‖x‖ r`. -/
theorem volume_real_ball_inter_thinned_le_mcphUpperCondCdf {R r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hr : 0 ≤ r) {S : Set E3} {x : E3} (hx : x ∈ S) :
    volume.real (Metric.ball (0 : E3) r ∩ (Metric.ball x R \ ⋃ z ∈ S, Metric.ball z r₀)) /
        ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3)) ≤
      mcphUpperCondCdf R r₀ ‖x‖ r := by
  have hden : 0 < (4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3) := by
    have : r₀ ^ 3 < R ^ 3 := pow_lt_pow_left₀ hR hr₀.le (by decide)
    have : 0 < R ^ 3 - r₀ ^ 3 := sub_pos.mpr this
    positivity
  have hsub : Metric.ball (0 : E3) r ∩ (Metric.ball x R \ ⋃ z ∈ S, Metric.ball z r₀) ⊆
      Metric.ball (0 : E3) r ∩ (Metric.ball x R \ Metric.ball x r₀) :=
    inter_subset_inter_right (Metric.ball (0 : E3) r)
      (sdiff_subset_sdiff_right (subset_biUnion_of_mem (u := fun z : E3 ↦ Metric.ball z r₀) hx))
  have hfin : volume (Metric.ball (0 : E3) r ∩ (Metric.ball x R \ Metric.ball x r₀)) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_three_ne_top 0 r) (measure_mono inter_subset_left)
  calc
    volume.real (Metric.ball (0 : E3) r ∩ (Metric.ball x R \ ⋃ z ∈ S, Metric.ball z r₀)) /
        ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))
      ≤ volume.real (Metric.ball (0 : E3) r ∩ (Metric.ball x R \ Metric.ball x r₀)) /
          ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3)) :=
        div_le_div_of_nonneg_right (measureReal_mono hsub hfin) hden.le
    _ = mcphUpperCondCdf R r₀ ‖x‖ r :=
        volume_real_ball_inter_annulus_div_eq_mcphUpperCondCdf hr₀ hR hr x

end

end Papers.arxiv_2210_06065
