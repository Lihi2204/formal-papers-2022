module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruibo Wang, Anna Talgat, Mustafa A. Kishk,
   Mohamed-Slim Alouini, "Conditional Contact Angle Distribution in LEO Satellite-Relayed
   Transmission", arXiv:2208.01757 (v1), https://arxiv.org/abs/2208.01757. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Slerp
public import Papers.arxiv_2208_01757.ContactAngleDistribution

import Mathlib.Geometry.Euclidean.Triangle
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel
import PaperLib.Geometry.Sphere.CapMeasure
import PaperLib.Geometry.Sphere.Girard

/-!
# Relay Outage, Multi-Hop Routing, Contact Distance, and Constellation Witnesses

This module formalizes Section IV (Subsections IV-A, IV-B, and IV-C) and Section V of Ruibo Wang,
Anna Talgat, Mustafa A. Kishk, and Mohamed-Slim Alouini, *"Conditional Contact Angle Distribution
in LEO Satellite-Relayed Transmission"* (`arXiv:2208.01757v1`) under standard Lean axioms:

1. **Single-Relay Outage Probability (Definition 3 & Corollary 1, Eq. (7))**:
   `singleRelayOutageProb` and `singleRelayOutageProb_eq_one_sub_cdf`, proving
   `P_e^S(d) = 1 - F_{θ_c}(min {θm₁ / 2, 2 * arcsin(d / (2 * R_Earth)) + θm₂ / 2})` across all
   disjoint, partial-lens, and cap-containment regimes.
2. **Multiple-Relay Bent-Pipe Routing (Subsection IV-B & Corollary 2, Eq. (8))**:
   equal-dome-angle terrestrial relay placement `terrestrialRelayChain` via `Metric.slerp`, exact
   hop chordal distance `2 * R_Earth * sin((1 / N_h) * arcsin(d / (2 * R_Earth)))`, rotational
   invariance of `singleRelayOutageProb`, exact independent-hop product formula
   `multiRelayOutageProb_indep_eq`, and explicit shared-BPP correlation counterexamples
   (`jointMultiRelayOutageProb_ne_paperMultiRelayOutageProb`,
   `sharedBPP_terrestrialRelayChain_ne_indep`).
3. **Conditional Contact Distance & Law of Cosines (Subsection IV-C, Eq. (9))**:
   `condContactDistance`, the spherical Law of Cosines `law_of_cosines_ground_sat`
   `2 * R_Earth * R_Sat * cos θ_c = R_Earth ^ 2 + R_Sat ^ 2 - d_c ^ 2`, and the monotone CDF
   equivalence `condContactDistance_le_iff_condContactAngle_le`.
4. **Constellation Non-Vacuity Witnesses (Section V)**:
   concrete SpaceX (`h = 550 km`, `R_Sat = 6921 km`) and OneWeb (`h = 1200 km`, `R_Sat = 7571 km`)
   system-parameter witnesses (`spacex_condContactAngle_witness`).
-/

public section

namespace Papers.arxiv_2208_01757

noncomputable section

open MeasureTheory Metric Set Real InnerProductGeometry
open scoped ENNReal RealInnerProductSpace

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma eq_of_sq_eq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by nlinarith

/-! ### Section 1: Single-Relay Outage Probability (Definition 3 & Corollary 1) -/

/-- **Definition 3 (LEO Relay Outage Probability)**: probability under the homogeneous BPP of
`N_Sat` satellites that no satellite lies inside the common reliable communication region
`closedRelCap R_Sat hRS uTx θm₁ ∩ closedRelCap R_Sat hRS uRx θm₂`. -/
def singleRelayOutageProb (R_Earth R_Sat : ℝ) (hRE : 0 < R_Earth) (hRS : 0 < R_Sat)
    (pTx pRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth)
    (θm₁ θm₂ : ℝ) (N_Sat : ℕ) : ℝ :=
  let uTx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx
  let uRx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pRx
  let rad := Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRS
  (satelliteBPP N_Sat).real {ω |
    ∀ i, rad (ω i) ∉ closedRelCap R_Sat hRS uTx θm₁ ∩ closedRelCap R_Sat hRS uRx θm₂}

/-- Definitional unfolding of `singleRelayOutageProb`. -/
theorem singleRelayOutageProb_def (R_Earth R_Sat : ℝ) (hRE : 0 < R_Earth) (hRS : 0 < R_Sat)
    (pTx pRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth)
    (θm₁ θm₂ : ℝ) (N_Sat : ℕ) :
    singleRelayOutageProb R_Earth R_Sat hRE hRS pTx pRx θm₁ θm₂ N_Sat =
      let uTx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx
      let uRx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pRx
      let rad := Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRS
      (satelliteBPP N_Sat).real {ω |
        ∀ i, rad (ω i) ∉ closedRelCap R_Sat hRS uTx θm₁ ∩ closedRelCap R_Sat hRS uRx θm₂} := by
  rfl

private lemma prob_real_compl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {A : Set α} (hA : MeasurableSet A) :
    μ.real Aᶜ = 1 - μ.real A := by
  have huniv : μ Set.univ = 1 := measure_univ
  rw [Measure.real_def, measure_compl hA (measure_ne_top μ A), huniv,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    Measure.real_def]

/-- Void-probability form of `singleRelayOutageProb` on the unit 2-sphere. -/
theorem singleRelayOutageProb_eq_void (R_Earth R_Sat : ℝ) (hRE : 0 < R_Earth) (hRS : 0 < R_Sat)
    (pTx pRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth)
    (θm₁ θm₂ : ℝ) (N_Sat : ℕ) :
    let uTx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx
    let uRx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pRx
    singleRelayOutageProb R_Earth R_Sat hRE hRS pTx pRx θm₁ θm₂ N_Sat =
      (1 - (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
        (closedSphericalCap (uTx : EuclideanSpace ℝ (Fin 3)) (Real.cos (θm₁ / 2)) ∩
          closedSphericalCap (uRx : EuclideanSpace ℝ (Fin 3)) (Real.cos (θm₂ / 2)))) ^ N_Sat := by
  intro uTx uRx
  let A : Set (sphere (0 : E3) 1) :=
    closedSphericalCap (uTx : E3) (Real.cos (θm₁ / 2)) ∩
      closedSphericalCap (uRx : E3) (Real.cos (θm₂ / 2))
  have hA : MeasurableSet A :=
    ((isClosed_closedSphericalCap _ _).inter (isClosed_closedSphericalCap _ _)).measurableSet
  have hev : {ω : Fin N_Sat → sphere (0 : E3) 1 |
      ∀ i, Homeomorph.unitSphereRadial E3 hRS (ω i) ∉
        closedRelCap R_Sat hRS uTx θm₁ ∩ closedRelCap R_Sat hRS uRx θm₂} =
      {ω | satelliteCount A ω = 0} := by
    ext ω
    simp only [mem_ofPred_eq, satelliteCount_eq_zero_iff]
    refine forall_congr' fun i ↦ not_iff_not.2 ?_
    simp only [A, closedRelCap_def, mem_inter_iff, mem_preimage, Homeomorph.symm_apply_apply]
  rw [singleRelayOutageProb_def]
  change (satelliteBPP N_Sat).real _ = _
  rw [hev, satelliteBPP_void_prob N_Sat hA]

private lemma uniformSphereMeasure_real_closedCap (u : sphere (0 : E3) 1) {α : ℝ}
    (hα : α ∈ Set.Icc 0 Real.pi) :
    (TauCeti.Probability.uniformSphereMeasure E3).real
        (closedSphericalCap (u : E3) (Real.cos α)) =
      (1 - Real.cos α) / 2 := by
  rw [uniformSphereMeasure_real_closedSphericalCap (by omega) u hα,
    sphereZonalNormConst_three, show (3 - 2 : ℕ) = 1 by rfl]
  simp only [pow_one, integral_sin, cos_zero]
  ring

/-- **Corollary 1 (Eq. (7))**: for any ground transmitter and receiver on the Earth sphere of
radius `R_Earth > 0` and maximum dome angles `θm₁, θm₂ ∈ (0, π)`, the single-relay outage
probability equals `1 - F_{θ_c}(min {θm₁ / 2, 2 * arcsin (d / (2 * R_Earth)) + θm₂ / 2})`. -/
theorem singleRelayOutageProb_eq_one_sub_cdf {R_Earth R_Sat : ℝ}
    (hRE : 0 < R_Earth) (hRS : 0 < R_Sat)
    (pTx pRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth)
    {θm₁ θm₂ : ℝ} (hθm₁ : θm₁ ∈ Set.Ioo 0 Real.pi) (hθm₂ : θm₂ ∈ Set.Ioo 0 Real.pi)
    (N_Sat : ℕ) :
    let d := dist (pTx : EuclideanSpace ℝ (Fin 3)) (pRx : EuclideanSpace ℝ (Fin 3))
    singleRelayOutageProb R_Earth R_Sat hRE hRS pTx pRx θm₁ θm₂ N_Sat =
      1 - exactCondContactAngleCDF N_Sat R_Sat d R_Earth θm₂
        (min (θm₁ / 2) (2 * Real.arcsin (d / (2 * R_Earth)) + θm₂ / 2)) := by
  intro d
  set uTx := (Homeomorph.unitSphereRadial E3 hRE).symm pTx
  set uRx := (Homeomorph.unitSphereRadial E3 hRE).symm pRx
  set c := domeAngle (uTx : E3) (uRx : E3)
  have hc_eq : c = 2 * Real.arcsin (d / (2 * R_Earth)) := by
    change domeAngle (uTx : E3) (uRx : E3) = _
    rw [domeAngle_unitSphereRadial_symm_eq hRE hRE, domeAngle_ground_eq hRE pTx pRx]
  rw [singleRelayOutageProb_eq_void, exactCondContactAngleCDF_def, sub_sub_cancel, ← hc_eq]
  congr 2
  by_cases hle : c + θm₂ / 2 ≤ θm₁ / 2
  · rw [min_eq_right hle]
    have hinter : closedSphericalCap (uTx : E3) (Real.cos (θm₁ / 2)) ∩
        closedSphericalCap (uRx : E3) (Real.cos (θm₂ / 2)) =
        closedSphericalCap (uRx : E3) (Real.cos (θm₂ / 2)) := by
      refine inter_eq_right.2 fun x hx₂ ↦ ?_
      have hd₂ : domeAngle (x : E3) (uRx : E3) ≤ θm₂ / 2 := by
        rw [← Real.strictAntiOn_cos.le_iff_ge
          ⟨by linarith [hθm₂.1], by linarith [hθm₂.2, Real.pi_pos]⟩
          ⟨domeAngle_nonneg _ _, domeAngle_le_pi _ _⟩, cos_domeAngle_unit x uRx]
        exact mem_closedSphericalCap.1 hx₂
      have hc_comm : domeAngle (uRx : E3) (uTx : E3) = c := domeAngle_comm _ _
      have hd₁ : domeAngle (x : E3) (uTx : E3) ≤ θm₁ / 2 :=
        (domeAngle_triangle (x : E3) (uRx : E3) (uTx : E3)).trans (by linarith)
      rw [mem_closedSphericalCap, ← cos_domeAngle_unit x uTx]
      exact Real.strictAntiOn_cos.antitoneOn ⟨domeAngle_nonneg _ _, domeAngle_le_pi _ _⟩
        ⟨by linarith [hθm₁.1], by linarith [hθm₁.2, Real.pi_pos]⟩ hd₁
    rw [hinter, uniformSphereMeasure_real_closedCap uRx
      ⟨by linarith [hθm₂.1], by linarith [hθm₂.2, Real.pi_pos]⟩,
      exactCapInterArea_def, ite_eq_right (by linarith [hθm₂.1]), ite_eq_left le_rfl]
    have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hRS.ne']; ring
  · push Not at hle
    rw [min_eq_left hle.le]
    exact uniformSphereMeasure_real_capInter_eq_exact uTx uRx
      (by linarith [hθm₁.1]) (by linarith [hθm₁.2])
      (by linarith [hθm₂.1]) (by linarith [hθm₂.2]) R_Sat hRS

/-! ### Section 2: Multiple-Relay Bent-Pipe Routing (Subsection IV-B & Corollary 2) -/

/-- Equal-dome-angle terrestrial relay chain `p_0, p_1, ..., p_{N_h}` along the great-circle
geodesic from `uTx` to `uRx` on the Earth sphere of radius `R_Earth` (Subsection IV-B). -/
def terrestrialRelayChain (R_Earth : ℝ) (hRE : 0 < R_Earth)
    (uTx uRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (N_h : ℕ)
    (k : Fin (N_h + 1)) : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth :=
  Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE
    (Metric.slerp uTx uRx ((k : ℝ) / (N_h : ℝ)))

/-- At `k = 0`, `terrestrialRelayChain` starts at the ground transmitter. -/
theorem terrestrialRelayChain_zero (R_Earth : ℝ) (hRE : 0 < R_Earth)
    (uTx uRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (N_h : ℕ) :
    terrestrialRelayChain R_Earth hRE uTx uRx N_h 0 =
      Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE uTx := by
  simp [terrestrialRelayChain]

/-- At `k = N_h` (`N_h ≠ 0`), `terrestrialRelayChain` ends at the ground receiver when
`uTx ≠ -uRx`. -/
theorem terrestrialRelayChain_last (R_Earth : ℝ) (hRE : 0 < R_Earth)
    {uTx uRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hanti : uTx ≠ -uRx)
    {N_h : ℕ} (hN : N_h ≠ 0) :
    terrestrialRelayChain R_Earth hRE uTx uRx N_h (Fin.last N_h) =
      Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE uRx := by
  have hN' : (N_h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp [terrestrialRelayChain, div_self hN', Metric.slerp_one hanti]

private lemma inner_slerp_slerp {x y : sphere (0 : E3) 1} (hxy : x ≠ -y) (t₁ t₂ : ℝ) :
    ⟪(Metric.slerp x y t₁ : E3), (Metric.slerp x y t₂ : E3)⟫ =
      Real.cos ((t₂ - t₁) * Real.arccos ⟪(x : E3), (y : E3)⟫) := by
  have hbound : -1 ≤ ⟪(x : E3), (y : E3)⟫ ∧ ⟪(x : E3), (y : E3)⟫ ≤ 1 := by
    have h := abs_real_inner_le_norm (x : E3) (y : E3)
    rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h
    exact abs_le.1 h
  set θ := Real.arccos ⟪(x : E3), (y : E3)⟫
  rcases eq_or_ne θ 0 with hθ0 | hθ_ne
  · have hxy_eq : x = y := by
      have : Real.cos θ = ⟪(x : E3), (y : E3)⟫ := Real.cos_arccos hbound.1 hbound.2
      rw [hθ0, Real.cos_zero] at this
      exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
        (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)).1 this.symm)
    subst hxy_eq
    simp [Metric.slerp_self, hθ0, norm_eq_of_mem_sphere]
  · have hsin : Real.sin θ ≠ 0 := by
      have hlt : θ < Real.pi := by
        refine lt_of_le_of_ne (Real.arccos_le_pi _) fun hpi ↦ hxy ?_
        have hcos : ⟪(x : E3), (y : E3)⟫ = -1 := by
          rw [← Real.cos_pi, ← hpi, Real.cos_arccos hbound.1 hbound.2]
        apply Subtype.ext
        have hxy' : ⟪(x : E3), (-y : sphere (0 : E3) 1)⟫ = 1 := by
          simp only [coe_neg_sphere, inner_neg_right, hcos, neg_neg]
        exact (inner_eq_one_iff_of_norm_eq_one
          (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere (-y))).1 hxy'
      exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (Real.arccos_nonneg _) hθ_ne.symm)
        hlt).ne'
    have hcos_xy : ⟪(x : E3), (y : E3)⟫ = Real.cos θ := (Real.cos_arccos hbound.1 hbound.2).symm
    have hcos_yx : ⟪(y : E3), (x : E3)⟫ = Real.cos θ := by rw [real_inner_comm, hcos_xy]
    rw [Metric.coe_slerp_of_ne_neg hxy, Metric.coe_slerp_of_ne_neg hxy,
      Metric.slerpCoeff₀_eq_sin_div hθ_ne, Metric.slerpCoeff₁_eq_sin_div hθ_ne,
      Metric.slerpCoeff₀_eq_sin_div hθ_ne, Metric.slerpCoeff₁_eq_sin_div hθ_ne]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_mul_norm, norm_eq_of_mem_sphere, mul_one, hcos_xy, hcos_yx]
    have htrig : Real.sin ((1 - t₁) * θ) * Real.sin ((1 - t₂) * θ) +
        (Real.sin ((1 - t₁) * θ) * Real.sin (t₂ * θ) +
          Real.sin (t₁ * θ) * Real.sin ((1 - t₂) * θ)) * Real.cos θ +
        Real.sin (t₁ * θ) * Real.sin (t₂ * θ) =
        Real.sin θ ^ 2 * Real.cos ((t₂ - t₁) * θ) := by
      rw [show (1 - t₁) * θ = θ - t₁ * θ by ring, show (1 - t₂) * θ = θ - t₂ * θ by ring,
        show (t₂ - t₁) * θ = t₂ * θ - t₁ * θ by ring, Real.sin_sub, Real.sin_sub, Real.cos_sub]
      linear_combination -(Real.sin (t₁ * θ) * Real.sin (t₂ * θ)) * Real.sin_sq_add_cos_sq θ
    field_simp [hsin]
    simp only [mul_comm θ]
    linear_combination htrig

/-- Every hop `(k, k + 1)` along `terrestrialRelayChain` has equal dome angle
`(1 / N_h) * domeAngle uTx uRx` and chordal distance
`2 * R_Earth * sin ((1 / N_h) * arcsin (d / (2 * R_Earth)))` (Eq. (8)). -/
theorem terrestrialRelayChain_hop_dist {R_Earth : ℝ} (hRE : 0 < R_Earth)
    {pTx pRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth}
    (hanti : (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx ≠
      -((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pRx))
    {N_h : ℕ} (hN : 0 < N_h) (k : Fin N_h) :
    let uTx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx
    let uRx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pRx
    let d := dist (pTx : EuclideanSpace ℝ (Fin 3)) (pRx : EuclideanSpace ℝ (Fin 3))
    dist ((terrestrialRelayChain R_Earth hRE uTx uRx N_h k.castSucc :
            sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth) : EuclideanSpace ℝ (Fin 3))
         ((terrestrialRelayChain R_Earth hRE uTx uRx N_h k.succ :
            sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth) : EuclideanSpace ℝ (Fin 3)) =
      2 * R_Earth * Real.sin ((1 / (N_h : ℝ)) * Real.arcsin (d / (2 * R_Earth))) := by
  intro uTx uRx d
  have hN_pos : (0 : ℝ) < N_h := Nat.cast_pos.2 hN
  set c := domeAngle (uTx : E3) (uRx : E3)
  have hc_eq : c = 2 * Real.arcsin (d / (2 * R_Earth)) := by
    change domeAngle (uTx : E3) (uRx : E3) = _
    rw [domeAngle_unitSphereRadial_symm_eq hRE hRE, domeAngle_ground_eq hRE pTx pRx]
  have hdome_hop :
      domeAngle ((terrestrialRelayChain R_Earth hRE uTx uRx N_h k.castSucc :
          sphere (0 : E3) R_Earth) : E3)
        ((terrestrialRelayChain R_Earth hRE uTx uRx N_h k.succ :
          sphere (0 : E3) R_Earth) : E3) =
        (1 / (N_h : ℝ)) * c := by
    dsimp only [terrestrialRelayChain]
    rw [← domeAngle_unitSphereRadial_symm_eq hRE hRE,
      (Homeomorph.unitSphereRadial E3 hRE).symm_apply_apply,
      (Homeomorph.unitSphereRadial E3 hRE).symm_apply_apply,
      domeAngle_unit_eq_arccos, inner_slerp_slerp hanti, ← domeAngle_unit_eq_arccos uTx uRx]
    have hdiff : ((k.succ : ℕ) : ℝ) / (N_h : ℝ) - ((k.castSucc : ℕ) : ℝ) / (N_h : ℝ) =
        1 / (N_h : ℝ) := by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff]
    have hlo : 0 ≤ (1 / (N_h : ℝ)) * c := mul_nonneg (by positivity) (domeAngle_nonneg _ _)
    have hhi : (1 / (N_h : ℝ)) * c ≤ Real.pi := by
      have : (1 / (N_h : ℝ)) * c ≤ 1 * Real.pi :=
        mul_le_mul (div_le_one_of_le₀ (by exact_mod_cast hN) hN_pos.le)
          (domeAngle_le_pi _ _) (domeAngle_nonneg _ _) zero_le_one
      linarith
    exact Real.arccos_cos hlo hhi
  rw [dist_ground_eq_two_mul_sin hRE, hdome_hop, hc_eq]
  congr 2; ring

private lemma exists_linearIsometryEquiv_pair {u₁ v₁ u₂ v₂ : sphere (0 : E3) 1}
    (h : domeAngle (u₁ : E3) (v₁ : E3) = domeAngle (u₂ : E3) (v₂ : E3)) :
    ∃ e : E3 ≃ₗᵢ[ℝ] E3, e (u₁ : E3) = (u₂ : E3) ∧ e (v₁ : E3) = (v₂ : E3) := by
  set c := domeAngle (u₁ : E3) (v₁ : E3)
  have hcos₁ : ⟪(u₁ : E3), (v₁ : E3)⟫ = Real.cos c := (cos_domeAngle_unit u₁ v₁).symm
  have hcos₂ : ⟪(u₂ : E3), (v₂ : E3)⟫ = Real.cos c := by
    rw [← cos_domeAngle_unit, ← h]
  rcases eq_or_lt_of_le (domeAngle_nonneg (u₁ : E3) (v₁ : E3)) with hc0 | hc_pos
  · change 0 = c at hc0
    obtain ⟨e, he⟩ :=
      LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ) u₁.2 u₂.2
    have hv₁ : (v₁ : E3) = (u₁ : E3) :=
      (inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere v₁) (norm_eq_of_mem_sphere u₁)).1
        (by rw [real_inner_comm, hcos₁, ← hc0, Real.cos_zero])
    have hv₂ : (v₂ : E3) = (u₂ : E3) :=
      (inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere v₂) (norm_eq_of_mem_sphere u₂)).1
        (by rw [real_inner_comm, hcos₂, ← hc0, Real.cos_zero])
    exact ⟨e, he, by rw [hv₁, hv₂, he]⟩
  rcases eq_or_lt_of_le (domeAngle_le_pi (u₁ : E3) (v₁ : E3)) with hcπ | hc_lt
  · change c = Real.pi at hcπ
    obtain ⟨e, he⟩ :=
      LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ) u₁.2 u₂.2
    have hv₁ : (v₁ : E3) = -(u₁ : E3) := by
      have : ⟪(v₁ : E3), (-u₁ : sphere (0 : E3) 1)⟫ = 1 := by
        simp only [coe_neg_sphere, inner_neg_right]
        rw [real_inner_comm, hcos₁, hcπ, Real.cos_pi, neg_neg]
      exact (inner_eq_one_iff_of_norm_eq_one
        (norm_eq_of_mem_sphere v₁) (norm_eq_of_mem_sphere (-u₁))).1 this
    have hv₂ : (v₂ : E3) = -(u₂ : E3) := by
      have : ⟪(v₂ : E3), (-u₂ : sphere (0 : E3) 1)⟫ = 1 := by
        simp only [coe_neg_sphere, inner_neg_right]
        rw [real_inner_comm, hcos₂, hcπ, Real.cos_pi, neg_neg]
      exact (inner_eq_one_iff_of_norm_eq_one
        (norm_eq_of_mem_sphere v₂) (norm_eq_of_mem_sphere (-u₂))).1 this
    exact ⟨e, he, by rw [hv₁, hv₂, map_neg, he]⟩
  have hsc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc_pos hc_lt
  let mkOrtho : sphere (0 : E3) 1 → sphere (0 : E3) 1 → E3 := fun u v ↦
    (Real.sin c)⁻¹ • ((v : E3) - Real.cos c • (u : E3))
  have hortho : ∀ u v : sphere (0 : E3) 1, ⟪(u : E3), (v : E3)⟫ = Real.cos c →
      ‖mkOrtho u v‖ = 1 ∧ ⟪(u : E3), mkOrtho u v⟫ = 0 ∧
        (v : E3) = Real.cos c • (u : E3) + Real.sin c • mkOrtho u v := by
    intro u v huv
    have hdot : ⟪(u : E3), (v : E3) - Real.cos c • (u : E3)⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere u, one_pow, mul_one, huv, sub_self]
    have hnorm : ‖(v : E3) - Real.cos c • (u : E3)‖ = Real.sin c := by
      refine eq_of_sq_eq_nonneg (norm_nonneg _) hsc.le ?_
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere v, norm_smul, Real.norm_eq_abs,
        norm_eq_of_mem_sphere u, mul_one, real_inner_smul_right, real_inner_comm (u : E3) (v : E3),
        huv, sq_abs]
      linear_combination -Real.sin_sq_add_cos_sq c
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [mkOrtho]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsc.le), hnorm, inv_mul_cancel₀ hsc.ne']
    · dsimp only [mkOrtho]
      rw [real_inner_smul_right, hdot, mul_zero]
    · dsimp only [mkOrtho]
      rw [smul_inv_smul₀ hsc.ne', add_sub_cancel]
  obtain ⟨hw₁_n, hw₁_o, hv₁_eq⟩ := hortho u₁ v₁ hcos₁
  obtain ⟨hw₂_n, hw₂_o, hv₂_eq⟩ := hortho u₂ v₂ hcos₂
  let s : Set (Fin 3) := {0, 1}
  have hon₁ : Orthonormal ℝ (s.domRestrict ![(u₁ : E3), mkOrtho u₁ v₁, 0]) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, s] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [norm_eq_of_mem_sphere u₁, hw₁_n, hw₁_o, real_inner_comm (u₁ : E3) _ ▸ hw₁_o]
  have hon₂ : Orthonormal ℝ (s.domRestrict ![(u₂ : E3), mkOrtho u₂ v₂, 0]) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, s] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [norm_eq_of_mem_sphere u₂, hw₂_n, hw₂_o, real_inner_comm (u₂ : E3) _ ▸ hw₂_o]
  obtain ⟨b₁, hb₁⟩ := hon₁.exists_orthonormalBasis_extension_of_card_eq (by simp)
  obtain ⟨b₂, hb₂⟩ := hon₂.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let e : E3 ≃ₗᵢ[ℝ] E3 := b₁.repr.trans b₂.repr.symm
  have heu : e (u₁ : E3) = (u₂ : E3) := by
    have h0₁ : b₁ 0 = (u₁ : E3) := hb₁ 0 (by simp [s])
    have h0₂ : b₂ 0 = (u₂ : E3) := hb₂ 0 (by simp [s])
    dsimp only [e]
    rw [LinearIsometryEquiv.trans_apply, ← h0₁, b₁.repr_self, b₂.repr_symm_single, h0₂]
  have hew : e (mkOrtho u₁ v₁) = mkOrtho u₂ v₂ := by
    have h1₁ : b₁ 1 = mkOrtho u₁ v₁ := hb₁ 1 (by simp [s])
    have h1₂ : b₂ 1 = mkOrtho u₂ v₂ := hb₂ 1 (by simp [s])
    dsimp only [e]
    rw [LinearIsometryEquiv.trans_apply, ← h1₁, b₁.repr_self, b₂.repr_symm_single, h1₂]
  exact ⟨e, heu, by rw [hv₁_eq, hv₂_eq, map_add, map_smul, map_smul, heu, hew]⟩

/-- Rotational invariance: `singleRelayOutageProb` depends only on the transmitter-receiver
dome angle (hence only on chordal distance `d`). -/
theorem singleRelayOutageProb_invariant_of_domeAngle_eq {R_Earth R_Sat : ℝ}
    (hRE : 0 < R_Earth) (hRS : 0 < R_Sat)
    (p₁ q₁ p₂ q₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth)
    (h : domeAngle (p₁ : EuclideanSpace ℝ (Fin 3)) (q₁ : EuclideanSpace ℝ (Fin 3)) =
      domeAngle (p₂ : EuclideanSpace ℝ (Fin 3)) (q₂ : EuclideanSpace ℝ (Fin 3)))
    (θm₁ θm₂ : ℝ) (N_Sat : ℕ) :
    singleRelayOutageProb R_Earth R_Sat hRE hRS p₁ q₁ θm₁ θm₂ N_Sat =
      singleRelayOutageProb R_Earth R_Sat hRE hRS p₂ q₂ θm₁ θm₂ N_Sat := by
  set u₁ := (Homeomorph.unitSphereRadial E3 hRE).symm p₁
  set v₁ := (Homeomorph.unitSphereRadial E3 hRE).symm q₁
  set u₂ := (Homeomorph.unitSphereRadial E3 hRE).symm p₂
  set v₂ := (Homeomorph.unitSphereRadial E3 hRE).symm q₂
  have hd : domeAngle (u₁ : E3) (v₁ : E3) = domeAngle (u₂ : E3) (v₂ : E3) := by
    rw [domeAngle_unitSphereRadial_symm_eq hRE hRE, domeAngle_unitSphereRadial_symm_eq hRE hRE]
    exact h
  obtain ⟨e, heu, hev⟩ := exists_linearIsometryEquiv_pair hd
  let f : sphere (0 : E3) 1 → sphere (0 : E3) 1 := Subtype.map e fun x hx ↦ by simpa using hx
  have hf_meas : Measurable f := (e.continuous.subtype_map _).measurable
  have hmap := LinearIsometryEquiv.map_uniformSphereMeasure (E := E3) (F := E3) e
  let A₁ : Set (sphere (0 : E3) 1) :=
    closedSphericalCap (u₁ : E3) (Real.cos (θm₁ / 2)) ∩
      closedSphericalCap (v₁ : E3) (Real.cos (θm₂ / 2))
  let A₂ : Set (sphere (0 : E3) 1) :=
    closedSphericalCap (u₂ : E3) (Real.cos (θm₁ / 2)) ∩
      closedSphericalCap (v₂ : E3) (Real.cos (θm₂ / 2))
  have hA₂_meas : MeasurableSet A₂ :=
    ((isClosed_closedSphericalCap _ _).inter (isClosed_closedSphericalCap _ _)).measurableSet
  have hpre : f ⁻¹' A₂ = A₁ := by
    ext x
    simp only [A₁, A₂, f, mem_preimage, mem_inter_iff, mem_closedSphericalCap]
    change Real.cos (θm₁ / 2) ≤ ⟪e (x : E3), (u₂ : E3)⟫ ∧
      Real.cos (θm₂ / 2) ≤ ⟪e (x : E3), (v₂ : E3)⟫ ↔
      Real.cos (θm₁ / 2) ≤ ⟪(x : E3), (u₁ : E3)⟫ ∧
      Real.cos (θm₂ / 2) ≤ ⟪(x : E3), (v₁ : E3)⟫
    rw [← heu, ← hev, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
  have hμ_eq : (TauCeti.Probability.uniformSphereMeasure E3).real A₂ =
      (TauCeti.Probability.uniformSphereMeasure E3).real A₁ := by
    rw [Measure.real_def]
    conv_lhs => rw [← hmap]
    rw [Measure.map_apply hf_meas hA₂_meas, hpre, ← Measure.real_def]
  rw [singleRelayOutageProb_eq_void, singleRelayOutageProb_eq_void]
  change (1 - (TauCeti.Probability.uniformSphereMeasure E3).real A₁) ^ N_Sat =
    (1 - (TauCeti.Probability.uniformSphereMeasure E3).real A₂) ^ N_Sat
  exact congrArg (· ^ N_Sat) (congrArg (1 - ·) hμ_eq.symm)

/-- **Corollary 2 (Eq. (8))**: under `N_h` independent homogeneous BPP constellations along the
equal-dome-angle terrestrial relay chain (`N_h > 0`, non-antipodal endpoints), the probability that
at least one hop suffers a satellite outage equals
`1 - (1 - P_e^S(2 * R_Earth * sin ((1 / N_h) * arcsin (d / (2 * R_Earth))))) ^ N_h`. -/
theorem multiRelayOutageProb_indep_eq {R_Earth R_Sat : ℝ}
    (hRE : 0 < R_Earth) (hRS : 0 < R_Sat)
    {pTx pRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth}
    (hanti : (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx ≠
      -((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pRx))
    (θm₁ θm₂ : ℝ) (N_Sat : ℕ) {N_h : ℕ} (hN : 0 < N_h) :
    let uTx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx
    let uRx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pRx
    let rad := Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRS
    let p_hop := singleRelayOutageProb R_Earth R_Sat hRE hRS
      (terrestrialRelayChain R_Earth hRE uTx uRx N_h ⟨0, Nat.succ_pos N_h⟩)
      (terrestrialRelayChain R_Earth hRE uTx uRx N_h ⟨1, Nat.succ_lt_succ hN⟩)
      θm₁ θm₂ N_Sat
    (MeasureTheory.Measure.pi fun _ : Fin N_h ↦ satelliteBPP N_Sat).real
        {Ω | ∃ k : Fin N_h, ∀ i,
          rad (Ω k i) ∉
            closedRelCap R_Sat hRS
              ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm
                (terrestrialRelayChain R_Earth hRE uTx uRx N_h k.castSucc)) θm₁ ∩
            closedRelCap R_Sat hRS
              ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm
                (terrestrialRelayChain R_Earth hRE uTx uRx N_h k.succ)) θm₂} =
      1 - (1 - p_hop) ^ N_h := by
  intro uTx uRx rad p_hop
  let E_hop : Fin N_h → Set (Fin N_Sat → sphere (0 : E3) 1) := fun k ↦
    {ω | ∀ i, rad (ω i) ∉
      closedRelCap R_Sat hRS
        ((Homeomorph.unitSphereRadial E3 hRE).symm
          (terrestrialRelayChain R_Earth hRE uTx uRx N_h k.castSucc)) θm₁ ∩
      closedRelCap R_Sat hRS
        ((Homeomorph.unitSphereRadial E3 hRE).symm
          (terrestrialRelayChain R_Earth hRE uTx uRx N_h k.succ)) θm₂}
  have hE_meas : ∀ k : Fin N_h, MeasurableSet (E_hop k) := by
    intro k
    let B : Set (sphere (0 : E3) 1) :=
      closedSphericalCap
        (((Homeomorph.unitSphereRadial E3 hRE).symm
          (terrestrialRelayChain R_Earth hRE uTx uRx N_h k.castSucc) :
          sphere (0 : E3) 1) : E3) (Real.cos (θm₁ / 2)) ∩
      closedSphericalCap
        (((Homeomorph.unitSphereRadial E3 hRE).symm
          (terrestrialRelayChain R_Earth hRE uTx uRx N_h k.succ) :
          sphere (0 : E3) 1) : E3) (Real.cos (θm₂ / 2))
    have hB : MeasurableSet B :=
      ((isClosed_closedSphericalCap _ _).inter (isClosed_closedSphericalCap _ _)).measurableSet
    have hset : E_hop k = Set.pi Set.univ fun _ ↦ Bᶜ := by
      ext ω
      simp only [E_hop, B, mem_ofPred_eq, mem_pi, mem_univ, mem_compl_iff, forall_true_left]
      refine forall_congr' fun i ↦ not_iff_not.2 ?_
      simp only [closedRelCap_def, mem_inter_iff, mem_preimage, rad, Homeomorph.symm_apply_apply]
    rw [hset]
    exact MeasurableSet.univ_pi fun _ ↦ hB.compl
  have hcompl : {Ω : Fin N_h → Fin N_Sat → sphere (0 : E3) 1 | ∃ k, Ω k ∈ E_hop k} =
      (Set.pi Set.univ fun k ↦ (E_hop k)ᶜ)ᶜ := by
    ext Ω
    simp only [mem_ofPred_eq, mem_compl_iff, mem_pi, mem_univ, forall_true_left, not_forall,
      Classical.not_not]
  have hpi_meas : MeasurableSet (Set.pi Set.univ fun k : Fin N_h ↦ (E_hop k)ᶜ) :=
    MeasurableSet.univ_pi fun k ↦ (hE_meas k).compl
  change (MeasureTheory.Measure.pi fun _ : Fin N_h ↦ satelliteBPP N_Sat).real
      {Ω | ∃ k, Ω k ∈ E_hop k} = _
  rw [hcompl, prob_real_compl _ hpi_meas, Measure.real_def, Measure.pi_pi]
  have hhop_prob : ∀ k : Fin N_h, (satelliteBPP N_Sat).real (E_hop k) = p_hop := by
    intro k
    change singleRelayOutageProb R_Earth R_Sat hRE hRS
      (terrestrialRelayChain R_Earth hRE uTx uRx N_h k.castSucc)
      (terrestrialRelayChain R_Earth hRE uTx uRx N_h k.succ) θm₁ θm₂ N_Sat = p_hop
    refine singleRelayOutageProb_invariant_of_domeAngle_eq hRE hRS _ _ _ _ ?_ θm₁ θm₂ N_Sat
    have hdist_eq :
        dist ((terrestrialRelayChain R_Earth hRE uTx uRx N_h k.castSucc :
                sphere (0 : E3) R_Earth) : E3)
             ((terrestrialRelayChain R_Earth hRE uTx uRx N_h k.succ :
                sphere (0 : E3) R_Earth) : E3) =
        dist ((terrestrialRelayChain R_Earth hRE uTx uRx N_h ⟨0, Nat.succ_pos N_h⟩ :
                sphere (0 : E3) R_Earth) : E3)
             ((terrestrialRelayChain R_Earth hRE uTx uRx N_h ⟨1, Nat.succ_lt_succ hN⟩ :
                sphere (0 : E3) R_Earth) : E3) :=
      (terrestrialRelayChain_hop_dist hRE hanti hN k).trans
        (terrestrialRelayChain_hop_dist hRE hanti hN ⟨0, hN⟩).symm
    rw [domeAngle_ground_eq hRE, domeAngle_ground_eq hRE, hdist_eq]
  have hprod : (∏ k : Fin N_h, satelliteBPP N_Sat (E_hop k)ᶜ).toReal = (1 - p_hop) ^ N_h := by
    rw [ENNReal.toReal_prod]
    simp only [← Measure.real_def, prob_real_compl _ (hE_meas _), hhop_prob, Finset.prod_const,
      Finset.card_fin]
  rw [hprod]

/-- **Shared-BPP Correlation Counterexample (Corollary 2 / Eq. (8))**: on a single shared BPP
(`N_Sat = 1`, `N_h = 2`), two disjoint hop overlap regions of equal positive probability `p < 1`
have exact joint outage probability `1` (a single satellite cannot cover both hops), whereas the
independent-hop formula `1 - (1 - (1 - p)) ^ 2` evaluates to `1 - p ^ 2 < 1`. -/
theorem jointMultiRelayOutageProb_ne_paperMultiRelayOutageProb :
    ∃ (A₁ A₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      MeasurableSet A₁ ∧ MeasurableSet A₂ ∧
      0 < (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real A₁ ∧
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real A₁ =
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real A₂ ∧
      (satelliteBPP 1).real {ω | (∀ i, ω i ∉ A₁) ∨ (∀ i, ω i ∉ A₂)} ≠
        1 - (1 - (1 -
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real A₁)) ^ 2 := by
  have hdim : 2 ≤ Module.finrank ℝ E3 := by simp [E3]
  let e₀ : E3 := EuclideanSpace.single 0 1
  refine ⟨openHemisphere e₀, openHemisphere (-e₀),
    (isOpen_openHemisphere e₀).measurableSet,
    (isOpen_openHemisphere (-e₀)).measurableSet, ?_, ?_, ?_⟩
  · have hm := TauCeti.Probability.uniformSphereMeasure_openHemisphere (E := E3) hdim
      (v := e₀) (by simp [e₀])
    rw [Measure.real_def, hm]
    norm_num
  · have hm1 := TauCeti.Probability.uniformSphereMeasure_openHemisphere (E := E3) hdim
      (v := e₀) (by simp [e₀])
    have hm2 := TauCeti.Probability.uniformSphereMeasure_openHemisphere (E := E3) hdim
      (v := -e₀) (by simp [e₀])
    rw [Measure.real_def, Measure.real_def, hm1, hm2]
  · have huniv : {ω : Fin 1 → sphere (0 : E3) 1 |
        (∀ i, ω i ∉ openHemisphere e₀) ∨ (∀ i, ω i ∉ openHemisphere (-e₀))} = Set.univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true, Fin.forall_fin_one, mem_openHemisphere,
        inner_neg_right, not_lt]
      rcases le_total (⟪(ω 0 : E3), e₀⟫) 0 with h | h
      · exact Or.inl h
      · exact Or.inr (neg_nonpos.2 h)
    have hm1 : (TauCeti.Probability.uniformSphereMeasure E3).real (openHemisphere e₀) = 1 / 2 := by
      rw [Measure.real_def, TauCeti.Probability.uniformSphereMeasure_openHemisphere (E := E3)
        hdim (v := e₀) (by simp [e₀])]
      norm_num
    have hb1 : satelliteBPP 1 Set.univ = 1 := measure_univ
    rw [huniv, Measure.real_def, hb1, ENNReal.toReal_one, hm1]
    norm_num

/-- **Genuine-Carrier Shared-BPP Correlation Counterexample (Corollary 2 / Eq. (8))**: for any
`R_Earth > 0`, `R_Sat > 0`, and **every** `N_Sat ≥ 1`, taking `N_h = 2`, `θm₁ = θm₂ = π / 2`, and
distinct non-antipodal ground endpoints at dome angle `2π / 3`, both hops of
`terrestrialRelayChain` strictly satisfy Eq. (1) and have disjoint positive-measure overlap
regions; hence on a single shared BPP the exact outage probability strictly exceeds the
independent-hop product `1 - (1 - p_hop) ^ 2`. -/
theorem sharedBPP_terrestrialRelayChain_ne_indep {R_Earth R_Sat : ℝ}
    (hRE : 0 < R_Earth) (hRS : 0 < R_Sat) (N_Sat : ℕ) (hN : 1 ≤ N_Sat) :
    ∃ (pTx pRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth),
      let uTx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx
      let uRx := (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pRx
      let rad := Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRS
      let p_hop := singleRelayOutageProb R_Earth R_Sat hRE hRS
        (terrestrialRelayChain R_Earth hRE uTx uRx 2 ⟨0, by decide⟩)
        (terrestrialRelayChain R_Earth hRE uTx uRx 2 ⟨1, by decide⟩)
        (Real.pi / 2) (Real.pi / 2) N_Sat
      pTx ≠ pRx ∧ uTx ≠ -uRx ∧
        (∀ k : Fin 2,
          4 * Real.arcsin
            (dist ((terrestrialRelayChain R_Earth hRE uTx uRx 2 k.castSucc :
                    sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth) :
                    EuclideanSpace ℝ (Fin 3))
                  ((terrestrialRelayChain R_Earth hRE uTx uRx 2 k.succ :
                    sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth) :
                    EuclideanSpace ℝ (Fin 3)) / (2 * R_Earth)) <
            Real.pi / 2 + Real.pi / 2) ∧
        1 - (1 - p_hop) ^ 2 <
          (satelliteBPP N_Sat).real
            {ω | ∃ k : Fin 2, ∀ i,
              rad (ω i) ∉
                closedRelCap R_Sat hRS
                  ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm
                    (terrestrialRelayChain R_Earth hRE uTx uRx 2 k.castSucc)) (Real.pi / 2) ∩
                closedRelCap R_Sat hRS
                  ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm
                    (terrestrialRelayChain R_Earth hRE uTx uRx 2 k.succ)) (Real.pi / 2)} := by
  let v₀ : E3 := !₂[1, 0, 0]
  let v₂ : E3 := !₂[-(1 / 2 : ℝ), √3 / 2, 0]
  have hv₀ : v₀ ∈ sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [v₀, Fin.sum_univ_three]
  have hv₂ : v₂ ∈ sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3, ‖v₂ i‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_three]
      have h0 : v₂ 0 = -(1 / 2 : ℝ) := rfl
      have h1 : v₂ 1 = √3 / 2 := rfl
      have h2 : v₂ 2 = 0 := rfl
      rw [h0, h1, h2]
      simp only [Real.norm_eq_abs, sq_abs, neg_sq, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [hsum, Real.sqrt_one]
  let u₀ : sphere (0 : E3) 1 := ⟨v₀, hv₀⟩
  let u₂ : sphere (0 : E3) 1 := ⟨v₂, hv₂⟩
  let pTx := Homeomorph.unitSphereRadial E3 hRE u₀
  let pRx := Homeomorph.unitSphereRadial E3 hRE u₂
  refine ⟨pTx, pRx, ?_⟩
  dsimp only
  have huTx : (Homeomorph.unitSphereRadial E3 hRE).symm pTx = u₀ :=
    (Homeomorph.unitSphereRadial E3 hRE).symm_apply_apply u₀
  have huRx : (Homeomorph.unitSphereRadial E3 hRE).symm pRx = u₂ :=
    (Homeomorph.unitSphereRadial E3 hRE).symm_apply_apply u₂
  rw [huTx, huRx]
  have hinner02 : ⟪(u₀ : E3), (u₂ : E3)⟫ = -(1 / 2 : ℝ) := by
    change ⟪v₀, v₂⟫ = -(1 / 2 : ℝ)
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [v₀, v₂]
  have hdome02 : domeAngle (u₀ : E3) (u₂ : E3) = 2 * Real.pi / 3 := by
    rw [domeAngle_unit_eq_arccos, hinner02]
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [← hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hne : pTx ≠ pRx := by
    intro h
    have hu : u₀ = u₂ := by
      have := congrArg (Homeomorph.unitSphereRadial E3 hRE).symm h
      rwa [huTx, huRx] at this
    have : ⟪(u₀ : E3), (u₂ : E3)⟫ = 1 := by
      rw [hu, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₂, one_pow]
    linarith [hinner02]
  have hanti : u₀ ≠ -u₂ := by
    intro h
    have : ⟪(u₀ : E3), (u₂ : E3)⟫ = -1 := by
      have h' : (u₀ : E3) = -(u₂ : E3) := congrArg Subtype.val h
      rw [h', inner_neg_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₂, one_pow]
    linarith [hinner02]
  set rad := Homeomorph.unitSphereRadial E3 hRS
  set p₀ := terrestrialRelayChain R_Earth hRE u₀ u₂ 2 ⟨0, by decide⟩
  set p₁ := terrestrialRelayChain R_Earth hRE u₀ u₂ 2 ⟨1, by decide⟩
  set p₂ := terrestrialRelayChain R_Earth hRE u₀ u₂ 2 ⟨2, by decide⟩
  have hp₀_eq : p₀ = Homeomorph.unitSphereRadial E3 hRE u₀ :=
    terrestrialRelayChain_zero R_Earth hRE u₀ u₂ 2
  have hp₂_eq : p₂ = Homeomorph.unitSphereRadial E3 hRE u₂ :=
    terrestrialRelayChain_last R_Earth hRE hanti (by decide)
  have hu₀_eq : (Homeomorph.unitSphereRadial E3 hRE).symm p₀ = u₀ := by
    rw [hp₀_eq, (Homeomorph.unitSphereRadial E3 hRE).symm_apply_apply]
  have hu₂_eq : (Homeomorph.unitSphereRadial E3 hRE).symm p₂ = u₂ := by
    rw [hp₂_eq, (Homeomorph.unitSphereRadial E3 hRE).symm_apply_apply]
  have hd_arc : 2 * Real.arcsin (dist (pTx : E3) (pRx : E3) / (2 * R_Earth)) = 2 * Real.pi / 3 := by
    rw [← domeAngle_ground_eq hRE pTx pRx, ← domeAngle_unitSphereRadial_symm_eq hRE hRE,
      huTx, huRx, hdome02]
  have hhop_arc_all : ∀ k : Fin 2,
      4 * Real.arcsin
        (dist ((terrestrialRelayChain R_Earth hRE u₀ u₂ 2 k.castSucc :
                sphere (0 : E3) R_Earth) : E3)
              ((terrestrialRelayChain R_Earth hRE u₀ u₂ 2 k.succ :
                sphere (0 : E3) R_Earth) : E3) / (2 * R_Earth)) = 2 * Real.pi / 3 := by
    intro k
    have hhop_dist := terrestrialRelayChain_hop_dist hRE (pTx := pTx) (pRx := pRx)
      (by rwa [huTx, huRx]) (by decide : 0 < (2 : ℕ)) k
    dsimp only at hhop_dist
    rw [huTx, huRx] at hhop_dist
    have hk_div :
        dist ((terrestrialRelayChain R_Earth hRE u₀ u₂ 2 k.castSucc :
                sphere (0 : E3) R_Earth) : E3)
              ((terrestrialRelayChain R_Earth hRE u₀ u₂ 2 k.succ :
                sphere (0 : E3) R_Earth) : E3) / (2 * R_Earth) = Real.sin (Real.pi / 6) := by
      rw [hhop_dist]
      have harg : (1 / ((2 : ℕ) : ℝ)) * Real.arcsin (dist (pTx : E3) (pRx : E3) / (2 * R_Earth)) =
          Real.pi / 6 := by
        push_cast; linarith [hd_arc]
      rw [harg]
      field_simp [hRE.ne']
    rw [hk_div, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  refine ⟨hne, hanti, fun k ↦ by rw [hhop_arc_all k]; linarith [Real.pi_pos], ?_⟩
  let u₁ := (Homeomorph.unitSphereRadial E3 hRE).symm p₁
  let A₀ : Set (sphere (0 : E3) 1) :=
    closedSphericalCap (u₀ : E3) (Real.cos (Real.pi / 2 / 2)) ∩
      closedSphericalCap (u₁ : E3) (Real.cos (Real.pi / 2 / 2))
  let A₁ : Set (sphere (0 : E3) 1) :=
    closedSphericalCap (u₁ : E3) (Real.cos (Real.pi / 2 / 2)) ∩
      closedSphericalCap (u₂ : E3) (Real.cos (Real.pi / 2 / 2))
  have hA₀_meas : MeasurableSet A₀ :=
    ((isClosed_closedSphericalCap _ _).inter (isClosed_closedSphericalCap _ _)).measurableSet
  have hA₁_meas : MeasurableSet A₁ :=
    ((isClosed_closedSphericalCap _ _).inter (isClosed_closedSphericalCap _ _)).measurableSet
  have hdisj : Disjoint A₀ A₁ := by
    rw [Set.disjoint_left]
    intro x hx₀ hx₁
    have hθ_Icc : Real.pi / 2 / 2 ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have ha0 : domeAngle (x : E3) (u₀ : E3) ≤ Real.pi / 2 / 2 := by
      rw [← Real.strictAntiOn_cos.le_iff_ge hθ_Icc ⟨domeAngle_nonneg _ _, domeAngle_le_pi _ _⟩,
        cos_domeAngle_unit x u₀]
      exact mem_closedSphericalCap.1 hx₀.1
    have ha2 : domeAngle (x : E3) (u₂ : E3) ≤ Real.pi / 2 / 2 := by
      rw [← Real.strictAntiOn_cos.le_iff_ge hθ_Icc ⟨domeAngle_nonneg _ _, domeAngle_le_pi _ _⟩,
        cos_domeAngle_unit x u₂]
      exact mem_closedSphericalCap.1 hx₁.2
    rw [domeAngle_comm] at ha0
    have htri := (domeAngle_triangle (u₀ : E3) (x : E3) (u₂ : E3)).trans (add_le_add ha0 ha2)
    linarith [hdome02, Real.pi_pos]
  let E₀ : Set (Fin N_Sat → sphere (0 : E3) 1) := {ω | satelliteCount A₀ ω = 0}
  let E₁ : Set (Fin N_Sat → sphere (0 : E3) 1) := {ω | satelliteCount A₁ ω = 0}
  have hE₀_meas : MeasurableSet E₀ := by
    have : E₀ = Set.pi Set.univ fun _ ↦ A₀ᶜ := by
      ext ω; simp [E₀, satelliteCount_eq_zero_iff]
    rw [this]; exact MeasurableSet.univ_pi fun _ ↦ hA₀_meas.compl
  have hE₁_meas : MeasurableSet E₁ := by
    have : E₁ = Set.pi Set.univ fun _ ↦ A₁ᶜ := by
      ext ω; simp [E₁, satelliteCount_eq_zero_iff]
    rw [this]; exact MeasurableSet.univ_pi fun _ ↦ hA₁_meas.compl
  have hev_union :
      {ω : Fin N_Sat → sphere (0 : E3) 1 | ∃ k : Fin 2, ∀ i,
        rad (ω i) ∉
          closedRelCap R_Sat hRS
            ((Homeomorph.unitSphereRadial E3 hRE).symm
              (terrestrialRelayChain R_Earth hRE u₀ u₂ 2 k.castSucc)) (Real.pi / 2) ∩
          closedRelCap R_Sat hRS
            ((Homeomorph.unitSphereRadial E3 hRE).symm
              (terrestrialRelayChain R_Earth hRE u₀ u₂ 2 k.succ)) (Real.pi / 2)} = E₀ ∪ E₁ := by
    ext ω
    simp only [mem_ofPred_eq, Fin.exists_fin_two, mem_union, E₀, E₁, satelliteCount_eq_zero_iff]
    refine or_congr ?_ ?_
    · refine forall_congr' fun i ↦ not_iff_not.2 ?_
      change rad (ω i) ∈ closedRelCap R_Sat hRS ((Homeomorph.unitSphereRadial E3 hRE).symm p₀)
          (Real.pi / 2) ∩
        closedRelCap R_Sat hRS ((Homeomorph.unitSphereRadial E3 hRE).symm p₁) (Real.pi / 2) ↔ _
      rw [hu₀_eq]
      simp only [A₀, u₁, closedRelCap_def, mem_inter_iff, mem_preimage, rad,
        Homeomorph.symm_apply_apply]
    · refine forall_congr' fun i ↦ not_iff_not.2 ?_
      change rad (ω i) ∈ closedRelCap R_Sat hRS ((Homeomorph.unitSphereRadial E3 hRE).symm p₁)
          (Real.pi / 2) ∩
        closedRelCap R_Sat hRS ((Homeomorph.unitSphereRadial E3 hRE).symm p₂) (Real.pi / 2) ↔ _
      rw [hu₂_eq]
      simp only [A₁, u₁, closedRelCap_def, mem_inter_iff, mem_preimage, rad,
        Homeomorph.symm_apply_apply]
  have hev_inter : E₀ ∩ E₁ = {ω | satelliteCount (A₀ ∪ A₁) ω = 0} := by
    ext ω
    simp only [mem_inter_iff, E₀, E₁, mem_ofPred_eq, satelliteCount_eq_zero_iff, mem_union,
      not_or, forall_and]
  have hinc : (satelliteBPP N_Sat).real (E₀ ∪ E₁) =
      (satelliteBPP N_Sat).real E₀ + (satelliteBPP N_Sat).real E₁ -
        (satelliteBPP N_Sat).real (E₀ ∩ E₁) := by
    have hadd := MeasureTheory.measure_union_add_inter (μ := satelliteBPP N_Sat) E₀ hE₁_meas
    have hto := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
    simp only [Measure.real_def]
    linarith
  have hdome_hops : domeAngle (p₀ : E3) (p₁ : E3) = domeAngle (p₁ : E3) (p₂ : E3) := by
    have h0 := hhop_arc_all ⟨0, by decide⟩
    have h1 := hhop_arc_all ⟨1, by decide⟩
    change 4 * Real.arcsin (dist (p₀ : E3) (p₁ : E3) / (2 * R_Earth)) = 2 * Real.pi / 3 at h0
    change 4 * Real.arcsin (dist (p₁ : E3) (p₂ : E3) / (2 * R_Earth)) = 2 * Real.pi / 3 at h1
    rw [domeAngle_ground_eq hRE p₀ p₁, domeAngle_ground_eq hRE p₁ p₂]
    linarith
  have hinv := singleRelayOutageProb_invariant_of_domeAngle_eq hRE hRS p₀ p₁ p₁ p₂ hdome_hops
    (Real.pi / 2) (Real.pi / 2) 1
  rw [singleRelayOutageProb_eq_void, singleRelayOutageProb_eq_void] at hinv
  rw [hu₀_eq, hu₂_eq, pow_one, pow_one] at hinv
  have hμ_eq : (TauCeti.Probability.uniformSphereMeasure E3).real A₁ =
      (TauCeti.Probability.uniformSphereMeasure E3).real A₀ := by
    change 1 - (TauCeti.Probability.uniformSphereMeasure E3).real A₀ =
      1 - (TauCeti.Probability.uniformSphereMeasure E3).real A₁ at hinv
    linarith
  set p := (TauCeti.Probability.uniformSphereMeasure E3).real A₀
  have hθ_Ioc : Real.pi / 2 ∈ Set.Ioc 0 (2 * Real.pi) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hpos := uniformSphereMeasure_capInter_pos hRE p₀ p₁ hθ_Ioc hθ_Ioc
    (by
      have h0 := hhop_arc_all ⟨0, by decide⟩
      change 4 * Real.arcsin (dist (p₀ : E3) (p₁ : E3) / (2 * R_Earth)) = 2 * Real.pi / 3 at h0
      rw [h0]; linarith [Real.pi_pos])
  dsimp only at hpos
  rw [hu₀_eq] at hpos
  have hp_pos : 0 < p := by
    have hsub : openSphericalCap (u₀ : E3) (Real.cos (Real.pi / 2 / 2)) ∩
        openSphericalCap (u₁ : E3) (Real.cos (Real.pi / 2 / 2)) ⊆ A₀ :=
      inter_subset_inter (openSphericalCap_subset_closedSphericalCap _ _)
        (openSphericalCap_subset_closedSphericalCap _ _)
    have hpos' : 0 < (TauCeti.Probability.uniformSphereMeasure E3).real _ :=
      ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    exact lt_of_lt_of_le hpos' (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
  have hμ_union : (TauCeti.Probability.uniformSphereMeasure E3).real (A₀ ∪ A₁) = 2 * p := by
    rw [Measure.real_def, measure_union hdisj hA₁_meas,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← Measure.real_def, ← Measure.real_def, hμ_eq]
    ring
  have h2p_le : 2 * p ≤ 1 := by
    rw [← hμ_union]
    have hle := ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (subset_univ (A₀ ∪ A₁)) :
        TauCeti.Probability.uniformSphereMeasure E3 (A₀ ∪ A₁) ≤
          TauCeti.Probability.uniformSphereMeasure E3 Set.univ)
    rwa [measure_univ, ENNReal.toReal_one] at hle
  have hhop_eq : singleRelayOutageProb R_Earth R_Sat hRE hRS p₀ p₁
      (Real.pi / 2) (Real.pi / 2) N_Sat = (1 - p) ^ N_Sat := by
    have h := singleRelayOutageProb_eq_void R_Earth R_Sat hRE hRS p₀ p₁
      (Real.pi / 2) (Real.pi / 2) N_Sat
    dsimp only at h
    rw [hu₀_eq] at h
    exact h
  rw [hev_union, hinc, hev_inter, satelliteBPP_void_prob N_Sat hA₀_meas,
    satelliteBPP_void_prob N_Sat hA₁_meas,
    satelliteBPP_void_prob N_Sat (hA₀_meas.union hA₁_meas),
    hμ_eq, hμ_union, hhop_eq]
  have hlt_base : 1 - 2 * p < (1 - p) ^ 2 := by nlinarith [sq_pos_of_pos hp_pos]
  have hpow_lt : (1 - 2 * p) ^ N_Sat < ((1 - p) ^ 2) ^ N_Sat :=
    pow_lt_pow_left₀ hlt_base (by linarith) (Nat.pos_iff_ne_zero.1 hN)
  have hsq : ((1 - p) ^ 2) ^ N_Sat = ((1 - p) ^ N_Sat) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  linarith

/-! ### Section 3: Conditional Contact Distance and Law of Cosines (Subsection IV-C) -/

/-- **Conditional Contact Distance (`d_c`, Subsection IV-C)**: minimum Euclidean distance from the
ground transmitter `pTx` to a satellite lying inside the receiver's reliable spherical cap
`closedRelCap R_Sat hRS uRx θm₂` (returning `⊤ : WithTop ℝ` when no satellite serves `uRx`). -/
def condContactDistance (R_Earth R_Sat : ℝ) (hRS : 0 < R_Sat)
    (pTx : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth)
    (uRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θm₂ : ℝ) {N_Sat : ℕ}
    (s : Fin N_Sat → sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat) : WithTop ℝ := by
  classical
  exact Finset.univ.inf fun i ↦
    if s i ∈ closedRelCap R_Sat hRS uRx θm₂ then
      (dist (pTx : EuclideanSpace ℝ (Fin 3)) (s i : EuclideanSpace ℝ (Fin 3)) : WithTop ℝ)
    else ⊤

/-- Definitional unfolding of `condContactDistance`. -/
theorem condContactDistance_def (R_Earth R_Sat : ℝ) (hRS : 0 < R_Sat)
    (pTx : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth)
    (uRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θm₂ : ℝ) {N_Sat : ℕ}
    (s : Fin N_Sat → sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat) :
    condContactDistance R_Earth R_Sat hRS pTx uRx θm₂ s =
      Finset.univ.inf fun i ↦
        @ite _ (s i ∈ closedRelCap R_Sat hRS uRx θm₂) (Classical.propDecidable _)
          (dist (pTx : EuclideanSpace ℝ (Fin 3)) (s i : EuclideanSpace ℝ (Fin 3)) : WithTop ℝ)
          ⊤ := by
  rfl

/-- **Law of Cosines (Eq. (9))**: for any ground point `pTx` on the sphere of radius `R_Earth` and
any satellite `s` on the sphere of radius `R_Sat` at dome angle `θ` from `pTx`,
`2 * R_Earth * R_Sat * cos θ = R_Earth ^ 2 + R_Sat ^ 2 - dist pTx s ^ 2`. -/
theorem law_of_cosines_ground_sat {R_Earth R_Sat : ℝ} (hRE : 0 < R_Earth)
    (pTx : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth)
    (s : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat) :
    2 * R_Earth * R_Sat *
      Real.cos (domeAngle (s : EuclideanSpace ℝ (Fin 3))
        (((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx :
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3))) =
      R_Earth ^ 2 + R_Sat ^ 2 -
        dist (pTx : EuclideanSpace ℝ (Fin 3)) (s : EuclideanSpace ℝ (Fin 3)) ^ 2 := by
  have hp : ‖(pTx : E3)‖ = R_Earth := mem_sphere_zero_iff_norm.1 pTx.2
  have hs : ‖(s : E3)‖ = R_Sat := mem_sphere_zero_iff_norm.1 s.2
  have hlaw := norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle
    (pTx : E3) (s : E3)
  rw [dist_eq_norm, sq ‖(pTx : E3) - (s : E3)‖, hlaw, domeAngle_unitSphereRadial_symm_right hRE,
    domeAngle_comm, domeAngle_def, hp, hs]
  ring

/-- Monotone equivalence between conditional contact distance sublevels `{d_c ≤ d_th}` and
conditional contact angle sublevels `{θ_c ≤ θ}` under Eq. (9). -/
theorem condContactDistance_le_iff_condContactAngle_le {R_Earth R_Sat : ℝ}
    (hRE : 0 < R_Earth) (hRS : 0 < R_Sat)
    (pTx : sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Earth)
    (uRx : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θm₂ : ℝ)
    {θ d_th : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (hd0 : 0 ≤ d_th)
    (hcos_eq : 2 * R_Earth * R_Sat * Real.cos θ = R_Earth ^ 2 + R_Sat ^ 2 - d_th ^ 2)
    {N_Sat : ℕ} (s : Fin N_Sat → sphere (0 : EuclideanSpace ℝ (Fin 3)) R_Sat) :
    condContactDistance R_Earth R_Sat hRS pTx uRx θm₂ s ≤ (d_th : WithTop ℝ) ↔
      condContactAngle R_Sat hRS
        ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin 3)) hRE).symm pTx)
        uRx θm₂ s ≤ (θ : WithTop ℝ) := by
  set uTx := (Homeomorph.unitSphereRadial E3 hRE).symm pTx
  have hdist_iff : ∀ i : Fin N_Sat,
      dist (pTx : E3) (s i : E3) ≤ d_th ↔ domeAngle (s i : E3) (uTx : E3) ≤ θ := by
    intro i
    have hlaw := law_of_cosines_ground_sat hRE pTx (s i)
    have h2R : 0 < 2 * R_Earth * R_Sat := by positivity
    have hcos_iff : dist (pTx : E3) (s i : E3) ≤ d_th ↔
        Real.cos θ ≤ Real.cos (domeAngle (s i : E3) (uTx : E3)) := by
      rw [← sq_le_sq₀ dist_nonneg hd0]
      constructor
      · intro hsq; nlinarith
      · intro hcle; nlinarith
    rw [hcos_iff, Real.strictAntiOn_cos.le_iff_ge ⟨hθ0, hθπ⟩
      ⟨domeAngle_nonneg _ _, domeAngle_le_pi _ _⟩]
  rw [condContactDistance_def, condContactAngle_def]
  have hfin : ∀ (S : Finset (Fin N_Sat)) (f : Fin N_Sat → WithTop ℝ) (t : ℝ),
      S.inf f ≤ (t : WithTop ℝ) ↔ ∃ i ∈ S, f i ≤ (t : WithTop ℝ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro f t; simp
    | insert a S ha ih =>
      intro f t
      rw [Finset.inf_insert, min_le_iff, ih]
      simp only [Finset.mem_insert, exists_eq_or_imp]
  rw [hfin, hfin]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  split_ifs with hmem
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe, hdist_iff i]
  · simp

/-! ### Section 4: Section V SpaceX / OneWeb Non-Vacuity Witness -/

/-- **Section V Non-Vacuity Witness**: for the SpaceX (`h = 550 km`, `R_Sat = 6921 km`) and
OneWeb (`h = 1200 km`, `R_Sat = 7571 km`) parameters with `R_Earth = 6371 km`, `d = 3000 km`,
`θm₁ = θm₂ = π / 4`, and `N_Sat = 3000`, the lens-overlap condition holds and the exact
conditional contact angle CDF at `θ = π / 8` lies strictly between `0` and `1`. -/
theorem spacex_condContactAngle_witness :
    (6921 : ℝ) = 6371 + 550 ∧
      (7571 : ℝ) = 6371 + 1200 ∧
      4 * Real.arcsin ((3000 : ℝ) / (2 * 6371)) < Real.pi / 4 + Real.pi / 4 ∧
      0 < exactCondContactAngleCDF 3000 6921 3000 6371 (Real.pi / 4) (Real.pi / 8) ∧
      exactCondContactAngleCDF 3000 6921 3000 6371 (Real.pi / 4) (Real.pi / 8) < 1 := by
  obtain ⟨pTx, pRx, hdist, hlt, _, _⟩ := spacex_systemModel_witness
  have hlt' : 4 * Real.arcsin ((3000 : ℝ) / (2 * 6371)) < Real.pi / 4 + Real.pi / 4 := by
    rwa [hdist] at hlt
  have hRE : (0 : ℝ) < 6371 := by norm_num
  have hRS : (0 : ℝ) < 6921 := by norm_num
  have hθ_mem : Real.pi / 4 ∈ Set.Ioc 0 (2 * Real.pi) :=
    ⟨by positivity, by linarith only [Real.pi_pos]⟩
  have hpos := uniformSphereMeasure_capInter_pos hRE pTx pRx hθ_mem hθ_mem hlt
  set uTx := (Homeomorph.unitSphereRadial E3 hRE).symm pTx
  set uRx := (Homeomorph.unitSphereRadial E3 hRE).symm pRx
  set c := domeAngle (uTx : E3) (uRx : E3)
  have hc_eq : c = 2 * Real.arcsin ((3000 : ℝ) / (2 * 6371)) := by
    change domeAngle (uTx : E3) (uRx : E3) = _
    rw [domeAngle_unitSphereRadial_symm_eq hRE hRE, domeAngle_ground_eq hRE pTx pRx, hdist]
  have hμ_eq := uniformSphereMeasure_real_capInter_eq_exact uTx uRx
    (by positivity : 0 ≤ Real.pi / 8) (by linarith only [Real.pi_pos])
    (by positivity : 0 < Real.pi / 8) (by linarith only [Real.pi_pos]) 6921 hRS
  dsimp only at hμ_eq
  set p := (TauCeti.Probability.uniformSphereMeasure E3).real
    (closedSphericalCap (uTx : E3) (Real.cos (Real.pi / 8)) ∩
      closedSphericalCap (uRx : E3) (Real.cos (Real.pi / 8)))
  have hp_pos : 0 < p := by
    have hop_sub : openSphericalCap (uTx : E3) (Real.cos (Real.pi / 4 / 2)) ∩
        openSphericalCap (uRx : E3) (Real.cos (Real.pi / 4 / 2)) ⊆
        closedSphericalCap (uTx : E3) (Real.cos (Real.pi / 8)) ∩
          closedSphericalCap (uRx : E3) (Real.cos (Real.pi / 8)) := by
      rw [show Real.pi / 4 / 2 = Real.pi / 8 by ring]
      exact inter_subset_inter
        (openSphericalCap_subset_closedSphericalCap _ _)
        (openSphericalCap_subset_closedSphericalCap _ _)
    have hpos' : 0 < (TauCeti.Probability.uniformSphereMeasure E3).real
        (openSphericalCap (uTx : E3) (Real.cos (Real.pi / 4 / 2)) ∩
          openSphericalCap (uRx : E3) (Real.cos (Real.pi / 4 / 2))) :=
      ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    exact lt_of_lt_of_le hpos' (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hop_sub))
  have hp_lt_one : p < 1 := by
    have hle : p ≤ (TauCeti.Probability.uniformSphereMeasure E3).real
        (closedSphericalCap (uTx : E3) (Real.cos (Real.pi / 8))) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_left)
    rw [uniformSphereMeasure_real_closedCap uTx
      ⟨by positivity, by linarith only [Real.pi_pos]⟩] at hle
    have hc_pos : 0 < Real.cos (Real.pi / 8) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
    linarith only [hle, hc_pos]
  generalize hN : (3000 : ℕ) = N
  have hN_ne : N ≠ 0 := by
    subst hN
    norm_num
  have hcdf_eq : exactCondContactAngleCDF N 6921 3000 6371 (Real.pi / 4) (Real.pi / 8) =
      1 - (1 - p) ^ N := by
    have hθm_half : (Real.pi / 4) / 2 = Real.pi / 8 := by ring
    rw [exactCondContactAngleCDF_def, hθm_half, ← hc_eq, ← hμ_eq]
  have hq_pos : 0 < (1 - p) ^ N := pow_pos (by linarith only [hp_lt_one]) N
  have hq_lt : (1 - p) ^ N < 1 :=
    pow_lt_one₀ (by linarith only [hp_lt_one]) (by linarith only [hp_pos]) hN_ne
  exact ⟨by norm_num, by norm_num, hlt',
    by rw [hcdf_eq]; exact sub_pos.2 hq_lt,
    by rw [hcdf_eq]; exact sub_lt_self 1 hq_pos⟩

end

end Papers.arxiv_2208_01757
