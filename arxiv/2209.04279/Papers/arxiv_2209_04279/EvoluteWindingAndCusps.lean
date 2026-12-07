module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Waters and Matthew Cherrie, "The normal map as a vector field", arXiv:2209.04279,
https://arxiv.org/abs/2209.04279 (Balkan Journal of Geometry and its Applications, 2022).
Original paper copyright (c) 2022 Thomas Waters and Matthew Cherrie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_04279.CurveWindingAndNormals
public import Papers.arxiv_2209_04279.FiniteCriticalPoints
public import Papers.arxiv_2209_04279.PlanarIndexAndMorse
public import Papers.arxiv_2209_04279.Preliminaries
public import Papers.arxiv_2209_04279.ProjectedVectorFields

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2209_04279.PoleIndices

/-!
# Section 3.5 & Section 3.6: Evolute Winding Index (Theorem 3), Cusp Relation, and Matrix Summary

Formalization of Sections 3.5–3.6 (Theorem 3, Equations (3) and (4), the
evolute derivative and cusp/vertex rotation relation, and the `4 × 4` matrix summary at lines
136–147) of *The normal map as a vector field* (`arXiv:2209.04279`):

* **Theorem 3 (`theorem_three_evolute_winding`, Equation (3)) & total normals
  (`total_normals_evolute_winding`, Equation (4))**: applies
  `starDegree_eq_sum_planarPoincareIndex` to the star-shaped singular curve `ρ = 1/κ(s)` on the
  northern hemisphere together with Theorem 1, Theorem 2 (`i_N = 1 + r^α`), and the northern
  Lemma 1 (`lemma_one_relCircleDegree_proj`) to prove `w^β_p = r^α - n_p` and
  `2 * w^β_p = 2 * r^α - N_p`.
* **Evolute derivative, vertex/cusp equivalence, and `4 × 4` matrix summary**: proves
  `β'(s) = (-κ'(s)/κ(s)²) • n(s)` (`deriv_planarEvolute_of_norm_deriv_eq_one`), vertex/cusp
  equivalence `β'(s) = 0 ↔ κ'(s) = 0` (`deriv_planarEvolute_eq_zero_iff`), and the `4 × 4` linear
  system expressing `(r^α, r^β, w^α_p, w^β_p)` in terms of `(i_N, ν, m_p, n_p)`
  (`section_three_matrix_identity`, lines 136–147, taking `2 * r^β = ν + 2 * r^α` from
  Waters [21] as an explicit hypothesis).
* **Reparametrization invariance & non-circle ellipse witness**: proves positive reparametrization
  invariance of `rotationIndex` (`rotationIndex_comp_of_pos`) and verifies `r^α = 1`, `i_N = 2`,
  `i_S = 0`, `n_0 = 2`, `N_0 = 4`, `m_0 = 0`, `w^α_0 = 1`, and `w^β_0 = -1` on an arc-length
  parametrized ellipse `(a cos t, b sin t)` (`0 < b < a`) centered at `0`.

## Main declarations

* `Papers.arxiv_2209_04279.theorem_three_evolute_winding`,
  `Papers.arxiv_2209_04279.total_normals_evolute_winding`.
* `Papers.arxiv_2209_04279.deriv_planarEvolute_of_norm_deriv_eq_one`,
  `Papers.arxiv_2209_04279.deriv_planarEvolute_eq_zero_iff`,
  `Papers.arxiv_2209_04279.section_three_matrix_identity`.
* `Papers.arxiv_2209_04279.rotationIndex_comp_of_pos`,
  `Papers.arxiv_2209_04279.ellipse_origin_winding_and_counts`.

## Source correspondence

* `normal_map_vector_field.tex` (`arXiv:2209.04279`, Section 3
  Theorem 3, Equations (3), (4), and lines 136–147).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex EuclideanGeometry Filter Metric Real Set Topology
open scoped ContDiff EuclideanSpace RealInnerProductSpace

namespace Papers.arxiv_2209_04279

/-! ### Section 3.5: Theorem 3 (`w^β_p = r^α - n_p`) and Total Normals (Equation (4)) -/

section TheoremThreeEvoluteWinding

private lemma shift_into_Ico_ev {L : ℝ} (hL : 0 < L) (s : ℝ) :
    ∃ k : ℤ, s - k * L ∈ Set.Ico (0 : ℝ) L := by
  refine ⟨⌊s / L⌋, ?_, ?_⟩
  · have h1 := (mul_le_mul_iff_left₀ hL).2 (Int.floor_le (s / L))
    rw [div_mul_cancel₀ _ hL.ne'] at h1
    linarith
  · have h1 := (mul_lt_mul_iff_left₀ hL).2 (Int.lt_floor_add_one (s / L))
    rw [add_mul, one_mul, div_mul_cancel₀ _ hL.ne'] at h1
    linarith

private lemma clm_fin2_apply_ev
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    A v = WithLp.toLp 2
      ![(A (WithLp.toLp 2 ![1, 0])) 0 * v 0 + (A (WithLp.toLp 2 ![0, 1])) 0 * v 1,
        (A (WithLp.toLp 2 ![1, 0])) 1 * v 0 + (A (WithLp.toLp 2 ![0, 1])) 1 * v 1] := by
  have hv : v = v 0 • WithLp.toLp 2 ![1, 0] + v 1 • WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  ext i; fin_cases i <;> simp [mul_comm]

private lemma clm_fin2_det_ev
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    A.det = (A (WithLp.toLp 2 ![1, 0])) 0 * (A (WithLp.toLp 2 ![0, 1])) 1 -
      (A (WithLp.toLp 2 ![0, 1])) 0 * (A (WithLp.toLp 2 ![1, 0])) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hrepr (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : b.repr v i = v i := by
    simp [b, EuclideanSpace.basisFun_repr]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hrepr, hb0, hb1]

private noncomputable def clEquivOfDetNeZeroEv
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hdet : A.det ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let a := (A (WithLp.toLp 2 ![1, 0])) 0
  let b₁ := (A (WithLp.toLp 2 ![0, 1])) 0
  let c := (A (WithLp.toLp 2 ![1, 0])) 1
  let d := (A (WithLp.toLp 2 ![0, 1])) 1
  let Δ := a * d - b₁ * c
  have hΔ : Δ ≠ 0 := by rwa [clm_fin2_det_ev] at hdet
  let invCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (((d / Δ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 -
        (b₁ / Δ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
          (WithLp.toLp 2 ![1, 0])) +
    (((-c / Δ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        (a / Δ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
          (WithLp.toLp 2 ![0, 1]))
  { toFun := A
    invFun := invCLM
    map_add' := A.map_add
    map_smul' := A.map_smul
    left_inv := fun v ↦ by
      rw [clm_fin2_apply_ev A v]
      ext i; fin_cases i <;>
        · simp [invCLM, a, b₁, c, d]
          field_simp [hΔ]
          ring
    right_inv := fun w ↦ by
      rw [clm_fin2_apply_ev A (invCLM w)]
      ext i; fin_cases i <;>
        · simp [invCLM, a, b₁, c, d]
          field_simp [hΔ]
          ring
    continuous_toFun := A.continuous
    continuous_invFun := invCLM.continuous }

private lemma circleDegree_eq_of_not_antipodal_ev (f g : C(Circle, Circle))
    (hne : ∀ z : Circle, (f z : ℂ) + (g z : ℂ) ≠ 0) :
    f.circleDegree = g.circleDegree := by
  let M (p : unitInterval × Circle) : ℂ :=
    (1 - (p.1 : ℝ)) • (f p.2 : ℂ) + (p.1 : ℝ) • (g p.2 : ℂ)
  have hM_ne (p : unitInterval × Circle) : M p ≠ 0 := by
    intro h0
    have h1 : (1 - (p.1 : ℝ)) • (f p.2 : ℂ) = -((p.1 : ℝ) • (g p.2 : ℂ)) :=
      eq_neg_of_add_eq_zero_left h0
    have hnorm := congrArg norm h1
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2), Circle.norm_coe, mul_one,
      norm_neg, norm_smul, Real.norm_of_nonneg p.1.2.1, Circle.norm_coe, mul_one] at hnorm
    have ht : (p.1 : ℝ) = 1 / 2 := by linarith
    have hsum : (f p.2 : ℂ) + (g p.2 : ℂ) = 0 := by
      have h2 : ((1 / 2 : ℝ)) • ((f p.2 : ℂ) + (g p.2 : ℂ)) = 0 := by
        calc
          ((1 / 2 : ℝ)) • ((f p.2 : ℂ) + (g p.2 : ℂ))
            = (1 - (p.1 : ℝ)) • (f p.2 : ℂ) + (p.1 : ℝ) • (g p.2 : ℂ) := by
              rw [ht, smul_add]; norm_num
          _ = 0 := h0
      exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
    exact hne p.2 hsum
  have hM_cont : Continuous M :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (f.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (g.continuous.comp continuous_snd)))
  let H : ContinuousMap (unitInterval × Circle) Circle :=
    normalizeCircleMap M hM_cont hM_ne
  refine ContinuousMap.circleDegree_eq_of_homotopic ⟨⟨H, fun z ↦ ?_, fun z ↦ ?_⟩⟩
  · apply Circle.ext
    change ((normalizeCircleMap M hM_cont hM_ne (0, z) : Circle) : ℂ) = (f z : ℂ)
    rw [coe_normalizeCircleMap_apply]
    simp [M]
  · apply Circle.ext
    change ((normalizeCircleMap M hM_cont hM_ne (1, z) : Circle) : ℂ) = (g z : ℂ)
    rw [coe_normalizeCircleMap_apply]
    simp [M]

theorem contDiff_planarSignedCurvature_of_norm_deriv_eq_one
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} (hα : ContDiff ℝ 3 α) (hunit : ∀ s, ‖deriv α s‖ = 1) :
    ContDiff ℝ 1 (planarSignedCurvature α) := by
  have heq : planarSignedCurvature α = fun s ↦
      (deriv α s) 0 * (deriv (deriv α) s) 1 - (deriv α s) 1 * (deriv (deriv α) s) 0 := by
    ext s
    rw [planarSignedCurvature_of_norm_deriv_eq_one (hunit s), planarCross_def]
  rw [heq]
  have hd1 : ContDiff ℝ 2 (deriv α) := (contDiff_succ_iff_deriv.mp hα).2.2
  have hd2 : ContDiff ℝ 1 (deriv (deriv α)) := (contDiff_succ_iff_deriv.mp hd1).2.2
  have hd1_0 : ContDiff ℝ 1 fun s ↦ (deriv α s) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp (hd1.of_le (by norm_num)))
  have hd1_1 : ContDiff ℝ 1 fun s ↦ (deriv α s) 1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp (hd1.of_le (by norm_num)))
  have hd2_0 : ContDiff ℝ 1 fun s ↦ (deriv (deriv α) s) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp hd2)
  have hd2_1 : ContDiff ℝ 1 fun s ↦ (deriv (deriv α) s) 1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp hd2)
  exact (hd1_0.mul hd2_1).sub (hd1_1.mul hd2_0)

theorem periodic_planarSignedCurvature {L : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hα : ContDiff ℝ 2 α) (hper : Function.Periodic α L) :
    Function.Periodic (planarSignedCurvature α) L := by
  intro s
  have hd1 : Function.Periodic (deriv α) L :=
    periodic_deriv (hα.differentiable (by norm_num)) hper
  have hd2 : Function.Periodic (deriv (deriv α)) L :=
    periodic_deriv ((contDiff_deriv_of_contDiff_two hα).differentiable one_ne_zero) hd1
  simp [planarSignedCurvature_def, hd1 s, hd2 s]

theorem periodic_planarEvolute {L : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hα : ContDiff ℝ 2 α) (hper : Function.Periodic α L) :
    Function.Periodic (planarEvolute α) L := fun s ↦ by
  simp [planarEvolute_def, hper s, periodic_planarSignedCurvature hα hper s,
    periodic_planarUnitNormal (hα.of_le (by norm_num)) hper s]

theorem continuous_planarEvolute_of_norm_deriv_eq_one {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hα : ContDiff ℝ 3 α) (hunit : ∀ s, ‖deriv α s‖ = 1)
    (hκ : ∀ s, planarSignedCurvature α s ≠ 0) :
    Continuous (planarEvolute α) := by
  have hα1 : ContDiff ℝ 1 α := hα.of_le (by norm_num)
  have hreg : ∀ s, deriv α s ≠ 0 :=
    fun s ↦ norm_ne_zero_iff.1 (by rw [hunit s]; exact one_ne_zero)
  have hκ_cd := contDiff_planarSignedCurvature_of_norm_deriv_eq_one hα hunit
  have hfun : planarEvolute α =
      fun s ↦ α s + (planarSignedCurvature α s)⁻¹ • planarUnitNormal α s :=
    funext (planarEvolute_def α)
  rw [hfun]
  exact hα.continuous.add
    ((hκ_cd.continuous.inv₀ hκ).smul (continuous_planarUnitNormal hα1 hreg))

/-- For a closed, unit-speed, `C³`, `L`-periodic (`0 < L`) plane curve `α` with positive
curvature (`0 < κ(s)`) whose evolute `β = planarEvolute α` avoids `p`,
`w^β_p = r^α - n_p`, where `n_p = (normalCentreSet L α p).ncard` is the number of normal segments
through `p`. -/
theorem theorem_three_evolute_winding {L : ℝ} (hL : 0 < L)
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} (hα : ContDiff ℝ 3 α) (hper : Function.Periodic α L)
    (hunit : ∀ s, ‖deriv α s‖ = 1)
    (hκ : ∀ s, 0 < planarSignedCurvature α s)
    {p : EuclideanSpace ℝ (Fin 2)} (hp_ev : ∀ s, planarEvolute α s ≠ p) :
    let hα2 := hα.of_le (by norm_num)
    let hα1 := hα.of_le (by norm_num)
    let hreg := fun s ↦ norm_ne_zero_iff.1 (by rw [hunit s]; exact one_ne_zero)
    let hβ_cont := continuous_planarEvolute_of_norm_deriv_eq_one hα hunit fun s ↦ (hκ s).ne'
    windingIndex hL (planarEvolute α) hβ_cont (periodic_planarEvolute hα2 hper) p hp_ev =
      rotationIndex hL α hα1 hper hreg - ((normalCentreSet L α p).ncard : ℤ) := by
  intro hα2 hα1 hreg hβ_cont
  have hκ_cd : ContDiff ℝ 1 (planarSignedCurvature α) :=
    contDiff_planarSignedCurvature_of_norm_deriv_eq_one hα hunit
  have hκ_per : Function.Periodic (planarSignedCurvature α) L :=
    periodic_planarSignedCurvature hα2 hper
  let ρβ : ℝ → ℝ := fun s ↦ (planarSignedCurvature α s)⁻¹
  have hρβ_pos : ∀ s, 0 < ρβ s := fun s ↦ inv_pos.2 (hκ s)
  have hρβ_cont : Continuous ρβ := hκ_cd.continuous.inv₀ fun s ↦ (hκ s).ne'
  have hρβ_per : Function.Periodic ρβ L := fun s ↦ by simp [ρβ, hκ_per s]
  let ρβC : C(Circle, ℝ) := periodicToCircle hL ρβ hρβ_cont hρβ_per
  let rStar : Circle → ℝ := fun z ↦ (Real.sqrt (1 + (ρβC z) ^ 2))⁻¹
  have hrStar_cont : Continuous rStar :=
    (Real.continuous_sqrt.comp (continuous_const.add (ρβC.continuous.pow 2))).inv₀
      fun z ↦ (Real.sqrt_pos.2 (by dsimp; have := sq_nonneg (ρβC z); linarith)).ne'
  have hrStar_pos : ∀ z, 0 < rStar z :=
    fun z ↦ inv_pos.2 (Real.sqrt_pos.2 (by have := sq_nonneg (ρβC z); linarith))
  have hrStar_lt : ∀ z, rStar z < 1 := fun z ↦ by
    dsimp [rStar]
    rw [inv_lt_one_iff₀]
    right
    rw [Real.lt_sqrt (by norm_num), one_pow]
    obtain ⟨s, rfl⟩ := circleParam_surjective hL z
    have hρs : ρβC (circleParam L s) = ρβ s := periodicToCircle_circleParam hL _ _ _ s
    rw [hρs]
    linarith [sq_pos_of_pos (hρβ_pos s)]
  obtain ⟨hidx_c, hidx_s, hfin_crit, hsc_eq, _, _⟩ :=
    theorem_one_finite_critical_points hL hα2 hper hunit hκ hp_ev
  let gN : ℂ → ℂ := fun z ↦ euclideanFin2EquivComplex
    (northProjectedField hL α hα1 hper hreg p (euclideanFin2EquivComplex.symm z))
  have hgN_cont : Continuous gN :=
    euclideanFin2EquivComplex.continuous.comp
      ((continuous_northProjectedField hL α hα1 hper hreg p).comp
        euclideanFin2EquivComplex.symm.continuous)
  have hgN_zero : gN 0 = 0 := by simp [gN, northProjectedField_zero]
  let Ssad : Finset (EuclideanSpace ℝ (Fin 2)) :=
    hfin_crit.toFinset.filter fun q ↦ (planarSignedCurvature α (q 0))⁻¹ < q 1
  have hSsad_coe : (Ssad : Set (EuclideanSpace ℝ (Fin 2))) = normalSaddleSet L α p := by
    ext q; simp [Ssad, normalSaddleSet_def, hfin_crit.mem_toFinset]
  let φN : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun q ↦ euclideanFin2EquivComplex (cylinderToPlane L q)
  have hφN_inj : Set.InjOn φN Ssad := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe] at hq₁ hq₂
    rw [← Finset.mem_coe, hSsad_coe] at hq₁ hq₂
    have hq₁_pos : 0 < q₁ 1 := lt_trans (hρβ_pos (q₁ 0)) hq₁.2
    have hq₂_pos : 0 < q₂ 1 := lt_trans (hρβ_pos (q₂ 0)) hq₂.2
    have hcyl : cylinderToPlane L q₁ = cylinderToPlane L q₂ :=
      euclideanFin2EquivComplex.injective heq
    have hnorm_eq : ‖cylinderToPlane L q₁‖ = ‖cylinderToPlane L q₂‖ := by rw [hcyl]
    rw [norm_cylinderToPlane, norm_cylinderToPlane] at hnorm_eq
    have hsq_eq : 1 + (q₁ 1) ^ 2 = 1 + (q₂ 1) ^ 2 := by
      have hinv := inv_injective hnorm_eq
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hinv
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have hq1_eq : q₁ 1 = q₂ 1 := by nlinarith
    have hcos_eq : Real.cos (2 * π * q₁ 0 / L) = Real.cos (2 * π * q₂ 0 / L) := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcyl
      simp only [cylinderToPlane_def, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
        hq1_eq] at h0
      exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne') h0
    have hsin_eq : Real.sin (2 * π * q₁ 0 / L) = Real.sin (2 * π * q₂ 0 / L) := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcyl
      simp only [cylinderToPlane_def, PiLp.smul_apply, Matrix.cons_val_one, smul_eq_mul,
        hq1_eq] at h1
      exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne') h1
    have hcp_eq : circleParam L (q₁ 0) = circleParam L (q₂ 0) := by
      apply Circle.ext
      rw [circleParam_def, circleParam_def, Circle.coe_exp, Circle.coe_exp,
        Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      apply Complex.ext <;>
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin, hcos_eq, hsin_eq]
    have hs_eq : q₁ 0 = q₂ 0 :=
      circleParam_injOn_Ico hL hq₁.1.1 hq₂.1.1 hcp_eq
    ext i; fin_cases i
    · exact hs_eq
    · exact hq1_eq
  let Z : Finset ℂ := insert 0 (Ssad.image φN)
  have hzero_not_mem : (0 : ℂ) ∉ Ssad.image φN := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro q _ h0
    have hnorm := congrArg norm h0
    simp only [φN, euclideanFin2EquivComplex.norm_map, norm_zero] at hnorm
    exact (norm_cylinderToPlane_pos L q).ne' hnorm
  have hZ_mem : ∀ z ∈ Z, gN z = 0 ∧
      (z = 0 ∨ ∀ hz : z ≠ 0, ‖z‖ < rStar (unitCircleOfNeZero z hz)) := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz_im
    · exact ⟨hgN_zero, Or.inl rfl⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz_im
      rw [← Finset.mem_coe, hSsad_coe] at hq
      have hq1_pos : 0 < q 1 := lt_trans (hρβ_pos (q 0)) hq.2
      refine ⟨?_, Or.inr fun hz0 ↦ ?_⟩
      · have hV0 : northProjectedField hL α hα1 hper hreg p (cylinderToPlane L q) = 0 := by
          rw [northProjectedField_cylinderToPlane hL α hα1 hper hreg p hq1_pos, hq.1.2, map_zero,
            smul_zero]
        simpa [gN, φN] using congrArg euclideanFin2EquivComplex hV0
      · have hdir : unitCircleOfNeZero (φN q) hz0 = circleParam L (q 0) := by
          apply Circle.ext
          rw [coe_unitCircleOfNeZero]
          have hnorm : ‖φN q‖ = (Real.sqrt (1 + (q 1) ^ 2))⁻¹ := by
            simp [φN, norm_cylinderToPlane]
          rw [hnorm]
          have hsr_pos : 0 < Real.sqrt (1 + (q 1) ^ 2) := Real.sqrt_pos.2 (by positivity)
          have hexp : (circleParam L (q 0) : ℂ) =
              Real.cos (2 * π * q 0 / L) + Real.sin (2 * π * q 0 / L) * Complex.I := by
            rw [circleParam_def, Circle.coe_exp, Complex.exp_ofReal_mul_I]
          rw [hexp]
          apply Complex.ext <;>
            · simp [φN, cylinderToPlane_def, -Complex.ofReal_cos, -Complex.ofReal_sin]
              field_simp [hsr_pos.ne']
        rw [hdir]
        have hrStar_s : rStar (circleParam L (q 0)) =
            (Real.sqrt (1 + (ρβ (q 0)) ^ 2))⁻¹ := by
          simp [rStar, ρβC, periodicToCircle_circleParam]
        simp only [φN, euclideanFin2EquivComplex.norm_map, norm_cylinderToPlane, hrStar_s]
        rw [inv_lt_inv₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity)),
          Real.sqrt_lt_sqrt_iff (by positivity)]
        have hlt : ρβ (q 0) < q 1 := hq.2
        have hpos_ρ := hρβ_pos (q 0)
        nlinarith
  have hZ_complete : ∀ z : ℂ, gN z = 0 →
      (z = 0 ∨ ∃ hz : z ≠ 0, ‖z‖ ≤ rStar (unitCircleOfNeZero z hz)) → z ∈ Z := by
    intro z hgz hdom
    rcases hdom with rfl | ⟨hz0, hzr⟩
    · exact Finset.mem_insert.2 (Or.inl rfl)
    · apply Finset.mem_insert.2 ∘ Or.inr
      let w : EuclideanSpace ℝ (Fin 2) := euclideanFin2EquivComplex.symm z
      have hw_ne : w ≠ 0 :=
        fun h ↦ hz0 (by simpa [w] using congrArg euclideanFin2EquivComplex h)
      have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
      obtain ⟨s, hs⟩ := circleParam_surjective hL (unitCircleOfNeZero z hz0)
      obtain ⟨kInt, hs₀_mem⟩ := shift_into_Ico_ev hL s
      let s₀ : ℝ := s - kInt * L
      have hs₀_cp : circleParam L s₀ = circleParam L s := by
        have hper_cp : Function.Periodic (circleParam L) L := circleParam_add_period hL
        have h1 : circleParam L (s₀ + kInt * L) = circleParam L s₀ := hper_cp.int_mul kInt s₀
        have heq : s₀ + kInt * L = s := by dsimp [s₀]; ring
        rw [heq] at h1
        exact h1.symm
      have hdir_s₀ : unitCircleOfNeZero z hz0 = circleParam L s₀ := hs.symm.trans hs₀_cp.symm
      rw [hdir_s₀] at hzr
      have hrStar_s₀ : rStar (circleParam L s₀) = (Real.sqrt (1 + (ρβ s₀) ^ 2))⁻¹ := by
        simp [rStar, ρβC, periodicToCircle_circleParam]
      have hw_norm_le : ‖w‖ ≤ (Real.sqrt (1 + (ρβ s₀) ^ 2))⁻¹ := by
        have : ‖w‖ = ‖z‖ := by simp [w]
        rwa [this, ← hrStar_s₀]
      have hw_norm_lt : ‖w‖ < 1 := lt_of_le_of_lt hw_norm_le (by
        rw [← hrStar_s₀]; exact hrStar_lt _)
      let ρw : ℝ := Real.sqrt (1 - ‖w‖ ^ 2) / ‖w‖
      have hρw_ge : ρβ s₀ ≤ ρw := by
        have hsr_w : Real.sqrt (1 + ρw ^ 2) = ‖w‖⁻¹ := by
          rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (inv_nonneg.2 hw_norm_pos.le),
            Real.sq_sqrt (by positivity), inv_pow]
          dsimp [ρw]
          rw [div_pow, Real.sq_sqrt (by nlinarith [hw_norm_lt])]
          field_simp [hw_norm_pos.ne']
          ring
        have h1 : Real.sqrt (1 + (ρβ s₀) ^ 2) ≤ ‖w‖⁻¹ := by
          have hinv : (Real.sqrt (1 + (ρβ s₀) ^ 2))⁻¹⁻¹ ≤ ‖w‖⁻¹ :=
            inv_anti₀ hw_norm_pos hw_norm_le
          rwa [inv_inv] at hinv
        rw [← hsr_w, Real.sqrt_le_sqrt_iff (by positivity)] at h1
        have hpos_ρ := hρβ_pos s₀
        have hρw_pos : 0 < ρw :=
          div_pos (Real.sqrt_pos.2 (by nlinarith [hw_norm_lt])) hw_norm_pos
        nlinarith
      have hρw_pos : 0 < ρw := lt_of_lt_of_le (hρβ_pos s₀) hρw_ge
      let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s₀, ρw]
      have hw_eq : w = cylinderToPlane L q := by
        have hsr_w : Real.sqrt (1 + ρw ^ 2) = ‖w‖⁻¹ := by
          rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (inv_nonneg.2 hw_norm_pos.le),
            Real.sq_sqrt (by positivity), inv_pow]
          dsimp [ρw]
          rw [div_pow, Real.sq_sqrt (by nlinarith [hw_norm_lt])]
          field_simp [hw_norm_pos.ne']
          ring
        ext i
        have hz_eq := congrArg (fun u : Circle ↦ (u : ℂ)) hdir_s₀
        rw [coe_unitCircleOfNeZero] at hz_eq
        fin_cases i
        · have hre := congrArg Complex.re hz_eq
          simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, circleParam_def, Circle.coe_exp, Complex.exp_ofReal_mul_I,
            Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, mul_one] at hre
          simp only [cylinderToPlane_def, q, Fin.zero_eta, Matrix.cons_val_zero,
            Matrix.cons_val_one, hsr_w, inv_inv, PiLp.smul_apply, smul_eq_mul]
          have hw0 : z.re = w 0 := rfl
          rw [← hw0]
          have : ‖z‖ = ‖w‖ := by simp [w]
          rw [this] at hre
          field_simp [hw_norm_pos.ne'] at hre ⊢
          linarith
        · have him := congrArg Complex.im hz_eq
          simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, circleParam_def, Circle.coe_exp, Complex.exp_ofReal_mul_I,
            Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one] at him
          simp only [cylinderToPlane_def, q, Fin.mk_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, hsr_w, inv_inv, PiLp.smul_apply, smul_eq_mul]
          have hw1 : z.im = w 1 := rfl
          rw [← hw1]
          have : ‖z‖ = ‖w‖ := by simp [w]
          rw [this] at him
          field_simp [hw_norm_pos.ne'] at him ⊢
          linarith
      have hV0 : northProjectedField hL α hα1 hper hreg p w = 0 :=
        euclideanFin2EquivComplex.injective (by simpa [gN, w] using hgz)
      rw [hw_eq, northProjectedField_cylinderToPlane hL α hα1 hper hreg p hρw_pos,
        smul_eq_zero] at hV0
      have hF0 : planarNormalMap α p q = 0 := by
        rcases hV0 with hnorm0 | hlin0
        · exact absurd hnorm0 (norm_cylinderToPlane_pos L _).ne'
        · have hdet_ne := (det_cylinderToPlaneFDeriv_pos (q := q) hL hρw_pos).ne'
          let e := clEquivOfDetNeZeroEv (cylinderToPlaneFDeriv L q) hdet_ne
          have := congrArg e.symm hlin0
          change e.symm (e (planarNormalMap α p q)) = e.symm 0 at this
          rwa [e.symm_apply_apply, map_zero] at this
      have hρw_ne : ρw ≠ ρβ s₀ := by
        intro heq
        have hq_eq : q = WithLp.toLp 2 ![s₀, (planarSignedCurvature α s₀)⁻¹] := by
          ext i; fin_cases i
          · rfl
          · exact heq
        rw [hq_eq, planarNormalMap_eq_planarEvolute_sub] at hF0
        exact hp_ev s₀ (sub_eq_zero.1 hF0)
      have hρw_gt : ρβ s₀ < ρw := lt_of_le_of_ne hρw_ge hρw_ne.symm
      refine Finset.mem_image.2 ⟨q, ?_, ?_⟩
      · rw [← Finset.mem_coe, hSsad_coe]
        exact ⟨⟨hs₀_mem, hF0⟩, hρw_gt⟩
      · exact euclideanFin2EquivComplex.symm.injective (by simpa [φN, w] using hw_eq.symm)
  have hgrStar_ne : ∀ z : Circle, gN (rStar z • (z : ℂ)) ≠ 0 := by
    intro z h0
    have hmem := hZ_complete (rStar z • (z : ℂ)) h0 (Or.inr ⟨
      smul_ne_zero (hrStar_pos z).ne' (Circle.coe_ne_zero z), by
      have hdir : unitCircleOfNeZero (rStar z • (z : ℂ))
          (smul_ne_zero (hrStar_pos z).ne' (Circle.coe_ne_zero z)) = z := by
        apply Circle.ext
        rw [coe_unitCircleOfNeZero, norm_smul, Real.norm_of_nonneg (hrStar_pos z).le,
          Circle.norm_coe, mul_one, Complex.real_smul, Complex.real_smul]
        push_cast
        field_simp [(hrStar_pos z).ne']
      rw [hdir, norm_smul, Real.norm_of_nonneg (hrStar_pos z).le, Circle.norm_coe, mul_one]⟩)
    rcases (hZ_mem (rStar z • (z : ℂ)) hmem).2 with heq0 | hlt_fn
    · exact smul_ne_zero (hrStar_pos z).ne' (Circle.coe_ne_zero z) heq0
    · have hne := smul_ne_zero (hrStar_pos z).ne' (Circle.coe_ne_zero z)
      have hlt := hlt_fn hne
      have hdir : unitCircleOfNeZero (rStar z • (z : ℂ)) hne = z := by
        apply Circle.ext
        rw [coe_unitCircleOfNeZero, norm_smul, Real.norm_of_nonneg (hrStar_pos z).le,
          Circle.norm_coe, mul_one, Complex.real_smul, Complex.real_smul]
        push_cast
        field_simp [(hrStar_pos z).ne']
      rw [hdir, norm_smul, Real.norm_of_nonneg (hrStar_pos z).le, Circle.norm_coe, mul_one] at hlt
      exact lt_irrefl (rStar z) hlt
  let u' : C(Circle, Circle) :=
    normalizeCircleMap (fun z : Circle ↦ gN (rStar z • (z : ℂ)))
      (hgN_cont.comp (hrStar_cont.smul
        (continuous_subtype_val : Continuous fun z : Circle ↦ (z : ℂ))))
      hgrStar_ne
  have hstar := starDegree_eq_sum_planarPoincareIndex hgN_cont rStar hrStar_cont hrStar_pos
    hZ_mem hZ_complete u' (fun w ↦ by simp [u', coe_normalizeCircleMap_apply])
  rw [Finset.sum_insert hzero_not_mem, Finset.sum_image hφN_inj] at hstar
  have hiN_zero : planarPoincareIndex gN hgN_cont 0 = 1 + rotationIndex hL α hα1 hper hreg := by
    have h1 := (theorem_two_pole_indices hL α hα1 hper hreg p).1
    simpa [planarPoincareIndexR2_def, gN] using h1
  have hSsad_sum :
      ∑ q ∈ Ssad, planarPoincareIndex gN hgN_cont (φN q) =
        -((normalCentreSet L α p).ncard : ℤ) := by
    have hidx_q : ∀ q ∈ Ssad, planarPoincareIndex gN hgN_cont (φN q) = -1 := by
      intro q hq
      rw [← Finset.mem_coe, hSsad_coe] at hq
      have hq1_pos : 0 < q 1 := lt_trans (hρβ_pos (q 0)) hq.2
      have hdet_q : (planarNormalMapFDeriv α q).det ≠ 0 := by
        rw [det_planarNormalMapFDeriv_of_norm_deriv_eq_one (hunit (q 0))]
        have hmul : 1 < q 1 * planarSignedCurvature α (q 0) :=
          (inv_lt_iff_one_lt_mul₀ (hκ (q 0))).1 hq.2
        linarith
      have h1 := planarPoincareIndexR2_northProjectedField_of_crit hL α hα2 hper hreg p q
        hq1_pos hq.1.2 hdet_q
      have h2 := hidx_s q hq
      simpa [planarPoincareIndexR2_def, gN, φN] using h1.trans h2
    rw [Finset.sum_congr rfl hidx_q, Finset.sum_const, ← Set.ncard_coe_finset, hSsad_coe, hsc_eq]
    simp
  rw [hiN_zero, hSsad_sum] at hstar
  let γβ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![s, ρβ s]
  have hγβ_cont : Continuous γβ := by
    have heq : γβ = fun s ↦
        s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          ρβ s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext s i; fin_cases i <;> simp [γβ, EuclideanSpace.basisFun_apply]
    rw [heq]
    exact (continuous_id.smul continuous_const).add (hρβ_cont.smul continuous_const)
  have hγβ_per : ∀ s, γβ (s + L) = WithLp.toLp 2 ![γβ s 0 + L, γβ s 1] := fun s ↦ by
    ext i; fin_cases i <;> simp [γβ, hρβ_per s]
  have hγβ_pos : ∀ s, 0 < γβ s 1 := fun s ↦ hρβ_pos s
  let βC := periodicToCircle hL (planarEvolute α) hβ_cont (periodic_planarEvolute hα2 hper)
  let uβ : C(Circle, Circle) :=
    normalizePlanarCircleMap (fun z : Circle ↦ βC z - p)
      (βC.continuous.sub continuous_const) fun z h0 ↦ by
        obtain ⟨s, rfl⟩ := circleParam_surjective hL z
        rw [periodicToCircle_circleParam] at h0
        exact hp_ev s (sub_eq_zero.1 h0)
  have huβ_deg : uβ.circleDegree =
      windingIndex hL (planarEvolute α) hβ_cont (periodic_planarEvolute hα2 hper) p hp_ev := by
    rw [windingIndex_eq_circleDegree_normalize hL (planarEvolute α) hβ_cont
      (periodic_planarEvolute hα2 hper) p hp_ev]
  let h' : C(Circle, Circle) :=
    ContinuousMap.const Circle (unitCircleOfNeZero Complex.I Complex.I_ne_zero) *
      ContinuousMap.id Circle
  let k : C(Circle, Circle) := ⟨fun _ ↦ 1, continuous_const⟩
  have hu'_eq_rel : u'.circleDegree = relCircleDegree u' k := by
    rw [relCircleDegree_def]
    congr 1
    ext z
    simp [k]
  have hh'k : relCircleDegree h' k = 1 := by
    rw [relCircleDegree_def]
    have hmul : h' / k = h' := by
      ext z
      simp [k]
    rw [hmul, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const,
      ContinuousMap.circleDegree_id, zero_add]
  have hlem1 := lemma_one_relCircleDegree_proj hL hL γβ hγβ_cont hγβ_per hγβ_pos uβ k u' h'
    (fun s ↦ by
      have hrStar_s : rStar (circleParam L s) = (Real.sqrt (1 + (ρβ s) ^ 2))⁻¹ := by
        simp [rStar, ρβC, periodicToCircle_circleParam]
      have hcyl_eq : euclideanFin2EquivComplex.symm
          (rStar (circleParam L s) • (circleParam L s : ℂ)) =
          cylinderToPlane L (γβ s) := by
        have hexp : (circleParam L s : ℂ) =
            Real.cos (2 * π * s / L) + Real.sin (2 * π * s / L) * Complex.I := by
          rw [circleParam_def, Circle.coe_exp, Complex.exp_ofReal_mul_I]
        rw [hrStar_s, hexp]
        ext i; fin_cases i <;>
          simp [cylinderToPlane_def, γβ, -Complex.ofReal_cos, -Complex.ofReal_sin]
      have hF_γ : planarNormalMap α p (γβ s) = planarEvolute α s - p := by
        simpa [γβ, ρβ] using planarNormalMap_eq_planarEvolute_sub α p s
      have hu_arg : euclideanFin2EquivComplex.symm (uβ (circleParam L s) : ℂ) =
          (‖planarNormalMap α p (γβ s)‖⁻¹ : ℝ) • planarNormalMap α p (γβ s) := by
        ext i
        rw [coe_normalizePlanarCircleMap_apply, periodicToCircle_circleParam, hF_γ]
        fin_cases i <;> simp
      have hV_eq : gN (rStar (circleParam L s) • (circleParam L s : ℂ)) =
          rStar (circleParam L s) * euclideanFin2EquivComplex
            (cylinderToPlaneFDeriv L (γβ s) (planarNormalMap α p (γβ s))) := by
        dsimp only [gN]
        rw [hcyl_eq, northProjectedField_cylinderToPlane hL α hα1 hper hreg p (hρβ_pos s),
          norm_cylinderToPlane, map_smul, Complex.real_smul]
        dsimp only [γβ]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← hrStar_s]
      have hA_eq : cylinderToPlaneFDeriv L (γβ s)
          (euclideanFin2EquivComplex.symm (uβ (circleParam L s) : ℂ)) =
          (‖planarNormalMap α p (γβ s)‖⁻¹ : ℝ) •
            cylinderToPlaneFDeriv L (γβ s) (planarNormalMap α p (γβ s)) := by
        rw [hu_arg, map_smul]
      have hn1 : ‖planarNormalMap α p (γβ s)‖ ≠ 0 := by
        rw [hF_γ]
        exact norm_ne_zero_iff.2 (sub_ne_zero.2 (hp_ev s))
      have hn2 : ‖(cylinderToPlaneFDeriv L (γβ s)) (planarNormalMap α p (γβ s))‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        intro h0
        have hdet_ne := (det_cylinderToPlaneFDeriv_pos (q := γβ s) hL (hρβ_pos s)).ne'
        let e := clEquivOfDetNeZeroEv (cylinderToPlaneFDeriv L (γβ s)) hdet_ne
        have hF0 : planarNormalMap α p (γβ s) = 0 := by
          have := congrArg e.symm h0
          change e.symm (e (planarNormalMap α p (γβ s))) = e.symm 0 at this
          rwa [e.symm_apply_apply, map_zero] at this
        rw [hF0, norm_zero] at hn1; exact hn1 rfl
      rw [coe_normalizeCircleMap_apply, hV_eq, hA_eq, map_smul, norm_smul, norm_mul,
        Complex.norm_real, euclideanFin2EquivComplex.norm_map,
        Real.norm_of_nonneg (hrStar_pos (circleParam L s)).le,
        Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg (planarNormalMap α p (γβ s)))),
        mul_inv, mul_inv, Complex.real_smul, Complex.real_smul, Complex.real_smul,
        ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 2
      field_simp [(hrStar_pos _).ne', hn1, hn2])
    (fun s ↦ by
      have hk_arg : euclideanFin2EquivComplex.symm (k (circleParam L s) : ℂ) =
          EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
        ext i; fin_cases i <;> simp [k, EuclideanSpace.basisFun_apply]
      have hrStar_s : rStar (circleParam L s) = (Real.sqrt (1 + (ρβ s) ^ 2))⁻¹ := by
        simp [rStar, ρβC, periodicToCircle_circleParam]
      have hAe0 : cylinderToPlaneFDeriv L (γβ s) (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
          ((2 * π / L) * rStar (circleParam L s)) •
            WithLp.toLp 2 ![-Real.sin (2 * π * s / L), Real.cos (2 * π * s / L)] := by
        ext i; fin_cases i <;>
          simp [cylinderToPlaneFDeriv_apply, γβ, hrStar_s, EuclideanSpace.basisFun_apply]
      have hc_pos : 0 < (2 * π / L) * rStar (circleParam L s) :=
        mul_pos (div_pos Real.two_pi_pos hL) (hrStar_pos _)
      have hvec_norm : ‖(WithLp.toLp 2 ![-Real.sin (2 * π * s / L), Real.cos (2 * π * s / L)] :
          EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
          sq_abs]
        linear_combination Real.sin_sq_add_cos_sq (2 * π * s / L)
      rw [hk_arg, hAe0, norm_smul, Real.norm_of_nonneg hc_pos.le, hvec_norm, mul_one,
        map_smul, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one, one_mul]
      simp only [h', ContinuousMap.mul_apply, ContinuousMap.const_apply, ContinuousMap.coe_id,
        id_eq, Circle.coe_mul, coe_unitCircleOfNeZero, norm_I, inv_one, one_smul,
        circleParam_def, Circle.coe_exp, Complex.exp_ofReal_mul_I]
      apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin])
  have huβk : relCircleDegree uβ k = uβ.circleDegree := by
    rw [relCircleDegree_def]
    congr 1
    ext z
    simp [k]
  rw [hu'_eq_rel, lemma_one_relCircleDegree_add u' k h', hlem1, huβk, huβ_deg, hh'k] at hstar
  linarith

/-- Total-normals evolute winding formula:
`2 * w^β_p = 2 * r^α - N_p`, where `N_p = (normalCritSet L α p).ncard` is the total number of
normals to `α` passing through `p`. -/
theorem total_normals_evolute_winding {L : ℝ} (hL : 0 < L)
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} (hα : ContDiff ℝ 3 α) (hper : Function.Periodic α L)
    (hunit : ∀ s, ‖deriv α s‖ = 1)
    (hκ : ∀ s, 0 < planarSignedCurvature α s)
    {p : EuclideanSpace ℝ (Fin 2)} (hp_curve : ∀ s, α s ≠ p) (hp_ev : ∀ s, planarEvolute α s ≠ p) :
    let hα2 := hα.of_le (by norm_num)
    let hα1 := hα.of_le (by norm_num)
    let hreg := fun s ↦ norm_ne_zero_iff.1 (by rw [hunit s]; exact one_ne_zero)
    let hβ_cont := continuous_planarEvolute_of_norm_deriv_eq_one hα hunit fun s ↦ (hκ s).ne'
    2 * windingIndex hL (planarEvolute α) hβ_cont (periodic_planarEvolute hα2 hper) p hp_ev =
      2 * rotationIndex hL α hα1 hper hreg - ((normalCritSet L α p).ncard : ℤ) := by
  intro hα2 hα1 hreg hβ_cont
  have h3 := theorem_three_evolute_winding hL hα hper hunit hκ hp_ev
  obtain ⟨htwo, _, _⟩ := corollary_normal_segments_to_curve hL hα2 hper hunit hκ hp_curve hp_ev
  have htwo_z : ((normalCritSet L α p).ncard : ℤ) = 2 * ((normalCentreSet L α p).ncard : ℤ) := by
    exact_mod_cast htwo
  linarith

end TheoremThreeEvoluteWinding

/-! ### Section 3.6: Evolute Derivative, Cusp/Vertex Relation, and `4 × 4` Matrix Summary -/

section EvoluteCuspsAndMatrixSummary

/-- **Tangent vector of the evolute (`β'(s) = (-κ'(s)/κ(s)²) • n(s)`)**: in arc-length
parametrization (`‖α'(s)‖ = 1`), wherever `κ(s) ≠ 0`, the evolute `β(s) = α(s) + κ(s)⁻¹ • n(s)`
has derivative `(-κ'(s) / κ(s)²) • n(s)`, whose zeros are the vertices `κ'(s) = 0` of `α`
(cusps of `β`). -/
theorem deriv_planarEvolute_of_norm_deriv_eq_one {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hα : ContDiff ℝ 3 α) (hunit : ∀ s, ‖deriv α s‖ = 1)
    {s : ℝ} (hκ : planarSignedCurvature α s ≠ 0) :
    deriv (planarEvolute α) s =
      (-(deriv (planarSignedCurvature α) s) / (planarSignedCurvature α s) ^ 2) •
        planarUnitNormal α s := by
  have hα2 : ContDiff ℝ 2 α := hα.of_le (by norm_num)
  have hκ_cd : ContDiff ℝ 1 (planarSignedCurvature α) :=
    contDiff_planarSignedCurvature_of_norm_deriv_eq_one hα hunit
  have hα_d : HasDerivAt α (planarUnitTangent α s) s := by
    rw [planarUnitTangent_def, hunit s, inv_one, one_smul]
    exact ((hα2.differentiable (by norm_num)) s).hasDerivAt
  have hκ_d : HasDerivAt (planarSignedCurvature α) (deriv (planarSignedCurvature α) s) s :=
    ((hκ_cd.differentiable one_ne_zero) s).hasDerivAt
  have hinv_d : HasDerivAt (fun t ↦ (planarSignedCurvature α t)⁻¹)
      (-(deriv (planarSignedCurvature α) s) / (planarSignedCurvature α s) ^ 2) s :=
    hκ_d.inv hκ
  have hN_d : HasDerivAt (planarUnitNormal α)
      (-(planarSignedCurvature α s) • planarUnitTangent α s) s :=
    hasDerivAt_planarUnitNormal_of_norm_deriv_eq_one hα2.contDiffAt (hunit s)
  have hev_d := hα_d.add (hinv_d.smul hN_d)
  have hfun : (α + (fun t ↦ (planarSignedCurvature α t)⁻¹) • planarUnitNormal α) =
      planarEvolute α := funext fun t ↦ (planarEvolute_def α t).symm
  rw [hfun] at hev_d
  rw [hev_d.deriv, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  abel

/-- For a unit-speed `C³` plane curve with nonvanishing signed curvature `κ(s) ≠ 0`, the evolute
`β(s) = α(s) + κ(s)⁻¹ • n(s)` has zero derivative `β'(s) = 0` if and only if `s` is a vertex
(`κ'(s) = 0`). -/
theorem deriv_planarEvolute_eq_zero_iff {α : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hα : ContDiff ℝ 3 α) (hunit : ∀ s, ‖deriv α s‖ = 1)
    {s : ℝ} (hκ : planarSignedCurvature α s ≠ 0) :
    deriv (planarEvolute α) s = 0 ↔ deriv (planarSignedCurvature α) s = 0 := by
  rw [deriv_planarEvolute_of_norm_deriv_eq_one hα hunit hκ, smul_eq_zero]
  have hreg : deriv α s ≠ 0 := norm_ne_zero_iff.1 (by rw [hunit s]; exact one_ne_zero)
  have hn_ne : planarUnitNormal α s ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [norm_planarUnitNormal hreg]; exact one_ne_zero)
  simp [hn_ne, hκ]

/-- Matrix summary of global rotation and winding indices: for a closed, unit-speed, `C³`,
`L`-periodic (`0 < L`) curve `α` with `0 < κ(s)` avoiding `p` and `β(p)`, if `i_N` is the north-pole
Poincaré index, `ν` is the cusp/vertex count satisfying `2 * r^β = ν + 2 * r^α`, `m_p` is the count
of negative-`ρ` normal segments through `p`, and `n_p` is the count of all normal segments through
`p`, then `(r^α, r^β, w^α_p, w^β_p)ᵀ = M · (i_N, ν, m_p, n_p)ᵀ - (1, 1, 1, 1)ᵀ`
where `M = ![![1, 0, 0, 0], ![1, 1/2, 0, 0], ![1, 0, -1, 0], ![1, 0, 0, -1]]`. -/
theorem section_three_matrix_identity {L : ℝ} (hL : 0 < L)
    {α : ℝ → EuclideanSpace ℝ (Fin 2)} (hα : ContDiff ℝ 3 α) (hper : Function.Periodic α L)
    (hunit : ∀ s, ‖deriv α s‖ = 1)
    (hκ : ∀ s, 0 < planarSignedCurvature α s)
    {p : EuclideanSpace ℝ (Fin 2)} (hp_curve : ∀ s, α s ≠ p) (hp_ev : ∀ s, planarEvolute α s ≠ p)
    {rβ : ℤ} {ν : ℕ}
    (hcusp : 2 * rβ = (ν : ℤ) + 2 * rotationIndex hL α (hα.of_le (by norm_num)) hper
      (fun s ↦ norm_ne_zero_iff.1 (by rw [hunit s]; exact one_ne_zero))) :
    let hα2 := hα.of_le (by norm_num)
    let hα1 := hα.of_le (by norm_num)
    let hreg := fun s ↦ norm_ne_zero_iff.1 (by rw [hunit s]; exact one_ne_zero)
    let hβ_cont := continuous_planarEvolute_of_norm_deriv_eq_one hα hunit fun s ↦ (hκ s).ne'
    let rα : ℤ := rotationIndex hL α hα1 hper hreg
    let iN : ℤ := planarPoincareIndexR2 (northProjectedField hL α hα1 hper hreg p)
      (continuous_northProjectedField hL α hα1 hper hreg p) 0
    let mp : ℕ := (negNormalSegmentSet L α p).ncard
    let np : ℕ := (normalCentreSet L α p).ncard
    let M : Matrix (Fin 4) (Fin 4) ℚ :=
      !![1, 0, 0, 0;
         1, 1 / 2, 0, 0;
         1, 0, -1, 0;
         1, 0, 0, -1]
    let rhs : Fin 4 → ℚ := M.mulVec ![(iN : ℚ), (ν : ℚ), (mp : ℚ), (np : ℚ)] - ![1, 1, 1, 1]
    rhs 0 = (rα : ℚ) ∧
    rhs 1 = (rβ : ℚ) ∧
    rhs 2 = (windingIndex hL α hα.continuous hper p hp_curve : ℚ) ∧
    rhs 3 = (windingIndex hL (planarEvolute α) hβ_cont
      (periodic_planarEvolute hα2 hper) p hp_ev : ℚ) := by
  intro hα2 hα1 hreg hβ_cont rα iN mp np M rhs
  have hiN : iN = 1 + rα :=
    (theorem_two_pole_indices hL α hα1 hper hreg p).1
  have hwα : windingIndex hL α hα.continuous hper p hp_curve = rα - (mp : ℤ) :=
    theorem_four_curve_winding hL hα2 hper hunit hκ hp_curve hp_ev
  have hwβ : windingIndex hL (planarEvolute α) hβ_cont (periodic_planarEvolute hα2 hper) p hp_ev =
      rα - (np : ℤ) :=
    theorem_three_evolute_winding hL hα hper hunit hκ hp_ev
  have hiN_q : (iN : ℚ) = 1 + (rα : ℚ) := by exact_mod_cast hiN
  have hcusp_q : (2 : ℚ) * (rβ : ℚ) = (ν : ℚ) + 2 * (rα : ℚ) := by
    exact_mod_cast hcusp
  have hwα_q : (windingIndex hL α hα.continuous hper p hp_curve : ℚ) = (rα : ℚ) - (mp : ℚ) := by
    exact_mod_cast hwα
  have hwβ_q : (windingIndex hL (planarEvolute α) hβ_cont
      (periodic_planarEvolute hα2 hper) p hp_ev : ℚ) = (rα : ℚ) - (np : ℚ) := by
    exact_mod_cast hwβ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rhs, M, Matrix.vecHead, Matrix.vecTail, hiN_q]
  · simp [rhs, M, Matrix.vecHead, Matrix.vecTail]
    linarith
  · simp [rhs, M, Matrix.vecHead, Matrix.vecTail, hiN_q, hwα_q]
    ring
  · simp [rhs, M, Matrix.vecHead, Matrix.vecTail, hiN_q, hwβ_q]
    ring

/-- Positive orientation-preserving reparametrization invariance of `rotationIndex`. -/
theorem rotationIndex_comp_of_pos {T L : ℝ} (hT : 0 < T) (hL : 0 < L)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ 2 γ) (hγ_per : Function.Periodic γ T)
    (hγ_reg : ∀ t, deriv γ t ≠ 0)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) (hτ_per : ∀ s, τ (s + L) = τ s + T)
    (hτ_pos : ∀ s, 0 < deriv τ s) :
    let hcomp_cd : ContDiff ℝ 2 (γ ∘ τ) := hγ.comp hτ
    let hcomp_per : Function.Periodic (γ ∘ τ) L := fun s ↦ by
      simp [Function.comp_apply, hτ_per s, hγ_per (τ s)]
    let hcomp_reg : ∀ s, deriv (γ ∘ τ) s ≠ 0 := fun s ↦ by
      have hd : deriv (γ ∘ τ) s = deriv τ s • deriv γ (τ s) :=
        HasDerivAt.deriv (((hγ.differentiable (by norm_num)) (τ s)).hasDerivAt.scomp s
          ((hτ.differentiable (by norm_num)) s).hasDerivAt)
      rw [hd]
      exact smul_ne_zero (hτ_pos s).ne' (hγ_reg (τ s))
    rotationIndex hL (γ ∘ τ) (hcomp_cd.of_le (by norm_num)) hcomp_per hcomp_reg =
      rotationIndex hT γ (hγ.of_le (by norm_num)) hγ_per hγ_reg := by
  intro hcomp_cd hcomp_per hcomp_reg
  have h1 := rotationIndex_eq_integral_curvature hL (γ ∘ τ) hcomp_cd hcomp_per hcomp_reg
  have h2 := rotationIndex_eq_integral_curvature hT γ hγ hγ_per hγ_reg
  let g : ℝ → ℝ := fun t ↦ ‖deriv γ t‖ * planarSignedCurvature γ t
  have hg_cont : Continuous g := by
    have hd1 : Continuous (deriv γ) := (hγ.of_le (by norm_num)).continuous_deriv le_rfl
    have hd2 : Continuous (deriv (deriv γ)) :=
      (contDiff_deriv_of_contDiff_two hγ).continuous_deriv le_rfl
    have hκ_eq : planarSignedCurvature γ =
        fun t ↦ planarCross (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖ ^ 3 :=
      funext (planarSignedCurvature_def γ)
    have hcross : Continuous fun t ↦ planarCross (deriv γ t) (deriv (deriv γ) t) := by
      simp only [planarCross_def]
      exact (((PiLp.continuous_apply 2 _ 0).comp hd1).mul
          ((PiLp.continuous_apply 2 _ 1).comp hd2)).sub
        (((PiLp.continuous_apply 2 _ 1).comp hd1).mul
          ((PiLp.continuous_apply 2 _ 0).comp hd2))
    rw [show g = fun t ↦ ‖deriv γ t‖ * planarSignedCurvature γ t from rfl, hκ_eq]
    exact hd1.norm.mul
      (hcross.div (hd1.norm.pow 3) fun t ↦ pow_ne_zero 3 (norm_ne_zero_iff.2 (hγ_reg t)))
  have hg_per : Function.Periodic g T := fun t ↦ by
    simp [g, periodic_deriv (hγ.differentiable (by norm_num)) hγ_per t,
      periodic_planarSignedCurvature hγ hγ_per t]
  have hint_eq :
      (∫ s in (0 : ℝ)..L, ‖deriv (γ ∘ τ) s‖ * planarSignedCurvature (γ ∘ τ) s) =
        ∫ s in (0 : ℝ)..L, g (τ s) * deriv τ s := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hd_τ : HasDerivAt τ (deriv τ s) s := ((hτ.differentiable (by norm_num)) s).hasDerivAt
    have hd_comp : deriv (γ ∘ τ) s = deriv τ s • deriv γ (τ s) :=
      HasDerivAt.deriv (((hγ.differentiable (by norm_num)) (τ s)).hasDerivAt.scomp s hd_τ)
    rw [hd_comp, norm_smul, Real.norm_of_nonneg (hτ_pos s).le,
      planarSignedCurvature_comp_of_pos hd_τ (hτ_pos s) (hτ.of_le (by norm_num)).contDiffAt
        hγ.contDiffAt]
    dsimp [g]
    ring
  let G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, g u
  have hG_deriv (t : ℝ) : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 t) (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  let φ : ℝ → ℝ := fun s ↦ g (τ s) * deriv τ s
  have hφ_cont : Continuous φ :=
    (hg_cont.comp hτ.continuous).mul ((hτ.of_le (by norm_num)).continuous_deriv le_rfl)
  let Φ : ℝ → ℝ := fun s ↦ G (τ s) - ∫ u in (0 : ℝ)..s, φ u
  have hΦ_deriv (s : ℝ) : HasDerivAt Φ 0 s := by
    have h1' := (hG_deriv (τ s)).comp s (((hτ.differentiable (by norm_num)) s).hasDerivAt)
    have h2' := intervalIntegral.integral_hasDerivAt_right
      (hφ_cont.intervalIntegrable 0 s) (hφ_cont.stronglyMeasurableAtFilter _ _) hφ_cont.continuousAt
    have hsub : HasDerivAt Φ (g (τ s) * deriv τ s - φ s) s := h1'.sub h2'
    convert hsub using 1
    dsimp [φ]
    ring
  have hΦ_const := is_const_of_deriv_eq_zero (fun s ↦ (hΦ_deriv s).differentiableAt)
    (fun s ↦ (hΦ_deriv s).deriv) L 0
  have hcov : (∫ s in (0 : ℝ)..L, g (τ s) * deriv τ s) = ∫ t in τ 0..τ L, g t := by
    dsimp [Φ, G, φ] at hΦ_const
    rw [intervalIntegral.integral_same, sub_zero] at hΦ_const
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume)
      (hg_cont.intervalIntegrable 0 (τ 0)) (hg_cont.intervalIntegrable (τ 0) (τ L))
    linarith
  have hτL : τ L = τ 0 + T := by simpa using hτ_per 0
  let Ψ : ℝ → ℝ := fun c ↦ (∫ t in (0 : ℝ)..c + T, g t) - ∫ t in (0 : ℝ)..c, g t
  have hΨ_deriv (c : ℝ) : HasDerivAt Ψ 0 c := by
    have hadd : HasDerivAt (fun x : ℝ ↦ x + T) 1 c := (hasDerivAt_id c).add_const T
    have ha : HasDerivAt (G ∘ fun x : ℝ ↦ x + T) (g (c + T) * 1) c :=
      HasDerivAt.comp c (hG_deriv (c + T)) hadd
    have hb := hG_deriv c
    have hsub : HasDerivAt Ψ (g (c + T) * 1 - g c) c := ha.sub hb
    convert hsub using 1
    rw [mul_one, hg_per c, sub_self]
  have hΨ_const := is_const_of_deriv_eq_zero (fun c ↦ (hΨ_deriv c).differentiableAt)
    (fun c ↦ (hΨ_deriv c).deriv) (τ 0) 0
  have hper_int : (∫ t in τ 0..τ 0 + T, g t) = ∫ t in (0 : ℝ)..T, g t := by
    dsimp [Ψ] at hΨ_const
    rw [zero_add, intervalIntegral.integral_same, sub_zero] at hΨ_const
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume)
      (hg_cont.intervalIntegrable 0 (τ 0)) (hg_cont.intervalIntegrable (τ 0) (τ 0 + T))
    linarith
  rw [hint_eq, hcov, hτL, hper_int] at h1
  have hpi_ne : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hcast : (rotationIndex hL (γ ∘ τ) (hcomp_cd.of_le (by norm_num)) hcomp_per hcomp_reg : ℝ) =
      (rotationIndex hT γ (hγ.of_le (by norm_num)) hγ_per hγ_reg : ℝ) :=
    mul_left_cancel₀ hpi_ne (h1.trans h2.symm)
  exact_mod_cast hcast

/-- On an arc-length parametrized ellipse `(a cos t, b sin t)` (`0 < b < a`) with origin `p = 0`,
the rotation index, pole indices, normal-segment counts, and curve/evolute winding indices
satisfy `r^α = 1`, `i_N = 2`, `i_S = 0`, `n_0 = 2`, `N_0 = 4`, `m_0 = 0`, `w^α_0 = 1`, and
`w^β_0 = -1`. -/
theorem ellipse_origin_winding_and_counts {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ∃ (L : ℝ) (hL : 0 < L) (α : ℝ → EuclideanSpace ℝ (Fin 2))
      (hα : ContDiff ℝ 3 α) (hper : Function.Periodic α L)
      (hunit : ∀ s, ‖deriv α s‖ = 1) (hκ : ∀ s, 0 < planarSignedCurvature α s)
      (hcurve : ∀ s, α s ≠ 0) (hev : ∀ s, planarEvolute α s ≠ 0),
      let hα1 := hα.of_le (by norm_num)
      let hreg := fun s ↦ norm_ne_zero_iff.1 (by rw [hunit s]; exact one_ne_zero)
      let hβ_cont := continuous_planarEvolute_of_norm_deriv_eq_one hα hunit fun s ↦ (hκ s).ne'
      rotationIndex hL α hα1 hper hreg = 1 ∧
      planarPoincareIndexR2 (northProjectedField hL α hα1 hper hreg 0)
        (continuous_northProjectedField hL α hα1 hper hreg 0) 0 = 2 ∧
      planarPoincareIndexR2 (southProjectedField hL α hα1 hper hreg 0)
        (continuous_southProjectedField hL α hα1 hper hreg 0) 0 = 0 ∧
      (normalCentreSet L α 0).ncard = 2 ∧
      (normalCritSet L α 0).ncard = 4 ∧
      (negNormalSegmentSet L α 0).ncard = 0 ∧
      windingIndex hL α hα.continuous hper 0 hcurve = 1 ∧
      windingIndex hL (planarEvolute α) hβ_cont
        (periodic_planarEvolute (hα.of_le (by norm_num)) hper) 0 hev = -1 := by
  have ha : 0 < a := lt_trans hb hba
  obtain ⟨L, hL, τ, hτ_cd, hτ_mono, hτ_per, hτ_pos, hα_cd, hα_per, hα_unit⟩ :=
    exists_unitSpeed_reparam Real.two_pi_pos (ellipseCurve a b) (by norm_num)
      (contDiff_ellipseCurve a b 3) (periodic_ellipseCurve a b)
      (deriv_ellipseCurve_ne_zero ha.ne' hb.ne')
  let α := ellipseCurve a b ∘ τ
  have hα2 : ContDiff ℝ 2 α := hα_cd.of_le (by norm_num)
  have hα1 : ContDiff ℝ 1 α := hα_cd.of_le (by norm_num)
  have hreg : ∀ s, deriv α s ≠ 0 :=
    fun s ↦ norm_ne_zero_iff.1 (by rw [hα_unit s]; exact one_ne_zero)
  have hκ_pos : ∀ s, 0 < planarSignedCurvature α s := by
    intro s
    rw [planarSignedCurvature_comp_of_pos ((hτ_cd.differentiable (by norm_num)) s).hasDerivAt
      (hτ_pos s) (hτ_cd.of_le (by norm_num)).contDiffAt
      (contDiff_ellipseCurve a b 2).contDiffAt]
    exact planarSignedCurvature_ellipseCurve_pos ha hb (τ s)
  have hr_α : rotationIndex hL α hα1 hα_per hreg = 1 := by
    have hreparam := rotationIndex_comp_of_pos Real.two_pi_pos hL (contDiff_ellipseCurve a b 2)
      (periodic_ellipseCurve a b) (deriv_ellipseCurve_ne_zero ha.ne' hb.ne')
      (hτ_cd.of_le (by norm_num)) hτ_per hτ_pos
    dsimp only [α]
    rw [hreparam]
    rw [rotationIndex_eq_unitTangent_degree Real.two_pi_pos (ellipseCurve a b)
      (contDiff_ellipseCurve a b 1) (periodic_ellipseCurve a b)
      (deriv_ellipseCurve_ne_zero ha.ne' hb.ne')]
    let T_ell : C(Circle, Circle) :=
      periodicToCircle Real.two_pi_pos
        (normalizePlanarCircleMap (planarUnitTangent (ellipseCurve a b))
          (continuous_planarUnitTangent (contDiff_ellipseCurve a b 1)
            (deriv_ellipseCurve_ne_zero ha.ne' hb.ne'))
          (planarUnitTangent_ne_zero (deriv_ellipseCurve_ne_zero ha.ne' hb.ne')))
        (normalizePlanarCircleMap _ _ _).continuous
        (periodic_normalizePlanarCircleMap _ _
          (periodic_planarUnitTangent (contDiff_ellipseCurve a b 1)
            (periodic_ellipseCurve a b)))
    let T_rot : C(Circle, Circle) :=
      ContinuousMap.const Circle (unitCircleOfNeZero Complex.I Complex.I_ne_zero) *
        ContinuousMap.id Circle
    have hT_rot_deg : T_rot.circleDegree = 1 := by
      rw [ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const,
        ContinuousMap.circleDegree_id, zero_add]
    rw [← hT_rot_deg]
    refine circleDegree_eq_of_not_antipodal_ev T_ell T_rot fun z hsum ↦ ?_
    obtain ⟨t, rfl⟩ := circleParam_surjective Real.two_pi_pos z
    have h1 : (T_ell (circleParam (2 * π) t) : ℂ) =
        (normalizePlanarCircleMap (planarUnitTangent (ellipseCurve a b))
          (continuous_planarUnitTangent (contDiff_ellipseCurve a b 1)
            (deriv_ellipseCurve_ne_zero ha.ne' hb.ne'))
          (planarUnitTangent_ne_zero (deriv_ellipseCurve_ne_zero ha.ne' hb.ne')) t : ℂ) := by
      congr 1; exact periodicToCircle_circleParam Real.two_pi_pos _ _ _ t
    rw [h1] at hsum
    have harg : 2 * π * t / (2 * π) = t := mul_div_cancel_left₀ t Real.two_pi_pos.ne'
    have hT_rot_val : (T_rot (circleParam (2 * π) t) : ℂ) =
        Complex.I * ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) := by
      simp [T_rot, coe_unitCircleOfNeZero, circleParam_def, Circle.coe_exp, harg,
        Complex.exp_ofReal_mul_I, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have hT_ell_val :
        ((normalizePlanarCircleMap (planarUnitTangent (ellipseCurve a b))
          (continuous_planarUnitTangent (contDiff_ellipseCurve a b 1)
            (deriv_ellipseCurve_ne_zero ha.ne' hb.ne'))
          (planarUnitTangent_ne_zero (deriv_ellipseCurve_ne_zero ha.ne' hb.ne')) t : Circle) : ℂ) =
        euclideanFin2EquivComplex (planarUnitTangent (ellipseCurve a b) t) := by
      rw [coe_normalizePlanarCircleMap_apply,
        norm_planarUnitTangent (deriv_ellipseCurve_ne_zero ha.ne' hb.ne' t), inv_one, one_smul]
    rw [hT_ell_val, hT_rot_val] at hsum
    have hre := congrArg Complex.re hsum
    have him := congrArg Complex.im hsum
    simp only [Complex.add_re, Complex.add_im, euclideanFin2EquivComplex_apply_re,
      euclideanFin2EquivComplex_apply_im, planarUnitTangent_def, PiLp.smul_apply,
      deriv_ellipseCurve, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at hre him
    have hnorm_pos : 0 < ‖(WithLp.toLp 2 ![-(a * Real.sin t), b * Real.cos t] :
        EuclideanSpace ℝ (Fin 2))‖ := by
      rw [← deriv_ellipseCurve a b t]
      exact norm_pos_iff.2 (deriv_ellipseCurve_ne_zero ha.ne' hb.ne' t)
    have hcomb : ‖(WithLp.toLp 2 ![-(a * Real.sin t), b * Real.cos t] :
        EuclideanSpace ℝ (Fin 2))‖⁻¹ *
        (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) +
        (a * Real.sin t ^ 2 + b * Real.cos t ^ 2) = 0 := by
      linear_combination -(a * Real.sin t) * hre + (b * Real.cos t) * him
    have hpos1 : 0 < ‖(WithLp.toLp 2 ![-(a * Real.sin t), b * Real.cos t] :
        EuclideanSpace ℝ (Fin 2))‖⁻¹ *
        (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) := by
      refine mul_pos (inv_pos.2 hnorm_pos) ?_
      have hba2 : b ^ 2 ≤ a ^ 2 := by nlinarith
      have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
      nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t), sq_nonneg (Real.cos t)]
    have hpos2 : 0 < a * Real.sin t ^ 2 + b * Real.cos t ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t), sq_nonneg (Real.cos t)]
    linarith
  have hcurve_ne : ∀ s, α s ≠ 0 := by
    intro s h0
    have hx : (ellipseCurve a b (τ s)) 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have hy : (ellipseCurve a b (τ s)) 1 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [ellipseCurve_def, Matrix.cons_val_zero, Matrix.cons_val_one, mul_eq_zero, ha.ne',
      hb.ne', false_or] at hx hy
    have hid := Real.sin_sq_add_cos_sq (τ s)
    rw [hx, hy] at hid
    norm_num at hid
  have hev_ne : ∀ s, planarEvolute α s ≠ 0 := by
    intro s h0
    dsimp only [α] at h0
    rw [planarEvolute_comp_of_pos ((hτ_cd.differentiable (by norm_num)) s).hasDerivAt
      (hτ_pos s) (hτ_cd.of_le (by norm_num)).contDiffAt
      (contDiff_ellipseCurve a b 2).contDiffAt] at h0
    set t := τ s
    set v := deriv (ellipseCurve a b) t
    have hv_ne : v ≠ 0 := deriv_ellipseCurve_ne_zero ha.ne' hb.ne' t
    have hκt := planarSignedCurvature_ellipseCurve ha hb t
    have hN : planarUnitNormal (ellipseCurve a b) t =
        ‖v‖⁻¹ • WithLp.toLp 2 ![-(b * Real.cos t), -(a * Real.sin t)] := by
      rw [planarUnitNormal_def, planarUnitTangent_def, rot90_smul]
      congr 1
      apply euclideanFin2EquivComplex.injective
      apply Complex.ext <;> simp [deriv_ellipseCurve]
    have hnorm_sq : ‖v‖ ^ 2 = a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [v, deriv_ellipseCurve, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      ring
    have hsc : (planarSignedCurvature (ellipseCurve a b) t)⁻¹ * ‖v‖⁻¹ =
        ‖v‖ ^ 2 / (a * b) := by
      rw [hκt, inv_div]
      dsimp only [v]
      have hvn : ‖deriv (ellipseCurve a b) t‖ ≠ 0 := norm_ne_zero_iff.2 hv_ne
      field_simp [ha.ne', hb.ne', hvn]
    have hx : (planarEvolute (ellipseCurve a b) t) 0 = 0 :=
      congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    have hy : (planarEvolute (ellipseCurve a b) t) 1 = 0 :=
      congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h0
    rw [planarEvolute_def, hN, smul_smul, hsc] at hx hy
    simp only [ellipseCurve_def, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at hx hy
    rw [hnorm_sq] at hx hy
    have hcos_eq : Real.cos t * (a ^ 2 - b ^ 2) * Real.cos t ^ 2 = 0 := by
      have hx' : a * Real.cos t + (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) / (a * b) *
          -(b * Real.cos t) = 0 := hx
      have hid := Real.sin_sq_add_cos_sq t
      field_simp [ha.ne', hb.ne'] at hx'
      simp only [mul_zero] at hx'
      linear_combination hx' + a ^ 2 * Real.cos t * hid
    have hsin_eq : Real.sin t * (a ^ 2 - b ^ 2) * Real.sin t ^ 2 = 0 := by
      have hy' : b * Real.sin t + (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2) / (a * b) *
          -(a * Real.sin t) = 0 := hy
      have hid := Real.sin_sq_add_cos_sq t
      field_simp [ha.ne', hb.ne'] at hy'
      simp only [mul_zero] at hy'
      linear_combination -hy' - b ^ 2 * Real.sin t * hid
    have hab_ne : a ^ 2 - b ^ 2 ≠ 0 := by nlinarith
    have hcos0 : Real.cos t = 0 := by
      rcases mul_eq_zero.1 hcos_eq with h1 | h2
      · exact (mul_eq_zero.1 h1).resolve_right hab_ne
      · exact sq_eq_zero_iff.1 h2
    have hsin0 : Real.sin t = 0 := by
      rcases mul_eq_zero.1 hsin_eq with h1 | h2
      · exact (mul_eq_zero.1 h1).resolve_right hab_ne
      · exact sq_eq_zero_iff.1 h2
    have hid := Real.sin_sq_add_cos_sq t
    rw [hsin0, hcos0] at hid
    norm_num at hid
  have hm0_empty : negNormalSegmentSet L α 0 = ∅ := by
    ext q
    simp only [negNormalSegmentSet_def, normalCentreSet_def, normalCritSet_def,
      Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨⟨_, hcrit⟩, _⟩ hq1
    have hrho := ((planarNormalMap_eq_zero_iff
      ((hα1.differentiable one_ne_zero) (q 0)) (hreg (q 0))).1 hcrit).2
    have hN_eq : planarUnitNormal α (q 0) =
        planarUnitNormal (ellipseCurve a b) (τ (q 0)) :=
      planarUnitNormal_comp_of_pos ((hτ_cd.differentiable (by norm_num)) (q 0)).hasDerivAt
        (hτ_pos (q 0)) ((contDiff_ellipseCurve a b 1).differentiable one_ne_zero (τ (q 0)))
    set t := τ (q 0)
    set v := deriv (ellipseCurve a b) t
    have hN : planarUnitNormal (ellipseCurve a b) t =
        ‖v‖⁻¹ • WithLp.toLp 2 ![-(b * Real.cos t), -(a * Real.sin t)] := by
      rw [planarUnitNormal_def, planarUnitTangent_def, rot90_smul]
      congr 1
      apply euclideanFin2EquivComplex.injective
      apply Complex.ext <;> simp [deriv_ellipseCurve]
    rw [sub_zero, hN_eq, hN, real_inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct] at hrho
    simp only [α, Function.comp_apply, ellipseCurve_def, dotProduct, star_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, t] at hrho
    have hpos_val : 0 < q 1 := by
      rw [hrho]
      have hid := Real.sin_sq_add_cos_sq (τ (q 0))
      have hvn_pos : 0 < ‖v‖ := norm_pos_iff.2 (deriv_ellipseCurve_ne_zero ha.ne' hb.ne' t)
      have hquad : -(‖v‖⁻¹ *
          (-(b * Real.cos (τ (q 0))) * (a * Real.cos (τ (q 0))) +
            -(a * Real.sin (τ (q 0))) * (b * Real.sin (τ (q 0))))) =
          ‖v‖⁻¹ * (a * b) := by
        linear_combination ‖v‖⁻¹ * (a * b) * hid
      rw [hquad]
      exact mul_pos (inv_pos.2 hvn_pos) (mul_pos ha hb)
    linarith
  have hm0_card : (negNormalSegmentSet L α 0).ncard = 0 := by rw [hm0_empty, Set.ncard_empty]
  have hwα : windingIndex hL α hα_cd.continuous hα_per 0 hcurve_ne = 1 := by
    have h4 := theorem_four_curve_winding hL hα2 hα_per hα_unit hκ_pos hcurve_ne hev_ne
    dsimp only at h4
    rw [hr_α, hm0_card] at h4
    simpa using h4
  have hiN_eq : planarPoincareIndexR2 (northProjectedField hL α hα1 hα_per hreg 0)
      (continuous_northProjectedField hL α hα1 hα_per hreg 0) 0 = 2 := by
    rw [(theorem_two_pole_indices hL α hα1 hα_per hreg 0).1, hr_α]
    norm_num
  have hiS_eq : planarPoincareIndexR2 (southProjectedField hL α hα1 hα_per hreg 0)
      (continuous_southProjectedField hL α hα1 hα_per hreg 0) 0 = 0 := by
    rw [(theorem_two_pole_indices hL α hα1 hα_per hreg 0).2, hr_α]
    norm_num
  have hτ_surj : Function.Surjective τ := by
    refine hτ_cd.continuous.surjective (tendsto_atTop_atTop.2 fun x ↦ ?_)
      (tendsto_atBot_atBot.2 fun x ↦ ?_)
    · have hlim : Filter.Tendsto (fun n : ℕ ↦ τ (n * L)) Filter.atTop Filter.atTop := by
        have heq : (fun n : ℕ ↦ τ (n * L)) = fun n : ℕ ↦ τ 0 + n * (2 * π) := by
          ext n; induction n with
          | zero => simp
          | succ n ih =>
            calc
              τ (((n + 1 : ℕ) : ℝ) * L) = τ ((n : ℝ) * L + L) := by
                congr 1; push_cast; ring
              _ = τ ((n : ℝ) * L) + 2 * π := hτ_per _
              _ = τ 0 + ((n + 1 : ℕ) : ℝ) * (2 * π) := by
                rw [ih]; push_cast; ring
        rw [heq]
        exact Filter.tendsto_atTop_add_const_left Filter.atTop (τ 0)
          (Filter.Tendsto.atTop_mul_const Real.two_pi_pos tendsto_natCast_atTop_atTop)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually_gt_atTop x)
      exact ⟨N * L, fun y hy ↦ (hN N (le_refl N)).le.trans (hτ_mono.monotone hy)⟩
    · have hlim : Filter.Tendsto (fun n : ℕ ↦ τ (-(n : ℝ) * L)) Filter.atTop Filter.atBot := by
        have heq : (fun n : ℕ ↦ τ (-(n : ℝ) * L)) = fun n : ℕ ↦ τ 0 - n * (2 * π) := by
          ext n; induction n with
          | zero => simp
          | succ n ih =>
            have harg : -((n + 1 : ℕ) : ℝ) * L + L = -(n : ℝ) * L := by push_cast; ring
            have h1 := hτ_per (-((n + 1 : ℕ) : ℝ) * L)
            rw [harg, ih] at h1
            push_cast at h1 ⊢
            linarith
        have heq2 : (fun n : ℕ ↦ τ (-(n : ℝ) * L)) = fun n : ℕ ↦ τ 0 + -((n : ℝ) * (2 * π)) := by
          ext n; rw [congrFun heq n]; ring
        rw [heq2]
        exact Filter.Tendsto.add_atBot tendsto_const_nhds
          (Filter.tendsto_neg_atTop_atBot.comp
            (Filter.Tendsto.atTop_mul_const Real.two_pi_pos tendsto_natCast_atTop_atTop))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually_lt_atBot x)
      exact ⟨-(N : ℝ) * L, fun y hy ↦ (hτ_mono.monotone hy).trans (hN N (le_refl N)).le⟩
  let St : Set ℝ := {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) |
    deriv (distSqCurve (ellipseCurve a b) 0) t = 0}
  have hSt_card : St.ncard = 4 := by
    have hderiv_eq (t : ℝ) : deriv (distSqCurve (ellipseCurve a b) 0) t =
        2 * (b ^ 2 - a ^ 2) * Real.sin t * Real.cos t := by
      rw [deriv_distSqCurve ((contDiff_ellipseCurve a b 1).differentiable one_ne_zero t) 0,
        deriv_ellipseCurve, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [ellipseCurve_def, sub_zero, dotProduct, star_trivial, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hSt_eq : St = {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) |
        Real.sin t = 0 ∨ Real.cos t = 0} := by
      ext t
      simp only [St, Set.mem_ofPred_eq, hderiv_eq, mul_eq_zero, or_assoc]
      refine and_congr_right fun _ ↦ ?_
      have hba_ne : b ^ 2 - a ^ 2 ≠ 0 := by nlinarith
      simp [hba_ne]
    have huniq_sin (c : ℝ) : ∃! t, t ∈ Set.Ico c (c + π) ∧ Real.sin t = 0 := by
      let k : ℤ := ⌈c / π⌉
      refine ⟨(k : ℝ) * π, ⟨⟨?_, ?_⟩, Real.sin_int_mul_pi k⟩, ?_⟩
      · have hk := (mul_le_mul_iff_left₀ Real.pi_pos).2 (Int.le_ceil (c / π))
        rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at hk
      · have hk := (mul_lt_mul_iff_left₀ Real.pi_pos).2 (Int.ceil_lt_add_one (c / π))
        rw [add_mul, one_mul, div_mul_cancel₀ _ Real.pi_pos.ne'] at hk
        exact hk
      · rintro t ⟨⟨h1, h2⟩, hs⟩
        obtain ⟨m, rfl⟩ := Real.sin_eq_zero_iff.1 hs
        have hm1 : (k : ℝ) < m + 1 := by
          have hk := (mul_lt_mul_iff_left₀ Real.pi_pos).2 (Int.ceil_lt_add_one (c / π))
          rw [add_mul, one_mul, div_mul_cancel₀ _ Real.pi_pos.ne'] at hk
          refine (mul_lt_mul_iff_left₀ Real.pi_pos).1 ?_
          dsimp only [k]
          linarith
        have hm2 : (m : ℝ) < k + 1 := by
          have hk := (mul_le_mul_iff_left₀ Real.pi_pos).2 (Int.le_ceil (c / π))
          rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at hk
          refine (mul_lt_mul_iff_left₀ Real.pi_pos).1 ?_
          dsimp only [k]
          linarith
        have hmk : m = k := by
          have : k < m + 1 := by exact_mod_cast hm1
          have : m < k + 1 := by exact_mod_cast hm2
          omega
        rw [hmk]
    have huniq_cos (c : ℝ) : ∃! t, t ∈ Set.Ico c (c + π) ∧ Real.cos t = 0 := by
      obtain ⟨u, ⟨hu_mem, hu_sin⟩, hu_uniq⟩ := huniq_sin (c + π / 2)
      refine ⟨u - π / 2, ⟨⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩, ?_⟩, ?_⟩
      · rw [← Real.sin_add_pi_div_two, sub_add_cancel]
        exact hu_sin
      · rintro t ⟨⟨h1, h2⟩, hc⟩
        have ht' := hu_uniq (t + π / 2)
          ⟨⟨by linarith, by linarith⟩, by rw [Real.sin_add_pi_div_two]; exact hc⟩
        linarith
    have hsin_eq : {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.sin t = 0} =
        {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.sin t = 0} ∪
        {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.sin t = 0} := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, hs⟩
        rcases lt_or_ge t (τ 0 + π) with hlt | hge
        · exact Or.inl ⟨⟨h1, hlt⟩, hs⟩
        · exact Or.inr ⟨⟨hge, h2⟩, hs⟩
      · rintro (⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩)
        · exact ⟨⟨h1, by linarith [Real.pi_pos]⟩, hs⟩
        · exact ⟨⟨by linarith [Real.pi_pos], h2⟩, hs⟩
    have hcos_eq : {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.cos t = 0} =
        {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.cos t = 0} ∪
        {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.cos t = 0} := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, hs⟩
        rcases lt_or_ge t (τ 0 + π) with hlt | hge
        · exact Or.inl ⟨⟨h1, hlt⟩, hs⟩
        · exact Or.inr ⟨⟨hge, h2⟩, hs⟩
      · rintro (⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩)
        · exact ⟨⟨h1, by linarith [Real.pi_pos]⟩, hs⟩
        · exact ⟨⟨by linarith [Real.pi_pos], h2⟩, hs⟩
    have hcard_sin1 : {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.sin t = 0}.ncard = 1 := by
      obtain ⟨t₁, ht₁, huniq⟩ := huniq_sin (τ 0)
      have heq : {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.sin t = 0} = {t₁} := by
        ext t; exact ⟨fun h ↦ huniq t h, fun h ↦ h ▸ ht₁⟩
      rw [heq, Set.ncard_singleton]
    have hcard_sin2 : {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.sin t = 0}.ncard = 1 := by
      obtain ⟨t₂, ht₂, huniq⟩ := huniq_sin (τ 0 + π)
      have heq : {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.sin t = 0} = {t₂} := by
        ext t
        refine ⟨fun h ↦ huniq t ⟨⟨h.1.1, by linarith [h.1.2]⟩, h.2⟩, fun h ↦ ?_⟩
        rw [h]
        exact ⟨⟨ht₂.1.1, by linarith [ht₂.1.2]⟩, ht₂.2⟩
      rw [heq, Set.ncard_singleton]
    have hcard_cos1 : {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.cos t = 0}.ncard = 1 := by
      obtain ⟨t₁, ht₁, huniq⟩ := huniq_cos (τ 0)
      have heq : {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.cos t = 0} = {t₁} := by
        ext t; exact ⟨fun h ↦ huniq t h, fun h ↦ h ▸ ht₁⟩
      rw [heq, Set.ncard_singleton]
    have hcard_cos2 : {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.cos t = 0}.ncard = 1 := by
      obtain ⟨t₂, ht₂, huniq⟩ := huniq_cos (τ 0 + π)
      have heq : {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.cos t = 0} = {t₂} := by
        ext t
        refine ⟨fun h ↦ huniq t ⟨⟨h.1.1, by linarith [h.1.2]⟩, h.2⟩, fun h ↦ ?_⟩
        rw [h]
        exact ⟨⟨ht₂.1.1, by linarith [ht₂.1.2]⟩, ht₂.2⟩
      rw [heq, Set.ncard_singleton]
    have hfin_s1 : {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.sin t = 0}.Finite :=
      Set.finite_of_ncard_ne_zero (by omega)
    have hfin_s2 : {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.sin t = 0}.Finite :=
      Set.finite_of_ncard_ne_zero (by omega)
    have hfin_c1 : {t ∈ Set.Ico (τ 0) (τ 0 + π) | Real.cos t = 0}.Finite :=
      Set.finite_of_ncard_ne_zero (by omega)
    have hfin_c2 : {t ∈ Set.Ico (τ 0 + π) (τ 0 + 2 * π) | Real.cos t = 0}.Finite :=
      Set.finite_of_ncard_ne_zero (by omega)
    have hcard_sin : {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.sin t = 0}.ncard = 2 := by
      rw [hsin_eq,
        Set.ncard_union_eq (Set.disjoint_left.2 fun t h1 h2 ↦ by linarith [h1.1.2, h2.1.1])
          hfin_s1 hfin_s2,
        hcard_sin1, hcard_sin2]
    have hcard_cos : {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.cos t = 0}.ncard = 2 := by
      rw [hcos_eq,
        Set.ncard_union_eq (Set.disjoint_left.2 fun t h1 h2 ↦ by linarith [h1.1.2, h2.1.1])
          hfin_c1 hfin_c2,
        hcard_cos1, hcard_cos2]
    have hdisj_sc : Disjoint {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.sin t = 0}
        {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.cos t = 0} :=
      Set.disjoint_left.2 fun t h1 h2 ↦ by
        have hid := Real.sin_sq_add_cos_sq t
        rw [h1.2, h2.2] at hid
        norm_num at hid
    have hSt_union : St = {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.sin t = 0} ∪
        {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.cos t = 0} := by
      rw [hSt_eq]; ext t; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
    have hfin_s : {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.sin t = 0}.Finite := by
      rw [hsin_eq]; exact hfin_s1.union hfin_s2
    have hfin_c : {t ∈ Set.Ico (τ 0) (τ 0 + 2 * π) | Real.cos t = 0}.Finite := by
      rw [hcos_eq]; exact hfin_c1.union hfin_c2
    rw [hSt_union, Set.ncard_union_eq hdisj_sc hfin_s hfin_c, hcard_sin, hcard_cos]
  have hcrit_card : (normalCritSet L α 0).ncard = 4 := by
    have h1 := (Nat.card_congr (normalCritSetEquivPeriodicCritSet (L := L)
      (hα1.differentiable one_ne_zero) hreg 0)).symm
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h1
    have hτL : τ L = τ 0 + 2 * π := by simpa using hτ_per 0
    have hdist_comp : distSqCurve α 0 = distSqCurve (ellipseCurve a b) 0 ∘ τ :=
      funext fun r ↦ by simp [α, distSqCurve_def]
    let eqvTau : periodicCritSet (distSqCurve α 0) L ≃ St :=
      { toFun := fun s ↦ ⟨τ s.1, by
          have hs := mem_periodicCritSet.1 s.2
          refine ⟨⟨hτ_mono.monotone hs.1.1, by
            have hlt := hτ_mono hs.1.2
            rwa [hτL] at hlt⟩, ?_⟩
          have hd_comp : deriv (distSqCurve α 0) s.1 =
              deriv (distSqCurve (ellipseCurve a b) 0) (τ s.1) * deriv τ s.1 := by
            rw [congrArg (deriv · s.1) hdist_comp]
            exact deriv_comp s.1
              ((contDiff_distSqCurve (contDiff_ellipseCurve a b 1) 0).differentiable one_ne_zero _)
              (hτ_cd.differentiable (by norm_num) s.1)
          have hdz := hs.2
          rw [hd_comp] at hdz
          exact (mul_eq_zero.1 hdz).resolve_right (hτ_pos s.1).ne'⟩
        invFun := fun t ↦ ⟨Function.invFun τ t.1, by
          have ht_eq : τ (Function.invFun τ t.1) = t.1 := Function.invFun_eq (hτ_surj t.1)
          have ht_mem : t.1 ∈ St := t.2
          refine mem_periodicCritSet.2 ⟨⟨?_, ?_⟩, ?_⟩
          · by_contra hlt
            have h1 := hτ_mono (not_le.1 hlt)
            rw [ht_eq] at h1
            linarith [ht_mem.1.1]
          · by_contra hge
            have h1 := hτ_mono.monotone (not_lt.1 hge)
            rw [ht_eq, hτL] at h1
            linarith [ht_mem.1.2]
          · have hd_comp : deriv (distSqCurve α 0) (Function.invFun τ t.1) =
                deriv (distSqCurve (ellipseCurve a b) 0) (τ (Function.invFun τ t.1)) *
                  deriv τ (Function.invFun τ t.1) := by
              rw [congrArg (deriv · (Function.invFun τ t.1)) hdist_comp]
              exact deriv_comp _
                ((contDiff_distSqCurve (contDiff_ellipseCurve a b 1) 0).differentiable
                  one_ne_zero _)
                (hτ_cd.differentiable (by norm_num) _)
            rw [hd_comp, ht_eq, ht_mem.2, zero_mul]⟩
        left_inv := fun s ↦ Subtype.ext (Function.leftInverse_invFun hτ_mono.injective s.1)
        right_inv := fun t ↦ Subtype.ext (Function.invFun_eq (hτ_surj t.1)) }
    have h2 := Nat.card_congr eqvTau
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hSt_card] at h2
    omega
  obtain ⟨htwo, _, _⟩ :=
    corollary_normal_segments_to_curve hL hα2 hα_per hα_unit hκ_pos hcurve_ne hev_ne
  have hc_card : (normalCentreSet L α 0).ncard = 2 := by omega
  have hwβ : windingIndex hL (planarEvolute α)
      (continuous_planarEvolute_of_norm_deriv_eq_one hα_cd hα_unit fun s ↦ (hκ_pos s).ne')
      (periodic_planarEvolute hα2 hα_per) 0 hev_ne = -1 := by
    have h3 := theorem_three_evolute_winding hL hα_cd hα_per hα_unit hκ_pos hev_ne
    dsimp only at h3
    rw [hr_α, hc_card] at h3
    norm_num at h3
    exact h3
  exact ⟨L, hL, α, hα_cd, hα_per, hα_unit, hκ_pos, hcurve_ne, hev_ne, hr_α, hiN_eq, hiS_eq,
    hc_card, hcrit_card, hm0_card, hwα, hwβ⟩

end EvoluteCuspsAndMatrixSummary

end Papers.arxiv_2209_04279
