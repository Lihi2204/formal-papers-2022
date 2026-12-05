module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Waters and Matthew Cherrie, "The normal map as a vector field", arXiv:2209.04279,
https://arxiv.org/abs/2209.04279 (Balkan Journal of Geometry and its Applications, 2022).
Original paper copyright (c) 2022 Thomas Waters and Matthew Cherrie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Topology.Circle.MapDegree
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2209_04279.CylinderProjection
public import Papers.arxiv_2209_04279.FiniteCriticalPoints
public import Papers.arxiv_2209_04279.PlanarIndexAndMorse
public import Papers.arxiv_2209_04279.Preliminaries
public import Papers.arxiv_2209_04279.ProjectedVectorFields

/-!
# Section 3.3b: Poincaré Indices at Infinity (`Theorem 2`: `i_N = 1 + r^α`, `i_S = 1 - r^α`)

Formalization of Theorem 2 (`\eqref{iN}`) of *The normal map as a vector field*
(`arXiv:2209.04279`, Section 3, lines 105–112):

* **Theorem 2 (`theorem_two_pole_indices`)**: for a closed regular `C¹` plane curve `α` of period
  `L > 0` with rotation index `r^α = rotationIndex hL α hα hper hreg`, the normal map vector
  field projected onto the sphere `S²` has Poincaré indices
  `i_N = 1 + r^α` at the north pole (`ρ → +∞`) and `i_S = 1 - r^α` at the south pole (`ρ → -∞`).

## Main declarations

* `Papers.arxiv_2209_04279.theorem_two_pole_indices`.

## Source correspondence

* `normal_map_vector_field.tex` (`arXiv:2209.04279`, Section 3,
  Theorem 2, Equation `\eqref{iN}`, lines 105–112).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex EuclideanGeometry Filter Metric Real Set Topology
open scoped ContDiff EuclideanSpace RealInnerProductSpace

namespace Papers.arxiv_2209_04279

@[expose] section TheoremTwoPoleIndices

private lemma clm_fin2_apply_pole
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

private lemma clm_fin2_det_pole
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

private noncomputable def clEquivOfDetNeZeroPole
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hdet : A.det ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let a := (A (WithLp.toLp 2 ![1, 0])) 0
  let b₁ := (A (WithLp.toLp 2 ![0, 1])) 0
  let c := (A (WithLp.toLp 2 ![1, 0])) 1
  let d := (A (WithLp.toLp 2 ![0, 1])) 1
  let Δ := a * d - b₁ * c
  have hΔ : Δ ≠ 0 := by rwa [clm_fin2_det_pole] at hdet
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
      rw [clm_fin2_apply_pole A v]
      ext i; fin_cases i <;>
        · simp [invCLM, a, b₁, c, d]
          field_simp [hΔ]
          ring
    right_inv := fun w ↦ by
      rw [clm_fin2_apply_pole A (invCLM w)]
      ext i; fin_cases i <;>
        · simp [invCLM, a, b₁, c, d]
          field_simp [hΔ]
          ring
    continuous_toFun := A.continuous
    continuous_invFun := invCLM.continuous }

private lemma circleDegree_eq_of_not_antipodal (f g : C(Circle, Circle))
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

/-- For a closed regular `C¹` plane curve `α` of period `L > 0` with rotation index
`r^α = rotationIndex hL α hα hper hreg`, the normal map vector field projected onto the sphere
has planar Poincaré indices `1 + r^α` at the north pole (`ρ → +∞`, `northProjectedField` at `0`)
and `1 - r^α` at the south pole (`ρ → -∞`, `southProjectedField` at `0`). -/
theorem theorem_two_pole_indices {L : ℝ} (hL : 0 < L)
    (α : ℝ → EuclideanSpace ℝ (Fin 2)) (hα : ContDiff ℝ 1 α) (hper : Function.Periodic α L)
    (hreg : ∀ s, deriv α s ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    planarPoincareIndexR2 (northProjectedField hL α hα hper hreg p)
        (continuous_northProjectedField hL α hα hper hreg p) 0 =
      1 + rotationIndex hL α hα hper hreg ∧
    planarPoincareIndexR2 (southProjectedField hL α hα hper hreg p)
        (continuous_southProjectedField hL α hα hper hreg p) 0 =
      1 - rotationIndex hL α hα hper hreg := by
  let aC := periodicToCircle hL α hα.continuous hper
  let nC := periodicToCircle hL (planarUnitNormal α) (continuous_planarUnitNormal hα hreg)
    (periodic_planarUnitNormal hα hper)
  obtain ⟨Mα, hMα⟩ := (isCompact_univ (X := Circle)).image
    (continuous_norm.comp (aC.continuous.sub continuous_const)) |>.isBounded.subset_closedBall 0
  have hMα_le : ∀ z : Circle, ‖aC z - p‖ ≤ Mα := fun z ↦ by
    have h := hMα (mem_image_of_mem _ (mem_univ z))
    rw [mem_closedBall_zero_iff] at h
    change ‖‖aC z - p‖‖ ≤ Mα at h
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at h
  let ρ₀ : ℝ := max Mα 0 + 2
  have hρ₀_pos : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  let r : ℝ := (Real.sqrt (1 + ρ₀ ^ 2))⁻¹
  have hr_pos : 0 < r := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hr_lt : r < 1 := by
    dsimp [r]
    rw [inv_lt_one_iff₀]
    right
    rw [Real.lt_sqrt (by norm_num), one_pow]
    linarith [sq_pos_of_pos hρ₀_pos]
  have hF_norm_gt : ∀ (s ρ : ℝ), ρ₀ ≤ |ρ| → 2 ≤ ‖planarNormalMap α p (WithLp.toLp 2 ![s, ρ])‖ := by
    intro s ρ hρ
    have h1 : ‖planarNormalMap α p (WithLp.toLp 2 ![s, ρ])‖ ≥
        |ρ| - ‖α s - p‖ := by
      have htri := norm_sub_norm_le (ρ • planarUnitNormal α s) (p - α s)
      have heq : ρ • planarUnitNormal α s - (p - α s) =
          planarNormalMap α p (WithLp.toLp 2 ![s, ρ]) := by
        simp [planarNormalMap_apply]
        abel
      rw [heq, norm_smul, Real.norm_eq_abs, norm_planarUnitNormal (hreg s), mul_one,
        norm_sub_rev] at htri
      exact htri
    have h2 : ‖α s - p‖ ≤ Mα := by
      have := hMα_le (circleParam L s)
      simpa [aC, periodicToCircle_circleParam] using this
    have h3 : Mα ≤ max Mα 0 := le_max_left Mα 0
    dsimp [ρ₀] at hρ
    linarith
  -- Part 1: North pole index `i_N = 1 + rotationIndex hL α hα hper hreg`
  have hiN : planarPoincareIndexR2 (northProjectedField hL α hα hper hreg p)
      (continuous_northProjectedField hL α hα hper hreg p) 0 =
      1 + rotationIndex hL α hα hper hreg := by
    let gN : ℂ → ℂ := fun z ↦ euclideanFin2EquivComplex
      (northProjectedField hL α hα hper hreg p (euclideanFin2EquivComplex.symm z))
    have hgN_cont : Continuous gN :=
      euclideanFin2EquivComplex.continuous.comp
        ((continuous_northProjectedField hL α hα hper hreg p).comp
          euclideanFin2EquivComplex.symm.continuous)
    have hgN_zero : gN 0 = 0 := by simp [gN, northProjectedField_zero]
    have hgN_no_zeros : ∀ z : ℂ, gN z = 0 → ‖z‖ ≤ r → z = 0 := by
      intro z hgz hzr
      by_contra hz0
      let w : EuclideanSpace ℝ (Fin 2) := euclideanFin2EquivComplex.symm z
      have hw_ne : w ≠ 0 := fun h ↦ hz0 (by simpa [w] using congrArg euclideanFin2EquivComplex h)
      have hw_norm_le : ‖w‖ ≤ r := by simpa [w] using hzr
      have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
      let ρw : ℝ := Real.sqrt (1 - ‖w‖ ^ 2) / ‖w‖
      have hρw_ge : ρ₀ ≤ ρw := by
        have h1 : 1 - r ^ 2 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [hw_norm_le, hw_norm_pos]
        have hsr : Real.sqrt (1 - r ^ 2) ≤ Real.sqrt (1 - ‖w‖ ^ 2) := Real.sqrt_le_sqrt h1
        have hsr_r : Real.sqrt (1 - r ^ 2) = ρ₀ * r := by
          rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hρ₀_pos.le hr_pos.le),
            Real.sq_sqrt (by nlinarith [hr_lt]), mul_pow]
          dsimp [r]
          rw [inv_pow, Real.sq_sqrt (by positivity)]
          have hpos : 0 < 1 + ρ₀ ^ 2 := by positivity
          field_simp [hpos.ne']
          ring
        rw [hsr_r] at hsr
        calc
          ρ₀ = (ρ₀ * r) / r := (mul_div_cancel_right₀ ρ₀ hr_pos.ne').symm
          _ ≤ Real.sqrt (1 - ‖w‖ ^ 2) / r := div_le_div_of_nonneg_right hsr hr_pos.le
          _ ≤ Real.sqrt (1 - ‖w‖ ^ 2) / ‖w‖ :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hw_norm_pos hw_norm_le
      have hρw_pos : 0 < ρw := lt_of_lt_of_le hρ₀_pos hρw_ge
      obtain ⟨s, hs⟩ := circleParam_surjective hL
        (unitCircleOfNeZero z hz0)
      have hw_eq : w = cylinderToPlane L (WithLp.toLp 2 ![s, ρw]) := by
        have hsr_w : Real.sqrt (1 + ρw ^ 2) = ‖w‖⁻¹ := by
          rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (inv_nonneg.2 hw_norm_pos.le),
            Real.sq_sqrt (by positivity), inv_pow]
          dsimp [ρw]
          rw [div_pow, Real.sq_sqrt (by nlinarith [hw_norm_le, hr_lt])]
          field_simp [hw_norm_pos.ne']
          ring
        ext i
        have hz_eq := congrArg (fun u : Circle ↦ (u : ℂ)) hs
        rw [coe_unitCircleOfNeZero] at hz_eq
        fin_cases i
        · change w 0 = _
          have hre := congrArg Complex.re hz_eq
          simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, circleParam_def, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hre
          simp only [cylinderToPlane_def, Fin.zero_eta, Matrix.cons_val_zero,
            Matrix.cons_val_one, hsr_w, inv_inv, PiLp.smul_apply, smul_eq_mul]
          have hw0 : z.re = w 0 := rfl
          rw [← hw0]
          have : ‖z‖ = ‖w‖ := by simp [w]
          rw [this] at hre
          field_simp [hw_norm_pos.ne'] at hre ⊢
          linarith
        · change w 1 = _
          have him := congrArg Complex.im hz_eq
          simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, circleParam_def, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at him
          simp only [cylinderToPlane_def, Fin.mk_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, hsr_w, inv_inv, PiLp.smul_apply, smul_eq_mul]
          have hw1 : z.im = w 1 := rfl
          rw [← hw1]
          have : ‖z‖ = ‖w‖ := by simp [w]
          rw [this] at him
          field_simp [hw_norm_pos.ne'] at him ⊢
          linarith
      have hV0 : northProjectedField hL α hα hper hreg p w = 0 :=
        euclideanFin2EquivComplex.injective (by simpa [gN, w] using hgz)
      rw [hw_eq, northProjectedField_cylinderToPlane hL α hα hper hreg p hρw_pos,
        smul_eq_zero] at hV0
      rcases hV0 with hnorm0 | hlin0
      · exact (norm_cylinderToPlane_pos L _).ne' hnorm0
      · have hdet_ne := (det_cylinderToPlaneFDeriv_pos hL
          (q := WithLp.toLp 2 ![s, ρw]) hρw_pos).ne'
        let e := clEquivOfDetNeZeroPole (cylinderToPlaneFDeriv L (WithLp.toLp 2 ![s, ρw])) hdet_ne
        have hF0 : planarNormalMap α p (WithLp.toLp 2 ![s, ρw]) = 0 := by
          calc
            planarNormalMap α p (WithLp.toLp 2 ![s, ρw])
              = e.symm (e (planarNormalMap α p (WithLp.toLp 2 ![s, ρw]))) :=
                  (e.symm_apply_apply _).symm
            _ = e.symm 0 := congrArg e.symm hlin0
            _ = 0 := map_zero e.symm
        have hge2 := hF_norm_gt s ρw (le_abs.2 (Or.inl hρw_ge))
        rw [hF0, norm_zero] at hge2
        linarith
    have hgr_ne : ∀ z : Circle, gN (r • (z : ℂ)) ≠ 0 := by
      intro z h0
      have hz0 := hgN_no_zeros (r • (z : ℂ)) h0 (by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, Circle.norm_coe, mul_one])
      exact smul_ne_zero hr_pos.ne' (Circle.coe_ne_zero z) hz0
    let u' : C(Circle, Circle) :=
      normalizeCircleMap (fun z : Circle ↦ gN (r • (z : ℂ)))
        (hgN_cont.comp ((continuous_const : Continuous fun _ : Circle ↦ r).smul
          (continuous_subtype_val : Continuous fun z : Circle ↦ (z : ℂ)))) hgr_ne
    have hball := ballDegree_eq_sum_planarPoincareIndex hgN_cont hr_pos (Z := {0})
      (fun z hz ↦ by
        simp only [Finset.mem_singleton] at hz
        subst hz
        exact ⟨hgN_zero, by simpa using hr_pos⟩)
      (fun z hgz hzr ↦ by simp [hgN_no_zeros z hgz hzr])
      u' (fun w ↦ by simp [u', coe_normalizeCircleMap_apply])
    rw [Finset.sum_singleton] at hball
    change planarPoincareIndex gN hgN_cont (euclideanFin2EquivComplex 0) = _
    rw [map_zero, ← hball]
    -- Apply Lemma 1 along `γ(s) = (s, ρ₀)`
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![s, ρ₀]
    have hγ_cont : Continuous γ := by
      have heq : γ = fun s ↦
          s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
            ρ₀ • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
        ext s i; fin_cases i <;> simp [γ, EuclideanSpace.basisFun_apply]
      rw [heq]
      exact (continuous_id.smul continuous_const).add continuous_const
    have hγ_per : ∀ s, γ (s + L) = WithLp.toLp 2 ![γ s 0 + L, γ s 1] := fun s ↦ by
      ext i; fin_cases i <;> simp [γ]
    have hγ_pos : ∀ s, 0 < γ s 1 := fun _ ↦ hρ₀_pos
    have hF_ne : ∀ z : Circle, circleNormalMap hL α hα hper hreg p z ρ₀ ≠ 0 := by
      intro z h0
      obtain ⟨s, rfl⟩ := circleParam_surjective hL z
      rw [circleNormalMap_circleParam] at h0
      have hge2 := hF_norm_gt s ρ₀ (le_abs.2 (Or.inl le_rfl))
      rw [h0, norm_zero] at hge2
      linarith
    let u : C(Circle, Circle) :=
      normalizePlanarCircleMap (fun z : Circle ↦ circleNormalMap hL α hα hper hreg p z ρ₀)
        (by
          have heq : (fun z : Circle ↦ circleNormalMap hL α hα hper hreg p z ρ₀) =
              fun z : Circle ↦ aC z - p + ρ₀ • nC z := by
            ext z; simp only [circleNormalMap_def]; dsimp only [aC, nC]; abel_nf
          rw [heq]
          exact (aC.continuous.sub continuous_const).add
            ((continuous_const : Continuous fun _ : Circle ↦ ρ₀).smul nC.continuous))
        hF_ne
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
        change ((h' z : Circle) : ℂ) / ((k z : Circle) : ℂ) = (h' z : ℂ)
        simp [k]
      rw [hmul, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const,
        ContinuousMap.circleDegree_id, zero_add]
    have hlem1 := lemma_one_relCircleDegree_proj hL hL γ hγ_cont hγ_per hγ_pos u k u' h'
      (fun s ↦ by
        have hcyl_eq : euclideanFin2EquivComplex.symm (r • (circleParam L s : ℂ)) =
            cylinderToPlane L (γ s) := by
          have hexp : (circleParam L s : ℂ) =
              Real.cos (2 * π * s / L) + Real.sin (2 * π * s / L) * Complex.I := by
            rw [circleParam_def, Circle.coe_exp, Complex.exp_ofReal_mul_I]
          rw [hexp]
          ext i; fin_cases i <;>
            simp [cylinderToPlane_def, γ, r, -Complex.ofReal_cos, -Complex.ofReal_sin]
        have hu_arg : euclideanFin2EquivComplex.symm (u (circleParam L s) : ℂ) =
            (‖planarNormalMap α p (γ s)‖⁻¹ : ℝ) • planarNormalMap α p (γ s) := by
          ext i
          rw [coe_normalizePlanarCircleMap_apply, circleNormalMap_circleParam]
          fin_cases i <;> simp [γ]
        have hV_eq : gN (r • (circleParam L s : ℂ)) =
            r * euclideanFin2EquivComplex
              (cylinderToPlaneFDeriv L (γ s) (planarNormalMap α p (γ s))) := by
          dsimp only [gN]
          rw [hcyl_eq, northProjectedField_cylinderToPlane hL α hα hper hreg p hρ₀_pos,
            norm_cylinderToPlane, map_smul, Complex.real_smul]
          rfl
        have hA_eq : cylinderToPlaneFDeriv L (γ s)
            (euclideanFin2EquivComplex.symm (u (circleParam L s) : ℂ)) =
            (‖planarNormalMap α p (γ s)‖⁻¹ : ℝ) •
              cylinderToPlaneFDeriv L (γ s) (planarNormalMap α p (γ s)) := by
          rw [hu_arg, map_smul]
        rw [coe_normalizeCircleMap_apply, hV_eq, hA_eq, map_smul, norm_smul, norm_mul,
          Complex.norm_of_nonneg hr_pos.le,
          Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          euclideanFin2EquivComplex.norm_map,
          mul_inv, mul_inv, Complex.real_smul, Complex.real_smul]
        push_cast
        have hn1 : ‖planarNormalMap α p (γ s)‖ ≠ 0 := by
          have := hF_norm_gt s ρ₀ (le_abs.2 (Or.inl le_rfl))
          linarith
        have hn2 : ‖cylinderToPlaneFDeriv L (γ s) (planarNormalMap α p (γ s))‖ ≠ 0 := by
          rw [norm_ne_zero_iff]
          intro h0
          have hdet_ne := (det_cylinderToPlaneFDeriv_pos hL (q := γ s) hρ₀_pos).ne'
          let e := clEquivOfDetNeZeroPole (cylinderToPlaneFDeriv L (γ s)) hdet_ne
          have hF0 : planarNormalMap α p (γ s) = 0 := by
            calc
              planarNormalMap α p (γ s)
                = e.symm (e (planarNormalMap α p (γ s))) := (e.symm_apply_apply _).symm
              _ = e.symm 0 := congrArg e.symm h0
              _ = 0 := map_zero e.symm
          rw [hF0, norm_zero] at hn1; exact hn1 rfl
        field_simp [hr_pos.ne', hn1, hn2]
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, one_div,
          mul_inv_cancel₀ hn1, Complex.ofReal_one, one_mul])
      (fun s ↦ by
        have hk_arg : euclideanFin2EquivComplex.symm (k (circleParam L s) : ℂ) =
            EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
          ext i; fin_cases i <;> simp [k, EuclideanSpace.basisFun_apply]
        have hAe0 : cylinderToPlaneFDeriv L (γ s) (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
            ((2 * π / L) * r) •
              WithLp.toLp 2 ![-Real.sin (2 * π * s / L), Real.cos (2 * π * s / L)] := by
          ext i; fin_cases i <;>
            simp [cylinderToPlaneFDeriv_apply, γ, r, EuclideanSpace.basisFun_apply]
        have hc_pos : 0 < (2 * π / L) * r := mul_pos (div_pos Real.two_pi_pos hL) hr_pos
        have hvec_norm : ‖(WithLp.toLp 2 ![-Real.sin (2 * π * s / L), Real.cos (2 * π * s / L)] :
            EuclideanSpace ℝ (Fin 2))‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
            sq_abs]
          linear_combination Real.sin_sq_add_cos_sq (2 * π * s / L)
        rw [hk_arg, hAe0, norm_smul, Real.norm_of_nonneg hc_pos.le, hvec_norm, mul_one,
          map_smul, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one, one_mul]
        have hexp : (circleParam L s : ℂ) =
            Real.cos (2 * π * s / L) + Real.sin (2 * π * s / L) * Complex.I := by
          rw [circleParam_def, Circle.coe_exp, Complex.exp_ofReal_mul_I]
        change (unitCircleOfNeZero Complex.I Complex.I_ne_zero : ℂ) * (circleParam L s : ℂ) = _
        rw [coe_unitCircleOfNeZero, norm_I, inv_one, one_smul, hexp]
        apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin])
    have huk : relCircleDegree u k = u.circleDegree := by
      rw [relCircleDegree_def]
      congr 1
      ext z
      simp [k]
    -- Homotopy from `u` (`F_p / ‖F_p‖` at `ρ₀`) to `n` (`rotationIndex hL α hα hper hreg`)
    have hu_hom_n : u.circleDegree = rotationIndex hL α hα hper hreg := by
      rw [rotationIndex_eq_normal_degree hL α hα hper hreg]
      let nMap : C(Circle, Circle) :=
        periodicToCircle hL
          (normalizePlanarCircleMap (planarUnitNormal α)
            (continuous_planarUnitNormal hα hreg) (planarUnitNormal_ne_zero hreg))
          (normalizePlanarCircleMap _ _ _).continuous
          (periodic_normalizePlanarCircleMap _ _ (periodic_planarUnitNormal hα hper))
      change u.circleDegree = nMap.circleDegree
      refine circleDegree_eq_of_not_antipodal u nMap fun z ↦ ?_
      intro hant
      have hsum_zero : (u z : ℂ) + (nMap z : ℂ) = 0 := hant
      obtain ⟨s, rfl⟩ := circleParam_surjective hL z
      rw [coe_normalizePlanarCircleMap_apply, circleNormalMap_circleParam] at hsum_zero
      have hnMap_s : (nMap (circleParam L s) : ℂ) =
          euclideanFin2EquivComplex (planarUnitNormal α s) := by
        dsimp only [nMap]
        rw [periodicToCircle_circleParam, coe_normalizePlanarCircleMap_apply,
          norm_planarUnitNormal (hreg s), inv_one, one_smul]
      rw [hnMap_s] at hsum_zero
      dsimp only [γ] at hsum_zero ⊢
      have hvec_zero : (‖planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀])‖⁻¹ : ℝ) •
          planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀]) + planarUnitNormal α s = 0 :=
        euclideanFin2EquivComplex.injective (by simpa using hsum_zero)
      have hF_eq_neg : planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀]) =
          (-‖planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀])‖) • planarUnitNormal α s := by
        have hF_norm_ne : ‖planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀])‖ ≠ 0 := by
          have := hF_norm_gt s ρ₀ (le_abs.2 (Or.inl le_rfl))
          linarith
        have h1 : (‖planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀])‖⁻¹ : ℝ) •
            planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀]) =
            -(planarUnitNormal α s) := eq_neg_of_add_eq_zero_left hvec_zero
        calc
          planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀])
            = ‖planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀])‖ •
                ((‖planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀])‖⁻¹ : ℝ) •
                  planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀])) := by
              rw [smul_smul, mul_inv_cancel₀ hF_norm_ne, one_smul]
          _ = (-‖planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀])‖) • planarUnitNormal α s := by
              rw [h1, smul_neg, neg_smul]
      have hinner_n : inner ℝ (planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀]))
          (planarUnitNormal α s) = -‖planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀])‖ := by
        conv_lhs => rw [hF_eq_neg]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_planarUnitNormal (hreg s), one_pow, mul_one]
      have hinner_direct : inner ℝ (planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀]))
          (planarUnitNormal α s) = inner ℝ (α s - p) (planarUnitNormal α s) + ρ₀ := by
        simp only [planarNormalMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show α s + ρ₀ • planarUnitNormal α s - p =
          (α s - p) + ρ₀ • planarUnitNormal α s by abel, inner_add_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, norm_planarUnitNormal (hreg s),
          one_pow, mul_one]
      have habs_inner : |inner ℝ (α s - p) (planarUnitNormal α s)| ≤ Mα := by
        calc
          |inner ℝ (α s - p) (planarUnitNormal α s)|
            ≤ ‖α s - p‖ * ‖planarUnitNormal α s‖ := abs_real_inner_le_norm _ _
          _ = ‖α s - p‖ := by rw [norm_planarUnitNormal (hreg s), mul_one]
          _ ≤ Mα := by
            have := hMα_le (circleParam L s)
            simpa [aC, periodicToCircle_circleParam] using this
      have hle_max : Mα ≤ max Mα 0 := le_max_left Mα 0
      have hneg_lt := abs_le.1 habs_inner
      dsimp [ρ₀] at hinner_direct
      change inner ℝ (planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀])) (planarUnitNormal α s) =
        inner ℝ (α s - p) (planarUnitNormal α s) + (max Mα 0 + 2) at hinner_direct
      linarith [norm_nonneg (planarNormalMap α p (WithLp.toLp 2 ![s, ρ₀]))]
    rw [hu'_eq_rel, lemma_one_relCircleDegree_add u' k h', hlem1, huk, hu_hom_n, hh'k, add_comm]
  -- Part 2: South pole index `i_S = 1 - rotationIndex hL α hα hper hreg` via southern Lemma 1
  have hiS : planarPoincareIndexR2 (southProjectedField hL α hα hper hreg p)
      (continuous_southProjectedField hL α hα hper hreg p) 0 =
      1 - rotationIndex hL α hα hper hreg := by
    let gS : ℂ → ℂ := fun z ↦ euclideanFin2EquivComplex
      (southProjectedField hL α hα hper hreg p (euclideanFin2EquivComplex.symm z))
    have hgS_cont : Continuous gS :=
      euclideanFin2EquivComplex.continuous.comp
        ((continuous_southProjectedField hL α hα hper hreg p).comp
          euclideanFin2EquivComplex.symm.continuous)
    have hgS_zero : gS 0 = 0 := by simp [gS, southProjectedField_zero]
    have hgS_no_zeros : ∀ z : ℂ, gS z = 0 → ‖z‖ ≤ r → z = 0 := by
      intro z hgz hzr
      by_contra hz0
      let w : EuclideanSpace ℝ (Fin 2) := euclideanFin2EquivComplex.symm z
      have hw_ne : w ≠ 0 := fun h ↦ hz0 (by simpa [w] using congrArg euclideanFin2EquivComplex h)
      have hw_norm_le : ‖w‖ ≤ r := by simpa [w] using hzr
      have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
      let ρw : ℝ := -(Real.sqrt (1 - ‖w‖ ^ 2) / ‖w‖)
      have hρw_le : ρw ≤ -ρ₀ := by
        have h1 : 1 - r ^ 2 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [hw_norm_le, hw_norm_pos]
        have hsr : Real.sqrt (1 - r ^ 2) ≤ Real.sqrt (1 - ‖w‖ ^ 2) := Real.sqrt_le_sqrt h1
        have hsr_r : Real.sqrt (1 - r ^ 2) = ρ₀ * r := by
          rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hρ₀_pos.le hr_pos.le),
            Real.sq_sqrt (by nlinarith [hr_lt]), mul_pow]
          dsimp [r]
          rw [inv_pow, Real.sq_sqrt (by positivity)]
          have hpos : 0 < 1 + ρ₀ ^ 2 := by positivity
          field_simp [hpos.ne']
          ring
        rw [hsr_r] at hsr
        have hge : ρ₀ ≤ Real.sqrt (1 - ‖w‖ ^ 2) / ‖w‖ := by
          calc
            ρ₀ = (ρ₀ * r) / r := (mul_div_cancel_right₀ ρ₀ hr_pos.ne').symm
            _ ≤ Real.sqrt (1 - ‖w‖ ^ 2) / r := div_le_div_of_nonneg_right hsr hr_pos.le
            _ ≤ Real.sqrt (1 - ‖w‖ ^ 2) / ‖w‖ :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hw_norm_pos hw_norm_le
        dsimp [ρw]
        linarith
      have hρw_neg : ρw < 0 := lt_of_le_of_lt hρw_le (neg_lt_zero.2 hρ₀_pos)
      obtain ⟨s, hs⟩ := circleParam_surjective hL
        (Circle.conjHomeomorph (unitCircleOfNeZero z hz0))
      have hw_eq : w = cylinderToPlaneSouth L (WithLp.toLp 2 ![s, ρw]) := by
        have hsr_w : Real.sqrt (1 + ρw ^ 2) = ‖w‖⁻¹ := by
          rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (inv_nonneg.2 hw_norm_pos.le),
            Real.sq_sqrt (by positivity), inv_pow]
          dsimp [ρw]
          rw [neg_sq, div_pow, Real.sq_sqrt (by nlinarith [hw_norm_le, hr_lt])]
          field_simp [hw_norm_pos.ne']
          ring
        ext i
        have hz_eq := congrArg (fun u : Circle ↦ (u : ℂ)) hs
        rw [Circle.coe_conjHomeomorph_apply, coe_unitCircleOfNeZero] at hz_eq
        fin_cases i
        · change w 0 = _
          have hre := congrArg Complex.re hz_eq
          simp only [Complex.conj_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, circleParam_def, Circle.coe_exp,
            Complex.exp_ofReal_mul_I_re] at hre
          simp only [cylinderToPlaneSouth_def, Fin.zero_eta, Matrix.cons_val_zero,
            Matrix.cons_val_one, hsr_w, inv_inv, PiLp.smul_apply, smul_eq_mul]
          have hw0 : z.re = w 0 := rfl
          rw [← hw0]
          have : ‖z‖ = ‖w‖ := by simp [w]
          rw [this] at hre
          field_simp [hw_norm_pos.ne'] at hre ⊢
          linarith
        · change w 1 = _
          have him := congrArg Complex.im hz_eq
          simp only [Complex.conj_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, circleParam_def, Circle.coe_exp,
            Complex.exp_ofReal_mul_I_im] at him
          simp only [cylinderToPlaneSouth_def, Fin.mk_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, hsr_w, inv_inv, PiLp.smul_apply, smul_eq_mul]
          have hw1 : z.im = w 1 := rfl
          rw [← hw1]
          have : ‖z‖ = ‖w‖ := by simp [w]
          rw [this] at him
          field_simp [hw_norm_pos.ne'] at him ⊢
          linarith
      have hV0 : southProjectedField hL α hα hper hreg p w = 0 :=
        euclideanFin2EquivComplex.injective (by simpa [gS, w] using hgz)
      rw [hw_eq, southProjectedField_cylinderToPlaneSouth hL α hα hper hreg p hρw_neg,
        smul_eq_zero] at hV0
      rcases hV0 with hnorm0 | hlin0
      · exact (norm_cylinderToPlaneSouth_pos L _).ne' hnorm0
      · have hdet_ne := (det_cylinderToPlaneSouthFDeriv_pos hL
          (q := WithLp.toLp 2 ![s, ρw]) hρw_neg).ne'
        let e := clEquivOfDetNeZeroPole
          (cylinderToPlaneSouthFDeriv L (WithLp.toLp 2 ![s, ρw])) hdet_ne
        have hF0 : planarNormalMap α p (WithLp.toLp 2 ![s, ρw]) = 0 := by
          calc
            planarNormalMap α p (WithLp.toLp 2 ![s, ρw])
              = e.symm (e (planarNormalMap α p (WithLp.toLp 2 ![s, ρw]))) :=
                  (e.symm_apply_apply _).symm
            _ = e.symm 0 := congrArg e.symm hlin0
            _ = 0 := map_zero e.symm
        have hge2 := hF_norm_gt s ρw (le_abs.2 (Or.inr (by linarith)))
        rw [hF0, norm_zero] at hge2
        linarith
    have hgr_ne : ∀ z : Circle, gS (r • (z : ℂ)) ≠ 0 := by
      intro z h0
      have hz0 := hgS_no_zeros (r • (z : ℂ)) h0 (by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, Circle.norm_coe, mul_one])
      exact smul_ne_zero hr_pos.ne' (Circle.coe_ne_zero z) hz0
    let u' : C(Circle, Circle) :=
      normalizeCircleMap (fun z : Circle ↦ gS (r • (z : ℂ)))
        (hgS_cont.comp ((continuous_const : Continuous fun _ : Circle ↦ r).smul
          (continuous_subtype_val : Continuous fun z : Circle ↦ (z : ℂ)))) hgr_ne
    have hball := ballDegree_eq_sum_planarPoincareIndex hgS_cont hr_pos (Z := {0})
      (fun z hz ↦ by
        simp only [Finset.mem_singleton] at hz
        subst hz
        exact ⟨hgS_zero, by simpa using hr_pos⟩)
      (fun z hgz hzr ↦ by simp [hgS_no_zeros z hgz hzr])
      u' (fun w ↦ by simp [u', coe_normalizeCircleMap_apply])
    rw [Finset.sum_singleton] at hball
    change planarPoincareIndex gS hgS_cont (euclideanFin2EquivComplex 0) = _
    rw [map_zero, ← hball]
    -- Apply southern Lemma 1 along `γS(s) = (s, -ρ₀)`
    let γS : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![s, -ρ₀]
    have hγS_cont : Continuous γS := by
      have heq : γS = fun s ↦
          s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
            (-ρ₀) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
        ext s i; fin_cases i <;> simp [γS, EuclideanSpace.basisFun_apply]
      rw [heq]
      exact (continuous_id.smul continuous_const).add continuous_const
    have hγS_per : ∀ s, γS (s + L) = WithLp.toLp 2 ![γS s 0 + L, γS s 1] := fun s ↦ by
      ext i; fin_cases i <;> simp [γS]
    have hγS_neg : ∀ s, γS s 1 < 0 := fun _ ↦ neg_lt_zero.2 hρ₀_pos
    have hFS_ne : ∀ z : Circle, circleNormalMap hL α hα hper hreg p z (-ρ₀) ≠ 0 := by
      intro z h0
      obtain ⟨s, rfl⟩ := circleParam_surjective hL z
      rw [circleNormalMap_circleParam] at h0
      have hge2 := hF_norm_gt s (-ρ₀) (le_abs.2 (Or.inr (by linarith)))
      rw [h0, norm_zero] at hge2
      linarith
    let uS : C(Circle, Circle) :=
      normalizePlanarCircleMap (fun z : Circle ↦ circleNormalMap hL α hα hper hreg p z (-ρ₀))
        (by
          have heq : (fun z : Circle ↦ circleNormalMap hL α hα hper hreg p z (-ρ₀)) =
              fun z : Circle ↦ aC z - p + (-ρ₀) • nC z := by
            ext z; simp only [circleNormalMap_def]; dsimp only [aC, nC]; abel_nf
          rw [heq]
          exact (aC.continuous.sub continuous_const).add
            ((continuous_const : Continuous fun _ : Circle ↦ -ρ₀).smul nC.continuous))
        hFS_ne
    let u'Conj : C(Circle, Circle) :=
      ⟨fun z ↦ u' (Circle.conjHomeomorph z), u'.continuous.comp Circle.conjHomeomorph.continuous⟩
    let h'S : C(Circle, Circle) :=
      ContinuousMap.const Circle
          (unitCircleOfNeZero (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero)) *
        (Circle.conjHomeomorph : C(Circle, Circle))
    let k : C(Circle, Circle) := ⟨fun _ ↦ 1, continuous_const⟩
    have hu'Conj_deg : u'Conj.circleDegree = -u'.circleDegree := by
      have heq : u'Conj = u'.comp (Circle.conjHomeomorph : C(Circle, Circle)) := rfl
      rw [heq, ContinuousMap.circleDegree_comp, ContinuousMap.circleDegree_conjHomeomorph,
        mul_neg_one]
    have hu'Conj_rel : u'Conj.circleDegree = relCircleDegree u'Conj k := by
      rw [relCircleDegree_def]
      congr 1
      ext z
      simp [k]
    have hh'Sk : relCircleDegree h'S k = -1 := by
      rw [relCircleDegree_def]
      have hmul : h'S / k = h'S := by
        ext z
        change ((h'S z : Circle) : ℂ) / ((k z : Circle) : ℂ) = (h'S z : ℂ)
        simp [k]
      rw [hmul, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const,
        ContinuousMap.circleDegree_conjHomeomorph, zero_add]
    have hconj_val : ∀ s : ℝ, (Circle.conjHomeomorph (circleParam L s) : ℂ) =
        Real.cos (2 * π * s / L) - Real.sin (2 * π * s / L) * Complex.I := fun s ↦ by
      rw [Circle.coe_conjHomeomorph_apply, circleParam_def, Circle.coe_exp,
        Complex.exp_ofReal_mul_I, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    have hlem1S := lemma_one_relCircleDegree_proj_south hL hL γS hγS_cont hγS_per hγS_neg uS k
      u'Conj h'S
      (fun s ↦ by
        have hcyl_eq : euclideanFin2EquivComplex.symm
            (r • (Circle.conjHomeomorph (circleParam L s) : ℂ)) =
            cylinderToPlaneSouth L (γS s) := by
          rw [hconj_val s]
          ext i; fin_cases i <;>
            simp [cylinderToPlaneSouth_def, γS, r, -Complex.ofReal_cos, -Complex.ofReal_sin]
        have hu_arg : euclideanFin2EquivComplex.symm (uS (circleParam L s) : ℂ) =
            (‖planarNormalMap α p (γS s)‖⁻¹ : ℝ) • planarNormalMap α p (γS s) := by
          rw [coe_normalizePlanarCircleMap_apply, circleNormalMap_circleParam,
            map_smul, LinearIsometryEquiv.symm_apply_apply]
        have hV_eq : gS (r • (Circle.conjHomeomorph (circleParam L s) : ℂ)) =
            r * euclideanFin2EquivComplex
              (cylinderToPlaneSouthFDeriv L (γS s) (planarNormalMap α p (γS s))) := by
          dsimp only [gS]
          rw [hcyl_eq, southProjectedField_cylinderToPlaneSouth hL α hα hper hreg p
            (neg_lt_zero.2 hρ₀_pos), norm_cylinderToPlaneSouth, map_smul, Complex.real_smul]
          congr 1
          simp [γS, r]
        have hA_eq : cylinderToPlaneSouthFDeriv L (γS s)
            (euclideanFin2EquivComplex.symm (uS (circleParam L s) : ℂ)) =
            (‖planarNormalMap α p (γS s)‖⁻¹ : ℝ) •
              cylinderToPlaneSouthFDeriv L (γS s) (planarNormalMap α p (γS s)) := by
          rw [hu_arg, map_smul]
        change (u' (Circle.conjHomeomorph (circleParam L s)) : ℂ) = _
        rw [coe_normalizeCircleMap_apply, hV_eq, hA_eq, map_smul, norm_smul, norm_mul,
          Complex.norm_of_nonneg hr_pos.le,
          Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          euclideanFin2EquivComplex.norm_map,
          mul_inv, mul_inv, Complex.real_smul, Complex.real_smul]
        push_cast
        have hn1 : ‖planarNormalMap α p (γS s)‖ ≠ 0 := by
          have := hF_norm_gt s (-ρ₀) (le_abs.2 (Or.inr (show ρ₀ ≤ -(-ρ₀) by linarith)))
          linarith
        have hn2 : ‖cylinderToPlaneSouthFDeriv L (γS s) (planarNormalMap α p (γS s))‖ ≠ 0 := by
          rw [norm_ne_zero_iff]
          intro h0
          have hdet_ne := (det_cylinderToPlaneSouthFDeriv_pos hL (hγS_neg s)).ne'
          let e := clEquivOfDetNeZeroPole (cylinderToPlaneSouthFDeriv L (γS s)) hdet_ne
          have hF0 : planarNormalMap α p (γS s) = 0 := by
            calc
              planarNormalMap α p (γS s)
                = e.symm (e (planarNormalMap α p (γS s))) := (e.symm_apply_apply _).symm
              _ = e.symm 0 := congrArg e.symm h0
              _ = 0 := map_zero e.symm
          rw [hF0, norm_zero] at hn1; exact hn1 rfl
        field_simp [hr_pos.ne', hn1, hn2]
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, one_div,
          mul_inv_cancel₀ hn1, Complex.ofReal_one, one_mul])
      (fun s ↦ by
        have hk_arg : euclideanFin2EquivComplex.symm (k (circleParam L s) : ℂ) =
            EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
          ext i; fin_cases i <;> simp [k, EuclideanSpace.basisFun_apply]
        have hAe0 : cylinderToPlaneSouthFDeriv L (γS s) (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
            ((2 * π / L) * r) •
              WithLp.toLp 2 ![-Real.sin (2 * π * s / L), -Real.cos (2 * π * s / L)] := by
          ext i; fin_cases i <;>
            simp [cylinderToPlaneSouthFDeriv_apply, γS, r, EuclideanSpace.basisFun_apply]
        have hc_pos : 0 < (2 * π / L) * r := mul_pos (div_pos Real.two_pi_pos hL) hr_pos
        have hvec_norm : ‖(WithLp.toLp 2 ![-Real.sin (2 * π * s / L), -Real.cos (2 * π * s / L)] :
            EuclideanSpace ℝ (Fin 2))‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
            sq_abs]
          linear_combination Real.sin_sq_add_cos_sq (2 * π * s / L)
        rw [hk_arg, hAe0, norm_smul, Real.norm_of_nonneg hc_pos.le, hvec_norm, mul_one,
          map_smul, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one, one_mul]
        change (unitCircleOfNeZero (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero) : ℂ) *
            (Circle.conjHomeomorph (circleParam L s) : ℂ) = _
        rw [coe_unitCircleOfNeZero, norm_neg, norm_I, inv_one, one_smul, hconj_val s]
        apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin])
    have huSk : relCircleDegree uS k = uS.circleDegree := by
      rw [relCircleDegree_def]
      congr 1
      ext z
      simp [k]
    -- Homotopy from `uS` (`F_p / ‖F_p‖` at `-ρ₀`) to `-n` (`rotationIndex hL α hα hper hreg`)
    have huS_hom_neg_n : uS.circleDegree = rotationIndex hL α hα hper hreg := by
      rw [rotationIndex_eq_normal_degree hL α hα hper hreg]
      let nPosMap : C(Circle, Circle) :=
        periodicToCircle hL
          (normalizePlanarCircleMap (planarUnitNormal α)
            (continuous_planarUnitNormal hα hreg) (planarUnitNormal_ne_zero hreg))
          (normalizePlanarCircleMap _ _ _).continuous
          (periodic_normalizePlanarCircleMap _ _ (periodic_planarUnitNormal hα hper))
      let negNMap : C(Circle, Circle) := -nPosMap
      have hnegNMap_deg : negNMap.circleDegree = nPosMap.circleDegree :=
        ContinuousMap.circleDegree_neg nPosMap
      change uS.circleDegree = nPosMap.circleDegree
      rw [← hnegNMap_deg]
      refine circleDegree_eq_of_not_antipodal uS negNMap fun z ↦ ?_
      intro hant
      have hsum_zero : (uS z : ℂ) + (negNMap z : ℂ) = 0 := hant
      obtain ⟨s, rfl⟩ := circleParam_surjective hL z
      rw [coe_normalizePlanarCircleMap_apply, circleNormalMap_circleParam] at hsum_zero
      change (‖planarNormalMap α p (γS s)‖⁻¹ : ℝ) •
          euclideanFin2EquivComplex (planarNormalMap α p (γS s)) +
        (negNMap (circleParam L s) : ℂ) = 0 at hsum_zero
      have hnegN_s : (negNMap (circleParam L s) : ℂ) =
          -euclideanFin2EquivComplex (planarUnitNormal α s) := by
        change -(nPosMap (circleParam L s) : ℂ) = _
        dsimp only [nPosMap]
        rw [periodicToCircle_circleParam, coe_normalizePlanarCircleMap_apply,
          norm_planarUnitNormal (hreg s), inv_one, one_smul]
      rw [hnegN_s, ← map_neg] at hsum_zero
      have hvec_zero : (‖planarNormalMap α p (γS s)‖⁻¹ : ℝ) • planarNormalMap α p (γS s) +
          (-planarUnitNormal α s) = 0 :=
        euclideanFin2EquivComplex.injective (by simpa using hsum_zero)
      have hF_eq_pos : planarNormalMap α p (γS s) =
          ‖planarNormalMap α p (γS s)‖ • planarUnitNormal α s := by
        have hF_norm_ne : ‖planarNormalMap α p (γS s)‖ ≠ 0 := by
          have := hF_norm_gt s (-ρ₀) (le_abs.2 (Or.inr (show ρ₀ ≤ -(-ρ₀) by linarith)))
          linarith
        have h1 : (‖planarNormalMap α p (γS s)‖⁻¹ : ℝ) • planarNormalMap α p (γS s) =
            planarUnitNormal α s :=
          eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hvec_zero)
        calc
          planarNormalMap α p (γS s)
            = ‖planarNormalMap α p (γS s)‖ • ((‖planarNormalMap α p (γS s)‖⁻¹ : ℝ) •
                planarNormalMap α p (γS s)) := by
              rw [smul_smul, mul_inv_cancel₀ hF_norm_ne, one_smul]
          _ = ‖planarNormalMap α p (γS s)‖ • planarUnitNormal α s := by rw [h1]
      have hinner_n : inner ℝ (planarNormalMap α p (γS s)) (planarUnitNormal α s) =
          ‖planarNormalMap α p (γS s)‖ := by
        calc
          inner ℝ (planarNormalMap α p (γS s)) (planarUnitNormal α s)
            = inner ℝ (‖planarNormalMap α p (γS s)‖ • planarUnitNormal α s)
                (planarUnitNormal α s) := congrArg (fun v ↦ inner ℝ v _) hF_eq_pos
          _ = ‖planarNormalMap α p (γS s)‖ := by
              rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
                norm_planarUnitNormal (hreg s), one_pow, mul_one]
      have hinner_direct : inner ℝ (planarNormalMap α p (γS s)) (planarUnitNormal α s) =
          inner ℝ (α s - p) (planarUnitNormal α s) - ρ₀ := by
        simp only [planarNormalMap_apply, γS, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show α s + (-ρ₀) • planarUnitNormal α s - p =
          (α s - p) + (-ρ₀) • planarUnitNormal α s by abel, inner_add_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, norm_planarUnitNormal (hreg s),
          one_pow, mul_one]
        ring
      have habs_inner : |inner ℝ (α s - p) (planarUnitNormal α s)| ≤ Mα := by
        calc
          |inner ℝ (α s - p) (planarUnitNormal α s)|
            ≤ ‖α s - p‖ * ‖planarUnitNormal α s‖ := abs_real_inner_le_norm _ _
          _ = ‖α s - p‖ := by rw [norm_planarUnitNormal (hreg s), mul_one]
          _ ≤ Mα := by
            have := hMα_le (circleParam L s)
            simpa [aC, periodicToCircle_circleParam] using this
      have hle_max : Mα ≤ max Mα 0 := le_max_left Mα 0
      have hneg_lt := abs_le.1 habs_inner
      dsimp [ρ₀] at hinner_direct
      change inner ℝ (planarNormalMap α p (γS s)) (planarUnitNormal α s) =
        inner ℝ (α s - p) (planarUnitNormal α s) - (max Mα 0 + 2) at hinner_direct
      linarith [norm_nonneg (planarNormalMap α p (γS s))]
    have hneg_eq : -u'.circleDegree = rotationIndex hL α hα hper hreg + (-1) := by
      rw [← hu'Conj_deg, hu'Conj_rel, lemma_one_relCircleDegree_add u'Conj k h'S, hlem1S, huSk,
        huS_hom_neg_n, hh'Sk]
    linarith
  exact ⟨hiN, hiS⟩

end TheoremTwoPoleIndices

end Papers.arxiv_2209_04279
