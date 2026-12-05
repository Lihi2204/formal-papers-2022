module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Bor, Connor Jackman, Serge Tabachnikov,
   "Bicycling geodesics are Kirchhoff rods", arXiv:2208.11242, https://arxiv.org/abs/2208.11242,
   DOI: https://doi.org/10.1088/1361-6544/acd613. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11242.Defs
public import Papers.arxiv_2208_11242.KirchhoffMagnetic
public import Papers.arxiv_2208_11242.Normality
public import Papers.arxiv_2208_11242.SubRiemannian

import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.Gronwall

/-!
# Main Theorem and Symmetries of Bicycle Geodesics (§1–§2, §3.1)

Formalization of `thm:main` (Parts (a), (b), (c)), rigid-motion covariance, and reflection
symmetries (`prop:ref`) of Gil Bor, Connor Jackman, and Serge Tabachnikov,
*"Bicycling geodesics are Kirchhoff rods"* (`arXiv:2208.11242`,
`DOI: 10.1088/1361-6544/acd613`), under standard Lean axioms. Geometric properties from
Sections 3.1–3.4 live in `Papers/arxiv_2208_11242/Properties.lean`.
-/

namespace Papers.arxiv_2208_11242

open Filter MeasureTheory Set InnerProductGeometry
open scoped ContDiff EuclideanSpace RealInnerProductSpace Topology

public section

/-! ### 1. Unified Main Theorem (`thm:main`, `main.tex:231-267`) -/

section MainTheorem

/-- **Theorem 1(a)** (`main.tex:233`): for `n ≥ 3`, both the front and back tracks of every
unit-speed `C²` bicycle geodesic in `ℝ^n` lie in an affine subspace of dimension at most `3`. -/
theorem thm_main_a {n : ℕ} (hn : 3 ≤ n) {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    (hunit : IsUnitSpeedBicyclePath x v) (hgeo : IsBicycleGeodesic x v) :
    ∃ S : AffineSubspace ℝ (BikeSpace n), Module.finrank ℝ S.direction ≤ 3 ∧
      ∀ t : ℝ, x t ∈ S ∧ backCurve x v t ∈ S := by
  obtain ⟨p, r, hham⟩ := all_bicycle_geodesics_are_normal (by omega) hunit hgeo
  obtain ⟨hfin, hmem⟩ := mem_affineSpan_of_isNormalBikeHam hham
  let W := Submodule.span ℝ ({deriv x 0, (v 0 : BikeSpace n), p 0} : Set (BikeSpace n))
  let S : AffineSubspace ℝ (BikeSpace n) := AffineSubspace.mk' (x 0) W
  have hS_dir : S.direction = W := AffineSubspace.direction_mk' _ _
  refine ⟨S, hS_dir ▸ hfin, fun t ↦ ?_⟩
  have ht := hmem t
  refine ⟨AffineSubspace.mem_mk'.mpr ht.2.2.2.2.1, ?_⟩
  rw [backCurve_apply]
  exact AffineSubspace.mem_mk'.mpr ht.2.2.2.2.2

/-- **Theorem 1(b)** (`main.tex:236-247`): every unit-speed `C²` bicycle geodesic front track
in `ℝ³` is either a straight line or admits a global analytic signed Frenet–Serret frame
`(N, B, κ, τ)` and parameters `a ≥ 0, b ∈ ℝ` solving `bikeGeodesicODE` and the repaired
Kirchhoff rod equations `kirchhoffRodODE` under `kirchhoffRodParams a b`. -/
theorem thm_main_b {x : ℝ → EuclideanR3} {v : ℝ → BikeSphere 3}
    (hunit : IsUnitSpeedBicyclePath x v) (hgeo : IsBicycleGeodesic x v) :
    (∃ x₀ u : EuclideanR3, ‖u‖ = 1 ∧ ∀ t : ℝ, x t = x₀ + t • u) ∨
      ∃ N B : ℝ → EuclideanR3, ∃ κ τ : ℝ → ℝ, ∃ a b : ℝ, 0 ≤ a ∧
        AnalyticOnNhd ℝ N univ ∧ AnalyticOnNhd ℝ B univ ∧
        AnalyticOnNhd ℝ κ univ ∧ AnalyticOnNhd ℝ τ univ ∧
        IsSignedFrenetFrame x (deriv x) N B κ τ ∧
        bikeGeodesicODE κ τ a b univ ∧
        let q := kirchhoffRodParams a b
        kirchhoffRodODE κ τ q.1 q.2.1 q.2.2.1 q.2.2.2 univ := by
  obtain ⟨p, r, hham⟩ := all_bicycle_geodesics_are_normal (by omega) hunit hgeo
  have hspd := (isUnitSpeedBicyclePath_iff.mp hunit).2
  rcases isNormalBikeHam_line_or_kirchhoffRod hham hspd with hline | ⟨N, B, κ, τ, hN, hB, hκ, hτ,
    hf, hbg, hkr⟩
  · exact Or.inl hline
  · exact Or.inr ⟨N, B, κ, τ, √(‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2),
      tripleProduct3 (p 0) (v 0) (deriv x 0), Real.sqrt_nonneg _, hN, hB, hκ, hτ, hf, hbg, hkr⟩

/-- **Theorem 1(c)** (`main.tex:252-267`): a unit-speed bicycle path `(x, v)` in `ℝ³` is a
bicycle geodesic if and only if its front track is a unit circle around `x(0) - v(0)` with
constant back wheel or a Killing magnetic trajectory `IsKillingMagTrajectory x x₁ p₀ δ`. -/
theorem thm_main_c {x : ℝ → EuclideanR3} {v : ℝ → BikeSphere 3}
    (hunit : IsUnitSpeedBicyclePath x v) :
    IsBicycleGeodesic x v ↔
      (IsUnitCircleTrack x (backCurve x v 0) ∧ ∀ t : ℝ, backCurve x v t = backCurve x v 0) ∨
        (∃ p₀ : EuclideanR3, p₀ ≠ 0 ∧ ⟪(v 0 : EuclideanR3), deriv x 0 - p₀⟫ = 0 ∧
          IsKillingMagTrajectory x (backCurve x v 0 +
            ‖p₀‖ ^ (-2 : ℤ) • cross3 (cross3 (deriv x 0) (v 0 : EuclideanR3)) p₀)
            p₀ (⟪cross3 (deriv x 0) (v 0 : EuclideanR3), p₀⟫ / ‖p₀‖ ^ 2) ∧
          let b := tripleProduct3 p₀ (v 0 : EuclideanR3) (deriv x 0)
          let a := √(‖p₀‖ ^ 2 - b ^ 2)
          a ^ 2 + b ^ 2 = ‖p₀‖ ^ 2 ∧
            b = -⟪cross3 (deriv x 0) (v 0 : EuclideanR3), p₀⟫) := by
  have hspd := (isUnitSpeedBicyclePath_iff.mp hunit).2
  constructor
  · intro hgeo
    obtain ⟨p, r, hham⟩ := all_bicycle_geodesics_are_normal (by omega) hunit hgeo
    rcases (isNormalBikeHam_unitSpeed_iff_unitCircle_or_isKillingMagTrajectory hunit).mp
        ⟨p, r, hham⟩ with hcirc | ⟨p₀, hp₀, hinit, hmag⟩
    · exact Or.inl hcirc
    · obtain ⟨p', r', hham', hp'_eq⟩ :=
        (isNormalBikeHam_nonzero_p_iff_isKillingMagTrajectory hunit hp₀).mpr ⟨hinit, hmag⟩
      have hab : |tripleProduct3 p₀ (v 0 : EuclideanR3) (deriv x 0)| ≤ ‖p₀‖ := by
        simpa [hp'_eq] using abs_b_le_norm_p_of_isNormalBikeHam hham' hspd
      have hsq : 0 ≤ ‖p₀‖ ^ 2 - tripleProduct3 p₀ (v 0 : EuclideanR3) (deriv x 0) ^ 2 :=
        sub_nonneg.mpr <|
          (sq_abs (tripleProduct3 p₀ (v 0 : EuclideanR3) (deriv x 0))).symm ▸
            pow_le_pow_left₀ (abs_nonneg _) hab 2
      refine Or.inr ⟨p₀, hp₀, hinit, hmag, ?_, b_eq_neg_inner_cross3_p x v p₀⟩
      rw [Real.sq_sqrt hsq]; ring
  · rintro (hcirc | ⟨p₀, hp₀, hinit, hmag, _⟩)
    · obtain ⟨p, r, hham⟩ :=
        (isNormalBikeHam_unitSpeed_iff_unitCircle_or_isKillingMagTrajectory hunit).mpr
          (Or.inl hcirc)
      exact isNormalBikeHam_isBicycleGeodesic hham fun h0 ↦ by
        have h1 := hspd 0
        rw [isNormalBikeHam_deriv_x hham 0, h0, norm_zero] at h1
        exact one_ne_zero h1.symm
    · obtain ⟨p, r, hham⟩ :=
        (isNormalBikeHam_unitSpeed_iff_unitCircle_or_isKillingMagTrajectory hunit).mpr
          (Or.inr ⟨p₀, hp₀, hinit, hmag⟩)
      exact isNormalBikeHam_isBicycleGeodesic hham fun h0 ↦ by
        have h1 := hspd 0
        rw [isNormalBikeHam_deriv_x hham 0, h0, norm_zero] at h1
        exact one_ne_zero h1.symm

end MainTheorem

/-! ### 2. Reflection Symmetry (`prop:ref`, `main.tex:781-785`) -/

section Reflection

private def reflectCoord0 : EuclideanR3 ≃ₗᵢ[ℝ] EuclideanR3 where
  toFun z := WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then -z i else z i
  invFun z := WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then -z i else z i
  map_add' x y := by
    ext i; fin_cases i <;> simp [PiLp.add_apply]; ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp [PiLp.smul_apply]
  left_inv x := by
    ext i; fin_cases i <;> simp
  right_inv x := by
    ext i; fin_cases i <;> simp
  norm_map' x := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

private lemma det_reflectCoord0 : reflectCoord0.toLinearMap.det = -1 := by
  let b : Module.Basis (Fin 3) ℝ EuclideanR3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hm : LinearMap.toMatrix b b reflectCoord0.toLinearMap =
      Matrix.diagonal ![-1, 1, 1] := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    fin_cases i <;> fin_cases j <;> simp [reflectCoord0, EuclideanSpace.single]
  rw [hm, Matrix.det_diagonal, Fin.prod_univ_three]
  norm_num

private lemma cross3_reflectCoord0 (u w : EuclideanR3) :
    cross3 (reflectCoord0 u) (reflectCoord0 w) = -(reflectCoord0 (cross3 u w)) := by
  ext i
  fin_cases i <;>
    simp [-ofLp_cross3, PiLp.neg_apply, reflectCoord0,
      cross3_apply_zero, cross3_apply_one, cross3_apply_two] <;>
    ring

private lemma reflectCoord0_invol (z : EuclideanR3) : reflectCoord0 (reflectCoord0 z) = z := by
  ext i; fin_cases i <;> simp [reflectCoord0]

private lemma cross3_linearIsometryEquiv_of_det_neg_one {L : EuclideanR3 ≃ₗᵢ[ℝ] EuclideanR3}
    (hdet : L.toLinearMap.det = -1) (u w : EuclideanR3) :
    cross3 (L u) (L w) = -(L (cross3 u w)) := by
  let L₁ : EuclideanR3 ≃ₗᵢ[ℝ] EuclideanR3 := L.trans reflectCoord0
  have hdet₁ : L₁.toLinearMap.det = 1 := by
    have hcomp : L₁.toLinearMap = reflectCoord0.toLinearMap.comp L.toLinearMap := rfl
    rw [hcomp, LinearMap.det_comp, det_reflectCoord0, hdet]; ring
  have h1 := cross3_linearIsometryEquiv_of_det_one hdet₁ u w
  have hL : ∀ z : EuclideanR3, L z = reflectCoord0 (L₁ z) := fun z ↦ by
    dsimp [L₁]; exact (reflectCoord0_invol (L z)).symm
  rw [hL u, hL w, cross3_reflectCoord0, h1, hL (cross3 u w)]

private lemma det_affinePointReflection (x₀ : EuclideanR3) :
    (AffineIsometryEquiv.pointReflection ℝ x₀).linearIsometryEquiv.toLinearMap.det = -1 := by
  have hlin : (AffineIsometryEquiv.pointReflection ℝ x₀).linearIsometryEquiv.toLinearMap =
      (-1 : ℝ) • LinearMap.id := by
    ext z i
    have hpt : (AffineIsometryEquiv.pointReflection ℝ x₀).linearIsometryEquiv z = -z := by
      have hv := (AffineIsometryEquiv.pointReflection ℝ x₀).map_vadd x₀ z
      simp only [vadd_eq_add, AffineIsometryEquiv.pointReflection_apply, vsub_eq_sub] at hv
      have := congrArg (· - x₀) hv
      have h1 : x₀ - (z + x₀) + x₀ - x₀ = -z := by abel
      have h2 : (AffineIsometryEquiv.pointReflection ℝ x₀).linearIsometryEquiv z +
          (x₀ - x₀ + x₀) - x₀ =
          (AffineIsometryEquiv.pointReflection ℝ x₀).linearIsometryEquiv z := by abel
      rw [h1, h2] at this
      exact this.symm
    simp [hpt]
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

/-- **Affine isometry covariance of normal Hamiltonian lifts (`eq:ham`)**: any affine isometry
`e : EuclideanR3 ≃ᵃⁱ[ℝ] EuclideanR3` maps a normal solution `(x, v, p, r)` to `(e ∘ x, L ∘ v,
L ∘ p, L ∘ r)` with the same front speed. -/
theorem isNormalBikeHam_affineIsometryEquiv (e : EuclideanR3 ≃ᵃⁱ[ℝ] EuclideanR3)
    {x v p r : ℝ → EuclideanR3} (h : IsNormalBikeHam x v p r) :
    let L := e.linearIsometryEquiv
    IsNormalBikeHam (fun t ↦ e (x t)) (fun t ↦ L (v t)) (fun t ↦ L (p t)) (fun t ↦ L (r t)) ∧
      ∀ t : ℝ, deriv (fun s ↦ e (x s)) t = L (deriv x t) ∧ ‖deriv (fun s ↦ e (x s)) t‖ =
        ‖deriv x t‖ := by
  intro L
  have h' := isNormalBikeHam_iff.mp h
  have hLin : (e : EuclideanR3 → EuclideanR3) = fun y ↦ L y + e 0 := funext fun y ↦ by
    simpa [L, vadd_eq_add, AffineIsometryEquiv.linear_eq_linear_isometry] using
      e.toAffineMap.map_vadd (0 : EuclideanR3) y
  let Lc := L.toContinuousLinearMap
  have hdx : ∀ t : ℝ, deriv (fun s ↦ e (x s)) t = L (deriv x t) := fun t ↦ by
    rw [hLin]
    exact ((Lc.hasFDerivAt.comp_hasDerivAt t
      (h'.1.differentiable one_ne_zero t).hasDerivAt).add_const (e 0)).deriv
  refine ⟨isNormalBikeHam_iff.mpr ⟨(by rw [hLin]; exact Lc.contDiff.add contDiff_const :
      ContDiff ℝ 1 (e : EuclideanR3 → EuclideanR3)).comp h'.1, Lc.contDiff.comp h'.2.1,
      Lc.contDiff.comp h'.2.2.1, Lc.contDiff.comp h'.2.2.2.1, fun t ↦ ?_⟩,
      fun t ↦ ⟨hdx t, by rw [hdx t, L.norm_map]⟩⟩
  obtain ⟨hv, hrv, hx_d, hv_d, hp_d, hr_d⟩ := h'.2.2.2.2 t
  have hx_e : HasDerivAt (fun s ↦ e (x s)) (L (p t) + L (r t)) t := by
    rw [hLin]
    exact ((Lc.hasFDerivAt.comp_hasDerivAt t hx_d).add_const (e 0)).congr_deriv
      (by simp [Lc, map_add])
  have hv_e : HasDerivAt (fun s ↦ L (v s)) (L (p t) + L (r t) - ⟪L (v t), L (p t)⟫ • L (v t)) t :=
    (Lc.hasFDerivAt.comp_hasDerivAt t hv_d).congr_deriv (by
      simp [Lc, map_sub, map_add, map_smul, L.inner_map_map])
  have hp_e : HasDerivAt (fun s ↦ L (p s)) 0 t :=
    (Lc.hasFDerivAt.comp_hasDerivAt t hp_d).congr_deriv (by simp [Lc])
  have hr_e : HasDerivAt (fun s ↦ L (r s))
      (⟪L (v t), L (p t)⟫ • L (r t) - ⟪L (r t), L (r t) + L (p t)⟫ • L (v t)) t :=
    (Lc.hasFDerivAt.comp_hasDerivAt t hr_d).congr_deriv (by
      rw [← L.map_add (r t) (p t), L.inner_map_map, L.inner_map_map]
      simp [Lc, map_sub, map_smul])
  exact ⟨by rw [L.norm_map, hv], by rw [L.inner_map_map, hrv], hx_e, hv_e, hp_e, hr_e⟩

/-- **Proposition `prop:ref` (general orientation-reversing isometry, `main.tex:781-785`)**:
any orientation-reversing affine isometry `e` (`det = -1`) transforms a unit-speed normal
bicycle geodesic `(x, v, p, r)` with signed Frenet frame `(T, N, B, κ, τ)` and parameters
`(a, b)` into `(e ∘ x, L ∘ v, L ∘ p, L ∘ r)` with signed Frenet frame
`(L ∘ T, L ∘ N, -(L ∘ B), κ, -τ)` and parameters `(a, -b)`. -/
theorem prop_ref_of_det_neg_one (e : EuclideanR3 ≃ᵃⁱ[ℝ] EuclideanR3)
    (hdet : e.linearIsometryEquiv.toLinearMap.det = -1)
    {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hnl : IsNonLinearCurve x) (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    {a : ℝ} (ha : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2) :
    let L := e.linearIsometryEquiv
    let b := tripleProduct3 (p 0) (v 0) (deriv x 0)
    IsNormalBikeHam (fun t ↦ e (x t)) (fun t ↦ L (v t)) (fun t ↦ L (p t)) (fun t ↦ L (r t)) ∧
      (∀ t : ℝ, ‖deriv (fun s ↦ e (x s)) t‖ = 1) ∧
      IsSignedFrenetFrame (fun t ↦ e (x t)) (deriv (fun t ↦ e (x t)))
        (fun t ↦ L (N t)) (fun t ↦ -(L (B t))) κ (fun t ↦ -τ t) ∧
      tripleProduct3 (L (p 0)) (L (v 0)) (deriv (fun s ↦ e (x s)) 0) = -b ∧
      a ^ 2 = ‖L (p 0)‖ ^ 2 -
        tripleProduct3 (L (p 0)) (L (v 0)) (deriv (fun s ↦ e (x s)) 0) ^ 2 ∧
      bikeGeodesicODE κ (fun t ↦ -τ t) a (-b) univ := by
  intro L b
  obtain ⟨hham_e, hdx_e⟩ := isNormalBikeHam_affineIsometryEquiv e h
  have hspd_e : ∀ t : ℝ, ‖deriv (fun s ↦ e (x s)) t‖ = 1 := fun t ↦ by
    rw [(hdx_e t).2, hspd t]
  let Lc := L.toContinuousLinearMap
  have hLin : (e : EuclideanR3 → EuclideanR3) = fun y ↦ L y + e 0 := funext fun y ↦ by
    simpa [L, vadd_eq_add, AffineIsometryEquiv.linear_eq_linear_isometry] using
      e.toAffineMap.map_vadd (0 : EuclideanR3) y
  have hf_e : IsSignedFrenetFrame (fun t ↦ e (x t)) (deriv (fun t ↦ e (x t)))
      (fun t ↦ L (N t)) (fun t ↦ -(L (B t))) κ (fun t ↦ -τ t) := by
    rw [isSignedFrenetFrame_iff]
    intro t
    obtain ⟨hfr, hx_d, hT_d, hN_d, hB_d⟩ := isSignedFrenetFrame_iff.mp hf t
    have hfr_e : IsRightHandedFrame3 (deriv (fun s ↦ e (x s)) t) (L (N t)) (-(L (B t))) := by
      rw [(hdx_e t).1, isRightHandedFrame3_iff]
      refine ⟨by rw [L.norm_map, hfr.norm_t], by rw [L.norm_map, hfr.norm_n],
        by rw [L.inner_map_map, hfr.inner_t_n], ?_⟩
      rw [cross3_linearIsometryEquiv_of_det_neg_one hdet, hfr.cross3_t_n]
    have hdx_eq : deriv (fun s ↦ e (x s)) = fun s ↦ L (deriv x s) := funext fun s ↦ (hdx_e s).1
    refine ⟨hfr_e, ?_, ?_, ?_, ?_⟩
    · rw [(hdx_e t).1]
      exact (((Lc.hasFDerivAt.comp_hasDerivAt t hx_d).add_const (e 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; exact congrFun hLin (x s))).congr_deriv rfl
    · rw [hdx_eq]
      exact (Lc.hasFDerivAt.comp_hasDerivAt t hT_d).congr_deriv (by simp [Lc, map_smul])
    · exact (Lc.hasFDerivAt.comp_hasDerivAt t hN_d).congr_deriv (by
        simp [Lc, hdx_eq, map_add, map_neg, map_smul, smul_neg, neg_smul])
    · exact ((Lc.hasFDerivAt.comp_hasDerivAt t hB_d).neg).congr_deriv (by
        simp [Lc, map_neg, map_smul, neg_smul])
  have hb_e : tripleProduct3 (L (p 0)) (L (v 0)) (deriv (fun s ↦ e (x s)) 0) = -b := by
    rw [(hdx_e 0).1, tripleProduct3_def, cross3_linearIsometryEquiv_of_det_neg_one hdet,
      inner_neg_right, L.inner_map_map, ← tripleProduct3_def]
  have ha_e : a ^ 2 = ‖L (p 0)‖ ^ 2 -
      tripleProduct3 (L (p 0)) (L (v 0)) (deriv (fun s ↦ e (x s)) 0) ^ 2 := by
    rw [hb_e, neg_sq, L.norm_map, ha]
  have hnl_e : IsNonLinearCurve (fun t ↦ e (x t)) := by
    rw [isNonLinearCurve_iff] at hnl ⊢
    rintro ⟨x₀, u, hu⟩
    apply hnl
    refine ⟨e.symm x₀, L.symm u, fun t ↦ ?_⟩
    obtain ⟨s, hs⟩ := hu t
    refine ⟨s, ?_⟩
    have h1 := congrArg e.symm hs
    simp only [AffineIsometryEquiv.symm_apply_apply] at h1
    rw [h1, e.symm_apply_eq.mpr (by
      simpa [L, vadd_eq_add, AffineIsometryEquiv.linear_eq_linear_isometry, add_comm] using
        (e.map_vadd (e.symm x₀) (s • L.symm u)).symm)]
  have hode := bikeGeodesicODE_of_isSignedFrenetFrame hham_e hspd_e hnl_e hf_e ha_e
  rw [hb_e] at hode
  exact ⟨hham_e, hspd_e, hf_e, hb_e, ha_e, hode⟩

private lemma det_euclideanReflection (S : AffineSubspace ℝ EuclideanR3) [Nonempty S]
    (hdim : Module.finrank ℝ S.direction = 2) :
    (EuclideanGeometry.reflection S).linearIsometryEquiv.toLinearMap.det = -1 := by
  have hdir : (EuclideanGeometry.reflection S).linearIsometryEquiv = S.direction.reflection := by
    ext z i
    have p₀ : S := Classical.arbitrary S
    have hv := (EuclideanGeometry.reflection S).map_vadd (p₀ : EuclideanR3) z
    have h1 : (EuclideanGeometry.reflection S).linearIsometryEquiv z =
        (EuclideanGeometry.reflection S) (z +ᵥ (p₀ : EuclideanR3)) -ᵥ
          (EuclideanGeometry.reflection S) (p₀ : EuclideanR3) := by
      rw [hv, vadd_vsub]
    rw [h1, EuclideanGeometry.reflection_apply, EuclideanGeometry.reflection_apply]
    simp [vsub_eq_sub, vadd_eq_add]
  have horth : Module.finrank ℝ S.directionᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S.direction
    rw [finrank_euclideanSpace_fin] at hsum; omega
  rw [hdir, Submodule.det_reflection, horth, pow_one]

/-- **Proposition `prop:ref` for plane reflections (`main.tex:781-785`)**: reflection across
any affine plane `S` (`dim S = 2`) in `ℝ³` preserves normal bicycle geodesics while sending
`(κ, τ) ↦ (κ, -τ)` and `(a, b) ↦ (a, -b)`. -/
theorem prop_ref_plane (S : AffineSubspace ℝ EuclideanR3) [Nonempty S]
    (hdim : Module.finrank ℝ S.direction = 2)
    {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hnl : IsNonLinearCurve x) (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    {a : ℝ} (ha : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2) :
    let e := EuclideanGeometry.reflection S
    IsNormalBikeHam (e ∘ x) (e.linearIsometryEquiv ∘ v) (e.linearIsometryEquiv ∘ p)
      (e.linearIsometryEquiv ∘ r) ∧
      (∀ t : ℝ, ‖deriv (e ∘ x) t‖ = 1) ∧
      IsSignedFrenetFrame (e ∘ x) (deriv (e ∘ x))
        (e.linearIsometryEquiv ∘ N) (fun t ↦ -(e.linearIsometryEquiv (B t))) κ (-τ) ∧
      tripleProduct3 (e.linearIsometryEquiv (p 0)) (e.linearIsometryEquiv (v 0))
        (deriv (e ∘ x) 0) = -tripleProduct3 (p 0) (v 0) (deriv x 0) ∧
      bikeGeodesicODE κ (-τ) a (-tripleProduct3 (p 0) (v 0) (deriv x 0)) univ := by
  have hp := prop_ref_of_det_neg_one (EuclideanGeometry.reflection S)
    (det_euclideanReflection S hdim) h hspd hnl hf ha
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2⟩

/-- **Proposition `prop:ref` for point reflections (`main.tex:781-785`)**: reflection across
any point `x₀ ∈ ℝ³` preserves normal bicycle geodesics while sending `(κ, τ) ↦ (κ, -τ)` and
`(a, b) ↦ (a, -b)`. -/
theorem prop_ref_point (x₀ : EuclideanR3)
    {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hnl : IsNonLinearCurve x) (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    {a : ℝ} (ha : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2) :
    let e := AffineIsometryEquiv.pointReflection ℝ x₀
    IsNormalBikeHam (e ∘ x) (e.linearIsometryEquiv ∘ v) (e.linearIsometryEquiv ∘ p)
      (e.linearIsometryEquiv ∘ r) ∧
      (∀ t : ℝ, ‖deriv (e ∘ x) t‖ = 1) ∧
      IsSignedFrenetFrame (e ∘ x) (deriv (e ∘ x))
        (e.linearIsometryEquiv ∘ N) (fun t ↦ -(e.linearIsometryEquiv (B t))) κ (-τ) ∧
      tripleProduct3 (e.linearIsometryEquiv (p 0)) (e.linearIsometryEquiv (v 0))
        (deriv (e ∘ x) 0) = -tripleProduct3 (p 0) (v 0) (deriv x 0) ∧
      bikeGeodesicODE κ (-τ) a (-tripleProduct3 (p 0) (v 0) (deriv x 0)) univ := by
  have hp := prop_ref_of_det_neg_one (AffineIsometryEquiv.pointReflection ℝ x₀)
    (det_affinePointReflection x₀) h hspd hnl hf ha
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2⟩

end Reflection

/-! ### 3. Global Initial-Value Existence and Parameter Realization (Lemma L795) -/

section InitialValue

private noncomputable def rawBikeVRField (p₀ : EuclideanR3) (z : EuclideanR3 × EuclideanR3) :
    EuclideanR3 × EuclideanR3 :=
  (p₀ + z.2 - ⟪z.1, p₀⟫ • z.1, ⟪z.1, p₀⟫ • z.2 - ⟪z.2, z.2 + p₀⟫ • z.1)

private lemma contDiff_rawBikeVRField (p₀ : EuclideanR3) :
    ContDiff ℝ 1 (rawBikeVRField p₀) := by
  have hf1 : ContDiff ℝ 1 (fun z : EuclideanR3 × EuclideanR3 ↦ z.1) := contDiff_fst
  have hf2 : ContDiff ℝ 1 (fun z : EuclideanR3 × EuclideanR3 ↦ z.2) := contDiff_snd
  have hp : ContDiff ℝ 1 (fun _ : EuclideanR3 × EuclideanR3 ↦ p₀) := contDiff_const
  exact ((hp.add hf2).sub ((hf1.inner ℝ hp).smul hf1)).prodMk
    (((hf1.inner ℝ hp).smul hf2).sub ((hf2.inner ℝ (hf2.add hp)).smul hf1))

/-- Global existence of solutions to `IsNormalBikeHam` on `ℝ` from admissible initial data
`(x₀, v₀, p₀, r₀)` with `‖v₀‖ = 1`, `⟪r₀, v₀⟫ = 0`, and `‖p₀ + r₀‖ = 1`. -/
theorem exists_isNormalBikeHam_of_initial (x₀ v₀ p₀ r₀ : EuclideanR3)
    (hv₀ : ‖v₀‖ = 1) (hrv₀ : ⟪r₀, v₀⟫ = 0) (hspd₀ : ‖p₀ + r₀‖ = 1) :
    ∃ x : ℝ → EuclideanR3, ∃ v : ℝ → BikeSphere 3, ∃ p r : ℝ → EuclideanR3,
      IsNormalBikeHam x (fun t ↦ (v t : EuclideanR3)) p r ∧
      IsUnitSpeedBicyclePath x v ∧ IsBicycleGeodesic x v ∧
      x 0 = x₀ ∧ (v 0 : EuclideanR3) = v₀ ∧ p 0 = p₀ ∧ r 0 = r₀ := by
  let R2 : ℝ := 2 + (1 + ‖p₀‖) ^ 2
  let sqN : EuclideanR3 × EuclideanR3 → ℝ := fun z ↦ ⟪z.1, z.1⟫ + ⟪z.2, z.2⟫
  let ψ : EuclideanR3 × EuclideanR3 → ℝ := fun z ↦ Real.smoothTransition (R2 - sqN z)
  let field : EuclideanR3 × EuclideanR3 → EuclideanR3 × EuclideanR3 :=
    fun z ↦ ψ z • rawBikeVRField p₀ z
  have hsqN_cd : ContDiff ℝ 1 sqN :=
    (contDiff_fst.inner ℝ contDiff_fst).add (contDiff_snd.inner ℝ contDiff_snd)
  have hψ_cd : ContDiff ℝ 1 ψ :=
    (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.sub hsqN_cd)
  have hfield_cd : ContDiff ℝ 1 field := hψ_cd.smul (contDiff_rawBikeVRField p₀)
  have hsupp : Function.support field ⊆
      Metric.closedBall (0 : EuclideanR3 × EuclideanR3) (R2 + 1) := by
    intro z hz
    by_contra hnb
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnb
    have hsq_ge : R2 ≤ sqN z := by
      have hmax : R2 + 1 ≤ max ‖z.1‖ ‖z.2‖ := by simpa [Prod.norm_def] using hnb.le
      have hR2_pos : 0 < R2 := by dsimp [R2]; positivity
      have hsq : (R2 + 1) ^ 2 ≤ ‖z.1‖ ^ 2 + ⟪z.2, z.2⟫ := by
        rcases le_max_iff.mp hmax with h1 | h2
        · have h1sq : (R2 + 1) ^ 2 ≤ ‖z.1‖ ^ 2 := by nlinarith
          linarith [real_inner_self_nonneg (x := z.2)]
        · have h2sq : (R2 + 1) ^ 2 ≤ ‖z.2‖ ^ 2 := by nlinarith
          rw [real_inner_self_eq_norm_sq]
          linarith [sq_nonneg ‖z.1‖]
      dsimp [sqN]; rw [real_inner_self_eq_norm_sq]
      nlinarith
    have hψ0 : ψ z = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hsq_ge)
    exact hz (by simp [field, hψ0])
  have hcomp : HasCompactSupport field :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R2 + 1)) hsupp
  obtain ⟨K, hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcomp hfield_cd one_ne_zero
  let z := ODE.globalSolution field hLip (v₀, r₀)
  let vE : ℝ → EuclideanR3 := fun t ↦ (z t).1
  let r : ℝ → EuclideanR3 := fun t ↦ (z t).2
  let p : ℝ → EuclideanR3 := fun _ ↦ p₀
  have hz0 : z 0 = (v₀, r₀) := ODE.globalSolution_zero field hLip _
  have hz_der : ∀ t : ℝ, HasDerivAt z (field (z t)) t := ODE.hasDerivAt_globalSolution field hLip _
  have hv_der : ∀ t : ℝ, HasDerivAt vE (ψ (z t) • (p₀ + r t - ⟪vE t, p₀⟫ • vE t)) t :=
    fun t ↦ ((ContinuousLinearMap.fst ℝ EuclideanR3 EuclideanR3).hasFDerivAt.comp_hasDerivAt t
      (hz_der t)).congr_deriv rfl
  have hr_der : ∀ t : ℝ, HasDerivAt r (ψ (z t) • (⟪vE t, p₀⟫ • r t - ⟪r t, r t + p₀⟫ • vE t)) t :=
    fun t ↦ ((ContinuousLinearMap.snd ℝ EuclideanR3 EuclideanR3).hasFDerivAt.comp_hasDerivAt t
      (hz_der t)).congr_deriv rfl
  let φ : ℝ → ℝ × ℝ := fun t ↦ (⟪vE t, vE t⟫ - 1, ⟪r t, vE t⟫)
  let B : ℝ := √R2
  let K' : ℝ := 2 * (1 + B * ‖p₀‖ + B * (B + ‖p₀‖) + 1)
  have hK'_nn : 0 ≤ K' := by positivity
  have hφ_der : ∀ t : ℝ, HasDerivAt φ
      (2 * ψ (z t) * (φ t).2 - 2 * ψ (z t) * ⟪vE t, p₀⟫ * (φ t).1,
        -(ψ (z t) * ⟪r t, r t + p₀⟫ * (φ t).1)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ ⟪vE s, vE s⟫ - 1)
        (2 * ψ (z t) * ⟪r t, vE t⟫ - 2 * ψ (z t) * ⟪vE t, p₀⟫ * (⟪vE t, vE t⟫ - 1)) t := by
      refine (((hv_der t).inner ℝ (hv_der t)).sub (hasDerivAt_const t (1 : ℝ))).congr_deriv ?_
      simp only [conj_trivial, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
        inner_add_left, inner_add_right, real_inner_comm (vE t) (p₀), real_inner_comm (vE t) (r t),
        sub_zero]
      ring
    have h2 : HasDerivAt (fun s ↦ ⟪r s, vE s⟫)
        (-(ψ (z t) * ⟪r t, r t + p₀⟫ * (⟪vE t, vE t⟫ - 1))) t := by
      refine ((hr_der t).inner ℝ (hv_der t)).congr_deriv ?_
      simp only [conj_trivial, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
        inner_add_right, real_inner_comm (vE t) (r t), add_comm (r t) p₀]
      ring
    exact h1.prodMk h2
  have hφ_zero : ∀ t : ℝ, φ t = 0 := fun t ↦ by
    refine TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (K := K')
      (a := min 0 t) (b := max 0 t) (c := 0) (fun s _ ↦ (hφ_der s).hasDerivWithinAt)
      (fun s _ ↦ ?_) ⟨min_le_left _ _, le_max_left _ _⟩
      (by simp [φ, vE, r, hz0, hv₀, hrv₀]) t ⟨min_le_right _ _, le_max_right _ _⟩
    by_cases hsq : R2 ≤ sqN (z s)
    · have hψ0 : ψ (z s) = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hsq)
      simp only [hψ0, zero_mul, mul_zero, neg_zero, sub_self, Prod.mk_zero_zero, norm_zero]
      exact mul_nonneg hK'_nn (norm_nonneg _)
    · rw [not_le] at hsq
      have hv_bd : ‖vE s‖ ≤ B := Real.le_sqrt_of_sq_le (by
        have h : ‖vE s‖ ^ 2 + ‖r s‖ ^ 2 < R2 := by
          simpa [sqN, real_inner_self_eq_norm_sq] using hsq
        linarith [sq_nonneg ‖r s‖])
      have hr_bd : ‖r s‖ ≤ B := Real.le_sqrt_of_sq_le (by
        have h : ‖vE s‖ ^ 2 + ‖r s‖ ^ 2 < R2 := by
          simpa [sqN, real_inner_self_eq_norm_sq] using hsq
        linarith [sq_nonneg ‖vE s‖])
      have hψ1 : |ψ (z s)| ≤ 1 := abs_le.mpr
        ⟨by linarith [Real.smoothTransition.nonneg (R2 - sqN (z s))],
         Real.smoothTransition.le_one _⟩
      have hvp : |⟪vE s, p₀⟫| ≤ B * ‖p₀‖ := (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hv_bd (norm_nonneg _))
      have hrrp : |⟪r s, r s + p₀⟫| ≤ B * (B + ‖p₀‖) := (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hr_bd ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)
          (Real.sqrt_nonneg _))
      have hφ1 : |(φ s).1| ≤ ‖φ s‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (φ s)
      have hφ2 : |(φ s).2| ≤ ‖φ s‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (φ s)
      have hb1 : |2 * ψ (z s) * (φ s).2 - 2 * ψ (z s) * ⟪vE s, p₀⟫ * (φ s).1| ≤ K' * ‖φ s‖ := by
        calc |2 * ψ (z s) * (φ s).2 - 2 * ψ (z s) * ⟪vE s, p₀⟫ * (φ s).1|
            ≤ 2 * |ψ (z s)| * |(φ s).2| + 2 * |ψ (z s)| * |⟪vE s, p₀⟫| * |(φ s).1| := by
              refine (abs_sub _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul, abs_mul, abs_of_pos two_pos]
              · rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * 1 * ‖φ s‖ + 2 * 1 * (B * ‖p₀‖) * ‖φ s‖ := by gcongr
          _ ≤ K' * ‖φ s‖ := by
              rw [show K' = 2 + 2 * (B * ‖p₀‖) + 2 * (B * (B + ‖p₀‖) + 1) by simp [K']; ring]
              nlinarith [norm_nonneg (φ s), mul_nonneg (Real.sqrt_nonneg R2)
                (add_nonneg (Real.sqrt_nonneg R2) (norm_nonneg p₀))]
      have hb2 : |-(ψ (z s) * ⟪r s, r s + p₀⟫ * (φ s).1)| ≤ K' * ‖φ s‖ := by
        rw [abs_neg, abs_mul, abs_mul]
        calc |ψ (z s)| * |⟪r s, r s + p₀⟫| * |(φ s).1|
            ≤ 1 * (B * (B + ‖p₀‖)) * ‖φ s‖ := by gcongr
          _ ≤ K' * ‖φ s‖ := by
              have : B * (B + ‖p₀‖) ≤ K' := by
                simp only [K']
                linarith [mul_nonneg (Real.sqrt_nonneg R2) (norm_nonneg p₀)]
              nlinarith [norm_nonneg (φ s)]
      rw [Prod.norm_def, max_le_iff]
      exact ⟨by simpa [Real.norm_eq_abs] using hb1, by simpa [Real.norm_eq_abs] using hb2⟩
  have hv_norm : ∀ t : ℝ, ‖vE t‖ = 1 := fun t ↦ by
    have h1 : ⟪vE t, vE t⟫ = 1 := sub_eq_zero.mp (congrArg Prod.fst (hφ_zero t))
    rw [real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg (vE t)]
  have hrv : ∀ t : ℝ, ⟪r t, vE t⟫ = 0 := fun t ↦ congrArg Prod.snd (hφ_zero t)
  have hpr_der : ∀ t : ℝ, HasDerivAt (fun s ↦ ⟪p₀ + r s, p₀ + r s⟫ - 1) 0 t := fun t ↦ by
    refine ((((hasDerivAt_const t p₀).fun_add (hr_der t)).inner ℝ
      ((hasDerivAt_const t p₀).fun_add (hr_der t))).sub (hasDerivAt_const t (1 : ℝ))).congr_deriv ?_
    have hrt : ⟪r t, vE t⟫ = 0 := hrv t
    simp only [conj_trivial, zero_add, inner_smul_left, inner_smul_right, inner_sub_left,
      inner_sub_right, inner_add_left, inner_add_right, real_inner_comm (vE t) (r t),
      real_inner_comm p₀ (r t), real_inner_comm p₀ (vE t)]
    rw [real_inner_comm (vE t) (r t)] at hrt
    rw [hrt]
    ring
  have hpr_norm : ∀ t : ℝ, ‖p₀ + r t‖ = 1 := fun t ↦ by
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hpr_der s).differentiableAt)
      (fun s ↦ (hpr_der s).deriv) t 0
    have h0 : ⟪p₀ + r 0, p₀ + r 0⟫ - 1 = 0 := by simp [r, hz0, hspd₀]
    have h1 : ⟪p₀ + r t, p₀ + r t⟫ = 1 := by linarith
    rw [real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg (p₀ + r t)]
  have hψ_one : ∀ t : ℝ, ψ (z t) = 1 := fun t ↦ by
    apply Real.smoothTransition.one_of_one_le
    have hr_bd : ‖r t‖ ≤ 1 + ‖p₀‖ := by
      simpa [sub_add_cancel] using (norm_sub_le (p₀ + r t) p₀).trans (by rw [hpr_norm t])
    have hsq_le : sqN (z t) ≤ 1 + (1 + ‖p₀‖) ^ 2 := by
      dsimp [sqN, vE, r] at *
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv_norm t, one_pow]
      nlinarith [norm_nonneg (r t)]
    dsimp [R2]; linarith
  have hv_cd : Continuous vE := (continuous_iff_continuousAt.mpr fun t ↦ (hv_der t).continuousAt)
  have hr_cd : Continuous r := (continuous_iff_continuousAt.mpr fun t ↦ (hr_der t).continuousAt)
  let x : ℝ → EuclideanR3 := fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, (p₀ + r s)
  have hx_der : ∀ t : ℝ, HasDerivAt x (p t + r t) t := fun t ↦
    ((continuous_const.add hr_cd).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₀
  have hv_der' : ∀ t : ℝ, HasDerivAt vE (p t + r t - ⟪vE t, p t⟫ • vE t) t := fun t ↦ by
    have h := hv_der t; rwa [hψ_one t, one_smul] at h
  have hr_der' : ∀ t : ℝ, HasDerivAt r (⟪vE t, p t⟫ • r t - ⟪r t, r t + p t⟫ • vE t) t :=
    fun t ↦ by have h := hr_der t; rwa [hψ_one t, one_smul] at h
  have hham : IsNormalBikeHam x vE p r := by
    rw [isNormalBikeHam_iff]
    have hx_c1 : ContDiff ℝ 1 x := contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hx_der t).differentiableAt,
      (continuous_const.add hr_cd).congr fun t ↦ (hx_der t).deriv.symm⟩
    have hp_cd : Continuous p := continuous_const
    have hv_c_cont : Continuous (fun s ↦ p s + r s - ⟪vE s, p s⟫ • vE s) :=
      (hp_cd.fun_add hr_cd).fun_sub ((hv_cd.inner hp_cd).fun_smul hv_cd)
    have hv_c1 : ContDiff ℝ 1 vE := contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hv_der' t).differentiableAt, hv_c_cont.congr fun t ↦ (hv_der' t).deriv.symm⟩
    have hr_c_cont : Continuous (fun s ↦ ⟪vE s, p s⟫ • r s - ⟪r s, r s + p s⟫ • vE s) :=
      ((hv_cd.inner hp_cd).fun_smul hr_cd).fun_sub
        ((hr_cd.inner (hr_cd.fun_add hp_cd)).fun_smul hv_cd)
    have hr_c1 : ContDiff ℝ 1 r := contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hr_der' t).differentiableAt, hr_c_cont.congr fun t ↦ (hr_der' t).deriv.symm⟩
    exact ⟨hx_c1, hv_c1, contDiff_const, hr_c1, fun t ↦
      ⟨hv_norm t, hrv t, hx_der t, hv_der' t, hasDerivAt_const t p₀, hr_der' t⟩⟩
  let v : ℝ → BikeSphere 3 := fun t ↦ ⟨vE t, Metric.mem_sphere.mpr (by
    rw [dist_zero_right]; exact hv_norm t)⟩
  have hunit : IsUnitSpeedBicyclePath x v := isUnitSpeedBicyclePath_iff.mpr
    ⟨(isNormalBikeHam_implies_isBicyclePath hham).1, fun t ↦ by
      rw [isNormalBikeHam_deriv_x hham t]; exact hpr_norm t⟩
  have hgeo : IsBicycleGeodesic x v := isNormalBikeHam_isBicycleGeodesic hham fun h0 ↦ by
    have h1 := hpr_norm 0; rw [h0, norm_zero] at h1; exact one_ne_zero h1.symm
  refine ⟨x, v, p, r, hham, hunit, hgeo, by simp [x], ?_, rfl, ?_⟩
  · exact congrArg Prod.fst hz0
  · exact congrArg Prod.snd hz0

/-- **Lemma L795** (`main.tex:795-800`): every pair `(a, b)` with `0 ≤ a` and `0 ≤ b` occurs
among non-linear unit-speed normal bicycle geodesics in `ℝ³`. For `(a, b) ≠ (1, 0)` we realize
`κ(0)^2 = (1 - a)^2`; for `(a, b) = (1, 0)` we realize the Euler soliton with `κ(0)^2 = 4`. -/
theorem exists_nonLinear_bikeGeodesic_with_params {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    ∃ x : ℝ → EuclideanR3, ∃ v : ℝ → BikeSphere 3, ∃ p r N B : ℝ → EuclideanR3,
      ∃ κ τ : ℝ → ℝ,
      IsNormalBikeHam x (fun t ↦ (v t : EuclideanR3)) p r ∧
      IsUnitSpeedBicyclePath x v ∧ IsBicycleGeodesic x v ∧ IsNonLinearCurve x ∧
      AnalyticOnNhd ℝ N univ ∧ AnalyticOnNhd ℝ B univ ∧
      AnalyticOnNhd ℝ κ univ ∧ AnalyticOnNhd ℝ τ univ ∧
      IsSignedFrenetFrame x (deriv x) N B κ τ ∧
      bikeGeodesicODE κ τ a b univ ∧
      tripleProduct3 (p 0) (v 0 : EuclideanR3) (deriv x 0) = b ∧
      ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0 : EuclideanR3) (deriv x 0) ^ 2 = a ^ 2 ∧
      κ 0 ^ 2 = if a = 1 ∧ b = 0 then 4 else (1 - a) ^ 2 := by
  let v₀ : EuclideanR3 := WithLp.toLp 2 ![1, 0, 0]
  let x'₀ : EuclideanR3 :=
    if a = 1 ∧ b = 0 then WithLp.toLp 2 ![0, -1, 0] else WithLp.toLp 2 ![0, 1, 0]
  let p₀ : EuclideanR3 := WithLp.toLp 2 ![0, a, b]
  let r₀ : EuclideanR3 := x'₀ - p₀
  have hv₀ : ‖v₀‖ = 1 := by
    refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
    simp [v₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hrv₀ : ⟪r₀, v₀⟫ = 0 := by
    by_cases h10 : a = 1 ∧ b = 0 <;>
      simp [r₀, x'₀, p₀, v₀, h10, PiLp.inner_apply, Fin.sum_univ_three]
  have hspd₀ : ‖p₀ + r₀‖ = 1 := by
    rw [show p₀ + r₀ = x'₀ by dsimp [r₀]; abel]
    refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
    by_cases h10 : a = 1 ∧ b = 0 <;>
      simp [x'₀, h10, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  obtain ⟨x, v, p, r, hham, hunit, hgeo, _, hv_eq, hp_eq, hr_eq⟩ :=
    exists_isNormalBikeHam_of_initial 0 v₀ p₀ r₀ hv₀ hrv₀ hspd₀
  have hspd := (isUnitSpeedBicyclePath_iff.mp hunit).2
  have hdx0 : deriv x 0 = x'₀ := by
    rw [isNormalBikeHam_deriv_x hham 0, hp_eq, hr_eq]; dsimp [r₀]; abel
  have hb_val : tripleProduct3 (p 0) (v 0 : EuclideanR3) (deriv x 0) = b := by
    rw [hp_eq, hv_eq, hdx0, tripleProduct3_def, PiLp.inner_apply, Fin.sum_univ_three,
      cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    by_cases h10 : a = 1 ∧ b = 0 <;> simp [h10, p₀, v₀, x'₀]
  have ha_sq : ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0 : EuclideanR3) (deriv x 0) ^ 2 = a ^ 2 := by
    rw [hb_val, hp_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [p₀]
  have hnl : IsNonLinearCurve x := by
    rw [isNonLinearCurve_iff]
    rintro ⟨y₀, u, hy⟩
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have h1 := hspd 0
      have hx_c : x = fun _ ↦ y₀ := funext fun t ↦ by obtain ⟨s, hs⟩ := hy t; simp [hs, h0]
      simp [hx_c] at h1
    have hddx : ∀ t : ℝ, deriv (deriv x) t = 0 := by
      have hx_an := (isNormalBikeHam_analytic hham).1
      let w : EuclideanR3 := ‖u‖⁻¹ • u
      have hw : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
      have hdx_w (t : ℝ) : deriv x t = ⟪deriv x t, w⟫ • w := by
        have hd1 : HasDerivAt (fun s ↦ x s - y₀) (deriv x t) t :=
          ((hx_an t (mem_univ t)).differentiableAt.hasDerivAt.sub_const y₀)
        refine (hd1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          dsimp only
          obtain ⟨q, hq⟩ := hy s; symm
          rw [show x s - y₀ = (q * ‖u‖) • w by
            rw [hq]; simp [w, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu_ne)],
            real_inner_smul_left, real_inner_self_eq_norm_sq, hw, one_pow, mul_one])).unique
          (((hd1.inner ℝ (hasDerivAt_const t w)).congr_deriv (by simp)).smul_const w)
      have hconst (t : ℝ) : deriv x t = deriv x 0 := by
        have hdot : ⟪deriv x t, w⟫ = ⟪deriv x 0, w⟫ := by
          have hsq : ∀ s : ℝ, ⟪deriv x s, w⟫ ^ 2 = 1 := fun s ↦ by
            have hn := congrArg norm (hdx_w s)
            rw [hspd s, norm_smul, hw, mul_one, Real.norm_eq_abs] at hn
            rw [← sq_abs, ← hn, one_pow]
          have hc : Continuous (fun s ↦ ⟪deriv x s, w⟫) :=
            (continuousOn_univ.mp hx_an.deriv.continuousOn).inner continuous_const
          let S : Set ℝ := { s | ⟪deriv x s, w⟫ = ⟪deriv x 0, w⟫ }
          have hS_op : IsOpen S := (show S = { s | ⟪deriv x s, w⟫ ≠ -⟪deriv x 0, w⟫ } from
            Set.ext fun s ↦ by
              rcases sq_eq_one_iff.mp (hsq s) with h | h <;>
                rcases sq_eq_one_iff.mp (hsq 0) with h0 | h0 <;> simp [S, h, h0] <;> norm_num) ▸
            (isClosed_eq hc continuous_const).isOpen_compl
          have huniv : S = univ := IsClopen.eq_univ ⟨isClosed_eq hc continuous_const, hS_op⟩
            ⟨0, rfl⟩
          exact by rw [← show t ∈ S by rw [huniv]; trivial]
        rw [hdx_w t, hdot, ← hdx_w 0]
      intro t
      rw [show deriv x = fun _ ↦ deriv x 0 from funext hconst, deriv_const]
    obtain ⟨hb0, hp_norm⟩ := b_eq_zero_and_norm_p_eq_one_of_line hham hspd hddx
    rw [hb_val] at hb0
    have ha1 : a = 1 := by
      have ha2 : a ^ 2 = 1 := by rw [← ha_sq, hb_val, hb0, hp_norm]; norm_num
      nlinarith [sq_eq_one_iff.mp ha2]
    have h10 : a = 1 ∧ b = 0 := ⟨ha1, hb0⟩
    have hddx0 := hddx 0
    have hTv3 := ((isNormalBikeHam_unitSpeed_iff_Tv3.mp ⟨hham, hspd⟩).2.2.2.2 0).2.2.2.2.2.1.deriv
    dsimp only at hTv3
    rw [hTv3, hdx0, hr_eq, hv_eq] at hddx0
    have hne : cross3 x'₀ (cross3 r₀ v₀) ≠ 0 := by
      intro h0
      have h00 := congrArg (fun z : EuclideanR3 ↦ z.ofLp 0) h0
      rw [cross3_apply_zero, cross3_apply_one, cross3_apply_two] at h00
      simp [x'₀, r₀, p₀, v₀, h10] at h00
    exact hne hddx0
  obtain ⟨N, B, κ, τ, hN, hB, hκ, hτ, hf⟩ :=
    exists_signedFrenetFrame_of_isNormalBikeHam hham hspd hnl
  have hode := bikeGeodesicODE_of_isSignedFrenetFrame hham hspd hnl hf ha_sq.symm
  rw [hb_val] at hode
  have hκ0 : κ 0 ^ 2 = if a = 1 ∧ b = 0 then 4 else (1 - a) ^ 2 := by
    have hf0 := isSignedFrenetFrame_iff.mp hf 0
    have hT0 := ((isNormalBikeHam_unitSpeed_iff_Tv3.mp ⟨hham, hspd⟩).2.2.2.2 0).2.2.2.2.2.1.deriv
    have hT0' := hf0.2.2.1.deriv
    have hnorm_ddx : κ 0 ^ 2 = ‖cross3 (deriv x 0) (cross3 (r 0) (v 0 : EuclideanR3))‖ ^ 2 := by
      rw [← hT0, hT0', norm_smul, hf0.1.norm_n, mul_one, Real.norm_eq_abs, sq_abs]
    rw [hnorm_ddx, hdx0, hr_eq, hv_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change (cross3 x'₀ (cross3 r₀ v₀)).ofLp 0 ^ 2 + (cross3 x'₀ (cross3 r₀ v₀)).ofLp 1 ^ 2 +
      (cross3 x'₀ (cross3 r₀ v₀)).ofLp 2 ^ 2 = _
    simp only [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    by_cases h10 : a = 1 ∧ b = 0
    · simp [h10, r₀, x'₀, p₀, v₀]
      norm_num
    · simp [h10, r₀, x'₀, p₀, v₀]
      ring
  exact ⟨x, v, p, r, N, B, κ, τ, hham, hunit, hgeo, hnl, hN, hB, hκ, hτ, hf, hode, hb_val,
    ha_sq, hκ0⟩

end InitialValue


end

end Papers.arxiv_2208_11242
