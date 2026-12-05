module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongyang Deng, Tsung-wei Hu, Ming-Jun Lai,
   "The Harmonic GBC Function Map is a Bijection if the Target Domain is Convex",
   arXiv:2204.09769, https://arxiv.org/abs/2204.09769. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_09769.HopfUmlaufsatzC1

import PaperLib.Analysis.HarmonicMapping.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Degree

/-!
# Alessandrini–Nesi Criterion

Formalization of the Alessandrini–Nesi theorem quoted in Section 3, Remark 2 (`DHLpaper.tex`
lines 777–799, `\label{keycondition}`), proved completely from first principles under standard
Lean axioms via the `C¹` Hopf Umlaufsatz
(`Papers.«arxiv-2204.09769».circleDegree_unitTangent_eq_one` in `HopfUmlaufsatzC1.lean`), boundary
Wirtinger decomposition, `dslope` zero-counting induction, and the maximum modulus principle.

## Main declarations

* `Papers.«arxiv-2204.09769».jordanSign_boundaryCurve_eq_one`: positive Jordan sign under
  `IsC1OrientationPreservingBoundary`.
* `Papers.«arxiv-2204.09769».alessandrini_nesi_sufficiency`,
  `Papers.«arxiv-2204.09769».alessandrini_nesi_sufficiency_fderiv`: sufficiency of `det (∇U) > 0`
  on `sphere (0 : ℂ) 1` for closure Jacobian positivity, bijectivity on `closedBall 0 1 →
  closure D` and `ball 0 1 → D`, and `C^∞` diffeomorphism on `ball 0 1 → D`.
* `Papers.«arxiv-2204.09769».alessandrini_nesi_closure_iff`,
  `Papers.«arxiv-2204.09769».alessandrini_nesi_closure_iff_fderiv`: full closure-diffeomorphism
  equivalence (`BijOn U (closedBall 0 1) (closure D)` with nonvanishing Jacobian on
  `closedBall 0 1` holds iff `det (∇U) > 0` everywhere on `sphere 0 1`).

## Source correspondence

* `DHLpaper.tex` (`arXiv:2204.09769v1`):
  - Section 3, item 2 (`lines 777-799`, Theorem 3.1, Equation (7)):
    `alessandrini_nesi_sufficiency`, `alessandrini_nesi_sufficiency_fderiv`,
    `alessandrini_nesi_closure_iff`, `alessandrini_nesi_closure_iff_fderiv`.

## Formalization notes

* In Section 3, item 2 (`line 794`, Theorem 3.1), Theorem 1.3 of Alessandrini–Nesi (2009) is
  quoted without closures (`B → D` rather than `\overline{B} → \overline{D}`). Sufficiency of
  Equation (7) holds for both `B → D` and `\overline{B} → \overline{D}`
  (`alessandrini_nesi_sufficiency`), while the equivalence holds for `\overline{B} → \overline{D}`
  (`alessandrini_nesi_closure_iff`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_09769

open Complex Filter InnerProductSpace Metric Real Set TauCeti Topology
open scoped ContDiff unitInterval

/-! ### Connecting `IsC1OrientationPreservingBoundary` to `unitTangentMap` -/

private lemma periodic_comp_circleExp (U : ℂ → ℂ) :
    Function.Periodic (fun θ : ℝ ↦ U (Circle.exp θ)) (2 * Real.pi) := fun θ ↦ by
  simp [Circle.exp_add]

private lemma injOn_comp_circleExp {D : Set ℂ} {U : ℂ → ℂ}
    (hB : IsC1OrientationPreservingBoundary D U) :
    InjOn (fun θ : ℝ ↦ U (Circle.exp θ)) (Ico 0 (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hEq
  have hbij := hB.isOrientationPreservingOnBoundary.bijOn_frontier
  rw [frontier_ball (0 : ℂ) one_ne_zero] at hbij
  have hcircle_eq : Circle.exp θ₁ = Circle.exp θ₂ :=
    Subtype.ext (hbij.injOn (Circle.exp θ₁).2 (Circle.exp θ₂).2 hEq)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hcircle_eq
  have hm0 := eq_zero_of_Ico_diff_eq_int_mul_two_pi hθ₁ hθ₂ (by linarith)
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm; exact hm

/-- Under `IsC1OrientationPreservingBoundary D U`, the parameterized boundary curve
`θ ↦ U (Circle.exp θ)` has positive Jordan orientation `jordanSign = 1`. -/
theorem jordanSign_boundaryCurve_eq_one {D : Set ℂ} {U : ℂ → ℂ}
    (hB : IsC1OrientationPreservingBoundary D U) :
    Contour.jordanSign (fun θ : ℝ ↦ U (Circle.exp θ)) 0 (2 * Real.pi) = 1 := by
  let γ : ℝ → ℂ := fun θ ↦ U (Circle.exp θ)
  have hγ : ContDiff ℝ 1 γ := contDiff_comp_circleExp hB.contDiffOn
  have hper : Function.Periodic γ (2 * Real.pi) := periodic_comp_circleExp U
  have hinj : InjOn γ (Ico 0 (2 * Real.pi)) := injOn_comp_circleExp hB
  have hV : IsJordanDomain (ball (0 : ℂ) 1) := isJordanDomain_ball 0 one_pos
  have hW : IsJordanDomain D := hB.isJordanDomain
  have hUc : ContinuousOn U (closure (ball (0 : ℂ) 1)) :=
    (closure_ball (0 : ℂ) one_ne_zero).symm ▸ hB.contDiffOn.continuousOn
  have hUbij : BijOn U (frontier (ball (0 : ℂ) 1)) (frontier D) :=
    hB.isOrientationPreservingOnBoundary.bijOn_frontier
  let eV : closedBall (0 : ℂ) 1 ≃ₜ closure (ball (0 : ℂ) 1) :=
    Homeomorph.setCongr (closure_ball (0 : ℂ) one_ne_zero).symm
  have heV : ∀ z : closedBall (0 : ℂ) 1, (eV z : ℂ) = id (z : ℂ) := fun _ ↦ rfl
  obtain ⟨q, hq⟩ := hW.nonempty
  let loopU := dirCircleMap
    (frontierLoop ((boundaryHomeomorphOfCaratheodory hV (bijOn_id _) eV heV).trans
      (frontierHomeomorphOfBijOn hV hUc hUbij))) q (frontierLoop_ne_of_mem hW hq _)
  have hdir_deg : loopU.circleDegree = 1 :=
    (isOrientationPreservingOnBoundary_iff_dirLoop hV hW hUc hUbij eV differentiableOn_id
      (bijOn_id _) heV hq).mp hB.isOrientationPreservingOnBoundary
  let γPath : Path (γ 0) (γ 0) :=
    { toFun := fun t ↦ γ (2 * Real.pi * (t : ℝ))
      continuous_toFun := hγ.continuous.comp (continuous_const.mul continuous_subtype_val)
      source' := by simp
      target' := by simpa using hper 0 }
  let pLoop := Circle.expLoop.map loopU.continuous
  have hpLoop_deg : Circle.degree pLoop = 1 := by
    rw [ContinuousMap.degree_map_eq_circleDegree_mul, Circle.degree_expLoop, mul_one, hdir_deg]
  let lmap : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (0 : ℝ) (2 * Real.pi)
  have hγ_ext_eq : EqOn γPath.extend (γ ∘ lmap) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; intro t ht; rw [Path.extend_apply γPath ht]
    simp [γPath, lmap, AffineMap.lineMap_apply_ring, mul_comm]
  have hlin_cd : ContDiff ℝ 1 (γ ∘ lmap) := by
    rw [show γ ∘ lmap = fun t : ℝ ↦ γ (2 * Real.pi * t) by
      ext t; simp [lmap, AffineMap.lineMap_apply_ring, mul_comm]]
    exact hγ.comp (contDiff_const.mul contDiff_id)
  have hγ_ext_pc1 : IsPiecewiseC1On γPath.extend 0 1 :=
    (IsPiecewiseC1On.of_contDiffOn hlin_cd.contDiffOn).congr hγ_ext_eq
  have havoid (t : I) : γPath t ≠ q := by
    have hmem_fr : γPath t ∈ frontier D :=
      hUbij.mapsTo (by rw [frontier_ball (0 : ℂ) one_ne_zero]; exact (Circle.exp _).2)
    exact fun hEq ↦ (hW.isOpen.frontier_eq ▸ hmem_fr).2 (hEq ▸ hq)
  have hwn_ext : Contour.windingNumber γPath.extend 0 1 q = (Circle.degree pLoop : ℂ) := by
    refine Contour.windingNumber_eq_degree_of_eq_div_norm γPath pLoop hγ_ext_pc1 havoid fun t ↦ ?_
    change (loopU (Circle.expLoop t) : ℂ) = (γPath t - q) / ‖γPath t - q‖
    rw [coe_dirCircleMap_apply, frontierLoop_apply, Homeomorph.trans_apply,
      coe_frontierHomeomorphOfBijOn_apply, coe_boundaryHomeomorphOfCaratheodory_apply,
      Circle.expLoop_apply]
    rfl
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) :=
    hγ.contDiffOn.absolutelyContinuousOnInterval
  have himg_eq : γ '' uIcc 0 (2 * Real.pi) = frontier D := by
    rw [uIcc_of_le Real.two_pi_pos.le]
    have hbij_sph : BijOn U (sphere (0 : ℂ) 1) (frontier D) := by
      simpa [frontier_ball (0 : ℂ) one_ne_zero] using hUbij
    rw [← hbij_sph.image_eq]; ext w; constructor
    · rintro ⟨θ, _, rfl⟩; exact ⟨Circle.exp θ, (Circle.exp θ).2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨z, hz⟩
      refine ⟨θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi),
        Ico_subset_Icc_self (sub_floor_two_pi_mem_Ico θ), ?_⟩
      rw [periodic_sub_int_mul_two_pi hper θ _]
      simpa [γ] using congrArg (fun u : Circle ↦ U u) hθ
  have hq_not_img : q ∉ γ '' uIcc 0 (2 * Real.pi) := by
    rw [himg_eq]; exact fun hfr ↦ (hW.isOpen.frontier_eq ▸ hfr).2 hq
  have hwn_q : Contour.windingNumber γ 0 (2 * Real.pi) q = 1 := by
    rw [← hγ_ac.windingNumber_comp_lineMap hq_not_img,
      ← Contour.windingNumber_congr_curve (hγ_ext_eq.mono Set.uIoo_subset_uIcc_self),
      hwn_ext, hpLoop_deg, Int.cast_one]
  have hq_fh : q ∈ filledHull (γ '' uIcc 0 (2 * Real.pi)) \ (γ '' uIcc 0 (2 * Real.pi)) := by
    rw [himg_eq, ← hW.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded
      hW.isOpen hW.isBounded]
    exact hq
  have hsign_eq := hγ_ac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff
    Real.two_pi_pos (by simpa using (hper 0).symm) hinj hq_fh
  rw [hwn_q] at hsign_eq
  exact_mod_cast hsign_eq.symm

private lemma boundaryTangent_circleDegree_eq_one {D : Set ℂ} {U : ℂ → ℂ}
    (hB : IsC1OrientationPreservingBoundary D U)
    (φ : C(Circle, Circle)) (w : Circle → ℂ)
    (hφ : ∀ u : Circle, (φ u : ℂ) = w u / ‖w u‖)
    (hlt : ∀ u : Circle,
      ‖fderivWithin ℝ U (closedBall (0 : ℂ) 1) (u : ℂ) (Complex.I * (u : ℂ)) - w u‖ < ‖w u‖) :
    φ.circleDegree = 1 := by
  let γ : ℝ → ℂ := fun θ ↦ U (Circle.exp θ)
  have hγ_cd : ContDiff ℝ 1 γ := contDiff_comp_circleExp hB.contDiffOn
  have hγ_per : Function.Periodic γ (2 * Real.pi) := periodic_comp_circleExp U
  have hγ_inj : InjOn γ (Ico 0 (2 * Real.pi)) := injOn_comp_circleExp hB
  have hγ_deriv (θ : ℝ) :
      deriv γ θ = fderivWithin ℝ U (closedBall (0 : ℂ) 1) (Circle.exp θ)
        (Complex.I * (Circle.exp θ : ℂ)) :=
    (hasDerivAt_comp_circleExp hB.contDiffOn θ).deriv
  have hγ_reg (θ : ℝ) : deriv γ θ ≠ 0 := by
    rw [hγ_deriv]; exact hB.fderivWithin_tangent_ne_zero (Circle.exp θ)
  have htan_deg : (unitTangentMap γ hγ_cd hγ_per hγ_reg).circleDegree = 1 :=
    circleDegree_unitTangent_eq_one hγ_cd hγ_per hγ_inj hγ_reg
      (jordanSign_boundaryCurve_eq_one hB)
  have heq : (unitTangentMap γ hγ_cd hγ_per hγ_reg).circleDegree = φ.circleDegree := by
    rw [ContinuousMap.circleDegree_def, ContinuousMap.circleDegree_def]
    refine Circle.degree_eq_of_norm_sub_lt
      (Circle.expLoop.map (unitTangentMap γ hγ_cd hγ_per hγ_reg).continuous)
      (Circle.expLoop.map φ.continuous)
      (z := fun t ↦ deriv γ (2 * Real.pi * (t : ℝ)))
      (w := fun t ↦ w (Circle.expLoop t)) ?_ ?_ ?_
    · intro t
      change (unitTangentMap γ hγ_cd hγ_per hγ_reg (Circle.expLoop t) : ℂ) = _
      rw [Circle.expLoop_apply, coe_unitTangentMap_exp]
    · intro t; exact hφ (Circle.expLoop t)
    · intro t
      rw [hγ_deriv, ← Circle.expLoop_apply]
      exact hlt (Circle.expLoop t)
  linarith

/-! ### Wirtinger calculus on `closedBall (0 : ℂ) 1` and holomorphic zero count -/

private noncomputable def wirtingerWithin (U : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderivWithin ℝ U (closedBall (0 : ℂ) 1) z 1 -
    Complex.I * fderivWithin ℝ U (closedBall (0 : ℂ) 1) z Complex.I)

private noncomputable def wirtingerBarWithin (U : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderivWithin ℝ U (closedBall (0 : ℂ) 1) z 1 +
    Complex.I * fderivWithin ℝ U (closedBall (0 : ℂ) 1) z Complex.I)

private lemma clm_apply_and_det_wirtinger (L : ℂ →L[ℝ] ℂ) :
    (∀ v : ℂ, L v =
      ((2 : ℂ)⁻¹ * (L 1 - Complex.I * L Complex.I)) * v +
      ((2 : ℂ)⁻¹ * (L 1 + Complex.I * L Complex.I)) * starRingEnd ℂ v) ∧
    L.det = ‖(2 : ℂ)⁻¹ * (L 1 - Complex.I * L Complex.I)‖ ^ 2 -
      ‖(2 : ℂ)⁻¹ * (L 1 + Complex.I * L Complex.I)‖ ^ 2 := by
  let a : ℂ := (2 : ℂ)⁻¹ * (L 1 - Complex.I * L Complex.I)
  let b : ℂ := (2 : ℂ)⁻¹ * (L 1 + Complex.I * L Complex.I)
  have hL1 : L 1 = a + b := by dsimp [a, b]; ring
  have hLI : L Complex.I = (a - b) * Complex.I := by
    have hstep : (a - b) * Complex.I =
        -((2 : ℂ)⁻¹ * 2) * (Complex.I * Complex.I) * L Complex.I := by dsimp [a, b]; ring
    rw [hstep, Complex.I_mul_I]; ring
  refine ⟨fun v ↦ ?_, ?_⟩
  · conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I from
      Complex.ext (by simp [Complex.real_smul]) (by simp [Complex.real_smul])]
    rw [map_add, map_smul, map_smul, hL1, hLI]
    apply Complex.ext <;> simp [Complex.real_smul] <;> ring
  · let M := LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
      show LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap = M from rfl,
      Matrix.det_fin_two]
    have h00 : M 0 0 = a.re + b.re := by simp [M, LinearMap.toMatrix_apply, hL1]
    have h10 : M 1 0 = a.im + b.im := by simp [M, LinearMap.toMatrix_apply, hL1]
    have h01 : M 0 1 = -(a.im - b.im) := by simp [M, LinearMap.toMatrix_apply, hLI]
    have h11 : M 1 1 = a.re - b.re := by simp [M, LinearMap.toMatrix_apply, hLI]
    rw [h00, h01, h10, h11, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    change (a.re + b.re) * (a.re - b.re) - -(a.im - b.im) * (a.im + b.im) =
      (a.re * a.re + a.im * a.im) - (b.re * b.re + b.im * b.im)
    ring

private lemma fderivWithin_apply_wirtinger (U : ℂ → ℂ) (z v : ℂ) :
    fderivWithin ℝ U (closedBall (0 : ℂ) 1) z v =
      wirtingerWithin U z * v + wirtingerBarWithin U z * starRingEnd ℂ v :=
  (clm_apply_and_det_wirtinger (fderivWithin ℝ U (closedBall (0 : ℂ) 1) z)).1 v

private lemma det_fderivWithin_eq_wirtinger (U : ℂ → ℂ) (z : ℂ) :
    (fderivWithin ℝ U (closedBall (0 : ℂ) 1) z).det =
      ‖wirtingerWithin U z‖ ^ 2 - ‖wirtingerBarWithin U z‖ ^ 2 :=
  (clm_apply_and_det_wirtinger (fderivWithin ℝ U (closedBall (0 : ℂ) 1) z)).2

private lemma continuousOn_wirtingerWithin {U : ℂ → ℂ}
    (hcd : ContDiffOn ℝ 1 U (closedBall (0 : ℂ) 1)) :
    ContinuousOn (wirtingerWithin U) (closedBall (0 : ℂ) 1) ∧
      ContinuousOn (wirtingerBarWithin U) (closedBall (0 : ℂ) 1) := by
  have hfd : ContinuousOn (fderivWithin ℝ U (closedBall (0 : ℂ) 1)) (closedBall (0 : ℂ) 1) :=
    hcd.continuousOn_fderivWithin uniqueDiffOn_closedBall_one le_rfl
  have h1 := (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn hfd
  have hI := (ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp_continuousOn hfd
  exact ⟨continuousOn_const.mul (h1.sub (continuousOn_const.mul hI)),
    continuousOn_const.mul (h1.add (continuousOn_const.mul hI))⟩

private noncomputable def toCircleUnit (w : ℂ) (hw : w ≠ 0) : Circle :=
  ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hw)]⟩

@[simp]
private lemma coe_toCircleUnit (w : ℂ) (hw : w ≠ 0) :
    (toCircleUnit w hw : ℂ) = w / (‖w‖ : ℂ) := rfl

private lemma mul_circle_mem_sphere {r : ℝ} (hr : 0 ≤ r) (u : Circle) :
    (r : ℂ) * (u : ℂ) ∈ sphere (0 : ℂ) r := by
  rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Circle.norm_coe, mul_one]

private noncomputable def sphereNormMap (f : ℂ → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hfc : ContinuousOn f (sphere (0 : ℂ) r))
    (hne : ∀ z ∈ sphere (0 : ℂ) r, f z ≠ 0) : C(Circle, Circle) where
  toFun u := toCircleUnit (f ((r : ℂ) * (u : ℂ))) (hne _ (mul_circle_mem_sphere hr u))
  continuous_toFun := by
    have hval : Continuous fun u : Circle ↦ f ((r : ℂ) * (u : ℂ)) :=
      hfc.comp_continuous (continuous_const.mul continuous_subtype_val) (mul_circle_mem_sphere hr)
    exact Continuous.subtype_mk
      (hval.div (Complex.continuous_ofReal.comp hval.norm) fun u ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne _ (mul_circle_mem_sphere hr u)))) _

@[simp]
private lemma coe_sphereNormMap_apply (f : ℂ → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hfc : ContinuousOn f (sphere (0 : ℂ) r))
    (hne : ∀ z ∈ sphere (0 : ℂ) r, f z ≠ 0) (u : Circle) :
    (sphereNormMap f r hr hfc hne u : ℂ) =
      f ((r : ℂ) * (u : ℂ)) / ‖f ((r : ℂ) * (u : ℂ))‖ := rfl

private lemma circleDegree_sphereNormMap_eq_zero_of_forall_ne_zero {f : ℂ → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hfc : ContinuousOn f (closedBall (0 : ℂ) r))
    (hne : ∀ z ∈ closedBall (0 : ℂ) r, f z ≠ 0) :
    (sphereNormMap f r hr (hfc.mono sphere_subset_closedBall)
      (fun z hz ↦ hne z (sphere_subset_closedBall hz))).circleDegree = 0 := by
  let c : Circle := toCircleUnit (f 0) (hne 0 (mem_closedBall_self hr))
  have hmem (p : I × Circle) :
      (((p.1 : ℝ) * r : ℝ) : ℂ) * (p.2 : ℂ) ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg p.1.2.1 hr), Circle.norm_coe, mul_one]
    calc (p.1 : ℝ) * r ≤ 1 * r := mul_le_mul_of_nonneg_right p.1.2.2 hr
      _ = r := one_mul r
  have hval_cont : Continuous fun p : I × Circle ↦
      f ((((p.1 : ℝ) * r : ℝ) : ℂ) * (p.2 : ℂ)) :=
    hfc.comp_continuous
      ((Complex.continuous_ofReal.comp
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul
        (continuous_subtype_val.comp continuous_snd))
      hmem
  have hhom : (ContinuousMap.const Circle c).Homotopic
      (sphereNormMap f r hr (hfc.mono sphere_subset_closedBall)
        (fun z hz ↦ hne z (sphere_subset_closedBall hz))) :=
    ⟨{ toFun := fun p ↦ toCircleUnit (f ((((p.1 : ℝ) * r : ℝ) : ℂ) * (p.2 : ℂ))) (hne _ (hmem p))
       continuous_toFun := Continuous.subtype_mk
         (hval_cont.div (Complex.continuous_ofReal.comp hval_cont.norm) fun p ↦
           Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne _ (hmem p)))) _
       map_zero_left := fun u ↦ by ext; simp [c]
       map_one_left := fun u ↦ by ext; simp }⟩
  rw [← ContinuousMap.circleDegree_eq_of_homotopic hhom, ContinuousMap.circleDegree_const]

private lemma circleDegree_sphereNormMap_sub_eq_one {r : ℝ} (hr : 0 < r) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) r) :
    (sphereNormMap (fun z ↦ z - a) r hr.le
      (continuous_id.sub continuous_const).continuousOn
      (fun z hz h0 ↦ by
        linarith [sub_eq_zero.mp h0 ▸ mem_sphere_zero_iff_norm.mp hz,
          mem_ball_zero_iff.mp ha])).circleDegree = 1 := by
  let φ := sphereNormMap (fun z ↦ z - a) r hr.le
    (continuous_id.sub continuous_const).continuousOn
    (fun z hz h0 ↦ by
      linarith [sub_eq_zero.mp h0 ▸ mem_sphere_zero_iff_norm.mp hz, mem_ball_zero_iff.mp ha])
  rw [ContinuousMap.circleDegree_def]
  have hdeg := Circle.degree_eq_of_norm_sub_lt (Circle.expLoop.map φ.continuous) Circle.expLoop
    (z := fun t ↦ (r : ℂ) * (Circle.expLoop t : ℂ) - a)
    (w := fun t ↦ (r : ℂ) * (Circle.expLoop t : ℂ)) (fun _ ↦ rfl)
    (fun _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')])
    (fun _ ↦ by
      rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
      exact mem_ball_zero_iff.mp ha)
  rw [hdeg, Circle.degree_expLoop]

private lemma circleDegree_sphereNormMap_eq_finsum_aux (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r))
      (hsph : ∀ z ∈ sphere (0 : ℂ) r, f z ≠ 0),
      (∑ᶠ z ∈ ball (0 : ℂ) r, analyticOrderNatAt f z) = n →
      (sphereNormMap f r hr.le (hf.continuousOn.mono sphere_subset_closedBall)
        hsph).circleDegree = (n : ℤ) := by
  induction n with
  | zero =>
    intro f hf hsph hsum
    have hr_sph : (r : ℂ) ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hball_ne : ∀ z ∈ ball (0 : ℂ) r, f z ≠ 0 :=
      (hf.finsum_analyticOrderNatAt_ball_eq_zero_iff
        ⟨(r : ℂ), sphere_subset_closedBall hr_sph, hsph _ hr_sph⟩).mp hsum
    have hcb_ne : ∀ z ∈ closedBall (0 : ℂ) r, f z ≠ 0 := fun z hz ↦ by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
      · exact hball_ne z (mem_ball_zero_iff.mpr hlt)
      · exact hsph z (mem_sphere_zero_iff_norm.mpr heq)
    simpa using circleDegree_sphereNormMap_eq_zero_of_forall_ne_zero hr.le hf.continuousOn hcb_ne
  | succ n ih =>
    intro f hf hsph hsum; classical
    have hr_sph : (r : ℂ) ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hr_cb : (r : ℂ) ∈ closedBall (0 : ℂ) r := sphere_subset_closedBall hr_sph
    have hfr_ne : f (r : ℂ) ≠ 0 := hsph _ hr_sph
    have hex_zero : ∃ a ∈ ball (0 : ℂ) r, f a = 0 := by
      by_contra hno; push Not at hno
      have h0 := TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero hno; omega
    obtain ⟨a, ha_ball, ha_zero⟩ := hex_zero
    let g : ℂ → ℂ := dslope f a
    have hg : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) r) := hf.dslope a
    have hfg (z : ℂ) : (z - a) * g z = f z := by
      simpa [g, smul_eq_mul] using sub_smul_dslope_of_zero ha_zero z
    have hgsph (z : ℂ) (hz : z ∈ sphere (0 : ℂ) r) : g z ≠ 0 := fun h0 ↦
      hsph z hz (by rw [← hfg z, h0, mul_zero])
    have hgr_ne : g (r : ℂ) ≠ 0 := hgsph _ hr_sph
    obtain ⟨Sf, hSf_mem, hSf_sum⟩ :=
      hf.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hr_cb hfr_ne
    obtain ⟨Sg, hSg_mem, hSg_sum⟩ :=
      hg.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hr_cb hgr_ne
    have hSg_sub : Sg ⊆ Sf := fun z hz ↦ by
      obtain ⟨hzb, hgz⟩ := (hSg_mem z).mp hz
      exact (hSf_mem z).mpr ⟨hzb, by rw [← hfg z, hgz, mul_zero]⟩
    have htop_f (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : analyticOrderAt f z ≠ ⊤ :=
      hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 r).isPreconnected hr_cb
        (ball_subset_closedBall hz) (by simp [(hf _ hr_cb).analyticOrderAt_eq_zero.mpr hfr_ne])
    have htop_g (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : analyticOrderAt g z ≠ ⊤ :=
      hg.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 r).isPreconnected hr_cb
        (ball_subset_closedBall hz) (by simp [(hg _ hr_cb).analyticOrderAt_eq_zero.mpr hgr_ne])
    have hSg_eq_Sf :
        (∑ z ∈ Sg, analyticOrderNatAt g z) = ∑ z ∈ Sf, analyticOrderNatAt g z := by
      refine Finset.sum_subset hSg_sub fun z hzSf hzNotSg ↦ ?_
      have hzb : z ∈ ball (0 : ℂ) r := ((hSf_mem z).mp hzSf).1
      have hgz_ne : g z ≠ 0 := fun hgz ↦ hzNotSg ((hSg_mem z).mpr ⟨hzb, hgz⟩)
      simp [analyticOrderNatAt,
        (hg z (ball_subset_closedBall hzb)).analyticOrderAt_eq_zero.mpr hgz_ne]
    have ha_Sf : a ∈ Sf := (hSf_mem a).mpr ⟨ha_ball, ha_zero⟩
    have hord_a : analyticOrderNatAt f a = analyticOrderNatAt g a + 1 := by
      have h1 := (hf a (ball_subset_closedBall ha_ball)).analyticOrderAt_dslope_add_one ha_zero
      change analyticOrderAt g a + 1 = analyticOrderAt f a at h1
      rw [← ENat.natCast_toNat (htop_g a ha_ball), ← ENat.natCast_toNat (htop_f a ha_ball)] at h1
      exact_mod_cast h1.symm
    have hord_ne (z : ℂ) (hz : z ∈ Sf.erase a) :
        analyticOrderNatAt f z = analyticOrderNatAt g z := by
      obtain ⟨hza', hzSf⟩ := Finset.mem_erase.mp hz
      have hzb : z ∈ ball (0 : ℂ) r := ((hSf_mem z).mp hzSf).1
      have hm : analyticOrderAt f z =
          analyticOrderAt (fun w ↦ w - a) z + analyticOrderAt g z := by
        rw [show f = (fun w ↦ w - a) * g from funext fun w ↦ (hfg w).symm]
        exact analyticOrderAt_mul (analyticAt_id.sub analyticAt_const)
          (hg z (ball_subset_closedBall hzb))
      have hw0 : analyticOrderAt (fun w ↦ w - a) z = 0 :=
        (analyticAt_id.sub analyticAt_const).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hza')
      rw [hw0, zero_add] at hm
      exact congrArg ENat.toNat hm
    have hsum_rel :
        (∑ z ∈ Sf, analyticOrderNatAt f z) = (∑ z ∈ Sf, analyticOrderNatAt g z) + 1 := by
      have hf_er := Finset.add_sum_erase Sf (analyticOrderNatAt f) ha_Sf
      have hg_er := Finset.add_sum_erase Sf (analyticOrderNatAt g) ha_Sf
      have her_eq := Finset.sum_congr rfl hord_ne
      rw [← hf_er, ← hg_er, her_eq, hord_a]; ring
    have hg_finsum : (∑ᶠ z ∈ ball (0 : ℂ) r, analyticOrderNatAt g z) = n := by omega
    have hmap_mul :
        sphereNormMap f r hr.le (hf.continuousOn.mono sphere_subset_closedBall) hsph =
          sphereNormMap (fun z ↦ z - a) r hr.le
            (continuous_id.sub continuous_const).continuousOn
            (fun z hz h0 ↦ by
              linarith [sub_eq_zero.mp h0 ▸ mem_sphere_zero_iff_norm.mp hz,
                mem_ball_zero_iff.mp ha_ball]) *
          sphereNormMap g r hr.le (hg.continuousOn.mono sphere_subset_closedBall) hgsph := by
      ext u
      change f ((r : ℂ) * (u : ℂ)) / ‖f ((r : ℂ) * (u : ℂ))‖ =
        (((r : ℂ) * (u : ℂ) - a) / ‖(r : ℂ) * (u : ℂ) - a‖) *
          (g ((r : ℂ) * (u : ℂ)) / ‖g ((r : ℂ) * (u : ℂ))‖)
      rw [← hfg ((r : ℂ) * (u : ℂ)), norm_mul, Complex.ofReal_mul, mul_div_mul_comm]
    rw [hmap_mul, ContinuousMap.circleDegree_mul,
      circleDegree_sphereNormMap_sub_eq_one hr ha_ball, ih hg hgsph hg_finsum]
    push_cast; ring

/-! ### Sufficiency and Equivalence Theorems -/

private lemma bijOn_closedBall_of_bijOn_ball_and_sphere {D : Set ℂ} {U : ℂ → ℂ}
    (hinj : InjOn U (closedBall (0 : ℂ) 1)) (hball : BijOn U (ball (0 : ℂ) 1) D)
    (hsph : BijOn U (sphere (0 : ℂ) 1) (frontier D)) :
    BijOn U (closedBall (0 : ℂ) 1) (closure D) := by
  have hcb_eq : closedBall (0 : ℂ) 1 = ball (0 : ℂ) 1 ∪ sphere (0 : ℂ) 1 := by
    rw [← closure_ball (0 : ℂ) one_ne_zero, ← frontier_ball (0 : ℂ) one_ne_zero]
    exact closure_eq_self_union_frontier (ball (0 : ℂ) 1)
  refine ⟨fun z hz ↦ ?_, hinj, fun w hw ↦ ?_⟩
  · rcases (hcb_eq ▸ hz : z ∈ ball (0 : ℂ) 1 ∪ sphere (0 : ℂ) 1) with hzb | hzs
    · exact subset_closure (hball.mapsTo hzb)
    · exact frontier_subset_closure (hsph.mapsTo hzs)
  · rcases (closure_eq_self_union_frontier D ▸ hw : w ∈ D ∪ frontier D) with hwD | hwfr
    · obtain ⟨z, hzb, rfl⟩ := hball.surjOn hwD; exact ⟨z, ball_subset_closedBall hzb, rfl⟩
    · obtain ⟨z, hzs, rfl⟩ := hsph.surjOn hwfr; exact ⟨z, sphere_subset_closedBall hzs, rfl⟩

/-- **Sufficiency in the Alessandrini–Nesi theorem**: if `U` has an orientation-preserving `C¹`
boundary parameterization onto a Jordan domain `D`, is harmonic on the open unit disk
`ball (0 : ℂ) 1`, and has strictly positive Jacobian determinant
`0 < (fderivWithin ℝ U (closedBall 0 1) z).det` everywhere on `sphere (0 : ℂ) 1`, then its
Jacobian determinant is strictly positive on `closedBall (0 : ℂ) 1`, `U` maps
`closedBall (0 : ℂ) 1` bijectively onto `closure D` and `ball (0 : ℂ) 1` bijectively onto `D`,
and both `U` and `Function.invFunOn U (ball (0 : ℂ) 1)` are `C^∞` on `ball (0 : ℂ) 1` and `D`. -/
theorem alessandrini_nesi_sufficiency {D : Set ℂ} {U : ℂ → ℂ}
    (hB : IsC1OrientationPreservingBoundary D U) (hU : HarmonicOnNhd U (ball (0 : ℂ) 1))
    (hdet_bdry : ∀ z ∈ sphere (0 : ℂ) 1, 0 < (fderivWithin ℝ U (closedBall (0 : ℂ) 1) z).det) :
    (∀ z ∈ closedBall (0 : ℂ) 1, 0 < (fderivWithin ℝ U (closedBall (0 : ℂ) 1) z).det) ∧
      BijOn U (closedBall (0 : ℂ) 1) (closure D) ∧ BijOn U (ball (0 : ℂ) 1) D ∧
      ContDiffOn ℝ ⊤ U (ball (0 : ℂ) 1) ∧
      ContDiffOn ℝ ⊤ (Function.invFunOn U (ball (0 : ℂ) 1)) D := by
  let A := wirtingerWithin U
  let B := wirtingerBarWithin U
  obtain ⟨hA_cont, hB_cont⟩ := continuousOn_wirtingerWithin hB.contDiffOn
  obtain ⟨h, g, hh, hg, -, hU_eq⟩ :=
    Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hU
  have hAB_ball (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      A z = deriv h z ∧ starRingEnd ℂ (B z) = deriv g z := by
    have hfd := fderivWithin_closedBall_eq_fderiv_of_mem_ball (U := U) hz
    have hA_pw : A z = Complex.planarWirtingerDeriv U z := by
      dsimp [A, wirtingerWithin]; rw [hfd, ← Complex.planarWirtingerDeriv_eq_fderiv]
    have hB_pw : B z = Complex.planarWirtingerDerivBar U z := by
      dsimp [B, wirtingerBarWithin]; rw [hfd, ← Complex.planarWirtingerDerivBar_eq_fderiv]
    have hev : U =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) hU_eq
    have hd_h : DifferentiableAt ℂ h z := (hh z hz).differentiableAt
    have hd_g : DifferentiableAt ℂ g z := (hg z hz).differentiableAt
    rw [hA_pw, hev.planarWirtingerDeriv, Complex.planarWirtingerDeriv_add_conj hd_h hd_g,
      hB_pw, hev.planarWirtingerDerivBar, Complex.planarWirtingerDerivBar_add_conj hd_h hd_g,
      Complex.conj_conj]
    exact ⟨rfl, rfl⟩
  have hBA_sph (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ‖B z‖ < ‖A z‖ := by
    have hpos := hdet_bdry z hz; rw [det_fderivWithin_eq_wirtinger] at hpos
    nlinarith [norm_nonneg (A z), norm_nonneg (B z)]
  have hA_ne_sph (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : A z ≠ 0 :=
    norm_ne_zero_iff.mp (lt_of_le_of_lt (norm_nonneg _) (hBA_sph z hz)).ne'
  let mapA := sphereNormMap A 1 zero_le_one (hA_cont.mono sphere_subset_closedBall) hA_ne_sph
  let cI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  let domMap : C(Circle, Circle) :=
    ContinuousMap.const Circle cI * ContinuousMap.id Circle * mapA
  have hdom_deg : domMap.circleDegree = 1 := by
    refine boundaryTangent_circleDegree_eq_one hB domMap
      (fun u ↦ Complex.I * (u : ℂ) * A u) (fun u ↦ ?_) (fun u ↦ ?_)
    · change Complex.I * (u : ℂ) * (A ((1 : ℂ) * (u : ℂ)) / ‖A ((1 : ℂ) * (u : ℂ))‖) = _
      rw [one_mul, norm_mul, norm_mul, Complex.norm_I, Circle.norm_coe, one_mul, one_mul,
        mul_div_assoc]
    · rw [fderivWithin_apply_wirtinger,
        show A u * (Complex.I * (u : ℂ)) + B u * starRingEnd ℂ (Complex.I * (u : ℂ)) -
          Complex.I * (u : ℂ) * A u = B u * starRingEnd ℂ (Complex.I * (u : ℂ)) by ring]
      rw [norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_I, Circle.norm_coe, one_mul, mul_one,
        norm_mul, norm_mul, Complex.norm_I, Circle.norm_coe, one_mul, one_mul]
      exact hBA_sph u u.2
  have hmapA_deg : mapA.circleDegree = 0 := by
    have h1 : domMap.circleDegree = 1 + mapA.circleDegree := by
      dsimp [domMap]; rw [ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_mul,
        ContinuousMap.circleDegree_const, ContinuousMap.circleDegree_id, zero_add]
    linarith
  have hA_ne_ball (z₀ : ℂ) (hz₀ : z₀ ∈ ball (0 : ℂ) 1) : A z₀ ≠ 0 := by
    intro hAz₀
    have hZ_comp : IsCompact (closedBall (0 : ℂ) 1 ∩ A ⁻¹' {0}) :=
      (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        (hA_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
        inter_subset_left
    obtain ⟨z_max, hz_max_Z, hz_max_norm⟩ :=
      hZ_comp.exists_isMaxOn ⟨z₀, ball_subset_closedBall hz₀, hAz₀⟩ continuous_norm.continuousOn
    have hz_max_lt : ‖z_max‖ < 1 :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz_max_Z.1) fun h1 ↦
        hA_ne_sph z_max (mem_sphere_zero_iff_norm.mpr h1) hz_max_Z.2
    let r : ℝ := (‖z_max‖ + 1) / 2
    have hr_def : r = (‖z_max‖ + 1) / 2 := rfl
    have hr_pos : 0 < r := by linarith [hr_def, norm_nonneg z_max]
    have hr_lt_one : r < 1 := by linarith [hr_def, hz_max_lt]
    have hz_max_r : z_max ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]; linarith [hr_def, hz_max_lt]
    have hA_ann (w : ℂ) (hw1 : r ≤ ‖w‖) (hw2 : ‖w‖ ≤ 1) : A w ≠ 0 := fun hw0 ↦ by
      have hle : ‖w‖ ≤ ‖z_max‖ := hz_max_norm ⟨mem_closedBall_zero_iff.mpr hw2, hw0⟩
      linarith [hr_def, hz_max_lt]
    have hhom_ann :
        (sphereNormMap A r hr_pos.le
          (hA_cont.mono (sphere_subset_closedBall.trans
            (closedBall_subset_closedBall hr_lt_one.le)))
          (fun w hw ↦ hA_ann w (mem_sphere_zero_iff_norm.mp hw).ge
            ((mem_sphere_zero_iff_norm.mp hw).le.trans hr_lt_one.le))).Homotopic mapA := by
      have hrad_mem (p : I × Circle) :
          ((((1 - (p.1 : ℝ)) * r + (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)) ∈ closedBall (0 : ℂ) 1 ∧
            r ≤ ‖((((1 - (p.1 : ℝ)) * r + (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ))‖ := by
        have hs_ge : r ≤ (1 - (p.1 : ℝ)) * r + (p.1 : ℝ) := by
          nlinarith [p.1.2.1, p.1.2.2, hr_lt_one]
        have hs_le : (1 - (p.1 : ℝ)) * r + (p.1 : ℝ) ≤ 1 := by
          nlinarith [p.1.2.1, p.1.2.2, hr_lt_one]
        have hnorm_eq : ‖((((1 - (p.1 : ℝ)) * r + (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ))‖ =
            (1 - (p.1 : ℝ)) * r + (p.1 : ℝ) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos.le.trans hs_ge),
            Circle.norm_coe, mul_one]
        exact ⟨by rw [mem_closedBall_zero_iff, hnorm_eq]; exact hs_le,
          by rw [hnorm_eq]; exact hs_ge⟩
      have hval_c : Continuous fun p : I × Circle ↦
          A ((((1 - (p.1 : ℝ)) * r + (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)) :=
        hA_cont.comp_continuous ((Complex.continuous_ofReal.comp
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            continuous_const).add (continuous_subtype_val.comp continuous_fst))).mul
          (continuous_subtype_val.comp continuous_snd)) (fun p ↦ (hrad_mem p).1)
      exact ⟨{ toFun := fun p ↦ toCircleUnit
                 (A ((((1 - (p.1 : ℝ)) * r + (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)))
                 (hA_ann _ (hrad_mem p).2 (mem_closedBall_zero_iff.mp (hrad_mem p).1))
               continuous_toFun := Continuous.subtype_mk
                 (hval_c.div (Complex.continuous_ofReal.comp hval_c.norm) fun p ↦
                   Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
                     (hA_ann _ (hrad_mem p).2 (mem_closedBall_zero_iff.mp (hrad_mem p).1)))) _
               map_zero_left := fun u ↦ by ext; simp
               map_one_left := fun u ↦ by ext; simp [mapA] }⟩
    have hf_an : AnalyticOnNhd ℂ (deriv h) (closedBall (0 : ℂ) r) :=
      hh.deriv.mono (closedBall_subset_ball hr_lt_one)
    have hf_sph (w : ℂ) (hw : w ∈ sphere (0 : ℂ) r) : deriv h w ≠ 0 := by
      rw [← (hAB_ball w ((closedBall_subset_ball hr_lt_one) (sphere_subset_closedBall hw))).1]
      exact hA_ann w (mem_sphere_zero_iff_norm.mp hw).ge
        ((mem_sphere_zero_iff_norm.mp hw).le.trans hr_lt_one.le)
    have hmap_eq :
        sphereNormMap A r hr_pos.le
          (hA_cont.mono (sphere_subset_closedBall.trans
            (closedBall_subset_closedBall hr_lt_one.le)))
          (fun w hw ↦ hA_ann w (mem_sphere_zero_iff_norm.mp hw).ge
            ((mem_sphere_zero_iff_norm.mp hw).le.trans hr_lt_one.le)) =
        sphereNormMap (deriv h) r hr_pos.le
          (hf_an.continuousOn.mono sphere_subset_closedBall) hf_sph := by
      ext u
      simp [(hAB_ball _ ((closedBall_subset_ball hr_lt_one)
        (sphere_subset_closedBall (mul_circle_mem_sphere hr_pos.le u)))).1]
    have hdeg_r :
        (sphereNormMap (deriv h) r hr_pos.le
          (hf_an.continuousOn.mono sphere_subset_closedBall) hf_sph).circleDegree = 0 := by
      rw [← hmap_eq, ContinuousMap.circleDegree_eq_of_homotopic hhom_ann, hmapA_deg]
    have hdeg_sum := circleDegree_sphereNormMap_eq_finsum_aux
      (∑ᶠ z ∈ ball (0 : ℂ) r, analyticOrderNatAt (deriv h) z) hr_pos hf_an hf_sph rfl
    have hsum_zero : (∑ᶠ z ∈ ball (0 : ℂ) r, analyticOrderNatAt (deriv h) z) = 0 := by omega
    have hr_sph : (r : ℂ) ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hne_all := (hf_an.finsum_analyticOrderNatAt_ball_eq_zero_iff
      ⟨(r : ℂ), sphere_subset_closedBall hr_sph, hf_sph _ hr_sph⟩).mp hsum_zero
    exact hne_all z_max hz_max_r
      (by rw [← (hAB_ball z_max (mem_ball_zero_iff.mpr hz_max_lt)).1]; exact hz_max_Z.2)
  have hA_ne_cb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : A z ≠ 0 := by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
    · exact hA_ne_ball z (mem_ball_zero_iff.mpr hlt)
    · exact hA_ne_sph z (mem_sphere_zero_iff_norm.mpr heq)
  let μ : ℂ → ℂ := fun z ↦ starRingEnd ℂ (B z) / A z
  have hμ_cont : ContinuousOn μ (closedBall (0 : ℂ) 1) :=
    (continuous_star.comp_continuousOn hB_cont).div hA_cont hA_ne_cb
  have hμ_diff : DifferentiableOn ℂ μ (ball (0 : ℂ) 1) := by
    refine (hg.deriv.differentiableOn.div hh.deriv.differentiableOn fun z hz ↦ ?_).congr
      fun z hz ↦ ?_
    · rw [← (hAB_ball z hz).1]; exact hA_ne_ball z hz
    · dsimp [μ]; rw [(hAB_ball z hz).1, (hAB_ball z hz).2]
  have hμ_dc : DiffContOnCl ℂ μ (ball (0 : ℂ) 1) :=
    ⟨hμ_diff, (closure_ball (0 : ℂ) one_ne_zero).symm ▸ hμ_cont⟩
  obtain ⟨w₀, hw₀_sph, hw₀_max⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn ⟨1, by simp⟩
      (continuous_norm.comp_continuousOn (hμ_cont.mono sphere_subset_closedBall))
  have hw₀_lt_one : ‖μ w₀‖ < 1 := by
    dsimp [μ]; rw [norm_div, RCLike.norm_conj]
    exact (div_lt_one (norm_pos_iff.mpr (hA_ne_sph w₀ hw₀_sph))).mpr (hBA_sph w₀ hw₀_sph)
  have hdet_pos_cb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      0 < (fderivWithin ℝ U (closedBall (0 : ℂ) 1) z).det := by
    have hμ_lt : ‖μ z‖ < 1 := lt_of_le_of_lt
      (Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hμ_dc
        (fun w hw ↦ hw₀_max (frontier_ball (0 : ℂ) one_ne_zero ▸ hw))
        ((closure_ball (0 : ℂ) one_ne_zero).symm ▸ hz)) hw₀_lt_one
    dsimp [μ] at hμ_lt
    rw [norm_div, RCLike.norm_conj, div_lt_one (norm_pos_iff.mpr (hA_ne_cb z hz))] at hμ_lt
    rw [det_fderivWithin_eq_wirtinger]
    nlinarith [norm_nonneg (A z), norm_nonneg (B z)]
  have hdet_ball_ne (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (fderiv ℝ U z).det ≠ 0 := by
    rw [← fderivWithin_closedBall_eq_fderiv_of_mem_ball hz]
    exact (hdet_pos_cb z (ball_subset_closedBall hz)).ne'
  obtain ⟨hinj_cl, hbij_ball⟩ := injOn_closure_of_harmonicOnNhd_of_det_ne_zero
    (isJordanDomain_ball 0 one_pos) hB.isJordanDomain hU
    ((closure_ball (0 : ℂ) one_ne_zero).symm ▸ hB.contDiffOn.continuousOn)
    hB.isOrientationPreservingOnBoundary hdet_ball_ne
  have hbij_cb : BijOn U (closedBall (0 : ℂ) 1) (closure D) :=
    bijOn_closedBall_of_bijOn_ball_and_sphere (closure_ball (0 : ℂ) one_ne_zero ▸ hinj_cl)
      hbij_ball
      (frontier_ball (0 : ℂ) one_ne_zero ▸ hB.isOrientationPreservingOnBoundary.bijOn_frontier)
  have hinv_smooth : ContDiffOn ℝ ⊤ (Function.invFunOn U (ball (0 : ℂ) 1)) D := by
    rw [← hbij_ball.image_eq]
    exact (contDiffOn_top_invFunOn_of_harmonicOnNhd isOpen_ball hU hdet_ball_ne hbij_ball.injOn).2
  exact ⟨hdet_pos_cb, hbij_cb, hbij_ball, contDiffOn_top_of_harmonicOnNhd hU, hinv_smooth⟩

/-- Specialization of `alessandrini_nesi_sufficiency` using the ambient derivative `fderiv ℝ U z`
when `U` is `ℝ`-differentiable at every point of `closedBall (0 : ℂ) 1`. -/
theorem alessandrini_nesi_sufficiency_fderiv {D : Set ℂ} {U : ℂ → ℂ}
    (hB : IsC1OrientationPreservingBoundary D U) (hU : HarmonicOnNhd U (ball (0 : ℂ) 1))
    (hdiff : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℝ U z)
    (hdet_bdry : ∀ z ∈ sphere (0 : ℂ) 1, 0 < (fderiv ℝ U z).det) :
    (∀ z ∈ closedBall (0 : ℂ) 1, 0 < (fderiv ℝ U z).det) ∧
      BijOn U (closedBall (0 : ℂ) 1) (closure D) ∧ BijOn U (ball (0 : ℂ) 1) D ∧
      ContDiffOn ℝ ⊤ U (ball (0 : ℂ) 1) ∧
      ContDiffOn ℝ ⊤ (Function.invFunOn U (ball (0 : ℂ) 1)) D := by
  obtain ⟨hpos, hcb, hb, hs, hinv⟩ := alessandrini_nesi_sufficiency hB hU fun z hz ↦ by
    rw [fderivWithin_closedBall_eq_fderiv (sphere_subset_closedBall hz)
      (hdiff z (sphere_subset_closedBall hz))]
    exact hdet_bdry z hz
  refine ⟨fun z hz ↦ ?_, hcb, hb, hs, hinv⟩
  rw [← fderivWithin_closedBall_eq_fderiv hz (hdiff z hz)]; exact hpos z hz

/-- **Alessandrini–Nesi closure-diffeomorphism equivalence**: for a planar harmonic mapping `U` on
`ball (0 : ℂ) 1` with an orientation-preserving `C¹` boundary parameterization onto a Jordan
domain `D`, `U` is a bijection of `closedBall (0 : ℂ) 1` onto `closure D` with nonvanishing
Jacobian determinant on `closedBall (0 : ℂ) 1` if and only if
`0 < (fderivWithin ℝ U (closedBall 0 1) z).det` everywhere on `sphere (0 : ℂ) 1`. -/
theorem alessandrini_nesi_closure_iff {D : Set ℂ} {U : ℂ → ℂ}
    (hB : IsC1OrientationPreservingBoundary D U) (hU : HarmonicOnNhd U (ball (0 : ℂ) 1)) :
    (BijOn U (closedBall (0 : ℂ) 1) (closure D) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, (fderivWithin ℝ U (closedBall (0 : ℂ) 1) z).det ≠ 0) ↔
      ∀ z ∈ sphere (0 : ℂ) 1, 0 < (fderivWithin ℝ U (closedBall (0 : ℂ) 1) z).det := by
  constructor
  · rintro ⟨-, hdet_ne⟩
    let A := wirtingerWithin U
    let B := wirtingerBarWithin U
    obtain ⟨hA_cont, hB_cont⟩ := continuousOn_wirtingerWithin hB.contDiffOn
    let J : ℂ → ℝ := fun z ↦ (fderivWithin ℝ U (closedBall (0 : ℂ) 1) z).det
    have hJ_cont : ContinuousOn J (closedBall (0 : ℂ) 1) := by
      rw [show J = fun z ↦ ‖A z‖ ^ 2 - ‖B z‖ ^ 2 from
        funext fun z ↦ det_fderivWithin_eq_wirtinger U z]
      exact (hA_cont.norm.pow 2).sub (hB_cont.norm.pow 2)
    by_contra hnot_all_pos; push Not at hnot_all_pos
    obtain ⟨z₀, hz₀_sph, hz₀_le⟩ := hnot_all_pos
    have hz₀_cb : z₀ ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz₀_sph
    have hz₀_neg : J z₀ < 0 := lt_of_le_of_ne hz₀_le (hdet_ne z₀ hz₀_cb)
    have hJ_neg_all (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : J z < 0 := by
      refine lt_of_le_of_ne ?_ (hdet_ne z hz)
      by_contra hgt
      obtain ⟨w, hw_cb, hw0⟩ := (convex_closedBall (0 : ℂ) 1).isPreconnected.intermediate_value
        hz₀_cb hz hJ_cont ⟨hz₀_neg.le, (not_le.mp hgt).le⟩
      exact hdet_ne w hw_cb hw0
    have hAB_lt (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : ‖A z‖ < ‖B z‖ := by
      have hneg := hJ_neg_all z hz; dsimp [J] at hneg
      rw [det_fderivWithin_eq_wirtinger] at hneg
      nlinarith [norm_nonneg (A z), norm_nonneg (B z)]
    have hB_ne_cb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : B z ≠ 0 :=
      norm_ne_zero_iff.mp (lt_of_le_of_lt (norm_nonneg _) (hAB_lt z hz)).ne'
    let mapB := sphereNormMap B 1 zero_le_one (hB_cont.mono sphere_subset_closedBall)
      (fun z hz ↦ hB_ne_cb z (sphere_subset_closedBall hz))
    have hmapB_deg : mapB.circleDegree = 0 :=
      circleDegree_sphereNormMap_eq_zero_of_forall_ne_zero zero_le_one hB_cont hB_ne_cb
    let cNegI : Circle :=
      ⟨-Complex.I, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, Complex.norm_I])⟩
    let antiMap : C(Circle, Circle) :=
      mapB * ContinuousMap.const Circle cNegI * (Circle.conjHomeomorph : C(Circle, Circle))
    have hanti_one : antiMap.circleDegree = 1 := by
      refine boundaryTangent_circleDegree_eq_one hB antiMap
        (fun u ↦ B u * starRingEnd ℂ (Complex.I * (u : ℂ))) (fun u ↦ ?_) (fun u ↦ ?_)
      · have hconj : starRingEnd ℂ (Complex.I * (u : ℂ)) =
            (-Complex.I) * (Circle.conjHomeomorph u : ℂ) := by
          rw [map_mul, Complex.conj_I, Circle.coe_conjHomeomorph_apply]
        change (B ((1 : ℂ) * (u : ℂ)) / ‖B ((1 : ℂ) * (u : ℂ))‖) * (-Complex.I) *
            (Circle.conjHomeomorph u : ℂ) = _
        rw [one_mul, hconj, norm_mul, norm_mul, norm_neg, Complex.norm_I,
          Circle.norm_coe, one_mul, mul_one]; ring
      · rw [fderivWithin_apply_wirtinger, add_sub_cancel_right, norm_mul, norm_mul,
          Complex.norm_I, Circle.norm_coe, one_mul, mul_one, norm_mul, RCLike.norm_conj,
          norm_mul, Complex.norm_I, Circle.norm_coe, one_mul, mul_one]
        exact hAB_lt u (sphere_subset_closedBall u.2)
    have hanti_neg_one : antiMap.circleDegree = -1 := by
      dsimp [antiMap]
      rw [ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_mul,
        hmapB_deg, ContinuousMap.circleDegree_const, ContinuousMap.circleDegree_conjHomeomorph]
      ring
    linarith
  · intro hdet_bdry
    obtain ⟨hpos, hbij_cb, -, -, -⟩ := alessandrini_nesi_sufficiency hB hU hdet_bdry
    exact ⟨hbij_cb, fun z hz ↦ (hpos z hz).ne'⟩

/-- Specialization of `alessandrini_nesi_closure_iff` using the ambient derivative `fderiv ℝ U z`
when `U` is `ℝ`-differentiable at every point of `closedBall (0 : ℂ) 1`. -/
theorem alessandrini_nesi_closure_iff_fderiv {D : Set ℂ} {U : ℂ → ℂ}
    (hB : IsC1OrientationPreservingBoundary D U) (hU : HarmonicOnNhd U (ball (0 : ℂ) 1))
    (hdiff : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℝ U z) :
    (BijOn U (closedBall (0 : ℂ) 1) (closure D) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, (fderiv ℝ U z).det ≠ 0) ↔
      ∀ z ∈ sphere (0 : ℂ) 1, 0 < (fderiv ℝ U z).det := by
  have hcb_congr :
      (∀ z ∈ closedBall (0 : ℂ) 1, (fderivWithin ℝ U (closedBall (0 : ℂ) 1) z).det ≠ 0) ↔
        ∀ z ∈ closedBall (0 : ℂ) 1, (fderiv ℝ U z).det ≠ 0 :=
    forall₂_congr fun z hz ↦ by rw [fderivWithin_closedBall_eq_fderiv hz (hdiff z hz)]
  have hsph_congr :
      (∀ z ∈ sphere (0 : ℂ) 1, 0 < (fderivWithin ℝ U (closedBall (0 : ℂ) 1) z).det) ↔
        ∀ z ∈ sphere (0 : ℂ) 1, 0 < (fderiv ℝ U z).det :=
    forall₂_congr fun z hz ↦ by
      rw [fderivWithin_closedBall_eq_fderiv (sphere_subset_closedBall hz)
        (hdiff z (sphere_subset_closedBall hz))]
  rw [← hcb_congr, ← hsph_congr]
  exact alessandrini_nesi_closure_iff hB hU

end Papers.arxiv_2204_09769
