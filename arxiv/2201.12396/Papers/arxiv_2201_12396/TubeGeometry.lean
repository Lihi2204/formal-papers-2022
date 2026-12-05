module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Al-Zoubi, "Tubular Surfaces Whose
   Gauss Map N Satisfies $\Delta^{II}N = \Lambda N$", arXiv:2201.12396 (v1),
   https://arxiv.org/abs/2201.12396. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12396.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Differential Geometry and Second-Form Laplacian of Tubular Surfaces and Anchor Rings

This module computes the coordinate tangents, unit normal (Gauss map), first and second
fundamental forms, Gaussian and mean curvatures, and second-form Beltrami Laplacian
$\Delta^{II}\mathbf{N}$ for tubular surfaces `tubeParam` around regular space curves and for
standard toroidal anchor rings `anchorRingParam` in $\mathbb{E}^3$.

## Main declarations

- `Papers.arxiv_2201_12396.contDiffAt_frenetCurvature`,
  `Papers.arxiv_2201_12396.differentiableAt_deriv_frenetCurvature`,
  `Papers.arxiv_2201_12396.contDiffAt_tubeParam`: $C^3$ regularity of the Frenet curvature,
  principal normal, binormal, and tubular parametrization around a $C^5$ unit-speed curve of
  positive curvature.
- `Papers.arxiv_2201_12396.paramTangent_tubeParam_zero`,
  `Papers.arxiv_2201_12396.paramTangent_tubeParam_one`,
  `Papers.arxiv_2201_12396.normalCross_tubeParam`,
  `Papers.arxiv_2201_12396.normalCross_tubeParam_ne_zero`,
  `Papers.arxiv_2201_12396.unitNormal_tubeParam`: coordinate tangent vectors, nonvanishing
  normal cross product, and Gauss map $\mathbf{N}(u, \phi) = -\cos\phi\,\mathbf{h}(u) -
  \sin\phi\,\mathbf{b}(u)$.
- `Papers.arxiv_2201_12396.firstFundForm_tubeParam`,
  `Papers.arxiv_2201_12396.secondFundFormMat_tubeParam`,
  `Papers.arxiv_2201_12396.gaussCurvature_tubeParam`,
  `Papers.arxiv_2201_12396.meanCurvature_tubeParam`: first and second fundamental forms,
  Gaussian curvature $K = -\kappa\cos\phi / (r\delta)$, and mean curvature
  $2H = (2\delta - 1)/(r\delta)$.
- `Papers.arxiv_2201_12396.beltramiSecondParamVec_unitNormal_tubeParam`: explicit Frenet-frame
  formula for $\Delta^{II}\mathbf{N}$ on a tubular surface where $\cos\phi \neq 0$.

## Source correspondence

Corresponds to Section 3 (`Tubes in \mathbb{E}^3`, lines 261--294 and 328--362) of
`main.tex` (`arXiv:2201.12396v1`):
- Fundamental forms $I$, $II$ and Gaussian curvature $K$ (lines 264--273):
  `firstFundForm_tubeParam`, `secondFundFormMat_tubeParam`, `gaussCurvature_tubeParam`.
- Gauss map $\mathbf{N}(u, \phi) = -\cos\phi\,\mathbf{h} - \sin\phi\,\mathbf{b}$
  (, line 287): `unitNormal_tubeParam`.
- Second-form Laplacian $\Delta^{II}\mathbf{N}$ (, lines 292--293):
  `beltramiSecondParamVec_unitNormal_tubeParam`.
- Anchor-ring Gauss map and $\Delta^{II} N_3$ (, lines 346 and 360):
  `unitNormal_anchorRingParam`, `beltramiSecondParamVec_unitNormal_anchorRingParam_two`.

## Formalization Notes

None.
-/

public section

open InnerProductGeometry ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2201_12396

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private cross-product, coordinate projection, and Weingarten helpers -/

section Helpers

private def coordCLM (i : Fin 2) : ℝ² →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma hasFDerivAt_coord (i : Fin 2) (p : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ q i) (coordCLM i) p :=
  (coordCLM i).hasFDerivAt

private lemma contDiffAt_coord (n : WithTop ℕ∞) (i : Fin 2) (p : ℝ²) :
    ContDiffAt ℝ n (fun q : ℝ² ↦ q i) p :=
  (coordCLM i).contDiff.contDiffAt

private def crossProdBL : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ toLp 2 (ofLp u ⨯₃ ofLp v)
          map_add' := fun v w ↦ by ext k; fin_cases k <;> simp [cross_apply] <;> ring
          map_smul' := fun c v ↦ by ext k; fin_cases k <;> simp [cross_apply] }
      map_add' := fun u₁ u₂ ↦ by ext v k; fin_cases k <;> simp [cross_apply]
      map_smul' := fun c u ↦ by ext v k; fin_cases k <;> simp [cross_apply] }
    1
    fun u v ↦ by
      have hsq : ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          cross_dot_cross]
        have hu : ofLp u ⬝ᵥ ofLp u = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hv : ofLp v ⬝ᵥ ofLp v = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        rw [hu, hv, dotProduct_comm (ofLp v) (ofLp u)]
        nlinarith [sq_nonneg (ofLp u ⬝ᵥ ofLp v)]
      have hle : ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ≤ ‖u‖ * ‖v‖ := by
        nlinarith [norm_nonneg (toLp 2 (ofLp u ⨯₃ ofLp v)),
          mul_nonneg (norm_nonneg u) (norm_nonneg v)]
      simpa [one_mul] using hle

private lemma contDiffAt_crossProd {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : WithTop ℕ∞} {f g : α → ℝ³} {x : α}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun t ↦ toLp 2 (ofLp (f t) ⨯₃ ofLp (g t))) x :=
  (crossProdBL.isBoundedBilinearMap.contDiff.contDiffAt).comp x (hf.prodMk hg)

private lemma binormal_cross_tangent_local {γ : ℝ → ℝ³} {u : ℝ} (hreg : deriv γ u ≠ 0) :
    toLp 2 (ofLp (curveBinormal γ u) ⨯₃ ofLp (curveTangent γ u)) = principalNormal γ u := by
  have hT : ofLp (curveTangent γ u) ⬝ᵥ ofLp (curveTangent γ u) = 1 := by
    have h1 := real_inner_self_eq_norm_sq (curveTangent γ u)
    rw [norm_curveTangent hreg, one_pow,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    exact h1
  have hNT : ofLp (principalNormal γ u) ⬝ᵥ ofLp (curveTangent γ u) = 0 := by
    have h1 := inner_curveTangent_principalNormal γ u
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    exact h1
  ext k
  rw [curveBinormal_def, ofLp_toLp]
  simpa [hT, hNT] using congrFun (cross_cross_eq_smul_sub_smul
    (ofLp (curveTangent γ u)) (ofLp (principalNormal γ u)) (ofLp (curveTangent γ u))) k

private lemma binormal_cross_normal_local {γ : ℝ → ℝ³} {u : ℝ} (hacc : curveNormalAccel γ u ≠ 0) :
    toLp 2 (ofLp (curveBinormal γ u) ⨯₃ ofLp (principalNormal γ u)) = -curveTangent γ u := by
  have hN : ofLp (principalNormal γ u) ⬝ᵥ ofLp (principalNormal γ u) = 1 := by
    have h1 := real_inner_self_eq_norm_sq (principalNormal γ u)
    rw [norm_principalNormal hacc, one_pow, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial] at h1
    exact h1
  have hTN : ofLp (curveTangent γ u) ⬝ᵥ ofLp (principalNormal γ u) = 0 := by
    have h1 := inner_principalNormal_curveTangent γ u
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    exact h1
  ext k
  rw [curveBinormal_def, ofLp_toLp, ofLp_neg, Pi.neg_apply]
  simpa [hN, hTN] using congrFun (cross_cross_eq_smul_sub_smul
    (ofLp (curveTangent γ u)) (ofLp (principalNormal γ u)) (ofLp (principalNormal γ u))) k

private lemma principalNormal_cross_binormal {γ : ℝ → ℝ³} {u : ℝ}
    (hacc : curveNormalAccel γ u ≠ 0) :
    toLp 2 (ofLp (principalNormal γ u) ⨯₃ ofLp (curveBinormal γ u)) = curveTangent γ u := by
  have hBN := binormal_cross_normal_local (γ := γ) hacc
  rw [← cross_anticomm, toLp_neg] at hBN
  exact (neg_eq_iff_eq_neg.mp hBN).trans (neg_neg _)

private lemma tangent_cross_binormal_local {γ : ℝ → ℝ³} {u : ℝ} (hreg : deriv γ u ≠ 0) :
    toLp 2 (ofLp (curveTangent γ u) ⨯₃ ofLp (curveBinormal γ u)) = -principalNormal γ u := by
  have hBT := binormal_cross_tangent_local (γ := γ) hreg
  rw [← cross_anticomm, toLp_neg] at hBT
  exact neg_eq_iff_eq_neg.mp hBT

private lemma secondFundFormMat_apply_eq_neg_inner_fderiv_unitNormal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (i j : Fin 2) :
    secondFundFormMat σ p i j =
      -inner ℝ (fderiv ℝ (unitNormal σ) p (EuclideanSpace.single i 1))
        (paramTangent σ p j) := by
  have hT_diff : DifferentiableAt ℝ (fun q ↦ paramTangent σ q j) p :=
    ((hσ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hnc_diff : DifferentiableAt ℝ (normalCross σ) p :=
    (crossProdBL.differentiableAt.comp p
      (((hσ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _))).clm_apply
      (((hσ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _))
  have hN_diff : DifferentiableAt ℝ (unitNormal σ) p := by
    have hfun : unitNormal σ = fun q ↦ ‖normalCross σ q‖⁻¹ • normalCross σ q := by
      funext q; exact unitNormal_def σ q
    rw [hfun]
    exact ((hnc_diff.norm ℝ hnc).inv (norm_ne_zero_iff.mpr hnc)).smul hnc_diff
  have hzero : (fun q ↦ inner ℝ (unitNormal σ q) (paramTangent σ q j)) = fun _ ↦ (0 : ℝ) := by
    funext q; exact inner_unitNormal_paramTangent σ q j
  have hd := hN_diff.hasFDerivAt.inner ℝ hT_diff.hasFDerivAt
  rw [hzero] at hd
  have h0 := hd.unique (hasFDerivAt_const (0 : ℝ) p)
  have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) h0
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    zero_apply] at hval
  change inner ℝ (unitNormal σ p) (paramSecondDeriv σ p i j) +
    inner ℝ (fderiv ℝ (unitNormal σ) p (EuclideanSpace.single i 1)) (paramTangent σ p j) = 0 at hval
  rw [secondFundFormMat_apply, real_inner_comm]
  linarith

private lemma inv_matrix_fin2_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    M⁻¹ i j = M.det⁻¹ * M.adjugate i j := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rfl

private lemma eventually_unitSpeed_at {γ : ℝ → ℝ³} {U : Set ℝ}
    (hU : IsOpen U) (hspd : IsUnitSpeedOn γ U) {u : ℝ} (hu : u ∈ U) :
    ∀ᶠ s in nhds u, ‖deriv γ s‖ = 1 :=
  Filter.eventually_of_mem (hU.mem_nhds hu) (fun s hs ↦ hspd s hs)

end Helpers

/-! ### Regularity of the Frenet frame and tubular surface parametrization -/

section TubeRegularity

/-- Along a $C^5$ unit-speed curve $\gamma$ on an open set $U$ with positive curvature, the
Frenet curvature $\kappa_\gamma$ is $C^3$ at every $u \in U$. -/
theorem contDiffAt_frenetCurvature {γ : ℝ → ℝ³} {U : Set ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) {u : ℝ} (hu : u ∈ U) :
    ContDiffAt ℝ 3 (frenetCurvature γ) u := by
  have hγ_at : ContDiffAt ℝ 5 γ u := hγ.contDiffAt (hU.mem_nhds hu)
  have hd2 : ContDiffAt ℝ 3 (deriv (deriv γ)) u :=
    (hγ_at.derivWithin (m := 4) (by norm_num)).derivWithin (m := 3) (by norm_num)
  have hacc0 : deriv (deriv γ) u ≠ 0 := by
    intro h0
    have hk := hκ u hu
    rw [frenetCurvature_of_unitSpeed (hγ_at.of_le (by norm_num))
      (eventually_unitSpeed_at hU hspd hu), h0, norm_zero] at hk
    exact lt_irrefl 0 hk
  have hev : frenetCurvature γ =ᶠ[nhds u] fun s ↦ ‖deriv (deriv γ) s‖ := by
    filter_upwards [hU.mem_nhds hu] with s hs
    exact frenetCurvature_of_unitSpeed ((hγ.contDiffAt (hU.mem_nhds hs)).of_le (by norm_num))
      (eventually_unitSpeed_at hU hspd hs)
  exact (hd2.norm ℝ hacc0).congr_of_eventuallyEq hev

/-- Along a $C^5$ unit-speed curve $\gamma$ on an open set $U$ with positive curvature, the
derivative $\kappa'_\gamma$ is differentiable at every $u \in U$. -/
theorem differentiableAt_deriv_frenetCurvature {γ : ℝ → ℝ³} {U : Set ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) {u : ℝ} (hu : u ∈ U) :
    DifferentiableAt ℝ (deriv (frenetCurvature γ)) u :=
  ((contDiffAt_frenetCurvature hU hγ hspd hκ hu).derivWithin (m := 2)
    (by norm_num)).differentiableAt (by norm_num)

/-- Along a $C^5$ unit-speed curve $\gamma$ on an open set $U$ with positive curvature, the
principal normal $N_\gamma$ is $C^3$ at every $u \in U$. -/
theorem contDiffAt_principalNormal {γ : ℝ → ℝ³} {U : Set ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) {u : ℝ} (hu : u ∈ U) :
    ContDiffAt ℝ 3 (principalNormal γ) u := by
  have hγ_at : ContDiffAt ℝ 5 γ u := hγ.contDiffAt (hU.mem_nhds hu)
  have hd2 : ContDiffAt ℝ 3 (deriv (deriv γ)) u :=
    (hγ_at.derivWithin (m := 4) (by norm_num)).derivWithin (m := 3) (by norm_num)
  have hacc0 : deriv (deriv γ) u ≠ 0 := by
    intro h0
    have hk := hκ u hu
    rw [frenetCurvature_of_unitSpeed (hγ_at.of_le (by norm_num))
      (eventually_unitSpeed_at hU hspd hu), h0, norm_zero] at hk
    exact lt_irrefl 0 hk
  have hn0 : ‖deriv (deriv γ) u‖ ≠ 0 := norm_ne_zero_iff.mpr hacc0
  have hev : principalNormal γ =ᶠ[nhds u]
      fun s ↦ ‖deriv (deriv γ) s‖⁻¹ • deriv (deriv γ) s := by
    filter_upwards [hU.mem_nhds hu] with s hs
    rw [principalNormal_def,
      curveNormalAccel_of_unitSpeed ((hγ.contDiffAt (hU.mem_nhds hs)).of_le (by norm_num))
        (eventually_unitSpeed_at hU hspd hs)]
  exact (((hd2.norm ℝ hacc0).inv hn0).smul hd2).congr_of_eventuallyEq hev

/-- Along a $C^5$ unit-speed curve $\gamma$ on an open set $U$ with positive curvature, the
binormal $B_\gamma$ is $C^3$ at every $u \in U$. -/
theorem contDiffAt_curveBinormal {γ : ℝ → ℝ³} {U : Set ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) {u : ℝ} (hu : u ∈ U) :
    ContDiffAt ℝ 3 (curveBinormal γ) u := by
  have hγ_at : ContDiffAt ℝ 5 γ u := hγ.contDiffAt (hU.mem_nhds hu)
  have hd1 : ContDiffAt ℝ 3 (deriv γ) u :=
    (hγ_at.derivWithin (m := 4) (by norm_num)).of_le (by norm_num)
  have hd2 : ContDiffAt ℝ 3 (deriv (deriv γ)) u :=
    (hγ_at.derivWithin (m := 4) (by norm_num)).derivWithin (m := 3) (by norm_num)
  let W : ℝ → ℝ³ := fun s ↦ toLp 2 (ofLp (deriv γ s) ⨯₃ ofLp (deriv (deriv γ) s))
  have hW : ContDiffAt ℝ 3 W u := contDiffAt_crossProd hd1 hd2
  have hW0 : W u ≠ 0 := by
    have hreg : deriv γ u ≠ 0 := by
      intro h0; have hs := hspd u hu; rw [h0, norm_zero] at hs; norm_num at hs
    have hacc : curveNormalAccel γ u ≠ 0 := by
      intro h0; have hk := hκ u hu; rw [frenetCurvature_def, h0, norm_zero, mul_zero] at hk
      exact lt_irrefl 0 hk
    exact (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  have heq : (fun s ↦ ‖W s‖⁻¹ • W s) = curveBinormal γ := by
    funext s; exact (curveBinormal_eq_crossProduct_deriv γ s).symm
  rw [← heq]
  exact ((hW.norm ℝ hW0).inv (norm_ne_zero_iff.mpr hW0)).smul hW

/-- For a $C^5$ unit-speed curve $\gamma$ of positive curvature on an open set $U$, the tubular
parametrization `tubeParam γ r` is $C^3$ at every $p \in \mathbb{R}^2$ with $p_0 \in U$. -/
theorem contDiffAt_tubeParam {γ : ℝ → ℝ³} {U : Set ℝ} (r : ℝ)
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) {p : ℝ²} (hp0 : p 0 ∈ U) :
    ContDiffAt ℝ 3 (tubeParam γ r) p := by
  have hγ_at : ContDiffAt ℝ 3 γ (p 0) :=
    (hγ.contDiffAt (hU.mem_nhds hp0)).of_le (by norm_num)
  have hN_at : ContDiffAt ℝ 3 (principalNormal γ) (p 0) :=
    contDiffAt_principalNormal hU hγ hspd hκ hp0
  have hB_at : ContDiffAt ℝ 3 (curveBinormal γ) (p 0) :=
    contDiffAt_curveBinormal hU hγ hspd hκ hp0
  have hp0_cd : ContDiffAt ℝ 3 (fun q : ℝ² ↦ q 0) p := contDiffAt_coord 3 0 p
  have hp1_cd : ContDiffAt ℝ 3 (fun q : ℝ² ↦ q 1) p := contDiffAt_coord 3 1 p
  have hcos : ContDiffAt ℝ 3 (fun q : ℝ² ↦ r * Real.cos (q 1)) p :=
    contDiffAt_const.mul (Real.contDiff_cos.contDiffAt.comp p hp1_cd)
  have hsin : ContDiffAt ℝ 3 (fun q : ℝ² ↦ r * Real.sin (q 1)) p :=
    contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.comp p hp1_cd)
  exact ((hγ_at.comp p hp0_cd).add (hcos.smul (hN_at.comp p hp0_cd))).add
    (hsin.smul (hB_at.comp p hp0_cd))

end TubeRegularity

/-! ### Coordinate tangents, Gauss map, fundamental forms, and curvatures of tubes -/

section TubeForms

private lemma frenet_regular_at {γ : ℝ → ℝ³} {U : Set ℝ}
    (hspd : IsUnitSpeedOn γ U) (hκ : IsPositiveCurvatureOn γ U) {u : ℝ} (hu : u ∈ U) :
    deriv γ u ≠ 0 ∧ curveNormalAccel γ u ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro h0; have hs := hspd u hu; rw [h0, norm_zero] at hs; norm_num at hs
  · intro h0; have hk := hκ u hu; rw [frenetCurvature_def, h0, norm_zero, mul_zero] at hk
    exact lt_irrefl 0 hk

private lemma hasFDerivAt_tubeParam {γ : ℝ → ℝ³} {U : Set ℝ} (r : ℝ)
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) {p : ℝ²} (hp0 : p 0 ∈ U) :
    HasFDerivAt (tubeParam γ r)
      ((coordCLM 0).smulRight
          (tubeDelta γ r p • curveTangent γ (p 0) -
            (r * frenetTorsion γ (p 0) * Real.sin (p 1)) • principalNormal γ (p 0) +
            (r * frenetTorsion γ (p 0) * Real.cos (p 1)) • curveBinormal γ (p 0)) +
        (coordCLM 1).smulRight
          (-(r * Real.sin (p 1)) • principalNormal γ (p 0) +
            (r * Real.cos (p 1)) • curveBinormal γ (p 0))) p := by
  have hγ_at : ContDiffAt ℝ 5 γ (p 0) := hγ.contDiffAt (hU.mem_nhds hp0)
  have hγ3 : ContDiffAt ℝ 3 γ (p 0) := hγ_at.of_le (by norm_num)
  obtain ⟨hreg, hacc⟩ := frenet_regular_at hspd hκ hp0
  have hspd_p : ‖deriv γ (p 0)‖ = 1 := hspd (p 0) hp0
  have hγ_d : HasFDerivAt (fun q : ℝ² ↦ γ (q 0)) ((coordCLM 0).smulRight (deriv γ (p 0))) p := by
    have h1 := ((hγ3.differentiableAt (by norm_num)).hasFDerivAt).comp p (hasFDerivAt_coord 0 p)
    refine h1.congr_fderiv ?_
    ext v; simp [coordCLM, ContinuousLinearMap.smulRight_apply]
  have hN_d : HasFDerivAt (fun q : ℝ² ↦ principalNormal γ (q 0))
      ((coordCLM 0).smulRight
        (-(‖deriv γ (p 0)‖ * frenetCurvature γ (p 0)) • curveTangent γ (p 0) +
          (‖deriv γ (p 0)‖ * frenetTorsion γ (p 0)) • curveBinormal γ (p 0))) p := by
    have h1 := (hasDerivAt_principalNormal hγ3 hreg hacc).hasFDerivAt.comp p
      (hasFDerivAt_coord 0 p)
    refine h1.congr_fderiv ?_
    ext v; simp [coordCLM, ContinuousLinearMap.smulRight_apply]
  have hB_d : HasFDerivAt (fun q : ℝ² ↦ curveBinormal γ (q 0))
      ((coordCLM 0).smulRight
        (-(‖deriv γ (p 0)‖ * frenetTorsion γ (p 0)) • principalNormal γ (p 0))) p := by
    have h1 := (hasDerivAt_curveBinormal hγ3 hreg hacc).hasFDerivAt.comp p
      (hasFDerivAt_coord 0 p)
    refine h1.congr_fderiv ?_
    ext v; simp [coordCLM, ContinuousLinearMap.smulRight_apply]
  have hcos_d : HasFDerivAt (fun q : ℝ² ↦ r * Real.cos (q 1))
      ((-r * Real.sin (p 1)) • coordCLM 1) p := by
    have h1 := ((Real.hasDerivAt_cos (p 1)).const_mul r).comp_hasFDerivAt p (hasFDerivAt_coord 1 p)
    refine h1.congr_fderiv ?_
    ext v; simp [coordCLM, smul_eq_mul]
  have hsin_d : HasFDerivAt (fun q : ℝ² ↦ r * Real.sin (q 1))
      ((r * Real.cos (p 1)) • coordCLM 1) p := by
    have h1 := ((Real.hasDerivAt_sin (p 1)).const_mul r).comp_hasFDerivAt p (hasFDerivAt_coord 1 p)
    refine h1.congr_fderiv ?_
    ext v; simp [coordCLM, smul_eq_mul]
  have htot := (hγ_d.add (hcos_d.smul hN_d)).add (hsin_d.smul hB_d)
  refine htot.congr_fderiv ?_
  ext v i
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, coordCLM,
    PiLp.proj_apply, ofLp_add, ofLp_sub, ofLp_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, hspd_p, one_mul, curveTangent_def, inv_one,
    tubeDelta_def]
  ring

/-- First coordinate tangent $\partial_u \mathbf{x}(u, \phi)$ of a tubular surface. -/
theorem paramTangent_tubeParam_zero {γ : ℝ → ℝ³} {U : Set ℝ} (r : ℝ)
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) {p : ℝ²} (hp0 : p 0 ∈ U) :
    paramTangent (tubeParam γ r) p 0 =
      tubeDelta γ r p • curveTangent γ (p 0) -
        (r * frenetTorsion γ (p 0) * Real.sin (p 1)) • principalNormal γ (p 0) +
        (r * frenetTorsion γ (p 0) * Real.cos (p 1)) • curveBinormal γ (p 0) := by
  rw [paramTangent_def, (hasFDerivAt_tubeParam r hU hγ hspd hκ hp0).fderiv]
  simp [coordCLM]

/-- Second coordinate tangent $\partial_\phi \mathbf{x}(u, \phi)$ of a tubular surface. -/
theorem paramTangent_tubeParam_one {γ : ℝ → ℝ³} {U : Set ℝ} (r : ℝ)
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) {p : ℝ²} (hp0 : p 0 ∈ U) :
    paramTangent (tubeParam γ r) p 1 =
      -(r * Real.sin (p 1)) • principalNormal γ (p 0) +
        (r * Real.cos (p 1)) • curveBinormal γ (p 0) := by
  rw [paramTangent_def, (hasFDerivAt_tubeParam r hU hγ hspd hκ hp0).fderiv]
  simp [coordCLM]

/-- Normal cross product $\partial_u \mathbf{x} \times \partial_\phi \mathbf{x}$ of a tubular
surface: $\mathbf{x}_u \times \mathbf{x}_\phi = r\delta(-\cos\phi\,\mathbf{h} -
\sin\phi\,\mathbf{b})$. -/
theorem normalCross_tubeParam {γ : ℝ → ℝ³} {U : Set ℝ} (r : ℝ)
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) {p : ℝ²} (hp0 : p 0 ∈ U) :
    normalCross (tubeParam γ r) p =
      (r * tubeDelta γ r p) •
        (-Real.cos (p 1) • principalNormal γ (p 0) - Real.sin (p 1) • curveBinormal γ (p 0)) := by
  obtain ⟨hreg, hacc⟩ := frenet_regular_at hspd hκ hp0
  change crossProdBL (paramTangent (tubeParam γ r) p 0) (paramTangent (tubeParam γ r) p 1) = _
  rw [paramTangent_tubeParam_zero r hU hγ hspd hκ hp0,
    paramTangent_tubeParam_one r hU hγ hspd hκ hp0]
  set T := curveTangent γ (p 0)
  set N := principalNormal γ (p 0)
  set B := curveBinormal γ (p 0)
  have hTN : crossProdBL T N = B := (curveBinormal_def γ (p 0)).symm
  have hTB : crossProdBL T B = -N := tangent_cross_binormal_local hreg
  have hNB : crossProdBL N B = T := principalNormal_cross_binormal hacc
  have hBN : crossProdBL B N = -T := binormal_cross_normal_local hacc
  have hNN : crossProdBL N N = 0 := by
    change toLp 2 (ofLp N ⨯₃ ofLp N) = 0; simp [cross_self]
  have hBB : crossProdBL B B = 0 := by
    change toLp 2 (ofLp B ⨯₃ ofLp B) = 0; simp [cross_self]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, hTN, hTB, hNB,
    hBN, hNN, hBB]
  module

/-- Nonvanishing of `normalCross (tubeParam γ r) p` for admissible tube radii. -/
theorem normalCross_tubeParam_ne_zero {γ : ℝ → ℝ³} {U : Set ℝ} {r : ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) (hr : IsAdmissibleTubeRadius γ r U)
    {p : ℝ²} (hp0 : p 0 ∈ U) :
    normalCross (tubeParam γ r) p ≠ 0 := by
  obtain ⟨hreg, hacc⟩ := frenet_regular_at hspd hκ hp0
  rw [normalCross_tubeParam r hU hγ hspd hκ hp0]
  have hrδ : r * tubeDelta γ r p ≠ 0 := mul_ne_zero hr.1.ne' (tubeDelta_pos hκ hr hp0).ne'
  refine smul_ne_zero hrδ ?_
  intro h0
  have hN1 : ‖principalNormal γ (p 0)‖ = 1 := norm_principalNormal hacc
  have hB1 : ‖curveBinormal γ (p 0)‖ = 1 := norm_curveBinormal hreg hacc
  have hNB : inner ℝ (principalNormal γ (p 0)) (curveBinormal γ (p 0)) = 0 :=
    inner_principalNormal_curveBinormal γ (p 0)
  have hnorm_sq : ‖-Real.cos (p 1) • principalNormal γ (p 0) -
      Real.sin (p 1) • curveBinormal γ (p 0)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [real_inner_smul_left, real_inner_smul_right,
      hNB, inner_curveBinormal_principalNormal, mul_zero, sub_zero]
    simp only [real_inner_self_eq_norm_sq, hN1, hB1, one_pow, mul_one]
    have htrig := Real.sin_sq_add_cos_sq (p 1)
    linarith
  rw [h0, norm_zero] at hnorm_sq
  norm_num at hnorm_sq

/-- **Gauss map of a tubular surface**:
$\mathbf{N}(u, \phi) = -\cos\phi\,\mathbf{h}(u) - \sin\phi\,\mathbf{b}(u)$. -/
theorem unitNormal_tubeParam {γ : ℝ → ℝ³} {U : Set ℝ} {r : ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) (hr : IsAdmissibleTubeRadius γ r U)
    {p : ℝ²} (hp0 : p 0 ∈ U) :
    unitNormal (tubeParam γ r) p =
      -Real.cos (p 1) • principalNormal γ (p 0) - Real.sin (p 1) • curveBinormal γ (p 0) := by
  obtain ⟨hreg, hacc⟩ := frenet_regular_at hspd hκ hp0
  have hN1 : ‖principalNormal γ (p 0)‖ = 1 := norm_principalNormal hacc
  have hB1 : ‖curveBinormal γ (p 0)‖ = 1 := norm_curveBinormal hreg hacc
  have hNB : inner ℝ (principalNormal γ (p 0)) (curveBinormal γ (p 0)) = 0 :=
    inner_principalNormal_curveBinormal γ (p 0)
  have hnorm_sq : ‖-Real.cos (p 1) • principalNormal γ (p 0) -
      Real.sin (p 1) • curveBinormal γ (p 0)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [real_inner_smul_left, real_inner_smul_right,
      hNB, inner_curveBinormal_principalNormal, mul_zero, sub_zero]
    simp only [real_inner_self_eq_norm_sq, hN1, hB1, one_pow, mul_one]
    have htrig := Real.sin_sq_add_cos_sq (p 1)
    linarith
  have hunit_norm : ‖-Real.cos (p 1) • principalNormal γ (p 0) -
      Real.sin (p 1) • curveBinormal γ (p 0)‖ = 1 := by
    nlinarith [norm_nonneg (-Real.cos (p 1) • principalNormal γ (p 0) -
      Real.sin (p 1) • curveBinormal γ (p 0))]
  have hrδ_pos : 0 < r * tubeDelta γ r p := mul_pos hr.1 (tubeDelta_pos hκ hr hp0)
  rw [unitNormal_def, normalCross_tubeParam r hU hγ hspd hκ hp0, norm_smul, Real.norm_eq_abs,
    abs_of_pos hrδ_pos, hunit_norm, mul_one, smul_smul, inv_mul_cancel₀ hrδ_pos.ne', one_smul]

/-- **First fundamental form of a tubular surface** (Section 3, line 264):
$g_{00} = \delta^2 + r^2\tau^2$, $g_{01} = g_{10} = r^2\tau$, $g_{11} = r^2$, with
$\det I = r^2\delta^2$. -/
theorem firstFundForm_tubeParam {γ : ℝ → ℝ³} {U : Set ℝ} (r : ℝ)
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) {p : ℝ²} (hp0 : p 0 ∈ U) :
    firstFundForm (tubeParam γ r) p 0 0 =
        tubeDelta γ r p ^ 2 + r ^ 2 * frenetTorsion γ (p 0) ^ 2 ∧
      firstFundForm (tubeParam γ r) p 0 1 = r ^ 2 * frenetTorsion γ (p 0) ∧
      firstFundForm (tubeParam γ r) p 1 0 = r ^ 2 * frenetTorsion γ (p 0) ∧
      firstFundForm (tubeParam γ r) p 1 1 = r ^ 2 ∧
      (firstFundForm (tubeParam γ r) p).det = r ^ 2 * tubeDelta γ r p ^ 2 := by
  obtain ⟨hreg, hacc⟩ := frenet_regular_at hspd hκ hp0
  have hT1 : ‖curveTangent γ (p 0)‖ = 1 := norm_curveTangent hreg
  have hN1 : ‖principalNormal γ (p 0)‖ = 1 := norm_principalNormal hacc
  have hB1 : ‖curveBinormal γ (p 0)‖ = 1 := norm_curveBinormal hreg hacc
  have htrig := Real.sin_sq_add_cos_sq (p 1)
  have hg00 : firstFundForm (tubeParam γ r) p 0 0 =
      tubeDelta γ r p ^ 2 + r ^ 2 * frenetTorsion γ (p 0) ^ 2 := by
    rw [firstFundForm_apply, paramTangent_tubeParam_zero r hU hγ hspd hκ hp0]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, inner_curveTangent_principalNormal,
      inner_principalNormal_curveTangent, inner_curveTangent_curveBinormal,
      inner_curveBinormal_curveTangent, inner_principalNormal_curveBinormal,
      inner_curveBinormal_principalNormal, mul_zero, add_zero, sub_zero, zero_add]
    simp only [real_inner_self_eq_norm_sq, hT1, hN1, hB1, one_pow, mul_one]
    linear_combination r ^ 2 * frenetTorsion γ (p 0) ^ 2 * htrig
  have hg01 : firstFundForm (tubeParam γ r) p 0 1 = r ^ 2 * frenetTorsion γ (p 0) := by
    rw [firstFundForm_apply, paramTangent_tubeParam_zero r hU hγ hspd hκ hp0,
      paramTangent_tubeParam_one r hU hγ hspd hκ hp0]
    simp only [inner_add_left, inner_add_right, inner_sub_left,
      real_inner_smul_left, real_inner_smul_right, inner_curveTangent_principalNormal,
      inner_curveTangent_curveBinormal, inner_principalNormal_curveBinormal,
      inner_curveBinormal_principalNormal, mul_zero, add_zero, sub_zero, zero_add]
    simp only [real_inner_self_eq_norm_sq, hN1, hB1, one_pow, mul_one]
    linear_combination r ^ 2 * frenetTorsion γ (p 0) * htrig
  have hg10 : firstFundForm (tubeParam γ r) p 1 0 = r ^ 2 * frenetTorsion γ (p 0) := by
    rw [(firstFundForm_isSymm (tubeParam γ r) p).apply 0 1, hg01]
  have hg11 : firstFundForm (tubeParam γ r) p 1 1 = r ^ 2 := by
    rw [firstFundForm_apply, paramTangent_tubeParam_one r hU hγ hspd hκ hp0]
    simp only [inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_principalNormal_curveBinormal,
      inner_curveBinormal_principalNormal, mul_zero, add_zero, zero_add]
    simp only [real_inner_self_eq_norm_sq, hN1, hB1, one_pow, mul_one]
    linear_combination r ^ 2 * htrig
  refine ⟨hg00, hg01, hg10, hg11, ?_⟩
  rw [Matrix.det_fin_two, hg00, hg01, hg10, hg11]
  ring

private lemma hasFDerivAt_unitNormal_tubeParam {γ : ℝ → ℝ³} {U : Set ℝ} {r : ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) (hr : IsAdmissibleTubeRadius γ r U)
    {p : ℝ²} (hp0 : p 0 ∈ U) :
    HasFDerivAt (unitNormal (tubeParam γ r))
      ((coordCLM 0).smulRight
          ((frenetCurvature γ (p 0) * Real.cos (p 1)) • curveTangent γ (p 0) +
            (frenetTorsion γ (p 0) * Real.sin (p 1)) • principalNormal γ (p 0) -
            (frenetTorsion γ (p 0) * Real.cos (p 1)) • curveBinormal γ (p 0)) +
        (coordCLM 1).smulRight
          (Real.sin (p 1) • principalNormal γ (p 0) -
            Real.cos (p 1) • curveBinormal γ (p 0))) p := by
  have hγ_at : ContDiffAt ℝ 5 γ (p 0) := hγ.contDiffAt (hU.mem_nhds hp0)
  have hγ3 : ContDiffAt ℝ 3 γ (p 0) := hγ_at.of_le (by norm_num)
  obtain ⟨hreg, hacc⟩ := frenet_regular_at hspd hκ hp0
  have hspd_p : ‖deriv γ (p 0)‖ = 1 := hspd (p 0) hp0
  have hN_d : HasFDerivAt (fun q : ℝ² ↦ principalNormal γ (q 0))
      ((coordCLM 0).smulRight
        (-(‖deriv γ (p 0)‖ * frenetCurvature γ (p 0)) • curveTangent γ (p 0) +
          (‖deriv γ (p 0)‖ * frenetTorsion γ (p 0)) • curveBinormal γ (p 0))) p := by
    have h1 := (hasDerivAt_principalNormal hγ3 hreg hacc).hasFDerivAt.comp p
      (hasFDerivAt_coord 0 p)
    refine h1.congr_fderiv ?_
    ext v; simp [coordCLM, ContinuousLinearMap.smulRight_apply]
  have hB_d : HasFDerivAt (fun q : ℝ² ↦ curveBinormal γ (q 0))
      ((coordCLM 0).smulRight
        (-(‖deriv γ (p 0)‖ * frenetTorsion γ (p 0)) • principalNormal γ (p 0))) p := by
    have h1 := (hasDerivAt_curveBinormal hγ3 hreg hacc).hasFDerivAt.comp p
      (hasFDerivAt_coord 0 p)
    refine h1.congr_fderiv ?_
    ext v; simp [coordCLM, ContinuousLinearMap.smulRight_apply]
  have hcos_d : HasFDerivAt (fun q : ℝ² ↦ -Real.cos (q 1))
      ((Real.sin (p 1)) • coordCLM 1) p := by
    have h1 := (Real.hasDerivAt_cos (p 1)).neg.comp_hasFDerivAt p (hasFDerivAt_coord 1 p)
    refine h1.congr_fderiv ?_
    ext v; simp [coordCLM, smul_eq_mul]
  have hsin_d : HasFDerivAt (fun q : ℝ² ↦ Real.sin (q 1))
      ((Real.cos (p 1)) • coordCLM 1) p := by
    have h1 := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p (hasFDerivAt_coord 1 p)
    refine h1.congr_fderiv ?_
    ext v; simp [coordCLM, smul_eq_mul]
  have hev : unitNormal (tubeParam γ r) =ᶠ[nhds p]
      fun q : ℝ² ↦ -Real.cos (q 1) • principalNormal γ (q 0) -
        Real.sin (q 1) • curveBinormal γ (q 0) := by
    filter_upwards [(hasFDerivAt_coord 0 p).continuousAt.preimage_mem_nhds (hU.mem_nhds hp0)] with
      q hq0
    exact unitNormal_tubeParam hU hγ hspd hκ hr hq0
  refine ((hcos_d.smul hN_d).sub (hsin_d.smul hB_d)).congr_of_eventuallyEq hev |>.congr_fderiv ?_
  ext v i
  simp only [add_apply, sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, coordCLM,
    PiLp.proj_apply, ofLp_add, ofLp_sub, ofLp_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, hspd_p, one_mul]
  ring

/-- **Second fundamental form of a tubular surface** (Section 3, line 267):
$b_{00} = -\kappa\delta\cos\phi + r\tau^2$, $b_{01} = b_{10} = r\tau$, $b_{11} = r$, with
$\det II = -r\kappa\delta\cos\phi$. -/
theorem secondFundFormMat_tubeParam {γ : ℝ → ℝ³} {U : Set ℝ} {r : ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) (hr : IsAdmissibleTubeRadius γ r U)
    {p : ℝ²} (hp0 : p 0 ∈ U) :
    secondFundFormMat (tubeParam γ r) p 0 0 =
        -frenetCurvature γ (p 0) * tubeDelta γ r p * Real.cos (p 1) +
          r * frenetTorsion γ (p 0) ^ 2 ∧
      secondFundFormMat (tubeParam γ r) p 0 1 = r * frenetTorsion γ (p 0) ∧
      secondFundFormMat (tubeParam γ r) p 1 0 = r * frenetTorsion γ (p 0) ∧
      secondFundFormMat (tubeParam γ r) p 1 1 = r ∧
      (secondFundFormMat (tubeParam γ r) p).det =
        -r * frenetCurvature γ (p 0) * tubeDelta γ r p * Real.cos (p 1) := by
  have hσ3 : ContDiffAt ℝ 3 (tubeParam γ r) p := contDiffAt_tubeParam r hU hγ hspd hκ hp0
  have hσ2 : ContDiffAt ℝ 2 (tubeParam γ r) p := hσ3.of_le (by norm_num)
  have hnc : normalCross (tubeParam γ r) p ≠ 0 :=
    normalCross_tubeParam_ne_zero hU hγ hspd hκ hr hp0
  obtain ⟨hreg, hacc⟩ := frenet_regular_at hspd hκ hp0
  have hT1 : ‖curveTangent γ (p 0)‖ = 1 := norm_curveTangent hreg
  have hN1 : ‖principalNormal γ (p 0)‖ = 1 := norm_principalNormal hacc
  have hB1 : ‖curveBinormal γ (p 0)‖ = 1 := norm_curveBinormal hreg hacc
  have htrig := Real.sin_sq_add_cos_sq (p 1)
  have hfN := (hasFDerivAt_unitNormal_tubeParam hU hγ hspd hκ hr hp0).fderiv
  have hb00 : secondFundFormMat (tubeParam γ r) p 0 0 =
      -frenetCurvature γ (p 0) * tubeDelta γ r p * Real.cos (p 1) +
        r * frenetTorsion γ (p 0) ^ 2 := by
    rw [secondFundFormMat_apply_eq_neg_inner_fderiv_unitNormal hσ2 hnc 0 0, hfN,
      paramTangent_tubeParam_zero r hU hγ hspd hκ hp0]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, coordCLM, PiLp.proj_apply,
      PiLp.single_apply, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), one_smul, zero_smul, add_zero,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, inner_curveTangent_principalNormal,
      inner_principalNormal_curveTangent, inner_curveTangent_curveBinormal,
      inner_curveBinormal_curveTangent, inner_principalNormal_curveBinormal,
      inner_curveBinormal_principalNormal, mul_zero, sub_zero, zero_add]
    simp only [real_inner_self_eq_norm_sq, hT1, hN1, hB1, one_pow, mul_one]
    linear_combination r * frenetTorsion γ (p 0) ^ 2 * htrig
  have hb01 : secondFundFormMat (tubeParam γ r) p 0 1 = r * frenetTorsion γ (p 0) := by
    rw [secondFundFormMat_apply_eq_neg_inner_fderiv_unitNormal hσ2 hnc 0 1, hfN,
      paramTangent_tubeParam_one r hU hγ hspd hκ hp0]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, coordCLM, PiLp.proj_apply,
      PiLp.single_apply, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), one_smul, zero_smul, add_zero,
      inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, inner_curveTangent_principalNormal,
      inner_curveTangent_curveBinormal, inner_principalNormal_curveBinormal,
      inner_curveBinormal_principalNormal, mul_zero, sub_zero, zero_add]
    simp only [real_inner_self_eq_norm_sq, hN1, hB1, one_pow, mul_one]
    linear_combination r * frenetTorsion γ (p 0) * htrig
  have hb10 : secondFundFormMat (tubeParam γ r) p 1 0 = r * frenetTorsion γ (p 0) := by
    rw [(secondFundFormMat_isSymm hσ2).apply 0 1, hb01]
  have hb11 : secondFundFormMat (tubeParam γ r) p 1 1 = r := by
    rw [secondFundFormMat_apply_eq_neg_inner_fderiv_unitNormal hσ2 hnc 1 1, hfN,
      paramTangent_tubeParam_one r hU hγ hspd hκ hp0]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, coordCLM, PiLp.proj_apply,
      PiLp.single_apply, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), one_smul, zero_smul,
      zero_add, inner_add_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, inner_principalNormal_curveBinormal,
      inner_curveBinormal_principalNormal, mul_zero, sub_zero]
    simp only [real_inner_self_eq_norm_sq, hN1, hB1, one_pow, mul_one]
    linear_combination r * htrig
  refine ⟨hb00, hb01, hb10, hb11, ?_⟩
  rw [Matrix.det_fin_two, hb00, hb01, hb10, hb11]
  ring

/-- **Gaussian curvature of a tubular surface** (Section 3, line 272):
$K(u, \phi) = -\frac{\kappa(u)\cos\phi}{r\,\delta(u, \phi)}$. -/
theorem gaussCurvature_tubeParam {γ : ℝ → ℝ³} {U : Set ℝ} {r : ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) (hr : IsAdmissibleTubeRadius γ r U)
    {p : ℝ²} (hp0 : p 0 ∈ U) :
    gaussCurvature (tubeParam γ r) p =
      -(frenetCurvature γ (p 0) * Real.cos (p 1)) / (r * tubeDelta γ r p) := by
  have hnc := normalCross_tubeParam_ne_zero hU hγ hspd hκ hr hp0
  obtain ⟨_, _, _, _, hdetI⟩ := firstFundForm_tubeParam r hU hγ hspd hκ hp0
  obtain ⟨_, _, _, _, hdetII⟩ := secondFundFormMat_tubeParam hU hγ hspd hκ hr hp0
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hδ_ne : tubeDelta γ r p ≠ 0 := (tubeDelta_pos hκ hr hp0).ne'
  rw [gaussCurvature_eq_det_div hnc, hdetII, hdetI]
  field_simp [hr_ne, hδ_ne]

/-- Nonvanishing of Gaussian curvature on a tubular surface wherever $\cos\phi \neq 0$. -/
theorem gaussCurvature_tubeParam_ne_zero {γ : ℝ → ℝ³} {U : Set ℝ} {r : ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) (hr : IsAdmissibleTubeRadius γ r U)
    {p : ℝ²} (hp0 : p 0 ∈ U) (hcos : Real.cos (p 1) ≠ 0) :
    gaussCurvature (tubeParam γ r) p ≠ 0 := by
  rw [gaussCurvature_tubeParam hU hγ hspd hκ hr hp0]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (hκ (p 0) hp0).ne' hcos))
    (mul_ne_zero hr.1.ne' (tubeDelta_pos hκ hr hp0).ne')

/-- Twice the mean curvature of a tubular surface:
$2H(u, \phi) = \frac{2\delta(u, \phi) - 1}{r\,\delta(u, \phi)}$. -/
theorem two_mul_meanCurvature_tubeParam {γ : ℝ → ℝ³} {U : Set ℝ} {r : ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) (hr : IsAdmissibleTubeRadius γ r U)
    {p : ℝ²} (hp0 : p 0 ∈ U) :
    2 * meanCurvature (tubeParam γ r) p =
      (2 * tubeDelta γ r p - 1) / (r * tubeDelta γ r p) := by
  have hσ2 : ContDiffAt ℝ 2 (tubeParam γ r) p :=
    (contDiffAt_tubeParam r hU hγ hspd hκ hp0).of_le (by norm_num)
  have hnc := normalCross_tubeParam_ne_zero hU hγ hspd hκ hr hp0
  obtain ⟨hg00, hg01, _, hg11, _⟩ := firstFundForm_tubeParam r hU hγ hspd hκ hp0
  obtain ⟨hb00, hb01, _, hb11, _⟩ := secondFundFormMat_tubeParam hU hγ hspd hκ hr hp0
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hδ_ne : tubeDelta γ r p ≠ 0 := (tubeDelta_pos hκ hr hp0).ne'
  rw [meanCurvature_eq_div_symm hσ2 hnc, hg00, hg01, hg11, hb00, hb01, hb11]
  field_simp [hr_ne, hδ_ne]
  rw [tubeDelta_def]
  ring

/-! ### Second-form Laplacian of the Gauss map of a tubular surface -/

private lemma partialDeriv_gaussCurvature_tubeParam {γ : ℝ → ℝ³} {U : Set ℝ} {r : ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) (hr : IsAdmissibleTubeRadius γ r U)
    {p : ℝ²} (hp0 : p 0 ∈ U) :
    PaperLib.Curvilinear.partialDeriv 0 (gaussCurvature (tubeParam γ r)) p =
        -(deriv (frenetCurvature γ) (p 0) * Real.cos (p 1)) / (r * tubeDelta γ r p ^ 2) ∧
      PaperLib.Curvilinear.partialDeriv 1 (gaussCurvature (tubeParam γ r)) p =
        (frenetCurvature γ (p 0) * Real.sin (p 1)) / (r * tubeDelta γ r p ^ 2) := by
  have hev : gaussCurvature (tubeParam γ r) =ᶠ[nhds p]
      (-((fun q : ℝ² ↦ frenetCurvature γ (q 0)) * (fun q : ℝ² ↦ Real.cos (q 1)))) *
        (fun q : ℝ² ↦ (r * tubeDelta γ r q)⁻¹) := by
    filter_upwards [(hasFDerivAt_coord 0 p).continuousAt.preimage_mem_nhds (hU.mem_nhds hp0)] with
      q hq0
    simp only [Pi.mul_apply, Pi.neg_apply, ← div_eq_mul_inv]
    exact gaussCurvature_tubeParam hU hγ hspd hκ hr hq0
  have hκ_diff : DifferentiableAt ℝ (frenetCurvature γ) (p 0) :=
    (contDiffAt_frenetCurvature hU hγ hspd hκ hp0).differentiableAt (by norm_num)
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hδ_ne : tubeDelta γ r p ≠ 0 := (tubeDelta_pos hκ hr hp0).ne'
  have hp0_d : HasFDerivAt (fun q : ℝ² ↦ q 0) (coordCLM 0) p := hasFDerivAt_coord 0 p
  have hp1_d : HasFDerivAt (fun q : ℝ² ↦ q 1) (coordCLM 1) p := hasFDerivAt_coord 1 p
  have hκ_at : HasFDerivAt (frenetCurvature γ) (fderiv ℝ (frenetCurvature γ) (p 0)) (p 0) :=
    hκ_diff.hasFDerivAt
  have hκq_d : HasFDerivAt (fun q : ℝ² ↦ frenetCurvature γ (q 0))
      (fderiv ℝ (frenetCurvature γ) (p 0) ∘L coordCLM 0) p :=
    HasFDerivAt.comp p hκ_at hp0_d
  have hcos_d : HasFDerivAt (fun q : ℝ² ↦ Real.cos (q 1))
      ((-Real.sin (p 1)) • coordCLM 1) p := by
    have h1 := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p hp1_d
    refine h1.congr_fderiv ?_
    ext v; simp [coordCLM, smul_eq_mul]
  have hnum_d := (hκq_d.mul hcos_d).neg
  have hden_d : HasFDerivAt (fun q : ℝ² ↦ r * tubeDelta γ r q)
      ((-r ^ 2 * Real.cos (p 1)) • (fderiv ℝ (frenetCurvature γ) (p 0) ∘L coordCLM 0) +
        (r ^ 2 * frenetCurvature γ (p 0) * Real.sin (p 1)) • coordCLM 1) p := by
    have hδ_eq : (fun q : ℝ² ↦ r * tubeDelta γ r q) =
        fun q ↦ r - r ^ 2 * (frenetCurvature γ (q 0) * Real.cos (q 1)) := by
      funext q; simp only [tubeDelta_def]; ring
    rw [hδ_eq]
    have hd := (hasFDerivAt_const (r : ℝ) p).sub
      ((hasFDerivAt_const (r ^ 2) p).mul (hκq_d.mul hcos_d))
    refine hd.congr_fderiv ?_
    ext v
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_apply,
      coordCLM, PiLp.proj_apply, smul_eq_mul]
    ring
  have hinv_d : HasFDerivAt (fun q : ℝ² ↦ (r * tubeDelta γ r q)⁻¹)
      ((-((r * tubeDelta γ r p) ^ 2)⁻¹) •
        ((-r ^ 2 * Real.cos (p 1)) • (fderiv ℝ (frenetCurvature γ) (p 0) ∘L coordCLM 0) +
          (r ^ 2 * frenetCurvature γ (p 0) * Real.sin (p 1)) • coordCLM 1)) p :=
    (hasDerivAt_inv (mul_ne_zero hr_ne hδ_ne)).comp_hasFDerivAt p hden_d
  have hquot := (hnum_d.mul hinv_d).congr_of_eventuallyEq hev
  refine ⟨?_, ?_⟩
  · rw [PaperLib.Curvilinear.partialDeriv_eq_fderiv, hquot.fderiv]
    simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Pi.neg_apply, Pi.mul_apply, coordCLM, PiLp.proj_apply, PiLp.single_apply, ↓reduceIte,
      (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_zero, zero_add, add_zero]
    rw [deriv]
    field_simp [hr_ne, hδ_ne]
    rw [tubeDelta_def]
    ring
  · rw [PaperLib.Curvilinear.partialDeriv_eq_fderiv, hquot.fderiv]
    simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Pi.neg_apply, Pi.mul_apply, coordCLM, PiLp.proj_apply, PiLp.single_apply, ↓reduceIte,
      (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one, map_zero, mul_zero]
    field_simp [hr_ne, hδ_ne]
    rw [tubeDelta_def]
    ring

/-- **Second-form Laplacian of the Gauss map of a tubular surface** (, lines
292--293): at every point $(u, \phi)$ where $u \in U$ and $\cos\phi \neq 0$,
$$\Delta^{II}\mathbf{N} = \frac{\beta}{2\kappa\delta^2\cos\phi}\mathbf{t} +
\left(\frac{\sin^2\phi}{2r\delta\cos\phi} + \frac{\cos\phi}{r\delta} -
\frac{2\cos\phi}{r}\right)\mathbf{h} + \frac{(1 - 4\delta)\sin\phi}{2r\delta}\mathbf{b}.$$ -/
theorem beltramiSecondParamVec_unitNormal_tubeParam {γ : ℝ → ℝ³} {U : Set ℝ} {r : ℝ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 5 γ U) (hspd : IsUnitSpeedOn γ U)
    (hκ : IsPositiveCurvatureOn γ U) (hr : IsAdmissibleTubeRadius γ r U)
    {p : ℝ²} (hp0 : p 0 ∈ U) (hcos : Real.cos (p 1) ≠ 0) :
    beltramiSecondParamVec (secondFundFormMat (tubeParam γ r)) (unitNormal (tubeParam γ r)) p =
      (tubeBeta γ p /
          (2 * frenetCurvature γ (p 0) * tubeDelta γ r p ^ 2 * Real.cos (p 1))) •
        curveTangent γ (p 0) +
      (Real.sin (p 1) ^ 2 / (2 * r * tubeDelta γ r p * Real.cos (p 1)) +
          Real.cos (p 1) / (r * tubeDelta γ r p) - 2 * Real.cos (p 1) / r) •
        principalNormal γ (p 0) +
      ((1 - 4 * tubeDelta γ r p) * Real.sin (p 1) / (2 * r * tubeDelta γ r p)) •
        curveBinormal γ (p 0) := by
  have hσ3 : ContDiffAt ℝ 3 (tubeParam γ r) p := contDiffAt_tubeParam r hU hγ hspd hκ hp0
  have hnc := normalCross_tubeParam_ne_zero hU hγ hspd hκ hr hp0
  have hK_ne := gaussCurvature_tubeParam_ne_zero hU hγ hspd hκ hr hp0 hcos
  rw [beltramiSecondParamVec_unitNormal_eq hσ3 hnc hK_ne, firstFundGrad_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, invFirstFundForm_def,
    inv_matrix_fin2_apply (firstFundForm (tubeParam γ r) p), Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  obtain ⟨hg00, hg01, hg10, hg11, hdetI⟩ := firstFundForm_tubeParam r hU hγ hspd hκ hp0
  obtain ⟨hdK0, hdK1⟩ := partialDeriv_gaussCurvature_tubeParam hU hγ hspd hκ hr hp0
  rw [hg00, hg01, hg10, hg11, hdetI, hdK0, hdK1,
    gaussCurvature_tubeParam hU hγ hspd hκ hr hp0,
    two_mul_meanCurvature_tubeParam hU hγ hspd hκ hr hp0,
    unitNormal_tubeParam hU hγ hspd hκ hr hp0,
    paramTangent_tubeParam_zero r hU hγ hspd hκ hp0,
    paramTangent_tubeParam_one r hU hγ hspd hκ hp0]
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hδ_ne : tubeDelta γ r p ≠ 0 := (tubeDelta_pos hκ hr hp0).ne'
  have hκ_ne : frenetCurvature γ (p 0) ≠ 0 := (hκ (p 0) hp0).ne'
  set T := curveTangent γ (p 0)
  set N := principalNormal γ (p 0)
  set B := curveBinormal γ (p 0)
  let F (a b c : ℝ) : ℝ³ := a • T + b • N + c • B
  have hT_F : T = F 1 0 0 := by simp [F]
  have hN_F : N = F 0 1 0 := by simp [F]
  have hB_F : B = F 0 0 1 := by simp [F]
  have hF_add : ∀ a0 b0 c0 a1 b1 c1 : ℝ,
      F a0 b0 c0 + F a1 b1 c1 = F (a0 + a1) (b0 + b1) (c0 + c1) := fun _ _ _ _ _ _ ↦ by
    simp only [F, add_smul]; abel
  have hF_sub : ∀ a0 b0 c0 a1 b1 c1 : ℝ,
      F a0 b0 c0 - F a1 b1 c1 = F (a0 - a1) (b0 - b1) (c0 - c1) := fun _ _ _ _ _ _ ↦ by
    simp only [F, sub_eq_add_neg, neg_add, neg_smul, add_smul]; abel
  have hF_smul : ∀ (k a b c : ℝ), k • F a b c = F (k * a) (k * b) (k * c) := fun _ _ _ _ ↦ by
    simp only [F, smul_add, smul_smul]
  have hF_eq : ∀ a0 b0 c0 a1 b1 c1 : ℝ,
      a0 = a1 → b0 = b1 → c0 = c1 → F a0 b0 c0 = F a1 b1 c1 := fun _ _ _ _ _ _ h1 h2 h3 ↦ by
    rw [h1, h2, h3]
  rw [hT_F, hN_F, hB_F]
  simp only [hF_smul, hF_add, hF_sub]
  refine hF_eq _ _ _ _ _ _ ?_ ?_ ?_
  all_goals
    rw [tubeBeta_def]
    field_simp [hr_ne, hδ_ne, hκ_ne, hcos]
    ring

end TubeForms

end Papers.arxiv_2201_12396
