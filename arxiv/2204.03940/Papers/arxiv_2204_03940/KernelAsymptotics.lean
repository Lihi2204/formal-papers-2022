module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Tadej Kanduc, Maria Lucia
   Sampoli, Alessandra Sestini, "IgA-BEM for 3D Helmholtz problems on multi-patch domains using
   B-spline tailored numerical integration", arXiv:2204.03940 (v1),
   https://arxiv.org/abs/2204.03940. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03940.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Fundamental Form Bridges and Directional Kernel Asymptotics

This module formalizes the differential-geometric bridges and directional polar asymptotics of
parametric surface patches in $\mathbb{R}^3$ from `arXiv:2204.03940v1`:

1. **Fundamental form bridges and positive definiteness**: matrix representation of
   `ParametricSurface.firstFundForm` in terms of `coeffE`, `coeffF`, `coeffG`, quadratic form
   identities linking `firstFundQuad` and `metricRadius` to `‖fderiv ℝ F s z‖`, area-element
   bridges from `coeffL`, `coeffM`, `coeffN` to `ParametricSurface.secondFundFormMat`, and strict
   positivity of the directional quadratic denominator on regular patches.
2. **Directional Taylor asymptotics, polar limits, and diagonal discontinuity**: second-order
   Taylor remainder bounds on segments, directional asymptotics of `relDisp`, `normalCross`,
   `chordDist ^ 2`, and the normal-chord inner product, directional limits of `ρ / chordDist` and
   `inner ℝ relDisp normalCross / chordDist ^ 2` as `ρ → 0⁺`, the smooth curved witness patch
   `curvedWitnessPatch`, and non-existence of continuous extensions of `g1` and `g2` at the
   diagonal.

## Main declarations

* `Papers.arxiv_2204_03940.firstFundForm_eq_matrix`,
  `Papers.arxiv_2204_03940.firstFundQuad_eq_dotProduct_firstFundForm`,
  `Papers.arxiv_2204_03940.firstFundQuad_eq_norm_fderiv_sq`,
  `Papers.arxiv_2204_03940.metricRadius_eq_norm_fderiv`,
  `Papers.arxiv_2204_03940.coeffL_eq_surfaceAreaElement_mul`,
  `Papers.arxiv_2204_03940.coeffM_eq_surfaceAreaElement_mul`,
  `Papers.arxiv_2204_03940.coeffN_eq_surfaceAreaElement_mul`,
  `Papers.arxiv_2204_03940.firstFundForm_isSymm_and_posDef`,
  `Papers.arxiv_2204_03940.firstFundQuad_pos`,
  `Papers.arxiv_2204_03940.norm_unitDir`,
  `Papers.arxiv_2204_03940.firstFundQuad_unitDir_pos`
* `Papers.arxiv_2204_03940.norm_sub_secondOrderTaylor_le`,
  `Papers.arxiv_2204_03940.relDisp_asymptotic`,
  `Papers.arxiv_2204_03940.normalCross_asymptotic`,
  `Papers.arxiv_2204_03940.chordDist_sq_asymptotic`,
  `Papers.arxiv_2204_03940.relDisp_inner_normalCross_asymptotic`,
  `Papers.arxiv_2204_03940.prop1_lim1`, `Papers.arxiv_2204_03940.prop1_lim2`,
  `Papers.arxiv_2204_03940.prop1_lim1_of_isRegularPatch`,
  `Papers.arxiv_2204_03940.prop1_lim2_of_isRegularPatch`
* `Papers.arxiv_2204_03940.curvedWitnessPatch`,
  `Papers.arxiv_2204_03940.contDiff_curvedWitnessPatch`,
  `Papers.arxiv_2204_03940.isRegularPatch_curvedWitnessPatch`,
  `Papers.arxiv_2204_03940.curvedWitness_coeffs`,
  `Papers.arxiv_2204_03940.not_exists_continuousExtension_g1_g2`

## Source correspondence

`Main_rev_all.tex` (`arXiv:2204.03940v1`), proved under standard
Lean axioms:
* Section 7 Appendix (, lines 905–939, , ,
  , , , ): `firstFundForm_eq_matrix`,
  `firstFundQuad_eq_dotProduct_firstFundForm`, `firstFundQuad_eq_norm_fderiv_sq`,
  `metricRadius_eq_norm_fderiv`, `coeffL_eq_surfaceAreaElement_mul`,
  `coeffM_eq_surfaceAreaElement_mul`, `coeffN_eq_surfaceAreaElement_mul`,
  `firstFundForm_isSymm_and_posDef`, `firstFundQuad_pos`, `firstFundQuad_unitDir_pos`,
  `relDisp_asymptotic`, `normalCross_asymptotic`, `chordDist_sq_asymptotic`,
  `relDisp_inner_normalCross_asymptotic`, `prop1_lim1`, `prop1_lim2`,
  `prop1_lim1_of_isRegularPatch`, `prop1_lim2_of_isRegularPatch`,
  `not_exists_continuousExtension_g1_g2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03940

open Asymptotics Filter InnerProductSpace Matrix Metric ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

noncomputable section

/-! ### 1. Fundamental Form Bridges and Positive Definiteness -/

/-- The $2 \times 2$ first fundamental form matrix at $\mathbf{s}$ has entries
$\begin{pmatrix} E(\mathbf{s}) & F(\mathbf{s}) \\ F(\mathbf{s}) & G(\mathbf{s}) \end{pmatrix}$. -/
theorem firstFundForm_eq_matrix (F : ℝ² → ℝ³) (s : ℝ²) :
    firstFundForm F s = Matrix.of ![![coeffE F s, coeffF F s], ![coeffF F s, coeffG F s]] := by
  ext i j; fin_cases i <;> fin_cases j
  · exact (coeffE_apply F s).symm
  · exact (coeffF_apply F s).symm
  · simpa [firstFundForm_apply, coeffF_def] using
      real_inner_comm (paramTangent F s 0) (paramTangent F s 1)
  · exact (coeffG_apply F s).symm

/-- The bivariate quadratic form `firstFundQuad` agrees with the matrix quadratic form
$\mathbf{z}^\top M_{\mathbf{s}} \mathbf{z}$ of `ParametricSurface.firstFundForm`. -/
theorem firstFundQuad_eq_dotProduct_firstFundForm (F : ℝ² → ℝ³) (s z : ℝ²) :
    firstFundQuad F s z = ofLp z ⬝ᵥ (firstFundForm F s *ᵥ ofLp z) := by
  rw [firstFundQuad_def, firstFundForm_eq_matrix]
  simp [dotProduct, mulVec, Fin.sum_univ_two]; ring

/-- The quadratic form `firstFundQuad F s z` equals the squared Euclidean norm
$\|D\mathbf{F}(\mathbf{s})(\mathbf{z})\|_2^2$ of the tangent pushforward. -/
theorem firstFundQuad_eq_norm_fderiv_sq (F : ℝ² → ℝ³) (s z : ℝ²) :
    firstFundQuad F s z = ‖fderiv ℝ F s z‖ ^ 2 := by
  rw [firstFundQuad_eq_dotProduct_firstFundForm,
    ← inner_fderiv_eq_dotProduct_firstFundForm_mulVec, real_inner_self_eq_norm_sq]

/-- The intrinsic tangent metric radius $R_{\mathbf{s}}(\mathbf{z})$ equals
$\|D\mathbf{F}(\mathbf{s})(\mathbf{z})\|_2$. -/
theorem metricRadius_eq_norm_fderiv (F : ℝ² → ℝ³) (s z : ℝ²) :
    metricRadius F s z = ‖fderiv ℝ F s z‖ := by
  rw [metricRadius_apply, firstFundQuad_eq_norm_fderiv_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma normalCross_eq_surfaceAreaElement_smul_unitNormal (F : ℝ² → ℝ³) (s : ℝ²) :
    normalCross F s = surfaceAreaElement F s • unitNormal F s := by
  rw [surfaceAreaElement_def, unitNormal_def, smul_smul]
  by_cases h : normalCross F s = 0
  · simp [h]
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

/-- The unnormalized second fundamental form coefficient $L(\mathbf{s})$ equals the area element
times the $(0, 0)$ entry of `ParametricSurface.secondFundFormMat`. -/
theorem coeffL_eq_surfaceAreaElement_mul (F : ℝ² → ℝ³) (s : ℝ²) :
    coeffL F s = surfaceAreaElement F s * secondFundFormMat F s 0 0 := by
  rw [coeffL_def, secondFundFormMat_apply, normalCross_eq_surfaceAreaElement_smul_unitNormal,
    real_inner_smul_left, real_inner_comm]

/-- The unnormalized second fundamental form coefficient $M(\mathbf{s})$ equals the area element
times the $(0, 1)$ entry of `ParametricSurface.secondFundFormMat`. -/
theorem coeffM_eq_surfaceAreaElement_mul (F : ℝ² → ℝ³) (s : ℝ²) :
    coeffM F s = surfaceAreaElement F s * secondFundFormMat F s 0 1 := by
  rw [coeffM_def, secondFundFormMat_apply, normalCross_eq_surfaceAreaElement_smul_unitNormal,
    real_inner_smul_left, real_inner_comm]

/-- The unnormalized second fundamental form coefficient $N(\mathbf{s})$ equals the area element
times the $(1, 1)$ entry of `ParametricSurface.secondFundFormMat`. -/
theorem coeffN_eq_surfaceAreaElement_mul (F : ℝ² → ℝ³) (s : ℝ²) :
    coeffN F s = surfaceAreaElement F s * secondFundFormMat F s 1 1 := by
  rw [coeffN_def, secondFundFormMat_apply, normalCross_eq_surfaceAreaElement_smul_unitNormal,
    real_inner_smul_left, real_inner_comm]

/-- At any regular surface point (`normalCross F s ≠ 0`), `firstFundForm F s` is both symmetric
and positive definite. -/
theorem firstFundForm_isSymm_and_posDef {F : ℝ² → ℝ³} {s : ℝ²} (hreg : normalCross F s ≠ 0) :
    (firstFundForm F s).IsSymm ∧ (firstFundForm F s).PosDef :=
  ⟨firstFundForm_isSymm F s, (firstFundForm_posDef_iff_normalCross_ne_zero F s).mpr hreg⟩

/-- At any regular surface point, `firstFundQuad F s z` is strictly positive for every nonzero
parametric direction `z ≠ 0`. -/
theorem firstFundQuad_pos {F : ℝ² → ℝ³} {s z : ℝ²} (hreg : normalCross F s ≠ 0) (hz : z ≠ 0) :
    0 < firstFundQuad F s z := by
  rw [firstFundQuad_eq_norm_fderiv_sq]
  have hinj := (injective_fderiv_iff_normalCross_ne_zero F s).mpr hreg
  exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hz (hinj (by simpa using h0)))

/-- The directional vector `unitDir θ = (cos θ, sin θ)` has unit Euclidean norm. -/
@[simp]
theorem norm_unitDir (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  rw [unitDir_def, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

private lemma unitDir_ne_zero (θ : ℝ) : unitDir θ ≠ 0 := by
  intro h; have := norm_unitDir θ; simp [h] at this

/-- Evaluation of `firstFundQuad` on `unitDir θ`. -/
theorem firstFundQuad_unitDir (F : ℝ² → ℝ³) (s : ℝ²) (θ : ℝ) :
    firstFundQuad F s (unitDir θ) =
      coeffE F s * Real.cos θ ^ 2 + 2 * coeffF F s * Real.sin θ * Real.cos θ +
        coeffG F s * Real.sin θ ^ 2 := by
  rw [firstFundQuad_def, unitDir_zero, unitDir_one]; ring

/-- Evaluation of `secondFundQuad` on `unitDir θ`. -/
theorem secondFundQuad_unitDir (F : ℝ² → ℝ³) (s : ℝ²) (θ : ℝ) :
    secondFundQuad F s (unitDir θ) =
      coeffL F s * Real.cos θ ^ 2 + 2 * coeffM F s * Real.sin θ * Real.cos θ +
        coeffN F s * Real.sin θ ^ 2 := by
  rw [secondFundQuad_def, unitDir_zero, unitDir_one]; ring

/-- Strict positivity of the directional first-fundamental-form denominator
$E \cos^2\theta + 2 F \sin\theta \cos\theta + G \sin^2\theta$ at any regular point. -/
theorem firstFundQuad_unitDir_pos {F : ℝ² → ℝ³} {s : ℝ²} (hreg : normalCross F s ≠ 0) (θ : ℝ) :
    0 < coeffE F s * Real.cos θ ^ 2 + 2 * coeffF F s * Real.sin θ * Real.cos θ +
          coeffG F s * Real.sin θ ^ 2 := by
  rw [← firstFundQuad_unitDir]; exact firstFundQuad_pos hreg (unitDir_ne_zero θ)

/-! ### 2. Directional Taylor Asymptotics, Polar Limits, and Diagonal Discontinuity -/

private lemma decompose_fin_two (v : ℝ²) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

private lemma fderiv_fderiv_apply_self {F : ℝ² → ℝ³} {s : ℝ²} (hF : ContDiffAt ℝ 2 F s)
    (v : ℝ²) :
    fderiv ℝ (fderiv ℝ F) s v v =
      (v 0 ^ 2) • paramSecondDeriv F s 0 0 + (2 * v 0 * v 1) • paramSecondDeriv F s 0 1 +
        (v 1 ^ 2) • paramSecondDeriv F s 1 1 := by
  conv_lhs => rw [decompose_fin_two v]
  simp only [map_add, map_smul, add_apply, smul_apply, ← paramSecondDeriv_eq_fderiv_fderiv hF]
  rw [paramSecondDeriv_comm hF 1 0]
  ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma inner_fderiv_fderiv_normalCross {F : ℝ² → ℝ³} {s : ℝ²} (hF : ContDiffAt ℝ 2 F s)
    (v : ℝ²) :
    inner ℝ (fderiv ℝ (fderiv ℝ F) s v v) (normalCross F s) = secondFundQuad F s v := by
  rw [real_inner_comm, fderiv_fderiv_apply_self hF v, secondFundQuad_def,
    coeffL_def, coeffM_def, coeffN_def]
  simp only [inner_add_right, real_inner_smul_right]; ring

private lemma continuousAt_fderiv_fderiv {F : ℝ² → ℝ³} {s : ℝ²} (hF : ContDiffAt ℝ 2 F s) :
    ContinuousAt (fderiv ℝ (fderiv ℝ F)) s := by
  have hfun : fderiv ℝ (fderiv ℝ F) =
      fun p ↦ TauCeti.continuousMultilinearCurryFin2 ℝ ℝ² ℝ³ (iteratedFDeriv ℝ 2 F p) := by
    funext p; exact (TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two F p).symm
  rw [hfun]
  exact (TauCeti.continuousMultilinearCurryFin2 ℝ ℝ² ℝ³).continuous.continuousAt.comp
    (hF.continuousAt_iteratedFDeriv (by norm_num))

/-- Continuity of the unnormalized normal cross product `normalCross F` at any $C^2$ point `s`. -/
theorem continuousAt_normalCross {F : ℝ² → ℝ³} {s : ℝ²} (hF : ContDiffAt ℝ 2 F s) :
    ContinuousAt (normalCross F) s := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hdf : ContinuousAt (fderiv ℝ F) s := hF.continuousAt_fderiv (by simp)
  have h0 : ∀ k, ContinuousAt (fun q ↦ ofLp (paramTangent F q 0) k) s :=
    continuousAt_pi.mp (e.continuous.continuousAt.comp
      (by simpa only [paramTangent_def] using hdf.clm_apply continuousAt_const))
  have h1 : ∀ k, ContinuousAt (fun q ↦ ofLp (paramTangent F q 1) k) s :=
    continuousAt_pi.mp (e.continuous.continuousAt.comp
      (by simpa only [paramTangent_def] using hdf.clm_apply continuousAt_const))
  have hcross : ContinuousAt (fun q ↦ ofLp (paramTangent F q 0) ⨯₃ ofLp (paramTangent F q 1)) s :=
    continuousAt_pi.mpr fun k ↦ by fin_cases k <;> simp only [Fin.isValue, cross_apply] <;> fun_prop
  have hfun : normalCross F =
      fun q ↦ e.symm (ofLp (paramTangent F q 0) ⨯₃ ofLp (paramTangent F q 1)) := by
    funext q; rw [normalCross_def]; rfl
  rw [hfun]; exact e.symm.continuous.continuousAt.comp hcross

/-- Quantitative second-order Fréchet Taylor remainder bound along `segment ℝ x y` for a $C^2$ map
`F : ℝ² → ℝ³`. -/
theorem norm_sub_secondOrderTaylor_le {F : ℝ² → ℝ³} {x y : ℝ²} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ w ∈ segment ℝ x y, ContDiffAt ℝ 2 F w)
    (hB : ∀ w ∈ segment ℝ x y, ‖fderiv ℝ (fderiv ℝ F) w - fderiv ℝ (fderiv ℝ F) x‖ ≤ C) :
    ‖F y - F x - fderiv ℝ F x (y - x) -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) x (y - x) (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  let B := fderiv ℝ (fderiv ℝ F) x
  have hx_mem : x ∈ segment ℝ x y := left_mem_segment ℝ x y
  have hy_mem : y ∈ segment ℝ x y := right_mem_segment ℝ x y
  have hsymm : ∀ v w : ℝ², B v w = B w v := ((hF x hx_mem).isSymmSndFDerivAt (by simp)).eq
  have hquad_deriv : ∀ z : ℝ²,
      HasFDerivAt (fun w ↦ (1 / 2 : ℝ) • B (w - x) (w - x)) (B (z - x)) z := by
    intro z
    have hsub : HasFDerivAt (fun w : ℝ² ↦ w - x) (ContinuousLinearMap.id ℝ ℝ²) z :=
      (hasFDerivAt_id z).sub_const x
    have hBsub : HasFDerivAt (fun w : ℝ² ↦ B (w - x)) B z :=
      (B.hasFDerivAt.comp z hsub).congr_fderiv (ContinuousLinearMap.comp_id B)
    refine ((hBsub.clm_apply hsub).const_smul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_id, ContinuousLinearMap.flip_apply]
    rw [hsymm v (z - x), ← two_smul ℝ (B (z - x) v), smul_smul]; norm_num
  let G : ℝ² → ℝ³ := fun z ↦
    F z - F x - fderiv ℝ F x (z - x) - (1 / 2 : ℝ) • B (z - x) (z - x)
  have hG_deriv : ∀ z ∈ segment ℝ x y,
      HasFDerivAt G (fderiv ℝ F z - fderiv ℝ F x - B (z - x)) z := by
    intro z hz
    have hFz : HasFDerivAt F (fderiv ℝ F z) z :=
      ((hF z hz).differentiableAt (by simp)).hasFDerivAt
    have hlin : HasFDerivAt (fun w ↦ fderiv ℝ F x (w - x)) (fderiv ℝ F x) z :=
      ((fderiv ℝ F x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
    exact ((hFz.sub_const (F x)).sub hlin).sub (hquad_deriv z)
  have hG_bound : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ F z - fderiv ℝ F x - B (z - x)‖ ≤ C * ‖y - x‖ := by
    intro z hz
    have hseg_sub : segment ℝ x z ⊆ segment ℝ x y :=
      (convex_segment x y).segment_subset hx_mem hz
    have hdf : ∀ w ∈ segment ℝ x z, DifferentiableAt ℝ (fderiv ℝ F) w := fun w hw ↦
      ((hF w (hseg_sub hw)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hstep : ‖fderiv ℝ F z - fderiv ℝ F x - B (z - x)‖ ≤ C * ‖z - x‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le' hdf (fun w hw ↦ hB w (hseg_sub hw))
        (convex_segment x z) (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
    have hzx : ‖z - x‖ ≤ ‖y - x‖ := by
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have hsub_eq : a • x + b • y - x = b • (y - x) := by
        calc
          a • x + b • y - x = a • x + b • y - (a + b) • x := by rw [hab, one_smul]
          _ = b • (y - x) := by rw [add_smul, smul_sub]; abel
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact hstep.trans (mul_le_mul_of_nonneg_left hzx hC)
  have hG_x : G x = 0 := by simp [G]
  have hG_mvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (hG_deriv z hz).hasFDerivWithinAt) hG_bound (convex_segment x y) hx_mem hy_mem
  simpa only [G, B, hG_x, sub_zero, mul_assoc, sq] using hG_mvt

/-- Second-order directional Taylor expansion of the relative chord displacement
$\mathbf{r}_{\mathbf{s}}(\mathbf{s} + \rho \mathbf{u}(\theta))$ as $\rho \to 0^+$. -/
theorem relDisp_asymptotic {F : ℝ² → ℝ³} {s : ℝ²} (hF : ContDiffAt ℝ 2 F s) (θ : ℝ) :
    (fun ρ : ℝ ↦
      relDisp F s (s + ρ • unitDir θ) -
        (ρ • (Real.cos θ • paramTangent F s 0 + Real.sin θ • paramTangent F s 1) +
          ρ ^ 2 • ((1 / 2 * Real.cos θ ^ 2) • paramSecondDeriv F s 0 0 +
            (Real.cos θ * Real.sin θ) • paramSecondDeriv F s 0 1 +
            (1 / 2 * Real.sin θ ^ 2) • paramSecondDeriv F s 1 1))) =o[nhdsWithin 0 (Ioi 0)]
      (fun ρ : ℝ ↦ ρ ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, hδ₁B⟩ :=
    Metric.continuousAt_iff.mp (hF.continuousAt_iteratedFDeriv (k := 2) le_rfl) c hc
  obtain ⟨δ₂, hδ₂, hδ₂F⟩ := Metric.eventually_nhds_iff_ball.mp
    (hF.eventually (by simp : (2 : ℕ∞) ≠ ∞))
  let δ := min δ₁ δ₂
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ hδ₂)] with ρ hρ
  have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
  have hseg_ball : ∀ w ∈ segment ℝ s (s + ρ • unitDir θ), w ∈ ball s δ := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    rw [mem_ball, dist_eq_norm]
    have hw_eq : a • s + b • (s + ρ • unitDir θ) - s = (b * ρ) • unitDir θ := by
      rw [(show a • s + b • (s + ρ • unitDir θ) - s = (a + b) • s + (b * ρ) • unitDir θ - s from by
        rw [add_smul, smul_add, smul_smul]; abel), hab, one_smul, add_sub_cancel_left]
    rw [hw_eq, norm_smul, norm_unitDir, mul_one, Real.norm_of_nonneg (mul_nonneg hb hρ0)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left hρ0 (by linarith)) hρ.2
  have hmain := norm_sub_secondOrderTaylor_le (le_of_lt hc)
    (fun w hw ↦ hδ₂F w (ball_subset_ball (min_le_right _ _) (hseg_ball w hw)))
    (fun w hw ↦ le_of_lt (by
      rw [TauCeti.norm_fderiv_fderiv_sub]
      simpa [dist_eq_norm] using hδ₁B (ball_subset_ball (min_le_left _ _) (hseg_ball w hw))))
  have hdiff : s + ρ • unitDir θ - s = ρ • unitDir θ := add_sub_cancel_left s _
  have hlin : fderiv ℝ F s (ρ • unitDir θ) =
      ρ • (Real.cos θ • paramTangent F s 0 + Real.sin θ • paramTangent F s 1) := by
    rw [map_smul, fderiv_apply_fin_two, unitDir_zero, unitDir_one]
  have hquad : (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) s (ρ • unitDir θ) (ρ • unitDir θ) =
      ρ ^ 2 • ((1 / 2 * Real.cos θ ^ 2) • paramSecondDeriv F s 0 0 +
        (Real.cos θ * Real.sin θ) • paramSecondDeriv F s 0 1 +
        (1 / 2 * Real.sin θ ^ 2) • paramSecondDeriv F s 1 1) := by
    rw [fderiv_fderiv_apply_self hF (ρ • unitDir θ)]
    ext k; simp only [PiLp.smul_apply, PiLp.add_apply, unitDir_zero, unitDir_one, smul_eq_mul]
    ring
  have hnorm_diff : ‖ρ • unitDir θ‖ ^ 2 = ‖ρ ^ 2‖ := by
    rw [norm_smul, norm_unitDir, mul_one, Real.norm_of_nonneg hρ0,
      Real.norm_of_nonneg (sq_nonneg ρ)]
  rw [relDisp_apply, ← sub_sub]
  simpa only [hdiff, hlin, hquad, hnorm_diff] using hmain

private lemma hasFDerivAt_normalCross_dir {F : ℝ² → ℝ³} {s : ℝ²} (hF : ContDiffAt ℝ 2 F s)
    (θ : ℝ) :
    HasDerivAt (fun ρ : ℝ ↦ normalCross F (s + ρ • unitDir θ))
      (Real.cos θ •
          (toLp 2 (ofLp (paramTangent F s 0) ⨯₃ ofLp (paramSecondDeriv F s 0 1)) -
            toLp 2 (ofLp (paramTangent F s 1) ⨯₃ ofLp (paramSecondDeriv F s 0 0))) +
        Real.sin θ •
          (toLp 2 (ofLp (paramTangent F s 0) ⨯₃ ofLp (paramSecondDeriv F s 1 1)) -
            toLp 2 (ofLp (paramTangent F s 1) ⨯₃ ofLp (paramSecondDeriv F s 0 1)))) 0 := by
  have hs0 : s + (0 : ℝ) • unitDir θ = s := by simp
  have hray : HasDerivAt (fun ρ : ℝ ↦ s + ρ • unitDir θ) (unitDir θ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitDir θ)).const_add s
  have ht : ∀ j : Fin 2,
      HasDerivAt (fun ρ : ℝ ↦ paramTangent F (s + ρ • unitDir θ) j)
        (Real.cos θ • paramSecondDeriv F s 0 j + Real.sin θ • paramSecondDeriv F s 1 j) 0 := by
    intro j
    have hfj : HasFDerivAt (fun q ↦ paramTangent F q j)
        ((fderiv ℝ (fderiv ℝ F) s).flip (EuclideanSpace.single j 1))
        (s + (0 : ℝ) • unitDir θ) := by
      simpa only [hs0, paramTangent_def] using
        hF.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
    refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfj hray).congr_deriv ?_
    change fderiv ℝ (fderiv ℝ F) s (unitDir θ) (EuclideanSpace.single j 1) = _
    conv_lhs => rw [decompose_fin_two (unitDir θ)]
    simp [unitDir_zero, unitDir_one, paramSecondDeriv_eq_fderiv_fderiv hF]
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have h0' : ∀ i : Fin 3, HasDerivAt (fun ρ : ℝ ↦ ofLp (paramTangent F (s + ρ • unitDir θ) 0) i)
      (Real.cos θ * ofLp (paramSecondDeriv F s 0 0) i +
        Real.sin θ * ofLp (paramSecondDeriv F s 0 1) i) (0 : ℝ) := fun i ↦ by
    simpa [e, paramSecondDeriv_comm hF 1 0] using
      hasDerivAt_pi.mp (e.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (ht 0)) i
  have h1' : ∀ i : Fin 3, HasDerivAt (fun ρ : ℝ ↦ ofLp (paramTangent F (s + ρ • unitDir θ) 1) i)
      (Real.cos θ * ofLp (paramSecondDeriv F s 0 1) i +
        Real.sin θ * ofLp (paramSecondDeriv F s 1 1) i) (0 : ℝ) := fun i ↦ by
    simpa [e] using hasDerivAt_pi.mp (e.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (ht 1)) i
  have hcoord : HasDerivAt (fun ρ : ℝ ↦ ofLp (normalCross F (s + ρ • unitDir θ)))
      (ofLp (Real.cos θ •
          (toLp 2 (ofLp (paramTangent F s 0) ⨯₃ ofLp (paramSecondDeriv F s 0 1)) -
            toLp 2 (ofLp (paramTangent F s 1) ⨯₃ ofLp (paramSecondDeriv F s 0 0))) +
        Real.sin θ •
          (toLp 2 (ofLp (paramTangent F s 0) ⨯₃ ofLp (paramSecondDeriv F s 1 1)) -
            toLp 2 (ofLp (paramTangent F s 1) ⨯₃ ofLp (paramSecondDeriv F s 0 1))))) 0 := by
    rw [hasDerivAt_pi]; intro k
    have hfun : (fun ρ : ℝ ↦ ofLp (normalCross F (s + ρ • unitDir θ)) k) =
        fun ρ ↦ (ofLp (paramTangent F (s + ρ • unitDir θ) 0) ⨯₃
          ofLp (paramTangent F (s + ρ • unitDir θ) 1)) k := by funext ρ; rw [normalCross_def]
    rw [hfun]; fin_cases k
    · simp only [Fin.isValue, cross_apply]
      exact (((h0' 1).mul (h1' 2)).sub ((h0' 2).mul (h1' 1))).congr_deriv (by simp; ring)
    · simp only [Fin.isValue, cross_apply]
      exact (((h0' 2).mul (h1' 0)).sub ((h0' 0).mul (h1' 2))).congr_deriv (by simp; ring)
    · simp only [Fin.isValue, cross_apply]
      exact (((h0' 0).mul (h1' 1)).sub ((h0' 1).mul (h1' 0))).congr_deriv (by simp; ring)
  exact e.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcoord

/-- First-order directional Taylor expansion of the normal cross product
$\boldsymbol{\nu}(\mathbf{s} + \rho \mathbf{u}(\theta))$ as $\rho \to 0^+$. -/
theorem normalCross_asymptotic {F : ℝ² → ℝ³} {s : ℝ²} (hF : ContDiffAt ℝ 2 F s) (θ : ℝ) :
    (fun ρ : ℝ ↦
      normalCross F (s + ρ • unitDir θ) -
        (normalCross F s +
          ρ • (Real.cos θ •
              (toLp 2 (ofLp (paramTangent F s 0) ⨯₃ ofLp (paramSecondDeriv F s 0 1)) -
                toLp 2 (ofLp (paramTangent F s 1) ⨯₃ ofLp (paramSecondDeriv F s 0 0))) +
            Real.sin θ •
              (toLp 2 (ofLp (paramTangent F s 0) ⨯₃ ofLp (paramSecondDeriv F s 1 1)) -
                toLp 2 (ofLp (paramTangent F s 1) ⨯₃ ofLp (paramSecondDeriv F s 0 1))))))
      =o[nhdsWithin 0 (Ioi 0)] (fun ρ : ℝ ↦ ρ) := by
  have hd := (hasFDerivAt_normalCross_dir hF θ).hasFDerivAt
  have ho := hd.isLittleO.mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine ho.congr' (Eventually.of_forall fun ρ ↦ ?_) (Eventually.of_forall fun ρ ↦ sub_zero ρ)
  simp [ContinuousLinearMap.toSpanSingleton_apply, sub_add_eq_sub_sub]

private lemma tendsto_chordDist_div_rho {F : ℝ² → ℝ³} {s : ℝ²} (hF : ContDiffAt ℝ 2 F s)
    (θ : ℝ) :
    Tendsto (fun ρ : ℝ ↦ chordDist F s (s + ρ • unitDir θ) / ρ)
      (nhdsWithin 0 (Ioi 0))
      (nhds (Real.sqrt (coeffE F s * Real.cos θ ^ 2 +
        2 * coeffF F s * Real.sin θ * Real.cos θ + coeffG F s * Real.sin θ ^ 2))) := by
  have hs0 : s + (0 : ℝ) • unitDir θ = s := by simp
  have hray : HasDerivAt (fun ρ : ℝ ↦ s + ρ • unitDir θ) (unitDir θ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitDir θ)).const_add s
  have hFs0 : HasFDerivAt F (fderiv ℝ F s) (s + (0 : ℝ) • unitDir θ) := by
    simpa only [hs0] using (hF.differentiableAt (by simp)).hasFDerivAt
  have hd : HasDerivAt (fun ρ : ℝ ↦ F (s + ρ • unitDir θ)) (fderiv ℝ F s (unitDir θ)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) hFs0 hray
  have hslope : Tendsto (fun ρ : ℝ ↦ ρ⁻¹ • (F (s + ρ • unitDir θ) - F s))
      (nhdsWithin 0 (Ioi 0)) (nhds (fderiv ℝ F s (unitDir θ))) :=
    ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun _ (hρ : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hρ)).congr fun ρ ↦ by
        simp [slope_def_module]
  have htarget : ‖fderiv ℝ F s (unitDir θ)‖ =
      Real.sqrt (coeffE F s * Real.cos θ ^ 2 +
        2 * coeffF F s * Real.sin θ * Real.cos θ + coeffG F s * Real.sin θ ^ 2) := by
    rw [← metricRadius_eq_norm_fderiv, metricRadius_apply, firstFundQuad_unitDir]
  rw [← htarget]
  refine hslope.norm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), chordDist_apply, div_eq_inv_mul]

/-- Leading second-order asymptotic of the squared Euclidean chord distance
$r_{\mathbf{s}}(\mathbf{s} + \rho \mathbf{u}(\theta))^2 = \rho^2 (E \cos^2\theta +
2 F \sin\theta \cos\theta + G \sin^2\theta) + o(\rho^2)$ as $\rho \to 0^+$. -/
theorem chordDist_sq_asymptotic {F : ℝ² → ℝ³} {s : ℝ²} (hF : ContDiffAt ℝ 2 F s) (θ : ℝ) :
    (fun ρ : ℝ ↦
      chordDist F s (s + ρ • unitDir θ) ^ 2 -
        ρ ^ 2 * (coeffE F s * Real.cos θ ^ 2 + 2 * coeffF F s * Real.sin θ * Real.cos θ +
          coeffG F s * Real.sin θ ^ 2)) =o[nhdsWithin 0 (Ioi 0)] (fun ρ : ℝ ↦ ρ ^ 2) := by
  rw [Asymptotics.isLittleO_iff_tendsto'
    (by filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ) h0
        exact absurd h0 (pow_ne_zero 2 hρ.ne'))]
  let q := coeffE F s * Real.cos θ ^ 2 + 2 * coeffF F s * Real.sin θ * Real.cos θ +
    coeffG F s * Real.sin θ ^ 2
  have hlim := (tendsto_chordDist_div_rho hF θ).pow 2
  have hsq : Real.sqrt q ^ 2 = q := by
    dsimp [q]; rw [← firstFundQuad_unitDir, firstFundQuad_eq_norm_fderiv_sq,
      Real.sq_sqrt (sq_nonneg _)]
  rw [hsq] at hlim
  have hsub := hlim.sub (tendsto_const_nhds (x := q))
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  rw [div_pow, sub_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hρ.ne')]

private lemma tendsto_relDisp_inner_normalCross_div_sq {F : ℝ² → ℝ³} {s : ℝ²}
    (hF : ContDiffAt ℝ 2 F s) (θ : ℝ) :
    Tendsto (fun ρ : ℝ ↦
        inner ℝ (relDisp F s (s + ρ • unitDir θ)) (normalCross F (s + ρ • unitDir θ)) / ρ ^ 2)
      (nhdsWithin 0 (Ioi 0))
      (nhds (-(1 / 2) * (coeffL F s * Real.cos θ ^ 2 +
        2 * coeffM F s * Real.sin θ * Real.cos θ + coeffN F s * Real.sin θ ^ 2))) := by
  let u := unitDir θ
  let t : ℝ → ℝ² := fun ρ ↦ s + ρ • u
  have ht_cont : ContinuousAt t 0 := Continuous.continuousAt (by fun_prop)
  have ht0 : t 0 = s := by simp [t]
  have hnc_cont : ContinuousAt (normalCross F) s := continuousAt_normalCross hF
  have hrem_zero : Tendsto (fun ρ : ℝ ↦
      (inner ℝ (relDisp F s (t ρ)) (normalCross F (t ρ)) -
        (-(1 / 2) * ρ ^ 2 * inner ℝ (fderiv ℝ (fderiv ℝ F) (t ρ) u u) (normalCross F (t ρ)))) /
        ρ ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η := ε / (2 * (‖normalCross F s‖ + 1))
    obtain ⟨δ₁, hδ₁, hδ₁B⟩ := Metric.continuousAt_iff.mp
      (hF.continuousAt_iteratedFDeriv (k := 2) le_rfl) η (div_pos hε (by positivity))
    obtain ⟨δ₂, hδ₂, hδ₂F⟩ := Metric.eventually_nhds_iff_ball.mp
      (hF.eventually (by simp : (2 : ℕ∞) ≠ ∞))
    obtain ⟨δ₃, hδ₃, hδ₃nc⟩ := Metric.continuousAt_iff.mp hnc_cont 1 zero_lt_one
    let δ := min δ₁ (min δ₂ δ₃)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ (lt_min hδ₂ hδ₃))] with ρ hρ
    have hρ0 : 0 < ρ := hρ.1
    have hseg_ball : ∀ w ∈ segment ℝ (t ρ) s, w ∈ ball s δ := by
      rintro w ⟨a, b, ha, hb, hab, rfl⟩
      rw [mem_ball, dist_eq_norm]
      have hw_eq : a • (s + ρ • u) + b • s - s = (a * ρ) • u := by
        rw [(show a • (s + ρ • u) + b • s - s = (a + b) • s + (a * ρ) • u - s from by
          rw [add_smul, smul_add, smul_smul]; abel), hab, one_smul, add_sub_cancel_left]
      rw [hw_eq, norm_smul, norm_unitDir, mul_one, Real.norm_of_nonneg (mul_nonneg ha hρ0.le)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left hρ0.le (by linarith)) hρ.2
    have hB_seg : ∀ w ∈ segment ℝ (t ρ) s,
        ‖fderiv ℝ (fderiv ℝ F) w - fderiv ℝ (fderiv ℝ F) (t ρ)‖ ≤ 2 * η := fun w hw ↦ by
      rw [TauCeti.norm_fderiv_fderiv_sub, ← dist_eq_norm]
      have hw1 := hδ₁B (ball_subset_ball (min_le_left _ _) (hseg_ball w hw))
      have ht1 := hδ₁B (ball_subset_ball (min_le_left _ _)
        (hseg_ball (t ρ) (left_mem_segment ℝ _ _)))
      linarith [dist_triangle_right (iteratedFDeriv ℝ 2 F w) (iteratedFDeriv ℝ 2 F (t ρ))
        (iteratedFDeriv ℝ 2 F s)]
    have hF_seg : ∀ w ∈ segment ℝ (t ρ) s, ContDiffAt ℝ 2 F w := fun w hw ↦
      hδ₂F w (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hseg_ball w hw))
    have hT := norm_sub_secondOrderTaylor_le (by positivity) hF_seg hB_seg
    have hdiff : s - t ρ = -(ρ • u) := by simp [t]
    have horth : inner ℝ (fderiv ℝ F (t ρ) (s - t ρ)) (normalCross F (t ρ)) = 0 :=
      ((Submodule.mem_orthogonal _ _).mp (normalCross_mem_orthogonal_range_fderiv F (t ρ))) _
        ⟨s - t ρ, rfl⟩
    have hquad_u : (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (t ρ) (s - t ρ) (s - t ρ) =
        ((1 / 2) * ρ ^ 2) • fderiv ℝ (fderiv ℝ F) (t ρ) u u := by
      simp only [hdiff, map_neg, map_smul, neg_apply, smul_apply, smul_neg, neg_neg, smul_smul]
      congr 1; ring
    let R := F s - F (t ρ) - fderiv ℝ F (t ρ) (s - t ρ) -
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) (t ρ) (s - t ρ) (s - t ρ)
    have hinner_eq : inner ℝ (relDisp F s (t ρ)) (normalCross F (t ρ)) -
        (-(1 / 2) * ρ ^ 2 * inner ℝ (fderiv ℝ (fderiv ℝ F) (t ρ) u u) (normalCross F (t ρ))) =
        -inner ℝ R (normalCross F (t ρ)) := by
      have hFs : relDisp F s (t ρ) =
          -(R + fderiv ℝ F (t ρ) (s - t ρ) +
            ((1 / 2) * ρ ^ 2) • fderiv ℝ (fderiv ℝ F) (t ρ) u u) := by
        rw [relDisp_apply, ← hquad_u]; simp only [R]; abel
      rw [hFs, inner_neg_left, inner_add_left, inner_add_left, horth, real_inner_smul_left]; ring
    have hR_norm : ‖R‖ ≤ 2 * η * ρ ^ 2 := by
      have hsu : ‖s - t ρ‖ ^ 2 = ρ ^ 2 := by
        rw [hdiff, norm_neg, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, sq_abs]
      simpa only [R, hsu] using hT
    have hnc_lt : ‖normalCross F (t ρ)‖ < ‖normalCross F s‖ + 1 := by
      have ht3 := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
        (hseg_ball (t ρ) (left_mem_segment ℝ _ _))
      have hd3 := hδ₃nc ht3
      rw [dist_eq_norm] at hd3
      linarith [norm_sub_norm_le (normalCross F (t ρ)) (normalCross F s)]
    rw [dist_zero_right, hinner_eq, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (sq_pos_of_pos hρ0)]
    have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ0.ne'
    calc
      |inner ℝ R (normalCross F (t ρ))| / ρ ^ 2
          ≤ (‖R‖ * ‖normalCross F (t ρ)‖) / ρ ^ 2 := by
            gcongr; exact abs_real_inner_le_norm R (normalCross F (t ρ))
      _ ≤ (2 * η * ρ ^ 2 * ‖normalCross F (t ρ)‖) / ρ ^ 2 := by gcongr
      _ = 2 * η * ‖normalCross F (t ρ)‖ := by field_simp [hρ2]
      _ < 2 * η * (‖normalCross F s‖ + 1) := mul_lt_mul_of_pos_left hnc_lt (by positivity)
      _ = ε := by
            simp only [η]
            have hden : (2 : ℝ) * (‖normalCross F s‖ + 1) ≠ 0 := by positivity
            field_simp [hden]
  have hmain_term : Tendsto (fun ρ : ℝ ↦
      -(1 / 2) * inner ℝ (fderiv ℝ (fderiv ℝ F) (t ρ) u u) (normalCross F (t ρ)))
      (nhdsWithin 0 (Ioi 0))
      (nhds (-(1 / 2) * (coeffL F s * Real.cos θ ^ 2 +
        2 * coeffM F s * Real.sin θ * Real.cos θ + coeffN F s * Real.sin θ ^ 2))) := by
    have hB_cont : ContinuousAt (fun ρ : ℝ ↦ fderiv ℝ (fderiv ℝ F) (t ρ) u u) 0 := by
      have hc1 : ContinuousAt (fun q ↦ fderiv ℝ (fderiv ℝ F) q u u) s :=
        ((continuousAt_fderiv_fderiv hF).clm_apply continuousAt_const).clm_apply
          continuousAt_const
      exact (ht0 ▸ hc1).comp ht_cont
    have hnc_t : ContinuousAt (fun ρ : ℝ ↦ normalCross F (t ρ)) 0 :=
      (ht0 ▸ hnc_cont).comp ht_cont
    have hinner_cont : ContinuousAt (fun ρ : ℝ ↦
        -(1 / 2 : ℝ) * inner ℝ (fderiv ℝ (fderiv ℝ F) (t ρ) u u) (normalCross F (t ρ))) 0 :=
      continuousAt_const.mul (hB_cont.inner hnc_t)
    have hval : -(1 / 2 : ℝ) * inner ℝ (fderiv ℝ (fderiv ℝ F) (t 0) u u) (normalCross F (t 0)) =
        -(1 / 2) * (coeffL F s * Real.cos θ ^ 2 +
          2 * coeffM F s * Real.sin θ * Real.cos θ + coeffN F s * Real.sin θ ^ 2) := by
      rw [ht0, inner_fderiv_fderiv_normalCross hF u, secondFundQuad_unitDir]
    simpa only [hval] using hinner_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hsum := hrem_zero.add hmain_term
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ.ne'
  rw [sub_div]
  have hcancel :
      -(1 / 2) * ρ ^ 2 * inner ℝ (fderiv ℝ (fderiv ℝ F) (t ρ) u u) (normalCross F (t ρ)) /
        ρ ^ 2 = -(1 / 2) * inner ℝ (fderiv ℝ (fderiv ℝ F) (t ρ) u u) (normalCross F (t ρ)) := by
    field_simp [hρ2]
  rw [hcancel, sub_add_cancel]

/-- Leading second-order asymptotic of the normal-chord inner product
$\mathbf{r}_{\mathbf{s}}(\mathbf{s} + \rho \mathbf{u}(\theta)) \cdot
\boldsymbol{\nu}(\mathbf{s} + \rho \mathbf{u}(\theta)) = -\frac{1}{2} \rho^2 (L \cos^2\theta +
2 M \sin\theta \cos\theta + N \sin^2\theta) + o(\rho^2)$ as $\rho \to 0^+$. -/
theorem relDisp_inner_normalCross_asymptotic {F : ℝ² → ℝ³} {s : ℝ²} (hF : ContDiffAt ℝ 2 F s)
    (θ : ℝ) :
    (fun ρ : ℝ ↦
      inner ℝ (relDisp F s (s + ρ • unitDir θ)) (normalCross F (s + ρ • unitDir θ)) -
        (-(1 / 2) * ρ ^ 2 * (coeffL F s * Real.cos θ ^ 2 +
          2 * coeffM F s * Real.sin θ * Real.cos θ + coeffN F s * Real.sin θ ^ 2)))
      =o[nhdsWithin 0 (Ioi 0)] (fun ρ : ℝ ↦ ρ ^ 2) := by
  rw [Asymptotics.isLittleO_iff_tendsto'
    (by filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ) h0
        exact absurd h0 (pow_ne_zero 2 hρ.ne'))]
  let q := -(1 / 2) * (coeffL F s * Real.cos θ ^ 2 +
    2 * coeffM F s * Real.sin θ * Real.cos θ + coeffN F s * Real.sin θ ^ 2)
  have hsub := (tendsto_relDisp_inner_normalCross_div_sq hF θ).sub (tendsto_const_nhds (x := q))
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  rw [sub_div]; congr 1
  dsimp [q]; field_simp [pow_ne_zero 2 hρ.ne']

/-- Directional polar limit of $\rho / r_{\mathbf{s}}(\mathbf{s} + \rho \mathbf{u}(\theta))$ as
$\rho \to 0^+$ at a $C^2$ regular point $\mathbf{s}$. -/
theorem prop1_lim1 {F : ℝ² → ℝ³} {s : ℝ²} (hF : ContDiffAt ℝ 2 F s)
    (hreg : normalCross F s ≠ 0) (θ : ℝ) :
    Tendsto (fun ρ : ℝ ↦ ρ / chordDist F s (s + ρ • unitDir θ))
      (nhdsWithin 0 (Ioi 0))
      (nhds (1 / Real.sqrt (coeffE F s * Real.cos θ ^ 2 +
        2 * coeffF F s * Real.sin θ * Real.cos θ + coeffG F s * Real.sin θ ^ 2))) := by
  have hne : Real.sqrt (coeffE F s * Real.cos θ ^ 2 +
      2 * coeffF F s * Real.sin θ * Real.cos θ + coeffG F s * Real.sin θ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (firstFundQuad_unitDir_pos hreg θ)).ne'
  rw [one_div]
  exact ((tendsto_chordDist_div_rho hF θ).inv₀ hne).congr'
    (Eventually.of_forall fun _ ↦ inv_div _ _)

/-- Directional polar limit of
$(\mathbf{r}_{\mathbf{s}}(\mathbf{s} + \rho \mathbf{u}(\theta)) \cdot
\boldsymbol{\nu}(\mathbf{s} + \rho \mathbf{u}(\theta))) /
r_{\mathbf{s}}(\mathbf{s} + \rho \mathbf{u}(\theta))^2$ as $\rho \to 0^+$ at a $C^2$ regular
point $\mathbf{s}$. -/
theorem prop1_lim2 {F : ℝ² → ℝ³} {s : ℝ²} (hF : ContDiffAt ℝ 2 F s)
    (hreg : normalCross F s ≠ 0) (θ : ℝ) :
    Tendsto (fun ρ : ℝ ↦
        inner ℝ (relDisp F s (s + ρ • unitDir θ)) (normalCross F (s + ρ • unitDir θ)) /
          chordDist F s (s + ρ • unitDir θ) ^ 2)
      (nhdsWithin 0 (Ioi 0))
      (nhds (-(1 / 2) *
        (coeffL F s * Real.cos θ ^ 2 + 2 * coeffM F s * Real.sin θ * Real.cos θ +
          coeffN F s * Real.sin θ ^ 2) /
        (coeffE F s * Real.cos θ ^ 2 + 2 * coeffF F s * Real.sin θ * Real.cos θ +
          coeffG F s * Real.sin θ ^ 2))) := by
  have hden_pos := firstFundQuad_unitDir_pos hreg θ
  have hnum := tendsto_relDisp_inner_normalCross_div_sq hF θ
  have hden : Tendsto (fun ρ : ℝ ↦ chordDist F s (s + ρ • unitDir θ) ^ 2 / ρ ^ 2)
      (nhdsWithin 0 (Ioi 0))
      (nhds (coeffE F s * Real.cos θ ^ 2 + 2 * coeffF F s * Real.sin θ * Real.cos θ +
        coeffG F s * Real.sin θ ^ 2)) := by
    have hpow := (tendsto_chordDist_div_rho hF θ).pow 2
    rw [Real.sq_sqrt hden_pos.le] at hpow
    exact hpow.congr' (Eventually.of_forall fun _ ↦ div_pow _ _ 2)
  refine (hnum.div hden hden_pos.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hρ.ne') _ _

/-- Directional polar limit of $\rho / r_{\mathbf{s}}(\mathbf{s} + \rho \mathbf{u}(\theta))$ on a
regular surface patch `IsRegularPatch F` at any point $\mathbf{s} \in D$. -/
theorem prop1_lim1_of_isRegularPatch {F : ℝ² → ℝ³} (hF : IsRegularPatch F) {s : ℝ²}
    (hs : s ∈ unitSquare) (θ : ℝ) :
    Tendsto (fun ρ : ℝ ↦ ρ / chordDist F s (s + ρ • unitDir θ))
      (nhdsWithin 0 (Ioi 0))
      (nhds (1 / Real.sqrt (coeffE F s * Real.cos θ ^ 2 +
        2 * coeffF F s * Real.sin θ * Real.cos θ + coeffG F s * Real.sin θ ^ 2))) := by
  rw [isRegularPatch_iff] at hF; exact prop1_lim1 (hF.1 s hs) (hF.2.1 s hs) θ

/-- Directional polar limit of
$(\mathbf{r}_{\mathbf{s}}(\mathbf{s} + \rho \mathbf{u}(\theta)) \cdot
\boldsymbol{\nu}(\mathbf{s} + \rho \mathbf{u}(\theta))) /
r_{\mathbf{s}}(\mathbf{s} + \rho \mathbf{u}(\theta))^2$ on a regular surface patch
`IsRegularPatch F` at any point $\mathbf{s} \in D$. -/
theorem prop1_lim2_of_isRegularPatch {F : ℝ² → ℝ³} (hF : IsRegularPatch F) {s : ℝ²}
    (hs : s ∈ unitSquare) (θ : ℝ) :
    Tendsto (fun ρ : ℝ ↦
        inner ℝ (relDisp F s (s + ρ • unitDir θ)) (normalCross F (s + ρ • unitDir θ)) /
          chordDist F s (s + ρ • unitDir θ) ^ 2)
      (nhdsWithin 0 (Ioi 0))
      (nhds (-(1 / 2) *
        (coeffL F s * Real.cos θ ^ 2 + 2 * coeffM F s * Real.sin θ * Real.cos θ +
          coeffN F s * Real.sin θ ^ 2) /
        (coeffE F s * Real.cos θ ^ 2 + 2 * coeffF F s * Real.sin θ * Real.cos θ +
          coeffG F s * Real.sin θ ^ 2))) := by
  rw [isRegularPatch_iff] at hF; exact prop1_lim2 (hF.1 s hs) (hF.2.1 s hs) θ

/-- Concrete smooth non-planar curved surface patch
$\mathbf{F}(p_0, p_1) = (p_0, p_1, p_0^2 + p_0 p_1 + 2 p_1^2)$ on $\mathbb{R}^2$. -/
def curvedWitnessPatch (p : ℝ²) : ℝ³ :=
  toLp 2 ![p 0, p 1, p 0 ^ 2 + p 0 * p 1 + 2 * p 1 ^ 2]

/-- Definitional expansion of `curvedWitnessPatch`. -/
theorem curvedWitnessPatch_def :
    curvedWitnessPatch = fun p ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 + p 0 * p 1 + 2 * p 1 ^ 2] := by rfl

/-- Evaluation of `curvedWitnessPatch` at `p`. -/
@[simp]
theorem curvedWitnessPatch_apply (p : ℝ²) :
    curvedWitnessPatch p = toLp 2 ![p 0, p 1, p 0 ^ 2 + p 0 * p 1 + 2 * p 1 ^ 2] := by rfl

private lemma curvedWitnessPatch_eq_proj_sum :
    curvedWitnessPatch = fun p : ℝ² ↦
      let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
      let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
      P0 p • (EuclideanSpace.single 0 1 : ℝ³) +
        P1 p • (EuclideanSpace.single 1 1 : ℝ³) +
        (P0 p * P0 p + P0 p * P1 p + 2 * (P1 p * P1 p)) •
          (EuclideanSpace.single 2 1 : ℝ³) := by
  funext p; ext k; fin_cases k <;> simp [curvedWitnessPatch, EuclideanSpace.single, sq]

/-- The curved witness patch `curvedWitnessPatch` is $C^\infty$ smooth on $\mathbb{R}^2$. -/
theorem contDiff_curvedWitnessPatch : ContDiff ℝ (⊤ : ℕ∞) curvedWitnessPatch := by
  rw [curvedWitnessPatch_eq_proj_sum]; fun_prop

private lemma fderiv_curvedWitnessPatch (q : ℝ²) :
    fderiv ℝ curvedWitnessPatch q =
      let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
      let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
      P0.smulRight (EuclideanSpace.single 0 1) +
        P1.smulRight (EuclideanSpace.single 1 1) +
        (((2 * q 0 + q 1) • P0) + ((q 0 + 4 * q 1) • P1)).smulRight
          (EuclideanSpace.single 2 1) := by
  refine HasFDerivAt.fderiv ?_
  rw [curvedWitnessPatch_eq_proj_sum]
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have h0 := (P0.hasFDerivAt (x := q)).smul_const (EuclideanSpace.single 0 1 : ℝ³)
  have h1 := (P1.hasFDerivAt (x := q)).smul_const (EuclideanSpace.single 1 1 : ℝ³)
  have hz : HasFDerivAt (fun p ↦ P0 p * P0 p + P0 p * P1 p + 2 * (P1 p * P1 p))
      (((2 * q 0 + q 1) • P0) + ((q 0 + 4 * q 1) • P1)) q := by
    convert (((P0.hasFDerivAt (x := q)).mul (P0.hasFDerivAt (x := q))).add
      ((P0.hasFDerivAt (x := q)).mul (P1.hasFDerivAt (x := q)))).add
      (((P1.hasFDerivAt (x := q)).mul (P1.hasFDerivAt (x := q))).const_mul 2) using 1
    ext v; simp [P0, P1]; ring
  exact (h0.add h1).add (hz.smul_const (EuclideanSpace.single 2 1 : ℝ³))

private lemma paramTangent_curvedWitnessPatch (q : ℝ²) (i : Fin 2) :
    paramTangent curvedWitnessPatch q i =
      if i = 0 then EuclideanSpace.single 0 1 + (2 * q 0 + q 1) • EuclideanSpace.single 2 1
      else EuclideanSpace.single 1 1 + (q 0 + 4 * q 1) • EuclideanSpace.single 2 1 := by
  rw [paramTangent_def, fderiv_curvedWitnessPatch]
  fin_cases i <;> ext k <;> simp [EuclideanSpace.single]

private lemma normalCross_curvedWitnessPatch (q : ℝ²) :
    normalCross curvedWitnessPatch q = toLp 2 ![-(2 * q 0 + q 1), -(q 0 + 4 * q 1), 1] := by
  rw [normalCross_def, paramTangent_curvedWitnessPatch, paramTangent_curvedWitnessPatch]
  ext k; fin_cases k <;> simp [cross_apply, EuclideanSpace.single]

private lemma hasFDerivAt_const_add_linear_smul (c v : ℝ³) (a b : ℝ) (q : ℝ²) :
    HasFDerivAt (fun p : ℝ² ↦ c + (a * p 0 + b * p 1) • v)
      ((a • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 +
        b • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight v) q := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hd : HasFDerivAt (fun p : ℝ² ↦ a * P0 p + b * P1 p) (a • P0 + b • P1) q :=
    ((P0.hasFDerivAt (x := q)).const_mul a).add ((P1.hasFDerivAt (x := q)).const_mul b)
  exact ((hasFDerivAt_const c q).add (hd.smul_const v)).congr_fderiv (zero_add _)

private lemma paramSecondDeriv_curvedWitnessPatch (q : ℝ²) (i j : Fin 2) :
    paramSecondDeriv curvedWitnessPatch q i j =
      if i = 0 ∧ j = 0 then (2 : ℝ) • EuclideanSpace.single 2 1
      else if i = 1 ∧ j = 1 then (4 : ℝ) • EuclideanSpace.single 2 1
      else EuclideanSpace.single 2 1 := by
  rw [paramSecondDeriv_def]
  fin_cases j
  · change (fderiv ℝ (fun p ↦ paramTangent curvedWitnessPatch p 0) q) _ = _
    have hfun : (fun p ↦ paramTangent curvedWitnessPatch p 0) = fun p ↦
        EuclideanSpace.single 0 1 + (2 * p 0 + 1 * p 1) • EuclideanSpace.single 2 1 := by
      funext p; simp [paramTangent_curvedWitnessPatch]
    rw [hfun, (hasFDerivAt_const_add_linear_smul _ _ 2 1 q).fderiv]
    fin_cases i <;> simp [EuclideanSpace.single]
  · change (fderiv ℝ (fun p ↦ paramTangent curvedWitnessPatch p 1) q) _ = _
    have hfun : (fun p ↦ paramTangent curvedWitnessPatch p 1) = fun p ↦
        EuclideanSpace.single 1 1 + (1 * p 0 + 4 * p 1) • EuclideanSpace.single 2 1 := by
      funext p; simp [paramTangent_curvedWitnessPatch]
    rw [hfun, (hasFDerivAt_const_add_linear_smul _ _ 1 4 q).fderiv]
    fin_cases i <;> simp [EuclideanSpace.single]

/-- The curved witness patch `curvedWitnessPatch` satisfies `IsRegularPatch` on `unitSquare`. -/
theorem isRegularPatch_curvedWitnessPatch : IsRegularPatch curvedWitnessPatch := by
  rw [isRegularPatch_iff]
  refine ⟨fun p _ ↦ (contDiff_curvedWitnessPatch.contDiffAt).of_le (by simp),
    fun p _ h0 ↦ ?_, fun p _ q _ hpq ↦ ?_⟩
  · have h2 := congrArg (fun v : ℝ³ ↦ v 2) (normalCross_curvedWitnessPatch p ▸ h0); simp at h2
  · ext i; fin_cases i
    · simpa [curvedWitnessPatch] using congrArg (fun v : ℝ³ ↦ v 0) hpq
    · simpa [curvedWitnessPatch] using congrArg (fun v : ℝ³ ↦ v 1) hpq

/-- Constant unnormalized second fundamental form coefficients $(L, M, N) = (2, 1, 4)$ of
`curvedWitnessPatch`. -/
theorem curvedWitness_coeffs (q : ℝ²) :
    coeffL curvedWitnessPatch q = 2 ∧
      coeffM curvedWitnessPatch q = 1 ∧
      coeffN curvedWitnessPatch q = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [coeffL_def, normalCross_curvedWitnessPatch, paramSecondDeriv_curvedWitnessPatch,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single]
  · simp [coeffM_def, normalCross_curvedWitnessPatch, paramSecondDeriv_curvedWitnessPatch,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single]
  · simp [coeffN_def, normalCross_curvedWitnessPatch, paramSecondDeriv_curvedWitnessPatch,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single]

/-- Unnormalized second fundamental form coefficient $L = 2$ on `curvedWitnessPatch`. -/
@[simp]
theorem coeffL_curvedWitnessPatch (q : ℝ²) : coeffL curvedWitnessPatch q = 2 :=
  (curvedWitness_coeffs q).1

/-- Unnormalized second fundamental form coefficient $M = 1$ on `curvedWitnessPatch`. -/
@[simp]
theorem coeffM_curvedWitnessPatch (q : ℝ²) : coeffM curvedWitnessPatch q = 1 :=
  (curvedWitness_coeffs q).2.1

/-- Unnormalized second fundamental form coefficient $N = 4$ on `curvedWitnessPatch`. -/
@[simp]
theorem coeffN_curvedWitnessPatch (q : ℝ²) : coeffN curvedWitnessPatch q = 4 :=
  (curvedWitness_coeffs q).2.2

/-- On `curvedWitnessPatch` at the interior point $\mathbf{s} = (1/2, 1/2) \in D$, both
$g_{1,\mathbf{s}}$ and $g_{2,\mathbf{s}}$ have distinct directional limits along $\theta = 0$ and
$\theta = \pi / 2$, and therefore neither function admits a continuous extension from
$D \setminus \{\mathbf{s}\}$ to $\mathbf{s}$. -/
theorem not_exists_continuousExtension_g1_g2 :
    let s : ℝ² := toLp 2 ![1 / 2, 1 / 2]
    s ∈ unitSquare ∧
      (¬ ∃ G₁ : ℝ² → ℝ,
        ContinuousAt G₁ s ∧ EqOn G₁ (g1 curvedWitnessPatch s) (unitSquare \ {s})) ∧
      (¬ ∃ G₂ : ℝ² → ℝ,
        ContinuousAt G₂ s ∧ EqOn G₂ (g2 curvedWitnessPatch s) (unitSquare \ {s})) := by
  intro s
  have hs : s ∈ unitSquare := by
    simp only [mem_unitSquare_iff, s, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc]
    norm_num
  have hray_mem : ∀ θ : ℝ, Real.cos θ ∈ Icc (0 : ℝ) 1 → Real.sin θ ∈ Icc (0 : ℝ) 1 →
      Tendsto (fun ρ : ℝ ↦ s + ρ • unitDir θ) (nhdsWithin 0 (Ioi 0))
        (nhdsWithin s (unitSquare \ {s})) := by
    intro θ hcos hsin
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun ρ : ℝ ↦ s + ρ • unitDir θ) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ρ hρ
      refine ⟨?_, ?_⟩
      · rw [mem_unitSquare_iff]
        simp only [s, PiLp.add_apply, PiLp.smul_apply, unitDir_zero, unitDir_one, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc]
        constructor <;> constructor <;> nlinarith [hρ.1, hρ.2, hcos.1, hcos.2, hsin.1, hsin.2]
      · rw [mem_singleton_iff]
        intro heq
        have hnorm : ‖s + ρ • unitDir θ - s‖ = 0 := by simp [heq]
        rw [add_sub_cancel_left, norm_smul, norm_unitDir, mul_one,
          Real.norm_of_nonneg hρ.1.le] at hnorm
        linarith [hρ.1]
  have hE : coeffE curvedWitnessPatch s = 13 / 4 := by
    simp only [coeffE_def, paramTangent_curvedWitnessPatch, ↓reduceIte,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, s]
    norm_num
  have hG : coeffG curvedWitnessPatch s = 29 / 4 := by
    simp only [coeffG_def, paramTangent_curvedWitnessPatch, one_ne_zero, ↓reduceIte,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, s]
    norm_num
  have ⟨hL, _, hN⟩ := curvedWitness_coeffs s
  refine ⟨hs, ?_, ?_⟩
  · rintro ⟨G₁, hG₁_cont, hG₁_eq⟩
    have hlim_G : ∀ θ : ℝ, Real.cos θ ∈ Icc (0 : ℝ) 1 → Real.sin θ ∈ Icc (0 : ℝ) 1 →
        Tendsto (fun ρ : ℝ ↦ ρ / chordDist curvedWitnessPatch s (s + ρ • unitDir θ))
          (nhdsWithin 0 (Ioi 0)) (nhds (G₁ s)) := by
      intro θ hc hsn
      have ht := hG₁_cont.tendsto.comp ((hray_mem θ hc hsn).mono_right nhdsWithin_le_nhds)
      refine ht.congr' ?_
      filter_upwards [(tendsto_nhdsWithin_iff.mp (hray_mem θ hc hsn)).2,
        self_mem_nhdsWithin] with ρ hρ_mem (hρ_pos : 0 < ρ)
      simp only [Function.comp_apply, hG₁_eq hρ_mem, g1_def, add_sub_cancel_left,
        norm_smul, norm_unitDir, mul_one, Real.norm_of_nonneg hρ_pos.le]
    have hl0 := tendsto_nhds_unique (hlim_G 0 (by norm_num) (by norm_num))
      (prop1_lim1_of_isRegularPatch isRegularPatch_curvedWitnessPatch hs 0)
    have hl1 := tendsto_nhds_unique (hlim_G (Real.pi / 2) (by norm_num) (by norm_num))
      (prop1_lim1_of_isRegularPatch isRegularPatch_curvedWitnessPatch hs (Real.pi / 2))
    simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
      hE, hG, one_div] at hl0 hl1
    have heq : (Real.sqrt (13 / 4 : ℝ))⁻¹ = (Real.sqrt (29 / 4 : ℝ))⁻¹ := by
      have h0' : G₁ s = (Real.sqrt (13 / 4))⁻¹ := by convert hl0 using 3; ring
      have h1' : G₁ s = (Real.sqrt (29 / 4))⁻¹ := by convert hl1 using 3; ring
      exact h0'.symm.trans h1'
    have hsq_eq : Real.sqrt (13 / 4 : ℝ) = Real.sqrt (29 / 4 : ℝ) := inv_inj.mp heq
    rw [Real.sqrt_inj (by norm_num) (by norm_num)] at hsq_eq
    norm_num at hsq_eq
  · rintro ⟨G₂, hG₂_cont, hG₂_eq⟩
    have hlim_G : ∀ θ : ℝ, Real.cos θ ∈ Icc (0 : ℝ) 1 → Real.sin θ ∈ Icc (0 : ℝ) 1 →
        Tendsto (fun ρ : ℝ ↦
            inner ℝ (relDisp curvedWitnessPatch s (s + ρ • unitDir θ))
              (normalCross curvedWitnessPatch (s + ρ • unitDir θ)) /
              chordDist curvedWitnessPatch s (s + ρ • unitDir θ) ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds (G₂ s)) := by
      intro θ hc hsn
      have ht := hG₂_cont.tendsto.comp ((hray_mem θ hc hsn).mono_right nhdsWithin_le_nhds)
      refine ht.congr' ?_
      filter_upwards [(tendsto_nhdsWithin_iff.mp (hray_mem θ hc hsn)).2] with ρ hρ_mem
      simp only [Function.comp_apply, hG₂_eq hρ_mem, g2_def]
    have hl0 := tendsto_nhds_unique (hlim_G 0 (by norm_num) (by norm_num))
      (prop1_lim2_of_isRegularPatch isRegularPatch_curvedWitnessPatch hs 0)
    have hl1 := tendsto_nhds_unique (hlim_G (Real.pi / 2) (by norm_num) (by norm_num))
      (prop1_lim2_of_isRegularPatch isRegularPatch_curvedWitnessPatch hs (Real.pi / 2))
    simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
      hE, hG, hL, hN] at hl0 hl1
    ring_nf at hl0 hl1; linarith

end

end Papers.arxiv_2204_03940
