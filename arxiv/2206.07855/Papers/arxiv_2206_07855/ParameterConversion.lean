/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E Hampton, James D Meiss,
   "Visualizing Attractors of the Three-Dimensional Generalized H\'{e}non Map", arXiv:2206.07855
   (v1), https://arxiv.org/abs/2206.07855, DOI: https://doi.org/10.1063/5.0103436. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_07855.FixedPoints
public import Papers.arxiv_2206_07855.GeneralBifTheory

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Parameter Space Conversion and Literature Specializations

Formalization of Appendix A (, `3DBif.tex:1016-1061`) and
Section 1 conversions (`3DBif.tex:294-325`) from Hampton and Meiss (`arXiv:2206.07855v1`) for
the normalized 3D generalized Hénon map (`a + b + c = 1`, `τ = 0`): codimension-one `(α, σ)`
curves (`SN`, `PD`, `NS`), saddle–node flip (`SNf`), resonant Neimark–Sacker (`Rω`, `R3`, `R4`,
golden and silver means), double-multiplier curves and branch classification, and Gonchenko
(`(M₁, B, M₂) = (-α, δ, -σ)` with `R2` birth at `(1/4, -1, 1)`), Zhao (`σ = δ`), and Richter
(`σ = 0`) specializations. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2206_07855

open Matrix Polynomial
open scoped Matrix

private lemma hab100 : (1 : ℝ) + 0 + 0 = 1 := by norm_num
private lemma hlin100 : 2 * (1 : ℝ) + 0 ≠ 0 := by norm_num

private lemma complexifiedSpectrum_fderiv_q3dMap_eq {δ α τ σ a b c : ℝ} (ξ : Fin 3 → ℝ) :
    Dynamics.complexifiedSpectrum (fderiv ℝ (q3dMap δ α τ σ a b c) ξ).toLinearMap =
      Dynamics.complexifiedSpectrum (Matrix.toLin' (q3dJacobian δ τ σ a b c ξ)) := by
  rw [Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix, jacobianMatrix_q3dMap]

private lemma spectrum_eq_of_charpoly_map_eq_three (A : Matrix (Fin 3) (Fin 3) ℝ) {z₁ z₂ z₃ : ℂ}
    (hfac : A.charpoly.map (algebraMap ℝ ℂ) = (X - C z₁) * (X - C z₂) * (X - C z₃)) :
    Dynamics.complexifiedSpectrum (Matrix.toLin' A) = {z₁, z₂, z₃} := by
  ext z; rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    ← Polynomial.eval_map_algebraMap, hfac]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]

private lemma aeval_ofReal_eq_zero_of_eval_eq_zero {p : ℝ[X]} {r : ℝ} (hr : p.eval r = 0) :
    Polynomial.aeval (r : ℂ) p = 0 := by
  rw [← Complex.coe_algebraMap, aeval_algebraMap_apply]; simp [aeval_def, hr]

private lemma xMinus_eq_of_alphaBif_le {δ σ x : ℝ} (hx : x ≤ xSN δ σ) :
    xMinus δ (x * (2 * xSN δ σ - x)) σ = x := by
  rw [xMinus_def, alphaSN_sub_alphaBif, Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith)]; ring

private lemma xMinus_lt_xPlus_of_ne_xSN {δ σ x : ℝ} (hne : x ≠ xSN δ σ) :
    xMinus δ (x * (2 * xSN δ σ - x)) σ < xPlus δ (x * (2 * xSN δ σ - x)) σ := by
  have hsq : 0 < (x - xSN δ σ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  linarith [xMinus_lt_xSN_lt_xPlus (by linarith [alphaSN_sub_alphaBif δ σ x] :
    x * (2 * xSN δ σ - x) < alphaSN δ σ)]

private lemma x_lt_xSN_iff_eq_xMinus_ne_xPlus (δ σ x : ℝ) :
    let α := x * (2 * xSN δ σ - x)
    x < xSN δ σ ↔ x = xMinus δ α σ ∧ x ≠ xPlus δ α σ := by
  intro α; refine ⟨fun hlt ↦ ⟨(xMinus_eq_of_alphaBif_le hlt.le).symm,
    by linarith [xMinus_eq_of_alphaBif_le hlt.le, xMinus_lt_xPlus_of_ne_xSN hlt.ne]⟩,
    fun ⟨_, hne⟩ ↦ lt_of_le_of_ne (by linarith [(xMinus_le_xSN_le_xPlus δ α σ).1]) fun heq ↦
      hne (by have hα : α = alphaSN δ σ := by dsimp [α]; rw [heq, alphaSN_def, xSN_def]; ring
              rw [heq, hα, xPlus_at_alphaSN])⟩

private lemma xSN_lt_x_imp_eq_xPlus_ne_xMinus {δ σ x : ℝ} (hgt : xSN δ σ < x) :
    x = xPlus δ (x * (2 * xSN δ σ - x)) σ ∧ x ≠ xMinus δ (x * (2 * xSN δ σ - x)) σ := by
  have hxp : xPlus δ (x * (2 * xSN δ σ - x)) σ = x := by
    rw [xPlus_def, alphaSN_sub_alphaBif, Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith)]; ring
  exact ⟨hxp.symm, by linarith [xMinus_lt_xPlus_of_ne_xSN hgt.ne']⟩

/-! ### Section 1: Codimension-One `(α, σ)` Bifurcation Curves -/

/-- Saddle–node (`SN`) curve in `(α, σ)` for normalized parameters: equivalences
`α = α_SN ↔ α = (σ - δ + 1) ^ 2 / 4 ↔ α = x_SN ^ 2`, branch coalescence, fixed-point and
multiplier-`1` characterization, and nonhyperbolicity at `fixedPtVec x_SN`. -/
theorem codim1_sn_curve {a b c : ℝ} (habc : IsNormalizedParam 0 a b c) (δ α σ : ℝ) :
    let J := q3dJacobian δ 0 σ a b c (fixedPtVec (xSN δ σ))
    (α = alphaSN δ σ ↔ α = (σ - δ + 1) ^ 2 / 4) ∧ (α = alphaSN δ σ ↔ α = xSN δ σ ^ 2) ∧
    (xMinus δ (alphaSN δ σ) σ = xSN δ σ ∧ xPlus δ (alphaSN δ σ) σ = xSN δ σ) ∧
    Function.IsFixedPt (q3dMap δ (alphaSN δ σ) 0 σ a b c) (fixedPtVec (xSN δ σ)) ∧
    J.principalMinorSum 2 = J.trace + δ - 1 ∧ J.charpoly.IsRoot 1 ∧
    (1 : ℂ) ∈ Dynamics.complexifiedSpectrum (fderiv ℝ (q3dMap δ (alphaSN δ σ) 0 σ a b c)
      (fixedPtVec (xSN δ σ))).toLinearMap ∧
    Dynamics.IsDiscreteNonhyperbolicPt (q3dMap δ (alphaSN δ σ) 0 σ a b c)
      (fixedPtVec (xSN δ σ)) ∧
    (∀ α' x : ℝ, (Function.IsFixedPt (q3dMap δ α' 0 σ a b c) (fixedPtVec x) ∧
        (q3dJacobian δ 0 σ a b c (fixedPtVec x)).charpoly.IsRoot 1) ↔
      x = xSN δ σ ∧ α' = alphaSN δ σ) := by
  intro J; have hab : a + b + c = 1 := ((isNormalizedParam_iff 0 a b c).mp habc).1
  have hnh := isDiscreteNonhyperbolicPt_xSN hab δ σ
  have hsn : J.principalMinorSum 2 = J.trace + δ - 1 := by
    dsimp [J]; rw [tSN_eq_trace_xSN hab, sSN_eq_principalMinorSum_xSN hab]
  refine ⟨by rw [alphaSN_def], by rw [xSN_sq_eq_alphaSN], ⟨xMinus_at_alphaSN δ σ,
    xPlus_at_alphaSN δ σ⟩, hnh.2.isFixedPt, hsn, by dsimp [J]; rwa [
    Matrix.charpoly_fin_three_eq_cubicBifPoly, cubicBifPoly_isRoot_one_iff, det_q3dJacobian],
    hnh.1, hnh.2, fun α' x ↦ ?_⟩
  rw [isFixedPt_q3dMap_fixedPtVec_iff hab, fixedPt_quad_eq_zero_iff_alphaBif,
    Matrix.charpoly_fin_three_eq_cubicBifPoly, cubicBifPoly_isRoot_one_iff, det_q3dJacobian]
  have hsn_x : (q3dJacobian δ 0 σ a b c (fixedPtVec x)).principalMinorSum 2 =
      (q3dJacobian δ 0 σ a b c (fixedPtVec x)).trace + δ - 1 ↔ x = xSN δ σ := by
    have hoff := fixedPt_sn_offset_at hab δ σ x; rw [xSN_def]; constructor <;> intro <;> linarith
  rw [hsn_x]; exact ⟨fun ⟨ha, hx⟩ ↦ ⟨hx, by rw [ha, hx, xSN_def, alphaSN_def]; ring⟩,
    fun ⟨hx, ha⟩ ↦ ⟨by rw [hx, ha, xSN_def, alphaSN_def]; ring, hx⟩⟩

/-- Period-doubling (`PD`) curve in `(α, σ)` for normalized parameters with `a ≠ c`:
parameter equivalence, fixed point at `x_PD`, PD line `s = -t - δ - 1`, multiplier `-1`,
nonhyperbolicity, and full iff characterization. -/
theorem codim1_pd_curve {a b c : ℝ} (habc : IsNormalizedParam 0 a b c) (hac : a ≠ c)
    (δ α σ : ℝ) :
    let J := q3dJacobian δ 0 σ a b c (fixedPtVec (xPD a c δ σ))
    (α = alphaPD a c δ σ ↔ α = xPD a c δ σ * (2 * xSN δ σ - xPD a c δ σ)) ∧
    Function.IsFixedPt (q3dMap δ (alphaPD a c δ σ) 0 σ a b c) (fixedPtVec (xPD a c δ σ)) ∧
    J.principalMinorSum 2 = -J.trace - δ - 1 ∧ J.charpoly.IsRoot (-1) ∧
    (-1 : ℂ) ∈ Dynamics.complexifiedSpectrum (fderiv ℝ (q3dMap δ (alphaPD a c δ σ) 0 σ a b c)
      (fixedPtVec (xPD a c δ σ))).toLinearMap ∧
    Dynamics.IsDiscreteNonhyperbolicPt (q3dMap δ (alphaPD a c δ σ) 0 σ a b c)
      (fixedPtVec (xPD a c δ σ)) ∧
    (∀ α' x : ℝ, (Function.IsFixedPt (q3dMap δ α' 0 σ a b c) (fixedPtVec x) ∧
        (q3dJacobian δ 0 σ a b c (fixedPtVec x)).charpoly.IsRoot (-1)) ↔
      x = xPD a c δ σ ∧ α' = alphaPD a c δ σ) := by
  intro J; have hab : a + b + c = 1 := ((isNormalizedParam_iff 0 a b c).mp habc).1
  have hfp := (isFixedPt_q3dMap_and_pd_iff hab hac δ (alphaPD a c δ σ) σ _).mpr ⟨rfl, rfl⟩
  have hmem : (-1 : ℂ) ∈ Dynamics.complexifiedSpectrum (fderiv ℝ
      (q3dMap δ (alphaPD a c δ σ) 0 σ a b c) (fixedPtVec (xPD a c δ σ))).toLinearMap := by
    rw [complexifiedSpectrum_fderiv_q3dMap_eq,
      Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly]
    simpa using aeval_ofReal_eq_zero_of_eval_eq_zero hfp.2
  exact ⟨by rw [alphaPD_def], hfp.1, (fixedPt_pd_line_iff hac δ σ b (xPD a c δ σ)).mpr rfl, hfp.2,
    hmem, ⟨hfp.1, differentiableAt_q3dMap _ _ _ _ _ _ _ _, -1, hmem, by simp⟩,
    fun α' x ↦ isFixedPt_q3dMap_and_pd_iff hab hac δ α' σ x⟩

/-- Neimark–Sacker (`NS`) curve in `(α, σ)` for normalized parameters with
`δ * (1 + a - c) + (1 - a + c) ≠ 0`: parameter equivalence, fixed-point existence, NS line
`s = δ * (t - δ) + 1`, iff characterization, and on `δ - 2 < (2 * a + b) * x_NS < δ + 2`,
conjugate unit-circle multipliers `exp (± 2π i ω)` (`ω ∈ (0, 1/2)`) and nonhyperbolicity. -/
theorem codim1_ns_curve {a b c : ℝ} (habc : IsNormalizedParam 0 a b c)
    {δ : ℝ} (hden : δ * (1 + a - c) + (1 - a + c) ≠ 0) (α σ : ℝ) :
    let J := q3dJacobian δ 0 σ a b c (fixedPtVec (xNS 0 a c δ σ))
    (α = alphaNS a c δ σ ↔ α = xNS 0 a c δ σ * (2 * xSN δ σ - xNS 0 a c δ σ)) ∧
    Function.IsFixedPt (q3dMap δ (alphaNS a c δ σ) 0 σ a b c) (fixedPtVec (xNS 0 a c δ σ)) ∧
    J.principalMinorSum 2 = δ * (J.trace - δ) + 1 ∧
    (∀ α' x : ℝ, (Function.IsFixedPt (q3dMap δ α' 0 σ a b c) (fixedPtVec x) ∧
        (q3dJacobian δ 0 σ a b c (fixedPtVec x)).principalMinorSum 2 =
          δ * ((q3dJacobian δ 0 σ a b c (fixedPtVec x)).trace - δ) + 1) ↔
      x = xNS 0 a c δ σ ∧ α' = alphaNS a c δ σ) ∧
    (δ - 2 < (2 * a + b) * xNS 0 a c δ σ → (2 * a + b) * xNS 0 a c δ σ < δ + 2 →
      ∃ ω ∈ Set.Ioo (0 : ℝ) (1 / 2),
        let μ : ℂ := Complex.exp (2 * Real.pi * ω * Complex.I)
        let L := (fderiv ℝ (q3dMap δ (alphaNS a c δ σ) 0 σ a b c)
          (fixedPtVec (xNS 0 a c δ σ))).toLinearMap
        J.charpoly.map (algebraMap ℝ ℂ) = (X - C (δ : ℂ)) * (X - C μ) * (X - C (star μ)) ∧
        Dynamics.complexifiedSpectrum L = {(δ : ℂ), μ, star μ} ∧
        ‖μ‖ = 1 ∧ ‖star μ‖ = 1 ∧ μ ≠ star μ ∧
        Dynamics.IsDiscreteNonhyperbolicPt (q3dMap δ (alphaNS a c δ σ) 0 σ a b c)
          (fixedPtVec (xNS 0 a c δ σ))) := by
  intro J; have hab : a + b + c = 1 := ((isNormalizedParam_iff 0 a b c).mp habc).1
  refine ⟨by rw [alphaNS_def],
    by rw [isFixedPt_q3dMap_fixedPtVec_iff hab, fixedPt_quad_eq_zero_iff_alphaBif, alphaNS_def],
    (fixedPt_ns_line_iff hab hden σ (xNS 0 a c δ σ)).mpr rfl, fun α' x ↦ ?_,
    fun ht_lo ht_hi ↦ ?_⟩
  · rw [isFixedPt_q3dMap_fixedPtVec_iff hab, fixedPt_quad_eq_zero_iff_alphaBif,
      fixedPt_ns_line_iff hab hden, alphaNS_def]
    exact ⟨fun ⟨ha, hx⟩ ↦ ⟨hx, by rw [← hx]; exact ha⟩, fun ⟨hx, ha⟩ ↦ ⟨by rw [hx, ha], hx⟩⟩
  · obtain ⟨_, ω, hω, hfac, _, _, hn1, hn2, hne, hnh⟩ :=
      fixedPt_ns_multipliers hab hden ht_lo ht_hi
    refine ⟨ω, hω, hfac, ?_, hn1, hn2, hne, hnh⟩
    rw [complexifiedSpectrum_fderiv_q3dMap_eq]; exact spectrum_eq_of_charpoly_map_eq_three J hfac

/-! ### Section 2: Saddle–Node Flip `(SNf)` in `(α, σ)` -/

/-- Saddle–node flip fixed-point coordinate `x_SNf = -δ / (2 * a + b)`. -/
noncomputable def xSNf (a b δ : ℝ) : ℝ := -δ / (2 * a + b)

/-- Definitional equation for `xSNf`. -/
theorem xSNf_def (a b δ : ℝ) : xSNf a b δ = -δ / (2 * a + b) := by rw [xSNf]

/-- Saddle–node flip structural parameter `σ_SNf = -1 + (b + 2 * c) * x_SNf`. -/
noncomputable def sigmaSNf (a b c δ : ℝ) : ℝ := -1 + (b + 2 * c) * xSNf a b δ

/-- Definitional equation for `sigmaSNf`. -/
theorem sigmaSNf_def (a b c δ : ℝ) :
    sigmaSNf a b c δ = -1 + (b + 2 * c) * xSNf a b δ := by rw [sigmaSNf]

/-- Saddle–node flip unfolding parameter `α_SNf = x_SNf * (2 * x_SN - x_SNf)`. -/
noncomputable def alphaSNf (a b c δ : ℝ) : ℝ :=
  xSNf a b δ * (2 * xSN δ (sigmaSNf a b c δ) - xSNf a b δ)

/-- Definitional equation for `alphaSNf`. -/
theorem alphaSNf_def (a b c δ : ℝ) :
    alphaSNf a b c δ = xSNf a b δ * (2 * xSN δ (sigmaSNf a b c δ) - xSNf a b δ) := by
  rw [alphaSNf]

/-- **Saddle–node flip (`SNf`) in `(α, σ)`**: when `a + b + c = 1` and `2 * a + b ≠ 0`,
`fixedPtVec (x_SNf)` is a fixed point at `(α_SNf, σ_SNf)` coalescing on `ξ_-` and `x_SN`, with
`(t, s, d) = (-δ, -1, δ)`, `charpoly = (X - 1) * (X + 1) * (X - C (-δ))`, and spectrum
`{1, -1, -δ}`. -/
theorem snf_fixedPt_and_spectrum {a b c : ℝ} (habc : a + b + c = 1)
    (hlin : 2 * a + b ≠ 0) (δ : ℝ) :
    let σ := sigmaSNf a b c δ; let α := alphaSNf a b c δ; let x := xSNf a b δ
    let J := q3dJacobian δ 0 σ a b c (fixedPtVec x)
    Function.IsFixedPt (q3dMap δ α 0 σ a b c) (fixedPtVec x) ∧
    x = xSN δ σ ∧ α = alphaSN δ σ ∧ x = xMinus δ α σ ∧
    J.trace = -δ ∧ J.principalMinorSum 2 = -1 ∧ J.det = δ ∧
    J.charpoly = (X - 1) * (X + 1) * (X - C (-δ)) ∧
    Dynamics.complexifiedSpectrum (fderiv ℝ (q3dMap δ α 0 σ a b c) (fixedPtVec x)).toLinearMap =
      {(1 : ℂ), (-1 : ℂ), (-δ : ℂ)} ∧
    Dynamics.IsDiscreteNonhyperbolicPt (q3dMap δ α 0 σ a b c) (fixedPtVec x) := by
  intro σ α x J
  have hfp : Function.IsFixedPt (q3dMap δ α 0 σ a b c) (fixedPtVec x) := by
    rw [isFixedPt_q3dMap_fixedPtVec_iff habc, fixedPt_quad_eq_zero_iff_alphaBif]
    exact alphaSNf_def ..
  have htr : J.trace = -δ := by
    dsimp [J, x]; rw [(fixedPt_trace_secondTrace δ σ a b c _).1, xSNf_def]; field_simp [hlin]
  have hs : J.principalMinorSum 2 = -1 := by
    dsimp [J, σ, x]; rw [(fixedPt_trace_secondTrace δ _ a b c _).2.1, sigmaSNf_def]; ring
  have hd : J.det = δ := det_q3dJacobian _ _ _ _ _ _ _
  have hx_eq : x = xSN δ σ := by
    have hoff := fixedPt_sn_offset_at habc δ σ x; rw [htr, hs] at hoff; rw [xSN_def]; linarith
  have hα_eq : α = alphaSN δ σ := by
    change x * (2 * xSN δ σ - x) = _; rw [hx_eq, alphaSN_def, xSN_def]; ring
  have hts : J.trace = -J.det ∧ J.principalMinorSum 2 = -1 := ⟨by rw [htr, hd], hs⟩
  have hcod := (codim2_r1_r2_r3_r4_snf J).2.2.2.2.1; have hspec := hcod.2 hts; dsimp [J] at hspec
  rw [← complexifiedSpectrum_fderiv_q3dMap_eq (α := α) (τ := 0), hd] at hspec
  exact ⟨hfp, hx_eq, hα_eq, by rw [hα_eq, xMinus_at_alphaSN, ← hx_eq], htr, hs, hd,
    by simpa [hd] using hcod.1.mp hts, hspec,
    ⟨hfp, differentiableAt_q3dMap _ _ _ _ _ _ _ _, 1, hspec ▸ Set.mem_insert _ _, norm_one⟩⟩

/-- Specialization of `(SNf)` to the 3D Hénon case `(a, b, c) = (1, 0, 0)`. -/
theorem snf_henon3d (δ : ℝ) :
    sigmaSNf 1 0 0 δ = -1 ∧ xSNf 1 0 δ = -δ / 2 ∧ xSNf 1 0 δ = xSN δ (-1) ∧
    alphaSNf 1 0 0 δ = δ ^ 2 / 4 ∧ alphaSNf 1 0 0 δ = alphaSN δ (-1) := by
  have hx : xSNf 1 0 δ = -δ / 2 := by rw [xSNf_def]; ring
  have hσ : sigmaSNf 1 0 0 δ = -1 := by rw [sigmaSNf_def]; ring
  exact ⟨hσ, hx, by rw [hx, xSN_def]; ring, by rw [alphaSNf_def, hσ, hx, xSN_def]; ring,
    by rw [alphaSNf_def, hσ, hx, alphaSN_def, xSN_def]; ring⟩

/-! ### Section 3: Resonant Neimark–Sacker `(Rω)` in `(α, σ)` -/

/-- Resonant Neimark–Sacker fixed-point coordinate `x_{Rω} = (2 cos(2π ω) + δ) / (2a + b)`. -/
noncomputable def xROmega (a b δ ω : ℝ) : ℝ := (2 * Real.cos (2 * Real.pi * ω) + δ) / (2 * a + b)

/-- Definitional equation for `xROmega`. -/
theorem xROmega_def (a b δ ω : ℝ) :
    xROmega a b δ ω = (2 * Real.cos (2 * Real.pi * ω) + δ) / (2 * a + b) := by rw [xROmega]

/-- Resonant Neimark–Sacker structural parameter
`σ_{Rω} = 2 * δ * cos(2π ω) + 1 + (b + 2 * c) * x_{Rω}`. -/
noncomputable def sigmaROmega (a b c δ ω : ℝ) : ℝ :=
  2 * δ * Real.cos (2 * Real.pi * ω) + 1 + (b + 2 * c) * xROmega a b δ ω

/-- Definitional equation for `sigmaROmega`. -/
theorem sigmaROmega_def (a b c δ ω : ℝ) :
    sigmaROmega a b c δ ω = 2 * δ * Real.cos (2 * Real.pi * ω) + 1 +
      (b + 2 * c) * xROmega a b δ ω := by rw [sigmaROmega]

/-- Resonant Neimark–Sacker unfolding parameter `α_{Rω} = x_{Rω} * (2 * x_SN - x_{Rω})`. -/
noncomputable def alphaROmega (a b c δ ω : ℝ) : ℝ :=
  xROmega a b δ ω * (2 * xSN δ (sigmaROmega a b c δ ω) - xROmega a b δ ω)

/-- Definitional equation for `alphaROmega`. -/
theorem alphaROmega_def (a b c δ ω : ℝ) :
    alphaROmega a b c δ ω = xROmega a b δ ω *
      (2 * xSN δ (sigmaROmega a b c δ ω) - xROmega a b δ ω) := by rw [alphaROmega]

/-- Exact `(a, b, c)`-independent offset identity
`x_SN(δ, σ_{Rω}) - x_{Rω} = (1 - δ) * (1 - cos(2π ω))` when `a + b + c = 1` and
`2 * a + b ≠ 0`. -/
theorem xSN_sub_xROmega {a b c : ℝ} (habc : a + b + c = 1) (hlin : 2 * a + b ≠ 0) (δ ω : ℝ) :
    xSN δ (sigmaROmega a b c δ ω) - xROmega a b δ ω =
      (1 - δ) * (1 - Real.cos (2 * Real.pi * ω)) := by
  rw [xSN_def, sigmaROmega_def, xROmega_def,
    show b + 2 * c = 2 - (2 * a + b) by linear_combination 2 * habc]
  field_simp [hlin]; ring

/-- Branch placement of `x_{Rω}`: whenever `δ ≤ 1`, `x_{Rω} ≤ x_SN` so `x_{Rω}` lies on `ξ_-`
(`xMinus`), with strict inequality when `δ < 1` and `cos(2π ω) < 1`. -/
theorem xROmega_branch {a b c : ℝ} (habc : a + b + c = 1) (hlin : 2 * a + b ≠ 0) (δ ω : ℝ) :
    (δ ≤ 1 → xROmega a b δ ω ≤ xSN δ (sigmaROmega a b c δ ω) ∧
      xROmega a b δ ω = xMinus δ (alphaROmega a b c δ ω) (sigmaROmega a b c δ ω) ∧
      fixedPtVec (xROmega a b δ ω) =
        fixedPtVec (xMinus δ (alphaROmega a b c δ ω) (sigmaROmega a b c δ ω))) ∧
    (δ < 1 → Real.cos (2 * Real.pi * ω) < 1 →
      xROmega a b δ ω < xSN δ (sigmaROmega a b c δ ω) ∧
      alphaROmega a b c δ ω < alphaSN δ (sigmaROmega a b c δ ω)) := by
  have hdiff := xSN_sub_xROmega habc hlin δ ω; refine ⟨fun hδ ↦ ?_, fun hδ hcos ↦ ?_⟩
  · have hle : xROmega a b δ ω ≤ xSN δ (sigmaROmega a b c δ ω) := by
      nlinarith [Real.cos_le_one (2 * Real.pi * ω)]
    have hxm := (xMinus_eq_of_alphaBif_le hle).symm; rw [← alphaROmega_def] at hxm
    exact ⟨hle, hxm, congrArg fixedPtVec hxm⟩
  · have hlt : xROmega a b δ ω < xSN δ (sigmaROmega a b c δ ω) := by nlinarith
    have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne); rw [alphaROmega_def]
    exact ⟨hlt, by linarith [alphaSN_sub_alphaBif δ (sigmaROmega a b c δ ω) (xROmega a b δ ω)]⟩

/-- **Resonant Neimark–Sacker (`Rω`) fixed point and spectrum**: when `a + b + c = 1` and
`2 * a + b ≠ 0`, `fixedPtVec (x_{Rω})` is a fixed point at `(α_{Rω}, σ_{Rω})` with
`(t, s, d) = (δ + 2 cos(2π ω), 2 δ cos(2π ω) + 1, δ)` on `NS` and multipliers
`{δ, exp (2π i ω), exp (-2π i ω)}`. -/
theorem rOmega_fixedPt_and_spectrum {a b c : ℝ} (habc : a + b + c = 1)
    (hlin : 2 * a + b ≠ 0) (δ ω : ℝ) :
    let σ := sigmaROmega a b c δ ω; let α := alphaROmega a b c δ ω; let x := xROmega a b δ ω
    let J := q3dJacobian δ 0 σ a b c (fixedPtVec x)
    let μ : ℂ := Complex.exp (2 * Real.pi * ω * Complex.I)
    Function.IsFixedPt (q3dMap δ α 0 σ a b c) (fixedPtVec x) ∧
    J.trace = δ + 2 * Real.cos (2 * Real.pi * ω) ∧
    J.principalMinorSum 2 = 2 * δ * Real.cos (2 * Real.pi * ω) + 1 ∧
    J.det = δ ∧ J.principalMinorSum 2 = δ * (J.trace - δ) + 1 ∧
    J.charpoly.map (algebraMap ℝ ℂ) =
      (X - C (δ : ℂ)) * (X - C μ) * (X - C (Complex.exp (-2 * Real.pi * ω * Complex.I))) ∧
    Dynamics.complexifiedSpectrum (fderiv ℝ (q3dMap δ α 0 σ a b c) (fixedPtVec x)).toLinearMap =
      {(δ : ℂ), μ, Complex.exp (-2 * Real.pi * ω * Complex.I)} ∧
    Dynamics.IsDiscreteNonhyperbolicPt (q3dMap δ α 0 σ a b c) (fixedPtVec x) := by
  intro σ α x J μ
  have hfp : Function.IsFixedPt (q3dMap δ α 0 σ a b c) (fixedPtVec x) := by
    rw [isFixedPt_q3dMap_fixedPtVec_iff habc, fixedPt_quad_eq_zero_iff_alphaBif]
    exact alphaROmega_def ..
  have htr : J.trace = δ + 2 * Real.cos (2 * Real.pi * ω) := by
    dsimp [J, x]; rw [(fixedPt_trace_secondTrace δ σ a b c _).1, xROmega_def]
    field_simp [hlin]; ring
  have hs : J.principalMinorSum 2 = 2 * δ * Real.cos (2 * Real.pi * ω) + 1 := by
    dsimp [J, σ, x]; rw [(fixedPt_trace_secondTrace δ _ a b c _).2.1, sigmaROmega_def]; ring
  have hd : J.det = δ := det_q3dJacobian _ _ _ _ _ _ _
  have hns := (ns_factor_and_angles J).2.2 ω (by rw [htr, hd]) (by rw [hs, hd])
  have hspec := hns.2.2.1; dsimp [J] at hspec
  rw [← complexifiedSpectrum_fderiv_q3dMap_eq (α := α) (τ := 0), hd] at hspec
  exact ⟨hfp, htr, hs, hd, by simpa [hd] using hns.1, by simpa [hd] using hns.2.1, hspec,
    ⟨hfp, differentiableAt_q3dMap _ _ _ _ _ _ _ _, μ, hspec ▸ Set.mem_insert_of_mem _
      (Set.mem_insert _ _), hns.2.2.2.1⟩⟩

/-- Explicit `(a, b, c) = (1, 0, 0)` specialization of the `(Rω)` formulas. -/
theorem rOmega_henon3d_formulas (δ ω : ℝ) :
    xROmega 1 0 δ ω = Real.cos (2 * Real.pi * ω) + δ / 2 ∧
    sigmaROmega 1 0 0 δ ω = 2 * δ * Real.cos (2 * Real.pi * ω) + 1 ∧
    alphaROmega 1 0 0 δ ω = (Real.cos (2 * Real.pi * ω) + δ / 2) *
      (2 - 3 * δ / 2 + (2 * δ - 1) * Real.cos (2 * Real.pi * ω)) := by
  have hx : xROmega 1 0 δ ω = Real.cos (2 * Real.pi * ω) + δ / 2 := by rw [xROmega_def]; ring
  exact ⟨hx, by rw [sigmaROmega_def]; ring,
    by rw [alphaROmega_def, hx, sigmaROmega_def, xSN_def]; ring⟩

/-- Strong-resonance `R3` (`ω = 1 / 3`) specialization for the 3D Hénon map `(1, 0, 0)`. -/
theorem r3_henon3d (δ : ℝ) :
    let σ := sigmaROmega 1 0 0 δ (1 / 3); let α := alphaROmega 1 0 0 δ (1 / 3)
    let x := xROmega 1 0 δ (1 / 3); let J := q3dJacobian δ 0 σ 1 0 0 (fixedPtVec x)
    x = (δ - 1) / 2 ∧ σ = 1 - δ ∧ α = -5 * (δ - 1) ^ 2 / 4 ∧
    Function.IsFixedPt (henon3dMap δ α σ) (fixedPtVec x) ∧ (δ ≤ 1 → x = xMinus δ α σ) ∧
    J.trace = δ - 1 ∧ J.principalMinorSum 2 = 1 - δ ∧ J.charpoly = (X ^ 2 + X + 1) * (X - C δ) ∧
    Dynamics.complexifiedSpectrum (fderiv ℝ (henon3dMap δ α σ) (fixedPtVec x)).toLinearMap =
      {(δ : ℂ), Complex.exp (2 * Real.pi * (1 / 3 : ℝ) * Complex.I),
        Complex.exp (-2 * Real.pi * (1 / 3 : ℝ) * Complex.I)} := by
  intro σ α x J
  have hcos : Real.cos (2 * Real.pi * (1 / 3 : ℝ)) = -1 / 2 := by
    rw [show 2 * Real.pi * (1 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  obtain ⟨hx0, hσ0, hα0⟩ := rOmega_henon3d_formulas δ (1 / 3); rw [hcos] at hx0 hσ0 hα0
  have hb := rOmega_fixedPt_and_spectrum hab100 hlin100 δ (1 / 3)
  have hd : J.det = δ := hb.2.2.2.1
  have htr : J.trace = δ - 1 := by dsimp [J]; rw [hb.2.1, hcos]; ring
  have hs : J.principalMinorSum 2 = 1 - δ := by dsimp [J]; rw [hb.2.2.1, hcos]; ring
  have hts : J.trace = J.det - 1 ∧ J.principalMinorSum 2 = 1 - J.det := by
    rw [hd]; exact ⟨htr, hs⟩
  exact ⟨by linarith, by linarith, by linarith, by rw [henon3dMap_def]; exact hb.1,
    fun hδ ↦ ((xROmega_branch hab100 hlin100 δ (1 / 3)).1 hδ).2.1, htr, hs,
    by simpa [hd] using (codim2_r1_r2_r3_r4_snf J).2.2.1.1.mp hts,
    by rw [henon3dMap_def]; exact hb.2.2.2.2.2.2.1⟩

/-- Strong-resonance `R4` (`ω = 1 / 4`) specialization for the 3D Hénon map `(1, 0, 0)`. -/
theorem r4_henon3d (δ : ℝ) :
    let σ := sigmaROmega 1 0 0 δ (1 / 4); let α := alphaROmega 1 0 0 δ (1 / 4)
    let x := xROmega 1 0 δ (1 / 4); let J := q3dJacobian δ 0 σ 1 0 0 (fixedPtVec x)
    x = δ / 2 ∧ σ = 1 ∧ α = δ * (4 - 3 * δ) / 4 ∧
    Function.IsFixedPt (henon3dMap δ α σ) (fixedPtVec x) ∧ (δ ≤ 1 → x = xMinus δ α σ) ∧
    J.trace = δ ∧ J.principalMinorSum 2 = 1 ∧ J.charpoly = (X ^ 2 + 1) * (X - C δ) ∧
    Dynamics.complexifiedSpectrum (fderiv ℝ (henon3dMap δ α σ) (fixedPtVec x)).toLinearMap =
      {(δ : ℂ), Complex.I, -Complex.I} := by
  intro σ α x J
  have hcos : Real.cos (2 * Real.pi * (1 / 4 : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  obtain ⟨hx0, hσ0, hα0⟩ := rOmega_henon3d_formulas δ (1 / 4); rw [hcos] at hx0 hσ0 hα0
  have hb := rOmega_fixedPt_and_spectrum hab100 hlin100 δ (1 / 4)
  have hd : J.det = δ := hb.2.2.2.1
  have htr : J.trace = δ := by dsimp [J]; rw [hb.2.1, hcos]; ring
  have hs : J.principalMinorSum 2 = 1 := by dsimp [J]; rw [hb.2.2.1, hcos]; ring
  have hts : J.trace = J.det ∧ J.principalMinorSum 2 = 1 := ⟨by rw [htr, hd], hs⟩
  exact ⟨by linarith, by linarith, by linarith, by rw [henon3dMap_def]; exact hb.1,
    fun hδ ↦ ((xROmega_branch hab100 hlin100 δ (1 / 4)).1 hδ).2.1, htr, hs,
    by simpa [hd] using (codim2_r1_r2_r3_r4_snf J).2.2.2.1.1.mp hts,
    by rw [henon3dMap_def, complexifiedSpectrum_fderiv_q3dMap_eq]
       simpa [hd] using (codim2_r1_r2_r3_r4_snf J).2.2.2.1.2 hts⟩

private lemma rOmega_henon3d_cos_ne {ω : ℝ} (hlo : 1 / 2 < ω) (hhi : ω < 1) :
    let μ : ℂ := Complex.exp (2 * Real.pi * ω * Complex.I)
    Real.cos (2 * Real.pi * ω) < 1 ∧
    star μ = Complex.exp (-2 * Real.pi * ω * Complex.I) ∧ μ ≠ star μ := by
  intro μ
  have hsin : Real.sin (2 * Real.pi * ω) < 0 := by
    have hpi := Real.pi_pos; rw [← neg_pos, ← Real.sin_sub_pi]
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have hcos : Real.cos (2 * Real.pi * ω) < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * ω), sq_pos_of_neg hsin]
  have hconj : star μ = Complex.exp (-2 * Real.pi * ω * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  refine ⟨hcos, hconj, fun heq ↦ ?_⟩
  have him := congrArg Complex.im heq
  have him_μ : μ.im = Real.sin (2 * Real.pi * ω) := by
    simpa [μ, mul_assoc] using Complex.exp_ofReal_mul_I_im (2 * Real.pi * ω)
  simp only [Complex.star_def, Complex.conj_im] at him; linarith

/-- Golden-mean (`ω = (√5 - 1) / 2 = 2 / (1 + √5)`) Neimark–Sacker specialization. -/
theorem rGolden_henon3d (δ : ℝ) :
    let ω := (Real.sqrt 5 - 1) / 2; let σ := sigmaROmega 1 0 0 δ ω; let x := xROmega 1 0 δ ω
    let α := alphaROmega 1 0 0 δ ω; let J := q3dJacobian δ 0 σ 1 0 0 (fixedPtVec x)
    let μ : ℂ := Complex.exp (2 * Real.pi * ω * Complex.I)
    ω = 2 / (1 + Real.sqrt 5) ∧ 1 / 2 < ω ∧ ω < 1 ∧ x = Real.cos (2 * Real.pi * ω) + δ / 2 ∧
    σ = 2 * δ * Real.cos (2 * Real.pi * ω) + 1 ∧ α = (Real.cos (2 * Real.pi * ω) + δ / 2) *
      (2 - 3 * δ / 2 + (2 * δ - 1) * Real.cos (2 * Real.pi * ω)) ∧
    Function.IsFixedPt (henon3dMap δ α σ) (fixedPtVec x) ∧
    J.trace = δ + 2 * Real.cos (2 * Real.pi * ω) ∧
    J.principalMinorSum 2 = 2 * δ * Real.cos (2 * Real.pi * ω) + 1 ∧
    Dynamics.complexifiedSpectrum (fderiv ℝ (henon3dMap δ α σ) (fixedPtVec x)).toLinearMap =
      {(δ : ℂ), μ, star μ} ∧ μ ≠ star μ ∧
    Dynamics.IsDiscreteNonhyperbolicPt (henon3dMap δ α σ) (fixedPtVec x) ∧
    (δ ≤ 1 → x = xMinus δ α σ) ∧ (δ < 1 → x < xSN δ σ ∧ x = xMinus δ α σ) := by
  intro ω _ _ _ _ _
  have h5_lo : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h5_hi : Real.sqrt 5 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hω : 1 / 2 < ω ∧ ω < 1 := ⟨by dsimp [ω]; linarith, by dsimp [ω]; linarith⟩
  have hω_eq : ω = 2 / (1 + Real.sqrt 5) := by
    dsimp [ω]; rw [eq_div_iff (by linarith)]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  obtain ⟨hcos, hconj, hne⟩ := rOmega_henon3d_cos_ne hω.1 hω.2
  obtain ⟨hx, hσ, hα⟩ := rOmega_henon3d_formulas δ ω
  have hb := rOmega_fixedPt_and_spectrum hab100 hlin100 δ ω
  have hbr := xROmega_branch hab100 hlin100 δ ω; rw [henon3dMap_def]
  exact ⟨hω_eq, hω.1, hω.2, hx, hσ, hα, hb.1, hb.2.1, hb.2.2.1,
    by rw [hconj]; exact hb.2.2.2.2.2.2.1, hne, hb.2.2.2.2.2.2.2,
    fun hδ ↦ (hbr.1 hδ).2.1, fun hδ ↦ ⟨(hbr.2 hδ hcos).1, (hbr.1 hδ.le).2.1⟩⟩

/-- Silver-mean (`ω = 1 / √2`) Neimark–Sacker specialization for `(1, 0, 0)`. -/
theorem rSilver_henon3d (δ : ℝ) :
    let ω := 1 / Real.sqrt 2; let σ := sigmaROmega 1 0 0 δ ω; let x := xROmega 1 0 δ ω
    let α := alphaROmega 1 0 0 δ ω; let J := q3dJacobian δ 0 σ 1 0 0 (fixedPtVec x)
    let μ : ℂ := Complex.exp (2 * Real.pi * ω * Complex.I)
    1 / 2 < ω ∧ ω < 1 ∧ x = Real.cos (2 * Real.pi * ω) + δ / 2 ∧
    σ = 2 * δ * Real.cos (2 * Real.pi * ω) + 1 ∧ α = (Real.cos (2 * Real.pi * ω) + δ / 2) *
      (2 - 3 * δ / 2 + (2 * δ - 1) * Real.cos (2 * Real.pi * ω)) ∧
    Function.IsFixedPt (henon3dMap δ α σ) (fixedPtVec x) ∧
    J.trace = δ + 2 * Real.cos (2 * Real.pi * ω) ∧
    J.principalMinorSum 2 = 2 * δ * Real.cos (2 * Real.pi * ω) + 1 ∧
    Dynamics.complexifiedSpectrum (fderiv ℝ (henon3dMap δ α σ) (fixedPtVec x)).toLinearMap =
      {(δ : ℂ), μ, star μ} ∧ μ ≠ star μ ∧
    Dynamics.IsDiscreteNonhyperbolicPt (henon3dMap δ α σ) (fixedPtVec x) ∧
    (δ ≤ 1 → x = xMinus δ α σ) ∧ (δ < 1 → x < xSN δ σ ∧ x = xMinus δ α σ) := by
  intro ω _ _ _ _ _
  have h2_lo : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2_hi : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hω_lo : 1 / 2 < ω := by dsimp [ω]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hω_hi : ω < 1 := by dsimp [ω]; rw [div_lt_one (by linarith)]; exact h2_lo
  obtain ⟨hcos, hconj, hne⟩ := rOmega_henon3d_cos_ne hω_lo hω_hi
  obtain ⟨hx, hσ, hα⟩ := rOmega_henon3d_formulas δ ω
  have hb := rOmega_fixedPt_and_spectrum hab100 hlin100 δ ω
  have hbr := xROmega_branch hab100 hlin100 δ ω; rw [henon3dMap_def]
  exact ⟨hω_lo, hω_hi, hx, hσ, hα, hb.1, hb.2.1, hb.2.2.1,
    by rw [hconj]; exact hb.2.2.2.2.2.2.1, hne, hb.2.2.2.2.2.2.2,
    fun hδ ↦ (hbr.1 hδ).2.1, fun hδ ↦ ⟨(hbr.2 hδ hcos).1, (hbr.1 hδ.le).2.1⟩⟩

/-! ### Section 4: Double-Multiplier Curves in `(α, σ)` -/

/-- Double-multiplier fixed-point coordinate `x_r = (δ + 2 * r ^ 3) / (r ^ 2 * (2 * a + b))`. -/
noncomputable def xDoubleRoot (a b δ r : ℝ) : ℝ := (δ + 2 * r ^ 3) / (r ^ 2 * (2 * a + b))

/-- Definitional equation for `xDoubleRoot`. -/
theorem xDoubleRoot_def (a b δ r : ℝ) :
    xDoubleRoot a b δ r = (δ + 2 * r ^ 3) / (r ^ 2 * (2 * a + b)) := by rw [xDoubleRoot]

/-- Double-multiplier structural parameter `σ_r = 2 * δ / r + r ^ 2 + (b + 2 * c) * x_r`. -/
noncomputable def sigmaDoubleRoot (a b c δ r : ℝ) : ℝ :=
  2 * δ / r + r ^ 2 + (b + 2 * c) * xDoubleRoot a b δ r

/-- Definitional equation for `sigmaDoubleRoot`. -/
theorem sigmaDoubleRoot_def (a b c δ r : ℝ) :
    sigmaDoubleRoot a b c δ r = 2 * δ / r + r ^ 2 + (b + 2 * c) * xDoubleRoot a b δ r := by
  rw [sigmaDoubleRoot]

/-- Double-multiplier unfolding parameter `α_r = x_r * (2 * x_SN - x_r)`. -/
noncomputable def alphaDoubleRoot (a b c δ r : ℝ) : ℝ :=
  xDoubleRoot a b δ r * (2 * xSN δ (sigmaDoubleRoot a b c δ r) - xDoubleRoot a b δ r)

/-- Definitional equation for `alphaDoubleRoot`. -/
theorem alphaDoubleRoot_def (a b c δ r : ℝ) :
    alphaDoubleRoot a b c δ r = xDoubleRoot a b δ r *
      (2 * xSN δ (sigmaDoubleRoot a b c δ r) - xDoubleRoot a b δ r) := by rw [alphaDoubleRoot]

/-- **Double-multiplier fixed point and characteristic polynomial**: when `a + b + c = 1`,
`2 * a + b ≠ 0`, and `r ≠ 0`, `fixedPtVec (x_r)` is a fixed point at `(α_r, σ_r)` with
`(t, s, d) = (δ / r ^ 2 + 2 * r, 2 * δ / r + r ^ 2, δ)`,
`charpoly = (X - C r) ^ 2 * (X - C (δ / r ^ 2))`, and spectrum `{r, δ / r ^ 2}`. -/
theorem doubleRoot_fixedPt_and_charpoly {a b c : ℝ} (habc : a + b + c = 1)
    (hlin : 2 * a + b ≠ 0) {δ r : ℝ} (hr : r ≠ 0) :
    let σ := sigmaDoubleRoot a b c δ r; let α := alphaDoubleRoot a b c δ r
    let x := xDoubleRoot a b δ r; let J := q3dJacobian δ 0 σ a b c (fixedPtVec x)
    Function.IsFixedPt (q3dMap δ α 0 σ a b c) (fixedPtVec x) ∧
    J.trace = δ / r ^ 2 + 2 * r ∧ J.principalMinorSum 2 = 2 * δ / r + r ^ 2 ∧ J.det = δ ∧
    J.charpoly = (X - C r) ^ 2 * (X - C (δ / r ^ 2)) ∧
    Dynamics.complexifiedSpectrum (fderiv ℝ (q3dMap δ α 0 σ a b c) (fixedPtVec x)).toLinearMap =
      {(r : ℂ), (δ / r ^ 2 : ℂ)} := by
  intro σ α x J
  have htr : J.trace = δ / r ^ 2 + 2 * r := by
    dsimp [J, x]; rw [(fixedPt_trace_secondTrace δ σ a b c _).1, xDoubleRoot_def]
    field_simp [hlin, hr]
  have hs : J.principalMinorSum 2 = 2 * δ / r + r ^ 2 := by
    dsimp [J, σ, x]; rw [(fixedPt_trace_secondTrace δ _ a b c _).2.1, sigmaDoubleRoot_def]; ring
  have hd : J.det = δ := det_q3dJacobian _ _ _ _ _ _ _
  have hchar : J.charpoly = (X - C r) ^ 2 * (X - C (δ / r ^ 2)) := by
    rw [Matrix.charpoly_fin_three_eq_cubicBifPoly, htr, hs, hd]
    exact Polynomial.cubicBifPoly_doubleRoot_factor hr
  refine ⟨by rw [isFixedPt_q3dMap_fixedPtVec_iff habc, fixedPt_quad_eq_zero_iff_alphaBif]
             exact alphaDoubleRoot_def .., htr, hs, hd, hchar, ?_⟩
  rw [complexifiedSpectrum_fderiv_q3dMap_eq]; ext z
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hchar]
  simp [sq, sub_eq_zero, or_self]

/-- Exact identity `x_SN(δ, σ_r) - x_r = ((r - 1) ^ 2 * (r ^ 2 - δ)) / (2 * r ^ 2)` when
`a + b + c = 1`, `2 * a + b ≠ 0`, and `r ≠ 0`. -/
theorem xSN_sub_xDoubleRoot {a b c : ℝ} (habc : a + b + c = 1) (hlin : 2 * a + b ≠ 0)
    {δ r : ℝ} (hr : r ≠ 0) :
    xSN δ (sigmaDoubleRoot a b c δ r) - xDoubleRoot a b δ r =
      ((r - 1) ^ 2 * (r ^ 2 - δ)) / (2 * r ^ 2) := by
  rw [xSN_def, sigmaDoubleRoot_def, xDoubleRoot_def,
    show b + 2 * c = 2 - (2 * a + b) by linear_combination 2 * habc]
  field_simp [hlin, hr]; ring

/-- **Branch classification for double-multiplier curves**: under `a + b + c = 1` and
`2 * a + b ≠ 0`, `x_1 = x_SN` (`R1`); for `δ ≥ 0, r ≠ 0, r ≠ 1`, `|r| > √δ ↔ x_r < x_SN`,
`x_r < x_SN ↔ x_r = x_- ∧ x_r ≠ x_+`, `|r| ≥ √δ ↔ x_r ≤ x_SN ∧ x_r = x_-`, `|r| < √δ ↔ x_SN < x_r`
(`x_r = x_+ ∧ x_r ≠ x_-`), coalescence at `|r| = √δ`; and `x_r < x_SN` (`x_r = x_-`) for
`δ < 0, r ≠ 0, r ≠ 1`. -/
theorem doubleRoot_branch_classification {a b c : ℝ} (habc : a + b + c = 1)
    (hlin : 2 * a + b ≠ 0) (δ : ℝ) :
    (xDoubleRoot a b δ 1 = xSN δ (sigmaDoubleRoot a b c δ 1) ∧
      alphaDoubleRoot a b c δ 1 = alphaSN δ (sigmaDoubleRoot a b c δ 1)) ∧
    (∀ {r : ℝ}, r ≠ 0 → r ≠ 1 → 0 ≤ δ →
      let σ := sigmaDoubleRoot a b c δ r; let α := alphaDoubleRoot a b c δ r
      let x := xDoubleRoot a b δ r
      (|r| > Real.sqrt δ ↔ x < xSN δ σ) ∧ (x < xSN δ σ ↔ x = xMinus δ α σ ∧ x ≠ xPlus δ α σ) ∧
      (|r| ≥ Real.sqrt δ ↔ x ≤ xSN δ σ ∧ x = xMinus δ α σ) ∧ (|r| < Real.sqrt δ ↔ xSN δ σ < x) ∧
      (|r| < Real.sqrt δ → xSN δ σ < x ∧ x = xPlus δ α σ ∧ x ≠ xMinus δ α σ) ∧
      (|r| = Real.sqrt δ → x = xSN δ σ ∧ x = xMinus δ α σ ∧ x = xPlus δ α σ)) ∧
    (∀ {r : ℝ}, r ≠ 0 → r ≠ 1 → δ < 0 →
      let σ := sigmaDoubleRoot a b c δ r; let α := alphaDoubleRoot a b c δ r
      let x := xDoubleRoot a b δ r; x < xSN δ σ ∧ x = xMinus δ α σ ∧ x ≠ xPlus δ α σ) := by
  refine ⟨?_, fun {r} hr hr1 hδ ↦ ?_, fun {r} hr hr1 hδ ↦ ?_⟩
  · have h1 := xSN_sub_xDoubleRoot habc hlin (δ := δ) one_ne_zero; norm_num at h1
    have hx1 : xDoubleRoot a b δ 1 = xSN δ (sigmaDoubleRoot a b c δ 1) := by linarith
    exact ⟨hx1, by rw [alphaDoubleRoot_def, hx1, alphaSN_def, xSN_def]; ring⟩
  · dsimp only; let σ := sigmaDoubleRoot a b c δ r; let α := alphaDoubleRoot a b c δ r
    let x := xDoubleRoot a b δ r; have hdiff := xSN_sub_xDoubleRoot habc hlin (δ := δ) hr
    have h1 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr1); have hr2 : 0 < 2 * r ^ 2 := by positivity
    have hlt_iff : x < xSN δ σ ↔ δ < r ^ 2 := by
      rw [← sub_pos, hdiff, div_pos_iff_of_pos_right hr2, mul_pos_iff_of_pos_left h1, sub_pos]
    have hgt_iff : xSN δ σ < x ↔ r ^ 2 < δ := by
      rw [← sub_neg, hdiff, div_lt_iff₀ hr2, zero_mul]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg h1 (sub_neg.mpr h)⟩
    have hr2_gt : Real.sqrt δ < |r| ↔ δ < r ^ 2 := by rw [Real.sqrt_lt' (abs_pos.mpr hr), sq_abs]
    have hr2_lt : |r| < Real.sqrt δ ↔ r ^ 2 < δ := by rw [Real.lt_sqrt (abs_nonneg r), sq_abs]
    have hr2_ge : Real.sqrt δ ≤ |r| ↔ δ ≤ r ^ 2 := by
      rw [Real.sqrt_le_left (abs_nonneg r), sq_abs]
    have hle_iff : x ≤ xSN δ σ ↔ δ ≤ r ^ 2 := by rw [← not_lt, hgt_iff, not_lt]
    refine ⟨hr2_gt.trans hlt_iff.symm, ?_, ⟨fun hge ↦ ?_, fun ⟨hle, _⟩ ↦
      hr2_ge.mpr (hle_iff.mp hle)⟩, hr2_lt.trans hgt_iff.symm, fun hlt_r ↦ ?_, fun heq_r ↦ ?_⟩
    · simpa [α, alphaDoubleRoot_def] using x_lt_xSN_iff_eq_xMinus_ne_xPlus δ σ x
    · have hle := hle_iff.mpr (hr2_ge.mp hge)
      exact ⟨hle, by rw [alphaDoubleRoot_def, xMinus_eq_of_alphaBif_le hle]⟩
    · have hgt := hgt_iff.mpr (hr2_lt.mp hlt_r)
      exact ⟨hgt, by simpa [α, alphaDoubleRoot_def] using xSN_lt_x_imp_eq_xPlus_ne_xMinus hgt⟩
    · have hr2_eq : r ^ 2 = δ := by rw [← sq_abs, heq_r, Real.sq_sqrt hδ]
      have hx_eq : x = xSN δ σ := by linarith [show xSN δ σ - x = 0 by rw [hdiff, hr2_eq]; ring]
      have hα : α = alphaSN δ σ := by
        change x * (2 * xSN δ σ - x) = _; rw [hx_eq, alphaSN_def, xSN_def]; ring
      change x = xSN δ σ ∧ x = xMinus δ α σ ∧ x = xPlus δ α σ
      exact ⟨hx_eq, by rw [hx_eq, hα, xMinus_at_alphaSN], by rw [hx_eq, hα, xPlus_at_alphaSN]⟩
  · dsimp only; have hlt : xDoubleRoot a b δ r < xSN δ (sigmaDoubleRoot a b c δ r) := by
      rw [← sub_pos, xSN_sub_xDoubleRoot habc hlin hr]
      exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hr1))
        (by linarith [sq_nonneg r])) (by positivity)
    exact ⟨hlt, by simpa [alphaDoubleRoot_def] using
      (x_lt_xSN_iff_eq_xMinus_ne_xPlus δ _ _).mp hlt⟩

/-! ### Section 5: Literature Parameter Conversions -/

/-- The 3D Hénon map in Gonchenko's convention `(M₁, B, M₂)`. -/
def gonchenkoHenon3dMap (M₁ B M₂ : ℝ) (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![B * ξ 2 - M₁ + M₂ * ξ 1 + ξ 0 ^ 2, ξ 0, ξ 1]

/-- Definitional equation for `gonchenkoHenon3dMap`. -/
theorem gonchenkoHenon3dMap_def (M₁ B M₂ : ℝ) :
    gonchenkoHenon3dMap M₁ B M₂ = fun ξ ↦ ![B * ξ 2 - M₁ + M₂ * ξ 1 + ξ 0 ^ 2, ξ 0, ξ 1] := by
  funext ξ; rw [gonchenkoHenon3dMap]

/-- Component evaluation of `gonchenkoHenon3dMap`. -/
@[simp]
theorem gonchenkoHenon3dMap_apply (M₁ B M₂ : ℝ) (ξ : Fin 3 → ℝ) :
    gonchenkoHenon3dMap M₁ B M₂ ξ = ![B * ξ 2 - M₁ + M₂ * ξ 1 + ξ 0 ^ 2, ξ 0, ξ 1] := by
  rw [gonchenkoHenon3dMap]

/-- Gonchenko `(M₁, B, M₂) = (-α, δ, -σ)` equivalence with `henon3dMap δ α σ`. -/
theorem gonchenkoHenon3dMap_eq_henon3dMap (δ α σ : ℝ) :
    gonchenkoHenon3dMap (-α) δ (-σ) = henon3dMap δ α σ := by
  ext ξ i; fin_cases i <;> simp; ring

/-- Inverse conversion `henon3dMap B (-M₁) (-M₂) = gonchenkoHenon3dMap M₁ B M₂`. -/
theorem henon3dMap_eq_gonchenkoHenon3dMap (M₁ B M₂ : ℝ) :
    henon3dMap B (-M₁) (-M₂) = gonchenkoHenon3dMap M₁ B M₂ := by
  ext ξ i; fin_cases i <;> simp; ring

/-- At `(α, σ, δ) = (1 / 4, -1, 1)` (Gonchenko `(M₁, B, M₂) = (-1 / 4, 1, 1)`), the saddle–node
fixed point `(-1 / 2, -1 / 2, -1 / 2)` is born at an `R2` tangency with multipliers `(-1, -1, 1)`.
-/
theorem gonchenko_r2_wild_hyperbolic_birth :
    1 / 4 = alphaSN 1 (-1) ∧ -1 / 2 = xSN 1 (-1) ∧
    Function.IsFixedPt (gonchenkoHenon3dMap (-1 / 4) 1 1) (fixedPtVec (-1 / 2)) ∧
    Function.IsFixedPt (henon3dMap 1 (1 / 4) (-1)) (fixedPtVec (-1 / 2)) ∧
    (q3dJacobian 1 0 (-1) 1 0 0 (fixedPtVec (-1 / 2))).charpoly = (X + 1) ^ 2 * (X - 1) ∧
    Dynamics.complexifiedSpectrum (fderiv ℝ (gonchenkoHenon3dMap (-1 / 4) 1 1)
      (fixedPtVec (-1 / 2))).toLinearMap = {(-1 : ℂ), (1 : ℂ)} := by
  have hmap : gonchenkoHenon3dMap (-1 / 4) 1 1 = henon3dMap 1 (1 / 4) (-1) := by
    rw [← henon3dMap_eq_gonchenkoHenon3dMap]; norm_num
  have hfp : Function.IsFixedPt (henon3dMap 1 (1 / 4) (-1)) (fixedPtVec (-1 / 2)) := by
    rw [henon3dMap_def, isFixedPt_q3dMap_fixedPtVec_iff hab100]; norm_num
  let J := q3dJacobian 1 0 (-1) 1 0 0 (fixedPtVec (-1 / 2))
  have htr : J.trace = J.det - 2 := by
    dsimp [J]; rw [(fixedPt_trace_secondTrace 1 (-1) 1 0 0 (-1 / 2)).1, det_q3dJacobian]; norm_num
  have hs : J.principalMinorSum 2 = 1 - 2 * J.det := by
    dsimp [J]; rw [(fixedPt_trace_secondTrace 1 (-1) 1 0 0 _).2.1, det_q3dJacobian]; norm_num
  have hcod := codim2_r1_r2_r3_r4_snf J; have hd : J.det = 1 := det_q3dJacobian _ _ _ _ _ _ _
  exact ⟨by rw [alphaSN_def]; norm_num, by rw [xSN_def]; norm_num, hmap ▸ hfp, hfp,
    by simpa [hd] using hcod.2.1.1.mp ⟨htr, hs⟩, by
      rw [hmap, henon3dMap_def, complexifiedSpectrum_fderiv_q3dMap_eq]
      simpa [hd] using hcod.2.1.2 ⟨htr, hs⟩⟩

/-- Zhao (`σ = δ`) specialization for the 3D Hénon map `(a, b, c) = (1, 0, 0)`. -/
theorem zhao_henon3d_specialization (δ α : ℝ) :
    xSN δ δ = 1 / 2 ∧ alphaSN δ δ = 1 / 4 ∧ xPlus δ α δ = 1 / 2 + Real.sqrt (1 / 4 - α) ∧
    xMinus δ α δ = 1 / 2 - Real.sqrt (1 / 4 - α) ∧
    xPD 1 0 δ δ = -(2 * δ + 1) / 2 ∧ alphaPD 1 0 δ δ = -(2 * δ + 1) * (2 * δ + 3) / 4 ∧
    (δ ≠ 0 → xNS 0 1 0 δ δ = (δ ^ 2 + δ - 1) / (2 * δ)) ∧
    (∀ x : ℝ, Function.IsFixedPt (henon3dMap δ α δ) (fixedPtVec x) ↔ x ^ 2 - x + α = 0) ∧
    ((∃ ξ : Fin 3 → ℝ, Function.IsFixedPt (henon3dMap δ α δ) ξ) ↔ α ≤ 1 / 4) := by
  have hx : xSN δ δ = 1 / 2 := by rw [xSN_def]; ring
  have hα : alphaSN δ δ = 1 / 4 := by rw [alphaSN_def]; ring
  refine ⟨hx, hα, by rw [xPlus_def, hx, hα], by rw [xMinus_def, hx, hα],
    by rw [xPD_def]; ring, by rw [alphaPD_def, xPD_def, hx]; ring,
    fun _ ↦ by rw [xNS_def]; ring_nf,
    fun x ↦ by rw [henon3dMap_def, isFixedPt_q3dMap_fixedPtVec_iff hab100]; ring_nf,
    by rw [henon3dMap_def, exists_isFixedPt_iff_le_alphaSN hab100, hα]⟩

/-- Richter (`σ = 0`) specialization for the 3D Hénon map `(a, b, c) = (1, 0, 0)`. -/
theorem richter_henon3d_specialization (δ α : ℝ) :
    xSN δ 0 = (1 - δ) / 2 ∧ alphaSN δ 0 = (1 - δ) ^ 2 / 4 ∧
    xPlus δ α 0 = (1 - δ) / 2 + Real.sqrt ((1 - δ) ^ 2 / 4 - α) ∧
    xMinus δ α 0 = (1 - δ) / 2 - Real.sqrt ((1 - δ) ^ 2 / 4 - α) ∧
    xPD 1 0 δ 0 = -(δ + 1) / 2 ∧ alphaPD 1 0 δ 0 = -(δ + 1) * (3 - δ) / 4 ∧
    (δ ≠ 0 → xNS 0 1 0 δ 0 = (δ ^ 2 - 1) / (2 * δ)) ∧
    (∀ x : ℝ,
      Function.IsFixedPt (henon3dMap δ α 0) (fixedPtVec x) ↔ x ^ 2 - (1 - δ) * x + α = 0) ∧
    ((∃ ξ : Fin 3 → ℝ, Function.IsFixedPt (henon3dMap δ α 0) ξ) ↔ α ≤ (1 - δ) ^ 2 / 4) := by
  have hx : xSN δ 0 = (1 - δ) / 2 := by rw [xSN_def]; ring
  have hα : alphaSN δ 0 = (1 - δ) ^ 2 / 4 := by rw [alphaSN_def]; ring
  refine ⟨hx, hα, by rw [xPlus_def, hx, hα], by rw [xMinus_def, hx, hα],
    by rw [xPD_def]; ring, by rw [alphaPD_def, xPD_def, hx]; ring,
    fun _ ↦ by rw [xNS_def]; ring_nf,
    fun x ↦ by rw [henon3dMap_def, isFixedPt_q3dMap_fixedPtVec_iff hab100]; ring_nf,
    by rw [henon3dMap_def, exists_isFixedPt_iff_le_alphaSN hab100, hα]⟩

end Papers.arxiv_2206_07855

end
