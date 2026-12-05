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
public import Papers.arxiv_2208_11242.SubRiemannian
public import Papers.arxiv_2208_11242.KirchhoffMagnetic
public import Papers.arxiv_2208_11242.MainTheorem
public import Papers.arxiv_2208_11242.Properties
public import Papers.arxiv_2208_11242.AppendixElliptic
public import Papers.arxiv_2208_11242.CylindricalCoords
public import Papers.arxiv_2208_11242.Monodromy
public import PaperLib.Geometry.Euclidean.Chasles

/-!
# Bicycle Correspondence and Square-Root Monodromy (§3.6 of `arXiv:2208.11242`)

This module formalizes Section 3.6 of Gil Bor, Connor Jackman, and Serge Tabachnikov,
*"Bicycling geodesics are Kirchhoff rods"* (`arXiv:2208.11242`, `main.tex:1200-1328`):

* `isNormalBikeHam_bicycleFlip` & `lemma_param` — **Lemma `lemma:param`** (`main.tex:1227-1255`):
  the bicycle correspondence `Φ(x, v) = (x - 2 v, -v)` preserves normal Hamiltonian geodesics,
  `pFlip = p`, and `(aFlip, bFlip) = (a, b)`.
* `lemma_cp` — **Lemma `lemma:cp`** (`main.tex:1262-1275`): `(κ²)' = 2 (x' · v) (κ² + b²)`,
  critical points of `κ²` are its extrema `(1 ± a)²`, and `Φ` interchanges maxima and minima.
* `prop_bc` — **Proposition `prop:bc`** (`main.tex:1211-1311`): existence of a screw motion `I`
  sharing the axis of `M` such that `I (x t) = xFlip (t + T / 2)`,
  `I (x t - v t) = x (t + T / 2) - v (t + T / 2)`, and `I.trans I = M`.
* `rotAngle_half_or_half_add_pi` & `conj_rot_statement` — half-angle dichotomy (`main.tex:1316`)
  and **Conjecture `conj:rot`** (`main.tex:1319-1322`).
-/

namespace Papers.arxiv_2208_11242

open Set Filter Topology MeasureTheory InnerProductGeometry EuclideanGeometry TauCeti.Real
open scoped RealInnerProductSpace

public section

private lemma eq_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ t : ℝ, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t 0

private lemma exists_unit_orth {u : EuclideanR3} (hu : ‖u‖ = 1) :
    ∃ w : EuclideanR3, ‖w‖ = 1 ∧ ⟪u, w⟫ = 0 := by
  let e1 : EuclideanR3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e2 : EuclideanR3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  by_cases hc1 : cross3 u e1 ≠ 0
  · refine ⟨‖cross3 u e1‖⁻¹ • cross3 u e1, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_pos_iff.mpr hc1).ne']
    · rw [real_inner_smul_right, inner_self_cross3, mul_zero]
  · push Not at hc1
    have hc2 : cross3 u e2 ≠ 0 := fun h0 ↦ by
      have h11 : u.ofLp 2 = 0 := by
        have h := congrArg (fun z : EuclideanR3 ↦ z.ofLp 1) hc1
        rw [cross3_apply_one] at h
        change u.ofLp 2 * 1 - u.ofLp 0 * 0 = 0 at h
        linarith
      have h12 : u.ofLp 1 = 0 := by
        have h := congrArg (fun z : EuclideanR3 ↦ z.ofLp 2) hc1
        rw [cross3_apply_two] at h
        change u.ofLp 0 * 0 - u.ofLp 1 * 1 = 0 at h
        linarith
      have h22 : u.ofLp 0 = 0 := by
        have h := congrArg (fun z : EuclideanR3 ↦ z.ofLp 2) h0
        rw [cross3_apply_two] at h
        change u.ofLp 0 * 1 - u.ofLp 1 * 0 = 0 at h
        linarith
      have hzero : u = 0 := by ext i; fin_cases i <;> simp [h11, h12, h22]
      rw [hzero, norm_zero] at hu; norm_num at hu
    refine ⟨‖cross3 u e2‖⁻¹ • cross3 u e2, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_pos_iff.mpr hc2).ne']
    · rw [real_inner_smul_right, inner_self_cross3, mul_zero]

private lemma deriv_bicycleFlip_eq {n : ℕ} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) (t : ℝ) :
    deriv (fun s ↦ x s - (2 : ℝ) • v s) t = -deriv x t + (2 * ⟪deriv x t, v t⟫) • v t := by
  have hdx := isNormalBikeHam_deriv_x h
  obtain ⟨_, hrv, hdx_t, hdv_t, _, _⟩ := (isNormalBikeHam_iff.mp h).2.2.2.2 t
  have hd : HasDerivAt (fun s ↦ x s - (2 : ℝ) • v s)
      (p t + r t - (2 : ℝ) • (p t + r t - ⟪v t, p t⟫ • v t)) t :=
    hdx_t.sub (hdv_t.const_smul (2 : ℝ))
  have hvp : ⟪v t, p t⟫ = ⟪deriv x t, v t⟫ := by
    rw [hdx t, inner_add_left, hrv, add_zero, real_inner_comm]
  rw [hd.deriv, ← hdx t, hvp]; module

private lemma deriv_deriv_eq_zero_of_line {x : ℝ → EuclideanR3}
    (hcd : ContDiff ℝ 2 x) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    {x₀ u : EuclideanR3} (hline : ∀ t : ℝ, ∃ s : ℝ, x t = x₀ + s • u) :
    ∀ t : ℝ, deriv (deriv x) t = 0 := by
  have hu : u ≠ 0 := by
    intro hu0
    have hxc : x = fun _ ↦ x₀ := funext fun t ↦ by
      obtain ⟨s, hs⟩ := hline t; rw [hs, hu0, smul_zero, add_zero]
    have h0 := hspd 0
    rw [hxc, deriv_const, norm_zero] at h0; norm_num at h0
  let e : EuclideanR3 := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    dsimp [e]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hx_proj : ∀ t : ℝ, x t = x₀ + ⟪x t - x₀, e⟫ • e := fun t ↦ by
    obtain ⟨s, hs⟩ := hline t
    have h1 : ⟪x t - x₀, e⟫ = s * ‖u‖ := by
      rw [hs, add_sub_cancel_left, real_inner_smul_left]
      dsimp [e]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hu]
    rw [h1, hs]; dsimp [e]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), mul_one]
  have hdx_proj : ∀ t : ℝ, deriv x t = ⟪deriv x t, e⟫ • e := fun t ↦ by
    have hxd : HasDerivAt x (deriv x t) t :=
      (hcd.differentiable (by norm_num) t).hasDerivAt
    have h1 : HasDerivAt (fun s ↦ x₀ + ⟪x s - x₀, e⟫ • e) (⟪deriv x t, e⟫ • e) t := by
      have hd_in : HasDerivAt (fun s ↦ ⟪x s - x₀, e⟫) ⟪deriv x t, e⟫ t := by
        simpa using (hxd.sub_const x₀).inner ℝ (hasDerivAt_const t e)
      exact (hd_in.smul_const e).const_add x₀
    have h2 : HasDerivAt (fun s ↦ x₀ + ⟪x s - x₀, e⟫ • e) (deriv x t) t :=
      hxd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hx_proj s).symm)
    exact h2.unique h1
  have habs1 : ∀ t : ℝ, ⟪deriv x t, e⟫ = 1 ∨ ⟪deriv x t, e⟫ = -1 := fun t ↦ by
    have h1 := hspd t
    rw [hdx_proj t, norm_smul, Real.norm_eq_abs, he, mul_one] at h1
    exact abs_eq (by norm_num) |>.mp h1
  have hcont : Continuous (fun t ↦ ⟪deriv x t, e⟫) :=
    (ContDiff.deriv' (n := 1) hcd).continuous.inner continuous_const
  have hconst : ∀ t : ℝ, ⟪deriv x t, e⟫ = ⟪deriv x 0, e⟫ := fun t ↦ by
    have hrange : (fun s ↦ ⟪deriv x s, e⟫) '' Set.univ = Set.range (fun s ↦ ⟪deriv x s, e⟫) :=
      Set.image_univ
    have hord : Set.OrdConnected (Set.range (fun s ↦ ⟪deriv x s, e⟫)) := by
      rw [← hrange]
      exact (isConnected_univ.image _ hcont.continuousOn).isPreconnected.ordConnected
    rcases habs1 0 with h0 | h0
    · by_contra hne
      have ht : ⟪deriv x t, e⟫ = -1 := (habs1 t).resolve_left (by rwa [h0] at hne)
      have h0_mem : (0 : ℝ) ∈ Set.range (fun s ↦ ⟪deriv x s, e⟫) :=
        hord.out ⟨t, ht⟩ ⟨0, h0⟩ ⟨by norm_num, by norm_num⟩
      obtain ⟨s, hs⟩ := h0_mem
      rcases habs1 s with h1 | h1 <;> linarith
    · by_contra hne
      have ht : ⟪deriv x t, e⟫ = 1 := (habs1 t).resolve_right (by rwa [h0] at hne)
      have h0_mem : (0 : ℝ) ∈ Set.range (fun s ↦ ⟪deriv x s, e⟫) :=
        hord.out ⟨0, h0⟩ ⟨t, ht⟩ ⟨by norm_num, by norm_num⟩
      obtain ⟨s, hs⟩ := h0_mem
      rcases habs1 s with h1 | h1 <;> linarith
  have hdx_const : deriv x = fun _ ↦ ⟪deriv x 0, e⟫ • e := funext fun t ↦ by
    rw [hdx_proj t, hconst t]
  intro t
  rw [hdx_const, deriv_const]

/-! ### 1. Bicycle correspondence: parameters (`lemma:param`) and critical points (`lemma:cp`) -/

/-- The bicycle correspondence involution `Φ(x, v) = (x - 2 v, -v)` preserves normal Hamiltonian
geodesics in `ℝ^n`, keeping the same constant momentum `pFlip = p` and the same front speed. -/
theorem isNormalBikeHam_bicycleFlip {n : ℕ} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) :
    let xFlip : ℝ → BikeSpace n := fun t ↦ x t - (2 : ℝ) • v t
    let vFlip : ℝ → BikeSpace n := fun t ↦ -v t
    let rFlip : ℝ → BikeSpace n := fun t ↦ (2 * ⟪v t, p t⟫) • v t - (2 : ℝ) • p t - r t
    IsNormalBikeHam xFlip vFlip p rFlip ∧ ∀ t : ℝ, ‖deriv xFlip t‖ = ‖deriv x t‖ := by
  intro xFlip vFlip rFlip
  have h' := isNormalBikeHam_iff.mp h
  have hdx := isNormalBikeHam_deriv_x h
  have hham_flip : IsNormalBikeHam xFlip vFlip p rFlip := by
    rw [isNormalBikeHam_iff]
    refine ⟨h'.1.sub (h'.2.1.const_smul (2 : ℝ)), h'.2.1.neg, h'.2.2.1, ?_, fun t ↦ ?_⟩
    · exact ((contDiff_const.mul (h'.2.1.inner ℝ h'.2.2.1)).smul h'.2.1).sub
        (h'.2.2.1.const_smul (2 : ℝ)) |>.sub h'.2.2.2.1
    · obtain ⟨hv, hrv, hdx_t, hdv_t, hdp_t, hdr_t⟩ := h'.2.2.2.2 t
      have hv_sq : ⟪v t, v t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
      refine ⟨by dsimp [vFlip]; rw [norm_neg, hv], ?_, ?_, ?_, hdp_t, ?_⟩
      · dsimp [rFlip, vFlip]
        rw [inner_neg_right, inner_sub_left, inner_sub_left, real_inner_smul_left,
          real_inner_smul_left, hv_sq, hrv, real_inner_comm (p t) (v t)]
        ring
      · refine (hdx_t.sub (hdv_t.const_smul (2 : ℝ))).congr_deriv ?_
        dsimp [rFlip]; module
      · refine hdv_t.neg.congr_deriv ?_
        dsimp [vFlip, rFlip]
        rw [inner_neg_left]
        module
      · have hvp_d : HasDerivAt (fun s ↦ ⟪v s, p s⟫) (⟪p t + r t, p t⟫ - ⟪v t, p t⟫ ^ 2) t := by
          have h0 := hdv_t.inner ℝ hdp_t
          refine h0.congr_deriv ?_
          simp only [inner_zero_right, zero_add, inner_sub_left, real_inner_smul_left]
          ring
        have h1 := ((hvp_d.const_mul (2 : ℝ)).smul hdv_t).sub (hdp_t.const_smul (2 : ℝ))
          |>.sub hdr_t
        refine h1.congr_deriv ?_
        have hvr : ⟪v t, r t⟫ = 0 := by rw [real_inner_comm, hrv]
        have hrr_eq : ⟪rFlip t, rFlip t⟫ = ⟪r t, r t⟫ + 4 * ⟪p t, p t⟫ + 4 * ⟪p t, r t⟫ -
            4 * ⟪v t, p t⟫ ^ 2 := by
          dsimp [rFlip]
          simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
            hv_sq, hrv, hvr, real_inner_comm (p t) (v t), real_inner_comm (r t) (p t)]
          ring
        have hvp_add : ⟪p t + r t, p t⟫ = ⟪p t, p t⟫ + ⟪p t, r t⟫ := by
          rw [inner_add_left, real_inner_comm (r t) (p t)]
        have hvvp : ⟪vFlip t, p t⟫ = -⟪v t, p t⟫ := by dsimp [vFlip]; rw [inner_neg_left]
        have hrf_p : ⟪rFlip t, rFlip t + p t⟫ = ⟪rFlip t, rFlip t⟫ + ⟪rFlip t, p t⟫ :=
          inner_add_right _ _ _
        have hrf_p2 : ⟪rFlip t, p t⟫ =
            2 * ⟪v t, p t⟫ ^ 2 - 2 * ⟪p t, p t⟫ - ⟪p t, r t⟫ := by
          dsimp [rFlip]
          simp only [inner_sub_left, real_inner_smul_left]
          rw [real_inner_comm (r t) (p t)]
          ring
        have hrrp : ⟪r t, r t + p t⟫ = ⟪r t, r t⟫ + ⟪p t, r t⟫ := by
          rw [inner_add_right, real_inner_comm (r t) (p t)]
        rw [hvvp, hrf_p, hrr_eq, hrf_p2, hvp_add, hrrp]
        dsimp [rFlip, vFlip]
        simp only [smul_zero, sub_zero]
        module
  refine ⟨hham_flip, fun t ↦ ?_⟩
  have h1 := isNormalBikeHam_deriv_x hham_flip t
  have hv := (h'.2.2.2.2 t).1
  have hrv := (h'.2.2.2.2 t).2.1
  have hvr : ⟪v t, r t⟫ = 0 := by rw [real_inner_comm, hrv]
  have hv_sq : ⟪v t, v t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hsq : ‖deriv xFlip t‖ ^ 2 = ‖deriv x t‖ ^ 2 := by
    rw [h1, hdx t, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    dsimp [rFlip]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hv_sq, hrv, hvr,
      real_inner_comm (p t) (v t), real_inner_comm (r t) (p t)]
    ring
  nlinarith [norm_nonneg (deriv xFlip t), norm_nonneg (deriv x t)]

private lemma isNonLinearCurve_bicycleFlip {x v p r : ℝ → EuclideanR3} {a b : ℝ}
    (ha : 0 < a) (hne : a ≠ 1 ∨ b ≠ 0)
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (ha_eq : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2)
    (hb_eq : b = tripleProduct3 (p 0) (v 0) (deriv x 0)) :
    IsNonLinearCurve (fun t ↦ x t - (2 : ℝ) • v t) := by
  have hflip := isNormalBikeHam_bicycleFlip h
  have hspdFlip : ∀ t : ℝ, ‖deriv (fun s ↦ x s - (2 : ℝ) • v s) t‖ = 1 :=
    fun t ↦ (hflip.2 t).trans (hspd t)
  have hdxFlip0 := deriv_bicycleFlip_eq h 0
  have hbFlip_eq :
      tripleProduct3 (p 0) (-v 0) (deriv (fun s ↦ x s - (2 : ℝ) • v s) 0) = b := by
    rw [hdxFlip0, hb_eq, tripleProduct3_def, cross3_neg_left, cross3_add_right, cross3_neg_right,
      cross3_smul_right, cross3_self, smul_zero, add_zero, neg_neg, ← tripleProduct3_def]
  rw [isNonLinearCurve_iff]
  rintro ⟨x₀, u, hline⟩
  have hdd0 := deriv_deriv_eq_zero_of_line (isNormalBikeHam_contDiff hflip.1).1 hspdFlip hline
  have hb_norm := b_eq_zero_and_norm_p_eq_one_of_line hflip.1 hspdFlip hdd0
  have hb0 : b = 0 := hbFlip_eq.symm.trans hb_norm.1
  have ha1 : a = 1 := by
    have h1 : a ^ 2 = 1 := by rw [ha_eq, ← hb_eq, hb0, hb_norm.2]; norm_num
    nlinarith
  exact hne.elim (fun h1 ↦ h1 ha1) (fun h2 ↦ h2 hb0)

/-- **Lemma `lemma:param` (`main.tex:1227-1255`)**: for a non-planar unit-speed bicycling geodesic
`(x, v)` and its flipped geodesic `(xFlip, vFlip) = Φ(x, v)` with any normal Hamiltonian lift
`(pFlip, rFlip)`, we have `pFlip = p`, `bFlip = b`, and `aFlip = a`. -/
theorem lemma_param {x v p r pFlip rFlip : ℝ → EuclideanR3} {a b aFlip bFlip : ℝ}
    (ha : 0 ≤ a) (haFlip : 0 ≤ aFlip)
    (h : IsNormalBikeHam x v p r) (_hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hnp : ¬ IsPlanarCurve x)
    (hFlip : IsNormalBikeHam (fun t ↦ x t - (2 : ℝ) • v t) (fun t ↦ -v t) pFlip rFlip)
    (hb_eq : b = tripleProduct3 (p 0) (v 0) (deriv x 0))
    (ha_eq : a ^ 2 = ‖p 0‖ ^ 2 - b ^ 2)
    (hbFlip_eq : bFlip = tripleProduct3 (pFlip 0) (-v 0) (deriv (fun t ↦ x t - (2 : ℝ) • v t) 0))
    (haFlip_eq : aFlip ^ 2 = ‖pFlip 0‖ ^ 2 - bFlip ^ 2) :
    (∀ t : ℝ, pFlip t = p t) ∧ bFlip = b ∧ aFlip = a := by
  let xFlip : ℝ → EuclideanR3 := fun t ↦ x t - (2 : ℝ) • v t
  let vFlip : ℝ → EuclideanR3 := fun t ↦ -v t
  have hp0_eq : pFlip 0 = p 0 := by
    have h' := isNormalBikeHam_iff.mp h
    have hFlip' := isNormalBikeHam_iff.mp hFlip
    have hdx := isNormalBikeHam_deriv_x h
    have hdxFlip := isNormalBikeHam_deriv_x hFlip
    have hp_c := isNormalBikeHam_p_const h
    have hpFlip_c := isNormalBikeHam_p_const hFlip
    have hdxFlip_form : ∀ t : ℝ, deriv xFlip t = -deriv x t + (2 * ⟪deriv x t, v t⟫) • v t :=
      fun t ↦ deriv_bicycleFlip_eq h t
    have hdot_neg : ∀ t : ℝ, ⟪deriv xFlip t, vFlip t⟫ = -⟪deriv x t, v t⟫ := fun t ↦ by
      have hv_sq : ⟪v t, v t⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, (h'.2.2.2.2 t).1, one_pow]
      dsimp [vFlip]
      rw [hdxFlip_form t, inner_neg_right, inner_add_left, inner_neg_left, real_inner_smul_left,
        hv_sq, mul_one]
      ring
    have horth_v : ∀ t : ℝ, ⟪pFlip 0 - p 0, v t⟫ = 0 := fun t ↦ by
      have h1 : ⟪p 0, v t⟫ = ⟪deriv x t, v t⟫ := by
        rw [hdx t, hp_c t, inner_add_left, (h'.2.2.2.2 t).2.1, add_zero]
      have h2 : ⟪pFlip 0, vFlip t⟫ = ⟪deriv xFlip t, vFlip t⟫ := by
        rw [hdxFlip t, hpFlip_c t, inner_add_left, (hFlip'.2.2.2.2 t).2.1, add_zero]
      dsimp [vFlip] at h2
      rw [inner_neg_right, hdot_neg t] at h2
      rw [inner_sub_left]; linarith
    have horth_dx : ∀ t : ℝ, ⟪pFlip 0 - p 0, deriv x t⟫ = 0 := fun t ↦ by
      have hdv := (h'.2.2.2.2 t).2.2.2.1
      have hd1 : HasDerivAt (fun s ↦ ⟪pFlip 0 - p 0, v s⟫)
          ⟪pFlip 0 - p 0, p t + r t - ⟪v t, p t⟫ • v t⟫ t := by
        simpa using (hasDerivAt_const t (pFlip 0 - p 0)).inner ℝ hdv
      have hd0 : HasDerivAt (fun s ↦ ⟪pFlip 0 - p 0, v s⟫) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall horth_v)
      have heq := hd1.unique hd0
      rw [← hdx t, inner_sub_right, real_inner_smul_right, horth_v t, mul_zero, sub_zero] at heq
      exact heq
    by_contra hne
    apply hnp
    rw [isPlanarCurve_iff]
    refine ⟨x 0, pFlip 0 - p 0, sub_ne_zero.mpr hne, fun t ↦ ?_⟩
    have hd : ∀ s : ℝ, HasDerivAt (fun u ↦ ⟪x u - x 0, pFlip 0 - p 0⟫) 0 s := fun s ↦ by
      have hxd := (h'.1.differentiable one_ne_zero s).hasDerivAt
      refine ((hxd.sub_const (x 0)).inner ℝ (hasDerivAt_const s (pFlip 0 - p 0))).congr_deriv ?_
      simp only [inner_zero_right, zero_add]
      rw [real_inner_comm, horth_dx s]
    simpa using eq_const_of_hasDerivAt_zero hd t
  have hp_eq : ∀ t : ℝ, pFlip t = p t := fun t ↦ by
    rw [isNormalBikeHam_p_const hFlip t, isNormalBikeHam_p_const h t, hp0_eq]
  have hbFlip_eq' : bFlip = b := by
    have hdxFlip0 : deriv xFlip 0 = -deriv x 0 + (2 * ⟪deriv x 0, v 0⟫) • v 0 :=
      deriv_bicycleFlip_eq h 0
    rw [hbFlip_eq, hb_eq, hp0_eq]
    change tripleProduct3 (p 0) (-v 0) (deriv xFlip 0) = tripleProduct3 (p 0) (v 0) (deriv x 0)
    rw [hdxFlip0, tripleProduct3_def, cross3_neg_left, cross3_add_right, cross3_neg_right,
      cross3_smul_right, cross3_self, smul_zero, add_zero, neg_neg, ← tripleProduct3_def]
  have haFlip_eq' : aFlip = a := by
    have hsq : aFlip ^ 2 = a ^ 2 := by rw [haFlip_eq, ha_eq, hp0_eq, hbFlip_eq']
    nlinarith
  exact ⟨hp_eq, hbFlip_eq', haFlip_eq'⟩

/-- **Lemma `lemma:cp` (`main.tex:1262-1275`)**: for a non-linear unit-speed bicycling geodesic
with `a > 0` and `(a, b) ≠ (1, 0)`:
1. `(κ²)'(t) = 2 ⟪deriv x t, v t⟫ (κ(t)² + b²)` and `κ(t)² + b² > 0` for all `t`,
2. critical points of `κ²` are precisely the zeros of `⟪deriv x t, v t⟫` and are precisely its
   global extrema `κ(t)² = (1 ± a)²`,
3. for the bicycle-correspondent geodesic `xFlip(t) = x(t) - 2 v(t)` with curvature `κFlip`,
   critical points coincide and maxima/minima are interchanged:
   `κFlip(t + T / 2)² = κ(t)²` for all `t`. -/
theorem lemma_cp {x v p r N B NFlip BFlip : ℝ → EuclideanR3} {κ τ κFlip τFlip : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hne : a ≠ 1 ∨ b ≠ 0)
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hnl : IsNonLinearCurve x) (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    (ha_eq : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2)
    (hb_eq : b = tripleProduct3 (p 0) (v 0) (deriv x 0))
    (hfFlip : IsSignedFrenetFrame (fun t ↦ x t - (2 : ℝ) • v t)
      (deriv (fun t ↦ x t - (2 : ℝ) • v t)) NFlip BFlip κFlip τFlip) :
    let T := 2 * legendreK (monodromyModulus a b) / monodromyOmega a b
    (∀ t : ℝ, deriv (fun s ↦ κ s ^ 2) t = 2 * ⟪deriv x t, v t⟫ * (κ t ^ 2 + b ^ 2)) ∧
    (∀ t : ℝ, 0 < κ t ^ 2 + b ^ 2) ∧
    (∀ t : ℝ, deriv (fun s ↦ κ s ^ 2) t = 0 ↔ ⟪deriv x t, v t⟫ = 0) ∧
    (∀ t : ℝ, deriv (fun s ↦ κ s ^ 2) t = 0 ↔
      κ t ^ 2 = (1 + a) ^ 2 ∨ κ t ^ 2 = (1 - a) ^ 2) ∧
    (∀ t : ℝ, κFlip (t + T / 2) ^ 2 = κ t ^ 2) := by
  intro T
  have hode : bikeGeodesicODE κ τ a b univ := by
    rw [hb_eq]; exact bikeGeodesicODE_of_isSignedFrenetFrame h hspd hnl hf ha_eq
  have h' := isNormalBikeHam_iff.mp h
  have hp_c := isNormalBikeHam_p_const h
  have hdx := isNormalBikeHam_deriv_x h
  -- Step 1: `(κ²)' = 2 (x'·v) (κ² + b²)`
  have hdk_sq : ∀ t : ℝ, deriv (fun s ↦ κ s ^ 2) t = 2 * ⟪deriv x t, v t⟫ * (κ t ^ 2 + b ^ 2) :=
    fun t ↦ by
      have hp_f := p_eq_frenet_combo h hspd hf ha_eq
      have h2G : ∀ s : ℝ, ⟪deriv x s, p 0⟫ = (1 + a ^ 2 - κ s ^ 2) / 2 := fun s ↦ by
        have hfs := isSignedFrenetFrame_iff.mp hf s
        rw [real_inner_comm, hp_f s]
        simp only [inner_sub_left, real_inner_smul_left, hfs.1.inner_t_t, hfs.1.inner_n_t,
          hfs.1.inner_b_t, mul_one, mul_zero, sub_zero]
      have hG_d1 : HasDerivAt (fun s ↦ ⟪deriv x s, p 0⟫)
          (-(deriv (fun s ↦ κ s ^ 2) t) / 2) t := by
        have hκ_d : HasDerivAt (fun s ↦ κ s ^ 2) (deriv (fun s ↦ κ s ^ 2) t) t :=
          (((contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).1).differentiable
            (by norm_num) t).hasDerivAt.pow 2).congr_deriv (by
              have h1 := (((contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).1).differentiable
                (by norm_num) t).hasDerivAt.pow 2).deriv
              exact h1.symm)
        have h0 := ((hasDerivAt_const t (1 + a ^ 2)).sub hκ_d).div_const 2
        refine h0.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ h2G s)
          |>.congr_deriv ?_
        ring
      have hTv3 := ((isNormalBikeHam_unitSpeed_iff_Tv3.mp ⟨h, hspd⟩).2.2.2.2 t)
      have hG_d2 : HasDerivAt (fun s ↦ ⟪deriv x s, p 0⟫)
          (⟪v t, p 0⟫ * (2 * ⟪deriv x t, p 0⟫ - ‖p 0‖ ^ 2 - 1)) t := by
        have hddx := hTv3.2.2.2.2.2.1
        have h0 := hddx.inner ℝ (hasDerivAt_const t (p 0))
        refine h0.congr_deriv ?_
        simp only [inner_zero_right, zero_add]
        have hbac : cross3 (deriv x t) (cross3 (r t) (v t)) =
            ⟪v t, p t⟫ • r t - ⟪r t, r t + p t⟫ • v t := by
          rw [cross3_cross3_right, hdx t, inner_add_left, hTv3.2.2.1, add_zero,
            real_inner_comm (p t) (v t), inner_add_left, inner_add_right,
            real_inner_comm (p t) (r t)]
          module
        rw [hbac, hp_c t, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
        have hrr : ⟪r t, r t⟫ = 1 - 2 * ⟪deriv x t, p 0⟫ + ‖p 0‖ ^ 2 := by
          have hr_eq : r t = deriv x t - p 0 := by rw [hdx t, hp_c t]; abel
          rw [hr_eq, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq, hspd t, one_pow, real_inner_comm (p 0) (deriv x t)]
          ring
        have hrp : ⟪r t, p 0⟫ = ⟪deriv x t, p 0⟫ - ‖p 0‖ ^ 2 := by
          have hr_eq : r t = deriv x t - p 0 := by rw [hdx t, hp_c t]; abel
          rw [hr_eq, inner_sub_left, real_inner_self_eq_norm_sq]
        have hrrp : ⟪r t, r t + p 0⟫ = 1 - ⟪deriv x t, p 0⟫ := by
          rw [inner_add_right, hrr, hrp]; ring
        rw [hrrp, hrp]; ring
      have heq := hG_d1.unique hG_d2
      have hvp : ⟪v t, p 0⟫ = ⟪deriv x t, v t⟫ := by
        rw [hdx t, hp_c t, inner_add_left, (h'.2.2.2.2 t).2.1, add_zero, real_inner_comm]
      have hP2 : ‖p 0‖ ^ 2 = a ^ 2 + b ^ 2 := by rw [hb_eq]; linarith [ha_eq]
      rw [hvp, h2G t, hP2] at heq
      linarith
  -- Step 2: `κ(t)² + b² > 0`
  have hpos_kb : ∀ t : ℝ, 0 < κ t ^ 2 + b ^ 2 := fun t ↦ by
    by_cases hb0 : b = 0
    · have ha1 : a ≠ 1 := hne.resolve_right (not_not.mpr hb0)
      have hbd := ((bikeGeodesicODE_bounds_repaired ha.le (by rw [hb0]) hode).1 t).1
      have h1 : 0 < (1 - a) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ha1))
      linarith [sq_nonneg b]
    · have : 0 < b ^ 2 := sq_pos_iff.mpr hb0
      linarith [sq_nonneg (κ t)]
  have hcrit_iff : ∀ t : ℝ, deriv (fun s ↦ κ s ^ 2) t = 0 ↔ ⟪deriv x t, v t⟫ = 0 := fun t ↦ by
    rw [hdk_sq t]
    constructor
    · intro h0
      have h1 := (mul_eq_zero.mp h0).resolve_right (hpos_kb t).ne'
      exact (mul_eq_zero.mp h1).resolve_left two_ne_zero
    · intro h0; rw [h0]; ring
  have hcrit_ext : ∀ t : ℝ, deriv (fun s ↦ κ s ^ 2) t = 0 ↔
      κ t ^ 2 = (1 + a) ^ 2 ∨ κ t ^ 2 = (1 - a) ^ 2 := fun t ↦ by
    have hkb := bikeGeodesicODE_eq_kbounds isOpen_univ hode t (mem_univ t)
    constructor
    · intro h0
      rw [h0, zero_pow two_ne_zero] at hkb
      rcases mul_eq_zero.mp hkb.symm with h12 | hmin
      · rcases mul_eq_zero.mp h12 with hkb0 | hmax
        · exact ((hpos_kb t).ne' hkb0).elim
        · left; linarith
      · right; linarith
    · intro h0
      rcases h0 with hmax | hmin
      · rw [hmax] at hkb; exact sq_eq_zero_iff.mp (by linarith)
      · rw [hmin] at hkb; exact sq_eq_zero_iff.mp (by linarith)
  -- Step 3: `κFlip(t + T / 2)² = κ(t)²` for all `t`
  have hκFlip_shift : ∀ t : ℝ, κFlip (t + T / 2) ^ 2 = κ t ^ 2 := by
    let xFlip : ℝ → EuclideanR3 := fun t ↦ x t - (2 : ℝ) • v t
    let vFlip : ℝ → EuclideanR3 := fun t ↦ -v t
    have hflip := isNormalBikeHam_bicycleFlip h
    have hspdFlip : ∀ t : ℝ, ‖deriv xFlip t‖ = 1 := fun t ↦ (hflip.2 t).trans (hspd t)
    have hdxFlip0 : deriv xFlip 0 = -deriv x 0 + (2 * ⟪deriv x 0, v 0⟫) • v 0 :=
      deriv_bicycleFlip_eq h 0
    have hbFlip_eq : tripleProduct3 (p 0) (-v 0) (deriv xFlip 0) = b := by
      rw [hdxFlip0, hb_eq, tripleProduct3_def, cross3_neg_left, cross3_add_right, cross3_neg_right,
        cross3_smul_right, cross3_self, smul_zero, add_zero, neg_neg, ← tripleProduct3_def]
    have haFlip_eq : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (-v 0) (deriv xFlip 0) ^ 2 := by
      rw [hbFlip_eq, hb_eq]; exact ha_eq
    have hnlFlip : IsNonLinearCurve xFlip :=
      isNonLinearCurve_bicycleFlip ha hne h hspd ha_eq hb_eq
    have hodeFlip : bikeGeodesicODE κFlip τFlip a b univ := by
      rw [← hbFlip_eq]
      exact bikeGeodesicODE_of_isSignedFrenetFrame hflip.1 hspdFlip hnlFlip hfFlip haFlip_eq
    have hdot_neg : ∀ t : ℝ, ⟪deriv xFlip t, vFlip t⟫ = -⟪deriv x t, v t⟫ := fun t ↦ by
      have hv := (isNormalBikeHam_iff.mp h).2.2.2.2 t |>.1
      have hv_sq : ⟪v t, v t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
      dsimp [vFlip]
      rw [deriv_bicycleFlip_eq h t, inner_neg_right, inner_add_left, inner_neg_left,
        real_inner_smul_left, hv_sq, mul_one]
      ring
    have hdkFlip_sq : ∀ t : ℝ,
        deriv (fun s ↦ κFlip s ^ 2) t = 2 * ⟪deriv xFlip t, vFlip t⟫ * (κFlip t ^ 2 + b ^ 2) :=
      fun t ↦ by
        have hp_f := p_eq_frenet_combo hflip.1 hspdFlip hfFlip haFlip_eq
        have h2G : ∀ s : ℝ, ⟪deriv xFlip s, p 0⟫ = (1 + a ^ 2 - κFlip s ^ 2) / 2 := fun s ↦ by
          have hfs := isSignedFrenetFrame_iff.mp hfFlip s
          dsimp only [xFlip]
          rw [real_inner_comm, hp_f s]
          simp only [inner_sub_left, real_inner_smul_left, hfs.1.inner_t_t, hfs.1.inner_n_t,
            hfs.1.inner_b_t, mul_one, mul_zero, sub_zero]
        have hG_d1 : HasDerivAt (fun s ↦ ⟪deriv xFlip s, p 0⟫)
            (-(deriv (fun s ↦ κFlip s ^ 2) t) / 2) t := by
          have hκ_d : HasDerivAt (fun s ↦ κFlip s ^ 2) (deriv (fun s ↦ κFlip s ^ 2) t) t :=
            (((contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hodeFlip).1).differentiable
              (by norm_num) t).hasDerivAt.pow 2).congr_deriv (by
                have h1 := (((contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hodeFlip).1).differentiable
                  (by norm_num) t).hasDerivAt.pow 2).deriv
                exact h1.symm)
          have h0 := ((hasDerivAt_const t (1 + a ^ 2)).sub hκ_d).div_const 2
          refine h0.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ h2G s)
            |>.congr_deriv ?_
          ring
        have hTv3 := ((isNormalBikeHam_unitSpeed_iff_Tv3.mp ⟨hflip.1, hspdFlip⟩).2.2.2.2 t)
        have hdxFlip := isNormalBikeHam_deriv_x hflip.1
        have hG_d2 : HasDerivAt (fun s ↦ ⟪deriv xFlip s, p 0⟫)
            (⟪vFlip t, p 0⟫ * (2 * ⟪deriv xFlip t, p 0⟫ - ‖p 0‖ ^ 2 - 1)) t := by
          have hddx := hTv3.2.2.2.2.2.1
          have h0 := hddx.inner ℝ (hasDerivAt_const t (p 0))
          refine h0.congr_deriv ?_
          simp only [inner_zero_right, zero_add]
          let rFlip : ℝ → EuclideanR3 := fun s ↦ (2 * ⟪v s, p s⟫) • v s - (2 : ℝ) • p s - r s
          have hbac : cross3 (deriv xFlip t) (cross3 (rFlip t) (vFlip t)) =
              ⟪vFlip t, p t⟫ • rFlip t - ⟪rFlip t, rFlip t + p t⟫ • vFlip t := by
            rw [cross3_cross3_right, hdxFlip t, inner_add_left, hTv3.2.2.1, add_zero,
              real_inner_comm (p t) (vFlip t), inner_add_left, inner_add_right,
              real_inner_comm (p t) (rFlip t)]
            module
          rw [hbac, hp_c t, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
          have hr_eq : rFlip t = deriv xFlip t - p 0 := by
            have h1 := hdxFlip t
            change deriv xFlip t = p t + rFlip t at h1
            rw [h1, hp_c t]; abel
          have hrr : ⟪rFlip t, rFlip t⟫ = 1 - 2 * ⟪deriv xFlip t, p 0⟫ + ‖p 0‖ ^ 2 := by
            rw [hr_eq, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
              real_inner_self_eq_norm_sq, hspdFlip t, one_pow,
              real_inner_comm (p 0) (deriv xFlip t)]
            ring
          have hrp : ⟪rFlip t, p 0⟫ = ⟪deriv xFlip t, p 0⟫ - ‖p 0‖ ^ 2 := by
            rw [hr_eq, inner_sub_left, real_inner_self_eq_norm_sq]
          have hrrp : ⟪rFlip t, rFlip t + p 0⟫ = 1 - ⟪deriv xFlip t, p 0⟫ := by
            rw [inner_add_right, hrr, hrp]; ring
          rw [hrrp, hrp]; ring
        have heq := hG_d1.unique hG_d2
        have hvp : ⟪vFlip t, p 0⟫ = ⟪deriv xFlip t, vFlip t⟫ := by
          have hrvFlip := (isNormalBikeHam_iff.mp hflip.1).2.2.2.2 t |>.2.1
          dsimp only [xFlip, vFlip]
          rw [hdxFlip t, inner_add_left, hrvFlip, add_zero, hp_c t, real_inner_comm]
        have hP2 : ‖p 0‖ ^ 2 = a ^ 2 + b ^ 2 := by rw [hb_eq]; linarith [ha_eq]
        rw [hvp, h2G t, hP2] at heq
        linarith
    obtain ⟨⟨t₀, ht₀⟩, _⟩ := prop_exp_a ha hne hode
    obtain ⟨⟨tFlip0, htFlip0⟩, _⟩ := prop_exp_a ha hne hodeFlip
    let k := monodromyModulus a b
    let ω := monodromyOmega a b
    have hk : k ^ 2 < 1 := monodromyModulus_sq_lt_one ha.le hne
    have hω : 0 < ω := monodromyOmega_pos ha.le b
    have hK : 0 < legendreK k := legendreK_pos hk
    have hderiv_sn : ∀ (c t : ℝ),
        HasDerivAt (fun s ↦ (1 + a) ^ 2 - 4 * a * jacobiSn k (ω * (s - c)) ^ 2)
          (-8 * a * ω * jacobiSn k (ω * (t - c)) * jacobiCn k (ω * (t - c)) *
            jacobiDn k (ω * (t - c))) t := fun c t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ ω * (s - c)) ω t := by
        simpa using ((hasDerivAt_id t).sub_const c).const_mul ω
      have hsn0 := (hasDerivAt_jacobiSn hk (ω * (t - c))).comp t hlin
      have hsn : HasDerivAt (fun s ↦ jacobiSn k (ω * (s - c)))
          (ω * jacobiCn k (ω * (t - c)) * jacobiDn k (ω * (t - c))) t :=
        hsn0.congr_deriv (by ring)
      exact ((hasDerivAt_const t ((1 + a) ^ 2)).sub ((hsn.pow 2).const_mul (4 * a))).congr_deriv
        (by ring)
    have hdk_t0 : deriv (fun s ↦ κ s ^ 2) t₀ = 0 := by
      rw [show (fun s ↦ κ s ^ 2) = fun s ↦ (1 + a) ^ 2 - 4 * a * jacobiSn k (ω * (s - t₀)) ^ 2
        from funext ht₀, (hderiv_sn t₀ t₀).deriv]
      simp [sub_self, jacobiSn_zero]
    have hdkFlip_t0 : deriv (fun s ↦ κFlip s ^ 2) t₀ = 0 := by
      rw [hdkFlip_sq t₀, hdot_neg t₀, (hcrit_iff t₀).mp hdk_t0]; ring
    have hdkFlip_val : -8 * a * ω * jacobiSn k (ω * (t₀ - tFlip0)) *
        jacobiCn k (ω * (t₀ - tFlip0)) * jacobiDn k (ω * (t₀ - tFlip0)) = 0 := by
      rw [show (fun s ↦ κFlip s ^ 2) =
          fun s ↦ (1 + a) ^ 2 - 4 * a * jacobiSn k (ω * (s - tFlip0)) ^ 2
        from funext htFlip0, (hderiv_sn tFlip0 t₀).deriv] at hdkFlip_t0
      exact hdkFlip_t0
    have hsc0 : jacobiSn k (ω * (t₀ - tFlip0)) = 0 ∨ jacobiCn k (ω * (t₀ - tFlip0)) = 0 := by
      have h1 := (mul_eq_zero.mp hdkFlip_val).resolve_right (jacobiDn_pos hk _).ne'
      rcases mul_eq_zero.mp h1 with h2 | hcn0
      · left; exact (mul_eq_zero.mp h2).resolve_left (by nlinarith)
      · right; exact hcn0
    have hcn0 : jacobiCn k (ω * (t₀ - tFlip0)) = 0 := by
      rcases hsc0 with hsn0 | hcn0
      · exfalso
        have hshift_2K : ∃ m : ℤ, ω * (t₀ - tFlip0) = 2 * (m : ℝ) * legendreK k := by
          rw [jacobiSn_def, Real.sin_eq_zero_iff] at hsn0
          obtain ⟨m, hm⟩ := hsn0
          refine ⟨m, ?_⟩
          have hF := congrArg (fun φ ↦ legendreF φ k) hm
          rw [legendreF_jacobiAm hk, legendreF_int_mul_pi hk] at hF
          linarith
        obtain ⟨m, hm⟩ := hshift_2K
        have hκFlip_eq_κ : ∀ s : ℝ, κFlip s ^ 2 = κ s ^ 2 := fun s ↦ by
          rw [htFlip0 s, ht₀ s]
          have harg : ω * (s - tFlip0) = ω * (s - t₀) + 2 * (m : ℤ) * legendreK k := by
            linarith
          have hneg1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
            rw [sq, ← mul_zpow]; norm_num
          rw [harg, jacobiSn_def, jacobiAm_add_two_mul_int_mul_legendreK hk,
            show jacobiAm k (ω * (s - t₀)) + (m : ℝ) * Real.pi =
              jacobiAm k (ω * (s - t₀)) + (m : ℤ) * Real.pi by rfl,
            Real.sin_add_int_mul_pi, mul_pow, hneg1, one_mul, jacobiSn_def]
        let s := t₀ + legendreK k / (2 * ω)
        have hderiv_eq : deriv (fun u ↦ κFlip u ^ 2) s = deriv (fun u ↦ κ u ^ 2) s := by
          congr 1; exact funext hκFlip_eq_κ
        have hzero_d : deriv (fun u ↦ κ u ^ 2) s = 0 := by
          have h1 := hdk_sq s
          have h2 := hdkFlip_sq s
          rw [hdot_neg s, hκFlip_eq_κ s, hderiv_eq] at h2
          linarith
        have hval : deriv (fun u ↦ κ u ^ 2) s =
            -8 * a * ω * jacobiSn k (legendreK k / 2) * jacobiCn k (legendreK k / 2) *
              jacobiDn k (legendreK k / 2) := by
          rw [show (fun u ↦ κ u ^ 2) = fun u ↦ (1 + a) ^ 2 - 4 * a * jacobiSn k (ω * (u - t₀)) ^ 2
            from funext ht₀, (hderiv_sn t₀ s).deriv,
            show ω * (s - t₀) = legendreK k / 2 by dsimp [s]; field_simp [hω.ne']; ring]
        rw [hval] at hzero_d
        have ham_pos : 0 < jacobiAm k (legendreK k / 2) := by
          rw [← jacobiAm_zero k]; exact strictMono_jacobiAm k (by positivity)
        have ham_lt : jacobiAm k (legendreK k / 2) < Real.pi / 2 := by
          rw [← jacobiAm_legendreK hk]; exact strictMono_jacobiAm k (by linarith)
        have hsn_pos : 0 < jacobiSn k (legendreK k / 2) := by
          rw [jacobiSn_def]; exact Real.sin_pos_of_pos_of_lt_pi ham_pos (by linarith)
        have hcn_pos : 0 < jacobiCn k (legendreK k / 2) := by
          rw [jacobiCn_def]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, ham_lt⟩
        have hdn_pos : 0 < jacobiDn k (legendreK k / 2) := jacobiDn_pos hk _
        have hneg : -8 * a * ω * jacobiSn k (legendreK k / 2) * jacobiCn k (legendreK k / 2) *
            jacobiDn k (legendreK k / 2) < 0 := by
          have : 0 < 8 * a * ω * jacobiSn k (legendreK k / 2) * jacobiCn k (legendreK k / 2) *
              jacobiDn k (legendreK k / 2) := by positivity
          linarith
        linarith
      · exact hcn0
    rw [jacobiCn_def, Real.cos_eq_zero_iff] at hcn0
    obtain ⟨m, hm⟩ := hcn0
    have hshift : ω * (t₀ - tFlip0) = (2 * (m : ℝ) + 1) * legendreK k := by
      have hF := congrArg (fun φ ↦ legendreF φ k) hm
      rw [legendreF_jacobiAm hk,
        show (2 * (m : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 + (m : ℤ) * Real.pi by ring,
        legendreF_add_int_mul_pi hk, ← legendreK_def] at hF
      linarith
    intro t
    rw [htFlip0 (t + T / 2), ht₀ t]
    have harg : ω * (t + T / 2 - tFlip0) = ω * (t - t₀) + 2 * ((m + 1 : ℤ) : ℝ) * legendreK k := by
      have hωT2 : ω * (T / 2) = legendreK k := by
        change ω * (2 * legendreK k / ω / 2) = legendreK k
        field_simp [hω.ne']
      push_cast; linarith
    have hneg1 : ((-1 : ℝ) ^ (m + 1)) ^ 2 = 1 := by
      rw [sq, ← mul_zpow]; norm_num
    rw [harg, jacobiSn_def,
      show 2 * ((m + 1 : ℤ) : ℝ) * legendreK k = 2 * ((m + 1 : ℤ)) * legendreK k by rfl,
      jacobiAm_add_two_mul_int_mul_legendreK hk,
      show jacobiAm k (ω * (t - t₀)) + ((m + 1 : ℤ) : ℝ) * Real.pi =
        jacobiAm k (ω * (t - t₀)) + (m + 1 : ℤ) * Real.pi by rfl,
      Real.sin_add_int_mul_pi, mul_pow, hneg1, one_mul, jacobiSn_def]
  exact ⟨hdk_sq, hpos_kb, hcrit_iff, hcrit_ext, hκFlip_shift⟩

/-! ### 2. Square-root screw motion (`prop:bc`), half-angle dichotomy, and Conjecture `conj:rot` -/

/-- **Proposition `prop:bc` (`main.tex:1211-1311`)**: for a non-planar unit-speed bicycling geodesic
`(x, v)` with `a > 0`, `(a, b) ≠ (1, 0)`, period `T = 2 K(k) / ω`, and monodromy `M`, there exists
a proper rigid motion `I` (`det = 1`) which is a screw motion about the magnetic axis `x₁ + ℝ p₀`
(hence sharing the axis of `M`) with translation `δM / 2`, such that:
* (a) `I (x t) = xFlip (t + T / 2)` and `I (x t - v t) = x (t + T / 2) - v (t + T / 2)` for all `t`,
* (b) `I.trans I = M`. -/
theorem prop_bc {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hne : a ≠ 1 ∨ b ≠ 0)
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hnp : ¬ IsPlanarCurve x) (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    (ha_eq : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2)
    (hb_eq : b = tripleProduct3 (p 0) (v 0) (deriv x 0))
    {M : EuclideanR3 ≃ᵃⁱ[ℝ] EuclideanR3}
    (hdet : M.linearIsometryEquiv.toLinearMap.det = 1)
    (hMx : ∀ t : ℝ, M (x t) = x (t + 2 * legendreK (monodromyModulus a b) / monodromyOmega a b))
    (hMv : ∀ t : ℝ, M.linearIsometryEquiv (v t) =
      v (t + 2 * legendreK (monodromyModulus a b) / monodromyOmega a b)) :
    let T := 2 * legendreK (monodromyModulus a b) / monodromyOmega a b
    let p₀ := p 0
    let x₁ := (x 0 - v 0) + ‖p₀‖ ^ (-2 : ℤ) • cross3 (cross3 (deriv x 0) (v 0)) p₀
    let e₃ := ‖p₀‖⁻¹ • p₀
    let xFlip : ℝ → EuclideanR3 := fun t ↦ x t - (2 : ℝ) • v t
    ∃ (he₃ : ‖e₃‖ = 1) (I : EuclideanR3 ≃ᵃⁱ[ℝ] EuclideanR3) (θI δM : ℝ),
      I.linearIsometryEquiv.toLinearMap.det = 1 ∧
      0 < δM ∧
      I = screwMotion3 he₃ x₁ θI (δM / 2) ∧
      M = screwMotion3 he₃ x₁ (2 * θI) δM ∧
      (∀ t : ℝ, I (x t) = xFlip (t + T / 2)) ∧
      (∀ t : ℝ, I (x t - v t) = x (t + T / 2) - v (t + T / 2)) ∧
      I.trans I = M := by
  intro T p₀ x₁ e₃ xFlip
  let vFlip : ℝ → EuclideanR3 := fun t ↦ -v t
  have hnl : IsNonLinearCurve x := isNonLinearCurve_of_not_planar hnp
  have hP2_pos : 0 < ‖p₀‖ ^ 2 := by nlinarith [sq_nonneg b]
  have hnorm_pos : 0 < ‖p₀‖ := by nlinarith [norm_nonneg p₀]
  have hp₀ : p₀ ≠ 0 := norm_pos_iff.mp hnorm_pos
  have he₃ : ‖e₃‖ = 1 := by
    dsimp [e₃]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
  have hflip := isNormalBikeHam_bicycleFlip h
  have hspdFlip : ∀ t : ℝ, ‖deriv xFlip t‖ = 1 := fun t ↦ (hflip.2 t).trans (hspd t)
  have hdxFlip0 : deriv xFlip 0 = -deriv x 0 + (2 * ⟪deriv x 0, v 0⟫) • v 0 :=
    deriv_bicycleFlip_eq h 0
  have hbFlip_eq : tripleProduct3 (p 0) (-v 0) (deriv xFlip 0) = b := by
    rw [hdxFlip0, hb_eq, tripleProduct3_def, cross3_neg_left, cross3_add_right, cross3_neg_right,
      cross3_smul_right, cross3_self, smul_zero, add_zero, neg_neg, ← tripleProduct3_def]
  have haFlip_eq : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (-v 0) (deriv xFlip 0) ^ 2 := by
    rw [hbFlip_eq, hb_eq]; exact ha_eq
  have hnlFlip : IsNonLinearCurve xFlip :=
    isNonLinearCurve_bicycleFlip ha hne h hspd ha_eq hb_eq
  obtain ⟨NFlip, BFlip, κFlip, τFlip, _, _, _, _, hfFlip⟩ :=
    exists_signedFrenetFrame_of_isNormalBikeHam hflip.1 hspdFlip hnlFlip
  have hode : bikeGeodesicODE κ τ a b univ := by
    rw [hb_eq]; exact bikeGeodesicODE_of_isSignedFrenetFrame h hspd hnl hf ha_eq
  have hodeFlip : bikeGeodesicODE κFlip τFlip a b univ := by
    rw [← hbFlip_eq]
    exact bikeGeodesicODE_of_isSignedFrenetFrame hflip.1 hspdFlip hnlFlip hfFlip haFlip_eq
  have hcp := lemma_cp ha hne h hspd hnl hf ha_eq hb_eq hfFlip
  have hκFlip_sq : ∀ t : ℝ, κFlip (t + T / 2) ^ 2 = κ t ^ 2 := hcp.2.2.2.2
  -- Align sign of `(NFlip, BFlip, κFlip)` so `κFlip(t + T/2) = κ(t)` and `τFlip(t + T/2) = τ(t)`
  have hI_ex : ∃ I : EuclideanR3 ≃ᵃⁱ[ℝ] EuclideanR3,
      I.linearIsometryEquiv.toLinearMap.det = 1 ∧ ∀ t : ℝ, I (x t) = xFlip (t + T / 2) := by
    have hsh := isSignedFrenetFrame_shift (T / 2) hfFlip
    by_cases ha1 : a ≠ 1
    · obtain ⟨hsgn, _, _⟩ := prop_exp_b ha ha1 hode
      obtain ⟨hsgnFlip, _, _⟩ := prop_exp_b ha ha1 hodeFlip
      have hτ_eq : ∀ t : ℝ, τFlip (t + T / 2) = τ t := fun t ↦ by
        have e2 := ((bikeGeodesicODE_iff.mp hode).2.2 t (mem_univ t)).2.1
        have e2Flip := ((bikeGeodesicODE_iff.mp hodeFlip).2.2 (t + T / 2) (mem_univ _)).2.1
        rw [hκFlip_sq t] at e2Flip
        have hkne : κ t ≠ 0 := by rcases hsgn with hp | hn <;> [exact (hp t).ne'; exact (hn t).ne]
        have h0 : κ t ^ 2 * (2 * (τFlip (t + T / 2) - τ t)) = 0 := by linarith
        linarith [(mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hkne)]
      have hsame_or_opp :
          (∀ t : ℝ, κFlip (t + T / 2) = κ t) ∨ (∀ t : ℝ, -κFlip (t + T / 2) = κ t) := by
        rcases hsgn with hp | hn <;> rcases hsgnFlip with hpFlip | hnFlip
        · left; intro t; nlinarith [hκFlip_sq t, hp t, hpFlip (t + T / 2)]
        · right; intro t; nlinarith [hκFlip_sq t, hp t, hnFlip (t + T / 2)]
        · right; intro t; nlinarith [hκFlip_sq t, hn t, hpFlip (t + T / 2)]
        · left; intro t; nlinarith [hκFlip_sq t, hn t, hnFlip (t + T / 2)]
      rcases hsame_or_opp with hsame | hopp
      · have hf₂ : IsSignedFrenetFrame (fun t ↦ xFlip (t + T / 2))
            (deriv (fun t ↦ xFlip (t + T / 2)))
            (fun t ↦ NFlip (t + T / 2)) (fun t ↦ BFlip (t + T / 2)) κ τ := by
          convert hsh using 1
          · funext t; exact (hsame t).symm
          · funext t; exact (hτ_eq t).symm
        obtain ⟨I, hdetI, hIx, _, _, _⟩ := exists_rigidMotion_of_signedFrenet_eq hf hf₂
        exact ⟨I, hdetI, hIx⟩
      · have hf₂ : IsSignedFrenetFrame (fun t ↦ xFlip (t + T / 2))
            (deriv (fun t ↦ xFlip (t + T / 2)))
            (fun t ↦ -NFlip (t + T / 2)) (fun t ↦ -BFlip (t + T / 2)) κ τ := by
          convert isSignedFrenetFrame_neg_iff.mpr hsh using 1
          · funext t; exact (hopp t).symm
          · funext t; exact (hτ_eq t).symm
        obtain ⟨I, hdetI, hIx, _, _, _⟩ := exists_rigidMotion_of_signedFrenet_eq hf hf₂
        exact ⟨I, hdetI, hIx⟩
    · push Not at ha1; subst ha1
      have hb : b ≠ 0 := hne.resolve_left (not_not.mpr rfl)
      obtain ⟨⟨t₀, ht₀⟩, _, _, hτ_c⟩ := prop_exp_c hb hode
      obtain ⟨⟨tFlip0, htFlip0⟩, _, _, hτFlip_c⟩ := prop_exp_c hb hodeFlip
      have hτ_eq : ∀ t : ℝ, τFlip (t + T / 2) = τ t := fun t ↦ by rw [hτFlip_c, hτ_c]
      let k := monodromyModulus 1 b
      let ω := monodromyOmega 1 b
      have hk : k ^ 2 < 1 := monodromyModulus_sq_lt_one zero_le_one (Or.inr hb)
      have hcn_sq : jacobiCn k (ω * (t₀ + T / 2 - tFlip0)) ^ 2 = 1 := by
        have h0 := hκFlip_sq t₀
        rw [htFlip0 (t₀ + T / 2), ht₀ t₀] at h0
        simp only [sub_self, mul_zero, jacobiCn_zero, mul_one] at h0
        linarith
      have hsn0 : jacobiSn k (ω * (t₀ + T / 2 - tFlip0)) = 0 := by
        have h1 : jacobiSn k (ω * (t₀ + T / 2 - tFlip0)) ^ 2 = 0 := by
          linarith [jacobiSn_sq_add_jacobiCn_sq k (ω * (t₀ + T / 2 - tFlip0))]
        exact sq_eq_zero_iff.mp h1
      rw [jacobiSn_def, Real.sin_eq_zero_iff] at hsn0
      obtain ⟨m, hm⟩ := hsn0
      have hshift : ω * (t₀ + T / 2 - tFlip0) = 2 * (m : ℝ) * legendreK k := by
        have hF := congrArg (fun φ ↦ legendreF φ k) hm
        rw [legendreF_jacobiAm hk, legendreF_int_mul_pi hk] at hF
        linarith
      have hκFlip_sgn : ∀ t : ℝ, κFlip (t + T / 2) = (-1 : ℝ) ^ m * κ t := fun t ↦ by
        rw [htFlip0 (t + T / 2), ht₀ t]
        have harg : ω * (t + T / 2 - tFlip0) = ω * (t - t₀) + 2 * (m : ℤ) * legendreK k := by
          linarith
        rw [harg, jacobiCn_def, jacobiAm_add_two_mul_int_mul_legendreK hk,
          show jacobiAm k (ω * (t - t₀)) + (m : ℝ) * Real.pi =
            jacobiAm k (ω * (t - t₀)) + (m : ℤ) * Real.pi by rfl,
          Real.cos_add_int_mul_pi, jacobiCn_def]
        ring
      rcases Int.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hsame : ∀ t : ℝ, κFlip (t + T / 2) = κ t := fun t ↦ by
          rw [hκFlip_sgn t, show (-1 : ℝ) ^ (j + j) = 1 by
            rw [← two_mul, zpow_mul]; norm_num, one_mul]
        have hf₂ : IsSignedFrenetFrame (fun t ↦ xFlip (t + T / 2))
            (deriv (fun t ↦ xFlip (t + T / 2)))
            (fun t ↦ NFlip (t + T / 2)) (fun t ↦ BFlip (t + T / 2)) κ τ := by
          convert hsh using 1
          · funext t; exact (hsame t).symm
          · funext t; exact (hτ_eq t).symm
        obtain ⟨I, hdetI, hIx, _, _, _⟩ := exists_rigidMotion_of_signedFrenet_eq hf hf₂
        exact ⟨I, hdetI, hIx⟩
      · have hopp : ∀ t : ℝ, -κFlip (t + T / 2) = κ t := fun t ↦ by
          rw [hκFlip_sgn t, show (-1 : ℝ) ^ (2 * j + 1) = -1 by
            rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num]
          ring
        have hf₂ : IsSignedFrenetFrame (fun t ↦ xFlip (t + T / 2))
            (deriv (fun t ↦ xFlip (t + T / 2)))
            (fun t ↦ -NFlip (t + T / 2)) (fun t ↦ -BFlip (t + T / 2)) κ τ := by
          convert isSignedFrenetFrame_neg_iff.mpr hsh using 1
          · funext t; exact (hopp t).symm
          · funext t; exact (hτ_eq t).symm
        obtain ⟨I, hdetI, hIx, _, _, _⟩ := exists_rigidMotion_of_signedFrenet_eq hf hf₂
        exact ⟨I, hdetI, hIx⟩
  obtain ⟨I, hdetI, hIx⟩ := hI_ex
  -- Step 2: `I.linearIsometryEquiv (v t) = vFlip (t + T / 2)` via `prop_bt`
  obtain ⟨⟨t₀, ht₀⟩, _⟩ := prop_exp_a ha hne hode
  have hκ_max0 : κ t₀ ^ 2 = (1 + a) ^ 2 := by
    simpa [sub_self, mul_zero, jacobiSn_zero] using ht₀ t₀
  have hκFlip_max : κFlip (t₀ + T / 2) ^ 2 = (1 + a) ^ 2 := (hκFlip_sq t₀).trans hκ_max0
  have hbt0 := prop_bt ha.le h hspd hf ha_eq hκ_max0
  have hbtFlip := prop_bt ha.le hflip.1 hspdFlip hfFlip haFlip_eq hκFlip_max
  have hddx_eq : I.linearIsometryEquiv (deriv (deriv x) t₀) = deriv (deriv xFlip) (t₀ + T / 2) := by
    have h1 : deriv (fun s ↦ I (x s)) = fun s ↦ I.linearIsometryEquiv (deriv x s) :=
      funext fun s ↦ (isNormalBikeHam_affineIsometryEquiv I h).2 s |>.1
    have h2 : deriv (fun s ↦ xFlip (s + T / 2)) = fun s ↦ deriv xFlip (s + T / 2) :=
      funext fun s ↦ ((isSignedFrenetFrame_iff.mp hfFlip (s + T / 2)).2.1.comp_add_const s _).deriv
    have heq_dx :
        (fun s ↦ I.linearIsometryEquiv (deriv x s)) = fun s ↦ deriv xFlip (s + T / 2) := by
      rw [← h1, ← h2]; congr 1; exact funext hIx
    have hdL : HasDerivAt (fun s ↦ I.linearIsometryEquiv (deriv x s))
        (I.linearIsometryEquiv (deriv (deriv x) t₀)) t₀ := by
      have hcd : ContDiff ℝ 2 x := (isNormalBikeHam_contDiff h).1
      exact I.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀
        ((ContDiff.deriv' (n := 1) hcd).differentiable one_ne_zero t₀).hasDerivAt
    have hdR : HasDerivAt (fun s ↦ deriv xFlip (s + T / 2))
        (deriv (deriv xFlip) (t₀ + T / 2)) t₀ := by
      have hcd : ContDiff ℝ 2 xFlip := (isNormalBikeHam_contDiff hflip.1).1
      exact ((ContDiff.deriv' (n := 1) hcd).differentiable one_ne_zero
        (t₀ + T / 2)).hasDerivAt.comp_add_const t₀ (T / 2)
    rw [heq_dx] at hdL
    exact hdL.unique hdR
  have hv0 : I.linearIsometryEquiv (v t₀) = vFlip (t₀ + T / 2) := by
    dsimp only [xFlip, vFlip] at hddx_eq ⊢
    rw [hbt0.1, hbtFlip.1, map_smul] at hddx_eq
    exact smul_right_injective EuclideanR3 (by linarith : -(1 + a) ≠ 0) hddx_eq
  have hIv : ∀ t : ℝ, I.linearIsometryEquiv (v t) = vFlip (t + T / 2) := by
    have hI_ham := (isNormalBikeHam_affineIsometryEquiv I h).1
    have hT_ham := isNormalBikeHam_shift (T / 2) hflip.1
    have hx_eq : (fun t ↦ I (x t)) = fun t ↦ xFlip (t + T / 2) := funext hIx
    rw [hx_eq] at hI_ham
    have hbp1 := (isNormalBikeHam_implies_isBicyclePath hI_ham).1
    have hbp2 := (isNormalBikeHam_implies_isBicyclePath hT_ham).1
    have hinit : (⟨I.linearIsometryEquiv (v t₀), by
        rw [Metric.mem_sphere, dist_zero_right]
        exact ((isNormalBikeHam_iff.mp hI_ham).2.2.2.2 t₀).1⟩ : BikeSphere 3) =
        ⟨vFlip (t₀ + T / 2), by
          rw [Metric.mem_sphere, dist_zero_right]
          exact ((isNormalBikeHam_iff.mp hT_ham).2.2.2.2 t₀).1⟩ := Subtype.ext hv0
    intro t
    exact congrArg Subtype.val (isBicyclePath_frame_unique hbp1 hbp2 hinit t)
  have hIy : ∀ t : ℝ, I (x t - v t) = x (t + T / 2) - v (t + T / 2) := fun t ↦ by
    have hv := I.map_vadd (x t) (-v t)
    simp only [vadd_eq_add, map_neg] at hv
    rw [show x t - v t = -v t + x t by abel, hv, hIx t, hIv t]
    dsimp [xFlip, vFlip]; module
  -- Step 3: `I.trans I = M` (`main.tex:1297-1310`)
  have hI2_eq_M : I.trans I = M := by
    have hdet2 : (I.trans I).linearIsometryEquiv.toLinearMap.det = 1 := by
      have hlin : (I.trans I).linearIsometryEquiv.toLinearMap =
          I.linearIsometryEquiv.toLinearMap.comp I.linearIsometryEquiv.toLinearMap :=
        LinearMap.ext fun _ ↦ rfl
      rw [hlin, LinearMap.det_comp, hdetI, mul_one]
    refine affineIsometryEquiv_eq_of_eqOn_nonLinear hnl hdet2 hdet (fun t ↦ ?_)
    change I (I (x t)) = M (x t)
    rw [hIx t]
    have hflip_eq : xFlip (t + T / 2) = (x (t + T / 2) - v (t + T / 2)) - v (t + T / 2) := by
      dsimp [xFlip]; module
    rw [hflip_eq]
    have hv := I.map_vadd (x (t + T / 2) - v (t + T / 2)) (-v (t + T / 2))
    simp only [vadd_eq_add, map_neg] at hv
    rw [show x (t + T / 2) - v (t + T / 2) - v (t + T / 2) =
      -v (t + T / 2) + (x (t + T / 2) - v (t + T / 2)) by abel, hv, hIy (t + T / 2),
      hIv (t + T / 2), hMx t]
    dsimp [vFlip]
    rw [show t + T / 2 + T / 2 = t + T by ring]
    abel
  -- Step 4: `I` is a screw motion about the magnetic axis `x₁ + ℝ p₀`
  obtain ⟨he₃', xF_M, θM, δM, hδM_pos, hM_sc, hM_axis⟩ :=
    prop_screw ha hne h hspd hnp hf ha_eq hb_eq hdet hMx hMv
  have hIp0 : I.linearIsometryEquiv p₀ = p₀ := by
    have hI_ham := (isNormalBikeHam_affineIsometryEquiv I h).1
    have hT_ham := isNormalBikeHam_shift (T / 2) hflip.1
    have hx_eq : (fun t ↦ I (x t)) = fun t ↦ xFlip (t + T / 2) := funext hIx
    have hv_eq : (fun t ↦ I.linearIsometryEquiv (v t)) = fun t ↦ vFlip (t + T / 2) := funext hIv
    rw [hx_eq, hv_eq] at hI_ham
    have hnp_flip_sh : ¬ IsPlanarCurve (fun t ↦ xFlip (t + T / 2)) := by
      rw [isPlanarCurve_iff]
      rintro ⟨c, n, hn, hpl⟩
      apply hnp
      rw [isPlanarCurve_iff]
      refine ⟨I.symm c, I.linearIsometryEquiv.symm n, fun h0 ↦ hn (by
        have := congrArg I.linearIsometryEquiv h0
        simpa using this), fun t ↦ ?_⟩
      have h1 : I (x t) - c = I.linearIsometryEquiv (x t - I.symm c) := by
        have := I.map_vadd (I.symm c) (x t - I.symm c)
        simp only [vadd_eq_add, AffineIsometryEquiv.apply_symm_apply] at this
        rw [show x t - I.symm c + I.symm c = x t by abel] at this
        rw [this]; abel
      have h2 := hpl t
      rw [← hIx t, h1] at h2
      calc ⟪x t - I.symm c, I.linearIsometryEquiv.symm n⟫
          = ⟪I.linearIsometryEquiv (x t - I.symm c),
              I.linearIsometryEquiv (I.linearIsometryEquiv.symm n)⟫ :=
            (I.linearIsometryEquiv.inner_map_map _ _).symm
        _ = ⟪I.linearIsometryEquiv (x t - I.symm c), n⟫ := by
            rw [LinearIsometryEquiv.apply_symm_apply]
        _ = 0 := h2
    have hpeq := normalBikeHam_p_unique_of_not_planar hI_ham hT_ham hnp_flip_sh
    simpa [isNormalBikeHam_p_const h (T / 2)] using hpeq
  have hIe₃ : I.linearIsometryEquiv e₃ = e₃ := by dsimp [e₃]; rw [map_smul, hIp0]
  have hxFlip1_eq : (xFlip 0 - vFlip 0) +
      ‖p₀‖ ^ (-2 : ℤ) • cross3 (cross3 (deriv xFlip 0) (vFlip 0)) p₀ = x₁ := by
    have hsub : xFlip 0 - vFlip 0 = x 0 - v 0 := by dsimp [xFlip, vFlip]; module
    have hcr : cross3 (deriv xFlip 0) (vFlip 0) = cross3 (deriv x 0) (v 0) := by
      dsimp [vFlip]
      rw [hdxFlip0, cross3_add_left, cross3_neg_left, cross3_neg_right, neg_neg,
        cross3_smul_left, cross3_neg_right, cross3_self, neg_zero, smul_zero, add_zero]
    rw [hsub, hcr]
  have hmag := magnetic_frenet_and_radial_sq h hspd hf hp₀
  have hmagFlip := magnetic_frenet_and_radial_sq hflip.1 hspdFlip hfFlip hp₀
  let u_perp : ℝ → EuclideanR3 := fun t ↦ (x t - x₁) - ⟪x t - x₁, e₃⟫ • e₃
  let uFlip_perp : ℝ → EuclideanR3 := fun t ↦ (xFlip t - x₁) - ⟪xFlip t - x₁, e₃⟫ • e₃
  have hu_orth : ∀ t : ℝ, ⟪u_perp t, e₃⟫ = 0 := fun t ↦ by
    dsimp [u_perp]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₃, one_pow, mul_one,
      sub_self]
  have hu_norm_I : ∀ t : ℝ, ‖uFlip_perp (t + T / 2)‖ ^ 2 = ‖u_perp t‖ ^ 2 := fun t ↦ by
    have h1 : b ^ 2 + κ t ^ 2 = ‖u_perp t‖ ^ 2 * ‖p₀‖ ^ 2 + b ^ 2 / ‖p₀‖ ^ 2 := by
      have hm := hmag.2 t; dsimp only at hm; rw [← hb_eq] at hm; exact hm
    have h2 : b ^ 2 + κFlip (t + T / 2) ^ 2 =
        ‖uFlip_perp (t + T / 2)‖ ^ 2 * ‖p₀‖ ^ 2 + b ^ 2 / ‖p₀‖ ^ 2 := by
      have hm := hmagFlip.2 (t + T / 2)
      dsimp only at hm
      rw [hbFlip_eq, hxFlip1_eq] at hm
      exact hm
    rw [hκFlip_sq t] at h2
    nlinarith only [h1, h2, hP2_pos]
  obtain ⟨θI, hI_sc⟩ : ∃ θI : ℝ, I = screwMotion3 he₃ x₁ θI (δM / 2) := by
    by_cases hI1 : I.linearIsometryEquiv = 1
    · have hM_tr : M = screwMotion3 he₃ x₁ 0 δM := by
        have hM1 : M.linearIsometryEquiv = 1 := by
          rw [← hI2_eq_M]
          apply LinearIsometryEquiv.ext
          intro w; change I.linearIsometryEquiv (I.linearIsometryEquiv w) = w
          rw [hI1]; rfl
        have hrot0 : rotAxisLinearIsometryEquiv he₃' θM = 1 := by
          rwa [hM_sc, screwMotion3_linearIsometryEquiv] at hM1
        apply AffineIsometryEquiv.ext
        intro q
        rw [hM_sc, screwMotion3_apply, screwMotion3_apply, hrot0, rotAxisLinearIsometryEquiv_zero,
          LinearIsometryEquiv.coe_one, id_eq]
        dsimp [e₃, p₀]
        abel
      let c : EuclideanR3 := I (x 0) - x 0
      have hI_tr : ∀ q : EuclideanR3, I q = q + c := fun q ↦ by
        have h0 := I.map_vadd (x 0) (q - x 0)
        simp only [vadd_eq_add, hI1, LinearIsometryEquiv.coe_one, id_eq] at h0
        rw [show q - x 0 + x 0 = q by abel] at h0; rw [h0]; dsimp [c]; abel
      have h2c : (2 : ℝ) • c = δM • e₃ := by
        have h0 : I (I (x 0)) = M (x 0) := congrFun (congrArg DFunLike.coe hI2_eq_M) (x 0)
        rw [hI_tr, hI_tr, hM_tr, screwMotion3_apply, rotAxisLinearIsometryEquiv_zero,
          LinearIsometryEquiv.coe_one, id_eq] at h0
        rw [two_smul]
        have := congrArg (· - x 0) h0
        simpa [add_assoc] using this
      have hc_eq : c = (δM / 2) • e₃ := by
        have := congrArg ((2 : ℝ)⁻¹ • ·) h2c
        simpa [smul_smul, div_eq_inv_mul] using this
      refine ⟨0, ?_⟩
      apply AffineIsometryEquiv.ext
      intro q
      rw [hI_tr q, screwMotion3_apply, rotAxisLinearIsometryEquiv_zero,
        LinearIsometryEquiv.coe_one, id_eq, hc_eq]
      abel
    · obtain ⟨f, hf_n, xF, φ, d, _, _, hI_raw, _⟩ := exists_screwMotion3_of_det_eq_one hdetI
      have hrot_ne : rotAxisLinearIsometryEquiv hf_n φ ≠ 1 := by
        rwa [hI_raw, screwMotion3_linearIsometryEquiv] at hI1
      have he3_span : e₃ ∈ Submodule.span ℝ ({f} : Set EuclideanR3) := by
        rw [← rotAxisLinearIsometryEquiv_apply_eq_self_iff hf_n hrot_ne]
        rw [← screwMotion3_linearIsometryEquiv hf_n xF φ d, ← hI_raw]; exact hIe₃
      rw [Submodule.mem_span_singleton] at he3_span
      obtain ⟨s, hs⟩ := he3_span
      have hs_abs : s = 1 ∨ s = -1 := by
        have h1 : |s| = 1 := by
          have := congrArg (‖·‖) hs
          rw [norm_smul, Real.norm_eq_abs, hf_n, mul_one, he₃] at this; exact this
        exact abs_eq (by norm_num) |>.mp h1
      obtain ⟨θI, δI, hI_e3⟩ : ∃ θI δI : ℝ, I = screwMotion3 he₃ xF θI δI := by
        rcases hs_abs with rfl | rfl
        · have hfe : f = e₃ := by simpa using hs
          subst hfe; exact ⟨φ, d, hI_raw⟩
        · have hfe : f = -e₃ := neg_eq_iff_eq_neg.mp (by simpa using hs)
          subst hfe
          refine ⟨-φ, -d, ?_⟩
          rw [hI_raw]
          exact screwMotion3_neg_axis he₃ xF φ d
      have hδI_eq : δI = δM / 2 := by
        have hsq : screwMotion3 he₃ xF (2 * θI) (2 * δI) = M := by
          rw [← screwMotion3_sq, ← hI_e3, hI2_eq_M]
        have h0 := inner_screwMotion3_sub_self he₃ xF (2 * θI) (2 * δI) (x 0)
        rw [hsq, hM_sc, inner_screwMotion3_sub_self] at h0
        linarith only [h0]
      by_cases hM1 : M.linearIsometryEquiv = 1
      · have h2rot : rotAxisLinearIsometryEquiv he₃ (2 * θI) = 1 := by
          have h1 : (I.trans I).linearIsometryEquiv = 1 := by rw [hI2_eq_M, hM1]
          rw [hI_e3, screwMotion3_sq, screwMotion3_linearIsometryEquiv] at h1; exact h1
        have hrotI_ne : rotAxisLinearIsometryEquiv he₃ θI ≠ 1 := by
          rwa [hI_e3, screwMotion3_linearIsometryEquiv] at hI1
        have hcos_lt := cos_lt_one_of_rotAxisLinearIsometryEquiv_ne_one he₃ hrotI_ne
        have hcos2 : Real.cos (2 * θI) = 1 := by
          obtain ⟨w0, hw0_n, hw0_orth⟩ := exists_unit_orth he₃
          have h1 := congrArg (⟪·, w0⟫) (congrArg (fun L ↦ L w0) h2rot)
          rw [rotAxisLinearIsometryEquiv_apply_of_inner_eq_zero he₃ hw0_orth,
            LinearIsometryEquiv.coe_one, id_eq, inner_add_left, real_inner_smul_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hw0_n, one_pow, mul_one,
            inner_cross3_right_self, mul_zero, add_zero] at h1
          exact h1
        have hcos_neg1 : Real.cos θI = -1 := by
          nlinarith only [hcos2, hcos_lt, Real.cos_two_mul θI]
        have hsin0 : Real.sin θI = 0 := by
          nlinarith only [hcos_neg1, Real.sin_sq_add_cos_sq θI]
        let F : EuclideanR3 := (xF - x₁) - ⟪xF - x₁, e₃⟫ • e₃
        have hF_orth : ⟪F, e₃⟫ = 0 := by
          dsimp [F]
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₃, one_pow,
            mul_one, sub_self]
        let w : ℝ → EuclideanR3 := fun t ↦ u_perp t - F
        have hw_orth : ∀ t : ℝ, ⟪w t, e₃⟫ = 0 := fun t ↦ by
          dsimp [w]; rw [inner_sub_left, hu_orth t, hF_orth, sub_self]
        have huFlip_eq : ∀ t : ℝ, uFlip_perp (t + T / 2) = F - w t := fun t ↦ by
          have hIxt : xFlip (t + T / 2) - x₁ =
              (xF - x₁) + rotAxisLinearIsometryEquiv he₃ θI (x t - xF) + δI • e₃ := by
            rw [← hIx t, hI_e3, screwMotion3_apply]; abel
          have hdecomp : x t - xF = w t + (⟪x t - x₁, e₃⟫ - ⟪xF - x₁, e₃⟫) • e₃ := by
            dsimp [w, u_perp, F]; rw [sub_smul]; abel
          have hRw : rotAxisLinearIsometryEquiv he₃ θI (w t) = -w t := by
            rw [rotAxisLinearIsometryEquiv_apply_of_inner_eq_zero he₃
              (by rw [real_inner_comm]; exact hw_orth t), hcos_neg1, hsin0, zero_smul, add_zero,
              neg_one_smul]
          have hR_xt : rotAxisLinearIsometryEquiv he₃ θI (x t - xF) =
              -w t + (⟪x t - x₁, e₃⟫ - ⟪xF - x₁, e₃⟫) • e₃ := by
            rw [hdecomp, map_add, map_smul, rotAxisLinearIsometryEquiv_self, hRw]
          change (xFlip (t + T / 2) - x₁) - ⟪xFlip (t + T / 2) - x₁, e₃⟫ • e₃ = F - w t
          rw [hIxt, hR_xt]
          have hin : ⟪(xF - x₁) + (-w t + (⟪x t - x₁, e₃⟫ - ⟪xF - x₁, e₃⟫) • e₃) + δI • e₃, e₃⟫ =
              ⟪x t - x₁, e₃⟫ + δI := by
            simp only [inner_add_left, inner_neg_left, real_inner_smul_left,
              real_inner_self_eq_norm_sq, he₃, one_pow, mul_one, hw_orth t]
            ring
          rw [hin]; dsimp [F]; module
        have hF0 : F = 0 := by
          by_contra hFne
          apply hnp
          rw [isPlanarCurve_iff]
          refine ⟨x₁ + F, F, hFne, fun t ↦ ?_⟩
          have hFw : ⟪F, w t⟫ = 0 := by
            have h1 := hu_norm_I t
            rw [huFlip_eq t, show u_perp t = F + w t by dsimp [w]; abel,
              norm_sub_sq_real, norm_add_sq_real] at h1
            linarith only [h1]
          have h1 : x t - (x₁ + F) = w t + ⟪x t - x₁, e₃⟫ • e₃ := by dsimp [w, u_perp]; abel
          have hFe3 : ⟪e₃, F⟫ = 0 := by rw [real_inner_comm]; exact hF_orth
          have hwF : ⟪w t, F⟫ = 0 := by rw [real_inner_comm]; exact hFw
          rw [h1, inner_add_left, real_inner_smul_left, hFe3, mul_zero, add_zero, hwF]
        refine ⟨θI, ?_⟩
        have hxF_eq : xF = x₁ + ⟪xF - x₁, e₃⟫ • e₃ := by
          have := sub_eq_zero.mp hF0; rw [← this]; abel
        apply AffineIsometryEquiv.ext
        intro q
        rw [hI_e3, hδI_eq, screwMotion3_apply, screwMotion3_apply, hxF_eq]
        rw [show q - (x₁ + ⟪xF - x₁, e₃⟫ • e₃) = (q - x₁) - ⟪xF - x₁, e₃⟫ • e₃ by abel,
          map_sub, map_smul, rotAxisLinearIsometryEquiv_self]
        module
      · have hM_x1 := hM_axis hM1
        have hsq : screwMotion3 he₃ xF (2 * θI) (2 * δI) = screwMotion3 he₃ x₁ θM δM := by
          rw [← screwMotion3_sq, ← hI_e3, hI2_eq_M, hM_x1]
        have hrotM_ne : rotAxisLinearIsometryEquiv he₃ (2 * θI) ≠ 1 := by
          rw [← screwMotion3_linearIsometryEquiv he₃ xF (2 * θI) (2 * δI),
            ← screwMotion3_sq, ← hI_e3, hI2_eq_M]
          exact hM1
        have hax := (screwMotion3_axis_eq_of_eq he₃ he₃ hsq hrotM_ne).2.2
        have hxF_mem : xF ∈ Set.range (fun t : ℝ ↦ x₁ + t • e₃) := by
          rw [← hax]; exact ⟨0, by simp⟩
        obtain ⟨s, hs⟩ := hxF_mem
        refine ⟨θI, ?_⟩
        have hxF_eq : xF = x₁ + s • e₃ := hs.symm
        apply AffineIsometryEquiv.ext
        intro q
        rw [hI_e3, hδI_eq, screwMotion3_apply, screwMotion3_apply, hxF_eq]
        rw [show q - (x₁ + s • e₃) = (q - x₁) - s • e₃ by abel,
          map_sub, map_smul, rotAxisLinearIsometryEquiv_self]
        module
  have hM_from_I : M = screwMotion3 he₃ x₁ (2 * θI) δM := by
    rw [← hI2_eq_M, hI_sc, screwMotion3_sq, show 2 * (δM / 2) = δM by ring]
  exact ⟨he₃, I, θI, δM, hdetI, hδM_pos, hI_sc, hM_from_I, hIx, hIy, hI2_eq_M⟩

/-- **Half-angle dichotomy (`main.tex:1316`)**: if two screw motions about the same axis satisfy
`I² = M` with rotation angles `θI` and `θM`, then `θI ≡ θM / 2` or `θI ≡ θM / 2 + π` modulo `2π`
(equivalently, `∃ k : ℤ, θI = θM / 2 + k * π`). -/
theorem rotAngle_half_or_half_add_pi {u x₁ : EuclideanR3} (hu : ‖u‖ = 1)
    {θI θM δ : ℝ}
    (hsq : (screwMotion3 hu x₁ θI (δ / 2)).trans (screwMotion3 hu x₁ θI (δ / 2)) =
      screwMotion3 hu x₁ θM δ) :
    ∃ k : ℤ, θI = θM / 2 + k * Real.pi := by
  have hlin : rotAxisLinearIsometryEquiv hu (2 * θI) = rotAxisLinearIsometryEquiv hu θM := by
    have h1 := congrArg AffineIsometryEquiv.linearIsometryEquiv hsq
    rw [screwMotion3_sq, screwMotion3_linearIsometryEquiv,
      screwMotion3_linearIsometryEquiv] at h1
    exact h1
  obtain ⟨w, hw_n, hw_orth⟩ := exists_unit_orth hu
  have heq_w : rotAxisLinearIsometryEquiv hu (2 * θI) w = rotAxisLinearIsometryEquiv hu θM w :=
    congrArg (fun L ↦ L w) hlin
  rw [rotAxisLinearIsometryEquiv_apply_of_inner_eq_zero hu hw_orth,
    rotAxisLinearIsometryEquiv_apply_of_inner_eq_zero hu hw_orth] at heq_w
  have hcos : Real.cos (2 * θI) = Real.cos θM := by
    have h1 := congrArg (⟪·, w⟫) heq_w
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw_n, one_pow,
      mul_one, inner_cross3_right_self, mul_zero, add_zero] at h1
    exact h1
  have hsin : Real.sin (2 * θI) = Real.sin θM := by
    have h1 := congrArg (⟪·, cross3 u w⟫) heq_w
    have hcn : ‖cross3 u w‖ = 1 := by
      rw [norm_cross3_of_inner_eq_zero hw_orth, hu, hw_n, mul_one]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hcn, one_pow,
      mul_one, inner_cross3_self, mul_zero, zero_add] at h1
    exact h1
  have hsub_cos : Real.cos (2 * θI - θM) = 1 := by
    rw [Real.cos_sub, hcos, hsin]; linarith [Real.sin_sq_add_cos_sq θM]
  rw [Real.cos_eq_one_iff] at hsub_cos
  obtain ⟨k, hk⟩ := hsub_cos
  exact ⟨k, by linarith⟩

/-- **Conjecture `conj:rot` (`main.tex:1319-1322`)**: for every non-planar unit-speed bicycling
geodesic `(x, v)` with `a > 0` and `(a, b) ≠ (1, 0)`, if the monodromy `M` has canonical rotation
angle `θM ∈ [0, 2π)` (from `prop:screw`) and the bicycle-correspondence screw motion `I` (from
`prop:bc`) satisfies `I = screwMotion3 he₃ x₁ θI (δM / 2)`, then `θI ≡ θM / 2 + π (mod 2π)`. -/
def conj_rot_statement : Prop :=
  ∀ {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {a b : ℝ},
    0 < a → (a ≠ 1 ∨ b ≠ 0) →
    IsNormalBikeHam x v p r → (∀ t : ℝ, ‖deriv x t‖ = 1) →
    ¬ IsPlanarCurve x → IsSignedFrenetFrame x (deriv x) N B κ τ →
    a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2 →
    b = tripleProduct3 (p 0) (v 0) (deriv x 0) →
    ∀ {M I : EuclideanR3 ≃ᵃⁱ[ℝ] EuclideanR3} (he₃ : ‖‖p 0‖⁻¹ • p 0‖ = 1) {θM θI δM : ℝ},
      let T := 2 * legendreK (monodromyModulus a b) / monodromyOmega a b
      let x₁ := (x 0 - v 0) + ‖p 0‖ ^ (-2 : ℤ) • cross3 (cross3 (deriv x 0) (v 0)) (p 0)
      let xFlip : ℝ → EuclideanR3 := fun t ↦ x t - (2 : ℝ) • v t
      0 ≤ θM → θM < 2 * Real.pi → 0 < δM →
      M = screwMotion3 he₃ x₁ θM δM →
      I = screwMotion3 he₃ x₁ θI (δM / 2) →
      (∀ t : ℝ, M (x t) = x (t + T)) →
      (∀ t : ℝ, I (x t) = xFlip (t + T / 2)) →
      ∃ k : ℤ, θI = θM / 2 + Real.pi + k * (2 * Real.pi)

/-- Definitional unfolding of `conj_rot_statement`. -/
lemma conj_rot_statement_def :
    conj_rot_statement ↔
      ∀ {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {a b : ℝ},
        0 < a → (a ≠ 1 ∨ b ≠ 0) →
        IsNormalBikeHam x v p r → (∀ t : ℝ, ‖deriv x t‖ = 1) →
        ¬ IsPlanarCurve x → IsSignedFrenetFrame x (deriv x) N B κ τ →
        a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2 →
        b = tripleProduct3 (p 0) (v 0) (deriv x 0) →
        ∀ {M I : EuclideanR3 ≃ᵃⁱ[ℝ] EuclideanR3} (he₃ : ‖‖p 0‖⁻¹ • p 0‖ = 1) {θM θI δM : ℝ},
          let T := 2 * legendreK (monodromyModulus a b) / monodromyOmega a b
          let x₁ := (x 0 - v 0) + ‖p 0‖ ^ (-2 : ℤ) • cross3 (cross3 (deriv x 0) (v 0)) (p 0)
          let xFlip : ℝ → EuclideanR3 := fun t ↦ x t - (2 : ℝ) • v t
          0 ≤ θM → θM < 2 * Real.pi → 0 < δM →
          M = screwMotion3 he₃ x₁ θM δM →
          I = screwMotion3 he₃ x₁ θI (δM / 2) →
          (∀ t : ℝ, M (x t) = x (t + T)) →
          (∀ t : ℝ, I (x t) = xFlip (t + T / 2)) →
          ∃ k : ℤ, θI = θM / 2 + Real.pi + k * (2 * Real.pi) :=
  Iff.rfl

end

end Papers.arxiv_2208_11242
