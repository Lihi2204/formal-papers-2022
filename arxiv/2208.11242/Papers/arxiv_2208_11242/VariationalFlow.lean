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


public import Papers.arxiv_2208_11242.SingularCurves

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.Gronwall

/-!
# Linearized Bicycle Flow and Implicit-Function Variations

Linearized forward/adjoint flow operators via Dyson series and implicit-function construction of
fixed-endpoint bicycle path variations for the variational normal/singular dichotomy of
`arXiv:2208.11242`.
-/

namespace Papers.arxiv_2208_11242

open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace Topology

public section

/-! ### 3. Direct Variational Dichotomy (`main.tex:337-342, 685`) -/

/-- Du Bois–Reymond lemma on `Icc a b` for `C¹` curves tested against `C²` variations. -/
lemma du_bois_reymond_of_contDiff_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc a b))
    (horth : ∀ η : ℝ → E, ContDiffOn ℝ 2 η (Icc a b) → η a = 0 → η b = 0 →
      ∫ t in a..b, ⟪f t, derivWithin η (Icc a b) t⟫ = 0) :
    ∀ t ∈ Icc a b, f t = (b - a)⁻¹ • ∫ s in a..b, f s := by
  let avg : E := (b - a)⁻¹ • ∫ s in a..b, f s
  let g : ℝ → E := fun t ↦ f t - avg
  let gExt : ℝ → E := fun t ↦ g (Set.projIcc a b hab.le t : ℝ)
  have hg_diff : ContDiffOn ℝ 1 g (Icc a b) := hf.sub contDiffOn_const
  have hg_cont : Continuous gExt := hg_diff.continuousOn.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (Set.projIcc a b hab.le t).2
  let η₀ : ℝ → E := fun t ↦ ∫ s in a..t, gExt s
  have hη₀_deriv : ∀ t : ℝ, HasDerivAt η₀ (gExt t) t := fun t ↦
    (hg_cont.integral_hasStrictDerivAt a t).hasDerivAt
  have hη₀_c2 : ContDiffOn ℝ 2 η₀ (Icc a b) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    refine ⟨fun t _ ↦ (hη₀_deriv t).differentiableAt.differentiableWithinAt, by simp,
      hg_diff.congr fun t ht ↦ ?_⟩
    rw [(hη₀_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)]
    simp [gExt, Set.projIcc_of_mem hab.le ht]
  have hg_int_val : ∫ s in a..b, g s = 0 := by
    rw [intervalIntegral.integral_sub (hf.continuousOn.intervalIntegrable_of_Icc hab.le)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_smul,
      mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne'), one_smul, sub_self]
  have hη₀b : η₀ b = 0 := by
    have hc : EqOn gExt g (Icc a b) := fun s hs ↦ by simp [gExt, Set.projIcc_of_mem hab.le hs]
    rw [show η₀ b = ∫ s in a..b, gExt s from rfl,
      intervalIntegral.integral_congr (by rw [Set.uIcc_of_le hab.le]; exact hc), hg_int_val]
  have hzero_int : ∫ t in a..b, ‖g t‖ ^ 2 = 0 := by
    have htest := horth η₀ hη₀_c2 intervalIntegral.integral_same hη₀b
    have hderiv_eq : EqOn (fun t ↦ ⟪f t, derivWithin η₀ (Icc a b) t⟫)
        (fun t ↦ ‖g t‖ ^ 2 + ⟪avg, g t⟫) (Icc a b) := fun t ht ↦ by
      dsimp only
      rw [(hη₀_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht),
        show gExt t = g t by simp [gExt, Set.projIcc_of_mem hab.le ht],
        show f t = g t + avg from (sub_add_cancel (f t) avg).symm, inner_add_left,
        real_inner_self_eq_norm_sq]
    rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le hab.le]; exact hderiv_eq)] at htest
    have hgi : IntervalIntegrable g volume a b :=
      hg_diff.continuousOn.intervalIntegrable_of_Icc hab.le
    have hcomm : ∫ x in a..b, ⟪avg, g x⟫ = ⟪avg, ∫ x in a..b, g x⟫ := by
      simpa only [innerSL_apply_apply] using (innerSL ℝ avg).intervalIntegral_comp_comm hgi
    have hg2 : IntervalIntegrable (fun t ↦ ‖g t‖ ^ 2) volume a b :=
      (hg_diff.continuousOn.norm.pow 2 :
        ContinuousOn (fun t ↦ ‖g t‖ ^ 2) (Icc a b)).intervalIntegrable_of_Icc hab.le
    have havg_g : IntervalIntegrable (fun t ↦ ⟪avg, g t⟫) volume a b :=
      (continuousOn_const.inner hg_diff.continuousOn).intervalIntegrable_of_Icc hab.le
    rw [intervalIntegral.integral_add hg2 havg_g, hcomm, hg_int_val, inner_zero_right,
      add_zero] at htest
    exact htest
  intro t ht; by_contra hne
  linarith [intervalIntegral.integral_pos hab (f := fun s ↦ ‖g s‖ ^ 2)
    ((hg_diff.continuousOn.norm).pow 2) (fun _ _ ↦ sq_nonneg _)
    ⟨t, ht, pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2⟩]

/-- Forward linearized no-skid operator along `(x', v)`. -/
noncomputable def linFwdOp {n : ℕ} (x'Ext vExt : ℝ → BikeSpace n) (t : ℝ) :
    BikeSpace n →L[ℝ] BikeSpace n :=
  -((innerSL ℝ (x'Ext t)).smulRight (vExt t) +
    ⟪x'Ext t, vExt t⟫ • ContinuousLinearMap.id ℝ (BikeSpace n))

/-- Evaluation formula for `linFwdOp`. -/
lemma linFwdOp_apply {n : ℕ} (x'Ext vExt : ℝ → BikeSpace n) (t : ℝ) (w : BikeSpace n) :
    linFwdOp x'Ext vExt t w = -⟪x'Ext t, w⟫ • vExt t - ⟪x'Ext t, vExt t⟫ • w := by
  simp only [linFwdOp, neg_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_apply, ContinuousLinearMap.id_apply, neg_add, neg_smul]; abel

/-- Adjoint linearized no-skid operator along `(x', v)`. -/
noncomputable def linAdjOp {n : ℕ} (x'Ext vExt : ℝ → BikeSpace n) (t : ℝ) :
    BikeSpace n →L[ℝ] BikeSpace n :=
  ⟪x'Ext t, vExt t⟫ • ContinuousLinearMap.id ℝ (BikeSpace n) -
    (innerSL ℝ (x'Ext t)).smulRight (vExt t)

/-- Evaluation formula for `linAdjOp`. -/
lemma linAdjOp_apply {n : ℕ} (x'Ext vExt : ℝ → BikeSpace n) (t : ℝ) (r : BikeSpace n) :
    linAdjOp x'Ext vExt t r = ⟪x'Ext t, vExt t⟫ • r - ⟪r, x'Ext t⟫ • vExt t := by
  simp [linAdjOp, real_inner_comm (x'Ext t) r]

private lemma continuous_smulRight_innerSL {n : ℕ} {f g : ℝ → BikeSpace n}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t ↦ (innerSL ℝ (f t)).smulRight (g t)) :=
  (ContinuousLinearMap.smulRightL ℝ (BikeSpace n) (BikeSpace n)).continuous₂.comp
    ((((innerSL ℝ : BikeSpace n →L[ℝ] (BikeSpace n →L[ℝ] ℝ)).contDiff (n := ∞)).continuous.comp
      hf).prodMk hg)

/-- Continuity of `linFwdOp`. -/
lemma continuous_linFwdOp {n : ℕ} {x'Ext vExt : ℝ → BikeSpace n}
    (hx' : Continuous x'Ext) (hv : Continuous vExt) : Continuous (linFwdOp x'Ext vExt) := by
  have hi : Continuous (fun t ↦ ⟪x'Ext t, vExt t⟫) := hx'.inner hv
  exact ((continuous_smulRight_innerSL hx' hv).add (hi.smul continuous_const)).neg

/-- Continuity of `linAdjOp`. -/
lemma continuous_linAdjOp {n : ℕ} {x'Ext vExt : ℝ → BikeSpace n}
    (hx' : Continuous x'Ext) (hv : Continuous vExt) : Continuous (linAdjOp x'Ext vExt) := by
  have hi : Continuous (fun t ↦ ⟪x'Ext t, vExt t⟫) := hx'.inner hv
  exact (hi.smul continuous_const).sub (continuous_smulRight_innerSL hx' hv)

/-- Constant extension of a function from `Icc a b` to `ℝ` via `Set.projIcc`. -/
noncomputable def extIcc {E : Type*} {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) : ℝ → E :=
  fun u ↦ f (Set.projIcc a b hab u : ℝ)

/-- Evaluation formula for `extIcc`. -/
lemma extIcc_apply {E : Type*} {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) (u : ℝ) :
    extIcc hab f u = f (Set.projIcc a b hab u : ℝ) := by rfl

/-- Continuity of `extIcc`. -/
lemma continuous_extIcc {E : Type*} [TopologicalSpace E] {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) : Continuous (extIcc hab f) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun u ↦ (Set.projIcc a b hab u).2

/-- Value of `extIcc` on `Icc a b`. -/
lemma extIcc_of_mem {E : Type*} {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc a b)
    (f : ℝ → E) : extIcc hab f t = f t := by simp [extIcc, Set.projIcc_of_mem hab ht]

/-- Duhamel solution `w` of `w' = M t (w t) + f t` with `w a = 0`. -/
noncomputable def shiftFwdSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℝ → E →L[ℝ] E) (a : ℝ) (f : ℝ → E) : ℝ → E :=
  fun t ↦ TauCeti.dysonSeriesLeft (fun s ↦ M (a + s)) (t - a)
    (∫ s in (0 : ℝ)..(t - a), TauCeti.dysonSeries (-(fun u ↦ M (a + u))) s (f (a + s)))

private lemma shiftFwdSol_at_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℝ → E →L[ℝ] E) (a : ℝ) (f : ℝ → E) : shiftFwdSol M a f a = 0 := by
  simp [shiftFwdSol]

private lemma hasDerivAt_shiftFwdSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M : ℝ → E →L[ℝ] E} (hM : Continuous M) (a : ℝ)
    {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (shiftFwdSol M a f) (M t (shiftFwdSol M a f t) + f t) t := by
  let Ms : ℝ → E →L[ℝ] E := fun s ↦ M (a + s); let fs : ℝ → E := fun s ↦ f (a + s)
  have hMs : Continuous Ms := hM.comp (continuous_const.add continuous_id)
  have hfs : Continuous fs := hf.comp (continuous_const.add continuous_id)
  have hc := (TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hMs hfs 0 (t - a)).scomp t
    ((hasDerivAt_id t).sub_const a)
  simp only [zero_add, one_smul, Ms, fs, add_sub_cancel] at hc; exact hc

/-- Uniqueness of solutions to the forward linear ODE on `Icc a b`. -/
lemma shiftFwdSol_eq_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b) {M : ℝ → E →L[ℝ] E}
    (hM : Continuous M) {f w : ℝ → E} (hf : Continuous f) (hw0 : w a = 0)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (M t (w t) + f t) (Icc a b) t) :
    ∀ t ∈ Icc a b, w t = shiftFwdSol M a f t := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hM.norm.continuousOn
  have hdiff : ∀ t ∈ Icc a b, HasDerivWithinAt (fun u ↦ w u - shiftFwdSol M a f u)
      (M t (w t - shiftFwdSol M a f t)) (Icc a b) t := fun t ht ↦
    ((hw t ht).sub ((hasDerivAt_shiftFwdSol hM a hf t).hasDerivWithinAt)).congr_deriv
      (by rw [map_sub]; abel)
  exact fun t ht ↦ sub_eq_zero.mp (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    (K := K) hdiff (fun s hs ↦ (ContinuousLinearMap.le_opNorm (M s) _).trans
      (mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hK s hs) (norm_nonneg _)))
    (left_mem_Icc.2 hab.le) (by simp [hw0, shiftFwdSol_at_left]) t ht)

/-- Additivity of `shiftFwdSol` in the forcing term. -/
lemma shiftFwdSol_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a < b) {M : ℝ → E →L[ℝ] E} (hM : Continuous M)
    {f₁ f₂ : ℝ → E} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    ∀ t ∈ Icc a b,
      shiftFwdSol M a (fun s ↦ f₁ s + f₂ s) t = shiftFwdSol M a f₁ t + shiftFwdSol M a f₂ t :=
  fun t ht ↦ (shiftFwdSol_eq_of_hasDerivWithinAt hab hM (hf₁.add hf₂)
    (f := fun s ↦ f₁ s + f₂ s) (w := fun s ↦ shiftFwdSol M a f₁ s + shiftFwdSol M a f₂ s)
    (by simp [shiftFwdSol_at_left]) (fun s _ ↦ (((hasDerivAt_shiftFwdSol hM a hf₁ s).add
      (hasDerivAt_shiftFwdSol hM a hf₂ s)).hasDerivWithinAt).congr_deriv
      (by rw [map_add]; abel)) t ht).symm

/-- Scalar homogeneity of `shiftFwdSol` in the forcing term. -/
lemma shiftFwdSol_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a < b) {M : ℝ → E →L[ℝ] E} (hM : Continuous M)
    (c : ℝ) {f : ℝ → E} (hf : Continuous f) :
    ∀ t ∈ Icc a b, shiftFwdSol M a (fun s ↦ c • f s) t = c • shiftFwdSol M a f t :=
  fun t ht ↦ (shiftFwdSol_eq_of_hasDerivWithinAt hab hM (hf.const_smul c)
    (f := fun s ↦ c • f s) (w := fun s ↦ c • shiftFwdSol M a f s)
    (by simp [shiftFwdSol_at_left]) (fun s _ ↦ (((hasDerivAt_shiftFwdSol hM a hf s).const_smul c
      ).hasDerivWithinAt).congr_deriv (by rw [map_smul, smul_add])) t ht).symm

/-- Backward solution `r` of `r' = M_adj t (r t)` with `r b = r_b`. -/
noncomputable def shiftAdjSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M_adj : ℝ → E →L[ℝ] E) (b : ℝ) (r_b : E) : ℝ → E :=
  fun t ↦ TauCeti.dysonSeriesLeft (fun s ↦ M_adj (b + s)) (t - b) r_b

private lemma shiftAdjSol_at_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M_adj : ℝ → E →L[ℝ] E) (b : ℝ) (r_b : E) : shiftAdjSol M_adj b r_b b = r_b := by
  simp [shiftAdjSol]

/-- Derivative of `shiftAdjSol`. -/
lemma hasDerivAt_shiftAdjSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M_adj : ℝ → E →L[ℝ] E}
    (hM : Continuous M_adj) (b : ℝ) (r_b : E) (t : ℝ) :
    HasDerivAt (shiftAdjSol M_adj b r_b) (M_adj t (shiftAdjSol M_adj b r_b t)) t := by
  let Ms : ℝ → E →L[ℝ] E := fun s ↦ M_adj (b + s)
  have hMs : Continuous Ms := hM.comp (continuous_const.add continuous_id)
  have hc := (TauCeti.hasDerivAt_dysonSeriesLeft_apply hMs r_b (t - b)).scomp t
    ((hasDerivAt_id t).sub_const b)
  simp only [one_smul, Ms, add_sub_cancel] at hc; exact hc

private lemma bikePath_extIcc_continuous {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n} (hb : IsBicyclePathOn x v (Icc a b)) :
    Continuous (extIcc hab.le (derivWithin x (Icc a b))) ∧
      Continuous (extIcc hab.le (fun u ↦ (v u : BikeSpace n))) :=
  let ⟨hx_cd, hv_cd, _⟩ := isBicyclePathOn_iff.mp hb
  ⟨continuous_extIcc hab.le (hx_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (le_refl 1)),
    continuous_extIcc hab.le hv_cd.continuousOn⟩

/-- Orthogonality preservation `⟪w t, v t⟫ = 0` for `shiftFwdSol`. -/
lemma shiftFwdSol_inner_eq_zero {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n} (hb : IsBicyclePathOn x v (Icc a b))
    {f : ℝ → BikeSpace n} (hf : Continuous f) (hf_orth : ∀ t ∈ Icc a b, ⟪f t, (v t : _)⟫ = 0) :
    ∀ t ∈ Icc a b, ⟪shiftFwdSol (linFwdOp (extIcc hab.le (derivWithin x (Icc a b)))
      (extIcc hab.le (fun u ↦ (v u : BikeSpace n)))) a f t, (v t : BikeSpace n)⟫ = 0 := by
  obtain ⟨hx'c0, hvc0⟩ := bikePath_extIcc_continuous hab hb
  obtain ⟨_, hv_cd, hb_eq⟩ := isBicyclePathOn_iff.mp hb
  let x'Ext := extIcc hab.le (derivWithin x (Icc a b))
  let vExt := extIcc hab.le (fun u ↦ (v u : BikeSpace n))
  have hx'c : Continuous x'Ext := hx'c0
  have hvc : Continuous vExt := hvc0
  let w := shiftFwdSol (linFwdOp x'Ext vExt) a f
  have hbound : ContinuousOn (fun t ↦ 2 * ⟪x'Ext t, vExt t⟫) (Icc a b) :=
    (continuous_const.mul (hx'c.inner hvc)).continuousOn
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hbound
  have hder : ∀ t ∈ Icc a b, HasDerivWithinAt (fun u ↦ ⟪w u, (v u : BikeSpace n)⟫)
      (-2 * ⟪x'Ext t, vExt t⟫ * ⟪w t, (v t : BikeSpace n)⟫) (Icc a b) t := fun t ht ↦ by
    have hw := (hasDerivAt_shiftFwdSol (continuous_linFwdOp hx'c hvc) a hf t).hasDerivWithinAt
      (s := Icc a b)
    have hvt : vExt t = (v t : BikeSpace n) := extIcc_of_mem hab.le ht _
    have hx't : x'Ext t = derivWithin x (Icc a b) t := extIcc_of_mem hab.le ht _
    have hv1 : HasDerivWithinAt (fun u ↦ (v u : BikeSpace n))
        (x'Ext t - ⟪x'Ext t, vExt t⟫ • vExt t) (Icc a b) t := by
      have hdv := (hv_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      rwa [hx't, hvt, ← hb_eq t ht]
    refine (hw.inner ℝ hv1).congr_deriv ?_
    rw [linFwdOp_apply, hvt, inner_add_left, inner_sub_left, real_inner_smul_left,
      inner_bikeSphere_self, mul_one, hf_orth t ht, add_zero, inner_sub_right,
      real_inner_smul_right, real_inner_comm (w t) (x'Ext t), real_inner_smul_left]; ring
  refine TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (K := K) hder (fun t ht ↦ ?_)
    (left_mem_Icc.2 hab.le) (by simp [shiftFwdSol_at_left])
  have hKt : 2 * |⟪x'Ext t, vExt t⟫| ≤ K := by simpa [Real.norm_eq_abs, abs_mul] using hK t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
  exact mul_le_mul_of_nonneg_right hKt (abs_nonneg _)

/-- Orthogonality preservation `⟪r t, v t⟫ = 0` for `shiftAdjSol`. -/
lemma shiftAdjSol_inner_eq_zero {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n} (hb : IsBicyclePathOn x v (Icc a b))
    {r_b : BikeSpace n} (hr_orth : ⟪r_b, (v b : BikeSpace n)⟫ = 0) :
    ∀ t ∈ Icc a b, ⟪shiftAdjSol (linAdjOp (extIcc hab.le (derivWithin x (Icc a b)))
      (extIcc hab.le (fun u ↦ (v u : BikeSpace n)))) b r_b t, (v t : BikeSpace n)⟫ = 0 := by
  obtain ⟨hx'c0, hvc0⟩ := bikePath_extIcc_continuous hab hb
  obtain ⟨_, hv_cd, hb_eq⟩ := isBicyclePathOn_iff.mp hb
  let x'Ext := extIcc hab.le (derivWithin x (Icc a b))
  let vExt := extIcc hab.le (fun u ↦ (v u : BikeSpace n))
  have hx'c : Continuous x'Ext := hx'c0
  have hvc : Continuous vExt := hvc0
  let r := shiftAdjSol (linAdjOp x'Ext vExt) b r_b
  let φ : ℝ → ℝ := fun t ↦ ⟪r t, (v t : BikeSpace n)⟫
  have hder : ∀ t ∈ Icc a b, HasDerivWithinAt φ 0 (Icc a b) t := fun t ht ↦ by
    have hr := (hasDerivAt_shiftAdjSol (continuous_linAdjOp hx'c hvc) b r_b t).hasDerivWithinAt
      (s := Icc a b)
    have hvt : vExt t = (v t : BikeSpace n) := extIcc_of_mem hab.le ht _
    have hx't : x'Ext t = derivWithin x (Icc a b) t := extIcc_of_mem hab.le ht _
    have hv1 : HasDerivWithinAt (fun u ↦ (v u : BikeSpace n))
        (x'Ext t - ⟪x'Ext t, vExt t⟫ • vExt t) (Icc a b) t := by
      have hdv := (hv_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      rwa [hx't, hvt, ← hb_eq t ht]
    refine (hr.inner ℝ hv1).congr_deriv ?_
    rw [linAdjOp_apply, hvt, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_bikeSphere_self, mul_one, inner_sub_right, real_inner_smul_right]; ring
  intro t ht
  have hconst := (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hder s hs).differentiableWithinAt) (fun s hs ↦ by
      rw [(hder s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab s hs)]; simp)
    ht (right_mem_Icc.2 hab.le)
  rw [show ⟪r t, (v t : BikeSpace n)⟫ = φ t from rfl, hconst]
  simpa [φ, r, shiftAdjSol_at_right] using hr_orth

/-- Pairing duality between `shiftFwdSol` and `shiftAdjSol`. -/
lemma shiftAdjSol_duality {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n} (hb : IsBicyclePathOn x v (Icc a b))
    {r_b : BikeSpace n} (hr_orth : ⟪r_b, (v b : BikeSpace n)⟫ = 0)
    {f : ℝ → BikeSpace n} (hf : Continuous f) (hf_orth : ∀ t ∈ Icc a b, ⟪f t, (v t : _)⟫ = 0) :
    ⟪r_b, shiftFwdSol (linFwdOp (extIcc hab.le (derivWithin x (Icc a b)))
      (extIcc hab.le (fun u ↦ (v u : BikeSpace n)))) a f b⟫ =
      ∫ t in a..b, ⟪shiftAdjSol (linAdjOp (extIcc hab.le (derivWithin x (Icc a b)))
        (extIcc hab.le (fun u ↦ (v u : BikeSpace n)))) b r_b t, f t⟫ := by
  obtain ⟨hx'c0, hvc0⟩ := bikePath_extIcc_continuous hab hb
  let x'Ext := extIcc hab.le (derivWithin x (Icc a b))
  let vExt := extIcc hab.le (fun u ↦ (v u : BikeSpace n))
  have hx'c : Continuous x'Ext := hx'c0
  have hvc : Continuous vExt := hvc0
  let w := shiftFwdSol (linFwdOp x'Ext vExt) a f
  let r := shiftAdjSol (linAdjOp x'Ext vExt) b r_b
  have hM := continuous_linFwdOp hx'c hvc; have hMadj := continuous_linAdjOp hx'c hvc
  have hder : ∀ t ∈ Icc a b, HasDerivWithinAt (fun u ↦ ⟪r u, w u⟫) ⟪r t, f t⟫ (Icc a b) t := by
    intro t ht
    have hr := (hasDerivAt_shiftAdjSol hMadj b r_b t).hasDerivWithinAt (s := Icc a b)
    have hw := (hasDerivAt_shiftFwdSol hM a hf t).hasDerivWithinAt (s := Icc a b)
    have hvt : vExt t = (v t : BikeSpace n) := extIcc_of_mem hab.le ht _
    have hwt : ⟪(v t : BikeSpace n), w t⟫ = 0 := by
      rw [real_inner_comm]; exact shiftFwdSol_inner_eq_zero hab hb hf hf_orth t ht
    have hrt : ⟪r t, (v t : BikeSpace n)⟫ = 0 := shiftAdjSol_inner_eq_zero hab hb hr_orth t ht
    refine (hr.inner ℝ hw).congr_deriv ?_
    rw [linAdjOp_apply, linFwdOp_apply, hvt, inner_add_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left]
    simp only [w, r] at hwt hrt ⊢; rw [hrt, hwt]; ring
  have hrc : Continuous r := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_shiftAdjSol hMadj b r_b t).continuousAt
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_shiftFwdSol hM a hf t).continuousAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (hrc.inner hwc).continuousOn
    (fun t ht ↦ (hder t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    ((hrc.inner hf).intervalIntegrable a b)
  rw [hftc, show r b = r_b from shiftAdjSol_at_right _ b r_b,
    show w a = 0 from shiftFwdSol_at_left _ a f, inner_zero_right, sub_zero]

private noncomputable def cInner {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] : C(K, E) →L[ℝ] C(K, E) →L[ℝ] C(K, ℝ) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun f g ↦ ⟨fun t ↦ ⟪f t, g t⟫, f.continuous.inner g.continuous⟩)
    (fun _ _ _ ↦ by ext t; exact inner_add_left _ _ _)
    (fun _ _ _ ↦ by ext t; exact real_inner_smul_left _ _ _)
    (fun _ _ _ ↦ by ext t; exact inner_add_right _ _ _)
    (fun _ _ _ ↦ by ext t; exact real_inner_smul_right _ _ _)) 1 fun f g ↦ by
    rw [one_mul, ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg f) (norm_nonneg g))]
    exact fun t ↦ (abs_real_inner_le_norm (f t) (g t)).trans (mul_le_mul
      (ContinuousMap.norm_coe_le_norm f t) (ContinuousMap.norm_coe_le_norm g t)
      (norm_nonneg _) (norm_nonneg _))

private lemma cInner_apply {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f g : C(K, E)) (t : K) :
    cInner f g t = ⟪f t, g t⟫ := rfl

private noncomputable def cSmul {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : C(K, ℝ) →L[ℝ] C(K, E) →L[ℝ] C(K, E) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun φ g ↦ ⟨fun t ↦ φ t • g t, φ.continuous.smul g.continuous⟩)
    (fun _ _ _ ↦ by ext t; exact add_smul _ _ _)
    (fun c φ g ↦ by ext t; exact mul_smul c (φ t) (g t))
    (fun _ _ _ ↦ by ext t; exact smul_add _ _ _)
    (fun _ _ _ ↦ by ext t; exact smul_comm _ _ _)) 1 fun φ g ↦ by
    rw [one_mul, ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg φ) (norm_nonneg g))]
    exact fun t ↦ (norm_smul (φ t) (g t)).le.trans (mul_le_mul
      (ContinuousMap.norm_coe_le_norm φ t) (ContinuousMap.norm_coe_le_norm g t)
      (norm_nonneg _) (norm_nonneg _))

private lemma cSmul_apply {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : C(K, ℝ)) (g : C(K, E)) (t : K) :
    cSmul φ g t = φ t • g t := rfl

private lemma contDiffOn_cInner_cSmul {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : Set ℝ} {m : ℕ∞ω}
    {X' V : ℝ → C(K, E)} (hX' : ContDiffOn ℝ m X' U) (hV : ContDiffOn ℝ m V U) :
    ContDiffOn ℝ m (fun ε ↦ X' ε - cSmul (cInner (X' ε) (V ε)) (V ε)) U := by
  have hI : ContDiffOn ℝ m (fun ε ↦ cInner (X' ε) (V ε)) U :=
    ((cInner (K := K) (E := E)).isBoundedBilinearMap.contDiff (n := m)).comp_contDiffOn
      (hX'.prodMk hV)
  have hS : ContDiffOn ℝ m (fun ε ↦ cSmul (cInner (X' ε) (V ε)) (V ε)) U :=
    ((cSmul (K := K) (E := E)).isBoundedBilinearMap.contDiff (n := m)).comp_contDiffOn
      (hI.prodMk hV)
  exact hX'.sub hS

private lemma contDiffOn_one_eval_of_contDiffOn_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (hab : a < b)
    {f : ℝ → C(Icc a b, E)} (hf : ContDiffOn ℝ 1 f U) {c₀ : ℝ → E} (_hc₀ : ContDiffOn ℝ 1 c₀ U)
    {g : ℝ → ℝ → E} (hg : ContinuousOn (Function.uncurry g) (U ×ˢ Icc a b))
    (heq : ∀ ε ∈ U, ∀ t : Icc a b,
      f ε t = c₀ ε + ∫ s in a..(t : ℝ), g ε (Set.projIcc a b hab.le s : ℝ)) :
    let pI : ℝ → Icc a b := fun t ↦ Set.projIcc a b hab.le t
    let evalF : ℝ × ℝ → E := fun p ↦ f p.1 (pI p.2)
    let L : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] E := fun p ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((deriv f p.1) (pI p.2)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (g p.1 (pI p.2 : ℝ))
    ContDiffOn ℝ 1 evalF (U ×ˢ Icc a b) ∧
      ∀ p ∈ U ×ˢ Icc a b, HasFDerivWithinAt evalF (L p) (U ×ˢ Icc a b) p := by
  intro pI evalF L
  have hderiv_cont : ContinuousOn (deriv f) U := hf.continuousOn_deriv_of_isOpen hU (le_refl 1)
  have hpI_c : Continuous pI := continuous_projIcc
  have hhas : ∀ p ∈ U ×ˢ Icc a b, HasFDerivWithinAt evalF (L p) (U ×ˢ Icc a b) p := by
    rintro ⟨ε₀, t₀⟩ ⟨hε₀, ht₀⟩
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro η hη
    have hη3 : 0 < η / 3 := by linarith
    have hgε₀ : Continuous (fun s ↦ g ε₀ (pI s : ℝ)) := hg.comp_continuous
      (continuous_const.prodMk (continuous_subtype_val.comp hpI_c)) fun s ↦ ⟨hε₀, (pI s).2⟩
    obtain ⟨δ₁, hδ₁, hφ_bd⟩ := Metric.mem_nhds_iff.mp ((hasDerivAt_iff_isLittleO.mp
      ((hgε₀.integral_hasStrictDerivAt a t₀).hasDerivAt.const_add (c₀ ε₀))).bound hη3)
    obtain ⟨δ₂, hδ₂, hfe0_bd⟩ := Metric.continuous_iff.mp
      ((deriv f ε₀).continuous.comp hpI_c) t₀ (η / 3) hη3
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU ε₀ hε₀
    obtain ⟨δ₃, hδ₃, hδ₃_bd⟩ := Metric.continuousOn_iff.mp hderiv_cont ε₀ hε₀ (η / 3) hη3
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min δ₁ (min δ₂ (min r δ₃)), lt_min hδ₁ (lt_min hδ₂ (lt_min hr hδ₃)),
      fun ⟨ε, t⟩ hp_dist ⟨hε, ht⟩ ↦ ?_⟩
    have hε_dist := (le_max_left _ _).trans_lt hp_dist
    have ht_dist := (le_max_right _ _).trans_lt hp_dist
    simp only [lt_min_iff] at hε_dist ht_dist
    have hseg_sub : Set.uIcc ε₀ ε ⊆ Metric.ball ε₀ r := fun x hx ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hε_r : |ε - ε₀| < r := by simpa [Real.dist_eq] using hε_dist.2.2.1
      rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [(abs_lt.mp hε_r).1], by linarith [(abs_lt.mp hε_r).2]⟩
    let ψ : ℝ → E := fun ε' ↦ f ε' (pI t) - ε' • (deriv f ε₀) (pI t)
    let ev : C(Icc a b, E) →L[ℝ] E :=
      { toFun := fun g ↦ g (pI t), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, cont := continuous_eval_const (pI t) }
    have hψ_der : ∀ ε' ∈ Set.uIcc ε₀ ε,
        HasDerivWithinAt ψ ((deriv f ε') (pI t) - (deriv f ε₀) (pI t)) (Set.uIcc ε₀ ε) ε' :=
      fun ε' hε' ↦ ((ev.hasFDerivAt.comp_hasDerivAt ε'
        ((hf.differentiableOn one_ne_zero ε' (hrU (hseg_sub hε'))).differentiableAt
          (hU.mem_nhds (hrU (hseg_sub hε')))).hasDerivAt).sub
        ((hasDerivAt_id ε').smul_const ((deriv f ε₀) (pI t)))).congr_deriv
        (by simp [ev]) |>.hasDerivWithinAt
    have hψ_bd : ∀ ε' ∈ Set.uIcc ε₀ ε, ‖(deriv f ε') (pI t) - (deriv f ε₀) (pI t)‖ ≤ η / 3 := by
      intro ε' hε'
      have hε_δ₃ : |ε - ε₀| < δ₃ := by simpa [Real.dist_eq] using hε_dist.2.2.2
      have hε'd : dist ε' ε₀ < δ₃ := by
        rw [Real.dist_eq, abs_lt]
        rcases Set.mem_uIcc.mp hε' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [(abs_lt.mp hε_δ₃).1], by linarith [(abs_lt.mp hε_δ₃).2]⟩
      exact (ContinuousMap.norm_coe_le_norm (deriv f ε' - deriv f ε₀) (pI t)).trans
        (by simpa [dist_eq_norm] using (hδ₃_bd ε' (hrU (hseg_sub hε')) hε'd).le)
    have hmvt := (convex_uIcc ε₀ ε).norm_image_sub_le_of_norm_hasDerivWithin_le hψ_der hψ_bd
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [show ψ ε - ψ ε₀ = (evalF (ε, t) - evalF (ε₀, t)) - (ε - ε₀) • (deriv f ε₀) (pI t)
      by simp only [ψ, evalF, sub_smul]; abel] at hmvt
    have hterm1 : ‖(evalF (ε, t) - evalF (ε₀, t)) - (ε - ε₀) • (deriv f ε₀) (pI t)‖ ≤
        (η / 3) * ‖(ε, t) - (ε₀, t₀)‖ :=
      hmvt.trans (mul_le_mul_of_nonneg_left (by simp [Real.norm_eq_abs]) hη3.le)
    have hterm2 : ‖(ε - ε₀) • ((deriv f ε₀) (pI t) - (deriv f ε₀) (pI t₀))‖ ≤
        (η / 3) * ‖(ε, t) - (ε₀, t₀)‖ := by
      have h2 := (hfe0_bd t ht_dist.2.1).le; rw [Function.comp_apply, dist_eq_norm] at h2
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul h2 (by simp [Real.norm_eq_abs]) (abs_nonneg _) hη3.le
    have hterm3 : ‖evalF (ε₀, t) - evalF (ε₀, t₀) - (t - t₀) • g ε₀ (pI t₀ : ℝ)‖ ≤
        (η / 3) * ‖(ε, t) - (ε₀, t₀)‖ := by
      have hevt : evalF (ε₀, t) = c₀ ε₀ + ∫ s in a..t, g ε₀ (pI s : ℝ) := by
        dsimp only [evalF]; rw [heq ε₀ hε₀ (pI t)]; simp [pI, Set.projIcc_of_mem hab.le ht]
      have hevt0 : evalF (ε₀, t₀) = c₀ ε₀ + ∫ s in a..t₀, g ε₀ (pI s : ℝ) := by
        dsimp only [evalF]; rw [heq ε₀ hε₀ (pI t₀)]; simp [pI, Set.projIcc_of_mem hab.le ht₀]
      rw [hevt, hevt0]
      exact (hφ_bd ht_dist.1).trans (mul_le_mul_of_nonneg_left (by simp [Real.norm_eq_abs]) hη3.le)
    let t1 := (evalF (ε, t) - evalF (ε₀, t)) - (ε - ε₀) • (deriv f ε₀) (pI t)
    let t2 := (ε - ε₀) • ((deriv f ε₀) (pI t) - (deriv f ε₀) (pI t₀))
    let t3 := evalF (ε₀, t) - evalF (ε₀, t₀) - (t - t₀) • g ε₀ (pI t₀ : ℝ)
    rw [show evalF (ε, t) - evalF (ε₀, t₀) - L (ε₀, t₀) ((ε, t) - (ε₀, t₀)) = t1 + t2 + t3 by
      dsimp only [L, t1, t2, t3]; simp [smul_sub]; abel]
    exact ((norm_add_le (t1 + t2) t3).trans (add_le_add (norm_add_le t1 t2) le_rfl)).trans
      (by linarith [hterm1, hterm2, hterm3])
  refine ⟨?_, hhas⟩
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (hU.uniqueDiffOn.prod (uniqueDiffOn_Icc hab))]
  refine ⟨by simp, L, ?_, hhas⟩
  rw [contDiffOn_zero]
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (deriv f p.1) (pI p.2)) (U ×ˢ Icc a b) :=
    continuous_eval.comp_continuousOn
      ((hderiv_cont.comp continuousOn_fst Set.mapsTo_fst_prod).prodMk
        (hpI_c.comp continuous_snd).continuousOn)
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 (pI p.2 : ℝ)) (U ×ˢ Icc a b) :=
    hg.congr fun ⟨ε, t⟩ ⟨_, ht⟩ ↦ by simp [pI, Set.projIcc_of_mem hab.le ht]
  exact (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E)
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp_continuousOn h1).add
    (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp_continuousOn h2)

private lemma contDiffOn_two_eval_of_contDiffOn_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (hab : a < b)
    {f : ℝ → C(Icc a b, E)} (hf : ContDiffOn ℝ 1 f U) {c₀ : ℝ → E} (hc₀ : ContDiffOn ℝ 1 c₀ U)
    {g : ℝ → ℝ → E} (hg : ContDiffOn ℝ 1 (Function.uncurry g) (U ×ˢ Icc a b))
    (heq : ∀ ε ∈ U, ∀ t : Icc a b,
      f ε t = c₀ ε + ∫ s in a..(t : ℝ), g ε (Set.projIcc a b hab.le s : ℝ))
    (hder1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
      (deriv f p.1) (Set.projIcc a b hab.le p.2)) (U ×ˢ Icc a b)) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ f p.1 (Set.projIcc a b hab.le p.2)) (U ×ˢ Icc a b) := by
  let pI : ℝ → Icc a b := fun t ↦ Set.projIcc a b hab.le t
  have h1 := contDiffOn_one_eval_of_contDiffOn_integral hU hab hf hc₀ hg.continuousOn heq
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (hU.uniqueDiffOn.prod (uniqueDiffOn_Icc hab))]
  refine ⟨by simp, _, ?_, h1.2⟩
  have hg' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 (pI p.2 : ℝ)) (U ×ˢ Icc a b) :=
    hg.congr fun ⟨ε, t⟩ ⟨_, ht⟩ ↦ by simp [pI, Set.projIcc_of_mem hab.le ht]
  exact (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E)
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp_contDiffOn hder1).add
    (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp_contDiffOn hg')

private lemma isInvertible_id_sub_integral_applyCLM {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b) (A : C(Icc a b, E →L[ℝ] E)) :
    (ContinuousLinearMap.id ℝ C(Icc a b, E) -
      (ContinuousMap.intervalIntegralOperator a b hab.le).comp
        (ContinuousMap.applyContinuousLinearMap A)).IsInvertible := by
  let T := ContinuousLinearMap.id ℝ C(Icc a b, E) -
    (ContinuousMap.intervalIntegralOperator a b hab.le).comp
      (ContinuousMap.applyContinuousLinearMap A)
  let M : ℝ → E →L[ℝ] E := fun t ↦ A (Set.projIcc a b hab.le t)
  have hM : Continuous M := A.continuous.comp continuous_projIcc
  have hT : ∀ (u : C(Icc a b, E)) (s : Icc a b), (T : C(Icc a b, E) →ₗ[ℝ] C(Icc a b, E)) u s =
      u s - ∫ y in a..(s : ℝ), A (Set.projIcc a b hab.le y) (u (Set.projIcc a b hab.le y)) :=
    fun u s ↦ by
      change (T u) s = _
      simp only [T, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        ContinuousMap.coe_sub, Pi.sub_apply, ContinuousMap.intervalIntegralOperator_apply,
        ContinuousMap.applyContinuousLinearMap_apply]
  have hker : T.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun w hw ↦ by
    let wExt : ℝ → E := fun t ↦ w (Set.projIcc a b hab.le t)
    have hwc : Continuous (fun s ↦ M s (wExt s)) :=
      hM.clm_apply (w.continuous.comp continuous_projIcc)
    have hweq : ∀ t ∈ Icc a b, wExt t = ∫ s in a..t, M s (wExt s) := fun t ht ↦ by
      have h0 := ContinuousMap.congr_fun hw ⟨t, ht⟩
      rw [hT w ⟨t, ht⟩, ContinuousMap.coe_zero, Pi.zero_apply, sub_eq_zero] at h0
      simpa [wExt, M, Set.projIcc_of_mem hab.le ht] using h0
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hM.norm.continuousOn
    have hder : ∀ t ∈ Icc a b, HasDerivWithinAt wExt (M t (wExt t)) (Icc a b) t := fun t ht ↦
      ((hwc.integral_hasStrictDerivAt a t).hasDerivAt.hasDerivWithinAt (s := Icc a b)).congr
        hweq (hweq t ht)
    have hz := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (K := K) hder
      (fun t ht ↦ (ContinuousLinearMap.le_opNorm (M t) _).trans
        (mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hK t ht) (norm_nonneg _)))
      (left_mem_Icc.2 hab.le)
      (by rw [hweq a (left_mem_Icc.2 hab.le), intervalIntegral.integral_same])
    ext ⟨t, ht⟩; simpa [wExt, Set.projIcc_of_mem hab.le ht] using hz t ht
  have hrange : T.range = ⊤ := LinearMap.range_eq_top.mpr fun g ↦ by
    let gExt : ℝ → E := fun t ↦ g (Set.projIcc a b hab.le t)
    let f : ℝ → E := fun s ↦ M s (gExt s)
    have hf : Continuous f := hM.clm_apply (g.continuous.comp continuous_projIcc)
    let u := shiftFwdSol M a f
    have hu_der : ∀ s : ℝ, HasDerivAt u (M s (u s + gExt s)) s := fun s ↦
      (hasDerivAt_shiftFwdSol hM a hf s).congr_deriv (by rw [map_add])
    have huc : Continuous u := continuous_iff_continuousAt.2 fun s ↦ (hu_der s).continuousAt
    let w : C(Icc a b, E) := ⟨fun t ↦ g t + u t, g.continuous.add (huc.comp continuous_subtype_val)⟩
    refine ⟨w, ?_⟩
    ext ⟨t, ht⟩
    rw [hT w ⟨t, ht⟩]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      huc.continuousOn (fun s _ ↦ hu_der s)
      ((hM.clm_apply (huc.add (g.continuous.comp continuous_projIcc))).intervalIntegrable a t)
    have hcongr : EqOn (fun s ↦ A (Set.projIcc a b hab.le s) (w (Set.projIcc a b hab.le s)))
        (fun s ↦ M s (u s + gExt s)) (Set.uIcc a t) := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs
      have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
      simp [w, M, gExt, Set.projIcc_of_mem hab.le hs', add_comm]
    rw [intervalIntegral.integral_congr hcongr, hftc, show u a = 0 from shiftFwdSol_at_left M a f,
      sub_zero]
    dsimp [w]; abel
  exact ContinuousLinearMap.isInvertible_equiv
    (f := ContinuousLinearEquiv.ofBijective T hker hrange)

private lemma eq_shiftFwdSol_of_id_sub_integral_applyCLM {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b) (A : C(Icc a b, E →L[ℝ] E))
    (f w : C(Icc a b, E))
    (hw : (ContinuousLinearMap.id ℝ C(Icc a b, E) -
        (ContinuousMap.intervalIntegralOperator a b hab.le).comp
          (ContinuousMap.applyContinuousLinearMap A)) w =
      ContinuousMap.intervalIntegralOperator a b hab.le f) :
    ∀ (t : ℝ) (ht : t ∈ Icc a b), w ⟨t, ht⟩ =
      shiftFwdSol (fun s ↦ A (Set.projIcc a b hab.le s)) a
        (fun s ↦ f (Set.projIcc a b hab.le s)) t := by
  let M : ℝ → E →L[ℝ] E := fun s ↦ A (Set.projIcc a b hab.le s)
  let fExt : ℝ → E := fun s ↦ f (Set.projIcc a b hab.le s)
  let wExt : ℝ → E := fun s ↦ w (Set.projIcc a b hab.le s)
  have hM : Continuous M := A.continuous.comp continuous_projIcc
  have hf : Continuous fExt := f.continuous.comp continuous_projIcc
  have hMw : Continuous (fun s ↦ M s (wExt s)) :=
    hM.clm_apply (w.continuous.comp continuous_projIcc)
  have hwc : Continuous (fun s ↦ M s (wExt s) + fExt s) := hMw.add hf
  have hweq : ∀ t ∈ Icc a b, wExt t = ∫ s in a..t, (M s (wExt s) + fExt s) := fun t ht ↦ by
    have h0 := ContinuousMap.congr_fun hw ⟨t, ht⟩
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousMap.coe_sub, Pi.sub_apply, ContinuousMap.intervalIntegralOperator_apply,
      ContinuousMap.applyContinuousLinearMap_apply] at h0
    change w ⟨t, ht⟩ - ∫ s in a..t, M s (wExt s) = ∫ s in a..t, fExt s at h0
    rw [sub_eq_iff_eq_add] at h0
    rw [show wExt t = w ⟨t, ht⟩ by simp [wExt, Set.projIcc_of_mem hab.le ht], h0, add_comm,
      ← intervalIntegral.integral_add (hMw.intervalIntegrable a t) (hf.intervalIntegrable a t)]
  refine fun t ht ↦ ?_
  have hres := shiftFwdSol_eq_of_hasDerivWithinAt hab hM hf
    (by rw [hweq a (left_mem_Icc.2 hab.le), intervalIntegral.integral_same])
    (fun s hs ↦ ((hwc.integral_hasStrictDerivAt a s).hasDerivAt.hasDerivWithinAt
      (s := Icc a b)).congr hweq (hweq s hs)) t ht
  simpa [wExt, Set.projIcc_of_mem hab.le ht] using hres

private lemma norm_eq_one_of_bikeODE_integral {n : ℕ} {a b : ℝ} (hab : a < b)
    (X' V : C(Icc a b, BikeSpace n)) (v₀ : BikeSphere n)
    (hV : ∀ t : Icc a b, V t = (v₀ : BikeSpace n) + ∫ s in a..(t : ℝ),
      (X' (Set.projIcc a b hab.le s) -
        ⟪X' (Set.projIcc a b hab.le s), V (Set.projIcc a b hab.le s)⟫ •
          V (Set.projIcc a b hab.le s))) :
    ∀ t : Icc a b, ‖V t‖ = 1 := by
  let pI : ℝ → Icc a b := fun s ↦ Set.projIcc a b hab.le s
  let X'ext : ℝ → BikeSpace n := fun s ↦ X' (pI s)
  let Vext : ℝ → BikeSpace n := fun s ↦ V (pI s)
  let g : ℝ → BikeSpace n := fun s ↦ X'ext s - ⟪X'ext s, Vext s⟫ • Vext s
  have hX'c : Continuous X'ext := X'.continuous.comp continuous_projIcc
  have hVc : Continuous Vext := V.continuous.comp continuous_projIcc
  have hInn : Continuous (fun s ↦ ⟪X'ext s, Vext s⟫) := hX'c.inner hVc
  have hg : Continuous g := hX'c.sub (hInn.smul hVc)
  have hVeq : ∀ t ∈ Icc a b, Vext t = (v₀ : BikeSpace n) + ∫ s in a..t, g s := fun t ht ↦ by
    simpa [Vext, X'ext, pI, g, Set.projIcc_of_mem hab.le ht] using hV ⟨t, ht⟩
  have hVder : ∀ t ∈ Icc a b, HasDerivWithinAt Vext (g t) (Icc a b) t := fun t ht ↦
    (((hg.integral_hasStrictDerivAt a t).hasDerivAt.const_add (v₀ : BikeSpace n)).hasDerivWithinAt
      (s := Icc a b)).congr hVeq (hVeq t ht)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_const.mul hInn).continuousOn :
      ContinuousOn (fun t ↦ -2 * ⟪X'ext t, Vext t⟫) (Icc a b))
  have hφ : ∀ t ∈ Icc a b, HasDerivWithinAt (fun u ↦ ‖Vext u‖ ^ 2 - 1)
      ((-2 * ⟪X'ext t, Vext t⟫) * (‖Vext t‖ ^ 2 - 1)) (Icc a b) t := fun t ht ↦
    ((hVder t ht).norm_sq.sub (hasDerivWithinAt_const t (Icc a b) 1)).congr_deriv (by
      simp only [g, Vext, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm (V (pI t)) (X'ext t)]
      ring)
  have hz := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (K := K) hφ
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hK t ht) (abs_nonneg _))
    (left_mem_Icc.2 hab.le) (by
      rw [hVeq a (left_mem_Icc.2 hab.le), intervalIntegral.integral_same, add_zero,
        norm_bikeSphere_coe, one_pow, sub_self])
  intro ⟨t, ht⟩
  have hsq : ‖V ⟨t, ht⟩‖ ^ 2 = 1 := by
    have h := hz t ht; simp only [Vext, pI, Set.projIcc_of_mem hab.le ht, sub_eq_zero] at h; exact h
  nlinarith [norm_nonneg (V ⟨t, ht⟩)]

/-- Singular branch of the variational dichotomy when reachable subspace is proper. -/
lemma variational_singular_of_ne_top {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    (hb : IsBicyclePathOn x v (Icc a b))
    {r_b : BikeSpace n} (hr_ne : r_b ≠ 0) (hr_orth : ⟪r_b, (v b : BikeSpace n)⟫ = 0)
    (hW_orth : ∀ η : ℝ → BikeSpace n, ContDiffOn ℝ 2 η (Icc a b) → η a = 0 → η b = 0 →
      ⟪r_b, shiftFwdSol (linFwdOp (extIcc hab.le (derivWithin x (Icc a b)))
        (extIcc hab.le (fun u ↦ (v u : BikeSpace n)))) a
        (fun t ↦ extIcc hab.le (derivWithin η (Icc a b)) t -
          ⟪extIcc hab.le (derivWithin η (Icc a b)) t,
            extIcc hab.le (fun u ↦ (v u : BikeSpace n)) t⟫ •
          extIcc hab.le (fun u ↦ (v u : BikeSpace n)) t) b⟫ = 0) :
    (∃ y₀ : BikeSpace n, ∀ t ∈ Icc a b, backCurve x v t = y₀) ∧
      ∃ p₀ : BikeSpace n, p₀ ≠ 0 ∧ ∀ t ∈ Icc a b, ⟪p₀, (v t : BikeSpace n)⟫ = 0 := by
  obtain ⟨hx'c0, hvc0⟩ := bikePath_extIcc_continuous hab hb
  obtain ⟨hx_cd, hv_cd, hb_eq⟩ := isBicyclePathOn_iff.mp hb
  let x'Ext := extIcc hab.le (derivWithin x (Icc a b))
  let vExt := extIcc hab.le (fun u ↦ (v u : BikeSpace n))
  have hx'c : Continuous x'Ext := hx'c0
  have hvc : Continuous vExt := hvc0
  have hMadj := continuous_linAdjOp hx'c hvc
  let r := shiftAdjSol (linAdjOp x'Ext vExt) b r_b
  have hr_der : ∀ t : ℝ, HasDerivAt r (linAdjOp x'Ext vExt t (r t)) t :=
    hasDerivAt_shiftAdjSol hMadj b r_b
  have hr_c1 : ContDiffOn ℝ 1 r (Icc a b) := (contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hr_der t).differentiableAt,
      (hMadj.clm_apply (continuous_iff_continuousAt.2 fun t ↦
        (hr_der t).continuousAt)).congr fun t ↦ (hr_der t).deriv.symm⟩).contDiffOn
  have hr_v : ∀ t ∈ Icc a b, ⟪r t, (v t : BikeSpace n)⟫ = 0 :=
    shiftAdjSol_inner_eq_zero hab hb hr_orth
  have horth : ∀ η : ℝ → BikeSpace n, ContDiffOn ℝ 2 η (Icc a b) → η a = 0 → η b = 0 →
      ∫ t in a..b, ⟪r t, derivWithin η (Icc a b) t⟫ = 0 := by
    intro η hη hηa hηb
    let η'Ext := extIcc hab.le (derivWithin η (Icc a b))
    have hη'c : Continuous η'Ext :=
      continuous_extIcc hab.le (hη.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp))
    have hInn : Continuous (fun t ↦ ⟪η'Ext t, vExt t⟫) := hη'c.inner hvc
    let f : ℝ → BikeSpace n := fun t ↦ η'Ext t - ⟪η'Ext t, vExt t⟫ • vExt t
    have hf : Continuous f := hη'c.sub (hInn.smul hvc)
    have hf_orth : ∀ t ∈ Icc a b, ⟪f t, (v t : BikeSpace n)⟫ = 0 := fun t ht ↦ by
      have hvt : vExt t = (v t : BikeSpace n) := extIcc_of_mem hab.le ht _
      simp only [f, hvt, inner_sub_left, real_inner_smul_left, inner_bikeSphere_self, mul_one,
        sub_self]
    have hdual := shiftAdjSol_duality hab hb hr_orth hf hf_orth
    rw [hW_orth η hη hηa hηb] at hdual
    have heq : EqOn (fun t ↦ ⟪r t, derivWithin η (Icc a b) t⟫) (fun t ↦ ⟪r t, f t⟫) (Icc a b) :=
      fun t ht ↦ by
        have hvt : vExt t = (v t : BikeSpace n) := extIcc_of_mem hab.le ht _
        have hηt : η'Ext t = derivWithin η (Icc a b) t := extIcc_of_mem hab.le ht _
        simp only [f, hηt, hvt, inner_sub_right, real_inner_smul_right, hr_v t ht, mul_zero,
          sub_zero]
    rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le hab.le]; exact heq), ← hdual]
  have hconst := du_bois_reymond_of_contDiff_two hab hr_c1 horth
  let p₀ : BikeSpace n := -((b - a)⁻¹ • ∫ s in a..b, r s)
  have hr_eq : ∀ t ∈ Icc a b, r t = -p₀ := fun t ht ↦ by simp [p₀, hconst t ht]
  have hp₀ : p₀ ≠ 0 := fun h0 ↦ hr_ne <| by
    have hrb := hr_eq b (right_mem_Icc.2 hab.le)
    rw [h0, neg_zero, show r b = r_b from shiftAdjSol_at_right _ b r_b] at hrb; exact hrb
  have hpv : ∀ t ∈ Icc a b, ⟪p₀, (v t : BikeSpace n)⟫ = 0 := fun t ht ↦ by
    have h := hr_v t ht; rwa [hr_eq t ht, inner_neg_left, neg_eq_zero] at h
  have hxv : ∀ t ∈ Icc a b, ⟪derivWithin x (Icc a b) t, (v t : BikeSpace n)⟫ = 0 := fun t ht ↦ by
    have h0 := (uniqueDiffOn_Icc hab t ht).eq_deriv (Icc a b) (hr_der t).hasDerivWithinAt
      ((hasDerivWithinAt_const t (Icc a b) (-p₀)).congr hr_eq (hr_eq t ht))
    have h1 := congrArg (fun u ↦ ⟪u, -p₀⟫) h0
    have hx't : x'Ext t = derivWithin x (Icc a b) t := extIcc_of_mem hab.le ht _
    have hvt : vExt t = (v t : BikeSpace n) := extIcc_of_mem hab.le ht _
    rw [linAdjOp_apply, hx't, hvt, hr_eq t ht, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, show ⟪(v t : BikeSpace n), -p₀⟫ = 0 by
        rw [inner_neg_right, real_inner_comm, hpv t ht, neg_zero],
      mul_zero, sub_zero, inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq,
      inner_zero_left, mul_eq_zero] at h1
    exact h1.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp₀))
  refine ⟨⟨backCurve x v a, isConst_of_derivWithin_eq_zero_Icc hab
    ((hx_cd.sub hv_cd).congr fun u _ ↦ backCurve_apply x v u) fun t ht ↦ ?_⟩, p₀, hp₀, hpv⟩
  have hd := (((hx_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt.sub
    (hv_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt).congr
    (fun u _ ↦ backCurve_apply x v u) (backCurve_apply x v t)).derivWithin
    (uniqueDiffOn_Icc hab t ht)
  rw [hd, hb_eq t ht, hxv t ht, zero_smul, sub_zero, sub_self]

/-- Continuity of a finite sum of continuous functions. -/
lemma continuousOn_sum {ι α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] {s : Finset ι} {f : ι → α → E} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Linearity of interval integrals over finite sums. -/
lemma intervalIntegral_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  have h_int : ∀ (t : Finset ι), (∀ j ∈ t, IntervalIntegrable (f j) volume a b) →
      IntervalIntegrable (fun u ↦ ∑ j ∈ t, f j u) volume a b := by
    intro t ht; induction t using Finset.induction_on with
    | empty => simp [intervalIntegrable_const]
    | @insert j t hj ih =>
      simp only [Finset.sum_insert hj]
      exact (ht j (Finset.mem_insert_self _ _)).add
        (ih fun k hk ↦ ht k (Finset.mem_insert_of_mem hk))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self _ _))
        (h_int s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma bikeODE_ift_param {n d : ℕ} {a b : ℝ} (hab : a < b)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    (hx : ContDiffOn ℝ 2 x (Icc a b))
    (hv : ContDiffOn ℝ 2 (fun t ↦ (v t : BikeSpace n)) (Icc a b))
    (hb : IsBicyclePathOn x v (Icc a b))
    (η₀ : ℝ → BikeSpace n) (hη₀ : ContDiffOn ℝ 2 η₀ (Icc a b))
    (ηvec : Fin d → ℝ → BikeSpace n) (hηvec : ∀ i, ContDiffOn ℝ 2 (ηvec i) (Icc a b)) :
    ∃ (V_imp : (ℝ × EuclideanSpace ℝ (Fin d)) → C(Icc a b, BikeSpace n))
      (D_V : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] C(Icc a b, BikeSpace n)),
      (∀ t : Icc a b, V_imp (0, 0) t = (v (t : ℝ) : BikeSpace n)) ∧
      ContDiffAt ℝ 2 V_imp (0, 0) ∧
      HasStrictFDerivAt V_imp D_V (0, 0) ∧
      (∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin d) in 𝓝 (0, 0), ∀ t : Icc a b,
        let X'q : ℝ → BikeSpace n := fun s ↦
          extIcc hab.le (derivWithin x (Icc a b)) s +
            q.1 • extIcc hab.le (derivWithin η₀ (Icc a b)) s +
            ∑ i, q.2 i • extIcc hab.le (derivWithin (ηvec i) (Icc a b)) s
        V_imp q t = (v a : BikeSpace n) + ∫ s in a..(t : ℝ),
          (X'q s - ⟪X'q s, V_imp q (Set.projIcc a b hab.le s)⟫ •
            V_imp q (Set.projIcc a b hab.le s))) ∧
      (∀ q : ℝ × EuclideanSpace ℝ (Fin d),
        D_V q ⟨b, right_mem_Icc.2 hab.le⟩ =
          q.1 • shiftFwdSol (linFwdOp (extIcc hab.le (derivWithin x (Icc a b)))
            (extIcc hab.le (fun u ↦ (v u : BikeSpace n)))) a
            (fun t ↦ extIcc hab.le (derivWithin η₀ (Icc a b)) t -
              ⟪extIcc hab.le (derivWithin η₀ (Icc a b)) t,
                extIcc hab.le (fun u ↦ (v u : BikeSpace n)) t⟫ •
              extIcc hab.le (fun u ↦ (v u : BikeSpace n)) t) b +
          ∑ i : Fin d, q.2 i • shiftFwdSol (linFwdOp (extIcc hab.le (derivWithin x (Icc a b)))
            (extIcc hab.le (fun u ↦ (v u : BikeSpace n)))) a
            (fun t ↦ extIcc hab.le (derivWithin (ηvec i) (Icc a b)) t -
              ⟪extIcc hab.le (derivWithin (ηvec i) (Icc a b)) t,
                extIcc hab.le (fun u ↦ (v u : BikeSpace n)) t⟫ •
              extIcc hab.le (fun u ↦ (v u : BikeSpace n)) t) b) := by
  classical
  let P := ℝ × EuclideanSpace ℝ (Fin d)
  let C_ab := C(Icc a b, BikeSpace n)
  let pI : ℝ → Icc a b := fun t ↦ Set.projIcc a b hab.le t
  let hb_mem : b ∈ Icc a b := right_mem_Icc.2 hab.le
  let hu := uniqueDiffOn_Icc hab
  let mkC : ∀ {f : ℝ → BikeSpace n}, ContinuousOn f (Icc a b) → C_ab := fun {f} hf ↦
    ⟨fun t : Icc a b ↦ f t, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let x'c : C_ab := mkC (hx.continuousOn_derivWithin hu (by simp))
  let v_c : C_ab := mkC hv.continuousOn
  let η'₀ : C_ab := mkC (hη₀.continuousOn_derivWithin hu (by simp))
  let η'_vec : Fin d → C_ab := fun i ↦ mkC ((hηvec i).continuousOn_derivWithin hu (by simp))
  let const_va : C_ab := ContinuousMap.const (Icc a b) (v a : BikeSpace n)
  let L_X : P →L[ℝ] C_ab :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).smulRight η'₀ +
    ∑ i : Fin d, ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))).smulRight (η'_vec i)
  let X'c : P → C_ab := fun q ↦ x'c + L_X q
  let I_op : C_ab →L[ℝ] C_ab := ContinuousMap.intervalIntegralOperator a b hab.le
  let cI : C_ab →L[ℝ] C_ab →L[ℝ] C(Icc a b, ℝ) := cInner
  let cS : C(Icc a b, ℝ) →L[ℝ] C_ab →L[ℝ] C_ab := cSmul
  let G : P × C_ab → C_ab := fun qV ↦
    qV.2 - const_va - I_op (X'c qV.1 - cS (cI (X'c qV.1) qV.2) qV.2)
  have hG_cd : ContDiff ℝ ∞ G := by
    have hX : ContDiff ℝ ∞ (fun qV : P × C_ab ↦ X'c qV.1) :=
      contDiff_const.add (L_X.contDiff.comp contDiff_fst)
    have hInn : ContDiff ℝ ∞ (fun qV : P × C_ab ↦ cI (X'c qV.1) qV.2) :=
      cI.isBoundedBilinearMap.contDiff.comp₂ hX contDiff_snd
    have hSm : ContDiff ℝ ∞ (fun qV : P × C_ab ↦ cS (cI (X'c qV.1) qV.2) qV.2) :=
      cS.isBoundedBilinearMap.contDiff.comp₂ hInn contDiff_snd
    exact (contDiff_snd.sub contDiff_const).sub (I_op.contDiff.comp (hX.sub hSm))
  let x'Ext := extIcc hab.le (derivWithin x (Icc a b))
  let vExt := extIcc hab.le (fun u ↦ (v u : BikeSpace n))
  let linFwd_c : C(Icc a b, BikeSpace n →L[ℝ] BikeSpace n) :=
    ⟨fun t ↦ linFwdOp x'Ext vExt t, (continuous_linFwdOp
      (continuous_extIcc hab.le (hx.continuousOn_derivWithin hu (by simp)))
      (continuous_extIcc hab.le hv.continuousOn)).comp continuous_subtype_val⟩
  let dX : P × C_ab →L[ℝ] C_ab := L_X.comp (ContinuousLinearMap.fst ℝ P C_ab)
  let dV : P × C_ab →L[ℝ] C_ab := ContinuousLinearMap.snd ℝ P C_ab
  let dInn := cI.precompR (P × C_ab) x'c dV + cI.precompL (P × C_ab) dX v_c
  let dSm := cS.precompR (P × C_ab) (cI x'c v_c) dV + cS.precompL (P × C_ab) dInn v_c
  let DG : P × C_ab →L[ℝ] C_ab := dV - I_op.comp (dX - dSm)
  have hG_der : HasFDerivAt G DG ((0, 0), v_c) := by
    have hX : HasFDerivAt (fun qV : P × C_ab ↦ X'c qV.1) dX ((0, 0), v_c) :=
      ((L_X.hasFDerivAt (x := (0, 0))).const_add x'c).comp ((0, 0), v_c)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := P) (F := C_ab))
    have hInn := cI.hasFDerivAt_of_bilinear hX (hasFDerivAt_snd (𝕜 := ℝ) (E := P) (F := C_ab))
    have hSm := cS.hasFDerivAt_of_bilinear hInn (hasFDerivAt_snd (𝕜 := ℝ) (E := P) (F := C_ab))
    have hX0 : X'c (0, 0) = x'c := by
      dsimp [X'c]
      rw [show ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) = 0 from rfl, L_X.map_zero, add_zero]
    rw [show X'c ((0, 0), v_c).1 = x'c from hX0] at hInn hSm
    exact ((hasFDerivAt_snd (𝕜 := ℝ) (E := P) (F := C_ab)).sub_const const_va).sub
      (I_op.hasFDerivAt.comp _ (hX.sub hSm))
  have hDG_inr : fderiv ℝ G ((0, 0), v_c) ∘L ContinuousLinearMap.inr ℝ P C_ab =
      ContinuousLinearMap.id ℝ C_ab -
        I_op.comp (ContinuousMap.applyContinuousLinearMap linFwd_c) := by
    rw [hG_der.fderiv]
    refine ContinuousLinearMap.ext fun w ↦ ContinuousMap.ext fun ⟨t, ht⟩ ↦ ?_
    have hX0 : dX (0, w) = 0 := by change L_X 0 = 0; exact L_X.map_zero
    have hInn0 : dInn (0, w) = cI x'c w := by simp [dInn, dV, hX0]
    have hSm0 : dSm (0, w) = cS (cI x'c v_c) w + cS (cI x'c w) v_c := by
      simp [dSm, dV, hInn0]
    have hDG0 : DG (0, w) = w - I_op (-(cS (cI x'c v_c) w + cS (cI x'c w) v_c)) := by
      change dV (0, w) - I_op (dX (0, w) - dSm (0, w)) = _
      rw [hX0, hSm0, zero_sub]; rfl
    have heq : (fun y : ℝ ↦ (cS (cI x'c v_c) w + cS (cI x'c w) v_c) (pI y)) =
        fun y : ℝ ↦ -((ContinuousMap.applyContinuousLinearMap linFwd_c w) (pI y)) := by
      funext y
      simp only [ContinuousMap.applyContinuousLinearMap_apply, cS, cI, linFwd_c,
        ContinuousMap.coe_mk, linFwdOp_apply]
      have hx'y : x'Ext (pI y : ℝ) = x'c (pI y) := extIcc_of_mem hab.le (pI y).2 _
      have hvy : vExt (pI y : ℝ) = v_c (pI y) := extIcc_of_mem hab.le (pI y).2 _
      change cSmul (cInner x'c v_c) w (pI y) + cSmul (cInner x'c w) v_c (pI y) =
        -(-⟪x'Ext ↑(pI y), w (pI y)⟫ • vExt ↑(pI y) - ⟪x'Ext ↑(pI y), vExt ↑(pI y)⟫ • w (pI y))
      rw [cSmul_apply, cInner_apply, cSmul_apply, cInner_apply, hx'y, hvy,
        real_inner_comm (w (pI y)) (x'c (pI y)), neg_sub, neg_smul, sub_neg_eq_add, add_comm]
    change (DG (0, w)) ⟨t, ht⟩ =
      ((ContinuousLinearMap.id ℝ C_ab -
        I_op.comp (ContinuousMap.applyContinuousLinearMap linFwd_c)) w) ⟨t, ht⟩
    rw [hDG0, ContinuousMap.coe_sub, Pi.sub_apply,
      show (ContinuousLinearMap.id ℝ C_ab -
        I_op.comp (ContinuousMap.applyContinuousLinearMap linFwd_c)) w =
          w - I_op (ContinuousMap.applyContinuousLinearMap linFwd_c w) from rfl,
      ContinuousMap.coe_sub, Pi.sub_apply]
    dsimp only [I_op]
    rw [map_neg, ContinuousMap.coe_neg, Pi.neg_apply,
      ContinuousMap.intervalIntegralOperator_apply, ContinuousMap.intervalIntegralOperator_apply]
    congr 1
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      have h := congrFun heq y; simp only [pI] at h ⊢; rw [h, neg_neg]
  have hG_inv : (fderiv ℝ G ((0, 0), v_c) ∘L ContinuousLinearMap.inr ℝ P C_ab).IsInvertible := by
    rw [hDG_inr]; exact isInvertible_id_sub_integral_applyCLM hab linFwd_c
  have hG_c2 : ContDiffAt ℝ 2 G ((0, 0), v_c) := (hG_cd.of_le (by simp)).contDiffAt
  let V_imp := hG_c2.implicitFunction (by simp) hG_inv
  have hV_self : V_imp (0, 0) = v_c := hG_c2.implicitFunction_apply_self _ _
  have hV_ev : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin d))),
      G (q, V_imp q) = G ((0, 0), v_c) := hG_c2.eventually_apply_implicitFunction _ _
  have hG_zero : G ((0, 0), v_c) = 0 := by
    refine ContinuousMap.ext fun ⟨t, ht⟩ ↦ ?_
    have hb' := hb; rw [isBicyclePathOn_iff] at hb'
    let g₀ : ℝ → BikeSpace n := fun s ↦ x'Ext s - ⟪x'Ext s, vExt s⟫ • vExt s
    have hx'c : Continuous x'Ext :=
      continuous_extIcc hab.le (hx.continuousOn_derivWithin hu (by simp))
    have hvc : Continuous vExt := continuous_extIcc hab.le hv.continuousOn
    have hg₀ : Continuous g₀ := hx'c.sub ((hx'c.inner (𝕜 := ℝ) hvc).smul hvc)
    have hder : ∀ s ∈ Icc a b, HasDerivWithinAt (fun u ↦ (v u : BikeSpace n)) (g₀ s) (Icc a b) s :=
      fun s hs ↦ by
        have h1 := (hb'.2.1.differentiableOn one_ne_zero s hs).hasDerivWithinAt
        simpa [g₀, x'Ext, vExt, extIcc_of_mem hab.le hs, hb'.2.2 s hs] using h1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hv.continuousOn).mono (Icc_subset_Icc_right ht.2)) (fun s hs ↦
        (hder s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      (hg₀.intervalIntegrable a t)
    dsimp only [G, I_op]
    rw [ContinuousMap.coe_sub, Pi.sub_apply, ContinuousMap.coe_sub, Pi.sub_apply,
      ContinuousMap.intervalIntegralOperator_apply,
      show X'c (0, 0) = x'c from by
        dsimp [X'c]
        rw [show ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) = 0 from rfl, L_X.map_zero, add_zero]]
    have hcongr : EqOn (fun s ↦ (x'c - cS (cI x'c v_c) v_c) (pI s)) g₀ (Set.uIcc a t) :=
      fun s _ ↦ rfl
    rw [intervalIntegral.integral_congr hcongr, hftc]
    change (v t : BikeSpace n) - (v a : BikeSpace n) -
      ((v t : BikeSpace n) - (v a : BikeSpace n)) = 0
    exact sub_self _
  have hV_deriv_val : ∀ (q : P),
      let f_q : C_ab := L_X q - cS (cI (L_X q) v_c) v_c
      (fderiv ℝ G ((0, 0), v_c) ∘L ContinuousLinearMap.inr ℝ P C_ab).inverse
        (-(fderiv ℝ G ((0, 0), v_c) ∘L ContinuousLinearMap.inl ℝ P C_ab) q) =
        (fderiv ℝ G ((0, 0), v_c) ∘L ContinuousLinearMap.inr ℝ P C_ab).inverse (I_op f_q) := by
    intro q f_q; congr 1
    rw [hG_der.fderiv]; refine ContinuousMap.ext fun ⟨t, ht⟩ ↦ ?_
    simp [DG, dV, dX, dSm, dInn, ContinuousLinearMap.inl_apply, f_q, map_sub]
  have hLX : ∀ (q : P) (s : ℝ), (L_X q) (pI s) =
      q.1 • extIcc hab.le (derivWithin η₀ (Icc a b)) s +
        ∑ i : Fin d, q.2 i • extIcc hab.le (derivWithin (ηvec i) (Icc a b)) s := fun q s ↦ by
    let ev_s : C_ab →+ BikeSpace n :=
      { toFun := fun f ↦ f (pI s), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hq : L_X q = q.1 • η'₀ + ∑ i : Fin d, q.2 i • η'_vec i := by
      dsimp only [L_X]; rw [add_apply, sum_apply]; rfl
    have hsum_ev := map_sum ev_s (fun i : Fin d ↦ q.2 i • η'_vec i) Finset.univ
    change ev_s (L_X q) = _; rw [hq, map_add, hsum_ev]; rfl
  refine ⟨V_imp, -(fderiv ℝ G ((0, 0), v_c) ∘L ContinuousLinearMap.inr ℝ P C_ab).inverse ∘L
      (fderiv ℝ G ((0, 0), v_c) ∘L ContinuousLinearMap.inl ℝ P C_ab),
    fun t ↦ by rw [hV_self]; rfl,
    hG_c2.contDiffAt_implicitFunction (by simp) hG_inv,
    hG_c2.hasStrictFDerivAt_implicitFunction (by simp) hG_inv, ?_, ?_⟩
  · refine hV_ev.mono fun q hq t ↦ ?_
    rw [hG_zero] at hq
    have h0 := ContinuousMap.congr_fun hq t
    dsimp only [G, I_op, cS, cI, const_va] at h0
    rw [ContinuousMap.coe_sub, Pi.sub_apply, ContinuousMap.coe_sub, Pi.sub_apply,
      ContinuousMap.coe_zero, Pi.zero_apply, ContinuousMap.const_apply,
      ContinuousMap.intervalIntegralOperator_apply, sub_eq_zero, sub_eq_iff_eq_add,
      add_comm] at h0
    refine h0.trans (congrArg ((v a : BikeSpace n) + ·)
      (intervalIntegral.integral_congr fun s _ ↦ ?_))
    have hX' : X'c q (pI s) = extIcc hab.le (derivWithin x (Icc a b)) s +
        q.1 • extIcc hab.le (derivWithin η₀ (Icc a b)) s +
        ∑ i, q.2 i • extIcc hab.le (derivWithin (ηvec i) (Icc a b)) s := by
      have hx'_s : x'c (pI s) = extIcc hab.le (derivWithin x (Icc a b)) s := rfl
      change x'c (pI s) + (L_X q) (pI s) = _
      rw [hx'_s, hLX q s]; abel
    change X'c q (pI s) - ⟪X'c q (pI s), V_imp q (pI s)⟫ • V_imp q (pI s) = _
    rw [hX']
  · intro q
    let f_q : C_ab := L_X q - cS (cI (L_X q) v_c) v_c
    let w := (fderiv ℝ G ((0, 0), v_c) ∘L ContinuousLinearMap.inr ℝ P C_ab).inverse (I_op f_q)
    have hsol : (ContinuousLinearMap.id ℝ C_ab -
        I_op.comp (ContinuousMap.applyContinuousLinearMap linFwd_c)) w = I_op f_q := by
      dsimp only [w]; rw [← hDG_inr]; exact hG_inv.self_apply_inverse (I_op f_q)
    have hweq := eq_shiftFwdSol_of_id_sub_integral_applyCLM hab linFwd_c f_q w hsol b hb_mem
    have hf₀ : Continuous (fun t ↦ extIcc hab.le (derivWithin η₀ (Icc a b)) t -
        ⟪extIcc hab.le (derivWithin η₀ (Icc a b)) t, vExt t⟫ • vExt t) := by
      have h := continuous_extIcc hab.le (hη₀.continuousOn_derivWithin hu (by simp))
      have hv' := continuous_extIcc hab.le hv.continuousOn
      exact h.sub ((h.inner (𝕜 := ℝ) hv').smul hv')
    have hfvec : ∀ i : Fin d, Continuous (fun t ↦ extIcc hab.le (derivWithin (ηvec i) (Icc a b)) t -
        ⟪extIcc hab.le (derivWithin (ηvec i) (Icc a b)) t, vExt t⟫ • vExt t) := fun i ↦ by
      have h := continuous_extIcc hab.le ((hηvec i).continuousOn_derivWithin hu (by simp))
      have hv' := continuous_extIcc hab.le hv.continuousOn
      exact h.sub ((h.inner (𝕜 := ℝ) hv').smul hv')
    have hM := continuous_linFwdOp
      (continuous_extIcc hab.le (hx.continuousOn_derivWithin hu (by simp)))
      (continuous_extIcc hab.le hv.continuousOn)
    let g0 : ℝ → BikeSpace n := fun t ↦ extIcc hab.le (derivWithin η₀ (Icc a b)) t -
      ⟪extIcc hab.le (derivWithin η₀ (Icc a b)) t, vExt t⟫ • vExt t
    let gi : Fin d → ℝ → BikeSpace n := fun i t ↦
      extIcc hab.le (derivWithin (ηvec i) (Icc a b)) t -
        ⟪extIcc hab.le (derivWithin (ηvec i) (Icc a b)) t, vExt t⟫ • vExt t
    have hsum_cont : ∀ (s : Finset (Fin d)),
        Continuous (fun t ↦ ∑ i ∈ s, q.2 i • gi i t) := fun s ↦
      continuousOn_univ.mp (continuousOn_sum fun i _ ↦ (hfvec i).continuousOn.const_smul (q.2 i))
    have hsum_shift : ∀ (s : Finset (Fin d)), ∀ t ∈ Icc a b,
        shiftFwdSol (linFwdOp x'Ext vExt) a (fun u ↦ ∑ i ∈ s, q.2 i • gi i u) t =
          ∑ i ∈ s, q.2 i • shiftFwdSol (linFwdOp x'Ext vExt) a (gi i) t := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro t ht; simp only [Finset.sum_empty]
        exact (shiftFwdSol_eq_of_hasDerivWithinAt hab hM continuous_const
          (w := fun _ ↦ (0 : BikeSpace n)) rfl
          (fun u _ ↦ (hasDerivWithinAt_const u (Icc a b) (0 : BikeSpace n)).congr_deriv
            (by simp)) t ht).symm
      | @insert a' s' ha' ih =>
        intro t ht; simp only [Finset.sum_insert ha']
        rw [shiftFwdSol_add hab hM (f₁ := fun u ↦ q.2 a' • gi a' u)
          ((hfvec a').const_smul (q.2 a')) (hsum_cont s') t ht,
          shiftFwdSol_smul hab hM (q.2 a') (hfvec a') t ht, ih t ht]
    have hfg_eq : (fun s ↦ f_q (pI s)) = fun s ↦ q.1 • g0 s + ∑ i : Fin d, q.2 i • gi i s := by
      funext s
      have hvs : v_c (pI s) = vExt s := rfl
      change (L_X q) (pI s) - ⟪(L_X q) (pI s), v_c (pI s)⟫ • v_c (pI s) = _
      rw [hLX q s, hvs]
      have hInn_eq : ⟪q.1 • extIcc hab.le (derivWithin η₀ (Icc a b)) s +
          ∑ i, q.2 i • extIcc hab.le (derivWithin (ηvec i) (Icc a b)) s, vExt s⟫ • vExt s =
          (q.1 * ⟪extIcc hab.le (derivWithin η₀ (Icc a b)) s, vExt s⟫) • vExt s +
          ∑ i, (q.2 i * ⟪extIcc hab.le (derivWithin (ηvec i) (Icc a b)) s, vExt s⟫) • vExt s := by
        rw [inner_add_left, real_inner_smul_left, sum_inner, add_smul, Finset.sum_smul]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
      rw [hInn_eq]; simp only [g0, gi, smul_sub, smul_smul, Finset.sum_sub_distrib]; abel
    rw [neg_apply, ContinuousLinearMap.comp_apply, ← map_neg, hV_deriv_val q]
    have hlin_eq : (fun s ↦ linFwd_c (pI s)) = linFwdOp x'Ext vExt := funext fun s ↦ by
      simp only [linFwd_c, ContinuousMap.coe_mk, linFwdOp, x'Ext, vExt,
        extIcc_of_mem hab.le (pI s).2 _]; rfl
    change w ⟨b, hb_mem⟩ = _
    rw [hweq, hlin_eq, hfg_eq,
      shiftFwdSol_add hab hM (f₁ := fun s ↦ q.1 • g0 s)
        (hf₀.const_smul q.1) (hsum_cont Finset.univ) b hb_mem,
      shiftFwdSol_smul hab hM q.1 hf₀ b hb_mem, hsum_shift Finset.univ b hb_mem]

/-- Implicit-function construction of constrained endpoint-preserving bicycle variations. -/
lemma bikeODE_ift_variation {n d : ℕ} {a b : ℝ} (hab : a < b)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    (hx : ContDiffOn ℝ 2 x (Icc a b))
    (hv : ContDiffOn ℝ 2 (fun t ↦ (v t : BikeSpace n)) (Icc a b))
    (hb : IsBicyclePathOn x v (Icc a b))
    (bK : OrthonormalBasis (Fin d) ℝ (ℝ ∙ (v b : BikeSpace n))ᗮ)
    (η₀ : ℝ → BikeSpace n) (hη₀ : ContDiffOn ℝ 2 η₀ (Icc a b)) (hη₀a : η₀ a = 0) (hη₀b : η₀ b = 0)
    (ηvec : Fin d → ℝ → BikeSpace n)
    (hηvec : ∀ i, ContDiffOn ℝ 2 (ηvec i) (Icc a b) ∧ ηvec i a = 0 ∧ ηvec i b = 0)
    (hηvec_hit : ∀ i, shiftFwdSol (linFwdOp (extIcc hab.le (derivWithin x (Icc a b)))
      (extIcc hab.le (fun u ↦ (v u : BikeSpace n)))) a
      (fun t ↦ extIcc hab.le (derivWithin (ηvec i) (Icc a b)) t -
        ⟪extIcc hab.le (derivWithin (ηvec i) (Icc a b)) t,
          extIcc hab.le (fun u ↦ (v u : BikeSpace n)) t⟫ •
        extIcc hab.le (fun u ↦ (v u : BikeSpace n)) t) b = (bK i : BikeSpace n)) :
    ∃ (δ : ℝ) (_ : 0 < δ) (α : ℝ → EuclideanSpace ℝ (Fin d))
      (V : ℝ → ℝ → BikeSphere n),
      let X := fun ε t ↦ x t + ε • η₀ t + ∑ i, α ε i • ηvec i t
      ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2) (Ioo (-δ) δ ×ˢ Icc a b) ∧
      ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (V p.1 p.2 : BikeSpace n)) (Ioo (-δ) δ ×ˢ Icc a b) ∧
      (∀ t ∈ Icc a b, X 0 t = x t ∧ V 0 t = v t) ∧
      (∀ ε ∈ Ioo (-δ) δ, IsBicyclePathOn (X ε) (V ε) (Icc a b)) ∧
      (∀ ε ∈ Ioo (-δ) δ, X ε a = x a ∧ X ε b = x b ∧ V ε a = v a ∧ V ε b = v b) ∧
      α 0 = 0 ∧ ContDiffOn ℝ 1 α (Ioo (-δ) δ) ∧
      (∀ i, HasDerivAt (fun ε ↦ α ε i)
        (-⟪(bK i : BikeSpace n), shiftFwdSol (linFwdOp (extIcc hab.le (derivWithin x (Icc a b)))
          (extIcc hab.le (fun u ↦ (v u : BikeSpace n)))) a
          (fun t ↦ extIcc hab.le (derivWithin η₀ (Icc a b)) t -
            ⟪extIcc hab.le (derivWithin η₀ (Icc a b)) t,
              extIcc hab.le (fun u ↦ (v u : BikeSpace n)) t⟫ •
            extIcc hab.le (fun u ↦ (v u : BikeSpace n)) t) b⟫) 0) := by
  classical
  let K : Submodule ℝ (BikeSpace n) := (ℝ ∙ (v b : BikeSpace n))ᗮ
  let P := ℝ × EuclideanSpace ℝ (Fin d)
  let C_ab := C(Icc a b, BikeSpace n)
  let pI : ℝ → Icc a b := fun t ↦ Set.projIcc a b hab.le t
  let ha_mem : a ∈ Icc a b := left_mem_Icc.2 hab.le
  let hb_mem : b ∈ Icc a b := right_mem_Icc.2 hab.le
  let hu := uniqueDiffOn_Icc hab
  let mkC : ∀ {f : ℝ → BikeSpace n}, ContinuousOn f (Icc a b) → C_ab := fun {f} hf ↦
    ⟨fun t : Icc a b ↦ f t, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let x'c : C_ab := mkC (hx.continuousOn_derivWithin hu (by simp))
  let η'₀ : C_ab := mkC (hη₀.continuousOn_derivWithin hu (by simp))
  let η'_vec : Fin d → C_ab := fun i ↦ mkC ((hηvec i).1.continuousOn_derivWithin hu (by simp))
  let L_X : P →L[ℝ] C_ab :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).smulRight η'₀ +
    ∑ i : Fin d, ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))).smulRight (η'_vec i)
  let X'c : P → C_ab := fun q ↦ x'c + L_X q
  let x'Ext := extIcc hab.le (derivWithin x (Icc a b))
  let vExt := extIcc hab.le (fun u ↦ (v u : BikeSpace n))
  obtain ⟨V_imp, D_V, hV_self, hV_c2, hV_strict, hV_ev, hDV_b⟩ :=
    bikeODE_ift_param hab hx hv hb η₀ hη₀ ηvec (fun i ↦ (hηvec i).1)
  let ev_b : C_ab →L[ℝ] BikeSpace n :=
    { toLinearMap :=
        { toFun := fun g ↦ g ⟨b, hb_mem⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
      cont := continuous_eval_const (⟨b, hb_mem⟩ : Icc a b) }
  let T_proj : BikeSpace n →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (bK.repr : K →L[ℝ] EuclideanSpace ℝ (Fin d)).comp K.orthogonalProjectionOnto
  let Φ_end : P → EuclideanSpace ℝ (Fin d) := fun q ↦ T_proj (ev_b (V_imp q) - (v b : BikeSpace n))
  have hΦ_c2 : ContDiffAt ℝ 2 Φ_end (0, 0) :=
    (T_proj.contDiff.comp
      ((ev_b.contDiff.comp (contDiff_id (E := C_ab))).sub contDiff_const)).contDiffAt.comp
      (0, 0) hV_c2
  have hDΦ_val : ∀ q : P, T_proj (ev_b (D_V q)) =
      T_proj (q.1 • shiftFwdSol (linFwdOp x'Ext vExt) a
        (fun t ↦ extIcc hab.le (derivWithin η₀ (Icc a b)) t -
          ⟪extIcc hab.le (derivWithin η₀ (Icc a b)) t, vExt t⟫ • vExt t) b +
        ∑ i : Fin d, q.2 i • (bK i : BikeSpace n)) := by
    intro q
    change T_proj (D_V q ⟨b, hb_mem⟩) = _
    rw [hDV_b q]
    congr 2; apply Finset.sum_congr rfl; intro i _; congr 1; exact hηvec_hit i
  have hΦ_strict : HasStrictFDerivAt Φ_end (T_proj.comp (ev_b.comp D_V)) (0, 0) :=
    (T_proj.hasStrictFDerivAt.comp _ (ev_b.hasStrictFDerivAt.sub_const _)).comp (0, 0) hV_strict
  have hDΦ_inr : fderiv ℝ Φ_end (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [hΦ_strict.hasFDerivAt.fderiv]; ext α_v i
    change (T_proj (ev_b (D_V (0, α_v)))) i = α_v i
    rw [hDΦ_val (0, α_v)]
    have h0v : (0 : ℝ) • shiftFwdSol (linFwdOp x'Ext vExt) a
        (fun t ↦ extIcc hab.le (derivWithin η₀ (Icc a b)) t -
          ⟪extIcc hab.le (derivWithin η₀ (Icc a b)) t, vExt t⟫ • vExt t) b = 0 := zero_smul _ _
    rw [h0v, zero_add]
    have hmem : (∑ j : Fin d, α_v j • (bK j : BikeSpace n)) ∈ K :=
      Submodule.sum_mem K fun j _ ↦ K.smul_mem (α_v j) (bK j).2
    have hsum : (⟨∑ j : Fin d, α_v j • (bK j : BikeSpace n), hmem⟩ : K) = bK.repr.symm α_v := by
      rw [← bK.sum_repr_symm α_v]; ext1; simp
    change (bK.repr (K.orthogonalProjectionOnto (∑ j : Fin d, α_v j • (bK j : BikeSpace n)))) i =
      α_v i
    rw [show K.orthogonalProjectionOnto (∑ j : Fin d, α_v j • (bK j : BikeSpace n)) =
        bK.repr.symm α_v from by
      rw [← hsum]; exact K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩]
    exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) (bK.repr.apply_symm_apply α_v)
  have hΦ_inv : (fderiv ℝ Φ_end (0, 0) ∘L
      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))).IsInvertible := by
    rw [hDΦ_inr]
    exact ContinuousLinearMap.isInvertible_equiv
      (f := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)))
  let α := hΦ_c2.implicitFunction (by simp) hΦ_inv
  have hα_0 : α 0 = 0 := hΦ_c2.implicitFunction_apply_self _ _
  have hα_c2 : ContDiffAt ℝ 2 α 0 := hΦ_c2.contDiffAt_implicitFunction (by simp) hΦ_inv
  have hα_strict := hΦ_c2.hasStrictFDerivAt_implicitFunction (by simp) hΦ_inv
  have hα_ev : ∀ᶠ ε in 𝓝 0, Φ_end (ε, α ε) = Φ_end (0, 0) :=
    hΦ_c2.eventually_apply_implicitFunction _ _
  have hV_ev' : ∀ᶠ ε in 𝓝 0, ∀ t : Icc a b,
      let X'q : ℝ → BikeSpace n := fun s ↦
        extIcc hab.le (derivWithin x (Icc a b)) s +
          ε • extIcc hab.le (derivWithin η₀ (Icc a b)) s +
          ∑ i, α ε i • extIcc hab.le (derivWithin (ηvec i) (Icc a b)) s
      V_imp (ε, α ε) t = (v a : BikeSpace n) + ∫ s in a..(t : ℝ),
        (X'q s - ⟪X'q s, V_imp (ε, α ε) (pI s)⟫ • V_imp (ε, α ε) (pI s)) := by
    have h1 := (continuousAt_id.prodMk hα_c2.continuousAt).tendsto
    rw [id, hα_0] at h1
    exact h1.eventually hV_ev
  have hV_ball : ∀ᶠ ε in 𝓝 0, ‖V_imp (ε, α ε) ⟨b, hb_mem⟩ - (v b : BikeSpace n)‖ < 1 := by
    have hV0 : ContinuousAt V_imp (0, α 0) := by rw [hα_0]; exact hV_c2.continuousAt
    have hcomp : ContinuousAt (fun ε : ℝ ↦ V_imp (ε, α ε)) 0 :=
      ContinuousAt.comp (g := V_imp) (f := fun ε : ℝ ↦ (ε, α ε)) hV0
        (continuousAt_id.prodMk hα_c2.continuousAt)
    have hc : ContinuousAt (fun ε : ℝ ↦ ‖V_imp (ε, α ε) ⟨b, hb_mem⟩ - (v b : BikeSpace n)‖) 0 :=
      ((ev_b.continuous.continuousAt.comp hcomp).sub continuousAt_const).norm
    refine hc.eventually (IsOpen.mem_nhds isOpen_Iio ?_)
    simp only [hα_0, hV_self ⟨b, hb_mem⟩, sub_self, norm_zero]
    exact zero_lt_one
  obtain ⟨u₁, hu₁, hα_on⟩ := hα_c2.contDiffOn (le_refl 2) (by simp)
  obtain ⟨u₂, hu₂, hV_on⟩ := hV_c2.contDiffOn (le_refl 2) (by simp)
  have hu₂' : ∀ᶠ ε in 𝓝 0, (ε, α ε) ∈ u₂ := by
    have h1 := (continuousAt_id.prodMk hα_c2.continuousAt).tendsto
    rw [id, hα_0] at h1
    exact h1.eventually hu₂
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((Filter.eventually_iff.mpr hu₁).and (hu₂'.and (hα_ev.and (hV_ev'.and hV_ball))))
  have hIoo : ∀ ε ∈ Ioo (-δ) δ, ε ∈ Metric.ball (0 : ℝ) δ := fun ε hε ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]; exact hε
  let U := Ioo (-δ) δ
  have hU : IsOpen U := isOpen_Ioo
  have hα_U : ContDiffOn ℝ 2 α U := hα_on.mono fun ε hε ↦ (hball (hIoo ε hε)).1
  let V_path : ℝ → C_ab := fun ε ↦ V_imp (ε, α ε)
  have hVp_U : ContDiffOn ℝ 2 V_path U :=
    hV_on.comp (contDiffOn_id.prodMk hα_U) fun ε hε ↦ (hball (hIoo ε hε)).2.1
  have hLX : ∀ (q : P) (s : ℝ), (L_X q) (pI s) =
      q.1 • extIcc hab.le (derivWithin η₀ (Icc a b)) s +
        ∑ i : Fin d, q.2 i • extIcc hab.le (derivWithin (ηvec i) (Icc a b)) s := fun q s ↦ by
    let ev_s : C_ab →+ BikeSpace n :=
      { toFun := fun f ↦ f (pI s), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hq : L_X q = q.1 • η'₀ + ∑ i : Fin d, q.2 i • η'_vec i := by
      dsimp only [L_X]; rw [add_apply, sum_apply]; rfl
    have hsum_ev := map_sum ev_s (fun i : Fin d ↦ q.2 i • η'_vec i) Finset.univ
    change ev_s (L_X q) = _; rw [hq, map_add, hsum_ev]; rfl
  have hVp_int_Xc : ∀ ε ∈ U, ∀ t : Icc a b,
      V_path ε t = (v a : BikeSpace n) + ∫ s in a..(t : ℝ),
        (X'c (ε, α ε) (pI s) - ⟪X'c (ε, α ε) (pI s), V_path ε (pI s)⟫ • V_path ε (pI s)) := by
    intro ε hε t
    have h0 := (hball (hIoo ε hε)).2.2.2.1 t
    refine h0.trans (congrArg ((v a : BikeSpace n) + ·)
      (intervalIntegral.integral_congr fun s _ ↦ ?_))
    have hX' : X'c (ε, α ε) (pI s) = extIcc hab.le (derivWithin x (Icc a b)) s +
        ε • extIcc hab.le (derivWithin η₀ (Icc a b)) s +
        ∑ i, α ε i • extIcc hab.le (derivWithin (ηvec i) (Icc a b)) s := by
      have hx'_s : x'c (pI s) = extIcc hab.le (derivWithin x (Icc a b)) s := rfl
      change x'c (pI s) + (L_X (ε, α ε)) (pI s) = _
      rw [hx'_s, hLX (ε, α ε) s]; abel
    dsimp only [V_path]; rw [← hX']
  have hnorm_U : ∀ ε ∈ U, ∀ t : Icc a b, ‖V_path ε t‖ = 1 := fun ε hε ↦
    norm_eq_one_of_bikeODE_integral hab (X'c (ε, α ε)) (V_path ε) (v a) (hVp_int_Xc ε hε)
  let V : ℝ → ℝ → BikeSphere n := fun ε t ↦
    if ht : ε ∈ U ∧ t ∈ Icc a b then ⟨V_path ε ⟨t, ht.2⟩,
      Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact hnorm_U ε ht.1 ⟨t, ht.2⟩)⟩ else v t
  let X : ℝ → ℝ → BikeSpace n := fun ε t ↦ x t + ε • η₀ t + ∑ i, α ε i • ηvec i t
  have hV_coe : ∀ ε ∈ U, ∀ t ∈ Icc a b, (V ε t : BikeSpace n) = V_path ε (pI t) :=
    fun ε hε t ht ↦ by
      dsimp only [V]
      split_ifs with h
      · simp [pI, Set.projIcc_of_mem hab.le ht]
      · exact absurd ⟨hε, ht⟩ h
  have hX_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2) (U ×ˢ Icc a b) := by
    have h1 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ x p.2 + p.1 • η₀ p.2) (U ×ˢ Icc a b) :=
      (hx.comp contDiffOn_snd Set.mapsTo_snd_prod).add
        (contDiffOn_fst.smul (hη₀.comp contDiffOn_snd Set.mapsTo_snd_prod))
    have h2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ ∑ i, α p.1 i • ηvec i p.2) (U ×ˢ Icc a b) :=
      ContDiffOn.sum fun i _ ↦
        (((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).contDiff.comp_contDiffOn
          (hα_U.comp contDiffOn_fst Set.mapsTo_fst_prod)).smul
          ((hηvec i).1.comp contDiffOn_snd Set.mapsTo_snd_prod))
    exact h1.add h2
  let X'p : ℝ → ℝ → BikeSpace n := fun ε t ↦ X'c (ε, α ε) (pI t)
  let I_op : C_ab →L[ℝ] C_ab := ContinuousMap.intervalIntegralOperator a b hab.le
  let g_c : ℝ → C_ab := fun ε ↦
    X'c (ε, α ε) - cSmul (cInner (X'c (ε, α ε)) (V_path ε)) (V_path ε)
  have hg_c_c2 : ContDiffOn ℝ 2 g_c U := by
    have hXc : ContDiffOn ℝ 2 (fun ε ↦ X'c (ε, α ε)) U :=
      contDiffOn_const.add ((L_X.contDiff (n := 2)).comp_contDiffOn (contDiffOn_id.prodMk hα_U))
    exact contDiffOn_cInner_cSmul hXc hVp_U
  let g_fun : ℝ → ℝ → BikeSpace n := fun ε t ↦ g_c ε (pI t)
  have hpI_c : Continuous pI := continuous_projIcc
  have hg_cont : ContinuousOn (Function.uncurry g_fun) (U ×ˢ Icc a b) :=
    continuous_eval.comp_continuousOn
      ((hg_c_c2.continuousOn.comp continuousOn_fst Set.mapsTo_fst_prod).prodMk
        (hpI_c.continuousOn.comp continuousOn_snd Set.mapsTo_snd_prod))
  have hVp_int : ∀ ε ∈ U, ∀ t : Icc a b,
      V_path ε t = (v a : BikeSpace n) + ∫ s in a..(t : ℝ), g_fun ε (pI s : ℝ) := by
    intro ε hε t
    refine (hVp_int_Xc ε hε t).trans (congrArg ((v a : BikeSpace n) + ·)
      (intervalIntegral.integral_congr fun s _ ↦ Eq.symm ?_))
    dsimp only [g_fun, g_c, pI]
    rw [Set.projIcc_of_mem hab.le (Set.projIcc a b hab.le s).2,
      ContinuousMap.coe_sub, Pi.sub_apply, cSmul_apply, cInner_apply]
  have hV_c1 := contDiffOn_one_eval_of_contDiffOn_integral hU hab (hVp_U.of_le (by simp))
    contDiffOn_const hg_cont hVp_int
  have hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g_fun) (U ×ˢ Icc a b) := by
    have hX'1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ X'p p.1 p.2) (U ×ˢ Icc a b) := by
      have h_eq : EqOn (fun p : ℝ × ℝ ↦ X'p p.1 p.2)
          (fun p : ℝ × ℝ ↦ derivWithin x (Icc a b) p.2 + p.1 • derivWithin η₀ (Icc a b) p.2 +
            ∑ i, α p.1 i • derivWithin (ηvec i) (Icc a b) p.2) (U ×ˢ Icc a b) := by
        rintro ⟨ε, t⟩ ⟨_, ht⟩
        have hx'_t : x'c (pI t) = derivWithin x (Icc a b) t := by
          change derivWithin x (Icc a b) (pI t : ℝ) = _
          rw [show (pI t : ℝ) = t from congrArg Subtype.val (Set.projIcc_of_mem hab.le ht)]
        change x'c (pI t) + (L_X (ε, α ε)) (pI t) = _
        rw [hx'_t, hLX (ε, α ε) t]
        simp only [extIcc_of_mem hab.le ht]; abel
      refine (((hx.derivWithin hu le_rfl).comp contDiffOn_snd Set.mapsTo_snd_prod).add
        (contDiffOn_fst.smul ((hη₀.derivWithin hu le_rfl).comp contDiffOn_snd
          Set.mapsTo_snd_prod)) |>.add (ContDiffOn.sum fun i _ ↦
        (((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).contDiff.comp_contDiffOn
          ((hα_U.of_le (by simp)).comp contDiffOn_fst Set.mapsTo_fst_prod)).smul
          (((hηvec i).1.derivWithin hu le_rfl).comp contDiffOn_snd
            Set.mapsTo_snd_prod)))).congr h_eq
    have hV1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ V_path p.1 (pI p.2)) (U ×ˢ Icc a b) := hV_c1.1
    exact (hX'1.sub ((hX'1.inner ℝ hV1).smul hV1)).congr fun ⟨ε, t⟩ ⟨_, ht⟩ ↦ by
      dsimp only [Function.uncurry, g_fun, g_c, X'p]
      rw [ContinuousMap.coe_sub, Pi.sub_apply, cSmul_apply, cInner_apply]; rfl
  have hVp_der_int : ∀ ε ∈ U, ∀ t : Icc a b,
      (deriv V_path ε) t = (0 : BikeSpace n) +
        ∫ s in a..(t : ℝ), (deriv g_c ε) (pI s) := fun ε hε t ↦ by
    have hgd := ((hg_c_c2.of_le (by simp)).differentiableOn one_ne_zero ε hε).differentiableAt
      (hU.mem_nhds hε) |>.hasDerivAt
    have hvd : HasDerivAt V_path (I_op (deriv g_c ε)) ε := by
      let const_va : C_ab := ContinuousMap.const (Icc a b) (v a : BikeSpace n)
      have h := (I_op.hasFDerivAt.comp_hasDerivAt ε hgd).const_add const_va
      refine h.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hε) fun ε' hε' ↦ ?_)
      refine ContinuousMap.ext fun s ↦ ?_
      rw [ContinuousMap.coe_add, Pi.add_apply, ContinuousMap.const_apply]
      dsimp only [I_op, g_c]
      rw [Function.comp_apply, ContinuousMap.intervalIntegralOperator_apply]
      refine (hVp_int_Xc ε' hε' s).trans (congrArg ((v a : BikeSpace n) + ·)
        (intervalIntegral.integral_congr fun y _ ↦ ?_))
      rw [ContinuousMap.coe_sub, Pi.sub_apply, cSmul_apply, cInner_apply]
    rw [hvd.deriv, zero_add]; exact ContinuousMap.intervalIntegralOperator_apply a b hab.le _ t
  let dg_fun : ℝ → ℝ → BikeSpace n := fun ε t ↦ (deriv g_c ε) (pI t)
  have hder_cont : ContinuousOn (Function.uncurry dg_fun) (U ×ˢ Icc a b) :=
    continuous_eval.comp_continuousOn
      (((hg_c_c2.continuousOn_deriv_of_isOpen hU (by simp : (1 : ℕ∞ω) ≤ 2)).comp
          continuousOn_fst Set.mapsTo_fst_prod).prodMk
        (hpI_c.continuousOn.comp continuousOn_snd Set.mapsTo_snd_prod))
  have hder_int : ∀ ε ∈ U, ∀ t : Icc a b,
      (deriv V_path ε) t = (0 : BikeSpace n) + ∫ s in a..(t : ℝ), dg_fun ε (pI s : ℝ) :=
    fun ε hε t ↦ (hVp_der_int ε hε t).trans (congrArg ((0 : BikeSpace n) + ·)
      (intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [dg_fun, pI]; rw [Set.projIcc_of_mem hab.le (Set.projIcc a b hab.le s).2]))
  have hder_c1 := (contDiffOn_one_eval_of_contDiffOn_integral hU hab
    (hVp_U.deriv_of_isOpen hU le_rfl) contDiffOn_const hder_cont hder_int).1
  have hV_c2_eval := contDiffOn_two_eval_of_contDiffOn_integral hU hab (hVp_U.of_le (by simp))
    contDiffOn_const hg_c1 hVp_int hder_c1
  refine ⟨δ, hδ, α, V, hX_c2, hV_c2_eval.congr fun ⟨ε, t⟩ ⟨hε, ht⟩ ↦ hV_coe ε hε t ht,
    fun t ht ↦ ⟨by dsimp only [X]; simp [hα_0], Subtype.ext (by
      rw [hV_coe 0 (by simp [U, hδ]) t ht]; dsimp only [V_path]
      rw [hα_0, hV_self,
        show (pI t : ℝ) = t from congrArg Subtype.val (Set.projIcc_of_mem hab.le ht)])⟩,
    fun ε hε ↦ ?_, fun ε hε ↦ ?_, hα_0, hα_U.of_le (by simp), fun i ↦ ?_⟩
  · have hVc : ContDiffOn ℝ 1 (fun t ↦ V_path ε (pI t)) (Icc a b) :=
      (hV_c2_eval.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun t ht ↦ ⟨hε, ht⟩
    have hVc' : ContDiffOn ℝ 1 (fun t ↦ (V ε t : BikeSpace n)) (Icc a b) :=
      hVc.congr fun t ht ↦ hV_coe ε hε t ht
    have hXc : ContDiffOn ℝ 1 (X ε) (Icc a b) :=
      ((hX_c2.of_le (by simp)).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun t ht ↦ ⟨hε, ht⟩)
    rw [isBicyclePathOn_iff]; refine ⟨hXc, hVc', fun t ht ↦ ?_⟩
    have hg_ε : Continuous (fun s ↦ g_c ε (pI s)) :=
      (g_c ε).continuous.comp continuous_projIcc
    have hVd : HasDerivWithinAt (fun u ↦ (V ε u : BikeSpace n)) (g_c ε (pI t)) (Icc a b) t :=
      (((hg_ε.integral_hasStrictDerivAt a t).hasDerivAt.const_add (v a : BikeSpace n)
        ).hasDerivWithinAt (s := Icc a b)).congr
        (fun u hu' ↦ by rw [hV_coe ε hε u hu', hVp_int ε hε (pI u)]
                        simp [g_fun, pI, Set.projIcc_of_mem hab.le hu'])
        (by rw [hV_coe ε hε t ht, hVp_int ε hε (pI t)]
            simp [g_fun, pI, Set.projIcc_of_mem hab.le ht])
    have hXd : derivWithin (X ε) (Icc a b) t = X'c (ε, α ε) (pI t) := by
      have hd := (((hx.differentiableOn (by simp) t ht).hasDerivWithinAt.add
        ((hη₀.differentiableOn (by simp) t ht).hasDerivWithinAt.const_smul ε)).add
        (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦
          ((hηvec i).1.differentiableOn (by simp) t ht).hasDerivWithinAt.const_smul
            (α ε i))).derivWithin (hu t ht)
      have hx'_t : x'c (pI t) = derivWithin x (Icc a b) t := by
        change derivWithin x (Icc a b) (pI t : ℝ) = _
        rw [show (pI t : ℝ) = t from congrArg Subtype.val (Set.projIcc_of_mem hab.le ht)]
      rw [show derivWithin (X ε) (Icc a b) t =
        derivWithin x (Icc a b) t + ε • derivWithin η₀ (Icc a b) t +
          ∑ i, α ε i • derivWithin (ηvec i) (Icc a b) t from hd]
      change _ = x'c (pI t) + (L_X (ε, α ε)) (pI t)
      rw [hx'_t, hLX (ε, α ε) t]
      simp only [extIcc_of_mem hab.le ht]; abel
    rw [hVd.derivWithin (hu t ht), hXd]
    dsimp only [g_c]; rw [ContinuousMap.coe_sub, Pi.sub_apply, cSmul_apply, cInner_apply,
      hV_coe ε hε t ht]
  · have hVa : V ε a = v a := Subtype.ext (by
      rw [hV_coe ε hε a ha_mem,
        show pI a = ⟨a, ha_mem⟩ from Set.projIcc_of_mem hab.le ha_mem,
        hVp_int ε hε ⟨a, ha_mem⟩, intervalIntegral.integral_same, add_zero])
    have hVb : V ε b = v b := Subtype.ext <| by
      have hΦ0 : Φ_end (ε, α ε) = 0 := by
        have h := (hball (hIoo ε hε)).2.2.1
        have h0 : Φ_end (0, 0) = 0 := by
          change T_proj (V_imp (0, 0) ⟨b, hb_mem⟩ - (v b : BikeSpace n)) = 0
          rw [hV_self ⟨b, hb_mem⟩, sub_self, map_zero]
        rwa [h0] at h
      have hproj0 : K.orthogonalProjectionOnto (V_path ε ⟨b, hb_mem⟩ - (v b : BikeSpace n)) = 0 :=
        bK.repr.injective (by simpa [Φ_end, T_proj, ev_b, V_path] using hΦ0)
      have hmemK : V_path ε ⟨b, hb_mem⟩ - (v b : BikeSpace n) ∈ Kᗮ :=
        K.orthogonalProjectionOnto_eq_zero_iff.mp hproj0
      rw [Submodule.orthogonal_orthogonal] at hmemK
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmemK
      have hnorm : ‖V_path ε ⟨b, hb_mem⟩‖ = 1 := hnorm_U ε hε ⟨b, hb_mem⟩
      have hvnorm : ‖(v b : BikeSpace n)‖ = 1 := norm_bikeSphere_coe (v b)
      have hdiff : ‖V_path ε ⟨b, hb_mem⟩ - (v b : BikeSpace n)‖ < 1 :=
        (hball (hIoo ε hε)).2.2.2.2
      have hV_eq : V_path ε ⟨b, hb_mem⟩ = (s + 1) • (v b : BikeSpace n) := by
        rw [add_smul, one_smul, hs]; abel
      have hs1 : |s + 1| = 1 := by
        simpa [hV_eq, norm_smul, Real.norm_eq_abs, hvnorm] using hnorm
      rcases abs_eq zero_le_one |>.mp hs1 with h1 | h1
      · rw [hV_coe ε hε b hb_mem]; simp [pI, hV_eq, h1]
      · exfalso
        have h2 : ‖V_path ε ⟨b, hb_mem⟩ - (v b : BikeSpace n)‖ = 2 := by
          rw [hV_eq, h1, neg_one_smul, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul,
            Real.norm_eq_abs, abs_of_pos two_pos, hvnorm, mul_one]
        linarith
    exact ⟨by dsimp only [X]; simp [hη₀a, fun i ↦ (hηvec i).2.1],
      by dsimp only [X]; simp [hη₀b, fun i ↦ (hηvec i).2.2], hVa, hVb⟩
  · have hα_der : HasDerivAt α (-(fderiv ℝ Φ_end (0, 0) ∘L
        ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin d))) 1) 0 := by
      have h := hα_strict.hasFDerivAt.hasDerivAt
      rw [hDΦ_inr, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_comp] at h
      exact h
    have hi_der := (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hα_der
    refine hi_der.congr_deriv ?_
    rw [map_neg, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, hΦ_strict.hasFDerivAt.fderiv]
    change -(T_proj (ev_b (D_V (1, 0)))) i = _
    rw [hDΦ_val (1, 0)]
    simp only [one_smul, PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    let w0 := shiftFwdSol (linFwdOp x'Ext vExt) a (fun t ↦
      extIcc hab.le (derivWithin η₀ (Icc a b)) t -
        ⟪extIcc hab.le (derivWithin η₀ (Icc a b)) t, vExt t⟫ • vExt t) b
    have hw0_mem : w0 ∈ K := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      refine shiftFwdSol_inner_eq_zero hab hb ?_ (fun t ht ↦ ?_) b hb_mem
      · have h := continuous_extIcc hab.le (hη₀.continuousOn_derivWithin hu (by simp))
        have hv' := continuous_extIcc hab.le hv.continuousOn
        exact h.sub ((h.inner (𝕜 := ℝ) hv').smul hv')
      · dsimp only [vExt]; simp only [extIcc_of_mem hab.le ht]
        rw [inner_sub_left, real_inner_smul_left, inner_bikeSphere_self, mul_one, sub_self]
    simp only [T_proj, ContinuousLinearMap.comp_apply]
    rw [K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w0, hw0_mem⟩]
    change -(bK.repr ⟨w0, hw0_mem⟩ i) = _
    rw [bK.repr_apply_apply]
    rfl


end

end Papers.arxiv_2208_11242
