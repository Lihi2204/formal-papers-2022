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

import PaperLib.Analysis.ODE.AnalyticSystem

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Gronwall

/-!
# Kirchhoff Rods, Killing Magnetic Geodesics, and Signed Frenet–Serret Frames

Section 2.2 (Theorem 1(b)–(c) and the Section 1 Kirchhoff rod energy remark) of Gil Bor,
Connor Jackman, and Serge Tabachnikov, *"Bicycling geodesics are Kirchhoff rods"*
(`arXiv:2208.11242`, `DOI: 10.1088/1361-6544/acd613`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): (1) `lemma:bc`, (2) real-analyticity, (3) Killing magnetic
equivalence (`eq:mag_geod`, Theorem 1(c)), (4) global analytic signed Frenet–Serret frames
(`rmrk:FS`), (5) `eq:pconst`, `bikeGeodesicODE` (Theorem 1(b)), and the `eq:rods1` erratum.
-/

namespace Papers.arxiv_2208_11242

open Filter MeasureTheory Set InnerProductGeometry
open scoped ContDiff EuclideanSpace RealInnerProductSpace Topology

public section

/-! ### 1. Basic Hamiltonian Identities and `lemma:bc` (`main.tex:489-530`) -/

section LemmaBC

private lemma eq_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ t : ℝ, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t 0

private lemma eq_line_of_hasDerivAt_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {u : E} (hf : ∀ t : ℝ, HasDerivAt f u t) (t : ℝ) : f t = f 0 + t • u :=
  sub_eq_zero.mp <| by
    simpa using eq_const_of_hasDerivAt_zero (fun s ↦ ((hf s).fun_sub ((hasDerivAt_const s
      (f 0)).fun_add ((hasDerivAt_id s).smul_const u))).congr_deriv (by simp)) t

private lemma norm_cross3_le (u v : EuclideanR3) : ‖cross3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_cross3_sq, mul_pow]; linarith [sq_nonneg ⟪u, v⟫]

private lemma eq_inner_smul_of_abs_inner_eq_norm {u w : EuclideanR3}
    (hw : ‖w‖ = 1) (h : |⟪u, w⟫| = ‖u‖) : u = ⟪u, w⟫ • w := by
  suffices ‖u - ⟪u, w⟫ • w‖ ^ 2 = 0 from
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this))
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw, real_inner_comm u w]
  linear_combination -(by rw [← sq_abs, h] : ⟪u, w⟫ ^ 2 = ‖u‖ ^ 2)

private lemma hasDerivAt_cos_sin_comb (u₁ u₂ : EuclideanR3) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos s • u₁ + Real.sin s • u₂)
      (-Real.sin t • u₁ + Real.cos t • u₂) t := by
  simpa [neg_smul] using
    ((Real.hasDerivAt_cos t).smul_const u₁).fun_add ((Real.hasDerivAt_sin t).smul_const u₂)

private lemma hasDerivAt_neg_sin_cos_comb (u₁ u₂ : EuclideanR3) (t : ℝ) :
    HasDerivAt (fun s ↦ -Real.sin s • u₁ + Real.cos s • u₂)
      (-(Real.cos t • u₁ + Real.sin t • u₂)) t :=
  ((((Real.hasDerivAt_sin t).fun_neg).smul_const u₁).fun_add
    ((Real.hasDerivAt_cos t).smul_const u₂)).congr_deriv (by simp only [neg_smul]; abel)

private lemma inner_deriv_eq_zero_of_norm_eq_one {f : ℝ → EuclideanR3} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hev : ∀ᶠ u in 𝓝 t, ‖f u‖ = 1) : ⟪f t, deriv f t⟫ = 0 := by
  have h1 := hf.hasDerivAt.norm_sq.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    (hev.mono fun u hu ↦ by dsimp only; rw [hu, one_pow]))
  linarith [real_inner_comm (f t) (deriv f t)]

private lemma continuousOn_eq_const_of_sq_eq_one {s : Set ℝ} (hp : IsPreconnected s)
    {φ : ℝ → ℝ} (hc : ContinuousOn φ s) (hsq : ∀ t ∈ s, φ t ^ 2 = 1) {t₀ : ℝ}
    (ht₀ : t₀ ∈ s) : ∀ t ∈ s, φ t = φ t₀ := by
  let S : Set s := { u : s | φ u = φ t₀ }
  have hφ := continuousOn_iff_continuous_domRestrict.mp hc
  have hS_op : IsOpen S := (show S = { u : s | φ u ≠ -φ t₀ } from Set.ext fun u ↦ by
    rcases sq_eq_one_iff.mp (hsq u u.2) with h | h <;>
      rcases sq_eq_one_iff.mp (hsq t₀ ht₀) with h0 | h0 <;> simp [S, h, h0] <;> norm_num) ▸
    (isClosed_eq hφ continuous_const).isOpen_compl
  have : PreconnectedSpace s := Subtype.preconnectedSpace hp; have huniv : S = univ :=
    IsClopen.eq_univ ⟨isClosed_eq hφ continuous_const, hS_op⟩ ⟨⟨t₀, ht₀⟩, rfl⟩
  intro t ht; simpa [S] using (by rw [huniv]; trivial : (⟨t, ht⟩ : s) ∈ S)

private lemma inner_lin2 {u v : EuclideanR3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪a₁ • u + b₁ • v, a₂ • u + b₂ • v⟫ = a₁ * a₂ + b₁ * b₂ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, hv, huv, (real_inner_comm u v).trans huv]; ring

private lemma inner_frame3_sub {T N B : EuclideanR3} (hf : IsRightHandedFrame3 T N B)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪a₁ • T - b₁ • N - c₁ • B, a₂ • T - b₂ • N - c₂ • B⟫ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hf.inner_t_t, hf.inner_t_n, hf.inner_t_b, hf.inner_n_t, hf.inner_n_n, hf.inner_n_b,
    hf.inner_b_t, hf.inner_b_n, hf.inner_b_b]; ring

private lemma unitCircle_props {x : ℝ → EuclideanR3} {c u₁ u₂ : EuclideanR3}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : ⟪u₁, u₂⟫ = 0)
    (hxt : ∀ t, x t = c + Real.cos t • u₁ + Real.sin t • u₂) (t : ℝ) :
    deriv x t = -Real.sin t • u₁ + Real.cos t • u₂ ∧ ‖deriv x t‖ = 1 ∧
      ⟪deriv x t, Real.cos t • u₁ + Real.sin t • u₂⟫ = 0 ∧
      HasDerivAt (deriv x) (-(Real.cos t • u₁ + Real.sin t • u₂)) t := by
  have hdx s : deriv x s = -Real.sin s • u₁ + Real.cos s • u₂ := by simpa using
    (((hasDerivAt_const s c).fun_add (hasDerivAt_cos_sin_comb u₁ u₂ s)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by rw [hxt y, add_assoc])).deriv
  refine ⟨hdx t, (sq_eq_one_iff.mp <| by
    rw [hdx t, ← real_inner_self_eq_norm_sq, inner_lin2 hu₁ hu₂ hu₁₂]
    linear_combination Real.sin_sq_add_cos_sq t).resolve_right
    (by linarith [norm_nonneg (deriv x t)]), by rw [hdx t, inner_lin2 hu₁ hu₂ hu₁₂]; ring,
    (hasDerivAt_neg_sin_cos_comb u₁ u₂ t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only; rw [hdx s])⟩

/-- Along any solution `(x, v, p, r)` of `IsNormalBikeHam`, `p` is constant. -/
theorem isNormalBikeHam_p_const {n : ℕ} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) (t : ℝ) : p t = p 0 :=
  eq_const_of_hasDerivAt_zero (fun s ↦ ((isNormalBikeHam_iff.mp h).2.2.2.2 s).2.2.2.2.1) t

/-- Along any solution `(x, v, p, r)` of `IsNormalBikeHam`, `deriv x t = p t + r t`. -/
theorem isNormalBikeHam_deriv_x {n : ℕ} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) (t : ℝ) : deriv x t = p t + r t :=
  ((isNormalBikeHam_iff.mp h).2.2.2.2 t).2.2.1.deriv

/-- **Lemma `lemma:bc` (i)** (`main.tex:491`): along `eq:ham` in `ℝ³`, `b = p · (v × x')` is
constant. -/
theorem isNormalBikeHam_b_const {x v p r : ℝ → EuclideanR3} (h : IsNormalBikeHam x v p r)
    (t : ℝ) :
    tripleProduct3 (p t) (v t) (deriv x t) = tripleProduct3 (p 0) (v 0) (deriv x 0) := by
  have htp s : tripleProduct3 (p s) (v s) (deriv x s) = ⟪p s, cross3 (v s) (r s)⟫ := by
    rw [isNormalBikeHam_deriv_x h s, tripleProduct3_add_right, tripleProduct3_self_outer,
      zero_add, tripleProduct3_def]
  rw [htp t, htp 0]; exact eq_const_of_hasDerivAt_zero (fun s ↦ by
    obtain ⟨_, _, _, hv_d, hp_d, hr_d⟩ := (isNormalBikeHam_iff.mp h).2.2.2.2 s
    refine (hp_d.inner ℝ (hasDerivAt_cross3 hv_d hr_d)).congr_deriv ?_
    rw [inner_zero_left, add_zero, cross3_sub_left, cross3_add_left, cross3_self, add_zero,
      cross3_smul_left, cross3_sub_right, cross3_smul_right, cross3_smul_right, cross3_self,
      smul_zero, sub_zero, sub_add_cancel, inner_self_cross3]) t

private lemma norm_cross3_le_one_of_unit {u w : EuclideanR3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ‖cross3 u w‖ ≤ 1 :=
  have hsq : ‖cross3 u w‖ ^ 2 ≤ 1 := by rw [norm_cross3_sq, hu, hw]; linarith [sq_nonneg ⟪u, w⟫]
  by nlinarith [norm_nonneg (cross3 u w)]

/-- **Lemma `lemma:bc` (ii), inequality** (`main.tex:493`): for unit-speed `eq:ham` in `ℝ³`,
`|b| ≤ ‖p‖`. -/
theorem abs_b_le_norm_p_of_isNormalBikeHam {x v p r : ℝ → EuclideanR3}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1) :
    |tripleProduct3 (p 0) (v 0) (deriv x 0)| ≤ ‖p 0‖ :=
  tripleProduct3_def _ _ _ ▸ (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right
    (norm_nonneg _)
    (norm_cross3_le_one_of_unit ((isNormalBikeHam_iff.mp h).2.2.2.2 0).1 (hspd 0)))

private lemma unitCircle_u1_eq_v0 {x v : ℝ → EuclideanR3} {u₁ u₂ : EuclideanR3}
    (hxt : ∀ t, x t = (x 0 - v 0) + Real.cos t • u₁ + Real.sin t • u₂) : u₁ = v 0 := by
  have h0 := hxt 0; simp only [Real.cos_zero, one_smul, Real.sin_zero, zero_smul] at h0
  simpa [sub_sub_cancel] using (congrArg (· - (x 0 - v 0)) h0).symm

/-- If `(x, v, p, r)` solves `IsNormalBikeHam` with unit speed and `x` traces a unit circle
around `x 0 - v 0`, then `∀ t, x t - v t = x 0 - v 0`. -/
theorem back_const_of_isNormalBikeHam_isUnitCircleTrack {x v p r : ℝ → EuclideanR3}
    (h : IsNormalBikeHam x v p r) (hcirc : IsUnitCircleTrack x (x 0 - v 0)) :
    ∀ t : ℝ, x t - v t = x 0 - v 0 := fun t ↦ by
  obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂, hxt⟩ := isUnitCircleTrack_iff.mp hcirc
  let w s := Real.cos s • u₁ + Real.sin s • u₂; let z s := v s - w s
  have hup s := unitCircle_props hu₁ hu₂ hu₁₂ hxt s
  have hpt := (isNormalBikeHam_iff.mp h).2.2.2.2
  have hdz s : HasDerivAt z (-⟪deriv x s, z s⟫ • v s) s := by
    have hd := (hpt s).2.2.2.1; rw [← show ⟪deriv x s, v s⟫ = ⟪v s, p s⟫ by
      rw [isNormalBikeHam_deriv_x h s, inner_add_left, (hpt s).2.1, add_zero, real_inner_comm],
      ← isNormalBikeHam_deriv_x h s] at hd
    refine (hd.fun_sub ((hup s).1 ▸ hasDerivAt_cos_sin_comb u₁ u₂ s)).congr_deriv ?_
    rw [show ⟪deriv x s, z s⟫ = ⟪deriv x s, v s⟫ by simp [z, w, inner_sub_right, (hup s).2.2.1],
      neg_smul]; abel
  have hzt0 := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (K := 1) (a := min 0 t)
    (b := max 0 t) (c := 0) (fun s _ ↦ (hdz s).hasDerivWithinAt) (fun s _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, (hpt s).1, mul_one, one_mul]
      simpa [(hup s).2.1] using abs_real_inner_le_norm (deriv x s) (z s))
    ⟨min_le_left _ _, le_max_left _ _⟩ (by simp [z, w, unitCircle_u1_eq_v0 hxt]) t
    ⟨min_le_right _ _, le_max_right _ _⟩
  rw [hxt t, sub_eq_zero.mp hzt0]; simp only [w]; abel

/-- **Lemma `lemma:bc` (ii), equality** (`main.tex:493`): for unit-speed `eq:ham` in `ℝ³`,
`|b| = ‖p‖` iff `x` is a unit circle around `x 0 - v 0` with fixed back wheel. -/
theorem abs_b_eq_norm_p_iff_isUnitCircleTrack {x v p r : ℝ → EuclideanR3}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1) :
    |tripleProduct3 (p 0) (v 0) (deriv x 0)| = ‖p 0‖ ↔
      IsUnitCircleTrack x (x 0 - v 0) ∧ ∀ t : ℝ, x t - v t = x 0 - v 0 := by
  have hpt := (isNormalBikeHam_iff.mp h).2.2.2.2; have hp_c := isNormalBikeHam_p_const h
  have hdx := isNormalBikeHam_deriv_x h; constructor
  · intro hb_eq
    have horth t : ⟪v t, p t⟫ = 0 ∧ ⟪p t, deriv x t⟫ = 0 := by
      by_cases hp0 : p 0 = 0; · simp [hp_c t, hp0]
      have hb_t : |⟪p t, cross3 (v t) (deriv x t)⟫| = ‖p t‖ := by
        rw [← tripleProduct3_def, isNormalBikeHam_b_const h t, hp_c t, hb_eq]
      have hcol := eq_inner_smul_of_abs_inner_eq_norm
        (le_antisymm (norm_cross3_le_one_of_unit (hpt t).1 (hspd t))
          ((mul_le_mul_iff_right₀ (hp_c t ▸ norm_pos_iff.mpr hp0)).mp <| by
            simpa [hb_t] using abs_real_inner_le_norm (p t) (cross3 (v t) (deriv x t)))) hb_t
      exact ⟨by rw [hcol, real_inner_smul_right, inner_self_cross3, mul_zero],
        by rw [hcol, real_inner_smul_left, inner_cross3_right_self, mul_zero]⟩
    have hback t : x t - v t = x 0 - v 0 := eq_const_of_hasDerivAt_zero (fun s ↦
      ((hpt s).2.2.1.fun_sub (by simpa [(horth s).1] using (hpt s).2.2.2.1)).congr_deriv
        (sub_self _)) t
    have hdr t : HasDerivAt r (-v t) t := by
      have hrrp : ⟪r t, r t + p t⟫ = 1 := by
        rw [add_comm (r t), ← hdx t, eq_sub_of_add_eq' (hdx t).symm, inner_sub_left,
          real_inner_self_eq_norm_sq, hspd t, (horth t).2]; ring
      simpa [(horth t).1, hrrp] using (hpt t).2.2.2.2.2
    have hddx t : HasDerivAt (deriv x) (-v t) t := (((hpt t).2.2.2.2.1.fun_add
      (hdr t)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp only; rw [hdx s])
      ).congr_deriv (by simp)
    have hdv t : HasDerivAt v (deriv x t) t := by
      have hd := (hpt t).2.2.2.1; rwa [(horth t).1, zero_smul, sub_zero, ← hdx t] at hd
    let w t := Real.cos t • v 0 + Real.sin t • deriv x 0
    have hE t : ‖v t - w t‖ ^ 2 +
        ‖deriv x t - (-Real.sin t • v 0 + Real.cos t • deriv x 0)‖ ^ 2 = 0 :=
      (eq_const_of_hasDerivAt_zero (fun s ↦ (((hdv s).fun_sub
        (hasDerivAt_cos_sin_comb _ _ s)).norm_sq.fun_add (((hddx s).fun_sub
        (hasDerivAt_neg_sin_cos_comb _ _ s)).congr_deriv (by
          rw [show -v s - -(Real.cos s • v 0 + Real.sin s • deriv x 0) = -(v s - w s) by
            dsimp [w]; abel])).norm_sq).congr_deriv
        (by rw [inner_neg_right, real_inner_comm (v s - w s)]; ring)) t).trans (by simp)
    have hv_eq t : v t = w t := sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp
      (by linarith [hE t, sq_nonneg ‖v t - w t‖,
        sq_nonneg ‖deriv x t - (-Real.sin t • v 0 + Real.cos t • deriv x 0)‖])
    refine ⟨isUnitCircleTrack_iff.mpr ⟨v 0, deriv x 0, (hpt 0).1, hspd 0, by
      rw [hdx 0, inner_add_right, real_inner_comm (r 0) (v 0), (hpt 0).2.1, (horth 0).1,
        add_zero], fun t ↦ by
      have := congrArg (· + v t) (hback t); simp only [sub_add_cancel] at this
      rw [this, hv_eq t]; simp only [w]; abel⟩, hback⟩
  · rintro ⟨hcirc, _⟩; have hback := back_const_of_isNormalBikeHam_isUnitCircleTrack h hcirc
    obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂, hxt⟩ := isUnitCircleTrack_iff.mp hcirc
    have hup t := unitCircle_props hu₁ hu₂ hu₁₂ hxt t
    have hv_eq t : v t = Real.cos t • u₁ + Real.sin t • u₂ := by
      simpa [sub_sub_cancel, hxt t, add_assoc] using congrArg (x t - ·) (hback t)
    have hvp0 t : ⟪v t, p 0⟫ = 0 := by
      have h1 := (((hasDerivAt_cos_sin_comb u₁ u₂ t).congr_of_eventuallyEq (Eventually.of_forall
        fun s ↦ by dsimp only; rw [hv_eq s])).congr_deriv (hup t).1.symm).unique (hpt t).2.2.2.1
      rw [← hdx t, hp_c t] at h1
      exact (smul_eq_zero.mp (by simpa using (congrArg (deriv x t - ·) h1).symm :
        ⟪v t, p 0⟫ • v t = 0)).resolve_right fun h0 ↦ by have hn := (hpt t).1; simp [h0] at hn
    have hfr := (isRightHandedFrame3_iff u₁ u₂ (cross3 u₁ u₂)).mpr ⟨hu₁, hu₂, hu₁₂, rfl⟩
    have hp_exp := hfr.eq_inner_smul_add (p 0)
    rw [show ⟪u₁, p 0⟫ = 0 by simpa [hv_eq 0] using hvp0 0, show ⟪u₂, p 0⟫ = 0 by
      simpa [hv_eq (Real.pi / 2)] using hvp0 (Real.pi / 2), zero_smul, zero_smul, zero_add,
      zero_add] at hp_exp
    rw [tripleProduct3_def, ← unitCircle_u1_eq_v0 hxt, ← show u₂ = deriv x 0 by
      simpa using (hup 0).1.symm, real_inner_comm]; conv_rhs => rw [hp_exp]
    rw [norm_smul, hfr.norm_b, mul_one, Real.norm_eq_abs]

/-- **Remark (`main.tex:528-530`)**: unit-speed `eq:ham` in `ℝ³` with `p 0 = 0` traces a unit
circle around `x 0 - v 0` with fixed back wheel. -/
theorem isUnitCircleTrack_of_isNormalBikeHam_p_zero {x v p r : ℝ → EuclideanR3}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1) (hp0 : p 0 = 0) :
    IsUnitCircleTrack x (x 0 - v 0) ∧ ∀ t : ℝ, x t - v t = x 0 - v 0 :=
  (abs_b_eq_norm_p_iff_isUnitCircleTrack h hspd).mp (by simp [tripleProduct3_def, hp0])

/-- **Lemma `lemma:bc` (iii)** (`main.tex:495`): a unit-speed straight-line solution of `eq:ham`
in `ℝ³` has `b = 0` and `‖p 0‖ = 1`. -/
theorem b_eq_zero_and_norm_p_eq_one_of_line {x v p r : ℝ → EuclideanR3}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hline : ∀ t : ℝ, deriv (deriv x) t = 0) :
    tripleProduct3 (p 0) (v 0) (deriv x 0) = 0 ∧ ‖p 0‖ = 1 := by
  have hham := isNormalBikeHam_iff.mp h; have hpt := hham.2.2.2.2
  have hp_c := isNormalBikeHam_p_const h; have hdx := isNormalBikeHam_deriv_x h
  have hdr_zero t : HasDerivAt r 0 t := by
    have hdiff : Differentiable ℝ (deriv x) := funext hdx ▸
      (hham.2.2.1.differentiable one_ne_zero).add (hham.2.2.2.1.differentiable one_ne_zero)
    exact ((((hdiff t).hasDerivAt.congr_deriv (hline t)).fun_sub (hpt t).2.2.2.2.1
      ).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp only; rw [hdx s]; abel)
      ).congr_deriv (by simp)
  have hr_c := eq_const_of_hasDerivAt_zero hdr_zero
  have hr0 : r 0 = 0 := by
    by_contra hr_ne
    have hvp t : ⟪v t, p t⟫ = 0 := by
      have hd := congrArg (⟪·, r t⟫) ((hpt t).2.2.2.2.2.unique (hdr_zero t))
      simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        (real_inner_comm _ _).trans (hpt t).2.1, mul_zero, sub_zero, inner_zero_left] at hd
      rw [hr_c t] at hd
      exact (mul_eq_zero.mp hd).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hr_ne))
    have hv_lin := eq_line_of_hasDerivAt_const fun t ↦ by
      have hv_d := (hpt t).2.2.2.1
      rwa [hvp t, zero_smul, sub_zero, ← hdx t, hdx t, hp_c t, hr_c t, ← hdx 0] at hv_d
    have hcs := abs_le.mp <| by
      simpa [(hpt 0).1, hspd 0] using abs_real_inner_le_norm (v 0) (deriv x 0)
    have h3 : ‖v 3‖ ^ 2 = 1 + 6 * ⟪v 0, deriv x 0⟫ + 9 := by
      rw [hv_lin 3, norm_add_sq_real, (hpt 0).1, norm_smul, Real.norm_eq_abs, hspd 0,
        real_inner_smul_right, abs_of_pos (by norm_num)]; ring
    rw [(hpt 3).1, one_pow] at h3; linarith [hcs.1]
  have hp_dx : p 0 = deriv x 0 := by have h0 := hdx 0; rw [hr0, add_zero] at h0; exact h0.symm
  exact ⟨by rw [hp_dx, tripleProduct3_self_outer], by rw [hp_dx, hspd 0]⟩

/-- **Lemma `lemma:bc` (iv)** (`main.tex:497-505`): unit-speed solutions of `eq:ham` in `ℝ³`
iff `T' = T × K`, `v' = T - (v · p) v` (`T = x'`, `K = r × v`, `p' = 0`). -/
theorem isNormalBikeHam_unitSpeed_iff_Tv3 {x v p r : ℝ → EuclideanR3} :
    (IsNormalBikeHam x v p r ∧ ∀ t : ℝ, ‖deriv x t‖ = 1) ↔
      ContDiff ℝ 1 x ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 r ∧
      ∀ t : ℝ, let T := deriv x; let K := fun s ↦ cross3 (r s) (v s)
        ‖T t‖ = 1 ∧ ‖v t‖ = 1 ∧ ⟪r t, v t⟫ = 0 ∧ T t = p t + r t ∧ HasDerivAt p 0 t ∧
        HasDerivAt T (cross3 (T t) (K t)) t ∧ HasDerivAt v (T t - ⟪v t, p t⟫ • v t) t := by
  have hbac t (hrv : ⟪r t, v t⟫ = 0) (hdx : deriv x t = p t + r t) :
      cross3 (deriv x t) (cross3 (r t) (v t)) = ⟪v t, p t⟫ • r t - ⟪r t, r t + p t⟫ • v t := by
    rw [cross3_cross3_right, hdx, inner_add_left, hrv, add_zero, real_inner_comm (p t) (v t),
      inner_add_left, inner_add_right, real_inner_comm (p t) (r t), add_comm ⟪p t, r t⟫]
  constructor
  · rintro ⟨h, hspd⟩; have hham := isNormalBikeHam_iff.mp h; have hdx := isNormalBikeHam_deriv_x h
    refine ⟨hham.1, hham.2.1, hham.2.2.1, hham.2.2.2.1, fun t ↦ ?_⟩
    obtain ⟨hvt, hrv, _, hv_d, hp_d, hr_d⟩ := hham.2.2.2.2 t
    exact ⟨hspd t, hvt, hrv, hdx t, hp_d, ((hp_d.fun_add hr_d).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only; rw [hdx s])).congr_deriv
      (by rw [zero_add, ← hbac t hrv (hdx t)]), by simpa [hdx t] using hv_d⟩
  · rintro ⟨hx, hv, hp, hr, hsys⟩
    refine ⟨isNormalBikeHam_iff.mpr ⟨hx, hv, hp, hr, fun t ↦ ?_⟩, fun t ↦ (hsys t).1⟩
    obtain ⟨_, hvt, hrv, hdx_t, hp_d, hT_d, hv_d⟩ := hsys t
    exact ⟨hvt, hrv, by rw [← hdx_t]; exact (hx.differentiable one_ne_zero t).hasDerivAt,
      by simpa [hdx_t] using hv_d, hp_d, ((hT_d.fun_sub hp_d).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; rw [(hsys s).2.2.2.1]; abel)).congr_deriv
        (by rw [sub_zero, hbac t hrv hdx_t])⟩

end LemmaBC

/-! ### 2. Real-Analyticity of Normal Hamiltonian Solutions (`main.tex:603`) -/

section Analyticity

private noncomputable def bikeHamRHS (n : ℕ)
    (z : BikeSpace n × BikeSpace n × BikeSpace n × BikeSpace n) :
    BikeSpace n × BikeSpace n × BikeSpace n × BikeSpace n :=
  (z.2.2.1 + z.2.2.2, z.2.2.1 + z.2.2.2 - ⟪z.2.1, z.2.2.1⟫ • z.2.1, 0,
    ⟪z.2.1, z.2.2.1⟫ • z.2.2.2 - ⟪z.2.2.2, z.2.2.2 + z.2.2.1⟫ • z.2.1)

private lemma contDiff_bikeHamRHS (n : ℕ) : ContDiff ℝ ω (bikeHamRHS n) :=
  let E := BikeSpace n × BikeSpace n × BikeSpace n × BikeSpace n
  have hv : ContDiff ℝ ω (fun z : E ↦ z.2.1) := contDiff_fst.comp contDiff_snd
  have hp : ContDiff ℝ ω (fun z : E ↦ z.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hr : ContDiff ℝ ω (fun z : E ↦ z.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  (hp.add hr).prodMk (((hp.add hr).sub ((hv.inner ℝ hp).smul hv)).prodMk (contDiff_const.prodMk
    (((hv.inner ℝ hp).smul hr).sub ((hr.inner ℝ (hr.add hp)).smul hv))))

/-- Every solution `(x, v, p, r)` of `IsNormalBikeHam` in `ℝ^n` is real-analytic on `ℝ`. -/
theorem isNormalBikeHam_analytic {n : ℕ} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) : AnalyticOnNhd ℝ x univ ∧ AnalyticOnNhd ℝ v univ ∧
      AnalyticOnNhd ℝ p univ ∧ AnalyticOnNhd ℝ r univ :=
  have hZ : AnalyticOnNhd ℝ (fun t ↦ (x t, v t, p t, r t)) univ := fun t _ ↦
    (ODE.analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc (P := bikeHamRHS n)
      (a := t - 1) (b := t + 1) (fun s _ ↦
        let ⟨_, _, hx_d, hv_d, hp_d, hr_d⟩ := (isNormalBikeHam_iff.mp h).2.2.2.2 s
        (hx_d.prodMk (hv_d.prodMk (hp_d.prodMk hr_d))).hasDerivWithinAt)
      (fun s _ ↦ (contDiff_bikeHamRHS n).analyticOnNhd _ (mem_univ _)))
      t ⟨by linarith, by linarith⟩
  let hZa t := hZ t (mem_univ t)
  ⟨fun t _ ↦ analyticAt_fst.comp (hZa t),
    fun t _ ↦ analyticAt_fst.comp (analyticAt_snd.comp (hZa t)),
    fun t _ ↦ analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp (hZa t))),
    fun t _ ↦ analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp (hZa t)))⟩

/-- Every global solution `(x, v, p, r)` of `IsNormalBikeHam` is `C^k` for every `k`. -/
theorem isNormalBikeHam_contDiff {n : ℕ} {k : WithTop ℕ∞} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) :
    ContDiff ℝ k x ∧ ContDiff ℝ k v ∧ ContDiff ℝ k p ∧ ContDiff ℝ k r :=
  let ⟨hx, hv, hp, hr⟩ := isNormalBikeHam_analytic h
  ⟨hx.contDiff, hv.contDiff, hp.contDiff, hr.contDiff⟩

end Analyticity

/-! ### 3. Killing Magnetic Field Equivalence (`eq:mag_geod`, Theorem 1(c), `main.tex:533-589`)
-/

section KillingMagnetic

/-- Sign identity `b = -⟪x'₀ × v₀, p₀⟫` (`main.tex:265, 543`). -/
theorem b_eq_neg_inner_cross3_p (x : ℝ → EuclideanR3) (v : ℝ → BikeSphere 3)
    (p₀ : EuclideanR3) : tripleProduct3 p₀ (v 0 : EuclideanR3) (deriv x 0) =
      -⟪cross3 (deriv x 0) (v 0 : EuclideanR3), p₀⟫ := by
  rw [tripleProduct3_def, real_inner_comm, cross3_anticomm, inner_neg_left]

/-- Magnetic parameter `δ = -b / ‖p₀‖^2` (`main.tex:543`). -/
theorem delta_eq_neg_b_div_norm_sq (x : ℝ → EuclideanR3) (v : ℝ → BikeSphere 3)
    (p₀ : EuclideanR3) : ⟪cross3 (deriv x 0) (v 0 : EuclideanR3), p₀⟫ / ‖p₀‖ ^ 2 =
      -tripleProduct3 p₀ (v 0 : EuclideanR3) (deriv x 0) / ‖p₀‖ ^ 2 := by
  rw [b_eq_neg_inner_cross3_p, neg_neg]

private lemma hasDerivAt_K_of_isNormalBikeHam {x v p r : ℝ → EuclideanR3}
    (h : IsNormalBikeHam x v p r) (t : ℝ) :
    HasDerivAt (fun s ↦ cross3 (r s) (v s)) (cross3 (deriv x t) (p 0)) t := by
  obtain ⟨_, _, _, hv_d, _, hr_d⟩ := (isNormalBikeHam_iff.mp h).2.2.2.2 t
  refine (hasDerivAt_cross3 hr_d hv_d).congr_deriv ?_
  rw [cross3_sub_left, cross3_smul_left, cross3_smul_left, cross3_self, smul_zero, sub_zero,
    cross3_sub_right, cross3_add_right, cross3_self, add_zero, cross3_smul_right,
    isNormalBikeHam_deriv_x h t, isNormalBikeHam_p_const h t, cross3_add_left, cross3_self,
    zero_add]; abel

private lemma killingMagField_at_zero (x : ℝ → EuclideanR3) (v : ℝ → BikeSphere 3)
    {p₀ : EuclideanR3} (hp₀ : p₀ ≠ 0) :
    let x₁ := backCurve x v 0 +
      ‖p₀‖ ^ (-2 : ℤ) • cross3 (cross3 (deriv x 0) (v 0 : EuclideanR3)) p₀
    let δ := ⟪cross3 (deriv x 0) (v 0 : EuclideanR3), p₀⟫ / ‖p₀‖ ^ 2
    killingMagField x₁ p₀ δ (x 0) = cross3 (deriv x 0 - p₀) (v 0 : EuclideanR3) := by
  intro x₁ δ; rw [killingMagField_apply, show x 0 - x₁ = (v 0 : EuclideanR3) -
      ‖p₀‖ ^ (-2 : ℤ) • cross3 (cross3 (deriv x 0) (v 0 : EuclideanR3)) p₀ by
      dsimp [x₁]; rw [backCurve_apply]; abel, cross3_sub_left, cross3_smul_left,
    cross3_cross3_left, real_inner_self_eq_norm_sq, smul_sub, smul_smul, smul_smul, zpow_neg,
    zpow_two, ← sq, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp₀)), one_smul,
    ← div_eq_inv_mul, cross3_sub_left, cross3_anticomm (v 0 : EuclideanR3) p₀]; abel

private lemma hasDerivAt_killingMagField {x : ℝ → EuclideanR3} (hx : ContDiff ℝ 2 x)
    (x₁ p₀ : EuclideanR3) (δ t : ℝ) :
    HasDerivAt (fun s ↦ killingMagField x₁ p₀ δ (x s)) (cross3 (deriv x t) p₀) t :=
  ((hasDerivAt_cross3 (((hx.differentiable (by norm_num) t).hasDerivAt.fun_sub
    (hasDerivAt_const t x₁)).congr_deriv (sub_zero _)) (hasDerivAt_const t p₀)).fun_add
    (hasDerivAt_const t (δ • p₀))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp [killingMagField_apply]) |>.congr_deriv (by simp)

/-- **Proposition `eq:mag_geod` (`main.tex:533-547`)**: a unit-speed bicycle path `(x, v)` in
`ℝ³` extends to `IsNormalBikeHam x v p r` with `p 0 = p₀` (`p₀ ≠ 0`) iff
`⟪v 0, deriv x 0 - p₀⟫ = 0` and `IsKillingMagTrajectory x x₁ p₀ δ`. -/
theorem isNormalBikeHam_nonzero_p_iff_isKillingMagTrajectory
    {x : ℝ → EuclideanR3} {v : ℝ → BikeSphere 3} (hpath : IsUnitSpeedBicyclePath x v)
    {p₀ : EuclideanR3} (hp₀ : p₀ ≠ 0) :
    let x₁ := backCurve x v 0 +
      ‖p₀‖ ^ (-2 : ℤ) • cross3 (cross3 (deriv x 0) (v 0 : EuclideanR3)) p₀
    let δ := ⟪cross3 (deriv x 0) (v 0 : EuclideanR3), p₀⟫ / ‖p₀‖ ^ 2
    (∃ p r, IsNormalBikeHam x (fun t ↦ (v t : EuclideanR3)) p r ∧ p 0 = p₀) ↔
      ⟪(v 0 : EuclideanR3), deriv x 0 - p₀⟫ = 0 ∧ IsKillingMagTrajectory x x₁ p₀ δ := by
  intro x₁ δ; let vE t := (v t : EuclideanR3)
  have hpath' := isUnitSpeedBicyclePath_iff.mp hpath; have hbic := isBicyclePath_iff.mp hpath'.1
  constructor
  · rintro ⟨p, r, hham, hp_init⟩; have hham' := isNormalBikeHam_iff.mp hham
    have hdx t : deriv x t = p₀ + r t := by
      rw [isNormalBikeHam_deriv_x hham t, isNormalBikeHam_p_const hham t, hp_init]
    have hK_eq t : cross3 (r t) (vE t) = killingMagField x₁ p₀ δ (x t) := sub_left_inj.mp <|
      (eq_const_of_hasDerivAt_zero (fun s ↦ ((hasDerivAt_K_of_isNormalBikeHam hham s).fun_sub
        (hasDerivAt_cross3 ((hham'.2.2.2.2 s).2.2.1.congr_deriv
          (isNormalBikeHam_deriv_x hham s).symm) (hasDerivAt_const s p₀))).congr_deriv
        (by simp [hp_init])) t).trans <| by
        rw [eq_sub_of_add_eq' (hdx 0).symm, show cross3 (deriv x 0 - p₀) (vE 0) =
          killingMagField x₁ p₀ δ (x 0) from (killingMagField_at_zero x v hp₀).symm]
        simp only [killingMagField_apply, cross3_sub_left]; abel
    have hTv3 := (isNormalBikeHam_unitSpeed_iff_Tv3.mp ⟨hham, hpath'.2⟩).2.2.2.2
    exact ⟨by rw [← eq_sub_of_add_eq' (hdx 0).symm, real_inner_comm]; exact (hham'.2.2.2.2 0).2.1,
      isKillingMagTrajectory_iff.mpr ⟨(isNormalBikeHam_contDiff hham).1, fun t ↦ by
        rw [← hK_eq t]; exact (hTv3 t).2.2.2.2.2.1.deriv⟩⟩
  · rintro ⟨hinit, hmag⟩; obtain ⟨hx_cd, hmag_ode⟩ := isKillingMagTrajectory_iff.mp hmag
    let p (_ : ℝ) := p₀; let r t := deriv x t - p₀
    let W t := cross3 (r t) (vE t) - killingMagField x₁ p₀ δ (x t)
    have hdx_cd : ContDiff ℝ 1 (deriv x) := ContDiff.deriv' (n := 1) hx_cd
    have hr_d t : HasDerivAt r (deriv (deriv x) t) t :=
      ((hdx_cd.differentiable one_ne_zero t).hasDerivAt.fun_sub
        (hasDerivAt_const t p₀)).congr_deriv (sub_zero _)
    have hv_d t : HasDerivAt vE (deriv x t - ⟪deriv x t, vE t⟫ • vE t) t := by
      have hd := (hbic.2.1.differentiable one_ne_zero t).hasDerivAt; rwa [hbic.2.2 t] at hd
    have hW_d t : HasDerivAt W (-cross3 (cross3 (deriv x t) (W t)) (vE t)) t :=
      ((hasDerivAt_cross3 (hr_d t) (hv_d t)).fun_sub
        (hasDerivAt_killingMagField hx_cd x₁ p₀ δ t)).congr_deriv (by
          rw [hmag_ode t, cross3_sub_right (r t), cross3_smul_right,
            show cross3 (r t) (deriv x t) = cross3 (deriv x t) p₀ by
              dsimp [r]; rw [cross3_sub_left, cross3_self, zero_sub, cross3_anticomm, neg_neg],
            show killingMagField x₁ p₀ δ (x t) = cross3 (r t) (vE t) - W t by dsimp [W]; abel,
            cross3_sub_right (deriv x t), cross3_sub_left, cross3_cross3_left,
            inner_cross3_right_self, zero_smul, sub_zero]; abel)
    have hK_eq t : killingMagField x₁ p₀ δ (x t) = cross3 (r t) (vE t) := (sub_eq_zero.mp <|
      TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (K := 1) (a := min 0 t)
        (b := max 0 t) (c := 0) (fun s _ ↦ (hW_d s).hasDerivWithinAt) (fun s _ ↦ by
          rw [norm_neg, one_mul, ← mul_one ‖W s‖, ← norm_bikeSphere_coe (v s)]
          exact (norm_cross3_le _ _).trans (mul_le_mul_of_nonneg_right
            (by simpa [hpath'.2 s] using norm_cross3_le (deriv x s) (W s)) (norm_nonneg _)))
        ⟨min_le_left _ _, le_max_left _ _⟩
        (by dsimp [W, r]; rw [killingMagField_at_zero x v hp₀, sub_self]) t
        ⟨min_le_right _ _, le_max_right _ _⟩).symm
    have hrv t : ⟪r t, vE t⟫ = 0 := (eq_const_of_hasDerivAt_zero (fun s ↦
      ((hr_d s).inner ℝ (hv_d s)).congr_deriv (by
        rw [hmag_ode s, hK_eq s, cross3_cross3_right]; simp only [vE, inner_sub_right,
          inner_sub_left, real_inner_smul_right, real_inner_smul_left,
          inner_bikeSphere_self (v s), mul_one]; rw [real_inner_comm (r s) (deriv x s)]; ring))
      t).trans (by dsimp [r, vE]; rw [real_inner_comm]; exact hinit)
    refine ⟨p, r, isNormalBikeHam_iff.mpr
      ⟨hbic.1, hbic.2.1, contDiff_const, hdx_cd.sub contDiff_const, fun t ↦ ?_⟩, rfl⟩
    have hvp : ⟪deriv x t, vE t⟫ = ⟪vE t, p₀⟫ := by
      rw [show deriv x t = p₀ + r t by dsimp [r]; abel, inner_add_left, hrv t, add_zero,
        real_inner_comm]
    refine ⟨norm_bikeSphere_coe (v t), hrv t,
      by simpa [p, r] using (hbic.1.differentiable one_ne_zero t).hasDerivAt,
      by simpa [p, r, hvp] using hv_d t, hasDerivAt_const t p₀, (hr_d t).congr_deriv (by
        have hrr : ⟪deriv x t, r t⟫ = ⟪r t, r t + p₀⟫ := by
          dsimp [r]; rw [sub_add_cancel, real_inner_comm]
        rw [hmag_ode t, hK_eq t, cross3_cross3_right, hvp, hrr])⟩

/-- **Theorem 1(c)** (`main.tex:252-267, 533-589`): a unit-speed bicycle path `(x, v)` in `ℝ³`
solves `IsNormalBikeHam` iff `x` is a unit circle (`p 0 = 0`) or a Killing magnetic trajectory.
-/
theorem isNormalBikeHam_unitSpeed_iff_unitCircle_or_isKillingMagTrajectory
    {x : ℝ → EuclideanR3} {v : ℝ → BikeSphere 3} (hpath : IsUnitSpeedBicyclePath x v) :
    (∃ p r, IsNormalBikeHam x (fun t ↦ (v t : EuclideanR3)) p r) ↔
      (IsUnitCircleTrack x (backCurve x v 0) ∧ ∀ t : ℝ, backCurve x v t = backCurve x v 0) ∨
        (∃ p₀ : EuclideanR3, p₀ ≠ 0 ∧ ⟪(v 0 : EuclideanR3), deriv x 0 - p₀⟫ = 0 ∧
          IsKillingMagTrajectory x (backCurve x v 0 +
            ‖p₀‖ ^ (-2 : ℤ) • cross3 (cross3 (deriv x 0) (v 0 : EuclideanR3)) p₀)
            p₀ (⟪cross3 (deriv x 0) (v 0 : EuclideanR3), p₀⟫ / ‖p₀‖ ^ 2)) := by
  have hpath' := isUnitSpeedBicyclePath_iff.mp hpath; have hbic := isBicyclePath_iff.mp hpath'.1
  constructor
  · rintro ⟨p, r, hham⟩; by_cases hp0 : p 0 = 0
    · exact Or.inl <| by simpa [backCurve_apply] using
        isUnitCircleTrack_of_isNormalBikeHam_p_zero hham hpath'.2 hp0
    · exact Or.inr ⟨p 0, hp0,
        (isNormalBikeHam_nonzero_p_iff_isKillingMagTrajectory hpath hp0).mp ⟨p, r, hham, rfl⟩⟩
  · rintro (⟨hcirc, hback⟩ | ⟨p₀, hp₀, hinit, hmag⟩)
    · obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂, hxt⟩ := isUnitCircleTrack_iff.mp hcirc
      have hup t := unitCircle_props hu₁ hu₂ hu₁₂ hxt t
      have hv_eq t : (v t : EuclideanR3) = Real.cos t • u₁ + Real.sin t • u₂ := by
        simpa [backCurve_apply, sub_sub_cancel, hxt t, add_assoc] using
          congrArg (fun z ↦ x t - z) (hback t)
      refine ⟨0, deriv x, isNormalBikeHam_iff.mpr ⟨hbic.1, hbic.2.1, contDiff_const, by
        rw [show deriv x = fun t ↦ -Real.sin t • u₁ + Real.cos t • u₂ from
          funext fun t ↦ (hup t).1]
        exact (Real.contDiff_sin.neg.smul contDiff_const).add
          (Real.contDiff_cos.smul contDiff_const), fun t ↦ ?_⟩⟩
      have hrv : ⟪deriv x t, (v t : EuclideanR3)⟫ = 0 := by rw [hv_eq t]; exact (hup t).2.2.1
      have hv_d := (hbic.2.1.differentiable one_ne_zero t).hasDerivAt; rw [hbic.2.2 t] at hv_d
      refine ⟨norm_bikeSphere_coe (v t), hrv,
        by simpa using (hbic.1.differentiable one_ne_zero t).hasDerivAt,
        by simpa [hrv] using hv_d, hasDerivAt_const t 0, ?_⟩
      simpa [hrv, show ‖deriv x t‖ ^ 2 = 1 by rw [hpath'.2 t, one_pow], ← hv_eq t] using
        (hup t).2.2.2
    · exact let ⟨p, r, hham, _⟩ :=
        (isNormalBikeHam_nonzero_p_iff_isKillingMagTrajectory hpath hp₀).mpr ⟨hinit, hmag⟩
      ⟨p, r, hham⟩

end KillingMagnetic

/-! ### 4. Signed Frenet–Serret Frames and Inflection Points (`rmrk:FS`, `main.tex:598-617`) -/

section SignedFrenet

private abbrev FrameEq (N₁ B₁ N₂ B₂ : ℝ → EuclideanR3) (κ₁ τ₁ κ₂ τ₂ : ℝ → ℝ) (s : Set ℝ) :
    Prop := ∀ t ∈ s, N₁ t = N₂ t ∧ B₁ t = B₂ t ∧ κ₁ t = κ₂ t ∧ τ₁ t = τ₂ t

private lemma sf_mem {x T N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {s : Set ℝ}
    (hf : IsSignedFrenetFrameOn x T N B κ τ s) {t : ℝ} (ht : t ∈ s) :
    IsRightHandedFrame3 (T t) (N t) (B t) ∧ HasDerivWithinAt x (T t) s t ∧
      HasDerivWithinAt T (κ t • N t) s t ∧ HasDerivWithinAt N (-(κ t) • T t + τ t • B t) s t ∧
      HasDerivWithinAt B (-(τ t) • N t) s t := isSignedFrenetFrameOn_iff.mp hf t ht

private lemma isSignedFrenetFrameOn_mono {x T N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} (s₁ : Set ℝ)
    {s₂ : Set ℝ} (hf : IsSignedFrenetFrameOn x T N B κ τ s₂) (hsub : s₁ ⊆ s₂) :
    IsSignedFrenetFrameOn x T N B κ τ s₁ := isSignedFrenetFrameOn_iff.mpr fun _ ht ↦
  let ⟨f, a, b, c, d⟩ := sf_mem hf (hsub ht)
  ⟨f, a.mono hsub, b.mono hsub, c.mono hsub, d.mono hsub⟩

private lemma Ioo_sub_ball (t₀ δ : ℝ) : Ioo (t₀ - δ) (t₀ + δ) ⊆ Metric.ball t₀ δ := fun _ h ↦
  (Real.dist_eq _ _).trans_lt (abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)

private lemma sf_mono_Ioo (a₁ b₁ : ℝ) {x N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {a₂ b₂ : ℝ}
    (hf : IsSignedFrenetFrameOn x (deriv x) N B κ τ (Ioo a₂ b₂)) (ha : a₂ ≤ a₁)
    (hb : b₁ ≤ b₂) : IsSignedFrenetFrameOn x (deriv x) N B κ τ (Ioo a₁ b₁) :=
  isSignedFrenetFrameOn_mono (Ioo a₁ b₁) hf fun _ hu ↦ ⟨ha.trans_lt hu.1, hu.2.trans_le hb⟩

private lemma signedFrenet_at_of_eq_Ioo {x N B Nm Bm : ℝ → EuclideanR3} {κ τ κm τm : ℝ → ℝ}
    {s : Set ℝ} {a b c d t : ℝ} (ht : t ∈ Ioo a b) (hsub : Ioo a b ⊆ Ioo c d)
    (hf_m : IsSignedFrenetFrameOn x (deriv x) Nm Bm κm τm (Ioo c d))
    (hEq : FrameEq N B Nm Bm κ τ κm τm (Ioo a b)) :
    IsRightHandedFrame3 (deriv x t) (N t) (B t) ∧ HasDerivWithinAt x (deriv x t) s t ∧
      HasDerivWithinAt (deriv x) (κ t • N t) s t ∧ HasDerivWithinAt N (-(κ t) • deriv x t +
      τ t • B t) s t ∧ HasDerivWithinAt B (-(τ t) • N t) s t := by
  have hu := isOpen_Ioo.mem_nhds (hsub ht); have hv := isOpen_Ioo.mem_nhds ht
  obtain ⟨hfr, h1, h2, h3, h4⟩ := sf_mem hf_m (hsub ht); obtain ⟨e1, e2, e3, e4⟩ := hEq t ht
  rw [e1, e2, e3, e4]; exact ⟨hfr, (h1.hasDerivAt hu).hasDerivWithinAt,
    (h2.hasDerivAt hu).hasDerivWithinAt, ((h3.hasDerivAt hu).congr_of_eventuallyEq
      (Filter.mem_of_superset hv fun u h ↦ (hEq u h).1)).hasDerivWithinAt,
    ((h4.hasDerivAt hu).congr_of_eventuallyEq
      (Filter.mem_of_superset hv fun u h ↦ (hEq u h).2.1)).hasDerivWithinAt⟩

/-- **Frame sign-flip invariance** (`rmrk:FS`, `main.tex:601-602`): negating `(N, B, κ)` while
keeping `(T, τ)` preserves `IsSignedFrenetFrameOn`. -/
theorem isSignedFrenetFrameOn_neg_iff {x T N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {s : Set ℝ} :
    IsSignedFrenetFrameOn x T (-N) (-B) (-κ) τ s ↔ IsSignedFrenetFrameOn x T N B κ τ s :=
  let h1 {N' B' : ℝ → EuclideanR3} {κ' : ℝ → ℝ} (h : IsSignedFrenetFrameOn x T N' B' κ' τ s) :
      IsSignedFrenetFrameOn x T (-N') (-B') (-κ') τ s := isSignedFrenetFrameOn_iff.mpr fun t ht ↦
    let ⟨hf, hx_d, hT_d, hN_d, hB_d⟩ := sf_mem h ht
    let hf' := (isRightHandedFrame3_iff _ _ _).mp hf
    ⟨(isRightHandedFrame3_iff _ _ _).mpr ⟨hf'.1, by simpa using hf'.2.1,
      by simpa using hf'.2.2.1, by simp [hf'.2.2.2]⟩, hx_d,
      by simpa [neg_smul, smul_neg] using hT_d,
      hN_d.fun_neg.congr_deriv (by simp [neg_smul, smul_neg]; abel),
      hB_d.fun_neg.congr_deriv (by simp [neg_smul])⟩
  ⟨fun h ↦ by simpa only [neg_neg] using h1 h, h1⟩

/-- Global form of `isSignedFrenetFrameOn_neg_iff`. -/
theorem isSignedFrenetFrame_neg_iff {x T N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} :
    IsSignedFrenetFrame x T (-N) (-B) (-κ) τ ↔ IsSignedFrenetFrame x T N B κ τ := by
  simp only [isSignedFrenetFrame_iff_on_univ, isSignedFrenetFrameOn_neg_iff]

/-- On open `s` where `x` is `C^3`, unit-speed, and `curveNormalAccel x t ≠ 0`, the classical
Frenet–Serret frame satisfies `IsSignedFrenetFrameOn`. -/
theorem isSignedFrenetFrameOn_frenetFrame_of_regular {x : ℝ → EuclideanR3} {s : Set ℝ}
    (hs : IsOpen s) (hx : ContDiffOn ℝ 3 x s) (hspd : ∀ t ∈ s, ‖deriv x t‖ = 1)
    (hacc : ∀ t ∈ s, curveNormalAccel x t ≠ 0) :
    IsSignedFrenetFrameOn x (curveTangent x) (principalNormal x) (curveBinormal x)
      (frenetCurvature x) (frenetTorsion x) s := isSignedFrenetFrameOn_iff.mpr fun t ht ↦ by
  have hx_at := hx.contDiffAt (hs.mem_nhds ht)
  have hreg : deriv x t ≠ 0 := fun h0 ↦ by have := hspd t ht; simp [h0] at this
  exact ⟨isRightHandedFrame3_frenetFrame hreg (hacc t ht),
    by rw [curveTangent_def, hspd t ht, inv_one, one_smul]
       exact (hx_at.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt,
    by simpa [hspd t ht] using
      (hasDerivAt_curveTangent (hx_at.of_le (by norm_num)) hreg).hasDerivWithinAt,
    by simpa [hspd t ht] using
      (hasDerivAt_principalNormal hx_at hreg (hacc t ht)).hasDerivWithinAt,
    by simpa [hspd t ht] using (hasDerivAt_curveBinormal hx_at hreg (hacc t ht)).hasDerivWithinAt⟩

private lemma signedFrenetFrameOn_hasDerivAt_accel {x T N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hf : IsSignedFrenetFrameOn x T N B κ τ s) {t : ℝ} (ht : t ∈ s)
    (hdx3 : DifferentiableAt ℝ (deriv (deriv x)) t) :
    (∀ u ∈ s, deriv (deriv x) u = κ u • N u) ∧ HasDerivAt (deriv (deriv x))
      (-(κ t ^ 2) • T t + deriv κ t • N t + (κ t * τ t) • B t) t := by
  have hsn := hs.mem_nhds ht
  have hddx u (hu : u ∈ s) : deriv (deriv x) u = κ u • N u :=
    (((sf_mem hf hu).2.2.1.hasDerivAt (hs.mem_nhds hu)).congr_of_eventuallyEq
      (Filter.mem_of_superset (hs.mem_nhds hu) fun v hv ↦
        ((sf_mem hf hv).2.1.hasDerivAt (hs.mem_nhds hv)).deriv)).deriv
  have hN_at := (sf_mem hf ht).2.2.2.1.hasDerivAt hsn
  refine ⟨hddx, (((hdx3.inner ℝ hN_at.differentiableAt).congr_of_eventuallyEq
    (Filter.mem_of_superset hsn fun u hu ↦ Eq.symm (by
      simp [hddx u hu, real_inner_smul_left, (sf_mem hf hu).1.norm_n]))).hasDerivAt.fun_smul
    hN_at).congr_of_eventuallyEq (Filter.mem_of_superset hsn hddx)
    |>.congr_deriv (by simp only [smul_add, smul_smul, mul_neg, ← sq]; abel)⟩

/-- On open `s`, along `IsSignedFrenetFrameOn x T N B κ τ s`, at every non-inflection point
(`curveNormalAccel x t ≠ 0`), `κ t = ± frenetCurvature x t`, `|κ t| = frenetCurvature x t`, and
`τ t = frenetTorsion x t`. -/
theorem signedFrenetFrameOn_abs_curvature_and_torsion {x T N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hx : ContDiffOn ℝ 3 x s) (hspd : ∀ t ∈ s, ‖deriv x t‖ = 1)
    (hf : IsSignedFrenetFrameOn x T N B κ τ s) {t : ℝ} (ht : t ∈ s)
    (hacc : curveNormalAccel x t ≠ 0) :
    (κ t = frenetCurvature x t ∨ κ t = -frenetCurvature x t) ∧
      |κ t| = frenetCurvature x t ∧ τ t = frenetTorsion x t := by
  have hsn := hs.mem_nhds ht; have hx_at := hx.contDiffAt hsn; have hframe := (sf_mem hf ht).1
  obtain ⟨hddx, hdddx⟩ := signedFrenetFrameOn_hasDerivAt_accel hs hf ht
    ((((hx.deriv_of_isOpen hs (m := 2) (by norm_num)).contDiffAt hsn).derivWithin
      (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have habs_k : |κ t| = frenetCurvature x t := by
    rw [frenetCurvature_of_unitSpeed (hx_at.of_le (by norm_num))
      (Filter.mem_of_superset hsn hspd), hddx t ht, norm_smul, Real.norm_eq_abs, hframe.norm_n,
      mul_one]
  have hreg : deriv x t ≠ 0 := fun hd ↦ by have := hspd t ht; simp [hd] at this
  have hk_ne : κ t ≠ 0 := fun h0 ↦ absurd (by simp [h0, ← habs_k])
    (frenetCurvature_pos_iff.mpr ⟨hreg, hacc⟩).ne'
  refine ⟨by rw [← habs_k]; rcases abs_choice (κ t) with h | h <;> [left; right] <;> linarith,
    habs_k, ?_⟩
  rw [frenetTorsion_eq_inner_crossProduct_div hx_at hreg hacc, ← cross3_def,
    ((sf_mem hf ht).2.1.hasDerivAt hsn).deriv, hddx t ht, cross3_smul_right, hframe.cross3_t_n,
    hdddx.deriv, inner_add_right, inner_add_right]
  simp only [real_inner_smul_right, real_inner_smul_left, hframe.inner_b_t, hframe.inner_b_n,
    hframe.inner_b_b, norm_smul, Real.norm_eq_abs, hframe.norm_b, mul_zero, mul_one, zero_add,
    sq_abs]; field_simp [hk_ne]

private lemma analyticAt_cross3 {f g : ℝ → EuclideanR3} {t : ℝ}
    (hf : AnalyticAt ℝ f t) (hg : AnalyticAt ℝ g t) :
    AnalyticAt ℝ (fun u ↦ cross3 (f u) (g u)) t :=
  ContDiffAt.analyticAt <| contDiffAt_euclidean.mpr fun i ↦ by
    have fc := contDiffAt_euclidean.mp (hf.contDiffAt (n := ω))
    have gc := contDiffAt_euclidean.mp (hg.contDiffAt (n := ω))
    fin_cases i
    · simpa [cross3_apply_zero] using ((fc 1).mul (gc 2)).sub ((fc 2).mul (gc 1))
    · simpa [cross3_apply_one] using ((fc 2).mul (gc 0)).sub ((fc 0).mul (gc 2))
    · simpa [cross3_apply_two] using ((fc 0).mul (gc 1)).sub ((fc 1).mul (gc 0))

private lemma deriv_deriv_not_eventually_zero_of_isNonLinearCurve {x : ℝ → EuclideanR3}
    (hx : AnalyticOnNhd ℝ x univ) (hnl : IsNonLinearCurve x) (t₀ : ℝ) :
    ¬ ∀ᶠ t in 𝓝 t₀, deriv (deriv x) t = 0 := fun hev ↦ by
  have hz := hx.deriv.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ t₀) hev
  have hT t : deriv x t = deriv x 0 := eq_const_of_hasDerivAt_zero (fun s ↦ by
    simpa [hz (mem_univ s)] using (hx.deriv s (mem_univ s)).differentiableAt.hasDerivAt) t
  exact (isNonLinearCurve_iff.mp hnl) ⟨x 0, deriv x 0, fun t ↦ ⟨t, eq_line_of_hasDerivAt_const
    (fun s ↦ by rw [← hT s]; exact (hx s (mem_univ s)).differentiableAt.hasDerivAt) t⟩⟩

/-- **Isolated zeros of $\mathbf{x}''$** (`rmrk:FS`, `main.tex:603-605`): for non-linear
real-analytic `x : ℝ → ℝ³`, the zeros of `deriv (deriv x)` are isolated. -/
theorem deriv_deriv_eq_zero_isolated_of_analytic {x : ℝ → EuclideanR3}
    (hx : AnalyticOnNhd ℝ x univ) (hnl : IsNonLinearCurve x) (t₀ : ℝ) :
    ∃ δ > 0, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), t ≠ t₀ → deriv (deriv x) t ≠ 0 := by
  obtain ⟨m, g, hg_an, hg_ne, hg_eq⟩ :=
    (AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff (hx.deriv.deriv t₀ (mem_univ t₀))).mpr
      (deriv_deriv_not_eventually_zero_of_isNonLinearCurve hx hnl t₀)
  obtain ⟨δ, hδ, hprop⟩ :=
    Metric.eventually_nhds_iff.mp (hg_eq.and (hg_an.continuousAt.eventually_ne hg_ne))
  exact ⟨δ, hδ, fun t ht hne ↦ by
    have hd := Ioo_sub_ball t₀ δ ht; rw [(hprop hd).1]
    exact smul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hne)) (hprop hd).2⟩

/-- For any non-linear solution of `IsNormalBikeHam` in `ℝ³`, zeros of `deriv (deriv x)` are
isolated (`rmrk:FS`, `main.tex:603-605`). -/
theorem deriv_deriv_x_eq_zero_isolated_of_isNormalBikeHam {x v p r : ℝ → EuclideanR3}
    (h : IsNormalBikeHam x v p r) (hnl : IsNonLinearCurve x) (t₀ : ℝ) :
    ∃ δ > 0, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), t ≠ t₀ → deriv (deriv x) t ≠ 0 :=
  deriv_deriv_eq_zero_isolated_of_analytic (isNormalBikeHam_analytic h).1 hnl t₀

/-- At an inflection point `κ t₀ = 0` along a global signed Frenet–Serret frame with
differentiable `κ`, if `deriv (deriv (deriv x)) t₀ ≠ 0` then `deriv κ t₀ ≠ 0` (`main.tex:608`).
-/
theorem deriv_kappa_ne_zero_of_inflection {x T N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {t₀ : ℝ}
    (hf : IsSignedFrenetFrame x T N B κ τ) (hκ : DifferentiableAt ℝ κ t₀) (hκ0 : κ t₀ = 0)
    (hx3 : deriv (deriv (deriv x)) t₀ ≠ 0) : deriv κ t₀ ≠ 0 := fun hdk ↦ by
  have hsm := (hκ.hasDerivAt.fun_smul (isSignedFrenetFrame_iff.mp hf t₀).2.2.2.1
    ).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ((isSignedFrenetFrame_iff.mp hf u
      ).2.2.1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
        (isSignedFrenetFrame_iff.mp hf s).2.1.deriv)).deriv)
  rw [hsm.deriv, hκ0, zero_smul, zero_add, hdk, zero_smul] at hx3; exact hx3 rfl

private lemma exists_local_signedFrenetFrame_of_analytic {x : ℝ → EuclideanR3}
    (hx : AnalyticOnNhd ℝ x univ) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hnl : IsNonLinearCurve x) (t₀ : ℝ) :
    ∃ δ > 0, ∃ N B : ℝ → EuclideanR3, ∃ κ τ : ℝ → ℝ,
      AnalyticOnNhd ℝ N (Ioo (t₀ - δ) (t₀ + δ)) ∧ AnalyticOnNhd ℝ B (Ioo (t₀ - δ) (t₀ + δ)) ∧
      AnalyticOnNhd ℝ κ (Ioo (t₀ - δ) (t₀ + δ)) ∧ AnalyticOnNhd ℝ τ (Ioo (t₀ - δ) (t₀ + δ)) ∧
      IsSignedFrenetFrameOn x (deriv x) N B κ τ (Ioo (t₀ - δ) (t₀ + δ)) := by
  let T := deriv x; have hT_an : AnalyticOnNhd ℝ T univ := hx.deriv
  obtain ⟨m, g, hg_an, hg_ne, hg_eq⟩ :=
    (AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff (hT_an.deriv t₀ (mem_univ t₀))).mpr
      (deriv_deriv_not_eventually_zero_of_isNonLinearCurve hx hnl t₀)
  obtain ⟨ra, hra, h_an⟩ := hg_an.exists_ball_analyticOnNhd
  obtain ⟨rb, hrb, hprop⟩ :=
    Metric.eventually_nhds_iff.mp (hg_eq.and (hg_an.continuousAt.eventually_ne hg_ne))
  let δ := min ra rb; have hδ : 0 < δ := lt_min hra hrb; let S := Ioo (t₀ - δ) (t₀ + δ)
  have hsub := Ioo_sub_ball t₀ δ
  have hg_on := h_an.mono (hsub.trans (Metric.ball_subset_ball (min_le_left _ _)))
  have hgp t (ht : t ∈ S) : deriv T t = (t - t₀) ^ m • g t ∧ g t ≠ 0 :=
    hprop (lt_of_lt_of_le (hsub ht) (min_le_right _ _))
  have ht₀ : t₀ ∈ S := ⟨by linarith, by linarith⟩
  have hTgp_at {u} (hu : u ∈ S) (hne : u ≠ t₀) : ⟪T u, g u⟫ = 0 := by
    have h0 := inner_deriv_eq_zero_of_norm_eq_one
      (hT_an u (mem_univ u)).differentiableAt (Eventually.of_forall hspd)
    rw [(hgp u hu).1, real_inner_smul_right] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero m (sub_ne_zero.mpr hne))
  have hTgp : ∀ᶠ u in 𝓝[≠] t₀, ⟪T u, g u⟫ = 0 := eventually_nhdsWithin_iff.mpr <|
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀) fun _ hu hne ↦ hTgp_at hu hne
  have hTg t (ht : t ∈ S) : ⟪T t, g t⟫ = 0 := if hne : t = t₀ then hne ▸ tendsto_nhds_unique
    ((hT_an t₀ (mem_univ t₀)).continuousAt.inner (hg_on t₀ ht₀).continuousAt).continuousWithinAt
    (tendsto_const_nhds.congr' (hTgp.mono fun _ h ↦ h.symm)) else hTgp_at ht hne
  let nrm t := ‖g t‖; let N t := (nrm t)⁻¹ • g t; let B t := cross3 (T t) (N t)
  let κ t := (t - t₀) ^ m * nrm t; let τ t := -⟪deriv B t, N t⟫
  have hn_an : AnalyticOnNhd ℝ nrm S := fun t ht ↦
    ((hg_on t ht).contDiffAt.norm ℝ (hgp t ht).2).analyticAt
  have hN_an : AnalyticOnNhd ℝ N S := fun t ht ↦
    ((hn_an t ht).inv (norm_ne_zero_iff.mpr (hgp t ht).2)).smul (hg_on t ht)
  have hB_an : AnalyticOnNhd ℝ B S := fun t ht ↦
    analyticAt_cross3 (hT_an t (mem_univ t)) (hN_an t ht)
  refine ⟨δ, hδ, N, B, κ, τ, hN_an, hB_an, fun t ht ↦ ((analyticAt_id.sub
    analyticAt_const).pow m).mul (hn_an t ht), fun t ht ↦ (((hB_an.deriv_of_isOpen isOpen_Ioo)
      t ht).contDiffAt.inner ℝ (hN_an t ht).contDiffAt).analyticAt.neg,
    isSignedFrenetFrameOn_iff.mpr fun t ht ↦ ?_⟩
  have hmk u (hu : u ∈ S) : IsRightHandedFrame3 (T u) (N u) (B u) :=
    (isRightHandedFrame3_iff _ _ _).mpr ⟨hspd u, by simp [N, nrm, norm_smul,
      inv_mul_cancel₀ (norm_pos_iff.mpr (hgp u hu).2).ne'],
      by rw [real_inner_smul_right, hTg u hu, mul_zero], rfl⟩
  have hfr := hmk t ht; have hB_at := (hB_an t ht).differentiableAt.hasDerivAt
  have hnh := isOpen_Ioo.mem_nhds ht
  have hT_d : HasDerivAt T (κ t • N t) t := by
    rw [show κ t • N t = deriv T t by dsimp [κ, N, nrm]; rw [smul_smul, mul_assoc,
      mul_inv_cancel₀ (norm_pos_iff.mpr (hgp t ht).2).ne', mul_one, (hgp t ht).1]]
    exact (hT_an t (mem_univ t)).differentiableAt.hasDerivAt
  have hBT : ⟪deriv B t, T t⟫ = 0 := by
    have h1 := (hB_at.inner ℝ hT_d).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset hnh fun u hu ↦ (hmk u hu).inner_b_t))
    rw [real_inner_smul_right, hfr.inner_b_n, mul_zero, zero_add] at h1; exact h1
  have hdb := hfr.db_eq_neg_tau_smul_n hBT (by
    rw [real_inner_comm]; exact inner_deriv_eq_zero_of_norm_eq_one hB_at.differentiableAt
      (Filter.mem_of_superset hnh fun u hu ↦ (hmk u hu).norm_b)) rfl
  exact ⟨hfr, (hx t (mem_univ t)).differentiableAt.hasDerivAt.hasDerivWithinAt,
    hT_d.hasDerivWithinAt, ((hfr.dn_eq_neg_kappa_smul_t_add_tau_smul_b rfl hdb rfl) ▸
      (hasDerivAt_cross3 hB_at hT_d).congr_of_eventuallyEq (Filter.mem_of_superset hnh
        fun u hu ↦ (hmk u hu).cross3_b_t.symm)).hasDerivWithinAt,
    (hB_at.congr_deriv hdb).hasDerivWithinAt⟩

/-- **Sign uniqueness (`rmrk:FS`, `main.tex:610-611`)**: on `(a, b)`, two signed Frenet frames
along non-linear analytic `x` coincide or differ by `(N, B, κ) ↦ (-N, -B, -κ)`. -/
theorem signedFrenetFrameOn_eq_or_neg_of_Ioo {x : ℝ → EuclideanR3} (hx : AnalyticOnNhd ℝ x univ)
    (hnl : IsNonLinearCurve x) {a b : ℝ} (hab : a < b) {N₁ B₁ N₂ B₂ : ℝ → EuclideanR3}
    {κ₁ τ₁ κ₂ τ₂ : ℝ → ℝ} (hf₁ : IsSignedFrenetFrameOn x (deriv x) N₁ B₁ κ₁ τ₁ (Ioo a b))
    (hf₂ : IsSignedFrenetFrameOn x (deriv x) N₂ B₂ κ₂ τ₂ (Ioo a b)) :
    (∀ t ∈ Ioo a b, N₁ t = N₂ t ∧ B₁ t = B₂ t ∧ κ₁ t = κ₂ t ∧ τ₁ t = τ₂ t) ∨
      (∀ t ∈ Ioo a b, N₁ t = -N₂ t ∧ B₁ t = -B₂ t ∧ κ₁ t = -κ₂ t ∧ τ₁ t = τ₂ t) := by
  let φ t := ⟪N₁ t, N₂ t⟫
  have hφ_cont : ContinuousOn φ (Ioo a b) := ContinuousOn.inner
    (fun t ht ↦ (sf_mem hf₁ ht).2.2.2.1.continuousWithinAt)
    (fun t ht ↦ (sf_mem hf₂ ht).2.2.2.1.continuousWithinAt)
  have hφ_sq_at t (ht : t ∈ Ioo a b) (hTp0 : deriv (deriv x) t ≠ 0) : φ t ^ 2 = 1 := by
    have hf1 := sf_mem hf₁ ht; have hf2 := sf_mem hf₂ ht
    have h1 := (hf1.2.2.1.hasDerivAt (isOpen_Ioo.mem_nhds ht)).deriv
    have h2 := (hf2.2.2.1.hasDerivAt (isOpen_Ioo.mem_nhds ht)).deriv
    have hN12 : N₁ t = (κ₂ t / κ₁ t) • N₂ t := by
      have hk1 : κ₁ t ≠ 0 := fun hz ↦ hTp0 (by rw [h1, hz, zero_smul])
      simpa [smul_smul, inv_mul_cancel₀ hk1, div_eq_inv_mul, mul_comm] using
        congrArg (fun u ↦ (κ₁ t)⁻¹ • u) (h1.symm.trans h2)
    have h0 := (congrArg norm hN12).symm
    rw [norm_smul, Real.norm_eq_abs, hf2.1.norm_n, mul_one, hf1.1.norm_n] at h0
    dsimp [φ]; rw [hN12, real_inner_smul_left, hf2.1.inner_n_n, mul_one, ← sq_abs, h0, one_pow]
  have hφ_sq_eq t (ht : t ∈ Ioo a b) : φ t ^ 2 = 1 := by
    obtain ⟨δ, hδ, hiso⟩ := deriv_deriv_eq_zero_isolated_of_analytic hx hnl t
    refine tendsto_nhds_unique (((hφ_cont.continuousAt (isOpen_Ioo.mem_nhds ht)).pow 2).tendsto
      |>.mono_left (nhdsWithin_le_nhds (s := Ioi t))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (lt_min ht.2 (by linarith : t < t + δ))] with u hu
    exact (hφ_sq_at u ⟨ht.1.trans hu.1, hu.2.trans_le (min_le_left _ _)⟩
      (hiso u ⟨by linarith [hu.1], hu.2.trans_le (min_le_right _ _)⟩ hu.1.ne')).symm
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hφ_const := continuousOn_eq_const_of_sq_eq_one isPreconnected_Ioo hφ_cont hφ_sq_eq hmid
  have hmatch {N₂' B₂' : ℝ → EuclideanR3} {κ₂' τ₂' : ℝ → ℝ}
      (hf₂' : IsSignedFrenetFrameOn x (deriv x) N₂' B₂' κ₂' τ₂' (Ioo a b))
      (h1 : ∀ t ∈ Ioo a b, ⟪N₁ t, N₂' t⟫ = 1) : FrameEq N₁ B₁ N₂' B₂' κ₁ τ₁ κ₂' τ₂' (Ioo a b) :=
    fun t ht ↦ by
      have hN_eq {u} (hu : u ∈ Ioo a b) : N₁ u = N₂' u := by
        have h0 := eq_inner_smul_of_abs_inner_eq_norm (sf_mem hf₂' hu).1.norm_n
          (by rw [h1 u hu, abs_one, (sf_mem hf₁ hu).1.norm_n])
        rwa [h1 u hu, one_smul] at h0
      have hf1_t := sf_mem hf₁ ht; have hf2_t := sf_mem hf₂' ht; have ho := isOpen_Ioo.mem_nhds ht
      have hB_eq : B₁ t = B₂' t := by rw [((isRightHandedFrame3_iff _ _ _).mp hf1_t.1).2.2.2,
        ((isRightHandedFrame3_iff _ _ _).mp hf2_t.1).2.2.2, hN_eq ht]
      have hκ_eq : κ₁ t = κ₂' t := by
        have heq := congrArg (⟪·, N₁ t⟫)
          ((hf1_t.2.2.1.hasDerivAt ho).deriv.symm.trans (hf2_t.2.2.1.hasDerivAt ho).deriv)
        rwa [real_inner_smul_left, real_inner_smul_left, ← hN_eq ht, hf1_t.1.inner_n_n,
          mul_one, mul_one] at heq
      have heq := congrArg (⟪·, B₁ t⟫) ((((hf1_t.2.2.2.1.hasDerivAt ho).congr_of_eventuallyEq
        (Filter.mem_of_superset ho fun _ hu ↦ (hN_eq hu).symm)).deriv).symm.trans
          (hf2_t.2.2.2.1.hasDerivAt ho).deriv)
      rw [hB_eq] at heq; simp only [inner_add_left, real_inner_smul_left, hf2_t.1.inner_t_b,
        hf2_t.1.inner_b_b, mul_zero, zero_add, mul_one] at heq
      exact ⟨hN_eq ht, hB_eq, hκ_eq, heq⟩
  rcases sq_eq_one_iff.mp (hφ_sq_eq _ hmid) with hm | hm
  · exact Or.inl (hmatch hf₂ fun t ht ↦ (hφ_const t ht).trans hm)
  · exact Or.inr (hmatch (isSignedFrenetFrameOn_neg_iff.mpr hf₂) fun t ht ↦ by
      rw [inner_neg_right]; change -φ t = 1; rw [hφ_const t ht, hm]; ring)

/-- **Automatic analyticity of signed Frenet frames**: on open `s`, any `IsSignedFrenetFrameOn`
along a non-linear real-analytic unit-speed curve `x` in `ℝ³` is real-analytic. -/
theorem analyticOnNhd_of_isSignedFrenetFrameOn {x N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hx : AnalyticOnNhd ℝ x univ) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hnl : IsNonLinearCurve x) (hf : IsSignedFrenetFrameOn x (deriv x) N B κ τ s) :
    AnalyticOnNhd ℝ N s ∧ AnalyticOnNhd ℝ B s ∧ AnalyticOnNhd ℝ κ s ∧ AnalyticOnNhd ℝ τ s := by
  have hloc (t₀ : ℝ) (ht₀ : t₀ ∈ s) : AnalyticAt ℝ N t₀ ∧ AnalyticAt ℝ B t₀ ∧
      AnalyticAt ℝ κ t₀ ∧ AnalyticAt ℝ τ t₀ := by
    obtain ⟨r₁, hr₁, hsub⟩ := Metric.isOpen_iff.mp hs t₀ ht₀
    obtain ⟨r₂, hr₂, Nl, Bl, κl, τl, hNl, hBl, hκl, hτl, hfl⟩ :=
      exists_local_signedFrenetFrame_of_analytic hx hspd hnl t₀
    set δ := min r₁ r₂; have hδ : 0 < δ := lt_min hr₁ hr₂
    have hm : t₀ ∈ Ioo (t₀ - r₂) (t₀ + r₂) := ⟨by linarith, by linarith⟩
    have hC {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
        (hg : AnalyticAt ℝ g t₀) (he : ∀ u ∈ Ioo (t₀ - δ) (t₀ + δ), f u = g u) :
        AnalyticAt ℝ f t₀ := hg.congr <|
      Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) fun u hu ↦ (he u hu).symm
    rcases signedFrenetFrameOn_eq_or_neg_of_Ioo hx hnl (by linarith : t₀ - δ < t₀ + δ)
        (isSignedFrenetFrameOn_mono (Ioo (t₀ - δ) (t₀ + δ)) hf
          ((Ioo_sub_ball t₀ δ).trans ((Metric.ball_subset_ball (min_le_left _ _)).trans hsub)))
        (sf_mono_Ioo (t₀ - δ) (t₀ + δ) hfl (by linarith [min_le_right r₁ r₂])
          (by linarith [min_le_right r₁ r₂])) with h | h
    · exact ⟨hC (hNl t₀ hm) fun _ u ↦ (h _ u).1, hC (hBl t₀ hm) fun _ u ↦ (h _ u).2.1,
        hC (hκl t₀ hm) fun _ u ↦ (h _ u).2.2.1, hC (hτl t₀ hm) fun _ u ↦ (h _ u).2.2.2⟩
    · exact ⟨hC (hNl t₀ hm).neg fun _ u ↦ (h _ u).1, hC (hBl t₀ hm).neg fun _ u ↦ (h _ u).2.1,
        hC (hκl t₀ hm).neg fun _ u ↦ (h _ u).2.2.1, hC (hτl t₀ hm) fun _ u ↦ (h _ u).2.2.2⟩
  exact ⟨fun t h ↦ (hloc t h).1, fun t h ↦ (hloc t h).2.1,
    fun t h ↦ (hloc t h).2.2.1, fun t h ↦ (hloc t h).2.2.2⟩

private lemma glue_Ioo_core {x : ℝ → EuclideanR3} {a₁ a₂ b₁ b₂ : ℝ} (hov : a₂ < b₁)
    {N₁ B₁ N₂ B₂ : ℝ → EuclideanR3} {κ₁ τ₁ κ₂ τ₂ : ℝ → ℝ}
    (hf₁ : IsSignedFrenetFrameOn x (deriv x) N₁ B₁ κ₁ τ₁ (Ioo a₁ b₁))
    (hf₂ : IsSignedFrenetFrameOn x (deriv x) N₂ B₂ κ₂ τ₂ (Ioo a₂ b₂))
    (heq : FrameEq N₁ B₁ N₂ B₂ κ₁ τ₁ κ₂ τ₂ (Ioo a₂ b₁)) :
    ∃ N B : ℝ → EuclideanR3, ∃ κ τ : ℝ → ℝ, IsSignedFrenetFrameOn x (deriv x) N B κ τ (Ioo a₁ b₂)
      ∧ FrameEq N B N₁ B₁ κ τ κ₁ τ₁ (Ioo a₁ b₁) ∧ FrameEq N B N₂ B₂ κ τ κ₂ τ₂ (Ioo a₂ b₂) := by
  classical
  let m := (a₂ + b₁) / 2
  let N t := if t < m then N₁ t else N₂ t; let B t := if t < m then B₁ t else B₂ t
  let κ t := if t < m then κ₁ t else κ₂ t; let τ t := if t < m then τ₁ t else τ₂ t
  have hL : FrameEq N B N₁ B₁ κ τ κ₁ τ₁ (Ioo a₁ b₁) := fun u hu ↦ by
    by_cases hum : u < m
    · simp only [N, B, κ, τ, hum, ↓reduceIte, and_self]
    · simp only [N, B, κ, τ, hum, ↓reduceIte]
      have ho := heq u ⟨by dsimp [m] at hum; linarith, hu.2⟩
      exact ⟨ho.1.symm, ho.2.1.symm, ho.2.2.1.symm, ho.2.2.2.symm⟩
  have hR : FrameEq N B N₂ B₂ κ τ κ₂ τ₂ (Ioo a₂ b₂) := fun u hu ↦ by
    by_cases hum : u < m
    · simp only [N, B, κ, τ, hum, ↓reduceIte]
      exact heq u ⟨hu.1, by dsimp [m] at hum; linarith⟩
    · simp only [N, B, κ, τ, hum, ↓reduceIte, and_self]
  exact ⟨N, B, κ, τ, isSignedFrenetFrameOn_iff.mpr fun t ht ↦ if hlt : t < b₁ then
    signedFrenet_at_of_eq_Ioo ⟨ht.1, hlt⟩ Subset.rfl hf₁ hL else
    signedFrenet_at_of_eq_Ioo ⟨hov.trans_le (not_lt.mp hlt), ht.2⟩ Subset.rfl hf₂ hR, hL, hR⟩

private lemma glue_Ioo_agree {x : ℝ → EuclideanR3} (hx : AnalyticOnNhd ℝ x univ)
    (hnl : IsNonLinearCurve x) {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hov : a₂ < b₁) (hb : b₁ ≤ b₂)
    {N₁ B₁ N₂ B₂ : ℝ → EuclideanR3} {κ₁ τ₁ κ₂ τ₂ : ℝ → ℝ}
    (hf₁ : IsSignedFrenetFrameOn x (deriv x) N₁ B₁ κ₁ τ₁ (Ioo a₁ b₁))
    (hf₂ : IsSignedFrenetFrameOn x (deriv x) N₂ B₂ κ₂ τ₂ (Ioo a₂ b₂)) :
    (∃ N B : ℝ → EuclideanR3, ∃ κ τ : ℝ → ℝ, IsSignedFrenetFrameOn x (deriv x) N B κ τ (Ioo a₁ b₂)
      ∧ FrameEq N B N₁ B₁ κ τ κ₁ τ₁ (Ioo a₁ b₁)) ∧
    (∃ N B : ℝ → EuclideanR3, ∃ κ τ : ℝ → ℝ, IsSignedFrenetFrameOn x (deriv x) N B κ τ (Ioo a₁ b₂)
      ∧ FrameEq N B N₂ B₂ κ τ κ₂ τ₂ (Ioo a₂ b₂)) := by
  rcases signedFrenetFrameOn_eq_or_neg_of_Ioo hx hnl hov
      (sf_mono_Ioo a₂ b₁ hf₁ ha le_rfl) (sf_mono_Ioo a₂ b₁ hf₂ le_rfl hb) with h | h
  · obtain ⟨N, B, κ, τ, hf, hL, hR⟩ := glue_Ioo_core hov hf₁ hf₂ h
    exact ⟨⟨N, B, κ, τ, hf, hL⟩, ⟨N, B, κ, τ, hf, hR⟩⟩
  · obtain ⟨N, B, κ, τ, hf, hL, hR⟩ :=
      glue_Ioo_core hov hf₁ (isSignedFrenetFrameOn_neg_iff.mpr hf₂) h
    exact ⟨⟨N, B, κ, τ, hf, hL⟩, ⟨-N, -B, -κ, τ, isSignedFrenetFrameOn_neg_iff.mpr hf,
      fun t ht ↦ ⟨neg_eq_iff_eq_neg.mpr (hR t ht).1, neg_eq_iff_eq_neg.mpr (hR t ht).2.1,
        neg_eq_iff_eq_neg.mpr (hR t ht).2.2.1, (hR t ht).2.2.2⟩⟩⟩

/-- **Global existence of an analytic signed Frenet–Serret frame** (`rmrk:FS`,
`main.tex:603-616`): every non-linear real-analytic unit-speed `x : ℝ → ℝ³` admits global
analytic `N, B, κ, τ`. -/
theorem exists_signedFrenetFrame_of_analytic {x : ℝ → EuclideanR3} (hx : AnalyticOnNhd ℝ x univ)
    (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1) (hnl : IsNonLinearCurve x) :
    ∃ N B : ℝ → EuclideanR3, ∃ κ τ : ℝ → ℝ, AnalyticOnNhd ℝ N univ ∧ AnalyticOnNhd ℝ B univ ∧
      AnalyticOnNhd ℝ κ univ ∧ AnalyticOnNhd ℝ τ univ ∧
      IsSignedFrenetFrame x (deriv x) N B κ τ := by
  obtain ⟨δ₀, hδ₀, N₀, B₀, κ₀, τ₀, _, _, _, _, hf₀⟩ :=
    exists_local_signedFrenetFrame_of_analytic hx hspd hnl 0
  let HasFrame (R : ℝ) := 0 < R ∧ ∃ N B : ℝ → EuclideanR3, ∃ κ τ : ℝ → ℝ,
    N 0 = N₀ 0 ∧ IsSignedFrenetFrameOn x (deriv x) N B κ τ (Ioo (-R) R)
  have huniq {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) {N₁ B₁ N₂ B₂ : ℝ → EuclideanR3}
      {κ₁ τ₁ κ₂ τ₂ : ℝ → ℝ} (hN₁0 : N₁ 0 = N₀ 0) (hN₂0 : N₂ 0 = N₀ 0)
      (hf₁ : IsSignedFrenetFrameOn x (deriv x) N₁ B₁ κ₁ τ₁ (Ioo (-R₁) R₁))
      (hf₂ : IsSignedFrenetFrameOn x (deriv x) N₂ B₂ κ₂ τ₂ (Ioo (-R₂) R₂)) :
      FrameEq N₁ B₁ N₂ B₂ κ₁ τ₁ κ₂ τ₂ (Ioo (-min R₁ R₂) (min R₁ R₂)) := by
    set R := min R₁ R₂; have hR : 0 < R := lt_min hR₁ hR₂
    refine (signedFrenetFrameOn_eq_or_neg_of_Ioo hx hnl (by linarith : -R < R)
      (sf_mono_Ioo (-R) R hf₁ (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
      (sf_mono_Ioo (-R) R hf₂ (neg_le_neg (min_le_right _ _))
        (min_le_right _ _))).resolve_right fun h ↦ by
        have h0 := (h 0 ⟨neg_lt_zero.mpr hR, hR⟩).1; rw [hN₁0, hN₂0] at h0
        have hn := (sf_mem hf₀ (t := 0) (by simp [hδ₀])).1.norm_n
        simp [(smul_eq_zero.mp (show (2 : ℝ) • N₀ 0 = 0 by
          rw [two_smul]; simpa using congrArg (· + N₀ 0) h0)).resolve_left two_ne_zero] at hn
  have hS_all : ∀ R : ℝ, 0 < R → HasFrame R := by
    by_contra hnot; push Not at hnot; obtain ⟨R_ub, hR_ub_pos, hR_ub_not⟩ := hnot
    let S : Set ℝ := { R : ℝ | HasFrame R }
    have hδ₀_mem : δ₀ ∈ S := ⟨hδ₀, N₀, B₀, κ₀, τ₀, rfl, by simpa using hf₀⟩
    have hS_bdd : BddAbove S := ⟨R_ub, fun R ⟨_, N, B, κ, τ, hN0, hf⟩ ↦ by
      by_contra hgt; push Not at hgt; exact hR_ub_not ⟨hR_ub_pos, N, B, κ, τ, hN0,
        sf_mono_Ioo (-R_ub) R_ub hf (neg_le_neg hgt.le) hgt.le⟩⟩
    set R := sSup S; have hR_pos : 0 < R := lt_of_lt_of_le hδ₀ (le_csSup hS_bdd hδ₀_mem)
    obtain ⟨δ₁, hδ₁, Np, Bp, κp, τp, _, _, _, _, hfp⟩ :=
      exists_local_signedFrenetFrame_of_analytic hx hspd hnl R
    obtain ⟨δ₂, hδ₂, Nm, Bm, κm, τm, _, _, _, _, hfm⟩ :=
      exists_local_signedFrenetFrame_of_analytic hx hspd hnl (-R)
    set η := min (R / 2) (min δ₁ δ₂)
    have hη_pos : 0 < η := lt_min (half_pos hR_pos) (lt_min hδ₁ hδ₂)
    have ⟨_, hη1, hη2⟩ : η ≤ R / 2 ∧ η ≤ δ₁ ∧ η ≤ δ₂ := ⟨min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    obtain ⟨R₁, ⟨hR₁_pos, N₁, B₁, κ₁, τ₁, hN₁0, hf₁⟩, _⟩ :=
      exists_lt_of_lt_csSup ⟨δ₀, hδ₀_mem⟩ (by linarith : R - η / 2 < R)
    have hR₁_le : R₁ ≤ R := le_csSup hS_bdd ⟨hR₁_pos, N₁, B₁, κ₁, τ₁, hN₁0, hf₁⟩
    obtain ⟨Nr, Br, κr, τr, hfr, hNr_L⟩ := (glue_Ioo_agree hx hnl (by linarith) (by linarith)
      (by linarith) hf₁ (sf_mono_Ioo (R - η) (R + η) hfp (by linarith) (by linarith))).1
    obtain ⟨N_ext, B_ext, κ_ext, τ_ext, hf_ext, hN_ext_R⟩ := (glue_Ioo_agree hx hnl (by linarith)
      (by linarith) (by linarith) (sf_mono_Ioo (-R - η) (-R + η) hfm (by linarith) (by linarith))
      hfr).2
    exact absurd (le_csSup hS_bdd (show R + η ∈ S from ⟨by linarith, N_ext, B_ext, κ_ext, τ_ext,
      by rw [(hN_ext_R 0 ⟨neg_lt_zero.mpr hR₁_pos, by linarith⟩).1,
        (hNr_L 0 ⟨neg_lt_zero.mpr hR₁_pos, hR₁_pos⟩).1, hN₁0],
      sf_mono_Ioo (-(R + η)) (R + η) hf_ext (by linarith) (by linarith)⟩)) (by linarith)
  choose! hpos Nf Bf κf τf hN0 hff using fun n : ℕ ↦ hS_all (n + 1 : ℝ) (by positivity)
  let idx (t : ℝ) : ℕ := Nat.floor |t|
  have hglobal : IsSignedFrenetFrame x (deriv x) (fun t ↦ Nf (idx t) t)
      (fun t ↦ Bf (idx t) t) (fun t ↦ κf (idx t) t) (fun t ↦ τf (idx t) t) :=
    isSignedFrenetFrame_iff_on_univ.mpr <| isSignedFrenetFrameOn_iff.mpr fun t _ ↦ by
      let m : ℕ := Nat.floor (|t| + 1) + 1
      have hm : |t| + 1 < (m : ℝ) := by push_cast [m]; exact Nat.lt_floor_add_one (|t| + 1)
      have hI : Ioo (t - 1) (t + 1) ⊆ Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ) := fun u hu ↦
        abs_lt.mp (by linarith [(abs_lt.mpr ⟨by linarith [hu.1, neg_abs_le t],
          by linarith [hu.2, le_abs_self t]⟩ : |u| < |t| + 1)])
      exact signedFrenet_at_of_eq_Ioo ⟨by linarith, by linarith⟩ hI (hff m) fun u hu ↦
        huniq (hpos (idx u)) (hpos m) (hN0 (idx u)) (hN0 m) (hff (idx u)) (hff m) u
          (abs_lt.mp (lt_min (Nat.lt_floor_add_one |u|) (abs_lt.mpr (hI hu))))
  obtain ⟨hN_an, hB_an, hκ_an, hτ_an⟩ := analyticOnNhd_of_isSignedFrenetFrameOn
    isOpen_univ hx hspd hnl (isSignedFrenetFrame_iff_on_univ.mp hglobal)
  exact ⟨_, _, _, _, hN_an, hB_an, hκ_an, hτ_an, hglobal⟩

/-- Global analytic signed Frenet–Serret frame existence for any non-linear solution of
`IsNormalBikeHam` in `ℝ³` (`rmrk:FS`, `main.tex:603-616`). -/
theorem exists_signedFrenetFrame_of_isNormalBikeHam {x v p r : ℝ → EuclideanR3}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1) (hnl : IsNonLinearCurve x) :
    ∃ N B : ℝ → EuclideanR3, ∃ κ τ : ℝ → ℝ, AnalyticOnNhd ℝ N univ ∧ AnalyticOnNhd ℝ B univ ∧
      AnalyticOnNhd ℝ κ univ ∧ AnalyticOnNhd ℝ τ univ ∧
      IsSignedFrenetFrame x (deriv x) N B κ τ :=
  exists_signedFrenetFrame_of_analytic (isNormalBikeHam_analytic h).1 hspd hnl

end SignedFrenet

/-! ### 5. Kirchhoff Rods (`eq:pconst`, `eq:geods1`–`3`, Theorem 1(b), `eq:rods1` Erratum) -/

section KirchhoffRod

private lemma K_frenet_identities {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hf : IsSignedFrenetFrameOn x (deriv x) N B κ τ s) :
    let b := tripleProduct3 (p 0) (v 0) (deriv x 0)
    (∀ u, ⟪deriv x u, cross3 (r u) (v u)⟫ = -b) ∧
      (∀ u ∈ s, cross3 (r u) (v u) = -b • deriv x u - κ u • B u) := by
  intro b; have hTK u : ⟪deriv x u, cross3 (r u) (v u)⟫ = -b := by
    rw [eq_sub_of_add_eq' (isNormalBikeHam_deriv_x h u).symm, isNormalBikeHam_p_const h u,
      cross3_sub_left, inner_sub_right, inner_self_cross3, zero_sub, ← tripleProduct3_def,
      tripleProduct3_cyclic, ← isNormalBikeHam_p_const h u, isNormalBikeHam_b_const h u]
  refine ⟨hTK, fun u hu ↦ ?_⟩; have hfu := sf_mem hf hu
  have hcr := congrArg (cross3 (deriv x u)) ((hfu.2.2.1.hasDerivAt (hs.mem_nhds hu)).deriv.symm
    |>.trans ((isNormalBikeHam_unitSpeed_iff_Tv3.mp ⟨h, hspd⟩).2.2.2.2 u).2.2.2.2.2.1.deriv)
  rw [cross3_smul_right, hfu.1.cross3_t_n, cross3_cross3_right, hTK u,
    real_inner_self_eq_norm_sq, hspd u, one_pow, one_smul] at hcr
  dsimp only at hcr; rw [hcr]; abel

/-- **Lemma `eq:pconst`** (`main.tex:620-625`):
`p 0 = ((1 + a^2 - κ(t)^2)/2) • T(t) - κ'(t) • N(t) - κ(t)(τ(t) - b) • B(t)`. -/
theorem p_eq_frenet_combo_on {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hf : IsSignedFrenetFrameOn x (deriv x) N B κ τ s)
    {a : ℝ} (ha : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2) :
    let b := tripleProduct3 (p 0) (v 0) (deriv x 0)
    ∀ t ∈ s, p 0 = ((1 + a ^ 2 - κ t ^ 2) / 2) • deriv x t -
      deriv κ t • N t - (κ t * (τ t - b)) • B t := by
  intro b t ht; let T : ℝ → EuclideanR3 := deriv x; let K u : EuclideanR3 := cross3 (r u) (v u)
  have hTv3 := (isNormalBikeHam_unitSpeed_iff_Tv3.mp ⟨h, hspd⟩).2.2.2.2
  obtain ⟨hTK, hK_rel⟩ := K_frenet_identities hs h hspd hf; have hf_t := sf_mem hf ht
  have hTp : ⟪T t, p 0⟫ = (1 + a ^ 2 - κ t ^ 2) / 2 := by
    have hK1 : ‖K t‖ ^ 2 = b ^ 2 + κ t ^ 2 := by
      dsimp [K]; rw [hK_rel t ht, ← real_inner_self_eq_norm_sq, show -b • deriv x t - κ t • B t =
        (-b) • deriv x t - (0 : ℝ) • N t - κ t • B t by simp, inner_frame3_sub hf_t.1]; ring
    have hK2 : ‖K t‖ ^ 2 = 1 - 2 * ⟪T t, p 0⟫ + (a ^ 2 + b ^ 2) := by
      dsimp [K]; rw [norm_cross3_sq, (hTv3 t).2.1, (hTv3 t).2.2.1, one_pow, mul_one,
        zero_pow two_ne_zero, sub_zero, eq_sub_of_add_eq' (isNormalBikeHam_deriv_x h t).symm,
        isNormalBikeHam_p_const h t, norm_sub_sq_real, hspd t, one_pow, ha]; ring
    linarith
  have heq := (signedFrenetFrameOn_hasDerivAt_accel hs hf ht
    ((isNormalBikeHam_analytic h).1.deriv.deriv t (mem_univ t)).differentiableAt).2.unique
    (show HasDerivAt (deriv T) ((⟪T t, p 0⟫ - ‖K t‖ ^ 2) • T t - b • K t - p 0) t from
      ((hasDerivAt_cross3 (hTv3 t).2.2.2.2.2.1 (hasDerivAt_K_of_isNormalBikeHam h t)
        ).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (hTv3 u).2.2.2.2.2.1.deriv)
        ).congr_deriv (by
          rw [cross3_cross3_left, hTK t, cross3_cross3_right, real_inner_self_eq_norm_sq (K t),
            real_inner_self_eq_norm_sq (T t)]
          dsimp [T, b]; rw [hspd t, one_pow, one_smul]; simp only [neg_smul, sub_smul]; abel))
  have hNp : ⟪N t, p 0⟫ = -deriv κ t := by
    have hd := congrArg (⟪·, N t⟫) heq
    dsimp only [T, K] at hd
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hK_rel t ht,
      hf_t.1.inner_t_n, hf_t.1.inner_n_n, hf_t.1.inner_b_n] at hd
    linarith [real_inner_comm (p 0) (N t)]
  have hBp : ⟪B t, p 0⟫ = -(κ t * (τ t - b)) := by
    have hd := congrArg (⟪·, B t⟫) heq
    dsimp only [T, K] at hd
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hK_rel t ht,
      hf_t.1.inner_t_b, hf_t.1.inner_n_b, hf_t.1.inner_b_b] at hd
    linarith [real_inner_comm (p 0) (B t)]
  have hexp := hf_t.1.eq_inner_smul_add (p 0)
  rw [hTp, hNp, hBp, neg_smul, neg_smul] at hexp; rw [hexp]; abel

/-- Global form of `p_eq_frenet_combo_on` on all of `ℝ`. -/
theorem p_eq_frenet_combo {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    {a : ℝ} (ha : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2) :
    let b := tripleProduct3 (p 0) (v 0) (deriv x 0)
    ∀ t : ℝ, p 0 = ((1 + a ^ 2 - κ t ^ 2) / 2) • deriv x t - deriv κ t • N t -
      (κ t * (τ t - b)) • B t := fun t ↦
  p_eq_frenet_combo_on isOpen_univ h hspd (isSignedFrenetFrame_iff_on_univ.mp hf) ha t (mem_univ t)

/-- **Proposition `eq:geods1`–`eq:geods3`** (`main.tex:658-677`): along non-linear `eq:ham` in
`ℝ³` with a signed Frenet frame on `s`, `(κ, τ)` solves `bikeGeodesicODE`. -/
theorem bikeGeodesicODE_of_isSignedFrenetFrameOn {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    {s : Set ℝ} (hs : IsOpen s) (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hnl : IsNonLinearCurve x) (hf : IsSignedFrenetFrameOn x (deriv x) N B κ τ s)
    {a : ℝ} (ha : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2) :
    bikeGeodesicODE κ τ a (tripleProduct3 (p 0) (v 0) (deriv x 0)) s := by
  let b := tripleProduct3 (p 0) (v 0) (deriv x 0)
  obtain ⟨_, _, hκ_an, hτ_an⟩ :=
    analyticOnNhd_of_isSignedFrenetFrameOn hs (isNormalBikeHam_analytic h).1 hspd hnl hf
  refine bikeGeodesicODE_iff.mpr ⟨(hκ_an.contDiffOn hs.uniqueDiffOn).of_le le_top,
    (hτ_an.contDiffOn hs.uniqueDiffOn).of_le le_top, fun t ht ↦ ?_⟩
  have hsn := hs.mem_nhds ht; have hf_t := sf_mem hf ht
  have hp_eq := p_eq_frenet_combo_on hs h hspd hf ha
  obtain ⟨hTK, hK_rel⟩ := K_frenet_identities hs h hspd hf
  have hc₁ : HasDerivAt (fun u ↦ (1 + a ^ 2 - κ u ^ 2) / 2) (-κ t * deriv κ t) t :=
    (((hasDerivAt_const t (1 + a ^ 2)).fun_sub
      ((hκ_an t ht).differentiableAt.hasDerivAt.pow 2)).div_const 2).congr_deriv (by ring)
  have hdot := congrArg (⟪·, N t⟫) (((((hc₁.fun_smul (hf_t.2.2.1.hasDerivAt hsn)).fun_sub
    (((hκ_an.deriv_of_isOpen hs) t ht).differentiableAt.hasDerivAt.fun_smul
      (hf_t.2.2.2.1.hasDerivAt hsn))).fun_sub (((hκ_an t ht).mul
    ((hτ_an t ht).sub analyticAt_const)).differentiableAt.hasDerivAt.fun_smul
    (hf_t.2.2.2.2.hasDerivAt hsn))).congr_of_eventuallyEq
    (Filter.mem_of_superset hsn fun u hu ↦ hp_eq u hu)).unique (hasDerivAt_const t (p 0)))
  simp only [inner_zero_left, inner_sub_left, inner_add_left, real_inner_smul_left,
    hf_t.1.inner_t_n, hf_t.1.inner_n_n, hf_t.1.inner_b_n, mul_zero, mul_one, zero_add, add_zero,
    Pi.mul_apply, Pi.sub_apply] at hdot
  have hKp : ⟪(-b) • deriv x t - (0 : ℝ) • N t - κ t • B t, ((1 + a ^ 2 - κ t ^ 2) / 2) •
      deriv x t - deriv κ t • N t - (κ t * (τ t - b)) • B t⟫ = -b := by
    rw [show (-b) • deriv x t - (0 : ℝ) • N t - κ t • B t = cross3 (r t) (v t) by
        rw [hK_rel t ht]; simp [b], ← hp_eq t ht, real_inner_comm,
      ← isNormalBikeHam_p_const h t, eq_sub_of_add_eq (isNormalBikeHam_deriv_x h t).symm,
      inner_sub_left, inner_self_cross3, sub_zero]; exact hTK t
  rw [inner_frame3_sub hf_t.1] at hKp
  refine ⟨by linarith, by linear_combination 2 * hKp, ?_⟩
  conv_rhs => rw [← show ‖p 0‖ ^ 2 = a ^ 2 + b ^ 2 by rw [ha]; ring, hp_eq t ht,
    ← real_inner_self_eq_norm_sq, inner_frame3_sub hf_t.1]
  ring

/-- Global form of `bikeGeodesicODE_of_isSignedFrenetFrameOn` on all of `ℝ`. -/
theorem bikeGeodesicODE_of_isSignedFrenetFrame {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1) (hnl : IsNonLinearCurve x)
    (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    {a : ℝ} (ha : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2) :
    bikeGeodesicODE κ τ a (tripleProduct3 (p 0) (v 0) (deriv x 0)) univ :=
  bikeGeodesicODE_of_isSignedFrenetFrameOn isOpen_univ h hspd hnl
    (isSignedFrenetFrame_iff_on_univ.mp hf) ha

/-- **Theorem 1(b)** (`main.tex:236-247`): every unit-speed normal bicycle geodesic in `ℝ³` is
either a line or admits an analytic signed Frenet–Serret frame solving `bikeGeodesicODE`. -/
theorem isNormalBikeHam_line_or_kirchhoffRod {x v p r : ℝ → EuclideanR3}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1) :
    (∃ x₀ u : EuclideanR3, ‖u‖ = 1 ∧ ∀ t : ℝ, x t = x₀ + t • u) ∨
      ∃ N B : ℝ → EuclideanR3, ∃ κ τ : ℝ → ℝ, AnalyticOnNhd ℝ N univ ∧
        AnalyticOnNhd ℝ B univ ∧ AnalyticOnNhd ℝ κ univ ∧ AnalyticOnNhd ℝ τ univ ∧
        IsSignedFrenetFrame x (deriv x) N B κ τ ∧
        let b := tripleProduct3 (p 0) (v 0) (deriv x 0); let a := √(‖p 0‖ ^ 2 - b ^ 2)
        let q := kirchhoffRodParams a b
        bikeGeodesicODE κ τ a b univ ∧ kirchhoffRodODE κ τ q.1 q.2.1 q.2.2.1 q.2.2.2 univ := by
  by_cases hnl : IsNonLinearCurve x
  · right; obtain ⟨N, B, κ, τ, hN, hB, hκ, hτ, hf⟩ :=
      exists_signedFrenetFrame_of_isNormalBikeHam h hspd hnl
    have hbg := bikeGeodesicODE_of_isSignedFrenetFrame h hspd hnl hf (Real.sq_sqrt
      (sub_nonneg.mpr <| (sq_abs (tripleProduct3 _ _ _)).symm ▸ pow_le_pow_left₀ (abs_nonneg _)
        (abs_b_le_norm_p_of_isNormalBikeHam h hspd) 2))
    exact ⟨N, B, κ, τ, hN, hB, hκ, hτ, hf, hbg,
      (bikeGeodesicODE_iff_kirchhoffRodODE κ τ _ _ univ).mp hbg⟩
  · left; rw [isNonLinearCurve_iff, not_not] at hnl; obtain ⟨x₀, u, hu⟩ := hnl
    have hx_an := (isNormalBikeHam_analytic h).1
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have := hspd 0
      simp [show x = fun _ ↦ x₀ from funext fun t ↦ by obtain ⟨s, hs⟩ := hu t; simp [hs, h0]]
        at this
    let w : EuclideanR3 := ‖u‖⁻¹ • u
    have hw : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
    have hdx_w (t : ℝ) : deriv x t = ⟪deriv x t, w⟫ • w := by
      have hd1 : HasDerivAt (fun s ↦ x s - x₀) (deriv x t) t := ((hx_an t (mem_univ t)
        ).differentiableAt.hasDerivAt.fun_sub (hasDerivAt_const t x₀)).congr_deriv (sub_zero _)
      exact (hd1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp only; obtain ⟨q, hq⟩ := hu s; symm
        rw [show x s - x₀ = (q * ‖u‖) • w by rw [hq]; simp [w, smul_smul, mul_assoc,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu_ne)], real_inner_smul_left,
          real_inner_self_eq_norm_sq, hw, one_pow, mul_one])).unique
        (((hd1.inner ℝ (hasDerivAt_const t w)).congr_deriv (by simp)).smul_const w)
    have hdot (t : ℝ) : ⟪deriv x t, w⟫ = ⟪deriv x 0, w⟫ := continuousOn_eq_const_of_sq_eq_one
      isPreconnected_univ (hx_an.deriv.continuousOn.inner continuousOn_const) (fun s _ ↦ by
        have hn := congrArg norm (hdx_w s); rw [hspd s, norm_smul, hw, mul_one,
          Real.norm_eq_abs] at hn; rw [← sq_abs, ← hn, one_pow]) (mem_univ 0) t (mem_univ t)
    exact ⟨x 0, deriv x 0, hspd 0, eq_line_of_hasDerivAt_const fun s ↦ by
      rw [← show deriv x s = deriv x 0 by rw [hdx_w s, hdot s, ← hdx_w 0]]
      exact (hx_an s (mem_univ s)).differentiableAt.hasDerivAt⟩

/-- Erratum witness (`eq:rods1`, `main.tex:191`): `κ ≡ 1, τ ≡ 0, a = b = 0` violates `2 * a₁`. -/
theorem not_verbatim_eq_rods1_unitCircle :
    let κ : ℝ → ℝ := fun _ ↦ 1; let τ : ℝ → ℝ := fun _ ↦ 0
    let a : ℝ := 0; let b : ℝ := 0; let q := kirchhoffRodParams a b
    bikeGeodesicODE κ τ a b univ ∧ kirchhoffRodODE κ τ q.1 q.2.1 q.2.2.1 q.2.2.2 univ ∧
      deriv (deriv κ) 0 ≠ κ 0 * (2 * q.1 + τ 0 * (τ 0 - q.2.1) - κ 0 ^ 2 / 2) := by
  intro κ τ a b q; have hbg : bikeGeodesicODE κ τ a b univ := bikeGeodesicODE_iff.mpr
    ⟨contDiffOn_const, contDiffOn_const, fun t _ ↦ by simp [κ, τ, a, b]⟩
  exact ⟨hbg, (bikeGeodesicODE_iff_kirchhoffRodODE κ τ a b univ).mp hbg,
    by simp [κ, τ, q, kirchhoffRodParams_def, a, b]; norm_num⟩

private lemma hasDerivAt_kirchhoff_energy {κ τ : ℝ → ℝ} (a₁ : ℝ) {a₂ a₃ t : ℝ}
    (hκ : HasDerivAt κ (deriv κ t) t) (hτ : HasDerivAt τ (deriv τ t) t)
    (hdk : HasDerivAt (deriv κ) (deriv (deriv κ) t) t)
    (hr2 : ∀ᶠ u in 𝓝 t, (κ u) ^ 2 * (2 * τ u - a₂) = a₃) : HasDerivAt (fun u ↦ (deriv κ u) ^ 2 +
      ((κ u) ^ 2 - 2 * a₁) ^ 2 / 4 + (κ u) ^ 2 * (τ u - a₂) ^ 2) (2 * deriv κ t *
      (deriv (deriv κ) t - κ t * (a₁ + τ t * (τ t - a₂) - (κ t) ^ 2 / 2))) t := by
  have sq {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' t) : HasDerivAt (fun u ↦ f u ^ 2)
    (2 * f t * f') t := (hf.pow 2).congr_deriv (by ring)
  have hsk := sq hκ; have hc (c : ℝ) : HasDerivAt (fun _ ↦ c) 0 t := hasDerivAt_const t c
  exact (((sq hdk).fun_add ((sq (hsk.fun_sub (hc (2 * a₁)))).div_const 4)).fun_add
    (hsk.fun_mul (sq (hτ.fun_sub (hc a₂))))).congr_deriv (by
      linear_combination (τ t - a₂) *
        (hsk.fun_mul (((hc 2).fun_mul hτ).fun_sub (hc a₂))).unique
          ((hc a₃).congr_of_eventuallyEq hr2))

/-- Differentiating `eq:energy` using `eq:rods2` where `κ' ≠ 0` yields repaired `eq:rods1`. -/
theorem kirchhoffRod_energy_to_rods1_of_deriv_ne_zero {κ τ : ℝ → ℝ} {a₁ a₂ a₃ a₄ : ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hκ : ContDiffOn ℝ 2 κ s) (hτ : ContDiffOn ℝ 1 τ s)
    (h_rods2 : ∀ t ∈ s, (κ t) ^ 2 * (2 * τ t - a₂) = a₃) (h_energy : ∀ t ∈ s,
      (deriv κ t) ^ 2 + ((κ t) ^ 2 - 2 * a₁) ^ 2 / 4 + (κ t) ^ 2 * (τ t - a₂) ^ 2 = a₄ ^ 2)
    {t : ℝ} (ht : t ∈ s) (hdk : deriv κ t ≠ 0) :
    deriv (deriv κ) t = κ t * (a₁ + τ t * (τ t - a₂) - (κ t) ^ 2 / 2) :=
  have hsn := hs.mem_nhds ht
  sub_eq_zero.mp ((mul_eq_zero.mp ((hasDerivAt_kirchhoff_energy a₁
    ((hκ.contDiffAt hsn).differentiableAt (by norm_num)).hasDerivAt
    ((hτ.contDiffAt hsn).differentiableAt one_ne_zero).hasDerivAt
    ((hκ.deriv_of_isOpen hs (m := 1) (by norm_num)).contDiffAt hsn |>.differentiableAt
      one_ne_zero).hasDerivAt (Filter.mem_of_superset hsn h_rods2)).unique
    ((hasDerivAt_const t (a₄ ^ 2)).congr_of_eventuallyEq
      (Filter.mem_of_superset hsn h_energy)))).resolve_left (mul_ne_zero two_ne_zero hdk))

/-- Every solution of repaired `eq:rods1`–`eq:rods2` on `ℝ` preserves `eq:energy`. -/
theorem kirchhoffRod_rods1_rods2_implies_energy_const {κ τ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (hκ : ContDiff ℝ 2 κ) (hτ : ContDiff ℝ 1 τ)
    (h1 : ∀ t, deriv (deriv κ) t = κ t * (a₁ + τ t * (τ t - a₂) - (κ t) ^ 2 / 2))
    (h2 : ∀ t, (κ t) ^ 2 * (2 * τ t - a₂) = a₃) (t : ℝ) :
    (deriv κ t) ^ 2 + ((κ t) ^ 2 - 2 * a₁) ^ 2 / 4 + (κ t) ^ 2 * (τ t - a₂) ^ 2 =
      (deriv κ 0) ^ 2 + ((κ 0) ^ 2 - 2 * a₁) ^ 2 / 4 + (κ 0) ^ 2 * (τ 0 - a₂) ^ 2 :=
  eq_const_of_hasDerivAt_zero (fun s ↦ by
    simpa [h1 s] using hasDerivAt_kirchhoff_energy a₁
      (hκ.differentiable (by norm_num) s).hasDerivAt (hτ.differentiable one_ne_zero s).hasDerivAt
      ((ContDiff.deriv' (n := 1) hκ).differentiable one_ne_zero s).hasDerivAt
      (Eventually.of_forall h2)) t

/-- Counterexample (`main.tex:201-203`): `κ ≡ 1, τ ≡ 0` solves `eq:rods2`, `eq:energy`,
¬`eq:rods1`. -/
theorem not_rods1_of_constant_energy_rods2 :
    let κ : ℝ → ℝ := fun _ ↦ 1; let τ : ℝ → ℝ := fun _ ↦ 0
    let a₁ : ℝ := 3 / 2; let a₂ : ℝ := 0; let a₃ : ℝ := 0; let a₄ : ℝ := 1
    (∀ t, (κ t) ^ 2 * (2 * τ t - a₂) = a₃) ∧ (∀ t, (deriv κ t) ^ 2 +
      ((κ t) ^ 2 - 2 * a₁) ^ 2 / 4 + (κ t) ^ 2 * (τ t - a₂) ^ 2 = a₄ ^ 2) ∧
      deriv (deriv κ) 0 ≠ κ 0 * (a₁ + τ 0 * (τ 0 - a₂) - (κ 0) ^ 2 / 2) :=
  ⟨fun _ ↦ by norm_num, fun _ ↦ by simp; norm_num, by simp; norm_num⟩

end KirchhoffRod
end
end Papers.arxiv_2208_11242
