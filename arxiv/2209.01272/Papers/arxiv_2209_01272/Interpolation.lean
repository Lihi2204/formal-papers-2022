module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moslem Zamani, Hadi Abbaszadehpeivasti,
   Etienne de Klerk, "Convergence rate analysis of the gradient descent-ascent method for
   convex-concave saddle-point problems", arXiv:2209.01272, https://arxiv.org/abs/2209.01272.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01272.Defs
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Smooth Strongly Convex and Concave Interpolation (Theorem 1.1)

This module formalizes Theorem 1.1 (`\label{T1}`, equations `\eqref{interp.1}` and
`\eqref{interp.2}`, citing Taylor–Hendrickx–Glineur 2017, Theorem 4) from Section 1 of Zamani,
Abbaszadehpeivasti, and de Klerk (`arXiv:2209.01272`) on arbitrary real Hilbert spaces:

* `Papers.arxiv_2209_01272.hasLipschitzGrad_of_hasBoundedCurvature`: Any function of bounded
  curvature `(μ, L)` with `0 ≤ μ ≤ L` admitting at least one subgradient is everywhere Fréchet
  differentiable with `L`-Lipschitz gradient equal to `gradient f`.
* `Papers.arxiv_2209_01272.IsSmoothStronglyConvexInterpolable`: Differentiable `ℱ_{μ, L}`
  interpolability for a finite family `{(x i; g i; fVal i)}`.
* `Papers.arxiv_2209_01272.isSmoothStronglyConvexInterpolable_iff_isBoundedCurvatureInterpolable`:
  Equivalence with `Optimization.IsBoundedCurvatureInterpolable` for `0 ≤ μ ≤ L`.
* `Papers.arxiv_2209_01272.taylor_hendrickx_glineur_convex`,
  `Papers.arxiv_2209_01272.taylor_hendrickx_glineur_concave`: Convex and concave
  interpolation characterizations `\eqref{interp.1}` and `\eqref{interp.2}` for `0 ≤ μ < L`.
* `Papers.arxiv_2209_01272.not_taylor_hendrickx_glineur_convex_literal`,
  `Papers.arxiv_2209_01272.not_taylor_hendrickx_glineur_convex_concrete`,
  `Papers.arxiv_2209_01272.not_taylor_hendrickx_glineur_concave_concrete`: Refutations when
  `L < μ` (where `1 - μ / L ≠ 0`, showing why `μ < L` is required in Theorem 1.1).
-/

public section

namespace Papers.arxiv_2209_01272

open scoped RealInnerProductSpace
open Set PaperLib.Optimization.FirstOrder

section Interpolation

private lemma convexOn_second_diff_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} (hf : Optimization.HasBoundedCurvature μ L f) (hμ : 0 ≤ μ) (z h : E) :
    0 ≤ f (z + h) + f (z - h) - 2 * f z ∧ f (z + h) + f (z - h) - 2 * f z ≤ L * ‖h‖ ^ 2 := by
  have hconv : ConvexOn ℝ univ f := strongConvexOn_zero.1 (hf.strongConvexOn.mono hμ)
  have hmid_eq : (1 / 2 : ℝ) • (z + h) + (1 / 2 : ℝ) • (z - h) = z := by
    rw [smul_add, smul_sub]
    have hz : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = z := by
      rw [← add_smul]
      norm_num
    calc (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • h + ((1 / 2 : ℝ) • z - (1 / 2 : ℝ) • h)
        = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z := by abel
      _ = z := hz
  have h1 := hconv.2 (mem_univ (z + h)) (mem_univ (z - h))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h2 := hf.convexOn_half_mul_norm_sq_sub.2 (mem_univ (z + h)) (mem_univ (z - h))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, hmid_eq] at h1 h2
  have hpar := parallelogram_law_with_norm ℝ z h
  have h2' : 2 * (L / 2 * ‖z‖ ^ 2 - f z) ≤
      L / 2 * (‖z + h‖ ^ 2 + ‖z - h‖ ^ 2) - (f (z + h) + f (z - h)) := by linarith
  rw [hpar] at h2'
  exact ⟨by linarith, by linarith⟩

private lemma convexOn_slope_pos_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (hconv : ConvexOn ℝ univ f) (z v : E) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (f (z + s • v) - f z) / s ≤ (f (z + t • v) - f z) / t := by
  have ht : 0 < t := hs.trans_le hst
  set a : ℝ := s / t
  have ha0 : 0 ≤ a := div_nonneg hs.le ht.le
  have ha1 : a ≤ 1 := (div_le_one ht).2 hst
  have hcomb : (1 - a) • z + a • (z + t • v) = z + s • v := by
    rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ ht.ne']
    abel
  have hc := hconv.2 (mem_univ z) (mem_univ (z + t • v)) (sub_nonneg.2 ha1) ha0 (by ring)
  simp only [smul_eq_mul, hcomb] at hc
  have hle : f (z + s • v) - f z ≤ a * (f (z + t • v) - f z) := by linarith
  have hdiv : (f (z + s • v) - f z) / s ≤ (a * (f (z + t • v) - f z)) / s :=
    div_le_div_of_nonneg_right hle hs.le
  rwa [show a * (f (z + t • v) - f z) / s = (f (z + t • v) - f z) / t by
    dsimp only [a]; field_simp [hs.ne', ht.ne']] at hdiv

private lemma convexOn_slope_neg_antitone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} (hconv : ConvexOn ℝ univ f) (z v : E) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    (f z - f (z - t • v)) / t ≤ (f z - f (z - s • v)) / s := by
  have h := convexOn_slope_pos_mono hconv z (-v) hs hst
  simp only [smul_neg, ← sub_eq_add_neg] at h
  have h1 : (f z - f (z - t • v)) / t = -((f (z - t • v) - f z) / t) := by ring
  have h2 : (f z - f (z - s • v)) / s = -((f (z - s • v) - f z) / s) := by ring
  linarith

private lemma convexOn_slope_neg_le_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L : ℝ} {f : E → ℝ}
    (hf : Optimization.HasBoundedCurvature μ L f) (hμ : 0 ≤ μ) (z v : E) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    (f z - f (z - t • v)) / t ≤ (f (z + s • v) - f z) / s := by
  have hconv : ConvexOn ℝ univ f := strongConvexOn_zero.1 (hf.strongConvexOn.mono hμ)
  set m := min s t
  have hm : 0 < m := lt_min hs ht
  have h1 := convexOn_slope_neg_antitone hconv z v hm (min_le_right s t)
  have h2 : (f z - f (z - m • v)) / m ≤ (f (z + m • v) - f z) / m := by
    have h0 := (convexOn_second_diff_le hf hμ z (m • v)).1
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  have h3 := convexOn_slope_pos_mono hconv z v hm (min_le_left s t)
  exact h1.trans (h2.trans h3)

private noncomputable def bcDirDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (z v : E) : ℝ :=
  sInf (Set.range fun t : Ioi (0 : ℝ) ↦ (f (z + t.1 • v) - f z) / t.1)

private lemma bcDirDeriv_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} (hf : Optimization.HasBoundedCurvature μ L f) (hμ : 0 ≤ μ)
    (z v : E) {t : ℝ} (ht : 0 < t) :
    (f z - f (z - t • v)) / t ≤ bcDirDeriv f z v ∧
      bcDirDeriv f z v ≤ (f (z + t • v) - f z) / t ∧
      (f (z + t • v) - f z) / t - (f z - f (z - t • v)) / t ≤ L * t * ‖v‖ ^ 2 := by
  have hbdd : BddBelow (Set.range fun s : Ioi (0 : ℝ) ↦ (f (z + s.1 • v) - f z) / s.1) := by
    refine ⟨(f z - f (z - t • v)) / t, ?_⟩
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    exact convexOn_slope_neg_le_pos hf hμ z v hs ht
  refine ⟨le_csInf (Set.range_nonempty _) ?_, csInf_le hbdd ⟨⟨t, ht⟩, rfl⟩, ?_⟩
  · rintro _ ⟨⟨s, hs⟩, rfl⟩
    exact convexOn_slope_neg_le_pos hf hμ z v hs ht
  · have hup := (convexOn_second_diff_le hf hμ z (t • v)).2
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at hup
    have hdiv := div_le_div_of_nonneg_right hup ht.le
    have hlhs : (f (z + t • v) + f (z - t • v) - 2 * f z) / t =
        (f (z + t • v) - f z) / t - (f z - f (z - t • v)) / t := by
      field_simp [ht.ne']; ring
    have hrhs : L * (t ^ 2 * ‖v‖ ^ 2) / t = L * t * ‖v‖ ^ 2 := by
      field_simp [ht.ne']
    linarith

private lemma eq_of_abs_le_mul_forall_pos {a C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → |a| ≤ C * t) : a = 0 := by
  by_contra hne
  have ha : 0 < |a| := abs_pos.2 hne
  have h1 := h (|a| / (2 * (C + 1))) (by positivity)
  have h2 : C * (|a| / (2 * (C + 1))) ≤ |a| / 2 := by
    have hC1 : C ≤ C + 1 := le_add_of_nonneg_right zero_le_one
    calc C * (|a| / (2 * (C + 1)))
        ≤ (C + 1) * (|a| / (2 * (C + 1))) :=
          mul_le_mul_of_nonneg_right hC1 (by positivity)
      _ = |a| / 2 := by field_simp [show C + 1 ≠ 0 by positivity]
  linarith

private lemma bcDirDeriv_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} (hf : Optimization.HasBoundedCurvature μ L f) (hμ : 0 ≤ μ)
    (hL : 0 ≤ L) (z v : E) :
    bcDirDeriv f z (-v) = -bcDirDeriv f z v := by
  have hdiff0 : bcDirDeriv f z (-v) + bcDirDeriv f z v = 0 := by
    apply eq_of_abs_le_mul_forall_pos (C := L * ‖v‖ ^ 2) (by positivity)
    intro t ht
    obtain ⟨hn1, hp1, hd1⟩ := bcDirDeriv_bounds hf hμ z v ht
    obtain ⟨hn2, hp2, hd2⟩ := bcDirDeriv_bounds hf hμ z (-v) ht
    have hsp : (f (z + t • (-v)) - f z) / t = -((f z - f (z - t • v)) / t) := by
      simp only [smul_neg, ← sub_eq_add_neg]; ring
    have hsn : (f z - f (z - t • (-v))) / t = -((f (z + t • v) - f z) / t) := by
      simp only [smul_neg, sub_neg_eq_add]; ring
    rw [hsp] at hp2
    rw [hsn] at hn2
    rw [abs_le]
    constructor <;> linarith
  linarith

private lemma bcDirDeriv_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} (hf : Optimization.HasBoundedCurvature μ L f) (hμ : 0 ≤ μ)
    (hL : 0 ≤ L) (z : E) (r : ℝ) (v : E) :
    bcDirDeriv f z (r • v) = r * bcDirDeriv f z v := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hpos : 0 < -r := neg_pos.2 hr
    have hpos_smul : bcDirDeriv f z ((-r) • v) = (-r) * bcDirDeriv f z v := by
      have hdiff0 : bcDirDeriv f z ((-r) • v) - (-r) * bcDirDeriv f z v = 0 := by
        apply eq_of_abs_le_mul_forall_pos (C := (-r) ^ 2 * L * ‖v‖ ^ 2) (by positivity)
        intro t ht
        have hrt : 0 < (-r) * t := mul_pos hpos ht
        obtain ⟨hn1, hp1, hd1⟩ := bcDirDeriv_bounds hf hμ z v hrt
        obtain ⟨hn2, hp2, hd2⟩ := bcDirDeriv_bounds hf hμ z ((-r) • v) ht
        have hsp : (f (z + t • ((-r) • v)) - f z) / t =
            (-r) * ((f (z + ((-r) * t) • v) - f z) / ((-r) * t)) := by
          rw [smul_smul, mul_comm t (-r)]
          set A := f (z + ((-r) * t) • v) - f z
          field_simp [hpos.ne', hr.ne, ht.ne']
        have hsn : (f z - f (z - t • ((-r) • v))) / t =
            (-r) * ((f z - f (z - ((-r) * t) • v)) / ((-r) * t)) := by
          rw [smul_smul, mul_comm t (-r)]
          set B := f z - f (z - ((-r) * t) • v)
          field_simp [hpos.ne', hr.ne, ht.ne']
        rw [hsp] at hp2; rw [hsn] at hn2
        have hm1 := mul_le_mul_of_nonneg_left hn1 hpos.le
        have hm2 := mul_le_mul_of_nonneg_left hp1 hpos.le
        have hm3 := mul_le_mul_of_nonneg_left hd1 hpos.le
        rw [abs_le]
        constructor <;> linarith
      linarith
    rw [show r • v = -((-r) • v) by rw [neg_smul, neg_neg],
      bcDirDeriv_neg hf hμ hL z ((-r) • v), hpos_smul]
    ring
  · simp only [zero_smul, zero_mul, bcDirDeriv, smul_zero, add_zero, sub_self, zero_div]
    have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
    rw [Set.range_const, csInf_singleton]
  · have hdiff0 : bcDirDeriv f z (r • v) - r * bcDirDeriv f z v = 0 := by
      apply eq_of_abs_le_mul_forall_pos (C := r ^ 2 * L * ‖v‖ ^ 2) (by positivity)
      intro t ht
      have hrt : 0 < r * t := mul_pos hr ht
      obtain ⟨hn1, hp1, hd1⟩ := bcDirDeriv_bounds hf hμ z v hrt
      obtain ⟨hn2, hp2, hd2⟩ := bcDirDeriv_bounds hf hμ z (r • v) ht
      have hsp : (f (z + t • (r • v)) - f z) / t =
          r * ((f (z + (r * t) • v) - f z) / (r * t)) := by
        rw [smul_smul, mul_comm t r]
        field_simp [hr.ne', ht.ne']
      have hsn : (f z - f (z - t • (r • v))) / t =
          r * ((f z - f (z - (r * t) • v)) / (r * t)) := by
        rw [smul_smul, mul_comm t r]
        field_simp [hr.ne', ht.ne']
      rw [hsp] at hp2; rw [hsn] at hn2
      have hm1 := mul_le_mul_of_nonneg_left hn1 hr.le
      have hm2 := mul_le_mul_of_nonneg_left hp1 hr.le
      have hm3 := mul_le_mul_of_nonneg_left hd1 hr.le
      rw [abs_le]
      constructor <;> linarith
    linarith

private lemma bcDirDeriv_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} (hf : Optimization.HasBoundedCurvature μ L f) (hμ : 0 ≤ μ)
    (hL : 0 ≤ L) (z u v : E) :
    bcDirDeriv f z (u + v) = bcDirDeriv f z u + bcDirDeriv f z v := by
  have hconv : ConvexOn ℝ univ f := strongConvexOn_zero.1 (hf.strongConvexOn.mono hμ)
  have hsub : ∀ a b : E, bcDirDeriv f z (a + b) ≤ bcDirDeriv f z a + bcDirDeriv f z b := by
    intro a b
    have hdiff_le : bcDirDeriv f z (a + b) - (bcDirDeriv f z a + bcDirDeriv f z b) ≤ 0 := by
      by_contra hgt
      push Not at hgt
      set d := bcDirDeriv f z (a + b) - (bcDirDeriv f z a + bcDirDeriv f z b)
      set C := L * (‖a‖ ^ 2 + ‖b‖ ^ 2) + 1
      have hC : 0 < C := by positivity
      set t := d / (2 * C)
      have ht : 0 < t := div_pos hgt (by positivity)
      have ht2 : 0 < t / 2 := half_pos ht
      have hcomb : (1 / 2 : ℝ) • (z + t • a) + (1 / 2 : ℝ) • (z + t • b) =
          z + (t / 2) • (a + b) := by
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_add]
        have hz : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = z := by
          rw [← add_smul]; norm_num
        have hha : (1 / 2 : ℝ) * t = t / 2 := by ring
        rw [hha]
        calc (1 / 2 : ℝ) • z + (t / 2) • a + ((1 / 2 : ℝ) • z + (t / 2) • b)
            = ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z) + ((t / 2) • a + (t / 2) • b) := by abel
          _ = z + ((t / 2) • a + (t / 2) • b) := by rw [hz]
      have hc := hconv.2 (mem_univ (z + t • a)) (mem_univ (z + t • b))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul, hcomb] at hc
      have hslope : (f (z + (t / 2) • (a + b)) - f z) / (t / 2) ≤
          (f (z + t • a) - f z) / t + (f (z + t • b) - f z) / t := by
        have hm := div_le_div_of_nonneg_right (by linarith : f (z + (t / 2) • (a + b)) - f z ≤
          (1 / 2) * (f (z + t • a) - f z) + (1 / 2) * (f (z + t • b) - f z)) ht2.le
        have hrhs : ((1 / 2) * (f (z + t • a) - f z) + (1 / 2) * (f (z + t • b) - f z)) /
            (t / 2) = (f (z + t • a) - f z) / t + (f (z + t • b) - f z) / t := by
          field_simp [ht.ne']
        exact hm.trans_eq hrhs
      obtain ⟨_, hp_ab, _⟩ := bcDirDeriv_bounds hf hμ z (a + b) ht2
      obtain ⟨hn_a, _, hd_a⟩ := bcDirDeriv_bounds hf hμ z a ht
      obtain ⟨hn_b, _, hd_b⟩ := bcDirDeriv_bounds hf hμ z b ht
      have hupper : bcDirDeriv f z (a + b) ≤
          bcDirDeriv f z a + bcDirDeriv f z b + L * t * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
        linarith
      have hC_mul : L * t * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ d / 2 := by
        have h1 : L * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ C := by dsimp only [C]; linarith
        have h2 : L * t * (‖a‖ ^ 2 + ‖b‖ ^ 2) = (L * (‖a‖ ^ 2 + ‖b‖ ^ 2)) * t := by ring
        rw [h2]
        calc (L * (‖a‖ ^ 2 + ‖b‖ ^ 2)) * t
            ≤ C * t := mul_le_mul_of_nonneg_right h1 ht.le
          _ = d / 2 := by dsimp only [t]; field_simp [hC.ne']
      linarith
    linarith
  have h1 := hsub u v
  have h2 := hsub (-u) (-v)
  rw [show -u + -v = -(u + v) by abel, bcDirDeriv_neg hf hμ hL, bcDirDeriv_neg hf hμ hL,
    bcDirDeriv_neg hf hμ hL] at h2
  linarith

/-- Any function of bounded curvature `(μ, L)` with `0 ≤ μ ≤ L` on a real Hilbert space that
admits at least one subgradient is everywhere Fréchet differentiable with `L`-Lipschitz
gradient equal to `gradient f`. -/
theorem hasLipschitzGrad_of_hasBoundedCurvature {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L) {f : E → ℝ}
    (hf : Optimization.HasBoundedCurvature μ L f)
    {x₀ g₀ : E} (hg₀ : g₀ ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x₀) :
    TauCeti.HasLipschitzGrad L f (gradient f) := by
  have hL : 0 ≤ L := hμ.trans hμL
  have hg₀_ineq : ∀ y : E, f x₀ + ⟪g₀, y - x₀⟫ ≤ f y := by
    simpa only [innerₗ_apply_apply, real_inner_comm] using
      (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).1 hg₀
  have hfd_at : ∀ z : E, ∃ gz : E, HasFDerivAt f (innerSL ℝ gz) z := by
    intro z
    set linMap : E →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ bcDirDeriv f z v
        map_add' := fun u v ↦ bcDirDeriv_add hf hμ hL z u v
        map_smul' := fun r v ↦ by simpa [smul_eq_mul] using bcDirDeriv_smul hf hμ hL z r v }
    set C : ℝ := |f z| + L + |f x₀| + ‖g₀‖ * ‖z - x₀‖ + ‖g₀‖ + 1
    have hC_pos : 0 < C := by positivity
    have hunit : ∀ w : E, ‖w‖ ≤ 1 → |linMap w| ≤ C := by
      have hpos_bound : ∀ u : E, ‖u‖ ≤ 1 → linMap u ≤ C := by
        intro u hu
        obtain ⟨_, hp1, _⟩ := bcDirDeriv_bounds hf hμ z u one_pos
        simp only [one_smul, div_one] at hp1
        have hsec := (convexOn_second_diff_le hf hμ z u).2
        have hsub := hg₀_ineq (z - u)
        have hinner : -⟪g₀, (z - u) - x₀⟫ ≤ ‖g₀‖ * ‖z - x₀‖ + ‖g₀‖ := by
          have heq : (z - u) - x₀ = (z - x₀) - u := by abel
          rw [heq, inner_sub_right]
          have h1 : -⟪g₀, z - x₀⟫ ≤ ‖g₀‖ * ‖z - x₀‖ :=
            (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
          have h2 : ⟪g₀, u⟫ ≤ ‖g₀‖ * 1 :=
            (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
          linarith
        have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
        have hLu2 : L * ‖u‖ ^ 2 ≤ L * 1 := mul_le_mul_of_nonneg_left hu2 hL
        have hfz : f z ≤ |f z| := le_abs_self _
        have hfx0 : -f x₀ ≤ |f x₀| := neg_le_abs _
        change bcDirDeriv f z u ≤ C
        dsimp only [C]
        linarith
      intro w hw
      rw [abs_le]
      refine ⟨?_, hpos_bound w hw⟩
      have hneg := hpos_bound (-w) (by simpa [norm_neg] using hw)
      rw [map_neg] at hneg
      linarith
    have hbound : ∃ K : ℝ, ∀ v : E, ‖linMap v‖ ≤ K * ‖v‖ := by
      refine ⟨C, fun v ↦ ?_⟩
      by_cases hv : v = 0
      · subst hv; simp
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
        set w : E := (‖v‖⁻¹) • v
        have hw_norm : ‖w‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
        have hw_bd := hunit w hw_norm.le
        have hlin_w : linMap w = ‖v‖⁻¹ * linMap v := by
          dsimp only [w]; rw [map_smul, smul_eq_mul]
        rw [hlin_w, abs_mul, abs_of_nonneg (inv_nonneg.2 hv_pos.le)] at hw_bd
        rw [Real.norm_eq_abs]
        have hmul := mul_le_mul_of_nonneg_left hw_bd hv_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul, mul_comm] at hmul
    set contLin : E →L[ℝ] ℝ := LinearMap.mkContinuousOfExistsBound linMap hbound
    set gz : E := (InnerProductSpace.toDual ℝ E).symm contLin
    refine ⟨gz, ?_⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hε (add_pos_of_nonneg_of_pos hL one_pos))]
      with h hh
    have hh_lt : ‖h‖ < ε / (L + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hinner_eq : innerSL ℝ gz h = bcDirDeriv f z h := by
      have hdual := (InnerProductSpace.toDual ℝ E).apply_symm_apply contLin
      have hval := congrArg (fun φ : StrongDual ℝ E ↦ φ h) hdual
      simp [gz, contLin, linMap] at hval ⊢
    have hdiff_bounds : 0 ≤ f (z + h) - f z - innerSL ℝ gz h ∧
        f (z + h) - f z - innerSL ℝ gz h ≤ L * ‖h‖ ^ 2 := by
      rw [hinner_eq]
      obtain ⟨hn, hp, _⟩ := bcDirDeriv_bounds hf hμ z h one_pos
      simp only [one_smul, div_one] at hn hp
      have hsec := (convexOn_second_diff_le hf hμ z h).2
      exact ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hdiff_bounds.1]
    have hL_mul : L * ‖h‖ ≤ ε := by
      have h1 : L * ‖h‖ ≤ (L + 1) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
      have h2 : (L + 1) * ‖h‖ < ε := (lt_div_iff₀' (by positivity)).1 hh_lt
      linarith
    calc f (z + h) - f z - innerSL ℝ gz h
        ≤ L * ‖h‖ ^ 2 := hdiff_bounds.2
      _ = (L * ‖h‖) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hL_mul (norm_nonneg h)
  have hfd_grad : ∀ z : E, HasFDerivAt f (innerSL ℝ (gradient f z)) z := by
    intro z
    obtain ⟨gz, hgz⟩ := hfd_at z
    have hEq : gradient f z = gz := (hasGradientAt_iff_hasFDerivAt_innerSL.2 hgz).gradient
    rwa [hEq]
  have hbc_neg : Optimization.HasBoundedCurvature (-L) L f :=
    hf.mono (by linarith) le_rfl
  exact (Optimization.hasBoundedCurvature_neg_self_iff_hasLipschitzGrad hL hfd_grad).1 hbc_neg

section CompleteInterp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A finite family `{(x i, g i, fVal i)}_{i : ι}` is `ℱ_{μ, L}`-interpolable in the sense of
`arXiv:2209.01272` (Section 1, Notation) if there exists a differentiable `L`-smooth,
`μ`-strongly convex function `f : E → ℝ` satisfying `f (x i) = fVal i` and
`HasGradientAt f (g i) (x i)` for every `i : ι`. -/
def IsSmoothStronglyConvexInterpolable (μ L : ℝ) {ι : Type*} (x g : ι → E)
    (fVal : ι → ℝ) : Prop :=
  ∃ f : E → ℝ,
    StrongConvexOn univ μ f ∧
      TauCeti.HasLipschitzGrad L f (gradient f) ∧
      ∀ i : ι, f (x i) = fVal i ∧ HasGradientAt f (g i) (x i)

/-- Equivalence between differentiable `ℱ_{μ, L}`-interpolability and
`Optimization.IsBoundedCurvatureInterpolable` on any real Hilbert space for `0 ≤ μ ≤ L`. -/
theorem isSmoothStronglyConvexInterpolable_iff_isBoundedCurvatureInterpolable {μ L : ℝ}
    (hμ : 0 ≤ μ) (hμL : μ ≤ L) {ι : Type*} (x g : ι → E) (fVal : ι → ℝ) :
    IsSmoothStronglyConvexInterpolable μ L x g fVal ↔
      Optimization.IsBoundedCurvatureInterpolable μ L x g fVal := by
  have hL : 0 ≤ L := hμ.trans hμL
  constructor
  · rintro ⟨f, hsc, hsm, hinterp⟩
    have hbc_neg : Optimization.HasBoundedCurvature (-L) L f :=
      (Optimization.hasBoundedCurvature_neg_self_iff_hasLipschitzGrad hL
        (fun z ↦ hsm.hasFDerivAt z)).2 hsm
    refine ⟨f, Optimization.hasBoundedCurvature_iff.2 ⟨hsc, hbc_neg.2⟩, fun i ↦ ?_⟩
    refine ⟨(hinterp i).1, ?_⟩
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y
    have hconv : ConvexOn ℝ univ f := strongConvexOn_zero.1 (hsc.mono hμ)
    have hfd := hasGradientAt_iff_hasFDerivAt_innerSL.1 (hinterp i).2
    have htan := hconv.add_inner_le_of_hasFDerivAt (g := fun _ ↦ g i) hfd y
    simpa only [innerₗ_apply_apply, real_inner_comm] using htan
  · rintro ⟨f, hf, hinterp⟩
    rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
    · refine ⟨fun z : E ↦ μ / 2 * ‖z‖ ^ 2, ?_, ?_, fun i ↦ hEmpty.elim i⟩
      · rw [strongConvexOn_iff_convex]
        simpa only [sub_self] using convexOn_const (0 : ℝ) convex_univ
      · have hfd : ∀ z : E,
            HasFDerivAt (fun w : E ↦ μ / 2 * ‖w‖ ^ 2) (innerSL ℝ (μ • z)) z := by
          intro z
          have h1 := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt z).const_mul μ
          have heq : (fun w : E ↦ μ / 2 * ‖w‖ ^ 2) = fun w : E ↦ μ * (‖w‖ ^ 2 / 2) := by
            ext w; ring
          rw [heq]
          refine h1.congr_fderiv ?_
          ext v; simp
        have hgrad : ∀ z : E, gradient (fun w : E ↦ μ / 2 * ‖w‖ ^ 2) z = μ • z := fun z ↦
          (hasGradientAt_iff_hasFDerivAt_innerSL.2 (hfd z)).gradient
        refine TauCeti.hasLipschitzGrad_iff.2 ⟨hL, fun z ↦ by rw [hgrad]; exact hfd z, ?_⟩
        intro z₁ z₂
        rw [hgrad, hgrad, ← smul_sub, norm_smul, Real.norm_of_nonneg hμ]
        exact mul_le_mul_of_nonneg_right hμL (norm_nonneg _)
    · have hsm : TauCeti.HasLipschitzGrad L f (gradient f) :=
        hasLipschitzGrad_of_hasBoundedCurvature hμ hμL hf (hinterp i₀).2
      refine ⟨f, hf.strongConvexOn, hsm, fun i ↦ ⟨(hinterp i).1, ?_⟩⟩
      have hfd := hasGradientAt_iff_hasFDerivAt_innerSL.2 (hsm.hasFDerivAt (x i))
      have hconv : ConvexOn ℝ univ f := strongConvexOn_zero.1 (hf.strongConvexOn.mono hμ)
      have hgi : ∀ y : E, f (x i) + ⟪g i, y - x i⟫ ≤ f y := by
        simpa only [innerₗ_apply_apply, real_inner_comm] using
          (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).1 (hinterp i).2
      have hgrad_eq : g i = gradient f (x i) := by
        set d : E := g i - gradient f (x i)
        have hle_t : ∀ t : ℝ, 0 < t → t * ‖d‖ ^ 2 ≤ L / 2 * (t ^ 2 * ‖d‖ ^ 2) := by
          intro t ht
          have h1 := hgi (x i + t • d)
          have h2 := hsm.apply_le_add_inner_add_div_norm_sq (x i) (x i + t • d)
          simp only [add_sub_cancel_left] at h1 h2
          rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at h2
          rw [real_inner_smul_right] at h1 h2
          have hsub : t * ⟪d, d⟫ ≤ L / 2 * (t ^ 2 * ‖d‖ ^ 2) := by
            have hd_in : ⟪d, d⟫ = ⟪g i, d⟫ - ⟪gradient f (x i), d⟫ := inner_sub_left _ _ _
            rw [hd_in]
            linarith
          rwa [real_inner_self_eq_norm_sq] at hsub
        have hd0 : ‖d‖ ^ 2 = 0 := by
          by_contra hne
          have hpos : 0 < ‖d‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
          have h1 := hle_t (1 / (L + 1)) (by positivity)
          have h2 : L / 2 * ((1 / (L + 1)) ^ 2 * ‖d‖ ^ 2) < (1 / (L + 1)) * ‖d‖ ^ 2 := by
            have hlt : L / 2 * (1 / (L + 1)) < 1 := by
              rw [show L / 2 * (1 / (L + 1)) = L / (2 * (L + 1)) by field_simp,
                div_lt_one (by positivity)]
              linarith
            nlinarith [show (0 : ℝ) < (1 / (L + 1)) * ‖d‖ ^ 2 by positivity]
          linarith
        have hnorm0 : ‖d‖ = 0 := sq_eq_zero_iff.1 hd0
        exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
      rw [hgrad_eq]
      exact hasGradientAt_iff_hasFDerivAt_innerSL.2 hfd

/-- **Theorem 1.1** (`\label{T1}`, equation `\eqref{interp.1}`, Taylor–Hendrickx–Glineur 2017,
Theorem 4): Necessary and sufficient conditions for `ℱ_{μ, L}`-interpolability by a differentiable
`L`-smooth `μ`-strongly convex function (under the intended regime `0 ≤ μ < L` ensuring
`1 - μ / L > 0`). -/
theorem taylor_hendrickx_glineur_convex {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L)
    {ι : Type*} [Finite ι] (x g : ι → E) (fVal : ι → ℝ) :
    IsSmoothStronglyConvexInterpolable μ L x g fVal ↔
      ∀ i j : ι,
        1 / (2 * (1 - μ / L)) *
            (1 / L * ‖g i - g j‖ ^ 2 + μ * ‖x i - x j‖ ^ 2 -
              2 * μ / L * ⟪g j - g i, x j - x i⟫) ≤
          fVal i - fVal j - ⟪g j, x i - x j⟫ := by
  rw [isSmoothStronglyConvexInterpolable_iff_isBoundedCurvatureInterpolable hμ hμL.le]
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · constructor
    · intro _ i; exact hEmpty.elim i
    · intro _
      refine ⟨fun z : E ↦ μ / 2 * ‖z‖ ^ 2,
        (Optimization.hasBoundedCurvature_half_mul_norm_sq μ).mono le_rfl hμL.le,
        fun i ↦ hEmpty.elim i⟩
  · rw [Optimization.isBoundedCurvatureInterpolable_iff hμ hμL x g fVal]
    constructor <;> intro h i j <;> have hij := h i j <;>
      simp only [Optimization.pepInterpolationResidual_def] at hij ⊢ <;> linarith

/-- **Theorem 1.1 (concave counterpart)** (equation `\eqref{interp.2}`): Necessary and sufficient
conditions for interpolability by a differentiable `L`-smooth `μ`-strongly concave function
(`-f ∈ ℱ_{μ, L}`). -/
theorem taylor_hendrickx_glineur_concave {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L)
    {ι : Type*} [Finite ι] (x g : ι → E) (fVal : ι → ℝ) :
    IsSmoothStronglyConvexInterpolable μ L x (-g) (-fVal) ↔
      ∀ i j : ι,
        1 / (2 * (1 - μ / L)) *
            (1 / L * ‖g i - g j‖ ^ 2 + μ * ‖x i - x j‖ ^ 2 +
              2 * μ / L * ⟪g j - g i, x j - x i⟫) ≤
          -fVal i + fVal j + ⟪g j, x i - x j⟫ := by
  rw [taylor_hendrickx_glineur_convex hμ hμL x (-g) (-fVal)]
  constructor <;> intro h i j <;> have hij := h i j <;>
    simp only [Pi.neg_apply, neg_sub_neg, inner_neg_left] at hij ⊢
  · rw [show g j - g i = -(g i - g j) by abel, norm_neg] at hij
    have h2 : ⟪g i - g j, x j - x i⟫ = -⟪g j - g i, x j - x i⟫ := by
      rw [show g i - g j = -(g j - g i) by abel, inner_neg_left]
    rw [h2] at hij
    linarith
  · rw [show g j - g i = -(g i - g j) by abel, norm_neg]
    have h2 : ⟪g i - g j, x j - x i⟫ = -⟪g j - g i, x j - x i⟫ := by
      rw [show g i - g j = -(g j - g i) by abel, inner_neg_left]
    rw [h2]
    linarith

/-- On any nontrivial real Hilbert space `E`, no function is simultaneously `L`-smooth and
`μ`-strongly convex when `L < μ`. -/
theorem not_isSmoothStronglyConvexInterpolable_of_lt [Nontrivial E] {μ L : ℝ} (hLμ : L < μ)
    {ι : Type*} (x g : ι → E) (fVal : ι → ℝ) :
    ¬ IsSmoothStronglyConvexInterpolable μ L x g fVal := by
  rintro ⟨f, hsc, hsm, _⟩
  have hle : μ ≤ L := hsc.le_of_hasLipschitzGrad hsm
  linarith

/-- Literal refutation of Theorem 1.1 (`\label{T1}`, `minimax_v_arXiv.tex:147-155`) when `L < μ`
on any nontrivial Hilbert space `E`: on the 1-point family `(0, 0, 0)`, condition `\eqref{interp.1}`
holds (`0 ≤ 0`, with nonzero denominator `1 - μ / L < 0`), while `ℱ_{μ, L}(E)` is empty. -/
theorem not_taylor_hendrickx_glineur_convex_literal [Nontrivial E] {μ L : ℝ} (hLμ : L < μ) :
    ¬ (IsSmoothStronglyConvexInterpolable μ L (fun _ : Unit ↦ (0 : E)) (fun _ ↦ 0) (fun _ ↦ 0) ↔
      ∀ (_ _ : Unit),
        1 / (2 * (1 - μ / L)) *
            (1 / L * ‖(0 : E) - 0‖ ^ 2 + μ * ‖(0 : E) - 0‖ ^ 2 -
              2 * μ / L * ⟪(0 : E) - 0, (0 : E) - 0⟫) ≤
          (0 : ℝ) - 0 - ⟪(0 : E), (0 : E) - 0⟫) := by
  intro hiff
  have hrhs : ∀ (_ _ : Unit),
      1 / (2 * (1 - μ / L)) *
          (1 / L * ‖(0 : E) - 0‖ ^ 2 + μ * ‖(0 : E) - 0‖ ^ 2 -
            2 * μ / L * ⟪(0 : E) - 0, (0 : E) - 0⟫) ≤
        (0 : ℝ) - 0 - ⟪(0 : E), (0 : E) - 0⟫ := by
    intro _ _; simp
  exact not_isSmoothStronglyConvexInterpolable_of_lt hLμ
    (fun _ : Unit ↦ (0 : E)) (fun _ ↦ 0) (fun _ ↦ 0) (hiff.2 hrhs)

/-- Concrete positive-parameter counterexample on `ℝ` (`μ = 2 ∈ [0, ∞)`, `L = 1 ∈ (0, ∞)`,
`1 - μ / L = -1 ≠ 0`) refuting the unguarded literal statement of Theorem 1.1
(`minimax_v_arXiv.tex:147-155`). -/
theorem not_taylor_hendrickx_glineur_convex_concrete :
    (0 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) - 2 / 1 ≠ 0 ∧
      ¬ (IsSmoothStronglyConvexInterpolable 2 1 (fun _ : Unit ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 0) ↔
        ∀ (_ _ : Unit),
          1 / (2 * (1 - 2 / 1)) *
              (1 / 1 * ‖(0 : ℝ) - 0‖ ^ 2 + 2 * ‖(0 : ℝ) - 0‖ ^ 2 -
                2 * 2 / 1 * ⟪(0 : ℝ) - 0, (0 : ℝ) - 0⟫) ≤
            (0 : ℝ) - 0 - ⟪(0 : ℝ), (0 : ℝ) - 0⟫) :=
  ⟨by norm_num, by norm_num, by norm_num,
    not_taylor_hendrickx_glineur_convex_literal (E := ℝ) (by norm_num : (1 : ℝ) < 2)⟩

/-- Concrete positive-parameter counterexample on `ℝ` (`μ = 2 ∈ [0, ∞)`, `L = 1 ∈ (0, ∞)`,
`1 - μ / L = -1 ≠ 0`) refuting the unguarded literal concave counterpart `\eqref{interp.2}`
(`minimax_v_arXiv.tex:157-163`). -/
theorem not_taylor_hendrickx_glineur_concave_concrete :
    (0 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) - 2 / 1 ≠ 0 ∧
      ¬ (IsSmoothStronglyConvexInterpolable 2 1
          (fun _ : Unit ↦ (0 : ℝ)) (-(fun _ : Unit ↦ (0 : ℝ))) (-(fun _ : Unit ↦ (0 : ℝ))) ↔
        ∀ (_ _ : Unit),
          1 / (2 * (1 - 2 / 1)) *
              (1 / 1 * ‖(0 : ℝ) - 0‖ ^ 2 + 2 * ‖(0 : ℝ) - 0‖ ^ 2 +
                2 * 2 / 1 * ⟪(0 : ℝ) - 0, (0 : ℝ) - 0⟫) ≤
            -(0 : ℝ) + 0 + ⟪(0 : ℝ), (0 : ℝ) - 0⟫) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun hiff ↦ ?_⟩
  have hrhs : ∀ (_ _ : Unit),
      1 / (2 * (1 - 2 / 1)) *
          (1 / 1 * ‖(0 : ℝ) - 0‖ ^ 2 + 2 * ‖(0 : ℝ) - 0‖ ^ 2 +
            2 * 2 / 1 * ⟪(0 : ℝ) - 0, (0 : ℝ) - 0⟫) ≤
        -(0 : ℝ) + 0 + ⟪(0 : ℝ), (0 : ℝ) - 0⟫ := by
    intro _ _; simp
  exact not_isSmoothStronglyConvexInterpolable_of_lt (E := ℝ) (by norm_num : (1 : ℝ) < 2)
    (fun _ : Unit ↦ (0 : ℝ)) (-(fun _ : Unit ↦ (0 : ℝ))) (-(fun _ : Unit ↦ (0 : ℝ)))
    (hiff.2 hrhs)

end CompleteInterp

end Interpolation

end Papers.arxiv_2209_01272
