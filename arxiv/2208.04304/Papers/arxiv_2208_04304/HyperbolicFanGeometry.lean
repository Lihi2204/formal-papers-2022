module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Dai, "A Remark on the Rigidity of
   Delaunay Triangulated Plane", arXiv:2208.04304 (v1), https://arxiv.org/abs/2208.04304. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04304.HyperbolicEmbedding

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# One-Ring Möbius Orientation and Positive-Fan Barycentric Embeddings

This module provides the $1$-ring fan geometry foundation for Lemma `\label{hyp emb}` and Lemma
`\label{hmp}` in Song Dai's paper *A Remark on the Rigidity of Delaunay Triangulated Plane*
(`arXiv:2208.04304v1`): the Möbius-centered triangle orientation bound under spoke length
`< (1 - |φ(i)|²) * sin ε`, together with the global geodesic-embedding theorem for any positively
oriented $1$-ring fan whose sector angles sum to `2 * π`.

## Main declarations

- `moebius_centered_det_pos_of_spoke_bound`: centering `φ (T.vertex ⟨i, Or.inl rfl⟩)` at `0`
  via `unitDiscMoebius` preserves strict triangle orientation on `oneRingComplex T i` under
  boundary angles `≥ ε` and spoke lengths `< (1 - ‖φ (T.vertex i)‖²) * sin ε`.
- `baryEmbedding_oneRing_isGeodesicEmbedding_of_pos_fan`: barycentric affine interpolation of a
  vertex map `y` on `oneRingComplex T i` sending the center to `0` with positively oriented sectors
  whose angles sum to `2 * π` is a planar `IsGeodesicEmbedding`.

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 2, Lemma 2.1 (`\label{hyp emb}`, lines 137–184):
  `moebius_centered_det_pos_of_spoke_bound`, `baryEmbedding_oneRing_isGeodesicEmbedding_of_pos_fan`
  (completed to hyperbolic geodesic embeddings in `HyperbolicOneRingEmbedding.lean`).
-/

public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti TauCeti.Green
open scoped ComplexConjugate Real

/-! ### 1. $1$-Ring Hyperbolic Geodesic Embedding Criterion (Lemma `\label{hyp emb}`) -/

section HypEmbOneRing

variable {V : Type*}

private lemma complex_norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma triangleDet_eq_zero_of_norm_eq_add {a b c : ℂ} (h : ‖a - c‖ = ‖a - b‖ + ‖b - c‖) :
    triangleDet a b c = 0 := by
  set p := b - a
  set q := c - b
  have hsum : ‖p + q‖ = ‖p‖ + ‖q‖ := by
    rw [show p + q = c - a by simp [p, q], norm_sub_rev c a, norm_sub_rev b a, norm_sub_rev c b]
    exact h
  have hsq : ‖p + q‖ ^ 2 = (‖p‖ + ‖q‖) ^ 2 := by rw [hsum]
  rw [complex_norm_sq_re_im (p + q), Complex.add_re, Complex.add_im, add_sq ‖p‖ ‖q‖,
    complex_norm_sq_re_im p, complex_norm_sq_re_im q] at hsq
  have hre : p.re * q.re + p.im * q.im = ‖p‖ * ‖q‖ := by linarith
  have hdet_sq : triangleDet a b c ^ 2 = 0 := by
    have hd : triangleDet a b c = p.re * q.im - p.im * q.re := by
      simp [triangleDet_def, p, q]; ring
    rw [hd]
    have hnorm_mul : (p.re * q.re + p.im * q.im) ^ 2 =
        (p.re ^ 2 + p.im ^ 2) * (q.re ^ 2 + q.im ^ 2) := by
      rw [hre, mul_pow, ← complex_norm_sq_re_im p, ← complex_norm_sq_re_im q]
    nlinarith
  exact sq_eq_zero_iff.mp hdet_sq

private lemma moebius_centered_det_identity (z₀ z₁ z₂ : ℂ) :
    let u := z₁ - z₀
    let v := z₂ - z₀
    let D₁ := 1 - starRingEnd ℂ z₀ * z₁
    let D₂ := 1 - starRingEnd ℂ z₀ * z₂
    ((v / D₂) * starRingEnd ℂ (u / D₁)).im =
      ((1 - ‖z₀‖ ^ 2) * ((1 - ‖z₀‖ ^ 2) * triangleDet 0 u v -
          (starRingEnd ℂ z₀ * ((‖u‖ ^ 2 : ℝ) • v - (‖v‖ ^ 2 : ℝ) • u)).im)) /
        (Complex.normSq D₁ * Complex.normSq D₂) := by
  intro u v D₁ D₂
  have hconj : z₀ * starRingEnd ℂ z₀ = (‖z₀‖ ^ 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have h1 : D₁ = ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) - starRingEnd ℂ z₀ * u := by
    simp only [D₁, u]; push_cast; rw [← hconj]; ring
  have h2 : D₂ = ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) - starRingEnd ℂ z₀ * v := by
    simp only [D₂, v]; push_cast; rw [← hconj]; ring
  have hconj2 : starRingEnd ℂ D₂ = ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) - z₀ * starRingEnd ℂ v := by
    rw [h2, map_sub, Complex.conj_ofReal, map_mul, Complex.conj_conj]
  have hD1_mul : D₁ * starRingEnd ℂ D₁ = (Complex.normSq D₁ : ℂ) := Complex.mul_conj D₁
  have hD2_mul : D₂ * starRingEnd ℂ D₂ = (Complex.normSq D₂ : ℂ) := Complex.mul_conj D₂
  by_cases hD1 : D₁ = 0
  · simp [hD1]
  by_cases hD2 : D₂ = 0
  · simp [hD2]
  have hfrac : (v / D₂) * starRingEnd ℂ (u / D₁) =
      (v * starRingEnd ℂ u * (starRingEnd ℂ D₂ * D₁)) /
        ((Complex.normSq D₁ * Complex.normSq D₂ : ℝ) : ℂ) := by
    rw [map_div₀]
    have hD1' : starRingEnd ℂ D₁ ≠ 0 := by simp [hD1]
    have hD2' : starRingEnd ℂ D₂ ≠ 0 := by simp [hD2]
    push_cast
    rw [← hD1_mul, ← hD2_mul]
    field_simp [hD1, hD2, hD1', hD2']
  rw [hfrac, Complex.div_ofReal_im]
  congr 1
  have hu_conj : u * starRingEnd ℂ u = (‖u‖ ^ 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hv_conj : v * starRingEnd ℂ v = (‖v‖ ^ 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hprod : v * starRingEnd ℂ u * (starRingEnd ℂ D₂ * D₁) =
      ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) * (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) * (v * starRingEnd ℂ u) -
        ((‖u‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ z₀ * v) -
        ((‖v‖ ^ 2 : ℝ) : ℂ) * (z₀ * starRingEnd ℂ u)) +
        ((‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖z₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, hconj2]
    calc v * starRingEnd ℂ u * ((((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) - z₀ * starRingEnd ℂ v) *
          (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) - starRingEnd ℂ z₀ * u))
        = ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) * (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) * (v * starRingEnd ℂ u) -
            (u * starRingEnd ℂ u) * (starRingEnd ℂ z₀ * v) -
            (v * starRingEnd ℂ v) * (z₀ * starRingEnd ℂ u)) +
            (u * starRingEnd ℂ u) * (v * starRingEnd ℂ v) * (z₀ * starRingEnd ℂ z₀) := by ring
      _ = _ := by rw [hu_conj, hv_conj, hconj]; push_cast; ring
  have hconj_im : (z₀ * starRingEnd ℂ u).im = -(starRingEnd ℂ z₀ * u).im := by
    have h := congrArg Complex.im (map_mul (starRingEnd ℂ) (starRingEnd ℂ z₀) u)
    rw [Complex.conj_im, Complex.conj_conj] at h
    linarith
  have hre_im : (((‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖z₀‖ ^ 2 : ℝ) : ℂ)).im = 0 := Complex.ofReal_im _
  have him_det : (v * starRingEnd ℂ u).im = triangleDet 0 u v := by
    simp [triangleDet_def]; ring
  have him_ofReal_mul (r : ℝ) (w : ℂ) : ((r : ℂ) * w).im = r * w.im := by simp
  have him_smul (r : ℝ) (w : ℂ) : ((r : ℝ) • w) = (r : ℂ) * w := Complex.real_smul
  rw [hprod, Complex.add_im, hre_im, add_zero, him_ofReal_mul, Complex.sub_im, Complex.sub_im,
    him_ofReal_mul, him_ofReal_mul, him_ofReal_mul, him_det, hconj_im, him_smul, him_smul]
  have hrhs : (starRingEnd ℂ z₀ * (((‖u‖ ^ 2 : ℝ) : ℂ) * v - ((‖v‖ ^ 2 : ℝ) : ℂ) * u)).im =
      ‖u‖ ^ 2 * (starRingEnd ℂ z₀ * v).im - ‖v‖ ^ 2 * (starRingEnd ℂ z₀ * u).im := by
    rw [mul_sub, Complex.sub_im, mul_left_comm (starRingEnd ℂ z₀),
      mul_left_comm (starRingEnd ℂ z₀), him_ofReal_mul, him_ofReal_mul]
  rw [hrhs]; ring

private lemma inversion_norm_sq_identity (u v : ℂ) :
    ‖(‖u‖ ^ 2 : ℝ) • v - (‖v‖ ^ 2 : ℝ) • u‖ ^ 2 = (‖u‖ * ‖v‖ * ‖v - u‖) ^ 2 := by
  rw [mul_pow, mul_pow]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private lemma inversion_norm_identity (u v : ℂ) :
    ‖(‖u‖ ^ 2 : ℝ) • v - (‖v‖ ^ 2 : ℝ) • u‖ = ‖u‖ * ‖v‖ * ‖v - u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (inversion_norm_sq_identity u v)

private lemma sin_ge_sin_of_ge_of_le_pi_sub {ε θ : ℝ} (hε : 0 ≤ ε)
    (h1 : ε ≤ θ) (h2 : θ ≤ Real.pi - ε) : Real.sin ε ≤ Real.sin θ := by
  rcases le_or_gt θ (Real.pi / 2) with hle | hgt
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle h1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)

private lemma det_zero_eq_norm_mul_sin_angle {u v : ℂ} (hv : v ≠ 0)
    (hdet : 0 < triangleDet 0 u v) :
    triangleDet 0 u v =
      ‖v‖ * ‖v - u‖ * Real.sin (triAngle (fun x y : ℂ ↦ ‖x - y‖) v 0 u) := by
  let l : ℂ → ℂ → ℝ := fun x y ↦ ‖x - y‖
  have hdv : v - u ≠ 0 := fun h0 ↦ by
    have hvu : v = u := sub_eq_zero.mp h0
    rw [hvu, triangleDet_def] at hdet; simp at hdet; linarith
  have hre : (v * starRingEnd ℂ (v - u)).re = (‖v‖ ^ 2 + ‖v - u‖ ^ 2 - ‖u‖ ^ 2) / 2 := by
    simp only [complex_norm_sq_re_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]; ring
  have him : ((v - u) * starRingEnd ℂ v).im = triangleDet 0 u v := by
    simp [triangleDet_def]; ring
  have him_abs : (v * starRingEnd ℂ (v - u)).im = -triangleDet 0 u v := by
    rw [← him]
    have h := congrArg Complex.im (map_mul (starRingEnd ℂ) v (starRingEnd ℂ (v - u)))
    simp only [Complex.conj_im, Complex.conj_conj, mul_comm (starRingEnd ℂ v)] at h
    linarith
  have hcos_eq : triCosAngle l v 0 u = (v * starRingEnd ℂ (v - u)).re / (‖v‖ * ‖v - u‖) := by
    simp only [triCosAngle_def, l, sub_zero, norm_sub_rev 0 u, hre]
    ring
  have hn : 0 < ‖v‖ * ‖v - u‖ := mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hdv)
  have hsq : (v * starRingEnd ℂ (v - u)).re ^ 2 + (v * starRingEnd ℂ (v - u)).im ^ 2 =
      (‖v‖ * ‖v - u‖) ^ 2 := by
    rw [← complex_norm_sq_re_im, norm_mul, Complex.norm_conj, mul_pow]
  have hcos_lt : triCosAngle l v 0 u < 1 := by
    rw [hcos_eq, div_lt_one hn]
    have hs : 0 < (v * starRingEnd ℂ (v - u)).im ^ 2 := by
      rw [him_abs, neg_sq]; exact sq_pos_iff.mpr hdet.ne'
    nlinarith
  have hcos_gt : -1 < triCosAngle l v 0 u := by
    rw [hcos_eq, lt_div_iff₀ hn]
    have hs : 0 < (v * starRingEnd ℂ (v - u)).im ^ 2 := by
      rw [him_abs, neg_sq]; exact sq_pos_iff.mpr hdet.ne'
    nlinarith
  have hθ_pos : 0 < triAngle l v 0 u := Real.arccos_pos.mpr hcos_lt
  have hθ_lt : triAngle l v 0 u < Real.pi := Real.arccos_lt_pi.mpr hcos_gt
  have hcos : Real.cos (triAngle l v 0 u) = (v * starRingEnd ℂ (v - u)).re / (‖v‖ * ‖v - u‖) := by
    rw [triAngle_def, hcos_eq]; exact Real.cos_arccos (hcos_eq ▸ hcos_gt.le) (hcos_eq ▸ hcos_lt.le)
  have hsin_eq : Real.sin (triAngle l v 0 u) = triangleDet 0 u v / (‖v‖ * ‖v - u‖) := by
    refine (sq_eq_sq₀ (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).le
      (div_nonneg hdet.le hn.le)).mp ?_
    rw [Real.sin_sq, hcos, div_pow, div_pow, one_sub_div (pow_pos hn 2).ne']
    have him2 : (v * starRingEnd ℂ (v - u)).im ^ 2 = triangleDet 0 u v ^ 2 := by
      rw [him_abs, neg_sq]
    congr 1; linarith
  rw [hsin_eq, mul_div_cancel₀ _ hn.ne']

private lemma triAngle_norm_pos {a b c : ℂ} (hdet : triangleDet a b c ≠ 0) :
    0 < triAngle (fun x y : ℂ ↦ ‖x - y‖) a b c := by
  let p := b - a
  let q := c - a
  have hp_ne : p ≠ 0 := fun h0 ↦ hdet (by simp [triangleDet_def, sub_eq_zero.mp h0])
  have hq_ne : q ≠ 0 := fun h0 ↦ hdet (by simp [triangleDet_def, sub_eq_zero.mp h0])
  have hn : 0 < ‖p‖ * ‖q‖ := mul_pos (norm_pos_iff.mpr hp_ne) (norm_pos_iff.mpr hq_ne)
  have hdet' : p.re * q.im - p.im * q.re ≠ 0 := by
    simpa [triangleDet_def, p, q] using hdet
  have hre : 2 * (p.re * q.re + p.im * q.im) = ‖p‖ ^ 2 + ‖q‖ ^ 2 - ‖b - c‖ ^ 2 := by
    have hbc : b - c = p - q := by simp [p, q]
    rw [hbc, complex_norm_sq_re_im (p - q), complex_norm_sq_re_im p, complex_norm_sq_re_im q]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  have hlag : ‖p‖ ^ 2 * ‖q‖ ^ 2 - (p.re * q.re + p.im * q.im) ^ 2 =
      (p.re * q.im - p.im * q.re) ^ 2 := by
    rw [complex_norm_sq_re_im p, complex_norm_sq_re_im q]; ring
  have hcos_lt : triCosAngle (fun x y : ℂ ↦ ‖x - y‖) a b c < 1 := by
    rw [triCosAngle_def, norm_sub_rev a b, norm_sub_rev a c]
    change (‖p‖ ^ 2 + ‖q‖ ^ 2 - ‖b - c‖ ^ 2) / (2 * ‖p‖ * ‖q‖) < 1
    rw [← hre, show 2 * ‖p‖ * ‖q‖ = 2 * (‖p‖ * ‖q‖) by ring,
      div_lt_one (mul_pos two_pos hn)]
    have hsq : (p.re * q.re + p.im * q.im) ^ 2 < (‖p‖ * ‖q‖) ^ 2 := by
      nlinarith [sq_pos_iff.mpr hdet']
    have hlt : p.re * q.re + p.im * q.im < ‖p‖ * ‖q‖ := by nlinarith [hn]
    linarith
  exact Real.arccos_pos.mpr hcos_lt

private lemma triangleDet_swap12 (x y z : ℂ) : triangleDet x y z = -triangleDet y x z := by
  simp [triangleDet_def]; ring

private lemma triangleDet_swap23 (x y z : ℂ) : triangleDet x y z = -triangleDet x z y := by
  simp [triangleDet_def]; ring

private lemma triangleDet_rot (x y z : ℂ) : triangleDet x y z = triangleDet y z x := by
  simp [triangleDet_def]; ring

private lemma complex_triangle_isPLMetric {a b c : ℂ} (hdet : triangleDet a b c ≠ 0) :
    IsPLMetric (⊤ : AbstractSimplicialComplex (Fin 3))
      (fun r s : Fin 3 ↦ ‖![a, b, c] r - ![a, b, c] s‖) := by
  let pts : Fin 3 → ℂ := ![a, b, c]
  have hdet_pts (r s t : Fin 3) (hrs : r ≠ s) (hst : s ≠ t) (htr : t ≠ r) :
      triangleDet (pts r) (pts s) (pts t) ≠ 0 := by
    have hrs' : r.val ≠ s.val := Fin.val_injective.ne hrs
    have hst' : s.val ≠ t.val := Fin.val_injective.ne hst
    have htr' : t.val ≠ r.val := Fin.val_injective.ne htr
    have hcases : (r = 0 ∧ s = 1 ∧ t = 2) ∨ (r = 0 ∧ s = 2 ∧ t = 1) ∨
        (r = 1 ∧ s = 0 ∧ t = 2) ∨ (r = 1 ∧ s = 2 ∧ t = 0) ∨
        (r = 2 ∧ s = 0 ∧ t = 1) ∨ (r = 2 ∧ s = 1 ∧ t = 0) := by
      fin_cases r <;> fin_cases s <;> fin_cases t <;> simp_all
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> dsimp only [pts]
    · exact hdet
    · rw [triangleDet_swap23]; exact neg_ne_zero.mpr hdet
    · rw [triangleDet_swap12]; exact neg_ne_zero.mpr hdet
    · rw [← triangleDet_rot]; exact hdet
    · rw [triangleDet_rot]; exact hdet
    · rw [← triangleDet_rot, triangleDet_swap23]; exact neg_ne_zero.mpr hdet
  have hne_pts (r s : Fin 3) (hrs : r ≠ s) : pts r ≠ pts s := fun heq ↦ by
    have hrs' : r.val ≠ s.val := Fin.val_injective.ne hrs
    let t : Fin 3 := ⟨3 - r.val - s.val, by omega⟩
    have hst : s ≠ t := Fin.ne_of_val_ne (by dsimp [t]; omega)
    have htr : t ≠ r := Fin.ne_of_val_ne (by dsimp [t]; omega)
    exact hdet_pts r s t hrs hst htr (by simp [triangleDet_def, heq])
  refine ⟨fun r s ↦ norm_sub_rev _ _, fun r s hrs ↦ ?_, fun r s t htri ↦ ?_⟩
  · rw [AbstractSimplicialComplex.oneSkeleton_adj] at hrs
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hne_pts r s hrs.1))
  · have hle : ‖pts s - pts t‖ ≤ ‖pts r - pts s‖ + ‖pts r - pts t‖ := by
      simpa only [dist_eq_norm, norm_sub_rev (pts r) (pts s)] using
        dist_triangle (pts s) (pts r) (pts t)
    refine lt_of_le_of_ne hle fun heq ↦ hdet_pts r s t htri.1 htri.2.1 htri.2.2.1 ?_
    have heq' : ‖pts s - pts t‖ = ‖pts s - pts r‖ + ‖pts r - pts t‖ := by
      change ‖pts s - pts t‖ = ‖pts r - pts s‖ + ‖pts r - pts t‖ at heq
      rw [heq, norm_sub_rev (pts s) (pts r)]
    have hz := triangleDet_eq_zero_of_norm_eq_add heq'
    rw [triangleDet_swap12 (pts r) (pts s) (pts t), hz, neg_zero]

private lemma triAngle_norm_sum_eq_pi {a b c : ℂ} (hdet : triangleDet a b c ≠ 0) :
    triAngle (fun x y : ℂ ↦ ‖x - y‖) a b c +
      triAngle (fun x y : ℂ ↦ ‖x - y‖) b c a +
      triAngle (fun x y : ℂ ↦ ‖x - y‖) c a b = Real.pi := by
  let l : Fin 3 → Fin 3 → ℝ := fun r s ↦ ‖![a, b, c] r - ![a, b, c] s‖
  have hl := complex_triangle_isPLMetric hdet
  have htri012 : IsTriangle (⊤ : AbstractSimplicialComplex (Fin 3)) 0 1 2 :=
    ⟨by decide, by decide, by decide, {0, 1, 2},
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp), by simp⟩
  have hsum := triAngle_sum_eq_pi hl htri012
  have ha : triAngle l 0 1 2 = triAngle (fun x y : ℂ ↦ ‖x - y‖) a b c := rfl
  have hb : triAngle l 1 2 0 = triAngle (fun x y : ℂ ↦ ‖x - y‖) b c a := rfl
  have hc : triAngle l 2 0 1 = triAngle (fun x y : ℂ ↦ ‖x - y‖) c a b := rfl
  linarith

private lemma moebius_centered_det_pos_triangle {z₀ z₁ z₂ : ℂ}
    (hz₀ : ‖z₀‖ < 1) (hz₁ : ‖z₁‖ < 1) (hz₂ : ‖z₂‖ < 1)
    {ε : ℝ} (hε0 : 0 < ε)
    (hdet_euc : 0 < triangleDet 0 (z₁ - z₀) (z₂ - z₀))
    (hang₁ : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖) z₁ z₀ z₂)
    (hang₂ : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖) z₂ z₀ z₁)
    (hbd : ‖z₁ - z₀‖ < (1 - ‖z₀‖ ^ 2) * Real.sin ε) :
    0 < triangleDet 0 ((z₁ - z₀) / (1 - starRingEnd ℂ z₀ * z₁))
      ((z₂ - z₀) / (1 - starRingEnd ℂ z₀ * z₂)) := by
  set u := z₁ - z₀
  set v := z₂ - z₀
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, triangleDet_def] at hdet_euc; simp at hdet_euc
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, triangleDet_def] at hdet_euc; simp at hdet_euc
  have hdv_ne : v - u ≠ 0 := fun h0 ↦ by
    have hvu : v = u := sub_eq_zero.mp h0
    rw [hvu, triangleDet_def] at hdet_euc; simp at hdet_euc; linarith
  have hdet_z : triangleDet z₀ z₁ z₂ ≠ 0 := by
    have heq : triangleDet z₀ z₁ z₂ = triangleDet 0 u v := by simp [triangleDet_def, u, v]
    exact heq ▸ hdet_euc.ne'
  have hsum_z := triAngle_norm_sum_eq_pi hdet_z
  have hpos_z₀ : 0 < triAngle (fun x y : ℂ ↦ ‖x - y‖) z₀ z₁ z₂ := triAngle_norm_pos hdet_z
  have hang₁_eq : triAngle (fun x y : ℂ ↦ ‖x - y‖) z₁ z₂ z₀ =
      triAngle (fun x y : ℂ ↦ ‖x - y‖) z₁ z₀ z₂ :=
    triAngle_swap (norm_sub_rev z₂ z₀)
  have hang₂_eq : triAngle (fun x y : ℂ ↦ ‖x - y‖) z₂ z₀ z₁ =
      triAngle (fun x y : ℂ ↦ ‖x - y‖) v 0 u := by
    simp only [triAngle_def, triCosAngle_def, u, v, sub_zero,
      show ‖(0 : ℂ) - (z₁ - z₀)‖ = ‖z₀ - z₁‖ by
        rw [zero_sub, norm_neg, norm_sub_rev],
      show z₂ - z₁ = (z₂ - z₀) - (z₁ - z₀) by abel]
  have hang₂_le : triAngle (fun x y : ℂ ↦ ‖x - y‖) v 0 u ≤ Real.pi - ε := by linarith
  have hang₂_ge : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖) v 0 u := hang₂_eq ▸ hang₂
  have hsin_le : Real.sin ε ≤ Real.sin (triAngle (fun x y : ℂ ↦ ‖x - y‖) v 0 u) :=
    sin_ge_sin_of_ge_of_le_pi_sub hε0.le hang₂_ge hang₂_le
  have hden₁ : 1 - starRingEnd ℂ z₀ * z₁ ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz₁.le hz₀
  have hden₂ : 1 - starRingEnd ℂ z₀ * z₂ ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz₂.le hz₀
  have hdensq : 0 < Complex.normSq (1 - starRingEnd ℂ z₀ * z₁) *
      Complex.normSq (1 - starRingEnd ℂ z₀ * z₂) :=
    mul_pos (Complex.normSq_pos.mpr hden₁) (Complex.normSq_pos.mpr hden₂)
  have h1z₀ : 0 < 1 - ‖z₀‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hz₀
  have hdet_im (x y : ℂ) : triangleDet 0 x y = (y * starRingEnd ℂ x).im := by
    simp [triangleDet_def]; ring
  rw [hdet_im, moebius_centered_det_identity z₀ z₁ z₂]
  refine div_pos (mul_pos h1z₀ ?_) hdensq
  have him_le : (starRingEnd ℂ z₀ * ((‖u‖ ^ 2 : ℝ) • v - (‖v‖ ^ 2 : ℝ) • u)).im ≤
      ‖z₀‖ * (‖u‖ * ‖v‖ * ‖v - u‖) := by
    calc (starRingEnd ℂ z₀ * ((‖u‖ ^ 2 : ℝ) • v - (‖v‖ ^ 2 : ℝ) • u)).im
        ≤ ‖starRingEnd ℂ z₀ * ((‖u‖ ^ 2 : ℝ) • v - (‖v‖ ^ 2 : ℝ) • u)‖ :=
          (Complex.abs_im_le_norm _).trans' (le_abs_self _)
      _ = ‖z₀‖ * (‖u‖ * ‖v‖ * ‖v - u‖) := by
          rw [norm_mul, Complex.norm_conj, inversion_norm_identity u v]
  have h1 : (1 - ‖z₀‖ ^ 2) * triangleDet 0 u v =
      ‖v‖ * ‖v - u‖ *
        ((1 - ‖z₀‖ ^ 2) * Real.sin (triAngle (fun x y : ℂ ↦ ‖x - y‖) v 0 u)) := by
    rw [det_zero_eq_norm_mul_sin_angle hv_ne hdet_euc]; ring
  have h2 : ‖z₀‖ * (‖u‖ * ‖v‖ * ‖v - u‖) = ‖v‖ * ‖v - u‖ * (‖z₀‖ * ‖u‖) := by ring
  have hpos_v : 0 < ‖v‖ * ‖v - u‖ := mul_pos (norm_pos_iff.mpr hv_ne) (norm_pos_iff.mpr hdv_ne)
  have hdiff :
      ‖z₀‖ * ‖u‖ < (1 - ‖z₀‖ ^ 2) * Real.sin (triAngle (fun x y : ℂ ↦ ‖x - y‖) v 0 u) := by
    calc ‖z₀‖ * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hz₀.le (norm_nonneg u)
      _ = ‖u‖ := one_mul ‖u‖
      _ < (1 - ‖z₀‖ ^ 2) * Real.sin ε := hbd
      _ ≤ (1 - ‖z₀‖ ^ 2) * Real.sin (triAngle (fun x y : ℂ ↦ ‖x - y‖) v 0 u) :=
        mul_le_mul_of_nonneg_left hsin_le h1z₀.le
  linarith [mul_lt_mul_of_pos_left hdiff hpos_v]

/-- Möbius-centered determinant positivity on a $1$-ring neighborhood (core of Lemma
`\label{hyp emb}`): if `φ : (oneRingComplex T i).Realization → ℂ` maps into the open unit disc
with interior angles at boundary vertices at least `ε > 0` and spoke lengths
`< (1 - ‖φ (T.vertex i)‖²) * sin ε`, then centering `φ (T.vertex i)` at `0` via `unitDiscMoebius`
preserves strict orientation of every triangle in `oneRingComplex T i`. -/
theorem moebius_centered_det_pos_of_spoke_bound {T : AbstractSimplicialComplex V} {i : V}
    {φ : (oneRingComplex T i).Realization → ℂ}
    (hz : ∀ v : {v : V // v = i ∨ T.oneSkeleton.Adj i v},
      ‖φ ((oneRingComplex T i).vertex v)‖ < 1)
    {ε : ℝ} (hε : 0 < ε)
    (hang : ∀ j k : {v : V // v = i ∨ T.oneSkeleton.Adj i v},
      IsTriangle (oneRingComplex T i) ⟨i, Or.inl rfl⟩ j k →
      ε ≤ triAngle (inducedMetric (oneRingComplex T i) φ) k ⟨i, Or.inl rfl⟩ j)
    (hbd : ∀ j : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, j.1 ≠ i →
      inducedMetric (oneRingComplex T i) φ ⟨i, Or.inl rfl⟩ j <
        (1 - ‖φ ((oneRingComplex T i).vertex ⟨i, Or.inl rfl⟩)‖ ^ 2) * Real.sin ε)
    {j k : {v : V // v = i ∨ T.oneSkeleton.Adj i v}}
    (htri : IsTriangle (oneRingComplex T i) ⟨i, Or.inl rfl⟩ j k)
    (hdet : 0 < triangleDet (φ ((oneRingComplex T i).vertex ⟨i, Or.inl rfl⟩))
      (φ ((oneRingComplex T i).vertex j)) (φ ((oneRingComplex T i).vertex k))) :
    let i₀ : {v : V // v = i ∨ T.oneSkeleton.Adj i v} := ⟨i, Or.inl rfl⟩
    let z₀ := φ ((oneRingComplex T i).vertex i₀)
    let M : {v : V // v = i ∨ T.oneSkeleton.Adj i v} → ℂ := fun v ↦
      (φ ((oneRingComplex T i).vertex v) - z₀) /
        (1 - starRingEnd ℂ z₀ * φ ((oneRingComplex T i).vertex v))
    0 < triangleDet 0 (M j) (M k) := by
  intro i₀ z₀ M
  have hj_ne : j.1 ≠ i := fun h ↦ htri.1 (Subtype.ext h.symm)
  have hdet' : 0 < triangleDet 0 (φ ((oneRingComplex T i).vertex j) - z₀)
      (φ ((oneRingComplex T i).vertex k) - z₀) := by
    simpa [triangleDet_def, z₀, i₀] using hdet
  have hang₁ : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖)
      (φ ((oneRingComplex T i).vertex j)) z₀ (φ ((oneRingComplex T i).vertex k)) := by
    simpa only [triAngle_def, triCosAngle_def, inducedMetric_apply] using hang k j htri.swap_23
  have hang₂ : ε ≤ triAngle (fun x y : ℂ ↦ ‖x - y‖)
      (φ ((oneRingComplex T i).vertex k)) z₀ (φ ((oneRingComplex T i).vertex j)) := by
    simpa only [triAngle_def, triCosAngle_def, inducedMetric_apply] using hang j k htri
  have hbd' : ‖φ ((oneRingComplex T i).vertex j) - z₀‖ < (1 - ‖z₀‖ ^ 2) * Real.sin ε := by
    simpa only [inducedMetric_apply, norm_sub_rev, z₀, i₀] using hbd j hj_ne
  exact moebius_centered_det_pos_triangle (hz i₀) (hz j) (hz k) hε hdet' hang₁ hang₂ hbd'

/-- Any convex combination of two points inside the open unit disc with `s, t ≥ 0` and `s + t ≤ 1`
remains strictly inside the open unit disc. -/
theorem sector_norm_sum_one_bound {y₀ y₁ : ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ 1) (hy₀ : ‖y₀‖ < 1) (hy₁ : ‖y₁‖ < 1) :
    ‖s • y₀ + t • y₁‖ < 1 := by
  rcases eq_or_lt_of_le (add_nonneg hs ht) with h0 | _
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    simp [hs0, ht0]
  · calc ‖s • y₀ + t • y₁‖
        ≤ ‖s • y₀‖ + ‖t • y₁‖ := norm_add_le _ _
      _ = s * ‖y₀‖ + t * ‖y₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
      _ < s * 1 + t * 1 := by
          rcases eq_or_lt_of_le hs with rfl | hs_pos
          · have ht_pos : 0 < t := by linarith
            simp only [zero_mul, zero_add, mul_one]
            exact mul_lt_of_lt_one_right ht_pos hy₁
          · have h1 : s * ‖y₀‖ < s * 1 := mul_lt_mul_of_pos_left hy₀ hs_pos
            have h2 : t * ‖y₁‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hy₁.le ht
            linarith
      _ = s + t := by ring
      _ ≤ 1 := hst

/-- Barycentric affine interpolation of a vertex map `y` on `oneRingComplex T i` sending the center
`⟨i, Or.inl rfl⟩` to `0`, whose consecutive sector triangles are positively oriented and whose
sector angles sum to `2 * π`, defines a planar `IsGeodesicEmbedding`. -/
theorem baryEmbedding_oneRing_isGeodesicEmbedding_of_pos_fan
    {T : AbstractSimplicialComplex V} {i : V} (hlink : (T.vertexLink i).IsLinkCycle)
    (y : {v : V // v = i ∨ T.oneSkeleton.Adj i v} → ℂ)
    (hy0 : y ⟨i, Or.inl rfl⟩ = 0)
    (m : ℕ) (hm : 3 ≤ m) (c : Fin m → V) (hc_inj : Function.Injective c)
    (hverts : (T.vertexLink i).vertices = Set.range c)
    (hadj : ∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s)
    (hdet : ∀ r : Fin m,
      0 < triangleDet 0 (y ⟨c r, Or.inr (T.mem_vertices_vertexLink_iff.mp
          (hverts ▸ Set.mem_range_self r))⟩)
        (y ⟨c (cycNext (by omega) r), Or.inr (T.mem_vertices_vertexLink_iff.mp
          (hverts ▸ Set.mem_range_self (cycNext (by omega) r)))⟩))
    (hsum2pi : (∑ r : Fin m,
      Real.arccos ((y ⟨c r, Or.inr (T.mem_vertices_vertexLink_iff.mp
          (hverts ▸ Set.mem_range_self r))⟩ *
        starRingEnd ℂ (y ⟨c (cycNext (by omega) r), Or.inr (T.mem_vertices_vertexLink_iff.mp
          (hverts ▸ Set.mem_range_self (cycNext (by omega) r)))⟩)).re /
        (‖y ⟨c r, Or.inr (T.mem_vertices_vertexLink_iff.mp
            (hverts ▸ Set.mem_range_self r))⟩‖ *
         ‖y ⟨c (cycNext (by omega) r), Or.inr (T.mem_vertices_vertexLink_iff.mp
            (hverts ▸ Set.mem_range_self (cycNext (by omega) r)))⟩‖))) = 2 * Real.pi) :
    IsGeodesicEmbedding (oneRingComplex T i)
      (fun x ↦ x.1.sum fun v t ↦ t • y v) := by
  classical
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0
  let i₀ : {v : V // v = i ∨ T.oneSkeleton.Adj i v} := ⟨i, Or.inl rfl⟩
  let c' : Fin m → {v : V // v = i ∨ T.oneSkeleton.Adj i v} :=
    fun r ↦ ⟨c r, Or.inr (T.mem_vertices_vertexLink_iff.mp (hverts ▸ Set.mem_range_self r))⟩
  have hc'_inj : Function.Injective c' := fun r s h ↦ hc_inj (congrArg Subtype.val h)
  have hc'_ne_i₀ (r : Fin m) : c' r ≠ i₀ := fun h ↦ by
    have hadj_ir := T.mem_vertices_vertexLink_iff.mp (hverts ▸ Set.mem_range_self r)
    exact hadj_ir.ne.symm (congrArg Subtype.val h)
  let ψ : (oneRingComplex T i).Realization → ℂ := fun x ↦ x.1.sum fun v t ↦ t • y v
  let _ : Finite {v : V // v = i ∨ T.oneSkeleton.Adj i v} :=
    finite_oneRing_vertices_of_isLinkCycle hlink
  let _ : Fintype {v : V // v = i ∨ T.oneSkeleton.Adj i v} := Fintype.ofFinite _
  let _ : CompactSpace (oneRingComplex T i).Realization :=
    (compactSpace_realization_iff_finite (oneRingComplex T i)).mpr inferInstance
  have hcont : Continuous ψ := by
    have heq : ψ = fun x ↦ ∑ v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, x.1 v • y v := by
      ext x; exact Finsupp.sum_fintype _ _ (fun _ ↦ zero_smul _ _)
    rw [heq]
    exact continuous_finsetSum _ fun v _ ↦
      ((continuous_apply v).comp (continuous_realization_coe (oneRingComplex T i))).smul
        continuous_const
  have hsupp_sector (x : (oneRingComplex T i).Realization) :
      ∃ r : Fin m, x.1.support ⊆ {i₀, c' r, c' (nxt r)} := by
    obtain ⟨_, τ, hτ, hiτ, hsub⟩ := (mem_oneRingComplex_iff_image T i _).mp (support_mem _ x)
    let τ_lk : Finset V := τ.erase i
    by_cases hne : τ_lk.Nonempty
    · have hτ_lk : τ_lk ∈ T.vertexLink i := T.mem_vertexLink_iff.mpr
        ⟨hne, Finset.notMem_erase i τ, by rwa [Finset.insert_erase hiτ]⟩
      obtain ⟨ρ, hρ, hsub_ρ, hcard_ρ⟩ := (isLinkCycle_iff.mp hlink).2.1.exists_coface hτ_lk
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hcard_ρ
      have hadj_uw := PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huw, hρ⟩
      obtain ⟨r, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hadj_uw.symm
      obtain ⟨s, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hadj_uw
      have hτ_sub : τ ⊆ {i, c r, c s} :=
        Finset.insert_erase hiτ ▸ Finset.insert_subset_insert i hsub_ρ
      have hsub_val (v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) (hv : v ∈ x.1.support) :
          v.1 ∈ ({i, c r, c s} : Finset V) :=
        hτ_sub (hsub (Finset.mem_image_of_mem Subtype.val hv))
      rcases (cycAdj_iff_eq_next_or_prev hm0 r s).mp ((hadj r s).mp hadj_uw) with rfl | rfl
      · refine ⟨r, fun v hv ↦ ?_⟩
        rcases Finset.mem_insert.mp (hsub_val v hv) with hvi | hvr
        · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hvi))
        · rcases Finset.mem_insert.mp hvr with hvr | hvs
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (Subtype.ext hvr))))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp hvs))))))
      · refine ⟨cycPrev hm0 r, fun v hv ↦ ?_⟩
        have hv' := hsub_val v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv' ⊢
        rcases hv' with hvi | hvr | hvs
        · exact Or.inl (Subtype.ext hvi)
        · exact Or.inr (Or.inr (Subtype.ext (by dsimp [nxt]; rw [cycNext_cycPrev]; exact hvr)))
        · exact Or.inr (Or.inl (Subtype.ext hvs))
    · refine ⟨⟨0, hm0⟩, fun v hv ↦ ?_⟩
      have hv_τ := hsub (Finset.mem_image_of_mem Subtype.val hv)
      by_cases hvi : v.1 = i
      · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hvi))
      · exact absurd ⟨v.1, Finset.mem_erase.mpr ⟨hvi, hv_τ⟩⟩ hne
  have hpsi_sector (x : (oneRingComplex T i).Realization) {r : Fin m}
      (hx : x.1.support ⊆ {i₀, c' r, c' (nxt r)}) :
      ψ x = x.1 (c' r) • y (c' r) + x.1 (c' (nxt r)) • y (c' (nxt r)) ∧
        x.1 i₀ + x.1 (c' r) + x.1 (c' (nxt r)) = 1 := by
    have hne1 : i₀ ≠ c' r := (hc'_ne_i₀ r).symm
    have hne2 : i₀ ≠ c' (nxt r) := (hc'_ne_i₀ (nxt r)).symm
    have hne12 : c' r ≠ c' (nxt r) := hc'_inj.ne (Fin.ne_of_val_ne <| by
      simp only [nxt, cycNext_val]; intro hmod
      have hlt := r.isLt
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hlast | hlt'
      · rw [Nat.succ_eq_add_one] at hlast; rw [hlast, Nat.mod_self] at hmod; omega
      · rw [Nat.succ_eq_add_one] at hlt'; rw [Nat.mod_eq_of_lt hlt'] at hmod; omega)
    have hsum1 := Realization.sum_eq_one (oneRingComplex T i) x
    rw [Finsupp.sum, Finset.sum_subset hx (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
      Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne12]),
      Finset.sum_singleton] at hsum1
    have hψ : ψ x = ∑ v ∈ ({i₀, c' r, c' (nxt r)} : Finset _), x.1 v • y v := by
      dsimp [ψ]
      exact Finsupp.sum_of_support_subset x.1 hx (fun v t ↦ t • y v) (fun _ _ ↦ zero_smul _ _)
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne12]),
      Finset.sum_singleton, hy0, smul_zero, zero_add] at hψ
    exact ⟨hψ, by linarith⟩
  let yr (r : Fin m) : ℂ := y (c' r)
  have hy_ne (r : Fin m) : yr r ≠ 0 := fun h0 ↦ by
    have := hdet r; rw [show y (c' r) = yr r from rfl, h0, triangleDet_def] at this; simp at this
  have hyn (r : Fin m) : 0 < ‖yr r‖ := norm_pos_iff.mpr (hy_ne r)
  let θ (r : Fin m) : ℝ :=
    Real.arccos ((yr r * starRingEnd ℂ (yr (nxt r))).re / (‖yr r‖ * ‖yr (nxt r)‖))
  let α (k : ℕ) : ℝ := ∑ r : Fin m with r.val < k, θ r
  have hθ_step (r : Fin m) :
      (0 < θ r ∧ θ r < Real.pi) ∧
      (yr (nxt r) / ‖yr (nxt r)‖ : ℂ) =
        (yr r / ‖yr r‖ : ℂ) * Complex.exp (↑(θ r) * Complex.I) := by
    have hcos_lt :
        (yr r * starRingEnd ℂ (yr (nxt r))).re / (‖yr r‖ * ‖yr (nxt r)‖) < 1 := by
      have hn := mul_pos (hyn r) (hyn (nxt r))
      have hsq : (yr r * starRingEnd ℂ (yr (nxt r))).re ^ 2 +
          (yr r * starRingEnd ℂ (yr (nxt r))).im ^ 2 = (‖yr r‖ * ‖yr (nxt r)‖) ^ 2 := by
        rw [← complex_norm_sq_re_im, norm_mul, Complex.norm_conj, mul_pow]
      have him :
          (yr r * starRingEnd ℂ (yr (nxt r))).im = -triangleDet 0 (yr r) (yr (nxt r)) := by
        simp [triangleDet_def]; ring
      have hs : 0 < (yr r * starRingEnd ℂ (yr (nxt r))).im ^ 2 := by
        rw [him, neg_sq]; exact sq_pos_iff.mpr (hdet r).ne'
      rw [div_lt_one hn]; nlinarith
    have hcos_gt :
        -1 < (yr r * starRingEnd ℂ (yr (nxt r))).re / (‖yr r‖ * ‖yr (nxt r)‖) := by
      have hn := mul_pos (hyn r) (hyn (nxt r))
      have hsq : (yr r * starRingEnd ℂ (yr (nxt r))).re ^ 2 +
          (yr r * starRingEnd ℂ (yr (nxt r))).im ^ 2 = (‖yr r‖ * ‖yr (nxt r)‖) ^ 2 := by
        rw [← complex_norm_sq_re_im, norm_mul, Complex.norm_conj, mul_pow]
      have him :
          (yr r * starRingEnd ℂ (yr (nxt r))).im = -triangleDet 0 (yr r) (yr (nxt r)) := by
        simp [triangleDet_def]; ring
      have hs : 0 < (yr r * starRingEnd ℂ (yr (nxt r))).im ^ 2 := by
        rw [him, neg_sq]; exact sq_pos_iff.mpr (hdet r).ne'
      rw [lt_div_iff₀ hn]; nlinarith
    have hθ_bds : 0 < θ r ∧ θ r < Real.pi :=
      ⟨Real.arccos_pos.mpr hcos_lt, Real.arccos_lt_pi.mpr hcos_gt⟩
    refine ⟨hθ_bds, ?_⟩
    have hcos : Real.cos (θ r) =
        (yr r * starRingEnd ℂ (yr (nxt r))).re / (‖yr r‖ * ‖yr (nxt r)‖) :=
      Real.cos_arccos hcos_gt.le hcos_lt.le
    have hsin : Real.sin (θ r) =
        triangleDet 0 (yr r) (yr (nxt r)) / (‖yr r‖ * ‖yr (nxt r)‖) := by
      have hn := mul_pos (hyn r) (hyn (nxt r))
      have hsq : (yr r * starRingEnd ℂ (yr (nxt r))).re ^ 2 +
          (yr r * starRingEnd ℂ (yr (nxt r))).im ^ 2 = (‖yr r‖ * ‖yr (nxt r)‖) ^ 2 := by
        rw [← complex_norm_sq_re_im, norm_mul, Complex.norm_conj, mul_pow]
      have him : (yr r * starRingEnd ℂ (yr (nxt r))).im ^ 2 =
          triangleDet 0 (yr r) (yr (nxt r)) ^ 2 := by
        rw [show (yr r * starRingEnd ℂ (yr (nxt r))).im =
          -triangleDet 0 (yr r) (yr (nxt r)) by simp [triangleDet_def]; ring, neg_sq]
      refine (sq_eq_sq₀ (Real.sin_pos_of_pos_of_lt_pi hθ_bds.1 hθ_bds.2).le
        (div_nonneg (hdet r).le hn.le)).mp ?_
      rw [Real.sin_sq, hcos, div_pow, div_pow, one_sub_div (pow_pos hn 2).ne']
      congr 1; linarith
    have hsq_r := complex_norm_sq_re_im (yr r)
    have hnr : ‖yr r‖ ≠ 0 := (hyn r).ne'
    have hns : ‖yr (nxt r)‖ ≠ 0 := (hyn (nxt r)).ne'
    apply Complex.ext <;>
      simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hcos, hsin, triangleDet_def,
        Complex.conj_re, Complex.conj_im, sub_zero]
    · field_simp; rw [hsq_r]; ring
    · field_simp; rw [hsq_r]; ring
  have hα_step (n : ℕ) (hn : n < m) : α (n + 1) = α n + θ ⟨n, hn⟩ := by
    have hfilt : (Finset.univ.filter (fun r : Fin m ↦ r.val < n + 1)) =
        insert ⟨n, hn⟩ (Finset.univ.filter (fun r : Fin m ↦ r.val < n)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    simp only [α, hfilt]; rw [Finset.sum_insert (by simp)]; ring
  have hα_exp (k : ℕ) (hk : k ≤ m) :
      (yr ⟨k % m, Nat.mod_lt _ hm0⟩ / ‖yr ⟨k % m, Nat.mod_lt _ hm0⟩‖ : ℂ) =
        (yr ⟨0, hm0⟩ / ‖yr ⟨0, hm0⟩‖ : ℂ) * Complex.exp (↑(α k) * Complex.I) := by
    induction k with
    | zero => simp [α]
    | succ n ih =>
      have hn : n < m := by omega
      have hnxt_eq : (⟨(n + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = nxt ⟨n, hn⟩ :=
        Fin.ext (by simp [nxt, cycNext_val])
      have h0_eq : (⟨n % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨n, hn⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hn)
      rw [hnxt_eq, (hθ_step ⟨n, hn⟩).2, hα_step n hn, Complex.ofReal_add, add_mul,
        Complex.exp_add, ← mul_assoc]
      congr 1
      simpa only [h0_eq] using ih (by omega)
  have hα_m : α m = 2 * Real.pi := by
    have hfilt : (Finset.univ.filter (fun r : Fin m ↦ r.val < m)) = Finset.univ := by
      ext r; simp
    simpa only [α, hfilt, θ, yr, nxt] using hsum2pi
  have hα_mono {a b : ℕ} (hab : a ≤ b) : α a ≤ α b := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) (fun r _ _ ↦ (hθ_step r).1.1.le)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
  have hα_strict {a b : ℕ} (hab : a < b) (hb : b ≤ m) : α a < α b := by
    have hadd : α (a + 1) ≤ α b := hα_mono hab
    have h1 : α a < α (a + 1) := by
      rw [hα_step a (by omega)]; linarith [(hθ_step ⟨a, by omega⟩).1.1]
    exact lt_of_lt_of_le h1 hadd
  have hα_range (r : Fin m) : 0 ≤ α r.val ∧ α r.val < 2 * Real.pi := by
    have h0 : α 0 = 0 := by simp [α]
    exact ⟨h0 ▸ hα_mono (Nat.zero_le r.val), hα_m ▸ hα_strict r.isLt le_rfl⟩
  let β (r : Fin m) : ℝ := α r.val + θ r
  have hβ_eq (r : Fin m) :
      (yr (nxt r) / ‖yr (nxt r)‖ : ℂ) = (yr ⟨0, hm0⟩ / ‖yr ⟨0, hm0⟩‖ : ℂ) *
        Complex.exp (↑(β r) * Complex.I) := by
    have hαr := hα_exp r.val r.isLt.le
    have hmod_r : (⟨r.val % m, Nat.mod_lt _ hm0⟩ : Fin m) = r :=
      Fin.ext (Nat.mod_eq_of_lt r.isLt)
    rw [hmod_r] at hαr
    rw [(hθ_step r).2, hαr, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  have hdet_angles {z₁ z₂ : ℂ} {φ₁ φ₂ : ℝ}
      (hz₁ : z₁ / ‖z₁‖ =
        (yr ⟨0, hm0⟩ / ‖yr ⟨0, hm0⟩‖ : ℂ) * Complex.exp (↑φ₁ * Complex.I))
      (hz₂ : z₂ / ‖z₂‖ =
        (yr ⟨0, hm0⟩ / ‖yr ⟨0, hm0⟩‖ : ℂ) * Complex.exp (↑φ₂ * Complex.I))
      (hn₁ : 0 < ‖z₁‖) (hn₂ : 0 < ‖z₂‖) :
      triangleDet 0 z₁ z₂ = ‖z₁‖ * ‖z₂‖ * Real.sin (φ₂ - φ₁) := by
    let u₀ : ℂ := yr ⟨0, hm0⟩ / ‖yr ⟨0, hm0⟩‖
    have hu₀ : ‖u₀‖ = 1 := by
      rw [Complex.norm_div, Complex.norm_real, Real.norm_of_nonneg (hyn _).le,
        div_self (hyn _).ne']
    have hu₀_sq : u₀.re ^ 2 + u₀.im ^ 2 = 1 := by rw [← complex_norm_sq_re_im, hu₀, one_pow]
    have hz₁' : z₁ = (‖z₁‖ : ℂ) * (u₀ * Complex.exp (↑φ₁ * Complex.I)) := by
      rw [← hz₁]; have hn1C : (‖z₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₁.ne'; field_simp
    have hz₂' : z₂ = (‖z₂‖ : ℂ) * (u₀ * Complex.exp (↑φ₂ * Complex.I)) := by
      rw [← hz₂]; have hn2C : (‖z₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₂.ne'; field_simp
    conv_lhs => rw [hz₁', hz₂']
    simp only [triangleDet_def, sub_zero, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    rw [Real.sin_sub]
    linear_combination
      (‖z₁‖ * ‖z₂‖ * (Real.sin φ₂ * Real.cos φ₁ - Real.cos φ₂ * Real.sin φ₁)) * hu₀_sq
  have hmem_closed_sector_iff (r : Fin m) (z : ℂ) (hz_ne : z ≠ 0) (φ : ℝ)
      (hφ0 : 0 ≤ φ) (hφ_lt : φ < 2 * Real.pi)
      (hz_dir : (z / ‖z‖ : ℂ) =
        (yr ⟨0, hm0⟩ / ‖yr ⟨0, hm0⟩‖ : ℂ) * Complex.exp (↑φ * Complex.I))
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
      (hz_eq : z = a • yr r + b • yr (nxt r)) :
      ((α r.val ≤ φ ∧ φ ≤ β r) ∨
        (2 * Real.pi ≤ β r ∧ 0 ≤ φ ∧ φ ≤ β r - 2 * Real.pi)) := by
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hαr_dir : (yr r / ‖yr r‖ : ℂ) =
        (yr ⟨0, hm0⟩ / ‖yr ⟨0, hm0⟩‖ : ℂ) * Complex.exp (↑(α r.val) * Complex.I) := by
      have h := hα_exp r.val r.isLt.le
      rwa [show (⟨r.val % m, Nat.mod_lt _ hm0⟩ : Fin m) = r from
        Fin.ext (Nat.mod_eq_of_lt r.isLt)] at h
    have hd1 : 0 ≤ triangleDet 0 (yr r) z := by
      rw [hz_eq]; simp only [triangleDet_def, sub_zero, Complex.add_re, Complex.add_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul]
      have hdet_r : 0 < triangleDet 0 (yr r) (yr (nxt r)) := hdet r
      simp only [triangleDet_def, sub_zero] at hdet_r
      nlinarith
    have hd2 : 0 ≤ triangleDet 0 z (yr (nxt r)) := by
      rw [hz_eq]; simp only [triangleDet_def, sub_zero, Complex.add_re, Complex.add_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul]
      have hdet_r : 0 < triangleDet 0 (yr r) (yr (nxt r)) := hdet r
      simp only [triangleDet_def, sub_zero] at hdet_r
      nlinarith
    have hsin1 : 0 ≤ Real.sin (φ - α r.val) := by
      have heq := hdet_angles hαr_dir hz_dir (hyn r) hzn
      rw [heq] at hd1
      exact nonneg_of_mul_nonneg_right hd1 (mul_pos (hyn r) hzn)
    have hsin2 : 0 ≤ Real.sin (β r - φ) := by
      have heq := hdet_angles hz_dir (hβ_eq r) hzn (hyn (nxt r))
      rw [heq] at hd2
      exact nonneg_of_mul_nonneg_right hd2 (mul_pos hzn (hyn (nxt r)))
    have hneg1 {t : ℝ} (ht0 : -Real.pi < t) (ht1 : t < 0) : Real.sin t < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -t) (by linarith)
      rw [Real.sin_neg] at this; linarith
    have hneg2 {t : ℝ} (ht0 : Real.pi < t) (ht1 : t < 2 * Real.pi) : Real.sin t < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < t - Real.pi) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    have hθ_b := (hθ_step r).1
    have hβ_le : β r ≤ 3 * Real.pi := by linarith [(hα_range r).2, hθ_b.2]
    have hαr_b := hα_range r
    rcases le_or_gt (α r.val) φ with hα_le | hφ_lt_α
    · rcases le_or_gt φ (β r) with hle_β | hgt_β
      · exact Or.inl ⟨hα_le, hle_β⟩
      · exfalso
        by_cases hpi1 : φ - α r.val ≤ Real.pi
        · have h2pi : β r - φ < 0 := by linarith
          have hneg_lt : -Real.pi < β r - φ := by linarith
          linarith [hneg1 hneg_lt h2pi]
        · have hgt_pi : Real.pi < φ - α r.val := by linarith
          have hlt_2pi : φ - α r.val < 2 * Real.pi := by linarith
          linarith [hneg2 hgt_pi hlt_2pi]
    · by_cases hβ_ge : 2 * Real.pi ≤ β r
      · refine Or.inr ⟨hβ_ge, hφ0, ?_⟩
        by_contra hgt_β2; push Not at hgt_β2
        rcases le_or_gt (α r.val - φ) Real.pi with hpi | hpi
        · have hlt0 : φ - α r.val < 0 := by linarith
          have hgt_npi : -Real.pi ≤ φ - α r.val := by linarith
          rcases eq_or_lt_of_le hgt_npi with heq_npi | hlt_npi
          · have hlt1 : Real.pi < β r - φ := by
              have hdiff : β r - φ = (α r.val - φ) + θ r := by dsimp [β]; ring
              linarith [hθ_b.1, show α r.val - φ = Real.pi by linarith]
            have hlt2 : β r - φ < 2 * Real.pi := by linarith
            linarith [hneg2 hlt1 hlt2]
          · linarith [hneg1 hlt_npi hlt0]
        · have hβ_sub_lt : β r - φ < 2 * Real.pi := by linarith
          have hβ_sub_gt : Real.pi < β r - φ := by
            have h1 : β r - φ = (β r - α r.val) + (α r.val - φ) := by ring
            have h2 : β r - α r.val = θ r := by dsimp [β]; ring
            linarith [hθ_b.1]
          linarith [hneg2 hβ_sub_gt hβ_sub_lt]
      · exfalso
        have hβ_lt : β r < 2 * Real.pi := not_le.mp hβ_ge
        rcases lt_or_ge (φ - α r.val) (-Real.pi) with h1 | h1
        · have hgt : Real.pi < β r - φ := by
            have h2 : β r - φ = (β r - α r.val) + (α r.val - φ) := by ring
            have h3 : β r - α r.val = θ r := by dsimp [β]; ring
            linarith [hθ_b.1]
          have hlt : β r - φ < 2 * Real.pi := by linarith
          linarith [hneg2 hgt hlt]
        · rcases eq_or_lt_of_le h1 with heq | hgt
          · have h2 : β r - φ = Real.pi + θ r := by dsimp [β]; linarith
            have hlt : β r - φ < 2 * Real.pi := by linarith
            linarith [hneg2 (by linarith [hθ_b.1]) hlt]
          · linarith [hneg1 hgt (by linarith)]
  have hinj : Function.Injective ψ := by
    intro x₁ x₂ hψ
    obtain ⟨r₁, hr₁⟩ := hsupp_sector x₁
    obtain ⟨r₂, hr₂⟩ := hsupp_sector x₂
    obtain ⟨hψ₁, hsum₁⟩ := hpsi_sector x₁ hr₁
    obtain ⟨hψ₂, hsum₂⟩ := hpsi_sector x₂ hr₂
    set a₁ := x₁.1 (c' r₁); set b₁ := x₁.1 (c' (nxt r₁))
    set a₂ := x₂.1 (c' r₂); set b₂ := x₂.1 (c' (nxt r₂))
    have ha₁ := Realization.nonneg _ x₁ (c' r₁)
    have hb₁ := Realization.nonneg _ x₁ (c' (nxt r₁))
    have ha₂ := Realization.nonneg _ x₂ (c' r₂)
    have hb₂ := Realization.nonneg _ x₂ (c' (nxt r₂))
    have hcoeff_eq {r : Fin m} {a b a' b' : ℝ}
        (heq : a • yr r + b • yr (nxt r) = a' • yr r + b' • yr (nxt r)) :
        a = a' ∧ b = b' := by
      have h0 : (a - a') • yr r + (b - b') • yr (nxt r) = 0 := by
        simp only [sub_smul]
        calc a • yr r - a' • yr r + (b • yr (nxt r) - b' • yr (nxt r))
            = (a • yr r + b • yr (nxt r)) - (a' • yr r + b' • yr (nxt r)) := by abel
          _ = 0 := sub_eq_zero.mpr heq
      have hd1 := congrArg (fun w ↦ triangleDet 0 (yr r) w) h0
      have hd2 := congrArg (fun w ↦ triangleDet 0 w (yr (nxt r))) h0
      have hdet_r := (hdet r).ne'
      have hbb : (b - b') * triangleDet 0 (yr r) (yr (nxt r)) = 0 := by
        rw [← sub_eq_zero.mpr hd1]
        simp only [triangleDet_def, sub_zero, Complex.zero_re, Complex.zero_im, Complex.add_re,
          Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_zero, sub_self]
        ring
      have haa : (a - a') * triangleDet 0 (yr r) (yr (nxt r)) = 0 := by
        rw [← sub_eq_zero.mpr hd2]
        simp only [triangleDet_def, sub_zero, Complex.zero_re, Complex.zero_im, Complex.add_re,
          Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, zero_mul, sub_self]
        ring
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp haa).resolve_right hdet_r),
        sub_eq_zero.mp ((mul_eq_zero.mp hbb).resolve_right hdet_r)⟩
    have hcoord_eq {r : Fin m} (hx₁ : x₁.1.support ⊆ {i₀, c' r, c' (nxt r)})
        (hx₂ : x₂.1.support ⊆ {i₀, c' r, c' (nxt r)}) : x₁ = x₂ := by
      obtain ⟨hψ₁', hsum₁'⟩ := hpsi_sector x₁ hx₁
      obtain ⟨hψ₂', hsum₂'⟩ := hpsi_sector x₂ hx₂
      have heq' : x₁.1 (c' r) • yr r + x₁.1 (c' (nxt r)) • yr (nxt r) =
          x₂.1 (c' r) • yr r + x₂.1 (c' (nxt r)) • yr (nxt r) := by
        calc x₁.1 (c' r) • yr r + x₁.1 (c' (nxt r)) • yr (nxt r) = ψ x₁ := hψ₁'.symm
          _ = ψ x₂ := hψ
          _ = x₂.1 (c' r) • yr r + x₂.1 (c' (nxt r)) • yr (nxt r) := hψ₂'
      obtain ⟨haa, hbb⟩ := hcoeff_eq heq'
      have hii : x₁.1 i₀ = x₂.1 i₀ := by linarith
      refine Subtype.ext (Finsupp.ext fun v ↦ ?_)
      by_cases hvi : v = i₀
      · exact hvi ▸ hii
      · by_cases hvr : v = c' r
        · exact hvr ▸ haa
        · by_cases hvn : v = c' (nxt r)
          · exact hvn ▸ hbb
          · have hz (x : (oneRingComplex T i).Realization)
                (hx : x.1.support ⊆ {i₀, c' r, c' (nxt r)}) : x.1 v = 0 :=
              Finsupp.notMem_support_iff.mp fun hv ↦ by
                have := hx hv; simp [hvi, hvr, hvn] at this
            exact (hz x₁ hx₁).trans (hz x₂ hx₂).symm
    by_cases hz₁ : ψ x₁ = 0
    · have hz₂ : ψ x₂ = 0 := hψ.symm.trans hz₁
      have hzero (x : (oneRingComplex T i).Realization) {r : Fin m}
          (hx : x.1.support ⊆ {i₀, c' r, c' (nxt r)}) (hz : ψ x = 0) :
          x = (oneRingComplex T i).vertex i₀ := by
        obtain ⟨hψx, hsumx⟩ := hpsi_sector x hx
        have h0 : x.1 (c' r) • yr r + x.1 (c' (nxt r)) • yr (nxt r) =
            (0 : ℝ) • yr r + (0 : ℝ) • yr (nxt r) := by
          change x.1 (c' r) • y (c' r) + x.1 (c' (nxt r)) • y (c' (nxt r)) = _
          rw [← hψx, hz, zero_smul, zero_smul, add_zero]
        obtain ⟨ha0, hb0⟩ := hcoeff_eq h0
        exact (Realization.eq_vertex_iff _ x i₀).mpr (by linarith)
      exact (hzero x₁ hr₁ hz₁).trans (hzero x₂ hr₂ hz₂).symm
    · have hz_pos₁ : 0 < a₁ + b₁ := by
        by_contra hle; have ha0 : a₁ = 0 := by linarith
        have hb0 : b₁ = 0 := by linarith
        apply hz₁; rw [hψ₁, ha0, hb0, zero_smul, zero_smul, add_zero]
      have hz_pos₂ : 0 < a₂ + b₂ := by
        by_contra hle; have ha0 : a₂ = 0 := by linarith
        have hb0 : b₂ = 0 := by linarith
        apply hz₁; rw [hψ, hψ₂, ha0, hb0, zero_smul, zero_smul, add_zero]
      set z : ℂ := ψ x₁
      have hz_ne : z ≠ 0 := hz₁
      let u₀ : ℂ := yr ⟨0, hm0⟩ / ‖yr ⟨0, hm0⟩‖
      let w : ℂ := (z / ‖z‖) * starRingEnd ℂ u₀
      have hw_norm : ‖w‖ = 1 := by
        have hu₀ : ‖u₀‖ = 1 := by
          rw [Complex.norm_div, Complex.norm_real, Real.norm_of_nonneg (hyn _).le,
            div_self (hyn _).ne']
        rw [norm_mul, Complex.norm_conj, hu₀, mul_one, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz_ne)]
      let φ : ℝ := if 0 ≤ Complex.arg w then Complex.arg w else Complex.arg w + 2 * Real.pi
      have hφ0 : 0 ≤ φ := by dsimp [φ]; split_ifs <;> linarith [Complex.neg_pi_lt_arg w]
      have hφ_lt : φ < 2 * Real.pi := by
        dsimp [φ]; split_ifs <;> linarith [Complex.arg_le_pi w, Real.pi_pos]
      have hw_exp : w = Complex.exp (↑φ * Complex.I) := by
        have hnw : ‖w‖ • Complex.exp (↑(Complex.arg w) * Complex.I) = w := by
          rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
        rw [hw_norm, one_smul] at hnw
        dsimp [φ]; split_ifs
        · exact hnw.symm
        · rw [Complex.ofReal_add, add_mul, Complex.exp_add,
            show Complex.exp (↑(2 * Real.pi) * Complex.I) = 1 by
              push_cast; exact Complex.exp_two_pi_mul_I, mul_one]; exact hnw.symm
      have hz_dir : (z / ‖z‖ : ℂ) = u₀ * Complex.exp (↑φ * Complex.I) := by
        have hu₀_sq : u₀ * starRingEnd ℂ u₀ = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
            show ‖u₀‖ = 1 by rw [Complex.norm_div, Complex.norm_real,
              Real.norm_of_nonneg (hyn _).le, div_self (hyn _).ne'], one_pow, Complex.ofReal_one]
        calc (z / ‖z‖ : ℂ)
            = (z / ‖z‖) * (u₀ * starRingEnd ℂ u₀) := by rw [hu₀_sq, mul_one]
          _ = u₀ * w := by dsimp [w]; ring
          _ = u₀ * Complex.exp (↑φ * Complex.I) := by rw [hw_exp]
      have hI₁ := hmem_closed_sector_iff r₁ z hz_ne φ hφ0 hφ_lt hz_dir ha₁ hb₁ hz_pos₁ hψ₁
      have hI₂ :=
        hmem_closed_sector_iff r₂ z hz_ne φ hφ0 hφ_lt hz_dir ha₂ hb₂ hz_pos₂ (hψ.trans hψ₂)
      have hβ_sub_last (r : Fin m) (hr : r.val + 1 < m) : β r = α (r.val + 1) := by
        dsimp [β]; rw [hα_step r.val (by omega)]
      have hβ_last (r : Fin m) (hr : r.val + 1 = m) : β r = 2 * Real.pi := by
        dsimp [β]; rw [← hα_step r.val (by omega), hr, hα_m]
      have hzero_prev_of_last {r : Fin m} (hr_m : r.val + 1 = m) (hφ_zero : φ = 0)
          {x : (oneRingComplex T i).Realization}
          (hx : x.1.support ⊆ {i₀, c' r, c' (nxt r)})
          (hx_eq : z = x.1 (c' r) • yr r + x.1 (c' (nxt r)) • yr (nxt r)) :
          x.1.support ⊆ {i₀, c' ⟨0, hm0⟩, c' (nxt ⟨0, hm0⟩)} := by
        have ha0 : x.1 (c' r) = 0 := by
          by_contra ha_ne
          have ha_pos : 0 < x.1 (c' r) := lt_of_le_of_ne (Realization.nonneg _ x _) (Ne.symm ha_ne)
          have hdet_r : 0 < triangleDet 0 (yr r) (yr (nxt r)) := hdet r
          have hd_z : 0 < triangleDet 0 z (yr (nxt r)) := by
            rw [hx_eq]; simp only [triangleDet_def, sub_zero, Complex.add_re, Complex.add_im,
              Complex.smul_re, Complex.smul_im, smul_eq_mul]
            simp only [triangleDet_def, sub_zero] at hdet_r; nlinarith
          have hnxt_eq : nxt r = ⟨0, hm0⟩ := Fin.ext <| by
            simp only [nxt, cycNext_val, hr_m, Nat.mod_self]
          have hz_dir0 : (z / ‖z‖ : ℂ) =
              (yr ⟨0, hm0⟩ / ‖yr ⟨0, hm0⟩‖ : ℂ) * Complex.exp (↑(0 : ℝ) * Complex.I) := by
            rw [← hφ_zero]; exact hz_dir
          have h0_dir : (yr (nxt r) / ‖yr (nxt r)‖ : ℂ) =
              (yr ⟨0, hm0⟩ / ‖yr ⟨0, hm0⟩‖ : ℂ) * Complex.exp (↑(0 : ℝ) * Complex.I) := by
            rw [hnxt_eq]; simp
          have hd0 := hdet_angles hz_dir0 h0_dir (norm_pos_iff.mpr hz_ne) (hyn (nxt r))
          rw [sub_self, Real.sin_zero, mul_zero] at hd0; linarith
        have hnxt_eq : nxt r = ⟨0, hm0⟩ := Fin.ext <| by
          simp only [nxt, cycNext_val, hr_m, Nat.mod_self]
        intro v hv
        rcases Finset.mem_insert.mp (hx hv) with rfl | hv'
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp hv' with rfl | hv''
          · exact absurd ha0 (Finsupp.mem_support_iff.mp hv)
          · rw [Finset.mem_singleton.mp hv'', hnxt_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      by_cases hφ_zero : φ = 0
      · have hr_zero (r : Fin m)
            (hI : (α r.val ≤ φ ∧ φ ≤ β r) ∨
              (2 * Real.pi ≤ β r ∧ 0 ≤ φ ∧ φ ≤ β r - 2 * Real.pi))
            {x : (oneRingComplex T i).Realization}
            (hx : x.1.support ⊆ {i₀, c' r, c' (nxt r)})
            (hx_eq : z = x.1 (c' r) • yr r + x.1 (c' (nxt r)) • yr (nxt r)) :
            x.1.support ⊆ {i₀, c' ⟨0, hm0⟩, c' (nxt ⟨0, hm0⟩)} := by
          rcases eq_or_lt_of_le (Nat.zero_le r.val) with hr0 | hr_pos
          · have hr_eq : r = ⟨0, hm0⟩ := Fin.ext hr0.symm
            exact hr_eq ▸ hx
          · have hα_pos : 0 < α r.val := by
              have h0 : α 0 = 0 := by simp [α]
              exact h0 ▸ hα_strict hr_pos r.isLt.le
            by_cases hr_n : r.val + 1 < m
            · exfalso
              rcases hI with ⟨h1, _⟩ | ⟨hβ2, _, _⟩
              · linarith
              · have hlt : β r < 2 * Real.pi := by
                  rw [hβ_sub_last r hr_n]; exact hα_m ▸ hα_strict (by omega) le_rfl
                linarith
            · have hr_m : r.val + 1 = m := by have := r.isLt; omega
              exact hzero_prev_of_last hr_m hφ_zero hx hx_eq
        exact hcoord_eq (hr_zero r₁ hI₁ hr₁ hψ₁) (hr_zero r₂ hI₂ hr₂ (hψ.trans hψ₂))
      · have hφ_pos : 0 < φ := lt_of_le_of_ne hφ0 (Ne.symm hφ_zero)
        have hcases_r (r : Fin m) (hI : (α r.val ≤ φ ∧ φ ≤ β r) ∨
            (2 * Real.pi ≤ β r ∧ 0 ≤ φ ∧ φ ≤ β r - 2 * Real.pi)) :
            r.val + 1 < m ∧ α r.val ≤ φ ∧ φ ≤ α (r.val + 1) ∨
            r.val + 1 = m ∧ α r.val ≤ φ := by
          rcases hI with ⟨h1, h2⟩ | ⟨hβ2, _, hle⟩
          · by_cases hr : r.val + 1 < m
            · exact Or.inl ⟨hr, h1, by rwa [← hβ_sub_last r hr]⟩
            · have hr_eq : r.val + 1 = m := by have := r.isLt; omega
              exact Or.inr ⟨hr_eq, h1⟩
          · exfalso
            by_cases hr : r.val + 1 < m
            · have hle' : β r < 2 * Real.pi := by
                rw [hβ_sub_last r hr]; exact hα_m ▸ hα_strict (by omega) le_rfl
              linarith
            · have hr_eq : r.val + 1 = m := by have := r.isLt; omega
              rw [hβ_last r hr_eq] at hβ2
              linarith [show φ ≤ 0 by linarith [hβ_last r hr_eq]]
        have hr_interval_le_lt {r s : Fin m} (h1 : r.val < s.val)
            (hIr : r.val + 1 < m ∧ α r.val ≤ φ ∧ φ ≤ α (r.val + 1))
            (hIs : α s.val ≤ φ) :
            r.val + 1 = s.val ∧ φ = α s.val := by
          have hle1 : r.val + 1 ≤ s.val := by omega
          rcases eq_or_lt_of_le hle1 with heq | hlt
          · refine ⟨heq, le_antisymm ?_ hIs⟩
            exact hIr.2.2.trans_eq (congrArg α heq)
          · exact False.elim (by linarith [hα_strict hlt (by omega : s.val ≤ m)])
        have hzero_a_of_eq {r s : Fin m} (hr_n : r.val + 1 < m) (hnext : r.val + 1 = s.val)
            (hφ_eq : φ = α s.val) {x : (oneRingComplex T i).Realization}
            (hx : x.1.support ⊆ {i₀, c' r, c' (nxt r)})
            (hx_eq : z = x.1 (c' r) • yr r + x.1 (c' (nxt r)) • yr (nxt r)) :
            x.1.support ⊆ {i₀, c' s, c' (nxt s)} := by
          have ha0 : x.1 (c' r) = 0 := by
            by_contra ha_ne
            have ha_pos : 0 < x.1 (c' r) :=
              lt_of_le_of_ne (Realization.nonneg _ x _) (Ne.symm ha_ne)
            have hdet_r : 0 < triangleDet 0 (yr r) (yr (nxt r)) := hdet r
            have hd_z : 0 < triangleDet 0 z (yr (nxt r)) := by
              rw [hx_eq]; simp only [triangleDet_def, sub_zero, Complex.add_re, Complex.add_im,
                Complex.smul_re, Complex.smul_im, smul_eq_mul]
              simp only [triangleDet_def, sub_zero] at hdet_r; nlinarith
            have hnxt : nxt r = s := Fin.ext <| by
              simp only [nxt, cycNext_val]
              rw [Nat.mod_eq_of_lt hr_n, hnext]
            rw [hnxt] at hd_z
            have hz_dir_s : (z / ‖z‖ : ℂ) =
                (yr ⟨0, hm0⟩ / ‖yr ⟨0, hm0⟩‖ : ℂ) * Complex.exp (↑(α s.val) * Complex.I) := by
              rw [← hφ_eq]; exact hz_dir
            have hs_dir : (yr s / ‖yr s‖ : ℂ) =
                (yr ⟨0, hm0⟩ / ‖yr ⟨0, hm0⟩‖ : ℂ) * Complex.exp (↑(α s.val) * Complex.I) := by
              have h := hα_exp s.val s.isLt.le
              rwa [show (⟨s.val % m, Nat.mod_lt _ hm0⟩ : Fin m) = s from
                Fin.ext (Nat.mod_eq_of_lt s.isLt)] at h
            have hd0 := hdet_angles hz_dir_s hs_dir (norm_pos_iff.mpr hz_ne) (hyn s)
            rw [sub_self, Real.sin_zero, mul_zero] at hd0; linarith
          have hnxt : nxt r = s := Fin.ext <| by
            simp only [nxt, cycNext_val]
            rw [Nat.mod_eq_of_lt hr_n, hnext]
          intro v hv
          rcases Finset.mem_insert.mp (hx hv) with rfl | hv'
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp hv' with rfl | hv''
            · exact absurd ha0 (Finsupp.mem_support_iff.mp hv)
            · rw [Finset.mem_singleton.mp hv'', hnxt]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        rcases hcases_r r₁ hI₁ with ⟨hr1_n, hφ_r1_1, hφ_r1_2⟩ | ⟨hr1_m, hφ_r1_1⟩ <;>
          rcases hcases_r r₂ hI₂ with ⟨hr2_n, hφ_r2_1, hφ_r2_2⟩ | ⟨hr2_m, hφ_r2_1⟩
        · rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
          · obtain ⟨hnext, hφ_eq⟩ := hr_interval_le_lt hlt ⟨hr1_n, hφ_r1_1, hφ_r1_2⟩ hφ_r2_1
            exact hcoord_eq (hzero_a_of_eq hr1_n hnext hφ_eq hr₁ hψ₁) hr₂
          · exact hcoord_eq ((Fin.ext heq) ▸ hr₁) hr₂
          · obtain ⟨hnext, hφ_eq⟩ := hr_interval_le_lt hgt ⟨hr2_n, hφ_r2_1, hφ_r2_2⟩ hφ_r1_1
            exact hcoord_eq hr₁ (hzero_a_of_eq hr2_n hnext hφ_eq hr₂ (hψ.trans hψ₂))
        · obtain ⟨hnext, hφ_eq⟩ := hr_interval_le_lt (by omega) ⟨hr1_n, hφ_r1_1, hφ_r1_2⟩ hφ_r2_1
          exact hcoord_eq (hzero_a_of_eq hr1_n hnext hφ_eq hr₁ hψ₁) hr₂
        · obtain ⟨hnext, hφ_eq⟩ := hr_interval_le_lt (by omega) ⟨hr2_n, hφ_r2_1, hφ_r2_2⟩ hφ_r1_1
          exact hcoord_eq hr₁ (hzero_a_of_eq hr2_n hnext hφ_eq hr₂ (hψ.trans hψ₂))
        · exact hcoord_eq ((Fin.ext (by omega : r₁.val = r₂.val)) ▸ hr₁) hr₂
  refine ⟨(hcont.isClosedEmbedding hinj).isEmbedding, fun a b σ hab hσ hσ_eq ↦ ?_⟩
  have hσ_fin : σ = {a, b} := Finset.coe_inj.mp (by simpa using hσ_eq); subst hσ_fin
  have hψ_vtx (v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
      ψ ((oneRingComplex T i).vertex v) = y v := by
    simp [ψ, vertex_val]
  change ψ '' closedSimplex (oneRingComplex T i) {a, b} =
    segment ℝ (ψ ((oneRingComplex T i).vertex a)) (ψ ((oneRingComplex T i).vertex b))
  rw [hψ_vtx a, hψ_vtx b]
  ext z; rw [segment_eq_image]; constructor
  · rintro ⟨x, hx, rfl⟩
    have hsum := Realization.sum_eq_one (oneRingComplex T i) x
    rw [Finsupp.sum, Finset.sum_subset hx (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
      Finset.sum_pair hab] at hsum
    refine ⟨x.1 b, ⟨Realization.nonneg _ x b, Realization.le_one _ x b⟩, ?_⟩
    have hψ_ab : ψ x = ∑ v ∈ ({a, b} : Finset _), x.1 v • y v := by
      dsimp [ψ]
      exact Finsupp.sum_of_support_subset x.1 hx (fun v t ↦ t • y v) (fun _ _ ↦ zero_smul _ _)
    rw [hψ_ab, Finset.sum_pair hab, show x.1 a = 1 - x.1 b by linarith]
  · rintro ⟨t, ht, rfl⟩
    let f : {v : V // v = i ∨ T.oneSkeleton.Adj i v} →₀ ℝ :=
      (1 - t) • Finsupp.single a 1 + t • Finsupp.single b 1
    have hfa (v) : f v = (if a = v then 1 - t else 0) + (if b = v then t else 0) := by
      simp only [f, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> ring
    have hf_supp : f.support ⊆ {a, b} := fun v hv ↦ by
      by_contra hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact Finsupp.mem_support_iff.mp hv (by simp [hfa, Ne.symm hn.1, Ne.symm hn.2])
    let x : (oneRingComplex T i).Realization :=
      (oneRingComplex T i).faceInclusion ⟨{a, b}, hσ⟩ ⟨f, by
      simp only [Finset.coe_image, mem_standardSimplex_iff]
      refine ⟨fun v ↦ by rw [hfa]; split_ifs <;> linarith [ht.1, ht.2], ?_, hf_supp⟩
      rw [Finsupp.sum, Finset.sum_subset hf_supp (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        Finset.sum_pair hab]; simp [hfa, hab, hab.symm]⟩
    have hx_val : x.1 = f := faceInclusion_val _ _ _
    refine ⟨x, by rw [mem_closedSimplex_iff, hx_val]; exact hf_supp, ?_⟩
    have hψ_ab : ψ x = ∑ v ∈ ({a, b} : Finset _), x.1 v • y v := by
      dsimp [ψ]
      exact Finsupp.sum_of_support_subset x.1 (by rw [hx_val]; exact hf_supp)
        (fun v t ↦ t • y v) (fun _ _ ↦ zero_smul _ _)
    rw [hψ_ab, Finset.sum_pair hab, hx_val, hfa, hfa]; simp [hab, hab.symm]

end HypEmbOneRing

end Papers.arxiv_2208_04304
