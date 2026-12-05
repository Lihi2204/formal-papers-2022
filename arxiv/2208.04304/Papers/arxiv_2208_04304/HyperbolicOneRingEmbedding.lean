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

public import Papers.arxiv_2208_04304.EuclideanPreliminaries
public import Papers.arxiv_2208_04304.HyperbolicFanGeometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# One-Ring Hyperbolic Geodesic Embedding Criterion (Lemma `\label{hyp emb}`)

This module formalizes in Lean with standard axioms Lemma `\label{hyp emb}` from Section 2 of Song
Dai's paper *A Remark on the Rigidity of Delaunay Triangulated Plane* (`arXiv:2208.04304v1`): if a
planar geodesic embedding `φ` on `(oneRingComplex T i).Realization` maps all vertices into the open
unit disc with interior angles at boundary vertices at least `ε > 0` and spoke lengths strictly
below `(1 - |φ(i)|²) * sin ε`, then `φ` induces a hyperbolic geodesic embedding `φ_h` of
`oneRingComplex T i` into `TauCeti.PoincareDisc` agreeing with `φ` on vertices, and Euclidean
Delaunay on `oneRingComplex T i` implies hyperbolic Delaunay of `φ_h`.

## Main declarations

- `hyperbolic_oneRing_embedding_of_spoke_bound`: Lemma `\label{hyp emb}`
  (`InducesHyperbolicEmbedding` on `oneRingComplex T i`).
- `isHyperbolicDelaunay_of_induced_oneRing`: Euclidean `IsDelaunay` on `oneRingComplex T i` yields
  `IsHyperbolicDelaunay` for any induced hyperbolic embedding `φ_h` under the spoke bound.

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 2, Lemma 2.1 (`\label{hyp emb}`, lines 137–184):
  `hyperbolic_oneRing_embedding_of_spoke_bound`, `isHyperbolicDelaunay_of_induced_oneRing`.
-/

public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti TauCeti.Green
open scoped ComplexConjugate Real

section HyperbolicOneRingEmbedding

variable {V : Type*}

private lemma complex_norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma kleinMap_unitDiscMoebius_neg_local (p z : Complex.UnitDisc) :
    (kleinMap (unitDiscMoebius (-p) z) : ℂ) =
      (2 * (p : ℂ) + (kleinMap z : ℂ) + (p : ℂ) ^ 2 * starRingEnd ℂ (kleinMap z : ℂ)) /
        (((1 + ‖(p : ℂ)‖ ^ 2 + 2 * (starRingEnd ℂ (p : ℂ) * (kleinMap z : ℂ)).re) : ℝ) : ℂ) := by
  have hp : ‖(p : ℂ)‖ < 1 := p.norm_lt_one
  have hz : ‖(z : ℂ)‖ < 1 := z.norm_lt_one
  set pz : ℂ := (p : ℂ)
  set zz : ℂ := (z : ℂ)
  set y : ℂ := (kleinMap z : ℂ)
  set d : ℂ := 1 + starRingEnd ℂ pz * zz
  have hd_ne : d ≠ 0 := by
    have h := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz.le (by simpa using hp :
      ‖-pz‖ < 1)
    simpa only [d, map_neg, neg_mul, sub_neg_eq_add] using h
  have hw_eq : (unitDiscMoebius (-p) z : ℂ) = (zz + pz) / d := by
    simp [coe_unitDiscMoebius, pz, zz, d, sub_neg_eq_add]
  have h1z : (0 : ℝ) < 1 + ‖zz‖ ^ 2 := by positivity
  have hy_eq : y = ((2 / (1 + ‖zz‖ ^ 2) : ℝ) : ℂ) * zz := by
    simp [y, coe_kleinMap, zz, Complex.real_smul]
  have hden_pos : 0 < 1 + ‖pz‖ ^ 2 + 2 * (starRingEnd ℂ pz * y).re := by
    have hy1 : ‖y‖ < 1 := (kleinMap z).norm_lt_one
    have hre : |(starRingEnd ℂ pz * y).re| ≤ ‖pz‖ * ‖y‖ := by
      calc |(starRingEnd ℂ pz * y).re| ≤ ‖starRingEnd ℂ pz * y‖ := Complex.abs_re_le_norm _
        _ = ‖pz‖ * ‖y‖ := by rw [norm_mul, Complex.norm_conj]
    have h1 := (abs_le.mp hre).1
    nlinarith [norm_nonneg pz, norm_nonneg y]
  have hre_z : (starRingEnd ℂ pz * y).re = (2 / (1 + ‖zz‖ ^ 2)) * (starRingEnd ℂ pz * zz).re := by
    rw [hy_eq, ← mul_assoc, mul_comm (starRingEnd ℂ pz), mul_assoc, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hnsq_d : ‖d‖ ^ 2 = 1 + 2 * (starRingEnd ℂ pz * zz).re + ‖pz‖ ^ 2 * ‖zz‖ ^ 2 := by
    simp only [d, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, zero_add]
    ring
  have hnsq_sum : ‖zz + pz‖ ^ 2 = ‖zz‖ ^ 2 + 2 * (starRingEnd ℂ pz * zz).re + ‖pz‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h1w : 1 + ‖(unitDiscMoebius (-p) z : ℂ)‖ ^ 2 =
      ((1 + ‖zz‖ ^ 2) * (1 + ‖pz‖ ^ 2 + 2 * (starRingEnd ℂ pz * y).re)) / ‖d‖ ^ 2 := by
    rw [hw_eq, norm_div, div_pow, one_add_div (pow_pos (norm_pos_iff.mpr hd_ne) 2).ne',
      hnsq_d, hnsq_sum, hre_z]
    have h1z' : 1 + ‖zz‖ ^ 2 ≠ 0 := h1z.ne'
    have hd2 : ‖d‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr hd_ne) 2).ne'
    field_simp; ring
  have hd_mul : ((‖d‖ ^ 2 : ℝ) : ℂ) = d * starRingEnd ℂ d := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj_y : starRingEnd ℂ y = ((2 / (1 + ‖zz‖ ^ 2) : ℝ) : ℂ) * starRingEnd ℂ zz := by
    rw [hy_eq, map_mul, Complex.conj_ofReal]
  have hnum : (2 : ℂ) * (zz + pz) * starRingEnd ℂ d =
      (((1 + ‖zz‖ ^ 2) : ℝ) : ℂ) * (2 * pz + y + pz ^ 2 * starRingEnd ℂ y) := by
    have hzz_conj : zz * starRingEnd ℂ zz = ((‖zz‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1zC : (((1 + ‖zz‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr h1z.ne'
    rw [hconj_y, hy_eq]
    calc (2 : ℂ) * (zz + pz) * starRingEnd ℂ d
        = 2 * (zz + pz) * (1 + pz * starRingEnd ℂ zz) := by simp [d]
      _ = 2 * zz + 2 * (zz * starRingEnd ℂ zz) * pz + 2 * pz + 2 * pz ^ 2 * starRingEnd ℂ zz := by
          ring
      _ = 2 * zz + 2 * ((‖zz‖ ^ 2 : ℝ) : ℂ) * pz + 2 * pz + 2 * pz ^ 2 * starRingEnd ℂ zz := by
          rw [hzz_conj]
      _ = 2 * (1 + ((‖zz‖ ^ 2 : ℝ) : ℂ)) * pz + 2 * zz + 2 * pz ^ 2 * starRingEnd ℂ zz := by ring
      _ = (((1 + ‖zz‖ ^ 2 : ℝ) : ℂ)) * (2 * pz +
            ((2 / (1 + ‖zz‖ ^ 2) : ℝ) : ℂ) * zz +
            pz ^ 2 * (((2 / (1 + ‖zz‖ ^ 2) : ℝ) : ℂ) * starRingEnd ℂ zz)) := by
          rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_one]
          have h1zC' : (1 : ℂ) + ((‖zz‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
            simpa [Complex.ofReal_add, Complex.ofReal_one] using h1zC
          field_simp [h1zC']
  rw [coe_kleinMap, Complex.real_smul, h1w, hw_eq]
  have h1zC : (((1 + ‖zz‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr h1z.ne'
  have hdenC : (((1 + ‖pz‖ ^ 2 + 2 * (starRingEnd ℂ pz * y).re : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hdn : ((‖d‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos (norm_pos_iff.mpr hd_ne) 2).ne'
  calc (((2 : ℝ) / (((1 + ‖zz‖ ^ 2) * (1 + ‖pz‖ ^ 2 + 2 * (starRingEnd ℂ pz * y).re)) /
          ‖d‖ ^ 2) : ℝ) : ℂ) * ((zz + pz) / d)
      = ((2 * (zz + pz) * ((‖d‖ ^ 2 : ℝ) : ℂ)) / d) /
          (((1 + ‖zz‖ ^ 2 : ℝ) : ℂ) *
            ((1 + ‖pz‖ ^ 2 + 2 * (starRingEnd ℂ pz * y).re : ℝ) : ℂ)) := by
        rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp [hd_ne, h1zC, hdenC, hdn]
    _ = (2 * (zz + pz) * starRingEnd ℂ d) /
          (((1 + ‖zz‖ ^ 2 : ℝ) : ℂ) *
            ((1 + ‖pz‖ ^ 2 + 2 * (starRingEnd ℂ pz * y).re : ℝ) : ℂ)) := by
        rw [hd_mul]; congr 1; field_simp [hd_ne]
    _ = (2 * pz + y + pz ^ 2 * starRingEnd ℂ y) /
          (((1 + ‖pz‖ ^ 2 + 2 * (starRingEnd ℂ pz * y).re : ℝ) : ℂ)) := by
        rw [hnum]; field_simp [h1zC, hdenC]

private lemma moebius_centered_pos_re_against_sub {z₀ z : ℂ} (hz₀ : ‖z₀‖ < 1) (hz : ‖z‖ < 1)
    (hne : z ≠ z₀) :
    0 < (((z - z₀) / (1 - starRingEnd ℂ z₀ * z)) * starRingEnd ℂ (z - z₀)).re := by
  set u := z - z₀
  set d := 1 - starRingEnd ℂ z₀ * z
  have hu : u ≠ 0 := sub_ne_zero.mpr hne
  have hd : d ≠ 0 := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz.le hz₀
  have hmul : (u / d) * starRingEnd ℂ u =
      ((‖u‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ d / ((Complex.normSq d : ℝ) : ℂ) := by
    have hu_sq : u * starRingEnd ℂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hd_sq : d * starRingEnd ℂ d = ((Complex.normSq d : ℝ) : ℂ) := Complex.mul_conj d
    rw [← hu_sq, ← hd_sq]
    have hd' : starRingEnd ℂ d ≠ 0 := by simp [hd]
    field_simp [hd, hd']
  rw [hmul, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hd_re : 0 < (starRingEnd ℂ d).re := by
    rw [Complex.conj_re]
    simp only [d, Complex.sub_re, Complex.one_re]
    have hre : (starRingEnd ℂ z₀ * z).re ≤ ‖z₀‖ * ‖z‖ := by
      calc (starRingEnd ℂ z₀ * z).re
          ≤ |(starRingEnd ℂ z₀ * z).re| := le_abs_self _
        _ ≤ ‖starRingEnd ℂ z₀ * z‖ := Complex.abs_re_le_norm _
        _ = ‖z₀‖ * ‖z‖ := by rw [norm_mul, Complex.norm_conj]
    have hmul1 : ‖z₀‖ * ‖z‖ < 1 := by
      nlinarith [norm_nonneg z₀, norm_nonneg z]
    linarith
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hu)
  have hdsq_pos : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd
  positivity

private lemma sector_angle_diff_lt_pi_div_two {v u : ℂ} (hv : v ≠ 0) (hu : u ≠ 0)
    (hre : 0 < (v * starRingEnd ℂ u).re) :
    ∃ δ : ℝ, -Real.pi / 2 < δ ∧ δ < Real.pi / 2 ∧
      (v / ‖v‖ : ℂ) = (u / ‖u‖ : ℂ) * Complex.exp (↑δ * Complex.I) := by
  let w : ℂ := (v / ‖v‖) * starRingEnd ℂ (u / ‖u‖)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, norm_div, Complex.norm_real, Real.norm_of_nonneg hvn.le,
      div_self hvn.ne', norm_div, Complex.norm_real, Real.norm_of_nonneg hun.le,
      div_self hun.ne', mul_one]
  have hw_re : 0 < w.re := by
    have hconj : starRingEnd ℂ (u / ‖u‖ : ℂ) = starRingEnd ℂ u * ((‖u‖⁻¹ : ℝ) : ℂ) := by
      rw [map_div₀, Complex.conj_ofReal, div_eq_mul_inv, Complex.ofReal_inv]
    have hweq : w = ((‖v‖ * ‖u‖)⁻¹ : ℝ) • (v * starRingEnd ℂ u) := by
      dsimp only [w]
      rw [hconj, Complex.real_smul, div_eq_mul_inv]
      push_cast
      ring
    rw [hweq, Complex.smul_re, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (mul_pos hvn hun)) hre
  let δ : ℝ := Complex.arg w
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
  have hcos : Real.cos δ = w.re := by
    simpa [δ, hw_norm] using Complex.cos_arg hw_ne
  have hδ_lt : δ < Real.pi / 2 := by
    by_contra hge
    have hle_pi : δ ≤ Real.pi := Complex.arg_le_pi w
    have hcos_le : Real.cos δ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hge)
        (hle_pi.trans (by linarith [Real.pi_pos]))
    linarith
  have hδ_gt : -Real.pi / 2 < δ := by
    by_contra hle
    have hgt_npi : -Real.pi < δ := Complex.neg_pi_lt_arg w
    have hle_npi2 : δ ≤ -Real.pi / 2 := not_lt.mp hle
    have hcos_eq : Real.cos (-δ) = Real.cos δ := Real.cos_neg δ
    have hcos_le : Real.cos (-δ) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    linarith
  refine ⟨δ, hδ_gt, hδ_lt, ?_⟩
  have hw_exp : w = Complex.exp (↑δ * Complex.I) := by
    have hnw : ‖w‖ * Complex.exp (↑δ * Complex.I) = w := by
      simp [δ]
    rw [hw_norm, Complex.ofReal_one, one_mul] at hnw
    exact hnw.symm
  have hu_sq : (u / ‖u‖ : ℂ) * starRingEnd ℂ (u / ‖u‖ : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show ‖(u / ‖u‖ : ℂ)‖ = 1 by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hun.le, div_self hun.ne'],
      one_pow, Complex.ofReal_one]
  calc (v / ‖v‖ : ℂ)
      = (v / ‖v‖) * ((u / ‖u‖) * starRingEnd ℂ (u / ‖u‖)) := by rw [hu_sq, mul_one]
    _ = (u / ‖u‖) * w := by dsimp [w]; ring
    _ = (u / ‖u‖) * Complex.exp (↑δ * Complex.I) := by rw [hw_exp]

private lemma arccos_step_eq_of_pos_det {y₀ y₁ : ℂ} (hdet : 0 < triangleDet 0 y₀ y₁) :
    let θ := Real.arccos ((y₀ * starRingEnd ℂ y₁).re / (‖y₀‖ * ‖y₁‖))
    0 < θ ∧ θ < Real.pi ∧ (y₁ / ‖y₁‖ : ℂ) = (y₀ / ‖y₀‖ : ℂ) * Complex.exp (↑θ * Complex.I) := by
  intro θ
  have hy0 : y₀ ≠ 0 := fun h0 ↦ by rw [h0, triangleDet_def] at hdet; simp at hdet
  have hy1 : y₁ ≠ 0 := fun h0 ↦ by rw [h0, triangleDet_def] at hdet; simp at hdet
  have hn0 : 0 < ‖y₀‖ := norm_pos_iff.mpr hy0
  have hn1 : 0 < ‖y₁‖ := norm_pos_iff.mpr hy1
  have hn : 0 < ‖y₀‖ * ‖y₁‖ := mul_pos hn0 hn1
  have hsq : (y₀ * starRingEnd ℂ y₁).re ^ 2 + (y₀ * starRingEnd ℂ y₁).im ^ 2 =
      (‖y₀‖ * ‖y₁‖) ^ 2 := by
    rw [← complex_norm_sq_eq_re_im, norm_mul, Complex.norm_conj, mul_pow]
  have him : (y₀ * starRingEnd ℂ y₁).im = -triangleDet 0 y₀ y₁ := by
    simp [triangleDet_def]; ring
  have him_sq : 0 < (y₀ * starRingEnd ℂ y₁).im ^ 2 := by
    rw [him, neg_sq]; exact sq_pos_iff.mpr hdet.ne'
  have hcos_lt : (y₀ * starRingEnd ℂ y₁).re / (‖y₀‖ * ‖y₁‖) < 1 := by
    rw [div_lt_one hn]; nlinarith
  have hcos_gt : -1 < (y₀ * starRingEnd ℂ y₁).re / (‖y₀‖ * ‖y₁‖) := by
    rw [lt_div_iff₀ hn]; nlinarith
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hcos_lt
  have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr hcos_gt
  have hcos : Real.cos θ = (y₀ * starRingEnd ℂ y₁).re / (‖y₀‖ * ‖y₁‖) :=
    Real.cos_arccos hcos_gt.le hcos_lt.le
  have hsin : Real.sin θ = triangleDet 0 y₀ y₁ / (‖y₀‖ * ‖y₁‖) := by
    refine (sq_eq_sq₀ (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).le (div_nonneg hdet.le hn.le)).mp ?_
    rw [Real.sin_sq, hcos, div_pow, div_pow, one_sub_div (pow_pos hn 2).ne']
    have him2 : (y₀ * starRingEnd ℂ y₁).im ^ 2 = triangleDet 0 y₀ y₁ ^ 2 := by
      rw [him, neg_sq]
    congr 1; linarith
  refine ⟨hθ0, hθπ, ?_⟩
  have hsq0 := complex_norm_sq_eq_re_im y₀
  have hn0' : ‖y₀‖ ≠ 0 := hn0.ne'
  have hn1' : ‖y₁‖ ≠ 0 := hn1.ne'
  apply Complex.ext <;>
    simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hcos, hsin, triangleDet_def,
      Complex.conj_re, Complex.conj_im, sub_zero]
  · field_simp; rw [hsq0]; ring
  · field_simp; rw [hsq0]; ring

private lemma sum_arccos_eq_two_pi_of_offset {m : ℕ} (hm0 : 0 < m) (u v : Fin m → ℂ)
    (hdet_u : ∀ r : Fin m, 0 < triangleDet 0 (u r) (u (cycNext hm0 r)))
    (hdet_v : ∀ r : Fin m, 0 < triangleDet 0 (v r) (v (cycNext hm0 r)))
    (hre : ∀ r : Fin m, 0 < (v r * starRingEnd ℂ (u r)).re)
    (hsum_u : (∑ r : Fin m, Real.arccos ((u r * starRingEnd ℂ (u (cycNext hm0 r))).re /
        (‖u r‖ * ‖u (cycNext hm0 r)‖))) = 2 * Real.pi) :
    (∑ r : Fin m, Real.arccos ((v r * starRingEnd ℂ (v (cycNext hm0 r))).re /
        (‖v r‖ * ‖v (cycNext hm0 r)‖))) = 2 * Real.pi := by
  let nxt := cycNext hm0
  let α (r : Fin m) : ℝ :=
    Real.arccos ((u r * starRingEnd ℂ (u (nxt r))).re / (‖u r‖ * ‖u (nxt r)‖))
  let θ (r : Fin m) : ℝ :=
    Real.arccos ((v r * starRingEnd ℂ (v (nxt r))).re / (‖v r‖ * ‖v (nxt r)‖))
  have hu_ne (r : Fin m) : u r ≠ 0 := fun h0 ↦ by
    have := hdet_u r; rw [h0, triangleDet_def] at this; simp at this
  have hv_ne (r : Fin m) : v r ≠ 0 := fun h0 ↦ by
    have := hdet_v r; rw [h0, triangleDet_def] at this; simp at this
  choose δ hδ_gt hδ_lt hδ_exp using fun r : Fin m ↦
    sector_angle_diff_lt_pi_div_two (hv_ne r) (hu_ne r) (hre r)
  have hstep (r : Fin m) : θ r + δ r = α r + δ (nxt r) := by
    obtain ⟨hα0, hαπ, hα_eq⟩ := arccos_step_eq_of_pos_det (hdet_u r)
    obtain ⟨hθ0, hθπ, hθ_eq⟩ := arccos_step_eq_of_pos_det (hdet_v r)
    have hu_unit : (u r / ‖u r‖ : ℂ) ≠ 0 := by
      simp [hu_ne r, norm_ne_zero_iff.mpr (hu_ne r)]
    have hexp_eq : Complex.exp (↑(θ r + δ r) * Complex.I) =
        Complex.exp (↑(α r + δ (nxt r)) * Complex.I) := by
      have hL : (v (nxt r) / ‖v (nxt r)‖ : ℂ) =
          (u r / ‖u r‖ : ℂ) * Complex.exp (↑(θ r + δ r) * Complex.I) := by
        rw [hθ_eq, hδ_exp r, mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      have hR : (v (nxt r) / ‖v (nxt r)‖ : ℂ) =
          (u r / ‖u r‖ : ℂ) * Complex.exp (↑(α r + δ (nxt r)) * Complex.I) := by
        rw [hδ_exp (nxt r), hα_eq, mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      exact mul_left_cancel₀ hu_unit (hL.symm.trans hR)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hk' : θ r + δ r = α r + δ (nxt r) + k * (2 * Real.pi) := by
      have hk'' : (↑(θ r + δ r) * Complex.I).im =
          (↑(α r + δ (nxt r)) * Complex.I + ↑k * (2 * ↑Real.pi * Complex.I)).im :=
        congrArg Complex.im hk
      have hL : (↑(θ r + δ r) * Complex.I).im = θ r + δ r := by simp
      have hR : (↑(α r + δ (nxt r)) * Complex.I + ↑k * (2 * ↑Real.pi * Complex.I)).im =
          α r + δ (nxt r) + ↑k * (2 * Real.pi) := by
        have h1 : (↑(α r + δ (nxt r)) * Complex.I + ↑k * (2 * ↑Real.pi * Complex.I)) =
            (((α r + δ (nxt r) + (k : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      linarith
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hk_neg | hk_pos
      · have hkle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
        have hmpi : (k : ℝ) * (2 * Real.pi) ≤ -2 * Real.pi := by nlinarith [Real.pi_pos]
        linarith [hθ0, hθπ, hα0, hαπ, hδ_gt r, hδ_lt r, hδ_gt (nxt r), hδ_lt (nxt r)]
      · have hkge : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
        have hppi : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by nlinarith [Real.pi_pos]
        linarith [hθ0, hθπ, hα0, hαπ, hδ_gt r, hδ_lt r, hδ_gt (nxt r), hδ_lt (nxt r)]
    rw [hk0] at hk'; simpa only [Int.cast_zero, zero_mul, add_zero] using hk'
  have hsum_eq : ∑ r : Fin m, (θ r + δ r) = ∑ r : Fin m, (α r + δ (nxt r)) :=
    Finset.sum_congr rfl fun r _ ↦ hstep r
  have hδ_cyc : ∑ r : Fin m, δ (nxt r) = ∑ r : Fin m, δ r := by
    let e : Fin m ≃ Fin m := ⟨nxt, cycPrev hm0, cycPrev_cycNext hm0, cycNext_cycPrev hm0⟩
    exact Equiv.sum_comp e δ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hδ_cyc] at hsum_eq
  linarith [hsum_u]

private lemma ccw_sum_arccos_eq_two_pi_of_isGeodesicEmbedding
    {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {i : V} (hlink : (T.vertexLink i).IsLinkCycle) :
    ∃ (m : ℕ) (hm : 3 ≤ m) (c : Fin m → V),
      Function.Injective c ∧ (T.vertexLink i).vertices = Set.range c ∧
      (∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s) ∧
      (∀ r : Fin m, 0 < triangleDet 0 (φ (T.vertex (c r)) - φ (T.vertex i))
        (φ (T.vertex (c (cycNext (by omega) r))) - φ (T.vertex i))) ∧
      (∑ r : Fin m,
        Real.arccos (((φ (T.vertex (c r)) - φ (T.vertex i)) *
          starRingEnd ℂ (φ (T.vertex (c (cycNext (by omega) r))) - φ (T.vertex i))).re /
          (‖φ (T.vertex (c r)) - φ (T.vertex i)‖ *
           ‖φ (T.vertex (c (cycNext (by omega) r))) - φ (T.vertex i)‖))) = 2 * Real.pi := by
  classical
  obtain ⟨m, hm, c, hc_inj, hverts, hadj, hdet, hsum⟩ := hφ.exists_ccw_cyclic_enum hlink
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0
  let u (r : Fin m) : ℂ := φ (T.vertex (c r)) - φ (T.vertex i)
  have hdet_u (r : Fin m) : 0 < triangleDet 0 (u r) (u (nxt r)) := by
    have h := hdet r
    have heq : triangleDet 0 (u r) (u (nxt r)) =
        (u (nxt r) * starRingEnd ℂ (u r)).im := by
      simp [triangleDet_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [heq]
    exact h
  have hang_eq (r : Fin m) :
      Real.arccos ((u r * starRingEnd ℂ (u (nxt r))).re / (‖u r‖ * ‖u (nxt r)‖)) =
        triAngle (inducedMetric T φ) i (c r) (c (nxt r)) := by
    have hcos_eq : (u r * starRingEnd ℂ (u (nxt r))).re / (‖u r‖ * ‖u (nxt r)‖) =
        triCosAngle (inducedMetric T φ) i (c r) (c (nxt r)) := by
      have hre : (u r * starRingEnd ℂ (u (nxt r))).re =
          (‖u r‖ ^ 2 + ‖u (nxt r)‖ ^ 2 - ‖u r - u (nxt r)‖ ^ 2) / 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
          Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
        ring
      have hdiff : ‖u r - u (nxt r)‖ = inducedMetric T φ (c r) (c (nxt r)) := by
        rw [inducedMetric_apply]; congr 1; simp only [u]; abel
      have hr1 : ‖u r‖ = inducedMetric T φ i (c r) := by
        rw [inducedMetric_apply, norm_sub_rev]
      have hr2 : ‖u (nxt r)‖ = inducedMetric T φ i (c (nxt r)) := by
        rw [inducedMetric_apply, norm_sub_rev]
      rw [hre, hdiff, hr1, hr2, triCosAngle_def]
      ring
    rw [triAngle_def, hcos_eq]
  refine ⟨m, hm, c, hc_inj, hverts, hadj, fun r ↦ hdet_u r, ?_⟩
  have hsum_ang : (∑ r : Fin m,
      Real.arccos ((u r * starRingEnd ℂ (u (nxt r))).re / (‖u r‖ * ‖u (nxt r)‖))) =
      ∑ r : Fin m, triAngle (inducedMetric T φ) i (c r) (c (nxt r)) :=
    Finset.sum_congr rfl fun r _ ↦ hang_eq r
  rw [hsum_ang]
  exact hsum

/-- Lemma `\label{hyp emb}`: let `i : V` be an interior vertex of `T`
(`(T.vertexLink i).IsLinkCycle`) and let `φ : (oneRingComplex T i).Realization → ℂ` be a planar
geodesic embedding into the open unit disc with interior angles at boundary vertices of
`oneRingComplex T i` at least `ε > 0` and spoke lengths
`< (1 - ‖φ (vertex ⟨i, Or.inl rfl⟩)‖²) * sin ε`. Then `φ` induces a hyperbolic geodesic embedding
`φ_h : (oneRingComplex T i).Realization → PoincareDisc` agreeing with `φ` on all vertices of
`oneRingComplex T i`. -/
theorem hyperbolic_oneRing_embedding_of_spoke_bound
    {T : AbstractSimplicialComplex V} {i : V} (hlink : (T.vertexLink i).IsLinkCycle)
    {φ : (oneRingComplex T i).Realization → ℂ}
    (hφ : IsGeodesicEmbedding (oneRingComplex T i) φ)
    (hz : ∀ v : {v : V // v = i ∨ T.oneSkeleton.Adj i v},
      ‖φ ((oneRingComplex T i).vertex v)‖ < 1)
    {ε : ℝ} (hε : 0 < ε)
    (hang : ∀ j k : {v : V // v = i ∨ T.oneSkeleton.Adj i v},
      IsTriangle (oneRingComplex T i) ⟨i, Or.inl rfl⟩ j k →
      ε ≤ triAngle (inducedMetric (oneRingComplex T i) φ) k ⟨i, Or.inl rfl⟩ j)
    (hbd : ∀ j : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, j.1 ≠ i →
      inducedMetric (oneRingComplex T i) φ ⟨i, Or.inl rfl⟩ j <
        (1 - ‖φ ((oneRingComplex T i).vertex ⟨i, Or.inl rfl⟩)‖ ^ 2) * Real.sin ε) :
    ∃ φ_h : (oneRingComplex T i).Realization → PoincareDisc,
      InducesHyperbolicEmbedding (oneRingComplex T i) φ φ_h := by
  classical
  let i₀ : {v : V // v = i ∨ T.oneSkeleton.Adj i v} := ⟨i, Or.inl rfl⟩
  let z₀ : ℂ := φ ((oneRingComplex T i).vertex i₀)
  let p : Complex.UnitDisc := Complex.UnitDisc.mk z₀ (hz i₀)
  let e : PoincareDisc ≃ᵢ PoincareDisc := (PoincareDisc.unitDiscMoebiusIsometryEquiv p).symm
  let M : {v : V // v = i ∨ T.oneSkeleton.Adj i v} → ℂ := fun v ↦
    (unitDiscMoebius p (Complex.UnitDisc.mk (φ ((oneRingComplex T i).vertex v)) (hz v)) : ℂ)
  let y : {v : V // v = i ∨ T.oneSkeleton.Adj i v} → ℂ := fun v ↦
    (kleinMap (unitDiscMoebius p
      (Complex.UnitDisc.mk (φ ((oneRingComplex T i).vertex v)) (hz v))) : ℂ)
  have hy_norm (v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) : ‖y v‖ < 1 :=
    (kleinMap _).norm_lt_one
  have hy0 : y i₀ = 0 := by
    simp only [y, i₀, z₀, p, unitDiscMoebius_self, kleinMap_zero, Complex.UnitDisc.coe_zero]
  have hM_eq (v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
      M v = (φ ((oneRingComplex T i).vertex v) - z₀) /
        (1 - starRingEnd ℂ z₀ * φ ((oneRingComplex T i).vertex v)) := by
    simp [M, z₀, p, coe_unitDiscMoebius]
  have hy_eq (v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
      y v = (2 / (1 + ‖M v‖ ^ 2)) • M v := by
    simp [y, M, coe_kleinMap]
  have hfac_pos (v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) : 0 < 2 / (1 + ‖M v‖ ^ 2) := by
    positivity
  have hy_det_iff (a b : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
      0 < triangleDet 0 (y a) (y b) ↔ 0 < triangleDet 0 (M a) (M b) := by
    have heq : triangleDet 0 (y a) (y b) =
        ((2 / (1 + ‖M a‖ ^ 2)) * (2 / (1 + ‖M b‖ ^ 2))) * triangleDet 0 (M a) (M b) := by
      rw [hy_eq a, hy_eq b]
      simp only [triangleDet_def, Complex.real_smul, sub_zero,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul]
      ring
    rw [heq, mul_pos_iff_of_pos_left (mul_pos (hfac_pos a) (hfac_pos b))]
  have hlink_center := isLinkCycle_oneRingComplex_center hlink
  obtain ⟨m, hm, c, hc_inj, hverts, hadj, hdet_phi, hsum_phi⟩ :=
    ccw_sum_arccos_eq_two_pi_of_isGeodesicEmbedding hφ hlink_center
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0
  have hdet_y (r : Fin m) : 0 < triangleDet 0 (y (c r)) (y (c (nxt r))) := by
    rw [hy_det_iff]
    have hadj_lk :=
      (hadj r (nxt r)).mpr ((cycAdj_iff_eq_next_or_prev hm0 r (nxt r)).mpr (Or.inl rfl))
    have htri := vertexLink_oneSkeleton_adj_iff_isTriangle.mp hadj_lk
    have hdet_p : 0 < triangleDet (φ ((oneRingComplex T i).vertex i₀))
        (φ ((oneRingComplex T i).vertex (c r)))
        (φ ((oneRingComplex T i).vertex (c (nxt r)))) := by
      have h0 := hdet_phi r
      simpa only [triangleDet_def, sub_zero, nxt, i₀] using h0
    rw [hM_eq (c r), hM_eq (c (nxt r))]
    exact moebius_centered_det_pos_of_spoke_bound hz hε hang hbd htri hdet_p
  have hre_y (r : Fin m) :
      0 < (y (c r) * starRingEnd ℂ (φ ((oneRingComplex T i).vertex (c r)) - z₀)).re := by
    have hadj_c := oneSkeleton_oneRingComplex_center_adj_iff (c r)
    have hc_ne : (c r).1 ≠ i := hadj_c.mp <| by
      have hv := (oneRingComplex T i).mem_vertices_vertexLink_iff.mp (hverts ▸ Set.mem_range_self r)
      exact hv
    have hv_ne : φ ((oneRingComplex T i).vertex (c r)) ≠ z₀ :=
      hφ.injective.ne ((oneRingComplex T i).vertex_injective.ne
        (fun h ↦ hc_ne (congrArg Subtype.val h)))
    have hreM := moebius_centered_pos_re_against_sub (hz i₀) (hz (c r)) hv_ne
    rw [← hM_eq (c r)] at hreM
    rw [hy_eq (c r), Complex.real_smul, mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (hfac_pos (c r)) hreM
  have hsum2pi_y :
      (∑ r : Fin m, Real.arccos ((y (c r) * starRingEnd ℂ (y (c (nxt r)))).re /
        (‖y (c r)‖ * ‖y (c (nxt r))‖))) = 2 * Real.pi := by
    refine sum_arccos_eq_two_pi_of_offset hm0 (fun r ↦ φ ((oneRingComplex T i).vertex (c r)) - z₀)
      (fun r ↦ y (c r)) hdet_phi hdet_y hre_y hsum_phi
  have hc_to_V : ∀ r : Fin m, (c r).1 ∈ (T.vertexLink i).vertices := fun r ↦ by
    rw [T.mem_vertices_vertexLink_iff, ← oneSkeleton_oneRingComplex_spoke_adj_iff,
      ← (oneRingComplex T i).mem_vertices_vertexLink_iff, hverts]
    exact Set.mem_range_self r
  let cV : Fin m → V := fun r ↦ (c r).1
  have hcV_inj : Function.Injective cV := fun r s h ↦ hc_inj (Subtype.ext h)
  have hvertsV : (T.vertexLink i).vertices = Set.range cV := by
    ext v
    refine ⟨fun hv ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ hc_to_V r⟩
    have hv' : (⟨v, Or.inr (T.mem_vertices_vertexLink_iff.mp hv)⟩ :
        {w : V // w = i ∨ T.oneSkeleton.Adj i w}) ∈
        ((oneRingComplex T i).vertexLink i₀).vertices := by
      rw [(oneRingComplex T i).mem_vertices_vertexLink_iff,
        oneSkeleton_oneRingComplex_spoke_adj_iff]
      exact T.mem_vertices_vertexLink_iff.mp hv
    rw [hverts] at hv'
    obtain ⟨r, hr⟩ := hv'
    exact ⟨r, congrArg Subtype.val hr⟩
  have hadjV : ∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (cV r) (cV s) ↔ cycAdj m r s :=
    fun r s ↦ by
      rw [vertexLink_oneSkeleton_adj_iff_isTriangle]
      have htri_iff : IsTriangle T i (cV r) (cV s) ↔
          IsTriangle (oneRingComplex T i) i₀ (c r) (c s) :=
        (isTriangle_oneRingComplex_iff (Or.inl rfl) :
          IsTriangle (oneRingComplex T i) i₀ (c r) (c s) ↔ IsTriangle T i (c r).1 (c s).1).symm
      rw [htri_iff, ← vertexLink_oneSkeleton_adj_iff_isTriangle]
      exact hadj r s
  have hc_sub (r : Fin m) : c r = ⟨cV r, Or.inr (T.mem_vertices_vertexLink_iff.mp
      (hvertsV ▸ Set.mem_range_self r))⟩ := Subtype.ext rfl
  have hdet_yV (r : Fin m) :
      0 < triangleDet 0 (y ⟨cV r, Or.inr (T.mem_vertices_vertexLink_iff.mp
          (hvertsV ▸ Set.mem_range_self r))⟩)
        (y ⟨cV (cycNext (by omega) r), Or.inr (T.mem_vertices_vertexLink_iff.mp
          (hvertsV ▸ Set.mem_range_self (cycNext (by omega) r)))⟩) := by
    simpa only [← hc_sub] using hdet_y r
  have hsum2pi_yV : (∑ r : Fin m,
      Real.arccos ((y ⟨cV r, Or.inr (T.mem_vertices_vertexLink_iff.mp
          (hvertsV ▸ Set.mem_range_self r))⟩ *
        starRingEnd ℂ (y ⟨cV (cycNext (by omega) r), Or.inr (T.mem_vertices_vertexLink_iff.mp
          (hvertsV ▸ Set.mem_range_self (cycNext (by omega) r)))⟩)).re /
        (‖y ⟨cV r, Or.inr (T.mem_vertices_vertexLink_iff.mp
            (hvertsV ▸ Set.mem_range_self r))⟩‖ *
         ‖y ⟨cV (cycNext (by omega) r), Or.inr (T.mem_vertices_vertexLink_iff.mp
            (hvertsV ▸ Set.mem_range_self (cycNext (by omega) r)))⟩‖))) = 2 * Real.pi := by
    simpa only [← hc_sub] using hsum2pi_y
  let ψ : (oneRingComplex T i).Realization → ℂ := fun x ↦ x.1.sum fun v t ↦ t • y v
  have hψ : IsGeodesicEmbedding (oneRingComplex T i) ψ :=
    baryEmbedding_oneRing_isGeodesicEmbedding_of_pos_fan hlink y hy0 m hm cV hcV_inj
      hvertsV hadjV hdet_yV hsum2pi_yV
  have hψ_ball (x : (oneRingComplex T i).Realization) : ‖ψ x‖ < 1 := by
    obtain ⟨_, τ, hτ, hiτ, hsub⟩ := (mem_oneRingComplex_iff_image T i _).mp (support_mem _ x)
    let τ_lk : Finset V := τ.erase i
    by_cases hne : τ_lk.Nonempty
    · have hτ_lk : τ_lk ∈ T.vertexLink i := T.mem_vertexLink_iff.mpr
        ⟨hne, Finset.notMem_erase i τ, by rwa [Finset.insert_erase hiτ]⟩
      obtain ⟨ρ, hρ, hsub_ρ, hcard_ρ⟩ := (isLinkCycle_iff.mp hlink).2.1.exists_coface hτ_lk
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hcard_ρ
      have hadj_uw := PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huw, hρ⟩
      obtain ⟨r, rfl⟩ := hvertsV ▸ mem_vertices_of_oneSkeleton_adj hadj_uw.symm
      obtain ⟨s, rfl⟩ := hvertsV ▸ mem_vertices_of_oneSkeleton_adj hadj_uw
      have hτ_sub : τ ⊆ {i, cV r, cV s} :=
        Finset.insert_erase hiτ ▸ Finset.insert_subset_insert i hsub_ρ
      have hsub_val (v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) (hv : v ∈ x.1.support) :
          v.1 ∈ ({i, cV r, cV s} : Finset V) :=
        hτ_sub (hsub (Finset.mem_image_of_mem Subtype.val hv))
      rcases (cycAdj_iff_eq_next_or_prev hm0 r s).mp ((hadjV r s).mp hadj_uw) with rfl | rfl
      · have hx_sub : x.1.support ⊆ {i₀, c r, c (nxt r)} := fun v hv ↦ by
          rcases Finset.mem_insert.mp (hsub_val v hv) with hvi | hvr
          · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hvi))
          · rcases Finset.mem_insert.mp hvr with hvr | hvs
            · exact Finset.mem_insert.mpr
                (Or.inr (Finset.mem_insert.mpr (Or.inl (Subtype.ext hvr))))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
                (Or.inr (Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp hvs))))))
        have hne1 : i₀ ≠ c r := fun h ↦ by
          have hadj_c := oneSkeleton_oneRingComplex_center_adj_iff (c r)
          exact (hadj_c.mp ((oneRingComplex T i).mem_vertices_vertexLink_iff.mp
            (hverts ▸ Set.mem_range_self r))) (congrArg Subtype.val h.symm)
        have hne2 : i₀ ≠ c (nxt r) := fun h ↦ by
          have hadj_c := oneSkeleton_oneRingComplex_center_adj_iff (c (nxt r))
          exact (hadj_c.mp ((oneRingComplex T i).mem_vertices_vertexLink_iff.mp
            (hverts ▸ Set.mem_range_self (nxt r)))) (congrArg Subtype.val h.symm)
        have hne12 : c r ≠ c (nxt r) := hc_inj.ne (Fin.ne_of_val_ne <| by
          simp only [nxt, cycNext_val]; intro hmod
          have hlt := r.isLt
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hlast | hlt'
          · rw [Nat.succ_eq_add_one] at hlast; rw [hlast, Nat.mod_self] at hmod; omega
          · rw [Nat.succ_eq_add_one] at hlt'; rw [Nat.mod_eq_of_lt hlt'] at hmod; omega)
        have hsum1 := Realization.sum_eq_one (oneRingComplex T i) x
        rw [Finsupp.sum, Finset.sum_subset hx_sub (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
          Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne12]),
          Finset.sum_singleton] at hsum1
        have hψx : ψ x = x.1 (c r) • y (c r) + x.1 (c (nxt r)) • y (c (nxt r)) := by
          dsimp [ψ]
          rw [Finsupp.sum, Finset.sum_subset hx_sub (fun v _ hv ↦ by
              simp [Finsupp.notMem_support_iff.mp hv]),
            Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne12]),
            Finset.sum_singleton, hy0]
          simp only [mul_zero, zero_add]
        rw [hψx]
        exact sector_norm_sum_one_bound (Realization.nonneg _ x _) (Realization.nonneg _ x _)
          (by linarith [Realization.nonneg _ x i₀]) (hy_norm (c r)) (hy_norm (c (nxt r)))
      · have hx_sub : x.1.support ⊆ {i₀, c (cycPrev hm0 r), c (nxt (cycPrev hm0 r))} :=
          fun v hv ↦ by
            have hv' := hsub_val v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv' ⊢
            rcases hv' with hvi | hvr | hvs
            · exact Or.inl (Subtype.ext hvi)
            · exact Or.inr (Or.inr (Subtype.ext (by dsimp [nxt]; rw [cycNext_cycPrev]; exact hvr)))
            · exact Or.inr (Or.inl (Subtype.ext hvs))
        set r' := cycPrev hm0 r
        have hne1 : i₀ ≠ c r' := fun h ↦ by
          have hadj_c := oneSkeleton_oneRingComplex_center_adj_iff (c r')
          exact (hadj_c.mp ((oneRingComplex T i).mem_vertices_vertexLink_iff.mp
            (hverts ▸ Set.mem_range_self r'))) (congrArg Subtype.val h.symm)
        have hne2 : i₀ ≠ c (nxt r') := fun h ↦ by
          have hadj_c := oneSkeleton_oneRingComplex_center_adj_iff (c (nxt r'))
          exact (hadj_c.mp ((oneRingComplex T i).mem_vertices_vertexLink_iff.mp
            (hverts ▸ Set.mem_range_self (nxt r')))) (congrArg Subtype.val h.symm)
        have hne12 : c r' ≠ c (nxt r') := hc_inj.ne (Fin.ne_of_val_ne <| by
          simp only [nxt, cycNext_val]; intro hmod
          have hlt := r'.isLt
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hlast | hlt'
          · rw [Nat.succ_eq_add_one] at hlast; rw [hlast, Nat.mod_self] at hmod; omega
          · rw [Nat.succ_eq_add_one] at hlt'; rw [Nat.mod_eq_of_lt hlt'] at hmod; omega)
        have hsum1 := Realization.sum_eq_one (oneRingComplex T i) x
        rw [Finsupp.sum, Finset.sum_subset hx_sub (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
          Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne12]),
          Finset.sum_singleton] at hsum1
        have hψx : ψ x = x.1 (c r') • y (c r') + x.1 (c (nxt r')) • y (c (nxt r')) := by
          dsimp [ψ]
          rw [Finsupp.sum, Finset.sum_subset hx_sub (fun v _ hv ↦ by
              simp [Finsupp.notMem_support_iff.mp hv]),
            Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne12]),
            Finset.sum_singleton, hy0]
          simp only [mul_zero, zero_add]
        rw [hψx]
        exact sector_norm_sum_one_bound (Realization.nonneg _ x _) (Realization.nonneg _ x _)
          (by linarith [Realization.nonneg _ x i₀]) (hy_norm (c r')) (hy_norm (c (nxt r')))
    · have hx_sub : x.1.support ⊆ {i₀} := fun v hv ↦ by
        have hv_τ := hsub (Finset.mem_image_of_mem Subtype.val hv)
        by_cases hvi : v.1 = i
        · exact Finset.mem_singleton.mpr (Subtype.ext hvi)
        · exact absurd ⟨v.1, Finset.mem_erase.mpr ⟨hvi, hv_τ⟩⟩ hne
      have hψx : ψ x = 0 := by
        dsimp [ψ]
        rw [Finsupp.sum, Finset.sum_subset hx_sub (fun v _ hv ↦ by
            simp [Finsupp.notMem_support_iff.mp hv]),
          Finset.sum_singleton, hy0]
        simp only [mul_zero]
      rw [hψx, norm_zero]
      exact zero_lt_one
  let φ_h₀ : (oneRingComplex T i).Realization → PoincareDisc :=
    fun x ↦ poincareToKleinHomeomorph.symm (Complex.UnitDisc.mk (ψ x) (hψ_ball x))
  have hφ_h₀ : IsHyperbolicGeodesicEmbedding (oneRingComplex T i) φ_h₀ :=
    IsGeodesicEmbedding.kleinInv_isHyperbolicGeodesicEmbedding hψ hψ_ball
  let φ_h : (oneRingComplex T i).Realization → PoincareDisc := e ∘ φ_h₀
  refine ⟨φ_h, hφ_h₀.comp_isometryEquiv e, fun v ↦ ?_⟩
  have hψv : ψ ((oneRingComplex T i).vertex v) = y v := by
    simp [ψ, vertex_val]
  have hφ_h₀_v : φ_h₀ ((oneRingComplex T i).vertex v) =
      Complex.UnitDisc.toPoincare (unitDiscMoebius p
        (Complex.UnitDisc.mk (φ ((oneRingComplex T i).vertex v)) (hz v))) := by
    dsimp [φ_h₀]
    rw [poincareToKleinHomeomorph_symm_apply]
    congr 1
    have hmk : Complex.UnitDisc.mk (ψ ((oneRingComplex T i).vertex v))
        (hψ_ball ((oneRingComplex T i).vertex v)) =
        kleinMap (unitDiscMoebius p
          (Complex.UnitDisc.mk (φ ((oneRingComplex T i).vertex v)) (hz v))) :=
      Complex.UnitDisc.coe_injective (by simp [hψv, y])
    rw [hmk, kleinInv_kleinMap]
  dsimp [φ_h, e]
  rw [hφ_h₀_v]
  have heq : (PoincareDisc.unitDiscMoebiusIsometryEquiv p).symm
      (Complex.UnitDisc.toPoincare (unitDiscMoebius p
        (Complex.UnitDisc.mk (φ ((oneRingComplex T i).vertex v)) (hz v)))) =
      Complex.UnitDisc.toPoincare
        (Complex.UnitDisc.mk (φ ((oneRingComplex T i).vertex v)) (hz v)) := by
    rw [IsometryEquiv.symm_apply_eq]
    simp [PoincareDisc.unitDiscMoebiusIsometryEquiv_apply]
  rw [heq, PoincareDisc.toUnitDisc_toPoincare]
  rfl

/-- Under the spoke-length bound of Lemma `\label{hyp emb}`, if the Euclidean map `φ` is Delaunay
on `oneRingComplex T i`, then any hyperbolic geodesic embedding `φ_h` induced by `φ` on
`oneRingComplex T i` is hyperbolically Delaunay (`IsHyperbolicDelaunay`). -/
theorem isHyperbolicDelaunay_of_induced_oneRing {T : AbstractSimplicialComplex V} {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle)
    {φ : (oneRingComplex T i).Realization → ℂ}
    {φ_h : (oneRingComplex T i).Realization → PoincareDisc}
    (hφ : IsGeodesicEmbedding (oneRingComplex T i) φ)
    (hind : InducesHyperbolicEmbedding (oneRingComplex T i) φ φ_h)
    (hdel : IsDelaunay (oneRingComplex T i) (inducedMetric (oneRingComplex T i) φ))
    {ε : ℝ} (hε : 0 < ε)
    (hang : ∀ j k : {v : V // v = i ∨ T.oneSkeleton.Adj i v},
      IsTriangle (oneRingComplex T i) ⟨i, Or.inl rfl⟩ j k →
      ε ≤ triAngle (inducedMetric (oneRingComplex T i) φ) k ⟨i, Or.inl rfl⟩ j)
    (hbd : ∀ j : {v : V // v = i ∨ T.oneSkeleton.Adj i v}, j.1 ≠ i →
      inducedMetric (oneRingComplex T i) φ ⟨i, Or.inl rfl⟩ j <
        (1 - ‖φ ((oneRingComplex T i).vertex ⟨i, Or.inl rfl⟩)‖ ^ 2) * Real.sin ε) :
    IsHyperbolicDelaunay (oneRingComplex T i) φ_h := by
  classical
  have hz : ∀ v : {v : V // v = i ∨ T.oneSkeleton.Adj i v},
      ‖φ ((oneRingComplex T i).vertex v)‖ < 1 := fun v ↦ by
    rw [← hind.vertex_eq v]; exact (PoincareDisc.toUnitDisc _).norm_lt_one
  let i₀ : {v : V // v = i ∨ T.oneSkeleton.Adj i v} := ⟨i, Or.inl rfl⟩
  let p (a : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) : Complex.UnitDisc :=
    PoincareDisc.toUnitDisc (φ_h ((oneRingComplex T i).vertex a))
  have hp_coe (a : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
      (p a : ℂ) = φ ((oneRingComplex T i).vertex a) := hind.vertex_eq a
  let M (a v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) : ℂ :=
    (PoincareDisc.toUnitDisc ((PoincareDisc.unitDiscMoebiusIsometryEquiv (p a))
      (φ_h ((oneRingComplex T i).vertex v))) : ℂ)
  have hM_eq (a v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
      M a v = (φ ((oneRingComplex T i).vertex v) - φ ((oneRingComplex T i).vertex a)) /
        (1 - starRingEnd ℂ (φ ((oneRingComplex T i).vertex a)) *
          φ ((oneRingComplex T i).vertex v)) := by
    simp [M, p, PoincareDisc.unitDiscMoebiusIsometryEquiv_apply, coe_unitDiscMoebius, hp_coe]
  have hM_self (a : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) : M a a = 0 := by simp [M, p]
  have htri_contains_center {a b k : {v : V // v = i ∨ T.oneSkeleton.Adj i v}}
      (htri : IsTriangle (oneRingComplex T i) a b k) : a = i₀ ∨ b = i₀ ∨ k = i₀ := by
    by_contra hnone
    simp only [not_or] at hnone
    obtain ⟨_, _, _, hmem⟩ := isTriangle_iff.mp htri
    obtain ⟨_, τ, hτ, hiτ, hsub⟩ := (mem_oneRingComplex_iff_image T i _).mp hmem
    have hsub_er : ({a.1, b.1, k.1} : Finset V) ⊆ τ.erase i := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_erase.mpr ⟨?_, hsub ?_⟩
      · rcases hx with rfl | rfl | rfl
        · exact fun h ↦ hnone.1 (Subtype.ext h)
        · exact fun h ↦ hnone.2.1 (Subtype.ext h)
        · exact fun h ↦ hnone.2.2 (Subtype.ext h)
      · rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (by simp)
    have her_lk : τ.erase i ∈ T.vertexLink i := T.mem_vertexLink_iff.mpr
      ⟨⟨a.1, hsub_er (by simp)⟩, Finset.notMem_erase i τ, by rwa [Finset.insert_erase hiτ]⟩
    have hle2 : (τ.erase i).card ≤ 2 := (isLinkCycle_iff.mp hlink).2.1.card_le her_lk
    have hcard3 : ({a.1, b.1, k.1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem
          (by simp [Subtype.val_injective.ne htri.1, Subtype.val_injective.ne htri.2.2.1.symm]),
        Finset.card_pair (Subtype.val_injective.ne htri.2.1)]
    have hle := Finset.card_le_card hsub_er
    omega
  have hcenter_pos {b k : {v : V // v = i ∨ T.oneSkeleton.Adj i v}}
      (htri : IsTriangle (oneRingComplex T i) i₀ b k) :
      0 < triangleDet (φ ((oneRingComplex T i).vertex i₀)) (φ ((oneRingComplex T i).vertex b))
          (φ ((oneRingComplex T i).vertex k)) *
        triangleDet (M i₀ i₀) (M i₀ b) (M i₀ k) := by
    rw [hM_self]
    have hdet0 := hφ.triangleDet_ne_zero htri
    rcases lt_or_gt_of_ne hdet0 with hneg | hpos
    · have hpos' : 0 < triangleDet (φ ((oneRingComplex T i).vertex i₀))
          (φ ((oneRingComplex T i).vertex k)) (φ ((oneRingComplex T i).vertex b)) := by
        have hswap := triangleDet_swap (φ ((oneRingComplex T i).vertex i₀))
          (φ ((oneRingComplex T i).vertex b)) (φ ((oneRingComplex T i).vertex k))
        linarith
      have hM_kb : 0 < triangleDet 0 (M i₀ k) (M i₀ b) := by
        simpa only [hM_eq] using
          moebius_centered_det_pos_of_spoke_bound hz hε hang hbd htri.swap_23 hpos'
      have hswapM := triangleDet_swap (0 : ℂ) (M i₀ b) (M i₀ k)
      nlinarith
    · have hM_bk : 0 < triangleDet 0 (M i₀ b) (M i₀ k) := by
        simpa only [hM_eq] using
          moebius_centered_det_pos_of_spoke_bound hz hε hang hbd htri hpos
      exact mul_pos hpos hM_bk
  have hklein_det_pos (q w₀ w₁ w₂ : Complex.UnitDisc) :
      0 < triangleDet (kleinMap w₀ : ℂ) (kleinMap w₁ : ℂ) (kleinMap w₂ : ℂ) *
        triangleDet (kleinMap (unitDiscMoebius q w₀) : ℂ)
          (kleinMap (unitDiscMoebius q w₁) : ℂ)
          (kleinMap (unitDiscMoebius q w₂) : ℂ) ∨
      (triangleDet (kleinMap w₀ : ℂ) (kleinMap w₁ : ℂ) (kleinMap w₂ : ℂ) = 0 ∧
        triangleDet (kleinMap (unitDiscMoebius q w₀) : ℂ)
          (kleinMap (unitDiscMoebius q w₁) : ℂ)
          (kleinMap (unitDiscMoebius q w₂) : ℂ) = 0) := by
    let p' := -q
    set pz : ℂ := (p' : ℂ)
    have hpz_norm : ‖pz‖ < 1 := by simpa [pz, p'] using q.norm_lt_one
    have hp_sq_lt : ‖pz‖ ^ 2 < 1 := by
      have h := sq_lt_one_iff_abs_lt_one (‖pz‖)
      exact h.mpr (by simpa only [abs_of_nonneg (norm_nonneg pz)] using hpz_norm)
    have hmob_eq (w : Complex.UnitDisc) :
        (kleinMap (unitDiscMoebius q w) : ℂ) =
          (2 * pz + (kleinMap w : ℂ) + pz ^ 2 * starRingEnd ℂ (kleinMap w : ℂ)) /
            (((1 + ‖pz‖ ^ 2 + 2 * (starRingEnd ℂ pz * (kleinMap w : ℂ)).re) : ℝ) : ℂ) := by
      have hsub : unitDiscMoebius q w = unitDiscMoebius (-p') w := by simp [p']
      rw [hsub, kleinMap_unitDiscMoebius_neg_local p' w]
    set y₀ : ℂ := (kleinMap w₀ : ℂ)
    set y₁ : ℂ := (kleinMap w₁ : ℂ)
    set y₂ : ℂ := (kleinMap w₂ : ℂ)
    let D (y : ℂ) : ℝ := 1 + ‖pz‖ ^ 2 + 2 * (starRingEnd ℂ pz * y).re
    have hD_pos (y : ℂ) (hy : ‖y‖ < 1) : 0 < D y := by
      have hre : |(starRingEnd ℂ pz * y).re| ≤ ‖pz‖ * ‖y‖ := by
        calc |(starRingEnd ℂ pz * y).re| ≤ ‖starRingEnd ℂ pz * y‖ := Complex.abs_re_le_norm _
          _ = ‖pz‖ * ‖y‖ := by rw [norm_mul, Complex.norm_conj]
      nlinarith [(abs_le.mp hre).1, norm_nonneg pz, norm_nonneg y]
    have hD0 : 0 < D y₀ := hD_pos y₀ (kleinMap w₀).norm_lt_one
    have hD1 : 0 < D y₁ := hD_pos y₁ (kleinMap w₁).norm_lt_one
    have hD2 : 0 < D y₂ := hD_pos y₂ (kleinMap w₂).norm_lt_one
    let L (y : ℂ) : ℂ := 2 * pz + y + pz ^ 2 * starRingEnd ℂ y
    have hdet_proj :
        triangleDet (L y₀ / (D y₀ : ℂ)) (L y₁ / (D y₁ : ℂ)) (L y₂ / (D y₂ : ℂ)) =
          ((1 - ‖pz‖ ^ 2) ^ 3 / (D y₀ * D y₁ * D y₂)) * triangleDet y₀ y₁ y₂ := by
      have hD0' : D y₀ ≠ 0 := hD0.ne'
      have hD1' : D y₁ ≠ 0 := hD1.ne'
      have hD2' : D y₂ ≠ 0 := hD2.ne'
      have hL_re (y : ℂ) : (L y).re =
          2 * pz.re + y.re + (pz.re ^ 2 - pz.im ^ 2) * y.re + 2 * pz.re * pz.im * y.im := by
        simp [L, sq, Complex.mul_re, Complex.mul_im]; ring
      have hL_im (y : ℂ) : (L y).im =
          2 * pz.im + y.im + 2 * pz.re * pz.im * y.re - (pz.re ^ 2 - pz.im ^ 2) * y.im := by
        simp [L, sq, Complex.mul_re, Complex.mul_im]; ring
      have hpz_sq : ‖pz‖ ^ 2 = pz.re ^ 2 + pz.im ^ 2 := complex_norm_sq_eq_re_im pz
      simp only [triangleDet_def, Complex.sub_re, Complex.sub_im,
        Complex.div_ofReal_re, Complex.div_ofReal_im,
        hL_re y₀, hL_re y₁, hL_re y₂, hL_im y₀, hL_im y₁, hL_im y₂]
      dsimp only [D]
      have hre_dot (y : ℂ) : (starRingEnd ℂ pz * y).re = pz.re * y.re + pz.im * y.im := by
        simp [Complex.mul_re]
      rw [hre_dot y₀, hre_dot y₁, hre_dot y₂, hpz_sq]
      have hD0'' : 1 + (pz.re ^ 2 + pz.im ^ 2) + 2 * (pz.re * y₀.re + pz.im * y₀.im) ≠ 0 := by
        simpa [D, hre_dot, hpz_sq] using hD0'
      have hD1'' : 1 + (pz.re ^ 2 + pz.im ^ 2) + 2 * (pz.re * y₁.re + pz.im * y₁.im) ≠ 0 := by
        simpa [D, hre_dot, hpz_sq] using hD1'
      have hD2'' : 1 + (pz.re ^ 2 + pz.im ^ 2) + 2 * (pz.re * y₂.re + pz.im * y₂.im) ≠ 0 := by
        simpa [D, hre_dot, hpz_sq] using hD2'
      field_simp [hD0'', hD1'', hD2'']
      ring
    have hEq_det :
        triangleDet (kleinMap (unitDiscMoebius q w₀) : ℂ)
          (kleinMap (unitDiscMoebius q w₁) : ℂ)
          (kleinMap (unitDiscMoebius q w₂) : ℂ) =
          ((1 - ‖pz‖ ^ 2) ^ 3 / (D y₀ * D y₁ * D y₂)) * triangleDet y₀ y₁ y₂ := by
      rw [hmob_eq w₀, hmob_eq w₁, hmob_eq w₂]
      exact hdet_proj
    have hc_pos : 0 < (1 - ‖pz‖ ^ 2) ^ 3 / (D y₀ * D y₁ * D y₂) := by
      have h1p : 0 < 1 - ‖pz‖ ^ 2 := by linarith
      positivity
    rw [hEq_det]
    by_cases h0 : triangleDet y₀ y₁ y₂ = 0
    · exact Or.inr ⟨h0, by simp [h0]⟩
    · refine Or.inl ?_
      have hsq : 0 < triangleDet y₀ y₁ y₂ * triangleDet y₀ y₁ y₂ := mul_self_pos.mpr h0
      nlinarith
  have hzero_klein_pos (a v₁ v₂ : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
      0 < triangleDet (M a a) (M a v₁) (M a v₂) *
        triangleDet (kleinMap (unitDiscMoebius (p a) (p a)) : ℂ)
          (kleinMap (unitDiscMoebius (p a) (p v₁)) : ℂ)
          (kleinMap (unitDiscMoebius (p a) (p v₂)) : ℂ) ∨
      (triangleDet (M a a) (M a v₁) (M a v₂) = 0 ∧
        triangleDet (kleinMap (unitDiscMoebius (p a) (p a)) : ℂ)
          (kleinMap (unitDiscMoebius (p a) (p v₁)) : ℂ)
          (kleinMap (unitDiscMoebius (p a) (p v₂)) : ℂ) = 0) := by
    have hMa : M a a = 0 := hM_self a
    have hka : (kleinMap (unitDiscMoebius (p a) (p a)) : ℂ) = 0 := by simp
    have hMw (v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
        M a v = (unitDiscMoebius (p a) (p v) : ℂ) := by
      simp [M, p, PoincareDisc.unitDiscMoebiusIsometryEquiv_apply]
    have hk_sc (v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
        (kleinMap (unitDiscMoebius (p a) (p v)) : ℂ) =
          (2 / (1 + ‖M a v‖ ^ 2)) • M a v := by
      rw [coe_kleinMap, hMw v]
    rw [hMa, hka, hk_sc v₁, hk_sc v₂]
    set c₁ : ℝ := 2 / (1 + ‖M a v₁‖ ^ 2)
    set c₂ : ℝ := 2 / (1 + ‖M a v₂‖ ^ 2)
    have hc1 : 0 < c₁ := by positivity
    have hc2 : 0 < c₂ := by positivity
    have heq : triangleDet 0 (c₁ • M a v₁) (c₂ • M a v₂) =
        (c₁ * c₂) * triangleDet 0 (M a v₁) (M a v₂) := by
      simp [triangleDet_def, Complex.real_smul]; ring
    by_cases hd : triangleDet 0 (M a v₁) (M a v₂) = 0
    · refine Or.inr ⟨hd, ?_⟩
      rw [heq, hd, mul_zero]
    · refine Or.inl ?_
      rw [heq]
      have hsq : 0 < triangleDet 0 (M a v₁) (M a v₂) * triangleDet 0 (M a v₁) (M a v₂) :=
        mul_self_pos.mpr hd
      nlinarith [mul_pos hc1 hc2]
  have hsame_any {a b k : {v : V // v = i ∨ T.oneSkeleton.Adj i v}}
      (htri : IsTriangle (oneRingComplex T i) a b k) :
      0 < triangleDet (φ ((oneRingComplex T i).vertex a)) (φ ((oneRingComplex T i).vertex b))
          (φ ((oneRingComplex T i).vertex k)) *
        triangleDet (M a a) (M a b) (M a k) := by
    have hsame_i0 : 0 < triangleDet (φ ((oneRingComplex T i).vertex a))
          (φ ((oneRingComplex T i).vertex b)) (φ ((oneRingComplex T i).vertex k)) *
        triangleDet (M i₀ a) (M i₀ b) (M i₀ k) := by
      rcases htri_contains_center htri with rfl | rfl | rfl
      · exact hcenter_pos htri
      · have h1 := hcenter_pos htri.rot
        have hc1 : triangleDet (φ ((oneRingComplex T i).vertex a))
            (φ ((oneRingComplex T i).vertex i₀)) (φ ((oneRingComplex T i).vertex k)) =
            triangleDet (φ ((oneRingComplex T i).vertex i₀))
              (φ ((oneRingComplex T i).vertex k)) (φ ((oneRingComplex T i).vertex a)) :=
          (triangleDet_cyclic (φ ((oneRingComplex T i).vertex a))
            (φ ((oneRingComplex T i).vertex i₀)) (φ ((oneRingComplex T i).vertex k))).symm
        have hc2 : triangleDet (M i₀ a) (M i₀ i₀) (M i₀ k) =
            triangleDet (M i₀ i₀) (M i₀ k) (M i₀ a) :=
          (triangleDet_cyclic (M i₀ a) (M i₀ i₀) (M i₀ k)).symm
        rwa [hc1, hc2]
      · have h1 := hcenter_pos htri.rot'
        have hc1 : triangleDet (φ ((oneRingComplex T i).vertex a))
            (φ ((oneRingComplex T i).vertex b)) (φ ((oneRingComplex T i).vertex i₀)) =
            triangleDet (φ ((oneRingComplex T i).vertex i₀))
              (φ ((oneRingComplex T i).vertex a)) (φ ((oneRingComplex T i).vertex b)) := by
          simp [triangleDet_def]; ring
        have hc2 : triangleDet (M i₀ a) (M i₀ b) (M i₀ i₀) =
            triangleDet (M i₀ i₀) (M i₀ a) (M i₀ b) := by
          simp [triangleDet_def]; ring
        rwa [hc1, hc2]
    have h_i0_ne : triangleDet (M i₀ a) (M i₀ b) (M i₀ k) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hsame_i0; exact lt_irrefl 0 hsame_i0
    have hk_i0_same : 0 < triangleDet (M i₀ a) (M i₀ b) (M i₀ k) *
        triangleDet (kleinMap (unitDiscMoebius (p i₀) (p a)) : ℂ)
          (kleinMap (unitDiscMoebius (p i₀) (p b)) : ℂ)
          (kleinMap (unitDiscMoebius (p i₀) (p k)) : ℂ) := by
      rcases htri_contains_center htri with rfl | rfl | rfl
      · rcases hzero_klein_pos i₀ b k with hpos | ⟨h0, _⟩
        · exact hpos
        · exact absurd h0 h_i0_ne
      · have hc1 : triangleDet (M i₀ a) (M i₀ i₀) (M i₀ k) =
            -triangleDet (M i₀ i₀) (M i₀ a) (M i₀ k) := by
          simp [triangleDet_def]; ring
        have hc2 : triangleDet (kleinMap (unitDiscMoebius (p i₀) (p a)) : ℂ)
            (kleinMap (unitDiscMoebius (p i₀) (p i₀)) : ℂ)
            (kleinMap (unitDiscMoebius (p i₀) (p k)) : ℂ) =
            -triangleDet (kleinMap (unitDiscMoebius (p i₀) (p i₀)) : ℂ)
              (kleinMap (unitDiscMoebius (p i₀) (p a)) : ℂ)
              (kleinMap (unitDiscMoebius (p i₀) (p k)) : ℂ) := by
          simp [triangleDet_def]; ring
        rw [hc1, hc2]
        rcases hzero_klein_pos i₀ a k with hpos | ⟨h0, _⟩
        · linarith
        · rw [hc1, h0, neg_zero] at h_i0_ne; exact absurd rfl h_i0_ne
      · have hc1 : triangleDet (M i₀ a) (M i₀ b) (M i₀ i₀) =
            triangleDet (M i₀ i₀) (M i₀ a) (M i₀ b) := by
          simp [triangleDet_def]; ring
        have hc2 : triangleDet (kleinMap (unitDiscMoebius (p i₀) (p a)) : ℂ)
            (kleinMap (unitDiscMoebius (p i₀) (p b)) : ℂ)
            (kleinMap (unitDiscMoebius (p i₀) (p i₀)) : ℂ) =
            triangleDet (kleinMap (unitDiscMoebius (p i₀) (p i₀)) : ℂ)
              (kleinMap (unitDiscMoebius (p i₀) (p a)) : ℂ)
              (kleinMap (unitDiscMoebius (p i₀) (p b)) : ℂ) := by
          simp [triangleDet_def]; ring
        rw [hc1, hc2]
        rcases hzero_klein_pos i₀ a b with hpos | ⟨h0, _⟩
        · exact hpos
        · rw [hc1] at h_i0_ne; exact absurd h0 h_i0_ne
    have hk_i0_ne : triangleDet (kleinMap (unitDiscMoebius (p i₀) (p a)) : ℂ)
        (kleinMap (unitDiscMoebius (p i₀) (p b)) : ℂ)
        (kleinMap (unitDiscMoebius (p i₀) (p k)) : ℂ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hk_i0_same; exact lt_irrefl 0 hk_i0_same
    have hk_i0_p : 0 < triangleDet (kleinMap (p a) : ℂ) (kleinMap (p b) : ℂ) (kleinMap (p k) : ℂ) *
        triangleDet (kleinMap (unitDiscMoebius (p i₀) (p a)) : ℂ)
          (kleinMap (unitDiscMoebius (p i₀) (p b)) : ℂ)
          (kleinMap (unitDiscMoebius (p i₀) (p k)) : ℂ) := by
      rcases hklein_det_pos (p i₀) (p a) (p b) (p k) with hpos | ⟨_, h0⟩
      · exact hpos
      · exact absurd h0 hk_i0_ne
    have hk_p_ne :
        triangleDet (kleinMap (p a) : ℂ) (kleinMap (p b) : ℂ) (kleinMap (p k) : ℂ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hk_i0_p; exact lt_irrefl 0 hk_i0_p
    have hk_a_p : 0 < triangleDet (kleinMap (p a) : ℂ) (kleinMap (p b) : ℂ) (kleinMap (p k) : ℂ) *
        triangleDet (kleinMap (unitDiscMoebius (p a) (p a)) : ℂ)
          (kleinMap (unitDiscMoebius (p a) (p b)) : ℂ)
          (kleinMap (unitDiscMoebius (p a) (p k)) : ℂ) := by
      rcases hklein_det_pos (p a) (p a) (p b) (p k) with hpos | ⟨h0, _⟩
      · exact hpos
      · exact absurd h0 hk_p_ne
    have hk_a_ne : triangleDet (kleinMap (unitDiscMoebius (p a) (p a)) : ℂ)
        (kleinMap (unitDiscMoebius (p a) (p b)) : ℂ)
        (kleinMap (unitDiscMoebius (p a) (p k)) : ℂ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hk_a_p; exact lt_irrefl 0 hk_a_p
    have hk_a_same : 0 < triangleDet (M a a) (M a b) (M a k) *
        triangleDet (kleinMap (unitDiscMoebius (p a) (p a)) : ℂ)
          (kleinMap (unitDiscMoebius (p a) (p b)) : ℂ)
          (kleinMap (unitDiscMoebius (p a) (p k)) : ℂ) := by
      rcases hzero_klein_pos a b k with hpos | ⟨_, h0⟩
      · exact hpos
      · exact absurd h0 hk_a_ne
    set d_euc := triangleDet (φ ((oneRingComplex T i).vertex a))
      (φ ((oneRingComplex T i).vertex b)) (φ ((oneRingComplex T i).vertex k))
    set d_i0 := triangleDet (M i₀ a) (M i₀ b) (M i₀ k)
    set d_ki0 := triangleDet (kleinMap (unitDiscMoebius (p i₀) (p a)) : ℂ)
      (kleinMap (unitDiscMoebius (p i₀) (p b)) : ℂ)
      (kleinMap (unitDiscMoebius (p i₀) (p k)) : ℂ)
    set d_kp := triangleDet (kleinMap (p a) : ℂ) (kleinMap (p b) : ℂ) (kleinMap (p k) : ℂ)
    set d_ka := triangleDet (kleinMap (unitDiscMoebius (p a) (p a)) : ℂ)
      (kleinMap (unitDiscMoebius (p a) (p b)) : ℂ)
      (kleinMap (unitDiscMoebius (p a) (p k)) : ℂ)
    set d_ma := triangleDet (M a a) (M a b) (M a k)
    have hp1 : 0 < (d_euc * d_i0) * (d_i0 * d_ki0) := mul_pos hsame_i0 hk_i0_same
    have hp2 : 0 < (d_euc * d_ki0) * (d_kp * d_ki0) := by
      have hp1' : 0 < (d_euc * d_ki0) * d_i0 ^ 2 := by linarith
      have hdec : 0 < d_euc * d_ki0 := pos_of_mul_pos_left hp1' (sq_nonneg d_i0)
      exact mul_pos hdec hk_i0_p
    have hp3 : 0 < (d_euc * d_kp) * (d_kp * d_ka) := by
      have hp2' : 0 < (d_euc * d_kp) * d_ki0 ^ 2 := by linarith
      have hdec : 0 < d_euc * d_kp := pos_of_mul_pos_left hp2' (sq_nonneg d_ki0)
      exact mul_pos hdec hk_a_p
    have hp4 : 0 < (d_euc * d_ka) * (d_ma * d_ka) := by
      have hp3' : 0 < (d_euc * d_ka) * d_kp ^ 2 := by linarith
      have hdec : 0 < d_euc * d_ka := pos_of_mul_pos_left hp3' (sq_nonneg d_kp)
      exact mul_pos hdec hk_a_same
    have hp4' : 0 < (d_euc * d_ma) * d_ka ^ 2 := by linarith
    exact pos_of_mul_pos_left hp4' (sq_nonneg d_ka)
  intro a b k₁ k₂ hkl hk₁ hk₂
  have hsame1 := hsame_any hk₁
  have hsame2 := hsame_any hk₂
  have hdet_euc := IsGeodesicEmbedding.triangleDet_mul_neg_of_shared_edge hφ hkl hk₁ hk₂
  have hflip : triangleDet (φ ((oneRingComplex T i).vertex a))
      (φ ((oneRingComplex T i).vertex b)) (φ ((oneRingComplex T i).vertex k₂)) =
      -triangleDet (φ ((oneRingComplex T i).vertex b))
        (φ ((oneRingComplex T i).vertex a)) (φ ((oneRingComplex T i).vertex k₂)) := by
    simp [triangleDet_def]; ring
  have hflipM : triangleDet (M a a) (M a b) (M a k₂) =
      -triangleDet (M a b) (M a a) (M a k₂) := by
    simp [triangleDet_def]; ring
  have hdet_euc' : 0 < triangleDet (φ ((oneRingComplex T i).vertex a))
      (φ ((oneRingComplex T i).vertex b)) (φ ((oneRingComplex T i).vertex k₁)) *
      triangleDet (φ ((oneRingComplex T i).vertex b))
        (φ ((oneRingComplex T i).vertex a)) (φ ((oneRingComplex T i).vertex k₂)) := by
    rw [hflip, mul_neg] at hdet_euc
    linarith
  have hdet_m' : 0 < triangleDet (M a a) (M a b) (M a k₁) *
      triangleDet (M a b) (M a a) (M a k₂) := by
    have hsq2 : (-triangleDet (φ ((oneRingComplex T i).vertex b))
        (φ ((oneRingComplex T i).vertex a)) (φ ((oneRingComplex T i).vertex k₂))) *
        (-triangleDet (M a b) (M a a) (M a k₂)) > 0 := by
      rw [← hflip, ← hflipM]; exact hsame2
    have hprod : (triangleDet (φ ((oneRingComplex T i).vertex a))
        (φ ((oneRingComplex T i).vertex b)) (φ ((oneRingComplex T i).vertex k₁)) *
        triangleDet (φ ((oneRingComplex T i).vertex b))
          (φ ((oneRingComplex T i).vertex a)) (φ ((oneRingComplex T i).vertex k₂))) *
        (triangleDet (M a a) (M a b) (M a k₁) *
          triangleDet (M a b) (M a a) (M a k₂)) > 0 := by
      nlinarith
    exact pos_of_mul_pos_right hprod hdet_euc'.le
  have hiff := isDelaunay_iff_isHyperbolicDelaunay_local hind.vertex_eq hz hdet_euc' hdet_m' hsame1
  exact hiff.mp (hdel a b k₁ k₂ hkl hk₁ hk₂)

end HyperbolicOneRingEmbedding

end Papers.arxiv_2208_04304
