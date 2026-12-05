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

public import Papers.arxiv_2208_04304.EuclideanMaxPrinciples
public import TauCeti.Analysis.Complex.Conformal.Poincare.Topology

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Hyperbolic Geodesic Embeddings and Euclidean–Hyperbolic Discrete Conformality

This module formalizes in Lean with standard axioms the Beltrami–Klein/Poincaré disc geodesic
correspondence and the Euclidean–hyperbolic discrete conformality relation (Lemma `\label{Ehconf}`
and Remark 2.3) from Section 2 (`\label{hyperbolic}`) of Song Dai's paper *A Remark on the Rigidity
of Delaunay Triangulated Plane* (`arXiv:2208.04304v1`). The $1$-ring hyperbolic geodesic embedding
criterion (`\label{hyp emb}`) and hyperbolic maximum principles follow in
`HyperbolicMaxPrinciples.lean`.

## Main declarations

- Beltrami–Klein model correspondence: `kleinMap`, `kleinInv`, `poincareToKleinHomeomorph`,
  `poincareToKlein_image_poincareGeodesicSegment`,
  `IsHyperbolicGeodesicEmbedding.klein_isGeodesicEmbedding`,
  `IsGeodesicEmbedding.kleinInv_isHyperbolicGeodesicEmbedding`.
- Euclidean–hyperbolic discrete conformality (Lemma `\label{Ehconf}` and Remark 2.3):
  `euclidean_iff_hyperbolic_discretelyConformal_vertices`,
  `euclidean_iff_hyperbolic_discretelyConformal` (all in namespace `Papers.«arxiv-2208.04304»`).

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 2, Lemma 2.2 (`\label{Ehconf}`, lines 190–192) and Remark 2.3 (lines 193–195):
  `euclidean_iff_hyperbolic_discretelyConformal_vertices`,
  `euclidean_iff_hyperbolic_discretelyConformal`.
-/

@[expose] public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti TauCeti.Green
open scoped ComplexConjugate Real

/-! ### 1. Beltrami–Klein ↔ Poincaré Disc Geodesic Correspondence -/

section KleinModel

/-- The Beltrami–Klein radial projection `z ↦ (2 / (1 + ‖z‖²)) • z` from the Poincaré open unit
disc to the Klein open unit disc. -/
noncomputable def kleinMap (z : Complex.UnitDisc) : Complex.UnitDisc :=
  Complex.UnitDisc.mk ((2 / (1 + ‖(z : ℂ)‖ ^ 2)) • (z : ℂ)) (by
    have hz : ‖(z : ℂ)‖ < 1 := z.norm_lt_one
    have hnn : 0 ≤ ‖(z : ℂ)‖ := norm_nonneg _
    have hden : 0 < 1 + ‖(z : ℂ)‖ ^ 2 := by positivity
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_one hden]
    nlinarith)

lemma kleinMap_def (z : Complex.UnitDisc) :
    (kleinMap z : ℂ) = (2 / (1 + ‖(z : ℂ)‖ ^ 2)) • (z : ℂ) := rfl

@[simp, grind =] lemma coe_kleinMap (z : Complex.UnitDisc) :
    (kleinMap z : ℂ) = (2 / (1 + ‖(z : ℂ)‖ ^ 2)) • (z : ℂ) := rfl

/-- The inverse map `y ↦ (1 / (1 + √(1 - ‖y‖²))) • y` from the Klein open unit disc to the
Poincaré open unit disc. -/
noncomputable def kleinInv (y : Complex.UnitDisc) : Complex.UnitDisc :=
  Complex.UnitDisc.mk ((1 / (1 + Real.sqrt (1 - ‖(y : ℂ)‖ ^ 2))) • (y : ℂ)) (by
    have hy : ‖(y : ℂ)‖ < 1 := y.norm_lt_one
    have hsq : 0 < 1 - ‖(y : ℂ)‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hy
    have hden : 0 < 1 + Real.sqrt (1 - ‖(y : ℂ)‖ ^ 2) := by positivity
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div, div_lt_one hden]
    linarith [Real.sqrt_pos.mpr hsq])

lemma kleinInv_def (y : Complex.UnitDisc) :
    (kleinInv y : ℂ) = (1 / (1 + Real.sqrt (1 - ‖(y : ℂ)‖ ^ 2))) • (y : ℂ) := rfl

@[simp, grind =] lemma coe_kleinInv (y : Complex.UnitDisc) :
    (kleinInv y : ℂ) = (1 / (1 + Real.sqrt (1 - ‖(y : ℂ)‖ ^ 2))) • (y : ℂ) := rfl

@[simp] lemma kleinMap_zero : kleinMap 0 = 0 :=
  Complex.UnitDisc.coe_injective (by simp)

@[simp] lemma kleinInv_zero : kleinInv 0 = 0 :=
  Complex.UnitDisc.coe_injective (by simp)

lemma kleinInv_kleinMap (z : Complex.UnitDisc) : kleinInv (kleinMap z) = z := by
  apply Complex.UnitDisc.coe_injective
  have hz : ‖(z : ℂ)‖ < 1 := z.norm_lt_one
  have h1 : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hz
  have hden : 0 < 1 + ‖(z : ℂ)‖ ^ 2 := by positivity
  have hnorm : ‖(kleinMap z : ℂ)‖ = 2 * ‖(z : ℂ)‖ / (1 + ‖(z : ℂ)‖ ^ 2) := by
    rw [coe_kleinMap, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
  have hsub : 1 - ‖(kleinMap z : ℂ)‖ ^ 2 = ((1 - ‖(z : ℂ)‖ ^ 2) / (1 + ‖(z : ℂ)‖ ^ 2)) ^ 2 := by
    rw [hnorm]; field_simp; ring
  have hsqrt : Real.sqrt (1 - ‖(kleinMap z : ℂ)‖ ^ 2) =
      (1 - ‖(z : ℂ)‖ ^ 2) / (1 + ‖(z : ℂ)‖ ^ 2) := by
    rw [hsub, Real.sqrt_sq (by positivity)]
  have hsum : 1 + Real.sqrt (1 - ‖(kleinMap z : ℂ)‖ ^ 2) = 2 / (1 + ‖(z : ℂ)‖ ^ 2) := by
    rw [hsqrt]; field_simp; ring
  rw [coe_kleinInv, hsum, coe_kleinMap, smul_smul, one_div, inv_mul_cancel₀ (by positivity),
    one_smul]

lemma kleinMap_kleinInv (y : Complex.UnitDisc) : kleinMap (kleinInv y) = y := by
  apply Complex.UnitDisc.coe_injective
  have hy : ‖(y : ℂ)‖ < 1 := y.norm_lt_one
  have h1 : 0 < 1 - ‖(y : ℂ)‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hy
  set s := Real.sqrt (1 - ‖(y : ℂ)‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1
  have hs_sq : s ^ 2 = 1 - ‖(y : ℂ)‖ ^ 2 := Real.sq_sqrt h1.le
  have hnorm : ‖(kleinInv y : ℂ)‖ = ‖(y : ℂ)‖ / (1 + s) := by
    rw [coe_kleinInv, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
  have hsum : 1 + ‖(kleinInv y : ℂ)‖ ^ 2 = 2 / (1 + s) := by
    rw [hnorm]
    have h1s : 1 + s ≠ 0 := by positivity
    field_simp
    nlinarith [hs_sq]
  rw [coe_kleinMap, hsum, coe_kleinInv, smul_smul]
  have h1s : 1 + s ≠ 0 := by positivity
  have hfac : 2 / (2 / (1 + s)) * (1 / (1 + s)) = 1 := by field_simp
  rw [hfac, one_smul]

/-- Homeomorphism between `TauCeti.PoincareDisc` and the Klein unit disc `Complex.UnitDisc`. -/
noncomputable def poincareToKleinHomeomorph : PoincareDisc ≃ₜ Complex.UnitDisc :=
  PoincareDisc.toUnitDiscHomeomorph.trans
    { toFun := kleinMap
      invFun := kleinInv
      left_inv := kleinInv_kleinMap
      right_inv := kleinMap_kleinInv
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hc : Continuous (fun z : Complex.UnitDisc ↦ (z : ℂ)) := continuous_subtype_val
        have hden : Continuous (fun z : Complex.UnitDisc ↦ (1 : ℝ) + ‖(z : ℂ)‖ ^ 2) := by
          fun_prop
        have hdiv : Continuous (fun z : Complex.UnitDisc ↦ (2 : ℝ) / (1 + ‖(z : ℂ)‖ ^ 2)) :=
          continuous_const.div hden fun z ↦ by positivity
        exact hdiv.smul hc
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hc : Continuous (fun y : Complex.UnitDisc ↦ (y : ℂ)) := continuous_subtype_val
        have hden : Continuous
            (fun y : Complex.UnitDisc ↦ (1 : ℝ) + Real.sqrt (1 - ‖(y : ℂ)‖ ^ 2)) := by
          fun_prop
        have hdiv : Continuous
            (fun y : Complex.UnitDisc ↦ (1 : ℝ) / (1 + Real.sqrt (1 - ‖(y : ℂ)‖ ^ 2))) :=
          continuous_const.div hden fun y ↦ by positivity
        exact hdiv.smul hc }

lemma poincareToKleinHomeomorph_apply (z : PoincareDisc) :
    poincareToKleinHomeomorph z = kleinMap (PoincareDisc.toUnitDisc z) := by
  simp [poincareToKleinHomeomorph]

lemma poincareToKleinHomeomorph_symm_apply (y : Complex.UnitDisc) :
    poincareToKleinHomeomorph.symm y = Complex.UnitDisc.toPoincare (kleinInv y) := by
  simp [poincareToKleinHomeomorph]

private lemma kleinMap_unitDiscMoebius_neg (p z : Complex.UnitDisc) :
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
    _ = (((1 + ‖zz‖ ^ 2 : ℝ) : ℂ) * (2 * pz + y + pz ^ 2 * starRingEnd ℂ y)) /
          (((1 + ‖zz‖ ^ 2 : ℝ) : ℂ) *
            ((1 + ‖pz‖ ^ 2 + 2 * (starRingEnd ℂ pz * y).re : ℝ) : ℂ)) := by
        rw [hnum]
    _ = (2 * pz + y + pz ^ 2 * starRingEnd ℂ y) /
          ((1 + ‖pz‖ ^ 2 + 2 * (starRingEnd ℂ pz * y).re : ℝ) : ℂ) :=
        mul_div_mul_left _ _ h1zC

private lemma kleinMap_image_segment_zero (q : Complex.UnitDisc) :
    (fun w : Complex.UnitDisc ↦ (kleinMap w : ℂ)) ''
        {w : Complex.UnitDisc | (w : ℂ) ∈ segment ℝ (0 : ℂ) (q : ℂ)} =
      segment ℝ (0 : ℂ) (kleinMap q : ℂ) := by
  ext c
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [segment_eq_image] at hw ⊢
    obtain ⟨t, ⟨ht0, ht1⟩, htw⟩ := hw
    have hw_eq : (w : ℂ) = t • (q : ℂ) := by simpa using htw.symm
    let s : ℝ := t * (1 + ‖(q : ℂ)‖ ^ 2) / (1 + t ^ 2 * ‖(q : ℂ)‖ ^ 2)
    have hden : 0 < 1 + t ^ 2 * ‖(q : ℂ)‖ ^ 2 := by positivity
    have hs0 : 0 ≤ s := div_nonneg (by positivity) hden.le
    have hs1 : s ≤ 1 := by
      rw [div_le_one hden]
      have hq1 : ‖(q : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [q.norm_lt_one, norm_nonneg (q : ℂ)]
      have hdiff : (1 - t) * (1 - t * ‖(q : ℂ)‖ ^ 2) ≥ 0 :=
        mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (by nlinarith))
      linarith
    refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
    simp only [smul_zero, zero_add, coe_kleinMap, hw_eq, norm_smul, Real.norm_of_nonneg ht0,
      smul_smul]
    congr 1
    dsimp only [s]
    have h1q : 1 + ‖(q : ℂ)‖ ^ 2 ≠ 0 := by positivity
    field_simp [hden.ne', h1q]
  · intro hc
    rw [segment_eq_image] at hc
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hc
    simp only [smul_zero, zero_add]
    have hnorm_sy : ‖s • (kleinMap q : ℂ)‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hs0]
      nlinarith [(kleinMap q).norm_lt_one, norm_nonneg (kleinMap q : ℂ)]
    let y : Complex.UnitDisc := Complex.UnitDisc.mk (s • (kleinMap q : ℂ)) hnorm_sy
    refine ⟨kleinInv y, ?_, ?_⟩
    · rw [segment_eq_image]
      let r : ℝ := s * (2 / (1 + ‖(q : ℂ)‖ ^ 2)) / (1 + Real.sqrt (1 - ‖(y : ℂ)‖ ^ 2))
      have h1y : 0 < 1 - ‖(y : ℂ)‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one y.norm_lt_one
      have hden : 0 < 1 + Real.sqrt (1 - ‖(y : ℂ)‖ ^ 2) := by positivity
      have h1q : 0 < 1 + ‖(q : ℂ)‖ ^ 2 := by positivity
      have hnorm_y_le : ‖(y : ℂ)‖ ≤ ‖(kleinMap q : ℂ)‖ := by
        change ‖s • (kleinMap q : ℂ)‖ ≤ ‖(kleinMap q : ℂ)‖
        rw [norm_smul, Real.norm_of_nonneg hs0]
        nlinarith [norm_nonneg (kleinMap q : ℂ)]
      have hsqrt_ge : (1 - ‖(q : ℂ)‖ ^ 2) / (1 + ‖(q : ℂ)‖ ^ 2) ≤
          Real.sqrt (1 - ‖(y : ℂ)‖ ^ 2) := by
        have hsq_q : 1 - ‖(kleinMap q : ℂ)‖ ^ 2 =
            ((1 - ‖(q : ℂ)‖ ^ 2) / (1 + ‖(q : ℂ)‖ ^ 2)) ^ 2 := by
          rw [coe_kleinMap, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
          field_simp; ring
        have h1q_sub : 0 ≤ (1 - ‖(q : ℂ)‖ ^ 2) / (1 + ‖(q : ℂ)‖ ^ 2) :=
          div_nonneg (one_sub_sq_norm_pos_of_norm_lt_one q.norm_lt_one).le h1q.le
        rw [← Real.sqrt_sq h1q_sub, ← hsq_q]
        exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (y : ℂ)])
      have hden_ge : 2 / (1 + ‖(q : ℂ)‖ ^ 2) ≤ 1 + Real.sqrt (1 - ‖(y : ℂ)‖ ^ 2) := by
        have hcalc : 1 + (1 - ‖(q : ℂ)‖ ^ 2) / (1 + ‖(q : ℂ)‖ ^ 2) = 2 / (1 + ‖(q : ℂ)‖ ^ 2) := by
          field_simp; ring
        linarith
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r ≤ 1 := by
        rw [div_le_one hden]
        calc s * (2 / (1 + ‖(q : ℂ)‖ ^ 2)) ≤ 1 * (2 / (1 + ‖(q : ℂ)‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right hs1 (by positivity)
          _ = 2 / (1 + ‖(q : ℂ)‖ ^ 2) := one_mul _
          _ ≤ 1 + Real.sqrt (1 - ‖(y : ℂ)‖ ^ 2) := hden_ge
      refine ⟨r, ⟨hr0, hr1⟩, ?_⟩
      simp only [smul_zero, zero_add, coe_kleinInv]
      change r • (q : ℂ) = (1 / (1 + Real.sqrt (1 - ‖(y : ℂ)‖ ^ 2))) • (s • (kleinMap q : ℂ))
      rw [coe_kleinMap, smul_smul, smul_smul]
      congr 1
      dsimp only [r]; ring
    · change (kleinMap (kleinInv y) : ℂ) = s • (kleinMap q : ℂ)
      rw [kleinMap_kleinInv]; rfl

/-- The Beltrami–Klein homeomorphism `poincareToKleinHomeomorph` maps every hyperbolic geodesic
segment in `TauCeti.PoincareDisc` onto the corresponding Euclidean segment in `ℂ`. -/
theorem poincareToKlein_image_poincareGeodesicSegment (z w : PoincareDisc) :
    (fun p : PoincareDisc ↦ (poincareToKleinHomeomorph p : ℂ)) '' poincareGeodesicSegment z w =
      segment ℝ (poincareToKleinHomeomorph z : ℂ) (poincareToKleinHomeomorph w : ℂ) := by
  let p : Complex.UnitDisc := PoincareDisc.toUnitDisc z
  let e : PoincareDisc ≃ᵢ PoincareDisc := (PoincareDisc.unitDiscMoebiusIsometryEquiv p).symm
  let q : PoincareDisc := (PoincareDisc.unitDiscMoebiusIsometryEquiv p) w
  have he0 : e (Complex.UnitDisc.toPoincare 0) = z := by
    change (PoincareDisc.unitDiscMoebiusIsometryEquiv p).symm (Complex.UnitDisc.toPoincare 0) = z
    rw [IsometryEquiv.symm_apply_eq]
    simp [p]
  have heq : e q = w := IsometryEquiv.symm_apply_apply _ w
  have hseg : poincareGeodesicSegment z w =
      e '' poincareGeodesicSegment (Complex.UnitDisc.toPoincare 0) q := by
    rw [image_poincareGeodesicSegment_isometryEquiv, he0, heq]
  rw [hseg, ← Set.image_comp]
  let D : ℂ → ℝ := fun y ↦ 1 + ‖(p : ℂ)‖ ^ 2 + 2 * (starRingEnd ℂ (p : ℂ) * y).re
  let L : ℂ → ℂ := fun y ↦ 2 * (p : ℂ) + y + (p : ℂ) ^ 2 * starRingEnd ℂ y
  let T_proj : ℂ → ℂ := fun y ↦ L y / (D y : ℂ)
  have hD_pos : ∀ y : ℂ, ‖y‖ < 1 → 0 < D y := fun y hy ↦ by
    have hre : |(starRingEnd ℂ (p : ℂ) * y).re| ≤ ‖(p : ℂ)‖ * ‖y‖ := by
      calc |(starRingEnd ℂ (p : ℂ) * y).re| ≤ ‖starRingEnd ℂ (p : ℂ) * y‖ :=
            Complex.abs_re_le_norm _
        _ = ‖(p : ℂ)‖ * ‖y‖ := by rw [norm_mul, Complex.norm_conj]
    nlinarith [(abs_le.mp hre).1, p.norm_lt_one, norm_nonneg (p : ℂ), norm_nonneg y]
  have hT_comp : ∀ u : PoincareDisc,
      (poincareToKleinHomeomorph (e u) : ℂ) = T_proj (poincareToKleinHomeomorph u : ℂ) := fun u ↦ by
    simp only [poincareToKleinHomeomorph_apply, e, PoincareDisc.unitDiscMoebiusIsometryEquiv_symm,
      PoincareDisc.unitDiscMoebiusIsometryEquiv_apply, PoincareDisc.toUnitDisc_toPoincare]
    exact kleinMap_unitDiscMoebius_neg p (PoincareDisc.toUnitDisc u)
  have himg_zero : (fun u : PoincareDisc ↦ (poincareToKleinHomeomorph u : ℂ)) ''
      poincareGeodesicSegment (Complex.UnitDisc.toPoincare 0) q =
      segment ℝ (0 : ℂ) (poincareToKleinHomeomorph q : ℂ) := by
    rw [poincareToKleinHomeomorph_apply q,
      ← kleinMap_image_segment_zero (PoincareDisc.toUnitDisc q)]
    ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq, poincareToKleinHomeomorph_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hmem : (PoincareDisc.toUnitDisc u : ℂ) ∈
          segment ℝ (0 : ℂ) (PoincareDisc.toUnitDisc q : ℂ) := by
        rw [← toUnitDisc_image_poincareGeodesicSegment_zero q]
        exact ⟨u, hu, rfl⟩
      exact ⟨PoincareDisc.toUnitDisc u, hmem, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rw [← toUnitDisc_image_poincareGeodesicSegment_zero q] at hu
      obtain ⟨v, hv, hvu⟩ := hu
      have huv : PoincareDisc.toUnitDisc v = u := Complex.UnitDisc.coe_injective hvu
      exact ⟨v, hv, by rw [huv]⟩
  have hcomp_eq : ((fun p : PoincareDisc ↦ (poincareToKleinHomeomorph p : ℂ)) ∘ e) ''
      poincareGeodesicSegment (Complex.UnitDisc.toPoincare 0) q =
      T_proj '' segment ℝ (0 : ℂ) (poincareToKleinHomeomorph q : ℂ) := by
    rw [← himg_zero, ← Set.image_comp]
    exact Set.image_congr fun u _ ↦ hT_comp u
  rw [hcomp_eq]
  set y₁ : ℂ := (poincareToKleinHomeomorph q : ℂ)
  have hT0 : T_proj 0 = (poincareToKleinHomeomorph z : ℂ) := by
    have h0 : (poincareToKleinHomeomorph (Complex.UnitDisc.toPoincare 0) : ℂ) = 0 := by
      simp [poincareToKleinHomeomorph_apply]
    rw [← h0, ← hT_comp, he0]
  have hT1 : T_proj y₁ = (poincareToKleinHomeomorph w : ℂ) := by
    rw [← hT_comp q, heq]
  have hD0_pos : 0 < D 0 := hD_pos 0 (by simp)
  have hD1_pos : 0 < D y₁ := hD_pos y₁ (poincareToKleinHomeomorph q).norm_lt_one
  have hD_aff (t : ℝ) : D (t • y₁) = (1 - t) * D 0 + t * D y₁ := by
    have hre : (starRingEnd ℂ (p : ℂ) * (t • y₁)).re = t * (starRingEnd ℂ (p : ℂ) * y₁).re := by
      rw [Complex.real_smul, ← mul_assoc, mul_comm (starRingEnd ℂ (p : ℂ)), mul_assoc,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [D, mul_zero, Complex.zero_re, add_zero, hre]
    ring
  have hL_aff (t : ℝ) : L (t • y₁) = ((1 - t : ℝ) : ℂ) * L 0 + (t : ℂ) * L y₁ := by
    simp only [L, add_zero, map_zero, mul_zero, Complex.real_smul, map_mul, Complex.conj_ofReal]
    push_cast; ring
  have hT_aff (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      T_proj (t • y₁) =
        ((1 - t) * D 0 / ((1 - t) * D 0 + t * D y₁)) • T_proj 0 +
          (t * D y₁ / ((1 - t) * D 0 + t * D y₁)) • T_proj y₁ := by
    have hden : 0 < (1 - t) * D 0 + t * D y₁ := by
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simpa using hD0_pos
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) hD0_pos.le)
          (mul_pos ht_pos hD1_pos)
    have hdenC : (((1 - t) * D 0 + t * D y₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
    have hD0C : (D 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD0_pos.ne'
    have hD1C : (D y₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD1_pos.ne'
    have hD_eq := hD_aff t
    have hL_eq := hL_aff t
    change L (t • y₁) / (D (t • y₁) : ℂ) =
      (((1 - t) * D 0 / ((1 - t) * D 0 + t * D y₁) : ℝ) : ℂ) * (L 0 / (D 0 : ℂ)) +
        ((t * D y₁ / ((1 - t) * D 0 + t * D y₁) : ℝ) : ℂ) * (L y₁ / (D y₁ : ℂ))
    rw [hD_eq, hL_eq]
    push_cast
    field_simp [hdenC, hD0C, hD1C]
  ext c
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [segment_eq_image] at hy
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hy
    simp only [smul_zero, zero_add]
    rw [hT_aff t ht0 ht1, hT0, hT1]
    have hden : 0 < (1 - t) * D 0 + t * D y₁ := by
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simpa using hD0_pos
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) hD0_pos.le)
          (mul_pos ht_pos hD1_pos)
    refine ⟨(1 - t) * D 0 / ((1 - t) * D 0 + t * D y₁),
      t * D y₁ / ((1 - t) * D 0 + t * D y₁),
      div_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hD0_pos.le) hden.le,
      div_nonneg (mul_nonneg ht0 hD1_pos.le) hden.le, ?_, rfl⟩
    rw [← add_div, div_self hden.ne']
  · intro hc
    rw [segment_eq_image] at hc
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hc
    have hden_s : 0 < (1 - s) * D y₁ + s * D 0 := by
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simpa using hD1_pos
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs1) hD1_pos.le)
          (mul_pos hs_pos hD0_pos)
    let t : ℝ := s * D 0 / ((1 - s) * D y₁ + s * D 0)
    have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hs0 hD0_pos.le) hden_s.le
    have ht1 : t ≤ 1 := (div_le_one hden_s).mpr
      (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hs1) hD1_pos.le))
    refine ⟨t • y₁, ?_, ?_⟩
    · rw [segment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, by simp⟩
    · rw [hT_aff t ht0 ht1, hT0, hT1]
      have hden_t : (1 - t) * D 0 + t * D y₁ = D 0 * D y₁ / ((1 - s) * D y₁ + s * D 0) := by
        dsimp only [t]; field_simp [hden_s.ne']; ring
      have hc1 : (1 - t) * D 0 / ((1 - t) * D 0 + t * D y₁) = 1 - s := by
        rw [hden_t]; dsimp only [t]; field_simp [hden_s.ne', hD0_pos.ne', hD1_pos.ne']; ring
      have hc2 : t * D y₁ / ((1 - t) * D 0 + t * D y₁) = s := by
        rw [hden_t]; dsimp only [t]; field_simp [hden_s.ne', hD0_pos.ne', hD1_pos.ne']
      rw [hc1, hc2]

/-- Composing a hyperbolic geodesic embedding `φ_h : T.Realization → TauCeti.PoincareDisc` with
the Beltrami–Klein projection produces a Euclidean geodesic embedding into `ℂ` (inside the open
unit disc). -/
theorem IsHyperbolicGeodesicEmbedding.klein_isGeodesicEmbedding {V : Type*}
    {T : AbstractSimplicialComplex V} {φ_h : T.Realization → PoincareDisc}
    (hφ : IsHyperbolicGeodesicEmbedding T φ_h) :
    IsGeodesicEmbedding T (fun x ↦ (poincareToKleinHomeomorph (φ_h x) : ℂ)) := by
  have hemb : Topology.IsEmbedding (fun p : PoincareDisc ↦ (poincareToKleinHomeomorph p : ℂ)) :=
    Topology.IsEmbedding.subtypeVal.comp poincareToKleinHomeomorph.isEmbedding
  refine ⟨hemb.comp hφ.isEmbedding, fun i j σ hij hσ hσ_eq ↦ ?_⟩
  change ((fun p : PoincareDisc ↦ (poincareToKleinHomeomorph p : ℂ)) ∘ φ_h) ''
      closedSimplex T σ =
    segment ℝ (poincareToKleinHomeomorph (φ_h (T.vertex i)) : ℂ)
      (poincareToKleinHomeomorph (φ_h (T.vertex j)) : ℂ)
  rw [Set.image_comp (fun p : PoincareDisc ↦ (poincareToKleinHomeomorph p : ℂ)) φ_h,
    hφ.image_closedSimplex_edge hij hσ hσ_eq, poincareToKlein_image_poincareGeodesicSegment]

/-- Pulling a Euclidean geodesic embedding `ψ : T.Realization → ℂ` taking values in the open unit
disc back along `poincareToKleinHomeomorph.symm` yields a hyperbolic geodesic embedding into
`TauCeti.PoincareDisc`. -/
theorem IsGeodesicEmbedding.kleinInv_isHyperbolicGeodesicEmbedding {V : Type*}
    {T : AbstractSimplicialComplex V} {ψ : T.Realization → ℂ} (hψ : IsGeodesicEmbedding T ψ)
    (hball : ∀ x : T.Realization, ‖ψ x‖ < 1) :
    IsHyperbolicGeodesicEmbedding T
      (fun x ↦ poincareToKleinHomeomorph.symm (Complex.UnitDisc.mk (ψ x) (hball x))) := by
  let g : T.Realization → Complex.UnitDisc := fun x ↦ Complex.UnitDisc.mk (ψ x) (hball x)
  have hg_emb : Topology.IsEmbedding g := by
    have hcomp : Topology.IsEmbedding (Subtype.val ∘ g) := hψ.isEmbedding
    exact Topology.IsEmbedding.of_comp (hψ.continuous.subtype_mk _) continuous_subtype_val hcomp
  refine ⟨poincareToKleinHomeomorph.symm.isEmbedding.comp hg_emb, fun i j σ hij hσ hσ_eq ↦ ?_⟩
  let φ_h : T.Realization → PoincareDisc := fun x ↦ poincareToKleinHomeomorph.symm (g x)
  have hK_eq : (fun p : PoincareDisc ↦ (poincareToKleinHomeomorph p : ℂ)) ∘ φ_h = ψ := by
    ext x; simp [φ_h, g]
  have hK_inj : Function.Injective (fun p : PoincareDisc ↦ (poincareToKleinHomeomorph p : ℂ)) :=
    Complex.UnitDisc.coe_injective.comp poincareToKleinHomeomorph.injective
  apply hK_inj.image_injective
  rw [← Set.image_comp, hK_eq, hψ.image_closedSimplex_edge hij hσ hσ_eq,
    poincareToKlein_image_poincareGeodesicSegment]
  simp

end KleinModel

/-! ### 2. Euclidean–Hyperbolic Discrete Conformality (Lemma `\label{Ehconf}`) -/

section EuclideanHyperbolicConformality

variable {V : Type*}

/-- Vertex-level equivalence between Euclidean and hyperbolic discrete conformality in the open
unit disc (Remark 2.3): for any two maps `z, z' : V → ℂ` into the open unit disc and any
`u : V → ℝ`, setting `u_h v := u v + log ((1 - ‖z v‖²) / (1 - ‖z' v‖²))`, the Euclidean scaling
relation on $1$-skeleton edges holds if and only if the hyperbolic scaling relation holds for
`poincareDist`. -/
theorem euclidean_iff_hyperbolic_discretelyConformal_vertices
    {T : AbstractSimplicialComplex V} {z z' : V → ℂ}
    (hz : ∀ v : V, ‖z v‖ < 1) (hz' : ∀ v : V, ‖z' v‖ < 1) (u : V → ℝ) :
    let u_h : V → ℝ := fun v ↦ u v + Real.log ((1 - ‖z v‖ ^ 2) / (1 - ‖z' v‖ ^ 2))
    (∀ a b : V, T.oneSkeleton.Adj a b →
        ‖z' a - z' b‖ = conformalScale u (fun p q ↦ ‖z p - z q‖) a b) ↔
      (∀ a b : V, T.oneSkeleton.Adj a b →
        poincareDist (z' a) (z' b) =
          hyperbolicConformalScale u_h (fun p q ↦ poincareDist (z p) (z q)) a b) := by
  intro u_h
  have hfactor (a b : V) :
      Real.exp ((u_h a + u_h b) / 2) =
        Real.exp ((u a + u b) / 2) *
          (Real.sqrt ((1 - ‖z a‖ ^ 2) * (1 - ‖z b‖ ^ 2)) /
            Real.sqrt ((1 - ‖z' a‖ ^ 2) * (1 - ‖z' b‖ ^ 2))) := by
    have ha : 0 < 1 - ‖z a‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one (hz a)
    have hb : 0 < 1 - ‖z b‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one (hz b)
    have ha' : 0 < 1 - ‖z' a‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one (hz' a)
    have hb' : 0 < 1 - ‖z' b‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one (hz' b)
    have hsplit : (u_h a + u_h b) / 2 =
        (u a + u b) / 2 +
          (Real.log ((1 - ‖z a‖ ^ 2) / (1 - ‖z' a‖ ^ 2)) +
            Real.log ((1 - ‖z b‖ ^ 2) / (1 - ‖z' b‖ ^ 2))) / 2 := by
      dsimp only [u_h]; ring
    rw [hsplit, Real.exp_add]
    congr 1
    rw [← Real.log_mul (by positivity) (by positivity),
      show ((1 - ‖z a‖ ^ 2) / (1 - ‖z' a‖ ^ 2)) * ((1 - ‖z b‖ ^ 2) / (1 - ‖z' b‖ ^ 2)) =
          ((1 - ‖z a‖ ^ 2) * (1 - ‖z b‖ ^ 2)) / ((1 - ‖z' a‖ ^ 2) * (1 - ‖z' b‖ ^ 2)) by
        field_simp [ha'.ne', hb'.ne'],
      show Real.log (((1 - ‖z a‖ ^ 2) * (1 - ‖z b‖ ^ 2)) /
            ((1 - ‖z' a‖ ^ 2) * (1 - ‖z' b‖ ^ 2))) / 2 =
          Real.log (Real.sqrt (((1 - ‖z a‖ ^ 2) * (1 - ‖z b‖ ^ 2)) /
            ((1 - ‖z' a‖ ^ 2) * (1 - ‖z' b‖ ^ 2)))) by
        rw [Real.log_sqrt (by positivity)],
      Real.exp_log (Real.sqrt_pos.mpr (by positivity)),
      Real.sqrt_div (by positivity)]
  have hedge (a b : V) :
      ‖z' a - z' b‖ = conformalScale u (fun p q ↦ ‖z p - z q‖) a b ↔
        poincareDist (z' a) (z' b) =
          hyperbolicConformalScale u_h (fun p q ↦ poincareDist (z p) (z q)) a b := by
    rw [eq_hyperbolicConformalScale_iff (u := u_h) (l := fun p q ↦ poincareDist (z p) (z q))
        (l' := fun p q ↦ poincareDist (z' p) (z' q)) (i := a) (j := b),
      conformalScale_apply, sinh_half_poincareDist_eq (hz' a) (hz' b),
      sinh_half_poincareDist_eq (hz a) (hz b), hfactor a b]
    have hs : 0 < Real.sqrt ((1 - ‖z a‖ ^ 2) * (1 - ‖z b‖ ^ 2)) :=
      Real.sqrt_pos.mpr (mul_pos (one_sub_sq_norm_pos_of_norm_lt_one (hz a))
        (one_sub_sq_norm_pos_of_norm_lt_one (hz b)))
    have hs' : 0 < Real.sqrt ((1 - ‖z' a‖ ^ 2) * (1 - ‖z' b‖ ^ 2)) :=
      Real.sqrt_pos.mpr (mul_pos (one_sub_sq_norm_pos_of_norm_lt_one (hz' a))
        (one_sub_sq_norm_pos_of_norm_lt_one (hz' b)))
    have hrhs : Real.exp ((u a + u b) / 2) * (Real.sqrt ((1 - ‖z a‖ ^ 2) * (1 - ‖z b‖ ^ 2)) /
          Real.sqrt ((1 - ‖z' a‖ ^ 2) * (1 - ‖z' b‖ ^ 2))) *
        (‖z a - z b‖ / Real.sqrt ((1 - ‖z a‖ ^ 2) * (1 - ‖z b‖ ^ 2))) =
        (Real.exp ((u a + u b) / 2) * ‖z a - z b‖) /
          Real.sqrt ((1 - ‖z' a‖ ^ 2) * (1 - ‖z' b‖ ^ 2)) := by
      field_simp [hs.ne', hs'.ne']
    rw [hrhs, eq_div_iff hs'.ne']
    constructor
    · intro h
      have h1 : ‖z' a - z' b‖ / Real.sqrt ((1 - ‖z' a‖ ^ 2) * (1 - ‖z' b‖ ^ 2)) =
          Real.exp ((u a + u b) / 2) * ‖z a - z b‖ /
            Real.sqrt ((1 - ‖z' a‖ ^ 2) * (1 - ‖z' b‖ ^ 2)) := by rw [h]
      exact (eq_div_iff hs'.ne').mp h1
    · intro h
      exact (div_left_inj₀ hs'.ne').mp ((eq_div_iff hs'.ne').mpr h)
  exact ⟨fun h a b hab ↦ (hedge a b).mp (h a b hab),
    fun h a b hab ↦ (hedge a b).mpr (h a b hab)⟩

/-- Lemma `\label{Ehconf}`: for Euclidean geodesic embeddings `φ, φ' : T.Realization → ℂ` into
the open unit disc inducing hyperbolic geodesic embeddings
`φ_h, φ_h' : T.Realization → PoincareDisc`, Euclidean discrete conformality with factor `u` is
equivalent to hyperbolic discrete conformality with factor
`u_h v = u v + log ((1 - ‖φ (T.vertex v)‖²) / (1 - ‖φ' (T.vertex v)‖²))`. -/
theorem euclidean_iff_hyperbolic_discretelyConformal
    {T : AbstractSimplicialComplex V} {φ φ' : T.Realization → ℂ}
    {φ_h φ_h' : T.Realization → PoincareDisc}
    (hφ : InducesHyperbolicEmbedding T φ φ_h) (hφ' : InducesHyperbolicEmbedding T φ' φ_h')
    (u : V → ℝ) :
    let u_h : V → ℝ := fun v ↦
      u v + Real.log ((1 - ‖φ (T.vertex v)‖ ^ 2) / (1 - ‖φ' (T.vertex v)‖ ^ 2))
    (∀ a b : V, T.oneSkeleton.Adj a b →
        inducedMetric T φ' a b = conformalScale u (inducedMetric T φ) a b) ↔
      (∀ a b : V, T.oneSkeleton.Adj a b →
        inducedHyperbolicMetric T φ_h' a b =
          hyperbolicConformalScale u_h (inducedHyperbolicMetric T φ_h) a b) := by
  have hz : ∀ v : V, ‖φ (T.vertex v)‖ < 1 := fun v ↦ by
    rw [← hφ.vertex_eq v]; exact (PoincareDisc.toUnitDisc _).norm_lt_one
  have hz' : ∀ v : V, ‖φ' (T.vertex v)‖ < 1 := fun v ↦ by
    rw [← hφ'.vertex_eq v]; exact (PoincareDisc.toUnitDisc _).norm_lt_one
  have heq := euclidean_iff_hyperbolic_discretelyConformal_vertices (T := T) hz hz' u
  have hmet : inducedMetric T φ = fun p q ↦ ‖φ (T.vertex p) - φ (T.vertex q)‖ := rfl
  have hmet' : inducedMetric T φ' = fun p q ↦ ‖φ' (T.vertex p) - φ' (T.vertex q)‖ := rfl
  have hhmet : inducedHyperbolicMetric T φ_h =
      fun p q ↦ poincareDist (φ (T.vertex p)) (φ (T.vertex q)) := by
    ext p q; rw [inducedHyperbolicMetric_apply, hφ.vertex_eq p, hφ.vertex_eq q]
  have hhmet' : inducedHyperbolicMetric T φ_h' =
      fun p q ↦ poincareDist (φ' (T.vertex p)) (φ' (T.vertex q)) := by
    ext p q; rw [inducedHyperbolicMetric_apply, hφ'.vertex_eq p, hφ'.vertex_eq q]
  simpa only [hmet, hmet', hhmet, hhmet'] using heq

end EuclideanHyperbolicConformality

end Papers.arxiv_2208_04304
