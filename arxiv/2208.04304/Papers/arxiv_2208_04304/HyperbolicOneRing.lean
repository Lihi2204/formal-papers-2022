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

public import Papers.arxiv_2208_04304.HyperbolicBase

/-!
# Hyperbolic Delaunay Equivalences and $1$-Ring Subcomplexes

This module continues the hyperbolic discrete conformality infrastructure from `HyperbolicBase.lean`
for Song Dai, *A Remark on the Rigidity of Delaunay Triangulated Plane*
(`Delaunay.tex`, `arXiv:2208.04304v1`), proving the Euclidean
circumdisk and local orientation-preserving equivalences for `IsHyperbolicDelaunay`, defining
`InducesHyperbolicEmbedding`, and developing the $1$-ring subcomplex `oneRingComplex` and its
realization embedding `oneRingInclusion`.

## Main declarations

- `Papers.«arxiv-2208.04304».IsHyperbolicDelaunay.iff_circumdisk_of_eq_zero`: equivalence between
  `IsHyperbolicDelaunay` and the Euclidean empty-circumdisk condition when `φ_h (T.vertex i) = 0`.
- `Papers.«arxiv-2208.04304».isDelaunay_iff_isHyperbolicDelaunay_local`: local equivalence between
  Euclidean and Möbius-centered Delaunay inequalities under preserved triangle orientations.
- `Papers.«arxiv-2208.04304».InducesHyperbolicEmbedding`: vertex-compatible hyperbolic geodesic
  embeddings induced by Euclidean maps.
- `Papers.«arxiv-2208.04304».oneRingComplex`, `Papers.«arxiv-2208.04304».oneRingInclusion`,
  `Papers.«arxiv-2208.04304».oneRingComplex_eq_restrict_of_no_chord`,
  `Papers.«arxiv-2208.04304».isTriangle_oneRingComplex_iff`,
  `Papers.«arxiv-2208.04304».isClosedEmbedding_oneRingInclusion_realizationMap`,
  `Papers.«arxiv-2208.04304».IsGeodesicEmbedding.comp_oneRingInclusion`, and
  `Papers.«arxiv-2208.04304».IsHyperbolicGeodesicEmbedding.comp_oneRingInclusion`.

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 2 (lines 133–136): `IsHyperbolicDelaunay.iff_circumdisk_of_eq_zero`,
  `isDelaunay_iff_isHyperbolicDelaunay_local`, `InducesHyperbolicEmbedding`.
- Section 1 (line 88) and Section 2 (line 136): `oneRingComplex`, `oneRingInclusion`,
  `oneRingComplex_eq_restrict_of_no_chord`, `isTriangle_oneRingComplex_iff`,
  `isClosedEmbedding_oneRingInclusion_realizationMap`, `IsGeodesicEmbedding.comp_oneRingInclusion`,
  `IsHyperbolicGeodesicEmbedding.comp_oneRingInclusion`.

## Formalization notes

See `Papers.«arxiv-2208.04304».HyperbolicBase` and `README.md#formalization-notes` for the
hyperbolic Delaunay Möbius-inversion remark (line 133 / line 217) and the $1$-ring subcomplex
chordal-face clarification (line 88).
-/

@[expose] public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti TauCeti.Green
open scoped ComplexConjugate Real

/-! ### 1. Circumdisk and Local Delaunay Equivalences -/

section HyperbolicDelaunayEquivalences

variable {V : Type*}

private lemma complex_circumdisk_cross_im_eq {a b k₁ k₂ O : ℂ} {R : ℝ}
    (ha : dist a O = R) (hb : dist b O = R) (hk₁ : dist k₁ O = R) :
    ((b - k₁) * starRingEnd ℂ (a - k₁) * (a - k₂) * starRingEnd ℂ (b - k₂)).im =
      (‖k₂ - O‖ ^ 2 - R ^ 2) * triangleDet a b k₁ := by
  have hsq (z : ℂ) (hz : dist z O = R) : (z - O) * starRingEnd ℂ (z - O) = ((R ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← dist_eq_norm, hz]
  have h1 := hsq a ha; have h2 := hsq b hb; have h3 := hsq k₁ hk₁
  have h4 : (k₂ - O) * starRingEnd ℂ (k₂ - O) = ((‖k₂ - O‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set a' := a - O; set b' := b - O; set k₁' := k₁ - O; set k₂' := k₂ - O
  have hsub : (b - k₁) * starRingEnd ℂ (a - k₁) * (a - k₂) * starRingEnd ℂ (b - k₂) =
      (b' - k₁') * starRingEnd ℂ (a' - k₁') * (a' - k₂') * starRingEnd ℂ (b' - k₂') := by
    simp only [a', b', k₁', k₂']; ring_nf
  have hdet : triangleDet a b k₁ = ((k₁' - a') * starRingEnd ℂ (b' - a')).im := by
    simp [triangleDet_def, a', b', k₁']; ring
  have hdiff : ((b' - k₁') * starRingEnd ℂ (a' - k₁') * (a' - k₂') * starRingEnd ℂ (b' - k₂')).im -
      (‖k₂ - O‖ ^ 2 - R ^ 2) * ((k₁' - a') * starRingEnd ℂ (b' - a')).im = 0 := by
    have hre_sq (z : ℂ) {r : ℝ} (hz : z * starRingEnd ℂ z = (r : ℂ)) : z.re ^ 2 + z.im ^ 2 = r := by
      have h := congrArg Complex.re hz
      simpa only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
        Complex.ofReal_re, ← sq] using h
    have h1' : a'.re ^ 2 + a'.im ^ 2 = R ^ 2 := hre_sq a' h1
    have h2' : b'.re ^ 2 + b'.im ^ 2 = R ^ 2 := hre_sq b' h2
    have h3' : k₁'.re ^ 2 + k₁'.im ^ 2 = R ^ 2 := hre_sq k₁' h3
    have h4' : k₂'.re ^ 2 + k₂'.im ^ 2 = ‖k₂ - O‖ ^ 2 := hre_sq k₂' h4
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]
    linear_combination
      ((k₁'.im - a'.im) * (b'.re - a'.re) - (k₁'.re - a'.re) * (b'.im - a'.im)) * h4' -
      ((k₂'.im - b'.im) * (k₁'.re - b'.re) - (k₂'.re - b'.re) * (k₁'.im - b'.im)) * h1' -
      ((k₁'.im - a'.im) * (k₂'.re - a'.re) - (k₁'.re - a'.re) * (k₂'.im - a'.im)) * h2' -
      ((k₂'.im - a'.im) * (b'.re - a'.re) - (k₂'.re - a'.re) * (b'.im - a'.im)) * h3'
  rw [hsub, hdet]; linarith

private lemma triAngle_norm_add_le_pi_iff_cross_im {a b k₁ k₂ : ℂ}
    (hdet : 0 < triangleDet a b k₁ * triangleDet b a k₂) :
    triAngle (fun x y : ℂ ↦ ‖x - y‖) k₁ a b + triAngle (fun x y : ℂ ↦ ‖x - y‖) k₂ a b ≤ Real.pi ↔
      0 ≤ triangleDet a b k₁ *
        ((b - k₁) * starRingEnd ℂ (a - k₁) * (a - k₂) * starRingEnd ℂ (b - k₂)).im := by
  let l : ℂ → ℂ → ℝ := fun x y ↦ ‖x - y‖
  set z₁ := (b - k₁) * starRingEnd ℂ (a - k₁)
  set z₂ := (a - k₂) * starRingEnd ℂ (b - k₂)
  have hz₁_im : z₁.im = triangleDet a b k₁ := by simp [z₁, triangleDet_def]; ring
  have hz₂_im : z₂.im = triangleDet b a k₂ := by simp [z₂, triangleDet_def]; ring
  have hd₁_ne : triangleDet a b k₁ ≠ 0 := left_ne_zero_of_mul hdet.ne'
  have hd₂_ne : triangleDet b a k₂ ≠ 0 := right_ne_zero_of_mul hdet.ne'
  have hu₁ : b - k₁ ≠ 0 :=
    fun h0 ↦ hd₁_ne (by rw [← hz₁_im]; simp only [z₁, h0, zero_mul, Complex.zero_im])
  have hv₁ : a - k₁ ≠ 0 :=
    fun h0 ↦ hd₁_ne (by rw [← hz₁_im]; simp only [z₁, h0, map_zero, mul_zero, Complex.zero_im])
  have hu₂ : a - k₂ ≠ 0 :=
    fun h0 ↦ hd₂_ne (by rw [← hz₂_im]; simp only [z₂, h0, zero_mul, Complex.zero_im])
  have hv₂ : b - k₂ ≠ 0 :=
    fun h0 ↦ hd₂_ne (by rw [← hz₂_im]; simp only [z₂, h0, map_zero, mul_zero, Complex.zero_im])
  have hn₁ : 0 < ‖b - k₁‖ * ‖a - k₁‖ := mul_pos (norm_pos_iff.mpr hu₁) (norm_pos_iff.mpr hv₁)
  have hn₂ : 0 < ‖a - k₂‖ * ‖b - k₂‖ := mul_pos (norm_pos_iff.mpr hu₂) (norm_pos_iff.mpr hv₂)
  have hre_id (p q : ℂ) : (p * starRingEnd ℂ q).re = (‖p‖ ^ 2 + ‖q‖ ^ 2 - ‖p - q‖ ^ 2) / 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im]; ring
  have hcos_arccos (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) :
      Real.cos (Real.arccos ((p * starRingEnd ℂ q).re / (‖p‖ * ‖q‖))) =
        (p * starRingEnd ℂ q).re / (‖p‖ * ‖q‖) := by
    have hpq : 0 < ‖p‖ * ‖q‖ := mul_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hq)
    have hle : |(p * starRingEnd ℂ q).re| ≤ ‖p‖ * ‖q‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
    exact Real.cos_arccos ((le_div_iff₀ hpq).mpr (by linarith [abs_le.mp hle]))
      ((div_le_iff₀ hpq).mpr (by linarith [abs_le.mp hle]))
  have hsq (w : ℂ) : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have htc₁ : triCosAngle l k₁ a b = z₁.re / (‖b - k₁‖ * ‖a - k₁‖) := by
    rw [triCosAngle_def]
    dsimp only [l, z₁]
    rw [hre_id, norm_sub_rev k₁ a, norm_sub_rev k₁ b, show (b - k₁) - (a - k₁) = b - a by abel,
      norm_sub_rev b a]
    ring
  have htc₂ : triCosAngle l k₂ a b = z₂.re / (‖a - k₂‖ * ‖b - k₂‖) := by
    rw [triCosAngle_def]
    dsimp only [l, z₂]
    rw [hre_id, norm_sub_rev k₂ a, norm_sub_rev k₂ b, show (a - k₂) - (b - k₂) = a - b by abel]
    ring
  set θ₁ := triAngle l k₁ a b
  set θ₂ := triAngle l k₂ a b
  have hcos₁ : Real.cos θ₁ = z₁.re / (‖b - k₁‖ * ‖a - k₁‖) := by
    rw [show θ₁ = Real.arccos (triCosAngle l k₁ a b) from rfl, htc₁]
    exact hcos_arccos (b - k₁) (a - k₁) hu₁ hv₁
  have hcos₂ : Real.cos θ₂ = z₂.re / (‖a - k₂‖ * ‖b - k₂‖) := by
    rw [show θ₂ = Real.arccos (triCosAngle l k₂ a b) from rfl, htc₂]
    exact hcos_arccos (a - k₂) (b - k₂) hu₂ hv₂
  have hz₁_sq : z₁.re ^ 2 + z₁.im ^ 2 = (‖b - k₁‖ * ‖a - k₁‖) ^ 2 := by
    simpa only [z₁, norm_mul, Complex.norm_conj] using hsq z₁
  have hz₂_sq : z₂.re ^ 2 + z₂.im ^ 2 = (‖a - k₂‖ * ‖b - k₂‖) ^ 2 := by
    simpa only [z₂, norm_mul, Complex.norm_conj] using hsq z₂
  have hθ₁_pos : 0 < θ₁ := Real.arccos_pos.mpr <| by
    rw [htc₁, div_lt_one hn₁]; nlinarith [sq_pos_iff.mpr (hz₁_im ▸ hd₁_ne)]
  have hθ₁_lt : θ₁ < Real.pi := Real.arccos_lt_pi.mpr <| by
    rw [htc₁, lt_div_iff₀ hn₁]; nlinarith [sq_pos_iff.mpr (hz₁_im ▸ hd₁_ne)]
  have hθ₂_pos : 0 < θ₂ := Real.arccos_pos.mpr <| by
    rw [htc₂, div_lt_one hn₂]; nlinarith [sq_pos_iff.mpr (hz₂_im ▸ hd₂_ne)]
  have hθ₂_lt : θ₂ < Real.pi := Real.arccos_lt_pi.mpr <| by
    rw [htc₂, lt_div_iff₀ hn₂]; nlinarith [sq_pos_iff.mpr (hz₂_im ▸ hd₂_ne)]
  have hsin₁ : Real.sin θ₁ = |z₁.im| / (‖b - k₁‖ * ‖a - k₁‖) := by
    have hnn := (Real.sin_pos_of_pos_of_lt_pi hθ₁_pos hθ₁_lt).le
    refine (sq_eq_sq₀ hnn (div_nonneg (abs_nonneg _) hn₁.le)).mp ?_
    rw [Real.sin_sq, hcos₁, div_pow, div_pow, sq_abs, one_sub_div (pow_pos hn₁ 2).ne']
    congr 1; linarith
  have hsin₂ : Real.sin θ₂ = |z₂.im| / (‖a - k₂‖ * ‖b - k₂‖) := by
    have hnn := (Real.sin_pos_of_pos_of_lt_pi hθ₂_pos hθ₂_lt).le
    refine (sq_eq_sq₀ hnn (div_nonneg (abs_nonneg _) hn₂.le)).mp ?_
    rw [Real.sin_sq, hcos₂, div_pow, div_pow, sq_abs, one_sub_div (pow_pos hn₂ 2).ne']
    congr 1; linarith
  have hsin_sum : triangleDet a b k₁ * (z₁ * z₂).im =
      |triangleDet a b k₁| * (‖b - k₁‖ * ‖a - k₁‖ * (‖a - k₂‖ * ‖b - k₂‖)) *
        Real.sin (θ₁ + θ₂) := by
    rw [Real.sin_add, hsin₁, hcos₁, hsin₂, hcos₂, Complex.mul_im, hz₁_im, hz₂_im]
    rcases lt_or_gt_of_ne hd₁_ne with h1 | h1
    · have h2 : triangleDet b a k₂ < 0 := by nlinarith
      rw [abs_of_neg h1, abs_of_neg h2]; field_simp; ring
    · have h2 : 0 < triangleDet b a k₂ := by nlinarith
      rw [abs_of_pos h1, abs_of_pos h2]; field_simp; ring
  have hfac_pos : 0 < |triangleDet a b k₁| * (‖b - k₁‖ * ‖a - k₁‖ * (‖a - k₂‖ * ‖b - k₂‖)) :=
    mul_pos (abs_pos.mpr hd₁_ne) (mul_pos hn₁ hn₂)
  rw [show (b - k₁) * starRingEnd ℂ (a - k₁) * (a - k₂) * starRingEnd ℂ (b - k₂) = z₁ * z₂ by
      simp only [z₁, z₂]; ring, hsin_sum, mul_nonneg_iff_of_pos_left hfac_pos]
  constructor
  · intro hle; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
  · intro hsin; by_contra hgt; push Not at hgt
    have hp := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ₁ + θ₂ - Real.pi) (by linarith)
    rw [Real.sin_sub_pi] at hp; linarith

/-- When `φ_h (T.vertex i) = 0`, the Möbius-invariant opposite-angle Delaunay inequality at edge
`(i, j)` is equivalent to the Euclidean empty-circumdisk condition for `(i, j, k₁)` and `k₂`. -/
theorem IsHyperbolicDelaunay.iff_circumdisk_of_eq_zero {T : AbstractSimplicialComplex V}
    {φ_h : T.Realization → PoincareDisc} {i j k₁ k₂ : V}
    (hi : φ_h (T.vertex i) = Complex.UnitDisc.toPoincare 0)
    (hdet : 0 < triangleDet (PoincareDisc.toUnitDisc (φ_h (T.vertex i)) : ℂ)
        (PoincareDisc.toUnitDisc (φ_h (T.vertex j)) : ℂ)
        (PoincareDisc.toUnitDisc (φ_h (T.vertex k₁)) : ℂ) *
      triangleDet (PoincareDisc.toUnitDisc (φ_h (T.vertex j)) : ℂ)
        (PoincareDisc.toUnitDisc (φ_h (T.vertex i)) : ℂ)
        (PoincareDisc.toUnitDisc (φ_h (T.vertex k₂)) : ℂ))
    {O : ℂ} {R : ℝ}
    (hOi : dist (PoincareDisc.toUnitDisc (φ_h (T.vertex i)) : ℂ) O = R)
    (hOj : dist (PoincareDisc.toUnitDisc (φ_h (T.vertex j)) : ℂ) O = R)
    (hOk₁ : dist (PoincareDisc.toUnitDisc (φ_h (T.vertex k₁)) : ℂ) O = R) :
    triAngle (mobiusCenteredMetric T φ_h i) k₁ i j +
        triAngle (mobiusCenteredMetric T φ_h i) k₂ i j ≤ Real.pi ↔
      (PoincareDisc.toUnitDisc (φ_h (T.vertex k₂)) : ℂ) ∉ Metric.ball O R := by
  set a := (PoincareDisc.toUnitDisc (φ_h (T.vertex i)) : ℂ)
  set b := (PoincareDisc.toUnitDisc (φ_h (T.vertex j)) : ℂ)
  set c₁ := (PoincareDisc.toUnitDisc (φ_h (T.vertex k₁)) : ℂ)
  set c₂ := (PoincareDisc.toUnitDisc (φ_h (T.vertex k₂)) : ℂ)
  have hm_eq (p q : V) : mobiusCenteredMetric T φ_h i p q =
      ‖(PoincareDisc.toUnitDisc (φ_h (T.vertex p)) : ℂ) -
        (PoincareDisc.toUnitDisc (φ_h (T.vertex q)) : ℂ)‖ :=
    mobiusCenteredMetric_of_eq_zero hi p q
  have htri_eq : triAngle (mobiusCenteredMetric T φ_h i) k₁ i j +
      triAngle (mobiusCenteredMetric T φ_h i) k₂ i j =
      triAngle (fun x y : ℂ ↦ ‖x - y‖) c₁ a b + triAngle (fun x y : ℂ ↦ ‖x - y‖) c₂ a b := by
    simp only [triAngle_def, triCosAngle_def, hm_eq]; rfl
  rw [htri_eq, triAngle_norm_add_le_pi_iff_cross_im hdet,
    complex_circumdisk_cross_im_eq hOi hOj hOk₁, ← mul_assoc, mul_comm _ (‖c₂ - O‖ ^ 2 - R ^ 2),
    mul_assoc, ← sq, mul_nonneg_iff_of_pos_right (sq_pos_iff.mpr (left_ne_zero_of_mul hdet.ne'))]
  have hR_nn : 0 ≤ R := hOi ▸ dist_nonneg
  rw [Metric.mem_ball, dist_eq_norm, not_lt]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (c₂ - O)], fun h ↦ by nlinarith [norm_nonneg (c₂ - O)]⟩

/-- Local equivalence between the Euclidean opposite-angle Delaunay inequality and the
Möbius-centered hyperbolic Delaunay inequality whenever the centering disc automorphism preserves
the triangle orientations of `{i, j, k₁}` and `{j, i, k₂}`. -/
theorem isDelaunay_iff_isHyperbolicDelaunay_local {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} {φ_h : T.Realization → PoincareDisc}
    (hv : ∀ v : V, (PoincareDisc.toUnitDisc (φ_h (T.vertex v)) : ℂ) = φ (T.vertex v))
    (hz : ∀ v : V, ‖φ (T.vertex v)‖ < 1) {i j k₁ k₂ : V}
    (hdet : 0 < triangleDet (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k₁)) *
      triangleDet (φ (T.vertex j)) (φ (T.vertex i)) (φ (T.vertex k₂)))
    (hdet_m : 0 < triangleDet (PoincareDisc.toUnitDisc ((PoincareDisc.unitDiscMoebiusIsometryEquiv
        (PoincareDisc.toUnitDisc (φ_h (T.vertex i)))) (φ_h (T.vertex i))) : ℂ)
      (PoincareDisc.toUnitDisc ((PoincareDisc.unitDiscMoebiusIsometryEquiv
        (PoincareDisc.toUnitDisc (φ_h (T.vertex i)))) (φ_h (T.vertex j))) : ℂ)
      (PoincareDisc.toUnitDisc ((PoincareDisc.unitDiscMoebiusIsometryEquiv
        (PoincareDisc.toUnitDisc (φ_h (T.vertex i)))) (φ_h (T.vertex k₁))) : ℂ) *
      triangleDet (PoincareDisc.toUnitDisc ((PoincareDisc.unitDiscMoebiusIsometryEquiv
        (PoincareDisc.toUnitDisc (φ_h (T.vertex i)))) (φ_h (T.vertex j))) : ℂ)
      (PoincareDisc.toUnitDisc ((PoincareDisc.unitDiscMoebiusIsometryEquiv
        (PoincareDisc.toUnitDisc (φ_h (T.vertex i)))) (φ_h (T.vertex i))) : ℂ)
      (PoincareDisc.toUnitDisc ((PoincareDisc.unitDiscMoebiusIsometryEquiv
        (PoincareDisc.toUnitDisc (φ_h (T.vertex i)))) (φ_h (T.vertex k₂))) : ℂ))
    (hsame : 0 < triangleDet (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k₁)) *
      triangleDet (PoincareDisc.toUnitDisc ((PoincareDisc.unitDiscMoebiusIsometryEquiv
        (PoincareDisc.toUnitDisc (φ_h (T.vertex i)))) (φ_h (T.vertex i))) : ℂ)
      (PoincareDisc.toUnitDisc ((PoincareDisc.unitDiscMoebiusIsometryEquiv
        (PoincareDisc.toUnitDisc (φ_h (T.vertex i)))) (φ_h (T.vertex j))) : ℂ)
      (PoincareDisc.toUnitDisc ((PoincareDisc.unitDiscMoebiusIsometryEquiv
        (PoincareDisc.toUnitDisc (φ_h (T.vertex i)))) (φ_h (T.vertex k₁))) : ℂ)) :
    triAngle (fun a b ↦ ‖φ (T.vertex a) - φ (T.vertex b)‖) k₁ i j +
        triAngle (fun a b ↦ ‖φ (T.vertex a) - φ (T.vertex b)‖) k₂ i j ≤ Real.pi ↔
      triAngle (mobiusCenteredMetric T φ_h i) k₁ i j +
        triAngle (mobiusCenteredMetric T φ_h i) k₂ i j ≤ Real.pi := by
  let p : Complex.UnitDisc := PoincareDisc.toUnitDisc (φ_h (T.vertex i))
  let M (v : V) : ℂ := (PoincareDisc.toUnitDisc
    ((PoincareDisc.unitDiscMoebiusIsometryEquiv p) (φ_h (T.vertex v))) : ℂ)
  have hM_eq (v : V) : M v = (φ (T.vertex v) - (p : ℂ)) /
      (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex v)) := by
    simp only [M, PoincareDisc.unitDiscMoebiusIsometryEquiv_apply,
      PoincareDisc.toUnitDisc_toPoincare, coe_unitDiscMoebius, hv]
  have hden_ne (v : V) : 1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex v) ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hz v).le
      (by simpa only [p, hv] using hz i)
  have hM_sub (u v : V) : M u - M v =
      ((1 - ‖(p : ℂ)‖ ^ 2 : ℝ) : ℂ) * (φ (T.vertex u) - φ (T.vertex v)) /
      ((1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex u)) *
        (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex v))) := by
    rw [hM_eq u, hM_eq v, div_sub_div _ _ (hden_ne u) (hden_ne v)]
    have hp_sq : ((1 - ‖(p : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 - (p : ℂ) * starRingEnd ℂ (p : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [hp_sq]; congr 1; ring
  have hP_eq : ((M j - M k₁) * starRingEnd ℂ (M i - M k₁) * (M i - M k₂) *
      starRingEnd ℂ (M j - M k₂)).im =
      ((1 - ‖(p : ℂ)‖ ^ 2) ^ 4 / (Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex i)) *
        Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex j)) *
        Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex k₁)) *
        Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex k₂)))) *
      ((φ (T.vertex j) - φ (T.vertex k₁)) * starRingEnd ℂ (φ (T.vertex i) - φ (T.vertex k₁)) *
        (φ (T.vertex i) - φ (T.vertex k₂)) *
        starRingEnd ℂ (φ (T.vertex j) - φ (T.vertex k₂))).im := by
    let D (v : V) : ℂ := 1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex v)
    have hnsq (w : ℂ) : w * starRingEnd ℂ w = (Complex.normSq w : ℂ) := Complex.mul_conj w
    have hprod : (M j - M k₁) * starRingEnd ℂ (M i - M k₁) * (M i - M k₂) *
        starRingEnd ℂ (M j - M k₂) =
        (((1 - ‖(p : ℂ)‖ ^ 2) ^ 4 / (Complex.normSq (D i) * Complex.normSq (D j) *
          Complex.normSq (D k₁) * Complex.normSq (D k₂)) : ℝ) : ℂ) *
        ((φ (T.vertex j) - φ (T.vertex k₁)) * starRingEnd ℂ (φ (T.vertex i) - φ (T.vertex k₁)) *
          (φ (T.vertex i) - φ (T.vertex k₂)) *
          starRingEnd ℂ (φ (T.vertex j) - φ (T.vertex k₂))) := by
      rw [hM_sub j k₁, hM_sub i k₁, hM_sub i k₂, hM_sub j k₂]
      simp only [map_div₀, map_mul, Complex.conj_ofReal]
      have hDi : D i ≠ 0 := hden_ne i; have hDj : D j ≠ 0 := hden_ne j
      have hDk₁ : D k₁ ≠ 0 := hden_ne k₁; have hDk₂ : D k₂ ≠ 0 := hden_ne k₂
      have hDi' : starRingEnd ℂ (D i) ≠ 0 := by simp [hDi]
      have hDj' : starRingEnd ℂ (D j) ≠ 0 := by simp [hDj]
      have hDk₁' : starRingEnd ℂ (D k₁) ≠ 0 := by simp [hDk₁]
      have hDk₂' : starRingEnd ℂ (D k₂) ≠ 0 := by simp [hDk₂]
      have hnsq' (v : V) : (Complex.normSq (D v) : ℂ) = D v * starRingEnd ℂ (D v) := (hnsq _).symm
      push_cast; rw [hnsq' i, hnsq' j, hnsq' k₁, hnsq' k₂]
      change ((_ * _ / (D j * D k₁)) * (_ * _ / (starRingEnd ℂ (D i) * starRingEnd ℂ (D k₁)))) *
        (_ * _ / (D i * D k₂)) * (_ * _ / (starRingEnd ℂ (D j) * starRingEnd ℂ (D k₂))) = _
      field_simp
    rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hc_pos : 0 < (1 - ‖(p : ℂ)‖ ^ 2) ^ 4 /
      (Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex i)) *
      Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex j)) *
      Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex k₁)) *
      Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex k₂))) := by
    have hp1 : 0 < 1 - ‖(p : ℂ)‖ ^ 2 :=
      one_sub_sq_norm_pos_of_norm_lt_one (by simpa [p, hv] using hz i)
    have h1 := Complex.normSq_pos.mpr (hden_ne i)
    have h2 := Complex.normSq_pos.mpr (hden_ne j)
    have h3 := Complex.normSq_pos.mpr (hden_ne k₁)
    have h4 := Complex.normSq_pos.mpr (hden_ne k₂)
    positivity
  have h1_eq : triAngle (fun a b ↦ ‖φ (T.vertex a) - φ (T.vertex b)‖) k₁ i j +
      triAngle (fun a b ↦ ‖φ (T.vertex a) - φ (T.vertex b)‖) k₂ i j =
      triAngle (fun x y : ℂ ↦ ‖x - y‖) (φ (T.vertex k₁)) (φ (T.vertex i)) (φ (T.vertex j)) +
        triAngle (fun x y : ℂ ↦ ‖x - y‖) (φ (T.vertex k₂)) (φ (T.vertex i)) (φ (T.vertex j)) := by
    simp only [triAngle_def, triCosAngle_def]
  have h2_eq : triAngle (mobiusCenteredMetric T φ_h i) k₁ i j +
      triAngle (mobiusCenteredMetric T φ_h i) k₂ i j =
      triAngle (fun x y : ℂ ↦ ‖x - y‖) (M k₁) (M i) (M j) +
        triAngle (fun x y : ℂ ↦ ‖x - y‖) (M k₂) (M i) (M j) := by
    simp only [triAngle_def, triCosAngle_def, mobiusCenteredMetric_apply, M, p]
  rw [h1_eq, h2_eq, triAngle_norm_add_le_pi_iff_cross_im hdet,
    triAngle_norm_add_le_pi_iff_cross_im hdet_m, hP_eq]
  set d₁ := triangleDet (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k₁))
  set d₂ := triangleDet (M i) (M j) (M k₁)
  rw [← mul_assoc]
  have hd₁0 : d₁ ≠ 0 := left_ne_zero_of_mul hdet.ne'
  rcases lt_or_gt_of_ne hd₁0 with h1 | h1
  · have h2 : d₂ < 0 := by nlinarith
    have h2c : d₂ * ((1 - ‖(p : ℂ)‖ ^ 2) ^ 4 /
        (Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex i)) *
        Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex j)) *
        Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex k₁)) *
        Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex k₂)))) < 0 :=
      mul_neg_of_neg_of_pos h2 hc_pos
    exact ⟨fun h ↦ mul_nonneg_of_nonpos_of_nonpos h2c.le (nonpos_of_mul_nonneg_right h h1),
      fun h ↦ mul_nonneg_of_nonpos_of_nonpos h1.le (nonpos_of_mul_nonneg_right h h2c)⟩
  · have h2 : 0 < d₂ := by nlinarith
    have h2c : 0 < d₂ * ((1 - ‖(p : ℂ)‖ ^ 2) ^ 4 /
        (Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex i)) *
        Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex j)) *
        Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex k₁)) *
        Complex.normSq (1 - starRingEnd ℂ (p : ℂ) * φ (T.vertex k₂)))) :=
      mul_pos h2 hc_pos
    rw [mul_nonneg_iff_of_pos_left h1, mul_nonneg_iff_of_pos_left h2c]

/-- A Euclidean map `φ : T.Realization → ℂ` induces a hyperbolic geodesic embedding
`φ_h : T.Realization → TauCeti.PoincareDisc` if `φ_h` is a hyperbolic geodesic embedding agreeing
with `φ` on all vertices of `T`. -/
def InducesHyperbolicEmbedding (T : AbstractSimplicialComplex V) (φ : T.Realization → ℂ)
    (φ_h : T.Realization → PoincareDisc) : Prop :=
  IsHyperbolicGeodesicEmbedding T φ_h ∧
    ∀ v : V, (PoincareDisc.toUnitDisc (φ_h (T.vertex v)) : ℂ) = φ (T.vertex v)

lemma inducesHyperbolicEmbedding_def (T : AbstractSimplicialComplex V) (φ : T.Realization → ℂ)
    (φ_h : T.Realization → PoincareDisc) :
    InducesHyperbolicEmbedding T φ φ_h ↔
      IsHyperbolicGeodesicEmbedding T φ_h ∧
        ∀ v : V, (PoincareDisc.toUnitDisc (φ_h (T.vertex v)) : ℂ) = φ (T.vertex v) := Iff.rfl

@[simp, grind =] lemma inducesHyperbolicEmbedding_iff {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} {φ_h : T.Realization → PoincareDisc} :
    InducesHyperbolicEmbedding T φ φ_h ↔
      IsHyperbolicGeodesicEmbedding T φ_h ∧
        ∀ v : V, (PoincareDisc.toUnitDisc (φ_h (T.vertex v)) : ℂ) = φ (T.vertex v) := Iff.rfl

lemma InducesHyperbolicEmbedding.isHyperbolicGeodesicEmbedding {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} {φ_h : T.Realization → PoincareDisc}
    (h : InducesHyperbolicEmbedding T φ φ_h) : IsHyperbolicGeodesicEmbedding T φ_h := h.1

lemma InducesHyperbolicEmbedding.vertex_eq {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} {φ_h : T.Realization → PoincareDisc}
    (h : InducesHyperbolicEmbedding T φ φ_h) (v : V) :
    (PoincareDisc.toUnitDisc (φ_h (T.vertex v)) : ℂ) = φ (T.vertex v) := h.2 v

end HyperbolicDelaunayEquivalences

/-! ### 2. $1$-Ring Subcomplex Infrastructure -/

section HyperbolicEmbeddingOneRing

variable {V : Type*}

/-- The $1$-ring subcomplex of `T` around vertex `i` generated by all faces of `T` containing `i`,
on the vertex subtype `{v : V // v = i ∨ T.oneSkeleton.Adj i v}`. -/
def oneRingComplex (T : AbstractSimplicialComplex V) (i : V) :
    AbstractSimplicialComplex {v : V // v = i ∨ T.oneSkeleton.Adj i v} where
  faces := {σ | σ.Nonempty ∧ ∃ τ ∈ T, i ∈ τ ∧ σ.map (Function.Embedding.subtype _) ⊆ τ}
  isRelLowerSet_faces := fun _ hσ ↦ ⟨hσ.1, fun _ hτσ hτ ↦
    ⟨hτ, let ⟨u, hu, hi, hsub⟩ := hσ.2; ⟨u, hu, hi, (Finset.map_subset_map.mpr hτσ).trans hsub⟩⟩⟩
  singleton_mem v := by
    classical
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    rcases v.2 with hv | hv
    · exact ⟨{i}, T.singleton_mem i, Finset.mem_singleton_self i, by simp [hv]⟩
    · rw [AbstractSimplicialComplex.oneSkeleton_adj] at hv
      exact ⟨{i, v.1}, hv.2, Finset.mem_insert_self i _, by simp⟩

lemma mem_oneRingComplex_iff (T : AbstractSimplicialComplex V) (i : V)
    (σ : Finset {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
    σ ∈ oneRingComplex T i ↔
      σ.Nonempty ∧ ∃ τ ∈ T, i ∈ τ ∧ σ.map (Function.Embedding.subtype _) ⊆ τ := Iff.rfl

@[simp, grind =] lemma mem_oneRingComplex_iff' {T : AbstractSimplicialComplex V} {i : V}
    {σ : Finset {v : V // v = i ∨ T.oneSkeleton.Adj i v}} :
    σ ∈ oneRingComplex T i ↔
      σ.Nonempty ∧ ∃ τ ∈ T, i ∈ τ ∧ σ.map (Function.Embedding.subtype _) ⊆ τ := Iff.rfl

lemma mem_oneRingComplex_iff_image [DecidableEq V] (T : AbstractSimplicialComplex V) (i : V)
    (σ : Finset {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
    σ ∈ oneRingComplex T i ↔
      σ.Nonempty ∧ ∃ τ ∈ T, i ∈ τ ∧ σ.image Subtype.val ⊆ τ := by
  rw [mem_oneRingComplex_iff, Finset.map_eq_image]; rfl

/-- Canonical simplicial inclusion of `oneRingComplex T i` into `T`. -/
def oneRingInclusion [DecidableEq V] (T : AbstractSimplicialComplex V) (i : V) :
    PreAbstractSimplicialComplex.SimplicialMap
      (oneRingComplex T i).toPreAbstractSimplicialComplex T.toPreAbstractSimplicialComplex where
  toFun := Subtype.val
  map_face' σ hσ := by
    obtain ⟨hne, τ, hτ, _, hsub⟩ := hσ
    refine (T.isRelLowerSet_faces hτ).2 (fun x hx ↦ hsub ?_) (hne.image _)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_map.mpr ⟨u, hu, rfl⟩

@[simp] lemma oneRingInclusion_apply [DecidableEq V] (T : AbstractSimplicialComplex V) (i : V)
    (v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
    (oneRingInclusion T i).toFun v = v.1 := rfl

@[simp] lemma coe_oneRingInclusion [DecidableEq V] (T : AbstractSimplicialComplex V) (i : V) :
    ⇑(oneRingInclusion T i) = Subtype.val := rfl

lemma oneRingInclusion_realizationMap_vertex [DecidableEq V]
    (T : AbstractSimplicialComplex V) (i : V)
    (v : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
    (oneRingInclusion T i).realizationMap ((oneRingComplex T i).vertex v) = T.vertex v.1 :=
  PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex (oneRingInclusion T i) v

/-- When `T` has no chordal faces on `{i} ∪ N(i)` that omit `i`, `oneRingComplex T i` coincides
with the vertex restriction `T.restrict {v : V | v = i ∨ T.oneSkeleton.Adj i v}`. -/
theorem oneRingComplex_eq_restrict_of_no_chord (T : AbstractSimplicialComplex V) (i : V)
    (hnochord : ∀ σ ∈ T, (σ : Set V) ⊆ {v : V | v = i ∨ T.oneSkeleton.Adj i v} →
      ∃ τ ∈ T, i ∈ τ ∧ σ ⊆ τ) :
    oneRingComplex T i = T.restrict {v : V | v = i ∨ T.oneSkeleton.Adj i v} := by
  classical
  ext σ
  change σ ∈ oneRingComplex T i ↔ σ ∈ T.restrict {v : V | v = i ∨ T.oneSkeleton.Adj i v}
  rw [mem_oneRingComplex_iff, AbstractSimplicialComplex.mem_restrict_iff]
  refine ⟨fun ⟨hne, _, hτ, _, hsub⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · have hmem1 : σ.map (Function.Embedding.subtype _) ∈ T :=
      (T.isRelLowerSet_faces hτ).2 hsub (Finset.map_nonempty.mpr hne)
    convert hmem1 using 1
    ext x; simp
  · obtain ⟨x, hx⟩ := T.isRelLowerSet_faces.prop_of_mem hmem
    simp only [Finset.mem_image] at hx
    obtain ⟨w, hw, _⟩ := hx
    refine ⟨⟨w, hw⟩, ?_⟩
    obtain ⟨τ, hτ, hi, hsub⟩ := hnochord _ hmem fun v hv ↦ by
      simp only [Finset.mem_coe, Finset.mem_image] at hv
      rcases hv with ⟨u, _, rfl⟩; exact u.2
    refine ⟨τ, hτ, hi, fun y hy ↦ hsub ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hy
    simp only [Finset.mem_image]
    exact ⟨⟨u.1, u.2⟩, hu, rfl⟩

/-- Any triple in `oneRingComplex T i` containing the center vertex `i` forms a triangle in
`oneRingComplex T i` if and only if its underlying vertices form a triangle in `T`. -/
theorem isTriangle_oneRingComplex_iff {T : AbstractSimplicialComplex V} {i : V}
    {a b c : {v : V // v = i ∨ T.oneSkeleton.Adj i v}}
    (hi : a.1 = i ∨ b.1 = i ∨ c.1 = i) :
    IsTriangle (oneRingComplex T i) a b c ↔ IsTriangle T a.1 b.1 c.1 := by
  classical
  rw [isTriangle_iff, isTriangle_iff]
  constructor
  · rintro ⟨hab, hbc, hca, hmem⟩
    refine ⟨Subtype.val_injective.ne hab, Subtype.val_injective.ne hbc,
      Subtype.val_injective.ne hca, ?_⟩
    obtain ⟨τ, hτ, _, hsub⟩ := ((mem_oneRingComplex_iff_image T i _).mp hmem).2
    have heq : ({a, b, c} : Finset _).image Subtype.val = {a.1, b.1, c.1} := by simp
    exact (T.isRelLowerSet_faces hτ).2 (heq ▸ hsub) (by simp)
  · rintro ⟨hab, hbc, hca, hmem⟩
    refine ⟨fun h ↦ hab (congrArg Subtype.val h), fun h ↦ hbc (congrArg Subtype.val h),
      fun h ↦ hca (congrArg Subtype.val h), (mem_oneRingComplex_iff_image T i _).mpr ⟨by simp,
        {a.1, b.1, c.1}, hmem, ?_, by simp⟩⟩
    rcases hi with h | h | h <;> simp [h]

lemma oneSkeleton_adj_of_oneRingComplex_adj {T : AbstractSimplicialComplex V} {i : V}
    {a b : {v : V // v = i ∨ T.oneSkeleton.Adj i v}}
    (hadj : (oneRingComplex T i).oneSkeleton.Adj a b) : T.oneSkeleton.Adj a.1 b.1 := by
  classical
  rw [AbstractSimplicialComplex.oneSkeleton_adj] at hadj ⊢
  refine ⟨Subtype.val_injective.ne hadj.1, ?_⟩
  obtain ⟨τ, hτ, _, hsub⟩ := ((mem_oneRingComplex_iff_image T i _).mp hadj.2).2
  have heq : ({a, b} : Finset _).image Subtype.val = {a.1, b.1} := by simp
  exact (T.isRelLowerSet_faces hτ).2 (heq ▸ hsub) (by simp)

lemma oneSkeleton_oneRingComplex_spoke_adj_iff {T : AbstractSimplicialComplex V} {i : V}
    (b : {v : V // v = i ∨ T.oneSkeleton.Adj i v}) :
    (oneRingComplex T i).oneSkeleton.Adj ⟨i, Or.inl rfl⟩ b ↔ T.oneSkeleton.Adj i b.1 := by
  classical
  refine ⟨fun h ↦ oneSkeleton_adj_of_oneRingComplex_adj h, fun hadj ↦ ?_⟩
  rw [AbstractSimplicialComplex.oneSkeleton_adj] at hadj ⊢
  exact ⟨fun h ↦ hadj.1 (congrArg Subtype.val h), (mem_oneRingComplex_iff_image T i _).mpr
    ⟨by simp, {i, b.1}, hadj.2, by simp, by simp⟩⟩

private lemma oneRingComplex_image_mem [DecidableEq V] (T : AbstractSimplicialComplex V) (i : V)
    {σ : Finset {v : V // v = i ∨ T.oneSkeleton.Adj i v}} (hσ : σ ∈ oneRingComplex T i) :
    σ.image Subtype.val ∈ T :=
  (oneRingInclusion T i).map_face hσ

/-- Realizing `oneRingInclusion T i` yields a closed topological embedding into `T.Realization`. -/
theorem isClosedEmbedding_oneRingInclusion_realizationMap [DecidableEq V]
    (T : AbstractSimplicialComplex V) (i : V) :
    Topology.IsClosedEmbedding (oneRingInclusion T i).realizationMap := by
  classical
  let P := (oneRingComplex T i).toPreAbstractSimplicialComplex
  let f : {v : V // v = i ∨ T.oneSkeleton.Adj i v} ↪ V := Function.Embedding.subtype _
  have hR : P.map f ≤ T.toPreAbstractSimplicialComplex := by
    intro σ hσ
    obtain ⟨τ₀, hτ₀, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hσ
    exact oneRingComplex_image_mem T i hτ₀
  let e := P.realizationRelabelingHomeomorph f rfl rfl hR
  have hcl : IsClosed {y : T.Realization | y.1.support ∈ P.map f} :=
    AbstractSimplicialComplex.isClosed_setOf_support_mem hR
  have heq : ⇑(oneRingInclusion T i).realizationMap = Subtype.val ∘ e := by
    ext x : 1
    apply Subtype.ext
    rw [Function.comp_apply, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      coe_oneRingInclusion, P.realizationRelabelingHomeomorph_val f rfl rfl hR x]
    rfl
  rw [heq]
  exact hcl.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding

private lemma image_oneRingInclusion_closedSimplex [DecidableEq V]
    (T : AbstractSimplicialComplex V) (i : V)
    {σ : Finset {v : V // v = i ∨ T.oneSkeleton.Adj i v}} (hσ : σ ∈ oneRingComplex T i) :
    (oneRingInclusion T i).realizationMap '' closedSimplex (oneRingComplex T i) σ =
      closedSimplex T (σ.map (Function.Embedding.subtype _)) := by
  classical
  let f : {v : V // v = i ∨ T.oneSkeleton.Adj i v} ↪ V := Function.Embedding.subtype _
  have hσT : σ.map f ∈ T := by
    rw [Finset.map_eq_image]
    exact oneRingComplex_image_mem T i hσ
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedSimplex_iff] at hx ⊢
    intro w hw
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_oneRingInclusion] at hw
    have hw' : w ∈ (Finsupp.mapDomain Subtype.val x.1).support := hw
    have hsub := Finsupp.mapDomain_support hw'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hsub
    exact Finset.mem_map.mpr ⟨u, hx hu, rfl⟩
  · intro hy
    rw [← range_faceInclusion_eq_closedSimplex hσT] at hy
    obtain ⟨z, rfl⟩ := hy
    have hz_img : σ.image f = σ.map f := (Finset.map_eq_image f σ).symm
    let z' : StandardSimplex (σ.image f) := ⟨z.1, by simpa only [hz_img] using z.2⟩
    let w : StandardSimplex σ := StandardSimplex.comap (f := f) z'
    refine ⟨(oneRingComplex T i).faceInclusion ⟨σ, hσ⟩ w, ?_, ?_⟩
    · rw [← range_faceInclusion_eq_closedSimplex hσ]
      exact ⟨w, rfl⟩
    · apply Subtype.ext
      rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_oneRingInclusion,
        AbstractSimplicialComplex.faceInclusion_val, AbstractSimplicialComplex.faceInclusion_val]
      change Finsupp.mapDomain (⇑f) w.1 = z.1
      rw [StandardSimplex.comap_val]
      exact Finsupp.mapDomain_comapDomain f f.injective z.1 fun b hb ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (StandardSimplex.support_subset z hb)
        exact Set.mem_range_self a

/-- Restricting a Euclidean geodesic embedding `φ` of `T` along `oneRingInclusion T i` gives a
Euclidean geodesic embedding of `oneRingComplex T i`. -/
theorem IsGeodesicEmbedding.comp_oneRingInclusion [DecidableEq V] {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicEmbedding T φ) (i : V) :
    IsGeodesicEmbedding (oneRingComplex T i) (φ ∘ (oneRingInclusion T i).realizationMap) := by
  refine ⟨hφ.isEmbedding.comp (isClosedEmbedding_oneRingInclusion_realizationMap T i).isEmbedding,
    fun a b σ hab hσ hσ_eq ↦ ?_⟩
  rw [Set.image_comp, image_oneRingInclusion_closedSimplex T i hσ, Function.comp_apply,
    Function.comp_apply, oneRingInclusion_realizationMap_vertex,
    oneRingInclusion_realizationMap_vertex]
  refine hφ.image_closedSimplex_edge (Subtype.val_injective.ne hab) ?_ ?_
  · rw [Finset.map_eq_image]
    exact oneRingComplex_image_mem T i hσ
  · ext x
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe]
    have hmem : ∀ u, u ∈ σ ↔ u = a ∨ u = b := fun u ↦ by
      rw [← Finset.mem_coe, hσ_eq]; simp
    simp only [hmem]
    constructor
    · rintro ⟨u, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr rfl, rfl⟩

/-- Restricting a hyperbolic geodesic embedding `φ_h` of `T` along `oneRingInclusion T i` gives a
hyperbolic geodesic embedding of `oneRingComplex T i`. -/
theorem IsHyperbolicGeodesicEmbedding.comp_oneRingInclusion [DecidableEq V]
    {T : AbstractSimplicialComplex V} {φ_h : T.Realization → PoincareDisc}
    (hφ : IsHyperbolicGeodesicEmbedding T φ_h) (i : V) :
    IsHyperbolicGeodesicEmbedding (oneRingComplex T i)
      (φ_h ∘ (oneRingInclusion T i).realizationMap) := by
  refine ⟨hφ.isEmbedding.comp (isClosedEmbedding_oneRingInclusion_realizationMap T i).isEmbedding,
    fun a b σ hab hσ hσ_eq ↦ ?_⟩
  rw [Set.image_comp, image_oneRingInclusion_closedSimplex T i hσ, Function.comp_apply,
    Function.comp_apply, oneRingInclusion_realizationMap_vertex,
    oneRingInclusion_realizationMap_vertex]
  refine hφ.image_closedSimplex_edge (Subtype.val_injective.ne hab) ?_ ?_
  · rw [Finset.map_eq_image]
    exact oneRingComplex_image_mem T i hσ
  · ext x
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe]
    have hmem : ∀ u, u ∈ σ ↔ u = a ∨ u = b := fun u ↦ by
      rw [← Finset.mem_coe, hσ_eq]; simp
    simp only [hmem]
    constructor
    · rintro ⟨u, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr rfl, rfl⟩

end HyperbolicEmbeddingOneRing

end Papers.arxiv_2208_04304
