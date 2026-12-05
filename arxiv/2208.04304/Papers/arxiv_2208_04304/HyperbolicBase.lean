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

public import PaperLib.Geometry.DiscreteConformal.GeodesicStar
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Analysis.Complex.Conformal.Poincare.Geodesic
public import TauCeti.Analysis.Complex.Conformal.Poincare.Isometry.Equiv
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace

import TauCeti.Analysis.Complex.Conformal.Poincare.Betweenness
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology

/-!
# Hyperbolic Discrete Conformality Base Infrastructure

This module formalizes in Lean with standard axioms the foundational definitions and basic
geometric properties from Section 2 of Song Dai, *A Remark on the Rigidity of Delaunay
Triangulated Plane* (`Delaunay.tex`, `arXiv:2208.04304v1`,
Section 2, lines 131–135). The circumdisk/local Delaunay equivalences and $1$-ring subcomplex
infrastructure continue in `HyperbolicOneRing.lean`.

## Main declarations

- Curvature `-1` Poincaré disc distance `Papers.«arxiv-2208.04304».poincareDist` (equal to
  `2 * TauCeti.hyperbolicDist`) and `Papers.«arxiv-2208.04304».sinh_half_poincareDist_eq`.
- Hyperbolic piecewise-linear metrics `Papers.«arxiv-2208.04304».IsHyperbolicPLMetric` (with
  `Papers.«arxiv-2208.04304».isHyperbolicPLMetric_iff_cosh_ratio_mem_Ioo`,
  `Papers.«arxiv-2208.04304».isHyperbolicPLMetric_iff_hyperGram_pos`, and
  `Papers.«arxiv-2208.04304».IsHyperbolicPLMetric.exists_poincareDisc_triangle`),
  `Papers.«arxiv-2208.04304».hyperbolicAngle`, `Papers.«arxiv-2208.04304».hyperbolicCurvature`,
  `Papers.«arxiv-2208.04304».hyperbolicConformalScale`, and
  `Papers.«arxiv-2208.04304».IsHyperbolicDiscretelyConformal`.
- Hyperbolic geodesic segments `Papers.«arxiv-2208.04304».poincareGeodesicSegment` and
  `Papers.«arxiv-2208.04304».poincareGeodesicParam`, hyperbolic geodesic embeddings
  `Papers.«arxiv-2208.04304».IsHyperbolicGeodesicEmbedding`, induced metrics
  `Papers.«arxiv-2208.04304».inducedHyperbolicMetric`, Möbius-invariant Delaunay condition
  `Papers.«arxiv-2208.04304».IsHyperbolicDelaunay` via
  `Papers.«arxiv-2208.04304».mobiusCenteredMetric`, and
  `Papers.«arxiv-2208.04304».IsHyperbolicDelaunay.comp_isometryEquiv`.

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 2 (`\label{hyperbolic}`, lines 131–135): `poincareDist`, `sinh_half_poincareDist_eq`,
  `IsHyperbolicPLMetric`, `hyperbolicAngle`, `hyperbolicCurvature`, `hyperbolicConformalScale`,
  `IsHyperbolicDiscretelyConformal`, `poincareGeodesicSegment`, `poincareGeodesicParam`,
  `IsHyperbolicGeodesicEmbedding`, `inducedHyperbolicMetric`, `mobiusCenteredMetric`,
  `IsHyperbolicDelaunay`.

## Formalization notes

- In `Delaunay.tex` (`arXiv:2208.04304v1`), line 132 displays
  $\sinh(l^h_{ij}/2) = e^{(u^h_i + u^h_j)/2} \sinh(l^{h\prime}_{ij}/2)$ for $l^{h\prime} = u^h *^h
  l^h$ (mirroring line 71 for $l' = u * l$), whereas Lemma `\label{Ehconf}` (line 191), Lemma
  `\label{hmp}` (lines 218–220), Lemma `\label{grad estimate}` (line 254), and Lemma
  `\label{key estimate}` (line 271) all use the forward scaling convention
  $\sinh(l^{h\prime}_{ij}/2) = e^{(u^h_i + u^h_j)/2} \sinh(l^h_{ij}/2)$. We consistently adopt the
  forward convention in `hyperbolicConformalScale` matching all downstream lemmas and proofs.
- On line 133 (`arXiv:2208.04304v1`), the hyperbolic Delaunay condition is stated via the Euclidean
  circumscribed circle $C$ of an embedded Poincaré triangle $\triangle ijk$ in $\mathbb{D}$, while
  line 217 invokes invariance under the hyperbolic isometry group to center vertex $i$ at $0$. When
  $C \not\subset \mathbb{D}$, a disc Möbius map whose pole $1/\overline{a}$ lies inside
  $\mathrm{int}(C)$ swaps the Euclidean interior and exterior of $C$. Defining
  `IsHyperbolicDelaunay` via `mobiusCenteredMetric` gives exact invariance under
  `PoincareDisc ≃ᵢ PoincareDisc` (`IsHyperbolicDelaunay.comp_isometryEquiv`), and agrees with the
  Euclidean circumdisk and opposite-angle criteria under the centering/orientation hypotheses in
  `HyperbolicOneRing.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti TauCeti.Green
open scoped ComplexConjugate Real

/-! ### 1. Curvature `-1` Poincaré Disc Distance and Half-Distance Identity -/

section PoincareDistance

/-- Curvature `-1` Poincaré hyperbolic distance on the open unit disc in `ℂ`, equal to
`2 * TauCeti.hyperbolicDist z w`. -/
noncomputable def poincareDist (z w : ℂ) : ℝ :=
  2 * hyperbolicDist z w

lemma poincareDist_def (z w : ℂ) : poincareDist z w = 2 * hyperbolicDist z w := rfl

@[simp, grind =] lemma poincareDist_apply (z w : ℂ) :
    poincareDist z w = 2 * hyperbolicDist z w := rfl

lemma poincareDist_comm (z w : ℂ) : poincareDist z w = poincareDist w z := by
  rw [poincareDist_def, poincareDist_def, hyperbolicDist_comm]

@[grind =] lemma poincareDist_self (z : ℂ) : poincareDist z z = 0 := by simp

lemma poincareDist_nonneg (z w : ℂ) : 0 ≤ poincareDist z w := by
  rw [poincareDist_def]; exact mul_nonneg two_pos.le (hyperbolicDist_nonneg z w)

lemma poincareDist_eq_zero_iff_of_mem_ball {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : poincareDist z w = 0 ↔ z = w := by
  rw [poincareDist_def, mul_eq_zero, or_iff_right two_ne_zero,
    hyperbolicDist_eq_zero_iff_of_mem_ball hz hw]

lemma poincareDist_pos_of_ne {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hne : z ≠ w) :
    0 < poincareDist z w := by
  refine lt_of_le_of_ne (poincareDist_nonneg z w) fun h0 ↦ hne ?_
  exact (poincareDist_eq_zero_iff_of_mem_ball (mem_ball_zero_iff.mpr hz)
    (mem_ball_zero_iff.mpr hw)).mp h0.symm

lemma poincareDist_toUnitDisc (z w : PoincareDisc) :
    poincareDist (PoincareDisc.toUnitDisc z : ℂ) (PoincareDisc.toUnitDisc w : ℂ) =
      2 * dist z w := by
  rw [poincareDist_def, PoincareDisc.dist_eq]

/-- Exact half-distance identity in the curvature `-1` Poincaré disc: for `‖z‖ < 1` and `‖w‖ < 1`,
`sinh (poincareDist z w / 2) = ‖z - w‖ / √((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2))`. -/
theorem sinh_half_poincareDist_eq {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Real.sinh (poincareDist z w / 2) =
      ‖z - w‖ / Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) := by
  have hdiv : poincareDist z w / 2 = hyperbolicDist z w := by rw [poincareDist_def]; ring
  rw [hdiv, hyperbolicDist_def]
  set p : ℝ := pseudoHyperbolicExpr z w
  have hp0 : 0 ≤ p := pseudoHyperbolicExpr_nonneg z w
  have hp1 : p < 1 := pseudoHyperbolicExpr_lt_one_of_norm_lt_one hz hw
  have hs0 : 0 ≤ Real.sinh (Real.artanh p) := Real.sinh_nonneg_iff.mpr (Real.artanh_nonneg hp0)
  have htanh : Real.sinh (Real.artanh p) / Real.cosh (Real.artanh p) = p := by
    rw [← Real.tanh_eq_sinh_div_cosh, Real.tanh_artanh ⟨by linarith, hp1⟩]
  have hsq_p : 1 - p ^ 2 > 0 := by nlinarith
  have hs_sq : Real.sinh (Real.artanh p) ^ 2 = p ^ 2 / (1 - p ^ 2) := by
    have hch : Real.cosh (Real.artanh p) ^ 2 = Real.sinh (Real.artanh p) ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (Real.artanh p)]
    have hp_sq : p ^ 2 = Real.sinh (Real.artanh p) ^ 2 / (Real.sinh (Real.artanh p) ^ 2 + 1) := by
      conv_lhs => rw [← htanh]
      rw [div_pow, hch]
    rw [eq_div_iff hsq_p.ne', hp_sq]
    have hc0 : Real.sinh (Real.artanh p) ^ 2 + 1 ≠ 0 := by positivity
    field_simp; ring
  have hs_eq : Real.sinh (Real.artanh p) = p / Real.sqrt (1 - p ^ 2) := by
    refine (sq_eq_sq₀ hs0 (div_nonneg hp0 (Real.sqrt_nonneg _))).mp ?_
    rw [hs_sq, div_pow, Real.sq_sqrt hsq_p.le]
  have hden_pos : 0 < ‖(1 : ℂ) - (starRingEnd ℂ) w * z‖ :=
    norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le hw
  have hdef : (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) =
      ‖(1 : ℂ) - (starRingEnd ℂ) w * z‖ ^ 2 - ‖z - w‖ ^ 2 :=
    (norm_sq_one_sub_conj_mul_sub_norm_sq_sub z w).symm
  have hp_eq : p = ‖z - w‖ / ‖(1 : ℂ) - (starRingEnd ℂ) w * z‖ :=
    pseudoHyperbolicExpr_eq_norm_div_norm z w
  have h1p : 1 - p ^ 2 =
      ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) / ‖(1 : ℂ) - (starRingEnd ℂ) w * z‖ ^ 2 := by
    rw [hp_eq, div_pow, one_sub_div (sq_pos_of_pos hden_pos).ne', hdef]
  have hprod_pos : 0 < (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_pos (one_sub_sq_norm_pos_of_norm_lt_one hz) (one_sub_sq_norm_pos_of_norm_lt_one hw)
  rw [hs_eq, h1p, hp_eq, Real.sqrt_div hprod_pos.le, Real.sqrt_sq hden_pos.le,
    div_div_div_cancel_right₀ hden_pos.ne']

end PoincareDistance

/-! ### 2. Hyperbolic PL Metrics, Angles, Curvature, and Hyperbolic Discrete Conformality -/

section HyperbolicDiscreteConformality

variable {V : Type*}

/-- A hyperbolic piecewise-linear (PL) metric `l : V → V → ℝ` on an abstract simplicial complex `T`
is symmetric, strictly positive on $1$-skeleton edges, and satisfies strict triangle inequalities
on all combinatorial triangles (equivalently, every combinatorial triangle realizes a nondegenerate
hyperbolic triangle in the Poincaré disc). -/
def IsHyperbolicPLMetric (T : AbstractSimplicialComplex V) (l : V → V → ℝ) : Prop :=
  (∀ i j : V, l i j = l j i) ∧ (∀ i j : V, T.oneSkeleton.Adj i j → 0 < l i j) ∧
    (∀ i j k : V, IsTriangle T i j k → l j k < l i j + l i k)

lemma isHyperbolicPLMetric_def (T : AbstractSimplicialComplex V) (l : V → V → ℝ) :
    IsHyperbolicPLMetric T l ↔
      (∀ i j : V, l i j = l j i) ∧ (∀ i j : V, T.oneSkeleton.Adj i j → 0 < l i j) ∧
        (∀ i j k : V, IsTriangle T i j k → l j k < l i j + l i k) := Iff.rfl

@[simp, grind =] lemma isHyperbolicPLMetric_iff {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} :
    IsHyperbolicPLMetric T l ↔
      (∀ i j : V, l i j = l j i) ∧ (∀ i j : V, T.oneSkeleton.Adj i j → 0 < l i j) ∧
        (∀ i j k : V, IsTriangle T i j k → l j k < l i j + l i k) := Iff.rfl

lemma isHyperbolicPLMetric_iff_isPLMetric {T : AbstractSimplicialComplex V} {l : V → V → ℝ} :
    IsHyperbolicPLMetric T l ↔ IsPLMetric T l := Iff.rfl

lemma IsHyperbolicPLMetric.symm {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsHyperbolicPLMetric T l) (i j : V) : l i j = l j i := hl.1 i j

lemma IsHyperbolicPLMetric.pos_of_adj {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsHyperbolicPLMetric T l) {i j : V} (h : T.oneSkeleton.Adj i j) : 0 < l i j :=
  hl.2.1 i j h

lemma IsHyperbolicPLMetric.triangle_ineq {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsHyperbolicPLMetric T l) {i j k : V} (h : IsTriangle T i j k) :
    l j k < l i j + l i k := hl.2.2 i j k h

lemma IsHyperbolicPLMetric.pos_12 {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsHyperbolicPLMetric T l) {i j k : V} (h : IsTriangle T i j k) : 0 < l i j :=
  hl.pos_of_adj h.adj_12

lemma IsHyperbolicPLMetric.pos_13 {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsHyperbolicPLMetric T l) {i j k : V} (h : IsTriangle T i j k) : 0 < l i k :=
  hl.pos_of_adj h.adj_13

lemma IsHyperbolicPLMetric.pos_23 {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsHyperbolicPLMetric T l) {i j k : V} (h : IsTriangle T i j k) : 0 < l j k :=
  hl.pos_of_adj h.adj_23

private lemma cosh_sub_cosh_eq_two_sinh_mul_sinh (y x : ℝ) :
    Real.cosh y - Real.cosh x = 2 * Real.sinh ((y + x) / 2) * Real.sinh ((y - x) / 2) := by
  have h1 := Real.cosh_add ((y + x) / 2) ((y - x) / 2)
  have h2 := Real.cosh_sub ((y + x) / 2) ((y - x) / 2)
  rw [show (y + x) / 2 + (y - x) / 2 = y by ring] at h1
  rw [show (y + x) / 2 - (y - x) / 2 = x by ring] at h2
  linarith

private lemma cosh_ratio_mem_Ioo_iff_triangle_ineq {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (Real.cosh c * Real.cosh b - Real.cosh a) / (Real.sinh c * Real.sinh b) ∈
        Set.Ioo (-1 : ℝ) 1 ↔
      a < c + b ∧ c < a + b ∧ b < a + c := by
  have hsc : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hden : 0 < Real.sinh c * Real.sinh b := mul_pos hsc hsb
  rw [Set.mem_Ioo, lt_div_iff₀ hden, div_lt_iff₀ hden]
  have hlow : -1 * (Real.sinh c * Real.sinh b) < Real.cosh c * Real.cosh b - Real.cosh a ↔
      a < c + b := by
    have hsub : Real.cosh (c + b) - Real.cosh a =
        Real.cosh c * Real.cosh b + Real.sinh c * Real.sinh b - Real.cosh a := by
      rw [Real.cosh_add]
    have hiff : -1 * (Real.sinh c * Real.sinh b) < Real.cosh c * Real.cosh b - Real.cosh a ↔
        0 < Real.cosh (c + b) - Real.cosh a := by rw [hsub]; constructor <;> intro <;> linarith
    rw [hiff, cosh_sub_cosh_eq_two_sinh_mul_sinh]
    have hsum : 0 < 2 * Real.sinh ((c + b + a) / 2) :=
      mul_pos two_pos (Real.sinh_pos_iff.mpr (by linarith))
    rw [mul_pos_iff_of_pos_left hsum, Real.sinh_pos_iff]
    constructor <;> intro <;> linarith
  have hhigh : Real.cosh c * Real.cosh b - Real.cosh a < 1 * (Real.sinh c * Real.sinh b) ↔
      c < a + b ∧ b < a + c := by
    have hsub : Real.cosh a - Real.cosh (c - b) =
        Real.cosh a - (Real.cosh c * Real.cosh b - Real.sinh c * Real.sinh b) := by
      rw [Real.cosh_sub]
    have hiff : Real.cosh c * Real.cosh b - Real.cosh a < 1 * (Real.sinh c * Real.sinh b) ↔
        0 < Real.cosh a - Real.cosh (c - b) := by rw [hsub]; constructor <;> intro <;> linarith
    rw [hiff, cosh_sub_cosh_eq_two_sinh_mul_sinh]
    constructor
    · intro hpos
      have hu : 0 < (a + (c - b)) / 2 := by
        by_contra hle; push Not at hle
        have hv : 0 < (a - (c - b)) / 2 := by linarith
        have hsu : Real.sinh ((a + (c - b)) / 2) ≤ 0 := Real.sinh_nonpos_iff.mpr hle
        have hsv : 0 < Real.sinh ((a - (c - b)) / 2) := Real.sinh_pos_iff.mpr hv
        linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos two_pos.le hsu)
          hsv.le]
      have hv : 0 < (a - (c - b)) / 2 := by
        by_contra hle; push Not at hle
        have hsu : 0 < Real.sinh ((a + (c - b)) / 2) := Real.sinh_pos_iff.mpr hu
        have hsv : Real.sinh ((a - (c - b)) / 2) ≤ 0 := Real.sinh_nonpos_iff.mpr hle
        linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos hsu).le hsv]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact mul_pos (mul_pos two_pos (Real.sinh_pos_iff.mpr (by linarith)))
        (Real.sinh_pos_iff.mpr (by linarith))
  rw [hlow, hhigh]

/-- Characterization of `IsHyperbolicPLMetric` via the hyperbolic law of cosines: a symmetric
positive edge-length function is a hyperbolic PL metric if and only if on every combinatorial
triangle `{i, j, k}` the hyperbolic cosine-law ratio lies strictly in `(-1, 1)`. -/
theorem isHyperbolicPLMetric_iff_cosh_ratio_mem_Ioo {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} :
    IsHyperbolicPLMetric T l ↔
      (∀ i j : V, l i j = l j i) ∧ (∀ i j : V, T.oneSkeleton.Adj i j → 0 < l i j) ∧
        (∀ i j k : V, IsTriangle T i j k →
          (Real.cosh (l i j) * Real.cosh (l i k) - Real.cosh (l j k)) /
            (Real.sinh (l i j) * Real.sinh (l i k)) ∈ Set.Ioo (-1 : ℝ) 1) := by
  rw [isHyperbolicPLMetric_iff]
  refine and_congr_right fun hsymm ↦ and_congr_right fun hpos ↦ ⟨fun htri i j k h ↦ ?_,
    fun hrat i j k h ↦ ?_⟩
  · rw [cosh_ratio_mem_Ioo_iff_triangle_ineq (hpos j k h.adj_23) (hpos i k h.adj_13)
      (hpos i j h.adj_12)]
    refine ⟨htri i j k h, ?_, ?_⟩
    · have h' := htri k i j h.rot'
      rw [hsymm k i, hsymm k j, add_comm] at h'
      exact h'
    · have h' := htri j i k h.swap_12
      rw [hsymm j i, add_comm] at h'
      exact h'
  · exact ((cosh_ratio_mem_Ioo_iff_triangle_ineq (hpos j k h.adj_23) (hpos i k h.adj_13)
      (hpos i j h.adj_12)).mp (hrat i j k h)).1

/-- Characterization of `IsHyperbolicPLMetric` via strict positivity of the hyperbolic Gram
determinant `1 + 2 cosh(l_{ij}) cosh(l_{ik}) cosh(l_{jk}) - cosh²(l_{ij}) - cosh²(l_{ik}) -
cosh²(l_{jk}) > 0` on every combinatorial triangle. -/
theorem isHyperbolicPLMetric_iff_hyperGram_pos {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} :
    IsHyperbolicPLMetric T l ↔
      (∀ i j : V, l i j = l j i) ∧ (∀ i j : V, T.oneSkeleton.Adj i j → 0 < l i j) ∧
        (∀ i j k : V, IsTriangle T i j k →
          0 < 1 + 2 * Real.cosh (l i j) * Real.cosh (l i k) * Real.cosh (l j k) -
            Real.cosh (l i j) ^ 2 - Real.cosh (l i k) ^ 2 - Real.cosh (l j k) ^ 2) := by
  rw [isHyperbolicPLMetric_iff_cosh_ratio_mem_Ioo]
  refine and_congr_right fun _ ↦ and_congr_right fun hpos ↦ forall₃_congr fun i j k ↦
    imp_congr_right fun h ↦ ?_
  have hsc : 0 < Real.sinh (l i j) := Real.sinh_pos_iff.mpr (hpos i j h.adj_12)
  have hsb : 0 < Real.sinh (l i k) := Real.sinh_pos_iff.mpr (hpos i k h.adj_13)
  have hden : 0 < Real.sinh (l i j) * Real.sinh (l i k) := mul_pos hsc hsb
  set R := (Real.cosh (l i j) * Real.cosh (l i k) - Real.cosh (l j k)) /
    (Real.sinh (l i j) * Real.sinh (l i k))
  have hid : 1 - R ^ 2 =
      (1 + 2 * Real.cosh (l i j) * Real.cosh (l i k) * Real.cosh (l j k) -
        Real.cosh (l i j) ^ 2 - Real.cosh (l i k) ^ 2 - Real.cosh (l j k) ^ 2) /
      (Real.sinh (l i j) * Real.sinh (l i k)) ^ 2 := by
    have h1 := Real.cosh_sq_sub_sinh_sq (l i j)
    have h2 := Real.cosh_sq_sub_sinh_sq (l i k)
    dsimp only [R]
    rw [div_pow, one_sub_div (pow_pos hden 2).ne']
    congr 1
    linear_combination -(Real.cosh (l i k) ^ 2 - 1) * h1 - Real.sinh (l i j) ^ 2 * h2
  rw [Set.mem_Ioo]
  have hR_iff : (-1 < R ∧ R < 1) ↔ 0 < 1 - R ^ 2 :=
    ⟨fun ⟨h1, h2⟩ ↦ by nlinarith, fun hsq ↦ ⟨by nlinarith [sq_nonneg (R + 1)],
      by nlinarith [sq_nonneg (R - 1)]⟩⟩
  rw [hR_iff, hid, div_pos_iff_of_pos_right (pow_pos hden 2)]

/-- Interior angle at vertex `i` opposite edge `(j, k)` under edge-length function `l`, defined via
the curvature `-1` hyperbolic law of cosines. -/
noncomputable def hyperbolicAngle (l : V → V → ℝ) (i j k : V) : ℝ :=
  Real.arccos ((Real.cosh (l i j) * Real.cosh (l i k) - Real.cosh (l j k)) /
    (Real.sinh (l i j) * Real.sinh (l i k)))

lemma hyperbolicAngle_def (l : V → V → ℝ) (i j k : V) :
    hyperbolicAngle l i j k =
      Real.arccos ((Real.cosh (l i j) * Real.cosh (l i k) - Real.cosh (l j k)) /
        (Real.sinh (l i j) * Real.sinh (l i k))) := rfl

@[simp, grind =] lemma hyperbolicAngle_apply (l : V → V → ℝ) (i j k : V) :
    hyperbolicAngle l i j k =
      Real.arccos ((Real.cosh (l i j) * Real.cosh (l i k) - Real.cosh (l j k)) /
        (Real.sinh (l i j) * Real.sinh (l i k))) := rfl

lemma hyperbolicAngle_swap {l : V → V → ℝ} {i j k : V} (hjk : l j k = l k j) :
    hyperbolicAngle l i j k = hyperbolicAngle l i k j := by
  rw [hyperbolicAngle_def, hyperbolicAngle_def, hjk, mul_comm (Real.cosh (l i j)),
    mul_comm (Real.sinh (l i j))]

lemma IsHyperbolicPLMetric.cos_hyperbolicAngle {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl : IsHyperbolicPLMetric T l) {i j k : V} (htri : IsTriangle T i j k) :
    Real.cos (hyperbolicAngle l i j k) =
      (Real.cosh (l i j) * Real.cosh (l i k) - Real.cosh (l j k)) /
        (Real.sinh (l i j) * Real.sinh (l i k)) := by
  have hmem := (isHyperbolicPLMetric_iff_cosh_ratio_mem_Ioo.mp hl).2.2 i j k htri
  exact Real.cos_arccos hmem.1.le hmem.2.le

lemma IsHyperbolicPLMetric.hyperbolicAngle_pos {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl : IsHyperbolicPLMetric T l) {i j k : V} (htri : IsTriangle T i j k) :
    0 < hyperbolicAngle l i j k := by
  have hmem := (isHyperbolicPLMetric_iff_cosh_ratio_mem_Ioo.mp hl).2.2 i j k htri
  exact Real.arccos_pos.mpr hmem.2

lemma IsHyperbolicPLMetric.hyperbolicAngle_lt_pi {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl : IsHyperbolicPLMetric T l) {i j k : V} (htri : IsTriangle T i j k) :
    hyperbolicAngle l i j k < Real.pi := by
  have hmem := (isHyperbolicPLMetric_iff_cosh_ratio_mem_Ioo.mp hl).2.2 i j k htri
  exact Real.arccos_lt_pi.mpr hmem.1

private lemma real_tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

/-- Every combinatorial triangle `{i, j, k}` of a hyperbolic PL metric `(T, l)` can be realized in
`TauCeti.PoincareDisc` by a positively oriented nondegenerate triple `(z_i, z_j, z_k)` whose
curvature `-1` Poincaré distances match `l i j`, `l i k`, and `l j k`. -/
theorem IsHyperbolicPLMetric.exists_poincareDisc_triangle {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl : IsHyperbolicPLMetric T l) {i j k : V} (htri : IsTriangle T i j k) :
    ∃ z_i z_j z_k : PoincareDisc,
      0 < triangleDet (PoincareDisc.toUnitDisc z_i : ℂ) (PoincareDisc.toUnitDisc z_j : ℂ)
        (PoincareDisc.toUnitDisc z_k : ℂ) ∧
      poincareDist (PoincareDisc.toUnitDisc z_i : ℂ) (PoincareDisc.toUnitDisc z_j : ℂ) = l i j ∧
      poincareDist (PoincareDisc.toUnitDisc z_i : ℂ) (PoincareDisc.toUnitDisc z_k : ℂ) = l i k ∧
      poincareDist (PoincareDisc.toUnitDisc z_j : ℂ) (PoincareDisc.toUnitDisc z_k : ℂ) = l j k := by
  set c := l i j
  set b := l i k
  set a := l j k
  have hc : 0 < c := hl.pos_12 htri
  have hb : 0 < b := hl.pos_13 htri
  have ha : 0 < a := hl.pos_23 htri
  set θ := hyperbolicAngle l i j k
  have hθ0 : 0 < θ := hl.hyperbolicAngle_pos htri
  have hθπ : θ < Real.pi := hl.hyperbolicAngle_lt_pi htri
  have hcosθ : Real.cos θ =
      (Real.cosh c * Real.cosh b - Real.cosh a) / (Real.sinh c * Real.sinh b) :=
    hl.cos_hyperbolicAngle htri
  let u_θ : Circle := ⟨Complex.exp (↑θ * Complex.I),
    mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)⟩
  let z_i : PoincareDisc := Complex.UnitDisc.toPoincare 0
  let z_j : PoincareDisc := PoincareDisc.radialGeodesic 1 (c / 2)
  let z_k : PoincareDisc := PoincareDisc.radialGeodesic u_θ (b / 2)
  refine ⟨z_i, z_j, z_k, ?_, ?_, ?_, ?_⟩
  · have hzi : (PoincareDisc.toUnitDisc z_i : ℂ) = 0 := by simp [z_i]
    have hzj : (PoincareDisc.toUnitDisc z_j : ℂ) = (Real.tanh (c / 2) : ℂ) := by
      simp [z_j]
    have hzk : (PoincareDisc.toUnitDisc z_k : ℂ) =
        Complex.exp (↑θ * Complex.I) * (Real.tanh (b / 2) : ℂ) := by
      rw [PoincareDisc.coe_radialGeodesic]
    rw [hzi, hzj, hzk, triangleDet_def]
    simp only [sub_zero, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_zero]
    have htc : 0 < Real.tanh (c / 2) := real_tanh_pos_of_pos (by linarith)
    have htb : 0 < Real.tanh (b / 2) := real_tanh_pos_of_pos (by linarith)
    have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    nlinarith [mul_pos htc (mul_pos htb hsθ)]
  · rw [poincareDist_toUnitDisc]
    have h0 : z_i = PoincareDisc.radialGeodesic 1 0 := by simp [z_i]
    rw [h0, (PoincareDisc.isometry_radialGeodesic 1).dist_eq, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos (half_pos hc)]
    ring
  · rw [poincareDist_toUnitDisc]
    have h0 : z_i = PoincareDisc.radialGeodesic u_θ 0 := by simp [z_i]
    rw [h0, (PoincareDisc.isometry_radialGeodesic u_θ).dist_eq, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos (half_pos hb)]
    ring
  · set w_j : ℂ := (PoincareDisc.toUnitDisc z_j : ℂ)
    set w_k : ℂ := (PoincareDisc.toUnitDisc z_k : ℂ)
    have hwj_lt : ‖w_j‖ < 1 := (PoincareDisc.toUnitDisc z_j).norm_lt_one
    have hwk_lt : ‖w_k‖ < 1 := (PoincareDisc.toUnitDisc z_k).norm_lt_one
    have hwj_eq : w_j = (Real.tanh (c / 2) : ℂ) := by simp [w_j, z_j]
    have hwk_eq : w_k = Complex.exp (↑θ * Complex.I) * (Real.tanh (b / 2) : ℂ) := by
      change (PoincareDisc.toUnitDisc (PoincareDisc.radialGeodesic u_θ (b / 2)) : ℂ) = _
      rw [PoincareDisc.coe_radialGeodesic]
    have htc_nn : 0 ≤ Real.tanh (c / 2) := (real_tanh_pos_of_pos (half_pos hc)).le
    have htb_nn : 0 ≤ Real.tanh (b / 2) := (real_tanh_pos_of_pos (half_pos hb)).le
    have hwj_norm : ‖w_j‖ = Real.tanh (c / 2) := by
      rw [hwj_eq, Complex.norm_real, Real.norm_of_nonneg htc_nn]
    have hwk_norm : ‖w_k‖ = Real.tanh (b / 2) := by
      rw [hwk_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg htb_nn]
    have h1_c : 1 - Real.tanh (c / 2) ^ 2 = 1 / Real.cosh (c / 2) ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_pos (Real.cosh_pos _) 2).ne']
      congr 1; exact Real.cosh_sq_sub_sinh_sq (c / 2)
    have h1_b : 1 - Real.tanh (b / 2) ^ 2 = 1 / Real.cosh (b / 2) ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_pos (Real.cosh_pos _) 2).ne']
      congr 1; exact Real.cosh_sq_sub_sinh_sq (b / 2)
    have hdiff_sq : ‖w_j - w_k‖ ^ 2 =
        Real.tanh (c / 2) ^ 2 + Real.tanh (b / 2) ^ 2 -
          2 * Real.tanh (c / 2) * Real.tanh (b / 2) * Real.cos θ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hwj_eq, hwk_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, mul_zero, sub_zero]
      linear_combination Real.tanh (b / 2) ^ 2 * Real.sin_sq_add_cos_sq θ
    have hsin_eq := sinh_half_poincareDist_eq hwj_lt hwk_lt
    have hprod_pos : 0 < (1 - ‖w_j‖ ^ 2) * (1 - ‖w_k‖ ^ 2) :=
      mul_pos (one_sub_sq_norm_pos_of_norm_lt_one hwj_lt)
        (one_sub_sq_norm_pos_of_norm_lt_one hwk_lt)
    have hsinh_sq : Real.sinh (poincareDist w_j w_k / 2) ^ 2 = Real.sinh (a / 2) ^ 2 := by
      rw [hsin_eq, div_pow, Real.sq_sqrt hprod_pos.le, hwj_norm, hwk_norm, hdiff_sq, h1_c, h1_b]
      have hcc_ne : Real.cosh (c / 2) ≠ 0 := (Real.cosh_pos _).ne'
      have hcb_ne : Real.cosh (b / 2) ≠ 0 := (Real.cosh_pos _).ne'
      have hsc_ne : Real.sinh c ≠ 0 := (Real.sinh_pos_iff.mpr hc).ne'
      have hsb_ne : Real.sinh b ≠ 0 := (Real.sinh_pos_iff.mpr hb).ne'
      have hcos_prod : Real.sinh c * Real.sinh b * Real.cos θ =
          Real.cosh c * Real.cosh b - Real.cosh a := by
        rw [hcosθ]; field_simp
      have hsc2 : Real.sinh c = 2 * Real.sinh (c / 2) * Real.cosh (c / 2) := by
        conv_lhs => rw [show c = 2 * (c / 2) by ring]
        exact Real.sinh_two_mul (c / 2)
      have hsb2 : Real.sinh b = 2 * Real.sinh (b / 2) * Real.cosh (b / 2) := by
        conv_lhs => rw [show b = 2 * (b / 2) by ring]
        exact Real.sinh_two_mul (b / 2)
      have hcc2 : Real.cosh c = 2 * Real.sinh (c / 2) ^ 2 + 1 := by
        conv_lhs => rw [show c = 2 * (c / 2) by ring]
        rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq (c / 2)]
      have hcb2 : Real.cosh b = 2 * Real.sinh (b / 2) ^ 2 + 1 := by
        conv_lhs => rw [show b = 2 * (b / 2) by ring]
        rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq (b / 2)]
      have hca2 : Real.cosh a = 2 * Real.sinh (a / 2) ^ 2 + 1 := by
        conv_lhs => rw [show a = 2 * (a / 2) by ring]
        rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq (a / 2)]
      rw [hsc2, hsb2, hcc2, hcb2, hca2] at hcos_prod
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
      have hId_c := Real.cosh_sq_sub_sinh_sq (c / 2)
      have hId_b := Real.cosh_sq_sub_sinh_sq (b / 2)
      field_simp
      linear_combination -(1 / 2 : ℝ) * hcos_prod + Real.sinh (b / 2) ^ 2 * hId_c +
        Real.sinh (c / 2) ^ 2 * hId_b
    have hs_lhs : 0 ≤ Real.sinh (poincareDist w_j w_k / 2) :=
      Real.sinh_nonneg_iff.mpr (by linarith [poincareDist_nonneg w_j w_k])
    have hs_rhs : 0 ≤ Real.sinh (a / 2) := Real.sinh_nonneg_iff.mpr (half_pos ha).le
    have hs_eq := (sq_eq_sq₀ hs_lhs hs_rhs).mp hsinh_sq
    linarith [Real.sinh_injective hs_eq]

/-- Discrete hyperbolic curvature at vertex `i : V`:
`2 * π - (1 / 2) * ∑ᶠ p : V × V, if IsTriangle T i p.1 p.2 then hyperbolicAngle l i p.1 p.2 else 0`
(accounting for both ordered pairs `(j, k)` and `(k, j)` of each incident triangle). -/
noncomputable def hyperbolicCurvature (T : AbstractSimplicialComplex V)
    (l : V → V → ℝ) (i : V) : ℝ :=
  let _ := Classical.propDecidable
  2 * Real.pi - (1 / 2 : ℝ) * ∑ᶠ p : V × V,
    if IsTriangle T i p.1 p.2 then hyperbolicAngle l i p.1 p.2 else 0

lemma hyperbolicCurvature_def (T : AbstractSimplicialComplex V) (l : V → V → ℝ) (i : V) :
    hyperbolicCurvature T l i =
      let _ := Classical.propDecidable
      2 * Real.pi - (1 / 2 : ℝ) * ∑ᶠ p : V × V,
        if IsTriangle T i p.1 p.2 then hyperbolicAngle l i p.1 p.2 else 0 := rfl

@[simp, grind =] lemma hyperbolicCurvature_apply (T : AbstractSimplicialComplex V)
    (l : V → V → ℝ) (i : V) :
    hyperbolicCurvature T l i =
      let _ := Classical.propDecidable
      2 * Real.pi - (1 / 2 : ℝ) * ∑ᶠ p : V × V,
        if IsTriangle T i p.1 p.2 then hyperbolicAngle l i p.1 p.2 else 0 := rfl

lemma hyperbolicCurvature_eq_finsum_subtype (T : AbstractSimplicialComplex V)
    (l : V → V → ℝ) (i : V) :
    hyperbolicCurvature T l i =
      2 * Real.pi - (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2},
        hyperbolicAngle l i p.1.1 p.1.2 := by
  classical
  rw [hyperbolicCurvature_def]
  let s : Set (V × V) := {p : V × V | IsTriangle T i p.1 p.2}
  let f : V × V → ℝ := fun p ↦ hyperbolicAngle l i p.1 p.2
  have h1 : (∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2}, f p.1) = ∑ᶠ p ∈ s, f p :=
    finsum_set_coe_eq_finsum_mem s
  rw [h1, finsum_mem_def]
  congr 2

/-- Cyclic enumeration formula for `hyperbolicCurvature` at an interior vertex `i`. -/
theorem hyperbolicCurvature_eq_two_pi_sub_sum_cyclic {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl_symm : ∀ a b, l a b = l b a) {i : V} {m : ℕ} (hm : 3 ≤ m)
    (c : Fin m → V) (hc_inj : Function.Injective c)
    (hverts : (T.vertexLink i).vertices = Set.range c)
    (hadj : ∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s) :
    hyperbolicCurvature T l i =
      2 * Real.pi - ∑ r : Fin m, hyperbolicAngle l i (c r) (c (cycNext (by omega) r)) := by
  classical
  rw [hyperbolicCurvature_eq_finsum_subtype]
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0
  have htri_fwd (r : Fin m) : IsTriangle T i (c r) (c (nxt r)) :=
    vertexLink_oneSkeleton_adj_iff_isTriangle.mp
      ((hadj r (nxt r)).mpr ((cycAdj_iff_eq_next_or_prev hm0 r (nxt r)).mpr (Or.inl rfl)))
  have hmem (p : {p : V × V // IsTriangle T i p.1 p.2}) :
      (∃ r : Fin m, p.1 = (c r, c (nxt r))) ∨ (∃ r : Fin m, p.1 = (c (nxt r), c r)) := by
    have hp := vertexLink_oneSkeleton_adj_iff_isTriangle.mpr p.2
    obtain ⟨r, hr⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hp.symm
    obtain ⟨s, hs⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hp
    rcases (cycAdj_iff_eq_next_or_prev hm0 r s).mp ((hadj r s).mp (hr ▸ hs ▸ hp)) with rfl | rfl
    · exact Or.inl ⟨r, Prod.ext hr.symm hs.symm⟩
    · exact Or.inr ⟨cycPrev hm0 r, Prod.ext (by dsimp only [nxt]; rw [cycNext_cycPrev, hr])
        hs.symm⟩
  have hdisj (r s : Fin m) (heq : (c r, c (nxt r)) = (c (nxt s), c s)) : False :=
    cycPrev_ne_cycNext hm s <| by
      have h1 := hc_inj (congrArg Prod.fst heq); have h2 := hc_inj (congrArg Prod.snd heq)
      dsimp only [nxt] at h1 h2; rw [← h1, ← h2, cycPrev_cycNext]
  let e : Fin m ⊕ Fin m ≃ {p : V × V // IsTriangle T i p.1 p.2} :=
    ⟨Sum.elim (fun r ↦ ⟨(c r, c (nxt r)), htri_fwd r⟩) (fun r ↦ ⟨(c (nxt r), c r),
      (htri_fwd r).swap_23⟩), fun p ↦ if h : ∃ r : Fin m, p.1 = (c r, c (nxt r)) then
      Sum.inl h.choose else Sum.inr ((hmem p).resolve_left h).choose, fun x ↦ by
      rcases x with r | r <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs with hex
      · exact congrArg Sum.inl (hc_inj (congrArg Prod.fst hex.choose_spec).symm)
      · exact absurd ⟨r, rfl⟩ hex
      · exact absurd hex.choose_spec.symm (hdisj _ r)
      · exact congrArg Sum.inr (hc_inj (congrArg Prod.snd ((hmem ⟨(c (nxt r), c r),
          (htri_fwd r).swap_23⟩).resolve_left hex).choose_spec).symm),
     fun p ↦ Subtype.ext <| by dsimp only; split_ifs with h <;> [exact h.choose_spec.symm;
      exact ((hmem p).resolve_left h).choose_spec.symm]⟩
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, e]
  rw [show (∑ r : Fin m, hyperbolicAngle l i (c (nxt r)) (c r)) =
      ∑ r : Fin m, hyperbolicAngle l i (c r) (c (nxt r)) from
    Finset.sum_congr rfl fun r _ ↦ hyperbolicAngle_swap (hl_symm _ _)]
  ring

/-- Hyperbolic vertex-scaling conformal deformation:
`(u *_h l)(i, j) = 2 * arsinh(exp((u i + u j) / 2) * sinh(l i j / 2))`, uniquely characterized
by `sinh((u *_h l)(i, j) / 2) = exp((u i + u j) / 2) * sinh(l i j / 2)`. -/
noncomputable def hyperbolicConformalScale (u : V → ℝ) (l : V → V → ℝ) (i j : V) : ℝ :=
  2 * Real.arsinh (Real.exp ((u i + u j) / 2) * Real.sinh (l i j / 2))

lemma hyperbolicConformalScale_def (u : V → ℝ) (l : V → V → ℝ) :
    hyperbolicConformalScale u l =
      fun i j ↦ 2 * Real.arsinh (Real.exp ((u i + u j) / 2) * Real.sinh (l i j / 2)) := rfl

@[simp, grind =] lemma hyperbolicConformalScale_apply (u : V → ℝ) (l : V → V → ℝ) (i j : V) :
    hyperbolicConformalScale u l i j =
      2 * Real.arsinh (Real.exp ((u i + u j) / 2) * Real.sinh (l i j / 2)) := rfl

@[grind =] lemma sinh_half_hyperbolicConformalScale (u : V → ℝ) (l : V → V → ℝ) (i j : V) :
    Real.sinh (hyperbolicConformalScale u l i j / 2) =
      Real.exp ((u i + u j) / 2) * Real.sinh (l i j / 2) := by
  rw [hyperbolicConformalScale_apply, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]

lemma eq_hyperbolicConformalScale_iff {u : V → ℝ} {l l' : V → V → ℝ} {i j : V} :
    l' i j = hyperbolicConformalScale u l i j ↔
      Real.sinh (l' i j / 2) = Real.exp ((u i + u j) / 2) * Real.sinh (l i j / 2) := by
  constructor
  · intro h; rw [h, sinh_half_hyperbolicConformalScale]
  · intro h
    have hsin : Real.sinh (l' i j / 2) = Real.sinh (hyperbolicConformalScale u l i j / 2) := by
      rw [h, sinh_half_hyperbolicConformalScale]
    linarith [Real.sinh_injective hsin]

@[simp] lemma hyperbolicConformalScale_zero (l : V → V → ℝ) :
    hyperbolicConformalScale 0 l = l := by
  ext i j
  simp only [hyperbolicConformalScale_apply, Pi.zero_apply, add_zero, zero_div, Real.exp_zero,
    one_mul, Real.arsinh_sinh]
  ring

lemma hyperbolicConformalScale_hyperbolicConformalScale (u v : V → ℝ) (l : V → V → ℝ) :
    hyperbolicConformalScale u (hyperbolicConformalScale v l) =
      hyperbolicConformalScale (u + v) l := by
  ext i j
  rw [eq_hyperbolicConformalScale_iff, sinh_half_hyperbolicConformalScale,
    sinh_half_hyperbolicConformalScale, Pi.add_apply, Pi.add_apply, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

lemma hyperbolicConformalScale_neg_eq {u : V → ℝ} {l l' : V → V → ℝ} {a b : V}
    (h : l' a b = hyperbolicConformalScale u l a b) :
    l a b = hyperbolicConformalScale (-u) l' a b := by
  rw [eq_hyperbolicConformalScale_iff] at h ⊢
  rw [h, Pi.neg_apply, Pi.neg_apply, ← mul_assoc, ← Real.exp_add,
    show (-u a + -u b) / 2 + (u a + u b) / 2 = 0 by ring, Real.exp_zero, one_mul]

lemma hyperbolicConformalScale_symm {l : V → V → ℝ} (hl : ∀ i j, l i j = l j i) (u : V → ℝ)
    (i j : V) : hyperbolicConformalScale u l i j = hyperbolicConformalScale u l j i := by
  rw [hyperbolicConformalScale_apply, hyperbolicConformalScale_apply, add_comm (u i), hl i j]

lemma hyperbolicConformalScale_pos_iff {u : V → ℝ} {l : V → V → ℝ} {i j : V} :
    0 < hyperbolicConformalScale u l i j ↔ 0 < l i j := by
  rw [hyperbolicConformalScale_apply, mul_pos_iff_of_pos_left two_pos]
  have h1 : Real.arsinh 0 < Real.arsinh (Real.exp ((u i + u j) / 2) * Real.sinh (l i j / 2)) ↔
      0 < Real.exp ((u i + u j) / 2) * Real.sinh (l i j / 2) :=
    Real.arsinh_strictMono.lt_iff_lt
  rw [Real.arsinh_zero] at h1
  rw [h1, mul_pos_iff_of_pos_left (Real.exp_pos _), Real.sinh_pos_iff]
  constructor <;> intro <;> linarith

/-- Two edge-length functions `l, l'` on `T` are hyperbolic discretely conformal if `l'` agrees
with `hyperbolicConformalScale u l` on all $1$-skeleton edges of `T` for some conformal factor
`u : V → ℝ`. -/
def IsHyperbolicDiscretelyConformal (T : AbstractSimplicialComplex V) (l l' : V → V → ℝ) : Prop :=
  ∃ u : V → ℝ, ∀ i j : V, T.oneSkeleton.Adj i j → l' i j = hyperbolicConformalScale u l i j

lemma isHyperbolicDiscretelyConformal_def (T : AbstractSimplicialComplex V) (l l' : V → V → ℝ) :
    IsHyperbolicDiscretelyConformal T l l' ↔
      ∃ u : V → ℝ, ∀ i j : V, T.oneSkeleton.Adj i j →
        l' i j = hyperbolicConformalScale u l i j := Iff.rfl

@[simp, grind =] lemma isHyperbolicDiscretelyConformal_iff {T : AbstractSimplicialComplex V}
    {l l' : V → V → ℝ} :
    IsHyperbolicDiscretelyConformal T l l' ↔
      ∃ u : V → ℝ, ∀ i j : V, T.oneSkeleton.Adj i j →
        l' i j = hyperbolicConformalScale u l i j := Iff.rfl

lemma isHyperbolicDiscretelyConformal_iff_sinh {T : AbstractSimplicialComplex V}
    {l l' : V → V → ℝ} :
    IsHyperbolicDiscretelyConformal T l l' ↔
      ∃ u : V → ℝ, ∀ i j : V, T.oneSkeleton.Adj i j →
        Real.sinh (l' i j / 2) = Real.exp ((u i + u j) / 2) * Real.sinh (l i j / 2) := by
  simp only [isHyperbolicDiscretelyConformal_iff, eq_hyperbolicConformalScale_iff]

lemma IsHyperbolicDiscretelyConformal.refl (T : AbstractSimplicialComplex V) (l : V → V → ℝ) :
    IsHyperbolicDiscretelyConformal T l l :=
  ⟨0, fun i j _ ↦ by rw [hyperbolicConformalScale_zero]⟩

lemma IsHyperbolicDiscretelyConformal.symm {T : AbstractSimplicialComplex V} {l l' : V → V → ℝ}
    (h : IsHyperbolicDiscretelyConformal T l l') : IsHyperbolicDiscretelyConformal T l' l :=
  let ⟨u, hu⟩ := h; ⟨-u, fun i j hadj ↦ hyperbolicConformalScale_neg_eq (hu i j hadj)⟩

lemma IsHyperbolicDiscretelyConformal.trans {T : AbstractSimplicialComplex V}
    {l₁ l₂ l₃ : V → V → ℝ} (h12 : IsHyperbolicDiscretelyConformal T l₁ l₂)
    (h23 : IsHyperbolicDiscretelyConformal T l₂ l₃) :
    IsHyperbolicDiscretelyConformal T l₁ l₃ :=
  let ⟨u, hu⟩ := h12; let ⟨v, hv⟩ := h23
  ⟨v + u, fun i j hadj ↦ by
    rw [hv i j hadj, hyperbolicConformalScale_apply, hu i j hadj,
      ← hyperbolicConformalScale_apply, ← hyperbolicConformalScale_hyperbolicConformalScale]⟩

end HyperbolicDiscreteConformality

/-! ### 3. Hyperbolic Geodesic Segments, Embeddings, Induced Metric, and Delaunay Condition -/

section HyperbolicEmbeddings

variable {V : Type*}

/-- Hyperbolic geodesic segment connecting `z` and `w` in `TauCeti.PoincareDisc`, defined via
metric betweenness `{m | dist z m + dist m w = dist z w}`. -/
def poincareGeodesicSegment (z w : PoincareDisc) : Set PoincareDisc :=
  {m : PoincareDisc | dist z m + dist m w = dist z w}

lemma poincareGeodesicSegment_def (z w : PoincareDisc) :
    poincareGeodesicSegment z w = {m : PoincareDisc | dist z m + dist m w = dist z w} := rfl

@[simp, grind =] lemma mem_poincareGeodesicSegment_iff {z w m : PoincareDisc} :
    m ∈ poincareGeodesicSegment z w ↔ dist z m + dist m w = dist z w := Iff.rfl

lemma poincareGeodesicSegment_comm (z w : PoincareDisc) :
    poincareGeodesicSegment z w = poincareGeodesicSegment w z := by
  ext m; simp only [mem_poincareGeodesicSegment_iff, dist_comm, add_comm]

@[simp, grind =] lemma poincareGeodesicSegment_self (z : PoincareDisc) :
    poincareGeodesicSegment z z = {z} := by
  ext m
  simp only [mem_poincareGeodesicSegment_iff, dist_self, Set.mem_singleton_iff]
  constructor
  · intro h
    have h0 : dist z m = 0 := by linarith [dist_nonneg (x := z) (y := m), dist_comm z m]
    exact (dist_eq_zero.mp h0).symm
  · rintro rfl; simp

lemma left_mem_poincareGeodesicSegment (z w : PoincareDisc) : z ∈ poincareGeodesicSegment z w := by
  simp [mem_poincareGeodesicSegment_iff]

lemma right_mem_poincareGeodesicSegment (z w : PoincareDisc) :
    w ∈ poincareGeodesicSegment z w := by
  simp [mem_poincareGeodesicSegment_iff]

@[simp] lemma image_poincareGeodesicSegment_isometryEquiv (e : PoincareDisc ≃ᵢ PoincareDisc)
    (z w : PoincareDisc) :
    e '' poincareGeodesicSegment z w = poincareGeodesicSegment (e z) (e w) := by
  ext m
  simp only [Set.mem_image, mem_poincareGeodesicSegment_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa only [e.dist_eq] using hx
  · intro hm
    refine ⟨e.symm m, ?_, e.apply_symm_apply m⟩
    have h1 : dist z (e.symm m) = dist (e z) m := by
      rw [← e.dist_eq z (e.symm m), e.apply_symm_apply]
    have h2 : dist (e.symm m) w = dist m (e w) := by
      rw [← e.dist_eq (e.symm m) w, e.apply_symm_apply]
    rw [h1, h2, ← e.dist_eq z w]
    exact hm

lemma toUnitDisc_image_poincareGeodesicSegment_zero (w : PoincareDisc) :
    (fun p : PoincareDisc ↦ (PoincareDisc.toUnitDisc p : ℂ)) ''
        poincareGeodesicSegment (Complex.UnitDisc.toPoincare 0) w =
      segment ℝ 0 (PoincareDisc.toUnitDisc w : ℂ) := by
  ext c
  simp only [Set.mem_image, mem_poincareGeodesicSegment_iff, PoincareDisc.dist_eq,
    PoincareDisc.toUnitDisc_toPoincare, Complex.UnitDisc.coe_zero]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (hyperbolicDist_zero_add_eq_iff_of_norm_lt_one (PoincareDisc.toUnitDisc p).norm_lt_one
      (PoincareDisc.toUnitDisc w).norm_lt_one).mp hp
  · intro hc
    have hcnorm : ‖c‖ < 1 := by
      rw [segment_eq_image] at hc
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hc
      simp only [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg ht0]
      nlinarith [(PoincareDisc.toUnitDisc w).norm_lt_one,
        norm_nonneg (PoincareDisc.toUnitDisc w : ℂ)]
    refine ⟨Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk c hcnorm), ?_, rfl⟩
    exact (hyperbolicDist_zero_add_eq_iff_of_norm_lt_one hcnorm
      (PoincareDisc.toUnitDisc w).norm_lt_one).mpr hc

lemma toPoincare_zero_mem_poincareGeodesicSegment_iff (z w : PoincareDisc) :
    Complex.UnitDisc.toPoincare 0 ∈ poincareGeodesicSegment z w ↔
      (0 : ℂ) ∈ segment ℝ (PoincareDisc.toUnitDisc z : ℂ) (PoincareDisc.toUnitDisc w : ℂ) := by
  rw [mem_poincareGeodesicSegment_iff, PoincareDisc.dist_eq, PoincareDisc.dist_eq,
    PoincareDisc.dist_eq, PoincareDisc.toUnitDisc_toPoincare, Complex.UnitDisc.coe_zero]
  exact hyperbolicDist_add_zero_eq_iff_of_norm_lt_one (PoincareDisc.toUnitDisc z).norm_lt_one
    (PoincareDisc.toUnitDisc w).norm_lt_one

/-- Explicit unit-interval parametrization `t ∈ [0, 1]` of the hyperbolic geodesic segment from `z`
to `w` in `TauCeti.PoincareDisc` (`t ↦ z` at `t = 0`, `t ↦ w` at `t = 1`). -/
noncomputable def poincareGeodesicParam (z w : PoincareDisc) (t : ℝ) : PoincareDisc :=
  let v := (PoincareDisc.toUnitDisc (PoincareDisc.unitDiscMoebiusIsometryEquiv
    (PoincareDisc.toUnitDisc z) w) : ℂ)
  let u : Circle := if hv : v = 0 then 1 else
    ⟨v / (‖v‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hv)])⟩
  PoincareDisc.geodesicLine z u (t * dist z w)

lemma poincareGeodesicParam_zero (z w : PoincareDisc) :
    poincareGeodesicParam z w 0 = z := by simp [poincareGeodesicParam]

lemma poincareGeodesicParam_one (z w : PoincareDisc) :
    poincareGeodesicParam z w 1 = w := by
  dsimp only [poincareGeodesicParam]
  rw [one_mul]
  set g := PoincareDisc.unitDiscMoebiusIsometryEquiv (PoincareDisc.toUnitDisc z)
  set v : ℂ := (PoincareDisc.toUnitDisc (g w) : ℂ)
  have hdist : dist z w = dist (g w) (Complex.UnitDisc.toPoincare 0) := by
    have hgz : g z = Complex.UnitDisc.toPoincare 0 := by simp [g]
    rw [← hgz, g.dist_eq, dist_comm]
  have hnorm : ‖v‖ = Real.tanh (dist z w) := by
    rw [hdist, PoincareDisc.dist_toPoincare_zero_right]
    exact (Real.tanh_artanh ⟨by linarith [norm_nonneg v],
      (PoincareDisc.toUnitDisc (g w)).norm_lt_one⟩).symm
  have hrad : PoincareDisc.radialGeodesic (if hv : v = 0 then 1 else
      ⟨v / (‖v‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hv)])⟩) (dist z w) = g w := by
    apply PoincareDisc.toUnitDisc.injective
    apply Complex.UnitDisc.coe_injective
    rw [PoincareDisc.coe_radialGeodesic, ← hnorm]
    split_ifs with hv
    · simp only [hv, ↓reduceDIte, Circle.coe_one, one_mul, norm_zero, Complex.ofReal_zero]
      exact hv.symm
    · simp only [hv, ↓reduceDIte]
      change (v / (‖v‖ : ℂ)) * (‖v‖ : ℂ) = v
      exact div_mul_cancel₀ v (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
  rw [PoincareDisc.geodesicLine_def, hrad, IsometryEquiv.symm_apply_apply]

lemma continuous_poincareGeodesicParam (z w : PoincareDisc) :
    Continuous (poincareGeodesicParam z w) :=
  (PoincareDisc.isometry_geodesicLine z _).continuous.comp (continuous_id.mul continuous_const)

lemma dist_left_poincareGeodesicParam (z w : PoincareDisc) {t : ℝ} (ht : 0 ≤ t) :
    dist z (poincareGeodesicParam z w t) = t * dist z w := by
  dsimp only [poincareGeodesicParam]
  rw [dist_comm, PoincareDisc.dist_geodesicLine_self, abs_of_nonneg (mul_nonneg ht dist_nonneg)]

lemma poincareGeodesicParam_mem_segment (z w : PoincareDisc) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    poincareGeodesicParam z w t ∈ poincareGeodesicSegment z w := by
  rw [mem_poincareGeodesicSegment_iff]
  have h1 := dist_left_poincareGeodesicParam z w ht.1
  dsimp only [poincareGeodesicParam] at h1 ⊢
  set u : Circle := _
  have h2 : dist (PoincareDisc.geodesicLine z u (t * dist z w)) w = (1 - t) * dist z w := by
    have h1w : PoincareDisc.geodesicLine z u (1 * dist z w) = w :=
      poincareGeodesicParam_one z w
    conv_lhs => arg 2; rw [← h1w]
    rw [(PoincareDisc.isometry_geodesicLine z u).dist_eq, Real.dist_eq,
      show t * dist z w - 1 * dist z w = -((1 - t) * dist z w) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) dist_nonneg)]
  rw [h1, h2]; ring

/-- Isometry equivariance of `poincareGeodesicParam` on `[0, 1]` under any hyperbolic isometry
`e : PoincareDisc ≃ᵢ PoincareDisc`. -/
theorem isometryEquiv_poincareGeodesicParam (e : PoincareDisc ≃ᵢ PoincareDisc)
    (z w : PoincareDisc) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    e (poincareGeodesicParam z w t) = poincareGeodesicParam (e z) (e w) t := by
  have hm₁ : e (poincareGeodesicParam z w t) ∈ poincareGeodesicSegment (e z) (e w) := by
    rw [← image_poincareGeodesicSegment_isometryEquiv]
    exact ⟨_, poincareGeodesicParam_mem_segment z w ht, rfl⟩
  have hm₂ : poincareGeodesicParam (e z) (e w) t ∈ poincareGeodesicSegment (e z) (e w) :=
    poincareGeodesicParam_mem_segment (e z) (e w) ht
  rw [mem_poincareGeodesicSegment_iff] at hm₁ hm₂
  refine PoincareDisc.eq_of_dist_add_dist_eq hm₁ hm₂ ?_
  rw [e.dist_eq, dist_left_poincareGeodesicParam z w ht.1,
    dist_left_poincareGeodesicParam (e z) (e w) ht.1, e.dist_eq]

lemma image_Icc_poincareGeodesicParam (z w : PoincareDisc) :
    poincareGeodesicParam z w '' Set.Icc (0 : ℝ) 1 = poincareGeodesicSegment z w := by
  refine Set.Subset.antisymm
    (by rintro _ ⟨t, ht, rfl⟩; exact poincareGeodesicParam_mem_segment z w ht) fun m hm ↦ ?_
  rw [mem_poincareGeodesicSegment_iff] at hm
  by_cases hzw : dist z w = 0
  · have hzm : dist z m = 0 := by
      linarith [dist_nonneg (x := z) (y := m), dist_nonneg (x := m) (y := w)]
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [poincareGeodesicParam_zero, dist_eq_zero.mp hzm]
  · have hd_pos : 0 < dist z w := lt_of_le_of_ne dist_nonneg (Ne.symm hzw)
    set t : ℝ := dist z m / dist z w
    have ht0 : 0 ≤ t := div_nonneg dist_nonneg hd_pos.le
    have ht1 : t ≤ 1 := (div_le_one hd_pos).mpr (by linarith [dist_nonneg (x := m) (y := w)])
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    have hp := poincareGeodesicParam_mem_segment z w ⟨ht0, ht1⟩
    rw [mem_poincareGeodesicSegment_iff] at hp
    refine PoincareDisc.eq_of_dist_add_dist_eq hp hm ?_
    rw [dist_left_poincareGeodesicParam z w ht0, div_mul_cancel₀ _ hd_pos.ne']

lemma isCompact_poincareGeodesicSegment (z w : PoincareDisc) :
    IsCompact (poincareGeodesicSegment z w) :=
  image_Icc_poincareGeodesicParam z w ▸
    isCompact_Icc.image (continuous_poincareGeodesicParam z w)

lemma isConnected_poincareGeodesicSegment (z w : PoincareDisc) :
    IsConnected (poincareGeodesicSegment z w) :=
  image_Icc_poincareGeodesicParam z w ▸
    (isConnected_Icc zero_le_one).image _ (continuous_poincareGeodesicParam z w).continuousOn

/-- A map `φ_h : T.Realization → TauCeti.PoincareDisc` is a hyperbolic geodesic embedding if it is
a topological embedding sending every closed $1$-simplex `{i, j}` onto the hyperbolic geodesic
segment `poincareGeodesicSegment (φ_h (T.vertex i)) (φ_h (T.vertex j))`. -/
def IsHyperbolicGeodesicEmbedding (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) : Prop :=
  Topology.IsEmbedding φ_h ∧
    ∀ (i j : V) (σ : Finset V), i ≠ j → σ ∈ T → (σ : Set V) = {i, j} →
      φ_h '' closedSimplex T σ = poincareGeodesicSegment (φ_h (T.vertex i)) (φ_h (T.vertex j))

lemma isHyperbolicGeodesicEmbedding_def (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) :
    IsHyperbolicGeodesicEmbedding T φ_h ↔ Topology.IsEmbedding φ_h ∧
      ∀ (i j : V) (σ : Finset V), i ≠ j → σ ∈ T → (σ : Set V) = {i, j} →
        φ_h '' closedSimplex T σ = poincareGeodesicSegment (φ_h (T.vertex i)) (φ_h (T.vertex j)) :=
  Iff.rfl

@[simp, grind =] lemma isHyperbolicGeodesicEmbedding_iff {T : AbstractSimplicialComplex V}
    {φ_h : T.Realization → PoincareDisc} :
    IsHyperbolicGeodesicEmbedding T φ_h ↔ Topology.IsEmbedding φ_h ∧
      ∀ (i j : V) (σ : Finset V), i ≠ j → σ ∈ T → (σ : Set V) = {i, j} →
        φ_h '' closedSimplex T σ = poincareGeodesicSegment (φ_h (T.vertex i)) (φ_h (T.vertex j)) :=
  Iff.rfl

section HyperbolicGeodesicEmbeddingAPI
variable {T : AbstractSimplicialComplex V} {φ_h : T.Realization → PoincareDisc}

lemma IsHyperbolicGeodesicEmbedding.isEmbedding (hφ : IsHyperbolicGeodesicEmbedding T φ_h) :
    Topology.IsEmbedding φ_h := hφ.1

lemma IsHyperbolicGeodesicEmbedding.continuous (hφ : IsHyperbolicGeodesicEmbedding T φ_h) :
    Continuous φ_h := hφ.1.continuous

lemma IsHyperbolicGeodesicEmbedding.injective (hφ : IsHyperbolicGeodesicEmbedding T φ_h) :
    Function.Injective φ_h := hφ.1.injective

lemma IsHyperbolicGeodesicEmbedding.image_closedSimplex_edge
    (hφ : IsHyperbolicGeodesicEmbedding T φ_h) {i j : V} {σ : Finset V} (hij : i ≠ j)
    (hσ : σ ∈ T) (hσ_eq : (σ : Set V) = {i, j}) :
    φ_h '' closedSimplex T σ = poincareGeodesicSegment (φ_h (T.vertex i)) (φ_h (T.vertex j)) :=
  hφ.2 i j σ hij hσ hσ_eq

lemma IsHyperbolicGeodesicEmbedding.image_closedSimplex_pair [DecidableEq V]
    (hφ : IsHyperbolicGeodesicEmbedding T φ_h) {i j : V} (hij : i ≠ j)
    (hmem : ({i, j} : Finset V) ∈ T) :
    φ_h '' closedSimplex T {i, j} =
      poincareGeodesicSegment (φ_h (T.vertex i)) (φ_h (T.vertex j)) :=
  hφ.2 i j {i, j} hij hmem (by simp)

lemma IsHyperbolicGeodesicEmbedding.image_closedSimplex_of_adj [DecidableEq V]
    (hφ : IsHyperbolicGeodesicEmbedding T φ_h) {i j : V} (hadj : T.oneSkeleton.Adj i j) :
    φ_h '' closedSimplex T {i, j} =
      poincareGeodesicSegment (φ_h (T.vertex i)) (φ_h (T.vertex j)) := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj] at hadj
  exact hφ.image_closedSimplex_pair hadj.1 hadj.2

lemma IsHyperbolicGeodesicEmbedding.comp_isometryEquiv
    (hφ : IsHyperbolicGeodesicEmbedding T φ_h) (e : PoincareDisc ≃ᵢ PoincareDisc) :
    IsHyperbolicGeodesicEmbedding T (e ∘ φ_h) := by
  refine ⟨e.toHomeomorph.isEmbedding.comp hφ.isEmbedding, fun i j σ hij hσ hσ_eq ↦ ?_⟩
  rw [Set.image_comp, hφ.image_closedSimplex_edge hij hσ hσ_eq,
    image_poincareGeodesicSegment_isometryEquiv]
  rfl

end HyperbolicGeodesicEmbeddingAPI

/-- The curvature `-1` hyperbolic edge-length function induced on vertices of `T` by a map
`φ_h : T.Realization → TauCeti.PoincareDisc`. -/
noncomputable def inducedHyperbolicMetric (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) (i j : V) : ℝ :=
  poincareDist (PoincareDisc.toUnitDisc (φ_h (T.vertex i)) : ℂ)
    (PoincareDisc.toUnitDisc (φ_h (T.vertex j)) : ℂ)

lemma inducedHyperbolicMetric_def (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) :
    inducedHyperbolicMetric T φ_h = fun i j ↦
      poincareDist (PoincareDisc.toUnitDisc (φ_h (T.vertex i)) : ℂ)
        (PoincareDisc.toUnitDisc (φ_h (T.vertex j)) : ℂ) := rfl

@[simp, grind =] lemma inducedHyperbolicMetric_apply (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) (i j : V) :
    inducedHyperbolicMetric T φ_h i j =
      poincareDist (PoincareDisc.toUnitDisc (φ_h (T.vertex i)) : ℂ)
        (PoincareDisc.toUnitDisc (φ_h (T.vertex j)) : ℂ) := rfl

lemma inducedHyperbolicMetric_eq_two_mul_dist (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) (i j : V) :
    inducedHyperbolicMetric T φ_h i j = 2 * dist (φ_h (T.vertex i)) (φ_h (T.vertex j)) := by
  rw [inducedHyperbolicMetric_apply, poincareDist_toUnitDisc]

lemma inducedHyperbolicMetric_symm (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) (i j : V) :
    inducedHyperbolicMetric T φ_h i j = inducedHyperbolicMetric T φ_h j i :=
  poincareDist_comm _ _

@[grind =] lemma inducedHyperbolicMetric_self (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) (i : V) : inducedHyperbolicMetric T φ_h i i = 0 := by
  simp [inducedHyperbolicMetric_apply]

lemma inducedHyperbolicMetric_nonneg (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) (i j : V) : 0 ≤ inducedHyperbolicMetric T φ_h i j :=
  poincareDist_nonneg _ _

lemma inducedHyperbolicMetric_comp_isometryEquiv (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) (e : PoincareDisc ≃ᵢ PoincareDisc) :
    inducedHyperbolicMetric T (e ∘ φ_h) = inducedHyperbolicMetric T φ_h := by
  ext i j
  rw [inducedHyperbolicMetric_eq_two_mul_dist, inducedHyperbolicMetric_eq_two_mul_dist,
    Function.comp_apply, Function.comp_apply, e.dist_eq]

lemma IsHyperbolicGeodesicEmbedding.inducedHyperbolicMetric_pos_of_ne
    {T : AbstractSimplicialComplex V} {φ_h : T.Realization → PoincareDisc}
    (hφ : IsHyperbolicGeodesicEmbedding T φ_h) {i j : V} (hij : i ≠ j) :
    0 < inducedHyperbolicMetric T φ_h i j := by
  rw [inducedHyperbolicMetric_eq_two_mul_dist]
  exact mul_pos two_pos (dist_pos.mpr (hφ.injective.ne (T.vertex_injective.ne hij)))

lemma IsHyperbolicGeodesicEmbedding.inducedHyperbolicMetric_pos_of_adj
    {T : AbstractSimplicialComplex V} {φ_h : T.Realization → PoincareDisc}
    (hφ : IsHyperbolicGeodesicEmbedding T φ_h) {i j : V} (hadj : T.oneSkeleton.Adj i j) :
    0 < inducedHyperbolicMetric T φ_h i j :=
  hφ.inducedHyperbolicMetric_pos_of_ne hadj.ne

/-- The hyperbolic edge-length function induced by a hyperbolic geodesic embedding is a hyperbolic
PL metric on `T`. -/
theorem IsHyperbolicGeodesicEmbedding.isHyperbolicPLMetric_inducedHyperbolicMetric
    {T : AbstractSimplicialComplex V} {φ_h : T.Realization → PoincareDisc}
    (hφ : IsHyperbolicGeodesicEmbedding T φ_h) :
    IsHyperbolicPLMetric T (inducedHyperbolicMetric T φ_h) := by
  classical
  refine ⟨inducedHyperbolicMetric_symm T φ_h,
    fun _ _ hadj ↦ hφ.inducedHyperbolicMetric_pos_of_adj hadj, ?_⟩
  intro i j k htri
  simp only [inducedHyperbolicMetric_eq_two_mul_dist]
  have hle : dist (φ_h (T.vertex j)) (φ_h (T.vertex k)) ≤
      dist (φ_h (T.vertex i)) (φ_h (T.vertex j)) + dist (φ_h (T.vertex i)) (φ_h (T.vertex k)) := by
    rw [dist_comm (φ_h (T.vertex i)) (φ_h (T.vertex j))]
    exact dist_triangle _ _ _
  refine lt_of_le_of_ne (by linarith) fun heq ↦ ?_
  have hmem : φ_h (T.vertex i) ∈
      poincareGeodesicSegment (φ_h (T.vertex j)) (φ_h (T.vertex k)) := by
    rw [mem_poincareGeodesicSegment_iff, dist_comm (φ_h (T.vertex j)) (φ_h (T.vertex i))]
    linarith
  rw [← hφ.image_closedSimplex_of_adj htri.adj_23] at hmem
  obtain ⟨x, hx, hfx⟩ := hmem
  rw [hφ.injective hfx] at hx
  have hi := (vertex_mem_closedSimplex_iff (T := T)).mp hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  exact hi.elim htri.1 htri.2.2.1.symm

/-- Euclidean edge-length function on `ℂ` after applying the disc Möbius automorphism sending
`φ_h (T.vertex i)` to `0`. -/
noncomputable def mobiusCenteredMetric (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) (i a b : V) : ℝ :=
  let g := PoincareDisc.unitDiscMoebiusIsometryEquiv (PoincareDisc.toUnitDisc (φ_h (T.vertex i)))
  ‖(PoincareDisc.toUnitDisc (g (φ_h (T.vertex a))) : ℂ) -
    (PoincareDisc.toUnitDisc (g (φ_h (T.vertex b))) : ℂ)‖

lemma mobiusCenteredMetric_def (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) (i a b : V) :
    mobiusCenteredMetric T φ_h i a b =
      let g := PoincareDisc.unitDiscMoebiusIsometryEquiv
        (PoincareDisc.toUnitDisc (φ_h (T.vertex i)))
      ‖(PoincareDisc.toUnitDisc (g (φ_h (T.vertex a))) : ℂ) -
        (PoincareDisc.toUnitDisc (g (φ_h (T.vertex b))) : ℂ)‖ := rfl

@[simp, grind =] lemma mobiusCenteredMetric_apply (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) (i a b : V) :
    mobiusCenteredMetric T φ_h i a b =
      ‖(PoincareDisc.toUnitDisc ((PoincareDisc.unitDiscMoebiusIsometryEquiv
          (PoincareDisc.toUnitDisc (φ_h (T.vertex i)))) (φ_h (T.vertex a))) : ℂ) -
        (PoincareDisc.toUnitDisc ((PoincareDisc.unitDiscMoebiusIsometryEquiv
          (PoincareDisc.toUnitDisc (φ_h (T.vertex i)))) (φ_h (T.vertex b))) : ℂ)‖ := rfl

lemma mobiusCenteredMetric_symm (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) (i a b : V) :
    mobiusCenteredMetric T φ_h i a b = mobiusCenteredMetric T φ_h i b a :=
  norm_sub_rev _ _

lemma mobiusCenteredMetric_of_eq_zero {T : AbstractSimplicialComplex V}
    {φ_h : T.Realization → PoincareDisc} {i : V}
    (hi : φ_h (T.vertex i) = Complex.UnitDisc.toPoincare 0) (a b : V) :
    mobiusCenteredMetric T φ_h i a b =
      ‖(PoincareDisc.toUnitDisc (φ_h (T.vertex a)) : ℂ) -
        (PoincareDisc.toUnitDisc (φ_h (T.vertex b)) : ℂ)‖ := by
  simp only [mobiusCenteredMetric_apply, hi, PoincareDisc.toUnitDisc_toPoincare,
    PoincareDisc.unitDiscMoebiusIsometryEquiv_apply, Complex.UnitDisc.coe_zero,
    coe_unitDiscMoebius]
  simp

lemma mobiusCenteredMetric_comp_isometryEquiv (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) (e : PoincareDisc ≃ᵢ PoincareDisc) (i : V) :
    mobiusCenteredMetric T (e ∘ φ_h) i = mobiusCenteredMetric T φ_h i := by
  let g := PoincareDisc.unitDiscMoebiusIsometryEquiv (PoincareDisc.toUnitDisc (φ_h (T.vertex i)))
  let g' := PoincareDisc.unitDiscMoebiusIsometryEquiv
    (PoincareDisc.toUnitDisc ((e ∘ φ_h) (T.vertex i)))
  let h : PoincareDisc ≃ᵢ PoincareDisc := g.symm.trans (e.trans g')
  have hg0 : g (φ_h (T.vertex i)) = Complex.UnitDisc.toPoincare 0 := by simp [g]
  have hg'0 : g' ((e ∘ φ_h) (T.vertex i)) = Complex.UnitDisc.toPoincare 0 := by simp [g']
  have hh0 : h (Complex.UnitDisc.toPoincare 0) = Complex.UnitDisc.toPoincare 0 := by
    change g' (e (g.symm (Complex.UnitDisc.toPoincare 0))) = Complex.UnitDisc.toPoincare 0
    rw [g.symm_apply_eq.mpr hg0.symm]; exact hg'0
  have hnorm (p : PoincareDisc) :
      ‖(PoincareDisc.toUnitDisc (h p) : ℂ)‖ = ‖(PoincareDisc.toUnitDisc p : ℂ)‖ := by
    have hd : dist (h p) (Complex.UnitDisc.toPoincare 0) =
        dist p (Complex.UnitDisc.toPoincare 0) := by
      conv_lhs => rw [← hh0, h.dist_eq]
    rw [PoincareDisc.dist_toPoincare_zero_right, PoincareDisc.dist_toPoincare_zero_right] at hd
    have ht := congrArg Real.tanh hd
    rwa [Real.tanh_artanh ⟨by linarith [norm_nonneg (PoincareDisc.toUnitDisc (h p) : ℂ)],
        (PoincareDisc.toUnitDisc (h p)).norm_lt_one⟩,
      Real.tanh_artanh ⟨by linarith [norm_nonneg (PoincareDisc.toUnitDisc p : ℂ)],
        (PoincareDisc.toUnitDisc p).norm_lt_one⟩] at ht
  have hdiff (p q : PoincareDisc) :
      ‖(PoincareDisc.toUnitDisc (h p) : ℂ) - (PoincareDisc.toUnitDisc (h q) : ℂ)‖ =
        ‖(PoincareDisc.toUnitDisc p : ℂ) - (PoincareDisc.toUnitDisc q : ℂ)‖ := by
    have hd : poincareDist (PoincareDisc.toUnitDisc (h p) : ℂ) (PoincareDisc.toUnitDisc (h q) : ℂ) =
        poincareDist (PoincareDisc.toUnitDisc p : ℂ) (PoincareDisc.toUnitDisc q : ℂ) := by
      simp only [poincareDist_toUnitDisc, h.dist_eq]
    have hs := congrArg (fun x ↦ Real.sinh (x / 2)) hd
    rw [sinh_half_poincareDist_eq (PoincareDisc.toUnitDisc _).norm_lt_one
        (PoincareDisc.toUnitDisc _).norm_lt_one,
      sinh_half_poincareDist_eq (PoincareDisc.toUnitDisc _).norm_lt_one
        (PoincareDisc.toUnitDisc _).norm_lt_one, hnorm p, hnorm q] at hs
    have hden : 0 < Real.sqrt ((1 - ‖(PoincareDisc.toUnitDisc p : ℂ)‖ ^ 2) *
        (1 - ‖(PoincareDisc.toUnitDisc q : ℂ)‖ ^ 2)) :=
      Real.sqrt_pos.mpr (mul_pos
        (one_sub_sq_norm_pos_of_norm_lt_one (PoincareDisc.toUnitDisc p).norm_lt_one)
        (one_sub_sq_norm_pos_of_norm_lt_one (PoincareDisc.toUnitDisc q).norm_lt_one))
    exact (div_left_inj₀ hden.ne').mp hs
  ext a b
  have ha : h (g (φ_h (T.vertex a))) = g' ((e ∘ φ_h) (T.vertex a)) := by
    change g' (e (g.symm (g (φ_h (T.vertex a))))) = g' (e (φ_h (T.vertex a)))
    rw [g.symm_apply_apply]
  have hb : h (g (φ_h (T.vertex b))) = g' ((e ∘ φ_h) (T.vertex b)) := by
    change g' (e (g.symm (g (φ_h (T.vertex b))))) = g' (e (φ_h (T.vertex b)))
    rw [g.symm_apply_apply]
  simpa only [mobiusCenteredMetric_apply, ha, hb] using
    hdiff (g (φ_h (T.vertex a))) (g (φ_h (T.vertex b)))

/-- Conformality of the Poincaré disc metric at vertex `i`: whenever `φ_h (T.vertex i)` is distinct
from `φ_h (T.vertex j)` and `φ_h (T.vertex k)`, the hyperbolic corner angle of
`inducedHyperbolicMetric T φ_h` at `i` equals the Euclidean corner angle of
`mobiusCenteredMetric T φ_h i` at `i`. -/
theorem hyperbolicAngle_inducedHyperbolicMetric_eq_triAngle_mobiusCenteredMetric
    {T : AbstractSimplicialComplex V} {φ_h : T.Realization → PoincareDisc} {i j k : V}
    (hij : φ_h (T.vertex i) ≠ φ_h (T.vertex j))
    (hik : φ_h (T.vertex i) ≠ φ_h (T.vertex k)) :
    hyperbolicAngle (inducedHyperbolicMetric T φ_h) i j k =
      triAngle (mobiusCenteredMetric T φ_h i) i j k := by
  let g := PoincareDisc.unitDiscMoebiusIsometryEquiv (PoincareDisc.toUnitDisc (φ_h (T.vertex i)))
  have hmet : inducedHyperbolicMetric T φ_h = inducedHyperbolicMetric T (g ∘ φ_h) :=
    (inducedHyperbolicMetric_comp_isometryEquiv T φ_h g).symm
  have hg0 : g (φ_h (T.vertex i)) = Complex.UnitDisc.toPoincare 0 := by simp [g]
  set w_j : ℂ := (PoincareDisc.toUnitDisc (g (φ_h (T.vertex j))) : ℂ)
  set w_k : ℂ := (PoincareDisc.toUnitDisc (g (φ_h (T.vertex k))) : ℂ)
  have hwj_lt : ‖w_j‖ < 1 := (PoincareDisc.toUnitDisc _).norm_lt_one
  have hwk_lt : ‖w_k‖ < 1 := (PoincareDisc.toUnitDisc _).norm_lt_one
  have hwj_pos : 0 < ‖w_j‖ := norm_pos_iff.mpr fun h0 ↦ hij <| g.injective <| by
    rw [hg0]
    exact PoincareDisc.toUnitDisc.injective
      (Complex.UnitDisc.coe_injective (by simpa using h0.symm))
  have hwk_pos : 0 < ‖w_k‖ := norm_pos_iff.mpr fun h0 ↦ hik <| g.injective <| by
    rw [hg0]
    exact PoincareDisc.toUnitDisc.injective
      (Complex.UnitDisc.coe_injective (by simpa using h0.symm))
  set c := inducedHyperbolicMetric T (g ∘ φ_h) i j
  set b := inducedHyperbolicMetric T (g ∘ φ_h) i k
  set a := inducedHyperbolicMetric T (g ∘ φ_h) j k
  have hc_pos : 0 < c := by
    change 0 < inducedHyperbolicMetric T (g ∘ φ_h) i j
    rw [inducedHyperbolicMetric_eq_two_mul_dist]
    exact mul_pos two_pos (dist_pos.mpr (g.injective.ne hij))
  have hb_pos : 0 < b := by
    change 0 < inducedHyperbolicMetric T (g ∘ φ_h) i k
    rw [inducedHyperbolicMetric_eq_two_mul_dist]
    exact mul_pos two_pos (dist_pos.mpr (g.injective.ne hik))
  have hsc_half : Real.sinh (c / 2) = ‖w_j‖ / Real.sqrt (1 - ‖w_j‖ ^ 2) := by
    have h := sinh_half_poincareDist_eq (z := 0) (w := w_j) (by simp) hwj_lt
    have heq : (PoincareDisc.toUnitDisc (g (φ_h (T.vertex i))) : ℂ) = 0 := by simp [hg0]
    change Real.sinh
      (poincareDist (PoincareDisc.toUnitDisc (g (φ_h (T.vertex i))) : ℂ) w_j / 2) = _
    simpa [heq] using h
  have hsb_half : Real.sinh (b / 2) = ‖w_k‖ / Real.sqrt (1 - ‖w_k‖ ^ 2) := by
    have h := sinh_half_poincareDist_eq (z := 0) (w := w_k) (by simp) hwk_lt
    have heq : (PoincareDisc.toUnitDisc (g (φ_h (T.vertex i))) : ℂ) = 0 := by simp [hg0]
    change Real.sinh
      (poincareDist (PoincareDisc.toUnitDisc (g (φ_h (T.vertex i))) : ℂ) w_k / 2) = _
    simpa [heq] using h
  have hsa_half : Real.sinh (a / 2) =
      ‖w_j - w_k‖ / Real.sqrt ((1 - ‖w_j‖ ^ 2) * (1 - ‖w_k‖ ^ 2)) :=
    sinh_half_poincareDist_eq hwj_lt hwk_lt
  have h1j : 0 < 1 - ‖w_j‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hwj_lt
  have h1k : 0 < 1 - ‖w_k‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hwk_lt
  have hcosh_x {x r : ℝ} (hr : 0 < 1 - r ^ 2)
      (hs : Real.sinh (x / 2) = r / Real.sqrt (1 - r ^ 2)) :
      Real.cosh x = (1 + r ^ 2) / (1 - r ^ 2) := by
    have h2 : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
      conv_lhs => rw [show x = 2 * (x / 2) by ring]
      rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq (x / 2)]
    rw [h2, hs, div_pow, Real.sq_sqrt hr.le]; field_simp; ring
  have hsinh_x {x r : ℝ} (hx : 0 < x) (hr0 : 0 < r) (hr : 0 < 1 - r ^ 2)
      (hc : Real.cosh x = (1 + r ^ 2) / (1 - r ^ 2)) :
      Real.sinh x = 2 * r / (1 - r ^ 2) := by
    refine (sq_eq_sq₀ (Real.sinh_pos_iff.mpr hx).le (by positivity)).mp ?_
    have hsq : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq x]
    rw [hsq, hc]; field_simp; ring
  have hcc := hcosh_x h1j hsc_half
  have hcb := hcosh_x h1k hsb_half
  have hsc := hsinh_x hc_pos hwj_pos h1j hcc
  have hsb := hsinh_x hb_pos hwk_pos h1k hcb
  have hca : Real.cosh a =
      ((1 - ‖w_j‖ ^ 2) * (1 - ‖w_k‖ ^ 2) + 2 * ‖w_j - w_k‖ ^ 2) /
        ((1 - ‖w_j‖ ^ 2) * (1 - ‖w_k‖ ^ 2)) := by
    have h2 : Real.cosh a = 1 + 2 * Real.sinh (a / 2) ^ 2 := by
      conv_lhs => rw [show a = 2 * (a / 2) by ring]
      rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq (a / 2)]
    rw [h2, hsa_half, div_pow, Real.sq_sqrt (mul_pos h1j h1k).le]
    have hne : (1 - ‖w_j‖ ^ 2) * (1 - ‖w_k‖ ^ 2) ≠ 0 := (mul_pos h1j h1k).ne'
    field_simp
  rw [hmet, hyperbolicAngle_def, triAngle_def, triCosAngle_def]
  congr 1
  have hm_ij : mobiusCenteredMetric T φ_h i i j = ‖w_j‖ := by
    simp [mobiusCenteredMetric_apply, g, w_j]
  have hm_ik : mobiusCenteredMetric T φ_h i i k = ‖w_k‖ := by
    simp [mobiusCenteredMetric_apply, g, w_k]
  have hm_jk : mobiusCenteredMetric T φ_h i j k = ‖w_j - w_k‖ := by
    simp [mobiusCenteredMetric_apply, g, w_j, w_k]
  rw [hm_ij, hm_ik, hm_jk]
  change (Real.cosh c * Real.cosh b - Real.cosh a) / (Real.sinh c * Real.sinh b) = _
  rw [hcc, hcb, hca, hsc, hsb]
  have h1j' : 1 - ‖w_j‖ ^ 2 ≠ 0 := h1j.ne'
  have h1k' : 1 - ‖w_k‖ ^ 2 ≠ 0 := h1k.ne'
  have hwj' : ‖w_j‖ ≠ 0 := hwj_pos.ne'
  have hwk' : ‖w_k‖ ≠ 0 := hwk_pos.ne'
  field_simp; ring

/-- For any hyperbolic geodesic embedding `φ_h`, the hyperbolic vertex curvature of
`inducedHyperbolicMetric T φ_h` at `i` coincides with the Euclidean discrete vertex curvature of
`mobiusCenteredMetric T φ_h i` at `i`. -/
theorem IsHyperbolicGeodesicEmbedding.hyperbolicCurvature_eq_discreteCurvature_mobiusCenteredMetric
    {T : AbstractSimplicialComplex V} {φ_h : T.Realization → PoincareDisc}
    (hφ : IsHyperbolicGeodesicEmbedding T φ_h) (i : V) :
    hyperbolicCurvature T (inducedHyperbolicMetric T φ_h) i =
      discreteCurvature T (mobiusCenteredMetric T φ_h i) i := by
  rw [hyperbolicCurvature_eq_finsum_subtype, discreteCurvature_def]
  congr 2
  exact finsum_congr fun p ↦
    hyperbolicAngle_inducedHyperbolicMetric_eq_triAngle_mobiusCenteredMetric
      (hφ.injective.ne (T.vertex_injective.ne p.2.1))
      (hφ.injective.ne (T.vertex_injective.ne p.2.2.2.1.symm))

/-- A map `φ_h : T.Realization → TauCeti.PoincareDisc` satisfies the Möbius-invariant Poincaré
Delaunay condition if after translating vertex `i` to `0` by a hyperbolic isometry, the opposite
Euclidean angles at `k₁` and `k₂` across every pair of adjacent triangles `{i, j, k₁}` and
`{i, j, k₂}` sum to at most `π`. -/
def IsHyperbolicDelaunay (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) : Prop :=
  ∀ (i j k₁ k₂ : V), k₁ ≠ k₂ → IsTriangle T i j k₁ → IsTriangle T i j k₂ →
    triAngle (mobiusCenteredMetric T φ_h i) k₁ i j +
      triAngle (mobiusCenteredMetric T φ_h i) k₂ i j ≤ Real.pi

lemma isHyperbolicDelaunay_def (T : AbstractSimplicialComplex V)
    (φ_h : T.Realization → PoincareDisc) :
    IsHyperbolicDelaunay T φ_h ↔
      ∀ (i j k₁ k₂ : V), k₁ ≠ k₂ → IsTriangle T i j k₁ → IsTriangle T i j k₂ →
        triAngle (mobiusCenteredMetric T φ_h i) k₁ i j +
          triAngle (mobiusCenteredMetric T φ_h i) k₂ i j ≤ Real.pi := Iff.rfl

@[simp, grind =] lemma isHyperbolicDelaunay_iff {T : AbstractSimplicialComplex V}
    {φ_h : T.Realization → PoincareDisc} :
    IsHyperbolicDelaunay T φ_h ↔
      ∀ (i j k₁ k₂ : V), k₁ ≠ k₂ → IsTriangle T i j k₁ → IsTriangle T i j k₂ →
        triAngle (mobiusCenteredMetric T φ_h i) k₁ i j +
          triAngle (mobiusCenteredMetric T φ_h i) k₂ i j ≤ Real.pi := Iff.rfl

/-- `IsHyperbolicDelaunay` is invariant under postcomposition by any hyperbolic isometry of
`TauCeti.PoincareDisc`. -/
theorem IsHyperbolicDelaunay.comp_isometryEquiv {T : AbstractSimplicialComplex V}
    {φ_h : T.Realization → PoincareDisc} (hdel : IsHyperbolicDelaunay T φ_h)
    (e : PoincareDisc ≃ᵢ PoincareDisc) :
    IsHyperbolicDelaunay T (e ∘ φ_h) := fun i j k₁ k₂ hne h1 h2 ↦ by
  rw [mobiusCenteredMetric_comp_isometryEquiv]
  exact hdel i j k₁ k₂ hne h1 h2

end HyperbolicEmbeddings

end Papers.arxiv_2208_04304
