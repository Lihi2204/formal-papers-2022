module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Meijer, Tillmann Miltzow, "Sometimes
   Two Irrational Guards are Needed", arXiv:2212.01211, https://arxiv.org/abs/2212.01211, DOI:
   https://doi.org/10.46298/dmtcs.11563. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01211.Defs

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure-Integer Certified Simplicity Checker for Planar Rational Polygons

Provides exact integer-fraction planar points `QPt` and a sound, kernel-decidable row-wise
simplicity checker (`isSimpleRowB`, `isSimple_qptPolygon_of_rows`) using pure `Int` arithmetic
(avoiding opaque `Rat` normalization under Lean `v4.36.0` `module`).

## Main definitions

* `QPt`: rational point `(nx / dx, ny / dy)` with positive natural denominators.
* `qptReal`, `qptPolygon`: embedding into `EuclideanSpace ℝ (Fin 2)` and `Polygon`.
* `isSimpleRowB`: computable row-wise simplicity test over `Fin n`.

## Main results

* `isSimple_qptPolygon_of_rows`: soundness theorem certifying `Polygon.IsSimple ℝ`.
* `hasRationalVertices_of_qptPolygon`: rationality of all vertices of `qptPolygon`.
-/

public section

namespace Papers.arxiv_2212_01211

open Set

/-- A planar rational point represented as exact integer numerators and positive natural
denominators `(nx / dx, ny / dy)`, enabling fast kernel-native `Int` decision procedures. -/
structure QPt where
  /-- Numerator of the x-coordinate. -/
  nx : ℤ
  /-- Positive denominator of the x-coordinate. -/
  dx : ℕ
  /-- Numerator of the y-coordinate. -/
  ny : ℤ
  /-- Positive denominator of the y-coordinate. -/
  dy : ℕ
  /-- Positivity of `dx`. -/
  hdx : 0 < dx := by decide
  /-- Positivity of `dy`. -/
  hdy : 0 < dy := by decide

/-- Embed a `QPt` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def qptReal (q : QPt) : EuclideanSpace ℝ (Fin 2) :=
  pt ((q.nx : ℝ) / (q.dx : ℝ)) ((q.ny : ℝ) / (q.dy : ℝ))

/-- Coordinate formula for `qptReal`. -/
theorem qptReal_eq (q : QPt) :
    qptReal q = pt ((q.nx : ℝ) / (q.dx : ℝ)) ((q.ny : ℝ) / (q.dy : ℝ)) := by rfl

/-- Construct a real planar `Polygon` from `QPt` vertices. -/
noncomputable def qptPolygon {n : ℕ} (v : Fin n → QPt) :
    Polygon (EuclideanSpace ℝ (Fin 2)) n :=
  ⟨fun i ↦ qptReal (v i)⟩

/-- Vertex evaluation for `qptPolygon`. -/
theorem qptPolygon_apply {n : ℕ} (v : Fin n → QPt) (i : Fin n) :
    qptPolygon v i = qptReal (v i) := by rfl

/-- Pure-integer strict x-comparison `a.x < b.x`. -/
@[expose] def ltX (a b : QPt) : Bool :=
  decide (a.nx * (b.dx : ℤ) < b.nx * (a.dx : ℤ))

/-- Pure-integer strict y-comparison `a.y < b.y`. -/
@[expose] def ltY (a b : QPt) : Bool :=
  decide (a.ny * (b.dy : ℤ) < b.ny * (a.dy : ℤ))

/-- Pure-integer equality test `a = b` as rational points. -/
@[expose] def eqQPt (a b : QPt) : Bool :=
  decide (a.nx * (b.dx : ℤ) = b.nx * (a.dx : ℤ)) &&
  decide (a.ny * (b.dy : ℤ) = b.ny * (a.dy : ℤ))

/-- Pure-integer scaled 2D orientation determinant with the exact same sign as `orientR a b c`. -/
@[expose] def orientZ (a b c : QPt) : ℤ :=
  (b.nx * (a.dx : ℤ) - a.nx * (b.dx : ℤ)) *
    (c.ny * (a.dy : ℤ) - a.ny * (c.dy : ℤ)) * ((b.dy : ℤ) * (c.dx : ℤ)) -
  (b.ny * (a.dy : ℤ) - a.ny * (b.dy : ℤ)) *
    (c.nx * (a.dx : ℤ) - a.nx * (c.dx : ℤ)) * ((b.dx : ℤ) * (c.dy : ℤ))

/-- Pure-integer scaled dot product `(a - b) · (c - b)` with the exact same sign. -/
@[expose] def dotZ (a b c : QPt) : ℤ :=
  (a.nx * (b.dx : ℤ) - b.nx * (a.dx : ℤ)) *
    (c.nx * (b.dx : ℤ) - b.nx * (c.dx : ℤ)) *
    ((a.dy : ℤ) * (b.dy : ℤ) * (b.dy : ℤ) * (c.dy : ℤ)) +
  (a.ny * (b.dy : ℤ) - b.ny * (a.dy : ℤ)) *
    (c.ny * (b.dy : ℤ) - b.ny * (c.dy : ℤ)) *
    ((a.dx : ℤ) * (b.dx : ℤ) * (b.dx : ℤ) * (c.dx : ℤ))

/-- Computable pure-integer check that two closed rational segments `[a, b]` and `[c, d]` are
disjoint in `ℝ²`. -/
@[expose] def segmentsDisjointB (a b c d : QPt) : Bool :=
  (ltX a c && ltX a d && ltX b c && ltX b d) ||
  (ltX c a && ltX c b && ltX d a && ltX d b) ||
  (ltY a c && ltY a d && ltY b c && ltY b d) ||
  (ltY c a && ltY c b && ltY d a && ltY d b) ||
  (decide (0 < orientZ a b c) && decide (0 < orientZ a b d)) ||
  (decide (orientZ a b c < 0) && decide (orientZ a b d < 0)) ||
  (decide (0 < orientZ c d a) && decide (0 < orientZ c d b)) ||
  (decide (orientZ c d a < 0) && decide (orientZ c d b < 0))

/-- Computable pure-integer check that consecutive edges `[a, b]` and `[b, c]` meet only at `b`. -/
@[expose] def adjacentMeetAtVertexB (a b c : QPt) : Bool :=
  decide (orientZ a b c ≠ 0) || decide (dotZ a b c < 0)

/-- Next cyclic index modulo `n` using pure `Nat` arithmetic (fast under `decide`). -/
@[expose] def nextIdx {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩

/-- Natural-number value of `nextIdx i`. -/
theorem nextIdx_val {n : ℕ} (i : Fin n) :
    (nextIdx i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  simp only [nextIdx]
  split_ifs <;> rfl

/-- Row-wise computable check for vertex `i` of a rational `n`-gon. -/
@[expose] def isSimpleRowB {n : ℕ} (v : Fin n → QPt) (i : Fin n) : Bool :=
  !(eqQPt (v i) (v (nextIdx i))) &&
  (List.finRange n).all fun j ↦
    if i.val = j.val then true
    else if j.val = (nextIdx i).val then
      adjacentMeetAtVertexB (v i) (v (nextIdx i)) (v (nextIdx j))
    else if i.val = (nextIdx j).val then
      adjacentMeetAtVertexB (v j) (v (nextIdx j)) (v (nextIdx i))
    else
      segmentsDisjointB (v i) (v (nextIdx i)) (v j) (v (nextIdx j))

private def orientR (a b p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)

private lemma orientR_lineMap (a b c d : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    orientR a b (AffineMap.lineMap c d t) =
      (1 - t) * orientR a b c + t * orientR a b d := by
  simp only [orientR, lineMap_zero, lineMap_one]
  ring

private lemma orientR_self_lineMap (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    orientR a b (AffineMap.lineMap a b t) = 0 := by
  simp only [orientR, lineMap_zero, lineMap_one]
  ring

private lemma qpt_scale_pos (a b c : QPt) :
    (0 : ℝ) < (a.dx : ℝ) * (b.dx : ℝ) * (c.dx : ℝ) * (a.dy : ℝ) * (b.dy : ℝ) * (c.dy : ℝ) := by
  have h1 : (0 : ℝ) < a.dx := Nat.cast_pos.mpr a.hdx
  have h2 : (0 : ℝ) < b.dx := Nat.cast_pos.mpr b.hdx
  have h3 : (0 : ℝ) < c.dx := Nat.cast_pos.mpr c.hdx
  have h4 : (0 : ℝ) < a.dy := Nat.cast_pos.mpr a.hdy
  have h5 : (0 : ℝ) < b.dy := Nat.cast_pos.mpr b.hdy
  have h6 : (0 : ℝ) < c.dy := Nat.cast_pos.mpr c.hdy
  positivity

private lemma orientR_qptReal (a b c : QPt) :
    ((a.dx : ℝ) * (b.dx : ℝ) * (c.dx : ℝ) * (a.dy : ℝ) * (b.dy : ℝ) * (c.dy : ℝ)) *
      orientR (qptReal a) (qptReal b) (qptReal c) = (orientZ a b c : ℝ) := by
  have h1 : (a.dx : ℝ) ≠ 0 := (Nat.cast_pos.mpr a.hdx).ne'
  have h2 : (b.dx : ℝ) ≠ 0 := (Nat.cast_pos.mpr b.hdx).ne'
  have h3 : (c.dx : ℝ) ≠ 0 := (Nat.cast_pos.mpr c.hdx).ne'
  have h4 : (a.dy : ℝ) ≠ 0 := (Nat.cast_pos.mpr a.hdy).ne'
  have h5 : (b.dy : ℝ) ≠ 0 := (Nat.cast_pos.mpr b.hdy).ne'
  have h6 : (c.dy : ℝ) ≠ 0 := (Nat.cast_pos.mpr c.hdy).ne'
  simp only [orientR, orientZ, qptReal, pt_zero, pt_one]
  push_cast
  field_simp [h1, h2, h3, h4, h5, h6]

private lemma ltX_sound {a b : QPt} (h : ltX a b = true) :
    (qptReal a) 0 < (qptReal b) 0 := by
  simp only [ltX, decide_eq_true_eq] at h
  have ha : (0 : ℝ) < a.dx := Nat.cast_pos.mpr a.hdx
  have hb : (0 : ℝ) < b.dx := Nat.cast_pos.mpr b.hdx
  have h' : (a.nx : ℝ) * (b.dx : ℝ) < (b.nx : ℝ) * (a.dx : ℝ) := by exact_mod_cast h
  simp only [qptReal, pt_zero]
  exact (div_lt_div_iff₀ ha hb).mpr h'

private lemma ltY_sound {a b : QPt} (h : ltY a b = true) :
    (qptReal a) 1 < (qptReal b) 1 := by
  simp only [ltY, decide_eq_true_eq] at h
  have ha : (0 : ℝ) < a.dy := Nat.cast_pos.mpr a.hdy
  have hb : (0 : ℝ) < b.dy := Nat.cast_pos.mpr b.hdy
  have h' : (a.ny : ℝ) * (b.dy : ℝ) < (b.ny : ℝ) * (a.dy : ℝ) := by exact_mod_cast h
  simp only [qptReal, pt_one]
  exact (div_lt_div_iff₀ ha hb).mpr h'

private lemma ne_of_eqQPt_false {a b : QPt} (h : eqQPt a b = false) :
    qptReal a ≠ qptReal b := by
  intro heq
  have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
  have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
  simp only [qptReal, pt_zero, pt_one] at hx hy
  have h1 : (a.dx : ℝ) ≠ 0 := (Nat.cast_pos.mpr a.hdx).ne'
  have h2 : (b.dx : ℝ) ≠ 0 := (Nat.cast_pos.mpr b.hdx).ne'
  have h3 : (a.dy : ℝ) ≠ 0 := (Nat.cast_pos.mpr a.hdy).ne'
  have h4 : (b.dy : ℝ) ≠ 0 := (Nat.cast_pos.mpr b.hdy).ne'
  have hx' : (a.nx : ℝ) * (b.dx : ℝ) = (b.nx : ℝ) * (a.dx : ℝ) := (div_eq_div_iff h1 h2).mp hx
  have hy' : (a.ny : ℝ) * (b.dy : ℝ) = (b.ny : ℝ) * (a.dy : ℝ) := (div_eq_div_iff h3 h4).mp hy
  have hxZ : a.nx * (b.dx : ℤ) = b.nx * (a.dx : ℤ) := by exact_mod_cast hx'
  have hyZ : a.ny * (b.dy : ℤ) = b.ny * (a.dy : ℤ) := by exact_mod_cast hy'
  simp [eqQPt, hxZ, hyZ] at h

private lemma convex_comb_ne_zero_of_pos {t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : 0 < x) (hy : 0 < y) : (1 - t) * x + t * y ≠ 0 := by
  have hpos : 0 < (1 - t) * x + t * y := by
    by_cases ht : t = 0
    · subst ht; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      linarith [mul_nonneg (sub_nonneg.mpr ht1) hx.le, mul_pos htpos hy]
  exact hpos.ne'

private lemma convex_comb_ne_zero_of_neg {t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : x < 0) (hy : y < 0) : (1 - t) * x + t * y ≠ 0 := by
  have hneg : (1 - t) * x + t * y < 0 := by
    by_cases ht : t = 0
    · subst ht; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hx.le,
        mul_neg_of_pos_of_neg htpos hy]
  exact hneg.ne

private lemma orientR_pos_of_orientZ_pos {a b c : QPt} (h : 0 < orientZ a b c) :
    0 < orientR (qptReal a) (qptReal b) (qptReal c) := by
  have hs := qpt_scale_pos a b c
  have heq := orientR_qptReal a b c
  have h' : (0 : ℝ) < (orientZ a b c : ℝ) := by exact_mod_cast h
  nlinarith

private lemma orientR_neg_of_orientZ_neg {a b c : QPt} (h : orientZ a b c < 0) :
    orientR (qptReal a) (qptReal b) (qptReal c) < 0 := by
  have hs := qpt_scale_pos a b c
  have heq := orientR_qptReal a b c
  have h' : (orientZ a b c : ℝ) < 0 := by exact_mod_cast h
  nlinarith

private lemma box_sep_contra {s t u₁ u₂ v₁ v₂ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (heq : (1 - s) * u₁ + s * u₂ = (1 - t) * v₁ + t * v₂)
    (h1 : u₁ < v₁) (h2 : u₁ < v₂) (h3 : u₂ < v₁) (h4 : u₂ < v₂) : False := by
  have hm1 := mul_le_mul_of_nonneg_left (le_max_left u₁ u₂) (sub_nonneg.mpr hs1)
  have hm2 := mul_le_mul_of_nonneg_left (le_max_right u₁ u₂) hs0
  have hn1 := mul_le_mul_of_nonneg_left (min_le_left v₁ v₂) (sub_nonneg.mpr ht1)
  have hn2 := mul_le_mul_of_nonneg_left (min_le_right v₁ v₂) ht0
  have hsep : max u₁ u₂ < min v₁ v₂ := max_lt (lt_min h1 h2) (lt_min h3 h4)
  linarith

/-- Soundness of `segmentsDisjointB`. -/
theorem segmentsDisjointB_sound {a b c d : QPt} (h : segmentsDisjointB a b c d = true) :
    Disjoint (affineSegment ℝ (qptReal a) (qptReal b))
             (affineSegment ℝ (qptReal c) (qptReal d)) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [affineSegment_eq_segment, segment_eq_image_lineMap] at hp₁ hp₂
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hp₁
  obtain ⟨t, ⟨ht0, ht1⟩, hpt⟩ := hp₂
  have hpx : (1 - s) * (qptReal a) 0 + s * (qptReal b) 0 =
      (1 - t) * (qptReal c) 0 + t * (qptReal d) 0 := by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hpt
    simpa [lineMap_zero] using this.symm
  have hpy : (1 - s) * (qptReal a) 1 + s * (qptReal b) 1 =
      (1 - t) * (qptReal c) 1 + t * (qptReal d) 1 := by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hpt
    simpa [lineMap_one] using this.symm
  simp only [segmentsDisjointB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((((((⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) |
      ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) |
      ⟨h5, h6⟩) | ⟨h5, h6⟩) | ⟨h5, h6⟩) | ⟨h5, h6⟩)
  · exact box_sep_contra hs0 hs1 ht0 ht1 hpx
      (ltX_sound h1) (ltX_sound h2) (ltX_sound h3) (ltX_sound h4)
  · exact box_sep_contra ht0 ht1 hs0 hs1 hpx.symm
      (ltX_sound h1) (ltX_sound h2) (ltX_sound h3) (ltX_sound h4)
  · exact box_sep_contra hs0 hs1 ht0 ht1 hpy
      (ltY_sound h1) (ltY_sound h2) (ltY_sound h3) (ltY_sound h4)
  · exact box_sep_contra ht0 ht1 hs0 hs1 hpy.symm
      (ltY_sound h1) (ltY_sound h2) (ltY_sound h3) (ltY_sound h4)
  · have h0 : orientR (qptReal a) (qptReal b) (AffineMap.lineMap (qptReal c) (qptReal d) t) = 0 :=
      by rw [hpt, orientR_self_lineMap]
    rw [orientR_lineMap] at h0
    exact convex_comb_ne_zero_of_pos ht0 ht1
      (orientR_pos_of_orientZ_pos h5) (orientR_pos_of_orientZ_pos h6) h0
  · have h0 : orientR (qptReal a) (qptReal b) (AffineMap.lineMap (qptReal c) (qptReal d) t) = 0 :=
      by rw [hpt, orientR_self_lineMap]
    rw [orientR_lineMap] at h0
    exact convex_comb_ne_zero_of_neg ht0 ht1
      (orientR_neg_of_orientZ_neg h5) (orientR_neg_of_orientZ_neg h6) h0
  · have h0 : orientR (qptReal c) (qptReal d) (AffineMap.lineMap (qptReal a) (qptReal b) s) = 0 :=
      by rw [← hpt, orientR_self_lineMap]
    rw [orientR_lineMap] at h0
    exact convex_comb_ne_zero_of_pos hs0 hs1
      (orientR_pos_of_orientZ_pos h5) (orientR_pos_of_orientZ_pos h6) h0
  · have h0 : orientR (qptReal c) (qptReal d) (AffineMap.lineMap (qptReal a) (qptReal b) s) = 0 :=
      by rw [← hpt, orientR_self_lineMap]
    rw [orientR_lineMap] at h0
    exact convex_comb_ne_zero_of_neg hs0 hs1
      (orientR_neg_of_orientZ_neg h5) (orientR_neg_of_orientZ_neg h6) h0

/-- Soundness of `adjacentMeetAtVertexB`. -/
theorem adjacentMeetAtVertexB_sound {a b c : QPt} (h : adjacentMeetAtVertexB a b c = true)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p ∈ affineSegment ℝ (qptReal a) (qptReal b))
    (hp₂ : p ∈ affineSegment ℝ (qptReal b) (qptReal c)) : p = qptReal b := by
  rw [affineSegment_eq_segment, segment_eq_image_lineMap] at hp₁ hp₂
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hp₁
  obtain ⟨t, ⟨ht0, ht1⟩, hpt⟩ := hp₂
  have hx : (1 - s) * ((qptReal a) 0 - (qptReal b) 0) =
      t * ((qptReal c) 0 - (qptReal b) 0) := by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hpt
    simp only [lineMap_zero] at this
    linarith
  have hy : (1 - s) * ((qptReal a) 1 - (qptReal b) 1) =
      t * ((qptReal c) 1 - (qptReal b) 1) := by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hpt
    simp only [lineMap_one] at this
    linarith
  simp only [adjacentMeetAtVertexB, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hor | hdot
  · have h0 : orientR (qptReal a) (qptReal b) (AffineMap.lineMap (qptReal b) (qptReal c) t) = 0 :=
      by rw [hpt, orientR_self_lineMap]
    rw [orientR_lineMap] at h0
    have hbb : orientR (qptReal a) (qptReal b) (qptReal b) = 0 := by simp [orientR]; ring
    rw [hbb, mul_zero, zero_add] at h0
    have hne : orientR (qptReal a) (qptReal b) (qptReal c) ≠ 0 := by
      intro hz
      have := orientR_qptReal a b c
      rw [hz, mul_zero] at this
      exact hor (by exact_mod_cast this.symm)
    have ht0' : t = 0 := (mul_eq_zero.mp h0).resolve_right hne
    rw [← hpt, ht0', AffineMap.lineMap_apply_zero]
  · have hdot' : ((qptReal a) 0 - (qptReal b) 0) * ((qptReal c) 0 - (qptReal b) 0) +
        ((qptReal a) 1 - (qptReal b) 1) * ((qptReal c) 1 - (qptReal b) 1) < 0 := by
      have h1 : (0 : ℝ) < a.dx := Nat.cast_pos.mpr a.hdx
      have h2 : (0 : ℝ) < b.dx := Nat.cast_pos.mpr b.hdx
      have h3 : (0 : ℝ) < c.dx := Nat.cast_pos.mpr c.hdx
      have h4 : (0 : ℝ) < a.dy := Nat.cast_pos.mpr a.hdy
      have h5 : (0 : ℝ) < b.dy := Nat.cast_pos.mpr b.hdy
      have h6 : (0 : ℝ) < c.dy := Nat.cast_pos.mpr c.hdy
      have hsc : (0 : ℝ) < (a.dx : ℝ) * b.dx * b.dx * c.dx * a.dy * b.dy * b.dy * c.dy := by
        positivity
      have hmul : ((a.dx : ℝ) * b.dx * b.dx * c.dx * a.dy * b.dy * b.dy * c.dy) *
          (((qptReal a) 0 - (qptReal b) 0) * ((qptReal c) 0 - (qptReal b) 0) +
           ((qptReal a) 1 - (qptReal b) 1) * ((qptReal c) 1 - (qptReal b) 1)) =
          (dotZ a b c : ℝ) := by
        simp only [dotZ, qptReal, pt_zero, pt_one]
        push_cast
        field_simp [h1.ne', h2.ne', h3.ne', h4.ne', h5.ne', h6.ne']
      have hdz : (dotZ a b c : ℝ) < 0 := by exact_mod_cast hdot
      nlinarith
    have hcomb : (1 - s) * t *
        (((qptReal a) 0 - (qptReal b) 0) * ((qptReal c) 0 - (qptReal b) 0) +
         ((qptReal a) 1 - (qptReal b) 1) * ((qptReal c) 1 - (qptReal b) 1)) =
        (1 - s) ^ 2 * ((qptReal a) 0 - (qptReal b) 0) ^ 2 +
        (1 - s) ^ 2 * ((qptReal a) 1 - (qptReal b) 1) ^ 2 := by
      calc (1 - s) * t *
            (((qptReal a) 0 - (qptReal b) 0) * ((qptReal c) 0 - (qptReal b) 0) +
             ((qptReal a) 1 - (qptReal b) 1) * ((qptReal c) 1 - (qptReal b) 1))
          = (1 - s) * ((qptReal a) 0 - (qptReal b) 0) * (t * ((qptReal c) 0 - (qptReal b) 0)) +
            (1 - s) * ((qptReal a) 1 - (qptReal b) 1) * (t * ((qptReal c) 1 - (qptReal b) 1)) :=
            by ring
        _ = (1 - s) * ((qptReal a) 0 - (qptReal b) 0) *
              ((1 - s) * ((qptReal a) 0 - (qptReal b) 0)) +
            (1 - s) * ((qptReal a) 1 - (qptReal b) 1) *
              ((1 - s) * ((qptReal a) 1 - (qptReal b) 1)) := by rw [← hx, ← hy]
        _ = (1 - s) ^ 2 * ((qptReal a) 0 - (qptReal b) 0) ^ 2 +
            (1 - s) ^ 2 * ((qptReal a) 1 - (qptReal b) 1) ^ 2 := by ring
    have hnonneg : 0 ≤ (1 - s) ^ 2 * ((qptReal a) 0 - (qptReal b) 0) ^ 2 +
        (1 - s) ^ 2 * ((qptReal a) 1 - (qptReal b) 1) ^ 2 := by positivity
    have hprod_le : (1 - s) * t *
        (((qptReal a) 0 - (qptReal b) 0) * ((qptReal c) 0 - (qptReal b) 0) +
         ((qptReal a) 1 - (qptReal b) 1) * ((qptReal c) 1 - (qptReal b) 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) ht0) hdot'.le
    have hzero : (1 - s) ^ 2 * ((qptReal a) 0 - (qptReal b) 0) ^ 2 +
        (1 - s) ^ 2 * ((qptReal a) 1 - (qptReal b) 1) ^ 2 = 0 := le_antisymm (by linarith) hnonneg
    have hab_ne : ((qptReal a) 0 - (qptReal b) 0) ^ 2 +
        ((qptReal a) 1 - (qptReal b) 1) ^ 2 > 0 := by
      by_contra hle
      push Not at hle
      have h1 : (qptReal a) 0 - (qptReal b) 0 = 0 := by nlinarith
      have h2 : (qptReal a) 1 - (qptReal b) 1 = 0 := by nlinarith
      rw [h1, h2] at hdot'
      linarith
    have hs1' : s = 1 := by
      have hfac : (1 - s) ^ 2 * (((qptReal a) 0 - (qptReal b) 0) ^ 2 +
          ((qptReal a) 1 - (qptReal b) 1) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hsq | hpos
      · have : 1 - s = 0 := sq_eq_zero_iff.mp hsq
        linarith
      · linarith
    rw [hs1', AffineMap.lineMap_apply_one]

/-- `nextIdx` agrees with `finRotate n`. -/
theorem nextIdx_eq_finRotate {n : ℕ} (i : Fin n) : nextIdx i = finRotate n i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    ext
    rw [coe_finRotate]
    simp only [nextIdx]
    split_ifs with h1 h2 h2
    · exfalso; rw [h2, Fin.val_last] at h1; omega
    · rfl
    · rfl
    · exfalso; apply h2; ext; simp only [Fin.val_last]; omega

/-- Row-wise soundness theorem: if `isSimpleRowB v i = true` for every `i : Fin n`, then
`qptPolygon v` is a simple real polygon. -/
theorem isSimple_qptPolygon_of_rows {n : ℕ} {v : Fin n → QPt}
    (h : ∀ i : Fin n, isSimpleRowB v i = true) : (qptPolygon v).IsSimple ℝ := by
  refine ⟨fun i ↦ ?_, fun i j x hij hxi hxj ↦ ?_⟩
  · have hi := h i
    simp only [isSimpleRowB, Bool.and_eq_true, Bool.not_eq_true'] at hi
    rw [qptPolygon_apply, qptPolygon_apply, ← nextIdx_eq_finRotate]
    exact ne_of_eqQPt_false hi.1
  · have hi := h i
    simp only [isSimpleRowB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      forall_const] at hi
    have hcheck := hi.2 j
    split_ifs at hcheck with h1 hji hij'
    · exact absurd (Fin.ext h1) hij
    · have hji' : j = finRotate n i := by
        rw [← nextIdx_eq_finRotate]; exact Fin.ext hji
      refine Or.inl ⟨hji', ?_⟩
      have hx1 : x ∈ affineSegment ℝ (qptReal (v i)) (qptReal (v (nextIdx i))) := by
        simpa [Polygon.edgeSet, qptPolygon_apply, nextIdx_eq_finRotate] using hxi
      have hx2 : x ∈ affineSegment ℝ (qptReal (v (nextIdx i))) (qptReal (v (nextIdx j))) := by
        simpa [Polygon.edgeSet, qptPolygon_apply, nextIdx_eq_finRotate, hji'] using hxj
      simpa [qptPolygon_apply, nextIdx_eq_finRotate, hji'] using
        adjacentMeetAtVertexB_sound hcheck hx1 hx2
    · have hij'' : i = finRotate n j := by
        rw [← nextIdx_eq_finRotate]; exact Fin.ext hij'
      refine Or.inr ⟨hij'', ?_⟩
      have hx1 : x ∈ affineSegment ℝ (qptReal (v j)) (qptReal (v (nextIdx j))) := by
        simpa [Polygon.edgeSet, qptPolygon_apply, nextIdx_eq_finRotate] using hxj
      have hx2 : x ∈ affineSegment ℝ (qptReal (v (nextIdx j))) (qptReal (v (nextIdx i))) := by
        simpa [Polygon.edgeSet, qptPolygon_apply, nextIdx_eq_finRotate, hij''] using hxi
      simpa [qptPolygon_apply, nextIdx_eq_finRotate, hij''] using
        adjacentMeetAtVertexB_sound hcheck hx1 hx2
    · exfalso
      have hx1 : x ∈ affineSegment ℝ (qptReal (v i)) (qptReal (v (nextIdx i))) := by
        simpa [Polygon.edgeSet, qptPolygon_apply, nextIdx_eq_finRotate] using hxi
      have hx2 : x ∈ affineSegment ℝ (qptReal (v j)) (qptReal (v (nextIdx j))) := by
        simpa [Polygon.edgeSet, qptPolygon_apply, nextIdx_eq_finRotate] using hxj
      exact Set.disjoint_left.mp (segmentsDisjointB_sound hcheck) hx1 hx2

/-- Every simple polygon built from `qptPolygon v` has rational vertices. -/
theorem hasRationalVertices_of_qptPolygon {n : ℕ} [NeZero n] (v : Fin n → QPt)
    (hs : (qptPolygon v).IsSimple ℝ) :
    HasRationalVertices ⟨n, qptPolygon v, hs⟩ :=
  hasRationalVertices_iff.mpr fun i ↦
    hasRationalCoords_iff.mpr
      ⟨⟨((v i).nx : ℚ) / ((v i).dx : ℚ), by simp [qptPolygon_apply, qptReal_eq]⟩,
       ⟨((v i).ny : ℚ) / ((v i).dy : ℚ), by simp [qptPolygon_apply, qptReal_eq]⟩⟩

end Papers.arxiv_2212_01211
