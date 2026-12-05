module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrè van Renssen, Yuan Sha, Yucheng Sun,
   Sampson Wong, "The Tight Spanning Ratio of the Rectangle Delaunay Triangulation",
   arXiv:2211.11987, https://arxiv.org/abs/2211.11987. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11987.CrossingSweep
public import Papers.arxiv_2211_11987.EmptyRectLemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Theorem 10 and the Tight Spanning Ratio Upper Bound (Section 3)

This module proves the two main theorems of arXiv:2211.11987:

* **Theorem 10** (`\label{thm:upperBound1}`, `main.tex:400-575`): `upperBound1` — for any finite
  planar point set `P` in general position with respect to rectangles of vertical-to-horizontal
  aspect ratio `A ≥ 1`, every pair `u, v ∈ P` is reachable in `rectDelaunayGraph A P` with
  * `d_t(u, v) ≤ (A + √(A² + 1)) d_x(u, v) + d_y(u, v)` whenever `A d_x(u, v) ≥ d_y(u, v)`, and
  * `d_t(u, v) ≤ A d_x(u, v) + (1 + √(1/A² + 1)) d_y(u, v)` whenever `A d_x(u, v) < d_y(u, v)`.
* **Final Main Theorem** (`main.tex:594-596`): `rectDelaunayGraph_spanningRatio_dist`,
  `rectDelaunayGraph_isGeometricSpanner`, and `spanningRatio_rectDelaunayGraph_le` — for any
  axis-aligned rectangle with positive horizontal side `h` and vertical side `v` and aspect ratio
  `A = max h v / min h v`, the rectangle Delaunay triangulation is a geometric
  `√2 · √(1 + A² + A √(1 + A²))`-spanner, so its spanning ratio is at most `spanningRatioBound A`.
-/

public section

namespace Papers.arxiv_2211_11987

/-! ### Pair-Homothet Size, Rank Ordering, and Transform Combinators -/

/-- Width of the smallest homothet of vertical-to-horizontal ratio `A` containing `p` and `q` on
its boundary (`main.tex:406`). -/
@[expose] public noncomputable def pairSize (A : ℝ) (p q : Point2D) : ℝ :=
  max (dx p q) (dy p q / A)

/-- Rank of a pair `(u, v)` in the ordering by `pairSize A` over `P × P` (`main.tex:406`). -/
private noncomputable def pairRank (A : ℝ) (P : Finset Point2D) (u v : Point2D) : ℕ := by
  classical
  exact ((P ×ˢ P).filter fun pq ↦ pairSize A pq.1 pq.2 < pairSize A u v).card

private theorem pairRank_lt_of_pairSize_lt {A : ℝ} {P : Finset Point2D} {a b u v : P}
    (hlt : pairSize A a.1 b.1 < pairSize A u.1 v.1) :
    pairRank A P a.1 b.1 < pairRank A P u.1 v.1 := by
  classical
  unfold pairRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun pq hpq ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_product] at hpq ⊢
    exact ⟨hpq.1, hpq.2.trans hlt⟩
  · have hmem : (a.1, b.1) ∈ (P ×ˢ P).filter
        (fun pq ↦ pairSize A pq.1 pq.2 < pairSize A u.1 v.1) := by
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨a.2, b.2⟩, hlt⟩
    rw [← heq] at hmem
    simp only [Finset.mem_filter] at hmem
    exact lt_irrefl _ hmem.2

private noncomputable def RectTransform.id (L : ℝ) : RectTransform L L where
  toEquiv := Equiv.refl _
  homothetEquiv := Equiv.refl _
  dist_eq _ _ := rfl
  mem_closed_iff _ _ := Iff.rfl
  mem_interior_iff _ _ := Iff.rfl
  preserve_axes _ _ h := h

private noncomputable def RectTransform.comp {L₁ L₂ L₃ : ℝ}
    (T₂ : RectTransform L₂ L₃) (T₁ : RectTransform L₁ L₂) : RectTransform L₁ L₃ where
  toEquiv := T₁.toEquiv.trans T₂.toEquiv
  homothetEquiv := T₁.homothetEquiv.trans T₂.homothetEquiv
  dist_eq p q := (T₂.dist_eq (T₁.toEquiv p) (T₁.toEquiv q)).trans (T₁.dist_eq p q)
  mem_closed_iff H p :=
    (T₂.mem_closed_iff (T₁.homothetEquiv H) (T₁.toEquiv p)).trans (T₁.mem_closed_iff H p)
  mem_interior_iff H p :=
    (T₂.mem_interior_iff (T₁.homothetEquiv H) (T₁.toEquiv p)).trans (T₁.mem_interior_iff H p)
  preserve_axes p q h := T₂.preserve_axes _ _ (T₁.preserve_axes p q h)

private theorem pairRank_map_eq {A : ℝ} {P : Finset Point2D} (T : RectTransform A A)
    (hdx : ∀ p q, dx (T.toEquiv p) (T.toEquiv q) = dx p q)
    (hdy : ∀ p q, dy (T.toEquiv p) (T.toEquiv q) = dy p q) (u v : Point2D) :
    pairRank A (T.mapFinset P) (T.toEquiv u) (T.toEquiv v) = pairRank A P u v := by
  classical
  unfold pairRank
  apply Finset.card_bij (fun pq _ ↦ (T.toEquiv.symm pq.1, T.toEquiv.symm pq.2))
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_product, T.mem_mapFinset_iff] at hpq ⊢
    refine ⟨hpq.1, ?_⟩
    have h1 : pairSize A (T.toEquiv (T.toEquiv.symm pq.1)) (T.toEquiv (T.toEquiv.symm pq.2)) =
        pairSize A (T.toEquiv.symm pq.1) (T.toEquiv.symm pq.2) := by
      simp only [pairSize, hdx, hdy]
    have h2 : pairSize A (T.toEquiv u) (T.toEquiv v) = pairSize A u v := by
      simp only [pairSize, hdx, hdy]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    rw [← h1, ← h2]
    exact hpq.2
  · intro pq₁ _ pq₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (T.toEquiv.symm.injective h.1) (T.toEquiv.symm.injective h.2)
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_product] at hpq
    refine ⟨(T.toEquiv pq.1, T.toEquiv pq.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, T.mem_mapFinset_iff,
      Equiv.symm_apply_apply, pairSize, hdx, hdy]
    exact hpq

private theorem pairRank_comm (A : ℝ) (P : Finset Point2D) (u v : Point2D) :
    pairRank A P u v = pairRank A P v u := by
  unfold pairRank
  congr 1
  ext pq
  simp [pairSize, dx_comm, dy_comm]

private theorem normalize_pair {A : ℝ} {P : Finset Point2D}
    (hgp : InGeneralPosition A P) {u v : P} (huv : u ≠ v) :
    ∃ T : RectTransform A A,
      (∀ p q, dx (T.toEquiv p) (T.toEquiv q) = dx p q) ∧
      (∀ p q, dy (T.toEquiv p) (T.toEquiv q) = dy p q) ∧
      (T.vertexEquiv P u).1 = 0 ∧
      0 < (T.vertexEquiv P v).1 0 ∧ 0 < (T.vertexEquiv P v).1 1 := by
  classical
  let T₀ := translateTransform A u.1
  let T₁ := if 0 < v.1 0 - u.1 0 then RectTransform.id A else reflectXTransform A
  let T₂ := if 0 < v.1 1 - u.1 1 then RectTransform.id A else reflectYTransform A
  let T := T₂.comp (T₁.comp T₀)
  have hdx0 : ∀ p q, dx (T₀.toEquiv p) (T₀.toEquiv q) = dx p q := fun p q ↦ by
    simp only [T₀, translateTransform_apply, dx_eq_abs_sub, PiLp.sub_apply]; ring_nf
  have hdy0 : ∀ p q, dy (T₀.toEquiv p) (T₀.toEquiv q) = dy p q := fun p q ↦ by
    simp only [T₀, translateTransform_apply, dy_eq_abs_sub, PiLp.sub_apply]; ring_nf
  have hdx1 : ∀ p q, dx (T₁.toEquiv p) (T₁.toEquiv q) = dx p q := fun p q ↦ by
    dsimp only [T₁]; split_ifs
    · rfl
    · simp only [dx_eq_abs_sub, reflectXTransform_apply_zero]
      rw [show -p 0 - -q 0 = -(p 0 - q 0) by ring, abs_neg]
  have hdy1 : ∀ p q, dy (T₁.toEquiv p) (T₁.toEquiv q) = dy p q := fun p q ↦ by
    dsimp only [T₁]; split_ifs
    · rfl
    · simp only [dy_eq_abs_sub, reflectXTransform_apply_one]
  have hdx2 : ∀ p q, dx (T₂.toEquiv p) (T₂.toEquiv q) = dx p q := fun p q ↦ by
    dsimp only [T₂]; split_ifs
    · rfl
    · simp only [dx_eq_abs_sub, reflectYTransform_apply_zero]
  have hdy2 : ∀ p q, dy (T₂.toEquiv p) (T₂.toEquiv q) = dy p q := fun p q ↦ by
    dsimp only [T₂]; split_ifs
    · rfl
    · simp only [dy_eq_abs_sub, reflectYTransform_apply_one]
      rw [show -p 1 - -q 1 = -(p 1 - q 1) by ring, abs_neg]
  have hne_x : v.1 0 - u.1 0 ≠ 0 :=
    sub_ne_zero.mpr (hgp.distinct_x v.2 u.2 (Subtype.coe_ne_coe.mpr huv.symm))
  have hne_y : v.1 1 - u.1 1 ≠ 0 :=
    sub_ne_zero.mpr (hgp.distinct_y v.2 u.2 (Subtype.coe_ne_coe.mpr huv.symm))
  refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    simp only [T, RectTransform.comp, Equiv.trans_apply]
    exact (hdx2 _ _).trans ((hdx1 _ _).trans (hdx0 p q))
  · intro p q
    simp only [T, RectTransform.comp, Equiv.trans_apply]
    exact (hdy2 _ _).trans ((hdy1 _ _).trans (hdy0 p q))
  · change T.toEquiv u.1 = 0
    apply pt_ext
    · simp only [T, RectTransform.comp, Equiv.trans_apply, PiLp.zero_apply]
      dsimp only [T₂]; split_ifs <;> dsimp only [T₁] <;> split_ifs <;>
        simp [T₀, RectTransform.id]
    · simp only [T, RectTransform.comp, Equiv.trans_apply, PiLp.zero_apply]
      dsimp only [T₂]; split_ifs <;> dsimp only [T₁] <;> split_ifs <;>
        simp [T₀, RectTransform.id]
  · change 0 < T.toEquiv v.1 0
    simp only [T, RectTransform.comp, Equiv.trans_apply]
    dsimp only [T₂]; split_ifs <;> dsimp only [T₁] <;> split_ifs with hx <;>
      simp only [T₀, RectTransform.id, Equiv.refl_apply, translateTransform_apply,
        reflectXTransform_apply_zero, reflectYTransform_apply_zero, PiLp.sub_apply]
    · exact hx
    · rcases lt_or_gt_of_ne hne_x with h | h
      · linarith
      · exact absurd h hx
    · exact hx
    · rcases lt_or_gt_of_ne hne_x with h | h
      · linarith
      · exact absurd h hx
  · change 0 < T.toEquiv v.1 1
    simp only [T, RectTransform.comp, Equiv.trans_apply]
    dsimp only [T₂]; split_ifs with hy <;> dsimp only [T₁] <;> split_ifs <;>
      simp only [T₀, RectTransform.id, Equiv.refl_apply, translateTransform_apply,
        reflectXTransform_apply_one, reflectYTransform_apply_one, PiLp.sub_apply]
    · exact hy
    · exact hy
    · rcases lt_or_gt_of_ne hne_y with h | h
      · linarith
      · exact absurd h hy
    · rcases lt_or_gt_of_ne hne_y with h | h
      · linarith
      · exact absurd h hy

/-- 180-degree rotation `p ↦ v - p` as a `RectTransform A A`. -/
private noncomputable def rotate180Transform (A : ℝ) (v : Point2D) : RectTransform A A :=
  (reflectYTransform A).comp ((reflectXTransform A).comp (translateTransform A v))

private theorem rotate180Transform_apply_zero (A : ℝ) (v p : Point2D) :
    (rotate180Transform A v).toEquiv p 0 = v 0 - p 0 := by
  simp [rotate180Transform, RectTransform.comp]

private theorem rotate180Transform_apply_one (A : ℝ) (v p : Point2D) :
    (rotate180Transform A v).toEquiv p 1 = v 1 - p 1 := by
  simp [rotate180Transform, RectTransform.comp]

private theorem rotate180Transform_dx (A : ℝ) (v p q : Point2D) :
    dx ((rotate180Transform A v).toEquiv p) ((rotate180Transform A v).toEquiv q) = dx p q := by
  simp only [dx_eq_abs_sub, rotate180Transform_apply_zero]
  rw [show v 0 - p 0 - (v 0 - q 0) = -(p 0 - q 0) by ring, abs_neg]

private theorem rotate180Transform_dy (A : ℝ) (v p q : Point2D) :
    dy ((rotate180Transform A v).toEquiv p) ((rotate180Transform A v).toEquiv q) = dy p q := by
  simp only [dy_eq_abs_sub, rotate180Transform_apply_one]
  rw [show v 1 - p 1 - (v 1 - q 1) = -(p 1 - q 1) by ring, abs_neg]

/-! ### Algebraic Identities for Theorem 10 and the Final Spanning Ratio Bound -/

private theorem sqrt_one_div_sq_add_one_mul {A : ℝ} (hA : 0 < A) :
    A * Real.sqrt (1 / A ^ 2 + 1) = Real.sqrt (A ^ 2 + 1) := by
  calc A * Real.sqrt (1 / A ^ 2 + 1)
      = Real.sqrt (A ^ 2) * Real.sqrt (1 / A ^ 2 + 1) := by rw [Real.sqrt_sq hA.le]
    _ = Real.sqrt (A ^ 2 * (1 / A ^ 2 + 1)) := (Real.sqrt_mul (sq_nonneg A) _).symm
    _ = Real.sqrt (A ^ 2 + 1) := by
        congr 1; rw [mul_add, mul_one_div_cancel (pow_ne_zero 2 hA.ne'), mul_one, add_comm]

private theorem bound_ge_eq_bound_lt_of_eq {A a b : ℝ} (hA : 0 < A) (h : A * a = b) :
    (A + Real.sqrt (A ^ 2 + 1)) * a + b =
      A * a + (1 + Real.sqrt (1 / A ^ 2 + 1)) * b := by
  rw [← h, ← sqrt_one_div_sq_add_one_mul hA]
  ring

private theorem bound_lt_le_bound_ge {A a b : ℝ} (hA : 0 < A) (h : b ≤ A * a) :
    A * a + (1 + Real.sqrt (1 / A ^ 2 + 1)) * b ≤
      (A + Real.sqrt (A ^ 2 + 1)) * a + b := by
  have hsq : Real.sqrt (1 / A ^ 2 + 1) * (A * a) = Real.sqrt (A ^ 2 + 1) * a := by
    rw [← sqrt_one_div_sq_add_one_mul hA]; ring
  have hle : Real.sqrt (1 / A ^ 2 + 1) * b ≤ Real.sqrt (1 / A ^ 2 + 1) * (A * a) :=
    mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
  linarith only [hle, hsq]

private theorem bound_ge_le_bound_lt {A a b : ℝ} (hA : 0 < A) (h : A * a ≤ b) :
    (A + Real.sqrt (A ^ 2 + 1)) * a + b ≤
      A * a + (1 + Real.sqrt (1 / A ^ 2 + 1)) * b := by
  have hsq : Real.sqrt (1 / A ^ 2 + 1) * (A * a) = Real.sqrt (A ^ 2 + 1) * a := by
    rw [← sqrt_one_div_sq_add_one_mul hA]; ring
  have hle : Real.sqrt (1 / A ^ 2 + 1) * (A * a) ≤ Real.sqrt (1 / A ^ 2 + 1) * b :=
    mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
  linarith only [hle, hsq]

/-- Cauchy-Schwarz inequality for the `A x ≥ y` branch of Theorem 10 (`main.tex:579-581`). -/
private theorem upperBound_ge_le_spanningRatioBound {A x y : ℝ} (hA : 1 ≤ A)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (A + Real.sqrt (A ^ 2 + 1)) * x + y ≤
      spanningRatioBound A * Real.sqrt (x ^ 2 + y ^ 2) := by
  have hApos : 0 < A := by linarith only [hA]
  set c := A + Real.sqrt (A ^ 2 + 1)
  have hc_nonneg : 0 ≤ c := by positivity
  have hlhs_nonneg : 0 ≤ c * x + y := by positivity
  have hrhs_nonneg : 0 ≤ spanningRatioBound A * Real.sqrt (x ^ 2 + y ^ 2) :=
    mul_nonneg (spanningRatioBound_nonneg A) (Real.sqrt_nonneg _)
  have hsq_rhs : (spanningRatioBound A * Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 =
      (2 * (1 + A ^ 2 + A * Real.sqrt (1 + A ^ 2))) * (x ^ 2 + y ^ 2) := by
    rw [mul_pow, spanningRatioBound_sq hApos.le, Real.sq_sqrt (by positivity)]
  have hcs : (c * x + y) ^ 2 ≤ (c ^ 2 + 1) * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_nonneg (c * y - x)]
  have hc_sq : c ^ 2 + 1 = 2 * (1 + A ^ 2 + A * Real.sqrt (1 + A ^ 2)) := by
    have h1 : Real.sqrt (A ^ 2 + 1) = Real.sqrt (1 + A ^ 2) := by ring_nf
    have h2 : Real.sqrt (1 + A ^ 2) ^ 2 = 1 + A ^ 2 := Real.sq_sqrt (by positivity)
    dsimp only [c]
    rw [h1]
    nlinarith only [h2]
  have hsq_le : (c * x + y) ^ 2 ≤ (spanningRatioBound A * Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by
    rw [hsq_rhs, ← hc_sq]
    exact hcs
  nlinarith only [hsq_le, hlhs_nonneg, hrhs_nonneg]

/-- Cauchy-Schwarz inequality for the `A x < y` branch of Theorem 10 (`main.tex:585-588`). -/
private theorem upperBound_lt_le_spanningRatioBound {A x y : ℝ} (hA : 1 ≤ A)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A * x + (1 + Real.sqrt (1 / A ^ 2 + 1)) * y ≤
      spanningRatioBound A * Real.sqrt (x ^ 2 + y ^ 2) := by
  have hApos : 0 < A := by linarith only [hA]
  set d := 1 + Real.sqrt (1 / A ^ 2 + 1)
  have hd_nonneg : 0 ≤ d := by positivity
  have hlhs_nonneg : 0 ≤ A * x + d * y := by positivity
  have hrhs_nonneg : 0 ≤ spanningRatioBound A * Real.sqrt (x ^ 2 + y ^ 2) :=
    mul_nonneg (spanningRatioBound_nonneg A) (Real.sqrt_nonneg _)
  have hsq_rhs : (spanningRatioBound A * Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 =
      (2 * (1 + A ^ 2 + A * Real.sqrt (1 + A ^ 2))) * (x ^ 2 + y ^ 2) := by
    rw [mul_pow, spanningRatioBound_sq hApos.le, Real.sq_sqrt (by positivity)]
  have hcs : (A * x + d * y) ^ 2 ≤ (A ^ 2 + d ^ 2) * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_nonneg (A * y - d * x)]
  have hinv_le : 1 / A ^ 2 ≤ A ^ 2 := by
    have h1 : 1 ≤ A ^ 2 := by nlinarith only [hA]
    have h2 : 1 / A ^ 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith only [h1, h2]
  have hsqrt_le : Real.sqrt (1 / A ^ 2 + 1) ≤ A * Real.sqrt (1 + A ^ 2) := by
    have h1 : Real.sqrt (1 / A ^ 2 + 1) ≤ Real.sqrt (1 + A ^ 2) :=
      Real.sqrt_le_sqrt (by linarith only [hinv_le])
    have h2 : Real.sqrt (1 + A ^ 2) ≤ A * Real.sqrt (1 + A ^ 2) :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) hA
    exact h1.trans h2
  have hd_sq : A ^ 2 + d ^ 2 ≤ 2 * (1 + A ^ 2 + A * Real.sqrt (1 + A ^ 2)) := by
    have h2 : Real.sqrt (1 / A ^ 2 + 1) ^ 2 = 1 / A ^ 2 + 1 := Real.sq_sqrt (by positivity)
    dsimp only [d]
    nlinarith only [h2, hinv_le, hsqrt_le]
  have hsq_le : (A * x + d * y) ^ 2 ≤
      (spanningRatioBound A * Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by
    rw [hsq_rhs]
    exact hcs.trans (mul_le_mul_of_nonneg_right hd_sq (by positivity))
  nlinarith only [hsq_le, hlhs_nonneg, hrhs_nonneg]

/-! ### Induction Step Helpers for Theorem 10 -/

/-- Shorthand for the induction target predicate of Theorem 10 (`main.tex:400-404`). -/
private def UpperBoundProp (A : ℝ) (P : Finset Point2D) (u v : P) : Prop :=
  (rectDelaunayGraph A P).Reachable u v ∧
  (dy u.1 v.1 ≤ A * dx u.1 v.1 →
    rectDelaunayDist A P u v ≤ (A + Real.sqrt (A ^ 2 + 1)) * dx u.1 v.1 + dy u.1 v.1) ∧
  (A * dx u.1 v.1 < dy u.1 v.1 →
    rectDelaunayDist A P u v ≤ A * dx u.1 v.1 + (1 + Real.sqrt (1 / A ^ 2 + 1)) * dy u.1 v.1)

/-- From `UpperBoundProp A P u v` and `A * dx u v ≤ dy u v` (allowing equality), deduce the `<`
bound. -/
private theorem upperBoundProp_le_bound_lt {A : ℝ} (hA : 0 < A) {P : Finset Point2D} {u v : P}
    (h : UpperBoundProp A P u v) (hle : A * dx u.1 v.1 ≤ dy u.1 v.1) :
    rectDelaunayDist A P u v ≤ A * dx u.1 v.1 + (1 + Real.sqrt (1 / A ^ 2 + 1)) * dy u.1 v.1 := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact h.2.2 hlt
  · rw [← bound_ge_eq_bound_lt_of_eq hA heq]
    exact h.2.1 heq.ge

/-- Direct edge `(u, v)` immediately satisfies `UpperBoundProp A P u v`. -/
private theorem upperBoundProp_of_adj {A : ℝ} (hA : 1 ≤ A) {P : Finset Point2D} {u v : P}
    (hadj : (rectDelaunayGraph A P).Adj u v) : UpperBoundProp A P u v := by
  have hdx := dx_nonneg u.1 v.1
  have hdy := dy_nonneg u.1 v.1
  have hd : rectDelaunayDist A P u v ≤ dx u.1 v.1 + dy u.1 v.1 :=
    (rectDelaunayDist_le_dist_of_adj hadj).trans (dist_le_dx_add_dy u.1 v.1)
  refine ⟨hadj.reachable, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hsqrt : 0 ≤ Real.sqrt (A ^ 2 + 1) := Real.sqrt_nonneg _
    nlinarith only [hd, hA, hdx, hsqrt]
  · have hsqrt : 0 ≤ Real.sqrt (1 / A ^ 2 + 1) := Real.sqrt_nonneg _
    nlinarith only [hd, hA, hdx, hdy, hsqrt]

/-- Transport `UpperBoundProp` across any `dx`/`dy`-preserving `RectTransform A A`. -/
private theorem upperBoundProp_of_transform {A : ℝ} {P : Finset Point2D} (T : RectTransform A A)
    (hdx : ∀ p q, dx (T.toEquiv p) (T.toEquiv q) = dx p q)
    (hdy : ∀ p q, dy (T.toEquiv p) (T.toEquiv q) = dy p q)
    {u v : P} (h : UpperBoundProp A (T.mapFinset P) (T.vertexEquiv P u) (T.vertexEquiv P v)) :
    UpperBoundProp A P u v := by
  have hr : (rectDelaunayGraph A P).Reachable u v := (T.reachable_iff P u v).mp h.1
  have hdeq : rectDelaunayDist A (T.mapFinset P) (T.vertexEquiv P u) (T.vertexEquiv P v) =
      rectDelaunayDist A P u v := T.rectDelaunayDist_eq P hr
  have hdx' : dx (T.vertexEquiv P u).1 (T.vertexEquiv P v).1 = dx u.1 v.1 := hdx u.1 v.1
  have hdy' : dy (T.vertexEquiv P u).1 (T.vertexEquiv P v).1 = dy u.1 v.1 := hdy u.1 v.1
  refine ⟨hr, fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · rw [← hdeq, ← hdx', ← hdy']; exact h.2.1 (by rwa [hdx', hdy'])
  · rw [← hdeq, ← hdx', ← hdy']; exact h.2.2 (by rwa [hdx', hdy'])

/-- Case 1, Subcase `A x ≥ y` (`main.tex:414-443`): `R(u, v)` empty, `u = 0`, `0 < x`, `0 < y`,
`y ≤ A * x`, given strong IH for strictly smaller `pairSize A`. -/
private theorem case1_ge {A : ℝ} (hA : 1 ≤ A) {P : Finset Point2D} (hgp : InGeneralPosition A P)
    {u v : P} (hu0 : u.1 = 0) (hvx : 0 < v.1 0) (hvy : 0 < v.1 1)
    (hslope : v.1 1 ≤ A * v.1 0) (hempty : IsEmptyRectBetween P u.1 v.1)
    (ih : ∀ a b : P, pairSize A a.1 b.1 < pairSize A u.1 v.1 → UpperBoundProp A P a b) :
    UpperBoundProp A P u v := by
  classical
  have hApos : 0 < A := by linarith only [hA]
  have hdx_uv : dx u.1 v.1 = v.1 0 := by
    simp [dx_eq_abs_sub, hu0, abs_of_pos hvx]
  have hdy_uv : dy u.1 v.1 = v.1 1 := by
    simp [dy_eq_abs_sub, hu0, abs_of_pos hvy]
  have hps_uv : pairSize A u.1 v.1 = v.1 0 := by
    simp only [pairSize, hdx_uv, hdy_uv]
    exact max_eq_left ((div_le_iff₀ hApos).mpr (by linarith only [hslope]))
  by_cases hadj : (rectDelaunayGraph A P).Adj u v
  · exact upperBoundProp_of_adj hA hadj
  -- If A * x = y, then R(u, v) itself is an empty homothet containing u and v, contradicting ¬ Adj!
  have hstrict : v.1 1 < A * v.1 0 := lt_of_le_of_ne hslope fun heq ↦ by
    have huv : u ≠ v := fun eq ↦ by rw [← eq, hu0] at hvx; simp at hvx
    let H : Homothet A := ⟨0, 0, v.1 0, hvx⟩
    have hH_emp : H.IsEmpty P := fun p hp hpI ↦ by
      apply hempty p hp
      simp only [mem_rectBetweenInterior_iff, hu0, PiLp.zero_apply,
        min_eq_left hvx.le, max_eq_right hvx.le, min_eq_left hvy.le, max_eq_right hvy.le]
      simp only [Homothet.mem_interiorSet_iff, Homothet.xE_eq_add_width,
        Homothet.yN_eq_add_mul_width, H,
        zero_add, ← heq] at hpI
      exact hpI
    have huB : u.1 ∈ H.boundarySet :=
      (H.mem_boundarySet_iff hApos u.1).mpr
        (Or.inl ⟨by simp [H, hu0], by simp [H, hu0], by simp [H, Homothet.yN_eq_add_mul_width, hu0,
          ← heq, hvy.le]⟩)
    have hvB : v.1 ∈ H.boundarySet :=
      (H.mem_boundarySet_iff hApos v.1).mpr
        (Or.inr (Or.inl ⟨by simp [H, Homothet.xE_eq_add_width], by simp [H, hvy.le],
          by simp [H, Homothet.yN_eq_add_mul_width, ← heq]⟩))
    exact hadj (rectDelaunayGraph_adj.mpr ⟨huv, H, hH_emp, huB, hvB⟩)
  obtain ⟨S⟩ := exists_crossingSequence hApos hgp hu0 hvx hvy hstrict hempty hadj
  have hreach_uv : (rectDelaunayGraph A P).Reachable u v := by
    have := (S.reachable_h_and_l S.k le_rfl).1
    rwa [S.h_last] at this
  refine ⟨hreach_uv, fun _ ↦ ?_,
    fun hlt ↦ by rw [hdx_uv, hdy_uv] at hlt; linarith only [hslope, hlt]⟩
  rw [hdx_uv, hdy_uv]
  by_cases hex : ∃ m, 1 ≤ m ∧ m < S.k ∧ S.IsInductive m
  · let i := Nat.find hex
    have hi : 1 ≤ i ∧ i < S.k ∧ S.IsInductive i := Nat.find_spec hex
    have hfirst : ∀ m, 1 ≤ m → m < i → ¬ S.IsInductive m := fun m hm1 hm2 hind ↦
      Nat.find_min hex hm2 ⟨hm1, hm2.trans hi.2.1, hind⟩
    have hne_hl := S.h_ne_l hi.1 hi.2.1.le hvy
    have hsqrt_ge : 1 ≤ Real.sqrt (A ^ 2 + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith only [hA]
    rcases lt_or_gt_of_ne (hgp.distinct_x (S.l i).2 (S.h i).2
        (Subtype.coe_ne_coe.mpr hne_hl.symm)) with hpt | hpt
    · -- Inductive point is h_i (Property 2a + Lemma 9 high + IH).
      have hp2a := S.firstInductive_prop2a hA hgp hu0 hvy hi.1 hi.2.1.le hfirst hi.2.2 hpt
      have hhj_ex : ∃ j : ℕ, i ≤ j ∧ j ≤ S.k ∧
          0 ≤ (S.h j).1 1 - v.1 1 ∧
          (S.h j).1 1 - v.1 1 ≤ A * (v.1 0 - (S.h j).1 0) ∧
          (S.h i).1 0 ≤ (S.h j).1 0 ∧ (S.h j).1 1 ≤ (S.h i).1 1 ∧
          rectDelaunayDist A P (S.h i) (S.h j) ≤
            ((S.h j).1 0 - (S.h i).1 0) + ((S.h i).1 1 - (S.h j).1 1) := by
        by_cases hcond : A * (v.1 0 - (S.h i).1 0) < (S.h i).1 1 - v.1 1
        · obtain ⟨j, hij, hjk, hy_nn, hle, _, _, hx_ij, hy_ij, hd_ij⟩ :=
            S.neDown_high hApos hgp hu0 hvy hi.1 hi.2.1 hcond
          exact ⟨j, hij.le, hjk, hy_nn, hle, hx_ij, hy_ij, hd_ij⟩
        · push Not at hcond
          exact ⟨i, le_rfl, hi.2.1.le, by linarith only [(S.h_bounds i hi.1 hi.2.1).2.2],
            hcond, le_rfl, le_rfl, by simp⟩
      obtain ⟨j, hij, hjk, hy_nn, hle, hx_ij, _, hd_ij⟩ := hhj_ex
      have hx_hj_le : (S.h j).1 0 ≤ v.1 0 := by
        by_cases hlt : j < S.k
        · exact (S.h_bounds j (by omega) hlt).2.1.le
        · have : j = S.k := by omega
          simp [this, S.h_last]
      have hdx_jv : dx (S.h j).1 v.1 = v.1 0 - (S.h j).1 0 := by
        simp only [dx_eq_abs_sub, abs_of_nonpos (sub_nonpos.mpr hx_hj_le)]; ring
      have hdy_jv : dy (S.h j).1 v.1 = (S.h j).1 1 - v.1 1 := by
        simp only [dy_eq_abs_sub, abs_of_nonneg hy_nn]
      have hdjv : rectDelaunayDist A P (S.h j) v ≤
          (A + Real.sqrt (A ^ 2 + 1)) * (v.1 0 - (S.h j).1 0) + ((S.h j).1 1 - v.1 1) := by
        by_cases hlt : j < S.k
        · have hxhj_pos : 0 < (S.h j).1 0 := (S.h_bounds j (by omega) hlt).1
          have hps_lt : pairSize A (S.h j).1 v.1 < pairSize A u.1 v.1 := by
            rw [hps_uv, pairSize, hdx_jv, hdy_jv, max_lt_iff]
            refine ⟨by linarith only [hxhj_pos], ?_⟩
            rw [div_lt_iff₀ hApos]
            nlinarith only [hle, hApos, hxhj_pos]
          have hih := (ih (S.h j) v hps_lt).2.1 (by rw [hdx_jv, hdy_jv]; exact hle)
          rwa [hdx_jv, hdy_jv] at hih
        · have : j = S.k := by omega
          simp [this, S.h_last]
      have hrh_i := (S.reachable_h_and_l i hi.2.1.le).1
      have hrh_j := (S.reachable_h_and_l j hjk).1
      have htri1 := rectDelaunayDist_triangle hrh_i (hrh_i.symm.trans hrh_j)
      have htri2 := rectDelaunayDist_triangle hrh_j (hrh_j.symm.trans hreach_uv)
      nlinarith only [htri1, htri2, hp2a, hd_ij, hdjv, hx_ij, hA, hsqrt_ge, hvy]
    · -- Inductive point is l_i (Property 2c + Lemma 9 low + IH).
      have hp2c := S.firstInductive_prop2c hA hgp hu0 hvy hi.1 hi.2.1.le hfirst hi.2.2 hpt
      have hlj_ex : ∃ j : ℕ, i ≤ j ∧ j ≤ S.k ∧
          0 ≤ v.1 1 - (S.lowVert j).1 1 ∧
          v.1 1 - (S.lowVert j).1 1 ≤ A * (v.1 0 - (S.lowVert j).1 0) ∧
          (S.l i).1 0 ≤ (S.lowVert j).1 0 ∧ (S.l i).1 1 ≤ (S.lowVert j).1 1 ∧
          rectDelaunayDist A P (S.l i) (S.lowVert j) ≤
            ((S.lowVert j).1 0 - (S.l i).1 0) + ((S.lowVert j).1 1 - (S.l i).1 1) := by
        by_cases hcond : A * (v.1 0 - (S.l i).1 0) < v.1 1 - (S.l i).1 1
        · obtain ⟨j, hij, hjk, hy_nn, hle, _, _, hx_ij, hy_ij, hd_ij⟩ :=
            S.neDown_low hApos hgp hu0 hvy hi.1 hi.2.1 hcond
          exact ⟨j, hij.le, hjk, hy_nn, hle, hx_ij, hy_ij, hd_ij⟩
        · push Not at hcond
          have hik_ne : i ≠ S.k := hi.2.1.ne
          refine ⟨i, le_rfl, hi.2.1.le, ?_, ?_, ?_, ?_, ?_⟩ <;>
            rw [S.lowVert_of_ne hik_ne]
          · linarith only [(S.l_bounds i hi.1 hi.2.1).2.2, hvy]
          · exact hcond
          · simp
      obtain ⟨j, hij, hjk, hy_nn, hle, hx_ij, _, hd_ij⟩ := hlj_ex
      have hx_lj_le : (S.lowVert j).1 0 ≤ v.1 0 := by
        by_cases hlt : j < S.k
        · rw [S.lowVert_of_ne hlt.ne]
          exact (S.l_bounds j (by omega) hlt).2.1.le
        · have : j = S.k := by omega
          subst this; simp
      have hdx_jv : dx (S.lowVert j).1 v.1 = v.1 0 - (S.lowVert j).1 0 := by
        simp only [dx_eq_abs_sub, abs_of_nonpos (sub_nonpos.mpr hx_lj_le)]; ring
      have hdy_jv : dy (S.lowVert j).1 v.1 = v.1 1 - (S.lowVert j).1 1 := by
        simp only [dy_eq_abs_sub, abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hy_nn))]; ring
      have hdjv : rectDelaunayDist A P (S.lowVert j) v ≤
          (A + Real.sqrt (A ^ 2 + 1)) * (v.1 0 - (S.lowVert j).1 0) +
            (v.1 1 - (S.lowVert j).1 1) := by
        by_cases hlt : j < S.k
        · have hxlj_pos : 0 < (S.lowVert j).1 0 := by
            rw [S.lowVert_of_ne hlt.ne]
            exact (S.l_bounds j (by omega) hlt).1
          have hps_lt : pairSize A (S.lowVert j).1 v.1 < pairSize A u.1 v.1 := by
            rw [hps_uv, pairSize, hdx_jv, hdy_jv, max_lt_iff]
            refine ⟨by linarith only [hxlj_pos], ?_⟩
            rw [div_lt_iff₀ hApos]
            nlinarith only [hle, hApos, hxlj_pos]
          have hih := (ih (S.lowVert j) v hps_lt).2.1 (by rw [hdx_jv, hdy_jv]; exact hle)
          rwa [hdx_jv, hdy_jv] at hih
        · have : j = S.k := by omega
          subst this; simp
      have hrl_i := (S.reachable_h_and_l i hi.2.1.le).2
      have hrl_j : (rectDelaunayGraph A P).Reachable u (S.lowVert j) := by
        by_cases hlt : j < S.k
        · rw [S.lowVert_of_ne hlt.ne]
          exact (S.reachable_h_and_l j hjk).2
        · have : j = S.k := by omega
          subst this; simpa using hreach_uv
      have htri1 := rectDelaunayDist_triangle hrl_i (hrl_i.symm.trans hrl_j)
      have htri2 := rectDelaunayDist_triangle hrl_j (hrl_j.symm.trans hreach_uv)
      nlinarith only [htri1, htri2, hp2c, hd_ij, hdjv, hx_ij, hA, hsqrt_ge]
  · push Not at hex
    exact S.firstInductive_prop1 hApos hgp hu0 hvx hvy hex

/-- Case 1, Subcase `A x < y` (`main.tex:445-500`): swap axes via `swapXYTransform` to
`L = 1 / A`. -/
private theorem case1_lt {A : ℝ} (hA : 1 ≤ A) {P : Finset Point2D} (hgp : InGeneralPosition A P)
    {u v : P} (hu0 : u.1 = 0) (hvx : 0 < v.1 0) (hvy : 0 < v.1 1)
    (hslope : A * v.1 0 < v.1 1) (hempty : IsEmptyRectBetween P u.1 v.1)
    (ih : ∀ a b : P, pairSize A a.1 b.1 < pairSize A u.1 v.1 → UpperBoundProp A P a b) :
    UpperBoundProp A P u v := by
  classical
  have hApos : 0 < A := by linarith only [hA]
  have hLpos : 0 < 1 / A := one_div_pos.mpr hApos
  have hdx_uv : dx u.1 v.1 = v.1 0 := by simp [dx_eq_abs_sub, hu0, abs_of_pos hvx]
  have hdy_uv : dy u.1 v.1 = v.1 1 := by simp [dy_eq_abs_sub, hu0, abs_of_pos hvy]
  have hps_uv : pairSize A u.1 v.1 = v.1 1 / A := by
    simp only [pairSize, hdx_uv, hdy_uv]
    exact max_eq_right ((lt_div_iff₀ hApos).mpr (by linarith only [hslope])).le
  by_cases hadj : (rectDelaunayGraph A P).Adj u v
  · exact upperBoundProp_of_adj hA hadj
  let T := swapXYTransform hApos
  let P' := T.mapFinset P
  let u' := T.vertexEquiv P u
  let v' := T.vertexEquiv P v
  have hgp' : InGeneralPosition (1 / A) P' := T.inGeneralPosition hgp
  have hu'0 : u'.1 = 0 := pt_ext
    (by simp [u', T, RectTransform.vertexEquiv_val, hu0])
    (by simp [u', T, RectTransform.vertexEquiv_val, hu0])
  have hv'x : v'.1 0 = v.1 1 := by simp [v', T, RectTransform.vertexEquiv_val]
  have hv'y : v'.1 1 = v.1 0 := by simp [v', T, RectTransform.vertexEquiv_val]
  have hv'x_pos : 0 < v'.1 0 := by linarith only [hv'x, hvy]
  have hv'y_pos : 0 < v'.1 1 := by linarith only [hv'y, hvx]
  have hslope' : v'.1 1 < 1 / A * v'.1 0 := by
    rw [hv'x, hv'y, one_div_mul_eq_div, lt_div_iff₀ hApos]
    linarith only [hslope]
  have hempty' : IsEmptyRectBetween P' u'.1 v'.1 := by
    intro p' hp' hpI
    have hp : T.toEquiv.symm p' ∈ P := T.mem_mapFinset_iff.mp hp'
    apply hempty (T.toEquiv.symm p') hp
    have h0 : (T.toEquiv.symm p') 0 = p' 1 := by
      have h := swapXYTransform_apply_one hApos (T.toEquiv.symm p')
      simpa [T] using h.symm
    have h1 : (T.toEquiv.symm p') 1 = p' 0 := by
      have h := swapXYTransform_apply_zero hApos (T.toEquiv.symm p')
      simpa [T] using h.symm
    simp only [mem_rectBetweenInterior_iff, hu0, hu'0, hv'x, hv'y, PiLp.zero_apply,
      min_eq_left hvx.le, max_eq_right hvx.le, min_eq_left hvy.le, max_eq_right hvy.le,
      h0, h1] at hpI ⊢
    exact ⟨hpI.2.2.1, hpI.2.2.2, hpI.1, hpI.2.1⟩
  have hnoedge' : ¬ (rectDelaunayGraph (1 / A) P').Adj u' v' := by
    intro h
    rcases rectDelaunayGraph_adj.mp h with ⟨hne, H₂, he, huB, hvB⟩
    have huv : u ≠ v := fun eq ↦ hne (congrArg (T.vertexEquiv P) eq)
    refine hadj (rectDelaunayGraph_adj.mpr ⟨huv, T.homothetEquiv.symm H₂, ?_, ?_, ?_⟩)
    · rw [← T.isEmpty_iff, Equiv.apply_symm_apply]; exact he
    · rw [← T.mem_boundary_iff, Equiv.apply_symm_apply]; exact huB
    · rw [← T.mem_boundary_iff, Equiv.apply_symm_apply]; exact hvB
  obtain ⟨S⟩ := exists_crossingSequence hLpos hgp' hu'0 hv'x_pos hv'y_pos
    hslope' hempty' hnoedge'
  have hreach_uv' : (rectDelaunayGraph (1 / A) P').Reachable u' v' := by
    have := (S.reachable_h_and_l S.k le_rfl).1
    rwa [S.h_last] at this
  have hreach_uv : (rectDelaunayGraph A P).Reachable u v := (T.reachable_iff P u v).mp hreach_uv'
  have hdist_eq_uv : rectDelaunayDist (1 / A) P' u' v' = rectDelaunayDist A P u v :=
    T.rectDelaunayDist_eq P hreach_uv
  refine ⟨hreach_uv, fun hle ↦ by rw [hdx_uv, hdy_uv] at hle; linarith only [hslope, hle],
    fun _ ↦ ?_⟩
  rw [hdx_uv, hdy_uv, ← hdist_eq_uv]
  have hsqrt_ge : 1 ≤ Real.sqrt (1 / A ^ 2 + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : 0 ≤ 1 / A ^ 2 := by positivity
    linarith only [this]
  by_cases hex : ∃ m, 1 ≤ m ∧ m < S.k ∧ S.IsInductive m
  · let i := Nat.find hex
    have hi : 1 ≤ i ∧ i < S.k ∧ S.IsInductive i := Nat.find_spec hex
    have hfirst : ∀ m, 1 ≤ m → m < i → ¬ S.IsInductive m := fun m hm1 hm2 hind ↦
      Nat.find_min hex hm2 ⟨hm1, hm2.trans hi.2.1, hind⟩
    have hne_hl := S.h_ne_l hi.1 hi.2.1.le hv'y_pos
    rcases lt_or_gt_of_ne (hgp'.distinct_x (S.l i).2 (S.h i).2
        (Subtype.coe_ne_coe.mpr hne_hl.symm)) with hpt | hpt
    · -- Inductive point is h'_i (Property 2b + Lemma 9 high + IH).
      have hp2b := S.firstInductive_prop2b hA hgp' hu'0 hv'y_pos hi.1 hi.2.1.le hfirst hi.2.2 hpt
      have hhj_ex : ∃ j : ℕ, i ≤ j ∧ j ≤ S.k ∧
          0 ≤ (S.h j).1 1 - v'.1 1 ∧
          (S.h j).1 1 - v'.1 1 ≤ 1 / A * (v'.1 0 - (S.h j).1 0) ∧
          (S.h i).1 0 ≤ (S.h j).1 0 ∧ (S.h j).1 1 ≤ (S.h i).1 1 ∧
          rectDelaunayDist (1 / A) P' (S.h i) (S.h j) ≤
            ((S.h j).1 0 - (S.h i).1 0) + ((S.h i).1 1 - (S.h j).1 1) := by
        by_cases hcond : 1 / A * (v'.1 0 - (S.h i).1 0) < (S.h i).1 1 - v'.1 1
        · obtain ⟨j, hij, hjk, hy_nn, hle, _, _, hx_ij, hy_ij, hd_ij⟩ :=
            S.neDown_high hLpos hgp' hu'0 hv'y_pos hi.1 hi.2.1 hcond
          exact ⟨j, hij.le, hjk, hy_nn, hle, hx_ij, hy_ij, hd_ij⟩
        · push Not at hcond
          exact ⟨i, le_rfl, hi.2.1.le, by linarith only [(S.h_bounds i hi.1 hi.2.1).2.2],
            hcond, le_rfl, le_rfl, by simp⟩
      obtain ⟨j, hij, hjk, hy_nn, hle, hx_ij, hy_ij, hd_ij⟩ := hhj_ex
      have hx_hj_le : (S.h j).1 0 ≤ v'.1 0 := by
        by_cases hlt : j < S.k
        · exact (S.h_bounds j (by omega) hlt).2.1.le
        · have : j = S.k := by omega
          simp [this, S.h_last]
      have hdjv : rectDelaunayDist (1 / A) P' (S.h j) v' ≤
          A * ((S.h j).1 1 - v'.1 1) +
            (1 + Real.sqrt (1 / A ^ 2 + 1)) * (v'.1 0 - (S.h j).1 0) := by
        by_cases hlt : j < S.k
        · let c : P := (T.vertexEquiv P).symm (S.h j)
          have hc_eq : T.vertexEquiv P c = S.h j := (T.vertexEquiv P).apply_symm_apply (S.h j)
          have hc0 : c.1 0 = (S.h j).1 1 := by
            rw [← hc_eq, RectTransform.vertexEquiv_val]
            exact (swapXYTransform_apply_one hApos c.1).symm
          have hc1 : c.1 1 = (S.h j).1 0 := by
            rw [← hc_eq, RectTransform.vertexEquiv_val]
            exact (swapXYTransform_apply_zero hApos c.1).symm
          have hdx_cv : dx c.1 v.1 = (S.h j).1 1 - v'.1 1 := by
            rw [dx_eq_abs_sub, hc0, ← hv'y, abs_of_nonneg hy_nn]
          have hdy_cv : dy c.1 v.1 = v'.1 0 - (S.h j).1 0 := by
            rw [dy_eq_abs_sub, hc1, ← hv'x, abs_of_nonpos (sub_nonpos.mpr hx_hj_le)]; ring
          have hxhj_pos : 0 < (S.h j).1 0 := (S.h_bounds j (by omega) hlt).1
          have hslope_cv : A * dx c.1 v.1 ≤ dy c.1 v.1 := by
            rw [hdx_cv, hdy_cv]
            have hmul := mul_le_mul_of_nonneg_left hle hApos.le
            have hcan : A * (1 / A * (v'.1 0 - (S.h j).1 0)) = v'.1 0 - (S.h j).1 0 := by
              rw [← mul_assoc, mul_one_div_cancel hApos.ne', one_mul]
            linarith only [hmul, hcan]
          have hps_lt : pairSize A c.1 v.1 < pairSize A u.1 v.1 := by
            rw [hps_uv, pairSize, hdx_cv, hdy_cv, max_lt_iff]
            refine ⟨?_, (div_lt_div_iff_of_pos_right hApos).mpr (by linarith only [hv'x, hxhj_pos])⟩
            rw [lt_div_iff₀ hApos]
            have hmul := mul_le_mul_of_nonneg_left hle hApos.le
            have hcan : A * (1 / A * (v'.1 0 - (S.h j).1 0)) = v'.1 0 - (S.h j).1 0 := by
              rw [← mul_assoc, mul_one_div_cancel hApos.ne', one_mul]
            linarith only [hmul, hcan, hv'x, hxhj_pos]
          have hih := ih c v hps_lt
          have hdist_cv := upperBoundProp_le_bound_lt hApos hih hslope_cv
          have hdeq_cv : rectDelaunayDist (1 / A) P' (S.h j) v' = rectDelaunayDist A P c v := by
            rw [← hc_eq]
            exact T.rectDelaunayDist_eq P hih.1
          rw [hdeq_cv, ← hdx_cv, ← hdy_cv]
          exact hdist_cv
        · have : j = S.k := by omega
          simp [this, S.h_last]
      have hrh_i := (S.reachable_h_and_l i hi.2.1.le).1
      have hrh_j := (S.reachable_h_and_l j hjk).1
      have htri1 := rectDelaunayDist_triangle hrh_i (hrh_i.symm.trans hrh_j)
      have htri2 := rectDelaunayDist_triangle hrh_j (hrh_j.symm.trans hreach_uv')
      nlinarith only [htri1, htri2, hp2b, hd_ij, hdjv, hx_ij, hy_ij, hv'x, hv'y, hA, hApos,
        hvx, hsqrt_ge]
    · -- Inductive point is l'_i (Property 2d + Lemma 9 low + IH).
      have hp2d := S.firstInductive_prop2d hA hgp' hu'0 hv'y_pos hi.1 hi.2.1.le hfirst hi.2.2 hpt
      have hlj_ex : ∃ j : ℕ, i ≤ j ∧ j ≤ S.k ∧
          0 ≤ v'.1 1 - (S.lowVert j).1 1 ∧
          v'.1 1 - (S.lowVert j).1 1 ≤ 1 / A * (v'.1 0 - (S.lowVert j).1 0) ∧
          (S.l i).1 0 ≤ (S.lowVert j).1 0 ∧ (S.l i).1 1 ≤ (S.lowVert j).1 1 ∧
          rectDelaunayDist (1 / A) P' (S.l i) (S.lowVert j) ≤
            ((S.lowVert j).1 0 - (S.l i).1 0) + ((S.lowVert j).1 1 - (S.l i).1 1) := by
        by_cases hcond : 1 / A * (v'.1 0 - (S.l i).1 0) < v'.1 1 - (S.l i).1 1
        · obtain ⟨j, hij, hjk, hy_nn, hle, _, _, hx_ij, hy_ij, hd_ij⟩ :=
            S.neDown_low hLpos hgp' hu'0 hv'y_pos hi.1 hi.2.1 hcond
          exact ⟨j, hij.le, hjk, hy_nn, hle, hx_ij, hy_ij, hd_ij⟩
        · push Not at hcond
          have hik_ne : i ≠ S.k := hi.2.1.ne
          refine ⟨i, le_rfl, hi.2.1.le, ?_, ?_, ?_, ?_, ?_⟩ <;>
            rw [S.lowVert_of_ne hik_ne]
          · linarith only [(S.l_bounds i hi.1 hi.2.1).2.2, hv'y_pos]
          · exact hcond
          · simp
      obtain ⟨j, hij, hjk, hy_nn, hle, hx_ij, hy_ij, hd_ij⟩ := hlj_ex
      have hx_lj_le : (S.lowVert j).1 0 ≤ v'.1 0 := by
        by_cases hlt : j < S.k
        · rw [S.lowVert_of_ne hlt.ne]
          exact (S.l_bounds j (by omega) hlt).2.1.le
        · have : j = S.k := by omega
          subst this; simp
      have hdjv : rectDelaunayDist (1 / A) P' (S.lowVert j) v' ≤
          A * (v'.1 1 - (S.lowVert j).1 1) +
            (1 + Real.sqrt (1 / A ^ 2 + 1)) * (v'.1 0 - (S.lowVert j).1 0) := by
        by_cases hlt : j < S.k
        · let c : P := (T.vertexEquiv P).symm (S.lowVert j)
          have hc_eq : T.vertexEquiv P c = S.lowVert j :=
            (T.vertexEquiv P).apply_symm_apply (S.lowVert j)
          have hc0 : c.1 0 = (S.lowVert j).1 1 := by
            rw [← hc_eq, RectTransform.vertexEquiv_val]
            exact (swapXYTransform_apply_one hApos c.1).symm
          have hc1 : c.1 1 = (S.lowVert j).1 0 := by
            rw [← hc_eq, RectTransform.vertexEquiv_val]
            exact (swapXYTransform_apply_zero hApos c.1).symm
          have hdx_cv : dx c.1 v.1 = v'.1 1 - (S.lowVert j).1 1 := by
            rw [dx_eq_abs_sub, hc0, ← hv'y,
              abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hy_nn))]
            ring
          have hdy_cv : dy c.1 v.1 = v'.1 0 - (S.lowVert j).1 0 := by
            rw [dy_eq_abs_sub, hc1, ← hv'x, abs_of_nonpos (sub_nonpos.mpr hx_lj_le)]; ring
          have hxlj_pos : 0 < (S.lowVert j).1 0 := by
            rw [S.lowVert_of_ne hlt.ne]
            exact (S.l_bounds j (by omega) hlt).1
          have hslope_cv : A * dx c.1 v.1 ≤ dy c.1 v.1 := by
            rw [hdx_cv, hdy_cv]
            have hmul := mul_le_mul_of_nonneg_left hle hApos.le
            have hcan : A * (1 / A * (v'.1 0 - (S.lowVert j).1 0)) =
                v'.1 0 - (S.lowVert j).1 0 := by
              rw [← mul_assoc, mul_one_div_cancel hApos.ne', one_mul]
            linarith only [hmul, hcan]
          have hps_lt : pairSize A c.1 v.1 < pairSize A u.1 v.1 := by
            rw [hps_uv, pairSize, hdx_cv, hdy_cv, max_lt_iff]
            refine ⟨?_, (div_lt_div_iff_of_pos_right hApos).mpr (by linarith only [hv'x, hxlj_pos])⟩
            rw [lt_div_iff₀ hApos]
            have hmul := mul_le_mul_of_nonneg_left hle hApos.le
            have hcan : A * (1 / A * (v'.1 0 - (S.lowVert j).1 0)) =
                v'.1 0 - (S.lowVert j).1 0 := by
              rw [← mul_assoc, mul_one_div_cancel hApos.ne', one_mul]
            linarith only [hmul, hcan, hv'x, hxlj_pos]
          have hih := ih c v hps_lt
          have hdist_cv := upperBoundProp_le_bound_lt hApos hih hslope_cv
          have hdeq_cv : rectDelaunayDist (1 / A) P' (S.lowVert j) v' =
              rectDelaunayDist A P c v := by
            rw [← hc_eq]
            exact T.rectDelaunayDist_eq P hih.1
          rw [hdeq_cv, ← hdx_cv, ← hdy_cv]
          exact hdist_cv
        · have : j = S.k := by omega
          subst this; simp
      have hrl_i := (S.reachable_h_and_l i hi.2.1.le).2
      have hrl_j : (rectDelaunayGraph (1 / A) P').Reachable u' (S.lowVert j) := by
        by_cases hlt : j < S.k
        · rw [S.lowVert_of_ne hlt.ne]
          exact (S.reachable_h_and_l j hjk).2
        · have : j = S.k := by omega
          subst this; simpa using hreach_uv'
      have htri1 := rectDelaunayDist_triangle hrl_i (hrl_i.symm.trans hrl_j)
      have htri2 := rectDelaunayDist_triangle hrl_j (hrl_j.symm.trans hreach_uv')
      nlinarith only [htri1, htri2, hp2d, hd_ij, hdjv, hx_ij, hy_ij, hv'x, hv'y, hA, hsqrt_ge]
  · push Not at hex
    have h1 := S.firstInductive_prop1 hLpos hgp' hu'0 hv'x_pos hv'y_pos hex
    have hsq : Real.sqrt ((1 / A) ^ 2 + 1) = Real.sqrt (1 / A ^ 2 + 1) := by
      congr 1; rw [one_div, inv_pow, one_div]
    have hinv_le : 1 / A ≤ 1 := div_le_one_of_le₀ hA hApos.le
    rw [hsq, hv'x, hv'y] at h1
    nlinarith only [h1, hinv_le, hA, hvx, hvy]

/-- Helper for Case 2: if a homothet `H = [0, w] × [0, A * w]` (`w > 0`) contains a point of `P`
in its interior, then there exists an interior point `p' ∈ P ∩ H.interiorSet` that is adjacent to
`u = 0` in `rectDelaunayGraph A P`. -/
private theorem exists_adj_in_homothet_interior {A : ℝ} (hA : 0 < A) {P : Finset Point2D}
    {u : P} (hu0 : u.1 = 0) {H : Homothet A} (hHx : H.xW = 0) (hHy : H.yS = 0)
    (hne : ¬ H.IsEmpty P) :
    ∃ p' : P, p'.1 ∈ H.interiorSet ∧ (rectDelaunayGraph A P).Adj u p' := by
  classical
  have hex : ∃ q ∈ P, q ∈ H.interiorSet := by
    by_contra h; push Not at h; exact hne h
  let S := P.filter (fun q ↦ q ∈ H.interiorSet)
  have hS : S.Nonempty := by
    obtain ⟨q, hqP, hqI⟩ := hex
    exact ⟨q, Finset.mem_filter.mpr ⟨hqP, hqI⟩⟩
  obtain ⟨q, hqS, hqmin⟩ := S.exists_min_image (fun p ↦ pairSize A 0 p) hS
  have ⟨hqP, hqI⟩ := Finset.mem_filter.mp hqS
  have hq0 : 0 < q 0 := by
    have := hqI.1; linarith only [this, hHx]
  have hq1 : 0 < q 1 := by
    have := hqI.2.2.1; linarith only [this, hHy]
  have hdxq : dx 0 q = q 0 := by simp [dx_eq_abs_sub, abs_of_pos hq0]
  have hdyq : dy 0 q = q 1 := by simp [dy_eq_abs_sub, abs_of_pos hq1]
  let w := pairSize A 0 q
  have hw_pos : 0 < w := lt_of_lt_of_le hq0 (by rw [← hdxq]; exact le_max_left _ _)
  let H' : Homothet A := ⟨0, 0, w, hw_pos⟩
  have hw_lt : w < H.width := by
    simp only [w, pairSize, hdxq, hdyq, max_lt_iff]
    refine ⟨by have :=
      hqI.2.1; simp only [Homothet.xE_eq_add_width, hHx, zero_add] at this; exact this, ?_⟩
    rw [div_lt_iff₀ hA]
    have := hqI.2.2.2
    simp only [Homothet.yN_eq_add_mul_width, hHy, zero_add] at this
    linarith only [this]
  have hH'_emp : H'.IsEmpty P := by
    intro r hrP hrI
    simp only [Homothet.mem_interiorSet_iff, Homothet.xE_eq_add_width, Homothet.yN_eq_add_mul_width,
      H',
      zero_add] at hrI
    have hrI_H : r ∈ H.interiorSet := by
      refine ⟨by linarith only [hrI.1, hHx], ?_, by linarith only [hrI.2.2.1, hHy], ?_⟩
      · simp only [Homothet.xE_eq_add_width, hHx, zero_add]; linarith only [hrI.2.1, hw_lt]
      · simp only [Homothet.yN_eq_add_mul_width, hHy, zero_add]; nlinarith only [hrI.2.2.2, hw_lt,
        hA]
    have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hrP, hrI_H⟩
    have hle := hqmin r hrS
    have hdxr : dx 0 r = r 0 := by simp [dx_eq_abs_sub, abs_of_pos hrI.1]
    have hdyr : dy 0 r = r 1 := by simp [dy_eq_abs_sub, abs_of_pos hrI.2.2.1]
    have hlt_w : pairSize A 0 r < w := by
      simp only [pairSize, hdxr, hdyr, max_lt_iff]
      exact ⟨hrI.2.1, (div_lt_iff₀ hA).mpr (by linarith only [hrI.2.2.2])⟩
    linarith only [hle, hlt_w]
  have huB : u.1 ∈ H'.boundarySet :=
    (H'.mem_boundarySet_iff hA u.1).mpr
      (Or.inl ⟨by simp [H', hu0], by simp [H', hu0],
        by simp [H', Homothet.yN_eq_add_mul_width, hu0, (mul_pos hA hw_pos).le]⟩)
  have hqB : q ∈ H'.boundarySet := by
    have hq_le_x : q 0 ≤ w := by rw [← hdxq]; exact le_max_left _ _
    have hq_le_y : q 1 ≤ A * w := by
      have : q 1 / A ≤ w := by rw [← hdyq]; exact le_max_right _ _
      have := (div_le_iff₀ hA).mp this
      linarith only [this]
    rcases le_total (dy 0 q / A) (dx 0 q) with hle | hle
    · apply (H'.mem_boundarySet_iff hA q).mpr
      have hwx : w = q 0 := by dsimp only [w, pairSize]; rw [max_eq_left hle, hdxq]
      exact Or.inr (Or.inl ⟨by simp [H', Homothet.xE_eq_add_width, hwx],
        by simp [H', hq1.le], by simp [H', Homothet.yN_eq_add_mul_width, hq_le_y]⟩)
    · apply (H'.mem_boundarySet_iff hA q).mpr
      have hwy : A * w = q 1 := by
        have hw_eq : w = q 1 / A := by dsimp only [w, pairSize]; rw [max_eq_right hle, hdyq]
        rw [hw_eq, mul_div_cancel₀ _ hA.ne']
      exact Or.inr (Or.inr (Or.inr ⟨by simp [H', hq0.le],
        by simp [H', Homothet.xE_eq_add_width, hq_le_x], by simp [H', Homothet.yN_eq_add_mul_width,
          hwy]⟩))
  have hne_uq : u ≠ ⟨q, hqP⟩ := fun eq ↦ by
    have : u.1 0 = q 0 := congrArg (fun p : P ↦ p.1 0) eq
    simp [hu0] at this; linarith only [this, hq0]
  exact ⟨⟨q, hqP⟩, hqI, rectDelaunayGraph_adj.mpr ⟨hne_uq, H', hH'_emp, huB, hqB⟩⟩

/-- Case 2, Subcase `A x ≥ y` when region `A` is nonempty and region `B` is empty
(`main.tex:520-541`). -/
private theorem case2_ge_regionA {A : ℝ} (hA : 1 ≤ A) {P : Finset Point2D}
    {u v : P} (hu0 : u.1 = 0) (hvx : 0 < v.1 0) (hvy : 0 < v.1 1)
    (hslope : v.1 1 ≤ A * v.1 0)
    (hnoB : ∀ p ∈ P, p ∈ rectBetweenInterior u.1 v.1 →
      ¬ (p 1 ≤ A * p 0 ∧ v.1 1 - p 1 ≤ A * (v.1 0 - p 0)))
    (hexA : ∃ p ∈ P, p ∈ rectBetweenInterior u.1 v.1 ∧ A * p 0 < p 1)
    (ih : ∀ a b : P, pairSize A a.1 b.1 < pairSize A u.1 v.1 → UpperBoundProp A P a b) :
    UpperBoundProp A P u v := by
  classical
  have hApos : 0 < A := by linarith only [hA]
  have hdx_uv : dx u.1 v.1 = v.1 0 := by simp [dx_eq_abs_sub, hu0, abs_of_pos hvx]
  have hdy_uv : dy u.1 v.1 = v.1 1 := by simp [dy_eq_abs_sub, hu0, abs_of_pos hvy]
  have hps_uv : pairSize A u.1 v.1 = v.1 0 := by
    simp only [pairSize, hdx_uv, hdy_uv]
    exact max_eq_left ((div_le_iff₀ hApos).mpr (by linarith only [hslope]))
  let regA := P.filter (fun p ↦ p ∈ rectBetweenInterior u.1 v.1 ∧ A * p 0 < p 1)
  have hregA : regA.Nonempty := by
    obtain ⟨p, hpP, hpI, hpA⟩ := hexA
    exact ⟨p, Finset.mem_filter.mpr ⟨hpP, hpI, hpA⟩⟩
  obtain ⟨p, hpA_mem, hpmin⟩ := regA.exists_min_image (fun q ↦ q 1) hregA
  have ⟨hpP, hpI, hp_lt⟩ := Finset.mem_filter.mp hpA_mem
  have hp_box : 0 < p 0 ∧ p 0 < v.1 0 ∧ 0 < p 1 ∧ p 1 < v.1 1 := by
    simpa [mem_rectBetweenInterior_iff, hu0, min_eq_left hvx.le, max_eq_right hvx.le,
      min_eq_left hvy.le, max_eq_right hvy.le] using hpI
  have hw_pos : 0 < p 1 / A := div_pos hp_box.2.2.1 hApos
  let Ru : Homothet A := ⟨0, 0, p 1 / A, hw_pos⟩
  have hRu_sub : ∀ r ∈ Ru.interiorSet, r ∈ rectBetweenInterior u.1 v.1 := by
    intro r hrI
    simp only [Homothet.mem_interiorSet_iff, Homothet.xE_eq_add_width, Homothet.yN_eq_add_mul_width,
      Ru,
      zero_add, mul_div_cancel₀ _ hApos.ne'] at hrI
    simp only [mem_rectBetweenInterior_iff, hu0, PiLp.zero_apply,
      min_eq_left hvx.le, max_eq_right hvx.le, min_eq_left hvy.le, max_eq_right hvy.le]
    have hlt_x : p 1 / A < v.1 0 :=
      (div_lt_iff₀ hApos).mpr (by linarith only [hp_box.2.2.2, hslope])
    exact ⟨hrI.1, hrI.2.1.trans hlt_x, hrI.2.2.1, hrI.2.2.2.trans hp_box.2.2.2⟩
  by_cases hRu_emp : Ru.IsEmpty P
  · -- (u, p) is an edge; p ∉ C since p ∈ A and A * x ≥ y, so IH on (p, v) uses ≥ branch!
    have huB : u.1 ∈ Ru.boundarySet :=
      (Ru.mem_boundarySet_iff hApos u.1).mpr
        (Or.inl ⟨by simp [Ru, hu0], by simp [Ru, hu0],
          by simp [Ru, Homothet.yN_eq_add_mul_width, hu0, mul_div_cancel₀ _ hApos.ne',
            hp_box.2.2.1.le]⟩)
    have hpB : p ∈ Ru.boundarySet :=
      (Ru.mem_boundarySet_iff hApos p).mpr
        (Or.inr (Or.inr (Or.inr ⟨by simp [Ru, hp_box.1.le],
          by simp only [Ru, Homothet.xE_eq_add_width, zero_add]
             exact ((lt_div_iff₀ hApos).mpr (by linarith only [hp_lt])).le,
          by simp [Ru, Homothet.yN_eq_add_mul_width, mul_div_cancel₀ _ hApos.ne']⟩)))
    have hne_up : u ≠ ⟨p, hpP⟩ := fun eq ↦ by
      have : u.1 0 = p 0 := congrArg (fun q : P ↦ q.1 0) eq
      simp [hu0] at this; linarith only [this, hp_box.1]
    have hadj : (rectDelaunayGraph A P).Adj u ⟨p, hpP⟩ :=
      rectDelaunayGraph_adj.mpr ⟨hne_up, Ru, hRu_emp, huB, hpB⟩
    have hdx_pv : dx p v.1 = v.1 0 - p 0 := by
      simp only [dx_eq_abs_sub, abs_of_neg (sub_neg.mpr hp_box.2.1)]; ring
    have hdy_pv : dy p v.1 = v.1 1 - p 1 := by
      simp only [dy_eq_abs_sub, abs_of_neg (sub_neg.mpr hp_box.2.2.2)]; ring
    have hps_pv : pairSize A p v.1 < pairSize A u.1 v.1 := by
      rw [hps_uv, pairSize, hdx_pv, hdy_pv, max_lt_iff]
      refine ⟨by linarith only [hp_box.1], ?_⟩
      rw [div_lt_iff₀ hApos]
      linarith only [hp_box.2.2.1, hslope]
    have hih := ih ⟨p, hpP⟩ v hps_pv
    have hslope_pv : dy p v.1 ≤ A * dx p v.1 := by
      rw [hdx_pv, hdy_pv]; linarith only [hp_lt, hslope]
    have hd_pv := hih.2.1 hslope_pv
    have hd_up : rectDelaunayDist A P u ⟨p, hpP⟩ ≤ p 0 + p 1 := by
      have h1 := (rectDelaunayDist_le_dist_of_adj hadj).trans (dist_le_dx_add_dy u.1 p)
      simpa [dx_eq_abs_sub, dy_eq_abs_sub, hu0, abs_of_pos hp_box.1,
        abs_of_pos hp_box.2.2.1] using h1
    have htri := rectDelaunayDist_triangle hadj.reachable hih.1
    have hsqrt_nn : 0 ≤ Real.sqrt (A ^ 2 + 1) := Real.sqrt_nonneg _
    refine ⟨hadj.reachable.trans hih.1, fun _ ↦ ?_,
      fun hlt ↦ by rw [hdx_uv, hdy_uv] at hlt; linarith only [hslope, hlt]⟩
    rw [hdx_uv, hdy_uv]; rw [hdx_pv, hdy_pv] at hd_pv
    nlinarith only [htri, hd_up, hd_pv, hA, hsqrt_nn, hp_box.1]
  · -- Ru is non-empty: pick adjacent p' ∈ Ru.interiorSet; p' ∈ C by minimality of p and B = ∅!
    obtain ⟨p', hp'I, hadj⟩ := exists_adj_in_homothet_interior hApos hu0 rfl rfl hRu_emp
    have hp'_rect : p'.1 ∈ rectBetweenInterior u.1 v.1 := hRu_sub p'.1 hp'I
    have hp'_box : 0 < p'.1 0 ∧ p'.1 0 < v.1 0 ∧ 0 < p'.1 1 ∧ p'.1 1 < v.1 1 := by
      simpa [mem_rectBetweenInterior_iff, hu0, min_eq_left hvx.le, max_eq_right hvx.le,
        min_eq_left hvy.le, max_eq_right hvy.le] using hp'_rect
    have hp'_notA : p'.1 1 ≤ A * p'.1 0 := by
      by_contra hlt; push Not at hlt
      have hmem : p'.1 ∈ regA := Finset.mem_filter.mpr ⟨p'.2, hp'_rect, hlt⟩
      have hle := hpmin p'.1 hmem
      have hlt_y : p'.1 1 < p 1 := by
        have := hp'I.2.2.2
        simp only [Homothet.yN_eq_add_mul_width, Ru, zero_add, mul_div_cancel₀ _ hApos.ne'] at this
        exact this
      linarith only [hle, hlt_y]
    have hp'_inC : A * (v.1 0 - p'.1 0) < v.1 1 - p'.1 1 := by
      by_contra hge; push Not at hge
      exact hnoB p'.1 p'.2 hp'_rect ⟨hp'_notA, hge⟩
    have hdx_pv : dx p'.1 v.1 = v.1 0 - p'.1 0 := by
      simp only [dx_eq_abs_sub, abs_of_neg (sub_neg.mpr hp'_box.2.1)]; ring
    have hdy_pv : dy p'.1 v.1 = v.1 1 - p'.1 1 := by
      simp only [dy_eq_abs_sub, abs_of_neg (sub_neg.mpr hp'_box.2.2.2)]; ring
    have hps_pv : pairSize A p'.1 v.1 < pairSize A u.1 v.1 := by
      rw [hps_uv, pairSize, hdx_pv, hdy_pv, max_lt_iff]
      refine ⟨by linarith only [hp'_box.1], ?_⟩
      rw [div_lt_iff₀ hApos]
      linarith only [hp'_box.2.2.1, hslope]
    have hih := ih p' v hps_pv
    have hd_pv := hih.2.2 (by rw [hdx_pv, hdy_pv]; exact hp'_inC)
    have hd_up : rectDelaunayDist A P u p' ≤ p'.1 0 + p'.1 1 := by
      have h1 := (rectDelaunayDist_le_dist_of_adj hadj).trans (dist_le_dx_add_dy u.1 p'.1)
      simpa [dx_eq_abs_sub, dy_eq_abs_sub, hu0, abs_of_pos hp'_box.1,
        abs_of_pos hp'_box.2.2.1] using h1
    have htri := rectDelaunayDist_triangle hadj.reachable hih.1
    have hsqrt_nn : 0 ≤ Real.sqrt (1 / A ^ 2 + 1) := Real.sqrt_nonneg _
    have hmid : rectDelaunayDist A P u v ≤
        A * v.1 0 + (1 + Real.sqrt (1 / A ^ 2 + 1)) * v.1 1 := by
      rw [hdx_pv, hdy_pv] at hd_pv
      nlinarith only [htri, hd_up, hd_pv, hA, hsqrt_nn, hp'_box.1, hp'_box.2.2.1]
    refine ⟨hadj.reachable.trans hih.1, fun _ ↦ ?_,
      fun hlt ↦ by rw [hdx_uv, hdy_uv] at hlt; linarith only [hslope, hlt]⟩
    rw [hdx_uv, hdy_uv]
    exact hmid.trans (bound_lt_le_bound_ge hApos hslope)

/-- Case 2, Subcase `A x < y` when region `C` is nonempty and region `B` is empty
(corrected symmetric construction: `R_u` uses `q ∈ C` minimizing `x_q` so `R_u ⊆ R(u, v)`). -/
private theorem case2_lt_regionC {A : ℝ} (hA : 1 ≤ A) {P : Finset Point2D}
    {u v : P} (hu0 : u.1 = 0) (hvx : 0 < v.1 0) (hvy : 0 < v.1 1)
    (hslope : A * v.1 0 < v.1 1)
    (hnoB : ∀ p ∈ P, p ∈ rectBetweenInterior u.1 v.1 →
      ¬ (A * p 0 < p 1 ∧ A * (v.1 0 - p 0) < v.1 1 - p 1))
    (hexC : ∃ q ∈ P, q ∈ rectBetweenInterior u.1 v.1 ∧ q 1 ≤ A * q 0)
    (ih : ∀ a b : P, pairSize A a.1 b.1 < pairSize A u.1 v.1 → UpperBoundProp A P a b) :
    UpperBoundProp A P u v := by
  classical
  have hApos : 0 < A := by linarith only [hA]
  have hdx_uv : dx u.1 v.1 = v.1 0 := by simp [dx_eq_abs_sub, hu0, abs_of_pos hvx]
  have hdy_uv : dy u.1 v.1 = v.1 1 := by simp [dy_eq_abs_sub, hu0, abs_of_pos hvy]
  have hps_uv : pairSize A u.1 v.1 = v.1 1 / A := by
    simp only [pairSize, hdx_uv, hdy_uv]
    exact max_eq_right ((lt_div_iff₀ hApos).mpr (by linarith only [hslope])).le
  let regC := P.filter (fun q ↦ q ∈ rectBetweenInterior u.1 v.1 ∧ q 1 ≤ A * q 0)
  have hregC : regC.Nonempty := by
    obtain ⟨q, hqP, hqI, hqC⟩ := hexC
    exact ⟨q, Finset.mem_filter.mpr ⟨hqP, hqI, hqC⟩⟩
  obtain ⟨q, hqC_mem, hqmin⟩ := regC.exists_min_image (fun r ↦ r 0) hregC
  have ⟨hqP, hqI, hq_le⟩ := Finset.mem_filter.mp hqC_mem
  have hq_box : 0 < q 0 ∧ q 0 < v.1 0 ∧ 0 < q 1 ∧ q 1 < v.1 1 := by
    simpa [mem_rectBetweenInterior_iff, hu0, min_eq_left hvx.le, max_eq_right hvx.le,
      min_eq_left hvy.le, max_eq_right hvy.le] using hqI
  let Ru : Homothet A := ⟨0, 0, q 0, hq_box.1⟩
  have hRu_sub : ∀ r ∈ Ru.interiorSet, r ∈ rectBetweenInterior u.1 v.1 := by
    intro r hrI
    simp only [Homothet.mem_interiorSet_iff, Homothet.xE_eq_add_width, Homothet.yN_eq_add_mul_width,
      Ru,
      zero_add] at hrI
    simp only [mem_rectBetweenInterior_iff, hu0, PiLp.zero_apply,
      min_eq_left hvx.le, max_eq_right hvx.le, min_eq_left hvy.le, max_eq_right hvy.le]
    have hlt_y : A * q 0 < v.1 1 := by nlinarith only [hApos, hq_box.2.1, hslope]
    exact ⟨hrI.1, hrI.2.1.trans hq_box.2.1, hrI.2.2.1, hrI.2.2.2.trans hlt_y⟩
  by_cases hRu_emp : Ru.IsEmpty P
  · -- (u, q) is an edge; q ∉ A since q ∈ C and A * x < y, so IH on (q, v) uses < branch!
    have huB : u.1 ∈ Ru.boundarySet :=
      (Ru.mem_boundarySet_iff hApos u.1).mpr
        (Or.inl ⟨by simp [Ru, hu0], by simp [Ru, hu0],
          by simp [Ru, Homothet.yN_eq_add_mul_width, hu0, (mul_pos hApos hq_box.1).le]⟩)
    have hqB : q ∈ Ru.boundarySet :=
      (Ru.mem_boundarySet_iff hApos q).mpr
        (Or.inr (Or.inl ⟨by simp [Ru, Homothet.xE_eq_add_width], by simp [Ru, hq_box.2.2.1.le],
          by simp [Ru, Homothet.yN_eq_add_mul_width, hq_le]⟩))
    have hne_uq : u ≠ ⟨q, hqP⟩ := fun eq ↦ by
      have : u.1 0 = q 0 := congrArg (fun r : P ↦ r.1 0) eq
      simp [hu0] at this; linarith only [this, hq_box.1]
    have hadj : (rectDelaunayGraph A P).Adj u ⟨q, hqP⟩ :=
      rectDelaunayGraph_adj.mpr ⟨hne_uq, Ru, hRu_emp, huB, hqB⟩
    have hdx_qv : dx q v.1 = v.1 0 - q 0 := by
      simp only [dx_eq_abs_sub, abs_of_neg (sub_neg.mpr hq_box.2.1)]; ring
    have hdy_qv : dy q v.1 = v.1 1 - q 1 := by
      simp only [dy_eq_abs_sub, abs_of_neg (sub_neg.mpr hq_box.2.2.2)]; ring
    have hps_qv : pairSize A q v.1 < pairSize A u.1 v.1 := by
      rw [hps_uv, pairSize, hdx_qv, hdy_qv, max_lt_iff]
      refine ⟨(lt_div_iff₀ hApos).mpr (by nlinarith only [hApos, hq_box.1, hslope]),
        (div_lt_div_iff_of_pos_right hApos).mpr (by linarith only [hq_box.2.2.1])⟩
    have hih := ih ⟨q, hqP⟩ v hps_qv
    have hslope_qv : A * dx q v.1 < dy q v.1 := by
      rw [hdx_qv, hdy_qv]; linarith only [hq_le, hslope]
    have hd_qv := hih.2.2 hslope_qv
    have hd_uq : rectDelaunayDist A P u ⟨q, hqP⟩ ≤ q 0 + q 1 := by
      have h1 := (rectDelaunayDist_le_dist_of_adj hadj).trans (dist_le_dx_add_dy u.1 q)
      simpa [dx_eq_abs_sub, dy_eq_abs_sub, hu0, abs_of_pos hq_box.1,
        abs_of_pos hq_box.2.2.1] using h1
    have htri := rectDelaunayDist_triangle hadj.reachable hih.1
    have hsqrt_nn : 0 ≤ Real.sqrt (1 / A ^ 2 + 1) := Real.sqrt_nonneg _
    refine ⟨hadj.reachable.trans hih.1,
      fun hle ↦ by rw [hdx_uv, hdy_uv] at hle; linarith only [hslope, hle], fun _ ↦ ?_⟩
    rw [hdx_uv, hdy_uv]; rw [hdx_qv, hdy_qv] at hd_qv
    nlinarith only [htri, hd_uq, hd_qv, hA, hsqrt_nn, hq_box.1, hq_box.2.2.1]
  · -- Ru is non-empty: pick adjacent p' ∈ Ru.interiorSet; p' ∈ A by minimality of q and B = ∅!
    obtain ⟨p', hp'I, hadj⟩ := exists_adj_in_homothet_interior hApos hu0 rfl rfl hRu_emp
    have hp'_rect : p'.1 ∈ rectBetweenInterior u.1 v.1 := hRu_sub p'.1 hp'I
    have hp'_box : 0 < p'.1 0 ∧ p'.1 0 < v.1 0 ∧ 0 < p'.1 1 ∧ p'.1 1 < v.1 1 := by
      simpa [mem_rectBetweenInterior_iff, hu0, min_eq_left hvx.le, max_eq_right hvx.le,
        min_eq_left hvy.le, max_eq_right hvy.le] using hp'_rect
    have hp'_notC : A * p'.1 0 < p'.1 1 := by
      by_contra hle; push Not at hle
      have hmem : p'.1 ∈ regC := Finset.mem_filter.mpr ⟨p'.2, hp'_rect, hle⟩
      have hmin := hqmin p'.1 hmem
      have hlt_x : p'.1 0 < q 0 := by
        have := hp'I.2.1; simp only [Homothet.xE_eq_add_width, Ru, zero_add] at this; exact this
      linarith only [hmin, hlt_x]
    have hp'_inA : v.1 1 - p'.1 1 ≤ A * (v.1 0 - p'.1 0) := by
      by_contra hlt; push Not at hlt
      exact hnoB p'.1 p'.2 hp'_rect ⟨hp'_notC, hlt⟩
    have hdx_pv : dx p'.1 v.1 = v.1 0 - p'.1 0 := by
      simp only [dx_eq_abs_sub, abs_of_neg (sub_neg.mpr hp'_box.2.1)]; ring
    have hdy_pv : dy p'.1 v.1 = v.1 1 - p'.1 1 := by
      simp only [dy_eq_abs_sub, abs_of_neg (sub_neg.mpr hp'_box.2.2.2)]; ring
    have hps_pv : pairSize A p'.1 v.1 < pairSize A u.1 v.1 := by
      rw [hps_uv, pairSize, hdx_pv, hdy_pv, max_lt_iff]
      refine ⟨(lt_div_iff₀ hApos).mpr (by nlinarith only [hApos, hp'_box.1, hslope]),
        (div_lt_div_iff_of_pos_right hApos).mpr (by linarith only [hp'_box.2.2.1])⟩
    have hih := ih p' v hps_pv
    have hd_pv := hih.2.1 (by rw [hdx_pv, hdy_pv]; exact hp'_inA)
    have hd_up : rectDelaunayDist A P u p' ≤ p'.1 0 + p'.1 1 := by
      have h1 := (rectDelaunayDist_le_dist_of_adj hadj).trans (dist_le_dx_add_dy u.1 p'.1)
      simpa [dx_eq_abs_sub, dy_eq_abs_sub, hu0, abs_of_pos hp'_box.1,
        abs_of_pos hp'_box.2.2.1] using h1
    have htri := rectDelaunayDist_triangle hadj.reachable hih.1
    have hsqrt_nn : 0 ≤ Real.sqrt (A ^ 2 + 1) := Real.sqrt_nonneg _
    have hmid : rectDelaunayDist A P u v ≤ (A + Real.sqrt (A ^ 2 + 1)) * v.1 0 + v.1 1 := by
      rw [hdx_pv, hdy_pv] at hd_pv
      nlinarith only [htri, hd_up, hd_pv, hA, hsqrt_nn, hp'_box.1]
    refine ⟨hadj.reachable.trans hih.1,
      fun hle ↦ by rw [hdx_uv, hdy_uv] at hle; linarith only [hslope, hle], fun _ ↦ ?_⟩
    rw [hdx_uv, hdy_uv]
    exact hmid.trans (bound_ge_le_bound_lt hApos hslope.le)

/-- Strong induction on `pairRank A P u.1 v.1` proving Theorem 10 (`main.tex:400-575`). -/
private theorem upperBound1_aux {A : ℝ} (hA : 1 ≤ A) (n : ℕ) :
    ∀ (P : Finset Point2D), InGeneralPosition A P →
      ∀ (u v : P), pairRank A P u.1 v.1 ≤ n → UpperBoundProp A P u v := by
  have hApos : 0 < A := by linarith only [hA]
  induction n using Nat.strong_induction_on with
  | ind n ih_n =>
    intro P hgp u v hrank
    by_cases huv : u = v
    · subst huv
      refine ⟨SimpleGraph.Reachable.refl u, fun _ ↦ by simp, fun hlt ↦ by simp at hlt⟩
    -- Normalize to u = 0, v = (x, y) with x > 0, y > 0.
    obtain ⟨T, hdxT, hdyT, hu'0, hv'x, hv'y⟩ := normalize_pair hgp huv
    apply upperBoundProp_of_transform T hdxT hdyT
    set P' := T.mapFinset P
    set u' := T.vertexEquiv P u
    set v' := T.vertexEquiv P v
    have hgp' : InGeneralPosition A P' := T.inGeneralPosition hgp
    have hrank' : pairRank A P' u'.1 v'.1 ≤ n := by
      have := pairRank_map_eq (A := A) (P := P) T hdxT hdyT u.1 v.1
      simpa [P', u', v', RectTransform.vertexEquiv_val, this] using hrank
    have ih_local : ∀ a b : P', pairSize A a.1 b.1 < pairSize A u'.1 v'.1 →
        UpperBoundProp A P' a b := fun a b hlt ↦
      ih_n (pairRank A P' a.1 b.1) (lt_of_lt_of_le (pairRank_lt_of_pairSize_lt hlt) hrank')
        P' hgp' a b le_rfl
    have hdx_uv : dx u'.1 v'.1 = v'.1 0 := by simp [dx_eq_abs_sub, hu'0, abs_of_pos hv'x]
    have hdy_uv : dy u'.1 v'.1 = v'.1 1 := by simp [dy_eq_abs_sub, hu'0, abs_of_pos hv'y]
    by_cases hempty : IsEmptyRectBetween P' u'.1 v'.1
    · -- Case 1: R(u', v') is empty.
      by_cases hslope : v'.1 1 ≤ A * v'.1 0
      · exact case1_ge hA hgp' hu'0 hv'x hv'y hslope hempty ih_local
      · push Not at hslope
        exact case1_lt hA hgp' hu'0 hv'x hv'y hslope hempty ih_local
    · -- Case 2: R(u', v') contains a vertex of P'.
      have hex_int : ∃ p ∈ P', p ∈ rectBetweenInterior u'.1 v'.1 := by
        by_contra h; push Not at h; exact hempty h
      by_cases hslope : v'.1 1 ≤ A * v'.1 0
      · -- Subcase A x ≥ y.
        by_cases hexB : ∃ p ∈ P', p ∈ rectBetweenInterior u'.1 v'.1 ∧
            p 1 ≤ A * p 0 ∧ v'.1 1 - p 1 ≤ A * (v'.1 0 - p 0)
        · obtain ⟨p, hpP, hpI, hp1, hp2⟩ := hexB
          have hp_box : 0 < p 0 ∧ p 0 < v'.1 0 ∧ 0 < p 1 ∧ p 1 < v'.1 1 := by
            simpa [mem_rectBetweenInterior_iff, hu'0, min_eq_left hv'x.le, max_eq_right hv'x.le,
              min_eq_left hv'y.le, max_eq_right hv'y.le] using hpI
          have hps_uv : pairSize A u'.1 v'.1 = v'.1 0 := by
            simp only [pairSize, hdx_uv, hdy_uv]
            exact max_eq_left ((div_le_iff₀ hApos).mpr (by linarith only [hslope]))
          have hdx_up : dx u'.1 p = p 0 := by simp [dx_eq_abs_sub, hu'0, abs_of_pos hp_box.1]
          have hdy_up : dy u'.1 p = p 1 := by simp [dy_eq_abs_sub, hu'0, abs_of_pos hp_box.2.2.1]
          have hdx_pv : dx p v'.1 = v'.1 0 - p 0 := by
            simp only [dx_eq_abs_sub, abs_of_neg (sub_neg.mpr hp_box.2.1)]; ring
          have hdy_pv : dy p v'.1 = v'.1 1 - p 1 := by
            simp only [dy_eq_abs_sub, abs_of_neg (sub_neg.mpr hp_box.2.2.2)]; ring
          have hps_up : pairSize A u'.1 p < pairSize A u'.1 v'.1 := by
            rw [hps_uv, pairSize, hdx_up, hdy_up, max_lt_iff]
            exact ⟨hp_box.2.1, (div_lt_iff₀ hApos).mpr (by linarith only [hp_box.2.2.2, hslope])⟩
          have hps_pv : pairSize A p v'.1 < pairSize A u'.1 v'.1 := by
            rw [hps_uv, pairSize, hdx_pv, hdy_pv, max_lt_iff]
            exact ⟨by linarith only [hp_box.1],
              (div_lt_iff₀ hApos).mpr (by linarith only [hp_box.2.2.1, hslope])⟩
          have hih1 := ih_local u' ⟨p, hpP⟩ hps_up
          have hih2 := ih_local ⟨p, hpP⟩ v' hps_pv
          have hd1 := hih1.2.1 (by rw [hdx_up, hdy_up]; exact hp1)
          have hd2 := hih2.2.1 (by rw [hdx_pv, hdy_pv]; exact hp2)
          have htri := rectDelaunayDist_triangle hih1.1 hih2.1
          refine ⟨hih1.1.trans hih2.1, fun _ ↦ ?_,
            fun hlt ↦ by rw [hdx_uv, hdy_uv] at hlt; linarith only [hslope, hlt]⟩
          rw [hdx_uv, hdy_uv]; rw [hdx_up, hdy_up] at hd1; rw [hdx_pv, hdy_pv] at hd2
          linarith only [htri, hd1, hd2]
        · push Not at hexB
          have hnoB : ∀ p ∈ P', p ∈ rectBetweenInterior u'.1 v'.1 →
              ¬ (p 1 ≤ A * p 0 ∧ v'.1 1 - p 1 ≤ A * (v'.1 0 - p 0)) :=
            fun p hpP hpI ⟨h1, h2⟩ ↦ not_lt.mpr h2 (hexB p hpP hpI h1)
          by_cases hexA : ∃ p ∈ P', p ∈ rectBetweenInterior u'.1 v'.1 ∧ A * p 0 < p 1
          · exact case2_ge_regionA hA hu'0 hv'x hv'y hslope hnoB hexA ih_local
          · -- Region A is empty and B is empty, so some q ∈ C exists: rotate 180°!
            obtain ⟨q, hqP, hqI⟩ := hex_int
            have hq_notA : q 1 ≤ A * q 0 := by
              by_contra hlt; push Not at hlt; exact hexA ⟨q, hqP, hqI, hlt⟩
            have hq_inC : A * (v'.1 0 - q 0) < v'.1 1 - q 1 := hexB q hqP hqI hq_notA
            let R180 := rotate180Transform A v'.1
            have hdxR := rotate180Transform_dx A v'.1
            have hdyR := rotate180Transform_dy A v'.1
            have hprop_sym : UpperBoundProp A (R180.mapFinset P')
                (R180.vertexEquiv P' v') (R180.vertexEquiv P' u') := by
              let P'' := R180.mapFinset P'
              let u'' := R180.vertexEquiv P' v'
              let v'' := R180.vertexEquiv P' u'
              have hgp'' : InGeneralPosition A P'' := R180.inGeneralPosition hgp'
              have hu''0 : u''.1 = 0 := pt_ext
                (by simp [u'', R180, RectTransform.vertexEquiv_val, rotate180Transform_apply_zero])
                (by simp [u'', R180, RectTransform.vertexEquiv_val, rotate180Transform_apply_one])
              have hv''0 : v''.1 0 = v'.1 0 := by
                simp [v'', R180, RectTransform.vertexEquiv_val, rotate180Transform_apply_zero, hu'0]
              have hv''1 : v''.1 1 = v'.1 1 := by
                simp [v'', R180, RectTransform.vertexEquiv_val, rotate180Transform_apply_one, hu'0]
              have hrank'' : pairRank A P'' u''.1 v''.1 ≤ n := by
                have h1 := pairRank_map_eq (A := A) (P := P') R180 hdxR hdyR v'.1 u'.1
                have hcomm := pairRank_comm A P' v'.1 u'.1
                simpa [P'', u'', v'', h1, hcomm] using hrank'
              have ih'' : ∀ a b : P'', pairSize A a.1 b.1 < pairSize A u''.1 v''.1 →
                  UpperBoundProp A P'' a b := fun a b hlt ↦
                ih_n (pairRank A P'' a.1 b.1)
                  (lt_of_lt_of_le (pairRank_lt_of_pairSize_lt hlt) hrank'') P'' hgp'' a b le_rfl
              have hnoB'' : ∀ p ∈ P'', p ∈ rectBetweenInterior u''.1 v''.1 →
                  ¬ (p 1 ≤ A * p 0 ∧ v''.1 1 - p 1 ≤ A * (v''.1 0 - p 0)) := by
                intro p hpP hpI ⟨h1, h2⟩
                let r := R180.toEquiv.symm p
                have hrP : r ∈ P' := R180.mem_mapFinset_iff.mp hpP
                have hp0 : p 0 = v'.1 0 - r 0 := by
                  have := rotate180Transform_apply_zero A v'.1 r
                  simpa [R180, r] using this
                have hp1 : p 1 = v'.1 1 - r 1 := by
                  have := rotate180Transform_apply_one A v'.1 r
                  simpa [R180, r] using this
                have hrI : r ∈ rectBetweenInterior u'.1 v'.1 := by
                  simp only [mem_rectBetweenInterior_iff, hu''0, hu'0, hv''0, hv''1,
                    PiLp.zero_apply, min_eq_left hv'x.le, max_eq_right hv'x.le,
                    min_eq_left hv'y.le, max_eq_right hv'y.le, hp0, hp1] at hpI ⊢
                  exact ⟨by linarith only [hpI.2.1], by linarith only [hpI.1],
                    by linarith only [hpI.2.2.2], by linarith only [hpI.2.2.1]⟩
                rw [hp0, hp1] at h1 h2
                rw [hv''0, hv''1] at h2
                exact hnoB r hrP hrI ⟨by linarith only [h2], by linarith only [h1]⟩
              have hexA'' : ∃ p ∈ P'', p ∈ rectBetweenInterior u''.1 v''.1 ∧ A * p 0 < p 1 := by
                refine ⟨R180.toEquiv q, R180.mem_mapFinset hqP, ?_, ?_⟩
                · simp only [mem_rectBetweenInterior_iff, hu''0, hu'0, hv''0, hv''1,
                    PiLp.zero_apply, min_eq_left hv'x.le, max_eq_right hv'x.le,
                    min_eq_left hv'y.le, max_eq_right hv'y.le, R180,
                    rotate180Transform_apply_zero, rotate180Transform_apply_one] at hqI ⊢
                  exact ⟨by linarith only [hqI.2.1], by linarith only [hqI.1],
                    by linarith only [hqI.2.2.2], by linarith only [hqI.2.2.1]⟩
                · simp only [R180, rotate180Transform_apply_zero, rotate180Transform_apply_one]
                  exact hq_inC
              exact case2_ge_regionA hA hu''0 (by linarith only [hv''0, hv'x])
                (by linarith only [hv''1, hv'y]) (by rw [hv''0, hv''1]; exact hslope)
                hnoB'' hexA'' ih''
            have hvu := upperBoundProp_of_transform R180 hdxR hdyR hprop_sym
            refine ⟨hvu.1.symm, fun hle ↦ ?_, fun hlt ↦ ?_⟩
            · rw [rectDelaunayDist_comm, dx_comm, dy_comm]
              exact hvu.2.1 (by rwa [dx_comm, dy_comm])
            · rw [rectDelaunayDist_comm, dx_comm, dy_comm]
              exact hvu.2.2 (by rwa [dx_comm, dy_comm])
      · -- Subcase A x < y.
        push Not at hslope
        by_cases hexB : ∃ p ∈ P', p ∈ rectBetweenInterior u'.1 v'.1 ∧
            A * p 0 < p 1 ∧ A * (v'.1 0 - p 0) < v'.1 1 - p 1
        · obtain ⟨p, hpP, hpI, hp1, hp2⟩ := hexB
          have hp_box : 0 < p 0 ∧ p 0 < v'.1 0 ∧ 0 < p 1 ∧ p 1 < v'.1 1 := by
            simpa [mem_rectBetweenInterior_iff, hu'0, min_eq_left hv'x.le, max_eq_right hv'x.le,
              min_eq_left hv'y.le, max_eq_right hv'y.le] using hpI
          have hps_uv : pairSize A u'.1 v'.1 = v'.1 1 / A := by
            simp only [pairSize, hdx_uv, hdy_uv]
            exact max_eq_right ((lt_div_iff₀ hApos).mpr (by linarith only [hslope])).le
          have hdx_up : dx u'.1 p = p 0 := by simp [dx_eq_abs_sub, hu'0, abs_of_pos hp_box.1]
          have hdy_up : dy u'.1 p = p 1 := by simp [dy_eq_abs_sub, hu'0, abs_of_pos hp_box.2.2.1]
          have hdx_pv : dx p v'.1 = v'.1 0 - p 0 := by
            simp only [dx_eq_abs_sub, abs_of_neg (sub_neg.mpr hp_box.2.1)]; ring
          have hdy_pv : dy p v'.1 = v'.1 1 - p 1 := by
            simp only [dy_eq_abs_sub, abs_of_neg (sub_neg.mpr hp_box.2.2.2)]; ring
          have hps_up : pairSize A u'.1 p < pairSize A u'.1 v'.1 := by
            rw [hps_uv, pairSize, hdx_up, hdy_up, max_lt_iff]
            exact ⟨(lt_div_iff₀ hApos).mpr (by nlinarith only [hApos, hp_box.2.1, hslope]),
              (div_lt_div_iff_of_pos_right hApos).mpr hp_box.2.2.2⟩
          have hps_pv : pairSize A p v'.1 < pairSize A u'.1 v'.1 := by
            rw [hps_uv, pairSize, hdx_pv, hdy_pv, max_lt_iff]
            exact ⟨(lt_div_iff₀ hApos).mpr (by nlinarith only [hApos, hp_box.1, hslope]),
              (div_lt_div_iff_of_pos_right hApos).mpr (by linarith only [hp_box.2.2.1])⟩
          have hih1 := ih_local u' ⟨p, hpP⟩ hps_up
          have hih2 := ih_local ⟨p, hpP⟩ v' hps_pv
          have hd1 := hih1.2.2 (by rw [hdx_up, hdy_up]; exact hp1)
          have hd2 := hih2.2.2 (by rw [hdx_pv, hdy_pv]; exact hp2)
          have htri := rectDelaunayDist_triangle hih1.1 hih2.1
          refine ⟨hih1.1.trans hih2.1,
            fun hle ↦ by rw [hdx_uv, hdy_uv] at hle; linarith only [hslope, hle], fun _ ↦ ?_⟩
          rw [hdx_uv, hdy_uv]; rw [hdx_up, hdy_up] at hd1; rw [hdx_pv, hdy_pv] at hd2
          linarith only [htri, hd1, hd2]
        · push Not at hexB
          have hnoB : ∀ p ∈ P', p ∈ rectBetweenInterior u'.1 v'.1 →
              ¬ (A * p 0 < p 1 ∧ A * (v'.1 0 - p 0) < v'.1 1 - p 1) :=
            fun p hpP hpI ⟨h1, h2⟩ ↦ not_le.mpr h2 (hexB p hpP hpI h1)
          by_cases hexC : ∃ q ∈ P', q ∈ rectBetweenInterior u'.1 v'.1 ∧ q 1 ≤ A * q 0
          · exact case2_lt_regionC hA hu'0 hv'x hv'y hslope hnoB hexC ih_local
          · -- Region C is empty and B is empty, so some p ∈ A exists: rotate 180°!
            obtain ⟨p, hpP, hpI⟩ := hex_int
            have hp_notC : A * p 0 < p 1 := by
              by_contra hle; push Not at hle; exact hexC ⟨p, hpP, hpI, hle⟩
            have hp_inA : v'.1 1 - p 1 ≤ A * (v'.1 0 - p 0) := hexB p hpP hpI hp_notC
            let R180 := rotate180Transform A v'.1
            have hdxR := rotate180Transform_dx A v'.1
            have hdyR := rotate180Transform_dy A v'.1
            have hprop_sym : UpperBoundProp A (R180.mapFinset P')
                (R180.vertexEquiv P' v') (R180.vertexEquiv P' u') := by
              let P'' := R180.mapFinset P'
              let u'' := R180.vertexEquiv P' v'
              let v'' := R180.vertexEquiv P' u'
              have hgp'' : InGeneralPosition A P'' := R180.inGeneralPosition hgp'
              have hu''0 : u''.1 = 0 := pt_ext
                (by simp [u'', R180, RectTransform.vertexEquiv_val, rotate180Transform_apply_zero])
                (by simp [u'', R180, RectTransform.vertexEquiv_val, rotate180Transform_apply_one])
              have hv''0 : v''.1 0 = v'.1 0 := by
                simp [v'', R180, RectTransform.vertexEquiv_val, rotate180Transform_apply_zero, hu'0]
              have hv''1 : v''.1 1 = v'.1 1 := by
                simp [v'', R180, RectTransform.vertexEquiv_val, rotate180Transform_apply_one, hu'0]
              have hrank'' : pairRank A P'' u''.1 v''.1 ≤ n := by
                have h1 := pairRank_map_eq (A := A) (P := P') R180 hdxR hdyR v'.1 u'.1
                have hcomm := pairRank_comm A P' v'.1 u'.1
                simpa [P'', u'', v'', h1, hcomm] using hrank'
              have ih'' : ∀ a b : P'', pairSize A a.1 b.1 < pairSize A u''.1 v''.1 →
                  UpperBoundProp A P'' a b := fun a b hlt ↦
                ih_n (pairRank A P'' a.1 b.1)
                  (lt_of_lt_of_le (pairRank_lt_of_pairSize_lt hlt) hrank'') P'' hgp'' a b le_rfl
              have hnoB'' : ∀ q ∈ P'', q ∈ rectBetweenInterior u''.1 v''.1 →
                  ¬ (A * q 0 < q 1 ∧ A * (v''.1 0 - q 0) < v''.1 1 - q 1) := by
                intro q hqP hqI ⟨h1, h2⟩
                let r := R180.toEquiv.symm q
                have hrP : r ∈ P' := R180.mem_mapFinset_iff.mp hqP
                have hq0 : q 0 = v'.1 0 - r 0 := by
                  have := rotate180Transform_apply_zero A v'.1 r
                  simpa [R180, r] using this
                have hq1 : q 1 = v'.1 1 - r 1 := by
                  have := rotate180Transform_apply_one A v'.1 r
                  simpa [R180, r] using this
                have hrI : r ∈ rectBetweenInterior u'.1 v'.1 := by
                  simp only [mem_rectBetweenInterior_iff, hu''0, hu'0, hv''0, hv''1,
                    PiLp.zero_apply, min_eq_left hv'x.le, max_eq_right hv'x.le,
                    min_eq_left hv'y.le, max_eq_right hv'y.le, hq0, hq1] at hqI ⊢
                  exact ⟨by linarith only [hqI.2.1], by linarith only [hqI.1],
                    by linarith only [hqI.2.2.2], by linarith only [hqI.2.2.1]⟩
                rw [hq0, hq1] at h1 h2
                rw [hv''0, hv''1] at h2
                exact hnoB r hrP hrI ⟨by linarith only [h2], by linarith only [h1]⟩
              have hexC'' : ∃ q ∈ P'', q ∈ rectBetweenInterior u''.1 v''.1 ∧ q 1 ≤ A * q 0 := by
                refine ⟨R180.toEquiv p, R180.mem_mapFinset hpP, ?_, ?_⟩
                · simp only [mem_rectBetweenInterior_iff, hu''0, hu'0, hv''0, hv''1,
                    PiLp.zero_apply, min_eq_left hv'x.le, max_eq_right hv'x.le,
                    min_eq_left hv'y.le, max_eq_right hv'y.le, R180,
                    rotate180Transform_apply_zero, rotate180Transform_apply_one] at hpI ⊢
                  exact ⟨by linarith only [hpI.2.1], by linarith only [hpI.1],
                    by linarith only [hpI.2.2.2], by linarith only [hpI.2.2.1]⟩
                · simp only [R180, rotate180Transform_apply_zero, rotate180Transform_apply_one]
                  exact hp_inA
              exact case2_lt_regionC hA hu''0 (by linarith only [hv''0, hv'x])
                (by linarith only [hv''1, hv'y]) (by rw [hv''0, hv''1]; exact hslope)
                hnoB'' hexC'' ih''
            have hvu := upperBoundProp_of_transform R180 hdxR hdyR hprop_sym
            refine ⟨hvu.1.symm, fun hle ↦ ?_, fun hlt ↦ ?_⟩
            · rw [rectDelaunayDist_comm, dx_comm, dy_comm]
              exact hvu.2.1 (by rwa [dx_comm, dy_comm])
            · rw [rectDelaunayDist_comm, dx_comm, dy_comm]
              exact hvu.2.2 (by rwa [dx_comm, dy_comm])

/-! ### Public Main Theorems -/

/-- **Theorem 10 (`\label{thm:upperBound1}`, `main.tex:400-575`)**: for any finite point set `P`
in general position with respect to rectangles of vertical-to-horizontal ratio `A ≥ 1`, every
pair of vertices `u, v ∈ P` is reachable in `rectDelaunayGraph A P` with shortest-path distance
bounded by `(A + √(A² + 1)) d_x(u, v) + d_y(u, v)` when `A d_x(u, v) ≥ d_y(u, v)`, and by
`A d_x(u, v) + (1 + √(1 / A² + 1)) d_y(u, v)` when `A d_x(u, v) < d_y(u, v)`. -/
public theorem upperBound1 {A : ℝ} (hA : 1 ≤ A) {P : Finset Point2D}
    (hgp : InGeneralPosition A P) (u v : P) :
    (rectDelaunayGraph A P).Reachable u v ∧
    (A * dx u.1 v.1 ≥ dy u.1 v.1 →
      rectDelaunayDist A P u v ≤ (A + Real.sqrt (A ^ 2 + 1)) * dx u.1 v.1 + dy u.1 v.1) ∧
    (A * dx u.1 v.1 < dy u.1 v.1 →
      rectDelaunayDist A P u v ≤
        A * dx u.1 v.1 + (1 + Real.sqrt (1 / A ^ 2 + 1)) * dy u.1 v.1) :=
  upperBound1_aux hA (pairRank A P u.1 v.1) P hgp u v le_rfl

/-- Pairwise spanning-ratio upper bound when the vertical side is the long side (`1 ≤ A`). -/
public theorem rectDelaunayGraph_spanningRatio_dist_of_one_le {A : ℝ} (hA : 1 ≤ A)
    {P : Finset Point2D} (hgp : InGeneralPosition A P) (u v : P) :
    (rectDelaunayGraph A P).Reachable u v ∧
    rectDelaunayDist A P u v ≤ spanningRatioBound A * dist u.1 v.1 := by
  obtain ⟨hr, hge, hlt⟩ := upperBound1 hA hgp u v
  refine ⟨hr, ?_⟩
  have hdist : dist u.1 v.1 = Real.sqrt (dx u.1 v.1 ^ 2 + dy u.1 v.1 ^ 2) := by
    rw [dist_eq_sqrt]; congr 1; simp [dx_eq_abs_sub, dy_eq_abs_sub, sq_abs]
  rw [hdist]
  by_cases hslope : dy u.1 v.1 ≤ A * dx u.1 v.1
  · exact (hge hslope).trans
      (upperBound_ge_le_spanningRatioBound hA (dx_nonneg u.1 v.1) (dy_nonneg u.1 v.1))
  · push Not at hslope
    exact (hlt hslope).trans
      (upperBound_lt_le_spanningRatioBound hA (dx_nonneg u.1 v.1) (dy_nonneg u.1 v.1))

/-- **Final Theorem, pairwise distance form (`main.tex:594-596`)**: for any axis-aligned
rectangle with positive horizontal side `h` and vertical side `v` (vertical-to-horizontal ratio
`v / h`, aspect ratio `A = aspectRatio h v = max h v / min h v`) and any finite point set `P` in
general position, every pair `u, v ∈ P` is reachable in `rectDelaunayGraph (v / h) P` with
`d_t(u, v) ≤ √2 · √(1 + A² + A √(1 + A²)) · d_2(u, v)`. -/
public theorem rectDelaunayGraph_spanningRatio_dist {h v : ℝ} (hh : 0 < h) (hv : 0 < v)
    {P : Finset Point2D} (hgp : InGeneralPosition (v / h) P) (u w : P) :
    (rectDelaunayGraph (v / h) P).Reachable u w ∧
    rectDelaunayDist (v / h) P u w ≤ spanningRatioBound (aspectRatio h v) * dist u.1 w.1 := by
  by_cases hhv : h ≤ v
  · rw [aspectRatio_of_le hhv]
    exact rectDelaunayGraph_spanningRatio_dist_of_one_le
      ((one_le_div hh).mpr hhv) hgp u w
  · push Not at hhv
    have hLpos : 0 < v / h := div_pos hv hh
    have hA : aspectRatio h v = 1 / (v / h) := by
      rw [aspectRatio_of_ge hhv.le, one_div_div]
    have h1le : 1 ≤ 1 / (v / h) := by
      rw [one_div_div, one_le_div hv]; exact hhv.le
    let T := swapXYTransform hLpos
    have hres := rectDelaunayGraph_spanningRatio_dist_of_one_le h1le
      (T.inGeneralPosition hgp) (T.vertexEquiv P u) (T.vertexEquiv P w)
    have hr : (rectDelaunayGraph (v / h) P).Reachable u w := (T.reachable_iff P u w).mp hres.1
    refine ⟨hr, ?_⟩
    rw [hA, ← T.rectDelaunayDist_eq P hr, ← T.dist_eq u.1 w.1]
    exact hres.2

/-- **Final Theorem, spanner predicate form (`main.tex:594-596`)**: the rectangle Delaunay
triangulation for any axis-aligned rectangle `(h, v)` (`h > 0, v > 0`) is a geometric
`spanningRatioBound (aspectRatio h v)`-spanner. -/
public theorem rectDelaunayGraph_isGeometricSpanner {h v : ℝ} (hh : 0 < h) (hv : 0 < v)
    {P : Finset Point2D} (hgp : InGeneralPosition (v / h) P) :
    IsGeometricSpanner P (rectDelaunayGraph (v / h) P) (spanningRatioBound (aspectRatio h v)) :=
  fun u w ↦ rectDelaunayGraph_spanningRatio_dist hh hv hgp u w

/-- **Final Theorem (`main.tex:594-596`)**: the spanning ratio of the rectangle Delaunay
triangulation is upper-bounded by `√2 · √(1 + A² + A √(1 + A²))`, where `A = aspectRatio h v` is
the aspect ratio of the rectangle used in its construction. -/
public theorem spanningRatio_rectDelaunayGraph_le {h v : ℝ} (hh : 0 < h) (hv : 0 < v)
    {P : Finset Point2D} (hgp : InGeneralPosition (v / h) P) :
    spanningRatio P (rectDelaunayGraph (v / h) P) ≤ spanningRatioBound (aspectRatio h v) :=
  spanningRatio_le_of_isGeometricSpanner (spanningRatioBound_nonneg _)
    (rectDelaunayGraph_isGeometricSpanner hh hv hgp)

end Papers.arxiv_2211_11987
