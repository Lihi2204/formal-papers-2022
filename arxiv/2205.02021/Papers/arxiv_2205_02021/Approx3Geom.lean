module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishwanath R. Singireddy, Manjanna Basappa,
   "Max-Min $k$-Dispersion on a Convex Polygon", arXiv:2205.02021,
   https://arxiv.org/abs/2205.02021. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02021.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Geometry): Exact `1 / (2 √2)`-Approximation Bounds for Max-Min 3-Dispersion

This module formalizes the geometric approximation bounds of Section 5 (`main.tex:807-936`) of
Singireddy and Basappa, *"Max-Min $k$-Dispersion on a Convex Polygon"* (`arXiv:2205.02021`),
together with our formalization-note counterexample to the intermediate step `|ad| ≥ |α₃ α₄| / 2`
in the paper's proof (`main.tex:909`).

## Main definitions

* `perpLineVal`, `bisectorVal`: signed perpendicular displacement from the line `uv` and signed
  parallel displacement from the perpendicular bisector of `uv` (both scaled by `|uv|`).
* `tripleRadius`: the packing radius `min(|pq|, |ps|, |qs|) / 2` of three points.
* `thinKitePolygon`: strictly convex thin kite `((0, 0), (1, 1), (100, 0), (1, -1))`.

## Main results

* `pythag_bisector_u`, `pythag_bisector_v`: Pythagorean identities in `(bisectorVal, perpLineVal)`
  coordinates.
* `approx3_axis_pair_bound`, `approx3_yaxis_pair_bound`: unconditional `1 / (2 √2)` approximation
  bounds on the dominant bounding-box diagonal (Case 1 or Case 2).
* `theorem_5_1_source_proof_step_false`: counterexample to `|ad| ≥ |α₃ α₄| / 2` (`main.tex:909`).
-/

public section

namespace Papers.arxiv_2205_02021

/-- Signed cross product `(v - u) × (p - u)`, equal to `|uv|` times the signed distance from `p`
to the line through `u` and `v`. -/
@[expose] def perpLineVal (p u v : Plane) : ℝ :=
  cross2 u v p

/-- Coordinate expansion of `perpLineVal`. -/
theorem perpLineVal_coords (p u v : Plane) :
    perpLineVal p u v = (v 0 - u 0) * (p 1 - u 1) - (v 1 - u 1) * (p 0 - u 0) := rfl

/-- Signed dot product `(p - (u + v) / 2) · (v - u)`, equal to `|uv|` times the signed distance
from `p` to the perpendicular bisector of `uv`. -/
@[expose] noncomputable def bisectorVal (p u v : Plane) : ℝ :=
  (p 0 - (u 0 + v 0) / 2) * (v 0 - u 0) + (p 1 - (u 1 + v 1) / 2) * (v 1 - u 1)

/-- Coordinate expansion of `bisectorVal`. -/
theorem bisectorVal_coords (p u v : Plane) :
    bisectorVal p u v =
      (p 0 - (u 0 + v 0) / 2) * (v 0 - u 0) + (p 1 - (u 1 + v 1) / 2) * (v 1 - u 1) := rfl

/-- Packing radius achieved by placing three congruent disks at `p, q, s`. -/
@[expose] noncomputable def tripleRadius (p q s : Plane) : ℝ :=
  min (dist p q) (min (dist p s) (dist q s)) / 2

theorem tripleRadius_nonneg (p q s : Plane) : 0 ≤ tripleRadius p q s := by
  unfold tripleRadius
  positivity

theorem tripleRadius_le_left (p q s : Plane) : 2 * tripleRadius p q s ≤ dist p q := by
  unfold tripleRadius
  linarith [min_le_left (dist p q) (min (dist p s) (dist q s))]

theorem tripleRadius_le_mid (p q s : Plane) : 2 * tripleRadius p q s ≤ dist p s := by
  unfold tripleRadius
  linarith [le_trans (min_le_right (dist p q) _) (min_le_left (dist p s) (dist q s))]

theorem tripleRadius_le_right (p q s : Plane) : 2 * tripleRadius p q s ≤ dist q s := by
  unfold tripleRadius
  linarith [le_trans (min_le_right (dist p q) _) (min_le_right (dist p s) (dist q s))]

theorem tripleRadius_self_left (p q : Plane) : tripleRadius p q p ≤ 0 := by
  have h := tripleRadius_le_mid p q p
  rw [dist_self] at h
  linarith

theorem tripleRadius_self_right (p q : Plane) : tripleRadius p q q ≤ 0 := by
  have h := tripleRadius_le_right p q q
  rw [dist_self] at h
  linarith

/-- Squared-distance Pythagorean identity in `(bisectorVal, perpLineVal)` coordinates relative to
`u` (scaled by `|uv|²`). -/
theorem pythag_bisector_u (p u v : Plane) :
    dist u v ^ 2 * dist p u ^ 2 =
      (bisectorVal p u v + dist u v ^ 2 / 2) ^ 2 + perpLineVal p u v ^ 2 := by
  rw [dist_sq_eq u v, dist_sq_eq p u, bisectorVal_coords, perpLineVal_coords]
  ring

/-- Squared-distance Pythagorean identity in `(bisectorVal, perpLineVal)` coordinates relative to
`v` (scaled by `|uv|²`). -/
theorem pythag_bisector_v (p u v : Plane) :
    dist u v ^ 2 * dist p v ^ 2 =
      (bisectorVal p u v - dist u v ^ 2 / 2) ^ 2 + perpLineVal p u v ^ 2 := by
  rw [dist_sq_eq u v, dist_sq_eq p v, bisectorVal_coords, perpLineVal_coords]
  ring

theorem perpLineVal_left (u v : Plane) : perpLineVal u u v = 0 := by
  rw [perpLineVal_coords]; ring

theorem perpLineVal_right (u v : Plane) : perpLineVal v u v = 0 := by
  rw [perpLineVal_coords]; ring

theorem bisectorVal_left (u v : Plane) : bisectorVal u u v = -(dist u v ^ 2 / 2) := by
  rw [dist_sq_eq u v]; unfold bisectorVal; ring

theorem bisectorVal_right (u v : Plane) : bisectorVal v u v = dist u v ^ 2 / 2 := by
  rw [dist_sq_eq u v]; unfold bisectorVal; ring

private theorem exists_far_from_pair {n : ℕ} (P : Polygon Plane n) {S : Finset (Fin n)}
    (hS : S.card = 3) (D : ℝ) (hD : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D ≤ dist (P i) (P j))
    (a c : Fin n) :
    ∃ z ∈ S, D / 2 ≤ dist (P z) (P a) ∧ D / 2 ≤ dist (P z) (P c) := by
  have hlt_a : ∀ i ∈ S, ∀ j ∈ S, dist (P i) (P a) < D / 2 → dist (P j) (P a) < D / 2 → i = j := by
    intro i hi j hj hia hja
    by_contra hne
    have h1 := hD i hi j hj hne
    have htri := dist_triangle (P i) (P a) (P j)
    rw [dist_comm (P a) (P j)] at htri
    linarith
  have hlt_c : ∀ i ∈ S, ∀ j ∈ S, dist (P i) (P c) < D / 2 → dist (P j) (P c) < D / 2 → i = j := by
    intro i hi j hj hic hjc
    by_contra hne
    have h1 := hD i hi j hj hne
    have htri := dist_triangle (P i) (P c) (P j)
    rw [dist_comm (P c) (P j)] at htri
    linarith
  set Sa := S.filter fun i => dist (P i) (P a) < D / 2
  set Sc := S.filter fun i => dist (P i) (P c) < D / 2
  have hSa : Sa.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
    hlt_a i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hSc : Sc.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
    hlt_c i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hU : (Sa ∪ Sc).card < S.card := by
    have hle := Finset.card_union_le Sa Sc
    omega
  obtain ⟨z, hzS, hzU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  simp only [Finset.mem_union, Finset.mem_filter, Sa, Sc, not_or, not_and, not_lt] at hzU
  exact ⟨z, hzS, hzU.1 hzS, hzU.2 hzS⟩

private theorem subcaseA_right_abs_le {pa pc pz : Plane}
    (hx_le : pz 0 ≤ pc 0) (hW0 : 0 ≤ pc 0 - pa 0)
    (hdy : |pc 1 - pa 1| ≤ pc 0 - pa 0)
    (hXpos : 0 < bisectorVal pz pa pc - dist pa pc ^ 2 / 2) :
    bisectorVal pz pa pc - dist pa pc ^ 2 / 2 ≤ |perpLineVal pz pa pc| := by
  set wx := pz 0 - pc 0
  set wy := pz 1 - pc 1
  set dx := pc 0 - pa 0
  set dy := pc 1 - pa 1
  have hXeq : bisectorVal pz pa pc - dist pa pc ^ 2 / 2 = wx * dx + wy * dy := by
    rw [dist_sq_eq pa pc]; unfold bisectorVal; ring
  have hYeq : perpLineVal pz pa pc = dx * wy - dy * wx := by
    rw [perpLineVal_coords]; ring
  rw [hXeq] at hXpos ⊢
  rw [hYeq]
  have hwx : wx ≤ 0 := by linarith
  have hwxdx : wx * dx ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hwx hW0
  have hwydy : 0 < wy * dy := by linarith
  have hdy_le : dy ≤ dx := (abs_le.mp hdy).2
  have hndy_le : -dy ≤ dx := by linarith [(abs_le.mp hdy).1]
  rcases lt_or_ge 0 dy with hdy_pos | hdy_nonpos
  · have hwy_pos : 0 < wy := pos_of_mul_pos_left hwydy hdy_pos.le
    have h3 : wx * dx + wy * dy ≤ dx * wy - dy * wx := by
      nlinarith only [hwx, hW0, hdy_pos, hwy_pos, hdy_le, hndy_le]
    exact le_trans h3 (le_abs_self _)
  · have hdy_neg : dy < 0 := lt_of_le_of_ne hdy_nonpos fun h0 => by simp [h0] at hwydy
    have hwy_neg : wy < 0 := neg_of_mul_pos_left hwydy hdy_neg.le
    have h3 : wx * dx + wy * dy ≤ -(dx * wy - dy * wx) := by
      nlinarith only [hwx, hW0, hdy_neg, hwy_neg, hdy_le, hndy_le]
    exact le_trans h3 (neg_le_abs _)

private theorem subcaseA_left_abs_le {pa pc pz : Plane}
    (hx_ge : pa 0 ≤ pz 0) (hW0 : 0 ≤ pc 0 - pa 0)
    (hdy : |pc 1 - pa 1| ≤ pc 0 - pa 0)
    (hXneg : 0 < -(bisectorVal pz pa pc + dist pa pc ^ 2 / 2)) :
    -(bisectorVal pz pa pc + dist pa pc ^ 2 / 2) ≤ |perpLineVal pz pa pc| := by
  set wx := pz 0 - pa 0
  set wy := pz 1 - pa 1
  set dx := pc 0 - pa 0
  set dy := pc 1 - pa 1
  have hXeq : -(bisectorVal pz pa pc + dist pa pc ^ 2 / 2) = -(wx * dx + wy * dy) := by
    rw [dist_sq_eq pa pc]; unfold bisectorVal; ring
  have hYeq : perpLineVal pz pa pc = dx * wy - dy * wx :=
    perpLineVal_coords pz pa pc
  rw [hXeq] at hXneg ⊢
  rw [hYeq]
  have hwx : 0 ≤ wx := by linarith
  have hwxdx : 0 ≤ wx * dx := mul_nonneg hwx hW0
  have hwydy : wy * dy < 0 := by linarith
  have hdy_le : dy ≤ dx := (abs_le.mp hdy).2
  have hndy_le : -dy ≤ dx := by linarith [(abs_le.mp hdy).1]
  rcases lt_or_ge 0 dy with hdy_pos | hdy_nonpos
  · have hwy_neg : wy < 0 := neg_of_mul_neg_left hwydy hdy_pos.le
    have h3 : -(wx * dx + wy * dy) ≤ -(dx * wy - dy * wx) := by
      nlinarith only [hwx, hW0, hdy_pos, hwy_neg, hdy_le, hndy_le]
    exact le_trans h3 (neg_le_abs _)
  · have hdy_neg : dy < 0 := lt_of_le_of_ne hdy_nonpos fun h0 => by simp [h0] at hwydy
    have hwy_pos : 0 < wy := pos_of_mul_neg_left hwydy hdy_neg.le
    have h3 : -(wx * dx + wy * dy) ≤ dx * wy - dy * wx := by
      nlinarith only [hwx, hW0, hdy_neg, hwy_pos, hdy_le, hndy_le]
    exact le_trans h3 (le_abs_self _)

private theorem le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
    x ≤ y := by
  nlinarith only [hy, h]

/-- **Core `1 / (2 √2)` Approximation Theorem on the Dominant Horizontal Extreme Pair**:
if `a` minimizes `x`, `c` maximizes `x`, the vertical span `H` is at most `W = P c 0 - P a 0`,
`e` maximizes `|perpLineVal (P i) (P a) (P c)|`, and `f` minimizes
`|bisectorVal (P i) (P a) (P c)|`, then whenever `0 < rMax P 3`, either `{a, c, e}` (Case 1) or
`{a, c, f}` (Case 2) forms a valid 3-vertex triple with packing radius at least
`rMax P 3 / (2 * Real.sqrt 2)`. -/
theorem approx3_axis_pair_bound {n : ℕ} (P : Polygon Plane n) (hn : 3 ≤ n)
    {a c e f : Fin n}
    (ha : ∀ i : Fin n, P a 0 ≤ P i 0) (hc : ∀ i : Fin n, P i 0 ≤ P c 0)
    (hHW : ∀ i j : Fin n, |P i 1 - P j 1| ≤ P c 0 - P a 0)
    (he : ∀ i : Fin n, |perpLineVal (P i) (P a) (P c)| ≤ |perpLineVal (P e) (P a) (P c)|)
    (hf : ∀ i : Fin n, |bisectorVal (P f) (P a) (P c)| ≤ |bisectorVal (P i) (P a) (P c)|)
    (hpos : 0 < rMax P 3) :
    (a ≠ c ∧ e ≠ a ∧ e ≠ c ∧
      rMax P 3 / (2 * Real.sqrt 2) ≤ tripleRadius (P a) (P c) (P e)) ∨
    (a ≠ c ∧ f ≠ a ∧ f ≠ c ∧
      rMax P 3 / (2 * Real.sqrt 2) ≤ tripleRadius (P a) (P c) (P f)) := by
  set D := 2 * rMax P 3
  have hDpos : 0 < D := by linarith
  have hW0 : 0 ≤ P c 0 - P a 0 := by linarith [ha c]
  obtain ⟨S, hScard, hSopt⟩ := exists_optimal_subset P (k := 3) hn
  have hSD : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D ≤ dist (P i) (P j) := by
    intro i hi j hj hne
    have hle := minPairDist_le_dist P hi hj hne
    linarith
  have hL2_ge : D ^ 2 ≤ 2 * dist (P a) (P c) ^ 2 := by
    obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hij : D ≤ dist (P i) (P j) := hSD i hi j hj hne
    have hdx : |P i 0 - P j 0| ≤ P c 0 - P a 0 := by
      rw [abs_le]; constructor <;> linarith [ha i, ha j, hc i, hc j]
    have hdy : |P i 1 - P j 1| ≤ P c 0 - P a 0 := hHW i j
    have hdx2 : (P i 0 - P j 0) ^ 2 ≤ (P c 0 - P a 0) ^ 2 := by
      rw [← sq_abs (P i 0 - P j 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
    have hdy2 : (P i 1 - P j 1) ^ 2 ≤ (P c 0 - P a 0) ^ 2 := by
      rw [← sq_abs (P i 1 - P j 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
    have hW2 : (P c 0 - P a 0) ^ 2 ≤ dist (P a) (P c) ^ 2 := by
      rw [dist_sq_eq]; nlinarith only [sq_nonneg (P a 1 - P c 1)]
    have hdist_sq : dist (P i) (P j) ^ 2 ≤ 2 * (P c 0 - P a 0) ^ 2 := by
      rw [dist_sq_eq]; linarith
    have hD2 : D ^ 2 ≤ dist (P i) (P j) ^ 2 := pow_le_pow_left₀ hDpos.le hij 2
    linarith
  set L2 := dist (P a) (P c) ^ 2
  have hD2_pos : 0 < D ^ 2 := by positivity
  have hL2pos : 0 < L2 := by linarith
  have hac_ne : a ≠ c := by
    intro heq; subst heq; simp [L2] at hL2pos
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htarget_sq : (D / (2 * Real.sqrt 2)) ^ 2 = D ^ 2 / 8 := by
    rw [div_pow, mul_pow 2 (Real.sqrt 2) 2, hsqrt2]; ring
  have hac_bound : D / (2 * Real.sqrt 2) ≤ dist (P a) (P c) := by
    refine le_of_sq_le_sq_nonneg dist_nonneg ?_
    rw [htarget_sq]; linarith
  have hcase1 : L2 * (D ^ 2 / 8) ≤ perpLineVal (P e) (P a) (P c) ^ 2 →
      a ≠ c ∧ e ≠ a ∧ e ≠ c ∧
        rMax P 3 / (2 * Real.sqrt 2) ≤ tripleRadius (P a) (P c) (P e) := by
    intro hYe
    have hlhs_pos : 0 < L2 * (D ^ 2 / 8) := by positivity
    have hYe_pos : 0 < perpLineVal (P e) (P a) (P c) ^ 2 := lt_of_lt_of_le hlhs_pos hYe
    have hea : e ≠ a := by
      intro h; subst h; rw [perpLineVal_left] at hYe_pos; norm_num at hYe_pos
    have hec : e ≠ c := by
      intro h; subst h; rw [perpLineVal_right] at hYe_pos; norm_num at hYe_pos
    have hpa : D / (2 * Real.sqrt 2) ≤ dist (P a) (P e) := by
      rw [dist_comm]
      have hpy := pythag_bisector_u (P e) (P a) (P c)
      have hsqL : L2 * (D ^ 2 / 8) ≤ L2 * dist (P e) (P a) ^ 2 := by
        have hnonneg : 0 ≤ (bisectorVal (P e) (P a) (P c) + L2 / 2) ^ 2 := sq_nonneg _
        linarith
      refine le_of_sq_le_sq_nonneg dist_nonneg ?_
      rw [htarget_sq]
      exact le_of_mul_le_mul_left hsqL hL2pos
    have hpc : D / (2 * Real.sqrt 2) ≤ dist (P c) (P e) := by
      rw [dist_comm]
      have hpy := pythag_bisector_v (P e) (P a) (P c)
      have hsqL : L2 * (D ^ 2 / 8) ≤ L2 * dist (P e) (P c) ^ 2 := by
        have hnonneg : 0 ≤ (bisectorVal (P e) (P a) (P c) - L2 / 2) ^ 2 := sq_nonneg _
        linarith
      refine le_of_sq_le_sq_nonneg dist_nonneg ?_
      rw [htarget_sq]
      exact le_of_mul_le_mul_left hsqL hL2pos
    refine ⟨hac_ne, hea, hec, ?_⟩
    unfold tripleRadius
    have hmin : D / (2 * Real.sqrt 2) ≤
        min (dist (P a) (P c)) (min (dist (P a) (P e)) (dist (P c) (P e))) :=
      le_min hac_bound (le_min hpa hpc)
    have hreq : rMax P 3 / (2 * Real.sqrt 2) = (D / (2 * Real.sqrt 2)) / 2 := by
      simp only [D]; ring
    rw [hreq]
    linarith
  obtain ⟨z, _, hza, hzc⟩ := exists_far_from_pair P hScard D hSD a c
  have hza2 : D ^ 2 / 4 ≤ dist (P z) (P a) ^ 2 := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ D / 2) hza 2
    linarith
  have hzc2 : D ^ 2 / 4 ≤ dist (P z) (P c) ^ 2 := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ D / 2) hzc 2
    linarith
  have hLza : L2 * (D ^ 2 / 4) ≤ L2 * dist (P z) (P a) ^ 2 :=
    mul_le_mul_of_nonneg_left hza2 hL2pos.le
  have hLzc : L2 * (D ^ 2 / 4) ≤ L2 * dist (P z) (P c) ^ 2 :=
    mul_le_mul_of_nonneg_left hzc2 hL2pos.le
  set Xz := bisectorVal (P z) (P a) (P c)
  set Yz := perpLineVal (P z) (P a) (P c)
  have hYe_ge_Yz : Yz ^ 2 ≤ perpLineVal (P e) (P a) (P c) ^ 2 := by
    rw [← sq_abs Yz, ← sq_abs (perpLineVal (P e) (P a) (P c))]
    exact pow_le_pow_left₀ (abs_nonneg _) (he z) 2
  by_cases hXgt : L2 / 2 < |Xz|
  · left
    apply hcase1
    have hYz2 : L2 * (D ^ 2 / 8) ≤ Yz ^ 2 := by
      rcases lt_or_ge 0 Xz with hXpos | hXnonpos
      · have hXr : 0 < Xz - L2 / 2 := by rw [abs_of_pos hXpos] at hXgt; linarith
        have hle := subcaseA_right_abs_le (hc z) hW0 (hHW c a) hXr
        have hsq : (Xz - L2 / 2) ^ 2 ≤ Yz ^ 2 := by
          rw [← sq_abs Yz]; exact pow_le_pow_left₀ hXr.le hle 2
        have hpy := pythag_bisector_v (P z) (P a) (P c)
        linarith
      · have hXl : 0 < -(Xz + L2 / 2) := by rw [abs_of_nonpos hXnonpos] at hXgt; linarith
        have hle := subcaseA_left_abs_le (ha z) hW0 (hHW c a) hXl
        have hsq : (Xz + L2 / 2) ^ 2 ≤ Yz ^ 2 := by
          rw [← sq_abs Yz, ← neg_sq (Xz + L2 / 2)]
          exact pow_le_pow_left₀ hXl.le hle 2
        have hpy := pythag_bisector_u (P z) (P a) (P c)
        linarith
    exact le_trans hYz2 hYe_ge_Yz
  · push Not at hXgt
    have hmin_py : L2 * (D ^ 2 / 4) ≤ (L2 / 2 - |Xz|) ^ 2 + Yz ^ 2 := by
      rcases le_or_gt 0 Xz with hX0 | hXneg
      · rw [abs_of_nonneg hX0]
        have hpy := pythag_bisector_v (P z) (P a) (P c)
        have heq : (L2 / 2 - Xz) ^ 2 = (Xz - L2 / 2) ^ 2 := by ring
        rw [heq]; linarith
      · rw [abs_of_neg hXneg]
        have hpy := pythag_bisector_u (P z) (P a) (P c)
        have heq : (L2 / 2 - -Xz) ^ 2 = (Xz + L2 / 2) ^ 2 := by ring
        rw [heq]; linarith
    by_cases hYbig : L2 * (D ^ 2 / 8) ≤ Yz ^ 2
    · exact Or.inl (hcase1 (le_trans hYbig hYe_ge_Yz))
    · right
      have hXbig : L2 * (D ^ 2 / 8) ≤ (L2 / 2 - |Xz|) ^ 2 := by linarith
      have hlhs_pos : 0 < L2 * (D ^ 2 / 8) := by positivity
      have hsq_pos : 0 < (L2 / 2 - |Xz|) ^ 2 := lt_of_lt_of_le hlhs_pos hXbig
      have hXgap_pos : 0 < L2 / 2 - |Xz| :=
        lt_of_le_of_ne (by linarith) fun h => by rw [← h] at hsq_pos; norm_num at hsq_pos
      set Xf := bisectorVal (P f) (P a) (P c)
      have hXf_le : |Xf| ≤ |Xz| := hf z
      have hXf_gap : L2 / 2 - |Xz| ≤ L2 / 2 - |Xf| := by linarith
      have hXf_lt : |Xf| < L2 / 2 := by linarith
      have hfa : f ≠ a := by
        intro h
        have h1 : Xf = -(L2 / 2) := by
          dsimp only [Xf, L2]; rw [h]; exact bisectorVal_left (P a) (P c)
        rw [h1, abs_neg, abs_of_pos (by linarith)] at hXf_lt
        linarith
      have hfc : f ≠ c := by
        intro h
        have h1 : Xf = L2 / 2 := by
          dsimp only [Xf, L2]; rw [h]; exact bisectorVal_right (P a) (P c)
        rw [h1, abs_of_pos (by linarith)] at hXf_lt
        linarith
      have hXf_sq : L2 * (D ^ 2 / 8) ≤ (L2 / 2 - |Xf|) ^ 2 :=
        le_trans hXbig (pow_le_pow_left₀ hXgap_pos.le hXf_gap 2)
      have hXf_gap_nonneg : 0 ≤ L2 / 2 - |Xf| := by linarith
      have hfa_dist : D / (2 * Real.sqrt 2) ≤ dist (P a) (P f) := by
        rw [dist_comm]
        have hpy := pythag_bisector_u (P f) (P a) (P c)
        have h1 : (L2 / 2 - |Xf|) ^ 2 ≤ (Xf + L2 / 2) ^ 2 := by
          rcases le_or_gt 0 Xf with h0 | h0
          · rw [abs_of_nonneg h0]
            have hg0 : 0 ≤ L2 / 2 - Xf := by rwa [abs_of_nonneg h0] at hXf_gap_nonneg
            exact pow_le_pow_left₀ hg0 (by linarith) 2
          · rw [abs_of_neg h0]
            have heq : L2 / 2 - -Xf = Xf + L2 / 2 := by ring
            rw [heq]
        have hperp : 0 ≤ perpLineVal (P f) (P a) (P c) ^ 2 := sq_nonneg _
        have hsqL : L2 * (D ^ 2 / 8) ≤ L2 * dist (P f) (P a) ^ 2 := by linarith
        refine le_of_sq_le_sq_nonneg dist_nonneg ?_
        rw [htarget_sq]
        exact le_of_mul_le_mul_left hsqL hL2pos
      have hfc_dist : D / (2 * Real.sqrt 2) ≤ dist (P c) (P f) := by
        rw [dist_comm]
        have hpy := pythag_bisector_v (P f) (P a) (P c)
        have h1 : (L2 / 2 - |Xf|) ^ 2 ≤ (Xf - L2 / 2) ^ 2 := by
          rcases le_or_gt 0 Xf with h0 | h0
          · rw [abs_of_nonneg h0]
            have heq : (L2 / 2 - Xf) ^ 2 = (Xf - L2 / 2) ^ 2 := by ring
            rw [heq]
          · rw [abs_of_neg h0]
            have hle : L2 / 2 - -Xf ≤ L2 / 2 - Xf := by linarith
            have hsq := pow_le_pow_left₀
              (by rw [abs_of_neg h0] at hXf_gap_nonneg; exact hXf_gap_nonneg) hle 2
            have heq : (L2 / 2 - Xf) ^ 2 = (Xf - L2 / 2) ^ 2 := by ring
            rwa [heq] at hsq
        have hperp : 0 ≤ perpLineVal (P f) (P a) (P c) ^ 2 := sq_nonneg _
        have hsqL : L2 * (D ^ 2 / 8) ≤ L2 * dist (P f) (P c) ^ 2 := by linarith
        refine le_of_sq_le_sq_nonneg dist_nonneg ?_
        rw [htarget_sq]
        exact le_of_mul_le_mul_left hsqL hL2pos
      refine ⟨hac_ne, hfa, hfc, ?_⟩
      unfold tripleRadius
      have hmin : D / (2 * Real.sqrt 2) ≤
          min (dist (P a) (P c)) (min (dist (P a) (P f)) (dist (P c) (P f))) :=
        le_min hac_bound (le_min hfa_dist hfc_dist)
      have hreq : rMax P 3 / (2 * Real.sqrt 2) = (D / (2 * Real.sqrt 2)) / 2 := by
        simp only [D]; ring
      rw [hreq]
      linarith

private def swapPt (p : Plane) : Plane := mkPt (p 1) (p 0)

private def swapPoly {n : ℕ} (P : Polygon Plane n) : Polygon Plane n :=
  ⟨fun i => swapPt (P i)⟩

private theorem dist_swapPt (p q : Plane) : dist (swapPt p) (swapPt q) = dist p q := by
  rw [dist_eq_sqrt, dist_eq_sqrt]
  simp only [swapPt, mkPt_zero, mkPt_one]
  congr 1; ring

private theorem abs_perpLineVal_swapPt (p u v : Plane) :
    |perpLineVal (swapPt p) (swapPt u) (swapPt v)| = |perpLineVal p u v| := by
  have h : perpLineVal (swapPt p) (swapPt u) (swapPt v) = -perpLineVal p u v := by
    rw [perpLineVal_coords, perpLineVal_coords]
    unfold swapPt; simp only [mkPt_zero, mkPt_one]; ring
  rw [h, abs_neg]

private theorem bisectorVal_swapPt (p u v : Plane) :
    bisectorVal (swapPt p) (swapPt u) (swapPt v) = bisectorVal p u v := by
  unfold bisectorVal swapPt; simp only [mkPt_zero, mkPt_one]; ring

private theorem rMax_swapPoly {n k : ℕ} (P : Polygon Plane n) :
    rMax (swapPoly P) k = rMax P k :=
  rMax_congr fun i j => dist_swapPt (P i) (P j)

/-- Vertical-dominant counterpart of `approx3_axis_pair_bound` (when `W ≤ H`, using `d` = min-y and
`b` = max-y). -/
theorem approx3_yaxis_pair_bound {n : ℕ} (P : Polygon Plane n) (hn : 3 ≤ n)
    {d b e f : Fin n}
    (hd : ∀ i : Fin n, P d 1 ≤ P i 1) (hb : ∀ i : Fin n, P i 1 ≤ P b 1)
    (hWH : ∀ i j : Fin n, |P i 0 - P j 0| ≤ P b 1 - P d 1)
    (he : ∀ i : Fin n, |perpLineVal (P i) (P d) (P b)| ≤ |perpLineVal (P e) (P d) (P b)|)
    (hf : ∀ i : Fin n, |bisectorVal (P f) (P d) (P b)| ≤ |bisectorVal (P i) (P d) (P b)|)
    (hpos : 0 < rMax P 3) :
    (d ≠ b ∧ e ≠ d ∧ e ≠ b ∧
      rMax P 3 / (2 * Real.sqrt 2) ≤ tripleRadius (P d) (P b) (P e)) ∨
    (d ≠ b ∧ f ≠ d ∧ f ≠ b ∧
      rMax P 3 / (2 * Real.sqrt 2) ≤ tripleRadius (P d) (P b) (P f)) := by
  have hres := approx3_axis_pair_bound (swapPoly P) hn (a := d) (c := b) (e := e) (f := f)
    (fun i => by simpa only [swapPoly, swapPt, mkPt_zero] using hd i)
    (fun i => by simpa only [swapPoly, swapPt, mkPt_zero] using hb i)
    (fun i j => by simpa only [swapPoly, swapPt, mkPt_zero, mkPt_one] using hWH i j)
    (fun i => by simpa only [swapPoly, abs_perpLineVal_swapPt] using he i)
    (fun i => by simpa only [swapPoly, bisectorVal_swapPt] using hf i)
    (by rwa [rMax_swapPoly])
  rw [rMax_swapPoly] at hres
  simpa only [tripleRadius, swapPoly, dist_swapPt] using hres

/-! ### Counterexample to the source proof's intermediate inequality (`main.tex:909`) -/

/-- Strictly convex thin kite `((0, 0), (1, 1), (100, 0), (1, -1))` with four distinct extreme
points `a = (0, 0), b = (1, 1), c = (100, 0), d = (1, -1)` and bounding-box width `100`. -/
@[expose] def thinKitePolygon : Polygon Plane 4 :=
  ⟨![mkPt 0 0, mkPt 1 1, mkPt 100 0, mkPt 1 (-1)]⟩

theorem thinKitePolygon_isStrictlyConvexCW : IsStrictlyConvexCW thinKitePolygon := by
  refine ⟨by decide, fun i j l hc => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases l
  all_goals
    rw [isCyclicOrder_iff_val] at hc
    dsimp only at hc
    first
    | (exfalso; omega)
    | (rw [cross2_coords]
       simp only [thinKitePolygon, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
         Matrix.tail_cons, mkPt_zero, mkPt_one, Fin.isValue]
       norm_num)

/-- **Formalization note witness (`main.tex:909`)**:
the source proof of Theorem 5.1 claims in Case 1 (`main.tex:909`) that `|ad| ≥ |α₃ α₄| / 2`, where
`|α₃ α₄|` is the width of the axis-aligned bounding box `R`. On `thinKitePolygon`, all four extreme
points `a, b, c, d` are distinct, the bounding-box width is `|α₃ α₄| = 100`, yet `|ad| = √2 < 50`
and even the optimal 3-dispersion radius satisfies `rMax thinKitePolygon 3 = 1 < 25 = |α₃ α₄| / 4`.
Thus Theorem 5.1 holds unconditionally, but requires the alternative proof given in
`approx3_axis_pair_bound`. -/
theorem theorem_5_1_source_proof_step_false :
    ∃ (P : Polygon Plane 4), IsStrictlyConvexCW P ∧
      (∀ i : Fin 4, P 0 0 ≤ P i 0) ∧
      (∀ i : Fin 4, P i 1 ≤ P 1 1) ∧
      (∀ i : Fin 4, P i 0 ≤ P 2 0) ∧
      (∀ i : Fin 4, P 3 1 ≤ P i 1) ∧
      P 2 0 - P 0 0 = 100 ∧
      dist (P 0) (P 3) < (P 2 0 - P 0 0) / 2 ∧
      rMax P 3 < (P 2 0 - P 0 0) / 4 := by
  refine ⟨thinKitePolygon, thinKitePolygon_isStrictlyConvexCW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [thinKitePolygon]
  · intro i; fin_cases i <;> simp [thinKitePolygon]
  · intro i; fin_cases i <;> simp [thinKitePolygon]
  · intro i; fin_cases i <;> simp [thinKitePolygon]
  · simp [thinKitePolygon]
  · rw [dist_eq_sqrt, Real.sqrt_lt' (by norm_num [thinKitePolygon])]
    norm_num [thinKitePolygon]
  · obtain ⟨S, hScard, hSopt⟩ := exists_optimal_subset thinKitePolygon (k := 3) (by decide)
    -- Any 3-element subset of `Fin 4` contains at least two of `{0, 1, 3}`, all within
    -- distance `≤ 2`.
    have hle : minPairDist thinKitePolygon S ≤ 2 := by
      have hcard_inter : 2 ≤ (S ∩ {0, 1, 3}).card := by
        have hu : (S ∪ {0, 1, 3}).card ≤ 4 := by
          have := Finset.card_le_univ (S ∪ ({0, 1, 3} : Finset (Fin 4)))
          simpa using this
        have hinc := Finset.card_union_add_card_inter S ({0, 1, 3} : Finset (Fin 4))
        have h3 : ({0, 1, 3} : Finset (Fin 4)).card = 3 := by decide
        omega
      obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ {0, 1, 3}).card)
      obtain ⟨hiS, hiT⟩ := Finset.mem_inter.mp hi
      obtain ⟨hjS, hjT⟩ := Finset.mem_inter.mp hj
      have hmp := minPairDist_le_dist thinKitePolygon hiS hjS hne
      have hdij : dist (thinKitePolygon i) (thinKitePolygon j) ≤ 2 := by
        fin_cases i <;> fin_cases j
        all_goals
          first
          | (exfalso; simp_all; done)
          | (rw [dist_eq_sqrt, Real.sqrt_le_left (by norm_num)]
             norm_num [thinKitePolygon])
      exact le_trans hmp hdij
    have hw : thinKitePolygon 2 0 - thinKitePolygon 0 0 = 100 := by
      simp [thinKitePolygon]
    linarith

end Papers.arxiv_2205_02021
