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

public import Papers.arxiv_2211_11987.PotentialLemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Inductive and NE/SE-Path Lemmas (Section 3, Lemmas 8 and 9)

This module proves the remaining two structural lemmas for a crossing sequence `S` when `R(u, v)`
is empty and `(u, v)` is not an edge of `rectDelaunayGraph L P`:

* **Lemma 8** (`\label{lem:firstInductive}`, `main.tex:238-376`):
  `firstInductive_prop1`, `firstInductive_prop2a`, `firstInductive_prop2b`,
  `firstInductive_prop2c`, `firstInductive_prop2d`.
* **Lemma 9** (`\label{lem:NEDown}`, `main.tex:380-392`, sharp repaired form using running
  coordinates `y_{h_j}` / `y_{l_j}` and terminal vertex `v` at index `k` for the low path;
  see `Witnesses.lean` and `README.md` `## Formalization Notes`): `neDown_high`, `neDown_low`.
-/

public section

namespace Papers.arxiv_2211_11987

namespace CrossingSequence

variable {L : ℝ} {P : Finset Point2D} {u v : P}

/-! ### Lemma 8 (`\label{lem:firstInductive}`, `main.tex:238-376`) -/

/-- **Lemma 8, Property 1 (`\label{lem:firstInductive}`, `main.tex:242-243`)**: if no rectangle
in `R_1, …, R_{k-1}` is inductive, then `d_t(u, v) ≤ (L + √(L² + 1)) x + y`. -/
public theorem firstInductive_prop1 (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvx : 0 < v.1 0) (hvy : 0 < v.1 1)
    (hno : ∀ i, 1 ≤ i → i < S.k → ¬ S.IsInductive i) :
    rectDelaunayDist L P u v ≤ (L + Real.sqrt (L ^ 2 + 1)) * v.1 0 + v.1 1 := by
  have hpot_k := S.hasPotential_of_forall_not_inductive hL hgp hu0 hvy (by have := S.hk; omega)
    le_rfl hno
  have hvE := S.v_on_sideE_last hL hvy
  have hd := S.dist_le_of_hasPotential_sideE hL hvy (by have := S.hk; omega) le_rfl hpot_k
    (Or.inl S.h_last.symm) hvE
  have hsqrt : 1 ≤ Real.sqrt (L ^ 2 + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith only [hL]
  nlinarith only [hd, hsqrt, hvx, hvy]

/-- Helper bound for `d_t(u, l_i)` when `l_i` starts a maximal low path before `R_j`. -/
private theorem dist_start_low_le (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {i j : ℕ} (hij : i < j) (hjk : j ≤ S.k)
    (hfirst : ∀ m, 1 ≤ m → m < j → ¬ S.IsInductive m)
    (hiE : i = 0 ∨ (S.l i).1 ∈ (S.rect i).sideE) :
    rectDelaunayDist L P u (S.l i) ≤ (1 + L) * (S.l i).1 0 ∧ (S.l i).1 1 ≤ 0 := by
  by_cases hi0 : i = 0
  · subst hi0; rw [S.l_zero, rectDelaunayDist_self, hu0]; simp
  · have hi1 : 1 ≤ i := by omega
    have hE : (S.l i).1 ∈ (S.rect i).sideE := hiE.resolve_left hi0
    have hpot := S.hasPotential_of_forall_not_inductive hL hgp hu0 hvy hi1 (by omega)
      (fun m hm1 hm2 ↦ hfirst m hm1 (by omega))
    exact ⟨S.dist_le_of_hasPotential_sideE hL hvy hi1 (by omega) hpot (Or.inr rfl) hE,
      (S.l_bounds i hi1 (by omega)).2.2.le⟩

/-- Helper bound for `d_t(u, h_i)` when `h_i` starts a maximal high path before `R_j`. -/
private theorem dist_start_high_le (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {i j : ℕ} (hij : i < j) (hjk : j ≤ S.k)
    (hfirst : ∀ m, 1 ≤ m → m < j → ¬ S.IsInductive m)
    (hiE : i = 0 ∨ (S.h i).1 ∈ (S.rect i).sideE) :
    rectDelaunayDist L P u (S.h i) ≤ (1 + L) * (S.h i).1 0 ∧ 0 ≤ (S.h i).1 1 := by
  by_cases hi0 : i = 0
  · subst hi0; rw [S.h_zero, rectDelaunayDist_self, hu0]; simp
  · have hi1 : 1 ≤ i := by omega
    have hE : (S.h i).1 ∈ (S.rect i).sideE := hiE.resolve_left hi0
    have hpot := S.hasPotential_of_forall_not_inductive hL hgp hu0 hvy hi1 (by omega)
      (fun m hm1 hm2 ↦ hfirst m hm1 (by omega))
    have hy := (S.h_bounds i hi1 (by omega)).2.2
    exact ⟨S.dist_le_of_hasPotential_sideE hL hvy hi1 (by omega) hpot (Or.inl rfl) hE,
      by linarith only [hy, hvy]⟩

/-- **Lemma 8, Property 2a (`\label{lem:firstInductive}`, `main.tex:246-247`)**: `R_j` is the
first inductive rectangle, `h_j` is its inductive point, and `L = A` (`1 ≤ A`). -/
public theorem firstInductive_prop2a {A : ℝ} (hA : 1 ≤ A)
    (S : CrossingSequence A P u v) (hgp : InGeneralPosition A P)
    (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ S.k)
    (hfirst : ∀ m, 1 ≤ m → m < j → ¬ S.IsInductive m)
    (hind : S.IsInductive j) (hpt : (S.l j).1 0 < (S.h j).1 0) :
    rectDelaunayDist A P u (S.h j) + ((S.h j).1 1 - v.1 1) ≤
      (A + Real.sqrt (A ^ 2 + 1)) * (S.h j).1 0 := by
  have hApos : 0 < A := by linarith only [hA]
  obtain ⟨i, hpath⟩ := S.exists_maximalLowPath hjk
  have hl_notE : (S.l j).1 ∉ (S.rect j).sideE := fun hE ↦
    not_le.mpr hpt (by linarith only [hE.1, (S.h_on_bdry j hj1 hjk).1.2.1])
  have hij : i < j := lt_of_le_of_ne hpath.1 fun heq ↦ by
    subst heq
    rcases hpath.2.2.1 with h0 | hE
    · omega
    · exact hl_notE hE
  have ⟨hd_ui, hy_li⟩ :
      rectDelaunayDist A P u (S.l i) ≤ (1 + A) * (S.l i).1 0 ∧ (S.l i).1 1 ≤ 0 := by
    by_cases hi0 : i = 0
    · subst hi0; rw [S.l_zero, rectDelaunayDist_self, hu0]; simp
    · exact S.dist_start_low_le hApos hgp hu0 hvy hij hjk hfirst
        (Or.inr (hpath.2.2.1.resolve_left hi0))
  obtain ⟨hx_il, _, hd_il⟩ := S.maximalLowPath_bound hApos hgp hu0 hvy hpath
  have hyl_lt : (S.l j).1 1 < (S.h j).1 1 := by
    by_cases hlt : j < S.k
    · linarith only [(S.h_bounds j hj1 hlt).2.2, (S.l_bounds j hj1 hlt).2.2, hvy]
    · have hj_eq : j = S.k := by omega
      subst hj_eq
      have hk1 : 1 ≤ S.k - 1 := by have := S.hk; omega
      rw [S.h_last, S.l_last]; linarith only [(S.l_bounds (S.k - 1) hk1 (by omega)).2.2, hvy]
  have hxlj_pos : 0 ≤ (S.l j).1 0 := by
    by_cases hlt : j < S.k
    · exact (S.l_bounds j hj1 hlt).1.le
    · have hj_eq : j = S.k := by omega
      subst hj_eq; rw [S.l_last]
      exact (S.l_bounds (S.k - 1) (by have := S.hk; omega) (by omega)).1.le
  have hg_slope : (S.h j).1 1 - (S.l j).1 1 ≤ A * ((S.h j).1 0 - (S.l j).1 0) := by
    have hg : IsGentle A (S.l j).1 (S.h j).1 := hind
    simp only [isGentle_iff, dx_eq_abs_sub, dy_eq_abs_sub, abs_of_neg (sub_neg.mpr hpt),
      abs_of_neg (sub_neg.mpr hyl_lt)] at hg
    linarith only [hg]
  have hd_edge : dist (S.l j).1 (S.h j).1 ≤
      Real.sqrt (A ^ 2 + 1) * ((S.h j).1 0 - (S.l j).1 0) := by
    have h1 := dist_le_sqrt_one_add_sq_mul_dx hind
    have hsq : Real.sqrt (1 + A ^ 2) = Real.sqrt (A ^ 2 + 1) := by ring_nf
    rw [hsq] at h1
    simp only [dx_eq_abs_sub, abs_of_neg (sub_neg.mpr hpt)] at h1
    linarith only [h1]
  have ⟨_, hrl_i⟩ := S.reachable_h_and_l i (by omega)
  have ⟨_, hrl_j⟩ := S.reachable_h_and_l j hjk
  have hadj := (S.adj_h_l hj1 hjk hvy).symm
  have htri1 := rectDelaunayDist_triangle hrl_i (hrl_i.symm.trans hrl_j)
  have htri2 := rectDelaunayDist_triangle hrl_j hadj.reachable
  have hedge := rectDelaunayDist_le_dist_of_adj hadj
  have hsqrt_ge : 1 ≤ Real.sqrt (A ^ 2 + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith only [hA]
  nlinarith only [htri1, htri2, hedge, hd_ui, hd_il, hd_edge, hg_slope, hx_il, hy_li,
    hxlj_pos, hsqrt_ge, hApos, hvy]

/-- **Lemma 8, Property 2b (`\label{lem:firstInductive}`, `main.tex:248-249`)**: `R_j` is the
first inductive rectangle, `h_j` is its inductive point, and `L = 1 / A` (`1 ≤ A`). -/
public theorem firstInductive_prop2b {A : ℝ} (hA : 1 ≤ A)
    (S : CrossingSequence (1 / A) P u v) (hgp : InGeneralPosition (1 / A) P)
    (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ S.k)
    (hfirst : ∀ m, 1 ≤ m → m < j → ¬ S.IsInductive m)
    (hind : S.IsInductive j) (hpt : (S.l j).1 0 < (S.h j).1 0) :
    rectDelaunayDist (1 / A) P u (S.h j) + A * ((S.h j).1 1 - v.1 1) ≤
      (1 + Real.sqrt (1 / A ^ 2 + 1)) * (S.h j).1 0 := by
  have hApos : 0 < A := by linarith only [hA]
  have hLpos : 0 < 1 / A := one_div_pos.mpr hApos
  obtain ⟨i, hpath⟩ := S.exists_maximalLowPath hjk
  have hl_notE : (S.l j).1 ∉ (S.rect j).sideE := fun hE ↦
    not_le.mpr hpt (by linarith only [hE.1, (S.h_on_bdry j hj1 hjk).1.2.1])
  have hij : i < j := lt_of_le_of_ne hpath.1 fun heq ↦ by
    subst heq
    rcases hpath.2.2.1 with h0 | hE
    · omega
    · exact hl_notE hE
  have ⟨hd_ui, hy_li⟩ :
      rectDelaunayDist (1 / A) P u (S.l i) ≤ (1 + 1 / A) * (S.l i).1 0 ∧ (S.l i).1 1 ≤ 0 := by
    by_cases hi0 : i = 0
    · subst hi0; rw [S.l_zero, rectDelaunayDist_self, hu0]; simp
    · exact S.dist_start_low_le hLpos hgp hu0 hvy hij hjk hfirst
        (Or.inr (hpath.2.2.1.resolve_left hi0))
  obtain ⟨hx_il, hy_il, hd_il⟩ := S.maximalLowPath_bound hLpos hgp hu0 hvy hpath
  have hyl_lt : (S.l j).1 1 < (S.h j).1 1 := by
    by_cases hlt : j < S.k
    · linarith only [(S.h_bounds j hj1 hlt).2.2, (S.l_bounds j hj1 hlt).2.2, hvy]
    · have hj_eq : j = S.k := by omega
      subst hj_eq
      rw [S.h_last, S.l_last]
      linarith only [(S.l_bounds (S.k - 1) (by have := S.hk; omega) (by omega)).2.2, hvy]
  have hxli_nonneg : 0 ≤ (S.l i).1 0 := by
    by_cases hi0 : i = 0
    · subst hi0; rw [S.l_zero, hu0]; simp
    · exact (S.l_bounds i (by omega) (by omega)).1.le
  have hxlj_nonneg : 0 ≤ (S.l j).1 0 := hxli_nonneg.trans hx_il
  have hg_slope : A * ((S.h j).1 1 - (S.l j).1 1) ≤ (S.h j).1 0 - (S.l j).1 0 := by
    have hg : IsGentle (1 / A) (S.l j).1 (S.h j).1 := hind
    simp only [isGentle_iff, dx_eq_abs_sub, dy_eq_abs_sub, abs_of_neg (sub_neg.mpr hpt),
      abs_of_neg (sub_neg.mpr hyl_lt)] at hg
    have hmul := mul_le_mul_of_nonneg_left hg hApos.le
    have hcancel : A * (1 / A * -((S.l j).1 0 - (S.h j).1 0)) = (S.h j).1 0 - (S.l j).1 0 := by
      rw [← mul_assoc, mul_one_div_cancel hApos.ne', one_mul]; ring
    linarith only [hmul, hcancel]
  have hd_edge : dist (S.l j).1 (S.h j).1 ≤
      Real.sqrt (1 / A ^ 2 + 1) * ((S.h j).1 0 - (S.l j).1 0) := by
    have h1 := dist_le_sqrt_one_add_sq_mul_dx hind
    have hsq : Real.sqrt (1 + (1 / A) ^ 2) = Real.sqrt (1 / A ^ 2 + 1) := by
      congr 1; rw [one_div, inv_pow, one_div]; ring
    rw [hsq] at h1
    simp only [dx_eq_abs_sub, abs_of_neg (sub_neg.mpr hpt)] at h1
    linarith only [h1]
  have ⟨_, hrl_i⟩ := S.reachable_h_and_l i (by omega)
  have ⟨_, hrl_j⟩ := S.reachable_h_and_l j hjk
  have hadj := (S.adj_h_l hj1 hjk hvy).symm
  have htri1 := rectDelaunayDist_triangle hrl_i (hrl_i.symm.trans hrl_j)
  have htri2 := rectDelaunayDist_triangle hrl_j hadj.reachable
  have hedge := rectDelaunayDist_le_dist_of_adj hadj
  have hsqrt_ge : 1 ≤ Real.sqrt (1 / A ^ 2 + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : 0 ≤ 1 / A ^ 2 := by positivity
    linarith only [this]
  have hinv_le : 1 / A ≤ 1 := div_le_one_of_le₀ hA hApos.le
  nlinarith only [htri1, htri2, hedge, hd_ui, hd_il, hd_edge, hg_slope, hx_il, hy_il,
    hy_li, hxli_nonneg, hxlj_nonneg, hsqrt_ge, hinv_le, hA, hApos, hvy]

/-- **Lemma 8, Property 2c (`\label{lem:firstInductive}`, `main.tex:250-251`)**: `R_j` is the
first inductive rectangle, `l_j` is its inductive point, and `L = A` (`1 ≤ A`). -/
public theorem firstInductive_prop2c {A : ℝ} (hA : 1 ≤ A)
    (S : CrossingSequence A P u v) (hgp : InGeneralPosition A P)
    (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ S.k)
    (hfirst : ∀ m, 1 ≤ m → m < j → ¬ S.IsInductive m)
    (hind : S.IsInductive j) (hpt : (S.h j).1 0 < (S.l j).1 0) :
    rectDelaunayDist A P u (S.l j) - (S.l j).1 1 ≤
      (A + Real.sqrt (A ^ 2 + 1)) * (S.l j).1 0 := by
  have hApos : 0 < A := by linarith only [hA]
  obtain ⟨i, hpath⟩ := S.exists_maximalHighPath hjk
  have hh_notE : (S.h j).1 ∉ (S.rect j).sideE := fun hE ↦
    not_le.mpr hpt (by linarith only [hE.1, (S.l_on_bdry j hj1 hjk).1.2.1])
  have hij : i < j := lt_of_le_of_ne hpath.1 fun heq ↦ by
    subst heq
    rcases hpath.2.2.1 with h0 | hE
    · omega
    · exact hh_notE hE
  have ⟨hd_ui, hy_hi⟩ := S.dist_start_high_le hApos hgp hu0 hvy hij hjk hfirst hpath.2.2.1
  obtain ⟨hx_ih, _, hd_ih⟩ := S.maximalHighPath_bound hApos hgp hu0 hvy hpath
  have hyl_lt : (S.l j).1 1 < (S.h j).1 1 := by
    by_cases hlt : j < S.k
    · linarith only [(S.h_bounds j hj1 hlt).2.2, (S.l_bounds j hj1 hlt).2.2, hvy]
    · have hj_eq : j = S.k := by omega
      subst hj_eq
      rw [S.h_last, S.l_last]
      linarith only [(S.l_bounds (S.k - 1) (by have := S.hk; omega) (by omega)).2.2, hvy]
  have hxhi_nonneg : 0 ≤ (S.h i).1 0 := by
    by_cases hi0 : i = 0
    · subst hi0; rw [S.h_zero, hu0]; simp
    · exact (S.h_bounds i (by omega) (by omega)).1.le
  have hxhj_nonneg : 0 ≤ (S.h j).1 0 := hxhi_nonneg.trans hx_ih
  have hg_slope : (S.h j).1 1 - (S.l j).1 1 ≤ A * ((S.l j).1 0 - (S.h j).1 0) := by
    have hg : IsGentle A (S.l j).1 (S.h j).1 := hind
    simp only [isGentle_iff, dx_eq_abs_sub, dy_eq_abs_sub, abs_of_pos (sub_pos.mpr hpt),
      abs_of_neg (sub_neg.mpr hyl_lt)] at hg
    linarith only [hg]
  have hd_edge : dist (S.h j).1 (S.l j).1 ≤
      Real.sqrt (A ^ 2 + 1) * ((S.l j).1 0 - (S.h j).1 0) := by
    have h1 := dist_le_sqrt_one_add_sq_mul_dx ((isGentle_comm A _ _).mp hind)
    have hsq : Real.sqrt (1 + A ^ 2) = Real.sqrt (A ^ 2 + 1) := by ring_nf
    rw [hsq] at h1
    simp only [dx_eq_abs_sub, abs_of_neg (sub_neg.mpr hpt)] at h1
    linarith only [h1]
  have ⟨hrh_i, _⟩ := S.reachable_h_and_l i (by omega)
  have ⟨hrh_j, _⟩ := S.reachable_h_and_l j hjk
  have hadj := S.adj_h_l hj1 hjk hvy
  have htri1 := rectDelaunayDist_triangle hrh_i (hrh_i.symm.trans hrh_j)
  have htri2 := rectDelaunayDist_triangle hrh_j hadj.reachable
  have hedge := rectDelaunayDist_le_dist_of_adj hadj
  have hsqrt_ge : 1 ≤ Real.sqrt (A ^ 2 + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith only [hA]
  nlinarith only [htri1, htri2, hedge, hd_ui, hd_ih, hd_edge, hg_slope, hx_ih, hy_hi,
    hxhj_nonneg, hsqrt_ge, hApos]

/-- **Lemma 8, Property 2d (`\label{lem:firstInductive}`, `main.tex:252-253`)**: `R_j` is the
first inductive rectangle, `l_j` is its inductive point, and `L = 1 / A` (`1 ≤ A`). -/
public theorem firstInductive_prop2d {A : ℝ} (hA : 1 ≤ A)
    (S : CrossingSequence (1 / A) P u v) (hgp : InGeneralPosition (1 / A) P)
    (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ S.k)
    (hfirst : ∀ m, 1 ≤ m → m < j → ¬ S.IsInductive m)
    (hind : S.IsInductive j) (hpt : (S.h j).1 0 < (S.l j).1 0) :
    rectDelaunayDist (1 / A) P u (S.l j) - A * (S.l j).1 1 ≤
      (1 + Real.sqrt (1 / A ^ 2 + 1)) * (S.l j).1 0 := by
  have hApos : 0 < A := by linarith only [hA]
  have hLpos : 0 < 1 / A := one_div_pos.mpr hApos
  obtain ⟨i, hpath⟩ := S.exists_maximalHighPath hjk
  have hh_notE : (S.h j).1 ∉ (S.rect j).sideE := fun hE ↦
    not_le.mpr hpt (by linarith only [hE.1, (S.l_on_bdry j hj1 hjk).1.2.1])
  have hij : i < j := lt_of_le_of_ne hpath.1 fun heq ↦ by
    subst heq
    rcases hpath.2.2.1 with h0 | hE
    · omega
    · exact hh_notE hE
  have ⟨hd_ui, hy_hi⟩ := S.dist_start_high_le hLpos hgp hu0 hvy hij hjk hfirst hpath.2.2.1
  obtain ⟨hx_ih, hy_ih, hd_ih⟩ := S.maximalHighPath_bound hLpos hgp hu0 hvy hpath
  have hyl_lt : (S.l j).1 1 < (S.h j).1 1 := by
    by_cases hlt : j < S.k
    · linarith only [(S.h_bounds j hj1 hlt).2.2, (S.l_bounds j hj1 hlt).2.2, hvy]
    · have hj_eq : j = S.k := by omega
      subst hj_eq; rw [S.h_last, S.l_last]
      linarith only [(S.l_bounds (S.k - 1) (by have := S.hk; omega) (by omega)).2.2, hvy]
  have hxhi_nonneg : 0 ≤ (S.h i).1 0 := by
    by_cases hi0 : i = 0
    · subst hi0; rw [S.h_zero, hu0]; simp
    · exact (S.h_bounds i (by omega) (by omega)).1.le
  have hxhj_nonneg : 0 ≤ (S.h j).1 0 := hxhi_nonneg.trans hx_ih
  have hg_slope : A * ((S.h j).1 1 - (S.l j).1 1) ≤ (S.l j).1 0 - (S.h j).1 0 := by
    have hg : IsGentle (1 / A) (S.l j).1 (S.h j).1 := hind
    simp only [isGentle_iff, dx_eq_abs_sub, dy_eq_abs_sub, abs_of_pos (sub_pos.mpr hpt),
      abs_of_neg (sub_neg.mpr hyl_lt)] at hg
    have hmul := mul_le_mul_of_nonneg_left hg hApos.le
    have hcancel : A * (1 / A * ((S.l j).1 0 - (S.h j).1 0)) = (S.l j).1 0 - (S.h j).1 0 := by
      rw [← mul_assoc, mul_one_div_cancel hApos.ne', one_mul]
    linarith only [hmul, hcancel]
  have hd_edge : dist (S.h j).1 (S.l j).1 ≤
      Real.sqrt (1 / A ^ 2 + 1) * ((S.l j).1 0 - (S.h j).1 0) := by
    have h1 := dist_le_sqrt_one_add_sq_mul_dx ((isGentle_comm (1 / A) _ _).mp hind)
    have hsq : Real.sqrt (1 + (1 / A) ^ 2) = Real.sqrt (1 / A ^ 2 + 1) := by
      congr 1; rw [one_div, inv_pow, one_div]; ring
    rw [hsq] at h1
    simp only [dx_eq_abs_sub, abs_of_neg (sub_neg.mpr hpt)] at h1
    linarith only [h1]
  have ⟨hrh_i, _⟩ := S.reachable_h_and_l i (by omega)
  have ⟨hrh_j, _⟩ := S.reachable_h_and_l j hjk
  have hadj := S.adj_h_l hj1 hjk hvy
  have htri1 := rectDelaunayDist_triangle hrh_i (hrh_i.symm.trans hrh_j)
  have htri2 := rectDelaunayDist_triangle hrh_j hadj.reachable
  have hedge := rectDelaunayDist_le_dist_of_adj hadj
  have hsqrt_ge : 1 ≤ Real.sqrt (1 / A ^ 2 + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : 0 ≤ 1 / A ^ 2 := by positivity
    linarith only [this]
  have hinv_le : 1 / A ≤ 1 := div_le_one_of_le₀ hA hApos.le
  nlinarith only [htri1, htri2, hedge, hd_ui, hd_ih, hd_edge, hg_slope, hx_ih, hy_ih,
    hy_hi, hxhi_nonneg, hxhj_nonneg, hsqrt_ge, hinv_le, hA, hApos]

/-! ### Lemma 9 (`\label{lem:NEDown}`, `main.tex:380-392`, Sharp Repaired Form) -/

/-- Terminal-aware low sequence vertex (`lowVert S m = S.l m` for `m < S.k`, `v` for `m = S.k`).
Required for Lemma 9 bullet 2 (`main.tex:385`); see `README.md` `## Formalization Notes`. -/
@[expose] public def lowVert (S : CrossingSequence L P u v) (m : ℕ) : P :=
  if m = S.k then v else S.l m

@[simp] theorem lowVert_last (S : CrossingSequence L P u v) : S.lowVert S.k = v := by
  simp [lowVert]

theorem lowVert_of_ne (S : CrossingSequence L P u v) {m : ℕ} (hm : m ≠ S.k) :
    S.lowVert m = S.l m := by
  simp [lowVert, hm]

/-- If `0 < L * (x - x_{h_m}) < y_{h_m} - y` and `h_{m+1} ≠ h_m`, then `(h_m, h_{m+1})` is an
NE edge in `R_{m+1}` (`main.tex:391`). -/
private theorem step_isNEEdge_of_cond (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < S.k)
    (hcond : L * (v.1 0 - (S.h m).1 0) < (S.h m).1 1 - v.1 1)
    (hne : S.h (m + 1) ≠ S.h m) :
    IsNEEdge (S.rect (m + 1)) (S.h m).1 (S.h (m + 1)).1 := by
  let R := S.rect (m + 1)
  let hm_pt := S.h m
  let lm_pt := S.l m
  let w := S.h (m + 1)
  have hhB : hm_pt.1 ∈ R.boundarySet := S.prev_h_on_bdry (m + 1) (by omega) hmk
  have hlB : lm_pt.1 ∈ R.boundarySet := S.prev_l_on_bdry (m + 1) (by omega) hmk
  have hwB : w.1 ∈ R.boundarySet := S.h_on_bdry (m + 1) (by omega) hmk
  have hhBnd := S.h_bounds m hm1 hmk
  have hlBnd := S.l_bounds m hm1 hmk
  have hyl : lm_pt.1 1 < hm_pt.1 1 := by linarith only [hhBnd.2.2, hlBnd.2.2, hvy]
  have hw_y_ge : v.1 1 ≤ w.1 1 := by
    by_cases hlt : m + 1 < S.k
    · exact (S.h_bounds (m + 1) (by omega) hlt).2.2.le
    · have : m + 1 = S.k := by omega
      simp only [w, this, S.h_last, le_rfl]
  have hw_y_gt : lm_pt.1 1 < w.1 1 := by linarith only [hw_y_ge, hlBnd.2.2, hvy]
  have hw_ne_l : w ≠ lm_pt := fun eq ↦ by rw [eq] at hw_y_gt; exact lt_irrefl _ hw_y_gt
  have hcr : cross2D (hm_pt.1 - lm_pt.1) (w.1 - lm_pt.1) < 0 := by
    rcases S.step_right m hm1 hmk with ⟨_, _, hc⟩ | ⟨heq, _, _⟩
    · exact hc
    · exact absurd heq hne
  have hxE_le := (S.rect_x_bounds (by omega) hmk hu0 hvy).2
  -- Show hm_pt ∈ R.sideN.
  have hhN : hm_pt.1 ∈ R.sideN := by
    rcases (R.mem_boundarySet_iff hL hm_pt.1).mp hhB with hW | hE | hS | hN
    · exfalso
      have hwidth : R.width ≤ v.1 0 - hm_pt.1 0 := by
        have : R.xE = R.xW + R.width := rfl; linarith only [this, hW.1, hxE_le]
      have hht : hm_pt.1 1 - lm_pt.1 1 ≤ L * R.width := by
        have : hm_pt.1 1 ≤ R.yS + L * R.width := hhB.1.2.2.2; linarith only [this, hlB.1.2.2.1]
      nlinarith only [hL, hwidth, hht, hcond, hlBnd.2.2, hvy]
    · exfalso
      simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
      have hx_w : w.1 0 < hm_pt.1 0 :=
        lt_of_le_of_ne (by linarith only [hE.1, hwB.1.2.1])
          (hgp.distinct_x w.2 hm_pt.2 (Subtype.coe_ne_coe.mpr hne))
      have hx_l : lm_pt.1 0 < hm_pt.1 0 :=
        lt_of_le_of_ne (by linarith only [hE.1, hlB.1.2.1])
          (hgp.distinct_x lm_pt.2 hm_pt.2 (Subtype.coe_ne_coe.mpr (S.h_ne_l hm1 hmk.le hvy).symm))
      rcases (R.mem_boundarySet_iff hL w.1).mp hwB with wW | wE | wS | wN
      · have hx_wl : w.1 0 < lm_pt.1 0 :=
          lt_of_le_of_ne (by linarith only [wW.1, hlB.1.1])
            (hgp.distinct_x w.2 lm_pt.2 (Subtype.coe_ne_coe.mpr hw_ne_l))
        nlinarith only [hcr, hx_l, hx_wl, hyl, hw_y_gt]
      · exact absurd (wE.1.trans hE.1.symm)
          (hgp.distinct_x w.2 hm_pt.2 (Subtype.coe_ne_coe.mpr hne))
      · linarith only [wS.2.2, hlB.1.2.2.1, hw_y_gt]
      · have hy_w : hm_pt.1 1 < w.1 1 :=
          lt_of_le_of_ne (by linarith only [wN.2.2, hhB.1.2.2.2])
            (hgp.distinct_y hm_pt.2 w.2 (Subtype.coe_ne_coe.mpr hne.symm))
        nlinarith only [hcr, hx_w, hx_l, hyl, hy_w]
    · exfalso; linarith only [hS.2.2, hlB.1.2.2.1, hyl]
    · exact hN
  -- Now show w ∈ R.sideE.
  refine ⟨hhN, ?_⟩
  rcases (R.mem_boundarySet_iff hL w.1).mp hwB with wW | wE | wS | wN
  · exfalso
    simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
    have hx_wh : w.1 0 < hm_pt.1 0 :=
      lt_of_le_of_ne (by linarith only [wW.1, hhB.1.1])
        (hgp.distinct_x w.2 hm_pt.2 (Subtype.coe_ne_coe.mpr hne))
    have hx_wl : w.1 0 < lm_pt.1 0 :=
      lt_of_le_of_ne (by linarith only [wW.1, hlB.1.1])
        (hgp.distinct_x w.2 lm_pt.2 (Subtype.coe_ne_coe.mpr hw_ne_l))
    have hy_wh : w.1 1 < hm_pt.1 1 :=
      lt_of_le_of_ne (by linarith only [hhN.2.2, wW.2.2])
        (hgp.distinct_y w.2 hm_pt.2 (Subtype.coe_ne_coe.mpr hne))
    rcases lt_or_gt_of_ne (hgp.distinct_x lm_pt.2 hm_pt.2
        (Subtype.coe_ne_coe.mpr (S.h_ne_l hm1 hmk.le hvy).symm)) with hxl | hxl
    · nlinarith only [hcr, hxl, hyl, hx_wl, hw_y_gt]
    · nlinarith only [hcr, hxl, hyl, hx_wh, hw_y_gt, hy_wh]
  · exact wE
  · exfalso; linarith only [wS.2.2, hlB.1.2.2.1, hw_y_gt]
  · exact absurd (wN.2.2.trans hhN.2.2.symm)
      (hgp.distinct_y w.2 hm_pt.2 (Subtype.coe_ne_coe.mpr hne))

/-- If `0 < L * (x - x_{l_m}) < y - y_{l_m}` and `lowVert S (m+1) ≠ l_m`, then
`(l_m, lowVert S (m+1))` is an SE edge in `R_{m+1}` (`main.tex:385`). -/
private theorem step_isSEEdge_of_cond (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < S.k)
    (hcond : L * (v.1 0 - (S.l m).1 0) < v.1 1 - (S.l m).1 1)
    (hne : S.lowVert (m + 1) ≠ S.l m) :
    IsSEEdge (S.rect (m + 1)) (S.l m).1 (S.lowVert (m + 1)).1 := by
  let R := S.rect (m + 1)
  let hm_pt := S.h m
  let lm_pt := S.l m
  let w := S.lowVert (m + 1)
  have hhB : hm_pt.1 ∈ R.boundarySet := S.prev_h_on_bdry (m + 1) (by omega) hmk
  have hlB : lm_pt.1 ∈ R.boundarySet := S.prev_l_on_bdry (m + 1) (by omega) hmk
  have hhBnd := S.h_bounds m hm1 hmk
  have hlBnd := S.l_bounds m hm1 hmk
  have hyl : lm_pt.1 1 < hm_pt.1 1 := by linarith only [hhBnd.2.2, hlBnd.2.2, hvy]
  have hwB : w.1 ∈ R.boundarySet := by
    simp only [w, lowVert]
    split_ifs with hk
    · have := S.h_on_bdry S.k (by omega) le_rfl
      rw [S.h_last] at this
      simpa [R, hk] using this
    · exact S.l_on_bdry (m + 1) (by omega) hmk
  have hw_y_le : w.1 1 ≤ v.1 1 := by
    simp only [w, lowVert]
    split_ifs with hk
    · exact le_rfl
    · exact (S.l_bounds (m + 1) (by omega) (by omega)).2.2.le.trans hvy.le
  have hw_y_lt : w.1 1 < hm_pt.1 1 := by linarith only [hw_y_le, hhBnd.2.2]
  have hw_ne_h : w ≠ hm_pt := fun eq ↦ by rw [eq] at hw_y_lt; exact lt_irrefl _ hw_y_lt
  have hcr : cross2D (hm_pt.1 - lm_pt.1) (w.1 - lm_pt.1) < 0 := by
    simp only [w, lowVert]
    split_ifs with hk
    · have hstep := S.step_right m hm1 hmk
      rw [hk, S.h_last] at hstep
      rcases hstep with ⟨_, _, hc⟩ | ⟨_, hne_l, _⟩
      · exact hc
      · exfalso
        have : S.l S.k = S.l m := by rw [S.l_last]; congr 1; omega
        exact hne_l this
    · rcases S.step_right m hm1 hmk with ⟨_, heq, _⟩ | ⟨_, _, hc⟩
      · exfalso; exact hne (by simp [lowVert, hk, heq])
      · exact hc
  have hxE_le := (S.rect_x_bounds (by omega) hmk hu0 hvy).2
  -- Show lm_pt ∈ R.sideS.
  have hlS : lm_pt.1 ∈ R.sideS := by
    rcases (R.mem_boundarySet_iff hL lm_pt.1).mp hlB with lW | lE | lS | lN
    · exfalso
      have hwidth : R.width ≤ v.1 0 - lm_pt.1 0 := by
        have : R.xE = R.xW + R.width := rfl; linarith only [this, lW.1, hxE_le]
      have hht : hm_pt.1 1 - lm_pt.1 1 ≤ L * R.width := by
        have : hm_pt.1 1 ≤ R.yS + L * R.width := hhB.1.2.2.2; linarith only [this, hlB.1.2.2.1]
      nlinarith only [hL, hwidth, hht, hcond, hhBnd.2.2]
    · exfalso
      simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
      have hx_w : w.1 0 < lm_pt.1 0 :=
        lt_of_le_of_ne (by linarith only [lE.1, hwB.1.2.1])
          (hgp.distinct_x w.2 lm_pt.2 (Subtype.coe_ne_coe.mpr hne))
      have hx_h : hm_pt.1 0 < lm_pt.1 0 :=
        lt_of_le_of_ne (by linarith only [lE.1, hhB.1.2.1])
          (hgp.distinct_x hm_pt.2 lm_pt.2 (Subtype.coe_ne_coe.mpr (S.h_ne_l hm1 hmk.le hvy)))
      rcases (R.mem_boundarySet_iff hL w.1).mp hwB with wW | wE | wS | wN
      · have hx_wh : w.1 0 < hm_pt.1 0 :=
          lt_of_le_of_ne (by linarith only [wW.1, hhB.1.1])
            (hgp.distinct_x w.2 hm_pt.2 (Subtype.coe_ne_coe.mpr hw_ne_h))
        nlinarith only [hcr, hx_h, hx_wh, hyl, hw_y_lt]
      · exact absurd (wE.1.trans lE.1.symm)
          (hgp.distinct_x w.2 lm_pt.2 (Subtype.coe_ne_coe.mpr hne))
      · have hy_w : w.1 1 < lm_pt.1 1 :=
          lt_of_le_of_ne (by linarith only [wS.2.2, hlB.1.2.2.1])
            (hgp.distinct_y w.2 lm_pt.2 (Subtype.coe_ne_coe.mpr hne))
        nlinarith only [hcr, hx_w, hx_h, hyl, hy_w]
      · linarith only [wN.2.2, hhB.1.2.2.2, hw_y_lt]
    · exact lS
    · exfalso; linarith only [lN.2.2, hhB.1.2.2.2, hyl]
  -- Show w ∈ R.sideE.
  refine ⟨hlS, ?_⟩
  rcases (R.mem_boundarySet_iff hL w.1).mp hwB with wW | wE | wS | wN
  · exfalso
    simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
    have hx_wl : w.1 0 < lm_pt.1 0 :=
      lt_of_le_of_ne (by linarith only [wW.1, hlB.1.1])
        (hgp.distinct_x w.2 lm_pt.2 (Subtype.coe_ne_coe.mpr hne))
    have hx_wh : w.1 0 < hm_pt.1 0 :=
      lt_of_le_of_ne (by linarith only [wW.1, hhB.1.1])
        (hgp.distinct_x w.2 hm_pt.2 (Subtype.coe_ne_coe.mpr hw_ne_h))
    have hy_wl : lm_pt.1 1 < w.1 1 :=
      lt_of_le_of_ne (by linarith only [hlS.2.2, wW.2.1])
        (hgp.distinct_y lm_pt.2 w.2 (Subtype.coe_ne_coe.mpr hne.symm))
    rcases lt_or_gt_of_ne (hgp.distinct_x lm_pt.2 hm_pt.2
        (Subtype.coe_ne_coe.mpr (S.h_ne_l hm1 hmk.le hvy).symm)) with hxl | hxl
    · nlinarith only [hcr, hxl, hyl, hx_wl, hy_wl]
    · nlinarith only [hcr, hxl, hyl, hx_wh, hw_y_lt]
  · exact wE
  · exact absurd (wS.2.2.trans hlS.2.2.symm)
      (hgp.distinct_y w.2 lm_pt.2 (Subtype.coe_ne_coe.mpr hne))
  · exfalso; linarith only [wN.2.2, hhB.1.2.2.2, hw_y_lt]

/-- **Lemma 9, bullet 1 (`\label{lem:NEDown}`, `main.tex:380-384`, sharp repaired form)**:
if `0 < L * (x - x_{h_i}) < y_{h_i} - y`, then there exists a smallest index `j > i` (`j ≤ k`)
satisfying `0 ≤ y_{h_j} - y ≤ L * (x - x_{h_j})`, every non-degenerate step `(h_m, h_{m+1})`
(`i ≤ m < j`) is an NE edge in `R_{m+1}`, `x_{h_i} ≤ x_{h_j}`, `y_{h_j} ≤ y_{h_i}`, and
`d_t(h_i, h_j) ≤ (x_{h_j} - x_{h_i}) + (y_{h_i} - y_{h_j})`. -/
public theorem neDown_high (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i < S.k)
    (hcond : L * (v.1 0 - (S.h i).1 0) < (S.h i).1 1 - v.1 1) :
    ∃ j : ℕ, i < j ∧ j ≤ S.k ∧
      0 ≤ (S.h j).1 1 - v.1 1 ∧
      (S.h j).1 1 - v.1 1 ≤ L * (v.1 0 - (S.h j).1 0) ∧
      (∀ m, i < m → m < j → L * (v.1 0 - (S.h m).1 0) < (S.h m).1 1 - v.1 1) ∧
      (∀ m, i ≤ m → m < j → S.h (m + 1) ≠ S.h m →
        IsNEEdge (S.rect (m + 1)) (S.h m).1 (S.h (m + 1)).1) ∧
      (S.h i).1 0 ≤ (S.h j).1 0 ∧ (S.h j).1 1 ≤ (S.h i).1 1 ∧
      rectDelaunayDist L P (S.h i) (S.h j) ≤
        ((S.h j).1 0 - (S.h i).1 0) + ((S.h i).1 1 - (S.h j).1 1) := by
  classical
  let Pj : ℕ → Prop := fun j ↦ i < j ∧ j ≤ S.k ∧ (S.h j).1 1 - v.1 1 ≤ L * (v.1 0 - (S.h j).1 0)
  have hex : ∃ j, Pj j := ⟨S.k, hik, le_rfl, by simp [S.h_last]⟩
  let j := Nat.find hex
  have hj : Pj j := Nat.find_spec hex
  have hmin : ∀ m, i < m → m < j → L * (v.1 0 - (S.h m).1 0) < (S.h m).1 1 - v.1 1 := by
    intro m hm1 hm2
    by_contra hle; push Not at hle
    exact Nat.find_min hex hm2 ⟨hm1, by omega, hle⟩
  have hcond_all : ∀ m, i ≤ m → m < j → L * (v.1 0 - (S.h m).1 0) < (S.h m).1 1 - v.1 1 := by
    intro m hm1 hm2
    by_cases heq : m = i
    · rwa [heq]
    · exact hmin m (by omega) hm2
  have hNE : ∀ m, i ≤ m → m < j → S.h (m + 1) ≠ S.h m →
      IsNEEdge (S.rect (m + 1)) (S.h m).1 (S.h (m + 1)).1 :=
    fun m hm1 hm2 hne ↦ S.step_isNEEdge_of_cond hL hgp hu0 hvy (by omega) (by omega)
      (hcond_all m hm1 hm2) hne
  have hy_nonneg : 0 ≤ (S.h j).1 1 - v.1 1 := by
    by_cases hlt : j < S.k
    · linarith only [(S.h_bounds j (by omega) hlt).2.2]
    · have : j = S.k := by omega
      simp [this, S.h_last]
  -- Telescope distance & coordinates from i to r for all i ≤ r ≤ j.
  have htele : ∀ r, i ≤ r → r ≤ j →
      (S.h i).1 0 ≤ (S.h r).1 0 ∧ (S.h r).1 1 ≤ (S.h i).1 1 ∧
      rectDelaunayDist L P (S.h i) (S.h r) ≤
        ((S.h r).1 0 - (S.h i).1 0) + ((S.h i).1 1 - (S.h r).1 1) := by
    intro r hir hrj
    induction r with
    | zero => omega
    | succ m ih =>
      by_cases him : i = m + 1
      · subst him; simp
      · have ihm := ih (by omega) (by omega)
        by_cases hstep : S.h (m + 1) = S.h m
        · rw [hstep]; exact ihm
        · have hne := hNE m (by omega) (by omega) hstep
          have hx_le : (S.h m).1 0 ≤ (S.h (m + 1)).1 0 := by rw [hne.2.1]; exact hne.1.2.1
          have hy_le : (S.h (m + 1)).1 1 ≤ (S.h m).1 1 := by rw [hne.1.2.2]; exact hne.2.2.2
          have hadj : (rectDelaunayGraph L P).Adj (S.h m) (S.h (m + 1)) :=
            S.adj_prev_h (Nat.succ_pos m) (by omega) (Ne.symm hstep)
          have hd_step : rectDelaunayDist L P (S.h m) (S.h (m + 1)) ≤
              ((S.h (m + 1)).1 0 - (S.h m).1 0) + ((S.h m).1 1 - (S.h (m + 1)).1 1) := by
            have h1 := (rectDelaunayDist_le_dist_of_adj hadj).trans
              (dist_le_dx_add_dy (S.h m).1 (S.h (m + 1)).1)
            simp only [dx_eq_abs_sub, dy_eq_abs_sub, abs_of_nonpos (sub_nonpos.mpr hx_le),
              abs_of_nonneg (sub_nonneg.mpr hy_le)] at h1
            linarith only [h1]
          have hr_im : (rectDelaunayGraph L P).Reachable (S.h i) (S.h m) :=
            ((S.reachable_h_and_l i (by omega)).1.symm).trans (S.reachable_h_and_l m (by omega)).1
          have htri := rectDelaunayDist_triangle hr_im hadj.reachable
          exact ⟨by linarith only [ihm.1, hx_le], by linarith only [ihm.2.1, hy_le],
            by linarith only [ihm.2.2, hd_step, htri]⟩
  have ht := htele j hj.1.le le_rfl
  exact ⟨j, hj.1, hj.2.1, hy_nonneg, hj.2.2, hmin, hNE, ht.1, ht.2.1, ht.2.2⟩

/-- **Lemma 9, bullet 2 (`\label{lem:NEDown}`, `main.tex:380-386`, sharp repaired form)**:
if `0 < L * (x - x_{l_i}) < y - y_{l_i}`, then along `lowVert S` (ending at `v` at index `k`)
there exists a smallest index `j > i` (`j ≤ k`) satisfying
`0 ≤ y - y_{lowVert j} ≤ L * (x - x_{lowVert j})`, every non-degenerate step
`(lowVert m, lowVert (m+1))` (`i ≤ m < j`) is an SE edge in `R_{m+1}`, `x_{l_i} ≤ x_{lowVert j}`,
`y_{l_i} ≤ y_{lowVert j}`, and
`d_t(l_i, lowVert j) ≤ (x_{lowVert j} - x_{l_i}) + (y_{lowVert j} - y_{l_i})`. -/
public theorem neDown_low (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i < S.k)
    (hcond : L * (v.1 0 - (S.l i).1 0) < v.1 1 - (S.l i).1 1) :
    ∃ j : ℕ, i < j ∧ j ≤ S.k ∧
      0 ≤ v.1 1 - (S.lowVert j).1 1 ∧
      v.1 1 - (S.lowVert j).1 1 ≤ L * (v.1 0 - (S.lowVert j).1 0) ∧
      (∀ m, i < m → m < j → L * (v.1 0 - (S.l m).1 0) < v.1 1 - (S.l m).1 1) ∧
      (∀ m, i ≤ m → m < j → S.lowVert (m + 1) ≠ S.l m →
        IsSEEdge (S.rect (m + 1)) (S.l m).1 (S.lowVert (m + 1)).1) ∧
      (S.l i).1 0 ≤ (S.lowVert j).1 0 ∧ (S.l i).1 1 ≤ (S.lowVert j).1 1 ∧
      rectDelaunayDist L P (S.l i) (S.lowVert j) ≤
        ((S.lowVert j).1 0 - (S.l i).1 0) + ((S.lowVert j).1 1 - (S.l i).1 1) := by
  classical
  let Pj : ℕ → Prop := fun j ↦
    i < j ∧ j ≤ S.k ∧ v.1 1 - (S.lowVert j).1 1 ≤ L * (v.1 0 - (S.lowVert j).1 0)
  have hex : ∃ j, Pj j := ⟨S.k, hik, le_rfl, by simp [lowVert]⟩
  let j := Nat.find hex
  have hj : Pj j := Nat.find_spec hex
  have hmin : ∀ m, i < m → m < j → L * (v.1 0 - (S.l m).1 0) < v.1 1 - (S.l m).1 1 := by
    intro m hm1 hm2
    by_contra hle; push Not at hle
    have hmk : m ≠ S.k := by omega
    exact Nat.find_min hex hm2 ⟨hm1, by omega, by simpa [lowVert, hmk] using hle⟩
  have hcond_all : ∀ m, i ≤ m → m < j → L * (v.1 0 - (S.l m).1 0) < v.1 1 - (S.l m).1 1 := by
    intro m hm1 hm2
    by_cases heq : m = i
    · rwa [heq]
    · exact hmin m (by omega) hm2
  have hSE : ∀ m, i ≤ m → m < j → S.lowVert (m + 1) ≠ S.l m →
      IsSEEdge (S.rect (m + 1)) (S.l m).1 (S.lowVert (m + 1)).1 :=
    fun m hm1 hm2 hne ↦ S.step_isSEEdge_of_cond hL hgp hu0 hvy (by omega) (by omega)
      (hcond_all m hm1 hm2) hne
  have hy_nonneg : 0 ≤ v.1 1 - (S.lowVert j).1 1 := by
    by_cases hlt : j < S.k
    · have hjk : j ≠ S.k := by omega
      simp only [lowVert, hjk, ↓reduceIte]
      linarith only [(S.l_bounds j (by omega) hlt).2.2, hvy]
    · have : j = S.k := by omega
      simp [lowVert, this]
  have htele : ∀ r, i ≤ r → r ≤ j →
      (S.l i).1 0 ≤ (S.lowVert r).1 0 ∧ (S.l i).1 1 ≤ (S.lowVert r).1 1 ∧
      rectDelaunayDist L P (S.l i) (S.lowVert r) ≤
        ((S.lowVert r).1 0 - (S.l i).1 0) + ((S.lowVert r).1 1 - (S.l i).1 1) := by
    intro r hir hrj
    induction r with
    | zero => omega
    | succ m ih =>
      by_cases him : i = m + 1
      · subst him
        have hmk : m + 1 ≠ S.k := by omega
        simp [lowVert, hmk]
      · have hmk : m ≠ S.k := by omega
        have ihm := ih (by omega) (by omega)
        simp only [lowVert, hmk, ↓reduceIte] at ihm
        by_cases hstep : S.lowVert (m + 1) = S.l m
        · rw [hstep]; exact ihm
        · have hse := hSE m (by omega) (by omega) hstep
          have hx_le : (S.l m).1 0 ≤ (S.lowVert (m + 1)).1 0 := by rw [hse.2.1]; exact hse.1.2.1
          have hy_le : (S.l m).1 1 ≤ (S.lowVert (m + 1)).1 1 := by rw [hse.1.2.2]; exact hse.2.2.1
          have hadj : (rectDelaunayGraph L P).Adj (S.l m) (S.lowVert (m + 1)) := by
            by_cases hk1 : m + 1 = S.k
            · simp only [lowVert, hk1, ↓reduceIte]
              have hne_lv : S.l m ≠ v := by
                intro eq; exact hstep (by simp [lowVert, hk1, eq])
              refine rectDelaunayGraph_adj.mpr
                ⟨hne_lv, S.rect S.k, S.rect_empty S.k (by omega) le_rfl, ?_, ?_⟩
              · have := S.prev_l_on_bdry S.k (by omega) le_rfl
                have hm_eq : S.k - 1 = m := by omega
                rwa [hm_eq] at this
              · have := S.h_on_bdry S.k (by omega) le_rfl; rwa [S.h_last] at this
            · simp only [lowVert, hk1, ↓reduceIte] at hstep ⊢
              exact S.adj_prev_l (Nat.succ_pos m) (by omega) (Ne.symm hstep)
          have hd_step : rectDelaunayDist L P (S.l m) (S.lowVert (m + 1)) ≤
              ((S.lowVert (m + 1)).1 0 - (S.l m).1 0) +
                ((S.lowVert (m + 1)).1 1 - (S.l m).1 1) := by
            have h1 := (rectDelaunayDist_le_dist_of_adj hadj).trans
              (dist_le_dx_add_dy (S.l m).1 (S.lowVert (m + 1)).1)
            simp only [dx_eq_abs_sub, dy_eq_abs_sub, abs_of_nonpos (sub_nonpos.mpr hx_le),
              abs_of_nonpos (sub_nonpos.mpr hy_le)] at h1
            linarith only [h1]
          have hr_im : (rectDelaunayGraph L P).Reachable (S.l i) (S.l m) :=
            ((S.reachable_h_and_l i (by omega)).2.symm).trans (S.reachable_h_and_l m (by omega)).2
          have htri := rectDelaunayDist_triangle hr_im hadj.reachable
          exact ⟨by linarith only [ihm.1, hx_le], by linarith only [ihm.2.1, hy_le],
            by linarith only [ihm.2.2, hd_step, htri]⟩
  have ht := htele j hj.1.le le_rfl
  exact ⟨j, hj.1, hj.2.1, hy_nonneg, hj.2.2, hmin, hSE, ht.1, ht.2.1, ht.2.2⟩

end CrossingSequence

end Papers.arxiv_2211_11987
