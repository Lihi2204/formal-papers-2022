module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrè van Renssen, Yuan Sha, Yucheng Sun,
   Sampson Wong, "The Tight Spanning Ratio of the Rectangle Delaunay Triangulation",
   arXiv:2211.11987v1, https://arxiv.org/abs/2211.11987. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11987.MainTheorem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Witnesses and Counterexamples for Lemma 5

This module provides:

1. **Intended-domain joint non-vacuity witnesses** showing that the standing hypotheses of the
   paper's definitions, crossing-sequence sweep, Theorem 1 (`upperBound1`), and the tight
   spanning ratio bound (`spanningRatio_rectDelaunayGraph_le`) are jointly inhabited on
   non-degenerate 4-point planar configurations, for both square (`A = 1`,
   `witnessSquare_nonvacuous`) and non-square (`A = 2`, `witnessRect2_nonvacuous`) reference
   rectangles.
2. **Public counterexample theorems** on standard Lean axioms documenting two literal
   statement discrepancies in Lemma 5 (`main.tex:380-387`, `arXiv:2211.11987v1`):
   * `lem_NEDown_literal_high_counterexample`: refutes the literal fixed-`y_c` inequality
     `L(x - x_{h_j}) ≥ y_c - y` (`main.tex:384`), repaired using running `y_{h_j}` in
     `CrossingSequence.neDown_high`.
   * `lem_NEDown_low_terminal_counterexample`: refutes the literal index range `j ∈ {i+1, …, k}`
     for `l_j` under the `arXiv:2211.11987v1` convention `l_k = l_{k-1}` (`main.tex:111, 385`),
     repaired by terminating the low path at `v` via `CrossingSequence.lowVert` in
     `CrossingSequence.neDown_low`.
-/

public section

namespace Papers.arxiv_2211_11987

/-! ### Helper for Four-Point General Position -/

private theorem no_four_of_not_all_four_on_bdry {L : ℝ} {p₁ p₂ p₃ p₄ : Point2D}
    (hnot : ∀ H : Homothet L,
      ¬ (p₁ ∈ H.boundarySet ∧ p₂ ∈ H.boundarySet ∧ p₃ ∈ H.boundarySet ∧ p₄ ∈ H.boundarySet)) :
    ∀ H : Homothet L, ∀ ⦃a b c d : Point2D⦄,
      a ∈ ({p₁, p₂, p₃, p₄} : Finset Point2D) →
      b ∈ ({p₁, p₂, p₃, p₄} : Finset Point2D) →
      c ∈ ({p₁, p₂, p₃, p₄} : Finset Point2D) →
      d ∈ ({p₁, p₂, p₃, p₄} : Finset Point2D) →
      a ∈ H.boundarySet → b ∈ H.boundarySet → c ∈ H.boundarySet → d ∈ H.boundarySet →
      a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  intro H a b c d ha hb hc hd haB hbB hcB hdB
  by_contra h
  push Not at h
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl | rfl <;>
    first
    | exact hab rfl | exact hac rfl | exact had rfl
    | exact hbc rfl | exact hbd rfl | exact hcd rfl
    | exact hnot H ⟨haB, hbB, hcB, hdB⟩
    | exact hnot H ⟨haB, hbB, hdB, hcB⟩
    | exact hnot H ⟨haB, hcB, hbB, hdB⟩
    | exact hnot H ⟨haB, hcB, hdB, hbB⟩
    | exact hnot H ⟨haB, hdB, hbB, hcB⟩
    | exact hnot H ⟨haB, hdB, hcB, hbB⟩
    | exact hnot H ⟨hbB, haB, hcB, hdB⟩
    | exact hnot H ⟨hbB, haB, hdB, hcB⟩
    | exact hnot H ⟨hbB, hcB, haB, hdB⟩
    | exact hnot H ⟨hbB, hcB, hdB, haB⟩
    | exact hnot H ⟨hbB, hdB, haB, hcB⟩
    | exact hnot H ⟨hbB, hdB, hcB, haB⟩
    | exact hnot H ⟨hcB, haB, hbB, hdB⟩
    | exact hnot H ⟨hcB, haB, hdB, hbB⟩
    | exact hnot H ⟨hcB, hbB, haB, hdB⟩
    | exact hnot H ⟨hcB, hbB, hdB, haB⟩
    | exact hnot H ⟨hcB, hdB, haB, hbB⟩
    | exact hnot H ⟨hcB, hdB, hbB, haB⟩
    | exact hnot H ⟨hdB, haB, hbB, hcB⟩
    | exact hnot H ⟨hdB, haB, hcB, hbB⟩
    | exact hnot H ⟨hdB, hbB, haB, hcB⟩
    | exact hnot H ⟨hdB, hbB, hcB, haB⟩
    | exact hnot H ⟨hdB, hcB, haB, hbB⟩
    | exact hnot H ⟨hdB, hcB, hbB, haB⟩

/-- General-position certificate for any 4-point configuration `{mkPt x₁ y₁, mkPt x₂ y₂,
mkPt x₃ y₃, mkPt x₄ y₄}` whose coordinates satisfy `x₁ < x₃, x₄ < x₂`, `x₃ ≠ x₄`,
`y₄ < y₁ < y₂ < y₃`, and `y₃ - y₄ < L * (x₂ - x₁)`. -/
private theorem inGeneralPosition_four {L x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : ℝ} (hL : 0 < L)
    (hx_uh : x₁ < x₃) (hx_hv : x₃ < x₂) (hx_ul : x₁ < x₄) (hx_lv : x₄ < x₂)
    (hx_hl : x₃ ≠ x₄)
    (hy_lu : y₄ < y₁) (hy_uv : y₁ < y₂) (hy_vh : y₂ < y₃)
    (hratio : y₃ - y₄ < L * (x₂ - x₁)) :
    InGeneralPosition L
      ({mkPt x₁ y₁, mkPt x₂ y₂, mkPt x₃ y₃, mkPt x₄ y₄} : Finset Point2D) where
  distinct_x a b ha hb hne := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | (simp only [mkPt_zero]; exact hx_hl)
      | (simp only [mkPt_zero]; exact hx_hl.symm)
      | (simp only [mkPt_zero]; linarith)
  distinct_y a b ha hb hne := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | (simp only [mkPt_one]; linarith)
  no_four_on_boundary := no_four_of_not_all_four_on_bdry fun H ⟨huB, hvB, hhB, hlB⟩ ↦ by
    have hw : x₂ - x₁ ≤ H.width := by
      have h1 := huB.1.1; have h2 := hvB.1.2.1
      simp only [Homothet.xE_eq_add_width, mkPt_zero] at h1 h2
      linarith
    have hhN : H.yS + L * H.width = y₃ := by
      rcases (H.mem_boundarySet_iff hL (mkPt x₃ y₃)).mp hhB with hW | hE | hS | hN
      · have h1 := huB.1.1; have h2 := hW.1; simp only [mkPt_zero] at h1 h2; linarith
      · have h1 := hvB.1.2.1; have h2 := hE.1; simp only [mkPt_zero] at h1 h2; linarith
      · have h1 := hlB.1.2.2.1; have h2 := hS.2.2; simp only [mkPt_one] at h1 h2; linarith
      · have h2 := hN.2.2; simp only [Homothet.yN_eq_add_mul_width, mkPt_one] at h2; linarith
    have hlS : H.yS = y₄ := by
      rcases (H.mem_boundarySet_iff hL (mkPt x₄ y₄)).mp hlB with hW | hE | hS | hN
      · have h1 := huB.1.1; have h2 := hW.1; simp only [mkPt_zero] at h1 h2; linarith
      · have h1 := hvB.1.2.1; have h2 := hE.1; simp only [mkPt_zero] at h1 h2; linarith
      · have h2 := hS.2.2; simp only [mkPt_one] at h2; linarith
      · have h1 := hhB.1.2.2.2; have h2 := hN.2.2; simp only [mkPt_one] at h1 h2; linarith
    nlinarith only [hL, hw, hhN, hlS, hratio]

private theorem pt_ne_of_x_ne {p q : Point2D} (h : p 0 ≠ q 0) : p ≠ q :=
  fun eq ↦ h (congrArg (fun r : Point2D ↦ r 0) eq)

/-! ### Counterexample 1: Lemma 5, Bullet 1 (`main.tex:384`) -/

/-- **Counterexample for Lemma 5, bullet 1 (`main.tex:384`, `arXiv:2211.11987v1`)**:
on the concrete 4-point general-position configuration `{(0,0), (20,10), (18,13), (2,-2)}` with
`L = 1`, `R(u, v)` is empty, `(u, v)` is not an edge, `S` is a crossing sequence of length `k = 2`
whose first inductive rectangle `R_1` has inductive point `c = h_1 = (18, 13)` satisfying
`0 < 1 * (x - x_c) < y_c - y`, yet NO `j` with `1 < j ≤ k` satisfies the literal inequality
`1 * (x - x_{h_j}) ≥ y_c - y` of `main.tex:384` (since `h_2 = v` has `x - x_v = 0 < 3 = y_c - y`).
The repaired statement with running `y_{h_j}` is proved in `CrossingSequence.neDown_high`. -/
public theorem lem_NEDown_literal_high_counterexample :
    ∃ (P : Finset Point2D) (u v : P) (S : CrossingSequence 1 P u v),
      InGeneralPosition 1 P ∧
      u.1 = 0 ∧ 0 < v.1 0 ∧ 0 < v.1 1 ∧ v.1 1 < 1 * v.1 0 ∧
      IsEmptyRectBetween P u.1 v.1 ∧ ¬ (rectDelaunayGraph 1 P).Adj u v ∧
      S.k = 2 ∧ S.IsInductive 1 ∧ S.inductivePoint 1 = S.h 1 ∧
      0 < 1 * (v.1 0 - (S.h 1).1 0) ∧
      1 * (v.1 0 - (S.h 1).1 0) < (S.h 1).1 1 - v.1 1 ∧
      ∀ j, 1 < j → j ≤ S.k → ¬ (1 * (v.1 0 - (S.h j).1 0) ≥ (S.h 1).1 1 - v.1 1) := by
  let pu : Point2D := mkPt 0 0
  let pv : Point2D := mkPt 20 10
  let ph : Point2D := mkPt 18 13
  let pl : Point2D := mkPt 2 (-2)
  let P : Finset Point2D := {pu, pv, ph, pl}
  have hu0 : pu = 0 := pt_ext (by simp [pu]) (by simp [pu])
  have hne_vh : pv ≠ ph := pt_ne_of_x_ne (by simp [pv, ph])
  have hgp : InGeneralPosition 1 P :=
    inGeneralPosition_four zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let u : P := ⟨pu, by simp [P]⟩
  let v : P := ⟨pv, by simp [P]⟩
  let h₁ : P := ⟨ph, by simp [P]⟩
  let l₁ : P := ⟨pl, by simp [P]⟩
  have hempty : IsEmptyRectBetween P u.1 v.1 := by
    intro p hp hpI
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [mem_rectBetweenInterior_iff, u, v, pu, pv, mkPt_zero, mkPt_one] at hpI
    rcases hp with rfl | rfl | rfl | rfl <;>
      (simp only [pu, pv, ph, pl, mkPt_zero, mkPt_one] at hpI; norm_num at hpI)
  have hnoedge : ¬ (rectDelaunayGraph 1 P).Adj u v := by
    intro hadj
    rcases rectDelaunayGraph_adj.mp hadj with ⟨_, H, hH_emp, huB, hvB⟩
    have hxW : H.xW ≤ 0 := by simpa [u, pu] using huB.1.1
    have hxE : 20 ≤ H.xW + H.width := by
      simpa [Homothet.xE_eq_add_width, v, pv] using hvB.1.2.1
    have hyS : H.yS ≤ 0 := by simpa [u, pu] using huB.1.2.2.1
    have hyN : 10 ≤ H.yS + 1 * H.width := by
      simpa [Homothet.yN_eq_add_mul_width, v, pv] using hvB.1.2.2.2
    have hl_notI := hH_emp pl (by simp [P])
    have hyS_ge : -2 ≤ H.yS := by
      by_contra hlt; push Not at hlt
      exact hl_notI ⟨by simp [pl]; linarith, by simp [Homothet.xE_eq_add_width, pl]; linarith,
        by simp [pl]; linarith, by simp [Homothet.yN_eq_add_mul_width, pl]; linarith⟩
    exact hH_emp ph (by simp [P])
      ⟨by simp [ph]; linarith, by simp [Homothet.xE_eq_add_width, ph]; linarith,
        by simp [ph]; linarith, by simp [Homothet.yN_eq_add_mul_width, ph]; linarith⟩
  let R₁ : Homothet 1 := ⟨0, -2, 18, by norm_num⟩
  let R₂ : Homothet 1 := ⟨2, -5, 18, by norm_num⟩
  have hR₁_emp : R₁.IsEmpty P := by
    intro p hp hpI
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Homothet.mem_interiorSet_iff, Homothet.xE_eq_add_width,
      Homothet.yN_eq_add_mul_width, R₁] at hpI
    rcases hp with rfl | rfl | rfl | rfl <;>
      (simp only [pu, pv, ph, pl, mkPt_zero, mkPt_one] at hpI; norm_num at hpI)
  have hR₂_emp : R₂.IsEmpty P := by
    intro p hp hpI
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Homothet.mem_interiorSet_iff, Homothet.xE_eq_add_width,
      Homothet.yN_eq_add_mul_width, R₂] at hpI
    rcases hp with rfl | rfl | rfl | rfl <;>
      (simp only [pu, pv, ph, pl, mkPt_zero, mkPt_one] at hpI; norm_num at hpI)
  have huB₁ : u.1 ∈ R₁.boundarySet :=
    (R₁.mem_boundarySet_iff zero_lt_one u.1).mpr
      (Or.inl ⟨by simp [u, pu, R₁], by simp [u, pu, R₁],
        by simp only [u, pu, R₁, Homothet.yN_eq_add_mul_width, mkPt_one]; norm_num⟩)
  have hhB₁ : h₁.1 ∈ R₁.boundarySet :=
    (R₁.mem_boundarySet_iff zero_lt_one h₁.1).mpr
      (Or.inr (Or.inl ⟨by simp [h₁, ph, R₁, Homothet.xE_eq_add_width],
        by simp only [h₁, ph, R₁, mkPt_one]; norm_num,
        by simp only [h₁, ph, R₁, Homothet.yN_eq_add_mul_width, mkPt_one]; norm_num⟩))
  have hlB₁ : l₁.1 ∈ R₁.boundarySet :=
    (R₁.mem_boundarySet_iff zero_lt_one l₁.1).mpr
      (Or.inr (Or.inr (Or.inl ⟨by simp [l₁, pl, R₁],
        by simp only [l₁, pl, R₁, Homothet.xE_eq_add_width, mkPt_zero]; norm_num,
        by simp [l₁, pl, R₁]⟩)))
  have hhB₂ : h₁.1 ∈ R₂.boundarySet :=
    (R₂.mem_boundarySet_iff zero_lt_one h₁.1).mpr
      (Or.inr (Or.inr (Or.inr ⟨by simp only [h₁, ph, R₂, mkPt_zero]; norm_num,
        by simp only [h₁, ph, R₂, Homothet.xE_eq_add_width, mkPt_zero]; norm_num,
        by simp only [h₁, ph, R₂, Homothet.yN_eq_add_mul_width, mkPt_one]; norm_num⟩)))
  have hlB₂ : l₁.1 ∈ R₂.boundarySet :=
    (R₂.mem_boundarySet_iff zero_lt_one l₁.1).mpr
      (Or.inl ⟨by simp [l₁, pl, R₂],
        by simp only [l₁, pl, R₂, mkPt_one]; norm_num,
        by simp only [l₁, pl, R₂, Homothet.yN_eq_add_mul_width, mkPt_one]; norm_num⟩)
  have hvB₂ : v.1 ∈ R₂.boundarySet :=
    (R₂.mem_boundarySet_iff zero_lt_one v.1).mpr
      (Or.inr (Or.inl ⟨by simp only [v, pv, R₂, Homothet.xE_eq_add_width, mkPt_zero]; norm_num,
        by simp only [v, pv, R₂, mkPt_one]; norm_num,
        by simp only [v, pv, R₂, Homothet.yN_eq_add_mul_width, mkPt_one]; norm_num⟩))
  let S : CrossingSequence 1 P u v :=
    { k := 2
      hk := le_rfl
      rect := fun i ↦ if i ≤ 1 then R₁ else R₂
      h := fun i ↦ if i = 0 then u else if i = 1 then h₁ else v
      l := fun i ↦ if i = 0 then u else l₁
      h_zero := rfl
      l_zero := rfl
      h_last := rfl
      l_last := rfl
      rect_empty := fun i hi1 hi2 ↦ by
        have hcas : i = 1 ∨ i = 2 := by omega
        rcases hcas with rfl | rfl
        · exact hR₁_emp
        · exact hR₂_emp
      h_on_bdry := fun i hi1 hi2 ↦ by
        have hcas : i = 1 ∨ i = 2 := by omega
        rcases hcas with rfl | rfl
        · exact hhB₁
        · exact hvB₂
      l_on_bdry := fun i hi1 hi2 ↦ by
        have hcas : i = 1 ∨ i = 2 := by omega
        rcases hcas with rfl | rfl
        · exact hlB₁
        · exact hlB₂
      prev_h_on_bdry := fun i hi1 hi2 ↦ by
        have hcas : i = 1 ∨ i = 2 := by omega
        rcases hcas with rfl | rfl
        · exact huB₁
        · exact hhB₂
      prev_l_on_bdry := fun i hi1 hi2 ↦ by
        have hcas : i = 1 ∨ i = 2 := by omega
        rcases hcas with rfl | rfl
        · exact huB₁
        · exact hlB₂
      h_bounds := fun i hi1 hi2 ↦ by
        have : i = 1 := by omega
        subst this
        simp only [h₁, v, ph, pv, mkPt_zero, mkPt_one]
        norm_num
      l_bounds := fun i hi1 hi2 ↦ by
        have : i = 1 := by omega
        subst this
        simp only [l₁, v, pl, pv, mkPt_zero]
        norm_num
      step_right := fun i hi1 hi2 ↦ by
        have : i = 1 := by omega
        subst this
        refine Or.inl ⟨fun eq ↦ hne_vh (congrArg Subtype.val eq), rfl, ?_⟩
        simp only [cross2D_eq_det, PiLp.sub_apply, v, h₁, l₁, pv, ph, pl]
        norm_num }
  refine ⟨P, u, v, S, hgp, hu0,
    by simp only [v, pv, mkPt_zero]; norm_num,
    by simp only [v, pv, mkPt_one]; norm_num,
    by simp only [v, pv, mkPt_zero, mkPt_one]; norm_num,
    hempty, hnoedge, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [CrossingSequence.isInductive_iff, isGentle_iff, dx_eq_abs_sub, dy_eq_abs_sub,
      S, h₁, l₁, ph, pl]
    norm_num
  · exact S.inductivePoint_eq_h (by simp only [S, h₁, l₁, ph, pl]; norm_num)
  · simp only [S, v, h₁, pv, ph, mkPt_zero]; norm_num
  · simp only [S, v, h₁, pv, ph, mkPt_zero, mkPt_one]; norm_num
  · intro j hj1 hj2
    dsimp only [S] at hj2
    have : j = 2 := by omega
    subst this
    simp only [S, v, h₁, pv, ph, mkPt_zero, mkPt_one]
    norm_num

/-! ### Counterexample 2: Lemma 5, Bullet 2 (`main.tex:385` + `main.tex:111`) -/

/-- **Counterexample for Lemma 5, bullet 2 (`main.tex:385` with `main.tex:111`,
`arXiv:2211.11987v1`)**: on the concrete 4-point general-position configuration
`{(0,0), (20,10), (2,12), (18,-1)}` with `L = 1`, `R(u, v)` is empty, `(u, v)` is not an edge,
`S` is a crossing sequence of length `k = 2` whose first inductive rectangle `R_1` has inductive
point `c = l_1 = (18, -1)` satisfying `0 < 1 * (x - x_c) < y - y_c`, yet under
`arXiv:2211.11987v1` (`main.tex:111`)'s convention `l_k = l_{k-1}`, NO `j` with `1 < j ≤ k`
satisfies even the running-coordinate inequality `1 * (x - x_{l_j}) ≥ y - y_{l_j}` (since
`l_2 = l_1`). Terminating the low sequence at `v` (`CrossingSequence.lowVert`) repairs the
statement in `CrossingSequence.neDown_low`. -/
public theorem lem_NEDown_low_terminal_counterexample :
    ∃ (P : Finset Point2D) (u v : P) (S : CrossingSequence 1 P u v),
      InGeneralPosition 1 P ∧
      u.1 = 0 ∧ 0 < v.1 0 ∧ 0 < v.1 1 ∧ v.1 1 < 1 * v.1 0 ∧
      IsEmptyRectBetween P u.1 v.1 ∧ ¬ (rectDelaunayGraph 1 P).Adj u v ∧
      S.k = 2 ∧ S.IsInductive 1 ∧ S.inductivePoint 1 = S.l 1 ∧
      0 < 1 * (v.1 0 - (S.l 1).1 0) ∧
      1 * (v.1 0 - (S.l 1).1 0) < v.1 1 - (S.l 1).1 1 ∧
      ∀ j, 1 < j → j ≤ S.k → ¬ (1 * (v.1 0 - (S.l j).1 0) ≥ v.1 1 - (S.l j).1 1) := by
  let pu : Point2D := mkPt 0 0
  let pv : Point2D := mkPt 20 10
  let ph : Point2D := mkPt 2 12
  let pl : Point2D := mkPt 18 (-1)
  let P : Finset Point2D := {pu, pv, ph, pl}
  have hu0 : pu = 0 := pt_ext (by simp [pu]) (by simp [pu])
  have hne_vh : pv ≠ ph := pt_ne_of_x_ne (by simp [pv, ph])
  have hgp : InGeneralPosition 1 P :=
    inGeneralPosition_four zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let u : P := ⟨pu, by simp [P]⟩
  let v : P := ⟨pv, by simp [P]⟩
  let h₁ : P := ⟨ph, by simp [P]⟩
  let l₁ : P := ⟨pl, by simp [P]⟩
  have hempty : IsEmptyRectBetween P u.1 v.1 := by
    intro p hp hpI
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [mem_rectBetweenInterior_iff, u, v, pu, pv, mkPt_zero, mkPt_one] at hpI
    rcases hp with rfl | rfl | rfl | rfl <;>
      (simp only [pu, pv, ph, pl, mkPt_zero, mkPt_one] at hpI; norm_num at hpI)
  have hnoedge : ¬ (rectDelaunayGraph 1 P).Adj u v := by
    intro hadj
    rcases rectDelaunayGraph_adj.mp hadj with ⟨_, H, hH_emp, huB, hvB⟩
    have hxW : H.xW ≤ 0 := by simpa [u, pu] using huB.1.1
    have hxE : 20 ≤ H.xW + H.width := by
      simpa [Homothet.xE_eq_add_width, v, pv] using hvB.1.2.1
    have hyS : H.yS ≤ 0 := by simpa [u, pu] using huB.1.2.2.1
    have hyN : 10 ≤ H.yS + 1 * H.width := by
      simpa [Homothet.yN_eq_add_mul_width, v, pv] using hvB.1.2.2.2
    have hh_notI := hH_emp ph (by simp [P])
    have hyN_le : H.yS + 1 * H.width ≤ 12 := by
      by_contra hgt; push Not at hgt
      exact hh_notI ⟨by simp [ph]; linarith, by simp [Homothet.xE_eq_add_width, ph]; linarith,
        by simp [ph]; linarith, by simp [Homothet.yN_eq_add_mul_width, ph]; linarith⟩
    exact hH_emp pl (by simp [P])
      ⟨by simp [pl]; linarith, by simp [Homothet.xE_eq_add_width, pl]; linarith,
        by simp [pl]; linarith, by simp [Homothet.yN_eq_add_mul_width, pl]; linarith⟩
  let R₁ : Homothet 1 := ⟨0, -6, 18, by norm_num⟩
  let R₂ : Homothet 1 := ⟨2, -1, 18, by norm_num⟩
  have hR₁_emp : R₁.IsEmpty P := by
    intro p hp hpI
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Homothet.mem_interiorSet_iff, Homothet.xE_eq_add_width,
      Homothet.yN_eq_add_mul_width, R₁] at hpI
    rcases hp with rfl | rfl | rfl | rfl <;>
      (simp only [pu, pv, ph, pl, mkPt_zero, mkPt_one] at hpI; norm_num at hpI)
  have hR₂_emp : R₂.IsEmpty P := by
    intro p hp hpI
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Homothet.mem_interiorSet_iff, Homothet.xE_eq_add_width,
      Homothet.yN_eq_add_mul_width, R₂] at hpI
    rcases hp with rfl | rfl | rfl | rfl <;>
      (simp only [pu, pv, ph, pl, mkPt_zero, mkPt_one] at hpI; norm_num at hpI)
  have huB₁ : u.1 ∈ R₁.boundarySet :=
    (R₁.mem_boundarySet_iff zero_lt_one u.1).mpr
      (Or.inl ⟨by simp [u, pu, R₁], by simp only [u, pu, R₁, mkPt_one]; norm_num,
        by simp only [u, pu, R₁, Homothet.yN_eq_add_mul_width, mkPt_one]; norm_num⟩)
  have hhB₁ : h₁.1 ∈ R₁.boundarySet :=
    (R₁.mem_boundarySet_iff zero_lt_one h₁.1).mpr
      (Or.inr (Or.inr (Or.inr ⟨by simp only [h₁, ph, R₁, mkPt_zero]; norm_num,
        by simp only [h₁, ph, R₁, Homothet.xE_eq_add_width, mkPt_zero]; norm_num,
        by simp only [h₁, ph, R₁, Homothet.yN_eq_add_mul_width, mkPt_one]; norm_num⟩)))
  have hlB₁ : l₁.1 ∈ R₁.boundarySet :=
    (R₁.mem_boundarySet_iff zero_lt_one l₁.1).mpr
      (Or.inr (Or.inl ⟨by simp only [l₁, pl, R₁, Homothet.xE_eq_add_width, mkPt_zero]; norm_num,
        by simp only [l₁, pl, R₁, mkPt_one]; norm_num,
        by simp only [l₁, pl, R₁, Homothet.yN_eq_add_mul_width, mkPt_one]; norm_num⟩))
  have hhB₂ : h₁.1 ∈ R₂.boundarySet :=
    (R₂.mem_boundarySet_iff zero_lt_one h₁.1).mpr
      (Or.inl ⟨by simp [h₁, ph, R₂],
        by simp only [h₁, ph, R₂, mkPt_one]; norm_num,
        by simp only [h₁, ph, R₂, Homothet.yN_eq_add_mul_width, mkPt_one]; norm_num⟩)
  have hlB₂ : l₁.1 ∈ R₂.boundarySet :=
    (R₂.mem_boundarySet_iff zero_lt_one l₁.1).mpr
      (Or.inr (Or.inr (Or.inl ⟨by simp only [l₁, pl, R₂, mkPt_zero]; norm_num,
        by simp only [l₁, pl, R₂, Homothet.xE_eq_add_width, mkPt_zero]; norm_num,
        by simp [l₁, pl, R₂]⟩)))
  have hvB₂ : v.1 ∈ R₂.boundarySet :=
    (R₂.mem_boundarySet_iff zero_lt_one v.1).mpr
      (Or.inr (Or.inl ⟨by simp only [v, pv, R₂, Homothet.xE_eq_add_width, mkPt_zero]; norm_num,
        by simp only [v, pv, R₂, mkPt_one]; norm_num,
        by simp only [v, pv, R₂, Homothet.yN_eq_add_mul_width, mkPt_one]; norm_num⟩))
  let S : CrossingSequence 1 P u v :=
    { k := 2
      hk := le_rfl
      rect := fun i ↦ if i ≤ 1 then R₁ else R₂
      h := fun i ↦ if i = 0 then u else if i = 1 then h₁ else v
      l := fun i ↦ if i = 0 then u else l₁
      h_zero := rfl
      l_zero := rfl
      h_last := rfl
      l_last := rfl
      rect_empty := fun i hi1 hi2 ↦ by
        have hcas : i = 1 ∨ i = 2 := by omega
        rcases hcas with rfl | rfl
        · exact hR₁_emp
        · exact hR₂_emp
      h_on_bdry := fun i hi1 hi2 ↦ by
        have hcas : i = 1 ∨ i = 2 := by omega
        rcases hcas with rfl | rfl
        · exact hhB₁
        · exact hvB₂
      l_on_bdry := fun i hi1 hi2 ↦ by
        have hcas : i = 1 ∨ i = 2 := by omega
        rcases hcas with rfl | rfl
        · exact hlB₁
        · exact hlB₂
      prev_h_on_bdry := fun i hi1 hi2 ↦ by
        have hcas : i = 1 ∨ i = 2 := by omega
        rcases hcas with rfl | rfl
        · exact huB₁
        · exact hhB₂
      prev_l_on_bdry := fun i hi1 hi2 ↦ by
        have hcas : i = 1 ∨ i = 2 := by omega
        rcases hcas with rfl | rfl
        · exact huB₁
        · exact hlB₂
      h_bounds := fun i hi1 hi2 ↦ by
        have : i = 1 := by omega
        subst this
        simp only [h₁, v, ph, pv, mkPt_zero, mkPt_one]
        norm_num
      l_bounds := fun i hi1 hi2 ↦ by
        have : i = 1 := by omega
        subst this
        simp only [l₁, v, pl, pv, mkPt_zero]
        norm_num
      step_right := fun i hi1 hi2 ↦ by
        have : i = 1 := by omega
        subst this
        refine Or.inl ⟨fun eq ↦ hne_vh (congrArg Subtype.val eq), rfl, ?_⟩
        simp only [cross2D_eq_det, PiLp.sub_apply, v, h₁, l₁, pv, ph, pl]
        norm_num }
  refine ⟨P, u, v, S, hgp, hu0,
    by simp only [v, pv, mkPt_zero]; norm_num,
    by simp only [v, pv, mkPt_one]; norm_num,
    by simp only [v, pv, mkPt_zero, mkPt_one]; norm_num,
    hempty, hnoedge, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [CrossingSequence.isInductive_iff, isGentle_iff, dx_eq_abs_sub, dy_eq_abs_sub,
      S, h₁, l₁, ph, pl]
    norm_num
  · exact S.inductivePoint_eq_l (by simp only [S, h₁, l₁, ph, pl]; norm_num)
  · simp only [S, v, l₁, pv, pl, mkPt_zero]; norm_num
  · simp only [S, v, l₁, pv, pl, mkPt_zero, mkPt_one]; norm_num
  · intro j hj1 hj2
    dsimp only [S] at hj2
    have : j = 2 := by omega
    subst this
    simp only [S, v, l₁, pv, pl, mkPt_zero, mkPt_one]
    norm_num

/-! ### Intended-Domain Joint Non-Vacuity Witnesses (`A = 1` and `A = 2`) -/

/-- Joint non-vacuity witness for a square reference rectangle (`h = 1, v = 1`,
`aspectRatio 1 1 = 1`): there exists a non-degenerate planar set `P` in general position with an
empty non-edge pair `u, v ∈ P`, a crossing sequence `CrossingSequence 1 P u v`, and the spanning
ratio upper bound. -/
public theorem witnessSquare_nonvacuous :
    ∃ (P : Finset Point2D) (u v : P),
      InGeneralPosition (1 / 1) P ∧
      IsEmptyRectBetween P u.1 v.1 ∧ ¬ (rectDelaunayGraph (1 / 1) P).Adj u v ∧
      Nonempty (CrossingSequence (1 / 1) P u v) ∧
      spanningRatio P (rectDelaunayGraph (1 / 1) P) ≤ spanningRatioBound (aspectRatio 1 1) := by
  obtain ⟨P, u, v, S, hgp, _, _, _, _, hempty, hnoedge, _⟩ :=
    lem_NEDown_literal_high_counterexample
  have h1 : (1 : ℝ) / 1 = 1 := by norm_num
  rw [h1]
  have hsr := spanningRatio_rectDelaunayGraph_le zero_lt_one zero_lt_one (by simpa [h1] using hgp)
  exact ⟨P, u, v, hgp, hempty, hnoedge, ⟨S⟩, by simpa [h1] using hsr⟩

/-- Joint non-vacuity witness for a non-square rectangle (`h = 1, v = 2`, `aspectRatio 1 2 = 2`):
there exists a 4-point planar set `P` in general position with respect to rectangles of aspect
ratio `2`, witnessing non-vacuity of `InGeneralPosition`, `upperBound1`, and
`spanningRatio_rectDelaunayGraph_le` on non-square rectangles. -/
public theorem witnessRect2_nonvacuous :
    ∃ (P : Finset Point2D), P.card = 4 ∧ InGeneralPosition (2 / 1) P ∧
      spanningRatio P (rectDelaunayGraph (2 / 1) P) ≤ spanningRatioBound (aspectRatio 1 2) := by
  let pu : Point2D := mkPt 0 0
  let pv : Point2D := mkPt 10 10
  let ph : Point2D := mkPt 9 13
  let pl : Point2D := mkPt 1 (-2)
  let P : Finset Point2D := {pu, pv, ph, pl}
  have hne_uv : pu ≠ pv := pt_ne_of_x_ne (by simp [pu, pv])
  have hne_uh : pu ≠ ph := pt_ne_of_x_ne (by simp [pu, ph])
  have hne_ul : pu ≠ pl := pt_ne_of_x_ne (by simp [pu, pl])
  have hne_vh : pv ≠ ph := pt_ne_of_x_ne (by simp [pv, ph])
  have hne_vl : pv ≠ pl := pt_ne_of_x_ne (by simp [pv, pl])
  have hne_hl : ph ≠ pl := pt_ne_of_x_ne (by simp [ph, pl])
  have hgp : InGeneralPosition (2 / 1) P :=
    inGeneralPosition_four (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcard : P.card = 4 := by
    simp only [P]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hne_uv, hne_uh, hne_ul, hne_vh, hne_vl, hne_hl]
  exact ⟨P, hcard, hgp, spanningRatio_rectDelaunayGraph_le (by norm_num) (by norm_num) hgp⟩

end Papers.arxiv_2211_11987
