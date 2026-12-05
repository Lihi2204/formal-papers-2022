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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2212_01211.Guarding

import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness, Irrationality, and Main Theorems (Sections 1.1 and 5.2)

Proves the necessity and uniqueness direction for `repairedPolygon` (`main.tex:606–672`),
establishing that `{guardL, guardT}` is the unique optimal 2-guard set, that no 1-guard set or
2-rational-guard set exists, and derives the main theorem (`\label{thm:main}`, `main.tex:208–211`),
the `3/2` grid-approximation lower bound (`main.tex:234–237`), and the integer-coordinates
corollary (`main.tex:286–288`).

## Main results

* `not_isGuardSet_singleton_repairedPolygon`: no single guard can guard `repairedPolygon`.
* `unique_two_guardSet_repairedPolygon`: every `Finset` guard set of cardinality `≤ 2` equals
  `{guardL, guardT}`.
* `guardL_irrational_zero`, `guardL_irrational_one`, `guardT_irrational_zero`,
  `guardT_irrational_one`: all four coordinates of the unique optimal guards are irrational.
* `exists_simple_monotone_rational_polygon_unique_two_irrational_guards`: Main Theorem
  (`\label{thm:main}`, `main.tex:208–211`).
* `rational_guard_lower_bound_repairedPolygon`: minimum rational guard count is 3 vs. optimal 2
  (`main.tex:234–237`).
* `exists_simple_monotone_integer_polygon_unique_two_irrational_guards`: integer-coordinates
  corollary (`main.tex:286–288`).
-/

public section

namespace Papers.arxiv_2212_01211

open Set

/-! ### Step U1: Guard-segment forcing from the four triangular pockets -/

private lemma v3_mem_repairedRegion : pt (5 / 2) (21 / 2) ∈ polygonRegion repairedPolygon := by
  rw [mem_repairedRegion_iff]
  refine Or.inr (Or.inr (Or.inl ?_))
  simp only [pt_zero, pt_one]
  norm_num

private lemma v25_mem_repairedRegion : pt (-1 / 2) (15 / 2) ∈ polygonRegion repairedPolygon := by
  rw [mem_repairedRegion_iff]
  refine Or.inl ?_
  simp only [pt_zero, pt_one]
  norm_num

private lemma v12_mem_repairedRegion : pt 12 (63 / 10) ∈ polygonRegion repairedPolygon := by
  rw [mem_repairedRegion_iff]
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))))
  simp only [pt_zero, pt_one, rightWallY_eq]
  norm_num

private lemma v21_mem_repairedRegion : pt 4 (-17 / 10) ∈ polygonRegion repairedPolygon := by
  rw [mem_repairedRegion_iff]
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
  simp only [pt_zero, pt_one, topWallY_eq]
  norm_num

/-- Seeing `v₃ = (5/2, 21/2)` forces `g 0 ≤ 5/2` and `g 1 ≤ g 0 + 8`. -/
theorem sees_v3_bounds {g : EuclideanSpace ℝ (Fin 2)}
    (h : Sees (polygonRegion repairedPolygon) g (pt (5 / 2) (21 / 2))) :
    g 0 ≤ 5 / 2 ∧ g 1 ≤ g 0 + 8 := by
  let M : ℝ := |g 0 - 5 / 2| + |g 1 - 21 / 2| + 1
  have hM : 1 ≤ M := by
    dsimp only [M]; linarith [abs_nonneg (g 0 - 5 / 2), abs_nonneg (g 1 - 21 / 2)]
  let t : ℝ := 1 / (4 * M)
  have htpos : 0 < t := by dsimp only [t]; positivity
  have ht_le : t ≤ 1 / 4 := by
    dsimp only [t]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hmem := sees_iff_lineMap.mp h (1 - t) ⟨by linarith, by linarith⟩
  have hdx : t * |g 0 - 5 / 2| < 1 / 4 := by
    dsimp only [t]
    rw [one_div_mul_eq_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
    dsimp only [M]
    linarith [abs_nonneg (g 1 - 21 / 2)]
  have hdy : t * |g 1 - 21 / 2| < 1 / 4 := by
    dsimp only [t]
    rw [one_div_mul_eq_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
    dsimp only [M]
    linarith [abs_nonneg (g 0 - 5 / 2)]
  have hqx : AffineMap.lineMap g (pt (5 / 2) (21 / 2)) (1 - t) 0 =
      5 / 2 + t * (g 0 - 5 / 2) := by
    rw [lineMap_zero, pt_zero]; ring
  have hqy : AffineMap.lineMap g (pt (5 / 2) (21 / 2)) (1 - t) 1 =
      21 / 2 + t * (g 1 - 21 / 2) := by
    rw [lineMap_one, pt_one]; ring
  have hx_abs : |t * (g 0 - 5 / 2)| < 1 / 4 := by
    rw [abs_mul, abs_of_pos htpos]; exact hdx
  have hy_abs : |t * (g 1 - 21 / 2)| < 1 / 4 := by
    rw [abs_mul, abs_of_pos htpos]; exact hdy
  have hx_bnd := abs_lt.mp hx_abs
  have hy_bnd := abs_lt.mp hy_abs
  have hw := mem_repairedRegion_T1_wedge hmem (by linarith) (by linarith) (by linarith)
  rw [hqx, hqy] at hw
  exact ⟨by nlinarith, by nlinarith⟩

/-- Seeing `v₂₅ = (-1/2, 15/2)` forces `g 0 + 8 ≤ g 1` and `g 0 ≤ 5/2`. -/
theorem sees_v25_bounds {g : EuclideanSpace ℝ (Fin 2)}
    (h : Sees (polygonRegion repairedPolygon) g (pt (-1 / 2) (15 / 2))) :
    g 0 + 8 ≤ g 1 ∧ g 0 ≤ 5 / 2 := by
  have hline : g 0 + 8 ≤ g 1 := by
    let M : ℝ := |g 0 + 1 / 2| + 1
    have hM : 1 ≤ M := by dsimp only [M]; linarith [abs_nonneg (g 0 + 1 / 2)]
    let t : ℝ := 1 / (4 * M)
    have htpos : 0 < t := by dsimp only [t]; positivity
    have ht_le : t ≤ 1 / 4 := by
      dsimp only [t]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hmem := sees_iff_lineMap.mp h (1 - t) ⟨by linarith, by linarith⟩
    have hdx : t * |g 0 + 1 / 2| < 1 / 4 := by
      dsimp only [t]
      rw [one_div_mul_eq_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
      dsimp only [M]; linarith
    have hqx : AffineMap.lineMap g (pt (-1 / 2) (15 / 2)) (1 - t) 0 =
        -1 / 2 + t * (g 0 + 1 / 2) := by
      rw [lineMap_zero, pt_zero]; ring
    have hqy : AffineMap.lineMap g (pt (-1 / 2) (15 / 2)) (1 - t) 1 =
        15 / 2 + t * (g 1 - 15 / 2) := by
      rw [lineMap_one, pt_one]; ring
    have hx_bnd := abs_lt.mp (by rwa [abs_mul, abs_of_pos htpos] : |t * (g 0 + 1 / 2)| < 1 / 4)
    have hlo := mem_repairedRegion_of_x_lt_zero hmem (by linarith)
    rw [hqx, hqy] at hlo
    nlinarith
  refine ⟨hline, ?_⟩
  by_contra hxgt
  push Not at hxgt
  by_cases hx3 : g 0 ≤ 3
  · have hgmem : g ∈ polygonRegion repairedPolygon := by
      have := sees_iff_lineMap.mp h 0 ⟨le_rfl, zero_le_one⟩
      simpa using this
    have := mem_repairedRegion_of_x_in_Ioo_25_4 hgmem hxgt (by linarith)
    linarith
  · push Not at hx3
    have hd : 0 < g 0 + 1 / 2 := by linarith
    let s : ℝ := (g 0 - 3) / (g 0 + 1 / 2)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hd.le
    have hs1 : s ≤ 1 := (div_le_one hd).mpr (by linarith)
    have hmem := sees_iff_lineMap.mp h s ⟨hs0, hs1⟩
    have hqx : AffineMap.lineMap g (pt (-1 / 2) (15 / 2)) s 0 = 3 := by
      rw [lineMap_zero, pt_zero]; dsimp only [s]; field_simp [hd.ne']; ring
    have hqy : 11 ≤ AffineMap.lineMap g (pt (-1 / 2) (15 / 2)) s 1 := by
      rw [lineMap_one, pt_one]
      have h1 : (1 - s) * (g 0 + 8) + s * (15 / 2) = 11 := by
        dsimp only [s]; field_simp [hd.ne']; ring
      nlinarith
    have := mem_repairedRegion_of_x_in_Ioo_25_4 hmem (by linarith) (by linarith)
    linarith

/-- Seeing `v₁₂ = (12, 63/10)` forces `g 1 ≤ g 0 - 57/10` and `27/10 ≤ g 0`. -/
theorem sees_v12_bounds {g : EuclideanSpace ℝ (Fin 2)}
    (h : Sees (polygonRegion repairedPolygon) g (pt 12 (63 / 10))) :
    g 1 ≤ g 0 - 57 / 10 ∧ 27 / 10 ≤ g 0 := by
  have hline : g 1 ≤ g 0 - 57 / 10 := by
    let M : ℝ := |g 0 - 12| + 1
    have hM : 1 ≤ M := by dsimp only [M]; linarith [abs_nonneg (g 0 - 12)]
    let t : ℝ := 1 / (10 * M)
    have htpos : 0 < t := by dsimp only [t]; positivity
    have ht_le : t ≤ 1 / 10 := by
      dsimp only [t]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hmem := sees_iff_lineMap.mp h (1 - t) ⟨by linarith, by linarith⟩
    have hdx : t * |g 0 - 12| < 1 / 10 := by
      dsimp only [t]
      rw [one_div_mul_eq_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
      dsimp only [M]; linarith
    have hqx : AffineMap.lineMap g (pt 12 (63 / 10)) (1 - t) 0 =
        12 + t * (g 0 - 12) := by
      rw [lineMap_zero, pt_zero]; ring
    have hqy : AffineMap.lineMap g (pt 12 (63 / 10)) (1 - t) 1 =
        63 / 10 + t * (g 1 - 63 / 10) := by
      rw [lineMap_one, pt_one]; ring
    have hx_bnd := abs_lt.mp (by rwa [abs_mul, abs_of_pos htpos] : |t * (g 0 - 12)| < 1 / 10)
    have hhi := mem_repairedRegion_of_x_gt_117 hmem (by linarith)
    rw [hqx, hqy] at hhi
    nlinarith
  have hgmem : g ∈ polygonRegion repairedPolygon := by
    have := sees_iff_lineMap.mp h 0 ⟨le_rfl, zero_le_one⟩
    simpa using this
  have hgb := mem_repairedRegion_bounds hgmem
  exact ⟨hline, by linarith⟩

/-- Seeing `v₂₁ = (4, -17/10)` forces `4 ≤ g 0` and `g 0 - 57/10 ≤ g 1`. -/
theorem sees_v21_bounds {g : EuclideanSpace ℝ (Fin 2)}
    (h : Sees (polygonRegion repairedPolygon) g (pt 4 (-17 / 10))) :
    4 ≤ g 0 ∧ g 0 - 57 / 10 ≤ g 1 := by
  let M : ℝ := |g 0 - 4| + |g 1 + 17 / 10| + 1
  have hM : 1 ≤ M := by
    dsimp only [M]; linarith [abs_nonneg (g 0 - 4), abs_nonneg (g 1 + 17 / 10)]
  let t : ℝ := 1 / (10 * M)
  have htpos : 0 < t := by dsimp only [t]; positivity
  have ht_le : t ≤ 1 / 10 := by
    dsimp only [t]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hmem := sees_iff_lineMap.mp h (1 - t) ⟨by linarith, by linarith⟩
  have hdx : t * |g 0 - 4| < 1 / 10 := by
    dsimp only [t]
    rw [one_div_mul_eq_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
    dsimp only [M]; linarith [abs_nonneg (g 1 + 17 / 10)]
  have hdy : t * |g 1 + 17 / 10| < 1 / 10 := by
    dsimp only [t]
    rw [one_div_mul_eq_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
    dsimp only [M]; linarith [abs_nonneg (g 0 - 4)]
  have hqx : AffineMap.lineMap g (pt 4 (-17 / 10)) (1 - t) 0 =
      4 + t * (g 0 - 4) := by
    rw [lineMap_zero, pt_zero]; ring
  have hqy : AffineMap.lineMap g (pt 4 (-17 / 10)) (1 - t) 1 =
      -17 / 10 + t * (g 1 + 17 / 10) := by
    rw [lineMap_one, pt_one]; ring
  have hx_bnd := abs_lt.mp (by rwa [abs_mul, abs_of_pos htpos] : |t * (g 0 - 4)| < 1 / 10)
  have hy_bnd := abs_lt.mp (by rwa [abs_mul, abs_of_pos htpos] : |t * (g 1 + 17 / 10)| < 1 / 10)
  have hw := mem_repairedRegion_T4_wedge hmem (by linarith) (by linarith)
  rw [hqx, hqy] at hw
  exact ⟨by nlinarith, by nlinarith⟩

/-- No single guard can guard `polygonRegion repairedPolygon`. -/
theorem not_isGuardSet_singleton_repairedPolygon (g : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsGuardSet (polygonRegion repairedPolygon) {g} := by
  intro hg
  have ⟨g₁, hg₁, hsee₁⟩ := (isGuardSet_iff.mp hg).2 (pt (5 / 2) (21 / 2)) v3_mem_repairedRegion
  have ⟨g₂, hg₂, hsee₂⟩ := (isGuardSet_iff.mp hg).2 (pt 12 (63 / 10)) v12_mem_repairedRegion
  rw [mem_singleton_iff] at hg₁ hg₂
  subst hg₁ hg₂
  have h1 := (sees_v3_bounds hsee₁).1
  have h2 := (sees_v12_bounds hsee₂).2
  linarith

/-- Any guard set of `repairedPolygon` of size `≤ 2` has exact size 2, consisting of one guard `l`
on the upper-left guard segment `y = x + 8` (`-1/2 ≤ l 0 ≤ 5/2`) and one guard `t` on the
lower-right guard segment `y = x - 5.7` (`4 ≤ t 0 ≤ 12`). -/
theorem guard_segments_forced {G : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : G.card ≤ 2)
    (hG : IsGuardSet (polygonRegion repairedPolygon) (G : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ l t : EuclideanSpace ℝ (Fin 2),
      (G : Set (EuclideanSpace ℝ (Fin 2))) = {l, t} ∧
      l 1 = l 0 + 8 ∧ -1 / 2 ≤ l 0 ∧ l 0 ≤ 5 / 2 ∧
      t 1 = t 0 - 57 / 10 ∧ 4 ≤ t 0 ∧ t 0 ≤ 12 := by
  have hG' := isGuardSet_iff.mp hG
  obtain ⟨l, hlG, hl_v3⟩ := hG'.2 (pt (5 / 2) (21 / 2)) v3_mem_repairedRegion
  obtain ⟨l', hl'G, hl'_v25⟩ := hG'.2 (pt (-1 / 2) (15 / 2)) v25_mem_repairedRegion
  obtain ⟨t, htG, ht_v12⟩ := hG'.2 (pt 12 (63 / 10)) v12_mem_repairedRegion
  obtain ⟨t', ht'G, ht'_v21⟩ := hG'.2 (pt 4 (-17 / 10)) v21_mem_repairedRegion
  have hl_b := sees_v3_bounds hl_v3
  have hl'_b := sees_v25_bounds hl'_v25
  have ht_b := sees_v12_bounds ht_v12
  have ht'_b := sees_v21_bounds ht'_v21
  have hne : l ≠ t := by intro heq; subst heq; linarith
  have hsub : ({l, t} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ G := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa using ‹_›
  have hpair_card : ({l, t} : Finset (EuclideanSpace ℝ (Fin 2))).card = 2 :=
    Finset.card_pair hne
  have hGeq : G = {l, t} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hl'eq : l' = l := by
    have : l' ∈ ({l, t} : Finset _) := hGeq ▸ hl'G
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · rfl
    · exfalso; linarith
  have ht'eq : t' = t := by
    have : t' ∈ ({l, t} : Finset _) := hGeq ▸ ht'G
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exfalso; linarith
    · rfl
  rw [hl'eq] at hl'_b
  rw [ht'eq] at ht'_b
  have hl_reg := mem_repairedRegion_bounds (hG'.1 hlG)
  have ht_reg := mem_repairedRegion_bounds (hG'.1 htG)
  refine ⟨l, t, ?_, by linarith, hl_reg.1, hl_b.1, by linarith, ht'_b.1, ht_reg.2.1⟩
  rw [hGeq]
  simp

/-! ### Step U2: Forcing `6 < t 0` via vertex `v₁₃ = (12, 624712/107175)` -/

private lemma xt_gt_six {l t : EuclideanSpace ℝ (Fin 2)}
    (hG : IsGuardSet (polygonRegion repairedPolygon) {l, t})
    (hl_line : l 1 = l 0 + 8) (hl_lo : -1 / 2 ≤ l 0) (hl_hi : l 0 ≤ 5 / 2)
    (ht_line : t 1 = t 0 - 57 / 10) :
    6 < t 0 := by
  have hv13 : pt 12 (rightWallY 12) ∈ polygonRegion repairedPolygon :=
    mem_repairedRegion_rightWall (by norm_num) (by norm_num)
  obtain ⟨g, hg, hsee⟩ := (isGuardSet_iff.mp hG).2 _ hv13
  rcases hg with hg | hg
  · rw [hg] at hsee
    exfalso
    have hd : 0 < 12 - l 0 := by linarith
    let s : ℝ := (101 / 10 - l 0) / (12 - l 0)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hd.le
    have hs1 : s ≤ 1 := (div_le_one hd).mpr (by linarith)
    have hmem := sees_iff_lineMap.mp hsee s ⟨hs0, hs1⟩
    have hqx : AffineMap.lineMap l (pt 12 (rightWallY 12)) s 0 = 101 / 10 := by
      rw [lineMap_zero, pt_zero]; dsimp only [s]; field_simp [hd.ne']; ring
    have hqy : 6 < AffineMap.lineMap l (pt 12 (rightWallY 12)) s 1 := by
      rw [lineMap_one, pt_one, rightWallY_eq]
      dsimp only [s]
      rw [← sub_pos]
      have hnum : 0 < (19 / 10) * (l 0 + 2) +
          (101 / 10 - l 0) * ((33669 / 35725 : ℝ) * 12 + -587372 / 107175 - 6) := by linarith
      have heq : (1 - (101 / 10 - l 0) / (12 - l 0)) * l 1 +
          (101 / 10 - l 0) / (12 - l 0) * ((33669 / 35725 : ℝ) * 12 + -587372 / 107175) - 6 =
          ((19 / 10) * (l 0 + 2) +
          (101 / 10 - l 0) * ((33669 / 35725 : ℝ) * 12 + -587372 / 107175 - 6)) / (12 - l 0) := by
        field_simp [hd.ne']; rw [hl_line]; ring
      rw [heq]
      exact div_pos hnum hd
    have := mem_repairedRegion_of_x_in_Ioo_10_117 hmem (by linarith) (by linarith)
    linarith
  · rw [hg] at hsee
    by_contra hle
    push Not at hle
    have hd : 0 < 12 - t 0 := by linarith
    let s : ℝ := (1001 / 100 - t 0) / (12 - t 0)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hd.le
    have hs1 : s ≤ 1 := (div_le_one hd).mpr (by linarith)
    have hmem := sees_iff_lineMap.mp hsee s ⟨hs0, hs1⟩
    have hqx : AffineMap.lineMap t (pt 12 (rightWallY 12)) s 0 = 1001 / 100 := by
      rw [lineMap_zero, pt_zero]; dsimp only [s]; field_simp [hd.ne']; ring
    have hqy : AffineMap.lineMap t (pt 12 (rightWallY 12)) s 1 < 4 := by
      rw [lineMap_one, pt_one, rightWallY_eq]
      dsimp only [s]
      rw [← sub_pos]
      have hnum : 0 < -((199 / 100) * (t 0 - 97 / 10) +
          (1001 / 100 - t 0) * ((33669 / 35725 : ℝ) * 12 + -587372 / 107175 - 4)) := by linarith
      have heq : 4 - ((1 - (1001 / 100 - t 0) / (12 - t 0)) * t 1 +
          (1001 / 100 - t 0) / (12 - t 0) * ((33669 / 35725 : ℝ) * 12 + -587372 / 107175)) =
          (-((199 / 100) * (t 0 - 97 / 10) +
          (1001 / 100 - t 0) * ((33669 / 35725 : ℝ) * 12 + -587372 / 107175 - 4))) /
          (12 - t 0) := by
        field_simp [hd.ne']; rw [ht_line]; ring
      rw [heq]
      exact div_pos hnum hd
    have := mem_repairedRegion_of_x_gt_ten hmem (by linarith)
    linarith

/-! ### Portal-violation obstruction lemmas for pockets `Q₁`, `Q₂`, `Q₃` -/

private lemma not_sees_top_left {l : EuclideanSpace ℝ (Fin 2)} {x : ℝ}
    (hl_line : l 1 = l 0 + 8) (hl_hi : l 0 ≤ 2)
    (hx1 : 4 ≤ x) (hx2 : x ≤ 6)
    (hviol : (2 - l 0) * (x - 4) < (4 - l 0) * (topWallY x - 10)) :
    ¬ Sees (polygonRegion repairedPolygon) l (pt x (topWallY x)) := by
  intro hsee
  have hd : 0 < x - l 0 := by linarith
  let t4 : ℝ := (4 - l 0) / (x - l 0)
  have ht4_pos : 0 < t4 := div_pos (by linarith) hd
  have ht4_le : t4 ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hqx4 : AffineMap.lineMap l (pt x (topWallY x)) t4 0 = 4 := by
    rw [lineMap_zero, pt_zero]; dsimp only [t4]; field_simp [hd.ne']; ring
  let y4 : ℝ := AffineMap.lineMap l (pt x (topWallY x)) t4 1
  have hy4_gt : 10 < y4 := by
    dsimp only [y4, t4]
    rw [lineMap_one, pt_one, ← sub_pos]
    have heq : (1 - (4 - l 0) / (x - l 0)) * l 1 + (4 - l 0) / (x - l 0) * topWallY x - 10 =
        ((4 - l 0) * (topWallY x - 10) - (2 - l 0) * (x - 4)) / (x - l 0) := by
      field_simp [hd.ne']; rw [hl_line]; ring
    rw [heq]
    exact div_pos (by linarith) hd
  have hslope_y : 0 < topWallY x - l 1 := by rw [topWallY_eq]; linarith
  let eps : ℝ := min (t4 / 2) (min (1 / (2 * (x - l 0))) ((y4 - 10) / (2 * (topWallY x - l 1))))
  have heps_pos : 0 < eps := by
    dsimp only [eps]
    exact lt_min (by linarith) (lt_min (div_pos one_pos (by linarith))
      (div_pos (by linarith) (by linarith)))
  have heps_t4 : eps ≤ t4 / 2 := min_le_left _ _
  have heps_x : eps ≤ 1 / (2 * (x - l 0)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have heps_y : eps ≤ (y4 - 10) / (2 * (topWallY x - l 1)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hmem := sees_iff_lineMap.mp hsee (t4 - eps) ⟨by linarith, by linarith⟩
  have hqx_eq : AffineMap.lineMap l (pt x (topWallY x)) (t4 - eps) 0 = 4 - eps * (x - l 0) := by
    have : AffineMap.lineMap l (pt x (topWallY x)) (t4 - eps) 0 =
        AffineMap.lineMap l (pt x (topWallY x)) t4 0 - eps * (x - l 0) := by
      rw [lineMap_zero, lineMap_zero, pt_zero]; ring
    rw [this, hqx4]
  have hqy_eq : AffineMap.lineMap l (pt x (topWallY x)) (t4 - eps) 1 =
      y4 - eps * (topWallY x - l 1) := by
    dsimp only [y4]; rw [lineMap_one, lineMap_one, pt_one]; ring
  have hx_lo : 5 / 2 < 4 - eps * (x - l 0) := by
    have hmul : eps * (x - l 0) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right heps_x hd.le
      have hsimp : 1 / (2 * (x - l 0)) * (x - l 0) = 1 / 2 := by field_simp [hd.ne']
      linarith
    linarith
  have hx_hi : 4 - eps * (x - l 0) < 4 := by nlinarith
  have hy_gt : 10 < y4 - eps * (topWallY x - l 1) := by
    have hmul : eps * (topWallY x - l 1) ≤ (y4 - 10) / 2 := by
      have := mul_le_mul_of_nonneg_right heps_y hslope_y.le
      have hsimp : (y4 - 10) / (2 * (topWallY x - l 1)) * (topWallY x - l 1) = (y4 - 10) / 2 := by
        field_simp [hslope_y.ne']
      linarith
    linarith
  have := mem_repairedRegion_of_x_in_Ioo_25_4 hmem (by linarith) (by linarith)
  linarith

private lemma not_sees_top_right {t : EuclideanSpace ℝ (Fin 2)} {x : ℝ}
    (ht_line : t 1 = t 0 - 57 / 10) (ht_lo : 6 < t 0) (ht_hi : t 0 ≤ 12)
    (hx2 : x ≤ 6)
    (hviol : (10 - t 1) * (6 - x) < (t 0 - 6) * (topWallY x - 10)) :
    ¬ Sees (polygonRegion repairedPolygon) t (pt x (topWallY x)) := by
  intro hsee
  have hd : 0 < t 0 - x := by linarith
  let t6 : ℝ := (t 0 - 6) / (t 0 - x)
  have ht6_pos : 0 < t6 := div_pos (by linarith) hd
  have ht6_le : t6 ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hqx6 : AffineMap.lineMap t (pt x (topWallY x)) t6 0 = 6 := by
    rw [lineMap_zero, pt_zero]; dsimp only [t6]; field_simp [hd.ne']; ring
  let y6 : ℝ := AffineMap.lineMap t (pt x (topWallY x)) t6 1
  have hy6_gt : 10 < y6 := by
    dsimp only [y6, t6]
    rw [lineMap_one, pt_one, ← sub_pos]
    have heq : (1 - (t 0 - 6) / (t 0 - x)) * t 1 + (t 0 - 6) / (t 0 - x) * topWallY x - 10 =
        ((t 0 - 6) * (topWallY x - 10) - (10 - t 1) * (6 - x)) / (t 0 - x) := by
      field_simp [hd.ne']; ring
    rw [heq]
    exact div_pos (by linarith) hd
  have hslope_y : 0 < topWallY x - t 1 := by rw [topWallY_eq]; linarith
  let eps : ℝ := min (t6 / 2) ((y6 - 10) / (2 * (topWallY x - t 1)))
  have heps_pos : 0 < eps := by
    dsimp only [eps]
    exact lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have heps_t6 : eps ≤ t6 / 2 := min_le_left _ _
  have heps_y : eps ≤ (y6 - 10) / (2 * (topWallY x - t 1)) := min_le_right _ _
  have hmem := sees_iff_lineMap.mp hsee (t6 - eps) ⟨by linarith, by linarith⟩
  have hqx_eq : AffineMap.lineMap t (pt x (topWallY x)) (t6 - eps) 0 = 6 + eps * (t 0 - x) := by
    have : AffineMap.lineMap t (pt x (topWallY x)) (t6 - eps) 0 =
        AffineMap.lineMap t (pt x (topWallY x)) t6 0 + eps * (t 0 - x) := by
      rw [lineMap_zero, lineMap_zero, pt_zero]; ring
    rw [this, hqx6]
  have hqy_eq : AffineMap.lineMap t (pt x (topWallY x)) (t6 - eps) 1 =
      y6 - eps * (topWallY x - t 1) := by
    dsimp only [y6]; rw [lineMap_one, lineMap_one, pt_one]; ring
  have hy_gt : 10 < y6 - eps * (topWallY x - t 1) := by
    have hmul : eps * (topWallY x - t 1) ≤ (y6 - 10) / 2 := by
      have := mul_le_mul_of_nonneg_right heps_y hslope_y.le
      have hsimp : (y6 - 10) / (2 * (topWallY x - t 1)) * (topWallY x - t 1) = (y6 - 10) / 2 := by
        field_simp [hslope_y.ne']
      linarith
    linarith
  have := mem_repairedRegion_of_x_gt_six hmem (by nlinarith)
  linarith

private lemma not_sees_right_upper {l : EuclideanSpace ℝ (Fin 2)} {x : ℝ}
    (hl_line : l 1 = l 0 + 8) (hl_lo : 0 ≤ l 0) (hl_hi : l 0 ≤ 2)
    (hx1 : 1016072 / 101007 ≤ x) (hx2 : x ≤ 12)
    (hviol : (10 - l 0) * (6 - rightWallY x) < (l 1 - 6) * (x - 10)) :
    ¬ Sees (polygonRegion repairedPolygon) l (pt x (rightWallY x)) := by
  intro hsee
  have hd : 0 < x - l 0 := by linarith
  let t10 : ℝ := (10 - l 0) / (x - l 0)
  have ht10_pos : 0 < t10 := div_pos (by linarith) hd
  have ht10_lt : t10 < 1 := (div_lt_one hd).mpr (by linarith)
  have hqx10 : AffineMap.lineMap l (pt x (rightWallY x)) t10 0 = 10 := by
    rw [lineMap_zero, pt_zero]; dsimp only [t10]; field_simp [hd.ne']; ring
  let y10 : ℝ := AffineMap.lineMap l (pt x (rightWallY x)) t10 1
  have hy10_gt : 6 < y10 := by
    dsimp only [y10, t10]
    rw [lineMap_one, pt_one, ← sub_pos]
    have heq : (1 - (10 - l 0) / (x - l 0)) * l 1 + (10 - l 0) / (x - l 0) * rightWallY x - 6 =
        ((l 1 - 6) * (x - 10) - (10 - l 0) * (6 - rightWallY x)) / (x - l 0) := by
      field_simp [hd.ne']; ring
    rw [heq]
    exact div_pos (by linarith) hd
  have hslope_y : 0 < l 1 - rightWallY x := by rw [rightWallY_eq]; linarith
  let eps : ℝ := min ((1 - t10) / 2)
    (min (1 / (2 * (x - l 0))) ((y10 - 6) / (2 * (l 1 - rightWallY x))))
  have heps_pos : 0 < eps := by
    dsimp only [eps]
    exact lt_min (by linarith) (lt_min (div_pos one_pos (by linarith))
      (div_pos (by linarith) (by linarith)))
  have heps_1 : eps ≤ (1 - t10) / 2 := min_le_left _ _
  have heps_x : eps ≤ 1 / (2 * (x - l 0)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have heps_y : eps ≤ (y10 - 6) / (2 * (l 1 - rightWallY x)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hmem := sees_iff_lineMap.mp hsee (t10 + eps) ⟨by linarith, by linarith⟩
  have hqx_eq : AffineMap.lineMap l (pt x (rightWallY x)) (t10 + eps) 0 =
      10 + eps * (x - l 0) := by
    have : AffineMap.lineMap l (pt x (rightWallY x)) (t10 + eps) 0 =
        AffineMap.lineMap l (pt x (rightWallY x)) t10 0 + eps * (x - l 0) := by
      rw [lineMap_zero, lineMap_zero, pt_zero]; ring
    rw [this, hqx10]
  have hqy_eq : AffineMap.lineMap l (pt x (rightWallY x)) (t10 + eps) 1 =
      y10 - eps * (l 1 - rightWallY x) := by
    dsimp only [y10]; rw [lineMap_one, lineMap_one, pt_one]; ring
  have hx_hi : 10 + eps * (x - l 0) < 117 / 10 := by
    have hmul : eps * (x - l 0) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right heps_x hd.le
      have hsimp : 1 / (2 * (x - l 0)) * (x - l 0) = 1 / 2 := by field_simp [hd.ne']
      linarith
    linarith
  have hy_gt : 6 < y10 - eps * (l 1 - rightWallY x) := by
    have hmul : eps * (l 1 - rightWallY x) ≤ (y10 - 6) / 2 := by
      have := mul_le_mul_of_nonneg_right heps_y hslope_y.le
      have hsimp : (y10 - 6) / (2 * (l 1 - rightWallY x)) * (l 1 - rightWallY x) =
          (y10 - 6) / 2 := by field_simp [hslope_y.ne']
      linarith
    linarith
  have := mem_repairedRegion_of_x_in_Ioo_10_117 hmem (by nlinarith) (by linarith)
  linarith

private lemma not_sees_right_lower {t : EuclideanSpace ℝ (Fin 2)} {x : ℝ}
    (ht_hi : t 0 < 10)
    (hx1 : 1016072 / 101007 ≤ x)
    (hviol : (10 - t 0) * (rightWallY x - 4) < (4 - t 1) * (x - 10)) :
    ¬ Sees (polygonRegion repairedPolygon) t (pt x (rightWallY x)) := by
  intro hsee
  have hd : 0 < x - t 0 := by linarith
  let t10 : ℝ := (10 - t 0) / (x - t 0)
  have ht10_pos : 0 < t10 := div_pos (by linarith) hd
  have ht10_lt : t10 < 1 := (div_lt_one hd).mpr (by linarith)
  have hqx10 : AffineMap.lineMap t (pt x (rightWallY x)) t10 0 = 10 := by
    rw [lineMap_zero, pt_zero]; dsimp only [t10]; field_simp [hd.ne']; ring
  let y10 : ℝ := AffineMap.lineMap t (pt x (rightWallY x)) t10 1
  have hy10_lt : y10 < 4 := by
    dsimp only [y10, t10]
    rw [lineMap_one, pt_one, ← sub_pos]
    have heq : 4 - ((1 - (10 - t 0) / (x - t 0)) * t 1 +
        (10 - t 0) / (x - t 0) * rightWallY x) =
        ((4 - t 1) * (x - 10) - (10 - t 0) * (rightWallY x - 4)) / (x - t 0) := by
      field_simp [hd.ne']; ring
    rw [heq]
    exact div_pos (by linarith) hd
  have hslope_pos : 0 < |rightWallY x - t 1| + 1 := by linarith [abs_nonneg (rightWallY x - t 1)]
  let eps : ℝ := min ((1 - t10) / 2) ((4 - y10) / (2 * (|rightWallY x - t 1| + 1)))
  have heps_pos : 0 < eps := by
    dsimp only [eps]
    exact lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have heps_1 : eps ≤ (1 - t10) / 2 := min_le_left _ _
  have heps_y : eps ≤ (4 - y10) / (2 * (|rightWallY x - t 1| + 1)) := min_le_right _ _
  have hmem := sees_iff_lineMap.mp hsee (t10 + eps) ⟨by linarith, by linarith⟩
  have hqx_eq : AffineMap.lineMap t (pt x (rightWallY x)) (t10 + eps) 0 =
      10 + eps * (x - t 0) := by
    have : AffineMap.lineMap t (pt x (rightWallY x)) (t10 + eps) 0 =
        AffineMap.lineMap t (pt x (rightWallY x)) t10 0 + eps * (x - t 0) := by
      rw [lineMap_zero, lineMap_zero, pt_zero]; ring
    rw [this, hqx10]
  have hqy_eq : AffineMap.lineMap t (pt x (rightWallY x)) (t10 + eps) 1 =
      y10 + eps * (rightWallY x - t 1) := by
    dsimp only [y10]; rw [lineMap_one, lineMap_one, pt_one]; ring
  have hy_lt : y10 + eps * (rightWallY x - t 1) < 4 := by
    have hmul : eps * (|rightWallY x - t 1| + 1) ≤ (4 - y10) / 2 := by
      have := mul_le_mul_of_nonneg_right heps_y hslope_pos.le
      have hsimp : (4 - y10) / (2 * (|rightWallY x - t 1| + 1)) * (|rightWallY x - t 1| + 1) =
          (4 - y10) / 2 := by field_simp [hslope_pos.ne']
      linarith
    have hle : rightWallY x - t 1 ≤ |rightWallY x - t 1| + 1 := by
      linarith [le_abs_self (rightWallY x - t 1)]
    nlinarith
  have := mem_repairedRegion_of_x_gt_ten hmem (by nlinarith)
  linarith

private lemma not_sees_bottom_left {l : EuclideanSpace ℝ (Fin 2)} {x : ℝ}
    (hl_line : l 1 = l 0 + 8) (hl_lo : 0 ≤ l 0) (hl_hi : l 0 ≤ 2)
    (hx1 : 9 / 2 ≤ x) (hx2 : x ≤ 6)
    (hviol : l 1 * (x - 4) < (4 - l 0) * (-bottomWallY x)) :
    ¬ Sees (polygonRegion repairedPolygon) l (pt x (bottomWallY x)) := by
  intro hsee
  have hd : 0 < x - l 0 := by linarith
  let t4 : ℝ := (4 - l 0) / (x - l 0)
  have ht4_pos : 0 < t4 := div_pos (by linarith) hd
  have ht4_lt : t4 < 1 := (div_lt_one hd).mpr (by linarith)
  have hqx4 : AffineMap.lineMap l (pt x (bottomWallY x)) t4 0 = 4 := by
    rw [lineMap_zero, pt_zero]; dsimp only [t4]; field_simp [hd.ne']; ring
  let y4 : ℝ := AffineMap.lineMap l (pt x (bottomWallY x)) t4 1
  have hy4_lt : y4 < 0 := by
    dsimp only [y4, t4]
    rw [lineMap_one, pt_one, ← sub_pos]
    have heq : 0 - ((1 - (4 - l 0) / (x - l 0)) * l 1 +
        (4 - l 0) / (x - l 0) * bottomWallY x) =
        ((4 - l 0) * (-bottomWallY x) - l 1 * (x - 4)) / (x - l 0) := by
      field_simp [hd.ne']; ring
    rw [heq]
    exact div_pos (by linarith) hd
  have hslope_y : 0 < l 1 - bottomWallY x := by rw [bottomWallY_eq]; linarith
  let eps : ℝ := min (t4 / 2) ((-y4) / (2 * (l 1 - bottomWallY x)))
  have heps_pos : 0 < eps := by
    dsimp only [eps]
    exact lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have heps_t4 : eps ≤ t4 / 2 := min_le_left _ _
  have heps_y : eps ≤ (-y4) / (2 * (l 1 - bottomWallY x)) := min_le_right _ _
  have hmem := sees_iff_lineMap.mp hsee (t4 - eps) ⟨by linarith, by linarith⟩
  have hqx_eq : AffineMap.lineMap l (pt x (bottomWallY x)) (t4 - eps) 0 =
      4 - eps * (x - l 0) := by
    have : AffineMap.lineMap l (pt x (bottomWallY x)) (t4 - eps) 0 =
        AffineMap.lineMap l (pt x (bottomWallY x)) t4 0 - eps * (x - l 0) := by
      rw [lineMap_zero, lineMap_zero, pt_zero]; ring
    rw [this, hqx4]
  have hqy_eq : AffineMap.lineMap l (pt x (bottomWallY x)) (t4 - eps) 1 =
      y4 + eps * (l 1 - bottomWallY x) := by
    dsimp only [y4]; rw [lineMap_one, lineMap_one, pt_one]; ring
  have hy_lt : y4 + eps * (l 1 - bottomWallY x) < 0 := by
    have hmul : eps * (l 1 - bottomWallY x) ≤ (-y4) / 2 := by
      have := mul_le_mul_of_nonneg_right heps_y hslope_y.le
      have hsimp : (-y4) / (2 * (l 1 - bottomWallY x)) * (l 1 - bottomWallY x) = (-y4) / 2 := by
        field_simp [hslope_y.ne']
      linarith
    linarith
  have := mem_repairedRegion_of_x_lt_four hmem (by nlinarith)
  linarith

private lemma not_sees_bottom_right {t : EuclideanSpace ℝ (Fin 2)} {x : ℝ}
    (ht_line : t 1 = t 0 - 57 / 10) (ht_lo : 6 < t 0)
    (hx2 : x ≤ 6)
    (hviol : t 1 * (6 - x) < (t 0 - 6) * (-bottomWallY x)) :
    ¬ Sees (polygonRegion repairedPolygon) t (pt x (bottomWallY x)) := by
  intro hsee
  have hd : 0 < t 0 - x := by linarith
  let t6 : ℝ := (t 0 - 6) / (t 0 - x)
  have ht6_pos : 0 < t6 := div_pos (by linarith) hd
  have ht6_le : t6 ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hqx6 : AffineMap.lineMap t (pt x (bottomWallY x)) t6 0 = 6 := by
    rw [lineMap_zero, pt_zero]; dsimp only [t6]; field_simp [hd.ne']; ring
  let y6 : ℝ := AffineMap.lineMap t (pt x (bottomWallY x)) t6 1
  have hy6_lt : y6 < 0 := by
    dsimp only [y6, t6]
    rw [lineMap_one, pt_one, ← sub_pos]
    have heq : 0 - ((1 - (t 0 - 6) / (t 0 - x)) * t 1 +
        (t 0 - 6) / (t 0 - x) * bottomWallY x) =
        ((t 0 - 6) * (-bottomWallY x) - t 1 * (6 - x)) / (t 0 - x) := by
      field_simp [hd.ne']; ring
    rw [heq]
    exact div_pos (by linarith) hd
  have hslope_y : 0 < t 1 - bottomWallY x := by rw [bottomWallY_eq]; linarith
  let eps : ℝ := min (t6 / 2) ((-y6) / (2 * (t 1 - bottomWallY x)))
  have heps_pos : 0 < eps := by
    dsimp only [eps]
    exact lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have heps_t6 : eps ≤ t6 / 2 := min_le_left _ _
  have heps_y : eps ≤ (-y6) / (2 * (t 1 - bottomWallY x)) := min_le_right _ _
  have hmem := sees_iff_lineMap.mp hsee (t6 - eps) ⟨by linarith, by linarith⟩
  have hqx_eq : AffineMap.lineMap t (pt x (bottomWallY x)) (t6 - eps) 0 =
      6 + eps * (t 0 - x) := by
    have : AffineMap.lineMap t (pt x (bottomWallY x)) (t6 - eps) 0 =
        AffineMap.lineMap t (pt x (bottomWallY x)) t6 0 + eps * (t 0 - x) := by
      rw [lineMap_zero, lineMap_zero, pt_zero]; ring
    rw [this, hqx6]
  have hqy_eq : AffineMap.lineMap t (pt x (bottomWallY x)) (t6 - eps) 1 =
      y6 + eps * (t 1 - bottomWallY x) := by
    dsimp only [y6]; rw [lineMap_one, lineMap_one, pt_one]; ring
  have hy_lt : y6 + eps * (t 1 - bottomWallY x) < 0 := by
    have hmul : eps * (t 1 - bottomWallY x) ≤ (-y6) / 2 := by
      have := mul_le_mul_of_nonneg_right heps_y hslope_y.le
      have hsimp : (-y6) / (2 * (t 1 - bottomWallY x)) * (t 1 - bottomWallY x) = (-y6) / 2 := by
        field_simp [hslope_y.ne']
      linarith
    linarith
  have := mem_repairedRegion_of_x_gt_six_y_nonneg hmem (by nlinarith)
  linarith

/-! ### Step U3: Forcing `0 ≤ l 0 < 10539 / 9974` (`main.tex:650–667`) -/

private lemma xl_bounds {l t : EuclideanSpace ℝ (Fin 2)}
    (hG : IsGuardSet (polygonRegion repairedPolygon) {l, t})
    (hl_line : l 1 = l 0 + 8) (hl_lo : -1 / 2 ≤ l 0) (hl_hi : l 0 ≤ 5 / 2)
    (ht_line : t 1 = t 0 - 57 / 10) (ht_lo : 6 < t 0) (ht_hi : t 0 ≤ 12) :
    0 ≤ l 0 ∧ l 0 < 10539 / 9974 := by
  have hxl_nonneg : 0 ≤ l 0 := by
    by_contra hneg
    push Not at hneg
    have hv7 : pt 6 (topWallY 6) ∈ polygonRegion repairedPolygon :=
      mem_repairedRegion_topWall (by norm_num) (by norm_num)
    obtain ⟨g, hg, hsee⟩ := (isGuardSet_iff.mp hG).2 _ hv7
    rcases hg with hg | hg
    · rw [hg] at hsee
      have hd : 0 < 6 - l 0 := by linarith
      let s : ℝ := (-l 0) / (2 * (6 - l 0))
      have hspos : 0 < s := div_pos (by linarith) (by linarith)
      have hsle : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hmem := sees_iff_lineMap.mp hsee s ⟨hspos.le, hsle⟩
      have hqx : AffineMap.lineMap l (pt 6 (topWallY 6)) s 0 = l 0 / 2 := by
        rw [lineMap_zero, pt_zero]; dsimp only [s]; field_simp [hd.ne']; ring
      have hdiff : AffineMap.lineMap l (pt 6 (topWallY 6)) s 1 -
          (AffineMap.lineMap l (pt 6 (topWallY 6)) s 0 + 8) =
          s * (topWallY 6 - 14) := by
        rw [lineMap_zero, lineMap_one, pt_zero, pt_one, hl_line]; ring
      have hlo := mem_repairedRegion_of_x_lt_zero hmem (by linarith)
      rw [topWallY_eq] at hdiff hlo
      nlinarith
    · rw [hg] at hsee
      exact not_sees_top_right ht_line ht_lo ht_hi (by norm_num)
        (by rw [topWallY_eq]; nlinarith) hsee
  refine ⟨hxl_nonneg, ?_⟩
  by_contra hge
  push Not at hge
  have hty_lt : t 1 < 10 := by linarith
  have hw6_gt : 0 < topWallY 6 - 10 := by rw [topWallY_eq]; norm_num
  let delta : ℝ := min (1 / 2) ((t 0 - 6) * (topWallY 6 - 10) / (2 * (10 - t 1)))
  have hdp : 0 < delta :=
    lt_min (by norm_num) (div_pos (mul_pos (by linarith) hw6_gt) (by linarith))
  have hd_half : delta ≤ 1 / 2 := min_le_left _ _
  have hd_t : delta ≤ (t 0 - 6) * (topWallY 6 - 10) / (2 * (10 - t 1)) := min_le_right _ _
  have hp_mem : pt (6 - delta) (topWallY (6 - delta)) ∈ polygonRegion repairedPolygon :=
    mem_repairedRegion_topWall (by linarith) (by linarith)
  obtain ⟨g, hg, hsee⟩ := (isGuardSet_iff.mp hG).2 _ hp_mem
  rcases hg with hg | hg
  · rw [hg] at hsee
    by_cases hl2 : l 0 ≤ 2
    · refine not_sees_top_left hl_line hl2 (by linarith) (by linarith) ?_ hsee
      rw [topWallY_eq]
      nlinarith
    · push Not at hl2
      have hd : 0 < (6 - delta) - l 0 := by linarith
      let s : ℝ := (3 - l 0) / ((6 - delta) - l 0)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) hd.le
      have hs1 : s ≤ 1 := (div_le_one hd).mpr (by linarith)
      have hmem := sees_iff_lineMap.mp hsee s ⟨hs0, hs1⟩
      have hqx : AffineMap.lineMap l (pt (6 - delta) (topWallY (6 - delta))) s 0 = 3 := by
        rw [lineMap_zero, pt_zero]; dsimp only [s]; field_simp [hd.ne']; ring
      have hqy : 10 < AffineMap.lineMap l (pt (6 - delta) (topWallY (6 - delta))) s 1 := by
        rw [lineMap_one, pt_one, topWallY_eq]
        nlinarith
      have := mem_repairedRegion_of_x_in_Ioo_25_4 hmem (by linarith) (by linarith)
      linarith
  · rw [hg] at hsee
    refine not_sees_top_right ht_line ht_lo ht_hi (by linarith) ?_ hsee
    have hmul : delta * (10 - t 1) ≤ (t 0 - 6) * (topWallY 6 - 10) / 2 := by
      have := mul_le_mul_of_nonneg_right hd_t (by linarith : 0 ≤ 10 - t 1)
      have hsimp : (t 0 - 6) * (topWallY 6 - 10) / (2 * (10 - t 1)) * (10 - t 1) =
          (t 0 - 6) * (topWallY 6 - 10) / 2 := by field_simp [(by linarith : 10 - t 1 ≠ 0)]
      linarith
    have hwall : topWallY 6 < topWallY (6 - delta) := by rw [topWallY_eq, topWallY_eq]; linarith
    nlinarith

/-! ### Step U4: The three Möbius inequalities (Equations (6.1)–(6.3), `main.tex:640–642`) -/

/-- Equation (6.1): `(9950 - 5460 * l 0) * t 0 ≤ 70239 - 42734 * l 0`. -/
private lemma ineq_top_pocket {l t : EuclideanSpace ℝ (Fin 2)}
    (hG : IsGuardSet (polygonRegion repairedPolygon) {l, t})
    (hl_line : l 1 = l 0 + 8) (hl_hi : l 0 < 10539 / 9974)
    (ht_line : t 1 = t 0 - 57 / 10) (ht_lo : 6 < t 0) (ht_hi : t 0 ≤ 12) :
    (9950 - 5460 * l 0) * t 0 ≤ 70239 - 42734 * l 0 := by
  by_contra hgt
  push Not at hgt
  let d1 : ℝ := 29357 * (2 - l 0) + 76567 * (4 - l 0)
  have hd1 : 0 < d1 := by dsimp only [d1]; linarith
  let x1 : ℝ := (4 * 29357 * (2 - l 0) + 478220 * (4 - l 0)) / d1
  have hx1_gt4 : 4 < x1 := by
    dsimp only [x1]
    rw [lt_div_iff₀ hd1]; dsimp only [d1]; linarith
  have hx1_lt6 : x1 < 6 := by
    dsimp only [x1]
    rw [div_lt_iff₀ hd1]; dsimp only [d1]; linarith
  have hcolL : (2 - l 0) * (x1 - 4) = (4 - l 0) * (topWallY x1 - 10) := by
    dsimp only [x1]; rw [topWallY_eq]; field_simp [hd1.ne']; dsimp only [d1]; ring
  let gap : ℝ := (t 0 - 6) * (topWallY x1 - 10) - (10 - t 1) * (6 - x1)
  have hgap : 0 < gap := by
    have hident : gap =
        (194 / 5 : ℝ) * ((9950 - 5460 * l 0) * t 0 - (70239 - 42734 * l 0)) / d1 := by
      dsimp only [gap, x1]; rw [topWallY_eq, ht_line]; field_simp [hd1.ne']; dsimp only [d1]; ring
    rw [hident]
    exact div_pos (by linarith) hd1
  let K : ℝ := (t 0 - 6) * (76567 / 29357 : ℝ) + (10 - t 1)
  have hK : 0 < K := by dsimp only [K]; linarith
  let delta : ℝ := min ((x1 - 4) / 2) (gap / (2 * K))
  have hdp : 0 < delta := lt_min (by linarith) (div_pos hgap (by linarith))
  have hd_x : delta ≤ (x1 - 4) / 2 := min_le_left _ _
  have hd_g : delta ≤ gap / (2 * K) := min_le_right _ _
  have hp_mem : pt (x1 - delta) (topWallY (x1 - delta)) ∈ polygonRegion repairedPolygon :=
    mem_repairedRegion_topWall (by linarith) (by linarith)
  obtain ⟨g, hg, hsee⟩ := (isGuardSet_iff.mp hG).2 _ hp_mem
  rcases hg with hg | hg
  · rw [hg] at hsee
    refine not_sees_top_left hl_line (by linarith) (by linarith) (by linarith) ?_ hsee
    have hwall : topWallY x1 < topWallY (x1 - delta) := by rw [topWallY_eq, topWallY_eq]; linarith
    nlinarith
  · rw [hg] at hsee
    refine not_sees_top_right ht_line ht_lo ht_hi (by linarith) ?_ hsee
    have hmul : delta * K ≤ gap / 2 := by
      have := mul_le_mul_of_nonneg_right hd_g hK.le
      have hsimp : gap / (2 * K) * K = gap / 2 := by field_simp [hK.ne']
      linarith
    have hdiff : (t 0 - 6) * (topWallY (x1 - delta) - 10) - (10 - t 1) * (6 - (x1 - delta)) =
        gap + delta * ((t 0 - 6) * (76567 / 29357 : ℝ) - (10 - t 1)) := by
      dsimp only [gap]; rw [topWallY_eq, topWallY_eq]; ring
    dsimp only [K] at hmul
    nlinarith

/-- Equation (6.2): `269330 - 11928 * l 0 ≤ (40705 - 2570 * l 0) * t 0`. -/
private lemma ineq_right_pocket {l t : EuclideanSpace ℝ (Fin 2)}
    (hG : IsGuardSet (polygonRegion repairedPolygon) {l, t})
    (hl_line : l 1 = l 0 + 8) (hl_lo : 0 ≤ l 0) (hl_hi : l 0 < 10539 / 9974)
    (ht_line : t 1 = t 0 - 57 / 10) (ht_lo : 6 < t 0) (ht_hi : t 0 < 10) :
    269330 - 11928 * l 0 ≤ (40705 - 2570 * l 0) * t 0 := by
  by_contra hgt
  push Not at hgt
  let d2 : ℝ := 107175 * (l 0 + 2) + 101007 * (10 - l 0)
  have hd2 : 0 < d2 := by dsimp only [d2]; linarith
  let x2 : ℝ := (10 * 107175 * (l 0 + 2) + 1230422 * (10 - l 0)) / d2
  have hx2_gt : 1016072 / 101007 < x2 := by
    dsimp only [x2]
    rw [lt_div_iff₀ hd2]; dsimp only [d2]; linarith
  have hx2_lt12 : x2 < 12 := by
    dsimp only [x2]
    rw [div_lt_iff₀ hd2]; dsimp only [d2]; linarith
  have hcolL : (10 - l 0) * (6 - rightWallY x2) = (l 1 - 6) * (x2 - 10) := by
    dsimp only [x2]; rw [rightWallY_eq, hl_line]; field_simp [hd2.ne']; dsimp only [d2]; ring
  let gap : ℝ := (4 - t 1) * (x2 - 10) - (10 - t 0) * (rightWallY x2 - 4)
  have hgap : 0 < gap := by
    have hident : gap =
        (24 / 5 : ℝ) * ((269330 - 11928 * l 0) - (40705 - 2570 * l 0) * t 0) / d2 := by
      dsimp only [gap, x2]; rw [rightWallY_eq, ht_line]; field_simp [hd2.ne']; dsimp only [d2]; ring
    rw [hident]
    exact div_pos (by linarith) hd2
  let K : ℝ := (10 - t 0) * (33669 / 35725 : ℝ) + |4 - t 1| + 1
  have hK : 0 < K := by dsimp only [K]; linarith [abs_nonneg (4 - t 1)]
  let delta : ℝ := min ((12 - x2) / 2) (gap / (2 * K))
  have hdp : 0 < delta := lt_min (by linarith) (div_pos hgap (by linarith))
  have hd_x : delta ≤ (12 - x2) / 2 := min_le_left _ _
  have hd_g : delta ≤ gap / (2 * K) := min_le_right _ _
  have hp_mem : pt (x2 + delta) (rightWallY (x2 + delta)) ∈ polygonRegion repairedPolygon :=
    mem_repairedRegion_rightWall (by linarith) (by linarith)
  obtain ⟨g, hg, hsee⟩ := (isGuardSet_iff.mp hG).2 _ hp_mem
  rcases hg with hg | hg
  · rw [hg] at hsee
    refine not_sees_right_upper hl_line hl_lo (by linarith) (by linarith) (by linarith) ?_ hsee
    have hwall : rightWallY x2 < rightWallY (x2 + delta) := by
      rw [rightWallY_eq, rightWallY_eq]; linarith
    nlinarith
  · rw [hg] at hsee
    refine not_sees_right_lower ht_hi (by linarith) ?_ hsee
    have hmul : delta * K ≤ gap / 2 := by
      have := mul_le_mul_of_nonneg_right hd_g hK.le
      have hsimp : gap / (2 * K) * K = gap / 2 := by field_simp [hK.ne']
      linarith
    have hdiff : (4 - t 1) * (x2 + delta - 10) - (10 - t 0) * (rightWallY (x2 + delta) - 4) =
        gap + delta * ((4 - t 1) - (10 - t 0) * (33669 / 35725 : ℝ)) := by
      dsimp only [gap]; rw [rightWallY_eq, rightWallY_eq]; ring
    have hcoef : -K ≤ (4 - t 1) - (10 - t 0) * (33669 / 35725 : ℝ) := by
      dsimp only [K]; linarith [neg_abs_le (4 - t 1)]
    nlinarith

/-- Equation (6.3): `(93450 - 4220 * l 0) * t 0 ≤ 616793 - 13538 * l 0`. -/
private lemma ineq_bottom_pocket {l t : EuclideanSpace ℝ (Fin 2)}
    (hG : IsGuardSet (polygonRegion repairedPolygon) {l, t})
    (hl_line : l 1 = l 0 + 8) (hl_lo : 0 ≤ l 0) (hl_hi : l 0 < 10539 / 9974)
    (ht_line : t 1 = t 0 - 57 / 10) (ht_lo : 6 < t 0) :
    (93450 - 4220 * l 0) * t 0 ≤ 616793 - 13538 * l 0 := by
  by_contra hgt
  push Not at hgt
  let d3 : ℝ := 34407 * (l 0 + 8) + 29343 * (4 - l 0)
  have hd3 : 0 < d3 := by dsimp only [d3]; linarith
  let x3 : ℝ := (4 * 34407 * (l 0 + 8) + 201500 * (4 - l 0)) / d3
  have hx3_gt : 9 / 2 < x3 := by
    dsimp only [x3]
    rw [lt_div_iff₀ hd3]; dsimp only [d3]; linarith
  have hx3_lt6 : x3 < 6 := by
    dsimp only [x3]
    rw [div_lt_iff₀ hd3]; dsimp only [d3]; linarith
  have hcolL : l 1 * (x3 - 4) = (4 - l 0) * (-bottomWallY x3) := by
    dsimp only [x3]; rw [bottomWallY_eq, hl_line]; field_simp [hd3.ne']; dsimp only [d3]; ring
  let gap : ℝ := (t 0 - 6) * (-bottomWallY x3) - t 1 * (6 - x3)
  have hgap : 0 < gap := by
    have hident : gap =
        (12 / 5 : ℝ) * ((93450 - 4220 * l 0) * t 0 - (616793 - 13538 * l 0)) / d3 := by
      dsimp only [gap, x3]; rw [bottomWallY_eq, ht_line]
      field_simp [hd3.ne']; dsimp only [d3]; ring
    rw [hident]
    exact div_pos (by linarith) hd3
  let K : ℝ := (t 0 - 6) * (9781 / 11469 : ℝ) + t 1 + 1
  have hK : 0 < K := by dsimp only [K]; linarith
  let delta : ℝ := min ((x3 - 9 / 2) / 2) (gap / (2 * K))
  have hdp : 0 < delta := lt_min (by linarith) (div_pos hgap (by linarith))
  have hd_x : delta ≤ (x3 - 9 / 2) / 2 := min_le_left _ _
  have hd_g : delta ≤ gap / (2 * K) := min_le_right _ _
  have hp_mem : pt (x3 - delta) (bottomWallY (x3 - delta)) ∈ polygonRegion repairedPolygon :=
    mem_repairedRegion_bottomWall (by linarith) (by linarith)
  obtain ⟨g, hg, hsee⟩ := (isGuardSet_iff.mp hG).2 _ hp_mem
  rcases hg with hg | hg
  · rw [hg] at hsee
    refine not_sees_bottom_left hl_line hl_lo (by linarith) (by linarith) (by linarith) ?_ hsee
    have hwall : bottomWallY (x3 - delta) < bottomWallY x3 := by
      rw [bottomWallY_eq, bottomWallY_eq]; linarith
    nlinarith
  · rw [hg] at hsee
    refine not_sees_bottom_right ht_line ht_lo (by linarith) ?_ hsee
    have hmul : delta * K ≤ gap / 2 := by
      have := mul_le_mul_of_nonneg_right hd_g hK.le
      have hsimp : gap / (2 * K) * K = gap / 2 := by field_simp [hK.ne']
      linarith
    have hdiff : (t 0 - 6) * (-bottomWallY (x3 - delta)) - t 1 * (6 - (x3 - delta)) =
        gap + delta * ((t 0 - 6) * (9781 / 11469 : ℝ) - t 1) := by
      dsimp only [gap]; rw [bottomWallY_eq, bottomWallY_eq]; ring
    have hcoef : -K ≤ (t 0 - 6) * (9781 / 11469 : ℝ) - t 1 := by
      dsimp only [K]; linarith
    nlinarith

/-! ### Step U5: Algebraic uniqueness and irrationality -/

private lemma algebraic_solution_unique {xl xt : ℝ}
    (hxl_lo : 0 ≤ xl) (hxl_hi : xl < 10539 / 9974)
    (heq1 : (9950 - 5460 * xl) * xt ≤ 70239 - 42734 * xl)
    (heq2 : 269330 - 11928 * xl ≤ (40705 - 2570 * xl) * xt)
    (heq3 : (93450 - 4220 * xl) * xt ≤ 616793 - 13538 * xl) :
    xl = 37 / 10 - 22 / 10 * Real.sqrt 2 ∧ xt = 74 / 10 - 5 / 10 * Real.sqrt 2 := by
  have hd1 : 0 < 9950 - 5460 * xl := by linarith
  have hd2 : 0 < 40705 - 2570 * xl := by linarith
  have hd3 : 0 < 93450 - 4220 * xl := by linarith
  have h12 : (269330 - 11928 * xl) * (9950 - 5460 * xl) ≤
      (70239 - 42734 * xl) * (40705 - 2570 * xl) := by nlinarith
  have h32 : (269330 - 11928 * xl) * (93450 - 4220 * xl) ≤
      (616793 - 13538 * xl) * (40705 - 2570 * xl) := by nlinarith
  have hq_nonneg : 0 ≤ 100 * xl ^ 2 - 740 * xl + 401 := by linarith
  have hq_nonpos : 100 * xl ^ 2 - 740 * xl + 401 ≤ 0 := by linarith
  have hq_zero : 100 * xl ^ 2 - 740 * xl + 401 = 0 := le_antisymm hq_nonpos hq_nonneg
  have hsq : (10 * xl - 37) ^ 2 = (22 * Real.sqrt 2) ^ 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination hq_zero - 484 * hs2
  have hxl_eq : xl = 37 / 10 - 22 / 10 * Real.sqrt 2 := by
    have hfac : (10 * xl - 37 - 22 * Real.sqrt 2) * (10 * xl - 37 + 22 * Real.sqrt 2) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exfalso
      have hs2_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      linarith
    · linarith
  have hxt_eq : xt = 74 / 10 - 5 / 10 * Real.sqrt 2 := by
    have h1_le : (9950 - 5460 * xl) * xt ≤
        (9950 - 5460 * xl) * (74 / 10 - 5 / 10 * Real.sqrt 2) := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have heq : (9950 - 5460 * xl) * (74 / 10 - 5 / 10 * Real.sqrt 2) = 70239 - 42734 * xl := by
        rw [hxl_eq]
        linear_combination -6006 * hs2
      linarith
    have h2_ge : (40705 - 2570 * xl) * (74 / 10 - 5 / 10 * Real.sqrt 2) ≤
        (40705 - 2570 * xl) * xt := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have heq : (40705 - 2570 * xl) * (74 / 10 - 5 / 10 * Real.sqrt 2) = 269330 - 11928 * xl := by
        rw [hxl_eq]
        linear_combination -2827 * hs2
      linarith
    have hxt_le : xt ≤ 74 / 10 - 5 / 10 * Real.sqrt 2 := by nlinarith
    have hxt_ge : 74 / 10 - 5 / 10 * Real.sqrt 2 ≤ xt := by nlinarith
    exact le_antisymm hxt_le hxt_ge
  exact ⟨hxl_eq, hxt_eq⟩

/-- **Uniqueness (`main.tex:606–672`)**: `{guardL, guardT}` is the unique optimal 2-guard set for
`polygonRegion repairedPolygon`. -/
theorem unique_two_guardSet_repairedPolygon {G : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : G.card ≤ 2)
    (hG : IsGuardSet (polygonRegion repairedPolygon) (G : Set (EuclideanSpace ℝ (Fin 2)))) :
    (G : Set (EuclideanSpace ℝ (Fin 2))) = {guardL, guardT} := by
  obtain ⟨l, t, hGeq, hl_line, hl_lo, hl_hi, ht_line, _, ht_hi⟩ :=
    guard_segments_forced hcard hG
  rw [hGeq] at hG ⊢
  have hxt6 : 6 < t 0 := xt_gt_six hG hl_line hl_lo hl_hi ht_line
  obtain ⟨hxl0, hxl_hi⟩ := xl_bounds hG hl_line hl_lo hl_hi ht_line hxt6 ht_hi
  have heq1 := ineq_top_pocket hG hl_line hxl_hi ht_line hxt6 ht_hi
  have hxt10 : t 0 < 10 := by nlinarith
  have heq2 := ineq_right_pocket hG hl_line hxl0 hxl_hi ht_line hxt6 hxt10
  have heq3 := ineq_bottom_pocket hG hl_line hxl0 hxl_hi ht_line hxt6
  obtain ⟨hxl_eq, hxt_eq⟩ := algebraic_solution_unique hxl0 hxl_hi heq1 heq2 heq3
  have hl_eq : l = guardL := by
    apply plane_ext
    · rw [guardL_zero]; exact hxl_eq
    · rw [guardL_one, hl_line, hxl_eq]; ring
  have ht_eq : t = guardT := by
    apply plane_ext
    · rw [guardT_zero]; exact hxt_eq
    · rw [guardT_one, ht_line, hxt_eq]; ring
  rw [hl_eq, ht_eq]

/-- Set-based version of uniqueness for finite guard sets with `G.ncard ≤ 2`. -/
theorem unique_two_guardSet_repairedPolygon_set {G : Set (EuclideanSpace ℝ (Fin 2))}
    (hfin : G.Finite) (hcard : G.ncard ≤ 2)
    (hG : IsGuardSet (polygonRegion repairedPolygon) G) :
    G = {guardL, guardT} := by
  have hcard' : hfin.toFinset.card ≤ 2 := by
    rwa [← Set.ncard_eq_toFinset_card G hfin]
  have hG' : IsGuardSet (polygonRegion repairedPolygon)
      (hfin.toFinset : Set (EuclideanSpace ℝ (Fin 2))) := by
    rwa [Set.Finite.coe_toFinset]
  have heq := unique_two_guardSet_repairedPolygon hcard' hG'
  rwa [Set.Finite.coe_toFinset] at heq

/-! ### Irrationality of `guardL` and `guardT` -/

private lemma irrational_affine_sqrt_two (a b : ℚ) (hb : b ≠ 0) :
    Irrational ((a : ℝ) + (b : ℝ) * Real.sqrt 2) :=
  (irrational_sqrt_two.ratCast_mul hb).ratCast_add a

/-- The first coordinate of `guardL` is irrational. -/
theorem guardL_irrational_zero : Irrational (guardL 0) := by
  have h : guardL 0 = ((37 / 10 : ℚ) : ℝ) + ((-22 / 10 : ℚ) : ℝ) * Real.sqrt 2 := by
    rw [guardL_zero]; push_cast; ring
  rw [h]
  exact irrational_affine_sqrt_two (37 / 10) (-22 / 10) (by norm_num)

/-- The second coordinate of `guardL` is irrational. -/
theorem guardL_irrational_one : Irrational (guardL 1) := by
  have h : guardL 1 = ((117 / 10 : ℚ) : ℝ) + ((-22 / 10 : ℚ) : ℝ) * Real.sqrt 2 := by
    rw [guardL_one]; push_cast; ring
  rw [h]
  exact irrational_affine_sqrt_two (117 / 10) (-22 / 10) (by norm_num)

/-- The first coordinate of `guardT` is irrational. -/
theorem guardT_irrational_zero : Irrational (guardT 0) := by
  have h : guardT 0 = ((74 / 10 : ℚ) : ℝ) + ((-5 / 10 : ℚ) : ℝ) * Real.sqrt 2 := by
    rw [guardT_zero]; push_cast; ring
  rw [h]
  exact irrational_affine_sqrt_two (74 / 10) (-5 / 10) (by norm_num)

/-- The second coordinate of `guardT` is irrational. -/
theorem guardT_irrational_one : Irrational (guardT 1) := by
  have h : guardT 1 = ((17 / 10 : ℚ) : ℝ) + ((-5 / 10 : ℚ) : ℝ) * Real.sqrt 2 := by
    rw [guardT_one]; push_cast; ring
  rw [h]
  exact irrational_affine_sqrt_two (17 / 10) (-5 / 10) (by norm_num)

/-- The two optimal guards `guardL` and `guardT` are distinct. -/
theorem guardL_ne_guardT : guardL ≠ guardT := by
  intro h
  have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  rw [guardL_zero, guardT_zero] at hx
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-! ### Main Theorem (`\label{thm:main}`, `main.tex:208–211`) -/

/-- **Main Theorem (`\label{thm:main}`, `main.tex:208–211`)**:
There exists a simple monotone polygon `P` with rational vertex coordinates such that `P` can be
guarded by two guards, there is a unique optimal guard set of size `≤ 2` (in particular no single
guard suffices), and both guards in that unique optimal guard set have irrational coordinates. -/
theorem exists_simple_monotone_rational_polygon_unique_two_irrational_guards :
    ∃ (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
      (g₁ g₂ : EuclideanSpace ℝ (Fin 2)),
      HasRationalVertices P ∧
      IsMonotonePolygon P ∧
      g₁ ≠ g₂ ∧
      IsGuardSet (polygonRegion P) {g₁, g₂} ∧
      (∀ G : Finset (EuclideanSpace ℝ (Fin 2)),
        G.card ≤ 2 → IsGuardSet (polygonRegion P) (G : Set (EuclideanSpace ℝ (Fin 2))) →
          (G : Set (EuclideanSpace ℝ (Fin 2))) = {g₁, g₂}) ∧
      Irrational (g₁ 0) ∧ Irrational (g₁ 1) ∧
      Irrational (g₂ 0) ∧ Irrational (g₂ 1) :=
  ⟨repairedPolygon, guardL, guardT,
    hasRationalVertices_repairedPolygon,
    isMonotonePolygon_repairedPolygon,
    guardL_ne_guardT,
    isGuardSet_repairedPolygon_guardL_guardT,
    fun _ hcard hG ↦ unique_two_guardSet_repairedPolygon hcard hG,
    guardL_irrational_zero, guardL_irrational_one,
    guardT_irrational_zero, guardT_irrational_one⟩

/-! ### `3/2` grid-approximation lower bound (`main.tex:234–237`) -/

/-- Any finite guard set for `repairedPolygon` consisting solely of rational points has size at
least `3` (while `3` rational guards suffice and `2` irrational guards suffice, yielding the `3/2`
grid-approximation lower bound of Section 1.1). -/
theorem rational_guard_lower_bound_repairedPolygon :
    (∀ G : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ g ∈ G, HasRationalCoords g) →
      IsGuardSet (polygonRegion repairedPolygon) (G : Set (EuclideanSpace ℝ (Fin 2))) →
      3 ≤ G.card) ∧
    (∃ G : Finset (EuclideanSpace ℝ (Fin 2)),
      G.card = 3 ∧
      (∀ g ∈ G, HasRationalCoords g) ∧
      IsGuardSet (polygonRegion repairedPolygon) (G : Set (EuclideanSpace ℝ (Fin 2)))) := by
  constructor
  · intro G hrat hG
    by_contra hlt
    have hle : G.card ≤ 2 := by omega
    have heq := unique_two_guardSet_repairedPolygon hle hG
    have hl_mem : guardL ∈ G := by
      have : guardL ∈ (G : Set (EuclideanSpace ℝ (Fin 2))) := by rw [heq]; simp
      exact Finset.mem_coe.mp this
    exact (hrat guardL hl_mem).not_irrational_zero guardL_irrational_zero
  · refine ⟨{ratGuard1, ratGuard2, ratGuard3}, ?_, ?_, ?_⟩
    · have h12 : ratGuard1 ≠ ratGuard2 := fun h ↦ by
        have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
        rw [ratGuard1_zero, ratGuard2_zero] at this; norm_num at this
      have h13 : ratGuard1 ≠ ratGuard3 := fun h ↦ by
        have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
        rw [ratGuard1_zero, ratGuard3_zero] at this; norm_num at this
      have h23 : ratGuard2 ≠ ratGuard3 := fun h ↦ by
        have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
        rw [ratGuard2_zero, ratGuard3_zero] at this; norm_num at this
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    · intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact hasRationalCoords_ratGuard1
      · exact hasRationalCoords_ratGuard2
      · exact hasRationalCoords_ratGuard3
    · simpa only [Finset.coe_insert, Finset.coe_singleton] using
        isGuardSet_repairedPolygon_three_rational_guards

/-! ### Integer-coordinates corollary (`main.tex:286–288`) -/

/-- Least common multiple of all 26 vertex denominators of `repairedPolygon`. -/
def integerScaleFactor : ℕ := 1619942770462443300

private lemma integerScaleFactor_pos : (0 : ℝ) < (integerScaleFactor : ℝ) := by
  rw [integerScaleFactor]; norm_num

private lemma integerScaleFactor_dvd_all (i : Fin 26) :
    (repairedVertsQ i).dx ∣ integerScaleFactor ∧ (repairedVertsQ i).dy ∣ integerScaleFactor := by
  fin_cases i <;> decide

private lemma mul_div_eq_int_of_dvd {n : ℤ} {d L : ℕ} (hd : 0 < d) (hdvd : d ∣ L) :
    ∃ z : ℤ, (L : ℝ) * ((n : ℝ) / (d : ℝ)) = (z : ℝ) := by
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨n * (k : ℤ), ?_⟩
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [hk]
  push_cast
  field_simp [hd_ne]

/-- The scaled integer-vertex copy of `repairedPolygon`. -/
noncomputable def integerPolygon : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)) :=
  scalePolygon (integerScaleFactor : ℝ) integerScaleFactor_pos repairedPolygon

/-- `integerPolygon` has 26 vertices. -/
theorem integerPolygon_numVertices : integerPolygon.numVertices = 26 := by rfl

/-- `integerPolygon` is a monotone polygon. -/
theorem isMonotonePolygon_integerPolygon : IsMonotonePolygon integerPolygon :=
  isMonotonePolygon_scalePolygon (integerScaleFactor : ℝ) integerScaleFactor_pos
    isMonotonePolygon_repairedPolygon

/-- Every vertex of `integerPolygon` has integer coordinates. -/
theorem hasIntegerVertices_integerPolygon : HasIntegerVertices integerPolygon := by
  rw [hasIntegerVertices_iff]
  intro i
  rw [hasIntegerCoords_iff]
  have ⟨hx, hy⟩ := integerScaleFactor_dvd_all i
  have hv : integerPolygon.toPolygon i = (integerScaleFactor : ℝ) • qptReal (repairedVertsQ i) := by
    have h1 := Polygon.map_apply
      (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin 2)) (integerScaleFactor : ℝ))
      (qptPolygon repairedVertsQ) ⟨i.val, i.isLt⟩
    refine h1.trans ?_
    simp [qptPolygon_apply, AffineMap.homothety_apply]
    rfl
  have hvx : (integerPolygon.toPolygon i) 0 =
      (integerScaleFactor : ℝ) * (((repairedVertsQ i).nx : ℝ) / ((repairedVertsQ i).dx : ℝ)) := by
    rw [hv, PiLp.smul_apply, smul_eq_mul, qptReal_eq, pt_zero]
  have hvy : (integerPolygon.toPolygon i) 1 =
      (integerScaleFactor : ℝ) * (((repairedVertsQ i).ny : ℝ) / ((repairedVertsQ i).dy : ℝ)) := by
    rw [hv, PiLp.smul_apply, smul_eq_mul, qptReal_eq, pt_one]
  rw [hvx, hvy]
  exact ⟨mul_div_eq_int_of_dvd (repairedVertsQ i).hdx hx,
    mul_div_eq_int_of_dvd (repairedVertsQ i).hdy hy⟩

/-- **Integer-coordinates corollary (`main.tex:286–288`)**:
Scaling `repairedPolygon` by the denominator LCM `1619942770462443300` produces a simple monotone
polygon with integer vertex coordinates whose unique optimal 2-guard set consists of two guards
with irrational coordinates. -/
theorem exists_simple_monotone_integer_polygon_unique_two_irrational_guards :
    ∃ (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
      (g₁ g₂ : EuclideanSpace ℝ (Fin 2)),
      HasIntegerVertices P ∧
      IsMonotonePolygon P ∧
      g₁ ≠ g₂ ∧
      IsGuardSet (polygonRegion P) {g₁, g₂} ∧
      (∀ G : Finset (EuclideanSpace ℝ (Fin 2)),
        G.card ≤ 2 → IsGuardSet (polygonRegion P) (G : Set (EuclideanSpace ℝ (Fin 2))) →
          (G : Set (EuclideanSpace ℝ (Fin 2))) = {g₁, g₂}) ∧
      Irrational (g₁ 0) ∧ Irrational (g₁ 1) ∧
      Irrational (g₂ 0) ∧ Irrational (g₂ 1) := by
  let c : ℝ := (integerScaleFactor : ℝ)
  have hc : 0 < c := integerScaleFactor_pos
  have hc_ne : c ≠ 0 := hc.ne'
  have hcq_ne : (integerScaleFactor : ℚ) ≠ 0 := by
    rw [integerScaleFactor]; norm_num
  refine ⟨integerPolygon, c • guardL, c • guardT,
    hasIntegerVertices_integerPolygon,
    isMonotonePolygon_scalePolygon c hc isMonotonePolygon_repairedPolygon,
    fun h ↦ guardL_ne_guardT (smul_right_injective _ hc_ne h), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integerPolygon, polygonRegion_scalePolygon c hc repairedPolygon]
    have himg : (fun x : EuclideanSpace ℝ (Fin 2) ↦ c • x) '' {guardL, guardT} =
        {c • guardL, c • guardT} := by simp
    rw [← himg]
    exact (isGuardSet_scale_iff c hc).mpr isGuardSet_repairedPolygon_guardL_guardT
  · intro G hcard hG
    rw [integerPolygon, polygonRegion_scalePolygon c hc repairedPolygon] at hG
    let G' : Finset (EuclideanSpace ℝ (Fin 2)) := G.image (fun x ↦ c⁻¹ • x)
    have hcard' : G'.card ≤ 2 := le_trans Finset.card_image_le hcard
    have himg : (fun x : EuclideanSpace ℝ (Fin 2) ↦ c • x) ''
        (G' : Set (EuclideanSpace ℝ (Fin 2))) = (G : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext z
      simp only [G', Finset.coe_image, mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        simpa [smul_inv_smul₀ hc_ne] using hy
      · intro hz
        exact ⟨c⁻¹ • z, ⟨z, hz, rfl⟩, smul_inv_smul₀ hc_ne z⟩
    rw [← himg] at hG
    have hG' := (isGuardSet_scale_iff c hc).mp hG
    have hG'eq := unique_two_guardSet_repairedPolygon hcard' hG'
    rw [← himg, hG'eq]
    simp
  · simpa [c] using guardL_irrational_zero.ratCast_mul hcq_ne
  · simpa [c] using guardL_irrational_one.ratCast_mul hcq_ne
  · simpa [c] using guardT_irrational_zero.ratCast_mul hcq_ne
  · simpa [c] using guardT_irrational_one.ratCast_mul hcq_ne

end Papers.arxiv_2212_01211
