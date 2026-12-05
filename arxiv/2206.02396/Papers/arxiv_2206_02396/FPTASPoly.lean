module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2206_02396.TriangleGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Convex Polygon Geometry for the `k`-gon FPTAS

This module establishes the core planar convex-polygon geometry required for Theorems 3 and 4 of
Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`):

## Main definitions

* `Papers.arxiv_2206_02396.downwardClosure`: downward vertical shadow of a planar set down to
  `y = 0`.
* `Papers.arxiv_2206_02396.polyWidth`: directional width `max ⟨p, e_θ⟩ - min ⟨p, e_θ⟩` of a
  polygon vertex list.
* `Papers.arxiv_2206_02396.scaleFromBase`: homothety `p ↦ ((1 - λ) xMid + λ p₀, λ p₁)` toward a
  base anchor `(xMid, 0)`.

## Main results

* `Papers.arxiv_2206_02396.exists_isConvexPolygonInTerrain_of_triangle`: every terrain triangle
  yields a valid convex at-most-`k`-gon (`3 ≤ k`) with equal perimeter and area.
* `Papers.arxiv_2206_02396.convexHull_subset_terrain_iff_pairwise_visible`: 2D Carathéodory
  equivalence between convex hull containment in `T.region` and pairwise visibility.
* `Papers.arxiv_2206_02396.minkowski_halfBox_mem_downwardClosure`: Minkowski half-box
  containment lemma for grid snapping inside a downward-closed convex polygon.
* `Papers.arxiv_2206_02396.two_mul_polyPerimeter_eq_integral_width`: Cauchy's width-integral
  formula `2 * polyPerimeter vs = ∫ θ in 0..2π, polyWidth vs θ` for every `IsCCWConvex` polygon.
* `Papers.arxiv_2206_02396.polyPerimeter_le_of_convexHull_subset` and
  `Papers.arxiv_2206_02396.polyPerimeter_le_add_box_pad`: exact monotonicity and box-padding
  inequalities for polygon perimeter.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Section 1: Triangles as Convex `k`-Gons and 2D Carathéodory Visibility -/

private theorem collinear_dist_add_eq {a b c : Point} (hcr : cross2 a b c = 0)
    (hab : dist a b ≤ dist a c) (hbc : dist b c ≤ dist a c) :
    dist a b + dist b c = dist a c := by
  by_cases hac : dist a c = 0
  · linarith [le_antisymm (hab.trans hac.le) dist_nonneg,
      le_antisymm (hbc.trans hac.le) dist_nonneg]
  · have hac_pos : 0 < dist a c := lt_of_le_of_ne dist_nonneg (Ne.symm hac)
    have hsq_ac : dist a c ^ 2 = (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 := by
      rw [dist_eq_sqrt, Real.sq_sqrt (by positivity)]; ring
    have hden_pos : 0 < (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 := by nlinarith
    set dx := c 0 - a 0; set dy := c 1 - a 1; set ux := b 0 - a 0; set uy := b 1 - a 1
    have hcr' : ux * dy = uy * dx := by simp only [cross2_eq_det] at hcr; linarith
    set t := (ux * dx + uy * dy) / (dx ^ 2 + dy ^ 2)
    have hux : ux = t * dx := by
      dsimp only [t]; field_simp [hden_pos.ne']; linear_combination dy * hcr'
    have huy : uy = t * dy := by
      dsimp only [t]; field_simp [hden_pos.ne']; linear_combination -dx * hcr'
    have hdab : dist a b = |t| * dist a c := by
      rw [dist_eq_sqrt, dist_eq_sqrt]
      have h1 : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 =
          t ^ 2 * ((a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2) := by
        have h0 : a 0 - b 0 = -(t * dx) := by linarith
        have h2 : a 1 - b 1 = -(t * dy) := by linarith
        have h3 : a 0 - c 0 = -dx := by ring
        have h4 : a 1 - c 1 = -dy := by ring
        rw [h0, h2, h3, h4]; ring
      rw [h1, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
    have hdbc : dist b c = |1 - t| * dist a c := by
      rw [dist_eq_sqrt, dist_eq_sqrt]
      have h1 : (b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2 =
          (1 - t) ^ 2 * ((a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2) := by
        have h0 : b 0 - c 0 = (t - 1) * dx := by linarith
        have h2 : b 1 - c 1 = (t - 1) * dy := by linarith
        have h3 : a 0 - c 0 = -dx := by ring
        have h4 : a 1 - c 1 = -dy := by ring
        rw [h0, h2, h3, h4]; ring
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have ht0 : 0 ≤ t := by
      have : |1 - t| ≤ 1 := by nlinarith [hdbc]
      linarith [(abs_le.mp this).2]
    have ht1 : t ≤ 1 := by
      have : |t| ≤ 1 := by nlinarith [hdab]
      exact (abs_le.mp this).2
    rw [hdab, hdbc, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]; ring

/-- Every triangle in `T` yields a valid convex at-most-`k`-gon (for `3 ≤ k`) with identical
perimeter and area. -/
theorem exists_isConvexPolygonInTerrain_of_triangle {T : Terrain} {k : ℕ} (hk : 3 ≤ k)
    {a b c : Point} (ht : TriangleInTerrain T a b c) :
    ∃ vs, IsConvexPolygonInTerrain T k vs ∧
      polyPerimeter vs = trianglePerimeter a b c ∧ polyArea vs = triangleArea a b c := by
  have hccw_triple : ∀ u v w : Point, 0 < cross2 u v w → IsCCWConvex [u, v, w] := fun u v w h ↦
    Or.inr ⟨by simp, fun i j l hij hjl ↦ by
      have hi : i.val < 3 := i.isLt
      have hj : j.val < 3 := j.isLt
      have hl : l.val < 3 := l.isLt
      have h0 : i = ⟨0, by simp⟩ := Fin.ext (by dsimp; omega)
      have h1 : j = ⟨1, by simp⟩ := Fin.ext (by dsimp; omega)
      have h2 : l = ⟨2, by simp⟩ := Fin.ext (by dsimp; omega)
      rw [h0, h1, h2]; exact h⟩
  rcases lt_trichotomy 0 (cross2 a b c) with hpos | hzero | hneg
  · refine ⟨[a, b, c], ⟨by simpa using hk, hccw_triple a b c hpos, ?_⟩,
      polyPerimeter_three a b c, polyArea_three a b c⟩
    have hset : ({p | p ∈ ([a, b, c] : List Point)} : Set Point) = {a, b, c} := by
      ext p; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
    rwa [hset]
  · have hpair : ∀ u v w : Point, cross2 u v w = 0 →
        dist u v ≤ dist u w → dist v w ≤ dist u w →
        ({u, w} : Set Point) ⊆ {a, b, c} →
        trianglePerimeter u v w = trianglePerimeter a b c →
        ∃ vs, IsConvexPolygonInTerrain T k vs ∧
          polyPerimeter vs = trianglePerimeter a b c ∧ polyArea vs = triangleArea a b c := by
      intro u v w hcr huv hvw hsub hper
      refine ⟨[u, w], ⟨by simp; omega, Or.inl (le_refl 2), ?_⟩, ?_, ?_⟩
      · have hset : ({p | p ∈ ([u, w] : List Point)} : Set Point) = {u, w} := by
          ext p; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [hset]; exact (convexHull_mono hsub).trans ht
      · rw [polyPerimeter_two, ← hper, trianglePerimeter_eq_sum, dist_comm w u,
          ← collinear_dist_add_eq hcr huv hvw]; ring
      · rw [polyArea_two, triangleArea_eq_half_abs_cross2, ← hzero, abs_zero, zero_div]
    have hcr0 : cross2 a b c = 0 := hzero.symm
    have hcr_bac : cross2 b a c = 0 := by simp only [cross2_eq_det] at hcr0 ⊢; linarith
    have hcr_acb : cross2 a c b = 0 := by simp only [cross2_eq_det] at hcr0 ⊢; linarith
    rcases le_total (dist a b) (dist a c) with h1 | h1
    · rcases le_total (dist b c) (dist a c) with h2 | h2
      · exact hpair a b c hcr0 h1 h2 (by intro p hp; simp at hp ⊢; tauto) rfl
      · exact hpair b a c hcr_bac (by rw [dist_comm]; exact h1.trans h2) h2
          (by intro p hp; simp at hp ⊢; tauto) (trianglePerimeter_swap_ab _ _ _)
    · rcases le_total (dist b c) (dist a b) with h2 | h2
      · exact hpair a c b hcr_acb h1 (by rwa [dist_comm]) (by intro p hp; simp at hp ⊢; tauto)
          (by rw [← trianglePerimeter_cycle, trianglePerimeter_swap_ab, trianglePerimeter_cycle])
      · exact hpair b a c hcr_bac (by rw [dist_comm]; exact h2) (h1.trans h2)
          (by intro p hp; simp at hp ⊢; tauto) (trianglePerimeter_swap_ab _ _ _)
  · have hswap : 0 < cross2 b a c := by simp only [cross2_eq_det] at hneg ⊢; linarith
    refine ⟨[b, a, c], ⟨by simpa using hk, hccw_triple b a c hswap, ?_⟩, ?_, ?_⟩
    · have hset : ({p | p ∈ ([b, a, c] : List Point)} : Set Point) = {a, b, c} := by
        ext p; simp [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rwa [hset]
    · rw [polyPerimeter_three, trianglePerimeter_swap_ab]
    · rw [polyArea_three, triangleArea_eq_half_abs_cross2, triangleArea_eq_half_abs_cross2,
        ← cross2_cycle, cross2_swap_bc, cross2_cycle, abs_neg]

/-- Any 4 points in `ℝ²` satisfy a nontrivial affine dependence with at least one positive weight.
-/
private theorem exists_affine_dep_four (p₀ p₁ p₂ p₃ : Point) :
    ∃ c : Fin 4 → ℝ, (∑ i, c i = 0) ∧
      (∑ i, c i * (![p₀, p₁, p₂, p₃] i) 0 = 0) ∧
      (∑ i, c i * (![p₀, p₁, p₂, p₃] i) 1 = 0) ∧
      (∃ i, 0 < c i) := by
  have hmk : ∀ c : Fin 4 → ℝ, (∑ i, c i = 0) →
      (∑ i, c i * (![p₀, p₁, p₂, p₃] i) 0 = 0) →
      (∑ i, c i * (![p₀, p₁, p₂, p₃] i) 1 = 0) →
      (∃ i, c i ≠ 0) →
      ∃ d : Fin 4 → ℝ, (∑ i, d i = 0) ∧
        (∑ i, d i * (![p₀, p₁, p₂, p₃] i) 0 = 0) ∧
        (∑ i, d i * (![p₀, p₁, p₂, p₃] i) 1 = 0) ∧ (∃ i, 0 < d i) := by
    intro c hs hx hy ⟨i, hi⟩
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · refine ⟨fun j ↦ -c j, by simp [Finset.sum_neg_distrib, hs], ?_, ?_, ⟨i, by linarith⟩⟩
      · simp [neg_mul, Finset.sum_neg_distrib, hx]
      · simp [neg_mul, Finset.sum_neg_distrib, hy]
    · exact ⟨c, hs, hx, hy, ⟨i, hgt⟩⟩
  set u1x := p₁ 0 - p₀ 0; set u1y := p₁ 1 - p₀ 1
  set u2x := p₂ 0 - p₀ 0; set u2y := p₂ 1 - p₀ 1
  set u3x := p₃ 0 - p₀ 0; set u3y := p₃ 1 - p₀ 1
  set c1 := u2x * u3y - u2y * u3x
  set c2 := u3x * u1y - u3y * u1x
  set c3 := u1x * u2y - u1y * u2x
  by_cases h123 : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0
  · refine hmk ![-(c1 + c2 + c3), c1, c2, c3]
      (by simp [Fin.sum_univ_four]; ring)
      (by simp [Fin.sum_univ_four, c1, c2, c3, u1x, u1y, u2x, u2y, u3x, u3y]; ring)
      (by simp [Fin.sum_univ_four, c1, c2, c3, u1x, u1y, u2x, u2y, u3x, u3y]; ring) ?_
    rcases h123 with h | h | h
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · push Not at h123
    obtain ⟨_, _, hc3⟩ := h123
    by_cases hu1x : u1x ≠ 0
    · exact hmk ![u1x - u2x, u2x, -u1x, 0]
        (by simp [Fin.sum_univ_four])
        (by simp [Fin.sum_univ_four, u1x, u2x]; ring)
        (by have hxy : u1x * u2y = u1y * u2x := by dsimp only [c3] at hc3; linarith
            suffices (u1x - u2x) * p₀ 1 + u2x * p₁ 1 + (-u1x) * p₂ 1 + 0 * p₃ 1 = 0 by
              simpa [Fin.sum_univ_four] using this
            dsimp only [u1x, u1y, u2x, u2y] at hxy ⊢; linarith)
        ⟨2, by simp [hu1x]⟩
    · push Not at hu1x
      by_cases hu1y : u1y ≠ 0
      · exact hmk ![u1y - u2y, u2y, -u1y, 0]
          (by simp [Fin.sum_univ_four])
          (by have hu2x : u2x = 0 := by
                have hxy : u1x * u2y = u1y * u2x := by dsimp only [c3] at hc3; linarith
                rw [hu1x, zero_mul] at hxy
                exact (mul_eq_zero.mp hxy.symm).resolve_left hu1y
              suffices (u1y - u2y) * p₀ 0 + u2y * p₁ 0 + (-u1y) * p₂ 0 + 0 * p₃ 0 = 0 by
                simpa [Fin.sum_univ_four] using this
              dsimp only [u1x, u2x] at hu1x hu2x; nlinarith)
          (by simp [Fin.sum_univ_four, u1y, u2y]; ring)
          ⟨2, by simp [hu1y]⟩
      · push Not at hu1y
        exact hmk ![-1, 1, 0, 0]
          (by simp [Fin.sum_univ_four])
          (by simp [Fin.sum_univ_four]; dsimp only [u1x] at hu1x; linarith)
          (by simp [Fin.sum_univ_four]; dsimp only [u1y] at hu1y; linarith)
          ⟨1, by simp⟩

/-- **2D Carathéodory Theorem**: every point in `convexHull ℝ S` lies in `convexHull ℝ {a, b, c}`
for some `a, b, c ∈ S`. -/
theorem mem_convexHull_iff_exists_triangle {S : Set Point} {x : Point} :
    x ∈ convexHull ℝ S ↔ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, x ∈ convexHull ℝ ({a, b, c} : Set Point) := by
  constructor
  · intro hx
    rw [convexHull_eq] at hx
    obtain ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩ := hx
    -- Reduce to a finite subset of `S` of cardinality `≤ 3` via induction on `t.card`:
    have hred : ∀ n (s : Finset Point) (f : Point → ℝ), s.card ≤ n →
        (∀ p ∈ s, p ∈ S) → (∀ p ∈ s, 0 ≤ f p) → ∑ p ∈ s, f p = 1 →
        ∃ s' : Finset Point, s'.card ≤ 3 ∧ (∀ p ∈ s', p ∈ S) ∧
          ∃ g : Point → ℝ, (∀ p ∈ s', 0 ≤ g p) ∧ ∑ p ∈ s', g p = 1 ∧
            ∑ p ∈ s', g p • p = ∑ p ∈ s, f p • p := by
      intro n
      induction n with
      | zero =>
        intro s f hcard _ _ hsum
        have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        subst hs0; simp at hsum
      | succ n ih =>
        intro s f hcard hsS hf0 hf1
        by_cases h3 : s.card ≤ 3
        · exact ⟨s, h3, hsS, f, hf0, hf1, rfl⟩
        · have h4 : 4 ≤ s.card := by omega
          -- Extract 4 distinct elements of `s`:
          obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
          have hc1 : 3 ≤ (s.erase p₀).card := by rw [Finset.card_erase_of_mem hp₀]; omega
          obtain ⟨p₁, hp₁_e⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase p₀).card)
          have hp₁ : p₁ ∈ s := Finset.mem_of_mem_erase hp₁_e
          have h01 : p₁ ≠ p₀ := Finset.ne_of_mem_erase hp₁_e
          have hc2 : 2 ≤ ((s.erase p₀).erase p₁).card := by
            rw [Finset.card_erase_of_mem hp₁_e]; omega
          obtain ⟨p₂, hp₂_e⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase p₀).erase p₁).card)
          have hp₂ : p₂ ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₂_e)
          have h12 : p₂ ≠ p₁ := Finset.ne_of_mem_erase hp₂_e
          have h02 : p₂ ≠ p₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp₂_e)
          have hc3 : 1 ≤ (((s.erase p₀).erase p₁).erase p₂).card := by
            rw [Finset.card_erase_of_mem hp₂_e]; omega
          obtain ⟨p₃, hp₃_e⟩ := Finset.card_pos.mp
            (by omega : 0 < (((s.erase p₀).erase p₁).erase p₂).card)
          have hp₃ : p₃ ∈ s := Finset.mem_of_mem_erase
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₃_e))
          have h23 : p₃ ≠ p₂ := Finset.ne_of_mem_erase hp₃_e
          have h13 : p₃ ≠ p₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp₃_e)
          have h03 : p₃ ≠ p₀ := Finset.ne_of_mem_erase
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₃_e))
          obtain ⟨c, hcsum, hcx, hcy, ⟨i_pos, hi_pos⟩⟩ := exists_affine_dep_four p₀ p₁ p₂ p₃
          let pts : Fin 4 → Point := ![p₀, p₁, p₂, p₃]
          have hpts_inj : Function.Injective pts := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp_all [pts]
          have hpts_mem : ∀ i : Fin 4, pts i ∈ s := by
            intro i; fin_cases i <;> assumption
          -- Pick `i*` among `{i | 0 < c i}` minimizing `f (pts i) / c i`:
          let posSet : Finset (Fin 4) := Finset.univ.filter (fun i ↦ 0 < c i)
          have hpos_ne : posSet.Nonempty :=
            ⟨i_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_pos⟩⟩
          obtain ⟨i_min, hi_min_mem, hi_min_le⟩ :=
            posSet.exists_min_image (fun i ↦ f (pts i) / c i) hpos_ne
          have hci_pos : 0 < c i_min := (Finset.mem_filter.mp hi_min_mem).2
          let lam := f (pts i_min) / c i_min
          have hlam_nn : 0 ≤ lam := div_nonneg (hf0 _ (hpts_mem i_min)) hci_pos.le
          let cExt : Point → ℝ := fun p ↦
            if p = p₀ then c 0 else if p = p₁ then c 1
            else if p = p₂ then c 2 else if p = p₃ then c 3 else 0
          have hcExt_pts : ∀ i : Fin 4, cExt (pts i) = c i := by
            intro i; fin_cases i <;> simp [cExt, pts, h01, h02, h03, h12, h13, h23]
          let f' : Point → ℝ := fun p ↦ f p - lam * cExt p
          have hf'_zero : f' (pts i_min) = 0 := by
            simp only [f', hcExt_pts, lam]; field_simp [hci_pos.ne']; ring
          have hf'_nn : ∀ p ∈ s, 0 ≤ f' p := by
            intro p hp
            dsimp only [f']
            by_cases hmem4 : ∃ i : Fin 4, pts i = p
            · obtain ⟨i, rfl⟩ := hmem4
              rw [hcExt_pts]
              by_cases hci : 0 < c i
              · have hle : lam ≤ f (pts i) / c i :=
                  hi_min_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
                have := (le_div_iff₀ hci).mp hle
                linarith
              · push Not at hci
                have := mul_nonpos_of_nonneg_of_nonpos hlam_nn hci
                linarith [hf0 _ hp]
            · push Not at hmem4
              have hc0 : cExt p = 0 := by
                have h0 : p ≠ p₀ := fun h ↦ hmem4 0 h.symm
                have h1 : p ≠ p₁ := fun h ↦ hmem4 1 h.symm
                have h2 : p ≠ p₂ := fun h ↦ hmem4 2 h.symm
                have h3' : p ≠ p₃ := fun h ↦ hmem4 3 h.symm
                simp [cExt, h0, h1, h2, h3']
              rw [hc0, mul_zero, sub_zero]; exact hf0 p hp
          let s4 : Finset Point := Finset.univ.image pts
          have hs4_sub : s4 ⊆ s := by
            intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hpts_mem i
          have hsum_cExt : ∀ (g : Point → ℝ),
              (∑ p ∈ s, cExt p * g p) = ∑ i : Fin 4, c i * g (pts i) := by
            intro g
            have h1 : ∑ p ∈ s, cExt p * g p = ∑ p ∈ s4, cExt p * g p := by
              symm; refine Finset.sum_subset hs4_sub fun p _ hp4 ↦ ?_
              have hne : ∀ i : Fin 4, pts i ≠ p := fun i h ↦
                hp4 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
              have hc0 : cExt p = 0 := by
                have h0 : p ≠ p₀ := (hne 0).symm
                have h1 : p ≠ p₁ := (hne 1).symm
                have h2 : p ≠ p₂ := (hne 2).symm
                have h3' : p ≠ p₃ := (hne 3).symm
                simp [cExt, h0, h1, h2, h3']
              rw [hc0, zero_mul]
            rw [h1, Finset.sum_image (fun a _ b _ h ↦ hpts_inj h)]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hcExt_pts]
          have hf'_sum1 : ∑ p ∈ s.erase (pts i_min), f' p = 1 := by
            have h1 : ∑ p ∈ s.erase (pts i_min), f' p = ∑ p ∈ s, f' p := by
              rw [← Finset.add_sum_erase s f' (hpts_mem i_min), hf'_zero, zero_add]
            rw [h1]
            simp only [f', Finset.sum_sub_distrib, ← Finset.mul_sum]
            have hc0 : ∑ p ∈ s, cExt p = 0 := by
              have := hsum_cExt (fun _ ↦ 1)
              simpa [hcsum] using this
            rw [hf1, hc0, mul_zero, sub_zero]
          have hsum_coord : ∀ (k : Fin 2) (φ : Point → Point),
              (∑ p ∈ s, φ p) k = ∑ p ∈ s, (φ p) k := fun k φ ↦ by
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s' ha ih => simp
          have hf'_comb : ∑ p ∈ s.erase (pts i_min), f' p • p = ∑ p ∈ s, f p • p := by
            have h1 : ∑ p ∈ s.erase (pts i_min), f' p • p = ∑ p ∈ s, f' p • p := by
              rw [← Finset.add_sum_erase s (fun p ↦ f' p • p) (hpts_mem i_min),
                hf'_zero, zero_smul, zero_add]
            rw [h1]
            apply point_ext
            · rw [hsum_coord 0, hsum_coord 0]
              simp only [PiLp.smul_apply, smul_eq_mul, f', sub_mul,
                Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
              rw [hsum_cExt (fun p ↦ p 0), hcx, mul_zero, sub_zero]
            · rw [hsum_coord 1, hsum_coord 1]
              simp only [PiLp.smul_apply, smul_eq_mul, f', sub_mul,
                Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
              rw [hsum_cExt (fun p ↦ p 1), hcy, mul_zero, sub_zero]
          have hcard' : (s.erase (pts i_min)).card ≤ n := by
            rw [Finset.card_erase_of_mem (hpts_mem i_min)]; omega
          obtain ⟨s', hs'3, hs'S, g, hg0, hg1, hgcomb⟩ :=
            ih (s.erase (pts i_min)) f' hcard' (fun p hp ↦ hsS p (Finset.mem_of_mem_erase hp))
              (fun p hp ↦ hf'_nn p (Finset.mem_of_mem_erase hp)) hf'_sum1
          exact ⟨s', hs'3, hs'S, g, hg0, hg1, hgcomb.trans hf'_comb⟩
    -- Push the indexed combination `(t, w, z)` onto the image finset `s = t.image z`:
    let s : Finset Point := t.image z
    let f : Point → ℝ := fun p ↦ ∑ i ∈ t.filter (fun i ↦ z i = p), w i
    have hf0 : ∀ p ∈ s, 0 ≤ f p := fun p _ ↦
      Finset.sum_nonneg fun i hi ↦ hw0 i (Finset.mem_filter.mp hi).1
    have hf1 : ∑ p ∈ s, f p = 1 := by
      have h := Finset.sum_fiberwise_of_maps_to (s := t) (t := s) (g := z) (f := w)
        (fun i hi ↦ Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      exact h.trans hw1
    have hfcomb : ∑ p ∈ s, f p • p = t.centerMass w z := by
      rw [Finset.centerMass_eq_of_sum_1 t z hw1]
      have h := Finset.sum_fiberwise_of_maps_to (s := t) (t := s) (g := z) (f := fun i ↦ w i • z i)
        (fun i hi ↦ Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      rw [← h]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    obtain ⟨s', hs'3, hs'S, g, hg0, hg1, hgcomb⟩ :=
      hred s.card s f (le_refl _) (fun p hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩; exact hzS i hi) hf0 hf1
    have hne : s'.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty; simp at hg1
    obtain ⟨a, ha⟩ := hne
    have hmem_tri : ∀ a b c : Point, s' ⊆ ({a, b, c} : Finset Point) →
        t.centerMass w z ∈ convexHull ℝ ({a, b, c} : Set Point) := by
      intro a b c hsub
      rw [← hfcomb, ← hgcomb, convexHull_eq]
      refine ⟨Point, s', g, id, hg0, hg1, fun p hp ↦ ?_, ?_⟩
      · have h := hsub hp
        simpa [Finset.mem_insert, Finset.mem_singleton] using h
      · rw [Finset.centerMass_eq_of_sum_1 s' id hg1]; rfl
    rcases (s'.erase a).eq_empty_or_nonempty with h0 | ⟨b, hb_e⟩
    · refine ⟨a, hs'S a ha, a, hs'S a ha, a, hs'S a ha, hmem_tri a a a fun p hp ↦ ?_⟩
      by_contra hne_a
      have hpa : p ≠ a := by simpa using hne_a
      have : p ∈ s'.erase a := Finset.mem_erase.mpr ⟨hpa, hp⟩
      rw [h0] at this; exact Finset.notMem_empty p this
    · have hb : b ∈ s' := Finset.mem_of_mem_erase hb_e
      rcases ((s'.erase a).erase b).eq_empty_or_nonempty with h1 | ⟨c, hc_e⟩
      · refine ⟨a, hs'S a ha, b, hs'S b hb, b, hs'S b hb, hmem_tri a b b fun p hp ↦ ?_⟩
        by_contra hnab
        have hpa : p ≠ a := fun h ↦ hnab (by simp [h])
        have hpb : p ≠ b := fun h ↦ hnab (by simp [h])
        have : p ∈ (s'.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hpb, Finset.mem_erase.mpr ⟨hpa, hp⟩⟩
        rw [h1] at this; exact Finset.notMem_empty p this
      · have hc : c ∈ s' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_e)
        have hab : b ≠ a := Finset.ne_of_mem_erase hb_e
        have hcb : c ≠ b := Finset.ne_of_mem_erase hc_e
        have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc_e)
        have hs'_eq : s' = {a, b, c} := by
          have h3 : ({a, b, c} : Finset Point).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab.symm, hca.symm]),
              Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton]
          have hsub3 : ({a, b, c} : Finset Point) ⊆ s' := by
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub3 (by rw [h3]; exact hs'3)).symm
        exact ⟨a, hs'S a ha, b, hs'S b hb, c, hs'S c hc,
          hmem_tri a b c (by rw [hs'_eq])⟩
  · rintro ⟨a, ha, b, hb, c, hc, hx⟩
    exact convexHull_mono (by intro p hp; rcases hp with rfl | rfl | rfl <;> assumption) hx

/-- **Pairwise-Visibility Characterization of Convex Containment in a 1.5D Terrain**:
`convexHull ℝ S ⊆ T.region` iff every pair of points in `S` is mutually visible in `T`. -/
theorem convexHull_subset_terrain_iff_pairwise_visible {T : Terrain} {S : Set Point} :
    convexHull ℝ S ⊆ T.region ↔ ∀ p ∈ S, ∀ q ∈ S, T.Visible p q := by
  constructor
  · intro h p hp q hq
    have hseg : segment ℝ p q ⊆ convexHull ℝ S := by
      rw [← convexHull_pair]
      exact convexHull_mono (by intro r hr; rcases hr with rfl | rfl <;> assumption)
    exact hseg.trans h
  · intro hvis x hx
    obtain ⟨a, ha, b, hb, c, hc, htri⟩ := mem_convexHull_iff_exists_triangle.mp hx
    have ht : TriangleInTerrain T a b c :=
      (triangleInTerrain_iff_visible T a b c).mpr
        ⟨hvis a ha b hb, hvis b hb c hc, hvis c hc a ha⟩
    exact ht htri

/-! ## Section 2: Downward Closure and Minkowski Half-Box Lemma -/

/-- Downward vertical shadow of a planar set `S` down to the horizontal base `y = 0`. -/
@[expose] def downwardClosure (S : Set Point) : Set Point :=
  {p : Point | ∃ q ∈ S, p 0 = q 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ q 1}

theorem subset_downwardClosure {S : Set Point} (hnn : ∀ p ∈ S, 0 ≤ p 1) :
    S ⊆ downwardClosure S :=
  fun p hp ↦ ⟨p, hp, rfl, hnn p hp, le_refl _⟩

theorem downwardClosure_subset_terrain {T : Terrain} {S : Set Point} (hS : S ⊆ T.region) :
    downwardClosure S ⊆ T.region := by
  rintro p ⟨q, hq, hx, hy0, hyq⟩
  have hqr := hS hq
  exact ⟨hx.symm ▸ hqr.1, hx.symm ▸ hqr.2.1, hy0, hyq.trans (hx.symm ▸ hqr.2.2.2)⟩

theorem convex_downwardClosure {S : Set Point} (hconv : Convex ℝ S) :
    Convex ℝ (downwardClosure S) := by
  rintro p₁ ⟨q₁, hq₁, hx₁, hy₁0, hy₁⟩ p₂ ⟨q₂, hq₂, hx₂, hy₂0, hy₂⟩ a b ha hb hab
  refine ⟨a • q₁ + b • q₂, hconv hq₁ hq₂ ha hb hab, ?_, ?_, ?_⟩
  · simp [hx₁, hx₂]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith

/-- **Minkowski Half-Box Containment Lemma**: if `Q` is a convex downward-closed set containing
base endpoints `(xMin, 0)` and `(xMax, 0)` (`W = xMax - xMin > 0`), and `0 < δx`, `2 * δx < W`,
then contracting `Q` toward `(xMid, 0)` by `λ = 1 - 2 * δx / W` places the entire half-box
`[px - δx, px + δx] × [0, λ * v 1]` around every contracted point `((1 - λ) xMid + λ v 0, λ v 1)`
strictly inside `Q`. -/
theorem minkowski_halfBox_mem_downwardClosure {Q : Set Point}
    (hconv : Convex ℝ Q)
    (hdown : ∀ q ∈ Q, ∀ y : ℝ, 0 ≤ y → y ≤ q 1 → mkPt (q 0) y ∈ Q)
    {xMin xMax δx : ℝ} (hL : mkPt xMin 0 ∈ Q) (hR : mkPt xMax 0 ∈ Q)
    (hδx : 0 < δx) (hW : 2 * δx < xMax - xMin)
    {v : Point} (hv : v ∈ Q) :
    let W := xMax - xMin
    let lam := 1 - 2 * δx / W
    let xMid := (xMin + xMax) / 2
    let px := (1 - lam) * xMid + lam * v 0
    ∀ x' y' : ℝ, px - δx ≤ x' → x' ≤ px + δx → 0 ≤ y' → y' ≤ lam * v 1 →
      mkPt x' y' ∈ Q := by
  intro W lam xMid px x' y' hx1 hx2 hy0 hy1
  have hWpos : 0 < W := by linarith
  have hlam0 : 0 < lam := by
    dsimp only [lam]; rw [sub_pos, div_lt_one hWpos]; exact hW
  have hlam1 : lam < 1 := by
    dsimp only [lam]; rw [sub_lt_self_iff]; positivity
  set t := (x' - px) / δx
  have ht_ge : -1 ≤ t := by
    dsimp only [t]; rw [le_div_iff₀ hδx]; linarith
  have ht_le : t ≤ 1 := by
    dsimp only [t]; rw [div_le_iff₀ hδx]; linarith
  let bPt := mkPt (xMid + (W / 2) * t) 0
  have hb_mem : bPt ∈ Q := by
    have hEq : bPt = ((1 - t) / 2) • mkPt xMin 0 + ((1 + t) / 2) • mkPt xMax 0 := by
      apply point_ext
      · simp only [bPt, mkPt_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xMid, W]; ring
      · simp [bPt]
    rw [hEq]
    exact hconv hL hR (by linarith) (by linarith) (by ring)
  let qPt := (1 - lam) • bPt + lam • v
  have hq_mem : qPt ∈ Q := hconv hb_mem hv (by linarith) hlam0.le (by ring)
  have hqx : qPt 0 = x' := by
    have h1 : 1 - lam = 2 * δx / W := by dsimp only [lam]; ring
    simp only [qPt, bPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
    have h2 : (1 - lam) * (xMid + W / 2 * t) + lam * v 0 = px + δx * t := by
      dsimp only [px]; rw [h1]; field_simp [hWpos.ne']; ring
    rw [h2]
    dsimp only [t]; field_simp [hδx.ne']; ring
  have hqy : qPt 1 = lam * v 1 := by
    simp [qPt, bPt]
  rw [← hqx]
  exact hdown qPt hq_mem y' hy0 (hqy.symm ▸ hy1)

/-! ## Section 3: Base Homothety Scaling (`scaleFromBase`) -/

/-- Homothety by factor `lam` centered at `(xMid, 0)`. -/
@[expose] def scaleFromBase (xMid lam : ℝ) (p : Point) : Point :=
  mkPt ((1 - lam) * xMid + lam * p 0) (lam * p 1)

@[simp] theorem scaleFromBase_zero (xMid lam : ℝ) (p : Point) :
    (scaleFromBase xMid lam p) 0 = (1 - lam) * xMid + lam * p 0 := rfl
@[simp] theorem scaleFromBase_one (xMid lam : ℝ) (p : Point) :
    (scaleFromBase xMid lam p) 1 = lam * p 1 := rfl

theorem cross2_scaleFromBase (xMid lam : ℝ) (a b c : Point) :
    cross2 (scaleFromBase xMid lam a) (scaleFromBase xMid lam b) (scaleFromBase xMid lam c) =
      lam ^ 2 * cross2 a b c := by
  simp only [cross2_eq_det, scaleFromBase, mkPt_zero, mkPt_one]; ring

theorem dist_scaleFromBase (xMid : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (a b : Point) :
    dist (scaleFromBase xMid lam a) (scaleFromBase xMid lam b) = lam * dist a b := by
  rw [dist_eq_sqrt, dist_eq_sqrt]
  have h1 : ((scaleFromBase xMid lam a) 0 - (scaleFromBase xMid lam b) 0) ^ 2 +
      ((scaleFromBase xMid lam a) 1 - (scaleFromBase xMid lam b) 1) ^ 2 =
      lam ^ 2 * ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) := by
    simp only [scaleFromBase, mkPt_zero, mkPt_one]; ring
  rw [h1, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam]

theorem isCCWConvex_map_scaleFromBase {xMid lam : ℝ} (hlam : 0 < lam) {vs : List Point}
    (hccw : IsCCWConvex vs) : IsCCWConvex (vs.map (scaleFromBase xMid lam)) := by
  rcases hccw with hle | ⟨hge, htri⟩
  · exact Or.inl (by simpa using hle)
  · refine Or.inr ⟨by simpa using hge, fun i j l hij hjl ↦ ?_⟩
    have hi : i.val < vs.length := by simpa using i.isLt
    have hj : j.val < vs.length := by simpa using j.isLt
    have hl : l.val < vs.length := by simpa using l.isLt
    simp only [List.get_eq_getElem, List.getElem_map]
    rw [cross2_scaleFromBase]
    exact mul_pos (sq_pos_of_pos hlam) (htri ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨l.val, hl⟩ hij hjl)

theorem polyPerimeter_map_scaleFromBase (xMid : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (vs : List Point) :
    polyPerimeter (vs.map (scaleFromBase xMid lam)) = lam * polyPerimeter vs := by
  by_cases h : 2 ≤ vs.length
  · have h' : 2 ≤ (vs.map (scaleFromBase xMid lam)).length := by simpa using h
    rw [polyPerimeter_of_two_le h', polyPerimeter_of_two_le h, Finset.mul_sum]
    refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i ↦ ?_
    simp only [List.get_eq_getElem, List.getElem_map, List.length_map, finCongr_apply, Fin.val_cast]
    exact dist_scaleFromBase xMid hlam _ _
  · have hlt : vs.length < 2 := by omega
    rw [polyPerimeter_of_length_lt_two (by simpa using hlt), polyPerimeter_of_length_lt_two hlt]
    ring

theorem polySignedArea2_map_scaleFromBase (xMid lam : ℝ) (vs : List Point) :
    polySignedArea2 (vs.map (scaleFromBase xMid lam)) = lam ^ 2 * polySignedArea2 vs := by
  by_cases h : 2 ≤ vs.length
  · have h' : 2 ≤ (vs.map (scaleFromBase xMid lam)).length := by simpa using h
    rw [polySignedArea2_of_two_le h', polySignedArea2_of_two_le h]
    have htele : ∑ i : Fin vs.length,
        ((vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) 1 - (vs.get i) 1) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      let e : Fin vs.length ≃ Fin vs.length :=
        { toFun := fun i ↦ ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩
          invFun := fun i ↦ ⟨(i.val + vs.length - 1) % vs.length, Nat.mod_lt _ (by omega)⟩
          left_inv := fun i ↦ by
            apply Fin.ext; dsimp
            by_cases hlast : i.val + 1 = vs.length
            · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            · have hlt : i.val + 1 < vs.length := by omega
              rw [Nat.mod_eq_of_lt hlt]
              have h1 : i.val + 1 + vs.length - 1 = i.val + vs.length := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          right_inv := fun i ↦ by
            apply Fin.ext; dsimp
            by_cases h0 : i.val = 0
            · have hm : (vs.length - 1) % vs.length = vs.length - 1 := Nat.mod_eq_of_lt (by omega)
              rw [h0, zero_add, hm]
              have h1 : vs.length - 1 + 1 = vs.length := by omega
              rw [h1, Nat.mod_self]
            · have h1 : (i.val + vs.length - 1) % vs.length = i.val - 1 := by
                have he : i.val + vs.length - 1 = (i.val - 1) + vs.length := by omega
                rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1]
              have h2 : i.val - 1 + 1 = i.val := by omega
              rw [h2, Nat.mod_eq_of_lt i.isLt] }
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    have hsplit : ∑ i : Fin vs.length,
        ((scaleFromBase xMid lam (vs.get i)) 0 *
          (scaleFromBase xMid lam (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩)) 1 -
         (scaleFromBase xMid lam (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩)) 0 *
          (scaleFromBase xMid lam (vs.get i)) 1) =
        lam ^ 2 * ∑ i : Fin vs.length,
          ((vs.get i) 0 * (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) 1 -
           (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) 0 * (vs.get i) 1) +
        (1 - lam) * lam * xMid * ∑ i : Fin vs.length,
          ((vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) 1 - (vs.get i) 1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [scaleFromBase, mkPt_zero, mkPt_one]; ring
    have hreidx : (∑ i : Fin (vs.map (scaleFromBase xMid lam)).length,
        (((vs.map (scaleFromBase xMid lam)).get i) 0 *
          ((vs.map (scaleFromBase xMid lam)).get
            ⟨(i.val + 1) % (vs.map (scaleFromBase xMid lam)).length,
              Nat.mod_lt _ (by rw [List.length_map]; omega)⟩) 1 -
         ((vs.map (scaleFromBase xMid lam)).get
            ⟨(i.val + 1) % (vs.map (scaleFromBase xMid lam)).length,
              Nat.mod_lt _ (by rw [List.length_map]; omega)⟩) 0 *
          ((vs.map (scaleFromBase xMid lam)).get i) 1)) =
        ∑ i : Fin vs.length,
          ((scaleFromBase xMid lam (vs.get i)) 0 *
            (scaleFromBase xMid lam (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩)) 1 -
           (scaleFromBase xMid lam (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩)) 0 *
            (scaleFromBase xMid lam (vs.get i)) 1) := by
      refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i ↦ ?_
      simp only [List.get_eq_getElem, List.getElem_map, finCongr_apply, Fin.val_cast,
        List.length_map]
    rw [hreidx, hsplit, htele, mul_zero, add_zero]
  · have hlt : vs.length < 2 := by omega
    rw [polySignedArea2_of_length_lt_two (by simpa using hlt),
      polySignedArea2_of_length_lt_two hlt]; ring

theorem polyArea_map_scaleFromBase (xMid lam : ℝ) (vs : List Point) :
    polyArea (vs.map (scaleFromBase xMid lam)) = lam ^ 2 * polyArea vs := by
  rw [polyArea_eq_half_abs, polyArea_eq_half_abs, polySignedArea2_map_scaleFromBase, abs_mul,
    abs_of_nonneg (sq_nonneg lam), mul_div_assoc]

/-! ## Section 4: Cyclic Rotation, Directional Unimodality, and Cauchy's Width Formula -/

/-- Directional projection of a point onto `(cos θ, sin θ)`. -/
@[expose] noncomputable def dirProj (θ : ℝ) (p : Point) : ℝ :=
  p 0 * Real.cos θ + p 1 * Real.sin θ

@[simp] theorem dirProj_zero (p : Point) : dirProj 0 p = p 0 := by simp [dirProj]

/-- Directional width `max_{p ∈ vs} ⟨p, e_θ⟩ - min_{p ∈ vs} ⟨p, e_θ⟩` of a vertex list. -/
@[expose] noncomputable def polyWidth (vs : List Point) (θ : ℝ) : ℝ :=
  if h : 0 < vs.length then
    (Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i : Fin vs.length ↦ dirProj θ (vs.get i))) -
    (Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i : Fin vs.length ↦ dirProj θ (vs.get i)))
  else 0

/-- Cyclic rotation of a list by `k` steps. -/
def rotateList (vs : List Point) (k : ℕ) : List Point :=
  List.ofFn fun i : Fin vs.length ↦
    vs.get ⟨(i.val + k) % vs.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem rotateList_length (vs : List Point) (k : ℕ) :
    (rotateList vs k).length = vs.length := by
  simp [rotateList]

theorem rotateList_get (vs : List Point) (k : ℕ) (i : Fin (rotateList vs k).length) :
    (rotateList vs k).get i =
      vs.get ⟨(i.val + k) % vs.length,
        Nat.mod_lt _ (by have h : i.val < vs.length := by simpa [rotateList_length] using i.isLt
                         omega)⟩ := by
  rw [List.get_eq_getElem]
  simp only [rotateList, List.getElem_ofFn, List.get_eq_getElem]

/-- Cyclic rotation preserves `IsCCWConvex`. -/
theorem isCCWConvex_rotateList {vs : List Point} (hccw : IsCCWConvex vs) (k : ℕ) :
    IsCCWConvex (rotateList vs k) := by
  have hstep : ∀ ws : List Point, IsCCWConvex ws → IsCCWConvex (rotateList ws 1) := by
    intro ws hws
    rcases hws with hle | ⟨hge, htri⟩
    · exact Or.inl (by rw [rotateList_length]; exact hle)
    · refine Or.inr ⟨by rw [rotateList_length]; exact hge, fun i j l hij hjl ↦ ?_⟩
      have hi : i.val < ws.length := by rw [← rotateList_length ws 1]; exact i.isLt
      have hj : j.val < ws.length := by rw [← rotateList_length ws 1]; exact j.isLt
      have hl : l.val < ws.length := by rw [← rotateList_length ws 1]; exact l.isLt
      rw [rotateList_get, rotateList_get, rotateList_get]
      have hij' : i.val < j.val := hij
      have hjl' : j.val < l.val := hjl
      have hi1 : (i.val + 1) % ws.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hj1 : (j.val + 1) % ws.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      by_cases hlast : l.val + 1 = ws.length
      · have hl1 : (l.val + 1) % ws.length = 0 := by rw [hlast, Nat.mod_self]
        have hEq : cross2 (ws.get ⟨(i.val + 1) % ws.length, Nat.mod_lt _ (by omega)⟩)
            (ws.get ⟨(j.val + 1) % ws.length, Nat.mod_lt _ (by omega)⟩)
            (ws.get ⟨(l.val + 1) % ws.length, Nat.mod_lt _ (by omega)⟩) =
            cross2 (ws.get ⟨0, by omega⟩) (ws.get ⟨i.val + 1, by omega⟩)
              (ws.get ⟨j.val + 1, by omega⟩) := by
          rw [cross2_cycle]
          congr 1 <;> (apply congrArg ws.get; apply Fin.ext; dsimp; omega)
        rw [hEq]
        exact htri ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
      · have hl1 : (l.val + 1) % ws.length = l.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hEq : cross2 (ws.get ⟨(i.val + 1) % ws.length, Nat.mod_lt _ (by omega)⟩)
            (ws.get ⟨(j.val + 1) % ws.length, Nat.mod_lt _ (by omega)⟩)
            (ws.get ⟨(l.val + 1) % ws.length, Nat.mod_lt _ (by omega)⟩) =
            cross2 (ws.get ⟨i.val + 1, by omega⟩) (ws.get ⟨j.val + 1, by omega⟩)
              (ws.get ⟨l.val + 1, by omega⟩) := by
          congr 1 <;> (apply congrArg ws.get; apply Fin.ext; dsimp; omega)
        rw [hEq]
        exact htri ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨l.val + 1, by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
  have hcomp : ∀ n ws, rotateList (rotateList ws n) 1 = rotateList ws (n + 1) := by
    intro n ws
    apply List.ext_getElem (by simp [rotateList_length])
    intro i hi1 hi2
    have hi : i < ws.length := by simpa [rotateList_length] using hi1
    simp only [rotateList, List.getElem_ofFn, List.get_eq_getElem, List.length_ofFn]
    congr 1
    rw [Nat.mod_add_mod, add_assoc, add_comm n 1]
    simp only [Fin.val_cast]
  induction k with
  | zero =>
    have h0 : rotateList vs 0 = vs := by
      apply List.ext_getElem (rotateList_length vs 0)
      intro i hi1 hi2
      simp only [rotateList, List.getElem_ofFn, List.get_eq_getElem, add_zero,
        Nat.mod_eq_of_lt hi2]
    rwa [h0]
  | succ k ih =>
    rw [← hcomp k vs]
    exact hstep _ ih

/-- Key 2×2 determinant identity for directional unimodality: the affine map
`S(p) = (f(p) - f(a), cross2 a b p)` preserves orientation scaled by `D = f(b) - f(a)`. -/
private theorem cross2_proj_cross_eq (θ : ℝ) (a b p q r : Point) :
    let f := dirProj θ
    let S : Point → Point := fun z ↦ mkPt (f z - f a) (cross2 a b z)
    cross2 (S p) (S q) (S r) = (f b - f a) * cross2 p q r := by
  simp only [dirProj, cross2_eq_det, mkPt_zero, mkPt_one]; ring

/-- **Directional Unimodality for Strictly CCW Convex Polygons**: if `v_0` minimizes `dirProj θ`
and `v_s` maximizes `dirProj θ` on a CCW convex polygon `vs` (`3 ≤ vs.length`), then `dirProj θ`
is nondecreasing on `0..s` and nonincreasing on `s..m` (wrapping to `0`). -/
theorem ccw_dirProj_unimodal {vs : List Point} (hccw : IsCCWConvex vs) (h3 : 3 ≤ vs.length)
    (θ : ℝ) {s : Fin vs.length}
    (hmin : ∀ i : Fin vs.length, dirProj θ (vs.get ⟨0, by omega⟩) ≤ dirProj θ (vs.get i))
    (hmax : ∀ i : Fin vs.length, dirProj θ (vs.get i) ≤ dirProj θ (vs.get s)) :
    (∀ i : ℕ, (hi : i + 1 ≤ s.val) →
      dirProj θ (vs.get ⟨i, by omega⟩) ≤ dirProj θ (vs.get ⟨i + 1, by omega⟩)) ∧
    (∀ i : ℕ, s.val ≤ i → (hi : i < vs.length) →
      dirProj θ (vs.get ⟨(i + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) ≤
        dirProj θ (vs.get ⟨i, hi⟩)) := by
  have htri : ∀ i j l : Fin vs.length, i < j → j < l →
      0 < cross2 (vs.get i) (vs.get j) (vs.get l) := by
    rcases hccw with hle | ⟨_, h⟩
    · omega
    · exact h
  set v0 := vs.get ⟨0, by omega⟩
  set vs_pt := vs.get s
  set D := dirProj θ vs_pt - dirProj θ v0
  have hD_nn : 0 ≤ D := sub_nonneg.mpr (hmin s)
  rcases eq_or_lt_of_le hD_nn with hD0 | hDpos
  · have hconst : ∀ i : Fin vs.length, dirProj θ (vs.get i) = dirProj θ v0 := fun i ↦
      le_antisymm (by linarith [hmax i]) (hmin i)
    exact ⟨fun i hi ↦ by rw [hconst ⟨i, by omega⟩, hconst ⟨i + 1, by omega⟩],
      fun i _ hi ↦ by rw [hconst ⟨(i + 1) % vs.length, _⟩, hconst ⟨i, hi⟩]⟩
  · have hs_pos : 0 < s.val := by
      by_contra h0; push Not at h0
      have hs0 : s.val = 0 := by omega
      have hEq : vs_pt = v0 := congrArg vs.get (Fin.ext hs0)
      dsimp only [D] at hDpos; rw [hEq] at hDpos; linarith
    constructor
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0; exact hmin ⟨1, by omega⟩
      · by_cases his : i + 1 = s.val
        · have hEq : (⟨i + 1, by omega⟩ : Fin vs.length) = s := Fin.ext his
          rw [hEq]; exact hmax ⟨i, by omega⟩
        · by_contra hgt; push Not at hgt
          set vi := vs.get ⟨i, by omega⟩
          set vj := vs.get ⟨i + 1, by omega⟩
          set xi := dirProj θ vi - dirProj θ v0
          set xj := dirProj θ vj - dirProj θ v0
          set yi := cross2 v0 vi vs_pt
          set yj := cross2 v0 vj vs_pt
          have hyi_pos : 0 < yi :=
            htri ⟨0, by omega⟩ ⟨i, by omega⟩ s (by simp [Fin.lt_def]; omega)
              (by simp [Fin.lt_def]; omega)
          have hyj_pos : 0 < yj :=
            htri ⟨0, by omega⟩ ⟨i + 1, by omega⟩ s (by simp [Fin.lt_def])
              (by simp [Fin.lt_def]; omega)
          have hc1 : 0 < D * cross2 v0 vi vj :=
            mul_pos hDpos (htri ⟨0, by omega⟩ ⟨i, by omega⟩ ⟨i + 1, by omega⟩
              (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]))
          have hc2 : 0 < D * cross2 vi vj vs_pt :=
            mul_pos hDpos (htri ⟨i, by omega⟩ ⟨i + 1, by omega⟩ s
              (by simp [Fin.lt_def]) (by simp [Fin.lt_def]; omega))
          have hid1 : D * cross2 v0 vi vj = xj * yi - xi * yj := by
            rw [← cross2_proj_cross_eq θ v0 vs_pt v0 vi vj]
            dsimp only
            have h00 : cross2 v0 vs_pt v0 = 0 := cross2_self_ends v0 vs_pt
            have h0i : cross2 v0 vs_pt vi = -yi := by dsimp only [yi]; rw [cross2_swap_bc]
            have h0j : cross2 v0 vs_pt vj = -yj := by dsimp only [yj]; rw [cross2_swap_bc]
            rw [h00, h0i, h0j]
            simp only [cross2_eq_det, mkPt_zero, mkPt_one, xi, xj]; ring
          have hid2 : D * cross2 vi vj vs_pt = (D - xi) * yj - (D - xj) * yi := by
            rw [← cross2_proj_cross_eq θ v0 vs_pt vi vj vs_pt]
            dsimp only
            have h0s : cross2 v0 vs_pt vs_pt = 0 := cross2_self_right v0 vs_pt
            have h0i : cross2 v0 vs_pt vi = -yi := by dsimp only [yi]; rw [cross2_swap_bc]
            have h0j : cross2 v0 vs_pt vj = -yj := by dsimp only [yj]; rw [cross2_swap_bc]
            rw [h0s, h0i, h0j]
            simp only [cross2_eq_det, mkPt_zero, mkPt_one, xi, xj, D]; ring
          have hxi_le : xi ≤ D := sub_le_sub_right (hmax ⟨i, by omega⟩) _
          have hxj_nn : 0 ≤ xj := sub_nonneg.mpr (hmin ⟨i + 1, by omega⟩)
          have hxj_lt : xj < xi := sub_lt_sub_right hgt _
          have hlt1 : yj < yi := by nlinarith
          have hlt2 : yi < yj := by nlinarith
          linarith
    · intro i hsi hi
      by_cases his : i = s.val
      · subst his
        have hEq : (⟨s.val, hi⟩ : Fin vs.length) = s := Fin.ext rfl
        rw [hEq]; exact hmax _
      · by_cases hlast : i + 1 = vs.length
        · have hmod : (i + 1) % vs.length = 0 := by rw [hlast, Nat.mod_self]
          have hEq : (⟨(i + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ : Fin vs.length) =
              ⟨0, by omega⟩ := Fin.ext hmod
          rw [hEq]; exact hmin _
        · have hlt_m : i + 1 < vs.length := by omega
          have hmod : (i + 1) % vs.length = i + 1 := Nat.mod_eq_of_lt hlt_m
          have hEq : (⟨(i + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ : Fin vs.length) =
              ⟨i + 1, hlt_m⟩ := Fin.ext hmod
          rw [hEq]
          by_contra hgt; push Not at hgt
          set vi := vs.get ⟨i, hi⟩
          set vj := vs.get ⟨i + 1, hlt_m⟩
          set xi := dirProj θ vi - dirProj θ v0
          set xj := dirProj θ vj - dirProj θ v0
          set yi := cross2 v0 vs_pt vi
          set yj := cross2 v0 vs_pt vj
          have hyi_pos : 0 < yi :=
            htri ⟨0, by omega⟩ s ⟨i, hi⟩ (by simp [Fin.lt_def]; omega)
              (by simp [Fin.lt_def]; omega)
          have hyj_pos : 0 < yj :=
            htri ⟨0, by omega⟩ s ⟨i + 1, hlt_m⟩ (by simp [Fin.lt_def]; omega)
              (by simp [Fin.lt_def]; omega)
          have hc1 : 0 < D * cross2 v0 vi vj :=
            mul_pos hDpos (htri ⟨0, by omega⟩ ⟨i, hi⟩ ⟨i + 1, hlt_m⟩
              (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]))
          have hc2 : 0 < D * cross2 vs_pt vi vj :=
            mul_pos hDpos (htri s ⟨i, hi⟩ ⟨i + 1, hlt_m⟩
              (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]))
          have hid1 : D * cross2 v0 vi vj = xi * yj - xj * yi := by
            rw [← cross2_proj_cross_eq θ v0 vs_pt v0 vi vj]
            dsimp only
            have h00 : cross2 v0 vs_pt v0 = 0 := cross2_self_ends v0 vs_pt
            rw [h00]
            simp only [cross2_eq_det, mkPt_zero, mkPt_one, xi, xj, yi, yj]; ring
          have hid2 : D * cross2 vs_pt vi vj = (D - xj) * yi - (D - xi) * yj := by
            rw [← cross2_proj_cross_eq θ v0 vs_pt vs_pt vi vj]
            dsimp only
            have h0s : cross2 v0 vs_pt vs_pt = 0 := cross2_self_right v0 vs_pt
            rw [h0s]
            simp only [cross2_eq_det, mkPt_zero, mkPt_one, xi, xj, yi, yj, D]; ring
          have hxi_nn : 0 ≤ xi := sub_nonneg.mpr (hmin ⟨i, hi⟩)
          have hxj_le : xj ≤ D := sub_le_sub_right (hmax ⟨i + 1, hlt_m⟩) _
          have hxi_lt : xi < xj := sub_lt_sub_right hgt _
          have hlt1 : yi < yj := by nlinarith
          have hlt2 : yj < yi := by nlinarith
          linarith

/-- Pointwise directional Cauchy sum identity for any `IsCCWConvex` polygon:
`∑_i |⟨v_{i+1} - v_i, e_θ⟩| = 2 * polyWidth vs θ`. -/
theorem ccw_proj_sum_abs_eq {vs : List Point} (hccw : IsCCWConvex vs) (θ : ℝ) :
    (if h : 2 ≤ vs.length then
      ∑ i : Fin vs.length,
        |dirProj θ (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) -
          dirProj θ (vs.get i)|
    else 0) = 2 * polyWidth vs θ := by
  by_cases h2 : 2 ≤ vs.length
  · simp only [h2, ↓reduceDIte]
    by_cases h3 : 3 ≤ vs.length
    · -- Rotate `vs` so index `0` achieves the minimum of `dirProj θ`:
      have hpos : 0 < vs.length := by omega
      obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ
        (fun i : Fin vs.length ↦ dirProj θ (vs.get i)) ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      let ws := rotateList vs iMin.val
      have hlen : ws.length = vs.length := rotateList_length vs iMin.val
      have hccw_w : IsCCWConvex ws := isCCWConvex_rotateList hccw iMin.val
      -- Index equivalence `Fin ws.length ≃ Fin vs.length` via `+ iMin`:
      let e : Fin ws.length ≃ Fin vs.length :=
        { toFun := fun i ↦ ⟨(i.val + iMin.val) % vs.length, Nat.mod_lt _ hpos⟩
          invFun := fun j ↦ ⟨(j.val + vs.length - iMin.val) % vs.length,
            by rw [hlen]; exact Nat.mod_lt _ hpos⟩
          left_inv := fun i ↦ by
            apply Fin.ext; dsimp
            have hi : i.val < vs.length := by rw [← hlen]; exact i.isLt
            have h1 : ((i.val + iMin.val) % vs.length + vs.length - iMin.val) % vs.length =
                i.val % vs.length := by
              by_cases hlt : i.val + iMin.val < vs.length
              · rw [Nat.mod_eq_of_lt hlt]
                have he : i.val + iMin.val + vs.length - iMin.val = i.val + vs.length := by omega
                rw [he]; exact Nat.add_mod_right i.val vs.length
              · have hge : vs.length ≤ i.val + iMin.val := by omega
                have hlt2 : i.val + iMin.val - vs.length < vs.length := by omega
                have hm : (i.val + iMin.val) % vs.length = i.val + iMin.val - vs.length := by
                  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
                rw [hm]
                have he : i.val + iMin.val - vs.length + vs.length - iMin.val = i.val := by omega
                rw [he]
            exact h1.trans (Nat.mod_eq_of_lt hi)
          right_inv := fun j ↦ by
            apply Fin.ext; dsimp
            have hj : j.val < vs.length := j.isLt
            have hm : ((j.val + vs.length - iMin.val) % vs.length + iMin.val) % vs.length =
                j.val % vs.length := by
              rw [Nat.mod_add_mod]
              have he : j.val + vs.length - iMin.val + iMin.val = j.val + vs.length := by omega
              rw [he, Nat.add_mod_right]
            exact hm.trans (Nat.mod_eq_of_lt hj) }
      have hget_w : ∀ i : Fin ws.length, ws.get i = vs.get (e i) :=
        fun i ↦ rotateList_get vs iMin.val i
      have hsum_eq :
          (∑ i : Fin vs.length,
            |dirProj θ (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ hpos⟩) -
              dirProj θ (vs.get i)|) =
          ∑ i : Fin ws.length,
            |dirProj θ (ws.get ⟨(i.val + 1) % ws.length, Nat.mod_lt _ (by omega)⟩) -
              dirProj θ (ws.get i)| := by
        symm
        refine Fintype.sum_equiv e _ _ fun i ↦ ?_
        rw [hget_w i, hget_w ⟨(i.val + 1) % ws.length, Nat.mod_lt _ (by omega)⟩]
        congr 2
        apply congrArg (fun idx ↦ dirProj θ (vs.get idx))
        apply Fin.ext; dsimp [e]
        have hm1 : (i.val + 1) % ws.length = (i.val + 1) % vs.length :=
          congrArg ((i.val + 1) % ·) hlen
        rw [hm1, Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1; ring
      have hmin_w : ∀ i : Fin ws.length,
          dirProj θ (ws.get ⟨0, by omega⟩) ≤ dirProj θ (ws.get i) := fun i ↦ by
        rw [hget_w ⟨0, by omega⟩, hget_w i]
        have h0 : e ⟨0, by omega⟩ = iMin := by
          apply Fin.ext; dsimp [e]; rw [zero_add, Nat.mod_eq_of_lt iMin.isLt]
        rw [h0]; exact hiMin (e i) (Finset.mem_univ _)
      obtain ⟨s, _, hs_max⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin ws.length ↦ dirProj θ (ws.get i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hmax_w : ∀ i : Fin ws.length, dirProj θ (ws.get i) ≤ dirProj θ (ws.get s) :=
        fun i ↦ hs_max i (Finset.mem_univ _)
      obtain ⟨hinc, hdec⟩ := ccw_dirProj_unimodal hccw_w (by omega) θ hmin_w hmax_w
      have hwidth_eq : polyWidth vs θ =
          dirProj θ (ws.get s) - dirProj θ (ws.get ⟨0, by omega⟩) := by
        unfold polyWidth
        simp only [hpos, ↓reduceDIte]
        have hsup : Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
            (fun i : Fin vs.length ↦ dirProj θ (vs.get i)) = dirProj θ (ws.get s) := by
          refine le_antisymm ?_ ?_
          · exact Finset.sup'_le _ _ fun j _ ↦ by
              have h := hmax_w (e.symm j); rw [hget_w, Equiv.apply_symm_apply] at h; exact h
          · rw [hget_w s]; exact Finset.le_sup' (fun i : Fin vs.length ↦ dirProj θ (vs.get i))
              (Finset.mem_univ (e s))
        have hinf : Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
            (fun i : Fin vs.length ↦ dirProj θ (vs.get i)) = dirProj θ (ws.get ⟨0, by omega⟩) := by
          refine le_antisymm ?_ ?_
          · rw [hget_w ⟨0, by omega⟩]
            exact Finset.inf'_le (fun i : Fin vs.length ↦ dirProj θ (vs.get i)) (Finset.mem_univ _)
          · exact Finset.le_inf' _ _ fun j _ ↦ by
              have h := hmin_w (e.symm j)
              rw [hget_w (e.symm j), Equiv.apply_symm_apply] at h; exact h
        rw [hsup, hinf]
      rw [hsum_eq, hwidth_eq]
      -- Split the cyclic sum at `s`: increasing on `[0, s)` and decreasing on `[s, m)`:
      let g : ℕ → ℝ := fun k ↦ dirProj θ (ws.get ⟨k % ws.length, Nat.mod_lt _ (by omega)⟩)
      have hfin_sum : (∑ i : Fin ws.length,
          |dirProj θ (ws.get ⟨(i.val + 1) % ws.length, Nat.mod_lt _ (by omega)⟩) -
            dirProj θ (ws.get i)|) =
          ∑ k ∈ Finset.range ws.length, |g (k + 1) - g k| := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ |g (k + 1) - g k|) ws.length]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmod : i.val % ws.length = i.val := Nat.mod_eq_of_lt i.isLt
        simp only [g, hmod]
      rw [hfin_sum]
      have hsplit : ∑ k ∈ Finset.range ws.length, |g (k + 1) - g k| =
          (∑ k ∈ Finset.range s.val, |g (k + 1) - g k|) +
          (∑ k ∈ Finset.Ico s.val ws.length, |g (k + 1) - g k|) := by
        have hdisj : Disjoint (Finset.range s.val) (Finset.Ico s.val ws.length) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
        have hunion : Finset.range s.val ∪ Finset.Ico s.val ws.length = Finset.range ws.length := by
          ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        rw [← Finset.sum_union hdisj, hunion]
      have hpart1 : ∑ k ∈ Finset.range s.val, |g (k + 1) - g k| = g s.val - g 0 := by
        have h1 : ∑ k ∈ Finset.range s.val, |g (k + 1) - g k| =
            ∑ k ∈ Finset.range s.val, (g (k + 1) - g k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hle := hinc k (by omega)
          have hm1 : k % ws.length = k := Nat.mod_eq_of_lt (by omega)
          have hm2 : (k + 1) % ws.length = k + 1 := Nat.mod_eq_of_lt (by omega)
          have hnn : 0 ≤ g (k + 1) - g k := by
            dsimp only [g]; simp only [hm1, hm2]; linarith
          exact abs_of_nonneg hnn
        rw [h1, Finset.sum_range_sub g s.val]
      have hpart2 : ∑ k ∈ Finset.Ico s.val ws.length, |g (k + 1) - g k| = g s.val - g 0 := by
        have h1 : ∑ k ∈ Finset.Ico s.val ws.length, |g (k + 1) - g k| =
            ∑ k ∈ Finset.Ico s.val ws.length, (g k - g (k + 1)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          have hle := hdec k hk.1 hk.2
          have hm1 : k % ws.length = k := Nat.mod_eq_of_lt hk.2
          have hnp : g (k + 1) - g k ≤ 0 := by
            dsimp only [g]; simp only [hm1]; linarith
          rw [abs_of_nonpos hnp]; ring
        rw [h1]
        have htele : ∀ n, s.val ≤ n →
            ∑ k ∈ Finset.Ico s.val n, (g k - g (k + 1)) = g s.val - g n := by
          intro n; induction n with
          | zero => intro h; rw [show s.val = 0 by omega]; simp
          | succ n ih =>
            intro h
            by_cases heq : s.val = n + 1
            · rw [heq]; simp
            · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]; ring
        rw [htele ws.length s.isLt.le]
        have hm0 : ws.length % ws.length = 0 := Nat.mod_self _
        have hgm : g ws.length = g 0 := by dsimp only [g]; simp [hm0]
        rw [hgm]
      rw [hsplit, hpart1, hpart2]
      have hgs : g s.val = dirProj θ (ws.get s) := by
        dsimp only [g]; congr 2; apply Fin.ext; exact Nat.mod_eq_of_lt s.isLt
      have hg0 : g 0 = dirProj θ (ws.get ⟨0, by omega⟩) := by
        dsimp only [g]; congr 2
      rw [hgs, hg0]; ring
    · have hlen2 : vs.length = 2 := by omega
      rcases List.length_eq_two.mp hlen2 with ⟨a, b, rfl⟩
      unfold polyWidth
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_lt_succ, ↓reduceDIte,
        Fin.sum_univ_two]
      have hsup : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
          (fun i : Fin 2 ↦ dirProj θ ([a, b].get i)) = max (dirProj θ a) (dirProj θ b) := by
        refine le_antisymm ?_ ?_
        · exact Finset.sup'_le _ _ fun i _ ↦ by
            fin_cases i
            · exact le_max_left _ _
            · exact le_max_right _ _
        · exact max_le
            (Finset.le_sup' (fun i : Fin 2 ↦ dirProj θ ([a, b].get i)) (Finset.mem_univ 0))
            (Finset.le_sup' (fun i : Fin 2 ↦ dirProj θ ([a, b].get i)) (Finset.mem_univ 1))
      have hinf : Finset.univ.inf' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
          (fun i : Fin 2 ↦ dirProj θ ([a, b].get i)) = min (dirProj θ a) (dirProj θ b) := by
        refine le_antisymm ?_ ?_
        · exact le_min
            (Finset.inf'_le (fun i : Fin 2 ↦ dirProj θ ([a, b].get i)) (Finset.mem_univ 0))
            (Finset.inf'_le (fun i : Fin 2 ↦ dirProj θ ([a, b].get i)) (Finset.mem_univ 1))
        · exact Finset.le_inf' _ _ fun i _ ↦ by
            fin_cases i
            · exact min_le_left _ _
            · exact min_le_right _ _
      change |dirProj θ b - dirProj θ a| + |dirProj θ a - dirProj θ b| =
        2 * (Finset.univ.sup' _ _ - Finset.univ.inf' _ _)
      rw [hsup, hinf, abs_sub_comm (dirProj θ a) (dirProj θ b)]
      rcases le_total (dirProj θ a) (dirProj θ b) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · simp only [h2, ↓reduceDIte]
    unfold polyWidth
    by_cases h0 : 0 < vs.length
    · have h1 : vs.length = 1 := by omega
      rcases List.length_eq_one_iff.mp h1 with ⟨a, rfl⟩
      simp only [List.length_cons, List.length_nil, zero_add, Nat.zero_lt_one, ↓reduceDIte]
      have hsup : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
          (fun i : Fin 1 ↦ dirProj θ ([a].get i)) = dirProj θ a := by
        refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i; exact le_refl _)
          (Finset.le_sup' (fun i : Fin 1 ↦ dirProj θ ([a].get i)) (Finset.mem_univ 0))
      have hinf : Finset.univ.inf' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
          (fun i : Fin 1 ↦ dirProj θ ([a].get i)) = dirProj θ a := by
        refine le_antisymm
          (Finset.inf'_le (fun i : Fin 1 ↦ dirProj θ ([a].get i)) (Finset.mem_univ 0))
          (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i; exact le_refl _)
      rw [hsup, hinf]; ring
    · simp [h0]

/-- Elementary integral `∫ θ in 0..2π, |cos θ| = 4`. -/
private theorem integral_abs_cos_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ|) = 4 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : Continuous (fun θ : ℝ ↦ |Real.cos θ|) := Real.continuous_cos.abs
  have hi1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) = 1 := by
    have hEq : (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ :=
      intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hθ
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)
    rw [hEq, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have hi2 : (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ|) = 2 := by
    have hEq : (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ|) =
        ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), -Real.cos θ :=
      intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hθ
        have hnp : Real.cos θ ≤ 0 := by
          have h1 : Real.cos θ = -Real.cos (θ - Real.pi) := by
            rw [Real.cos_sub_pi, neg_neg]
          rw [h1, neg_nonpos]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        exact abs_of_nonpos hnp
    rw [hEq, intervalIntegral.integral_neg, integral_cos]
    have h3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [h3, Real.sin_pi_div_two]; norm_num
  have hi3 : (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ|) = 1 := by
    have hEq : (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ|) =
        ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos θ :=
      intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hθ
        have hnn : 0 ≤ Real.cos θ := by
          have h1 : Real.cos θ = Real.cos (θ - 2 * Real.pi) := by rw [Real.cos_sub_two_pi]
          rw [h1]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        exact abs_of_nonneg hnn
    rw [hEq, integral_cos, Real.sin_two_pi]
    have h3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [h3]; norm_num
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (Real.pi / 2))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 2) (3 * Real.pi / 2))
  have h123 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (3 * Real.pi / 2))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (3 * Real.pi / 2) (2 * Real.pi))
  linarith

/-- Shifted periodic integral `∫ θ in 0..2π, |cos (θ - φ)| = 4`. -/
private theorem integral_abs_cos_sub_two_pi (φ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (θ - φ)|) = 4 := by
  have hc : Continuous (fun u : ℝ ↦ |Real.cos u|) := Real.continuous_cos.abs
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (θ + (-φ))|) =
      ∫ u in (-φ)..(2 * Real.pi - φ), |Real.cos u| := by
    simpa [sub_eq_add_neg, add_comm] using
      intervalIntegral.integral_comp_add_right (fun u ↦ |Real.cos u|) (-φ) (a := (0 : ℝ))
        (b := 2 * Real.pi)
  have hper : (∫ u in (2 * Real.pi - φ)..(2 * Real.pi), |Real.cos u|) =
      ∫ u in (-φ)..(0 : ℝ), |Real.cos u| := by
    have hcomp := intervalIntegral.integral_comp_add_right (fun u ↦ |Real.cos u|) (2 * Real.pi)
      (a := -φ) (b := 0)
    have hcongr : (∫ x in (-φ)..(0 : ℝ), |Real.cos (x + 2 * Real.pi)|) =
        ∫ x in (-φ)..(0 : ℝ), |Real.cos x| :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [Real.cos_add_two_pi]
    rw [hcongr] at hcomp
    have ha : -φ + 2 * Real.pi = 2 * Real.pi - φ := by ring
    have hb : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    rw [ha, hb] at hcomp; exact hcomp.symm
  have ha1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (-φ) (2 * Real.pi - φ))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (2 * Real.pi - φ) (2 * Real.pi))
  have ha2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (-φ) (0 : ℝ))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (2 * Real.pi))
  have hsub : (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (θ - φ)|) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (θ + (-φ))| := by
    refine intervalIntegral.integral_congr fun θ _ ↦ by rw [sub_eq_add_neg]
  rw [hsub, h1]
  linarith [integral_abs_cos_two_pi]

/-- Integral of `|dirProj θ q - dirProj θ p|` over `[0, 2π]` equals `4 * dist p q`. -/
private theorem integral_abs_dirProj_sub (p q : Point) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), |dirProj θ q - dirProj θ p|) = 4 * dist p q := by
  set r := dist p q
  by_cases hr0 : r = 0
  · have hpq : p = q := dist_eq_zero.mp hr0
    subst hpq
    simp [r]
  · have hr_pos : 0 < r := lt_of_le_of_ne dist_nonneg (Ne.symm hr0)
    set dx := q 0 - p 0; set dy := q 1 - p 1
    have hsq : dx ^ 2 + dy ^ 2 = r ^ 2 := by
      dsimp only [r, dx, dy]; rw [dist_eq_sqrt, Real.sq_sqrt (by positivity)]; ring
    have hdx_le : |dx / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      have : dx ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg dy]
      nlinarith [sq_abs dx, abs_nonneg dx]
    let φ := if 0 ≤ dy then Real.arccos (dx / r) else -Real.arccos (dx / r)
    have hcos : Real.cos φ = dx / r := by
      dsimp only [φ]
      split_ifs
      · exact Real.cos_arccos (abs_le.mp hdx_le).1 (abs_le.mp hdx_le).2
      · rw [Real.cos_neg]; exact Real.cos_arccos (abs_le.mp hdx_le).1 (abs_le.mp hdx_le).2
    have hsin : Real.sin φ = dy / r := by
      have h1 : 1 - (dx / r) ^ 2 = (dy / r) ^ 2 := by
        field_simp [hr_pos.ne']; linarith
      dsimp only [φ]
      split_ifs with hdy
      · rw [Real.sin_arccos, h1, Real.sqrt_sq (div_nonneg hdy hr_pos.le)]
      · push Not at hdy
        rw [Real.sin_neg, Real.sin_arccos, h1, Real.sqrt_sq_eq_abs,
          abs_of_neg (div_neg_of_neg_of_pos hdy hr_pos), neg_neg]
    have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), |dirProj θ q - dirProj θ p|) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), r * |Real.cos (θ - φ)| := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hEq : dirProj θ q - dirProj θ p = r * Real.cos (θ - φ) := by
        rw [Real.cos_sub, hcos, hsin]
        simp only [dirProj, dx, dy]; field_simp [hr_pos.ne']; ring
      rw [hEq, abs_mul, abs_of_pos hr_pos]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_abs_cos_sub_two_pi]
    ring

private theorem continuous_polyWidth (vs : List Point) : Continuous (polyWidth vs) := by
  unfold polyWidth
  split_ifs with h
  · have hproj : ∀ i : Fin vs.length, Continuous (fun θ ↦ dirProj θ (vs.get i)) := fun i ↦ by
      unfold dirProj; fun_prop
    have hsup : Continuous (fun θ ↦ Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
        (fun i : Fin vs.length ↦ dirProj θ (vs.get i))) := by
      have hgen : ∀ (s : Finset (Fin vs.length)) (hs : s.Nonempty),
          Continuous (fun θ ↦ s.sup' hs (fun i ↦ dirProj θ (vs.get i))) := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a => simpa using hproj a
        | cons a s' ha hs' ih =>
          have hEq : (fun θ ↦ (s'.cons a ha).sup' (Finset.cons_nonempty ha)
                (fun i ↦ dirProj θ (vs.get i))) =
              fun θ ↦ max (dirProj θ (vs.get a)) (s'.sup' hs' (fun i ↦ dirProj θ (vs.get i))) := by
            ext θ; exact Finset.sup'_cons hs' _
          rw [hEq]; exact (hproj a).max ih
      exact hgen _ _
    have hinf : Continuous (fun θ ↦ Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩
        (fun i : Fin vs.length ↦ dirProj θ (vs.get i))) := by
      have hgen : ∀ (s : Finset (Fin vs.length)) (hs : s.Nonempty),
          Continuous (fun θ ↦ s.inf' hs (fun i ↦ dirProj θ (vs.get i))) := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a => simpa using hproj a
        | cons a s' ha hs' ih =>
          have hEq : (fun θ ↦ (s'.cons a ha).inf' (Finset.cons_nonempty ha)
                (fun i ↦ dirProj θ (vs.get i))) =
              fun θ ↦ min (dirProj θ (vs.get a)) (s'.inf' hs' (fun i ↦ dirProj θ (vs.get i))) := by
            ext θ; exact Finset.inf'_cons hs' _
          rw [hEq]; exact (hproj a).min ih
      exact hgen _ _
    exact hsup.sub hinf
  · exact continuous_const

private theorem intervalIntegral_finset_sum_cont {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  have hcont : ∀ (t : Finset ι), (∀ i ∈ t, Continuous (f i)) →
      Continuous (fun x ↦ ∑ i ∈ t, f i x) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => intro _; simpa using continuous_const
    | cons j t hj ih =>
      intro h
      have hsum : (fun x ↦ ∑ i ∈ t.cons j hj, f i x) = fun x ↦ f j x + ∑ i ∈ t, f i x := by
        ext x; exact Finset.sum_cons hj
      rw [hsum]
      exact (h j (Finset.mem_cons_self j t)).add (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    have h1 : Continuous (f j) := hf j (Finset.mem_cons_self j s)
    have h2 : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      hcont s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ s.cons j hj, f i x) = fun x ↦ f j x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_cons hj
    rw [hsum, intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      Finset.sum_cons hj, ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- **Cauchy's Width-Integral Formula for Convex Polygons**: for every `IsCCWConvex` vertex list
`vs`, `2 * polyPerimeter vs = ∫ θ in 0..2π, polyWidth vs θ`. -/
theorem two_mul_polyPerimeter_eq_integral_width {vs : List Point} (hccw : IsCCWConvex vs) :
    2 * polyPerimeter vs = ∫ θ in (0 : ℝ)..(2 * Real.pi), polyWidth vs θ := by
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * polyWidth vs θ) = 4 * polyPerimeter vs := by
    have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * polyWidth vs θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (if h : 2 ≤ vs.length then
            ∑ i : Fin vs.length,
              |dirProj θ (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) -
                dirProj θ (vs.get i)|
          else 0) :=
      intervalIntegral.integral_congr fun θ _ ↦ (ccw_proj_sum_abs_eq hccw θ).symm
    rw [hcongr]
    split_ifs with h2
    · rw [polyPerimeter_of_two_le h2, intervalIntegral_finset_sum_cont]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ integral_abs_dirProj_sub _ _
      · intro i _
        unfold dirProj; fun_prop
    · rw [polyPerimeter_of_length_lt_two (by omega)]; simp
  rw [intervalIntegral.integral_const_mul] at h1
  linarith

/-! ## Section 5: Perimeter Monotonicity and Minkowski Box Padding -/

/-- Directional projection supremum over a convex hull equals the maximum over its vertices. -/
private theorem dirProj_le_sup_of_mem_convexHull {vs : List Point} (hpos : 0 < vs.length)
    (θ : ℝ) {p : Point} (hp : p ∈ convexHull ℝ {q | q ∈ vs}) :
    dirProj θ p ≤ Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ dirProj θ (vs.get i)) := by
  set M := Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    (fun i : Fin vs.length ↦ dirProj θ (vs.get i))
  have hconv : Convex ℝ {q : Point | dirProj θ q ≤ M} := by
    intro a ha b hb u v hu hv huv
    simp only [Set.mem_ofPred_eq, dirProj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
    calc (u * a 0 + v * b 0) * Real.cos θ + (u * a 1 + v * b 1) * Real.sin θ
        = u * (a 0 * Real.cos θ + a 1 * Real.sin θ) +
          v * (b 0 * Real.cos θ + b 1 * Real.sin θ) := by ring
      _ ≤ u * M + v * M := by nlinarith
      _ = M := by rw [← add_mul, huv, one_mul]
  have hsub : {q : Point | q ∈ vs} ⊆ {q : Point | dirProj θ q ≤ M} := by
    intro q hq
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hq
    rw [← hi]
    exact Finset.le_sup' (fun j : Fin vs.length ↦ dirProj θ (vs.get j)) (Finset.mem_univ i)
  exact convexHull_min hsub hconv hp

private theorem inf_le_dirProj_of_mem_convexHull {vs : List Point} (hpos : 0 < vs.length)
    (θ : ℝ) {p : Point} (hp : p ∈ convexHull ℝ {q | q ∈ vs}) :
    Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ (fun i : Fin vs.length ↦ dirProj θ (vs.get i)) ≤
      dirProj θ p := by
  set m := Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    (fun i : Fin vs.length ↦ dirProj θ (vs.get i))
  have hconv : Convex ℝ {q : Point | m ≤ dirProj θ q} := by
    intro a ha b hb u v hu hv huv
    simp only [Set.mem_ofPred_eq, dirProj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
    calc m = (u + v) * m := by rw [huv, one_mul]
      _ = u * m + v * m := by ring
      _ ≤ u * (a 0 * Real.cos θ + a 1 * Real.sin θ) +
          v * (b 0 * Real.cos θ + b 1 * Real.sin θ) := by nlinarith
      _ = (u * a 0 + v * b 0) * Real.cos θ + (u * a 1 + v * b 1) * Real.sin θ := by ring
  have hsub : {q : Point | q ∈ vs} ⊆ {q : Point | m ≤ dirProj θ q} := by
    intro q hq
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hq
    rw [← hi]
    exact Finset.inf'_le (fun j : Fin vs.length ↦ dirProj θ (vs.get j)) (Finset.mem_univ i)
  exact convexHull_min hsub hconv hp

/-- **Exact Perimeter Monotonicity**: if `convexHull ℝ vs ⊆ convexHull ℝ ws` for two `IsCCWConvex`
polygons, then `polyPerimeter vs ≤ polyPerimeter ws`. -/
theorem polyPerimeter_le_of_convexHull_subset {vs ws : List Point}
    (hvs : IsCCWConvex vs) (hws : IsCCWConvex ws)
    (hsub : convexHull ℝ {p | p ∈ vs} ⊆ convexHull ℝ {q | q ∈ ws}) :
    polyPerimeter vs ≤ polyPerimeter ws := by
  by_cases hv0 : vs.length = 0
  · have : vs = [] := List.eq_nil_of_length_eq_zero hv0
    subst this; simpa using polyPerimeter_nonneg ws
  · have hv_pos : 0 < vs.length := Nat.pos_of_ne_zero hv0
    have hw_pos : 0 < ws.length := by
      by_contra h0; push Not at h0
      have hw_nil : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv_mem : vs.get ⟨0, hv_pos⟩ ∈ convexHull ℝ {p | p ∈ vs} :=
        subset_convexHull ℝ _ (List.get_mem vs ⟨0, hv_pos⟩)
      have := hsub hv_mem
      rw [hw_nil] at this; simp at this
    have hwidth_le : ∀ θ : ℝ, polyWidth vs θ ≤ polyWidth ws θ := by
      intro θ
      unfold polyWidth
      simp only [hv_pos, hw_pos, ↓reduceDIte]
      have hsup : Finset.univ.sup' ⟨⟨0, hv_pos⟩, Finset.mem_univ _⟩
            (fun i : Fin vs.length ↦ dirProj θ (vs.get i)) ≤
          Finset.univ.sup' ⟨⟨0, hw_pos⟩, Finset.mem_univ _⟩
            (fun j : Fin ws.length ↦ dirProj θ (ws.get j)) :=
        Finset.sup'_le _ _ fun i _ ↦
          dirProj_le_sup_of_mem_convexHull hw_pos θ
            (hsub (subset_convexHull ℝ _ (List.get_mem vs i)))
      have hinf : Finset.univ.inf' ⟨⟨0, hw_pos⟩, Finset.mem_univ _⟩
            (fun j : Fin ws.length ↦ dirProj θ (ws.get j)) ≤
          Finset.univ.inf' ⟨⟨0, hv_pos⟩, Finset.mem_univ _⟩
            (fun i : Fin vs.length ↦ dirProj θ (vs.get i)) :=
        Finset.le_inf' _ _ fun i _ ↦
          inf_le_dirProj_of_mem_convexHull hw_pos θ
            (hsub (subset_convexHull ℝ _ (List.get_mem vs i)))
      linarith
    have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
      ((continuous_polyWidth vs).intervalIntegrable _ _)
      ((continuous_polyWidth ws).intervalIntegrable _ _)
      (fun θ _ ↦ hwidth_le θ)
    rw [← two_mul_polyPerimeter_eq_integral_width hvs,
      ← two_mul_polyPerimeter_eq_integral_width hws] at hint
    linarith

/-- **Minkowski Box-Padding Bound for Polygon Perimeter**: if every vertex `p ∈ vs` is within
`[-δx, δx] × [-δy, δy]` of some vertex `q ∈ ws` (for `IsCCWConvex` polygons `vs, ws`), then
`polyPerimeter vs ≤ polyPerimeter ws + 4 * δx + 4 * δy` (independent of vertex count `k`). -/
theorem polyPerimeter_le_add_box_pad {vs ws : List Point}
    (hvs : IsCCWConvex vs) (hws : IsCCWConvex ws)
    {δx δy : ℝ} (hδx : 0 ≤ δx) (hδy : 0 ≤ δy)
    (hclose : ∀ p ∈ vs, ∃ q ∈ convexHull ℝ {r | r ∈ ws},
      |p 0 - q 0| ≤ δx ∧ |p 1 - q 1| ≤ δy) :
    polyPerimeter vs ≤ polyPerimeter ws + 4 * δx + 4 * δy := by
  by_cases hv0 : vs.length = 0
  · have : vs = [] := List.eq_nil_of_length_eq_zero hv0
    subst this
    have hnn := polyPerimeter_nonneg ws
    have h0 : polyPerimeter [] = 0 := polyPerimeter_nil
    rw [h0]; linarith
  · have hv_pos : 0 < vs.length := Nat.pos_of_ne_zero hv0
    have hw_pos : 0 < ws.length := by
      obtain ⟨q, hq, _⟩ := hclose (vs.get ⟨0, hv_pos⟩) (List.get_mem vs ⟨0, hv_pos⟩)
      by_contra h0
      have hw0 : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hw0] at hq; simp at hq
    have hwidth_le : ∀ θ : ℝ,
        polyWidth vs θ ≤ polyWidth ws θ + 2 * δx * |Real.cos θ| + 2 * δy * |Real.sin θ| := by
      intro θ
      unfold polyWidth
      simp only [hv_pos, hw_pos, ↓reduceDIte]
      have hdiff : ∀ p q : Point, |p 0 - q 0| ≤ δx → |p 1 - q 1| ≤ δy →
          |dirProj θ p - dirProj θ q| ≤ δx * |Real.cos θ| + δy * |Real.sin θ| := by
        intro p q hx hy
        have hEq : dirProj θ p - dirProj θ q =
            (p 0 - q 0) * Real.cos θ + (p 1 - q 1) * Real.sin θ := by
          simp only [dirProj]; ring
        rw [hEq]
        calc |(p 0 - q 0) * Real.cos θ + (p 1 - q 1) * Real.sin θ|
            ≤ |(p 0 - q 0) * Real.cos θ| + |(p 1 - q 1) * Real.sin θ| := abs_add_le _ _
          _ = |p 0 - q 0| * |Real.cos θ| + |p 1 - q 1| * |Real.sin θ| := by rw [abs_mul, abs_mul]
          _ ≤ δx * |Real.cos θ| + δy * |Real.sin θ| :=
              add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
      have hsup_hull : ∀ q ∈ convexHull ℝ {r | r ∈ ws},
          dirProj θ q ≤ Finset.univ.sup' ⟨⟨0, hw_pos⟩, Finset.mem_univ _⟩
            (fun j : Fin ws.length ↦ dirProj θ (ws.get j)) := by
        set M := Finset.univ.sup' ⟨⟨0, hw_pos⟩, Finset.mem_univ _⟩
          (fun j : Fin ws.length ↦ dirProj θ (ws.get j))
        have hconv : Convex ℝ {q : Point | dirProj θ q ≤ M} := fun a ha b hb u v hu hv huv ↦ by
          simp only [Set.mem_ofPred_eq, dirProj, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul] at ha hb ⊢
          linarith [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hv,
            show u * M + v * M = M by rw [← add_mul, huv, one_mul]]
        exact convexHull_min (fun q hq ↦ by
          obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hq
          exact Finset.le_sup' (fun k : Fin ws.length ↦ dirProj θ (ws.get k))
            (Finset.mem_univ j)) hconv
      have hinf_hull : ∀ q ∈ convexHull ℝ {r | r ∈ ws},
          Finset.univ.inf' ⟨⟨0, hw_pos⟩, Finset.mem_univ _⟩
            (fun j : Fin ws.length ↦ dirProj θ (ws.get j)) ≤ dirProj θ q := by
        set m := Finset.univ.inf' ⟨⟨0, hw_pos⟩, Finset.mem_univ _⟩
          (fun j : Fin ws.length ↦ dirProj θ (ws.get j))
        have hconv : Convex ℝ {q : Point | m ≤ dirProj θ q} := fun a ha b hb u v hu hv huv ↦ by
          simp only [Set.mem_ofPred_eq, dirProj, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul] at ha hb ⊢
          linarith [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hv,
            show u * m + v * m = m by rw [← add_mul, huv, one_mul]]
        exact convexHull_min (fun q hq ↦ by
          obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hq
          exact Finset.inf'_le (fun k : Fin ws.length ↦ dirProj θ (ws.get k))
            (Finset.mem_univ j)) hconv
      have hsup : Finset.univ.sup' ⟨⟨0, hv_pos⟩, Finset.mem_univ _⟩
            (fun i : Fin vs.length ↦ dirProj θ (vs.get i)) ≤
          Finset.univ.sup' ⟨⟨0, hw_pos⟩, Finset.mem_univ _⟩
            (fun j : Fin ws.length ↦ dirProj θ (ws.get j)) +
            δx * |Real.cos θ| + δy * |Real.sin θ| :=
        Finset.sup'_le _ _ fun i _ ↦ by
          obtain ⟨q, hq, hx, hy⟩ := hclose (vs.get i) (List.get_mem vs i)
          linarith [hsup_hull q hq, (abs_le.mp (hdiff _ _ hx hy)).2]
      have hinf : Finset.univ.inf' ⟨⟨0, hw_pos⟩, Finset.mem_univ _⟩
            (fun j : Fin ws.length ↦ dirProj θ (ws.get j)) -
            δx * |Real.cos θ| - δy * |Real.sin θ| ≤
          Finset.univ.inf' ⟨⟨0, hv_pos⟩, Finset.mem_univ _⟩
            (fun i : Fin vs.length ↦ dirProj θ (vs.get i)) :=
        Finset.le_inf' _ _ fun i _ ↦ by
          obtain ⟨q, hq, hx, hy⟩ := hclose (vs.get i) (List.get_mem vs i)
          linarith [hinf_hull q hq, (abs_le.mp (hdiff _ _ hx hy)).1]
      linarith
    have hsin_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.sin θ|) = 4 := by
      rw [intervalIntegral.integral_congr (g := fun θ ↦ |Real.cos (θ - Real.pi / 2)|)
          fun θ _ ↦ by dsimp only; rw [Real.cos_sub_pi_div_two],
        integral_abs_cos_sub_two_pi]
    have hci_w := (continuous_polyWidth ws).intervalIntegrable (μ := MeasureTheory.volume)
      0 (2 * Real.pi)
    have hci_c : IntervalIntegrable (fun θ ↦ 2 * δx * |Real.cos θ|)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul Real.continuous_cos.abs).intervalIntegrable _ _
    have hci_s : IntervalIntegrable (fun θ ↦ 2 * δy * |Real.sin θ|)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul Real.continuous_sin.abs).intervalIntegrable _ _
    have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
      ((continuous_polyWidth vs).intervalIntegrable _ _) ((hci_w.add hci_c).add hci_s)
      (fun θ _ ↦ hwidth_le θ)
    rw [intervalIntegral.integral_add (hci_w.add hci_c) hci_s,
      intervalIntegral.integral_add hci_w hci_c, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_abs_cos_two_pi, hsin_int,
      ← two_mul_polyPerimeter_eq_integral_width hvs,
      ← two_mul_polyPerimeter_eq_integral_width hws] at hint
    linarith

end Papers.arxiv_2206_02396
