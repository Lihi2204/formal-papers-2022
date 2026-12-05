module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASAndrewHull

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Vertex-Count Cap Lemma and Uniform Combination Bounds

This module proves that every convex polygon inside a 1.5D terrain with `m` upper edges is
contained in a terrain convex polygon with at most `m + 3` vertices (`exists_cap_polygon`,
`maxKGonPerimeter_eq_min`, `maxKGonArea_eq_min`), and provides uniform factorial-absorbed bounds on
`∑_{r=0}^k Choose(N, r)` (`sum_choose_le_uniform`).

## Main results

* `Papers.arxiv_2206_02396.exists_cap_polygon`,
  `Papers.arxiv_2206_02396.maxKGonPerimeter_eq_min`, and
  `Papers.arxiv_2206_02396.maxKGonArea_eq_min`.
* `Papers.arxiv_2206_02396.pow_le_pow_self_mul_factorial`,
  `Papers.arxiv_2206_02396.choose_le_uniform_eps`, and
  `Papers.arxiv_2206_02396.sum_choose_le_uniform`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Section 2: Vertex-Count Cap Lemma (`k_eff = min k (T.m + 3)`) -/

/-- Three-point secant slope monotonicity for a convex function on `[a, b]`. -/
private theorem convexOn_secant_le {g : ℝ → ℝ} {a b x y z : ℝ}
    (hg : ConvexOn ℝ (Icc a b) g)
    (hx : x ∈ Icc a b) (hz : z ∈ Icc a b) (hxy : x < y) (hyz : y < z) :
    (g y - g x) / (y - x) ≤ (g z - g y) / (z - y) := by
  have hxz : 0 < z - x := by linarith
  set t := (y - x) / (z - x)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hxz.le
  have ht1 : t ≤ 1 := (div_le_one hxz).mpr (by linarith)
  have hy_eq : (1 - t) * x + t * z = y := by
    dsimp only [t]; field_simp [hxz.ne']; ring
  have hc := hg.2 hx hz (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul] at hc
  rw [hy_eq] at hc
  rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  have hmul : (z - x) * g y ≤ (z - y) * g x + (y - x) * g z := by
    have h1 : (z - x) * ((1 - t) * g x + t * g z) = (z - y) * g x + (y - x) * g z := by
      dsimp only [t]; field_simp [hxz.ne']; ring
    nlinarith
  nlinarith

/-- Continuity-free supporting-line separation: for any convex `g` on `[a, b]` that is nonnegative
on a subinterval `[aj, bj]` (`a ≤ aj < bj ≤ b`), there exists an affine minorant `m * x + c ≤ g x`
on all of `[a, b]` which is nonnegative on `[aj, bj]`. -/
private theorem convexOn_exists_affine_minorant {g : ℝ → ℝ} {a b aj bj : ℝ}
    (hg : ConvexOn ℝ (Icc a b) g) (ha : a ≤ aj) (hab : aj < bj) (hb : bj ≤ b)
    (hnn : ∀ x ∈ Icc aj bj, 0 ≤ g x) :
    ∃ m c : ℝ, (∀ x ∈ Icc a b, m * x + c ≤ g x) ∧ (∀ x ∈ Icc aj bj, 0 ≤ m * x + c) := by
  by_cases hall : ∀ x ∈ Icc a b, 0 ≤ g x
  · exact ⟨0, 0, fun x hx ↦ by simpa using hall x hx, fun _ _ ↦ by simp⟩
  · push Not at hall
    obtain ⟨x0, hx0_mem, hx0_neg⟩ := hall
    rcases lt_or_ge x0 aj with hleft | hge_aj
    · -- `x0 < aj`: take supremum of left secants at `aj`:
      let S := {s : ℝ | ∃ x ∈ Ico a aj, s = (g aj - g x) / (aj - x)}
      have hS_ne : S.Nonempty := ⟨(g aj - g x0) / (aj - x0), x0, ⟨hx0_mem.1, hleft⟩, rfl⟩
      have hS_bdd : ∀ y ∈ Ioc aj b, ∀ s ∈ S, s ≤ (g y - g aj) / (y - aj) := by
        rintro y hy s ⟨x, hx, rfl⟩
        exact convexOn_secant_le hg ⟨hx.1, hx.2.le.trans (hab.le.trans hb)⟩
          ⟨ha.trans hy.1.le, hy.2⟩ hx.2 hy.1
      have hS_bd : BddAbove S := ⟨(g bj - g aj) / (bj - aj), hS_bdd bj ⟨hab, hb⟩⟩
      set m := sSup S
      have hm_pos : 0 < m := by
        have h0 : 0 < (g aj - g x0) / (aj - x0) :=
          div_pos (by linarith [hnn aj ⟨le_refl _, hab.le⟩]) (sub_pos.mpr hleft)
        exact lt_of_lt_of_le h0 (le_csSup hS_bd ⟨x0, ⟨hx0_mem.1, hleft⟩, rfl⟩)
      refine ⟨m, g aj - m * aj, ?_, ?_⟩
      · intro x hx
        rcases lt_trichotomy x aj with hlt | rfl | hgt
        · have hle : (g aj - g x) / (aj - x) ≤ m := le_csSup hS_bd ⟨x, ⟨hx.1, hlt⟩, rfl⟩
          have := (div_le_iff₀ (sub_pos.mpr hlt)).mp hle
          nlinarith
        · linarith
        · have hle : m ≤ (g x - g aj) / (x - aj) := csSup_le hS_ne (hS_bdd x ⟨hgt, hx.2⟩)
          have := (le_div_iff₀ (sub_pos.mpr hgt)).mp hle
          nlinarith
      · intro x hx
        have h1 : 0 ≤ g aj := hnn aj ⟨le_refl _, hab.le⟩
        nlinarith [hx.1]
    · -- Must have `bj < x0`: take infimum of right secants at `bj`:
      have hright : bj < x0 := by
        by_contra hle; push Not at hle; linarith [hnn x0 ⟨hge_aj, hle⟩]
      let S := {s : ℝ | ∃ y ∈ Ioc bj b, s = (g y - g bj) / (y - bj)}
      have hS_ne : S.Nonempty := ⟨(g x0 - g bj) / (x0 - bj), x0, ⟨hright, hx0_mem.2⟩, rfl⟩
      have hS_bdd : ∀ x ∈ Ico a bj, ∀ s ∈ S, (g bj - g x) / (bj - x) ≤ s := by
        rintro x hx s ⟨y, hy, rfl⟩
        exact convexOn_secant_le hg ⟨hx.1, hx.2.le.trans hb⟩
          ⟨(ha.trans hab.le).trans hy.1.le, hy.2⟩ hx.2 hy.1
      have hS_bd : BddBelow S := ⟨(g bj - g aj) / (bj - aj), hS_bdd aj ⟨ha, hab⟩⟩
      set m := sInf S
      have hm_neg : m < 0 := by
        have h0 : (g x0 - g bj) / (x0 - bj) < 0 :=
          div_neg_of_neg_of_pos (by linarith [hnn bj ⟨hab.le, le_refl _⟩]) (sub_pos.mpr hright)
        exact lt_of_le_of_lt (csInf_le hS_bd ⟨x0, ⟨hright, hx0_mem.2⟩, rfl⟩) h0
      refine ⟨m, g bj - m * bj, ?_, ?_⟩
      · intro x hx
        rcases lt_trichotomy x bj with hlt | rfl | hgt
        · have hle : (g bj - g x) / (bj - x) ≤ m := le_csInf hS_ne (hS_bdd x ⟨hx.1, hlt⟩)
          have := (div_le_iff₀ (sub_pos.mpr hlt)).mp hle
          nlinarith
        · linarith
        · have hle : m ≤ (g x - g bj) / (x - bj) := csInf_le hS_bd ⟨x, ⟨hgt, hx.2⟩, rfl⟩
          have := (le_div_iff₀ (sub_pos.mpr hgt)).mp hle
          nlinarith
      · intro x hx
        have h1 : 0 ≤ g bj := hnn bj ⟨hab.le, le_refl _⟩
        nlinarith [hx.2]

/-- Pointwise minimum of a nonempty list of affine functions `m * x + d`. -/
private def minAffine : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | [p], x => p.1 * x + p.2
  | p :: q :: rest, x => min (p.1 * x + p.2) (minAffine (q :: rest) x)

private theorem minAffine_le {ls : List (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ ls) (x : ℝ) :
    minAffine ls x ≤ p.1 * x + p.2 := by
  induction ls with
  | nil => simp at hp
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hp; subst hp; simp [minAffine]
    | cons b tail =>
      simp only [minAffine]
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hp')

private theorem le_minAffine {ls : List (ℝ × ℝ)} (hne : ls ≠ []) {y x : ℝ}
    (h : ∀ p ∈ ls, y ≤ p.1 * x + p.2) : y ≤ minAffine ls x := by
  induction ls with
  | nil => exact (hne rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil => exact h a (by simp)
    | cons b tail =>
      simp only [minAffine]
      exact le_min (h a (by simp)) (ih (List.cons_ne_nil _ _) fun p hp ↦ h p (by simp [hp]))

private theorem concaveOn_minAffine {ls : List (ℝ × ℝ)} (hne : ls ≠ []) (s : Set ℝ)
    (hs : Convex ℝ s) : ConcaveOn ℝ s (minAffine ls) := by
  refine ⟨hs, fun x₁ _ x₂ _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_minAffine hne fun p hp ↦ ?_
  have h1 := minAffine_le hp x₁
  have h2 := minAffine_le hp x₂
  have hid : p.1 * (u * x₁ + v * x₂) + p.2 = u * (p.1 * x₁ + p.2) + v * (p.1 * x₂ + p.2) := by
    have : p.2 = (u + v) * p.2 := by rw [huv, one_mul]
    nth_rw 1 [this]; ring
  rw [hid]; nlinarith

/-- Every lower envelope of `r` affine functions on `[a, b]` (`a < b`) is piecewise-affine with at
most `r + 1` breakpoints (so at most `r` linear segments). -/
private theorem minAffine_breakpoints {a b : ℝ} (hab : a < b) :
    ∀ (ls : List (ℝ × ℝ)), ls ≠ [] →
      ∃ xs : List ℝ,
        xs.length ≤ ls.length + 1 ∧
        xs.head? = some a ∧
        xs.getLast? = some b ∧
        xs.Pairwise (· < ·) ∧
        ∀ i : ℕ, (hi : i + 1 < xs.length) →
          ∃ p ∈ ls, ∀ x ∈ Icc (xs.get ⟨i, by omega⟩) (xs.get ⟨i + 1, hi⟩),
            minAffine ls x = p.1 * x + p.2 := by
  intro ls
  induction ls with
  | nil => intro h; exact (h rfl).elim
  | cons cur rest ih =>
    intro _
    cases rest with
    | nil =>
      refine ⟨[a, b], by simp, by simp, by simp, by simp [hab], fun i hi ↦ ?_⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact ⟨cur, by simp, fun x _ ↦ rfl⟩
    | cons nxt tail =>
      set R := nxt :: tail
      obtain ⟨xs, hlen, hhead, hlast, hpw, hseg⟩ := ih (List.cons_ne_nil _ _)
      have hxs_ne : xs ≠ [] := by intro h0; rw [h0] at hhead; simp at hhead
      have hxs_len2 : 2 ≤ xs.length := by
        by_contra hlt2
        have h1 : xs.length = 1 := by have := List.length_pos_of_ne_nil hxs_ne; omega
        rcases List.length_eq_one_iff.mp h1 with ⟨x, hx⟩
        rw [hx] at hhead hlast; simp at hhead hlast; linarith
      set s := xs.length - 1
      have hs_pos : 0 < s := by omega
      have hxs0 : xs.get ⟨0, by omega⟩ = a := by
        rw [List.head?_eq_some_head hxs_ne, Option.some.injEq] at hhead
        simpa [List.head_eq_getElem_zero] using hhead
      have hxss : xs.get ⟨s, by omega⟩ = b := by
        rw [List.getLast?_eq_some_getLast hxs_ne, Option.some.injEq] at hlast
        simpa [List.getLast_eq_getElem] using hlast
      have hmono : ∀ i j : Fin xs.length, i < j → xs.get i < xs.get j :=
        List.pairwise_iff_get.mp hpw
      have hxs_in : ∀ i : Fin xs.length, xs.get i ∈ Icc a b := by
        intro i
        constructor
        · by_cases hi0 : i.val = 0
          · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hxs0]
          · rw [← hxs0]; exact (hmono ⟨0, by omega⟩ i (Fin.lt_def.mpr (by dsimp; omega))).le
        · by_cases his : i.val = s
          · rw [show i = ⟨s, by omega⟩ from Fin.ext his, hxss]
          · rw [← hxss]
            exact (hmono i ⟨s, by omega⟩ (Fin.lt_def.mpr (by have := i.isLt; dsimp; omega))).le
      let h : ℝ → ℝ := fun x ↦ minAffine R x - (cur.1 * x + cur.2)
      have hh_conc : ConcaveOn ℝ (Icc a b) h := by
        have hR := concaveOn_minAffine (ls := R) (List.cons_ne_nil _ _) (Icc a b) (convex_Icc a b)
        refine ⟨convex_Icc a b, fun x₁ hx₁ x₂ hx₂ u v hu hv huv ↦ ?_⟩
        have hc := hR.2 hx₁ hx₂ hu hv huv
        simp only [smul_eq_mul, h] at hc ⊢
        have hid : cur.1 * (u * x₁ + v * x₂) + cur.2 =
            u * (cur.1 * x₁ + cur.2) + v * (cur.1 * x₂ + cur.2) := by
          have : cur.2 = (u + v) * cur.2 := by rw [huv, one_mul]
          nth_rw 1 [this]; ring
        linarith
      have hmin_eq : ∀ x, minAffine (cur :: R) x = min (cur.1 * x + cur.2) (minAffine R x) :=
        fun _ ↦ rfl
      by_cases hex : ∃ i : Fin xs.length, 0 < h (xs.get i)
      · -- `posSet` is nonempty; take first `iL` and last `iR` with `0 < h (xs[i])`:
        let posFin : Finset (Fin xs.length) := Finset.univ.filter fun i ↦ 0 < h (xs.get i)
        have hpos_ne : posFin.Nonempty := by
          obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        let iL := posFin.min' hpos_ne
        let iR := posFin.max' hpos_ne
        have hiL_pos : 0 < h (xs.get iL) := (Finset.mem_filter.mp (posFin.min'_mem hpos_ne)).2
        have hiR_pos : 0 < h (xs.get iR) := (Finset.mem_filter.mp (posFin.max'_mem hpos_ne)).2
        have hiLR : iL.val ≤ iR.val := Finset.min'_le posFin iR (posFin.max'_mem hpos_ne)
        have hlt_iL : ∀ j : Fin xs.length, j.val < iL.val → h (xs.get j) ≤ 0 := by
          intro j hj; by_contra hgt; push Not at hgt
          have hmem : j ∈ posFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
          have hle := posFin.min'_le j hmem
          exact not_le.mpr hj hle
        have hgt_iR : ∀ j : Fin xs.length, iR.val < j.val → h (xs.get j) ≤ 0 := by
          intro j hj; by_contra hgt; push Not at hgt
          have hmem : j ∈ posFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
          have hle := posFin.le_max' j hmem
          exact not_le.mpr hj hle
        -- Left prefix ending at `p`:
        have hleft_ex : ∃ (p : ℝ) (L : List ℝ),
            L.length ≤ iL.val + 1 ∧ L.head? = some a ∧ L.getLast? = some p ∧
            L.Pairwise (· < ·) ∧ (iL.val = 0 → p = a) ∧
            (0 < iL.val →
              xs.get ⟨iL.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) iL.isLt⟩ ≤ p ∧
                p < xs.get iL) ∧
            0 ≤ h p ∧
            (∀ k : ℕ, (hk : k + 1 < L.length) →
              ∃ q ∈ R, ∀ x ∈ Icc (L.get ⟨k, by omega⟩) (L.get ⟨k + 1, hk⟩),
                minAffine (cur :: R) x = q.1 * x + q.2) := by
          by_cases hiL0 : iL.val = 0
          · refine ⟨a, [a], by simp, by simp, by simp, by simp, fun _ ↦ rfl,
              fun h0 ↦ (h0.ne' hiL0).elim, ?_, fun k hk ↦ by simp at hk⟩
            have : xs.get iL = a := by rw [show iL = ⟨0, by omega⟩ from Fin.ext hiL0, hxs0]
            rw [← this]; exact hiL_pos.le
          · have hiL_gt : 0 < iL.val := by omega
            set x0 := xs.get ⟨iL.val - 1, by omega⟩
            set x1 := xs.get iL
            have hx01 : x0 < x1 :=
              hmono ⟨iL.val - 1, by omega⟩ iL (Fin.lt_def.mpr (by dsimp; omega))
            have hh0 : h x0 ≤ 0 := hlt_iL ⟨iL.val - 1, by omega⟩ (by dsimp; omega)
            obtain ⟨q_seg, hq_mem, hq_eq⟩ := hseg (iL.val - 1) (by omega)
            have hq_eq' : ∀ x ∈ Icc x0 x1, minAffine R x = q_seg.1 * x + q_seg.2 := by
              intro x hx
              have h1 : xs.get ⟨iL.val - 1 + 1, by omega⟩ = x1 :=
                congrArg xs.get (Fin.ext (by dsimp; omega))
              exact hq_eq x (h1 ▸ hx)
            have hprefix_seg : ∀ k : ℕ, (hk : k + 1 < iL.val) →
                ∃ q ∈ R, ∀ x ∈ Icc ((xs.take iL.val).get ⟨k, by rw [List.length_take]; omega⟩)
                  ((xs.take iL.val).get ⟨k + 1, by rw [List.length_take]; omega⟩),
                  minAffine (cur :: R) x = q.1 * x + q.2 := by
              intro k hk
              obtain ⟨q, hqR, hqe⟩ := hseg k (by omega)
              refine ⟨q, hqR, fun x hx ↦ ?_⟩
              have hg1 : (xs.take iL.val).get ⟨k, by rw [List.length_take]; omega⟩ =
                  xs.get ⟨k, by omega⟩ := by simp [List.get_eq_getElem]
              have hg2 : (xs.take iL.val).get ⟨k + 1, by rw [List.length_take]; omega⟩ =
                  xs.get ⟨k + 1, by omega⟩ := by simp [List.get_eq_getElem]
              rw [hg1, hg2] at hx
              have h0 : h (xs.get ⟨k, by omega⟩) ≤ 0 := hlt_iL ⟨k, by omega⟩ (by dsimp; omega)
              have h1 : h (xs.get ⟨k + 1, by omega⟩) ≤ 0 :=
                hlt_iL ⟨k + 1, by omega⟩ (by dsimp; omega)
              have hlt_k : xs.get ⟨k, by omega⟩ < xs.get ⟨k + 1, by omega⟩ :=
                hmono ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
              have hhx : h x ≤ 0 := by
                set t := (x - xs.get ⟨k, by omega⟩) /
                  (xs.get ⟨k + 1, by omega⟩ - xs.get ⟨k, by omega⟩)
                have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt_k).le
                have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt_k)).mpr (by linarith [hx.2])
                have hxa : h x = (1 - t) * h (xs.get ⟨k, by omega⟩) +
                    t * h (xs.get ⟨k + 1, by omega⟩) := by
                  dsimp only [h]
                  rw [hqe x hx, hqe _ ⟨le_refl _, hlt_k.le⟩, hqe _ ⟨hlt_k.le, le_refl _⟩]
                  dsimp only [t]; field_simp [(sub_pos.mpr hlt_k).ne']; ring
                have hm1 : (1 - t) * h (xs.get ⟨k, by omega⟩) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) h0
                have hm2 : t * h (xs.get ⟨k + 1, by omega⟩) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos ht0 h1
                linarith
              rw [hmin_eq, min_eq_right (by dsimp only [h] at hhx; linarith), hqe x hx]
            rcases eq_or_lt_of_le hh0 with hh0_eq | hh0_neg
            · -- `p = x0` (already the last element of `xs.take iL.val`):
              refine ⟨x0, xs.take iL.val, by rw [List.length_take]; omega, ?_, ?_,
                hpw.sublist (List.take_sublist _ _), fun h0 ↦ (hiL0 h0).elim,
                fun _ ↦ ⟨le_refl _, hx01⟩, hh0_eq.ge, ?_⟩
              · have hne_t : xs.take iL.val ≠ [] := by
                  intro h0; have := congrArg List.length h0; simp at this; omega
                rw [List.head?_eq_some_head hne_t, List.head_eq_getElem_zero]
                simp [List.getElem_take, ← hxs0]
              · have hne_t : xs.take iL.val ≠ [] := by
                  intro h0; have := congrArg List.length h0; simp at this; omega
                rw [List.getLast?_eq_some_getLast hne_t, List.getLast_eq_getElem]
                congr 1; simp only [List.length_take, Nat.min_eq_left iL.isLt.le, List.getElem_take]
                rfl
              · intro k hk
                rw [List.length_take, Nat.min_eq_left iL.isLt.le] at hk
                exact hprefix_seg k hk
            · -- `x0 < p < x1` where `h p = 0`:
              set t := (-h x0) / (h x1 - h x0)
              have hd_pos : 0 < h x1 - h x0 := by linarith
              have ht0 : 0 < t := div_pos (by linarith) hd_pos
              have ht1 : t < 1 := (div_lt_one hd_pos).mpr (by linarith)
              set p := x0 + t * (x1 - x0)
              have hx0p : x0 < p := by dsimp only [p]; nlinarith
              have hpx1 : p < x1 := by dsimp only [p]; nlinarith
              have hhp : h p = 0 := by
                dsimp only [h]
                rw [hq_eq' p ⟨hx0p.le, hpx1.le⟩]
                have he0 : minAffine R x0 = q_seg.1 * x0 + q_seg.2 := hq_eq' x0 ⟨le_refl _, hx01.le⟩
                have he1 : minAffine R x1 = q_seg.1 * x1 + q_seg.2 := hq_eq' x1 ⟨hx01.le, le_refl _⟩
                have hdiff : h x1 - h x0 = (q_seg.1 - cur.1) * (x1 - x0) := by
                  dsimp only [h]; rw [he0, he1]; ring
                dsimp only [p, t]; rw [hdiff] at hd_pos ⊢
                have hdx01 : x1 - x0 ≠ 0 := (sub_pos.mpr hx01).ne'
                have hslope : q_seg.1 - cur.1 ≠ 0 := by
                  intro hz; rw [hz, zero_mul] at hd_pos; exact lt_irrefl 0 hd_pos
                dsimp only [h]; rw [he0]
                field_simp [hdx01, hslope]; ring
              have hne_t : xs.take iL.val ≠ [] := by
                intro h0; have := congrArg List.length h0; simp at this; omega
              refine ⟨p, xs.take iL.val ++ [p], by simp [List.length_take], ?_, ?_, ?_,
                fun h0 ↦ (hiL0 h0).elim, fun _ ↦ ⟨hx0p.le, hpx1⟩, hhp.ge, ?_⟩
              · rw [List.head?_append_of_ne_nil _ hne_t, List.head?_eq_some_head hne_t,
                  List.head_eq_getElem_zero]
                simp [List.getElem_take, ← hxs0]
              · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp
              · rw [List.pairwise_append]
                refine ⟨hpw.sublist (List.take_sublist _ _), by simp, fun y hy z hz ↦ ?_⟩
                simp only [List.mem_singleton] at hz; subst hz
                obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
                have hj_lt : j.val < iL.val := Nat.lt_of_lt_of_le j.isLt
                  (by rw [List.length_take]; exact Nat.min_le_left _ _)
                have hj_eq : (xs.take iL.val).get j = xs.get ⟨j.val, by omega⟩ := by
                  simp [List.get_eq_getElem]
                rw [hj_eq]
                by_cases hj_last : j.val = iL.val - 1
                · rw [show (⟨j.val, by omega⟩ : Fin xs.length) = ⟨iL.val - 1, by omega⟩ from
                    Fin.ext hj_last]; exact hx0p
                · exact (hmono ⟨j.val, by omega⟩ ⟨iL.val - 1, by omega⟩
                    (Fin.lt_def.mpr (by dsimp; omega))).trans hx0p
              · intro k hk
                have hlt_len : (xs.take iL.val).length = iL.val := by
                  rw [List.length_take]; exact Nat.min_eq_left iL.isLt.le
                rw [List.length_append, hlt_len, List.length_singleton] at hk
                by_cases hk_last : k + 1 = iL.val
                · refine ⟨q_seg, hq_mem, fun x hx ↦ ?_⟩
                  have hg1 : (xs.take iL.val ++ [p]).get ⟨k, by simp [hlt_len]; omega⟩ = x0 := by
                    simp only [List.get_eq_getElem]
                    rw [List.getElem_append_left (by omega), List.getElem_take]
                    exact congrArg xs.get (Fin.ext (by dsimp; omega))
                  have hg2 : (xs.take iL.val ++ [p]).get ⟨k + 1, by simp [hlt_len]; omega⟩ = p := by
                    simp only [List.get_eq_getElem]
                    rw [List.getElem_append_right (by omega)]
                    simp [hlt_len, hk_last]
                  rw [hg1, hg2] at hx
                  have hhx : h x ≤ 0 := by
                    set u := (x - x0) / (p - x0)
                    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hx0p).le
                    have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hx0p)).mpr (by linarith [hx.2])
                    have hxa : h x = (1 - u) * h x0 + u * h p := by
                      dsimp only [h]
                      rw [hq_eq' x ⟨hx.1, hx.2.trans hpx1.le⟩,
                        hq_eq' x0 ⟨le_refl _, hx01.le⟩, hq_eq' p ⟨hx0p.le, hpx1.le⟩]
                      dsimp only [u]; field_simp [(sub_pos.mpr hx0p).ne']; ring
                    rw [hxa, hhp]; nlinarith
                  rw [hmin_eq, min_eq_right (by dsimp only [h] at hhx; linarith),
                    hq_eq' x ⟨hx.1, hx.2.trans hpx1.le⟩]
                · obtain ⟨q, hqR, hqe⟩ := hprefix_seg k (by omega)
                  refine ⟨q, hqR, fun x hx ↦ ?_⟩
                  have hg1 : (xs.take iL.val ++ [p]).get ⟨k, by simp [hlt_len]; omega⟩ =
                      (xs.take iL.val).get ⟨k, by omega⟩ := by
                    simp only [List.get_eq_getElem]; rw [List.getElem_append_left (by omega)]
                  have hg2 : (xs.take iL.val ++ [p]).get ⟨k + 1, by simp [hlt_len]; omega⟩ =
                      (xs.take iL.val).get ⟨k + 1, by omega⟩ := by
                    simp only [List.get_eq_getElem]; rw [List.getElem_append_left (by omega)]
                  rw [hg1, hg2] at hx; exact hqe x hx
        -- Right suffix starting at `q`:
        have hright_ex : ∃ (qPt : ℝ) (Rs : List ℝ),
            Rs.length ≤ s - iR.val + 1 ∧ Rs.head? = some qPt ∧ Rs.getLast? = some b ∧
            Rs.Pairwise (· < ·) ∧
            (iR.val = s → qPt = b) ∧
            (∀ hlt : iR.val < s,
              xs.get iR < qPt ∧ qPt ≤ xs.get ⟨iR.val + 1, by dsimp only [s] at hlt; omega⟩) ∧
            0 ≤ h qPt ∧
            (∀ k : ℕ, (hk : k + 1 < Rs.length) →
              ∃ q ∈ R, ∀ x ∈ Icc (Rs.get ⟨k, by omega⟩) (Rs.get ⟨k + 1, hk⟩),
                minAffine (cur :: R) x = q.1 * x + q.2) := by
          by_cases hiRs : iR.val = s
          · refine ⟨b, [b], by simp, by simp, by simp, by simp, fun _ ↦ rfl, fun hlt ↦ by omega,
              ?_, fun k hk ↦ by simp at hk⟩
            have : xs.get iR = b := by rw [show iR = ⟨s, by omega⟩ from Fin.ext hiRs, hxss]
            rw [← this]; exact hiR_pos.le
          · have hiR_lt : iR.val < s := by have := iR.isLt; omega
            set x0 := xs.get iR
            set x1 := xs.get ⟨iR.val + 1, by dsimp only [s] at hiR_lt; omega⟩
            have hx01 : x0 < x1 :=
              hmono iR ⟨iR.val + 1, by dsimp only [s] at hiR_lt; omega⟩
                (Fin.lt_def.mpr (by dsimp; omega))
            have hh1 : h x1 ≤ 0 := hgt_iR ⟨iR.val + 1, by dsimp only [s] at hiR_lt; omega⟩
              (by dsimp; omega)
            obtain ⟨q_seg, hq_mem, hq_eq⟩ := hseg iR.val (by dsimp only [s] at hiR_lt; omega)
            have hq_eq' : ∀ x ∈ Icc x0 x1, minAffine R x = q_seg.1 * x + q_seg.2 := hq_eq
            have hdrop_len : (xs.drop (iR.val + 1)).length = s - iR.val := by
              rw [List.length_drop]; omega
            have hdrop_ne : xs.drop (iR.val + 1) ≠ [] := by
              intro h0; have := congrArg List.length h0; rw [hdrop_len] at this; simp at this; omega
            have hdrop_seg : ∀ k : ℕ, (hk : k + 1 < (xs.drop (iR.val + 1)).length) →
                ∃ q ∈ R, ∀ x ∈ Icc ((xs.drop (iR.val + 1)).get ⟨k, by omega⟩)
                  ((xs.drop (iR.val + 1)).get ⟨k + 1, hk⟩),
                  minAffine (cur :: R) x = q.1 * x + q.2 := by
              intro k hk
              rw [hdrop_len] at hk
              obtain ⟨q, hqR, hqe⟩ := hseg (iR.val + 1 + k) (by dsimp only [s] at hk; omega)
              refine ⟨q, hqR, fun x hx ↦ ?_⟩
              have hg1 : (xs.drop (iR.val + 1)).get ⟨k, by rw [hdrop_len]; omega⟩ =
                  xs.get ⟨iR.val + 1 + k, by dsimp only [s] at hk; omega⟩ := by
                simp [List.get_eq_getElem]
              have hg2 : (xs.drop (iR.val + 1)).get ⟨k + 1, by rw [hdrop_len]; omega⟩ =
                  xs.get ⟨iR.val + 1 + k + 1, by dsimp only [s] at hk; omega⟩ := by
                simp only [List.get_eq_getElem, List.getElem_drop]; congr 1
              rw [hg1, hg2] at hx
              have h0 := hgt_iR ⟨iR.val + 1 + k, by dsimp only [s] at hk; omega⟩ (by dsimp; omega)
              have h1 := hgt_iR ⟨iR.val + 1 + k + 1, by dsimp only [s] at hk; omega⟩
                (by dsimp; omega)
              have hlt_k : xs.get ⟨iR.val + 1 + k, by dsimp only [s] at hk; omega⟩ <
                  xs.get ⟨iR.val + 1 + k + 1, by dsimp only [s] at hk; omega⟩ :=
                hmono ⟨iR.val + 1 + k, by dsimp only [s] at hk; omega⟩
                  ⟨iR.val + 1 + k + 1, by dsimp only [s] at hk; omega⟩
                  (Fin.lt_def.mpr (by dsimp; omega))
              have hhx : h x ≤ 0 := by
                set u := (x - xs.get ⟨iR.val + 1 + k, by dsimp only [s] at hk; omega⟩) /
                  (xs.get ⟨iR.val + 1 + k + 1, by dsimp only [s] at hk; omega⟩ -
                    xs.get ⟨iR.val + 1 + k, by dsimp only [s] at hk; omega⟩)
                have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt_k).le
                have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hlt_k)).mpr (by linarith [hx.2])
                have hxa : h x =
                    (1 - u) * h (xs.get ⟨iR.val + 1 + k, by dsimp only [s] at hk; omega⟩) +
                    u * h (xs.get ⟨iR.val + 1 + k + 1, by dsimp only [s] at hk; omega⟩) := by
                  dsimp only [h]
                  rw [hqe x hx, hqe _ ⟨le_refl _, hlt_k.le⟩, hqe _ ⟨hlt_k.le, le_refl _⟩]
                  dsimp only [u]; field_simp [(sub_pos.mpr hlt_k).ne']; ring
                have hm1 :
                    (1 - u) * h (xs.get ⟨iR.val + 1 + k, by dsimp only [s] at hk; omega⟩) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu1) h0
                have hm2 :
                    u * h (xs.get ⟨iR.val + 1 + k + 1, by dsimp only [s] at hk; omega⟩) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos hu0 h1
                linarith
              rw [hmin_eq, min_eq_right (by dsimp only [h] at hhx; linarith), hqe x hx]
            rcases eq_or_lt_of_le hh1 with hh1_eq | hh1_neg
            · refine ⟨x1, xs.drop (iR.val + 1), by omega, ?_, ?_,
                hpw.sublist (List.drop_sublist _ _), fun h0 ↦ (hiRs h0).elim,
                fun _ ↦ ⟨hx01, le_refl _⟩, hh1_eq.ge, hdrop_seg⟩
              · rw [List.head?_eq_some_head hdrop_ne, List.head_eq_getElem_zero]
                simp [List.getElem_drop]; rfl
              · rw [List.getLast?_eq_some_getLast hdrop_ne, List.getLast_eq_getElem]
                congr 1; simp only [hdrop_len, List.getElem_drop]
                rw [← hxss]; exact congrArg xs.get (Fin.ext (by dsimp; omega))
            · set t := (h x0) / (h x0 - h x1)
              have hd_pos : 0 < h x0 - h x1 := by linarith
              have ht0 : 0 < t := div_pos hiR_pos hd_pos
              have ht1 : t < 1 := (div_lt_one hd_pos).mpr (by linarith)
              set qPt := x0 + t * (x1 - x0)
              have hx0q : x0 < qPt := by dsimp only [qPt]; nlinarith
              have hqx1 : qPt < x1 := by dsimp only [qPt]; nlinarith
              have hhq : h qPt = 0 := by
                dsimp only [h]
                rw [hq_eq' qPt ⟨hx0q.le, hqx1.le⟩]
                have he0 : minAffine R x0 = q_seg.1 * x0 + q_seg.2 := hq_eq' x0 ⟨le_refl _, hx01.le⟩
                have he1 : minAffine R x1 = q_seg.1 * x1 + q_seg.2 := hq_eq' x1 ⟨hx01.le, le_refl _⟩
                have hdiff : h x0 - h x1 = (cur.1 - q_seg.1) * (x1 - x0) := by
                  dsimp only [h]; rw [he0, he1]; ring
                dsimp only [qPt, t]; rw [hdiff] at hd_pos ⊢
                have hdx01 : x1 - x0 ≠ 0 := (sub_pos.mpr hx01).ne'
                have hslope : cur.1 - q_seg.1 ≠ 0 := by
                  intro hz; rw [hz, zero_mul] at hd_pos; exact lt_irrefl 0 hd_pos
                dsimp only [h]; rw [he0]
                field_simp [hdx01, hslope]; ring
              refine ⟨qPt, qPt :: xs.drop (iR.val + 1), by simp [hdrop_len], by simp, ?_, ?_,
                fun h0 ↦ (hiRs h0).elim, fun _ ↦ ⟨hx0q, hqx1.le⟩, hhq.ge, ?_⟩
              · rw [List.getLast?_cons_of_ne_nil hdrop_ne, List.getLast?_eq_some_getLast hdrop_ne,
                  List.getLast_eq_getElem]
                congr 1; simp only [hdrop_len, List.getElem_drop]
                rw [← hxss]; exact congrArg xs.get (Fin.ext (by dsimp; omega))
              · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hpw.sublist (List.drop_sublist _ _)⟩
                obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
                have hj_lt : j.val < s - iR.val := hdrop_len ▸ j.isLt
                have hj_eq : (xs.drop (iR.val + 1)).get j = xs.get ⟨iR.val + 1 + j.val, by
                    dsimp only [s] at hj_lt; omega⟩ := by
                  simp [List.get_eq_getElem]
                rw [hj_eq]
                by_cases hj0 : j.val = 0
                · rw [show (⟨iR.val + 1 + j.val, by dsimp only [s] at hj_lt; omega⟩ :
                      Fin xs.length) = ⟨iR.val + 1, by dsimp only [s] at hiR_lt; omega⟩ from
                    Fin.ext (by dsimp; omega)]; exact hqx1
                · exact hqx1.trans (hmono ⟨iR.val + 1, by dsimp only [s] at hiR_lt; omega⟩ _
                    (Fin.lt_def.mpr (by dsimp; omega)))
              · intro k hk
                by_cases hk0 : k = 0
                · subst hk0
                  refine ⟨q_seg, hq_mem, fun x hx ↦ ?_⟩
                  have hg1 : (qPt :: xs.drop (iR.val + 1)).get ⟨0, by omega⟩ = qPt := rfl
                  have hg2 : (qPt :: xs.drop (iR.val + 1)).get ⟨1, hk⟩ = x1 := by
                    simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_drop]
                    rfl
                  rw [hg1, hg2] at hx
                  have hhx : h x ≤ 0 := by
                    set u := (x - qPt) / (x1 - qPt)
                    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hqx1).le
                    have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hqx1)).mpr (by linarith [hx.2])
                    have hxa : h x = (1 - u) * h qPt + u * h x1 := by
                      dsimp only [h]
                      rw [hq_eq' x ⟨hx0q.le.trans hx.1, hx.2⟩,
                        hq_eq' qPt ⟨hx0q.le, hqx1.le⟩, hq_eq' x1 ⟨hx01.le, le_refl _⟩]
                      dsimp only [u]; field_simp [(sub_pos.mpr hqx1).ne']; ring
                    have hm : u * h x1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu0 hh1
                    rw [hhq] at hxa; linarith
                  rw [hmin_eq, min_eq_right (by dsimp only [h] at hhx; linarith),
                    hq_eq' x ⟨hx0q.le.trans hx.1, hx.2⟩]
                · obtain ⟨q, hqR, hqe⟩ := hdrop_seg (k - 1) (by simp at hk; omega)
                  refine ⟨q, hqR, fun x hx ↦ ?_⟩
                  have hg1 : (qPt :: xs.drop (iR.val + 1)).get ⟨k, by omega⟩ =
                      (xs.drop (iR.val + 1)).get ⟨k - 1, by simp at hk; omega⟩ := by
                    simp only [List.get_eq_getElem]
                    cases k with | zero => omega | succ k' => rfl
                  have hg2 : (qPt :: xs.drop (iR.val + 1)).get ⟨k + 1, hk⟩ =
                      (xs.drop (iR.val + 1)).get ⟨k - 1 + 1, by simp at hk; omega⟩ := by
                    simp only [List.get_eq_getElem]
                    cases k with | zero => omega | succ k' => rfl
                  rw [hg1, hg2] at hx; exact hqe x hx
        obtain ⟨p, L, hL_len, hL_head, hL_last, hL_pw, hL_p0, hL_pgt, hhp, hL_seg⟩ := hleft_ex
        obtain ⟨qPt, Rs, hR_len, hR_head, hR_last, hR_pw, hR_qs, hR_qlt, hhq, hR_seg⟩ := hright_ex
        have hL_ne : L ≠ [] := by intro h0; rw [h0] at hL_head; simp at hL_head
        have hR_ne : Rs ≠ [] := by intro h0; rw [h0] at hR_head; simp at hR_head
        have hp_lt_q : p < qPt := by
          by_cases hiL0 : iL.val = 0
          · rw [hL_p0 hiL0]
            by_cases hiRs : iR.val = s
            · rw [hR_qs hiRs]; exact hab
            · have ⟨h1, _⟩ := hR_qlt (by have := iR.isLt; omega)
              exact (hxs_in iR).1.trans_lt h1
          · have ⟨_, hp_lt⟩ := hL_pgt (by omega)
            by_cases hiRs : iR.val = s
            · rw [hR_qs hiRs]; exact hp_lt.trans_le (hxs_in iL).2
            · have ⟨h1, _⟩ := hR_qlt (by have := iR.isLt; omega)
              rcases eq_or_lt_of_le hiLR with heq | hlt
              · have hEq : iL = iR := Fin.ext heq; rw [hEq] at hp_lt; exact hp_lt.trans h1
              · exact hp_lt.trans ((hmono iL iR (Fin.lt_def.mpr hlt)).trans h1)
        have hp_in : p ∈ Icc a b := by
          by_cases hiL0 : iL.val = 0
          · rw [hL_p0 hiL0]; exact ⟨le_refl _, hab.le⟩
          · have ⟨h1, h2⟩ := hL_pgt (by omega)
            exact ⟨(hxs_in _).1.trans h1, h2.le.trans (hxs_in _).2⟩
        have hq_in : qPt ∈ Icc a b := by
          by_cases hiRs : iR.val = s
          · rw [hR_qs hiRs]; exact ⟨hab.le, le_refl _⟩
          · have ⟨h1, h2⟩ := hR_qlt (by have := iR.isLt; omega)
            exact ⟨(hxs_in _).1.trans h1.le, h2.trans (hxs_in _).2⟩
        refine ⟨L ++ Rs, by simp; omega,
          by rw [List.head?_append_of_ne_nil _ hL_ne, hL_head],
          by rw [List.getLast?_append_of_ne_nil _ hR_ne, hR_last], ?_, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨hL_pw, hR_pw, fun x hx y hy ↦ ?_⟩
          have hx_le_p : x ≤ p := by
            obtain ⟨ix, rfl⟩ := List.mem_iff_get.mp hx
            have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
            have hlastL : L.get ⟨L.length - 1, Nat.sub_lt hL_pos Nat.one_pos⟩ = p := by
              rw [List.getLast?_eq_some_getLast hL_ne, Option.some.injEq] at hL_last
              simpa [List.getLast_eq_getElem] using hL_last
            by_cases hix : ix.val = L.length - 1
            · rw [show ix = ⟨L.length - 1, Nat.sub_lt hL_pos Nat.one_pos⟩ from Fin.ext hix, hlastL]
            · rw [← hlastL]
              exact (List.pairwise_iff_get.mp hL_pw ix
                ⟨L.length - 1, Nat.sub_lt hL_pos Nat.one_pos⟩
                (Fin.lt_def.mpr (by have := ix.isLt; dsimp; omega))).le
          have hq_le_y : qPt ≤ y := by
            obtain ⟨iy, rfl⟩ := List.mem_iff_get.mp hy
            have hR_pos : 0 < Rs.length := List.length_pos_of_ne_nil hR_ne
            have hheadR : Rs.get ⟨0, hR_pos⟩ = qPt := by
              rw [List.head?_eq_some_head hR_ne, Option.some.injEq] at hR_head
              simpa [List.head_eq_getElem_zero] using hR_head
            by_cases hiy : iy.val = 0
            · rw [show iy = ⟨0, hR_pos⟩ from Fin.ext hiy, hheadR]
            · rw [← hheadR]
              exact (List.pairwise_iff_get.mp hR_pw ⟨0, hR_pos⟩ iy
                (Fin.lt_def.mpr (by dsimp; omega))).le
          linarith
        · intro k hk
          by_cases hkL : k + 1 < L.length
          · obtain ⟨q, hqR, hqe⟩ := hL_seg k hkL
            refine ⟨q, by simp [hqR], fun x hx ↦ ?_⟩
            have hg1 : (L ++ Rs).get ⟨k, by omega⟩ = L.get ⟨k, by omega⟩ := by
              simp only [List.get_eq_getElem]; rw [List.getElem_append_left (by omega)]
            have hg2 : (L ++ Rs).get ⟨k + 1, hk⟩ = L.get ⟨k + 1, hkL⟩ := by
              simp only [List.get_eq_getElem]; rw [List.getElem_append_left hkL]
            rw [hg1, hg2] at hx; exact hqe x hx
          · by_cases hkMid : k + 1 = L.length
            · refine ⟨cur, by simp, fun x hx ↦ ?_⟩
              have hg1 : (L ++ Rs).get ⟨k, by omega⟩ = p := by
                simp only [List.get_eq_getElem]
                rw [List.getElem_append_left (by omega)]
                rw [List.getLast?_eq_some_getLast hL_ne, Option.some.injEq] at hL_last
                rw [← hL_last, List.getLast_eq_getElem]; congr 1; omega
              have hg2 : (L ++ Rs).get ⟨k + 1, hk⟩ = qPt := by
                simp only [List.get_eq_getElem]
                rw [List.getElem_append_right (by omega)]
                rw [List.head?_eq_some_head hR_ne, Option.some.injEq] at hR_head
                rw [← hR_head, List.head_eq_getElem_zero]; congr 1; omega
              rw [hg1, hg2] at hx
              set u := (x - p) / (qPt - p)
              have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hp_lt_q).le
              have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hp_lt_q)).mpr (by linarith [hx.2])
              have hcomb : (1 - u) * p + u * qPt = x := by
                dsimp only [u]; field_simp [(sub_pos.mpr hp_lt_q).ne']; ring
              have hc := hh_conc.2 hp_in hq_in (sub_nonneg.mpr hu1) hu0 (by ring)
              simp only [smul_eq_mul] at hc; rw [hcomb] at hc
              have hm1 : 0 ≤ (1 - u) * h p := mul_nonneg (sub_nonneg.mpr hu1) hhp
              have hm2 : 0 ≤ u * h qPt := mul_nonneg hu0 hhq
              have hhx : 0 ≤ h x := by linarith
              rw [hmin_eq, min_eq_left (by dsimp only [h] at hhx; linarith)]
            · have hkR : k - L.length + 1 < Rs.length := by rw [List.length_append] at hk; omega
              obtain ⟨q, hqR, hqe⟩ := hR_seg (k - L.length) hkR
              refine ⟨q, by simp [hqR], fun x hx ↦ ?_⟩
              have hg1 : (L ++ Rs).get ⟨k, by omega⟩ = Rs.get ⟨k - L.length, by omega⟩ := by
                simp only [List.get_eq_getElem]; rw [List.getElem_append_right (by omega)]
              have hg2 : (L ++ Rs).get ⟨k + 1, hk⟩ = Rs.get ⟨k - L.length + 1, hkR⟩ := by
                simp only [List.get_eq_getElem]
                rw [List.getElem_append_right (by omega)]; congr 1; omega
              rw [hg1, hg2] at hx; exact hqe x hx
      · -- No breakpoint has `0 < h (xs[i])`: `U_new = U_rest` everywhere on `[a, b]`!
        push Not at hex
        refine ⟨xs, by simp only [List.length_cons]; omega, hhead, hlast, hpw, fun i hi ↦ ?_⟩
        obtain ⟨q, hqR, hqe⟩ := hseg i hi
        refine ⟨q, by simp [hqR], fun x hx ↦ ?_⟩
        have h0 := hex ⟨i, by omega⟩
        have h1 := hex ⟨i + 1, hi⟩
        have hlt := hmono ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Fin.lt_def.mpr (by dsimp; omega))
        have hhx : h x ≤ 0 := by
          set u := (x - xs.get ⟨i, by omega⟩) / (xs.get ⟨i + 1, hi⟩ - xs.get ⟨i, by omega⟩)
          have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le
          have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hx.2])
          have hxa : h x = (1 - u) * h (xs.get ⟨i, by omega⟩) + u * h (xs.get ⟨i + 1, hi⟩) := by
            dsimp only [h]
            rw [hqe x hx, hqe _ ⟨le_refl _, hlt.le⟩, hqe _ ⟨hlt.le, le_refl _⟩]
            dsimp only [u]; field_simp [(sub_pos.mpr hlt).ne']; ring
          have hm1 : (1 - u) * h (xs.get ⟨i, by omega⟩) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu1) h0
          have hm2 : u * h (xs.get ⟨i + 1, hi⟩) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu0 h1
          linarith
        rw [hmin_eq, min_eq_right (by dsimp only [h] at hhx; linarith), hqe x hx]

/-- **Vertex-Count Cap Theorem**: every convex polygon `vs` inside a 1.5D terrain `T` is
contained (as a convex hull) in a convex polygon `ws` inside `T` with `ws.length ≤ T.m + 3`. -/
theorem exists_cap_polygon {T : Terrain} {k : ℕ} {vs : List Point}
    (h : IsConvexPolygonInTerrain T k vs) :
    ∃ ws : List Point,
      IsConvexPolygonInTerrain T (T.m + 3) ws ∧
      convexHull ℝ {p | p ∈ vs} ⊆ convexHull ℝ {q | q ∈ ws} := by
  by_cases hlen0 : vs.length = 0
  · exact ⟨[], ⟨Nat.zero_le _, Or.inl (by simp), by simp⟩,
      by rw [List.length_eq_zero_iff.mp hlen0]⟩
  · have hpos : 0 < vs.length := by omega
    set a := Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ (fun i : Fin vs.length ↦ (vs.get i) 0)
    set b := Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ (fun i : Fin vs.length ↦ (vs.get i) 0)
    set yMin := Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 1)
    set yMax := Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 1)
    have hab : a ≤ b :=
      (Finset.inf'_le (fun i : Fin vs.length ↦ (vs.get i) 0) (Finset.mem_univ ⟨0, hpos⟩)).trans
        (Finset.le_sup' (fun i : Fin vs.length ↦ (vs.get i) 0) (Finset.mem_univ ⟨0, hpos⟩))
    have ha_left : T.leftX ≤ a := Finset.le_inf' _ _ fun i _ ↦
      (h.2.2 (subset_convexHull ℝ _ (List.get_mem vs i))).1
    have hb_right : b ≤ T.rightX := Finset.sup'_le _ _ fun i _ ↦
      (h.2.2 (subset_convexHull ℝ _ (List.get_mem vs i))).2.1
    rcases eq_or_lt_of_le hab with hab_eq | hab_lt
    · -- Vertical polygon (`a = b`): covered by `[mkPt a yMin, mkPt a yMax]` (length `2 ≤ T.m + 3`):
      have hy_le : yMin ≤ yMax :=
        (Finset.inf'_le (fun i : Fin vs.length ↦ (vs.get i) 1) (Finset.mem_univ ⟨0, hpos⟩)).trans
          (Finset.le_sup' (fun i : Fin vs.length ↦ (vs.get i) 1) (Finset.mem_univ ⟨0, hpos⟩))
      let ws := [mkPt a yMin, mkPt a yMax]
      have hws_sub : convexHull ℝ {p | p ∈ vs} ⊆ convexHull ℝ {q | q ∈ ws} := by
        refine convexHull_min (fun p hp ↦ ?_) (convex_convexHull ℝ _)
        have hbd := mem_convexHull_coord_bounds hpos (subset_convexHull ℝ _ hp)
        have hpx : p 0 = a := by linarith
        have hmem_seg : p ∈ segment ℝ (mkPt a yMin) (mkPt a yMax) := by
          rcases eq_or_lt_of_le hy_le with hyeq | hylt
          · have hpeq : p = mkPt a yMin :=
              point_ext (by simpa using hpx)
                (by simp only [mkPt_one]; linarith [hbd.2.2.1, hbd.2.2.2])
            rw [hpeq]; exact left_mem_segment ℝ _ _
          · set t := (p 1 - yMin) / (yMax - yMin)
            refine ⟨1 - t, t, sub_nonneg.mpr ((div_le_one (sub_pos.mpr hylt)).mpr (by linarith)),
              div_nonneg (sub_nonneg.mpr hbd.2.2.1) (sub_pos.mpr hylt).le, by ring, ?_⟩
            apply point_ext
            · simp [hpx]; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
              dsimp only [t]; field_simp [(sub_pos.mpr hylt).ne']; ring
        have hset : ({q | q ∈ ws} : Set Point) = {mkPt a yMin, mkPt a yMax} := by
          ext q; simp [ws, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [hset, convexHull_pair]; exact hmem_seg
      have hws_reg : convexHull ℝ {q | q ∈ ws} ⊆ T.region := by
        have h0_le : 0 ≤ yMin := Finset.le_inf' _ _ fun i _ ↦
          (h.2.2 (subset_convexHull ℝ _ (List.get_mem vs i))).2.2.1
        have hmax_le : yMax ≤ T.upperEnv a := Finset.sup'_le _ _ fun i _ ↦ by
          have hmem := h.2.2 (subset_convexHull ℝ _ (List.get_mem vs i))
          have hix : (vs.get i) 0 = a := le_antisymm
            ((Finset.le_sup' (fun j : Fin vs.length ↦ (vs.get j) 0)
              (Finset.mem_univ i)).trans hab_eq.symm.le)
            (Finset.inf'_le (fun j : Fin vs.length ↦ (vs.get j) 0) (Finset.mem_univ i))
          exact hix ▸ hmem.2.2.2
        have hset : ({q | q ∈ ws} : Set Point) = {mkPt a yMin, mkPt a yMax} := by
          ext q; simp [ws, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [hset, convexHull_pair]
        rintro p hp
        obtain ⟨t, ⟨ht0, ht1⟩, hpx, hpy⟩ := mem_segment_iff_exists_t.mp hp
        simp only [mkPt_zero, mkPt_one] at hpx hpy
        have hpx' : p 0 = a := by linarith
        refine ⟨by linarith, by linarith, by nlinarith, ?_⟩
        rw [hpx']; nlinarith
      exact ⟨ws, ⟨by simp [ws], Or.inl (by simp [ws]), hws_reg⟩, hws_sub⟩
    · -- Non-vertical polygon `a < b`: construct `≤ T.m` supporting affine lines over active edges:
      set K := convexHull ℝ {p | p ∈ vs}
      have hu_conc : ConcaveOn ℝ (Icc a b) (upperY K) := concaveOn_upperY hpos
      have hu_le_eval : ∀ x ∈ Icc a b, upperY K x ≤ T.upperEnv x := fun x hx ↦
        csSup_le (slice_nonempty_of_mem_Icc hpos hx.1 hx.2) fun y hy ↦ by
          have hmem := h.2.2 hy; simpa using hmem.2.2.2
      have hu_nn : ∀ x ∈ Icc a b, 0 ≤ upperY K x := fun x hx ↦ by
        obtain ⟨y, hy⟩ := slice_nonempty_of_mem_Icc hpos hx.1 hx.2
        have hy0 : 0 ≤ y := by have := (h.2.2 hy).2.2.1; simpa using this
        exact hy0.trans (le_csSup (slice_bddAbove hpos x) hy)
      -- Active terrain edges `j : Fin T.m` with `max a (T.xs j) < min b (T.xs (j + 1))`:
      let active : Finset (Fin T.m) := Finset.univ.filter fun j ↦
        max a (T.xs ⟨j.val, by omega⟩) < min b (T.xs ⟨j.val + 1, by omega⟩)
      -- For every `x ∈ [a, b]`, there is an active edge covering `x`:
      have hcov : ∀ x ∈ Icc a b, ∃ j ∈ active,
          T.xs ⟨j.val, by omega⟩ ≤ x ∧ x ≤ T.xs ⟨j.val + 1, by omega⟩ := by
        intro x hx
        by_cases hxa : x = a
        · subst hxa
          -- Find `j : Fin T.m` with `T.xs j ≤ a < T.xs (j + 1)`!
          have hlt_last : a < T.xs ⟨T.m, by omega⟩ := hab_lt.trans_le hb_right
          let S := Finset.univ.filter fun i : Fin (T.m + 1) ↦ T.xs i ≤ a
          have hS_ne : S.Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_left⟩⟩
          let iMax := S.max' hS_ne
          have hiMax_le : T.xs iMax ≤ a := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
          have hiMax_lt : iMax.val < T.m := by
            by_contra hge
            have heq : iMax = ⟨T.m, by omega⟩ := Fin.ext (by dsimp; have := iMax.isLt; omega)
            rw [heq] at hiMax_le; linarith
          have hnext_gt : a < T.xs ⟨iMax.val + 1, by omega⟩ := by
            by_contra hle; push Not at hle
            have hmem : (⟨iMax.val + 1, by omega⟩ : Fin (T.m + 1)) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
            have hle' := S.le_max' ⟨iMax.val + 1, by omega⟩ hmem
            exact not_le.mpr (show iMax.val < iMax.val + 1 by omega) hle'
          refine ⟨⟨iMax.val, hiMax_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            hiMax_le, hnext_gt.le⟩
          exact lt_min (max_lt hab_lt (hiMax_le.trans_lt hab_lt))
            (max_lt hnext_gt (hiMax_le.trans_lt hnext_gt))
        · have hx_gt : a < x := lt_of_le_of_ne hx.1 (Ne.symm hxa)
          let S := Finset.univ.filter fun i : Fin (T.m + 1) ↦ x ≤ T.xs i
          have hS_ne : S.Nonempty :=
            ⟨⟨T.m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.trans hb_right⟩⟩
          let iMin := S.min' hS_ne
          have hiMin_ge : x ≤ T.xs iMin := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
          have hiMin_pos : 0 < iMin.val := by
            by_contra h0
            have heq : iMin = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq] at hiMin_ge
            have hleft : T.leftX = T.xs ⟨0, by omega⟩ := rfl
            linarith
          have hprev_lt : T.xs ⟨iMin.val - 1, by omega⟩ < x := by
            by_contra hge; push Not at hge
            have hmem : (⟨iMin.val - 1, by omega⟩ : Fin (T.m + 1)) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
            have hle' := S.min'_le ⟨iMin.val - 1, by omega⟩ hmem
            exact not_le.mpr (show iMin.val - 1 < iMin.val by omega) hle'
          have hi_lt : iMin.val - 1 < T.m := by have := iMin.isLt; omega
          have heq_next : (⟨iMin.val - 1 + 1, by omega⟩ : Fin (T.m + 1)) = iMin :=
            Fin.ext (by dsimp; omega)
          refine ⟨⟨iMin.val - 1, hi_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            hprev_lt.le, heq_next.symm ▸ hiMin_ge⟩
          rw [heq_next]
          exact lt_of_lt_of_le (max_lt hx_gt hprev_lt) (le_min hx.2 hiMin_ge)
      have hact_ne : active.Nonempty := by
        obtain ⟨j, hj, _⟩ := hcov a ⟨le_refl _, hab_lt.le⟩; exact ⟨j, hj⟩
      -- For each active edge `j`, build supporting affine pair `(m_j, d_j)`:
      have hline_ex : ∀ j ∈ active, ∃ p : ℝ × ℝ,
          (∀ x ∈ Icc a b, upperY K x ≤ p.1 * x + p.2) ∧
          (∀ x ∈ Icc (max a (T.xs ⟨j.val, by omega⟩)) (min b (T.xs ⟨j.val + 1, by omega⟩)),
            p.1 * x + p.2 ≤ T.upperEnv x) := by
        intro j hj
        have hj_lt : max a (T.xs ⟨j.val, by omega⟩) < min b (T.xs ⟨j.val + 1, by omega⟩) :=
          (Finset.mem_filter.mp hj).2
        set xL := T.xs ⟨j.val, by omega⟩
        set xR := T.xs ⟨j.val + 1, by omega⟩
        set yL := T.ys ⟨j.val, by omega⟩
        set yR := T.ys ⟨j.val + 1, by omega⟩
        have hxLR : xL < xR := T.hxs (Fin.lt_def.mpr (by dsimp; omega))
        set sJ := (yR - yL) / (xR - xL)
        set dJ := yL - sJ * xL
        have heval_eq : ∀ x ∈ Icc xL xR, T.upperEnv x = sJ * x + dJ := by
          intro x hx
          rw [T.upperEnv_eq_edgeLinear j hx.1 hx.2, T.edgeLinear_eq_lineY]
          have h1 : j.castSucc = ⟨j.val, by omega⟩ := rfl
          have h2 : j.succ = ⟨j.val + 1, by omega⟩ := rfl
          rw [h1, h2]
          simp only [lineY_eq_formula, Terrain.upperVertex_zero, Terrain.upperVertex_one]
          dsimp only [sJ, dJ, xL, xR, yL, yR]
          have hne : T.xs ⟨j.val + 1, by omega⟩ - T.xs ⟨j.val, by omega⟩ ≠ 0 :=
            (sub_pos.mpr hxLR).ne'
          field_simp [hne]; ring
        let g : ℝ → ℝ := fun x ↦ (sJ * x + dJ) - upperY K x
        have hg_conv : ConvexOn ℝ (Icc a b) g := by
          refine ⟨convex_Icc a b, fun x₁ hx₁ x₂ hx₂ u v hu hv huv ↦ ?_⟩
          have hc := hu_conc.2 hx₁ hx₂ hu hv huv
          simp only [smul_eq_mul, g] at hc ⊢
          have hid : sJ * (u * x₁ + v * x₂) + dJ = u * (sJ * x₁ + dJ) + v * (sJ * x₂ + dJ) := by
            have : dJ = (u + v) * dJ := by rw [huv, one_mul]
            nth_rw 1 [this]; ring
          linarith
        have hg_nn : ∀ x ∈ Icc (max a xL) (min b xR), 0 ≤ g x := fun x hx ↦ by
          dsimp only [g]
          rw [← heval_eq x ⟨(le_max_right _ _).trans hx.1, hx.2.trans (min_le_right _ _)⟩]
          linarith [hu_le_eval x ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩]
        obtain ⟨m, c, hmin, hpos_sub⟩ := convexOn_exists_affine_minorant hg_conv
          (le_max_left _ _) hj_lt (min_le_left _ _) hg_nn
        refine ⟨(sJ - m, dJ - c), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · have := hmin x hx; dsimp only [g] at this; linarith
        · have := hpos_sub x hx
          rw [heval_eq x ⟨(le_max_right _ _).trans hx.1, hx.2.trans (min_le_right _ _)⟩]
          linarith
      choose lineOf hline_spec using fun j : {j : Fin T.m // j ∈ active} ↦ hline_ex j.1 j.2
      let ls : List (ℝ × ℝ) := active.attach.toList.map lineOf
      have hls_len : ls.length ≤ T.m := by
        simp only [ls, List.length_map, Finset.length_toList, Finset.card_attach]
        exact (Finset.card_le_univ active).trans (by simp)
      have hls_ne : ls ≠ [] := by
        obtain ⟨j, hj⟩ := hact_ne
        intro h0
        have hmem : lineOf ⟨j, hj⟩ ∈ ls :=
          List.mem_map.mpr ⟨⟨j, hj⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
        rw [h0] at hmem; simp at hmem
      obtain ⟨xs, hxs_len, hxs_head, hxs_last, hxs_pw, hxs_seg⟩ :=
        minAffine_breakpoints hab_lt ls hls_ne
      -- Build the `≤ T.m + 3` candidate vertices and take their Andrew convex hull:
      let rawPts : List Point := [mkPt a 0, mkPt b 0] ++ xs.map (fun x ↦ mkPt x (minAffine ls x))
      let ws := andrewHull (lexSortDedup rawPts)
      have hws_len : ws.length ≤ T.m + 3 := by
        calc ws.length ≤ (lexSortDedup rawPts).length :=
              andrewHull_length_le (lexSortDedup_sorted _)
          _ ≤ rawPts.length := lexSortDedup_length_le rawPts
          _ = xs.length + 2 := by simp [rawPts]
          _ ≤ T.m + 3 := by omega
      have hU_ge_u : ∀ x ∈ Icc a b, upperY K x ≤ minAffine ls x := fun x hx ↦ by
        refine le_minAffine hls_ne fun p hp ↦ ?_
        obtain ⟨⟨j, hj⟩, _, rfl⟩ := List.mem_map.mp hp
        exact (hline_spec ⟨j, hj⟩).1 x hx
      have hU_le_eval : ∀ x ∈ Icc a b, minAffine ls x ≤ T.upperEnv x := fun x hx ↦ by
        obtain ⟨j, hj, hxL, hxR⟩ := hcov x hx
        have hmem : lineOf ⟨j, hj⟩ ∈ ls :=
          List.mem_map.mpr ⟨⟨j, hj⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
        exact (minAffine_le hmem x).trans
          ((hline_spec ⟨j, hj⟩).2 x ⟨max_le hx.1 hxL, le_min hx.2 hxR⟩)
      have hU_conc : ConcaveOn ℝ (Icc a b) (minAffine ls) :=
        concaveOn_minAffine hls_ne (Icc a b) (convex_Icc a b)
      -- Convex region `E = {(x, y) | a ≤ x ≤ b ∧ 0 ≤ y ≤ minAffine ls x} ⊆ T.region`:
      let E : Set Point := {p | a ≤ p 0 ∧ p 0 ≤ b ∧ 0 ≤ p 1 ∧ p 1 ≤ minAffine ls (p 0)}
      have hE_conv : Convex ℝ E := by
        rintro p ⟨hp1, hp2, hp3, hp4⟩ q ⟨hq1, hq2, hq3, hq4⟩ u v hu hv huv
        have hc := hU_conc.2 ⟨hp1, hp2⟩ ⟨hq1, hq2⟩ hu hv huv
        simp only [smul_eq_mul] at hc
        have ha_eq : a = u * a + v * a := by rw [← add_mul, huv, one_mul]
        have hb_eq : b = u * b + v * b := by rw [← add_mul, huv, one_mul]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      have hxs_ne : xs ≠ [] := by intro h0; rw [h0] at hxs_head; simp at hxs_head
      have hxs_in : ∀ x ∈ xs, x ∈ Icc a b := by
        intro x hx
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
        have hxs_pos : 0 < xs.length := List.length_pos_of_ne_nil hxs_ne
        have h0 : xs.get ⟨0, hxs_pos⟩ = a := by
          rw [List.head?_eq_some_head hxs_ne, Option.some.injEq] at hxs_head
          simpa [List.head_eq_getElem_zero] using hxs_head
        have hl : xs.get ⟨xs.length - 1, Nat.sub_lt hxs_pos Nat.one_pos⟩ = b := by
          rw [List.getLast?_eq_some_getLast hxs_ne, Option.some.injEq] at hxs_last
          simpa [List.getLast_eq_getElem] using hxs_last
        constructor
        · by_cases hi0 : i.val = 0
          · rw [show i = ⟨0, hxs_pos⟩ from Fin.ext hi0, h0]
          · rw [← h0]
            exact (List.pairwise_iff_get.mp hxs_pw ⟨0, hxs_pos⟩ i
              (Fin.lt_def.mpr (by dsimp; omega))).le
        · by_cases hil : i.val = xs.length - 1
          · rw [show i = ⟨xs.length - 1, Nat.sub_lt hxs_pos Nat.one_pos⟩ from Fin.ext hil, hl]
          · rw [← hl]
            exact (List.pairwise_iff_get.mp hxs_pw i
              ⟨xs.length - 1, Nat.sub_lt hxs_pos Nat.one_pos⟩
              (Fin.lt_def.mpr (by have := i.isLt; dsimp; omega))).le
      have hws_reg : convexHull ℝ {q | q ∈ ws} ⊆ T.region := by
        have h1 : convexHull ℝ {q | q ∈ ws} ⊆ E := by
          refine convexHull_min (fun p hp ↦ ?_) hE_conv
          have hp_raw : p ∈ rawPts :=
            (mem_lexSortDedup_iff rawPts p).mp (andrewHull_subset (lexSortDedup_sorted rawPts) p hp)
          rcases List.mem_append.mp hp_raw with hbase | htop
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
            rcases hbase with rfl | rfl
            · exact ⟨le_refl _, hab_lt.le, le_refl _, (hu_nn a ⟨le_refl _, hab_lt.le⟩).trans
                (hU_ge_u a ⟨le_refl _, hab_lt.le⟩)⟩
            · exact ⟨hab_lt.le, le_refl _, le_refl _, (hu_nn b ⟨hab_lt.le, le_refl _⟩).trans
                (hU_ge_u b ⟨hab_lt.le, le_refl _⟩)⟩
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp htop
            have hxin := hxs_in x hx
            exact ⟨hxin.1, hxin.2, (hu_nn x hxin).trans (hU_ge_u x hxin), le_refl _⟩
        intro p hp
        obtain ⟨hp1, hp2, hp3, hp4⟩ := h1 hp
        exact ⟨ha_left.trans hp1, hp2.trans hb_right, hp3, hp4.trans (hU_le_eval (p 0) ⟨hp1, hp2⟩)⟩
      have hK_sub : K ⊆ convexHull ℝ {q | q ∈ ws} := by
        have hraw_sub : ∀ r ∈ rawPts, r ∈ convexHull ℝ {q | q ∈ ws} := fun r hr ↦
          subset_convexHull_andrewHull (lexSortDedup_sorted rawPts) r
            ((mem_lexSortDedup_iff rawPts r).mpr hr)
        intro p hp
        have hbd := mem_convexHull_coord_bounds hpos hp
        have hpx_in : p 0 ∈ Icc a b := ⟨hbd.1, hbd.2.1⟩
        have hp_nn : 0 ≤ p 1 := (h.2.2 hp).2.2.1
        have hp_le_U : p 1 ≤ minAffine ls (p 0) := by
          have hpt : mkPt (p 0) (p 1) = p := point_ext rfl rfl
          exact (le_csSup (slice_bddAbove hpos (p 0))
            (show mkPt (p 0) (p 1) ∈ K by rwa [hpt])).trans (hU_ge_u (p 0) hpx_in)
        -- `(p 0, 0) ∈ convexHull ws`:
        have hbot : mkPt (p 0) 0 ∈ convexHull ℝ {q | q ∈ ws} := by
          set t := (p 0 - a) / (b - a)
          have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hpx_in.1) (sub_pos.mpr hab_lt).le
          have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hab_lt)).mpr (by linarith [hpx_in.2])
          have heq : mkPt (p 0) 0 = (1 - t) • mkPt a 0 + t • mkPt b 0 := by
            apply point_ext
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
              dsimp only [t]; field_simp [(sub_pos.mpr hab_lt).ne']; ring
            · simp
          rw [heq]
          exact convex_convexHull ℝ _ (hraw_sub _ (by simp [rawPts]))
            (hraw_sub _ (by simp [rawPts])) (sub_nonneg.mpr ht1) ht0 (by ring)
        -- Find segment `[xs[i], xs[i+1]]` containing `p 0`, so `(p 0, U(p 0)) ∈ convexHull ws`:
        have htop : mkPt (p 0) (minAffine ls (p 0)) ∈ convexHull ℝ {q | q ∈ ws} := by
          have hxs_len2 : 2 ≤ xs.length := by
            by_contra hlt2
            have h1 : xs.length = 1 := by have := List.length_pos_of_ne_nil hxs_ne; omega
            rcases List.length_eq_one_iff.mp h1 with ⟨x, hx⟩
            rw [hx] at hxs_head hxs_last; simp at hxs_head hxs_last; linarith
          let S := Finset.univ.filter fun i : Fin xs.length ↦ xs.get i ≤ p 0
          have hS_ne : S.Nonempty := by
            refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            rw [List.head?_eq_some_head hxs_ne, Option.some.injEq] at hxs_head
            have h0 : xs.get ⟨0, by omega⟩ = a := by
              simpa [List.head_eq_getElem_zero] using hxs_head
            rw [h0]; exact hpx_in.1
          let iM := S.max' hS_ne
          have hiM_le : xs.get iM ≤ p 0 := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
          by_cases heq_end : iM.val = xs.length - 1
          · have hb_eq : xs.get iM = b := by
              rw [List.getLast?_eq_some_getLast hxs_ne, Option.some.injEq] at hxs_last
              have hl : xs.get ⟨xs.length - 1, by omega⟩ = b := by
                simpa [List.getLast_eq_getElem] using hxs_last
              rw [show iM = ⟨xs.length - 1, by omega⟩ from Fin.ext heq_end, hl]
            have hpx_b : p 0 = b := le_antisymm hpx_in.2 (hb_eq ▸ hiM_le)
            rw [hpx_b]
            have hb_mem : b ∈ xs := by rw [← hb_eq]; exact List.get_mem xs iM
            exact hraw_sub _ (List.mem_append_right _ (List.mem_map_of_mem hb_mem))
          · have hi_next : iM.val + 1 < xs.length := by have := iM.isLt; omega
            have hnext_gt : p 0 < xs.get ⟨iM.val + 1, hi_next⟩ := by
              by_contra hle; push Not at hle
              have hmem : (⟨iM.val + 1, hi_next⟩ : Fin xs.length) ∈ S :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
              have hle' := S.le_max' ⟨iM.val + 1, hi_next⟩ hmem
              exact not_le.mpr (show iM.val < iM.val + 1 by omega) hle'
            obtain ⟨q_lin, _, hq_eq⟩ := hxs_seg iM.val hi_next
            set x0 := xs.get iM
            set x1 := xs.get ⟨iM.val + 1, hi_next⟩
            have hx01 : x0 < x1 := hiM_le.trans_lt hnext_gt
            set t := (p 0 - x0) / (x1 - x0)
            have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hiM_le) (sub_pos.mpr hx01).le
            have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hx01)).mpr (by linarith)
            have hpt_eq : mkPt (p 0) (minAffine ls (p 0)) =
                (1 - t) • mkPt x0 (minAffine ls x0) + t • mkPt x1 (minAffine ls x1) := by
              apply point_ext
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
                dsimp only [t]; field_simp [(sub_pos.mpr hx01).ne']; ring
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
                rw [hq_eq (p 0) ⟨hiM_le, hnext_gt.le⟩, hq_eq x0 ⟨le_refl _, hx01.le⟩,
                  hq_eq x1 ⟨hx01.le, le_refl _⟩]
                dsimp only [t]; field_simp [(sub_pos.mpr hx01).ne']; ring
            rw [hpt_eq]
            exact convex_convexHull ℝ _
              (hraw_sub _ (List.mem_append_right _ (List.mem_map_of_mem (List.get_mem xs iM))))
              (hraw_sub _ (List.mem_append_right _ (List.mem_map_of_mem (List.get_mem xs _))))
              (sub_nonneg.mpr ht1) ht0 (by ring)
        -- Interpolate vertically between `(p 0, 0)` and `(p 0, minAffine ls (p 0))`:
        rcases eq_or_lt_of_le (hp_nn.trans hp_le_U) with h0 | hpos_U
        · have heq : p = mkPt (p 0) 0 := point_ext rfl (by simp only [mkPt_one]; linarith)
          rw [heq]; exact hbot
        · set t := p 1 / minAffine ls (p 0)
          have ht0 : 0 ≤ t := div_nonneg hp_nn hpos_U.le
          have ht1 : t ≤ 1 := (div_le_one hpos_U).mpr hp_le_U
          have heq : p = (1 - t) • mkPt (p 0) 0 + t • mkPt (p 0) (minAffine ls (p 0)) := by
            apply point_ext
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
              dsimp only [t]; field_simp [hpos_U.ne']; ring
          rw [heq]
          exact convex_convexHull ℝ _ hbot htop (sub_nonneg.mpr ht1) ht0 (by ring)
      exact ⟨ws, ⟨hws_len, andrewHull_ccw (lexSortDedup_sorted rawPts), hws_reg⟩, hK_sub⟩

/-- **Vertex-Count Cap for Perimeter**:
`maxKGonPerimeter T k = maxKGonPerimeter T (min k (T.m + 3))`. -/
theorem maxKGonPerimeter_eq_min (T : Terrain) (k : ℕ) :
    maxKGonPerimeter T k = maxKGonPerimeter T (min k (T.m + 3)) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, [], ⟨Nat.zero_le _, Or.inl (by simp), by simp⟩,
      by simp⟩ ?_
    rintro P ⟨vs, hvs, rfl⟩
    by_cases hk : k ≤ T.m + 3
    · rw [Nat.min_eq_left hk]; exact polyPerimeter_le_maxKGon hvs
    · rw [Nat.min_eq_right (by omega)]
      obtain ⟨ws, hws, hsub⟩ := exists_cap_polygon hvs
      exact (polyPerimeter_le_of_convexHull_subset hvs.2.1 hws.2.1 hsub).trans
        (polyPerimeter_le_maxKGon hws)
  · refine csSup_le ⟨0, [], ⟨Nat.zero_le _, Or.inl (by simp), by simp⟩,
      by simp⟩ ?_
    rintro P ⟨vs, hvs, rfl⟩
    exact polyPerimeter_le_maxKGon ⟨hvs.1.trans (Nat.min_le_left _ _), hvs.2⟩

/-- **Vertex-Count Cap for Area**: `maxKGonArea T k = maxKGonArea T (min k (T.m + 3))`. -/
theorem maxKGonArea_eq_min (T : Terrain) (k : ℕ) :
    maxKGonArea T k = maxKGonArea T (min k (T.m + 3)) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, [], ⟨Nat.zero_le _, Or.inl (by simp), by simp⟩,
      by simp⟩ ?_
    rintro A ⟨vs, hvs, rfl⟩
    by_cases hk : k ≤ T.m + 3
    · rw [Nat.min_eq_left hk]; exact polyArea_le_maxKGon hvs
    · rw [Nat.min_eq_right (by omega)]
      obtain ⟨ws, hws, hsub⟩ := exists_cap_polygon hvs
      exact (polyArea_le_of_convexHull_subset hvs.2.1 hws.2.1 hsub).trans
        (polyArea_le_maxKGon hws)
  · refine csSup_le ⟨0, [], ⟨Nat.zero_le _, Or.inl (by simp), by simp⟩,
      by simp⟩ ?_
    rintro A ⟨vs, hvs, rfl⟩
    exact polyArea_le_maxKGon ⟨hvs.1.trans (Nat.min_le_left _ _), hvs.2⟩

/-! ## Section 3: Uniform Factorial-Absorbed Combination Bounds -/

/-- Elementary uniform factorial absorption: `A ^ r ≤ A ^ A * r!` for all `A, r : ℕ`. -/
theorem pow_le_pow_self_mul_factorial (A r : ℕ) : A ^ r ≤ A ^ A * r.factorial := by
  induction r with
  | zero =>
    have h1 : 1 ≤ A ^ A := by
      cases A with
      | zero => simp
      | succ n => exact Nat.one_le_pow _ _ (Nat.succ_pos n)
    simpa using h1
  | succ r ih =>
    by_cases hlt : r < A
    · have hA_pos : 0 < A := by omega
      calc A ^ (r + 1) ≤ A ^ A := Nat.pow_le_pow_right hA_pos (by omega)
        _ ≤ A ^ A * (r + 1).factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    · have hge : A ≤ r + 1 := by omega
      calc A ^ (r + 1) = A ^ r * A := by rw [pow_succ]
        _ ≤ (A ^ A * r.factorial) * (r + 1) := Nat.mul_le_mul ih hge
        _ = A ^ A * (r + 1).factorial := by rw [Nat.factorial_succ]; ring

/-- Uniform bound on `Choose(N, r)` when `N ≤ A * ε^{-2}` (`0 < ε ≤ 1`):
`(N.choose r : ℝ) ≤ (A ^ A : ℕ) * ε ^ (-(2 * r : ℤ))` with NO `r^r` blowup! -/
theorem choose_le_uniform_eps {N r A : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hN : (N : ℝ) ≤ (A : ℝ) * ε ^ (-2 : ℤ)) :
    (N.choose r : ℝ) ≤ ((A ^ A : ℕ) : ℝ) * ε ^ (-(2 * (r : ℤ))) := by
  have h1 : (N.choose r : ℝ) * (r.factorial : ℝ) ≤ (N : ℝ) ^ r := by
    have hnat : N.choose r * r.factorial ≤ N ^ r := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow N r
    exact_mod_cast hnat
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have h2 : (N : ℝ) ^ r ≤ ((A : ℝ) * ε ^ (-2 : ℤ)) ^ r :=
    pow_le_pow_left₀ (Nat.cast_nonneg N) hN r
  have h3 : ((A : ℝ) * ε ^ (-2 : ℤ)) ^ r = ((A ^ r : ℕ) : ℝ) * ε ^ (-(2 * (r : ℤ))) := by
    rw [mul_pow, ← zpow_natCast (ε ^ (-2 : ℤ)) r, ← zpow_mul]
    simp only [Nat.cast_pow]
    rw [show (-2 : ℤ) * (r : ℤ) = -(2 * (r : ℤ)) by ring]
  have h4 : ((A ^ r : ℕ) : ℝ) ≤ ((A ^ A : ℕ) : ℝ) * (r.factorial : ℝ) := by
    exact_mod_cast pow_le_pow_self_mul_factorial A r
  have hpow_nn : 0 ≤ ε ^ (-(2 * (r : ℤ))) := zpow_nonneg hε.le _
  have h5 : (N.choose r : ℝ) * (r.factorial : ℝ) ≤
      ((A ^ A : ℕ) : ℝ) * ε ^ (-(2 * (r : ℤ))) * (r.factorial : ℝ) := by
    calc (N.choose r : ℝ) * (r.factorial : ℝ) ≤ (N : ℝ) ^ r := h1
      _ ≤ ((A ^ r : ℕ) : ℝ) * ε ^ (-(2 * (r : ℤ))) := h3 ▸ h2
      _ ≤ (((A ^ A : ℕ) : ℝ) * (r.factorial : ℝ)) * ε ^ (-(2 * (r : ℤ))) :=
        mul_le_mul_of_nonneg_right h4 hpow_nn
      _ = ((A ^ A : ℕ) : ℝ) * ε ^ (-(2 * (r : ℤ))) * (r.factorial : ℝ) := by ring
  exact le_of_mul_le_mul_right h5 hfac_pos

/-- Sum of binomial coefficients:
`∑_{r=0}^k Choose(N, r) ≤ (k + 1) * A^A * ε^{-2k}` for `0 < ε ≤ 1`. -/
theorem sum_choose_le_uniform {N k A : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : (N : ℝ) ≤ (A : ℝ) * ε ^ (-2 : ℤ)) :
    ((∑ r ∈ Finset.range (k + 1), N.choose r : ℕ) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * ((A ^ A : ℕ) : ℝ) * ε ^ (-(2 * (k : ℤ))) := by
  rw [Nat.cast_sum]
  calc ∑ r ∈ Finset.range (k + 1), (N.choose r : ℝ)
      ≤ ∑ _r ∈ Finset.range (k + 1), (((A ^ A : ℕ) : ℝ) * ε ^ (-(2 * (k : ℤ)))) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        refine (choose_le_uniform_eps hε hN).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [zpow_neg, zpow_neg]
        refine inv_anti₀ (zpow_pos hε _) ?_
        have h1 : (2 * (r : ℤ)) ≤ (2 * (k : ℤ)) := by omega
        exact_mod_cast pow_le_pow_of_le_one hε.le hε1 (by omega : 2 * r ≤ 2 * k)
    _ = ((k + 1 : ℕ) : ℝ) * ((A ^ A : ℕ) : ℝ) * ε ^ (-(2 * (k : ℤ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Every terrain vertex abscissa is at least `T.leftX`. -/
theorem Terrain.xs_leftX_le (T : Terrain) (i : Fin (T.m + 1)) : T.leftX ≤ T.xs i := by
  by_cases hi : i.val = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; exact le_refl _
  · exact (T.hxs (Fin.lt_def.mpr (by dsimp; omega))).le

/-- Every terrain vertex abscissa is at most `T.rightX`. -/
theorem Terrain.xs_le_rightX (T : Terrain) (i : Fin (T.m + 1)) : T.xs i ≤ T.rightX := by
  by_cases hi : i.val = T.m
  · rw [show i = ⟨T.m, by omega⟩ from Fin.ext hi]; exact le_refl _
  · exact (T.hxs (Fin.lt_def.mpr (by have := i.isLt; dsimp; omega))).le

/-- Explicit linear interpolation formula for `T.upperEnv` on terrain edge `e`. -/
theorem Terrain.upperEnv_on_edge (T : Terrain) (e : Fin T.m) {x : ℝ}
    (hx1 : T.xs ⟨e.val, by omega⟩ ≤ x) (hx2 : x ≤ T.xs ⟨e.val + 1, by omega⟩) :
    T.upperEnv x =
      T.ys ⟨e.val, by omega⟩ +
        (T.ys ⟨e.val + 1, by omega⟩ - T.ys ⟨e.val, by omega⟩) *
          ((x - T.xs ⟨e.val, by omega⟩) /
            (T.xs ⟨e.val + 1, by omega⟩ - T.xs ⟨e.val, by omega⟩)) := by
  rw [T.upperEnv_eq_edgeLinear e hx1 hx2, T.edgeLinear_eq_lineY]
  simp only [lineY_eq_formula, Terrain.upperVertex_zero, Terrain.upperVertex_one,
    Fin.castSucc, Fin.castAdd, Fin.succ]
  rfl

end Papers.arxiv_2206_02396
