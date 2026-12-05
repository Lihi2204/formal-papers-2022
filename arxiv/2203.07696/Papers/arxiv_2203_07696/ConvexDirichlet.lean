/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Filonov, Michael Levitin, Iosif
   Polterovich, David A. Sher, "Pólya’s conjecture for Euclidean balls", arXiv:2203.07696 (v4),
   https://arxiv.org/abs/2203.07696, DOI: https://doi.org/10.1007/s00222-023-01198-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Convex Lattice-Point Counting Inequalities: Dirichlet Case (`arXiv:2203.07696v4`, §5)

Self-contained formalization of the one-dimensional Dirichlet convex lattice-counting inequalities
used to prove Pólya's conjecture for the disk in Section 5 of N. Filonov, M. Levitin,
I. Polterovich, and D. A. Sher, *Pólya's conjecture for Euclidean balls* (`arXiv:2203.07696v4`).

## Main declarations

- `Papers.arxiv_2203_07696.dirichlet_interval_floor_sum_le`,
  `Papers.arxiv_2203_07696.dirichlet_interval_floor_sum_eq_iff`: Dirichlet interval floor-sum
  upper bound
  and exact three-branch equality characterization.
- `Papers.arxiv_2203_07696.dirichlet_convex_lattice_sum_le`,
  `Papers.arxiv_2203_07696.dirichlet_convex_lattice_int_floor_sum_le`,
  `Papers.arxiv_2203_07696.dirichlet_convex_lattice_sum_eq_iff`,
  `Papers.arxiv_2203_07696.dirichlet_convex_lattice_int_floor_sum_eq_iff`,
  `Papers.arxiv_2203_07696.dirichlet_convex_lattice_sum_lt`,
  `Papers.arxiv_2203_07696.dirichlet_convex_lattice_int_floor_sum_lt`,
  `Papers.arxiv_2203_07696.dirichlet_convex_lattice_half_sum_lt`: global Dirichlet
  lattice-counting bounds,
  equality characterizations, and strict positive-value corollaries.
- `Papers.arxiv_2203_07696.dirichlet_level_finset_eq_Icc_floor_inv`,
  `Papers.arxiv_2203_07696.dirichlet_level_max_eq_floor_inv`,
  `Papers.arxiv_2203_07696.dirichlet_level_max_eq_floor_invFunOn`: inverse-floor formulas for
  integer
  level-crossing maxima.
- `Papers.arxiv_2203_07696.exists_dirichlet_convex_lattice_strict_witness`,
  `Papers.arxiv_2203_07696.exists_dirichlet_convex_lattice_eq_witness`: concrete non-vacuity
  witnesses.

## Source correspondence

- `\label{lem:Dcount}` (`\eqref{eq:32}`):
  `Papers.arxiv_2203_07696.dirichlet_interval_floor_sum_le`
- `\label{rem:equality}`: `Papers.arxiv_2203_07696.dirichlet_interval_floor_sum_eq_iff`
- `\label{thm:countDdisk}` (`\eqref{eq:gmaincount}`):
  `Papers.arxiv_2203_07696.dirichlet_convex_lattice_sum_le`,
  `Papers.arxiv_2203_07696.dirichlet_convex_lattice_int_floor_sum_le`,
  `Papers.arxiv_2203_07696.dirichlet_convex_lattice_sum_eq_iff`,
  `Papers.arxiv_2203_07696.dirichlet_convex_lattice_int_floor_sum_eq_iff`,
  `Papers.arxiv_2203_07696.dirichlet_convex_lattice_sum_lt`,
  `Papers.arxiv_2203_07696.dirichlet_convex_lattice_int_floor_sum_lt`,
  `Papers.arxiv_2203_07696.dirichlet_convex_lattice_half_sum_lt`
- `\label{rem:Lk}` (`\eqref{eq:Lk}`):
  `Papers.arxiv_2203_07696.dirichlet_level_finset_eq_Icc_floor_inv`,
  `Papers.arxiv_2203_07696.dirichlet_level_max_eq_floor_inv`,
  `Papers.arxiv_2203_07696.dirichlet_level_max_eq_floor_invFunOn`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_07696

/-! ### Internal analytical and combinatorial helpers -/

private lemma continuousOn_of_half_lipschitz {s : Set ℝ} {g : ℝ → ℝ}
    (hg : ∀ z ∈ s, ∀ w ∈ s, |g z - g w| ≤ (1 / 2) * |z - w|) :
    ContinuousOn g s := by
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  refine ⟨ε, hε, fun w hw hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  linarith [hg w hw z hz, abs_nonneg (w - z)]

private lemma half_lip_sub_le {s : Set ℝ} {g : ℝ → ℝ}
    (hg : ∀ z ∈ s, ∀ w ∈ s, |g z - g w| ≤ (1 / 2) * |z - w|)
    {z w : ℝ} (hz : z ∈ s) (hw : w ∈ s) (hzw : z ≤ w) :
    g z - g w ≤ (1 / 2) * (w - z) := by
  have h := hg z hz w hw
  rw [abs_of_nonpos (sub_nonpos.2 hzw)] at h
  linarith [le_abs_self (g z - g w)]

private lemma convexOn_secant_mul_le {s : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ s g)
    {x y z : ℝ} (hx : x ∈ s) (hz : z ∈ s) (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) :
    (z - x) * g y ≤ (z - y) * g x + (y - x) * g z := by
  have hpos : 0 < z - x := sub_pos.2 hxz
  set a := (z - y) / (z - x)
  set b := (y - x) / (z - x)
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hpos.ne']; ring
  have hcomb : a • x + b • z = y := by simp only [smul_eq_mul, a, b]; field_simp [hpos.ne']; ring
  have hconv := hg.2 hx hz (div_nonneg (sub_nonneg.2 hyz) hpos.le)
    (div_nonneg (sub_nonneg.2 hxy) hpos.le) hab
  rw [hcomb] at hconv; simp only [smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hpos.le
  have hcalc : (z - x) * ((z - y) / (z - x) * g x + (y - x) / (z - x) * g z) =
      (z - y) * g x + (y - x) * g z := by field_simp [hpos.ne']
  linarith

private lemma convexOn_midpoint_two_mul_le {s : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ s g)
    {x z : ℝ} (hx : x ∈ s) (hz : z ∈ s) :
    2 * g ((x + z) / 2) ≤ g x + g z := by
  have h := hg.2 hx hz (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z = (x + z) / 2 by simp only [smul_eq_mul]; ring] at h
  simp only [smul_eq_mul] at h; linarith

private lemma convexOn_sub_const {s : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ s g) (c : ℝ) :
    ConvexOn ℝ s (fun z ↦ g z - c) := by
  refine ⟨hg.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  linarith [show (a + b) * c = c by rw [hab, one_mul]]

private lemma intervalIntegrable_of_antitoneOn_Icc {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg : AntitoneOn g (Set.Icc a b)) :
    IntervalIntegrable g MeasureTheory.volume a b := by
  apply AntitoneOn.intervalIntegrable; rwa [Set.uIcc_of_le hab]

private lemma integral_add_reflect_eq_two_mul {a b : ℝ} {g : ℝ → ℝ}
    (hgi : IntervalIntegrable g MeasureTheory.volume a b) :
    (∫ z in a..b, (g z + g (a + b - z))) = 2 * ∫ z in a..b, g z := by
  have hrefl_int : IntervalIntegrable (fun z ↦ g (a + b - z)) MeasureTheory.volume a b := by
    simpa only [add_sub_cancel_left, add_sub_cancel_right] using (hgi.comp_sub_left (a + b)).symm
  rw [intervalIntegral.integral_add hgi hrefl_int]
  have hrefl_eq : (∫ z in a..b, g (a + b - z)) = ∫ z in a..b, g z := by
    have h := intervalIntegral.integral_comp_sub_left (a := a) (b := b) g (a + b)
    simpa only [add_sub_cancel_left, add_sub_cancel_right] using h
  linarith

private lemma midpoint_mul_le_integral_of_convexOn {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg_conv : ConvexOn ℝ (Set.Icc a b) g)
    (hg_int : IntervalIntegrable g MeasureTheory.volume a b) :
    (b - a) * g ((a + b) / 2) ≤ ∫ z in a..b, g z := by
  have hrefl_int : IntervalIntegrable (fun z ↦ g (a + b - z)) MeasureTheory.volume a b := by
    simpa only [add_sub_cancel_left, add_sub_cancel_right] using
      (hg_int.comp_sub_left (a + b)).symm
  have hmono : (∫ z in a..b, 2 * g ((a + b) / 2)) ≤ ∫ z in a..b, (g z + g (a + b - z)) := by
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (hg_int.add hrefl_int) fun z hz ↦ ?_
    have hmid := convexOn_midpoint_two_mul_le (x := z) (z := a + b - z) hg_conv hz
      ⟨by linarith [hz.2], by linarith [hz.1]⟩
    rwa [show (z + (a + b - z)) / 2 = (a + b) / 2 by ring] at hmid
  rw [intervalIntegral.integral_const, smul_eq_mul, integral_add_reflect_eq_two_mul hg_int] at hmono
  linarith

private lemma eq_zero_on_Icc_of_integral_le_zero {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh_cont : ContinuousOn h (Set.Icc a b)) (hh_nonneg : ∀ z ∈ Set.Icc a b, 0 ≤ h z)
    (hh_int : ∫ z in a..b, h z ≤ 0) :
    ∀ z ∈ Set.Icc a b, h z = 0 := by
  intro z hz; by_contra hne
  linarith [intervalIntegral.integral_pos hab hh_cont
    (fun w hw ↦ hh_nonneg w (Set.Ioc_subset_Icc_self hw))
    ⟨z, hz, lt_of_le_of_ne (hh_nonneg z hz) (Ne.symm hne)⟩]

private lemma add_reflect_eq_of_midpoint_integral_eq {a b : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Set.Icc a b)) (hg_conv : ConvexOn ℝ (Set.Icc a b) g)
    (hint_eq : ∫ z in a..b, g z = (b - a) * g ((a + b) / 2)) :
    ∀ z ∈ Set.Icc a b, g z + g (a + b - z) = 2 * g ((a + b) / 2) := by
  have hg_int : IntervalIntegrable g MeasureTheory.volume a b :=
    hg_cont.intervalIntegrable_of_Icc hab.le
  have hrefl_int : IntervalIntegrable (fun z ↦ g (a + b - z)) MeasureTheory.volume a b := by
    simpa only [add_sub_cancel_left, add_sub_cancel_right] using
      (hg_int.comp_sub_left (a + b)).symm
  have hzero : ∀ z ∈ Set.Icc a b, g z + g (a + b - z) - 2 * g ((a + b) / 2) = 0 := by
    apply eq_zero_on_Icc_of_integral_le_zero hab
    · exact (hg_cont.add (hg_cont.comp (continuous_const.sub continuous_id).continuousOn
        fun z hz ↦ ⟨by dsimp; linarith [hz.2], by dsimp; linarith [hz.1]⟩)).sub continuousOn_const
    · intro z hz
      have hmid := convexOn_midpoint_two_mul_le (x := z) (z := a + b - z) hg_conv hz
        ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rw [show (z + (a + b - z)) / 2 = (a + b) / 2 by ring] at hmid; linarith
    · rw [intervalIntegral.integral_sub (hg_int.add hrefl_int) intervalIntegrable_const,
        integral_add_reflect_eq_two_mul hg_int, intervalIntegral.integral_const, smul_eq_mul,
        hint_eq]; linarith
  exact fun z hz ↦ by linarith [hzero z hz]

private def trapSum (f : ℤ → ℝ) (i j : ℤ) : ℝ :=
  (1 / 2 : ℝ) * f i + (∑ m ∈ Finset.Icc (i + 1) (j - 1), f m) + (1 / 2 : ℝ) * f j

private lemma sum_Icc_eq_ends_add_interior {f : ℤ → ℝ} {i j : ℤ} (hij : i < j) :
    ∑ m ∈ Finset.Icc i j, f m = f i + (∑ m ∈ Finset.Icc (i + 1) (j - 1), f m) + f j := by
  have h1 : Finset.Icc i j = Insert.insert j (Finset.Icc i (j - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2 : Finset.Icc i (j - 1) = Insert.insert i (Finset.Icc (i + 1) (j - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hj_not : j ∉ Finset.Icc i (j - 1) := by simp only [Finset.mem_Icc]; omega
  have hi_not : i ∉ Finset.Icc (i + 1) (j - 1) := by simp only [Finset.mem_Icc]; omega
  rw [h1, Finset.sum_insert hj_not, h2, Finset.sum_insert hi_not]; ring

private lemma trapSum_eq_sum_sub_halves {f : ℤ → ℝ} {i j : ℤ} (hij : i < j) :
    trapSum f i j = (∑ m ∈ Finset.Icc i j, f m) - (1 / 2 : ℝ) * f i - (1 / 2 : ℝ) * f j := by
  rw [trapSum, sum_Icc_eq_ends_add_interior hij]; ring

private lemma trapSum_add_adjacent {f : ℤ → ℝ} {i k j : ℤ} (hik : i < k) (hkj : k < j) :
    trapSum f i k + trapSum f k j = trapSum f i j := by
  rw [trapSum_eq_sum_sub_halves hik, trapSum_eq_sum_sub_halves hkj,
    trapSum_eq_sum_sub_halves (hik.trans hkj)]
  have hunion : Finset.Icc i k ∪ Finset.Icc k j = Finset.Icc i j := by
    ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hinter : Finset.Icc i k ∩ Finset.Icc k j = {k} := by
    ext m; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]; omega
  have hsum := Finset.sum_union_inter (s₁ := Finset.Icc i k) (s₂ := Finset.Icc k j) (f := f)
  rw [hunion, hinter, Finset.sum_singleton] at hsum; linarith

private lemma trapSum_sub_const {f : ℤ → ℝ} {i j : ℤ} (hij : i < j) (c : ℝ) :
    trapSum (fun m ↦ f m - c) i j = trapSum f i j - ((j : ℝ) - (i : ℝ)) * c := by
  rw [trapSum, trapSum, Finset.sum_sub_distrib, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  have heq : ((j - 1 + 1 - (i + 1)).toNat : ℤ) = j - i - 1 := by omega
  have hcard : (((j - 1 + 1 - (i + 1)).toNat : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) - 1 := by
    exact_mod_cast heq
  rw [hcard]; ring

private lemma strictAnti_fin_chain {a : ℕ → ℤ} {n : ℕ} (hdec : ∀ k ≤ n, a (k + 1) < a k) :
    a (n + 1) < a 0 := by
  induction n with
  | zero => exact hdec 0 le_rfl
  | succ m ih =>
      exact (hdec (m + 1) le_rfl).trans (ih fun k hk ↦ hdec k (Nat.le_succ_of_le hk))

private lemma sum_trapSum_decreasing {f : ℤ → ℝ} {a : ℕ → ℤ} :
    ∀ {N : ℕ}, 0 < N → (∀ k < N, a (k + 1) < a k) →
      ∑ k ∈ Finset.range N, trapSum f (a (k + 1)) (a k) = trapSum f (a N) (a 0)
  | 1, _, _ => by simp only [Finset.range_one, Finset.sum_singleton]
  | n + 2, _, hdec => by
      rw [Finset.sum_range_succ, sum_trapSum_decreasing (Nat.succ_pos n)
        (fun k hk ↦ hdec k (Nat.lt_succ_of_lt hk)), add_comm,
        trapSum_add_adjacent (hdec (n + 1) (Nat.lt_succ_self _))
          (strictAnti_fin_chain fun k hk ↦ hdec k (Nat.lt_succ_of_lt (Nat.lt_succ_of_le hk)))]

private lemma antitone_fin_chain {a : ℕ → ℝ} :
    ∀ {N : ℕ}, (∀ k < N, a (k + 1) ≤ a k) → ∀ k ≤ N, a N ≤ a k ∧ a k ≤ a 0
  | 0, _, k, hk => by obtain rfl := Nat.le_zero.1 hk; exact ⟨le_rfl, le_rfl⟩
  | n + 1, hdec, k, hk => by
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · have ih0 := (antitone_fin_chain (fun j hj ↦ hdec j (Nat.lt_succ_of_lt hj)) n le_rfl).2
        exact ⟨le_rfl, (hdec n (Nat.lt_succ_self n)).trans ih0⟩
      · have ih := antitone_fin_chain (fun j hj ↦ hdec j (Nat.lt_succ_of_lt hj))
          k (Nat.lt_succ_iff.1 hlt)
        exact ⟨(hdec n (Nat.lt_succ_self n)).trans ih.1, ih.2⟩

private lemma sum_integral_decreasing {g : ℝ → ℝ} {a : ℕ → ℝ} :
    ∀ {N : ℕ}, (∀ k < N, a (k + 1) ≤ a k) →
      (∀ x ∈ Set.Icc (a N) (a 0), ∀ y ∈ Set.Icc (a N) (a 0), x ≤ y → g y ≤ g x) →
      ∑ k ∈ Finset.range N, ∫ z in a (k + 1)..a k, g z = ∫ z in a N..a 0, g z
  | 0, _, _ => by simp
  | n + 1, hdec, hanti => by
      have ha_mono := antitone_fin_chain hdec
      have hg_anti_full : AntitoneOn g (Set.Icc (a (n + 1)) (a 0)) := hanti
      rw [Finset.sum_range_succ, sum_integral_decreasing
        (fun k hk ↦ hdec k (Nat.lt_succ_of_lt hk))]
      · rw [add_comm]
        exact intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_antitoneOn_Icc (hdec n (Nat.lt_succ_self n))
            (hg_anti_full.mono (Set.Icc_subset_Icc (ha_mono (n + 1) le_rfl).1
              (ha_mono n (Nat.le_succ n)).2)))
          (intervalIntegrable_of_antitoneOn_Icc (ha_mono n (Nat.le_succ n)).2
            (hg_anti_full.mono (Set.Icc_subset_Icc (ha_mono n (Nat.le_succ n)).1 le_rfl)))
      · exact fun x hx y hy hxy ↦ hg_anti_full
          ⟨(ha_mono n (Nat.le_succ n)).1.trans hx.1, hx.2⟩
          ⟨(ha_mono n (Nat.le_succ n)).1.trans hy.1, hy.2⟩ hxy

private lemma natFloor_cast_int_eq {x : ℝ} (hx : 0 ≤ x) : (⌊x⌋₊ : ℤ) = ⌊x⌋ :=
  (Int.floor_eq_iff.2 ⟨by exact_mod_cast Nat.floor_le hx,
    by exact_mod_cast Nat.lt_floor_add_one x⟩).symm

private lemma sum_Icc_nat_floor_eq_int_floor {a : ℕ} {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    {g : ℝ → ℝ} (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z) :
    ((∑ m ∈ Finset.Icc a ⌊b⌋₊, ⌊g (m : ℝ) + c⌋₊ : ℕ) : ℤ) =
      ∑ m ∈ Finset.Icc (a : ℤ) ⌊b⌋, ⌊g (m : ℝ) + c⌋ := by
  rw [Nat.cast_sum]
  refine Finset.sum_nbij (fun m : ℕ ↦ (m : ℤ)) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_Icc] at hm ⊢
    exact ⟨by exact_mod_cast hm.1, (by exact_mod_cast hm.2 : (m : ℤ) ≤ ⌊b⌋₊).trans_eq
      (natFloor_cast_int_eq hb)⟩
  · exact fun _ _ _ _ h ↦ Nat.cast_injective h
  · intro m hm
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Icc, ← natFloor_cast_int_eq hb] at hm ⊢
    exact ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩
  · intro m hm; rw [Finset.mem_Icc] at hm
    exact natFloor_cast_int_eq (add_nonneg
      (hg_nonneg (m : ℝ) ⟨Nat.cast_nonneg m, (Nat.cast_le.2 hm.2).trans (Nat.floor_le hb)⟩) hc)

private lemma nat_sup_id_mem {s : Finset ℕ} (hs : s.Nonempty) : s.sup id ∈ s := by
  have heq : s.sup id = s.max' hs :=
    le_antisymm (Finset.sup_le fun x hx ↦ Finset.le_max' s x hx)
      (Finset.le_sup (f := id) (Finset.max'_mem s hs))
  rw [heq]; exact Finset.max'_mem s hs

/-! ### Dirichlet interval bound and equality characterization -/

private lemma dirichlet_case_K1 {i j : ℤ} {g : ℝ → ℝ} (hij : i < j)
    (hg_anti : AntitoneOn g (Set.Icc (i : ℝ) ((j : ℝ) + 1)))
    (hg_conv : ConvexOn ℝ (Set.Icc (i : ℝ) ((j : ℝ) + 1)) g)
    (hg_lip : ∀ z ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1), ∀ w ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1),
      |g z - g w| ≤ (1 / 2) * |z - w|)
    (hgj : 0 ≤ g (j : ℝ)) (hgi_ge : (3 / 4 : ℝ) ≤ g (i : ℝ)) :
    (1 / 2 : ℝ) ≤ ∫ z in (i : ℝ)..(j : ℝ), g z ∧
      ((1 / 2 : ℝ) = ∫ z in (i : ℝ)..(j : ℝ), g z →
        j = i + 1 ∧ ∀ z ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1), g z = ((i : ℝ) - z) / 2 + 3 / 4) := by
  have hij1R : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
  have hi_mem : (i : ℝ) ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1) := ⟨le_rfl, by linarith⟩
  have hi1_mem : (i : ℝ) + 1 ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1) := ⟨by linarith, by linarith⟩
  have hj_mem : (j : ℝ) ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1) := ⟨by linarith, by linarith⟩
  have hg_cont := continuousOn_of_half_lipschitz hg_lip
  have hg_nonneg : ∀ z ∈ Set.Icc (i : ℝ) (j : ℝ), 0 ≤ g z := fun z hz ↦
    hgj.trans (hg_anti ⟨hz.1, by linarith [hz.2]⟩ hj_mem hz.2)
  have hgi_lip_mid : g (i : ℝ) - g ((i : ℝ) + 1 / 2) ≤ 1 / 4 := by
    linarith [half_lip_sub_le hg_lip hi_mem (w := (i : ℝ) + 1 / 2)
      ⟨by linarith, by linarith⟩ (by linarith)]
  have hint1_int := intervalIntegrable_of_antitoneOn_Icc (by linarith : (i : ℝ) ≤ (i : ℝ) + 1)
    (hg_anti.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
  have hint2_int := intervalIntegrable_of_antitoneOn_Icc hij1R
    (hg_anti.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))
  have hint1_lb : g ((i : ℝ) + 1 / 2) ≤ ∫ z in (i : ℝ)..((i : ℝ) + 1), g z := by
    have h := midpoint_mul_le_integral_of_convexOn (by linarith : (i : ℝ) ≤ (i : ℝ) + 1)
      (hg_conv.subset (Set.Icc_subset_Icc le_rfl (by linarith)) (convex_Icc _ _)) hint1_int
    rw [show ((i : ℝ) + ((i : ℝ) + 1)) / 2 = (i : ℝ) + 1 / 2 by ring] at h; linarith
  have hint2_nn : 0 ≤ ∫ z in ((i : ℝ) + 1)..(j : ℝ), g z :=
    intervalIntegral.integral_nonneg hij1R fun z hz ↦ hg_nonneg z ⟨by linarith [hz.1], hz.2⟩
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1_int hint2_int).symm
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hint1_eq : (∫ z in (i : ℝ)..((i : ℝ) + 1), g z) = 1 / 2 := by linarith
  have hmid_eq_val : g ((i : ℝ) + 1 / 2) = 1 / 2 := by linarith
  have hgi_eq : g (i : ℝ) = 3 / 4 := by linarith
  have hrefl := add_reflect_eq_of_midpoint_integral_eq (by linarith : (i : ℝ) < (i : ℝ) + 1)
    (hg_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
    (hg_conv.subset (Set.Icc_subset_Icc le_rfl (by linarith)) (convex_Icc _ _))
    (by
      rw [show ((i : ℝ) + ((i : ℝ) + 1)) / 2 = (i : ℝ) + 1 / 2 by ring, hmid_eq_val, hint1_eq]
      ring)
  have hgi1_eq : g ((i : ℝ) + 1) = 1 / 4 := by
    have h := hrefl (i : ℝ) ⟨le_rfl, by linarith⟩
    rw [show ((i : ℝ) + ((i : ℝ) + 1)) / 2 = (i : ℝ) + 1 / 2 by ring,
      show (i : ℝ) + ((i : ℝ) + 1) - (i : ℝ) = (i : ℝ) + 1 by ring, hmid_eq_val] at h
    linarith
  have hj_eq : j = i + 1 := by
    by_contra hne
    have hlt_j : (i : ℝ) + 1 < (j : ℝ) := by exact_mod_cast (show i + 1 < j by omega)
    linarith [eq_zero_on_Icc_of_integral_le_zero hlt_j
      (hg_cont.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))
      (fun z hz ↦ hg_nonneg z ⟨by linarith [hz.1], hz.2⟩) (by linarith)
      ((i : ℝ) + 1) ⟨le_rfl, hlt_j.le⟩]
  refine ⟨hj_eq, fun z hz ↦ ?_⟩
  have hz_mem : z ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1) := ⟨hz.1, by linarith [hz.2]⟩
  linarith [half_lip_sub_le hg_lip hi_mem hz_mem hz.1,
    half_lip_sub_le hg_lip hz_mem hi1_mem hz.2]

private lemma dirichlet_case_K2 {i j : ℤ} {g : ℝ → ℝ} (hij2 : i + 2 ≤ j)
    (hg_anti : AntitoneOn g (Set.Icc (i : ℝ) ((j : ℝ) + 1)))
    (hg_conv : ConvexOn ℝ (Set.Icc (i : ℝ) ((j : ℝ) + 1)) g)
    (hg_lip : ∀ z ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1), ∀ w ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1),
      |g z - g w| ≤ (1 / 2) * |z - w|)
    (hgj : 0 ≤ g (j : ℝ)) (hgj1 : g ((j : ℝ) + 1) ≤ 0)
    (hgi1_ge : (3 / 4 : ℝ) ≤ g ((i : ℝ) + 1)) :
    (3 / 2 : ℝ) ≤ ∫ z in (i : ℝ)..(j : ℝ), g z ∧
      ((3 / 2 : ℝ) = ∫ z in (i : ℝ)..(j : ℝ), g z →
        j = i + 2 ∧ ∃ s ∈ Set.Icc (3 / 8 : ℝ) (1 / 2),
          ∀ z ∈ Set.Icc (i : ℝ) ((i : ℝ) + 2), g z = s * ((i : ℝ) + 1 - z) + 3 / 4) := by
  have hij2R : (i : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hij2
  have hi_mem : (i : ℝ) ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1) := ⟨le_rfl, by linarith⟩
  have hi1_mem : (i : ℝ) + 1 ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1) := ⟨by linarith, by linarith⟩
  have hj_mem : (j : ℝ) ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1) := ⟨by linarith, by linarith⟩
  have hg_cont := continuousOn_of_half_lipschitz hg_lip
  have hg_nonneg : ∀ z ∈ Set.Icc (i : ℝ) (j : ℝ), 0 ≤ g z := fun z hz ↦
    hgj.trans (hg_anti ⟨hz.1, by linarith [hz.2]⟩ hj_mem hz.2)
  have hint1_int := intervalIntegrable_of_antitoneOn_Icc (by linarith : (i : ℝ) ≤ (i : ℝ) + 2)
    (hg_anti.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
  have hint2_int := intervalIntegrable_of_antitoneOn_Icc hij2R
    (hg_anti.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))
  have hint1_lb : 2 * g ((i : ℝ) + 1) ≤ ∫ z in (i : ℝ)..((i : ℝ) + 2), g z := by
    have h := midpoint_mul_le_integral_of_convexOn (by linarith : (i : ℝ) ≤ (i : ℝ) + 2)
      (hg_conv.subset (Set.Icc_subset_Icc le_rfl (by linarith)) (convex_Icc _ _)) hint1_int
    rw [show ((i : ℝ) + ((i : ℝ) + 2)) / 2 = (i : ℝ) + 1 by ring] at h; linarith
  have hint2_nn : 0 ≤ ∫ z in ((i : ℝ) + 2)..(j : ℝ), g z :=
    intervalIntegral.integral_nonneg hij2R fun z hz ↦ hg_nonneg z ⟨by linarith [hz.1], hz.2⟩
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1_int hint2_int).symm
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hgi1_eq : g ((i : ℝ) + 1) = 3 / 4 := by linarith
  have hint1_eq : (∫ z in (i : ℝ)..((i : ℝ) + 2), g z) = 3 / 2 := by linarith
  have hj_eq : j = i + 2 := by
    by_contra hne
    have hlt_j : (i : ℝ) + 2 < (j : ℝ) := by exact_mod_cast (show i + 2 < j by omega)
    have hgi2_zero := eq_zero_on_Icc_of_integral_le_zero hlt_j
      (hg_cont.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))
      (fun z hz ↦ hg_nonneg z ⟨by linarith [hz.1], hz.2⟩) (by linarith)
      ((i : ℝ) + 2) ⟨le_rfl, hlt_j.le⟩
    linarith [half_lip_sub_le hg_lip hi1_mem (w := (i : ℝ) + 2)
      ⟨by linarith, by linarith⟩ (by linarith)]
  have hconv_Icc : ConvexOn ℝ (Set.Icc (i : ℝ) ((i : ℝ) + 2)) g :=
    hg_conv.subset (Set.Icc_subset_Icc le_rfl (by linarith)) (convex_Icc _ _)
  have hrefl := add_reflect_eq_of_midpoint_integral_eq (by linarith : (i : ℝ) < (i : ℝ) + 2)
    (hg_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith))) hconv_Icc
    (by rw [show ((i : ℝ) + ((i : ℝ) + 2)) / 2 = (i : ℝ) + 1 by ring, hgi1_eq, hint1_eq]; ring)
  have hgi_add_gi2 : g (i : ℝ) + g ((i : ℝ) + 2) = 3 / 2 := by
    have h := hrefl (i : ℝ) ⟨le_rfl, by linarith⟩
    rw [show ((i : ℝ) + ((i : ℝ) + 2)) / 2 = (i : ℝ) + 1 by ring,
      show (i : ℝ) + ((i : ℝ) + 2) - (i : ℝ) = (i : ℝ) + 2 by ring, hgi1_eq] at h
    linarith
  set s := g (i : ℝ) - 3 / 4
  have hs_ub : s ≤ 1 / 2 := by
    dsimp [s]; linarith [half_lip_sub_le hg_lip hi_mem hi1_mem (by linarith)]
  have hs_lb : (3 / 8 : ℝ) ≤ s := by
    have hjR_eq : (j : ℝ) = (i : ℝ) + 2 := by exact_mod_cast hj_eq
    have hgi3_le : g ((i : ℝ) + 3) ≤ 0 := by rwa [show (i : ℝ) + 3 = (j : ℝ) + 1 by linarith]
    have hmid13 := convexOn_midpoint_two_mul_le hg_conv hi1_mem
      (z := (i : ℝ) + 3) ⟨by linarith, by linarith⟩
    rw [show (((i : ℝ) + 1) + ((i : ℝ) + 3)) / 2 = (i : ℝ) + 2 by ring, hgi1_eq] at hmid13
    dsimp [s] at *; linarith
  refine ⟨hj_eq, s, ⟨hs_lb, hs_ub⟩, fun z hz ↦ ?_⟩
  have hsec1 := convexOn_secant_mul_le hconv_Icc ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    hz.1 hz.2 (by linarith)
  have hsec2 := convexOn_secant_mul_le (y := (i : ℝ) + ((i : ℝ) + 2) - z) hconv_Icc
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    (by linarith [hz.2]) (by linarith [hz.1]) (by linarith)
  have hsum_z := hrefl z hz
  rw [show ((i : ℝ) + ((i : ℝ) + 2)) / 2 = (i : ℝ) + 1 by ring, hgi1_eq] at hsum_z
  rw [show g (i : ℝ) = 3 / 4 + s by dsimp [s]; ring,
    show g ((i : ℝ) + 2) = 3 / 4 - s by dsimp [s]; linarith] at hsec1 hsec2
  linarith

private lemma dirichlet_case_K_ge_3 {i j : ℤ} {K : ℕ} {g : ℝ → ℝ} (hK3 : 3 ≤ K)
    (hK_le : (K : ℤ) ≤ j - i)
    (hg_anti : AntitoneOn g (Set.Icc (i : ℝ) ((j : ℝ) + 1)))
    (hg_conv : ConvexOn ℝ (Set.Icc (i : ℝ) ((j : ℝ) + 1)) g)
    (hgi1 : g ((i : ℝ) + 1) ≤ 1) (hgj : 0 ≤ g (j : ℝ)) (hgj1 : g ((j : ℝ) + 1) ≤ 0)
    (hlast_ge : (3 / 4 : ℝ) ≤ g ((i : ℝ) + (K : ℝ) - 1)) :
    (K : ℝ) - 1 / 2 < ∫ z in (i : ℝ)..(j : ℝ), g z := by
  have hKR3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
  have hKR_le_ji : (K : ℝ) ≤ (j : ℝ) - (i : ℝ) := by exact_mod_cast hK_le
  have hj_mem : (j : ℝ) ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1) := ⟨by linarith, by linarith⟩
  have hg_nonneg : ∀ z ∈ Set.Icc (i : ℝ) (j : ℝ), 0 ≤ g z := fun z hz ↦
    hgj.trans (hg_anti ⟨hz.1, by linarith [hz.2]⟩ hj_mem hz.2)
  have hsec := convexOn_secant_mul_le (x := (i : ℝ) + 1) (y := (i : ℝ) + (K : ℝ) - 1)
    (z := (j : ℝ) + 1) hg_conv ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
    (by linarith) (by linarith) (by linarith)
  have hmul1 : ((j : ℝ) - (i : ℝ)) * (3 / 4) ≤
      (((j : ℝ) + 1) - ((i : ℝ) + 1)) * g ((i : ℝ) + (K : ℝ) - 1) := by
    rw [show ((j : ℝ) + 1) - ((i : ℝ) + 1) = (j : ℝ) - (i : ℝ) by ring]
    exact mul_le_mul_of_nonneg_left hlast_ge (by linarith)
  have hmul2 : (((j : ℝ) + 1) - ((i : ℝ) + (K : ℝ) - 1)) * g ((i : ℝ) + 1) ≤
      (j : ℝ) - (i : ℝ) + 2 - (K : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hgi1
      (by linarith : 0 ≤ ((j : ℝ) + 1) - ((i : ℝ) + (K : ℝ) - 1))]
  have hmul3 : (((i : ℝ) + (K : ℝ) - 1) - ((i : ℝ) + 1)) * g ((j : ℝ) + 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hgj1
  have hji_lb : (i : ℝ) + 2 * (K : ℝ) - 2 ≤ (j : ℝ) := by linarith
  have hint1_int := intervalIntegrable_of_antitoneOn_Icc
    (by linarith : (i : ℝ) ≤ (i : ℝ) + 2 * (K : ℝ) - 2)
    (hg_anti.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
  have hint2_int := intervalIntegrable_of_antitoneOn_Icc hji_lb
    (hg_anti.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))
  have hint1_lb : (2 * (K : ℝ) - 2) * (3 / 4) ≤
      ∫ z in (i : ℝ)..((i : ℝ) + 2 * (K : ℝ) - 2), g z := by
    have h := midpoint_mul_le_integral_of_convexOn
      (by linarith : (i : ℝ) ≤ (i : ℝ) + 2 * (K : ℝ) - 2)
      (hg_conv.subset (Set.Icc_subset_Icc le_rfl (by linarith)) (convex_Icc _ _)) hint1_int
    rw [show ((i : ℝ) + ((i : ℝ) + 2 * (K : ℝ) - 2)) / 2 = (i : ℝ) + (K : ℝ) - 1 by ring] at h
    linarith [mul_le_mul_of_nonneg_left hlast_ge (by linarith : 0 ≤ 2 * (K : ℝ) - 2)]
  have hint2_nn : 0 ≤ ∫ z in ((i : ℝ) + 2 * (K : ℝ) - 2)..(j : ℝ), g z :=
    intervalIntegral.integral_nonneg hji_lb fun z hz ↦ hg_nonneg z ⟨by linarith [hz.1], hz.2⟩
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1_int hint2_int).symm
  linarith

private lemma dirichlet_interval_zero_le_and_eq {i j : ℤ} {g : ℝ → ℝ} (hij : i < j)
    (hg_anti : AntitoneOn g (Set.Icc (i : ℝ) ((j : ℝ) + 1)))
    (hg_conv : ConvexOn ℝ (Set.Icc (i : ℝ) ((j : ℝ) + 1)) g)
    (hg_lip : ∀ z ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1), ∀ w ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1),
      |g z - g w| ≤ (1 / 2) * |z - w|)
    (hgi1 : g ((i : ℝ) + 1) ≤ 1) (hgj : 0 ≤ g (j : ℝ)) (hgj1 : g ((j : ℝ) + 1) ≤ 0) :
    trapSum (fun m ↦ (⌊g (m : ℝ) + 1 / 4⌋ : ℝ)) i j ≤ ∫ z in (i : ℝ)..(j : ℝ), g z ∧
      (trapSum (fun m ↦ (⌊g (m : ℝ) + 1 / 4⌋ : ℝ)) i j = ∫ z in (i : ℝ)..(j : ℝ), g z →
        (∀ z ∈ Set.Icc (i : ℝ) (j : ℝ), g z = 0) ∨
        (j = i + 1 ∧ ∀ z ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1), g z = ((i : ℝ) - z) / 2 + 3 / 4) ∨
        (j = i + 2 ∧ ∃ s ∈ Set.Icc (3 / 8 : ℝ) (1 / 2),
          ∀ z ∈ Set.Icc (i : ℝ) ((i : ℝ) + 2), g z = s * ((i : ℝ) + 1 - z) + 3 / 4)) := by
  classical
  have hijR : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have hi_mem : (i : ℝ) ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1) := ⟨le_rfl, by linarith⟩
  have hi1_mem : (i : ℝ) + 1 ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1) := ⟨by linarith, by linarith⟩
  have hj_mem : (j : ℝ) ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1) := ⟨hijR.le, by linarith⟩
  have hg_nonneg : ∀ z ∈ Set.Icc (i : ℝ) (j : ℝ), 0 ≤ g z := fun z hz ↦
    hgj.trans (hg_anti ⟨hz.1, by linarith [hz.2]⟩ hj_mem hz.2)
  have hgi_ub : g (i : ℝ) ≤ 3 / 2 := by
    linarith [half_lip_sub_le hg_lip hi_mem hi1_mem (by linarith)]
  have hgj_ub : g (j : ℝ) ≤ 1 / 2 := by
    linarith [half_lip_sub_le hg_lip hj_mem (w := (j : ℝ) + 1) ⟨by linarith, le_rfl⟩ (by linarith)]
  set f : ℤ → ℝ := fun m ↦ (⌊g (m : ℝ) + 1 / 4⌋ : ℝ)
  have hf_eq_ite : ∀ m ∈ Finset.Icc i j,
      f m = if (3 / 4 : ℝ) ≤ g (m : ℝ) then 1 else 0 := by
    intro m hm; rw [Finset.mem_Icc] at hm
    have hmR : (m : ℝ) ∈ Set.Icc (i : ℝ) (j : ℝ) :=
      ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
    have hgm_lb : 0 ≤ g (m : ℝ) := hg_nonneg _ hmR
    have hgm_ub : g (m : ℝ) ≤ 3 / 2 :=
      (hg_anti hi_mem ⟨hmR.1, by linarith [hmR.2]⟩ hmR.1).trans hgi_ub
    split_ifs with hge
    · have hfl : ⌊g (m : ℝ) + 1 / 4⌋ = 1 := by
        rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith, by linarith⟩
      dsimp [f]; rw [hfl, Int.cast_one]
    · have hfl : ⌊g (m : ℝ) + 1 / 4⌋ = 0 := by
        rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith, by linarith⟩
      dsimp [f]; rw [hfl, Int.cast_zero]
  have hfj_zero : f j = 0 := by
    have hj_not : ¬ ((3 / 4 : ℝ) ≤ g (j : ℝ)) := by linarith
    simpa only [hj_not, ↓reduceIte] using hf_eq_ite j (Finset.mem_Icc.2 ⟨hij.le, le_rfl⟩)
  set S : Finset ℤ := (Finset.Icc i j).filter (fun m : ℤ ↦ (3 / 4 : ℝ) ≤ g (m : ℝ))
  set K : ℕ := S.card
  have hsum_f : ∑ m ∈ Finset.Icc i j, f m = (K : ℝ) := by
    rw [Finset.sum_congr rfl hf_eq_ite, Finset.sum_boole]
  have hK_le : (K : ℤ) ≤ j - i := by
    have hS_sub : S ⊆ Finset.Icc i (j - 1) := fun m hm ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      rcases hm.1.2.eq_or_lt with rfl | hlt
      · linarith [hm.2, hgj_ub]
      · omega
    have hcard := Finset.card_le_card hS_sub; rw [Int.card_Icc] at hcard; omega
  have hlast_mem : 1 ≤ K → (((i + (K : ℤ) - 1 : ℤ) : ℝ)) ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1) := by
    intro hK1
    have h1 : (i : ℝ) ≤ (((i + (K : ℤ) - 1 : ℤ) : ℝ)) := by
      exact_mod_cast (by omega : i ≤ i + (K : ℤ) - 1)
    have h2 : (((i + (K : ℤ) - 1 : ℤ) : ℝ)) ≤ (j : ℝ) := by
      exact_mod_cast (by omega : i + (K : ℤ) - 1 ≤ j)
    exact ⟨h1, by linarith⟩
  have hK_last_ge : 1 ≤ K → (3 / 4 : ℝ) ≤ g (((i + (K : ℤ) - 1 : ℤ) : ℝ)) := by
    intro hK1; by_contra hlt; push Not at hlt
    have hsub2 : S ⊆ Finset.Icc i (i + (K : ℤ) - 2) := fun m hm ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨hm.1.1, ?_⟩; by_contra hmge
      have hy_mem : (m : ℝ) ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1) :=
        ⟨by exact_mod_cast hm.1.1, by linarith [(by exact_mod_cast hm.1.2 : (m : ℝ) ≤ (j : ℝ))]⟩
      have hxy : (((i + (K : ℤ) - 1 : ℤ) : ℝ)) ≤ (m : ℝ) := by
        exact_mod_cast (by omega : i + (K : ℤ) - 1 ≤ m)
      linarith [hm.2, hg_anti (hlast_mem hK1) hy_mem hxy]
    have hcard := Finset.card_le_card hsub2; rw [Int.card_Icc] at hcard; omega
  have htrap : trapSum f i j = (K : ℝ) - (1 / 2 : ℝ) * f i := by
    rw [trapSum_eq_sum_sub_halves hij, hsum_f, hfj_zero]; ring
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · have hS_empty : S = ∅ := Finset.card_eq_zero.1 hK0
    have hgi_lt : g (i : ℝ) < 3 / 4 := by
      by_contra hge; push Not at hge
      have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hij.le⟩, hge⟩
      rw [hS_empty] at hiS; exact Finset.notMem_empty i hiS
    have hfi_zero : f i = 0 := by
      have hi_not : ¬ ((3 / 4 : ℝ) ≤ g (i : ℝ)) := by linarith
      simpa only [hi_not, ↓reduceIte] using hf_eq_ite i (Finset.mem_Icc.2 ⟨le_rfl, hij.le⟩)
    have htrap0 : trapSum f i j = 0 := by rw [htrap, hK0, hfi_zero]; norm_num
    have hint_nn : 0 ≤ ∫ z in (i : ℝ)..(j : ℝ), g z :=
      intervalIntegral.integral_nonneg hijR.le hg_nonneg
    refine ⟨by linarith, fun heq ↦ Or.inl ?_⟩
    exact eq_zero_on_Icc_of_integral_le_zero hijR
      ((continuousOn_of_half_lipschitz hg_lip).mono (Set.Icc_subset_Icc_right (by linarith)))
      hg_nonneg (by linarith)
  · have hgi_ge : (3 / 4 : ℝ) ≤ g (i : ℝ) :=
      (hK_last_ge hKpos).trans (hg_anti hi_mem (hlast_mem hKpos)
        (by exact_mod_cast (by omega : i ≤ i + (K : ℤ) - 1)))
    have hfi_one : f i = 1 := by
      simpa only [hgi_ge, ↓reduceIte] using hf_eq_ite i (Finset.mem_Icc.2 ⟨le_rfl, hij.le⟩)
    have htrapK : trapSum f i j = (K : ℝ) - 1 / 2 := by rw [htrap, hfi_one]; ring
    rcases (show K = 1 ∨ K = 2 ∨ 3 ≤ K by omega) with hK1 | hK2 | hK3
    · have htrap1 : trapSum f i j = 1 / 2 := by rw [htrapK, hK1]; norm_num
      have h1 := dirichlet_case_K1 hij hg_anti hg_conv hg_lip hgj hgi_ge
      exact ⟨by linarith [h1.1], fun heq ↦ Or.inr (Or.inl (h1.2 (by linarith)))⟩
    · have htrap2 : trapSum f i j = 3 / 2 := by rw [htrapK, hK2]; norm_num
      have hgi1_ge : (3 / 4 : ℝ) ≤ g ((i : ℝ) + 1) := by
        have h := hK_last_ge (by omega); rw [hK2] at h
        simpa [show ((i + (2 : ℤ) - 1 : ℤ) : ℝ) = (i : ℝ) + 1 by push_cast; ring] using h
      have h2 := dirichlet_case_K2 (by omega) hg_anti hg_conv hg_lip hgj hgj1 hgi1_ge
      exact ⟨by linarith [h2.1], fun heq ↦ Or.inr (Or.inr (h2.2 (by linarith)))⟩
    · have hlast_ge : (3 / 4 : ℝ) ≤ g ((i : ℝ) + (K : ℝ) - 1) := by
        have h := hK_last_ge (by omega)
        have hcast : (((i + (K : ℤ) - 1 : ℤ) : ℝ)) = (i : ℝ) + (K : ℝ) - 1 := by push_cast; ring
        rwa [hcast] at h
      have hstrict := dirichlet_case_K_ge_3 hK3 hK_le hg_anti hg_conv hgi1 hgj hgj1 hlast_ge
      refine ⟨by linarith, fun heq ↦ ?_⟩
      exact absurd (by linarith : (K : ℝ) - 1 / 2 = ∫ z in (i : ℝ)..(j : ℝ), g z) hstrict.ne

private lemma dirichlet_shift_diff_eq {i j n : ℤ} {g : ℝ → ℝ} (hij : i < j)
    (hg_anti : AntitoneOn g (Set.Icc (i : ℝ) ((j : ℝ) + 1))) (c : ℝ) :
    trapSum (fun m ↦ (⌊(g (m : ℝ) - (n : ℝ)) + c⌋ : ℝ)) i j -
        (∫ z in (i : ℝ)..(j : ℝ), (g z - (n : ℝ))) =
      trapSum (fun m ↦ (⌊g (m : ℝ) + c⌋ : ℝ)) i j - ∫ z in (i : ℝ)..(j : ℝ), g z := by
  have hfl : (fun m : ℤ ↦ (⌊(g (m : ℝ) - (n : ℝ)) + c⌋ : ℝ)) =
      fun m : ℤ ↦ (⌊g (m : ℝ) + c⌋ : ℝ) - (n : ℝ) := by
    ext m
    rw [show (g (m : ℝ) - (n : ℝ)) + c = (g (m : ℝ) + c) - (n : ℝ) by ring,
      Int.floor_sub_intCast, Int.cast_sub]
  have hg_int := intervalIntegrable_of_antitoneOn_Icc
    (by exact_mod_cast hij.le : (i : ℝ) ≤ (j : ℝ))
    (hg_anti.mono (Set.Icc_subset_Icc_right (by linarith)))
  rw [hfl, trapSum_sub_const hij, intervalIntegral.integral_sub hg_int intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- For integers `i < j`, `n`, and a decreasing convex `1/2`-Lipschitz function `g` on `[i, j + 1]`
satisfying `g (i + 1) ≤ n + 1`, `n ≤ g j`, and `g (j + 1) ≤ n`, the endpoint-weighted sum of
`⌊g m + 1 / 4⌋` over `m ∈ {i, ..., j}` is bounded above by `∫ z in i..j, g z`. -/
theorem dirichlet_interval_floor_sum_le {i j n : ℤ} {g : ℝ → ℝ} (hij : i < j)
    (hg_anti : AntitoneOn g (Set.Icc (i : ℝ) ((j : ℝ) + 1)))
    (hg_conv : ConvexOn ℝ (Set.Icc (i : ℝ) ((j : ℝ) + 1)) g)
    (hg_lip : ∀ z ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1), ∀ w ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1),
      |g z - g w| ≤ (1 / 2) * |z - w|)
    (hgi1 : g ((i : ℝ) + 1) ≤ (n : ℝ) + 1) (hgj : (n : ℝ) ≤ g (j : ℝ))
    (hgj1 : g ((j : ℝ) + 1) ≤ (n : ℝ)) :
    (1 / 2 : ℝ) * (⌊g (i : ℝ) + 1 / 4⌋ : ℝ) +
        ∑ m ∈ Finset.Icc (i + 1) (j - 1), (⌊g (m : ℝ) + 1 / 4⌋ : ℝ) +
        (1 / 2 : ℝ) * (⌊g (j : ℝ) + 1 / 4⌋ : ℝ) ≤
      ∫ z in (i : ℝ)..(j : ℝ), g z := by
  have hzero := (dirichlet_interval_zero_le_and_eq (g := fun z ↦ g z - (n : ℝ)) hij
    (fun x hx y hy hxy ↦ sub_le_sub_right (hg_anti hx hy hxy) _) (convexOn_sub_const hg_conv _)
    (fun z hz w hw ↦ by simpa only [sub_sub_sub_cancel_right] using hg_lip z hz w hw)
    (by linarith) (by linarith) (by linarith)).1
  have hdiff := dirichlet_shift_diff_eq (n := n) hij hg_anti (1 / 4)
  change trapSum (fun m ↦ (⌊g (m : ℝ) + 1 / 4⌋ : ℝ)) i j ≤ ∫ z in (i : ℝ)..(j : ℝ), g z
  linarith

/-- Under the hypotheses of `dirichlet_interval_floor_sum_le`, equality holds if and only if either
`g` is identically `n` on `[i, j]`, or `j = i + 1` with `g z = n + (i - z) / 2 + 3 / 4` on
`[i, i + 1]`, or `j = i + 2` with `g z = n + s * (i + 1 - z) + 3 / 4` on `[i, i + 2]` for some
slope parameter `s ∈ [3 / 8, 1 / 2]`. -/
theorem dirichlet_interval_floor_sum_eq_iff {i j n : ℤ} {g : ℝ → ℝ} (hij : i < j)
    (hg_anti : AntitoneOn g (Set.Icc (i : ℝ) ((j : ℝ) + 1)))
    (hg_conv : ConvexOn ℝ (Set.Icc (i : ℝ) ((j : ℝ) + 1)) g)
    (hg_lip : ∀ z ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1), ∀ w ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1),
      |g z - g w| ≤ (1 / 2) * |z - w|)
    (hgi1 : g ((i : ℝ) + 1) ≤ (n : ℝ) + 1) (hgj : (n : ℝ) ≤ g (j : ℝ))
    (hgj1 : g ((j : ℝ) + 1) ≤ (n : ℝ)) :
    (1 / 2 : ℝ) * (⌊g (i : ℝ) + 1 / 4⌋ : ℝ) +
        ∑ m ∈ Finset.Icc (i + 1) (j - 1), (⌊g (m : ℝ) + 1 / 4⌋ : ℝ) +
        (1 / 2 : ℝ) * (⌊g (j : ℝ) + 1 / 4⌋ : ℝ) =
      ∫ z in (i : ℝ)..(j : ℝ), g z ↔
      (∀ z ∈ Set.Icc (i : ℝ) (j : ℝ), g z = (n : ℝ)) ∨
      (j = i + 1 ∧
        ∀ z ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1), g z = (n : ℝ) + ((i : ℝ) - z) / 2 + 3 / 4) ∨
      (j = i + 2 ∧ ∃ s ∈ Set.Icc (3 / 8 : ℝ) (1 / 2),
        ∀ z ∈ Set.Icc (i : ℝ) ((i : ℝ) + 2),
          g z = (n : ℝ) + s * ((i : ℝ) + 1 - z) + 3 / 4) := by
  set g₀ : ℝ → ℝ := fun z ↦ g z - (n : ℝ)
  have hg₀_anti : AntitoneOn g₀ (Set.Icc (i : ℝ) ((j : ℝ) + 1)) :=
    fun x hx y hy hxy ↦ sub_le_sub_right (hg_anti hx hy hxy) _
  have hdiff := dirichlet_shift_diff_eq (n := n) hij hg_anti (1 / 4)
  constructor
  · intro heq
    have heq_trap : trapSum (fun m ↦ (⌊g (m : ℝ) + 1 / 4⌋ : ℝ)) i j =
        ∫ z in (i : ℝ)..(j : ℝ), g z := heq
    have heq₀ : trapSum (fun m ↦ (⌊g₀ (m : ℝ) + 1 / 4⌋ : ℝ)) i j =
        ∫ z in (i : ℝ)..(j : ℝ), g₀ z := by dsimp only [g₀]; linarith [hdiff, heq_trap]
    have hcases := (dirichlet_interval_zero_le_and_eq hij hg₀_anti (convexOn_sub_const hg_conv _)
      (fun z hz w hw ↦ by simpa only [g₀, sub_sub_sub_cancel_right] using hg_lip z hz w hw)
      (by simp only [g₀]; linarith) (by simp only [g₀]; linarith)
      (by simp only [g₀]; linarith)).2 heq₀
    rcases hcases with h1 | ⟨hj1, h2⟩ | ⟨hj2, s, hs, h3⟩
    · exact Or.inl fun z hz ↦ by linarith [h1 z hz]
    · exact Or.inr (Or.inl ⟨hj1, fun z hz ↦ by linarith [h2 z hz]⟩)
    · exact Or.inr (Or.inr ⟨hj2, s, hs, fun z hz ↦ by linarith [h3 z hz]⟩)
  · intro hcases
    change trapSum (fun m ↦ (⌊g (m : ℝ) + 1 / 4⌋ : ℝ)) i j = ∫ z in (i : ℝ)..(j : ℝ), g z
    suffices heq₀ : trapSum (fun m ↦ (⌊g₀ (m : ℝ) + 1 / 4⌋ : ℝ)) i j =
        ∫ z in (i : ℝ)..(j : ℝ), g₀ z by dsimp only [g₀] at heq₀; linarith [hdiff, heq₀]
    have hg₀_int := intervalIntegrable_of_antitoneOn_Icc
      (by exact_mod_cast hij.le : (i : ℝ) ≤ (j : ℝ))
      (hg₀_anti.mono (Set.Icc_subset_Icc_right (by linarith)))
    rcases hcases with h1 | ⟨rfl, h2⟩ | ⟨rfl, s, hs, h3⟩
    · have hg₀_zero : ∀ z ∈ Set.Icc (i : ℝ) (j : ℝ), g₀ z = 0 := fun z hz ↦ by simp [g₀, h1 z hz]
      have hf0 : ∀ m ∈ Finset.Icc i j, (⌊g₀ (m : ℝ) + 1 / 4⌋ : ℝ) = 0 := fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        rw [hg₀_zero (m : ℝ) ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩, zero_add]
        have hfl0 : ⌊(1 / 4 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
        rw [hfl0, Int.cast_zero]
      have hcongr : Set.EqOn g₀ (fun _ ↦ 0) (Set.uIcc (i : ℝ) (j : ℝ)) := by
        rw [Set.uIcc_of_le (by exact_mod_cast hij.le)]; exact hg₀_zero
      rw [trapSum_eq_sum_sub_halves hij, Finset.sum_eq_zero hf0,
        hf0 i (Finset.mem_Icc.2 ⟨le_rfl, hij.le⟩), hf0 j (Finset.mem_Icc.2 ⟨hij.le, le_rfl⟩),
        intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]; norm_num
    · have hgi0 : g₀ (i : ℝ) = 3 / 4 := by linarith [h2 (i : ℝ) ⟨le_rfl, by linarith⟩]
      have hgi1_0 : g₀ (((i + 1 : ℤ) : ℝ)) = 1 / 4 := by
        push_cast; linarith [h2 ((i : ℝ) + 1) ⟨by linarith, le_rfl⟩]
      have hempty : Finset.Icc (i + 1) (i + 1 - 1) = ∅ := by
        ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      have hrefl := integral_add_reflect_eq_two_mul hg₀_int
      have hcast_j : (((i + 1 : ℤ) : ℝ)) = (i : ℝ) + 1 := by push_cast; ring
      have hconst : Set.EqOn (fun z ↦ g₀ z + g₀ ((i : ℝ) + (((i + 1 : ℤ) : ℝ)) - z))
          (fun _ ↦ (1 : ℝ)) (Set.uIcc (i : ℝ) (((i + 1 : ℤ) : ℝ))) := by
        rw [hcast_j, Set.uIcc_of_le (by linarith)]; intro z hz
        linarith [h2 z hz,
          h2 ((i : ℝ) + ((i : ℝ) + 1) - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩]
      rw [intervalIntegral.integral_congr hconst, intervalIntegral.integral_const,
        smul_eq_mul] at hrefl
      have hf1 : ⌊(3 / 4 : ℝ) + 1 / 4⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
      have hf2 : ⌊(1 / 4 : ℝ) + 1 / 4⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
      rw [trapSum, hempty, Finset.sum_empty, hgi0, hgi1_0, hf1, hf2]
      push_cast at hrefl ⊢; linarith
    · have hgi0 : g₀ (i : ℝ) = s + 3 / 4 := by linarith [h3 (i : ℝ) ⟨le_rfl, by linarith⟩]
      have hgi1_0 : g₀ (((i + 1 : ℤ) : ℝ)) = 3 / 4 := by
        push_cast; linarith [h3 ((i : ℝ) + 1) ⟨by linarith, by linarith⟩]
      have hgi2_0 : g₀ (((i + 2 : ℤ) : ℝ)) = -s + 3 / 4 := by
        push_cast; linarith [h3 ((i : ℝ) + 2) ⟨by linarith, le_rfl⟩]
      have hsing : Finset.Icc (i + 1) (i + 2 - 1) = {i + 1} := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      have hrefl := integral_add_reflect_eq_two_mul hg₀_int
      have hcast_j : (((i + 2 : ℤ) : ℝ)) = (i : ℝ) + 2 := by push_cast; ring
      have hconst : Set.EqOn (fun z ↦ g₀ z + g₀ ((i : ℝ) + (((i + 2 : ℤ) : ℝ)) - z))
          (fun _ ↦ (3 / 2 : ℝ)) (Set.uIcc (i : ℝ) (((i + 2 : ℤ) : ℝ))) := by
        rw [hcast_j, Set.uIcc_of_le (by linarith)]; intro z hz
        linarith [h3 z hz,
          h3 ((i : ℝ) + ((i : ℝ) + 2) - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩]
      rw [intervalIntegral.integral_congr hconst, intervalIntegral.integral_const,
        smul_eq_mul] at hrefl
      have hf1 : ⌊s + 3 / 4 + 1 / 4⌋ = 1 := by
        rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hf2 : ⌊(3 / 4 : ℝ) + 1 / 4⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
      have hf3 : ⌊-s + 3 / 4 + 1 / 4⌋ = 0 := by
        rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [trapSum, hsing, Finset.sum_singleton, hgi0, hgi1_0, hgi2_0, hf1, hf2, hf3]
      push_cast at hrefl ⊢; linarith

/-! ### Global Dirichlet convex lattice-counting bound and strict corollaries -/

private lemma dirichlet_nat_lhs_eq_int_lhs {b : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z) :
    ((⌊g 0 + 1 / 4⌋₊ + 2 * ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g (m : ℝ) + 1 / 4⌋₊ : ℕ) : ℝ) =
      ((⌊g 0 + 1 / 4⌋ + 2 * ∑ m ∈ Finset.Icc (1 : ℤ) ⌊b⌋, ⌊g (m : ℝ) + 1 / 4⌋ : ℤ) : ℝ) := by
  have hf0 := natFloor_cast_int_eq (by linarith [hg_nonneg 0 ⟨le_rfl, hb.le⟩] : 0 ≤ g 0 + 1 / 4)
  have hsum := sum_Icc_nat_floor_eq_int_floor (a := 1) hb.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    hg_nonneg
  have heq_int :
      ((⌊g 0 + 1 / 4⌋₊ + 2 * ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g (m : ℝ) + 1 / 4⌋₊ : ℕ) : ℤ) =
        ⌊g 0 + 1 / 4⌋ + 2 * ∑ m ∈ Finset.Icc (1 : ℤ) ⌊b⌋, ⌊g (m : ℝ) + 1 / 4⌋ := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hf0, hsum, Nat.cast_one]
  exact_mod_cast heq_int

private def gExt (b : ℝ) (g : ℝ → ℝ) (z : ℝ) : ℝ := if z ≤ b then g z else 0

private lemma gExt_properties {b : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z) (hg_anti : AntitoneOn g (Set.Icc 0 b))
    (hg_conv : ConvexOn ℝ (Set.Icc 0 b) g) (hgb : g b = 0)
    (hg_lip : ∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|) :
    (∀ z ∈ Set.Icc 0 b, gExt b g z = g z) ∧ (∀ z ≥ 0, 0 ≤ gExt b g z) ∧
      AntitoneOn (gExt b g) (Set.Ici 0) ∧
      (∀ z ∈ Set.Ici 0, ∀ w ∈ Set.Ici 0, |gExt b g z - gExt b g w| ≤ (1 / 2) * |z - w|) ∧
      ConvexOn ℝ (Set.Ici 0) (gExt b g) := by
  have heq : ∀ z ∈ Set.Icc 0 b, gExt b g z = g z := fun z hz ↦ by simp [gExt, hz.2]
  have hnn : ∀ z ≥ 0, 0 ≤ gExt b g z := fun z hz ↦ by
    dsimp [gExt]; split_ifs with hzb
    · exact hg_nonneg z ⟨hz, hzb⟩
    · exact le_rfl
  have hanti : AntitoneOn (gExt b g) (Set.Ici 0) := fun x hx y hy hxy ↦ by
    dsimp [gExt]; split_ifs with hyb hxb hxb2
    · exact hg_anti ⟨hx, hxb⟩ ⟨hy, hyb⟩ hxy
    · linarith
    · exact hg_nonneg x ⟨hx, hxb2⟩
    · exact le_rfl
  have hlip_ord : ∀ x ≥ 0, ∀ y ≥ 0, x ≤ y → gExt b g x - gExt b g y ≤ (1 / 2) * (y - x) := by
    intro x hx y hy hxy; dsimp [gExt]; split_ifs with hxb hyb
    · exact half_lip_sub_le hg_lip ⟨hx, hxb⟩ ⟨hy, hyb⟩ hxy
    · have h := half_lip_sub_le hg_lip ⟨hx, hxb⟩ ⟨hb.le, le_rfl⟩ hxb; rw [hgb] at h; linarith
    · linarith
    · linarith
  have hlip : ∀ z ∈ Set.Ici 0, ∀ w ∈ Set.Ici 0,
      |gExt b g z - gExt b g w| ≤ (1 / 2) * |z - w| := fun z hz w hw ↦ by
    rcases le_total z w with hzw | hwz
    · rw [abs_of_nonneg (sub_nonneg.2 (hanti hz hw hzw)), abs_of_nonpos (sub_nonpos.2 hzw)]
      linarith [hlip_ord z hz w hw hzw]
    · rw [abs_of_nonpos (sub_nonpos.2 (hanti hw hz hwz)), abs_of_nonneg (sub_nonneg.2 hwz)]
      linarith [hlip_ord w hw z hz hwz]
  have hconv_ord : ∀ x ∈ Set.Ici 0, ∀ y ∈ Set.Ici 0, x ≤ y →
      ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 →
        gExt b g (α * x + β * y) ≤ α * gExt b g x + β * gExt b g y := by
    intro x hx y hy hxy α β hα hβ hαβ
    have hcomb_ge : x ≤ α * x + β * y := by
      have := add_le_add_right (mul_le_mul_of_nonneg_left hxy hβ) (α * x)
      linarith [show α * x + β * x = x by linear_combination x * hαβ]
    have hcomb_le : α * x + β * y ≤ y := by
      have := add_le_add_left (mul_le_mul_of_nonneg_left hxy hα) (β * y)
      linarith [show α * y + β * y = y by linear_combination y * hαβ]
    by_cases hyb : y ≤ b
    · rw [heq x ⟨hx, hxy.trans hyb⟩, heq y ⟨hy, hyb⟩,
        heq _ ⟨hx.trans hcomb_ge, hcomb_le.trans hyb⟩]
      simpa only [smul_eq_mul] using hg_conv.2 ⟨hx, hxy.trans hyb⟩ ⟨hy, hyb⟩ hα hβ hαβ
    · push Not at hyb
      rw [show gExt b g y = 0 by simp [gExt, hyb.not_ge], mul_zero, add_zero]
      by_cases hxb : x ≤ b
      · rw [heq x ⟨hx, hxb⟩]
        by_cases hcb : α * x + β * y ≤ b
        · rw [heq _ ⟨hx.trans hcomb_ge, hcb⟩]
          rcases hxb.eq_or_lt with rfl | hx_lt_b
          · rw [← le_antisymm hcomb_ge hcb, hgb, mul_zero]
          · have hsec := convexOn_secant_mul_le hg_conv ⟨hx, hx_lt_b.le⟩ ⟨hb.le, le_rfl⟩
              hcomb_ge hcb hx_lt_b
            rw [hgb, mul_zero, add_zero] at hsec
            have hb_sub : b - (α * x + β * y) ≤ α * (b - x) := by
              nlinarith [mul_le_mul_of_nonneg_left hyb.le hβ]
            have hmul : (b - (α * x + β * y)) * g x ≤ (b - x) * (α * g x) := by
              linarith [mul_le_mul_of_nonneg_right hb_sub (hg_nonneg x ⟨hx, hx_lt_b.le⟩)]
            exact le_of_mul_le_mul_left (hsec.trans hmul) (sub_pos.2 hx_lt_b)
        · rw [show gExt b g (α * x + β * y) = 0 by simp [gExt, hcb]]
          exact mul_nonneg hα (hg_nonneg x ⟨hx, hxb⟩)
      · simp [gExt, hxb, show ¬ (α * x + β * y ≤ b) by linarith]
  refine ⟨heq, hnn, hanti, hlip, convex_Ici 0, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]; rcases le_total x y with hxy | hyx
  · exact hconv_ord x hx y hy hxy α β hα hβ hαβ
  · rw [show α * x + β * y = β * y + α * x by ring,
      show α * gExt b g x + β * gExt b g y = β * gExt b g y + α * gExt b g x by ring]
    exact hconv_ord y hy x hx hyx β α hβ hα (by linarith)

private lemma dirichlet_lhs_eq_two_mul_trapSum {b : ℝ} {g : ℝ → ℝ} (hb1 : 1 ≤ b)
    (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z) (hgb : g b = 0)
    (hg_lip : ∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|) :
    ((⌊g 0 + 1 / 4⌋₊ + 2 * ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g (m : ℝ) + 1 / 4⌋₊ : ℕ) : ℝ) =
      2 * trapSum (fun m : ℤ ↦ (⌊gExt b g (m : ℝ) + 1 / 4⌋ : ℝ)) 0 (⌊b⌋₊ : ℤ) := by
  have hb : 0 < b := by linarith
  set B : ℕ := ⌊b⌋₊
  have hB1 : 1 ≤ B := Nat.le_floor (by exact_mod_cast hb1)
  have hB_le : (B : ℝ) ≤ b := Nat.floor_le hb.le
  have hb_lt : b < (B : ℝ) + 1 := Nat.lt_floor_add_one b
  set f : ℤ → ℝ := fun m ↦ (⌊gExt b g (m : ℝ) + 1 / 4⌋ : ℝ)
  have hfB_zero : f (B : ℤ) = 0 := by
    have hlipB := half_lip_sub_le hg_lip ⟨Nat.cast_nonneg B, hB_le⟩ ⟨hb.le, le_rfl⟩ hB_le
    rw [hgb] at hlipB
    have hgB_nn : 0 ≤ g (B : ℝ) := hg_nonneg (B : ℝ) ⟨Nat.cast_nonneg B, hB_le⟩
    have hg₁B : gExt b g ((B : ℤ) : ℝ) = g (B : ℝ) := by
      rw [Int.cast_natCast]; simp [gExt, hB_le]
    have hfl : ⌊gExt b g ((B : ℤ) : ℝ) + 1 / 4⌋ = 0 := by
      rw [hg₁B, Int.floor_eq_iff]; norm_num; exact ⟨by linarith, by linarith⟩
    dsimp [f]; rw [hfl, Int.cast_zero]
  rw [show B = ⌊b⌋₊ from rfl, dirichlet_nat_lhs_eq_int_lhs hb hg_nonneg,
    ← natFloor_cast_int_eq hb.le]
  have hcongr_f : ∀ m ∈ Finset.Icc (0 : ℤ) (B : ℤ), (⌊g (m : ℝ) + 1 / 4⌋ : ℝ) = f m := by
    intro m hm; rw [Finset.mem_Icc] at hm
    have hm_le : (m : ℝ) ≤ b := (by exact_mod_cast hm.2 : (m : ℝ) ≤ (B : ℝ)).trans hB_le
    simp only [f, gExt, hm_le, ↓reduceIte]
  have hf0_eq : (⌊g 0 + 1 / 4⌋ : ℝ) = f 0 := by
    simpa using hcongr_f 0 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
  have hsum_eq : ∑ m ∈ Finset.Icc (1 : ℤ) (B : ℤ), (⌊g (m : ℝ) + 1 / 4⌋ : ℝ) =
      (∑ m ∈ Finset.Icc (1 : ℤ) ((B : ℤ) - 1), f m) + f (B : ℤ) := by
    have hcongr1 : ∑ m ∈ Finset.Icc (1 : ℤ) (B : ℤ), (⌊g (m : ℝ) + 1 / 4⌋ : ℝ) =
        ∑ m ∈ Finset.Icc (1 : ℤ) (B : ℤ), f m :=
      Finset.sum_congr rfl fun m hm ↦ hcongr_f m
        (Finset.mem_Icc.2 ⟨by linarith [(Finset.mem_Icc.1 hm).1], (Finset.mem_Icc.1 hm).2⟩)
    have hins : Finset.Icc (1 : ℤ) (B : ℤ) =
        Insert.insert (B : ℤ) (Finset.Icc 1 ((B : ℤ) - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (B : ℤ) ∉ Finset.Icc 1 ((B : ℤ) - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hcongr1, hins, Finset.sum_insert hnot, add_comm]
  push_cast; rw [hf0_eq, hsum_eq, trapSum, zero_add, hfB_zero]; ring

private lemma exists_dirichlet_block_partition {b : ℝ} {g : ℝ → ℝ} (hb1 : 1 ≤ b)
    (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z)
    (hg₁_eq : ∀ z ∈ Set.Icc 0 b, gExt b g z = g z)
    (hg₁_anti : AntitoneOn (gExt b g) (Set.Ici 0))
    (hg₁_lip : ∀ z ∈ Set.Ici 0, ∀ w ∈ Set.Ici 0, |gExt b g z - gExt b g w| ≤ (1 / 2) * |z - w|) :
    ∃ (K : ℕ) (a : ℕ → ℕ),
      0 < K ∧ a 0 = ⌊b⌋₊ ∧ a K = 0 ∧
      (∀ k < K, a (k + 1) < a k) ∧
      (∀ k < K, gExt b g ((a (k + 1) : ℝ) + 1) ≤ (k : ℝ) + 1 ∧
        (k : ℝ) ≤ gExt b g (a k : ℝ) ∧ gExt b g ((a k : ℝ) + 1) ≤ (k : ℝ)) ∧
      (a 1 = 0 ∨ 1 ≤ gExt b g (a 1 : ℝ)) := by
  classical
  have hb : 0 < b := by linarith
  set B : ℕ := ⌊b⌋₊
  have hB1 : 1 ≤ B := Nat.le_floor (by exact_mod_cast hb1)
  have hB_le : (B : ℝ) ≤ b := Nat.floor_le hb.le
  have hb_lt : b < (B : ℝ) + 1 := Nat.lt_floor_add_one b
  set g₁ := gExt b g
  set N : ℕ := ⌊g 0⌋₊
  set S : ℕ → Finset ℕ := fun k ↦ (Finset.Icc 0 B).filter (fun m : ℕ ↦ (k : ℝ) ≤ g (m : ℝ))
  set L : ℕ → ℕ := fun k ↦ (S k).sup id
  have hS_ne : ∀ k ≤ N, (S k).Nonempty := fun k hk ↦
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le B⟩, by
      simpa using (Nat.cast_le.2 hk).trans (Nat.floor_le (hg_nonneg 0 ⟨le_rfl, hb.le⟩))⟩⟩
  have hL_mem : ∀ k ≤ N, L k ≤ B ∧ (k : ℝ) ≤ g₁ (L k : ℝ) := fun k hk ↦ by
    have hm := Finset.mem_filter.1 (nat_sup_id_mem (hS_ne k hk))
    have hleB : L k ≤ B := (Finset.mem_Icc.1 hm.1).2
    exact ⟨hleB,
      by rw [hg₁_eq _ ⟨Nat.cast_nonneg _, (Nat.cast_le.2 hleB).trans hB_le⟩]; exact hm.2⟩
  have hL0 : L 0 = B := by
    apply le_antisymm (hL_mem 0 (Nat.zero_le N)).1
    refine Finset.le_sup (f := id)
      (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.zero_le B, le_rfl⟩, ?_⟩)
    rw [Nat.cast_zero]; exact hg_nonneg (B : ℝ) ⟨Nat.cast_nonneg B, hB_le⟩
  have hg₁_B1_zero : g₁ ((B : ℝ) + 1) = 0 := by
    simp [g₁, gExt, show ¬ ((B : ℝ) + 1 ≤ b) by linarith]
  have hstep_le_L : ∀ k m : ℕ, m < B → (k : ℝ) ≤ g₁ ((m : ℝ) + 1) → m + 1 ≤ L k :=
    fun k m hmB hge ↦ Finset.le_sup (f := id) <| Finset.mem_filter.2
      ⟨Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩, by
        have hle_b := (by exact_mod_cast (by omega : m + 1 ≤ B) : (m : ℝ) + 1 ≤ B).trans hB_le
        rwa [Nat.cast_add, Nat.cast_one,
          ← hg₁_eq _ ⟨by linarith [Nat.cast_nonneg (α := ℝ) m], hle_b⟩]⟩
  have hL_succ_val : ∀ k ≤ N, g₁ ((L k : ℝ) + 1) ≤ (k : ℝ) := fun k hk ↦ by
    by_cases hlt : L k < B
    · by_contra hgt; push Not at hgt; have := hstep_le_L k (L k) hlt hgt.le; omega
    · rw [le_antisymm (hL_mem k hk).1 (by omega), hg₁_B1_zero]; exact Nat.cast_nonneg k
  have hL_dec : ∀ k < N, L (k + 1) < L k := fun k hk ↦ by
    have hk1_mem := hL_mem (k + 1) hk
    have hlip_step := half_lip_sub_le (z := (L (k + 1) : ℝ)) (w := (L (k + 1) : ℝ) + 1) hg₁_lip
      (Nat.cast_nonneg _) (Set.mem_Ici.2 (by positivity)) (by linarith)
    have hg₁_next_gt : (k : ℝ) < g₁ ((L (k + 1) : ℝ) + 1) := by
      have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      linarith [hk1_mem.2]
    have hneB : L (k + 1) < B := hk1_mem.1.lt_of_ne fun hEq ↦ by
      rw [hEq, hg₁_B1_zero] at hg₁_next_gt; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hstep_le_L k (L (k + 1)) hneB hg₁_next_gt.le
  set K : ℕ := if L N = 0 then N else N + 1
  set a : ℕ → ℕ := fun k ↦ if k ≤ N then L k else 0
  have hK_pos : 0 < K := by
    dsimp only [K]; split_ifs with hLN0
    · rcases Nat.eq_zero_or_pos N with hN0 | hpos
      · rw [hN0, hL0] at hLN0; omega
      · exact hpos
    · exact Nat.succ_pos N
  have ha0 : a 0 = B := by simp [a, hL0]
  have haK : a K = 0 := by
    dsimp only [a, K]; split_ifs with hLN0 hle
    · exact hLN0
    · exact absurd le_rfl hle
    · omega
    · rfl
  have ha_dec : ∀ k < K, a (k + 1) < a k := fun k hk ↦ by
    rcases lt_or_ge k N with hkN | hkN
    · simp only [a, Nat.succ_le_of_lt hkN, hkN.le, ↓reduceIte]; exact hL_dec k hkN
    · have hk_eq : k = N := by dsimp only [K] at hk; split_ifs at hk <;> omega
      have hLN_ne : L N ≠ 0 := by intro h0; simp only [K, h0, ↓reduceIte] at hk; omega
      dsimp only [a]; rw [hk_eq]; split_ifs <;> omega
  have ha_props : ∀ k < K, g₁ ((a (k + 1) : ℝ) + 1) ≤ (k : ℝ) + 1 ∧
      (k : ℝ) ≤ g₁ (a k : ℝ) ∧ g₁ ((a k : ℝ) + 1) ≤ (k : ℝ) := fun k hk ↦ by
    have hk_le : k ≤ N := by dsimp only [K] at hk; split_ifs at hk <;> omega
    have hak : a k = L k := by dsimp only [a]; split_ifs; rfl
    refine ⟨?_, hak ▸ (hL_mem k hk_le).2, hak ▸ hL_succ_val k hk_le⟩
    rcases hk_le.lt_or_eq with hk_lt | hk_eq
    · have ha_succ : a (k + 1) = L (k + 1) := by dsimp only [a]; split_ifs <;> omega
      rw [ha_succ]; simpa only [Nat.cast_add, Nat.cast_one] using hL_succ_val (k + 1) hk_lt
    · have ha_succ : a (k + 1) = 0 := by dsimp only [a]; rw [hk_eq]; split_ifs <;> omega
      rw [ha_succ, hk_eq, Nat.cast_zero, zero_add]
      have h1_le0 : g₁ 1 ≤ g₁ 0 := hg₁_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
        (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by norm_num)
      rw [hg₁_eq 0 ⟨le_rfl, hb.le⟩] at h1_le0
      linarith [Nat.lt_floor_add_one (g 0)]
  have ha1_alt : a 1 = 0 ∨ 1 ≤ g₁ (a 1 : ℝ) := by
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · left; dsimp only [a]; split_ifs <;> omega
    · right
      have ha1_eq : a 1 = L 1 := by dsimp only [a]; split_ifs <;> omega
      rw [ha1_eq]; simpa using (hL_mem 1 hNpos).2
  exact ⟨K, a, hK_pos, ha0, haK, ha_dec, ha_props, ha1_alt⟩

private lemma dirichlet_global_ge_one_le_and_eq {b : ℝ} {g : ℝ → ℝ} (hb1 : 1 ≤ b)
    (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z) (hg_anti : AntitoneOn g (Set.Icc 0 b))
    (hg_conv : ConvexOn ℝ (Set.Icc 0 b) g) (hgb : g b = 0)
    (hg_lip : ∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|) :
    ((⌊g 0 + 1 / 4⌋₊ + 2 * ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g (m : ℝ) + 1 / 4⌋₊ : ℕ) : ℝ) ≤
        2 * ∫ z in (0 : ℝ)..b, g z ∧
      (((⌊g 0 + 1 / 4⌋₊ + 2 * ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g (m : ℝ) + 1 / 4⌋₊ : ℕ) : ℝ) =
        2 * ∫ z in (0 : ℝ)..b, g z → ∀ z ∈ Set.Icc 0 b, g z = 0) := by
  have hb : 0 < b := by linarith
  obtain ⟨hg₁_eq, hg₁_nn, hg₁_anti, hg₁_lip, hg₁_conv⟩ :=
    gExt_properties hb hg_nonneg hg_anti hg_conv hgb hg_lip
  set B : ℕ := ⌊b⌋₊
  have hB_le : (B : ℝ) ≤ b := Nat.floor_le hb.le
  have hb_lt : b < (B : ℝ) + 1 := Nat.lt_floor_add_one b
  set g₁ := gExt b g
  set f : ℤ → ℝ := fun m ↦ (⌊g₁ (m : ℝ) + 1 / 4⌋ : ℝ)
  have hlhs_eq_trap := dirichlet_lhs_eq_two_mul_trapSum hb1 hg_nonneg hgb hg_lip
  have hint_split : (∫ z in (0 : ℝ)..b, g z) =
      (∫ z in (0 : ℝ)..(B : ℝ), g₁ z) + ∫ z in (B : ℝ)..b, g z := by
    have hcongr : (∫ z in (0 : ℝ)..(B : ℝ), g₁ z) = ∫ z in (0 : ℝ)..(B : ℝ), g z := by
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le (Nat.cast_nonneg B)]
      exact fun z hz ↦ hg₁_eq z ⟨hz.1, hz.2.trans hB_le⟩
    rw [hcongr, intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_antitoneOn_Icc (Nat.cast_nonneg B)
        (hg_anti.mono (Set.Icc_subset_Icc le_rfl hB_le)))
      (intervalIntegrable_of_antitoneOn_Icc hB_le
        (hg_anti.mono (Set.Icc_subset_Icc (Nat.cast_nonneg B) le_rfl)))]
  have htail_nn : 0 ≤ ∫ z in (B : ℝ)..b, g z :=
    intervalIntegral.integral_nonneg hB_le fun z hz ↦
      hg_nonneg z ⟨(Nat.cast_nonneg B).trans hz.1, hz.2⟩
  obtain ⟨K, a, hK_pos, ha0, haK, ha_dec, ha_props, ha1_alt⟩ :=
    exists_dirichlet_block_partition hb1 hg_nonneg hg₁_eq hg₁_anti hg₁_lip
  have hg₁_B1_zero : g₁ ((B : ℝ) + 1) = 0 := by
    simp [g₁, gExt, show ¬ ((B : ℝ) + 1 ≤ b) by linarith]
  have hsub_props : ∀ i j : ℤ, 0 ≤ i →
      AntitoneOn g₁ (Set.Icc (i : ℝ) ((j : ℝ) + 1)) ∧
        ConvexOn ℝ (Set.Icc (i : ℝ) ((j : ℝ) + 1)) g₁ ∧
        (∀ z ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1), ∀ w ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1),
          |g₁ z - g₁ w| ≤ (1 / 2) * |z - w|) := fun i j hi0 ↦ by
    have hsub : Set.Icc (i : ℝ) ((j : ℝ) + 1) ⊆ Set.Ici 0 := fun z hz ↦
      (by exact_mod_cast hi0 : (0 : ℝ) ≤ (i : ℝ)).trans hz.1
    exact ⟨hg₁_anti.mono hsub, hg₁_conv.subset hsub (convex_Icc _ _),
      fun z hz w hw ↦ hg₁_lip z (hsub hz) w (hsub hw)⟩
  have hblock_le : ∀ k ∈ Finset.range K,
      trapSum f (a (k + 1) : ℤ) (a k : ℤ) ≤ ∫ z in (a (k + 1) : ℝ)..(a k : ℝ), g₁ z := by
    intro k hk; rw [Finset.mem_range] at hk
    obtain ⟨hak1, hck1, hlk1⟩ := hsub_props (a (k + 1) : ℤ) (a k : ℤ) (Nat.cast_nonneg _)
    obtain ⟨hp1, hp2, hp3⟩ := ha_props k hk
    have h := dirichlet_interval_floor_sum_le (i := (a (k + 1) : ℤ)) (j := (a k : ℤ))
      (n := (k : ℤ)) (by exact_mod_cast ha_dec k hk) hak1 hck1 hlk1
      (by simpa using hp1) (by simpa using hp2) (by simpa using hp3)
    simpa only [trapSum, f, Int.cast_natCast] using h
  have htrap_tel := sum_trapSum_decreasing (f := f) (a := fun k ↦ (a k : ℤ)) hK_pos
    (fun k hk ↦ by exact_mod_cast ha_dec k hk)
  have hint_tel := sum_integral_decreasing (g := g₁) (a := fun k ↦ (a k : ℝ))
    (fun k hk ↦ by exact_mod_cast (ha_dec k hk).le)
    (fun x hx y hy hxy ↦ hg₁_anti ((Nat.cast_nonneg _).trans hx.1)
      ((Nat.cast_nonneg _).trans hy.1) hxy)
  have htrap0B_le : trapSum f 0 (B : ℤ) ≤ ∫ z in (0 : ℝ)..(B : ℝ), g₁ z := by
    have hsum := Finset.sum_le_sum hblock_le
    rwa [htrap_tel, hint_tel, ha0, haK, Nat.cast_zero, Nat.cast_zero] at hsum
  refine ⟨by rw [hlhs_eq_trap, hint_split]; linarith, fun heq_tot ↦ ?_⟩
  have htail_zero_int : (∫ z in (B : ℝ)..b, g z) = 0 := by
    rw [hlhs_eq_trap, hint_split] at heq_tot; linarith
  have htail_zero : ∀ z ∈ Set.Icc (B : ℝ) b, g z = 0 := by
    rcases hB_le.eq_or_lt with hBeq | hBlt
    · intro z hz; rw [le_antisymm hz.2 (hBeq ▸ hz.1), hgb]
    · exact eq_zero_on_Icc_of_integral_le_zero hBlt
        ((continuousOn_of_half_lipschitz hg_lip).mono
          (Set.Icc_subset_Icc (Nat.cast_nonneg B) le_rfl))
        (fun z hz ↦ hg_nonneg z ⟨(Nat.cast_nonneg B).trans hz.1, hz.2⟩) htail_zero_int.le
  have hg₁B_eq0 : g₁ (B : ℝ) = 0 := by
    rw [hg₁_eq (B : ℝ) ⟨Nat.cast_nonneg B, hB_le⟩]; exact htail_zero (B : ℝ) ⟨le_rfl, hB_le⟩
  have hk0_eq : trapSum f (a 1 : ℤ) (B : ℤ) = ∫ z in (a 1 : ℝ)..(B : ℝ), g₁ z := by
    have hsum_eq : ∑ k ∈ Finset.range K, trapSum f (a (k + 1) : ℤ) (a k : ℤ) =
        ∑ k ∈ Finset.range K, ∫ z in (a (k + 1) : ℝ)..(a k : ℝ), g₁ z := by
      rw [htrap_tel, hint_tel, ha0, haK, Nat.cast_zero, Nat.cast_zero]
      rw [hlhs_eq_trap, hint_split] at heq_tot; linarith
    simpa [ha0] using
      (Finset.sum_eq_sum_iff_of_le hblock_le).1 hsum_eq 0 (Finset.mem_range.2 hK_pos)
  have ha1_lt_B : a 1 < B := by simpa [ha0] using ha_dec 0 hK_pos
  obtain ⟨ha0', hc0', hl0'⟩ := hsub_props (a 1 : ℤ) (B : ℤ) (Nat.cast_nonneg _)
  obtain ⟨hp1_0, _, _⟩ := ha_props 0 hK_pos
  have hcases := (dirichlet_interval_floor_sum_eq_iff (i := (a 1 : ℤ)) (j := (B : ℤ)) (n := 0)
    (by exact_mod_cast ha1_lt_B) ha0' hc0' hl0' (by simpa using hp1_0)
    (by rw [Int.cast_zero, Int.cast_natCast]; exact hg₁_nn (B : ℝ) (Nat.cast_nonneg B))
    (by rw [Int.cast_natCast, Int.cast_zero, hg₁_B1_zero])).1
    (by simpa only [trapSum, f, Int.cast_natCast] using hk0_eq)
  rcases hcases with h1 | ⟨hB_eq, h2⟩ | ⟨hB_eq, s, hs, h3⟩
  · rcases ha1_alt with ha1_zero | hg₁_a1_ge1
    · intro z hz; by_cases hzb : z ≤ (B : ℝ)
      · rw [← hg₁_eq z hz]; simpa [ha1_zero] using h1 z ⟨by simpa [ha1_zero] using hz.1,
          by simpa using hzb⟩
      · exact htail_zero z ⟨by linarith, hz.2⟩
    · exfalso
      have hg₁_a1_zero : g₁ (a 1 : ℝ) = 0 := by
        simpa using h1 (a 1 : ℝ) ⟨le_rfl, Nat.cast_le.2 ha1_lt_B.le⟩
      linarith
  · exfalso; push_cast at h2
    have hB_nat : B = a 1 + 1 := by omega
    have hval := h2 ((a 1 : ℝ) + 1) ⟨by linarith, le_rfl⟩
    rw [hB_nat, Nat.cast_add, Nat.cast_one] at hg₁B_eq0; linarith
  · exfalso; push_cast at h3
    have hB_nat : B = a 1 + 2 := by omega
    have hval := h3 ((a 1 : ℝ) + 2) ⟨by linarith, le_rfl⟩
    rw [hB_nat, Nat.cast_add, Nat.cast_ofNat] at hg₁B_eq0; linarith [hs.2]

private lemma dirichlet_global_lt_one_le_and_eq {b : ℝ} {g : ℝ → ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z) (hgb : g b = 0)
    (hg_lip : ∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|) :
    ((⌊g 0 + 1 / 4⌋₊ + 2 * ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g (m : ℝ) + 1 / 4⌋₊ : ℕ) : ℝ) ≤
        2 * ∫ z in (0 : ℝ)..b, g z ∧
      (((⌊g 0 + 1 / 4⌋₊ + 2 * ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g (m : ℝ) + 1 / 4⌋₊ : ℕ) : ℝ) =
        2 * ∫ z in (0 : ℝ)..b, g z → ∀ z ∈ Set.Icc 0 b, g z = 0) := by
  have hfl_b : ⌊b⌋₊ = 0 := Nat.floor_eq_zero.2 hb1
  have hlip0 := half_lip_sub_le hg_lip ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb.le
  rw [hgb] at hlip0
  have hfl_g0 : ⌊g 0 + 1 / 4⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
  have hlhs0 :
      ((⌊g 0 + 1 / 4⌋₊ + 2 * ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g (m : ℝ) + 1 / 4⌋₊ : ℕ) : ℝ) = 0 := by
    rw [hfl_b, hfl_g0]; simp
  rw [hlhs0]
  have hint_nn : 0 ≤ ∫ z in (0 : ℝ)..b, g z := intervalIntegral.integral_nonneg hb.le hg_nonneg
  exact ⟨by linarith, fun heq ↦ eq_zero_on_Icc_of_integral_le_zero hb
    (continuousOn_of_half_lipschitz hg_lip) hg_nonneg (by linarith)⟩

/-- For `0 < b` and a non-negative, decreasing, convex, `1/2`-Lipschitz function `g` on `[0, b]`
with `g b = 0`, the weighted floor sum
`⌊g 0 + 1 / 4⌋₊ + 2 * ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g m + 1 / 4⌋₊` is at most
`2 * ∫ z in 0..b, g z`. -/
theorem dirichlet_convex_lattice_sum_le {b : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z) (hg_anti : AntitoneOn g (Set.Icc 0 b))
    (hg_conv : ConvexOn ℝ (Set.Icc 0 b) g) (hgb : g b = 0)
    (hg_lip : ∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|) :
    ((⌊g 0 + 1 / 4⌋₊ + 2 * ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g (m : ℝ) + 1 / 4⌋₊ : ℕ) : ℝ) ≤
      2 * ∫ z in (0 : ℝ)..b, g z := by
  rcases lt_or_ge b 1 with hb1 | hb1
  · exact (dirichlet_global_lt_one_le_and_eq hb hb1 hg_nonneg hgb hg_lip).1
  · exact (dirichlet_global_ge_one_le_and_eq hb1 hg_nonneg hg_anti hg_conv hgb hg_lip).1

/-- `Int.floor` formulation of `dirichlet_convex_lattice_sum_le`. -/
theorem dirichlet_convex_lattice_int_floor_sum_le {b : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z) (hg_anti : AntitoneOn g (Set.Icc 0 b))
    (hg_conv : ConvexOn ℝ (Set.Icc 0 b) g) (hgb : g b = 0)
    (hg_lip : ∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|) :
    ((⌊g 0 + 1 / 4⌋ + 2 * ∑ m ∈ Finset.Icc (1 : ℤ) ⌊b⌋, ⌊g (m : ℝ) + 1 / 4⌋ : ℤ) : ℝ) ≤
      2 * ∫ z in (0 : ℝ)..b, g z := by
  rw [← dirichlet_nat_lhs_eq_int_lhs hb hg_nonneg]
  exact dirichlet_convex_lattice_sum_le hb hg_nonneg hg_anti hg_conv hgb hg_lip

/-- Under the hypotheses of `dirichlet_convex_lattice_sum_le`, equality holds if and only if `g`
vanishes identically on `[0, b]`. -/
theorem dirichlet_convex_lattice_sum_eq_iff {b : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z) (hg_anti : AntitoneOn g (Set.Icc 0 b))
    (hg_conv : ConvexOn ℝ (Set.Icc 0 b) g) (hgb : g b = 0)
    (hg_lip : ∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|) :
    ((⌊g 0 + 1 / 4⌋₊ + 2 * ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g (m : ℝ) + 1 / 4⌋₊ : ℕ) : ℝ) =
        2 * ∫ z in (0 : ℝ)..b, g z ↔
      ∀ z ∈ Set.Icc 0 b, g z = 0 := by
  constructor
  · rcases lt_or_ge b 1 with hb1 | hb1
    · exact (dirichlet_global_lt_one_le_and_eq hb hb1 hg_nonneg hgb hg_lip).2
    · exact (dirichlet_global_ge_one_le_and_eq hb1 hg_nonneg hg_anti hg_conv hgb hg_lip).2
  · intro hzero
    have hf0 : ⌊g 0 + 1 / 4⌋₊ = 0 := by
      rw [hzero 0 ⟨le_rfl, hb.le⟩, zero_add]; exact Nat.floor_eq_zero.2 (by norm_num)
    have hsum0 : ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g (m : ℝ) + 1 / 4⌋₊ = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [hzero (m : ℝ) ⟨Nat.cast_nonneg m,
          (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans (Nat.floor_le hb.le)⟩, zero_add]
        exact Nat.floor_eq_zero.2 (by norm_num)
    have hcongr : Set.EqOn g (fun _ ↦ 0) (Set.uIcc 0 b) := by
      rw [Set.uIcc_of_le hb.le]; exact hzero
    rw [hf0, hsum0, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    norm_num

/-- `Int.floor` formulation of `dirichlet_convex_lattice_sum_eq_iff`. -/
theorem dirichlet_convex_lattice_int_floor_sum_eq_iff {b : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z) (hg_anti : AntitoneOn g (Set.Icc 0 b))
    (hg_conv : ConvexOn ℝ (Set.Icc 0 b) g) (hgb : g b = 0)
    (hg_lip : ∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|) :
    ((⌊g 0 + 1 / 4⌋ + 2 * ∑ m ∈ Finset.Icc (1 : ℤ) ⌊b⌋, ⌊g (m : ℝ) + 1 / 4⌋ : ℤ) : ℝ) =
        2 * ∫ z in (0 : ℝ)..b, g z ↔
      ∀ z ∈ Set.Icc 0 b, g z = 0 := by
  rw [← dirichlet_nat_lhs_eq_int_lhs hb hg_nonneg]
  exact dirichlet_convex_lattice_sum_eq_iff hb hg_nonneg hg_anti hg_conv hgb hg_lip

/-- When `0 < g 0`, the global Dirichlet convex lattice-counting bound holds with strict
inequality. -/
theorem dirichlet_convex_lattice_sum_lt {b : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z) (hg_anti : AntitoneOn g (Set.Icc 0 b))
    (hg_conv : ConvexOn ℝ (Set.Icc 0 b) g) (hg0 : 0 < g 0) (hgb : g b = 0)
    (hg_lip : ∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|) :
    ((⌊g 0 + 1 / 4⌋₊ + 2 * ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g (m : ℝ) + 1 / 4⌋₊ : ℕ) : ℝ) <
      2 * ∫ z in (0 : ℝ)..b, g z := by
  refine lt_of_le_of_ne
    (dirichlet_convex_lattice_sum_le hb hg_nonneg hg_anti hg_conv hgb hg_lip) fun heq ↦ ?_
  have hzero := (dirichlet_convex_lattice_sum_eq_iff hb hg_nonneg hg_anti hg_conv hgb hg_lip).1 heq
  linarith [hzero 0 ⟨le_rfl, hb.le⟩]

/-- `Int.floor` formulation of `dirichlet_convex_lattice_sum_lt`. -/
theorem dirichlet_convex_lattice_int_floor_sum_lt {b : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z) (hg_anti : AntitoneOn g (Set.Icc 0 b))
    (hg_conv : ConvexOn ℝ (Set.Icc 0 b) g) (hg0 : 0 < g 0) (hgb : g b = 0)
    (hg_lip : ∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|) :
    ((⌊g 0 + 1 / 4⌋ + 2 * ∑ m ∈ Finset.Icc (1 : ℤ) ⌊b⌋, ⌊g (m : ℝ) + 1 / 4⌋ : ℤ) : ℝ) <
      2 * ∫ z in (0 : ℝ)..b, g z := by
  rw [← dirichlet_nat_lhs_eq_int_lhs hb hg_nonneg]
  exact dirichlet_convex_lattice_sum_lt hb hg_nonneg hg_anti hg_conv hg0 hgb hg_lip

/-- Sector-ready half-form of `dirichlet_convex_lattice_sum_lt`: when `0 < g 0`, the interior
lattice sum `∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g m + 1 / 4⌋₊` is strictly smaller than
`∫ z in 0..b, g z`. -/
theorem dirichlet_convex_lattice_half_sum_lt {b : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z) (hg_anti : AntitoneOn g (Set.Icc 0 b))
    (hg_conv : ConvexOn ℝ (Set.Icc 0 b) g) (hg0 : 0 < g 0) (hgb : g b = 0)
    (hg_lip : ∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|) :
    (∑ m ∈ Finset.Icc 1 ⌊b⌋₊, (⌊g (m : ℝ) + 1 / 4⌋₊ : ℝ)) < ∫ z in (0 : ℝ)..b, g z := by
  have hlt := dirichlet_convex_lattice_sum_lt hb hg_nonneg hg_anti hg_conv hg0 hgb hg_lip
  have hnn : (0 : ℝ) ≤ (⌊g 0 + 1 / 4⌋₊ : ℝ) := Nat.cast_nonneg _
  push_cast at hlt; linarith

/-! ### Inverse-floor characterization of level-crossing indices -/

private lemma strictAntiOn_invFunOn {b : ℝ} {g : ℝ → ℝ} (hb : 0 ≤ b)
    (hg_cont : ContinuousOn g (Set.Icc 0 b)) (hgb : g b = 0) :
    ∀ y ∈ Set.Icc 0 (g 0),
      Function.invFunOn g (Set.Icc 0 b) y ∈ Set.Icc 0 b ∧
        g (Function.invFunOn g (Set.Icc 0 b) y) = y := by
  intro y hy
  have hsurj : Set.Icc (g b) (g 0) ⊆ g '' Set.Icc 0 b := intermediate_value_Icc' hb hg_cont
  rw [hgb] at hsurj
  obtain ⟨x, hx, hgx⟩ := hsurj hy
  exact ⟨Function.invFunOn_mem ⟨x, hx, hgx⟩, Function.invFunOn_eq ⟨x, hx, hgx⟩⟩

private lemma level_finset_eq_Icc_floor_inv_aux {b y : ℝ} {g gInv : ℝ → ℝ} (hb : 0 ≤ b)
    (hg_anti : StrictAntiOn g (Set.Icc 0 b)) (hy : y ∈ Set.Icc 0 (g 0))
    (hgInv : ∀ w ∈ Set.Icc 0 (g 0), gInv w ∈ Set.Icc 0 b ∧ g (gInv w) = w) :
    (Finset.Icc 0 ⌊b⌋₊).filter (fun m : ℕ ↦ y ≤ g (m : ℝ)) = Finset.Icc 0 ⌊gInv y⌋₊ := by
  obtain ⟨hx_mem, hgx⟩ := hgInv y hy
  have hfl_le : ⌊gInv y⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hx_mem.2
  ext m; simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and]
  constructor
  · rintro ⟨hm_le, hgm⟩
    have hm_mem : (m : ℝ) ∈ Set.Icc 0 b :=
      ⟨Nat.cast_nonneg m, (Nat.cast_le.2 hm_le).trans (Nat.floor_le hb)⟩
    rw [← hgx] at hgm
    exact Nat.le_floor ((hg_anti.le_iff_ge hx_mem hm_mem).1 hgm)
  · intro hm_le
    refine ⟨hm_le.trans hfl_le, ?_⟩
    have hm_le_x : (m : ℝ) ≤ gInv y := (Nat.cast_le.2 hm_le).trans (Nat.floor_le hx_mem.1)
    rw [← hgx]
    exact (hg_anti.le_iff_ge hx_mem ⟨Nat.cast_nonneg m, hm_le_x.trans hx_mem.2⟩).2 hm_le_x

/-- If `g` is strictly decreasing on `[0, b]` with `0 < b`, `g b = 0`, and right-inverse `gInv`
on `[0, g 0]`, then for every integer level `k ≤ ⌊g 0⌋₊` the superlevel index set
`{m ∈ Finset.Icc 0 ⌊b⌋₊ | k ≤ g m}` coincides with `Finset.Icc 0 ⌊gInv k⌋₊`. -/
theorem dirichlet_level_finset_eq_Icc_floor_inv {b : ℝ} {g gInv : ℝ → ℝ} {k : ℕ} (hb : 0 < b)
    (hg_anti : StrictAntiOn g (Set.Icc 0 b)) (hgb : g b = 0)
    (hgInv : ∀ y ∈ Set.Icc 0 (g 0), gInv y ∈ Set.Icc 0 b ∧ g (gInv y) = y)
    (hk : k ≤ ⌊g 0⌋₊) :
    (Finset.Icc 0 ⌊b⌋₊).filter (fun m : ℕ ↦ (k : ℝ) ≤ g (m : ℝ)) =
      Finset.Icc 0 ⌊gInv (k : ℝ)⌋₊ := by
  have hg0_pos : 0 < g 0 := by linarith [hg_anti ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb]
  exact level_finset_eq_Icc_floor_inv_aux hb.le hg_anti
    ⟨Nat.cast_nonneg k, (Nat.cast_le.2 hk).trans (Nat.floor_le hg0_pos.le)⟩ hgInv

/-- Under the hypotheses of `dirichlet_level_finset_eq_Icc_floor_inv`, the finite level set
`{m ∈ Finset.Icc 0 ⌊b⌋₊ | k ≤ g m}` is nonempty and has maximum `⌊gInv k⌋₊`. -/
theorem dirichlet_level_max_eq_floor_inv {b : ℝ} {g gInv : ℝ → ℝ} {k : ℕ} (hb : 0 < b)
    (hg_anti : StrictAntiOn g (Set.Icc 0 b)) (hgb : g b = 0)
    (hgInv : ∀ y ∈ Set.Icc 0 (g 0), gInv y ∈ Set.Icc 0 b ∧ g (gInv y) = y)
    (hk : k ≤ ⌊g 0⌋₊) :
    ∃ hne : ((Finset.Icc 0 ⌊b⌋₊).filter (fun m : ℕ ↦ (k : ℝ) ≤ g (m : ℝ))).Nonempty,
      ((Finset.Icc 0 ⌊b⌋₊).filter (fun m : ℕ ↦ (k : ℝ) ≤ g (m : ℝ))).max' hne =
        ⌊gInv (k : ℝ)⌋₊ := by
  have hmax : ∀ (s : Finset ℕ) (n : ℕ), s = Finset.Icc 0 n →
      ∃ hne : s.Nonempty, s.max' hne = n := by
    rintro _ n rfl
    exact ⟨Finset.nonempty_Icc.2 (Nat.zero_le n), le_antisymm
      (Finset.max'_le _ _ _ fun m hm ↦ (Finset.mem_Icc.1 hm).2)
      (Finset.le_max' _ _ (Finset.mem_Icc.2 ⟨Nat.zero_le n, le_rfl⟩))⟩
  exact hmax _ _ (dirichlet_level_finset_eq_Icc_floor_inv hb hg_anti hgb hgInv hk)

/-- Continuous inverse-free version of `dirichlet_level_max_eq_floor_inv` using
`Function.invFunOn g (Set.Icc 0 b)`. -/
theorem dirichlet_level_max_eq_floor_invFunOn {b : ℝ} {g : ℝ → ℝ} {k : ℕ} (hb : 0 < b)
    (hg_anti : StrictAntiOn g (Set.Icc 0 b)) (hg_cont : ContinuousOn g (Set.Icc 0 b))
    (hgb : g b = 0) (hk : k ≤ ⌊g 0⌋₊) :
    ∃ hne : ((Finset.Icc 0 ⌊b⌋₊).filter (fun m : ℕ ↦ (k : ℝ) ≤ g (m : ℝ))).Nonempty,
      ((Finset.Icc 0 ⌊b⌋₊).filter (fun m : ℕ ↦ (k : ℝ) ≤ g (m : ℝ))).max' hne =
        ⌊Function.invFunOn g (Set.Icc 0 b) (k : ℝ)⌋₊ :=
  dirichlet_level_max_eq_floor_inv hb hg_anti hgb (strictAntiOn_invFunOn hb.le hg_cont hgb) hk

/-! ### Concrete non-vacuity witnesses -/

/-- Active concrete witness (`b = 2`, `g z = (2 - z) / 4`) satisfying all hypotheses of
`dirichlet_convex_lattice_sum_lt` and exhibiting the strict lattice-counting inequality. -/
theorem exists_dirichlet_convex_lattice_strict_witness :
    ∃ (b : ℝ) (g : ℝ → ℝ), 0 < b ∧ (∀ z ∈ Set.Icc 0 b, 0 ≤ g z) ∧
      AntitoneOn g (Set.Icc 0 b) ∧ ConvexOn ℝ (Set.Icc 0 b) g ∧ 0 < g 0 ∧ g b = 0 ∧
      (∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|) ∧
      ((⌊g 0 + 1 / 4⌋₊ + 2 * ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g (m : ℝ) + 1 / 4⌋₊ : ℕ) : ℝ) <
        2 * ∫ z in (0 : ℝ)..b, g z := by
  set g : ℝ → ℝ := fun z ↦ (2 - z) / 4
  have hb : (0 : ℝ) < 2 := by norm_num
  have hnn : ∀ z ∈ Set.Icc (0 : ℝ) 2, 0 ≤ g z := fun z hz ↦ by dsimp [g]; linarith [hz.2]
  have hanti : AntitoneOn g (Set.Icc 0 2) := fun x _ y _ hxy ↦ by dsimp [g]; linarith
  have hconv : ConvexOn ℝ (Set.Icc 0 2) g := by
    refine ⟨convex_Icc 0 2, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [g, smul_eq_mul]; linarith [show (a + b) * 2 = 2 by rw [hab, one_mul]]
  have hg0 : 0 < g 0 := by norm_num [g]
  have hgb : g 2 = 0 := by norm_num [g]
  have hlip : ∀ z ∈ Set.Icc (0 : ℝ) 2, ∀ w ∈ Set.Icc (0 : ℝ) 2,
      |g z - g w| ≤ (1 / 2) * |z - w| := fun z _ w _ ↦ by
    rw [show g z - g w = -(1 / 4) * (z - w) by dsimp [g]; ring, abs_mul]
    norm_num; linarith [abs_nonneg (z - w)]
  exact ⟨2, g, hb, hnn, hanti, hconv, hg0, hgb, hlip,
    dirichlet_convex_lattice_sum_lt hb hnn hanti hconv hg0 hgb hlip⟩

/-- Concrete equality witness (`b = 1`, `g = 0`) satisfying all hypotheses of
`dirichlet_convex_lattice_sum_eq_iff` and attaining equality in the global Dirichlet bound. -/
theorem exists_dirichlet_convex_lattice_eq_witness :
    ∃ (b : ℝ) (g : ℝ → ℝ), 0 < b ∧ (∀ z ∈ Set.Icc 0 b, 0 ≤ g z) ∧
      AntitoneOn g (Set.Icc 0 b) ∧ ConvexOn ℝ (Set.Icc 0 b) g ∧ g b = 0 ∧
      (∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|) ∧
      ((⌊g 0 + 1 / 4⌋₊ + 2 * ∑ m ∈ Finset.Icc 1 ⌊b⌋₊, ⌊g (m : ℝ) + 1 / 4⌋₊ : ℕ) : ℝ) =
        2 * ∫ z in (0 : ℝ)..b, g z := by
  have hlip : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      |(0 : ℝ) - 0| ≤ (1 / 2) * |z - w| := fun _ _ _ _ ↦ by rw [sub_self, abs_zero]; positivity
  exact ⟨1, fun _ ↦ 0, zero_lt_one, fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl,
    convexOn_const 0 (convex_Icc 0 1), rfl, hlip,
    (dirichlet_convex_lattice_sum_eq_iff zero_lt_one (fun _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl)
      (convexOn_const 0 (convex_Icc 0 1)) rfl hlip).2 fun _ _ ↦ rfl⟩

end Papers.arxiv_2203_07696
