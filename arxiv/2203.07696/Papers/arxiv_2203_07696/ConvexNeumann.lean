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
# Convex Lattice-Point Counting Inequalities: Neumann Case (`arXiv:2203.07696v4`, §6)

Self-contained formalization of the one-dimensional Neumann convex lattice-counting inequalities
and tail-cutoff index properties used to prove Pólya's conjecture for the disk in Section 6 of
N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, *Pólya's conjecture for Euclidean balls*
(`arXiv:2203.07696v4`).

## Main declarations

- `Papers.arxiv_2203_07696.neumannTailIndex`,
  `Papers.arxiv_2203_07696.neumannTailIndex_def`,
  `Papers.arxiv_2203_07696.neumannTailIndex_ne_zero`,
  `Papers.arxiv_2203_07696.one_le_neumannTailIndex`,
  `Papers.arxiv_2203_07696.neumannTailIndex_zero_right`,
  `Papers.arxiv_2203_07696.neumannTailIndex_eq_floor_inv_add_one`,
  `Papers.arxiv_2203_07696.neumannTailIndex_eq_floor_invFunOn_add_one`: Neumann tail cutoff index
  `M_0`,
  simplification API, and inverse-floor characterizations.
- `Papers.arxiv_2203_07696.neumann_interval_floor_sum_ge`,
  `Papers.arxiv_2203_07696.neumann_convex_lattice_sum_ge`,
  `Papers.arxiv_2203_07696.neumann_convex_lattice_int_floor_sum_ge`: Neumann interval lower bound
  and global
  lattice-counting lower bounds.
- `Papers.arxiv_2203_07696.exists_neumann_convex_lattice_witness`,
  `Papers.arxiv_2203_07696.exists_neumann_tail_index_gt_witness`: concrete satisfiability and
  non-tautology
  witnesses for the tail-index condition `M_0 ≤ b`.

## Source correspondence

- `\label{thm:countNdisk}` (`\eqref{eq:60}`):
  `Papers.arxiv_2203_07696.neumannTailIndex`,
  `Papers.arxiv_2203_07696.neumann_convex_lattice_sum_ge`,
  `Papers.arxiv_2203_07696.neumann_convex_lattice_int_floor_sum_ge`
- `\label{rem:M0}` (`\eqref{eq:M0inv}`):
  `Papers.arxiv_2203_07696.neumannTailIndex_eq_floor_inv_add_one`,
  `Papers.arxiv_2203_07696.neumannTailIndex_eq_floor_invFunOn_add_one`
- `\label{lem:62}` (`\eqref{eq:61}`): `Papers.arxiv_2203_07696.neumann_interval_floor_sum_ge`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_07696

/-! ### Internal analytical and combinatorial helpers -/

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

private lemma convexOn_add_reflect_le {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg : ConvexOn ℝ (Set.Icc a b) g) {z : ℝ} (hz : z ∈ Set.Icc a b) :
    g z + g (a + b - z) ≤ g a + g b := by
  rcases hab.eq_or_lt with rfl | hlt
  · obtain rfl : z = a := le_antisymm hz.2 hz.1
    ring_nf; exact le_rfl
  · have h1 := convexOn_secant_mul_le hg ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hz.1 hz.2 hlt
    have h2 := convexOn_secant_mul_le (y := a + b - z) hg ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
      (by linarith [hz.2]) (by linarith [hz.1]) hlt
    exact le_of_mul_le_mul_left (by linarith : (b - a) * (g z + g (a + b - z)) ≤
      (b - a) * (g a + g b)) (sub_pos.2 hlt)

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

private lemma integral_le_trapezoid_of_convexOn {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg_conv : ConvexOn ℝ (Set.Icc a b) g)
    (hg_int : IntervalIntegrable g MeasureTheory.volume a b) :
    ∫ z in a..b, g z ≤ (b - a) / 2 * (g a + g b) := by
  have hrefl_int : IntervalIntegrable (fun z ↦ g (a + b - z)) MeasureTheory.volume a b := by
    simpa only [add_sub_cancel_left, add_sub_cancel_right] using
      (hg_int.comp_sub_left (a + b)).symm
  have hmono : (∫ z in a..b, (g z + g (a + b - z))) ≤ ∫ z in a..b, (g a + g b) :=
    intervalIntegral.integral_mono_on hab (hg_int.add hrefl_int) intervalIntegrable_const
      fun z hz ↦ convexOn_add_reflect_le hab hg_conv hz
  rw [integral_add_reflect_eq_two_mul hg_int, intervalIntegral.integral_const,
    smul_eq_mul] at hmono
  linarith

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

/-! ### Neumann tail cutoff index, interval bound, and global lattice-counting bound -/

/-- Tail cutoff index `1 + max {m ∈ {0, ..., ⌊b⌋₊} : 1 / 4 ≤ g m}` separating the main integer
level-crossing intervals from the boundary tail in the Neumann lattice-point bound. -/
def neumannTailIndex (b : ℝ) (g : ℝ → ℝ) : ℕ :=
  1 + ((Finset.Icc 0 ⌊b⌋₊).filter (fun m : ℕ ↦ (1 / 4 : ℝ) ≤ g (m : ℝ))).sup id

/-- Definitional unfolding of `neumannTailIndex`. -/
theorem neumannTailIndex_def (b : ℝ) (g : ℝ → ℝ) :
    neumannTailIndex b g =
      1 + ((Finset.Icc 0 ⌊b⌋₊).filter (fun m : ℕ ↦ (1 / 4 : ℝ) ≤ g (m : ℝ))).sup id :=
  rfl

/-- `neumannTailIndex b g` is never zero. -/
@[simp]
theorem neumannTailIndex_ne_zero (b : ℝ) (g : ℝ → ℝ) : neumannTailIndex b g ≠ 0 := by
  simp [neumannTailIndex]

/-- `neumannTailIndex b g` is always at least `1`. -/
theorem one_le_neumannTailIndex (b : ℝ) (g : ℝ → ℝ) : 1 ≤ neumannTailIndex b g :=
  Nat.le_add_right 1 _

/-- For the identically zero function, `neumannTailIndex b (fun _ ↦ 0) = 1`. -/
@[simp, grind =]
theorem neumannTailIndex_zero_right (b : ℝ) : neumannTailIndex b (fun _ ↦ 0) = 1 := by
  have hempty : (Finset.Icc 0 ⌊b⌋₊).filter (fun _ : ℕ ↦ (1 / 4 : ℝ) ≤ 0) = ∅ := by
    ext m; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; norm_num
  rw [neumannTailIndex_def, hempty, Finset.sup_empty, Nat.bot_eq_zero, add_zero]

/-- If `g` is strictly decreasing on `[0, b]` with `0 < b`, `1 / 4 ≤ g 0`, and right-inverse
`gInv` on `[0, g 0]`, then `neumannTailIndex b g = ⌊gInv (1 / 4)⌋₊ + 1`. -/
theorem neumannTailIndex_eq_floor_inv_add_one {b : ℝ} {g gInv : ℝ → ℝ} (hb : 0 < b)
    (hg_anti : StrictAntiOn g (Set.Icc 0 b)) (hg0 : (1 / 4 : ℝ) ≤ g 0)
    (hgInv : ∀ y ∈ Set.Icc 0 (g 0), gInv y ∈ Set.Icc 0 b ∧ g (gInv y) = y) :
    neumannTailIndex b g = ⌊gInv (1 / 4)⌋₊ + 1 := by
  have heq := level_finset_eq_Icc_floor_inv_aux hb.le hg_anti ⟨by norm_num, hg0⟩ hgInv
  rw [neumannTailIndex_def, heq]
  have hsup : (Finset.Icc 0 ⌊gInv (1 / 4)⌋₊).sup id = ⌊gInv (1 / 4)⌋₊ :=
    le_antisymm (Finset.sup_le fun m hm ↦ (Finset.mem_Icc.1 hm).2)
      (Finset.le_sup (f := id) (Finset.mem_Icc.2 ⟨Nat.zero_le _, le_rfl⟩))
  rw [hsup, add_comm]

/-- Continuous inverse-free version of `neumannTailIndex_eq_floor_inv_add_one` using
`Function.invFunOn g (Set.Icc 0 b)`. -/
theorem neumannTailIndex_eq_floor_invFunOn_add_one {b : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hg_anti : StrictAntiOn g (Set.Icc 0 b)) (hg_cont : ContinuousOn g (Set.Icc 0 b))
    (hgb : g b = 0) (hg0 : (1 / 4 : ℝ) ≤ g 0) :
    neumannTailIndex b g = ⌊Function.invFunOn g (Set.Icc 0 b) (1 / 4)⌋₊ + 1 :=
  neumannTailIndex_eq_floor_inv_add_one hb hg_anti hg0 (strictAntiOn_invFunOn hb.le hg_cont hgb)

/-- For integers `i < j`, `n`, and a decreasing convex function `g` on `[i, j]` satisfying
`g i < n + 1 / 4`, `n - 3 / 4 ≤ g (j - 1)`, and `g j < n - 3 / 4`, the endpoint-weighted sum of
`⌊g m + 3 / 4⌋` over `m ∈ {i, ..., j}` is bounded below by
`(∫ z in i..j, g z) + (j - i) / 4 - 1 / 2`. -/
theorem neumann_interval_floor_sum_ge {i j n : ℤ} {g : ℝ → ℝ} (hij : i < j)
    (hg_anti : AntitoneOn g (Set.Icc (i : ℝ) (j : ℝ)))
    (hg_conv : ConvexOn ℝ (Set.Icc (i : ℝ) (j : ℝ)) g)
    (hgi : g (i : ℝ) < (n : ℝ) + 1 / 4)
    (hgj1 : (n : ℝ) - 3 / 4 ≤ g (((j - 1 : ℤ) : ℝ)))
    (hgj : g (j : ℝ) < (n : ℝ) - 3 / 4) :
    (∫ z in (i : ℝ)..(j : ℝ), g z) + ((j : ℝ) - (i : ℝ)) / 4 - 1 / 2 ≤
      (1 / 2 : ℝ) * (⌊g (i : ℝ) + 3 / 4⌋ : ℝ) +
        ∑ m ∈ Finset.Icc (i + 1) (j - 1), (⌊g (m : ℝ) + 3 / 4⌋ : ℝ) +
        (1 / 2 : ℝ) * (⌊g (j : ℝ) + 3 / 4⌋ : ℝ) := by
  set g₀ : ℝ → ℝ := fun z ↦ g z - (n : ℝ)
  have hijR : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have hg₀_anti : AntitoneOn g₀ (Set.Icc (i : ℝ) (j : ℝ)) :=
    fun x hx y hy hxy ↦ sub_le_sub_right (hg_anti hx hy hxy) _
  have hg₀_conv : ConvexOn ℝ (Set.Icc (i : ℝ) (j : ℝ)) g₀ := convexOn_sub_const hg_conv (n : ℝ)
  have hg₀_i : g₀ (i : ℝ) < 1 / 4 := by dsimp [g₀]; linarith
  have hg₀_j1 : (-3 / 4 : ℝ) ≤ g₀ (((j - 1 : ℤ) : ℝ)) := by dsimp [g₀]; linarith
  have hg₀_j : g₀ (j : ℝ) < -3 / 4 := by dsimp [g₀]; linarith
  have hfl : (fun m : ℤ ↦ (⌊g₀ (m : ℝ) + 3 / 4⌋ : ℝ)) =
      fun m : ℤ ↦ (⌊g (m : ℝ) + 3 / 4⌋ : ℝ) - (n : ℝ) := by
    ext m
    rw [show g₀ (m : ℝ) + 3 / 4 = (g (m : ℝ) + 3 / 4) - (n : ℝ) by dsimp [g₀]; ring,
      Int.floor_sub_intCast, Int.cast_sub]
  have hg_int := intervalIntegrable_of_antitoneOn_Icc hijR.le hg_anti
  have hint : (∫ z in (i : ℝ)..(j : ℝ), g₀ z) =
      (∫ z in (i : ℝ)..(j : ℝ), g z) - ((j : ℝ) - (i : ℝ)) * (n : ℝ) := by
    dsimp [g₀]
    rw [intervalIntegral.integral_sub hg_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  suffices hzero : (∫ z in (i : ℝ)..(j : ℝ), g₀ z) + ((j : ℝ) - (i : ℝ)) / 4 - 1 / 2 ≤
      trapSum (fun m ↦ (⌊g₀ (m : ℝ) + 3 / 4⌋ : ℝ)) i j by
    rw [hfl, trapSum_sub_const hij, hint] at hzero; dsimp [trapSum] at hzero; linarith
  have htrap_int := integral_le_trapezoid_of_convexOn hijR.le hg₀_conv
    (intervalIntegrable_of_antitoneOn_Icc hijR.le hg₀_anti)
  have hf_zero : ∀ m ∈ Finset.Icc i (j - 1), ⌊g₀ (m : ℝ) + 3 / 4⌋ = 0 := by
    intro m hm; rw [Finset.mem_Icc] at hm
    have hm_mem : (m : ℝ) ∈ Set.Icc (i : ℝ) (j : ℝ) :=
      ⟨by exact_mod_cast hm.1, by exact_mod_cast (by omega : m ≤ j)⟩
    have hj1_mem : (((j - 1 : ℤ) : ℝ)) ∈ Set.Icc (i : ℝ) (j : ℝ) :=
      ⟨by exact_mod_cast (by omega : i ≤ j - 1), by exact_mod_cast (by omega : j - 1 ≤ j)⟩
    have hlb := hg₀_j1.trans (hg₀_anti hm_mem hj1_mem (by exact_mod_cast hm.2))
    have hub := (hg₀_anti ⟨le_rfl, hijR.le⟩ hm_mem (by exact_mod_cast hm.1)).trans_lt hg₀_i
    rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith, by linarith⟩
  have hfi0 : ⌊g₀ (i : ℝ) + 3 / 4⌋ = 0 := hf_zero i (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
  have hsum0 : ∑ m ∈ Finset.Icc (i + 1) (j - 1), (⌊g₀ (m : ℝ) + 3 / 4⌋ : ℝ) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [hf_zero m (Finset.mem_Icc.2 ⟨by linarith [(Finset.mem_Icc.1 hm).1],
        (Finset.mem_Icc.1 hm).2⟩), Int.cast_zero]
  rcases (show j = i + 1 ∨ i + 2 ≤ j by omega) with rfl | hij2
  · have hcast1 : (((i + 1 : ℤ) : ℝ)) - (i : ℝ) = 1 := by push_cast; ring
    have hgt_fl : g₀ (((i + 1 : ℤ) : ℝ)) - 1 / 4 < (⌊g₀ (((i + 1 : ℤ) : ℝ)) + 3 / 4⌋ : ℝ) := by
      linarith [Int.sub_one_lt_floor (g₀ (((i + 1 : ℤ) : ℝ)) + 3 / 4)]
    rw [trapSum, hfi0, Int.cast_zero, hsum0]; rw [hcast1] at htrap_int ⊢; linarith
  · have hij2R : (i : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hij2
    have hsec := convexOn_secant_mul_le (x := (i : ℝ)) (y := (((j - 1 : ℤ) : ℝ))) (z := (j : ℝ))
      hg₀_conv ⟨le_rfl, hijR.le⟩ ⟨hijR.le, le_rfl⟩
      (by exact_mod_cast (by omega : i ≤ j - 1)) (by exact_mod_cast (by omega : j - 1 ≤ j)) hijR
    rw [show (((j - 1 : ℤ) : ℝ)) = (j : ℝ) - 1 by push_cast; ring] at hsec hg₀_j1
    have hmul_j1 := mul_le_mul_of_nonneg_left hg₀_j1 (by linarith : 0 ≤ (j : ℝ) - (i : ℝ))
    have hgj_lb : -1 ≤ g₀ (j : ℝ) + 3 / 4 := by
      by_contra hlt; push Not at hlt
      linarith [mul_le_mul_of_nonneg_left hlt.le (by linarith : 0 ≤ (j : ℝ) - (i : ℝ) - 1)]
    have hfj_neg1 : ⌊g₀ (j : ℝ) + 3 / 4⌋ = -1 := by
      rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith, by linarith⟩
    have htrap_ub : ((j : ℝ) - (i : ℝ)) / 2 * (g₀ (i : ℝ) + g₀ (j : ℝ)) ≤
        -((j : ℝ) - (i : ℝ)) / 4 := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : g₀ (i : ℝ) + g₀ (j : ℝ) ≤ -1 / 2)
        (by linarith : 0 ≤ ((j : ℝ) - (i : ℝ)) / 2)]
    rw [trapSum, hfi0, Int.cast_zero, hsum0, hfj_neg1]; push_cast; linarith

private lemma exists_neumann_block_partition {b : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hg0 : (1 / 4 : ℝ) ≤ g 0)
    (hg_lip : ∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|)
    (hM0 : (neumannTailIndex b g : ℝ) ≤ b) :
    ∃ M : ℕ → ℕ,
      M 0 = neumannTailIndex b g ∧
      M ⌊g 0 + 3 / 4⌋₊ = 0 ∧
      (∀ k ≤ ⌊g 0 + 3 / 4⌋₊, M k ≤ M 0) ∧
      (∀ k < ⌊g 0 + 3 / 4⌋₊, (k : ℝ) + 1 / 4 ≤ g ((M k : ℝ) - 1)) ∧
      (∀ k < ⌊g 0 + 3 / 4⌋₊, g (M k : ℝ) < (k : ℝ) + 1 / 4) ∧
      (∀ k < ⌊g 0 + 3 / 4⌋₊, M (k + 1) < M k) := by
  classical
  set B : ℕ := ⌊b⌋₊
  have hB_le : (B : ℝ) ≤ b := Nat.floor_le hb.le
  set N : ℕ := ⌊g 0 + 3 / 4⌋₊
  have hNpos : 0 < N := Nat.floor_pos.2 (by linarith)
  set T : ℕ → Finset ℕ := fun k ↦
    (Finset.Icc 0 B).filter (fun m : ℕ ↦ (k : ℝ) + 1 / 4 ≤ g (m : ℝ))
  set M : ℕ → ℕ := fun k ↦ if k < N then 1 + (T k).sup id else 0
  have hM0_eq : M 0 = neumannTailIndex b g := by
    dsimp only [M, T, neumannTailIndex, B]
    split_ifs
    simp only [Nat.cast_zero, zero_add]
  have hMN_eq : M N = 0 := by simp [M]
  have hM0_le_B : M 0 ≤ B := by rw [hM0_eq]; exact Nat.le_floor hM0
  have hT_ne : ∀ k < N, (T k).Nonempty := fun k hk ↦
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le B⟩, by
      have hkR : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
      have hN_le := Nat.floor_le (by linarith : 0 ≤ g 0 + 3 / 4)
      simpa using (by linarith : (k : ℝ) + 1 / 4 ≤ g 0)⟩⟩
  have hM_le_M0 : ∀ k ≤ N, M k ≤ M 0 := fun k _ ↦ by
    dsimp only [M]
    split_ifs with hlt
    · refine Nat.add_le_add_left (Finset.sup_mono fun m hm ↦ ?_) 1
      simp only [T, Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, by linarith [Nat.cast_nonneg (α := ℝ) k, hm.2]⟩
    · exact Nat.zero_le _
  have hM_prev_ge : ∀ k < N, (k : ℝ) + 1 / 4 ≤ g ((M k : ℝ) - 1) := fun k hk ↦ by
    have hm := Finset.mem_filter.1 (nat_sup_id_mem (hT_ne k hk))
    have heq_m : (M k : ℝ) - 1 = (((T k).sup id : ℕ) : ℝ) := by
      simp only [M, hk, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
    rw [heq_m]; exact hm.2
  have hM_val_lt : ∀ k < N, g (M k : ℝ) < (k : ℝ) + 1 / 4 := fun k hk ↦ by
    by_contra hge; push Not at hge
    have hMk_le_B : M k ≤ B := (hM_le_M0 k hk.le).trans hM0_le_B
    have hmem : M k ∈ T k := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.zero_le _, hMk_le_B⟩, hge⟩
    have hle : M k ≤ (T k).sup id := Finset.le_sup (f := id) hmem
    have hMk_def : M k = 1 + (T k).sup id := by simp [M, hk]
    omega
  have hM_dec : ∀ k < N, M (k + 1) < M k := fun k hk ↦ by
    have hk1 : k + 1 ≤ N := hk
    rcases hk1.lt_or_eq with hk1_lt | hk1_eq
    · have hprev := hM_prev_ge (k + 1) hk1_lt
      have hMk1_le_B : M (k + 1) ≤ B := (hM_le_M0 (k + 1) hk1_lt.le).trans hM0_le_B
      have hMk1_pos : (1 : ℝ) ≤ (M (k + 1) : ℝ) := by
        exact_mod_cast (by simp [M, hk1_lt] : 1 ≤ M (k + 1))
      have hMk1_le_b : (M (k + 1) : ℝ) ≤ b := (Nat.cast_le.2 hMk1_le_B).trans hB_le
      have hlip_step := half_lip_sub_le (z := (M (k + 1) : ℝ) - 1) (w := (M (k + 1) : ℝ)) hg_lip
        ⟨by linarith, by linarith⟩ ⟨Nat.cast_nonneg _, hMk1_le_b⟩ (by linarith)
      have hgt : (k : ℝ) + 1 / 4 ≤ g (M (k + 1) : ℝ) := by
        have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        linarith
      have hmem : M (k + 1) ∈ T k :=
        Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.zero_le _, hMk1_le_B⟩, hgt⟩
      have hle : M (k + 1) ≤ (T k).sup id := Finset.le_sup (f := id) hmem
      have hMk_def : M k = 1 + (T k).sup id := by simp [M, hk]
      omega
    · rw [hk1_eq, hMN_eq]; simp [M, hk]
  exact ⟨M, hM0_eq, hMN_eq, hM_le_M0, hM_prev_ge, hM_val_lt, hM_dec⟩

/-- For `0 < b` and a non-negative, decreasing, convex, `1/2`-Lipschitz function `g` on `[0, b]`
with `1 / 4 ≤ g 0`, `g b = 0`, and `(neumannTailIndex b g : ℝ) ≤ b`, the shifted floor sum
`∑ m ∈ Finset.Icc 0 ⌊b⌋₊, ⌊g m + 3 / 4⌋₊` is bounded below by
`(∫ z in 0..b, g z) - (b - 3 * neumannTailIndex b g) / 8`. -/
theorem neumann_convex_lattice_sum_ge {b : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z)
    (hg_anti : AntitoneOn g (Set.Icc 0 b))
    (hg_conv : ConvexOn ℝ (Set.Icc 0 b) g)
    (hg0 : (1 / 4 : ℝ) ≤ g 0) (hgb : g b = 0)
    (hg_lip : ∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|)
    (hM0 : (neumannTailIndex b g : ℝ) ≤ b) :
    (∫ z in (0 : ℝ)..b, g z) - (b - 3 * (neumannTailIndex b g : ℝ)) / 8 ≤
      ((∑ m ∈ Finset.Icc 0 ⌊b⌋₊, ⌊g (m : ℝ) + 3 / 4⌋₊ : ℕ) : ℝ) := by
  set B : ℕ := ⌊b⌋₊
  have hB_le : (B : ℝ) ≤ b := Nat.floor_le hb.le
  obtain ⟨M, hM0_eq, hMN_eq, hM_le_M0, hM_prev_ge, hM_val_lt, hM_dec⟩ :=
    exists_neumann_block_partition hb hg0 hg_lip hM0
  set N : ℕ := ⌊g 0 + 3 / 4⌋₊
  have hNpos : 0 < N := Nat.floor_pos.2 (by linarith)
  have hg0_lt : g 0 < (N : ℝ) + 1 / 4 := by linarith [Nat.lt_floor_add_one (g 0 + 3 / 4)]
  have hM0_le_B : M 0 ≤ B := by rw [hM0_eq]; exact Nat.le_floor hM0
  have hM0_le_b : (M 0 : ℝ) ≤ b := by rwa [hM0_eq]
  set f : ℤ → ℝ := fun m ↦ (⌊g (m : ℝ) + 3 / 4⌋ : ℝ)
  have hblock_ge : ∀ k ∈ Finset.range N,
      (∫ z in (M (k + 1) : ℝ)..(M k : ℝ), g z) + ((M k : ℝ) - (M (k + 1) : ℝ)) / 4 - 1 / 2 ≤
        trapSum f (M (k + 1) : ℤ) (M k : ℤ) := by
    intro k hk; rw [Finset.mem_range] at hk
    have hMk_le_b : (M k : ℝ) ≤ b :=
      (Nat.cast_le.2 ((hM_le_M0 k hk.le).trans hM0_le_B)).trans hB_le
    have hsub : Set.Icc ((M (k + 1) : ℤ) : ℝ) ((M k : ℤ) : ℝ) ⊆ Set.Icc 0 b := by
      intro z hz
      rw [Int.cast_natCast, Int.cast_natCast] at hz
      exact ⟨(Nat.cast_nonneg _).trans hz.1, hz.2.trans hMk_le_b⟩
    have hgi_k : g ((M (k + 1) : ℤ) : ℝ) < (((k : ℤ) + 1 : ℤ) : ℝ) + 1 / 4 := by
      have hk1 : k + 1 ≤ N := hk
      rcases hk1.lt_or_eq with hk1_lt | hk1_eq
      · have h := hM_val_lt (k + 1) hk1_lt; push_cast at h ⊢; linarith
      · have hNR : (N : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk1_eq.symm
        rw [hk1_eq, hMN_eq]
        push_cast; linarith [hg0_lt, hNR]
    have hgj1_k : (((k : ℤ) + 1 : ℤ) : ℝ) - 3 / 4 ≤ g (((M k : ℤ) - 1 : ℤ) : ℝ) := by
      have h := hM_prev_ge k hk
      rw [show (((M k : ℤ) - 1 : ℤ) : ℝ) = (M k : ℝ) - 1 by push_cast; ring]
      push_cast; linarith
    have hgj_k : g ((M k : ℤ) : ℝ) < (((k : ℤ) + 1 : ℤ) : ℝ) - 3 / 4 := by
      have h := hM_val_lt k hk; push_cast; linarith
    have h := neumann_interval_floor_sum_ge (i := (M (k + 1) : ℤ)) (j := (M k : ℤ))
      (n := (k : ℤ) + 1) (by exact_mod_cast hM_dec k hk)
      (hg_anti.mono hsub) (hg_conv.subset hsub (convex_Icc _ _)) hgi_k hgj1_k hgj_k
    simpa only [trapSum, f, Int.cast_natCast] using h
  have hsum_ge := Finset.sum_le_sum hblock_ge
  have htrap_tel := sum_trapSum_decreasing (f := f) (a := fun k ↦ (M k : ℤ)) hNpos
    (fun k hk ↦ by exact_mod_cast hM_dec k hk)
  have hint_tel := sum_integral_decreasing (g := g) (a := fun k ↦ (M k : ℝ))
    (fun k hk ↦ by exact_mod_cast (hM_dec k hk).le)
    (fun x hx y hy hxy ↦ hg_anti ⟨(Nat.cast_nonneg _).trans hx.1, hx.2.trans hM0_le_b⟩
      ⟨(Nat.cast_nonneg _).trans hy.1, hy.2.trans hM0_le_b⟩ hxy)
  have hlin_tel : ∑ k ∈ Finset.range N, (((M k : ℝ) - (M (k + 1) : ℝ)) / 4 - 1 / 2) =
      ((M 0 : ℝ) - (M N : ℝ)) / 4 - (N : ℝ) / 2 := by
    have hsub_sum : ∑ k ∈ Finset.range N, ((M k : ℝ) - (M (k + 1) : ℝ)) =
        (M 0 : ℝ) - (M N : ℝ) := by
      linarith [Finset.sum_range_sub' (fun k ↦ (M k : ℝ)) N]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsub_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]; ring
  have heq_fn : ∀ k, (∫ z in (M (k + 1) : ℝ)..(M k : ℝ), g z) +
      ((M k : ℝ) - (M (k + 1) : ℝ)) / 4 - 1 / 2 =
      (∫ z in (M (k + 1) : ℝ)..(M k : ℝ), g z) +
        (((M k : ℝ) - (M (k + 1) : ℝ)) / 4 - 1 / 2) := fun _ ↦ by ring
  simp_rw [heq_fn, Finset.sum_add_distrib, hint_tel, hlin_tel, htrap_tel, hMN_eq, Nat.cast_zero,
    sub_zero] at hsum_ge
  have hf0_eq_N : f 0 = (N : ℝ) := by
    dsimp [f, N]; rw [Int.cast_zero, ← natFloor_cast_int_eq (by linarith), Int.cast_natCast]
  have hf_tail_zero : ∀ m ∈ Finset.Icc (M 0 : ℤ) (B : ℤ), f m = 0 := by
    intro m hm; rw [Finset.mem_Icc] at hm
    have hm_ge : (M 0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
    have hm_le_b : (m : ℝ) ≤ b := (by exact_mod_cast hm.2 : (m : ℝ) ≤ (B : ℝ)).trans hB_le
    have hlt_q : g (m : ℝ) < 1 / 4 := (hg_anti ⟨Nat.cast_nonneg _, hM0_le_b⟩
      ⟨(Nat.cast_nonneg _).trans hm_ge, hm_le_b⟩ hm_ge).trans_lt (by simpa using hM_val_lt 0 hNpos)
    have hnn_m : 0 ≤ g (m : ℝ) := hg_nonneg (m : ℝ) ⟨(Nat.cast_nonneg _).trans hm_ge, hm_le_b⟩
    have hfl0 : ⌊g (m : ℝ) + 3 / 4⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith, by linarith⟩
    dsimp [f]; rw [hfl0, Int.cast_zero]
  have hM0_pos : (0 : ℤ) < (M 0 : ℤ) := by
    rw [hM0_eq]; exact_mod_cast one_le_neumannTailIndex b g
  have hsum_all : ((∑ m ∈ Finset.Icc 0 B, ⌊g (m : ℝ) + 3 / 4⌋₊ : ℕ) : ℝ) =
      trapSum f 0 (M 0 : ℤ) + (N : ℝ) / 2 := by
    have hint_cast := sum_Icc_nat_floor_eq_int_floor (a := 0) hb.le (by norm_num : (0 : ℝ) ≤ 3 / 4)
      hg_nonneg
    have hreal_cast : ((∑ m ∈ Finset.Icc 0 B, ⌊g (m : ℝ) + 3 / 4⌋₊ : ℕ) : ℝ) =
        ∑ m ∈ Finset.Icc (0 : ℤ) (B : ℤ), f m := by
      have h1 : (((∑ m ∈ Finset.Icc 0 B, ⌊g (m : ℝ) + 3 / 4⌋₊ : ℕ) : ℤ) : ℝ) =
          ((∑ m ∈ Finset.Icc (0 : ℤ) (B : ℤ), ⌊g (m : ℝ) + 3 / 4⌋ : ℤ) : ℝ) := by
        rw [show B = ⌊b⌋₊ from rfl, hint_cast, Nat.cast_zero, ← natFloor_cast_int_eq hb.le]
      simpa only [Int.cast_natCast, Int.cast_sum, f] using h1
    have hunion : Finset.Icc (0 : ℤ) (M 0 : ℤ) ∪ Finset.Icc ((M 0 : ℤ) + 1) (B : ℤ) =
        Finset.Icc (0 : ℤ) (B : ℤ) := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc (0 : ℤ) (M 0 : ℤ))
        (Finset.Icc ((M 0 : ℤ) + 1) (B : ℤ)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [Finset.mem_Icc] at hm1 hm2; omega
    have htail_sum0 : ∑ m ∈ Finset.Icc ((M 0 : ℤ) + 1) (B : ℤ), f m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ hf_tail_zero m
        (Finset.mem_Icc.2 ⟨by linarith [(Finset.mem_Icc.1 hm).1], (Finset.mem_Icc.1 hm).2⟩)
    rw [hreal_cast, ← hunion, Finset.sum_union hdisj, htail_sum0, add_zero,
      trapSum_eq_sum_sub_halves hM0_pos, hf0_eq_N,
      hf_tail_zero (M 0 : ℤ) (Finset.mem_Icc.2 ⟨le_rfl, by exact_mod_cast hM0_le_B⟩)]; ring
  have htail_int : ∫ z in (M 0 : ℝ)..b, g z ≤ (b - (M 0 : ℝ)) / 8 := by
    have htrap := integral_le_trapezoid_of_convexOn hM0_le_b
      (hg_conv.subset (Set.Icc_subset_Icc (Nat.cast_nonneg _) le_rfl) (convex_Icc _ _))
      (intervalIntegrable_of_antitoneOn_Icc hM0_le_b
        (hg_anti.mono (Set.Icc_subset_Icc (Nat.cast_nonneg _) le_rfl)))
    have hgM0_lt := hM_val_lt 0 hNpos
    rw [Nat.cast_zero, zero_add] at hgM0_lt; rw [hgb, add_zero] at htrap
    linarith [mul_le_mul_of_nonneg_left hgM0_lt.le (by linarith : 0 ≤ (b - (M 0 : ℝ)) / 2)]
  have hint_full := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_antitoneOn_Icc (Nat.cast_nonneg (M 0))
      (hg_anti.mono (Set.Icc_subset_Icc le_rfl hM0_le_b)))
    (intervalIntegrable_of_antitoneOn_Icc hM0_le_b
      (hg_anti.mono (Set.Icc_subset_Icc (Nat.cast_nonneg _) le_rfl)))).symm
  rw [hsum_all, ← hM0_eq]; linarith

/-- `Int.floor` formulation of `neumann_convex_lattice_sum_ge`. -/
theorem neumann_convex_lattice_int_floor_sum_ge {b : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hg_nonneg : ∀ z ∈ Set.Icc 0 b, 0 ≤ g z)
    (hg_anti : AntitoneOn g (Set.Icc 0 b))
    (hg_conv : ConvexOn ℝ (Set.Icc 0 b) g)
    (hg0 : (1 / 4 : ℝ) ≤ g 0) (hgb : g b = 0)
    (hg_lip : ∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|)
    (hM0 : (neumannTailIndex b g : ℝ) ≤ b) :
    (∫ z in (0 : ℝ)..b, g z) - (b - 3 * (neumannTailIndex b g : ℝ)) / 8 ≤
      ((∑ m ∈ Finset.Icc (0 : ℤ) ⌊b⌋, ⌊g (m : ℝ) + 3 / 4⌋ : ℤ) : ℝ) := by
  have hcast := sum_Icc_nat_floor_eq_int_floor (a := 0) hb.le (by norm_num : (0 : ℝ) ≤ 3 / 4)
    hg_nonneg
  rw [Nat.cast_zero] at hcast
  have heq : ((∑ m ∈ Finset.Icc 0 ⌊b⌋₊, ⌊g (m : ℝ) + 3 / 4⌋₊ : ℕ) : ℝ) =
      ((∑ m ∈ Finset.Icc (0 : ℤ) ⌊b⌋, ⌊g (m : ℝ) + 3 / 4⌋ : ℤ) : ℝ) := by exact_mod_cast hcast
  rw [← heq]
  exact neumann_convex_lattice_sum_ge hb hg_nonneg hg_anti hg_conv hg0 hgb hg_lip hM0

/-! ### Concrete witnesses for joint satisfiability and non-tautology -/

/-- Active concrete witness (`b = 2`, `g z = (2 - z) / 4`) satisfying all hypotheses of
`neumann_convex_lattice_sum_ge`, with `neumannTailIndex 2 g = 2`. -/
theorem exists_neumann_convex_lattice_witness :
    ∃ (b : ℝ) (g : ℝ → ℝ),
      0 < b ∧
      (∀ z ∈ Set.Icc 0 b, 0 ≤ g z) ∧
      AntitoneOn g (Set.Icc 0 b) ∧
      ConvexOn ℝ (Set.Icc 0 b) g ∧
      (1 / 4 : ℝ) ≤ g 0 ∧
      g b = 0 ∧
      (∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|) ∧
      neumannTailIndex b g = 2 ∧
      (neumannTailIndex b g : ℝ) ≤ b := by
  have hM : neumannTailIndex 2 (fun z ↦ (2 - z) / 4) = 2 := by
    have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    have hfilt : (Finset.Icc 0 2).filter
        (fun m : ℕ ↦ (1 / 4 : ℝ) ≤ (2 - (m : ℝ)) / 4) = {0, 1} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hgm⟩
        have hm1 : m ≤ 1 := by exact_mod_cast (by linarith : (m : ℝ) ≤ 1)
        omega
      · rintro (rfl | rfl) <;> norm_num
    rw [neumannTailIndex_def, hfl2, hfilt]; decide
  refine ⟨2, fun z ↦ (2 - z) / 4, by norm_num, fun z hz ↦ by linarith [hz.2],
    fun x _ y _ hxy ↦ by linarith, ?_, by norm_num, by norm_num, ?_, hM, by rw [hM]; norm_num⟩
  · refine ⟨convex_Icc 0 2, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]; linarith [show (a + b) * 2 = 2 by rw [hab, one_mul]]
  · intro z _ w _
    rw [show (2 - z) / 4 - (2 - w) / 4 = -(1 / 4) * (z - w) by ring, abs_mul]
    norm_num; linarith [abs_nonneg (z - w)]

/-- Contrast witness (`b = 3 / 2`, `g z = (3 / 2 - z) / 2`) satisfying all regularity,
monotonicity, convexity, boundary, and `1/2`-Lipschitz hypotheses while violating
`(neumannTailIndex b g : ℝ) ≤ b`, showing the tail-index condition in
`neumann_convex_lattice_sum_ge` is non-tautological. -/
theorem exists_neumann_tail_index_gt_witness :
    ∃ (b : ℝ) (g : ℝ → ℝ),
      0 < b ∧
      (∀ z ∈ Set.Icc 0 b, 0 ≤ g z) ∧
      AntitoneOn g (Set.Icc 0 b) ∧
      ConvexOn ℝ (Set.Icc 0 b) g ∧
      (1 / 4 : ℝ) ≤ g 0 ∧
      g b = 0 ∧
      (∀ z ∈ Set.Icc 0 b, ∀ w ∈ Set.Icc 0 b, |g z - g w| ≤ (1 / 2) * |z - w|) ∧
      b < (neumannTailIndex b g : ℝ) := by
  have hM : neumannTailIndex (3 / 2) (fun z ↦ (3 / 2 - z) / 2) = 2 := by
    have hfl : ⌊(3 / 2 : ℝ)⌋₊ = 1 := le_antisymm
      (Nat.lt_succ_iff.1 ((Nat.floor_lt (by norm_num)).2 (by norm_num)))
      (Nat.le_floor (by norm_num))
    have hfilt : (Finset.Icc 0 1).filter
        (fun m : ℕ ↦ (1 / 4 : ℝ) ≤ (3 / 2 - (m : ℝ)) / 2) = {0, 1} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨⟨_, hm1⟩, _⟩ ↦ by omega, fun h ↦ by rcases h with rfl | rfl <;> norm_num⟩
    rw [neumannTailIndex_def, hfl, hfilt]; decide
  refine ⟨3 / 2, fun z ↦ (3 / 2 - z) / 2, by norm_num, fun z hz ↦ by linarith [hz.2],
    fun x _ y _ hxy ↦ by linarith, ?_, by norm_num, by norm_num, ?_, by rw [hM]; norm_num⟩
  · refine ⟨convex_Icc 0 (3 / 2), fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]; linarith [show (a + b) * (3 / 2) = 3 / 2 by rw [hab, one_mul]]
  · intro z _ w _
    rw [show (3 / 2 - z) / 2 - (3 / 2 - w) / 2 = -(1 / 2) * (z - w) by ring, abs_mul]
    norm_num

end Papers.arxiv_2203_07696
