module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun
   Zhou, "Small subsets with large sumset: Beyond the Cauchy–Davenport bound", arXiv:2210.07196,
   https://arxiv.org/abs/2210.07196, DOI: https://doi.org/10.1017/s0963548324000014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2210_07196.MediumIntOrderEmb

/-!
# Center-Outward No-Cuts Selection for `arXiv:2210.07196`

This module provides the deterministic center-outward greedy cut selection lemma
`choose_no_cuts_split` used in `Papers/arxiv_2210_07196/MediumIntSubsetSumset.lean`: given two
equal-cardinality subsets `U, V ⊆ ℤ` containing dense sub-cores `U'' ⊆ U` and `V'' ⊆ V`, we
select small prefix and suffix cuts `k_L, k_R` maximizing `40 * H(j) - j` from the midpoint outward
so that the remaining middle intervals satisfy the dense-core prefix and suffix no-cut conditions.

## Main declarations

* `Papers.arxiv_2210_07196.choose_no_cuts_split`

## Source correspondence

Internal supporting lemma for the integer reduction in Section 2.2 of
`main.tex` (`arXiv:2210.07196`).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2210_07196

private lemma cut_mid_bounds_arith {n_c m m_R k_L k_R jL jR : ℕ}
    (hm_sub : m + m_R + 1 = n_c) (hjL : jL ≤ m) (hjR : jR ≤ m_R)
    (hkL : k_L = m - jL) (hkR : k_R = m_R - jR) :
    m + jR < n_c ∧ n_c - 1 - k_R = m + jR ∧ k_L ≤ m ∧
      n_c - 1 - k_R - k_L + 1 = jL + jR + 1 ∧ m - k_L = jL ∧ m + jR - k_L = jL + jR := by
  omega

private lemma nat_add_sub_add_eq {B C a b : ℕ} (h1 : a ≤ B) (h2 : b ≤ C) :
    (B + C) - (a + b) = (B - a) + (C - b) := by omega

private lemma nat_sum_add_two_sub {A B x : ℕ} (hA : x ≤ A) (hB : x ≤ B) :
    A + B + 2 - 2 * (x + 1) = (A - x) + (B - x) := by omega

private lemma cut_left_idx_arith {n_c m k_L jR d ix : ℕ}
    (hmjR : m + jR < n_c)
    (hix1 : k_L ≤ ix) (hd_eq : ix - k_L = d) (hkr : ix ≤ m + jR) :
    k_L + d < n_c ∧ k_L + d ≤ m + jR ∧ ix = k_L + d := by
  omega

private lemma cut_right_idx_arith {n_c k_R k_L d ix : ℕ}
    (hkR : n_c - 1 - k_R < n_c)
    (hix1 : k_L ≤ ix) (hix2 : ix ≤ n_c - 1 - k_R) (hd_eq : n_c - 1 - k_R - ix = d) :
    n_c - 1 - k_R - d < n_c ∧ k_L ≤ n_c - 1 - k_R - d ∧ d ≤ n_c - 1 - k_R ∧
      ix = n_c - 1 - k_R - d := by
  omega

private lemma choose_no_cuts_mid_props {U V : Finset ℤ} (hUV : #U = #V)
    {m m_R k_L k_R : ℕ} (hm : m < #U) (hm_sub : m + m_R + 1 = #U)
    (j_L : Fin (m + 1)) (j_R : Fin (m_R + 1))
    (hkL_eq : k_L = m - j_L.1) (hkR_eq : k_R = m_R - j_R.1)
    (h_L : Fin (m + 1) → ℕ) (h_R : Fin (m_R + 1) → ℕ)
    (hhL_def : ∀ j : Fin (m + 1), ∀ (hmj : m - j.1 < #U), h_L j =
      ((U.orderEmbOfFin rfl ⟨m, hm⟩ - U.orderEmbOfFin rfl ⟨m - j.1, hmj⟩).toNat - j.1) +
      ((V.orderEmbOfFin hUV.symm ⟨m, hm⟩ -
        V.orderEmbOfFin hUV.symm ⟨m - j.1, hmj⟩).toNat - j.1))
    (hhR_def : ∀ j : Fin (m_R + 1), ∀ (hmj : m + j.1 < #U), h_R j =
      ((U.orderEmbOfFin rfl ⟨m + j.1, hmj⟩ - U.orderEmbOfFin rfl ⟨m, hm⟩).toNat - j.1) +
      ((V.orderEmbOfFin hUV.symm ⟨m + j.1, hmj⟩ -
        V.orderEmbOfFin hUV.symm ⟨m, hm⟩).toNat - j.1))
    (hj_L_lt : ∀ k < j_L, 40 * (h_L j_L : ℤ) - (j_L.1 : ℤ) < 40 * (h_L k : ℤ) - (k.1 : ℤ))
    (hj_R_lt : ∀ k < j_R, 40 * (h_R j_R : ℤ) - (j_R.1 : ℤ) < 40 * (h_R k : ℤ) - (k.1 : ℤ))
    (h40L : 40 * (h_L j_L + h_R j_R) < j_L.1)
    (h40R : 40 * (h_L j_L + h_R j_R) < j_R.1) :
    let n_c : ℕ := #U
    let u := U.orderEmbOfFin rfl
    let v := V.orderEmbOfFin hUV.symm
    ∀ (hkL : k_L < n_c) (_hkR : n_c - 1 - k_R < n_c) (hkLR : k_L ≤ n_c - 1 - k_R),
      let I_mid : Finset (Fin n_c) :=
        Finset.univ.filter fun i : Fin n_c ↦ k_L ≤ (i : ℕ) ∧ (i : ℕ) ≤ n_c - 1 - k_R
      let U_mid : Finset ℤ := I_mid.image fun i ↦ u i - u ⟨k_L, hkL⟩
      let V_mid : Finset ℤ := I_mid.image fun i ↦ v i - v ⟨k_L, hkL⟩
      40 * ((U_mid.max' ⟨0, Finset.mem_image.mpr ⟨⟨k_L, hkL⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hkLR⟩, sub_self _⟩⟩).toNat +
        (V_mid.max' ⟨0, Finset.mem_image.mpr ⟨⟨k_L, hkL⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hkLR⟩, sub_self _⟩⟩).toNat +
        2 - 2 * #U_mid) < #U_mid - 1 ∧
      (∀ x ∈ U_mid, ∀ y ∈ V_mid, ∀ d : ℕ, 1 ≤ d →
        #(U_mid.filter (· < x)) = d → #(V_mid.filter (· < y)) = d →
        40 * ((x.toNat - d) + (y.toNat - d)) < d) ∧
      (∀ x ∈ U_mid, ∀ y ∈ V_mid, ∀ d : ℕ, 1 ≤ d →
        #(U_mid.filter (x < ·)) = d → #(V_mid.filter (y < ·)) = d →
        40 * (((U_mid.max' ⟨0, Finset.mem_image.mpr ⟨⟨k_L, hkL⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hkLR⟩, sub_self _⟩⟩).toNat -
          x.toNat - d) +
          ((V_mid.max' ⟨0, Finset.mem_image.mpr ⟨⟨k_L, hkL⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hkLR⟩, sub_self _⟩⟩).toNat -
          y.toNat - d)) < d) := by
  intro n_c u v hkL hkR hkLR I_mid U_mid V_mid
  have hjL_le : j_L.1 ≤ m := Nat.le_of_lt_succ j_L.2
  have hjR_le : j_R.1 ≤ m_R := Nat.le_of_lt_succ j_R.2
  obtain ⟨hmjR_lt, hkr_eq, hkL_le_m, hsub_card, hm_sub_kL, hmjR_sub_kL⟩ :=
    cut_mid_bounds_arith hm_sub hjL_le hjR_le hkL_eq hkR_eq
  have hm_le_mjR : m ≤ m + j_R.1 := Nat.le_add_right m j_R.1
  have hkL_le_mjR : k_L ≤ m + j_R.1 := hkL_le_m.trans hm_le_mjR
  have hI_card : #I_mid = j_L.1 + j_R.1 + 1 :=
    (card_filter_Icc_Fin (n := n_c) (a := k_L) (b := n_c - 1 - k_R) hkLR hkR).trans hsub_card
  have hU_mid_card : #U_mid = j_L.1 + j_R.1 + 1 :=
    (Finset.card_image_of_injective _ fun _ _ h ↦ u.injective (by linarith only [h])).trans hI_card
  have hV_mid_card : #V_mid = j_L.1 + j_R.1 + 1 :=
    (Finset.card_image_of_injective _ fun _ _ h ↦ v.injective (by linarith only [h])).trans hI_card
  have hfinR : (⟨m + j_R.1, hmjR_lt⟩ : Fin n_c) = ⟨n_c - 1 - k_R, hkR⟩ := Fin.ext hkr_eq.symm
  have hU_ne : U_mid.Nonempty := ⟨0, Finset.mem_image.mpr ⟨⟨k_L, hkL⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hkLR⟩, sub_self _⟩⟩
  have hV_ne : V_mid.Nonempty := ⟨0, Finset.mem_image.mpr ⟨⟨k_L, hkL⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hkLR⟩, sub_self _⟩⟩
  have hU_max_eq : U_mid.max' hU_ne = u ⟨m + j_R.1, hmjR_lt⟩ - u ⟨k_L, hkL⟩ :=
    (orderEmb_image_max' u hkL hkLR hkR).trans (by rw [hfinR])
  have hV_max_eq : V_mid.max' hV_ne = v ⟨m + j_R.1, hmjR_lt⟩ - v ⟨k_L, hkL⟩ :=
    (orderEmb_image_max' v hkL hkLR hkR).trans (by rw [hfinR])
  have hU_mid_split : (U_mid.max' hU_ne).toNat - (j_L.1 + j_R.1) =
      ((u ⟨m, hm⟩ - u ⟨k_L, hkL⟩).toNat - j_L.1) +
        ((u ⟨m + j_R.1, hmjR_lt⟩ - u ⟨m, hm⟩).toNat - j_R.1) := by
    rw [hU_max_eq]
    have hsp := orderEmb_toNat_split u
      (show (⟨k_L, hkL⟩ : Fin n_c) ≤ ⟨m, hm⟩ from hkL_le_m)
      (show (⟨m, hm⟩ : Fin n_c) ≤ ⟨m + j_R.1, hmjR_lt⟩ from hm_le_mjR)
    have h1 := orderEmb_nat_step_le u (a := ⟨k_L, hkL⟩) (b := ⟨m, hm⟩) hkL_le_m
    have h2 := orderEmb_nat_step_le u (a := ⟨m, hm⟩) (b := ⟨m + j_R.1, hmjR_lt⟩) hm_le_mjR
    dsimp only at h1 h2
    have h1' : j_L.1 ≤ (u ⟨m, hm⟩ - u ⟨k_L, hkL⟩).toNat := hm_sub_kL.symm.trans_le h1
    have h2' : j_R.1 ≤ (u ⟨m + j_R.1, hmjR_lt⟩ - u ⟨m, hm⟩).toNat :=
      (Nat.add_sub_cancel_left m j_R.1).symm.trans_le h2
    rw [hsp]
    exact nat_add_sub_add_eq h1' h2'
  have hV_mid_split : (V_mid.max' hV_ne).toNat - (j_L.1 + j_R.1) =
      ((v ⟨m, hm⟩ - v ⟨k_L, hkL⟩).toNat - j_L.1) +
        ((v ⟨m + j_R.1, hmjR_lt⟩ - v ⟨m, hm⟩).toNat - j_R.1) := by
    rw [hV_max_eq]
    have hsp := orderEmb_toNat_split v
      (show (⟨k_L, hkL⟩ : Fin n_c) ≤ ⟨m, hm⟩ from hkL_le_m)
      (show (⟨m, hm⟩ : Fin n_c) ≤ ⟨m + j_R.1, hmjR_lt⟩ from hm_le_mjR)
    have h1 := orderEmb_nat_step_le v (a := ⟨k_L, hkL⟩) (b := ⟨m, hm⟩) hkL_le_m
    have h2 := orderEmb_nat_step_le v (a := ⟨m, hm⟩) (b := ⟨m + j_R.1, hmjR_lt⟩) hm_le_mjR
    dsimp only at h1 h2
    have h1' : j_L.1 ≤ (v ⟨m, hm⟩ - v ⟨k_L, hkL⟩).toNat := hm_sub_kL.symm.trans_le h1
    have h2' : j_R.1 ≤ (v ⟨m + j_R.1, hmjR_lt⟩ - v ⟨m, hm⟩).toNat :=
      (Nat.add_sub_cancel_left m j_R.1).symm.trans_le h2
    rw [hsp]
    exact nat_add_sub_add_eq h1' h2'
  have hmjL_lt : m - j_L.1 < n_c := hkL_eq ▸ hkL
  have hH_sum : ((U_mid.max' hU_ne).toNat - (j_L.1 + j_R.1)) +
      ((V_mid.max' hV_ne).toNat - (j_L.1 + j_R.1)) = h_L j_L + h_R j_R := by
    rw [hU_mid_split, hV_mid_split, hhL_def j_L hmjL_lt, hhR_def j_R hmjR_lt]
    have hfinL : (⟨m - j_L.1, hmjL_lt⟩ : Fin n_c) = ⟨k_L, hkL⟩ := Fin.ext hkL_eq.symm
    rw [hfinL]
    ring
  have hH_mid_eq : (U_mid.max' hU_ne).toNat + (V_mid.max' hV_ne).toNat + 2 - 2 * #U_mid =
      h_L j_L + h_R j_R := by
    have hU_nn : j_L.1 + j_R.1 ≤ (U_mid.max' hU_ne).toNat := by
      have h1 := orderEmb_nat_step_le u (a := ⟨k_L, hkL⟩) (b := ⟨m + j_R.1, hmjR_lt⟩) hkL_le_mjR
      rw [hU_max_eq]; dsimp only at h1
      exact hmjR_sub_kL.symm.trans_le h1
    have hV_nn : j_L.1 + j_R.1 ≤ (V_mid.max' hV_ne).toNat := by
      have h1 := orderEmb_nat_step_le v (a := ⟨k_L, hkL⟩) (b := ⟨m + j_R.1, hmjR_lt⟩) hkL_le_mjR
      rw [hV_max_eq]; dsimp only at h1
      exact hmjR_sub_kL.symm.trans_le h1
    rw [hU_mid_card, nat_sum_add_two_sub hU_nn hV_nn]
    exact hH_sum
  have hU_flt := fun i hi ↦ orderEmb_filter_lt_shift (k_R := k_R) rfl hkL i hi
  have hV_flt := fun i hi ↦ orderEmb_filter_lt_shift (k_R := k_R) hUV.symm hkL i hi
  have hU_fgt := fun i hi ↦ orderEmb_filter_gt_shift rfl hkL hkR i hi
  have hV_fgt := fun i hi ↦ orderEmb_filter_gt_shift hUV.symm hkL hkR i hi
  refine ⟨?_, ?_, ?_⟩
  · rw [hH_mid_eq, hU_mid_card, Nat.add_sub_cancel]
    exact lt_of_lt_of_le h40L (Nat.le_add_right _ _)
  · intro x hx y hy d hd hdx hdy
    obtain ⟨ix, hix, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨iy, hiy, rfl⟩ := Finset.mem_image.mp hy
    rw [hU_flt ix hix] at hdx
    rw [hV_flt iy hiy] at hdy
    have hix_b := (Finset.mem_filter.mp hix).2
    have hiy_b := (Finset.mem_filter.mp hiy).2
    obtain ⟨hkd_lt, hkd_hi, hix_val⟩ := cut_left_idx_arith hmjR_lt
      hix_b.1 hdx (hkr_eq ▸ hix_b.2)
    obtain ⟨_, _, hiy_val⟩ := cut_left_idx_arith hmjR_lt
      hiy_b.1 hdy (hkr_eq ▸ hiy_b.2)
    have hix_eq : ix = ⟨k_L + d, hkd_lt⟩ := Fin.ext hix_val
    have hiy_eq : iy = ⟨k_L + d, hkd_lt⟩ := Fin.ext hiy_val
    subst hix_eq hiy_eq
    have hH_b : 40 * (((u ⟨m + j_R.1, hmjR_lt⟩ - u ⟨k_L, hkL⟩).toNat - (j_L.1 + j_R.1)) +
        ((v ⟨m + j_R.1, hmjR_lt⟩ - v ⟨k_L, hkL⟩).toNat - (j_L.1 + j_R.1))) < j_L.1 := by
      rw [← hU_max_eq, ← hV_max_eq, hH_sum]; exact h40L
    exact no_cuts_left_of_min u v hkL hm j_L j_R hmjR_lt hkL_eq hd hkd_hi h_L
      hhL_def hj_L_lt hH_b
  · intro x hx y hy d hd hdx hdy
    obtain ⟨ix, hix, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨iy, hiy, rfl⟩ := Finset.mem_image.mp hy
    rw [hU_fgt ix hix] at hdx
    rw [hV_fgt iy hiy] at hdy
    have hix_b := (Finset.mem_filter.mp hix).2
    have hiy_b := (Finset.mem_filter.mp hiy).2
    obtain ⟨hkrd_lt, hd_lo, hd_hi, hix_val⟩ := cut_right_idx_arith hkR hix_b.1 hix_b.2 hdx
    obtain ⟨_, _, _, hiy_val⟩ := cut_right_idx_arith hkR hiy_b.1 hiy_b.2 hdy
    have hix_eq : ix = ⟨n_c - 1 - k_R - d, hkrd_lt⟩ := Fin.ext hix_val
    have hiy_eq : iy = ⟨n_c - 1 - k_R - d, hkrd_lt⟩ := Fin.ext hiy_val
    subst hix_eq hiy_eq
    rw [hU_max_eq, hV_max_eq, hfinR]
    have hH_b : 40 * (((u ⟨n_c - 1 - k_R, hkR⟩ - u ⟨k_L, hkL⟩).toNat - (j_L.1 + j_R.1)) +
        ((v ⟨n_c - 1 - k_R, hkR⟩ - v ⟨k_L, hkL⟩).toNat - (j_L.1 + j_R.1))) < j_R.1 := by
      rw [← hfinR, ← hU_max_eq, ← hV_max_eq, hH_sum]; exact h40R
    exact no_cuts_right_of_min u v hkL hm hkR j_L j_R hkL_eq hkr_eq hd hd_lo hd_hi h_R
      hhR_def hj_R_lt hH_b

/-- Center-outward greedy cut selection producing a middle block `(k_L, n_c - 1 - k_R)` of `U` and
`V` satisfying the prefix and suffix no-cut conditions and bounded total hole count. -/
theorem choose_no_cuts_split {U V U'' V'' : Finset ℤ}
    (hUV : #U = #V) (hn_c : 10 ^ 8 ≤ #U)
    (hU''_sub : U'' ⊆ U) (hV''_sub : V'' ⊆ V)
    (hU''_ne : U''.Nonempty) (hV''_ne : V''.Nonempty) (hU''V'' : #U'' = #V'')
    (hloss : 400000 * (#U - #U'') ≤ #U)
    (hLU : 10 ^ 6 * (U''.max' hU''_ne - U''.min' hU''_ne).toNat ≤ (10 ^ 6 + 1) * #U'')
    (hLV : 10 ^ 6 * (V''.max' hV''_ne - V''.min' hV''_ne).toNat ≤ (10 ^ 6 + 1) * #V'') :
    let n_c : ℕ := #U
    let u := U.orderEmbOfFin rfl
    let v := V.orderEmbOfFin hUV.symm
    ∃ k_L k_R : ℕ,
      4000 * k_L ≤ n_c ∧ 4000 * k_R ≤ n_c ∧ 10 ^ 7 ≤ n_c - k_L - k_R ∧
      (∀ (hkL : k_L < n_c) (_hkR : n_c - 1 - k_R < n_c) (hkLR : k_L ≤ n_c - 1 - k_R),
        let I_mid : Finset (Fin n_c) :=
          Finset.univ.filter fun i : Fin n_c ↦ k_L ≤ (i : ℕ) ∧ (i : ℕ) ≤ n_c - 1 - k_R
        let U_mid : Finset ℤ := I_mid.image fun i ↦ u i - u ⟨k_L, hkL⟩
        let V_mid : Finset ℤ := I_mid.image fun i ↦ v i - v ⟨k_L, hkL⟩
        40 * ((U_mid.max' ⟨0, Finset.mem_image.mpr ⟨⟨k_L, hkL⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hkLR⟩, sub_self _⟩⟩).toNat +
          (V_mid.max' ⟨0, Finset.mem_image.mpr ⟨⟨k_L, hkL⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hkLR⟩, sub_self _⟩⟩).toNat +
          2 - 2 * #U_mid) < #U_mid - 1 ∧
        (∀ x ∈ U_mid, ∀ y ∈ V_mid, ∀ d : ℕ, 1 ≤ d →
          #(U_mid.filter (· < x)) = d → #(V_mid.filter (· < y)) = d →
          40 * ((x.toNat - d) + (y.toNat - d)) < d) ∧
        (∀ x ∈ U_mid, ∀ y ∈ V_mid, ∀ d : ℕ, 1 ≤ d →
          #(U_mid.filter (x < ·)) = d → #(V_mid.filter (y < ·)) = d →
          40 * (((U_mid.max' ⟨0, Finset.mem_image.mpr ⟨⟨k_L, hkL⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hkLR⟩, sub_self _⟩⟩).toNat -
            x.toNat - d) +
            ((V_mid.max' ⟨0, Finset.mem_image.mpr ⟨⟨k_L, hkL⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hkLR⟩, sub_self _⟩⟩).toNat -
            y.toNat - d)) < d)) := by
  intro n_c u v
  let m : ℕ := n_c / 2
  let m_R : ℕ := n_c - 1 - m
  have hm_ge : 10 ^ 7 ≤ m := by omega
  have hmR_ge : 10 ^ 7 ≤ m_R := by omega
  let h_L : Fin (m + 1) → ℕ := fun j ↦
    ((u ⟨m, by omega⟩ - u ⟨m - j.1, by omega⟩).toNat - j.1) +
      ((v ⟨m, by omega⟩ - v ⟨m - j.1, by omega⟩).toNat - j.1)
  let h_R : Fin (m_R + 1) → ℕ := fun j ↦
    ((u ⟨m + j.1, by omega⟩ - u ⟨m, by omega⟩).toNat - j.1) +
      ((v ⟨m + j.1, by omega⟩ - v ⟨m, by omega⟩).toNat - j.1)
  obtain ⟨j_L, hj_L_min, hj_L_lt⟩ :=
    exists_smallest_min_on_Fin (Nat.succ_pos m) fun j ↦ 40 * (h_L j : ℤ) - (j.1 : ℤ)
  obtain ⟨j_R, hj_R_min, hj_R_lt⟩ :=
    exists_smallest_min_on_Fin (Nat.succ_pos m_R) fun j ↦ 40 * (h_R j : ℤ) - (j.1 : ℤ)
  let i_test : ℕ := n_c / 10000
  have hi_test_lt : n_c - #U'' < i_test := by
    have hq_le : (n_c / 10000) * 10000 ≤ n_c := Nat.div_mul_le_self n_c 10000
    have hlt : n_c < (i_test + 1) * 10000 := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ n_c (by norm_num)
    omega
  have hu_min_bound := orderEmb_prefix_bound rfl hU''_sub hU''_ne (by omega : i_test < n_c)
    hi_test_lt
  have hv_min_bound := orderEmb_prefix_bound hUV.symm hV''_sub hV''_ne (by omega : i_test < n_c)
    (by rw [← hU''V'']; exact hi_test_lt)
  have hu_max_bound := orderEmb_suffix_bound rfl hU''_sub hU''_ne (by omega : i_test < n_c)
    hi_test_lt
  have hv_max_bound := orderEmb_suffix_bound hUV.symm hV''_sub hV''_ne (by omega : i_test < n_c)
    (by rw [← hU''V'']; exact hi_test_lt)
  have hU_span_holes := fun {a b : ℕ} ↦ orderEmb_span_holes rfl hU''_sub hU''_ne hLU
    (by omega : i_test < n_c) hu_min_bound hu_max_bound (a := a) (b := b)
  have hV_span_holes := fun {a b : ℕ} ↦ orderEmb_span_holes hUV.symm hV''_sub hV''_ne hLV
    (by omega : i_test < n_c) hv_min_bound hv_max_bound (a := a) (b := b)
  have hU''_le_nc : #U'' ≤ n_c := Finset.card_le_card hU''_sub
  have hdiv_nc : #U'' / 10 ^ 6 ≤ n_c / 10 ^ 6 := Nat.div_le_div_right hU''_le_nc
  have hdiv_ncV : #V'' / 10 ^ 6 ≤ n_c / 10 ^ 6 := Nat.div_le_div_right (hU''V'' ▸ hU''_le_nc)
  have hjL_test := hj_L_min ⟨m - i_test, by omega⟩
  have hjR_test := hj_R_min ⟨m_R - i_test, by omega⟩
  have hL_test_val : h_L ⟨m - i_test, by omega⟩ ≤ 2 * (n_c / 10 ^ 6 + 1) := by
    have hU1 := (hU_span_holes le_rfl (by omega : i_test ≤ m) (by omega)).trans
      (Nat.add_le_add_right hdiv_nc 1)
    have hV1 := (hV_span_holes le_rfl (by omega : i_test ≤ m) (by omega)).trans
      (Nat.add_le_add_right hdiv_ncV 1)
    dsimp only [h_L]
    have hfin : (⟨m - (m - i_test), by omega⟩ : Fin n_c) = ⟨i_test, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hfin]
    exact (Nat.add_le_add hU1 hV1).trans_eq (by ring)
  have hR_test_val : h_R ⟨m_R - i_test, by omega⟩ ≤ 2 * (n_c / 10 ^ 6 + 1) := by
    have hU1 := (hU_span_holes (by omega : i_test ≤ m) (by omega)
      (by omega : m + (m_R - i_test) ≤ n_c - 1 - i_test)).trans (Nat.add_le_add_right hdiv_nc 1)
    have hV1 := (hV_span_holes (by omega : i_test ≤ m) (by omega)
      (by omega : m + (m_R - i_test) ≤ n_c - 1 - i_test)).trans (Nat.add_le_add_right hdiv_ncV 1)
    dsimp only [h_R]
    have hsub_eq : m + (m_R - i_test) - m = m_R - i_test := by omega
    rw [hsub_eq] at hU1 hV1
    exact (Nat.add_le_add hU1 hV1).trans_eq (by ring)
  let k_L : ℕ := m - j_L.1
  let k_R : ℕ := m_R - j_R.1
  have h40_test : 4000 * (40 * (2 * (n_c / 10 ^ 6 + 1)) + i_test) ≤ n_c := by
    have hi_le : i_test * 10000 ≤ n_c := Nat.div_mul_le_self n_c 10000
    have hq_le : (n_c / 10 ^ 6) * 10 ^ 6 ≤ n_c := Nat.div_mul_le_self n_c (10 ^ 6)
    nlinarith only [hn_c, hi_le, hq_le]
  have hkL_bound : 40 * h_L j_L + k_L ≤ n_c / 4000 := by
    dsimp only at hjL_test
    have h1 : 40 * h_L j_L + k_L ≤ 40 * h_L ⟨m - i_test, by omega⟩ + i_test := by
      have hjL_le : j_L.1 ≤ m := Nat.le_of_lt_succ j_L.2
      dsimp only [k_L]; omega
    exact (h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 40 hL_test_val) i_test)).trans
      ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by rw [mul_comm]; exact h40_test))
  have hkR_bound : 40 * h_R j_R + k_R ≤ n_c / 4000 := by
    dsimp only at hjR_test
    have h1 : 40 * h_R j_R + k_R ≤ 40 * h_R ⟨m_R - i_test, by omega⟩ + i_test := by
      have hjR_le : j_R.1 ≤ m_R := Nat.le_of_lt_succ j_R.2
      dsimp only [k_R]; omega
    exact (h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 40 hR_test_val) i_test)).trans
      ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by rw [mul_comm]; exact h40_test))
  have hkL_4000 : 4000 * k_L ≤ n_c :=
    (Nat.mul_le_mul_left 4000 (Nat.le_trans (Nat.le_add_left _ _) hkL_bound)).trans
      (Nat.mul_div_le n_c 4000)
  have hkR_4000 : 4000 * k_R ≤ n_c :=
    (Nat.mul_le_mul_left 4000 (Nat.le_trans (Nat.le_add_left _ _) hkR_bound)).trans
      (Nat.mul_div_le n_c 4000)
  have hn_mid_10_7 : 10 ^ 7 ≤ n_c - k_L - k_R := by
    have hk_le : 4000 * (k_L + k_R) ≤ 2 * n_c := by linarith only [hkL_4000, hkR_4000]
    have hadd_le : k_L + k_R ≤ n_c := by nlinarith only [hk_le]
    nlinarith only [hn_c, hk_le, hadd_le, show n_c - k_L - k_R + (k_L + k_R) = n_c by omega]
  have h40H : 40 * (h_L j_L + h_R j_R) < j_L.1 ∧ 40 * (h_L j_L + h_R j_R) < j_R.1 := by
    have h40L : 40 * h_L j_L ≤ n_c / 4000 := le_trans (Nat.le_add_right _ _) hkL_bound
    have h40R : 40 * h_R j_R ≤ n_c / 4000 := le_trans (Nat.le_add_right _ _) hkR_bound
    have h40_tot : 40 * (h_L j_L + h_R j_R) ≤ 2 * (n_c / 4000) := by
      rw [Nat.mul_add, two_mul]; exact Nat.add_le_add h40L h40R
    have hdiv_4000 := Nat.div_mul_le_self n_c 4000
    have h2_succ : n_c < 2 * (m + 1) := by
      dsimp only [m]; exact Nat.lt_mul_div_succ n_c (by norm_num)
    have h2_le : 2 * m ≤ n_c := by
      dsimp only [m]; rw [mul_comm]; exact Nat.div_mul_le_self n_c 2
    have hkL_le_div : k_L ≤ n_c / 4000 := (Nat.le_div_iff_mul_le (by norm_num)).mpr
      (by rw [mul_comm]; exact hkL_4000)
    have hkR_le_div : k_R ≤ n_c / 4000 := (Nat.le_div_iff_mul_le (by norm_num)).mpr
      (by rw [mul_comm]; exact hkR_4000)
    have hjL_eq : j_L.1 + k_L = m := by
      have : j_L.1 ≤ m := Nat.le_of_lt_succ j_L.2
      dsimp only [k_L]; omega
    have hjR_eq : j_R.1 + k_R = m_R := by
      have : j_R.1 ≤ m_R := Nat.le_of_lt_succ j_R.2
      dsimp only [k_R]; omega
    have hm_sub : m + m_R + 1 = n_c := by dsimp only [m, m_R]; omega
    constructor <;> nlinarith only [hn_c, h40_tot, hdiv_4000, h2_succ, h2_le, hkL_le_div,
      hkR_le_div, hjL_eq, hjR_eq, hm_sub]
  refine ⟨k_L, k_R, hkL_4000, hkR_4000, hn_mid_10_7,
    choose_no_cuts_mid_props hUV (by omega) (by dsimp only [m, m_R]; omega)
      j_L j_R rfl rfl h_L h_R (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hj_L_lt hj_R_lt h40H.1 h40H.2⟩

end Papers.arxiv_2210_07196
