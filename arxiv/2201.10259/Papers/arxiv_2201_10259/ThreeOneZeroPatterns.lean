module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Lu, Yiwei Zhang,
   "t-Deletion-s-Insertion-Burst Correcting Codes", arXiv:2201.10259,
   https://arxiv.org/abs/2201.10259, DOI: https://doi.org/10.1109/tit.2023.3289055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10259.ThreeOneTypes

import Mathlib.Tactic.Ring

/-!
# Zero-Centered `(3, 1)`-Burst Patterns (`000 → 1` and `010 → 1`)

This module formalizes Lemmas 6 and 7 of Lu and Zhang (Section 6) under standard Lean axioms,
proving that Construction 4 (`c31Code n a b c d`) corrects all `(3, 1)`-burst errors of patterns
`000 → 1` and `010 → 1`.

## Main declarations

* `c31Code_corrects_p000_1`: Lemma 6 (`lem:000-1`), covering all 5 cases and all 4 subcases of
  Case 5.
* `c31Code_corrects_p010_1`: Lemma 7 (`lem:010-1`), covering all 5 cases (including the
  odd/even coordinate-parity contradiction in Case 2 and Case 5) and all 4 subcases of Case 5.

## Source correspondence (`main.tex`, `arXiv:2201.10259`)

* Section 6 (, `main.tex:724-889`): Lemma 6 (,
  `main.tex:727-729`) and Lemma 7 (, `main.tex:819-821`).

## Formalization Notes

None for this module. Lemma 6 and Lemma 7 omit three of the four subcases in Case 5; all four
subcases (including `(L10, R01)` in Lemma 6 where `b = a + 1` yields difference `+2`) are proved
explicitly.
-/

public section

namespace Papers.arxiv_2201_10259

open InformationTheory.Coding

/-! ### Internal helpers for splicing and `prependZeroRunIdx` arithmetic -/

private lemma zmod2_val_cases (u : ZMod 2) : (u.val : ℤ) = 0 ∨ (u.val : ℤ) = 1 := by
  revert u; decide

private lemma ite_eq_self_z (u : ZMod 2) : (if u = u then (0 : ℤ) else 1) = 0 := by simp

private lemma ite_01_z : (if (0 : ZMod 2) = 1 then (0 : ℤ) else 1) = 1 := by decide

private lemma ite_10_z : (if (1 : ZMod 2) = 0 then (0 : ℤ) else 1) = 1 := by decide

private lemma ite_eq0_z (u : ZMod 2) :
    (if u = 0 then (0 : ℤ) else 1) = (u.val : ℤ) := by revert u; decide

private lemma ite_0eq_z (u : ZMod 2) :
    (if (0 : ZMod 2) = u then (0 : ℤ) else 1) = (u.val : ℤ) := by revert u; decide

private lemma ite_eq1_z (u : ZMod 2) :
    (if u = 1 then (0 : ℤ) else 1) = 1 - (u.val : ℤ) := by revert u; decide

private lemma ite_1eq_z (u : ZMod 2) :
    (if (1 : ZMod 2) = u then (0 : ℤ) else 1) = 1 - (u.val : ℤ) := by revert u; decide

private lemma eq_of_burstEdit_three_one_same_idx {n : ℕ} {x y : Fin n → ZMod 2} {i : ℕ}
    (hi : i + 3 ≤ n) {y₁ y₂ : ZMod 2}
    (hx0 : x ⟨i, by omega⟩ = y ⟨i, by omega⟩)
    (hx1 : x ⟨i + 1, by omega⟩ = y ⟨i + 1, by omega⟩)
    (hx2 : x ⟨i + 2, by omega⟩ = y ⟨i + 2, by omega⟩)
    (hburst : burstEdit (t := 3) x i ![y₁] = burstEdit (t := 3) y i ![y₂]) : x = y := by
  ext k
  rcases lt_or_ge k.1 i with hk | hk
  · have hq := congrFun hburst ⟨k.1, by omega⟩
    rw [burstEdit_apply_lt x i ![y₁] hi hk, burstEdit_apply_lt y i ![y₂] hi hk] at hq
    exact hq
  · rcases lt_or_ge k.1 (i + 3) with hk3 | hk3
    · have hk_cases : k.1 = i ∨ k.1 = i + 1 ∨ k.1 = i + 2 := by omega
      rcases hk_cases with h | h | h
      · have hfe : k = ⟨i, by omega⟩ := Fin.ext h
        rw [hfe]; exact hx0
      · have hfe : k = ⟨i + 1, by omega⟩ := Fin.ext h
        rw [hfe]; exact hx1
      · have hfe : k = ⟨i + 2, by omega⟩ := Fin.ext h
        rw [hfe]; exact hx2
    · have hq := congrFun hburst ⟨k.1 - 2, by omega⟩
      rw [burstEdit_apply_ge x i ![y₁] hi (by dsimp; omega),
        burstEdit_apply_ge y i ![y₂] hi (by dsimp; omega)] at hq
      simpa [Fin.ext_iff, show k.1 - 2 + 3 - 1 = k.1 by omega] using hq

private lemma rx_step {n : ℕ} (x : Fin n → ZMod 2) {k : ℕ} (hk : k < n) :
    (prependZeroRunIdx x (k + 1) : ℤ) =
      (prependZeroRunIdx x k : ℤ) + if prependZeroBit x k = x ⟨k, hk⟩ then 0 else 1 := by
  rw [prependZeroRunIdx_succ x hk, prependZeroBit_succ x hk]; push_cast; rfl

private lemma rx_step_at {n : ℕ} (x : Fin n → ZMod 2) {k m : ℕ} (hm : m = k + 1) (hk : k < n) :
    (prependZeroRunIdx x m : ℤ) =
      (prependZeroRunIdx x k : ℤ) + if prependZeroBit x k = x ⟨k, hk⟩ then 0 else 1 := by
  subst hm; exact rx_step x hk

private lemma prependZeroBit_of_pos {n : ℕ} (x : Fin n → ZMod 2) {k : ℕ}
    (hk0 : 0 < k) (hk : k ≤ n) : prependZeroBit x k = x ⟨k - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  exact prependZeroBit_succ x (by omega)

private lemma rsyn_sub_zmod_eq_zero {n : ℕ} {x y : Fin n → ZMod 2}
    (hrs : (runSyndrome (prependZero x) : ZMod (4 * n)) =
      (runSyndrome (prependZero y) : ZMod (4 * n))) :
    (((runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) : ℤ) :
      ZMod (4 * n)) = 0 := by
  push_cast; exact sub_eq_zero.mpr hrs

private lemma runCount_sub_eq_of_abs_lt_five {n m : ℕ} {x y : Fin n → ZMod 2}
    (z : Fin m → ZMod 2)
    (hrc : ((List.ofFn x).runCount : ZMod 5) = ((List.ofFn y).runCount : ZMod 5))
    (hlt : |((List.ofFn x).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) -
      (((List.ofFn y).runCount : ℤ) - ((List.ofFn z).runCount : ℤ))| < 5) :
    ((List.ofFn x).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) =
      ((List.ofFn y).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) := by
  have h5 : (((((List.ofFn x).runCount : ℤ) - ((List.ofFn z).runCount : ℤ)) -
      (((List.ofFn y).runCount : ℤ) - ((List.ofFn z).runCount : ℤ)) : ℤ) : ZMod 5) = 0 := by
    push_cast
    have : (((List.ofFn x).runCount : ZMod 5) - ((List.ofFn y).runCount : ZMod 5)) = 0 :=
      sub_eq_zero.mpr hrc
    linear_combination this
  rw [abs_lt] at hlt
  have h0 := (intCast_zmod_eq_zero_iff_eq_zero_of_abs_lt hlt.1 hlt.2).mp h5
  omega

private lemma runCount_sub_zero_z {n : ℕ} (hn : 4 ≤ n) (x : Fin n → ZMod 2) (y₁ : ZMod 2) :
    ((List.ofFn x).runCount : ℤ) -
      ((List.ofFn (burstEdit (t := 3) x 0 ![y₁])).runCount : ℤ) =
      (if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 0 else 1) +
        (if x ⟨1, by omega⟩ = x ⟨2, by omega⟩ then 0 else 1) +
        (if x ⟨2, by omega⟩ = x ⟨3, by omega⟩ then 0 else 1) -
        (if y₁ = x ⟨3, by omega⟩ then 0 else 1) := by
  have h := congrArg (Nat.cast (R := ℤ)) (runCount_burstEdit_three_one_zero hn x y₁)
  push_cast at h; omega

private lemma runCount_sub_end_z {n : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi0 : 0 < i)
    (hi : i + 3 = n) (y₁ : ZMod 2) :
    ((List.ofFn x).runCount : ℤ) -
      ((List.ofFn (burstEdit (t := 3) x i ![y₁])).runCount : ℤ) =
      (if x ⟨i - 1, by omega⟩ = x ⟨i, by omega⟩ then 0 else 1) +
        (if x ⟨i, by omega⟩ = x ⟨i + 1, by omega⟩ then 0 else 1) +
        (if x ⟨i + 1, by omega⟩ = x ⟨i + 2, by omega⟩ then 0 else 1) -
        (if x ⟨i - 1, by omega⟩ = y₁ then 0 else 1) := by
  have h := congrArg (Nat.cast (R := ℤ)) (runCount_burstEdit_three_one_end x hi0 hi y₁)
  push_cast at h; omega

private lemma runCount_sub_mid_z {n : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi0 : 0 < i)
    (hi : i + 3 < n) (y₁ : ZMod 2) :
    ((List.ofFn x).runCount : ℤ) -
      ((List.ofFn (burstEdit (t := 3) x i ![y₁])).runCount : ℤ) =
      (if x ⟨i - 1, by omega⟩ = x ⟨i, by omega⟩ then 0 else 1) +
        (if x ⟨i, by omega⟩ = x ⟨i + 1, by omega⟩ then 0 else 1) +
        (if x ⟨i + 1, by omega⟩ = x ⟨i + 2, by omega⟩ then 0 else 1) +
        (if x ⟨i + 2, by omega⟩ = x ⟨i + 3, by omega⟩ then 0 else 1) -
        (if x ⟨i - 1, by omega⟩ = y₁ then 0 else 1) -
        (if y₁ = x ⟨i + 3, by omega⟩ then 0 else 1) := by
  have h := congrArg (Nat.cast (R := ℤ)) (runCount_burstEdit_three_one_mid x hi0 hi y₁)
  push_cast at h; omega

/-! ### Lemma 6 (`lem:000-1`): `000 → 1` error correction -/

private lemma p000_1_lt_contradiction {n : ℕ} {x y : Fin n → ZMod 2}
    (hrs : (runSyndrome (prependZero x) : ZMod (4 * n)) =
      (runSyndrome (prependZero y) : ZMod (4 * n)))
    (hodd : (oddPosSum x : ZMod 4) = (oddPosSum y : ZMod 4))
    (heven : (evenPosSum x : ZMod 4) = (evenPosSum y : ZMod 4))
    (hrc : ((List.ofFn x).runCount : ZMod 5) = ((List.ofFn y).runCount : ZMod 5))
    {i j : ℕ} (hij : i < j) (hj : j + 3 ≤ n) {y₁ y₂ : ZMod 2}
    (hx_pat : x ⟨i, by omega⟩ = 0 ∧ x ⟨i + 1, by omega⟩ = 0 ∧ x ⟨i + 2, by omega⟩ = 0 ∧
      y₁ = 1)
    (hy_pat : y ⟨j, by omega⟩ = 0 ∧ y ⟨j + 1, by omega⟩ = 0 ∧ y ⟨j + 2, by omega⟩ = 0 ∧
      y₂ = 1)
    (hburst : burstEdit (t := 3) x i ![y₁] = burstEdit (t := 3) y j ![y₂]) : False := by
  rcases hx_pat with ⟨hx0, hx1, hx2, rfl⟩
  rcases hy_pat with ⟨hy0, hy1, hy2, rfl⟩
  obtain ⟨hpref, hyi, hmid, hxj2, hsuf⟩ := burstEdit_three_one_splice x y hij hj hburst
  obtain ⟨hpar, hij2⟩ := even_sub_of_splice_of_pattern x y hij hj hodd heven hpref hmid hsuf
    (by decide : (0 : ZMod 2) ≠ 1) hx0 hx2 hyi
  have hn5 : 5 ≤ n := by omega
  have hrs0 := rsyn_sub_zmod_eq_zero hrs
  have hsub := runSyndrome_prependZero_sub_eq x y hij2 hj hpref hmid hsuf
  have hb_lo : (prependZeroRunIdx x (i + 4) : ℤ) ≤ (prependZeroRunIdx x (j + 2) : ℤ) :=
    Int.ofNat_le.mpr (prependZeroRunIdx_monotone x (by omega) (by omega))
  have hb_hi : (prependZeroRunIdx x (j + 2) : ℤ) ≤
      (prependZeroRunIdx x (i + 4) : ℤ) + ((j - i - 2 : ℕ) : ℤ) := by
    have h := prependZeroRunIdx_sub_le x (a := i + 4) (b := j + 2) (by omega) (by omega)
    rw [show j + 2 - (i + 4) = j - i - 2 by omega] at h; exact_mod_cast h
  have hmid_sub := prependZeroRunIdx_mid_sub_eq x y hj hmid j (by omega) le_rfl
  have hxi3 : x ⟨i + 3, by omega⟩ = y ⟨i + 1, by omega⟩ := hmid (i + 1) le_rfl (by omega)
  have hxj1 : x ⟨j + 1, by omega⟩ = y ⟨j - 1, by omega⟩ :=
    (congrArg x (Fin.ext (by dsimp; omega))).trans (hmid (j - 1) (by omega) (by omega))
  have hrx_3 : (prependZeroRunIdx x (i + 3) : ℤ) = (prependZeroRunIdx x (i + 1) : ℤ) ∧
      (prependZeroRunIdx x (i + 2) : ℤ) = (prependZeroRunIdx x (i + 1) : ℤ) := by
    have h1 := rx_step_at x (k := i + 1) (m := i + 2) (by omega) (by omega)
    have h2 := rx_step_at x (k := i + 2) (m := i + 3) (by omega) (by omega)
    rw [prependZeroBit_succ x (k := i) (by omega), hx0, hx1, ite_eq_self_z] at h1
    rw [prependZeroBit_succ x (k := i + 1) (by omega), hx1, hx2, ite_eq_self_z] at h2
    exact ⟨by omega, by omega⟩
  have hrx_4 : (prependZeroRunIdx x (i + 4) : ℤ) =
      (prependZeroRunIdx x (i + 3) : ℤ) + ((x ⟨i + 3, by omega⟩).val : ℤ) := by
    have h := rx_step_at x (k := i + 3) (m := i + 4) (by omega) (by omega)
    rw [prependZeroBit_succ x (k := i + 2) (by omega), hx2, ite_0eq_z] at h; exact h
  have hry_2 : (prependZeroRunIdx y (i + 2) : ℤ) =
      (prependZeroRunIdx y (i + 1) : ℤ) + (1 - ((x ⟨i + 3, by omega⟩).val : ℤ)) := by
    have h := rx_step_at y (k := i + 1) (m := i + 2) (by omega) (by omega)
    rw [prependZeroBit_succ y (k := i) (by omega), hyi, ← hxi3, ite_1eq_z] at h; exact h
  have hry_13 : (prependZeroRunIdx y (j + 1) : ℤ) =
      (prependZeroRunIdx y j : ℤ) + ((y ⟨j - 1, by omega⟩).val : ℤ) ∧
      (prependZeroRunIdx y (j + 2) : ℤ) = (prependZeroRunIdx y (j + 1) : ℤ) ∧
      (prependZeroRunIdx y (j + 3) : ℤ) = (prependZeroRunIdx y (j + 1) : ℤ) := by
    have h1 := rx_step_at y (k := j) (m := j + 1) (by omega) (by omega)
    have h2 := rx_step_at y (k := j + 1) (m := j + 2) (by omega) (by omega)
    have h3 := rx_step_at y (k := j + 2) (m := j + 3) (by omega) (by omega)
    rw [prependZeroBit_of_pos y (by omega) (by omega), hy0, ite_eq0_z] at h1
    rw [prependZeroBit_succ y (k := j) (by omega), hy0, hy1, ite_eq_self_z] at h2
    rw [prependZeroBit_succ y (k := j + 1) (by omega), hy1, hy2, ite_eq_self_z] at h3
    exact ⟨h1, by omega, by omega⟩
  have hrx_j3 : (prependZeroRunIdx x (j + 3) : ℤ) =
      (prependZeroRunIdx x (j + 2) : ℤ) + (1 - ((y ⟨j - 1, by omega⟩).val : ℤ)) := by
    have h := rx_step_at x (k := j + 2) (m := j + 3) (by omega) (by omega)
    rw [prependZeroBit_succ x (k := j + 1) (by omega), hxj1, hxj2, ite_eq1_z] at h; exact h
  have hsuf_step : ∀ (hs : j + 3 < n),
      (prependZeroRunIdx x (j + 4) : ℤ) - (prependZeroRunIdx y (j + 4) : ℤ) =
        (prependZeroRunIdx x (j + 3) : ℤ) - (prependZeroRunIdx y (j + 3) : ℤ) +
          (1 - 2 * ((y ⟨j + 3, hs⟩).val : ℤ)) := fun hs ↦ by
    have hx4 := rx_step_at x (k := j + 3) (m := j + 4) (by omega) hs
    have hy4 := rx_step_at y (k := j + 3) (m := j + 4) (by omega) hs
    rw [prependZeroBit_succ x (k := j + 2) (by omega), hxj2, hsuf (j + 3) le_rfl hs,
      ite_1eq_z] at hx4
    rw [prependZeroBit_succ y (k := j + 2) (by omega), hy2, ite_0eq_z] at hy4
    omega
  set z := burstEdit (t := 3) x i ![1]
  have hz_y : burstEdit (t := 3) y j ![1] = z := hburst.symm
  have hrcx_bounds : -2 ≤ ((List.ofFn x).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ∧
      ((List.ofFn x).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ≤ 2 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have hz_x : burstEdit (t := 3) x 0 ![1] = z := rfl
      have h := runCount_sub_zero_z (by omega) x 1
      rw [hz_x, hx0, hx1, hx2, ite_eq_self_z, ite_0eq_z, ite_1eq_z] at h
      have := ZMod.val_lt (x ⟨3, by omega⟩); omega
    · have hz_x : burstEdit (t := 3) x i ![1] = z := rfl
      have h := runCount_sub_mid_z x hi0 (by omega) 1
      rw [hz_x, hx0, hx1, hx2, ite_eq0_z, ite_eq_self_z, ite_0eq_z, ite_eq1_z, ite_1eq_z] at h
      have := ZMod.val_lt (x ⟨i - 1, by omega⟩)
      have := ZMod.val_lt (x ⟨i + 3, by omega⟩); omega
  have hrcy_bounds : -2 ≤ ((List.ofFn y).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ∧
      ((List.ofFn y).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ≤ 2 := by
    rcases eq_or_lt_of_le hj with hje | hjl
    · have h := runCount_sub_end_z y (by omega) hje 1
      rw [hz_y, hy0, hy1, hy2, ite_eq0_z, ite_eq_self_z, ite_eq1_z] at h
      have := ZMod.val_lt (y ⟨j - 1, by omega⟩); omega
    · have h := runCount_sub_mid_z y (by omega) hjl 1
      rw [hz_y, hy0, hy1, hy2, ite_eq0_z, ite_eq_self_z, ite_0eq_z, ite_eq1_z, ite_1eq_z] at h
      have := ZMod.val_lt (y ⟨j - 1, by omega⟩)
      have := ZMod.val_lt (y ⟨j + 3, hjl⟩); omega
  have hrc_eq := runCount_sub_eq_of_abs_lt_five z hrc (by rw [abs_lt]; omega)
  set b : ℤ := (prependZeroRunIdx x (j + 2) : ℤ)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp only [Nat.zero_add, tsub_zero] at hsub hb_lo hb_hi hmid_sub hrx_3 hrx_4 hry_2
    have hrx0 := runCount_sub_zero_z (by omega) x 1
    have hz_x : burstEdit (t := 3) x 0 ![1] = z := rfl
    rw [hz_x, hx0, hx1, hx2, ite_eq_self_z, ite_0eq_z, ite_1eq_z] at hrx0
    have hrx_1 : (prependZeroRunIdx x 1 : ℤ) = 0 := by
      have h := rx_step_at x (k := 0) (m := 1) rfl (by omega)
      rw [prependZeroRunIdx_zero, prependZeroBit_zero, hx0, ite_eq_self_z] at h; omega
    have hry_1 : (prependZeroRunIdx y 1 : ℤ) = 1 := by
      have h := rx_step_at y (k := 0) (m := 1) rfl (by omega)
      rw [prependZeroRunIdx_zero, prependZeroBit_zero, hyi, ite_01_z] at h; omega
    rcases eq_or_lt_of_le hj with hje | hjl
    · have hry_e := runCount_sub_end_z y (by omega) hje 1
      rw [hz_y, hy0, hy1, hy2, ite_eq0_z, ite_eq_self_z, ite_eq1_z] at hry_e
      have hnot : ¬ j + 3 < n := by omega
      simp only [hnot, ↓reduceIte, mul_zero, add_zero] at hsub
      have hxy3 : ((y ⟨j - 1, by omega⟩).val : ℤ) = ((x ⟨3, by omega⟩).val : ℤ) := by omega
      rcases zmod2_val_cases (x ⟨3, by omega⟩) with hx3 | hx3
      · -- Case 2: Δ_r = 4 (-1)
        have hmd : (prependZeroRunIdx x 4 : ℤ) - (prependZeroRunIdx y 2 : ℤ) = -2 := by omega
        rw [hmd] at hsub hmid_sub
        have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
            -2 * b - 2 * (n : ℤ) + 2 := by
          have hj1 : ((j - 1 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
          rw [hj1] at hsub; omega
        rw [hdiff] at hrs0
        exact intCast_zmod_ne_zero_of_neg_lt (m := 4 * n) (by push_cast; omega) (by omega) hrs0
      · -- Case 1: Δ_r = 1 (+1)
        have hmd : (prependZeroRunIdx x 4 : ℤ) - (prependZeroRunIdx y 2 : ℤ) = 0 := by omega
        rw [hmd] at hsub hmid_sub
        have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
            -2 * b - 4 := by omega
        rw [hdiff] at hrs0
        exact intCast_zmod_ne_zero_of_neg_lt (m := 4 * n) (by push_cast; omega) (by omega) hrs0
    · have hry_m := runCount_sub_mid_z y (by omega) hjl 1
      rw [hz_y, hy0, hy1, hy2, ite_eq0_z, ite_eq_self_z, ite_0eq_z, ite_eq1_z, ite_1eq_z] at hry_m
      omega
  · have hrx_m := runCount_sub_mid_z x hi0 (by omega) 1
    have hz_x : burstEdit (t := 3) x i ![1] = z := rfl
    rw [hz_x, hx0, hx1, hx2, ite_eq0_z, ite_eq_self_z, ite_0eq_z, ite_eq1_z, ite_1eq_z] at hrx_m
    rcases eq_or_lt_of_le hj with hje | hjl
    · have hry_e := runCount_sub_end_z y (by omega) hje 1
      rw [hz_y, hy0, hy1, hy2, ite_eq0_z, ite_eq_self_z, ite_eq1_z] at hry_e
      omega
    · have hry_m := runCount_sub_mid_z y (by omega) hjl 1
      rw [hz_y, hy0, hy1, hy2, ite_eq0_z, ite_eq_self_z, ite_0eq_z, ite_eq1_z, ite_1eq_z] at hry_m
      have hym_lt : ((y ⟨j - 1, by omega⟩).val : ℤ) < 2 := Int.ofNat_lt.mpr (ZMod.val_lt _)
      have hyp_lt : ((y ⟨j + 3, hjl⟩).val : ℤ) < 2 := Int.ofNat_lt.mpr (ZMod.val_lt _)
      have hn7 : 7 ≤ n := by omega
      have hxyi : prependZeroRunIdx x i = prependZeroRunIdx y i :=
        prependZeroRunIdx_prefix_eq x y (by omega) hpref i le_rfl
      set a : ℤ := (prependZeroRunIdx x i : ℤ)
      have hya : (prependZeroRunIdx y i : ℤ) = a := congrArg Nat.cast hxyi.symm
      have hrx_1 : (prependZeroRunIdx x (i + 1) : ℤ) =
          a + ((x ⟨i - 1, by omega⟩).val : ℤ) := by
        have h := rx_step x (k := i) (by omega)
        rw [prependZeroBit_of_pos x hi0 (by omega), hx0, ite_eq0_z] at h; exact h
      have hry_1 : (prependZeroRunIdx y (i + 1) : ℤ) =
          a + (1 - ((x ⟨i - 1, by omega⟩).val : ℤ)) := by
        have h := rx_step y (k := i) (by omega)
        rw [prependZeroBit_of_pos y hi0 (by omega), ← hpref (i - 1) (by omega), hyi, hya,
          ite_eq1_z] at h; exact h
      have hsuf_eq := hsuf_step hjl
      have hsd0 : (prependZeroRunIdx x (j + 4) : ℤ) - (prependZeroRunIdx y (j + 4) : ℤ) = 0 := by
        omega
      simp only [hjl, ↓reduceIte, hsd0, mul_zero, add_zero] at hsub
      rcases zmod2_val_cases (x ⟨i - 1, by omega⟩) with hxm | hxm <;>
        rcases zmod2_val_cases (x ⟨i + 3, by omega⟩) with hxp | hxp
      · -- Case 3: Δ_r = 3 (-2), (0, 0) & (0, 0)
        have hmd : (prependZeroRunIdx x (i + 4) : ℤ) - (prependZeroRunIdx y (i + 2) : ℤ) = -2 := by
          omega
        rw [hmd] at hsub hmid_sub
        have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
            2 * (a - b) - 2 * ((j : ℤ) - i) - 4 := by
          have : ((j - i - 1 : ℕ) : ℤ) = (j : ℤ) - i - 1 := by omega
          rw [this] at hsub; omega
        rw [hdiff] at hrs0
        exact intCast_zmod_ne_zero_of_neg_lt (m := 4 * n) (by push_cast; omega) (by omega) hrs0
      · -- Case 5a/5b: Δ_r = 0, (0, 1)
        have hmd : (prependZeroRunIdx x (i + 4) : ℤ) - (prependZeroRunIdx y (i + 2) : ℤ) = 0 := by
          omega
        rw [hmd] at hsub hmid_sub
        rcases zmod2_val_cases (y ⟨j - 1, by omega⟩) with hym | hym
        · -- Case 5a: Δ_r = 0, (0, 1) & (0, 1)
          have hmod1 := prependZeroRunIdx_mod_two x (k := i + 4) (by omega)
          have hmod2 := prependZeroRunIdx_mod_two x (k := j + 2) (by omega)
          rw [prependZeroBit_succ x (k := i + 3) (by omega)] at hmod1
          rw [prependZeroBit_succ x (k := j + 1) (by omega), hxj1] at hmod2
          have hb_gt : a + 2 ≤ b := by omega
          have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
              2 * (a - b) := by omega
          rw [hdiff] at hrs0
          exact intCast_zmod_ne_zero_of_neg_lt (m := 4 * n) (by push_cast; omega) (by omega) hrs0
        · -- Case 5b: Δ_r = 0, (0, 1) & (1, 0)
          have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
              2 * (a - b) - 4 := by omega
          rw [hdiff] at hrs0
          exact intCast_zmod_ne_zero_of_neg_lt (m := 4 * n) (by push_cast; omega) (by omega) hrs0
      · -- Case 5c/5d: Δ_r = 0, (1, 0)
        have hmd : (prependZeroRunIdx x (i + 4) : ℤ) - (prependZeroRunIdx y (i + 2) : ℤ) = 0 := by
          omega
        rw [hmd] at hsub hmid_sub
        rcases zmod2_val_cases (y ⟨j - 1, by omega⟩) with hym | hym
        · -- Case 5c: Δ_r = 0, (1, 0) & (0, 1)
          have hmod1 := prependZeroRunIdx_mod_two x (k := i + 4) (by omega)
          have hmod2 := prependZeroRunIdx_mod_two x (k := j + 2) (by omega)
          rw [prependZeroBit_succ x (k := i + 3) (by omega)] at hmod1
          rw [prependZeroBit_succ x (k := j + 1) (by omega), hxj1] at hmod2
          have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
              2 * (a - b) + 4 := by omega
          rw [hdiff] at hrs0
          rcases eq_or_lt_of_le hb_lo with hbeq | hblt
          · exact intCast_zmod_ne_zero_of_pos_lt (m := 4 * n) (by omega)
              (by push_cast; omega) hrs0
          · have hb_ge3 : a + 3 ≤ b := by omega
            exact intCast_zmod_ne_zero_of_neg_lt (m := 4 * n) (by push_cast; omega)
              (by omega) hrs0
        · -- Case 5d: Δ_r = 0, (1, 0) & (1, 0)
          have hmod1 := prependZeroRunIdx_mod_two x (k := i + 4) (by omega)
          have hmod2 := prependZeroRunIdx_mod_two x (k := j + 2) (by omega)
          rw [prependZeroBit_succ x (k := i + 3) (by omega)] at hmod1
          rw [prependZeroBit_succ x (k := j + 1) (by omega), hxj1] at hmod2
          have hb_gt : a + 2 ≤ b := by omega
          have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
              2 * (a - b) := by omega
          rw [hdiff] at hrs0
          exact intCast_zmod_ne_zero_of_neg_lt (m := 4 * n) (by push_cast; omega) (by omega) hrs0
      · -- Case 4: Δ_r = 2 (+2), (1, 1) & (1, 1)
        have hmd : (prependZeroRunIdx x (i + 4) : ℤ) - (prependZeroRunIdx y (i + 2) : ℤ) = 2 := by
          omega
        rw [hmd] at hsub hmid_sub
        have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
            2 * (a - b) + 2 * ((j : ℤ) - i) + 4 := by
          have : ((j - i - 1 : ℕ) : ℤ) = (j : ℤ) - i - 1 := by omega
          rw [this] at hsub; omega
        rw [hdiff] at hrs0
        exact intCast_zmod_ne_zero_of_pos_lt (m := 4 * n) (by omega) (by push_cast; omega) hrs0

/-- Lemma 6 (`lem:000-1`): `c31Code n a b c d` corrects any `(3, 1)`-burst error of the form
`000 → 1`. -/
theorem c31Code_corrects_p000_1 {n : ℕ} {a : ZMod (4 * n)} {b c : ZMod 4} {d : ZMod 5}
    {x y : Fin n → ZMod 2} (hx : x ∈ c31Code n a b c d) (hy : y ∈ c31Code n a b c d)
    {i j : ℕ} (hi : i + 3 ≤ n) (hj : j + 3 ≤ n) {y₁ y₂ : ZMod 2}
    (hx_pat : x ⟨i, by omega⟩ = 0 ∧ x ⟨i + 1, by omega⟩ = 0 ∧ x ⟨i + 2, by omega⟩ = 0 ∧
      y₁ = 1)
    (hy_pat : y ⟨j, by omega⟩ = 0 ∧ y ⟨j + 1, by omega⟩ = 0 ∧ y ⟨j + 2, by omega⟩ = 0 ∧
      y₂ = 1)
    (hburst : burstEdit (t := 3) x i ![y₁] = burstEdit (t := 3) y j ![y₂]) : x = y := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [mem_c31Code_iff] at hx hy
    exact absurd (p000_1_lt_contradiction (hx.1.trans hy.1.symm) (hx.2.1.trans hy.2.1.symm)
      (hx.2.2.1.trans hy.2.2.1.symm) (hx.2.2.2.trans hy.2.2.2.symm) hij hj hx_pat hy_pat hburst)
      False.elim
  · exact eq_of_burstEdit_three_one_same_idx hi
      (hx_pat.1.trans hy_pat.1.symm) (hx_pat.2.1.trans hy_pat.2.1.symm)
      (hx_pat.2.2.1.trans hy_pat.2.2.1.symm) hburst
  · rw [mem_c31Code_iff] at hx hy
    exact absurd (p000_1_lt_contradiction (hy.1.trans hx.1.symm) (hy.2.1.trans hx.2.1.symm)
      (hy.2.2.1.trans hx.2.2.1.symm) (hy.2.2.2.trans hx.2.2.2.symm) hij hi hy_pat hx_pat
      hburst.symm) False.elim

/-! ### Lemma 7 (`lem:010-1`): `010 → 1` error correction -/

private lemma p010_1_lt_contradiction {n : ℕ} {x y : Fin n → ZMod 2}
    (hrs : (runSyndrome (prependZero x) : ZMod (4 * n)) =
      (runSyndrome (prependZero y) : ZMod (4 * n)))
    (hodd : (oddPosSum x : ZMod 4) = (oddPosSum y : ZMod 4))
    (heven : (evenPosSum x : ZMod 4) = (evenPosSum y : ZMod 4))
    (hrc : ((List.ofFn x).runCount : ZMod 5) = ((List.ofFn y).runCount : ZMod 5))
    {i j : ℕ} (hij : i < j) (hj : j + 3 ≤ n) {y₁ y₂ : ZMod 2}
    (hx_pat : x ⟨i, by omega⟩ = 0 ∧ x ⟨i + 1, by omega⟩ = 1 ∧ x ⟨i + 2, by omega⟩ = 0 ∧
      y₁ = 1)
    (hy_pat : y ⟨j, by omega⟩ = 0 ∧ y ⟨j + 1, by omega⟩ = 1 ∧ y ⟨j + 2, by omega⟩ = 0 ∧
      y₂ = 1)
    (hburst : burstEdit (t := 3) x i ![y₁] = burstEdit (t := 3) y j ![y₂]) : False := by
  rcases hx_pat with ⟨hx0, hx1, hx2, rfl⟩
  rcases hy_pat with ⟨hy0, hy1, hy2, rfl⟩
  obtain ⟨hpref, hyi, hmid, hxj2, hsuf⟩ := burstEdit_three_one_splice x y hij hj hburst
  obtain ⟨hpar, hij2⟩ := even_sub_of_splice_of_pattern x y hij hj hodd heven hpref hmid hsuf
    (by decide : (0 : ZMod 2) ≠ 1) hx0 hx2 hyi
  have hn5 : 5 ≤ n := by omega
  have hrs0 := rsyn_sub_zmod_eq_zero hrs
  have hsub := runSyndrome_prependZero_sub_eq x y hij2 hj hpref hmid hsuf
  have hb_lo : (prependZeroRunIdx x (i + 4) : ℤ) ≤ (prependZeroRunIdx x (j + 2) : ℤ) :=
    Int.ofNat_le.mpr (prependZeroRunIdx_monotone x (by omega) (by omega))
  have hb_hi : (prependZeroRunIdx x (j + 2) : ℤ) ≤
      (prependZeroRunIdx x (i + 4) : ℤ) + ((j - i - 2 : ℕ) : ℤ) := by
    have h := prependZeroRunIdx_sub_le x (a := i + 4) (b := j + 2) (by omega) (by omega)
    rw [show j + 2 - (i + 4) = j - i - 2 by omega] at h; exact_mod_cast h
  have hmid_sub := prependZeroRunIdx_mid_sub_eq x y hj hmid j (by omega) le_rfl
  have hxi3 : x ⟨i + 3, by omega⟩ = y ⟨i + 1, by omega⟩ := hmid (i + 1) le_rfl (by omega)
  have hxj1 : x ⟨j + 1, by omega⟩ = y ⟨j - 1, by omega⟩ :=
    (congrArg x (Fin.ext (by dsimp; omega))).trans (hmid (j - 1) (by omega) (by omega))
  have hrx_23 : (prependZeroRunIdx x (i + 2) : ℤ) = (prependZeroRunIdx x (i + 1) : ℤ) + 1 ∧
      (prependZeroRunIdx x (i + 3) : ℤ) = (prependZeroRunIdx x (i + 1) : ℤ) + 2 := by
    have h1 := rx_step_at x (k := i + 1) (m := i + 2) (by omega) (by omega)
    have h2 := rx_step_at x (k := i + 2) (m := i + 3) (by omega) (by omega)
    rw [prependZeroBit_succ x (k := i) (by omega), hx0, hx1, ite_01_z] at h1
    rw [prependZeroBit_succ x (k := i + 1) (by omega), hx1, hx2, ite_10_z] at h2
    exact ⟨h1, by omega⟩
  have hrx_4 : (prependZeroRunIdx x (i + 4) : ℤ) =
      (prependZeroRunIdx x (i + 3) : ℤ) + ((x ⟨i + 3, by omega⟩).val : ℤ) := by
    have h := rx_step_at x (k := i + 3) (m := i + 4) (by omega) (by omega)
    rw [prependZeroBit_succ x (k := i + 2) (by omega), hx2, ite_0eq_z] at h; exact h
  have hry_2 : (prependZeroRunIdx y (i + 2) : ℤ) =
      (prependZeroRunIdx y (i + 1) : ℤ) + (1 - ((x ⟨i + 3, by omega⟩).val : ℤ)) := by
    have h := rx_step_at y (k := i + 1) (m := i + 2) (by omega) (by omega)
    rw [prependZeroBit_succ y (k := i) (by omega), hyi, ← hxi3, ite_1eq_z] at h; exact h
  have hry_13 : (prependZeroRunIdx y (j + 1) : ℤ) =
      (prependZeroRunIdx y j : ℤ) + ((y ⟨j - 1, by omega⟩).val : ℤ) ∧
      (prependZeroRunIdx y (j + 2) : ℤ) = (prependZeroRunIdx y (j + 1) : ℤ) + 1 ∧
      (prependZeroRunIdx y (j + 3) : ℤ) = (prependZeroRunIdx y (j + 1) : ℤ) + 2 := by
    have h1 := rx_step_at y (k := j) (m := j + 1) (by omega) (by omega)
    have h2 := rx_step_at y (k := j + 1) (m := j + 2) (by omega) (by omega)
    have h3 := rx_step_at y (k := j + 2) (m := j + 3) (by omega) (by omega)
    rw [prependZeroBit_of_pos y (by omega) (by omega), hy0, ite_eq0_z] at h1
    rw [prependZeroBit_succ y (k := j) (by omega), hy0, hy1, ite_01_z] at h2
    rw [prependZeroBit_succ y (k := j + 1) (by omega), hy1, hy2, ite_10_z] at h3
    exact ⟨h1, h2, by omega⟩
  have hrx_j3 : (prependZeroRunIdx x (j + 3) : ℤ) =
      (prependZeroRunIdx x (j + 2) : ℤ) + (1 - ((y ⟨j - 1, by omega⟩).val : ℤ)) := by
    have h := rx_step_at x (k := j + 2) (m := j + 3) (by omega) (by omega)
    rw [prependZeroBit_succ x (k := j + 1) (by omega), hxj1, hxj2, ite_eq1_z] at h; exact h
  have hsuf_step : ∀ (hs : j + 3 < n),
      (prependZeroRunIdx x (j + 4) : ℤ) - (prependZeroRunIdx y (j + 4) : ℤ) =
        (prependZeroRunIdx x (j + 3) : ℤ) - (prependZeroRunIdx y (j + 3) : ℤ) +
          (1 - 2 * ((y ⟨j + 3, hs⟩).val : ℤ)) := fun hs ↦ by
    have hx4 := rx_step_at x (k := j + 3) (m := j + 4) (by omega) hs
    have hy4 := rx_step_at y (k := j + 3) (m := j + 4) (by omega) hs
    rw [prependZeroBit_succ x (k := j + 2) (by omega), hxj2, hsuf (j + 3) le_rfl hs,
      ite_1eq_z] at hx4
    rw [prependZeroBit_succ y (k := j + 2) (by omega), hy2, ite_0eq_z] at hy4
    omega
  set z := burstEdit (t := 3) x i ![1]
  have hz_y : burstEdit (t := 3) y j ![1] = z := hburst.symm
  have hrcx_bounds : 0 ≤ ((List.ofFn x).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ∧
      ((List.ofFn x).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ≤ 4 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have hz_x : burstEdit (t := 3) x 0 ![1] = z := rfl
      have h := runCount_sub_zero_z (by omega) x 1
      rw [hz_x, hx0, hx1, hx2, ite_01_z, ite_10_z, ite_0eq_z, ite_1eq_z] at h
      have := ZMod.val_lt (x ⟨3, by omega⟩); omega
    · have hz_x : burstEdit (t := 3) x i ![1] = z := rfl
      have h := runCount_sub_mid_z x hi0 (by omega) 1
      rw [hz_x, hx0, hx1, hx2, ite_eq0_z, ite_01_z, ite_10_z, ite_0eq_z, ite_eq1_z,
        ite_1eq_z] at h
      have := ZMod.val_lt (x ⟨i - 1, by omega⟩)
      have := ZMod.val_lt (x ⟨i + 3, by omega⟩); omega
  have hrcy_bounds : 0 ≤ ((List.ofFn y).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ∧
      ((List.ofFn y).runCount : ℤ) - ((List.ofFn z).runCount : ℤ) ≤ 4 := by
    rcases eq_or_lt_of_le hj with hje | hjl
    · have h := runCount_sub_end_z y (by omega) hje 1
      rw [hz_y, hy0, hy1, hy2, ite_eq0_z, ite_01_z, ite_10_z, ite_eq1_z] at h
      have := ZMod.val_lt (y ⟨j - 1, by omega⟩); omega
    · have h := runCount_sub_mid_z y (by omega) hjl 1
      rw [hz_y, hy0, hy1, hy2, ite_eq0_z, ite_01_z, ite_10_z, ite_0eq_z, ite_eq1_z,
        ite_1eq_z] at h
      have := ZMod.val_lt (y ⟨j - 1, by omega⟩)
      have := ZMod.val_lt (y ⟨j + 3, hjl⟩); omega
  have hrc_eq := runCount_sub_eq_of_abs_lt_five z hrc (by rw [abs_lt]; omega)
  set b : ℤ := (prependZeroRunIdx x (j + 2) : ℤ)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp only [Nat.zero_add, tsub_zero] at hsub hb_lo hb_hi hmid_sub hrx_23 hrx_4 hry_2
    have hrx0 := runCount_sub_zero_z (by omega) x 1
    have hz_x : burstEdit (t := 3) x 0 ![1] = z := rfl
    rw [hz_x, hx0, hx1, hx2, ite_01_z, ite_10_z, ite_0eq_z, ite_1eq_z] at hrx0
    have hrx_1 : (prependZeroRunIdx x 1 : ℤ) = 0 := by
      have h := rx_step_at x (k := 0) (m := 1) rfl (by omega)
      rw [prependZeroRunIdx_zero, prependZeroBit_zero, hx0, ite_eq_self_z] at h; omega
    have hry_1 : (prependZeroRunIdx y 1 : ℤ) = 1 := by
      have h := rx_step_at y (k := 0) (m := 1) rfl (by omega)
      rw [prependZeroRunIdx_zero, prependZeroBit_zero, hyi, ite_01_z] at h; omega
    rcases eq_or_lt_of_le hj with hje | hjl
    · have hry_e := runCount_sub_end_z y (by omega) hje 1
      rw [hz_y, hy0, hy1, hy2, ite_eq0_z, ite_01_z, ite_10_z, ite_eq1_z] at hry_e
      have hnot : ¬ j + 3 < n := by omega
      simp only [hnot, ↓reduceIte, mul_zero, add_zero] at hsub
      have hxy3 : ((y ⟨j - 1, by omega⟩).val : ℤ) = ((x ⟨3, by omega⟩).val : ℤ) := by omega
      rcases zmod2_val_cases (x ⟨3, by omega⟩) with hx3 | hx3
      · -- Case 1: Δ_r = 1
        have hmd : (prependZeroRunIdx x 4 : ℤ) - (prependZeroRunIdx y 2 : ℤ) = 0 := by omega
        rw [hmd] at hsub hmid_sub
        have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
            -2 * b := by omega
        rw [hdiff] at hrs0
        exact intCast_zmod_ne_zero_of_neg_lt (m := 4 * n) (by push_cast; omega) (by omega) hrs0
      · -- Case 2: Δ_r = 3 (odd/even coordinate parity contradiction!)
        have hmd : (prependZeroRunIdx x 4 : ℤ) - (prependZeroRunIdx y 2 : ℤ) = 2 := by omega
        rw [hmd] at hsub hmid_sub
        have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
            2 * (n : ℤ) - 2 * b - 6 := by
          have : ((j - 1 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
          rw [this] at hsub; omega
        have hmod_b := prependZeroRunIdx_mod_two x (k := j + 2) (by omega)
        rw [prependZeroBit_succ x (k := j + 1) (by omega), hxj1] at hmod_b
        have hne0 : 2 * (n : ℤ) - 2 * b - 6 ≠ 0 := by omega
        rw [hdiff] at hrs0
        exact hne0 ((intCast_zmod_eq_zero_iff_eq_zero_of_abs_lt (m := 4 * n)
          (by push_cast; omega) (by push_cast; omega)).mp hrs0)
    · have hry_m := runCount_sub_mid_z y (by omega) hjl 1
      rw [hz_y, hy0, hy1, hy2, ite_eq0_z, ite_01_z, ite_10_z, ite_0eq_z, ite_eq1_z,
        ite_1eq_z] at hry_m
      omega
  · have hrx_m := runCount_sub_mid_z x hi0 (by omega) 1
    have hz_x : burstEdit (t := 3) x i ![1] = z := rfl
    rw [hz_x, hx0, hx1, hx2, ite_eq0_z, ite_01_z, ite_10_z, ite_0eq_z, ite_eq1_z,
      ite_1eq_z] at hrx_m
    rcases eq_or_lt_of_le hj with hje | hjl
    · have hry_e := runCount_sub_end_z y (by omega) hje 1
      rw [hz_y, hy0, hy1, hy2, ite_eq0_z, ite_01_z, ite_10_z, ite_eq1_z] at hry_e
      omega
    · have hry_m := runCount_sub_mid_z y (by omega) hjl 1
      rw [hz_y, hy0, hy1, hy2, ite_eq0_z, ite_01_z, ite_10_z, ite_0eq_z, ite_eq1_z,
        ite_1eq_z] at hry_m
      have hym_lt : ((y ⟨j - 1, by omega⟩).val : ℤ) < 2 := Int.ofNat_lt.mpr (ZMod.val_lt _)
      have hyp_lt : ((y ⟨j + 3, hjl⟩).val : ℤ) < 2 := Int.ofNat_lt.mpr (ZMod.val_lt _)
      have hn7 : 7 ≤ n := by omega
      have hxyi : prependZeroRunIdx x i = prependZeroRunIdx y i :=
        prependZeroRunIdx_prefix_eq x y (by omega) hpref i le_rfl
      set a : ℤ := (prependZeroRunIdx x i : ℤ)
      have hya : (prependZeroRunIdx y i : ℤ) = a := congrArg Nat.cast hxyi.symm
      have hrx_1 : (prependZeroRunIdx x (i + 1) : ℤ) =
          a + ((x ⟨i - 1, by omega⟩).val : ℤ) := by
        have h := rx_step x (k := i) (by omega)
        rw [prependZeroBit_of_pos x hi0 (by omega), hx0, ite_eq0_z] at h; exact h
      have hry_1 : (prependZeroRunIdx y (i + 1) : ℤ) =
          a + (1 - ((x ⟨i - 1, by omega⟩).val : ℤ)) := by
        have h := rx_step y (k := i) (by omega)
        rw [prependZeroBit_of_pos y hi0 (by omega), ← hpref (i - 1) (by omega), hyi, hya,
          ite_eq1_z] at h; exact h
      have hsuf_eq := hsuf_step hjl
      have hsd0 : (prependZeroRunIdx x (j + 4) : ℤ) - (prependZeroRunIdx y (j + 4) : ℤ) = 0 := by
        omega
      simp only [hjl, ↓reduceIte, hsd0, mul_zero, add_zero] at hsub
      rcases zmod2_val_cases (x ⟨i - 1, by omega⟩) with hxm | hxm <;>
        rcases zmod2_val_cases (x ⟨i + 3, by omega⟩) with hxp | hxp
      · -- Case 3: Δ_r = 0, (0, 0) & (0, 0)
        have hmd : (prependZeroRunIdx x (i + 4) : ℤ) - (prependZeroRunIdx y (i + 2) : ℤ) = 0 := by
          omega
        rw [hmd] at hsub hmid_sub
        have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
            2 * (a - b) := by omega
        rw [hdiff] at hrs0
        exact intCast_zmod_ne_zero_of_neg_lt (m := 4 * n) (by push_cast; omega) (by omega) hrs0
      · -- Case 5a/5b: Δ_r = 2, (0, 1)
        have hmd : (prependZeroRunIdx x (i + 4) : ℤ) - (prependZeroRunIdx y (i + 2) : ℤ) = 2 := by
          omega
        rw [hmd] at hsub hmid_sub
        rcases zmod2_val_cases (y ⟨j - 1, by omega⟩) with hym | hym
        · -- Case 5a: Δ_r = 2, (0, 1) & (0, 1)
          have hmod1 := prependZeroRunIdx_mod_two x (k := i + 4) (by omega)
          have hmod2 := prependZeroRunIdx_mod_two x (k := j + 2) (by omega)
          rw [prependZeroBit_succ x (k := i + 3) (by omega)] at hmod1
          rw [prependZeroBit_succ x (k := j + 1) (by omega), hxj1] at hmod2
          have hb_ge4 : a + 4 ≤ b := by omega
          have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
              2 * (a - b) + 2 * ((j : ℤ) - i) + 4 := by
            have : ((j - i - 1 : ℕ) : ℤ) = (j : ℤ) - i - 1 := by omega
            rw [this] at hsub; omega
          rw [hdiff] at hrs0
          exact intCast_zmod_ne_zero_of_pos_lt (m := 4 * n) (by omega)
            (by push_cast; omega) hrs0
        · -- Case 5b: Δ_r = 2, (0, 1) & (1, 0) (odd/even parity contradiction!)
          have hmod_a := prependZeroRunIdx_mod_two x (k := i) (by omega)
          have hmod_b := prependZeroRunIdx_mod_two x (k := j + 2) (by omega)
          rw [prependZeroBit_of_pos x hi0 (by omega)] at hmod_a
          rw [prependZeroBit_succ x (k := j + 1) (by omega), hxj1] at hmod_b
          have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
              2 * (a - b) + 2 * ((j : ℤ) - i) := by
            have : ((j - i - 1 : ℕ) : ℤ) = (j : ℤ) - i - 1 := by omega
            rw [this] at hsub; omega
          have hne0 : 2 * (a - b) + 2 * ((j : ℤ) - i) ≠ 0 := by omega
          rw [hdiff] at hrs0
          exact hne0 ((intCast_zmod_eq_zero_iff_eq_zero_of_abs_lt (m := 4 * n)
            (by push_cast; omega) (by push_cast; omega)).mp hrs0)
      · -- Case 5c/5d: Δ_r = 2, (1, 0)
        have hmd : (prependZeroRunIdx x (i + 4) : ℤ) - (prependZeroRunIdx y (i + 2) : ℤ) = 2 := by
          omega
        rw [hmd] at hsub hmid_sub
        rcases zmod2_val_cases (y ⟨j - 1, by omega⟩) with hym | hym
        · -- Case 5c: Δ_r = 2, (1, 0) & (0, 1)
          have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
              2 * (a - b) + 2 * ((j : ℤ) - i) + 8 := by
            have : ((j - i - 1 : ℕ) : ℤ) = (j : ℤ) - i - 1 := by omega
            rw [this] at hsub; omega
          rw [hdiff] at hrs0
          exact intCast_zmod_ne_zero_of_pos_lt (m := 4 * n) (by omega)
            (by push_cast; omega) hrs0
        · -- Case 5d: Δ_r = 2, (1, 0) & (1, 0)
          have hmod1 := prependZeroRunIdx_mod_two x (k := i + 4) (by omega)
          have hmod2 := prependZeroRunIdx_mod_two x (k := j + 2) (by omega)
          rw [prependZeroBit_succ x (k := i + 3) (by omega)] at hmod1
          rw [prependZeroBit_succ x (k := j + 1) (by omega), hxj1] at hmod2
          have hb_ge4 : a + 4 ≤ b := by omega
          have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
              2 * (a - b) + 2 * ((j : ℤ) - i) + 4 := by
            have : ((j - i - 1 : ℕ) : ℤ) = (j : ℤ) - i - 1 := by omega
            rw [this] at hsub; omega
          rw [hdiff] at hrs0
          exact intCast_zmod_ne_zero_of_pos_lt (m := 4 * n) (by omega)
            (by push_cast; omega) hrs0
      · -- Case 4: Δ_r = 4, (1, 1) & (1, 1)
        have hmd : (prependZeroRunIdx x (i + 4) : ℤ) - (prependZeroRunIdx y (i + 2) : ℤ) = 4 := by
          omega
        rw [hmd] at hsub hmid_sub
        have hdiff : (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
            2 * (a - b) + 4 * ((j : ℤ) - i) + 8 := by
          have : ((j - i - 1 : ℕ) : ℤ) = (j : ℤ) - i - 1 := by omega
          rw [this] at hsub; omega
        rw [hdiff] at hrs0
        exact intCast_zmod_ne_zero_of_pos_lt (m := 4 * n) (by omega) (by push_cast; omega) hrs0

/-- Lemma 7 (`lem:010-1`): `c31Code n a b c d` corrects any `(3, 1)`-burst error of the form
`010 → 1`. -/
theorem c31Code_corrects_p010_1 {n : ℕ} {a : ZMod (4 * n)} {b c : ZMod 4} {d : ZMod 5}
    {x y : Fin n → ZMod 2} (hx : x ∈ c31Code n a b c d) (hy : y ∈ c31Code n a b c d)
    {i j : ℕ} (hi : i + 3 ≤ n) (hj : j + 3 ≤ n) {y₁ y₂ : ZMod 2}
    (hx_pat : x ⟨i, by omega⟩ = 0 ∧ x ⟨i + 1, by omega⟩ = 1 ∧ x ⟨i + 2, by omega⟩ = 0 ∧
      y₁ = 1)
    (hy_pat : y ⟨j, by omega⟩ = 0 ∧ y ⟨j + 1, by omega⟩ = 1 ∧ y ⟨j + 2, by omega⟩ = 0 ∧
      y₂ = 1)
    (hburst : burstEdit (t := 3) x i ![y₁] = burstEdit (t := 3) y j ![y₂]) : x = y := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [mem_c31Code_iff] at hx hy
    exact absurd (p010_1_lt_contradiction (hx.1.trans hy.1.symm) (hx.2.1.trans hy.2.1.symm)
      (hx.2.2.1.trans hy.2.2.1.symm) (hx.2.2.2.trans hy.2.2.2.symm) hij hj hx_pat hy_pat hburst)
      False.elim
  · exact eq_of_burstEdit_three_one_same_idx hi
      (hx_pat.1.trans hy_pat.1.symm) (hx_pat.2.1.trans hy_pat.2.1.symm)
      (hx_pat.2.2.1.trans hy_pat.2.2.1.symm) hburst
  · rw [mem_c31Code_iff] at hx hy
    exact absurd (p010_1_lt_contradiction (hy.1.trans hx.1.symm) (hy.2.1.trans hx.2.1.symm)
      (hy.2.2.1.trans hx.2.2.1.symm) (hy.2.2.2.trans hx.2.2.2.symm) hij hi hy_pat hx_pat
      hburst.symm) False.elim

end Papers.arxiv_2201_10259
