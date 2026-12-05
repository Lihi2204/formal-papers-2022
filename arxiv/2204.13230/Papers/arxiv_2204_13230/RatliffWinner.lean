module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Saari, "Connecting Arrow's Theorem,
   voting theory, and the traveling salesperson problem", arXiv:2204.13230,
   https://arxiv.org/abs/2204.13230. Original paper copyright (c) 2022 Donald Saari, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13230.Dodgson
public import Papers.arxiv_2204_13230.KemenyBorda

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ratliff's Paradox Part 1: Dodgson Winner at Any Kemeny Rank

This module formalizes Part 1 of Ratliff's theorem on the divergence between Dodgson winners and
Kemeny-optimal rankings: for any $n \ge 4$ candidates and any prescribed rank
$r \in \mathrm{Fin}\ n$, there exists a concrete voter preference profile whose unique Dodgson
winner sits at 0-indexed rank `r` in the unique Kemeny-optimal ranking, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2204_13230.ratliffWinnerVec`,
  `Papers.arxiv_2204_13230.exists_profile_ratliffWinnerVec`:
  skew-symmetric integer pairwise difference vector placing candidate `r` as unique Dodgson
  winner and `Equiv.refl (Fin n)` as unique Kemeny-optimal ranking, with McGarvey realizability.
* `Papers.arxiv_2204_13230.isUniqueDodgsonWinner_ratliffWinnerVec`:
  proof that `r` is the unique Dodgson winner of `ratliffWinnerVec n r` for $n \ge 4$.
* `Papers.arxiv_2204_13230.ratliffInversionSum`,
  `Papers.arxiv_2204_13230.kemenyScore_refl_sub_eq_two_mul_ratliffInversionSum`,
  `Papers.arxiv_2204_13230.ratliffInversionSum_pos_of_ne_refl`,
  `Papers.arxiv_2204_13230.isUniqueKemenyOptimal_ratliffWinnerVec`:
  inversion-sum identity relative to `Equiv.refl (Fin n)` and proof that `Equiv.refl (Fin n)`
  is the unique Kemeny-optimal ranking for `ratliffWinnerVec n r`.
* `Papers.arxiv_2204_13230.ratliff_winner_paradox_part1`:
  Part 1 of Ratliff's paradox placing the unique Dodgson winner at any prescribed rank of the
  unique Kemeny-optimal ranking.

## Source correspondence

* Section 2 (`main.tex`, `arXiv:2204.13230`, ,
  Part 1, lines 198–203):
  `ratliffWinnerVec`, `isUniqueDodgsonWinner_ratliffWinnerVec`,
  `isUniqueKemenyOptimal_ratliffWinnerVec`, `ratliff_winner_paradox_part1`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2204_13230

/-! ### 1. Ratliff Winner Vector and McGarvey Realizability -/

private def ratliffUpperNat (n r i j : ℕ) : ℤ :=
  let M : ℤ := 10 * (n : ℤ)
  if r = 0 then 1
  else if r = 1 then if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = n - 1 then -2 else M
  else if r = 2 then
    if i = 0 ∧ j = 2 then -1 else if i = 0 ∧ j = 3 then -2 else if i = 1 ∧ j = 2 then 2 else M
  else if i = 0 ∧ j = r then -(2 * (r : ℤ) - 3) else if 1 ≤ i ∧ i < r ∧ j = r then 2 else M

private theorem ratliffUpperNat_zero (n i j : ℕ) : ratliffUpperNat n 0 i j = 1 := rfl

private theorem ratliffUpperNat_one (n i j : ℕ) :
    ratliffUpperNat n 1 i j =
      if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = n - 1 then -2 else 10 * (n : ℤ) := by
  simp [ratliffUpperNat]

private theorem ratliffUpperNat_two (n i j : ℕ) :
    ratliffUpperNat n 2 i j =
      if i = 0 ∧ j = 2 then -1
      else if i = 0 ∧ j = 3 then -2
      else if i = 1 ∧ j = 2 then 2 else 10 * (n : ℤ) := by
  simp [ratliffUpperNat]

private theorem ratliffUpperNat_ge_three (n : ℕ) {r : ℕ} (hr : 3 ≤ r) (i j : ℕ) :
    ratliffUpperNat n r i j =
      if i = 0 ∧ j = r then -(2 * (r : ℤ) - 3)
      else if 1 ≤ i ∧ i < r ∧ j = r then 2 else 10 * (n : ℤ) := by
  dsimp only [ratliffUpperNat]
  split_ifs <;> first | rfl | omega

private def ratliffWinnerInt (n : ℕ) (r i j : Fin n) : ℤ :=
  if i < j then ratliffUpperNat n r.1 i.1 j.1
  else if j < i then -ratliffUpperNat n r.1 j.1 i.1
  else 0

private theorem ratliffWinnerInt_swap (n : ℕ) (r i j : Fin n) :
    ratliffWinnerInt n r j i = -ratliffWinnerInt n r i j := by
  dsimp only [ratliffWinnerInt]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h1 : ¬(j < i) := lt_asymm hij
    simp [hij, h1]
  · simp
  · have h1 : ¬(i < j) := lt_asymm hji
    simp [hji, h1]

/-- Integer skew-symmetric pairwise vector in $\mathbb{R}_A^{\binom{n}{2}}$ whose unique
Dodgson winner is `r` while the identity ranking `Equiv.refl (Fin n)` is uniquely Kemeny
optimal. -/
def ratliffWinnerVec (n : ℕ) (r : Fin n) : AsymPairSpace n :=
  ofSkewFun (fun i j => (ratliffWinnerInt n r i j : ℝ))
    (fun i j => by exact_mod_cast ratliffWinnerInt_swap n r i j)

private theorem asymEntry_ratliffWinnerVec_lt {n : ℕ} (r : Fin n) {i j : Fin n}
    (hij : i < j) :
    asymEntry (ratliffWinnerVec n r) i j = (ratliffUpperNat n r.1 i.1 j.1 : ℝ) := by
  dsimp only [ratliffWinnerVec]
  rw [asymEntry_ofSkewFun, ratliffWinnerInt]
  simp [hij]

private theorem asymEntry_ratliffWinnerVec_gt {n : ℕ} (r : Fin n) {i j : Fin n}
    (hji : j < i) :
    asymEntry (ratliffWinnerVec n r) i j = -(ratliffUpperNat n r.1 j.1 i.1 : ℝ) := by
  rw [asymEntry_swap, asymEntry_ratliffWinnerVec_lt r hji]

/-- Every `ratliffWinnerVec n r` is realized by a concrete voter profile. -/
theorem exists_profile_ratliffWinnerVec (n : ℕ) (r : Fin n) :
    ∃ (N : ℕ) (P : Profile N n), profilePairVec P = ratliffWinnerVec n r :=
  exists_profile_profilePairVec_eq_of_int (ratliffWinnerVec n r) fun p =>
    ⟨ratliffUpperNat n r.1 p.1.1.1 p.1.2.1, by
      rw [← asymEntry_of_lt (ratliffWinnerVec n r) p.2, asymEntry_ratliffWinnerVec_lt r p.2]⟩

/-! ### 2. Uniqueness of the Dodgson Winner `r` -/

private theorem dodgsonSqDist_single_ge {n : ℕ} (d : AsymPairSpace n) {k j : Fin n}
    (hkj : j ≠ k) {v : ℝ} (hv : 0 ≤ v) (hle : asymEntry d k j ≤ -v) :
    v ^ 2 ≤ dodgsonSqDist d k := by
  rw [dodgsonSqDist_def]
  have hmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ j⟩
  have hterm : v ^ 2 ≤ (max 0 (-asymEntry d k j)) ^ 2 := by
    rw [max_eq_right (by linarith : 0 ≤ -asymEntry d k j)]
    exact pow_le_pow_left₀ hv (by linarith) 2
  have hsum : (max 0 (-asymEntry d k j)) ^ 2 ≤
      ∑ x ∈ Finset.univ.erase k, (max 0 (-asymEntry d k x)) ^ 2 :=
    Finset.single_le_sum (f := fun x => (max 0 (-asymEntry d k x)) ^ 2)
      (fun _ _ => sq_nonneg _) hmem
  linarith

private theorem dodgsonSqDist_ratliffWinnerVec_winner {n : ℕ} (hn : 4 ≤ n) (r : Fin n) :
    dodgsonSqDist (ratliffWinnerVec n r) r =
      if r.1 = 0 then 0 else if r.1 = 1 then 1 else if r.1 = 2 then 4
      else 4 * ((r.1 : ℝ) - 1) := by
  rw [dodgsonSqDist_def]
  have hn0 : (0 : ℝ) ≤ 10 * (n : ℝ) := by positivity
  by_cases hr0 : r.1 = 0
  · rw [ite_eq_left_iff.mpr fun h => absurd hr0 h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hrj : r < j := Fin.lt_def.mpr (by
      have hne : j.1 ≠ r.1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h); omega)
    rw [asymEntry_ratliffWinnerVec_lt r hrj, hr0, ratliffUpperNat_zero]
    norm_num
  · by_cases hr1 : r.1 = 1
    · have hval : (if r.1 = 0 then (0 : ℝ) else if r.1 = 1 then 1 else if r.1 = 2 then 4
          else 4 * ((r.1 : ℝ) - 1)) = 1 := by simp [hr1]
      rw [hval]
      let z0 : Fin n := ⟨0, by omega⟩
      have hzmem : z0 ∈ Finset.univ.erase r := Finset.mem_erase.mpr
        ⟨fun h => by have := congrArg Fin.val h; dsimp [z0] at this; omega, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hzmem]
      have hother : ∑ x ∈ (Finset.univ.erase r).erase z0,
          (max 0 (-asymEntry (ratliffWinnerVec n r) r x)) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx0 : x.1 ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
        have hxr : x.1 ≠ 1 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext (by omega))
        rw [asymEntry_ratliffWinnerVec_lt r (Fin.lt_def.mpr (by omega)), hr1, ratliffUpperNat_one]
        simp only [Nat.one_ne_zero, false_and, ↓reduceIte]
        rw [max_eq_left (by push_cast; linarith), sq, mul_zero]
      rw [hother, add_zero,
        asymEntry_ratliffWinnerVec_gt r (Fin.lt_def.mpr (by dsimp [z0]; omega)),
        hr1, ratliffUpperNat_one]
      simp [z0]
    · by_cases hr2 : r.1 = 2
      · have hval : (if r.1 = 0 then (0 : ℝ) else if r.1 = 1 then 1 else if r.1 = 2 then 4
            else 4 * ((r.1 : ℝ) - 1)) = 4 := by simp [hr2]
        rw [hval]
        let z1 : Fin n := ⟨1, by omega⟩
        have h1mem : z1 ∈ Finset.univ.erase r := Finset.mem_erase.mpr
          ⟨fun h => by have := congrArg Fin.val h; dsimp [z1] at this; omega, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ h1mem]
        have hother : ∑ x ∈ (Finset.univ.erase r).erase z1,
            (max 0 (-asymEntry (ratliffWinnerVec n r) r x)) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hx1 : x.1 ≠ 1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
          have hxr : x.1 ≠ 2 := fun h =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext (by omega))
          by_cases hx0 : x.1 = 0
          · rw [asymEntry_ratliffWinnerVec_gt r (Fin.lt_def.mpr (by omega)), hr2,
              ratliffUpperNat_two]
            simp [hx0]
          · rw [asymEntry_ratliffWinnerVec_lt r (Fin.lt_def.mpr (by omega)), hr2,
              ratliffUpperNat_two]
            simp only [OfNat.ofNat_ne_zero, false_and, ↓reduceIte,
              show ¬(2 = 1 ∧ x.1 = 2) by omega]
            rw [max_eq_left (by push_cast; linarith), sq, mul_zero]
        rw [hother, add_zero,
          asymEntry_ratliffWinnerVec_gt r (Fin.lt_def.mpr (by dsimp [z1]; omega)),
          hr2, ratliffUpperNat_two]
        norm_num [z1]
      · have hr3 : 3 ≤ r.1 := by omega
        have hval : (if r.1 = 0 then (0 : ℝ) else if r.1 = 1 then 1 else if r.1 = 2 then 4
            else 4 * ((r.1 : ℝ) - 1)) = 4 * ((r.1 : ℝ) - 1) := by
          rw [ite_eq_right_iff.mpr fun h => absurd h hr0,
            ite_eq_right_iff.mpr fun h => absurd h hr1,
            ite_eq_right_iff.mpr fun h => absurd h hr2]
        rw [hval]
        have hr3_real : (3 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast hr3
        have hterm : ∀ x ∈ Finset.univ.erase r,
            (max 0 (-asymEntry (ratliffWinnerVec n r) r x)) ^ 2 =
              if 1 ≤ x.1 ∧ x.1 < r.1 then (4 : ℝ) else 0 := fun x hx => by
          have hxr : x ≠ r := (Finset.mem_erase.mp hx).1
          by_cases hx0 : x.1 = 0
          · rw [ite_eq_right_iff.mpr (by intro h; omega),
              asymEntry_ratliffWinnerVec_gt r (Fin.lt_def.mpr (by omega)),
              ratliffUpperNat_ge_three n hr3]
            simp only [hx0, true_and, ↓reduceIte, neg_neg]
            push_cast; rw [max_eq_left (by linarith), sq, mul_zero]
          · by_cases hxr_lt : x < r
            · have hcond : 1 ≤ x.1 ∧ x.1 < r.1 := ⟨by omega, hxr_lt⟩
              rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
                asymEntry_ratliffWinnerVec_gt r hxr_lt, ratliffUpperNat_ge_three n hr3]
              simp only [hx0, false_and, ↓reduceIte, hcond.1, hcond.2, and_self]
              norm_num
            · have hrx : r < x := lt_of_le_of_ne (not_lt.mp hxr_lt) hxr.symm
              rw [ite_eq_right_iff.mpr (fun h => absurd (Fin.lt_def.mpr h.2) hxr_lt),
                asymEntry_ratliffWinnerVec_lt r hrx, ratliffUpperNat_ge_three n hr3]
              simp only [hr0, false_and, ↓reduceIte,
                show ¬(1 ≤ r.1 ∧ r.1 < r.1 ∧ x.1 = r.1) by omega]
              rw [max_eq_left (by push_cast; linarith), sq, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        have hr_lt := r.2
        have hfilt :
            ((Finset.univ.erase r).filter fun x : Fin n => 1 ≤ x.1 ∧ x.1 < r.1) =
              (Finset.univ : Finset (Fin (r.1 - 1))).image fun y => ⟨y.1 + 1, by omega⟩ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
            Finset.mem_image]
          constructor
          · rintro ⟨_, hx1, hxr⟩
            exact ⟨⟨x.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨y, rfl⟩
            exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
              by dsimp; omega, by dsimp; omega⟩
        have hcard :
            ((Finset.univ.erase r).filter fun x : Fin n => 1 ≤ x.1 ∧ x.1 < r.1).card =
              r.1 - 1 := by
          rw [hfilt, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
            have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
        rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]; ring

/-- For $n \ge 4$ and any $r \in \mathrm{Fin}\ n$, `r` is the unique Dodgson winner for
`ratliffWinnerVec n r`. -/
theorem isUniqueDodgsonWinner_ratliffWinnerVec {n : ℕ} (hn : 4 ≤ n) (r : Fin n) :
    IsUniqueDodgsonWinner (ratliffWinnerVec n r) r := by
  rw [isUniqueDodgsonWinner_def]
  intro k hkr
  have hr := dodgsonSqDist_ratliffWinnerVec_winner hn r
  have hk_lt := k.2; have hr_lt := r.2
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hr0 : r.1 = 0
  · simp only [hr0, ↓reduceIte] at hr; rw [hr]
    have h0k : (⟨0, by omega⟩ : Fin n) < k :=
      Fin.lt_def.mpr (by have : k.1 ≠ 0 := fun h => hkr (Fin.ext (by omega)); dsimp; omega)
    have hle : asymEntry (ratliffWinnerVec n r) k ⟨0, by omega⟩ ≤ -1 := by
      rw [asymEntry_ratliffWinnerVec_gt r h0k, hr0, ratliffUpperNat_zero]; norm_num
    have hsq := dodgsonSqDist_single_ge (ratliffWinnerVec n r) (ne_of_lt h0k) zero_le_one hle
    linarith
  · by_cases hr1 : r.1 = 1
    · have hr' : dodgsonSqDist (ratliffWinnerVec n r) r = 1 := by rw [hr]; simp [hr1]
      rw [hr']
      by_cases hk0 : k.1 = 0
      · have hkn : k < ⟨n - 1, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
        have hle : asymEntry (ratliffWinnerVec n r) k ⟨n - 1, by omega⟩ ≤ -2 := by
          have hn2 : n - 1 ≠ 1 := by omega
          rw [asymEntry_ratliffWinnerVec_lt r hkn, hr1, ratliffUpperNat_one]
          simp [hk0, hn2]
        have hsq := dodgsonSqDist_single_ge (ratliffWinnerVec n r) (ne_of_gt hkn) (by norm_num) hle
        linarith
      · have h1k : (⟨1, by omega⟩ : Fin n) < k :=
          Fin.lt_def.mpr (by have : k.1 ≠ 1 := fun h => hkr (Fin.ext (by omega)); dsimp; omega)
        have hle : asymEntry (ratliffWinnerVec n r) k ⟨1, by omega⟩ ≤ -(10 * (n : ℝ)) := by
          rw [asymEntry_ratliffWinnerVec_gt r h1k, hr1, ratliffUpperNat_one]
          simp only [Nat.one_ne_zero, false_and, ↓reduceIte]
          push_cast; linarith
        have hsq :=
          dodgsonSqDist_single_ge (ratliffWinnerVec n r) (ne_of_lt h1k) (by linarith) hle
        nlinarith
    · by_cases hr2 : r.1 = 2
      · have hr' : dodgsonSqDist (ratliffWinnerVec n r) r = 4 := by rw [hr]; simp [hr2]
        rw [hr']
        by_cases hk0 : k.1 = 0
        · let z2 : Fin n := ⟨2, by omega⟩; let z3 : Fin n := ⟨3, by omega⟩
          have hk2 : k < z2 := Fin.lt_def.mpr (by dsimp [z2]; omega)
          have hk3 : k < z3 := Fin.lt_def.mpr (by dsimp [z3]; omega)
          have hmem2 : z2 ∈ Finset.univ.erase k := Finset.mem_erase.mpr
            ⟨ne_of_gt hk2, Finset.mem_univ _⟩
          have hmem3 : z3 ∈ (Finset.univ.erase k).erase z2 := Finset.mem_erase.mpr
            ⟨fun h => by have := congrArg Fin.val h; dsimp [z2, z3] at this; omega,
              Finset.mem_erase.mpr ⟨ne_of_gt hk3, Finset.mem_univ _⟩⟩
          have hd2 : asymEntry (ratliffWinnerVec n r) k z2 = -1 := by
            rw [asymEntry_ratliffWinnerVec_lt r hk2, hr2, ratliffUpperNat_two]
            simp [hk0, z2]
          have hd3 : asymEntry (ratliffWinnerVec n r) k z3 = -2 := by
            rw [asymEntry_ratliffWinnerVec_lt r hk3, hr2, ratliffUpperNat_two]
            simp [hk0, z3]
          rw [dodgsonSqDist_def, ← Finset.add_sum_erase _ _ hmem2,
            ← Finset.add_sum_erase _ _ hmem3, hd2, hd3]
          have hrem : 0 ≤ ∑ x ∈ ((Finset.univ.erase k).erase z2).erase z3,
              (max 0 (-asymEntry (ratliffWinnerVec n r) k x)) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          norm_num at hrem ⊢; linarith
        · by_cases hk1 : k.1 = 1
          · have h0k : (⟨0, by omega⟩ : Fin n) < k := Fin.lt_def.mpr (by dsimp; omega)
            have hle : asymEntry (ratliffWinnerVec n r) k ⟨0, by omega⟩ ≤ -(10 * (n : ℝ)) := by
              have hval : ratliffUpperNat n r.1 (⟨0, by omega⟩ : Fin n).1 k.1 = 10 * (n : ℤ) := by
                rw [hr2, ratliffUpperNat_two]; dsimp only; split_ifs <;> omega
              rw [asymEntry_ratliffWinnerVec_gt r h0k, hval]; push_cast; linarith
            have hsq := dodgsonSqDist_single_ge (ratliffWinnerVec n r) (ne_of_lt h0k)
              (by linarith) hle
            nlinarith
          · have h1k : (⟨1, by omega⟩ : Fin n) < k :=
              Fin.lt_def.mpr (by have : k.1 ≠ 2 := fun h => hkr (Fin.ext (by omega)); dsimp; omega)
            have hle : asymEntry (ratliffWinnerVec n r) k ⟨1, by omega⟩ ≤ -(10 * (n : ℝ)) := by
              have hk2 : k.1 ≠ 2 := fun h => hkr (Fin.ext (by omega))
              have hval : ratliffUpperNat n r.1 (⟨1, by omega⟩ : Fin n).1 k.1 = 10 * (n : ℤ) := by
                have h1val : (⟨1, by omega⟩ : Fin n).1 = 1 := rfl
                rw [hr2, h1val, ratliffUpperNat_two]
                simp only [Nat.one_ne_zero, false_and, hk2, and_false, ↓reduceIte]
              rw [asymEntry_ratliffWinnerVec_gt r h1k, hval]; push_cast; linarith
            have hsq := dodgsonSqDist_single_ge (ratliffWinnerVec n r) (ne_of_lt h1k)
              (by linarith) hle
            nlinarith
      · have hr3 : 3 ≤ r.1 := by omega
        have hr' : dodgsonSqDist (ratliffWinnerVec n r) r = 4 * ((r.1 : ℝ) - 1) := by
          rw [hr, ite_eq_right_iff.mpr fun h => absurd h hr0,
            ite_eq_right_iff.mpr fun h => absurd h hr1,
            ite_eq_right_iff.mpr fun h => absurd h hr2]
        rw [hr']
        have hr3_real : (3 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast hr3
        by_cases hk0 : k.1 = 0
        · have hkr_lt : k < r := Fin.lt_def.mpr (by omega)
          have hle : asymEntry (ratliffWinnerVec n r) k r ≤ -(2 * (r.1 : ℝ) - 3) := by
            rw [asymEntry_ratliffWinnerVec_lt r hkr_lt, ratliffUpperNat_ge_three n hr3]
            simp [hk0]
          have hsq := dodgsonSqDist_single_ge (ratliffWinnerVec n r) hkr.symm (by linarith) hle
          nlinarith
        · have h0k : (⟨0, by omega⟩ : Fin n) < k := Fin.lt_def.mpr (by dsimp; omega)
          have hle : asymEntry (ratliffWinnerVec n r) k ⟨0, by omega⟩ ≤ -(10 * (n : ℝ)) := by
            have hkr' : k.1 ≠ r.1 := fun h => hkr (Fin.ext h)
            have hval : ratliffUpperNat n r.1 (⟨0, by omega⟩ : Fin n).1 k.1 = 10 * (n : ℤ) := by
              rw [ratliffUpperNat_ge_three n hr3]; dsimp only; split_ifs <;> omega
            rw [asymEntry_ratliffWinnerVec_gt r h0k, hval]; push_cast; linarith
          have hsq :=
            dodgsonSqDist_single_ge (ratliffWinnerVec n r) (ne_of_lt h0k) (by linarith) hle
          have hrn : (r.1 : ℝ) < (n : ℝ) := by exact_mod_cast r.2
          nlinarith

/-! ### 3. Uniqueness of the Kemeny Ranking and Part 1 of Ratliff's Paradox -/

/-- Total pairwise weight inverted by ballot `τ` relative to the identity order `0 ≻ 1 ≻ ⋯`. -/
def ratliffInversionSum {n : ℕ} (d : AsymPairSpace n) (τ : Ballot n) : ℝ :=
  ∑ p : OrderedPair n, if ballotPrefers τ p.1.2 p.1.1 then asymEntry d p.1.1 p.1.2 else 0

theorem ratliffInversionSum_def {n : ℕ} (d : AsymPairSpace n) (τ : Ballot n) :
    ratliffInversionSum d τ =
      ∑ p : OrderedPair n, if ballotPrefers τ p.1.2 p.1.1 then asymEntry d p.1.1 p.1.2 else 0 := by
  rfl

@[simp, grind =]
theorem ratliffInversionSum_refl {n : ℕ} (d : AsymPairSpace n) :
    ratliffInversionSum d (Equiv.refl (Fin n)) = 0 := by
  rw [ratliffInversionSum_def]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [ite_eq_right_iff.mpr fun h =>
    absurd ((ballotPrefers_refl_iff p.1.2 p.1.1).mp h) (lt_asymm p.2)]

private theorem sum_ballotPrefers_eq_upper_sub_two_inv {n : ℕ} (d : AsymPairSpace n)
    (τ : Ballot n) :
    (∑ i : Fin n, ∑ j : Fin n, if ballotPrefers τ i j then asymEntry d i j else 0) =
      (∑ p : OrderedPair n, asymEntry d p.1.1 p.1.2) - 2 * ratliffInversionSum d τ := by
  let f : Fin n × Fin n → ℝ := fun x => if ballotPrefers τ x.1 x.2 then asymEntry d x.1 x.2 else 0
  have hprod : (∑ i : Fin n, ∑ j : Fin n, f (i, j)) = ∑ x : Fin n × Fin n, f x :=
    (Finset.sum_product' (Finset.univ : Finset (Fin n)) Finset.univ (fun i j => f (i, j))).symm
  let U := (Finset.univ : Finset (Fin n × Fin n)).filter fun x => x.1 < x.2
  let L := (Finset.univ : Finset (Fin n × Fin n)).filter fun x => x.2 < x.1
  let D := (Finset.univ : Finset (Fin n × Fin n)).filter fun x => x.1 = x.2
  have hUL : Disjoint U L := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hULD : Disjoint (U ∪ L) D := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [U, L, D, Finset.mem_union, Finset.mem_filter] at h1 h2
    exact h1.elim (fun h => ne_of_lt h.2 h2.2) (fun h => ne_of_gt h.2 h2.2)
  have huniv : (Finset.univ : Finset (Fin n × Fin n)) = U ∪ L ∪ D := by
    ext x
    simp only [U, L, D, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy x.1 x.2 with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h2
    · exact Or.inl (Or.inr h3)
  have hD : ∑ x ∈ D, f x = 0 := Finset.sum_eq_zero fun x hx => by
    have hxeq : x.1 = x.2 := (Finset.mem_filter.mp hx).2
    simp [f, hxeq]
  have hU : ∑ x ∈ U, f x =
      ∑ p : OrderedPair n, if ballotPrefers τ p.1.1 p.1.2 then asymEntry d p.1.1 p.1.2 else 0 :=
    (Finset.sum_bij (fun p _ => p.1) (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  have hL : ∑ x ∈ L, f x =
      ∑ p : OrderedPair n, if ballotPrefers τ p.1.2 p.1.1 then -asymEntry d p.1.1 p.1.2 else 0 :=
    (Finset.sum_bij (fun p _ => (p.1.2, p.1.1))
      (fun p _ => (Finset.mem_filter (p := fun x : Fin n × Fin n => x.2 < x.1)).mpr
        ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ h => Subtype.ext (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
      (fun x hx => ⟨⟨(x.2, x.1), (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun p _ => by
        change _ = if ballotPrefers τ p.1.2 p.1.1 then asymEntry d p.1.2 p.1.1 else 0
        rw [asymEntry_swap d p.1.1 p.1.2])).symm
  rw [hprod, huniv, Finset.sum_union hULD, Finset.sum_union hUL, hD, add_zero, hU, hL,
    ← Finset.sum_add_distrib, ratliffInversionSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  by_cases hp : ballotPrefers τ p.1.2 p.1.1
  · have hnot : ¬ ballotPrefers τ p.1.1 p.1.2 := ballotPrefers_asymm hp
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
      ite_eq_left_iff.mpr (fun h => absurd hp h),
      ite_eq_left_iff.mpr (fun h => absurd hp h)]; ring
  · have hyes : ballotPrefers τ p.1.1 p.1.2 := (not_ballotPrefers_iff_of_ne τ hne.symm).mp hp
    rw [ite_eq_left_iff.mpr (fun h => absurd hyes h),
      ite_eq_right_iff.mpr (fun h => absurd h hp),
      ite_eq_right_iff.mpr (fun h => absurd h hp)]; ring

/-- Difference in Kemeny score between `Equiv.refl (Fin n)` and `τ` equals twice
`ratliffInversionSum d τ`. -/
theorem kemenyScore_refl_sub_eq_two_mul_ratliffInversionSum {n : ℕ} (d : AsymPairSpace n)
    (τ : Ballot n) :
    kemenyScore d (Equiv.refl (Fin n)) - kemenyScore d τ = 2 * ratliffInversionSum d τ := by
  rw [kemenyScore_def, kemenyScore_def, sum_ballotPrefers_eq_upper_sub_two_inv,
    sum_ballotPrefers_eq_upper_sub_two_inv, ratliffInversionSum_refl]
  ring

private theorem exists_inversion_of_ne_refl {n : ℕ} {τ : Ballot n} (hτ : τ ≠ Equiv.refl (Fin n)) :
    ∃ p : OrderedPair n, ballotPrefers τ p.1.2 p.1.1 := by
  by_contra hno
  push Not at hno
  have hstrict : StrictMono (fun i : Fin n => (ballotRank τ i : ℕ)) := fun i j hij =>
    (ballotPrefers_iff_rank_lt τ i j).mp
      ((not_ballotPrefers_iff_of_ne τ (ne_of_lt hij).symm).mp (hno ⟨(i, j), hij⟩))
  have hle : ∀ i : Fin n, (i : ℕ) ≤ (ballotRank τ i : ℕ) := fun i => by
    induction hm : (i : ℕ) generalizing i with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have := i.2
      have h1 := ih ⟨m, by omega⟩ rfl
      have h2 := hstrict (Fin.lt_def.mpr (by dsimp; omega) : (⟨m, by omega⟩ : Fin n) < i)
      dsimp only at h2
      omega
  have hsum : ∑ i : Fin n, (ballotRank τ i : ℕ) = ∑ i : Fin n, (i : ℕ) := by
    simp_rw [ballotRank_def]; exact Equiv.sum_comp τ.symm (fun i : Fin n => (i : ℕ))
  have heq : ∀ i : Fin n, (ballotRank τ i : ℕ) = (i : ℕ) := fun i => by
    by_contra hne
    have hgt : (i : ℕ) < (ballotRank τ i : ℕ) := lt_of_le_of_ne (hle i) (Ne.symm hne)
    have hlt_sum : ∑ j : Fin n, (j : ℕ) < ∑ j : Fin n, (ballotRank τ j : ℕ) :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hgt⟩
    omega
  exact hτ (Equiv.ext fun c => τ.symm.injective (Fin.ext (by
    rw [Equiv.symm_apply_apply, Equiv.refl_apply, ← ballotRank_def]; exact (heq c).symm)))

private theorem inversion_triangle_or {n : ℕ} (τ : Ballot n) {a y b : Fin n}
    (hinv : ballotPrefers τ b a) : ballotPrefers τ y a ∨ ballotPrefers τ b y := by
  by_contra h
  push Not at h
  by_cases hya : y = a
  · exact h.2 (hya ▸ hinv)
  · by_cases hby : b = y
    · exact h.1 (hby ▸ hinv)
    · exact ballotPrefers_asymm (ballotPrefers_trans
        ((not_ballotPrefers_iff_of_ne τ hya).mp h.1)
        ((not_ballotPrefers_iff_of_ne τ hby).mp h.2)) hinv

private theorem invSum_ge_of_nonneg {n : ℕ} (d : AsymPairSpace n) (τ : Ballot n)
    (hnn : ∀ p : OrderedPair n, ballotPrefers τ p.1.2 p.1.1 → 0 ≤ asymEntry d p.1.1 p.1.2)
    {q : OrderedPair n} (hq : ballotPrefers τ q.1.2 q.1.1) (hpos : 0 < asymEntry d q.1.1 q.1.2) :
    0 < ratliffInversionSum d τ := by
  rw [ratliffInversionSum_def]
  have hq_val : asymEntry d q.1.1 q.1.2 =
      if ballotPrefers τ q.1.2 q.1.1 then asymEntry d q.1.1 q.1.2 else 0 := by
    rw [ite_eq_left_iff.mpr fun h => absurd hq h]
  have hle : (if ballotPrefers τ q.1.2 q.1.1 then asymEntry d q.1.1 q.1.2 else 0) ≤
      ∑ p : OrderedPair n, if ballotPrefers τ p.1.2 p.1.1 then asymEntry d p.1.1 p.1.2 else 0 :=
    Finset.single_le_sum
      (f := fun p : OrderedPair n => if ballotPrefers τ p.1.2 p.1.1 then asymEntry d p.1.1 p.1.2
        else 0)
      (fun p _ => by
        split_ifs with hp
        · exact hnn p hp
        · exact le_rfl)
      (Finset.mem_univ q)
  linarith

private theorem invSum_erase_one_pos {n : ℕ} (d : AsymPairSpace n) (τ : Ballot n)
    {q₀ q₁ : OrderedPair n} (hne : q₁ ≠ q₀) (h1 : ballotPrefers τ q₁.1.2 q₁.1.1)
    (hsum : 0 < (if ballotPrefers τ q₀.1.2 q₀.1.1 then asymEntry d q₀.1.1 q₀.1.2 else 0) +
      asymEntry d q₁.1.1 q₁.1.2)
    (hrest : ∀ p : OrderedPair n, p ≠ q₀ → p ≠ q₁ → ballotPrefers τ p.1.2 p.1.1 →
      0 ≤ asymEntry d p.1.1 p.1.2) :
    0 < ratliffInversionSum d τ := by
  rw [ratliffInversionSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ q₁⟩)]
  have hrem : 0 ≤ ∑ x ∈ (Finset.univ.erase q₀).erase q₁,
      if ballotPrefers τ x.1.2 x.1.1 then asymEntry d x.1.1 x.1.2 else 0 :=
    Finset.sum_nonneg fun x hx => by
      split_ifs with hinv
      · exact hrest x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          (Finset.mem_erase.mp hx).1 hinv
      · exact le_rfl
  rw [ite_eq_left_iff.mpr fun h => absurd h1 h]
  linarith

/-- Every non-identity ballot `τ ≠ Equiv.refl (Fin n)` incurs a strictly positive inversion
sum on `ratliffWinnerVec n r` for $n \ge 4$. -/
theorem ratliffInversionSum_pos_of_ne_refl {n : ℕ} (hn : 4 ≤ n) (r : Fin n) {τ : Ballot n}
    (hτ : τ ≠ Equiv.refl (Fin n)) : 0 < ratliffInversionSum (ratliffWinnerVec n r) τ := by
  let d := ratliffWinnerVec n r
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_lt := r.2
  by_cases hr0 : r.1 = 0
  · obtain ⟨q, hq⟩ := exists_inversion_of_ne_refl hτ
    refine invSum_ge_of_nonneg d τ (fun p _ => ?_) hq ?_
    · rw [asymEntry_ratliffWinnerVec_lt r p.2, hr0, ratliffUpperNat_zero]; norm_num
    · rw [asymEntry_ratliffWinnerVec_lt r q.2, hr0, ratliffUpperNat_zero]; norm_num
  · by_cases hr1 : r.1 = 1
    · let q0n : OrderedPair n := ⟨(⟨0, by omega⟩, ⟨n - 1, by omega⟩),
        Fin.lt_def.mpr (by dsimp; omega)⟩
      by_cases hinv0n : ballotPrefers τ q0n.1.2 q0n.1.1
      · have hq0n : asymEntry d q0n.1.1 q0n.1.2 = -2 := by
          have hn2 : n - 1 ≠ 1 := by omega
          rw [asymEntry_ratliffWinnerVec_lt r q0n.2, hr1, ratliffUpperNat_one]
          simp [q0n, hn2]
        have htri := inversion_triangle_or τ (y := (⟨2, by omega⟩ : Fin n)) hinv0n
        let q02 : OrderedPair n := ⟨(⟨0, by omega⟩, ⟨2, by omega⟩),
          Fin.lt_def.mpr (by dsimp; omega)⟩
        let q2n : OrderedPair n := ⟨(⟨2, by omega⟩, ⟨n - 1, by omega⟩),
          Fin.lt_def.mpr (by dsimp; omega)⟩
        have hrest : ∀ p : OrderedPair n, p ≠ q0n → ballotPrefers τ p.1.2 p.1.1 →
            0 ≤ asymEntry d p.1.1 p.1.2 := fun p hp _ => by
          rw [asymEntry_ratliffWinnerVec_lt r p.2, hr1, ratliffUpperNat_one]
          split_ifs with h1 h2
          · norm_num
          · exact False.elim (hp (Subtype.ext (Prod.ext (Fin.ext h2.1) (Fin.ext h2.2))))
          · push_cast; linarith
        rcases htri with h02 | h2n
        · have hne : q02 ≠ q0n := fun h => by
            have := congrArg (fun p : OrderedPair n => p.1.2.1) h
            dsimp [q02, q0n] at this; omega
          have hv : asymEntry d q02.1.1 q02.1.2 = 10 * (n : ℝ) := by
            have hn3 : 2 ≠ n - 1 := by omega
            rw [asymEntry_ratliffWinnerVec_lt r q02.2, hr1, ratliffUpperNat_one]
            simp [q02, hn3]
          exact invSum_erase_one_pos d τ hne h02 (by rw [hq0n, hv]; split_ifs; linarith)
            (fun p hp _ => hrest p hp)
        · have hne : q2n ≠ q0n := fun h => by
            have := congrArg (fun p : OrderedPair n => p.1.1.1) h
            dsimp [q2n, q0n] at this; omega
          have hv : asymEntry d q2n.1.1 q2n.1.2 = 10 * (n : ℝ) := by
            rw [asymEntry_ratliffWinnerVec_lt r q2n.2, hr1, ratliffUpperNat_one]
            simp [q2n]
          exact invSum_erase_one_pos d τ hne h2n (by rw [hq0n, hv]; split_ifs; linarith)
            (fun p hp _ => hrest p hp)
      · obtain ⟨q, hq⟩ := exists_inversion_of_ne_refl hτ
        have hent : ∀ p : OrderedPair n, ballotPrefers τ p.1.2 p.1.1 →
            1 ≤ asymEntry d p.1.1 p.1.2 := fun p hp => by
          rw [asymEntry_ratliffWinnerVec_lt r p.2, hr1, ratliffUpperNat_one]
          split_ifs with h1 h2
          · norm_num
          · exact False.elim (hinv0n (by
              have : p = q0n := Subtype.ext (Prod.ext (Fin.ext h2.1) (Fin.ext h2.2))
              exact this ▸ hp))
          · push_cast; linarith
        exact invSum_ge_of_nonneg d τ (fun p hp => by linarith [hent p hp]) hq
          (by linarith [hent q hq])
    · by_cases hr2 : r.1 = 2
      · let q02 : OrderedPair n := ⟨(⟨0, by omega⟩, ⟨2, by omega⟩),
          Fin.lt_def.mpr (by dsimp; omega)⟩
        let q03 : OrderedPair n := ⟨(⟨0, by omega⟩, ⟨3, by omega⟩),
          Fin.lt_def.mpr (by dsimp; omega)⟩
        have hq02 : asymEntry d q02.1.1 q02.1.2 = -1 := by
          rw [asymEntry_ratliffWinnerVec_lt r q02.2, hr2, ratliffUpperNat_two]; simp [q02]
        have hq03 : asymEntry d q03.1.1 q03.1.2 = -2 := by
          rw [asymEntry_ratliffWinnerVec_lt r q03.2, hr2, ratliffUpperNat_two]; simp [q03]
        by_cases hinv03 : ballotPrefers τ q03.1.2 q03.1.1
        · have htri := inversion_triangle_or τ (y := (⟨1, by omega⟩ : Fin n)) hinv03
          let q01 : OrderedPair n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
            Fin.lt_def.mpr (by dsimp; omega)⟩
          let q13 : OrderedPair n := ⟨(⟨1, by omega⟩, ⟨3, by omega⟩),
            Fin.lt_def.mpr (by dsimp; omega)⟩
          have hge_other : ∀ q₁ : OrderedPair n, q₁ ≠ q02 → q₁ ≠ q03 →
              ballotPrefers τ q₁.1.2 q₁.1.1 → asymEntry d q₁.1.1 q₁.1.2 = 10 * (n : ℝ) →
              0 < ratliffInversionSum d τ := fun q₁ hne2 hne3 hinv1 hv1 => by
            have hne23 : q03 ≠ q02 := fun h => by
              have := congrArg (fun p : OrderedPair n => p.1.2.1) h
              dsimp [q02, q03] at this; omega
            rw [ratliffInversionSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ q02),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne23, Finset.mem_univ q03⟩),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne3,
                Finset.mem_erase.mpr ⟨hne2, Finset.mem_univ q₁⟩⟩)]
            have hrem : 0 ≤ ∑ x ∈ ((Finset.univ.erase q02).erase q03).erase q₁,
                if ballotPrefers τ x.1.2 x.1.1 then asymEntry d x.1.1 x.1.2 else 0 :=
              Finset.sum_nonneg fun x hx => by
                split_ifs
                · have hx3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                  have hx2 := (Finset.mem_erase.mp
                    (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).1
                  rw [asymEntry_ratliffWinnerVec_lt r x.2, hr2, ratliffUpperNat_two]
                  split_ifs with h1 h2 h3
                  · exact False.elim (hx2 (Subtype.ext (Prod.ext (Fin.ext h1.1) (Fin.ext h1.2))))
                  · exact False.elim (hx3 (Subtype.ext (Prod.ext (Fin.ext h2.1) (Fin.ext h2.2))))
                  · norm_num
                  · push_cast; linarith
                · exact le_rfl
            rw [hq02, hq03, ite_eq_left_iff.mpr fun h => absurd hinv1 h, hv1]
            split_ifs <;> linarith
          rcases htri with h01 | h13
          · refine hge_other q01 (fun h => by
              have := congrArg (fun p : OrderedPair n => p.1.2.1) h
              dsimp [q01, q02] at this; omega)
              (fun h => by
                have := congrArg (fun p : OrderedPair n => p.1.2.1) h
                dsimp [q01, q03] at this; omega) h01 ?_
            rw [asymEntry_ratliffWinnerVec_lt r q01.2, hr2, ratliffUpperNat_two]
            simp [q01]
          · refine hge_other q13 (fun h => by
              have := congrArg (fun p : OrderedPair n => p.1.1.1) h
              dsimp [q13, q02] at this; omega)
              (fun h => by
                have := congrArg (fun p : OrderedPair n => p.1.1.1) h
                dsimp [q13, q03] at this; omega) h13 ?_
            rw [asymEntry_ratliffWinnerVec_lt r q13.2, hr2, ratliffUpperNat_two]
            simp [q13]
        · by_cases hinv02 : ballotPrefers τ q02.1.2 q02.1.1
          · have htri := inversion_triangle_or τ (y := (⟨1, by omega⟩ : Fin n)) hinv02
            let q01 : OrderedPair n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
              Fin.lt_def.mpr (by dsimp; omega)⟩
            let q12 : OrderedPair n := ⟨(⟨1, by omega⟩, ⟨2, by omega⟩),
              Fin.lt_def.mpr (by dsimp; omega)⟩
            have hrest : ∀ p : OrderedPair n, p ≠ q02 → ballotPrefers τ p.1.2 p.1.1 →
                0 ≤ asymEntry d p.1.1 p.1.2 := fun p hp2 hinvp => by
              rw [asymEntry_ratliffWinnerVec_lt r p.2, hr2, ratliffUpperNat_two]
              split_ifs with h1 h2 h3
              · exact False.elim (hp2 (Subtype.ext (Prod.ext (Fin.ext h1.1) (Fin.ext h1.2))))
              · exact False.elim (hinv03 (by
                  have : p = q03 := Subtype.ext (Prod.ext (Fin.ext h2.1) (Fin.ext h2.2))
                  exact this ▸ hinvp))
              · norm_num
              · push_cast; linarith
            rcases htri with h01 | h12
            · have hne : q01 ≠ q02 := fun h => by
                have := congrArg (fun p : OrderedPair n => p.1.2.1) h
                dsimp [q01, q02] at this; omega
              have hv : asymEntry d q01.1.1 q01.1.2 = 10 * (n : ℝ) := by
                rw [asymEntry_ratliffWinnerVec_lt r q01.2, hr2, ratliffUpperNat_two]
                simp [q01]
              exact invSum_erase_one_pos d τ hne h01 (by rw [hq02, hv]; split_ifs; linarith)
                (fun p hp _ => hrest p hp)
            · have hne : q12 ≠ q02 := fun h => by
                have := congrArg (fun p : OrderedPair n => p.1.1.1) h
                dsimp [q12, q02] at this; omega
              have hv : asymEntry d q12.1.1 q12.1.2 = 2 := by
                rw [asymEntry_ratliffWinnerVec_lt r q12.2, hr2, ratliffUpperNat_two]
                simp [q12]
              exact invSum_erase_one_pos d τ hne h12 (by rw [hq02, hv]; split_ifs; linarith)
                (fun p hp _ => hrest p hp)
          · obtain ⟨q, hq⟩ := exists_inversion_of_ne_refl hτ
            have hent : ∀ p : OrderedPair n, ballotPrefers τ p.1.2 p.1.1 →
                2 ≤ asymEntry d p.1.1 p.1.2 := fun p hp => by
              rw [asymEntry_ratliffWinnerVec_lt r p.2, hr2, ratliffUpperNat_two]
              split_ifs with h1 h2 h3
              · exact False.elim (hinv02 (by
                  have : p = q02 := Subtype.ext (Prod.ext (Fin.ext h1.1) (Fin.ext h1.2))
                  exact this ▸ hp))
              · exact False.elim (hinv03 (by
                  have : p = q03 := Subtype.ext (Prod.ext (Fin.ext h2.1) (Fin.ext h2.2))
                  exact this ▸ hp))
              · norm_num
              · push_cast; linarith
            exact invSum_ge_of_nonneg d τ (fun p hp => by linarith [hent p hp]) hq
              (by linarith [hent q hq])
      · have hr3 : 3 ≤ r.1 := by omega
        have hr3_real : (3 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast hr3
        have hrn_real : (r.1 : ℝ) < (n : ℝ) := by exact_mod_cast r.2
        let q0r : OrderedPair n := ⟨(⟨0, by omega⟩, r), Fin.lt_def.mpr (by dsimp; omega)⟩
        by_cases hinv0r : ballotPrefers τ q0r.1.2 q0r.1.1
        · have hq0r : asymEntry d q0r.1.1 q0r.1.2 = -(2 * (r.1 : ℝ) - 3) := by
            rw [asymEntry_ratliffWinnerVec_lt r q0r.2, ratliffUpperNat_ge_three n hr3]
            simp only [q0r, true_and, ↓reduceIte]; push_cast; ring
          have hrest : ∀ p : OrderedPair n, p ≠ q0r → ballotPrefers τ p.1.2 p.1.1 →
              2 ≤ asymEntry d p.1.1 p.1.2 := fun p hp _ => by
            rw [asymEntry_ratliffWinnerVec_lt r p.2, ratliffUpperNat_ge_three n hr3]
            split_ifs with h1 h2
            · exact False.elim (hp (Subtype.ext (Prod.ext (Fin.ext h1.1) (Fin.ext h1.2))))
            · norm_num
            · push_cast; linarith
          by_cases hex0i :
              ∃ i : Fin n, 1 ≤ i.1 ∧ i.1 < r.1 ∧ ballotPrefers τ i ⟨0, by omega⟩
          · obtain ⟨i, hi1, hir, hinv0i⟩ := hex0i
            let q0i : OrderedPair n := ⟨(⟨0, by omega⟩, i), Fin.lt_def.mpr (by dsimp; omega)⟩
            have hne : q0i ≠ q0r := fun h => by
              have := congrArg (fun p : OrderedPair n => p.1.2.1) h
              dsimp [q0i, q0r] at this; omega
            have hv : asymEntry d q0i.1.1 q0i.1.2 = 10 * (n : ℝ) := by
              rw [asymEntry_ratliffWinnerVec_lt r q0i.2, ratliffUpperNat_ge_three n hr3]
              simp [q0i, ne_of_lt hir]
            exact invSum_erase_one_pos d τ hne hinv0i (by rw [hq0r, hv]; split_ifs; linarith)
              (fun p hp _ hinvp => by linarith [hrest p hp hinvp])
          · push Not at hex0i
            let Sir : Finset (OrderedPair n) :=
              Finset.univ.filter fun p : OrderedPair n => 1 ≤ p.1.1.1 ∧ p.1.1.1 < r.1 ∧ p.1.2 = r
            have hSir_sub : Sir ⊆ Finset.univ.erase q0r := fun p hp =>
              Finset.mem_erase.mpr ⟨fun h => by
                have := (Finset.mem_filter.mp hp).2
                have hv := congrArg (fun x : OrderedPair n => x.1.1.1) h
                dsimp [q0r] at hv; omega, Finset.mem_univ p⟩
            have hSir_sum : ∑ p ∈ Sir, (2 : ℝ) ≤ ∑ p ∈ Finset.univ.erase q0r,
                if ballotPrefers τ p.1.2 p.1.1 then asymEntry d p.1.1 p.1.2 else 0 := by
              have hEq : ∑ p ∈ Sir, (2 : ℝ) = ∑ p ∈ Sir,
                  if ballotPrefers τ p.1.2 p.1.1 then asymEntry d p.1.1 p.1.2 else 0 := by
                refine Finset.sum_congr rfl fun p hp => ?_
                obtain ⟨hp1, hpr, hpr2⟩ := (Finset.mem_filter.mp hp).2
                have hpr2' : p.1.2.1 = r.1 := congrArg Fin.val hpr2
                have hinv_p : ballotPrefers τ p.1.2 p.1.1 := hpr2 ▸
                  ((inversion_triangle_or τ (y := p.1.1) hinv0r).resolve_left
                    (hex0i p.1.1 hp1 hpr))
                have hval : ratliffUpperNat n r.1 p.1.1.1 p.1.2.1 = 2 := by
                  rw [ratliffUpperNat_ge_three n hr3]
                  split_ifs <;> omega
                rw [ite_eq_left_iff.mpr fun h => absurd hinv_p h,
                  asymEntry_ratliffWinnerVec_lt r p.2, hval]
                norm_num
              rw [hEq]
              exact Finset.sum_le_sum_of_subset_of_nonneg hSir_sub fun p hp _ => by
                split_ifs with hinvp
                · linarith [hrest p (Finset.mem_erase.mp hp).1 hinvp]
                · exact le_rfl
            have hSir_eq : Sir = (Finset.univ : Finset (Fin (r.1 - 1))).image fun y =>
                ⟨(⟨y.1 + 1, by omega⟩, r), Fin.lt_def.mpr (by dsimp; omega)⟩ := by
              ext p
              simp only [Sir, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · rintro ⟨hp1, hpr, hpr2⟩
                refine ⟨⟨p.1.1.1 - 1, by omega⟩, Subtype.ext (Prod.ext (Fin.ext (by
                  dsimp; omega)) hpr2.symm)⟩
              · rintro ⟨y, rfl⟩
                exact ⟨by dsimp; omega, by dsimp; omega, rfl⟩
            have hcard : Sir.card = r.1 - 1 := by
              rw [hSir_eq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
                have := congrArg (fun p : OrderedPair n => p.1.1.1) h; dsimp at this; omega)),
                Finset.card_fin]
            rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub (by omega),
              Nat.cast_one] at hSir_sum
            rw [ratliffInversionSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ q0r),
              ite_eq_left_iff.mpr (fun h => absurd hinv0r h), hq0r]
            linarith
        · obtain ⟨q, hq⟩ := exists_inversion_of_ne_refl hτ
          have hent : ∀ p : OrderedPair n, ballotPrefers τ p.1.2 p.1.1 →
              2 ≤ asymEntry d p.1.1 p.1.2 := fun p hp => by
            rw [asymEntry_ratliffWinnerVec_lt r p.2, ratliffUpperNat_ge_three n hr3]
            split_ifs with h1 h2
            · exact False.elim (hinv0r (by
                have : p = q0r := Subtype.ext (Prod.ext (Fin.ext h1.1) (Fin.ext h1.2))
                exact this ▸ hp))
            · norm_num
            · push_cast; linarith
          exact invSum_ge_of_nonneg d τ (fun p hp => by linarith [hent p hp]) hq
            (by linarith [hent q hq])

/-- For $n \ge 4$ and any $r \in \mathrm{Fin}\ n$, `Equiv.refl (Fin n)` is the unique
Kemeny-optimal ranking for `ratliffWinnerVec n r`. -/
theorem isUniqueKemenyOptimal_ratliffWinnerVec {n : ℕ} (hn : 4 ≤ n) (r : Fin n) :
    IsUniqueKemenyOptimal (ratliffWinnerVec n r) (Equiv.refl (Fin n)) := by
  rw [isUniqueKemenyOptimal_def]
  intro τ hτ
  have hdiff := kemenyScore_refl_sub_eq_two_mul_ratliffInversionSum (ratliffWinnerVec n r) τ
  have hpos := ratliffInversionSum_pos_of_ne_refl hn r hτ
  linarith

/-- For $n \ge 4$, `Equiv.refl (Fin n)` achieves strictly higher pairwise agreement score on
`ratliffWinnerVec n r` than every distinct ballot `τ`. -/
theorem sum_ballotPrefers_ratliffWinnerVec_lt_refl {n : ℕ} (hn : 4 ≤ n) (r : Fin n)
    {τ : Ballot n} (hτ : τ ≠ Equiv.refl (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n,
        if ballotPrefers τ i j then asymEntry (ratliffWinnerVec n r) i j else 0) <
      (∑ i : Fin n, ∑ j : Fin n,
        if ballotPrefers (Equiv.refl (Fin n)) i j then asymEntry (ratliffWinnerVec n r) i j
        else 0) := by
  rw [← kemenyScore_def, ← kemenyScore_def]
  exact (isUniqueKemenyOptimal_def _ _).mp (isUniqueKemenyOptimal_ratliffWinnerVec hn r) τ hτ

/-- Part 1 of Ratliff's paradox: for any $n \ge 4$ and any rank $r \in \mathrm{Fin}\ n$, there
exists a voter profile `P` whose unique Dodgson winner `r` sits at 0-indexed rank `r` in the
unique Kemeny-optimal ranking `Equiv.refl (Fin n)`. -/
theorem ratliff_winner_paradox_part1 {n : ℕ} (hn : 4 ≤ n) (r : Fin n) :
    ∃ (N : ℕ) (P : Profile N n),
      IsUniqueDodgsonWinner (profilePairVec P) r ∧
        IsUniqueKemenyOptimal (profilePairVec P) (Equiv.refl (Fin n)) ∧
        ballotRank (Equiv.refl (Fin n)) r = r := by
  obtain ⟨N, P, hP⟩ := exists_profile_ratliffWinnerVec n r
  refine ⟨N, P, ?_, ?_, ballotRank_refl r⟩
  · rw [hP]; exact isUniqueDodgsonWinner_ratliffWinnerVec hn r
  · rw [hP]; exact isUniqueKemenyOptimal_ratliffWinnerVec hn r

end Papers.arxiv_2204_13230
