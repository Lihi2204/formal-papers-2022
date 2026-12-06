module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Mandelshtam, "On fractal patterns in
   Ulam words", arXiv:2211.14229, https://arxiv.org/abs/2211.14229v2, DOI:
   https://doi.org/10.1016/j.aam.2025.102954. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14229.CavemanAndBiperiodic

import PaperLib.Data.Nat.Popcount
import Mathlib.Tactic

/-!
# Parity Structure, Almost-Checkerboard, and Biperiodicity of Two-`1` Ulam Words

Formalization of the parity structure of Ulam words with two `1`s (`x + z = y`, the checkerboard
lemma, the `culam`-to-`ulam` reduction, the almost-checkerboard characterization for
`y = 2 ^ (k + 1) - 2`), and the biperiodicity and odd-even coincidence theorems from
`arXiv:2211.14229` (`namespace Papers.arxiv_2211_14229`). Caveman arithmetic,
base `culam` values (`y ∈ {0, 1}`), and the biperiodicity predicates live in
`Papers.arxiv_2211_14229.CavemanAndBiperiodic`.

## Main declarations

* **Diagonal `x + z = y` & checkerboard theorems**:
  `mem_ulam_not_zumkeller_add_eq`, `culam_eq_one_iff_isPseudoUlam_of_not_isZumkeller`,
  `isPseudoUlam_sub_one_of_even`, `odd_add_of_mem_ulamSet`,
  `mem_ulamPairSet_iff_of_not_isZumkeller`.
* **Almost-checkerboard for `y = 2 ^ (k + 1) - 2`**:
  `mem_ulamPairSet_two_pow_sub_two_cases`, `mem_ulamPairSet_two_pow_sub_two_of_add_eq_sub_two`,
  `mem_ulamPairSet_two_pow_sub_two_of_add_eq`,
  `culamCount_two_pow_sub_two_eq_one_iff_of_odd`,
  `mod_two_pow_eq_zero_of_culamCount_two_pow_sub_two_eq_one_of_even`,
  `mem_ulamPairSet_two_pow_sub_two_of_two_pow_lt`.
* **Biperiodicity & odd-even equality**: `culamCount_mod_two_pow`, `culam_mod_two_pow`,
  `culam_biperiodic`, `ulamPairSet_biperiodic_of_not_isZumkeller`,
  `ulamPairSet_eq_sub_one_of_odd_not_isZumkeller`.
* **Witnesses**: `isBiperiodic_ulamPairSet_nine`, `ulamPairSet_nine_eq_eight`,
  `not_isBiperiodic_ulamPairSet_one`, `culamCount_two_three_five_eq_one`,
  `not_culam_zero_add_eq_two`.

## Source correspondence

* `introduction.tex`:
  * `\label{culam-biperiodic}` — `culam_biperiodic`.
* `parity.tex`:
  * `\label{x+z-case}` — `mem_ulam_not_zumkeller_add_eq`.
  * `\label{pseudo-ulam-even}` — `isPseudoUlam_sub_one_of_even`.
  * `\label{checkerboard}` — `odd_add_of_mem_ulamSet`.
  * `\label{culam-to-ulam}` — `mem_ulamPairSet_iff_of_not_isZumkeller`.
  * `\label{almost-checkerboard}` — `mem_ulamPairSet_two_pow_sub_two_cases`,
    `mem_ulamPairSet_two_pow_sub_two_of_add_eq_sub_two`,
    `mem_ulamPairSet_two_pow_sub_two_of_add_eq`,
    `mem_ulamPairSet_two_pow_sub_two_of_two_pow_lt`.
  * `\label{biperiodic}` — `ulamPairSet_biperiodic_of_not_isZumkeller`.
  * `\label{odd-even-equal}` — `ulamPairSet_eq_sub_one_of_odd_not_isZumkeller`.

## Formalization notes

* In `parity.tex`, the hypothesis `0 < y` is
  implicit: `0` is not Zumkeller and `binWord₁ 0 0 ∈ ulamSet`, yet `culam 0 0 0 = 1 ≠ 2`
  (`not_culam_zero_add_eq_two`). Accordingly `mem_ulam_not_zumkeller_add_eq` assumes `0 < y`.
* In `special-cases.tex` (proof of part 2 of `\label{special-case}`),
  the intermediate claim that `binWord₂ x (2 ^ (k + 1) - 2) z` has `culamCount = 1` if and only
  if `x + z ≡ -1 (mod 2 ^ (k + 1))` does not hold at `(k, x, z) = (1, 3, 5)` (`culamCount 2 3 5
  = 1`, while `(3 + 5) % 4 = 0`, see `culamCount_two_three_five_eq_one`). We prove the sharp
  odd-sum characterization `culamCount_two_pow_sub_two_eq_one_iff_of_odd`, the even-sum modulus
  constraint `mod_two_pow_eq_zero_of_culamCount_two_pow_sub_two_eq_one_of_even`, and the full
  membership equivalence `mem_ulamPairSet_two_pow_sub_two_of_two_pow_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2211_14229

/-! ### Bitwise helpers, update-step toolkit, symmetry, and recurrences -/

private theorem land_two_mul_eq_zero_iff (x a : ℕ) : x &&& (2 * a) = 0 ↔ (x / 2) &&& a = 0 := by
  rw [show 2 * a = Nat.bit false a from rfl]
  conv_lhs => rw [← Nat.bit_bodd_div2 x, Nat.land_bit, Nat.div2_val]; simp

private theorem two_mul_land_eq_zero_iff (a z : ℕ) : (2 * a) &&& z = 0 ↔ a &&& (z / 2) = 0 := by
  rw [Nat.land_comm, land_two_mul_eq_zero_iff, Nat.land_comm]

private theorem land_two_mul_add_one_eq_zero_iff (x a : ℕ) :
    x &&& (2 * a + 1) = 0 ↔ x % 2 = 0 ∧ (x / 2) &&& a = 0 := by
  rw [show 2 * a + 1 = Nat.bit true a from rfl]
  conv_lhs => rw [← Nat.bit_bodd_div2 x, Nat.land_bit, Nat.div2_val]
  rw [Nat.bit_eq_zero_iff, Bool.and_true, Nat.mod_two_of_bodd]; cases x.bodd <;> simp

private theorem two_mul_add_one_land_eq_zero_iff (a z : ℕ) :
    (2 * a + 1) &&& z = 0 ↔ z % 2 = 0 ∧ a &&& (z / 2) = 0 := by
  rw [Nat.land_comm, land_two_mul_add_one_eq_zero_iff, Nat.land_comm]

private theorem land_add_one_of_even {a z : ℕ} (ha : a % 2 = 0) (hz : z % 2 = 0) :
    (a + 1) &&& z = 0 ↔ a &&& z = 0 := by
  rw [show a + 1 = 2 * (a / 2) + 1 by omega, two_mul_add_one_land_eq_zero_iff,
    show a = 2 * (a / 2) by omega, two_mul_land_eq_zero_iff]
  simp [hz]

private theorem land_add_one_of_even_right {x a : ℕ} (hx : x % 2 = 0) (ha : a % 2 = 0) :
    x &&& (a + 1) = 0 ↔ x &&& a = 0 := by
  rw [Nat.land_comm, land_add_one_of_even ha hx, Nat.land_comm]

private theorem land_sub_one_of_odd {x a : ℕ} (hx : x % 2 = 1) (ha : a % 2 = 0) :
    (x - 1) &&& a = 0 ↔ x &&& a = 0 := by
  rw [show a = 2 * (a / 2) by omega, land_two_mul_eq_zero_iff, land_two_mul_eq_zero_iff,
    show (x - 1) / 2 = x / 2 by omega]

private theorem land_mod_two_pow_of_lt {m a b : ℕ} (hb : b < 2 ^ m) :
    (a % 2 ^ m) &&& b = a &&& b := by
  rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.land_assoc,
    Nat.land_comm (2 ^ m - 1) b, Nat.and_two_pow_sub_one_of_lt_two_pow hb]

private theorem land_add_two_pow_of_lt {m a b : ℕ} (hb : b < 2 ^ m) :
    (a + 2 ^ m) &&& b = a &&& b := by
  rw [← land_mod_two_pow_of_lt hb, Nat.add_mod_right, land_mod_two_pow_of_lt hb]

private theorem two_mul_add_one_mod_two_pow_eq_sub_one_iff {k s : ℕ} :
    s % 2 ^ k = 2 ^ k - 1 ↔ (2 * s + 1) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := by
  let P := 2 ^ k; have hP : 1 ≤ P := Nat.one_le_two_pow
  have hP2 : 2 ^ (k + 1) = 2 * P := pow_succ' 2 k
  have hdiv : s = P * (s / P) + s % P := (Nat.div_add_mod s P).symm
  have hr : s % P < P := Nat.mod_lt s hP
  have hmod : (2 * s + 1) % 2 ^ (k + 1) = 2 * (s % P) + 1 := by
    conv_lhs =>
      rw [hdiv, hP2, show 2 * (P * (s / P) + s % P) + 1 = (2 * P) * (s / P) + (2 * (s % P) + 1) by
        ring]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hmod, hP2]; change s % P = P - 1 ↔ 2 * (s % P) + 1 = 2 * P - 1; omega

private theorem odd_of_mod_eq_sub_one {s P : ℕ} (hP : 0 < P) (hP2 : P % 2 = 0)
    (h : s % P = P - 1) : Odd s := by
  have hd : s = P * (s / P) + (P - 1) := by
    have := (Nat.div_add_mod s P).symm; rw [h] at this; exact this
  have hmul : (P * (s / P)) % 2 = 0 := by rw [Nat.mul_mod, hP2]; simp
  rw [Nat.odd_iff, hd]; omega

private lemma two_pow_succ_ge_four {k : ℕ} (hk : 0 < k) : 4 ≤ 2 ^ (k + 1) := by
  have : 2 ≤ 2 ^ k := Nat.one_lt_pow (by omega) (by decide); rw [pow_succ']; omega

private theorem mem_ulamSet_binWord₂_iff_isPseudoUlam_of_not_pred {x y z : ℕ}
    (hx : 0 < x → binWord₂ (x - 1) y z ∉ ulamSet)
    (hz : 0 < z → binWord₂ x y (z - 1) ∉ ulamSet) :
    binWord₂ x y z ∈ ulamSet ↔ IsPseudoUlam x y z := by
  rw [mem_ulamSet_binWord₂_iff_update]; constructor
  · rintro (⟨hp, _⟩ | ⟨_, hxor⟩)
    · exact hp
    · rcases hxor with ⟨⟨hx', hm⟩, _⟩ | ⟨⟨hz', hm⟩, _⟩
      · exact False.elim (hx hx' hm)
      · exact False.elim (hz hz' hm)
  · intro hp; exact Or.inl ⟨hp, hx, hz⟩

private theorem not_mem_ulamSet_binWord₂_of_both_pred {x y z : ℕ}
    (hx : 0 < x) (hxm : binWord₂ (x - 1) y z ∈ ulamSet)
    (hz : 0 < z) (hzm : binWord₂ x y (z - 1) ∈ ulamSet) : binWord₂ x y z ∉ ulamSet := by
  rw [mem_ulamSet_binWord₂_iff_update]; rintro (⟨_, hnx, _⟩ | ⟨_, hxor⟩)
  · exact hnx hx hxm
  · rcases hxor with ⟨_, hnr⟩ | ⟨_, hnl⟩
    · exact hnr ⟨hz, hzm⟩
    · exact hnl ⟨hx, hxm⟩

private theorem not_mem_ulamSet_binWord₂_of_nonUlamPrior {x y z : ℕ}
    (h2 : 2 ≤ (distinctOneOneSplits x y z).card) : binWord₂ x y z ∉ ulamSet := by
  rw [mem_ulamSet_binWord₂_iff_update, isPseudoUlam_iff, isProbablyNotUlam_iff]
  rintro (⟨h1, _⟩ | ⟨h0, _⟩) <;> omega

private theorem not_mem_ulamSet_binWord₂_of_pred_of_nonempty {x y z : ℕ}
    (hx : 0 < x) (hxm : binWord₂ (x - 1) y z ∈ ulamSet)
    (hne : (distinctOneOneSplits x y z).Nonempty) : binWord₂ x y z ∉ ulamSet := by
  rw [mem_ulamSet_binWord₂_iff_update, isProbablyNotUlam_iff, Finset.card_eq_zero]
  rintro (⟨_, hnx, _⟩ | ⟨h0, _⟩)
  · exact hnx hx hxm
  · rw [h0] at hne; exact Finset.not_nonempty_empty hne

/-- Symmetry of `(oneOneSplits x y z).card` in `x` and `z`. -/
theorem card_oneOneSplits_comm (x y z : ℕ) :
    (oneOneSplits x y z).card = (oneOneSplits z y x).card := by
  refine Finset.card_nbij' (fun a ↦ y - a) (fun a ↦ y - a) ?_ ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_coe, mem_oneOneSplits_iff] at ha ⊢
    exact ⟨Nat.sub_le y a, by rw [Nat.land_comm]; exact ha.2.2,
      by rw [Nat.sub_sub_self ha.1, Nat.land_comm]; exact ha.2.1⟩
  · intro a ha; simp only [Finset.mem_coe, mem_oneOneSplits_iff] at ha ⊢
    exact ⟨Nat.sub_le y a, by rw [Nat.land_comm]; exact ha.2.2,
      by rw [Nat.sub_sub_self ha.1, Nat.land_comm]; exact ha.2.1⟩
  · intro a ha; simp only [Finset.mem_coe, mem_oneOneSplits_iff] at ha; dsimp only; omega
  · intro a ha; simp only [Finset.mem_coe, mem_oneOneSplits_iff] at ha; dsimp only; omega

/-- Symmetry of `(distinctOneOneSplits x y z).card` in `x` and `z`. -/
theorem card_distinctOneOneSplits_comm (x y z : ℕ) :
    (distinctOneOneSplits x y z).card = (distinctOneOneSplits z y x).card := by
  refine Finset.card_nbij' (fun a ↦ y - a) (fun a ↦ y - a) ?_ ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_coe, mem_distinctOneOneSplits_iff] at ha ⊢
    refine ⟨Nat.sub_le y a, by rw [Nat.land_comm]; exact ha.2.2.1,
      by rw [Nat.sub_sub_self ha.1, Nat.land_comm]; exact ha.2.1, ?_⟩
    rintro ⟨h1, h2⟩; apply ha.2.2.2; omega
  · intro a ha; simp only [Finset.mem_coe, mem_distinctOneOneSplits_iff] at ha ⊢
    refine ⟨Nat.sub_le y a, by rw [Nat.land_comm]; exact ha.2.2.1,
      by rw [Nat.sub_sub_self ha.1, Nat.land_comm]; exact ha.2.1, ?_⟩
    rintro ⟨h1, h2⟩; apply ha.2.2.2; omega
  · intro a ha; simp only [Finset.mem_coe, mem_distinctOneOneSplits_iff] at ha; dsimp only; omega
  · intro a ha; simp only [Finset.mem_coe, mem_distinctOneOneSplits_iff] at ha; dsimp only; omega

/-- Symmetry of `culamCount y x z` in `x` and `z`. -/
theorem culamCount_comm (y x z : ℕ) : culamCount y x z = culamCount y z x := by
  rw [culamCount_def, culamCount_def, card_oneOneSplits_comm]

/-- Symmetry of `culam y x z` in `x` and `z`. -/
theorem culam_comm (y x z : ℕ) : culam y x z = culam y z x := by
  rw [culam_def, culam_def]; congr 2; exact culamCount_comm y x z

/-- Symmetry of `IsPseudoUlam x y z` in `x` and `z`. -/
theorem isPseudoUlam_comm {x y z : ℕ} : IsPseudoUlam x y z ↔ IsPseudoUlam z y x := by
  rw [isPseudoUlam_iff, isPseudoUlam_iff, card_distinctOneOneSplits_comm]

/-- Symmetry of `IsProbablyNotUlam x y z` in `x` and `z`. -/
theorem isProbablyNotUlam_comm {x y z : ℕ} : IsProbablyNotUlam x y z ↔ IsProbablyNotUlam z y x := by
  rw [isProbablyNotUlam_iff, isProbablyNotUlam_iff, card_distinctOneOneSplits_comm]

private theorem update_iff_comm_aux {P₁ P₂ N₁ N₂ : Prop} (hP : P₁ ↔ P₂) (hN : N₁ ↔ N₂)
    {hx₁ hz₁ hx₂ hz₂ : Prop} (hx : hx₁ ↔ hx₂) (hz : hz₁ ↔ hz₂) :
    ((P₁ ∧ ¬ hx₁ ∧ ¬ hz₁) ∨ (N₁ ∧ Xor hx₁ hz₁)) ↔
      ((P₂ ∧ ¬ hz₂ ∧ ¬ hx₂) ∨ (N₂ ∧ Xor hz₂ hx₂)) := by
  simp only [Xor, hP, hN, hx, hz]; tauto

private theorem binWord₂_mem_ulamSet_comm_aux :
    ∀ n x y z : ℕ, x + z = n → (binWord₂ x y z ∈ ulamSet ↔ binWord₂ z y x ∈ ulamSet)
  | 0, x, y, z, hsum => by
    obtain rfl : x = 0 := by omega
    obtain rfl : z = 0 := by omega
    rfl
  | n + 1, x, y, z, hsum => by
    rw [mem_ulamSet_binWord₂_iff_update x y z, mem_ulamSet_binWord₂_iff_update z y x]
    have hx : (0 < x → binWord₂ (x - 1) y z ∉ ulamSet) ↔
        ¬ (0 < x ∧ binWord₂ (x - 1) y z ∈ ulamSet) := not_and.symm
    have hz : (0 < z → binWord₂ x y (z - 1) ∉ ulamSet) ↔
        ¬ (0 < z ∧ binWord₂ x y (z - 1) ∈ ulamSet) := not_and.symm
    have hx' : (0 < x → binWord₂ z y (x - 1) ∉ ulamSet) ↔
        ¬ (0 < x ∧ binWord₂ z y (x - 1) ∈ ulamSet) := not_and.symm
    have hz' : (0 < z → binWord₂ (z - 1) y x ∉ ulamSet) ↔
        ¬ (0 < z ∧ binWord₂ (z - 1) y x ∈ ulamSet) := not_and.symm
    rw [hx, hz, hx', hz']
    exact update_iff_comm_aux isPseudoUlam_comm isProbablyNotUlam_comm
      (and_congr_right fun _ ↦ binWord₂_mem_ulamSet_comm_aux n (x - 1) y z (by omega))
      (and_congr_right fun _ ↦ binWord₂_mem_ulamSet_comm_aux n x y (z - 1) (by omega))

/-- Symmetry of `ulamPairSet y` in `(x, z)`. -/
theorem mem_ulamPairSet_comm {y x z : ℕ} : (x, z) ∈ ulamPairSet y ↔ (z, x) ∈ ulamPairSet y := by
  rw [mem_ulamPairSet_iff, mem_ulamPairSet_iff]
  exact binWord₂_mem_ulamSet_comm_aux (x + z) x y z rfl

private theorem card_filter_parity_eq_of_iff (s t : Finset ℕ) (r : ℕ)
    (h1 : ∀ a ∈ s, a % 2 = r → a / 2 ∈ t) (h2 : ∀ b ∈ t, 2 * b + r ∈ s) (hr : r < 2) :
    (s.filter fun a ↦ a % 2 = r).card = t.card :=
  Finset.card_nbij' (fun a ↦ a / 2) (fun b ↦ 2 * b + r)
    (fun a ha ↦ by simp only [Finset.mem_coe, Finset.mem_filter] at ha; exact h1 a ha.1 ha.2)
    (fun b hb ↦ by simp only [Finset.mem_coe, Finset.mem_filter]; exact ⟨h2 b hb, by omega⟩)
    (fun a ha ↦ by simp only [Finset.mem_coe, Finset.mem_filter] at ha; dsimp only; omega)
    (fun _ _ ↦ by dsimp only; omega)

private theorem card_oneOneSplits_two_mul (x y' z : ℕ) :
    (oneOneSplits x (2 * y') z).card =
      (oneOneSplits (x / 2) y' (z / 2)).card +
        if x % 2 = 0 ∧ z % 2 = 0 ∧ 0 < y' then
          (oneOneSplits (x / 2) (y' - 1) (z / 2)).card
        else 0 := by
  rw [← Finset.card_filter_add_card_filter_not (s := oneOneSplits x (2 * y') z) (· % 2 = 0)]
  congr 1
  · refine card_filter_parity_eq_of_iff _ _ 0 (fun a ha hae ↦ ?_) (fun b hb ↦ ?_) (by omega)
    · rw [mem_oneOneSplits_iff] at ha ⊢; rcases ha with ⟨h1, h2, h3⟩
      rw [show a = 2 * (a / 2) by omega, land_two_mul_eq_zero_iff] at h2
      rw [show 2 * y' - a = 2 * (y' - a / 2) by omega, two_mul_land_eq_zero_iff] at h3
      exact ⟨by omega, h2, h3⟩
    · rw [mem_oneOneSplits_iff] at hb ⊢
      exact ⟨by omega, (land_two_mul_eq_zero_iff x b).mpr hb.2.1,
        by rw [show 2 * y' - (2 * b + 0) = 2 * (y' - b) by omega,
          two_mul_land_eq_zero_iff]; exact hb.2.2⟩
  · have hcongr : (oneOneSplits x (2 * y') z).filter (fun a ↦ ¬ a % 2 = 0) =
        (oneOneSplits x (2 * y') z).filter (fun a ↦ a % 2 = 1) := by
      ext a; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by omega
    rw [hcongr]; split_ifs with hcond
    · refine card_filter_parity_eq_of_iff _ _ 1 (fun a ha hao ↦ ?_) (fun b hb ↦ ?_) (by omega)
      · rw [mem_oneOneSplits_iff] at ha ⊢; rcases ha with ⟨h1, h2, h3⟩
        rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at h2
        rw [show 2 * y' - a = 2 * (y' - 1 - a / 2) + 1 by omega,
          two_mul_add_one_land_eq_zero_iff] at h3
        exact ⟨by omega, h2.2, h3.2⟩
      · rw [mem_oneOneSplits_iff] at hb ⊢
        refine ⟨by omega, (land_two_mul_add_one_eq_zero_iff x b).mpr ⟨hcond.1, hb.2.1⟩, ?_⟩
        rw [show 2 * y' - (2 * b + 1) = 2 * (y' - 1 - b) + 1 by omega,
          two_mul_add_one_land_eq_zero_iff]
        exact ⟨hcond.2.1, hb.2.2⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hao; rw [mem_oneOneSplits_iff] at ha
      have h1 := ha.1; have h2 := ha.2.1; have h3 := ha.2.2
      rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at h2
      rw [show 2 * y' - a = 2 * ((2 * y' - a) / 2) + 1 by omega,
        two_mul_add_one_land_eq_zero_iff] at h3
      omega

private theorem oneOneSplits_two_mul_add_one_of_odd_left {x y' z : ℕ}
    (hx : x % 2 = 1) (hz : z % 2 = 0) :
    oneOneSplits x (2 * y' + 1) z = oneOneSplits x (2 * y') z := by
  ext a; simp only [mem_oneOneSplits_iff]; constructor
  · rintro ⟨hle, hxa, hza⟩
    have ha : a % 2 = 0 := by
      by_contra hao
      rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at hxa; omega
    refine ⟨by omega, hxa, ?_⟩
    rw [show 2 * y' + 1 - a = (2 * y' - a) + 1 by omega,
      land_add_one_of_even (by omega) hz] at hza; exact hza
  · rintro ⟨hle, hxa, hza⟩
    have ha : a % 2 = 0 := by
      by_contra hao
      rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at hxa; omega
    refine ⟨by omega, hxa, ?_⟩
    rw [show 2 * y' + 1 - a = (2 * y' - a) + 1 by omega, land_add_one_of_even (by omega) hz]
    exact hza

/-- When `y` and `x + z` are both odd, `culamCount y x z = culamCount (y - 1) x z`. -/
theorem culamCount_eq_sub_one_of_odd {x y z : ℕ} (hy : Odd y) (hxz : Odd (x + z)) :
    culamCount y x z = culamCount (y - 1) x z := by
  obtain ⟨y', rfl⟩ := hy
  rw [Nat.add_one_sub_one, culamCount_def, culamCount_def]
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
  · rw [Nat.odd_iff] at hxz; omega
  · rw [card_oneOneSplits_comm x, card_oneOneSplits_comm x,
      oneOneSplits_two_mul_add_one_of_odd_left hz hx]
  · rw [oneOneSplits_two_mul_add_one_of_odd_left hx hz]
  · rw [Nat.odd_iff] at hxz; omega

private theorem card_oneOneSplits_eq_one_of_add_eq_two_pow_sub_one :
    ∀ k u v y : ℕ, u + v = 2 ^ k - 1 → y < 2 ^ k → (oneOneSplits u y v).card = 1
  | 0, u, v, y, _, hy => by
    obtain rfl : y = 0 := by omega
    rw [← culamCount_def, culamCount_zero]
  | k + 1, u, v, y, huv, hy => by
    have huv_odd : Odd (u + v) := by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Nat.odd_iff, huv, pow_succ']; omega
    rcases Nat.even_or_odd' y with ⟨y', rfl | rfl⟩
    · rw [card_oneOneSplits_two_mul]
      simp only [show ¬ (u % 2 = 0 ∧ v % 2 = 0 ∧ 0 < y') by
        intro h; rw [Nat.odd_iff] at huv_odd; omega, ↓reduceIte, Nat.add_zero]
      exact card_oneOneSplits_eq_one_of_add_eq_two_pow_sub_one k (u / 2) (v / 2) y'
        (by rw [pow_succ'] at huv; omega) (by rw [pow_succ'] at hy; omega)
    · have hcc := culamCount_eq_sub_one_of_odd (y := 2 * y' + 1) ⟨y', rfl⟩ huv_odd
      rw [culamCount_def, culamCount_def, Nat.add_one_sub_one, card_oneOneSplits_two_mul] at hcc
      simp only [show ¬ (u % 2 = 0 ∧ v % 2 = 0 ∧ 0 < y') by
        intro h; rw [Nat.odd_iff] at huv_odd; omega, ↓reduceIte, Nat.add_zero] at hcc
      rw [hcc]; exact card_oneOneSplits_eq_one_of_add_eq_two_pow_sub_one k (u / 2) (v / 2) y'
        (by rw [pow_succ'] at huv; omega) (by rw [pow_succ'] at hy; omega)

/-! ### Diagonal `x + z = y`, pseudo-Ulam parity, and checkerboard -/

private theorem testBit_eq_true_of_pow_le_lt {y k : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) :
    y.testBit k = true := by
  by_contra hfalse
  have hlt : y < 2 ^ k := Nat.lt_of_testBit k (Bool.eq_false_iff.mpr hfalse) (by simp) fun j hj ↦ by
    have hpow1 : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    have hpow2 : 2 ^ k < 2 ^ j := Nat.pow_lt_pow_right (by decide) hj
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hhi hpow1), Nat.testBit_eq_false_of_lt hpow2]
  omega

private theorem split_of_zero_run_left {x y z u v : ℕ} (hsum : x + z = y) (hxzl : x &&& z = 0)
    (huv : u < v) (hxv : x.testBit v = true)
    (hzero : ∀ r, u ≤ r → r < v → x.testBit r = false ∧ z.testBit r = false) :
    ∃ a b : ℕ, a + b = y ∧ x &&& a = 0 ∧ b &&& z = 0 ∧ a ≠ z ∧ b ≠ x ∧
      a.testBit u = true ∧ b.testBit u = true ∧
      (∀ r < u, a.testBit r = z.testBit r ∧ b.testBit r = x.testBit r) := by
  let m₁ := (2 ^ v - 1) ^^^ (2 ^ u - 1); let m₂ := 2 ^ v ^^^ 2 ^ u
  let a := z ^^^ m₁; let b := x ^^^ m₂
  have hm₁_bit : ∀ r, m₁.testBit r = decide (u ≤ r ∧ r < v) := fun r ↦ by
    simp only [m₁, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    by_cases hru : r < u <;> by_cases hrv : r < v <;> simp [hru, hrv] <;> omega
  have hm₂_bit : ∀ r, m₂.testBit r = decide (r = u ∨ r = v) := fun r ↦ by
    simp only [m₂, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hru : u = r <;> by_cases hrv : v = r <;> simp [hru, hrv] <;> omega
  have hzv : z.testBit v = false := by
    by_contra hzt; have hbt := Nat.testBit_land x z v
    rw [hxzl, Nat.zero_testBit, hxv, Bool.eq_false_iff.not_left.mp hzt] at hbt; cases hbt
  have hzm₁ : z &&& m₁ = 0 := by
    rw [Nat.eq_iff_testBit_eq]; intro r; rw [Nat.testBit_land, Nat.zero_testBit, hm₁_bit]
    by_cases hr : u ≤ r ∧ r < v <;> simp [hr, fun h1 h2 ↦ (hzero r h1 h2).2]
  have hm₁_add : m₁ + 2 ^ u = 2 ^ v := by
    have hpow : 2 ^ u < 2 ^ v := Nat.pow_lt_pow_right (by decide) huv
    have hpos : 1 ≤ 2 ^ u := Nat.one_le_two_pow
    have hland : (2 ^ v - 1) &&& (2 ^ u - 1) = 2 ^ u - 1 := by
      rw [Nat.land_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)]
    have hxor := Nat.xor_add_two_mul_land (2 ^ v - 1) (2 ^ u - 1); rw [hland] at hxor
    change m₁ + 2 * (2 ^ u - 1) = 2 ^ v - 1 + (2 ^ u - 1) at hxor; omega
  have ha_eq : a + 2 ^ u = z + 2 ^ v := by
    have hadd := Nat.add_eq_xor_iff.mpr hzm₁; change z + m₁ = a at hadd; omega
  have hxv_sub : (x ^^^ 2 ^ v) + 2 ^ v = x := by
    have hdisj : (x ^^^ 2 ^ v) &&& 2 ^ v = 0 := by
      rw [Nat.eq_iff_testBit_eq]; intro r
      rw [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hrv : v = r
      · subst hrv; simp [hxv]
      · simp [hrv]
    rw [Nat.add_eq_xor_iff.mpr hdisj, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hxu : x.testBit u = false := (hzero u le_rfl huv).1
  have hxb_add : b + 2 ^ v = x + 2 ^ u := by
    have hb_eq : b = (x ^^^ 2 ^ v) ^^^ 2 ^ u := by simp only [b, m₂, Nat.xor_assoc]
    have hdisj : (x ^^^ 2 ^ v) &&& 2 ^ u = 0 := by
      rw [Nat.eq_iff_testBit_eq]; intro r
      rw [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hru : u = r
      · subst hru; simp [hxu, show v ≠ u by omega]
      · simp [hru]
    have hadd := Nat.add_eq_xor_iff.mpr hdisj; rw [← hb_eq] at hadd; omega
  have hxa : x &&& a = 0 := by
    rw [Nat.eq_iff_testBit_eq]; intro r
    rw [Nat.testBit_land, Nat.zero_testBit, show a.testBit r = (z.testBit r != m₁.testBit r)
      from Nat.testBit_xor _ _ _, hm₁_bit]
    by_cases hr : u ≤ r ∧ r < v
    · simp [hr, (hzero r hr.1 hr.2).1]
    · have hxzr := Nat.testBit_land x z r; rw [hxzl, Nat.zero_testBit] at hxzr
      simp only [hr, decide_false, Bool.bne_false]; exact hxzr.symm
  have hbz : b &&& z = 0 := by
    rw [Nat.eq_iff_testBit_eq]; intro r
    rw [Nat.testBit_land, Nat.zero_testBit, show b.testBit r = (x.testBit r != m₂.testBit r)
      from Nat.testBit_xor _ _ _, hm₂_bit]
    by_cases hru : r = u
    · subst hru; simp [(hzero r le_rfl huv).2]
    · by_cases hrv : r = v
      · subst hrv; simp [hzv]
      · have hxzr := Nat.testBit_land x z r; rw [hxzl, Nat.zero_testBit] at hxzr
        simp only [hru, hrv, or_self, decide_false, Bool.bne_false]; exact hxzr.symm
  have hau : a.testBit u = true := by
    simp [a, Nat.testBit_xor, hm₁_bit, huv, (hzero u le_rfl huv).2]
  have hbu : b.testBit u = true := by simp [b, Nat.testBit_xor, hm₂_bit, hxu]
  have hlt : ∀ r < u, a.testBit r = z.testBit r ∧ b.testBit r = x.testBit r := fun r hr ↦ by
    simp [a, b, Nat.testBit_xor, hm₁_bit, hm₂_bit, show ¬ (u ≤ r ∧ r < v) by omega,
      show r ≠ u by omega, show r ≠ v by omega]
  have hnaz : a ≠ z := fun h ↦ by
    have h1 := hau; rw [h, (hzero u le_rfl huv).2] at h1; cases h1
  have hnbx : b ≠ x := fun h ↦ by
    have h1 := hbu; rw [h, hxu] at h1; cases h1
  exact ⟨a, b, by omega, hxa, hbz, hnaz, hnbx, hau, hbu, hlt⟩

private theorem split_of_zero_run {x y z u v : ℕ} (hsum : x + z = y) (hxzl : x &&& z = 0)
    (huv : u < v) (hv : y.testBit v = true)
    (hzero : ∀ r, u ≤ r → r < v → y.testBit r = false) :
    ∃ a ∈ distinctOneOneSplits x y z,
      a.testBit u = true ∧ ∀ r < u, a.testBit r = z.testBit r := by
  have hy_lor : y = x ||| z := hsum.symm.trans (Nat.add_eq_lor_iff.mpr hxzl)
  have hzero_xz : ∀ r, u ≤ r → r < v → x.testBit r = false ∧ z.testBit r = false :=
    fun r h1 h2 ↦ by
      have hyt := hzero r h1 h2
      rw [hy_lor, Nat.testBit_lor, Bool.or_eq_false_iff] at hyt; exact hyt
  have hv_xz : x.testBit v = true ∨ z.testBit v = true := by
    have hyt := hv; rw [hy_lor, Nat.testBit_lor, Bool.or_eq_true] at hyt; exact hyt
  rcases hv_xz with hxv | hzv
  · obtain ⟨a, b, hab, hxa, hbz, hnaz, _, hau, _, hlt⟩ :=
      split_of_zero_run_left hsum hxzl huv hxv hzero_xz
    refine ⟨a, mem_distinctOneOneSplits_iff.mpr ⟨by omega, hxa,
      by rw [show y - a = b by omega]; exact hbz, fun h ↦ hnaz h.2⟩, hau, fun r hr ↦ (hlt r hr).1⟩
  · have hsum' : z + x = y := by omega
    have hxzl' : z &&& x = 0 := by rw [Nat.land_comm]; exact hxzl
    obtain ⟨b, a, hba, hzb, hax, _, hnaz, _, hau, hlt⟩ :=
      split_of_zero_run_left hsum' hxzl' huv hzv fun r h1 h2 ↦ (hzero_xz r h1 h2).symm
    refine ⟨a, mem_distinctOneOneSplits_iff.mpr ⟨by omega, by rw [Nat.land_comm]; exact hax,
      by rw [show y - a = b by omega, Nat.land_comm]; exact hzb, fun h ↦ hnaz h.2⟩,
      hau, fun r hr ↦ (hlt r hr).2⟩

/-- If `0 < y`, `x + z = y`, `¬ IsZumkeller y`, and `binWord₁ x z ∈ ulamSet`, then
`binWord₂ x y z` has at least two distinct `(1, 1)` decompositions, is not in `ulamSet`, and has
`culam y x z = 2`. -/
theorem mem_ulam_not_zumkeller_add_eq {x y z : ℕ} (hy : 0 < y) (hsum : x + z = y)
    (hnz : ¬ IsZumkeller y) (hxz : binWord₁ x z ∈ ulamSet) :
    2 ≤ (distinctOneOneSplits x y z).card ∧ binWord₂ x y z ∉ ulamSet ∧ culam y x z = 2 := by
  have hxzl : x &&& z = 0 := (binWord₁_mem_ulamSet_iff_land_eq_zero x z).mp hxz
  let k := Nat.log 2 y
  have hlo : 2 ^ k ≤ y := Nat.pow_log_le_self 2 (by omega)
  have hhi : y < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) y
  have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hcomp_ge : 2 ≤ (2 ^ (k + 1) - 1 - y).popcount := by
    by_contra hlt; apply hnz; rw [isZumkeller_iff_cases hlo hhi]
    rcases show (2 ^ (k + 1) - 1 - y).popcount = 0 ∨
        (2 ^ (k + 1) - 1 - y).popcount = 1 by omega with h0 | h1
    · rw [Nat.popcount_eq_zero_iff] at h0; left; rw [pow_succ'] at hhi ⊢; omega
    · obtain ⟨a, ha⟩ := Nat.popcount_eq_one_iff.mp h1
      have ha_lt : a < k := by
        by_contra hge; have hpow : 2 ^ k ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ'] at hhi; omega
      rcases eq_or_ne a 0 with rfl | ha0
      · right; left; rw [pow_zero] at ha; rw [pow_succ'] at hhi ⊢; exact ⟨ha_lt, by omega⟩
      · right; right; rw [pow_succ'] at hhi ⊢
        exact ⟨a, Nat.pos_of_ne_zero ha0, ha_lt, by omega⟩
  rw [Nat.popcount_def] at hcomp_ge
  let S := Finset.equivBitIndices (2 ^ (k + 1) - 1 - y)
  have hS : 1 < S.card := by dsimp [S]; omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hS
  have hbit_zero : ∀ r ∈ S, r < k ∧ y.testBit r = false := fun r hr ↦ by
    simp only [S, Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] at hr
    rw [show 2 ^ (k + 1) - 1 - y = 2 ^ (k + 1) - (y + 1) by rw [pow_succ'] at hhi ⊢; omega,
      Nat.testBit_two_pow_sub_succ hhi] at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hr
    have hne_k : r ≠ k := fun h ↦ by
      have htk := testBit_eq_true_of_pow_le_lt hlo hhi; rw [← h, hr.2] at htk; cases htk
    exact ⟨by omega, hr.2⟩
  wlog hij : i₁ < i₂ generalizing i₁ i₂
  · exact this i₂ hi₂ i₁ hi₁ hne.symm (by omega)
  obtain ⟨hi_lt, hi_bit⟩ := hbit_zero i₁ hi₁; obtain ⟨hj_lt, hj_bit⟩ := hbit_zero i₂ hi₂
  have hk_bit : y.testBit k = true := testBit_eq_true_of_pow_le_lt hlo hhi
  classical
  have hq_ex : ∃ m, i₂ < m ∧ y.testBit m = true := ⟨k, hj_lt, hk_bit⟩
  have hp_ex : ∃ m, i₁ < m ∧ y.testBit m = true := ⟨k, hi_lt, hk_bit⟩
  have hq_spec := Nat.find_spec hq_ex; have hp_spec := Nat.find_spec hp_ex
  have hq_zero : ∀ r, i₂ ≤ r → r < Nat.find hq_ex → y.testBit r = false := fun r h1 h2 ↦
    (eq_or_lt_of_le h1).elim (fun h ↦ h ▸ hj_bit) fun h1' ↦ by
      have hnm := Nat.find_min hq_ex h2; push Not at hnm; exact Bool.eq_false_iff.mpr (hnm h1')
  have hp_zero : ∀ r, i₁ ≤ r → r < Nat.find hp_ex → y.testBit r = false := fun r h1 h2 ↦
    (eq_or_lt_of_le h1).elim (fun h ↦ h ▸ hi_bit) fun h1' ↦ by
      have hnm := Nat.find_min hp_ex h2; push Not at hnm; exact Bool.eq_false_iff.mpr (hnm h1')
  obtain ⟨a₁, ha₁_mem, _, ha₁_lt⟩ := split_of_zero_run hsum hxzl hq_spec.1 hq_spec.2 hq_zero
  obtain ⟨a₂, ha₂_mem, ha₂_u, _⟩ := split_of_zero_run hsum hxzl hp_spec.1 hp_spec.2 hp_zero
  have ha_ne : a₁ ≠ a₂ := fun h ↦ by
    have h1 := ha₁_lt i₁ hij
    have hz_bit : z.testBit i₁ = false := by
      have hlor : y = x ||| z := hsum.symm.trans (Nat.add_eq_lor_iff.mpr hxzl)
      have hb := hi_bit; rw [hlor, Nat.testBit_lor, Bool.or_eq_false_iff] at hb; exact hb.2
    rw [h, ha₂_u, hz_bit] at h1; cases h1
  have hcard2 : 2 ≤ (distinctOneOneSplits x y z).card :=
    Finset.one_lt_card.mpr ⟨a₁, ha₁_mem, a₂, ha₂_mem, ha_ne⟩
  refine ⟨hcard2, not_mem_ulamSet_binWord₂_of_nonUlamPrior hcard2, ?_⟩
  have hle : 2 ≤ culamCount y x z := by
    rw [culamCount_def]; exact hcard2.trans (Finset.card_le_card fun a ha ↦ by
      have hm := mem_distinctOneOneSplits_iff.mp ha
      exact mem_oneOneSplits_iff.mpr ⟨hm.1, hm.2.1, hm.2.2.1⟩)
  rw [culam_def]; ext; simp [Nat.min_eq_right hle]

/-- For `0 < y` and `¬ IsZumkeller y`, `culam y x z = 1` if and only if `IsPseudoUlam x y z`. -/
theorem culam_eq_one_iff_isPseudoUlam_of_not_isZumkeller {x y z : ℕ}
    (hy : 0 < y) (hnz : ¬ IsZumkeller y) : culam y x z = 1 ↔ IsPseudoUlam x y z := by
  rw [culam_def, isPseudoUlam_iff, Fin.ext_iff, Fin.val_one]
  change min (culamCount y x z) 2 = 1 ↔ (distinctOneOneSplits x y z).card = 1
  rw [culamCount_def, show (min (oneOneSplits x y z).card 2 = 1) ↔
    (oneOneSplits x y z).card = 1 by omega]
  by_cases hsum : x + z = y
  · by_cases hxz : binWord₁ x z ∈ ulamSet
    · have ⟨_, _, hc⟩ := mem_ulam_not_zumkeller_add_eq hy hsum hnz hxz
      rw [culam_def, Fin.ext_iff] at hc
      change min (culamCount y x z) 2 = 2 at hc; rw [culamCount_def] at hc
      constructor <;> intro h <;> omega
    · have heq : distinctOneOneSplits x y z = oneOneSplits x y z := by
        rw [distinctOneOneSplits_def, Finset.filter_eq_self]
        intro a ha; rw [mem_oneOneSplits_iff] at ha; rintro ⟨_, rfl⟩
        exact hxz ((binWord₁_mem_ulamSet_iff_land_eq_zero x a).mpr ha.2.1)
      rw [heq]
  · rw [distinctOneOneSplits_eq_oneOneSplits_of_ne hsum]

private theorem even_not_isZumkeller_of_ne_two_pow_sub_two {y : ℕ} (hev : Even y)
    (hy : ∀ k : ℕ, y ≠ 2 ^ (k + 1) - 2) : 0 < y ∧ ¬ IsZumkeller y := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  refine ⟨Nat.pos_of_ne_zero hy0, fun hz ↦ ?_⟩
  let k := Nat.log 2 y
  have hlo : 2 ^ k ≤ y := Nat.pow_log_le_self 2 hy0
  have hhi : y < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) y
  rcases isZumkeller_cases hz hlo hhi with h1 | ⟨_, h2⟩ | ⟨a, ha0, hak, h3⟩
  · have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    exact Nat.not_odd_iff_even.mpr hev (by rw [Nat.odd_iff, h1, pow_succ']; omega)
  · exact hy k h2
  · have hpow : 2 ^ a < 2 ^ k := Nat.pow_lt_pow_right (by decide) hak
    have h2a_even : 2 ^ a % 2 = 0 := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha0; rw [pow_succ']; omega
    have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    exact Nat.not_odd_iff_even.mpr hev (by rw [Nat.odd_iff, h3, h2k]; omega)

private theorem distinctOneOneSplits_eq_oneOneSplits_of_even_card_le_one {x y z : ℕ}
    (hev : Even (x + z)) (hy : ∀ k : ℕ, y ≠ 2 ^ (k + 1) - 2)
    (hle : (distinctOneOneSplits x y z).card ≤ 1) :
    ¬ (x + z = y ∧ x &&& z = 0) ∧ distinctOneOneSplits x y z = oneOneSplits x y z := by
  have hnot : ¬ (x + z = y ∧ x &&& z = 0) := by
    rintro ⟨hsum, hxz⟩
    obtain ⟨hy_pos, hnz⟩ := even_not_isZumkeller_of_ne_two_pow_sub_two (hsum ▸ hev) hy
    have ⟨h2, _, _⟩ := mem_ulam_not_zumkeller_add_eq hy_pos hsum hnz
      ((binWord₁_mem_ulamSet_iff_land_eq_zero x z).mpr hxz)
    omega
  refine ⟨hnot, ?_⟩
  rw [distinctOneOneSplits_def, Finset.filter_eq_self]
  intro a ha; rw [mem_oneOneSplits_iff] at ha; rintro ⟨rfl, rfl⟩; exact hnot ⟨by omega, ha.2.1⟩

private theorem pos_left_of_isPseudoUlam_of_even {x y z : ℕ} (hev : Even (x + z))
    (hy : ∀ k : ℕ, y ≠ 2 ^ (k + 1) - 2) (hp : IsPseudoUlam x y z) : 0 < x := by
  by_contra hx0; obtain rfl : x = 0 := by omega
  have hze : z % 2 = 0 := by rw [Nat.even_iff] at hev; omega
  have hy_pos : 0 < y := by have := hy 0; omega
  have hcard : (distinctOneOneSplits 0 y z).card = 1 := isPseudoUlam_iff.mp hp
  obtain ⟨_, heq⟩ := distinctOneOneSplits_eq_oneOneSplits_of_even_card_le_one hev hy (by omega)
  have h2 : 2 ≤ (oneOneSplits 0 y z).card := Finset.one_lt_card.mpr
    ⟨y, mem_oneOneSplits_iff.mpr ⟨le_rfl, by simp, by simp⟩,
     y - 1, mem_oneOneSplits_iff.mpr ⟨by omega, by simp,
      by rw [show y - (y - 1) = 1 by omega, Nat.land_comm, Nat.and_one_is_mod, hze]⟩, by omega⟩
  rw [← heq, hcard] at h2; omega

private theorem ulam_from_less_land {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x &&& y ≠ 0 ∧ x &&& (y - 1) ≠ 0 ∧ (x - 1) &&& y ≠ 0) ∨
    (x &&& y = 0 ∧ x &&& (y - 1) = 0 ∧ (x - 1) &&& y ≠ 0) ∨
    (x &&& y = 0 ∧ x &&& (y - 1) ≠ 0 ∧ (x - 1) &&& y = 0) ∨
    (x &&& y ≠ 0 ∧ x &&& (y - 1) = 0 ∧ (x - 1) &&& y = 0) := by
  simpa only [binWord₁_mem_ulamSet_iff_land_eq_zero] using ulam_from_less hx hy

private theorem isPseudoUlam_sub_one_left_of_even {x y z : ℕ} (hev : Even (x + z))
    (hy : ∀ k : ℕ, y ≠ 2 ^ (k + 1) - 2) (hp : IsPseudoUlam x y z) :
    0 < x ∧ IsPseudoUlam (x - 1) y z := by
  have hx_pos : 0 < x := pos_left_of_isPseudoUlam_of_even hev hy hp
  have hcard : (distinctOneOneSplits x y z).card = 1 := isPseudoUlam_iff.mp hp
  obtain ⟨_, heq⟩ := distinctOneOneSplits_eq_oneOneSplits_of_even_card_le_one hev hy (by omega)
  rw [heq] at hcard; obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard
  have ha_mem : a ∈ oneOneSplits x y z := by rw [ha_eq]; exact Finset.mem_singleton_self a
  obtain ⟨ha_le, hxa, hza⟩ := mem_oneOneSplits_iff.mp ha_mem
  refine ⟨hx_pos, ?_⟩; rw [isPseudoUlam_iff]
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · have hz : z % 2 = 0 := by rw [Nat.even_iff] at hev; omega
    have hy_even : y % 2 = 0 := by
      by_contra hyo; rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
      · have hmem : a + 1 ∈ oneOneSplits x y z := mem_oneOneSplits_iff.mpr ⟨by omega,
          (land_add_one_of_even_right hx ha2).mpr hxa,
          by rw [show y - (a + 1) = (y - a) - 1 by omega]
             exact (land_sub_one_of_odd (by omega) hz).mpr hza⟩
        rw [ha_eq, Finset.mem_singleton] at hmem; omega
      · have hmem : a - 1 ∈ oneOneSplits x y z := mem_oneOneSplits_iff.mpr ⟨by omega,
          by rw [show a = (a - 1) + 1 by omega] at hxa
             exact (land_add_one_of_even_right hx (by omega)).mp hxa,
          by rw [show y - (a - 1) = (y - a) + 1 by omega]
             exact (land_add_one_of_even (by omega) hz).mpr hza⟩
        rw [ha_eq, Finset.mem_singleton] at hmem; omega
    rw [distinctOneOneSplits_eq_oneOneSplits_of_ne (by rw [Nat.even_iff] at hev; omega)]
    let t := a + a % 2; have ht_le : t ≤ y := by dsimp [t]; omega
    have htz : (y - t) &&& z = 0 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
      · simpa [t, ha2] using hza
      · rw [show y - t = (y - a) - 1 by dsimp [t]; omega]
        exact (land_sub_one_of_odd (by omega) hz).mpr hza
    have hs : oneOneSplits (x - 1) y z = {t} := by
      ext b; simp only [mem_oneOneSplits_iff, Finset.mem_singleton]; constructor
      · rintro ⟨hble, hxb, hzb⟩
        have hb2 : b % 2 = 0 := by
          by_contra hbo
          rw [show b = 2 * (b / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at hxb; omega
        rcases Nat.eq_zero_or_pos b with rfl | hb_pos
        · have h0 : 0 ∈ oneOneSplits x y z :=
            mem_oneOneSplits_iff.mpr ⟨Nat.zero_le y, by simp, hzb⟩
          rw [ha_eq, Finset.mem_singleton] at h0; dsimp [t]; omega
        · rcases ulam_from_less_land hx_pos hb_pos with
              ⟨_, _, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩
          · exact absurd hxb h3
          · have hm : b ∈ oneOneSplits x y z := mem_oneOneSplits_iff.mpr ⟨hble, h1, hzb⟩
            rw [ha_eq, Finset.mem_singleton] at hm; dsimp [t]; omega
          · have hm : b ∈ oneOneSplits x y z := mem_oneOneSplits_iff.mpr ⟨hble, h1, hzb⟩
            rw [ha_eq, Finset.mem_singleton] at hm; dsimp [t]; omega
          · have hm : b - 1 ∈ oneOneSplits x y z := mem_oneOneSplits_iff.mpr ⟨by omega, h2,
              by rw [show y - (b - 1) = (y - b) + 1 by omega]
                 exact (land_add_one_of_even (by omega) hz).mpr hzb⟩
            rw [ha_eq, Finset.mem_singleton] at hm; dsimp [t]; omega
      · rintro rfl; refine ⟨ht_le, ?_, htz⟩
        rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
        · rw [show t = a by dsimp [t]; omega]
          rcases Nat.eq_zero_or_pos a with rfl | ha_pos
          · simp
          · have hza1 : (y - (a - 1)) &&& z = 0 := by
              rw [show y - (a - 1) = (y - a) + 1 by omega]
              exact (land_add_one_of_even (by omega) hz).mpr hza
            have hxa1 : x &&& (a - 1) ≠ 0 := fun hc ↦ by
              have hm : a - 1 ∈ oneOneSplits x y z := mem_oneOneSplits_iff.mpr ⟨by omega, hc, hza1⟩
              rw [ha_eq, Finset.mem_singleton] at hm; omega
            have h := ulam_from_less_land hx_pos ha_pos; tauto
        · rw [show t = a + 1 by dsimp [t]; omega]
          have hxa1 : x &&& (a + 1) ≠ 0 := fun hc ↦ by
            have hm : a + 1 ∈ oneOneSplits x y z := mem_oneOneSplits_iff.mpr
              ⟨by dsimp [t] at ht_le; omega, hc, by simpa [t, ha2] using htz⟩
            rw [ha_eq, Finset.mem_singleton] at hm; omega
          have h := ulam_from_less_land hx_pos (by omega : 0 < a + 1); tauto
    rw [hs, Finset.card_singleton]
  · have hz : z % 2 = 1 := by rw [Nat.even_iff] at hev; omega
    have ha_even : a % 2 = 0 := by
      by_contra hao
      rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at hxa; omega
    have hya_even : (y - a) % 2 = 0 := by
      by_contra hyao
      rw [show y - a = 2 * ((y - a) / 2) + 1 by omega,
        two_mul_add_one_land_eq_zero_iff] at hza; omega
    rw [distinctOneOneSplits_eq_oneOneSplits_of_ne (by omega)]
    have hs : oneOneSplits (x - 1) y z = oneOneSplits x y z := by
      ext b; simp only [mem_oneOneSplits_iff]; constructor
      · rintro ⟨hble, hxb, hzb⟩
        have hyb_even : (y - b) % 2 = 0 := by
          by_contra hybo
          rw [show y - b = 2 * ((y - b) / 2) + 1 by omega,
            two_mul_add_one_land_eq_zero_iff] at hzb; omega
        exact ⟨hble, (land_sub_one_of_odd hx (by omega : b % 2 = 0)).mp hxb, hzb⟩
      · rintro ⟨hble, hxb, hzb⟩
        have hb_even : b % 2 = 0 := by
          by_contra hbo
          rw [show b = 2 * (b / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at hxb; omega
        exact ⟨hble, (land_sub_one_of_odd hx hb_even).mpr hxb, hzb⟩
    rw [hs, ha_eq, Finset.card_singleton]

/-- If `x + z` is even, `y ≠ 2 ^ (k + 1) - 2` for all `k`, and `binWord₂ x y z` is pseudo-Ulam,
then `0 < x`, `0 < z`, and both `binWord₂ (x - 1) y z` and `binWord₂ x y (z - 1)` are also
pseudo-Ulam. -/
theorem isPseudoUlam_sub_one_of_even {x y z : ℕ} (hev : Even (x + z))
    (hy : ∀ k : ℕ, y ≠ 2 ^ (k + 1) - 2) (hp : IsPseudoUlam x y z) :
    0 < x ∧ 0 < z ∧ IsPseudoUlam (x - 1) y z ∧ IsPseudoUlam x y (z - 1) := by
  obtain ⟨hx, hpx⟩ := isPseudoUlam_sub_one_left_of_even hev hy hp
  obtain ⟨hz, hpz⟩ := isPseudoUlam_sub_one_left_of_even (by rwa [Nat.add_comm]) hy
    (isPseudoUlam_comm.mp hp)
  exact ⟨hx, hz, hpx, isPseudoUlam_comm.mp hpz⟩

private theorem pos_of_isProbablyNotUlam_of_even {x y z : ℕ} (hev : Even (x + z))
    (hy : ∀ k : ℕ, y ≠ 2 ^ (k + 1) - 2) (hp : IsProbablyNotUlam x y z) : 0 < x ∧ 0 < z := by
  have hleft : ∀ u v : ℕ, Even (u + v) → IsProbablyNotUlam u y v → 0 < u := by
    intro u v huv hpn; by_contra hu0; obtain rfl : u = 0 := by omega
    have hv_even : v % 2 = 0 := by rw [Nat.even_iff] at huv; omega
    have hy_pos : 0 < y := by have := hy 0; omega
    rw [isProbablyNotUlam_iff, Finset.card_eq_zero] at hpn
    have hmem : y - 1 ∈ distinctOneOneSplits 0 y v := mem_distinctOneOneSplits_iff.mpr
      ⟨by omega, by simp,
       by rw [show y - (y - 1) = 1 by omega, Nat.land_comm, Nat.and_one_is_mod, hv_even],
       fun h ↦ by omega⟩
    rw [hpn] at hmem; simp at hmem
  exact ⟨hleft x z hev hp, hleft z x (by rwa [Nat.add_comm]) (isProbablyNotUlam_comm.mp hp)⟩

private theorem step_distinctOneOneSplits {x y z a : ℕ} (hx : 0 < x) (hz : 0 < z)
    (h0 : distinctOneOneSplits x y z = ∅) (hnot : ¬ (x + z = y ∧ x &&& z = 0))
    (ha : a ∈ distinctOneOneSplits (x - 1) y z) : a - 1 ∈ distinctOneOneSplits x y (z - 1) := by
  have hnmem : ∀ c ≤ y, x &&& c = 0 → (y - c) &&& z = 0 → x = y - c ∧ c = z :=
    fun c h1 h2 h3 ↦ by
      by_contra h'
      have hm : c ∈ distinctOneOneSplits x y z := mem_distinctOneOneSplits_iff.mpr ⟨h1, h2, h3, h'⟩
      rw [h0] at hm; simp at hm
  obtain ⟨hle, hxa, hza, hne⟩ := mem_distinctOneOneSplits_iff.mp ha
  have ha_pos : 0 < a := by
    by_contra ha0; obtain rfl : a = 0 := by omega
    have h0m : 0 ∈ distinctOneOneSplits x y z := mem_distinctOneOneSplits_iff.mpr
      ⟨Nat.zero_le y, by simp, hza, fun h ↦ by omega⟩
    rw [h0] at h0m; simp at h0m
  have hxa_ne : x &&& a ≠ 0 := fun hc ↦ by
    have heq := hnmem a hle hc hza; exact hnot ⟨by omega, heq.2 ▸ hc⟩
  have hxa1 : x &&& (a - 1) = 0 := by have h := ulam_from_less_land hx ha_pos; tauto
  have hyza_ne : (y - (a - 1)) &&& z ≠ 0 := fun hc ↦ by
    have heq := hnmem (a - 1) (by omega) hxa1 hc; exact hnot ⟨by omega, heq.2 ▸ hxa1⟩
  have hyaz1 : (y - (a - 1)) &&& (z - 1) = 0 := by
    have h := ulam_from_less_land (by omega : 0 < y - (a - 1)) hz
    rw [show y - (a - 1) - 1 = y - a by omega] at h; tauto
  exact mem_distinctOneOneSplits_iff.mpr ⟨by omega, hxa1, hyaz1, fun h ↦ hne ⟨by omega, by omega⟩⟩

private theorem card_distinctOneOneSplits_sub_one_comm_eq {x y z : ℕ}
    (hx : 0 < x) (hz : 0 < z) (h0 : distinctOneOneSplits x y z = ∅)
    (hnot : ¬ (x + z = y ∧ x &&& z = 0)) :
    (distinctOneOneSplits (x - 1) y z).card = (distinctOneOneSplits x y (z - 1)).card := by
  have hle : ∀ u v : ℕ, 0 < u → 0 < v → distinctOneOneSplits u y v = ∅ →
      ¬ (u + v = y ∧ u &&& v = 0) →
      (distinctOneOneSplits (u - 1) y v).card ≤ (distinctOneOneSplits u y (v - 1)).card := by
    intro u v hu hv h0' hnot'
    refine Finset.card_le_card_of_injOn (fun a ↦ a - 1)
      (fun a ha ↦ Finset.mem_coe.mpr (step_distinctOneOneSplits hu hv h0' hnot' ha)) ?_
    intro a₁ ha₁ a₂ ha₂ heq
    have hpos : ∀ a ∈ distinctOneOneSplits (u - 1) y v, 0 < a := fun a ha ↦ by
      by_contra ha0; obtain rfl : a = 0 := by omega
      have h0m : 0 ∈ distinctOneOneSplits u y v := mem_distinctOneOneSplits_iff.mpr
        ⟨Nat.zero_le y, by simp, (mem_distinctOneOneSplits_iff.mp ha).2.2.1, fun h ↦ by omega⟩
      rw [h0'] at h0m; simp at h0m
    have h1 := hpos a₁ ha₁; have h2 := hpos a₂ ha₂; dsimp only at heq; omega
  have h0_symm : distinctOneOneSplits z y x = ∅ := Finset.card_eq_zero.mp
    ((card_distinctOneOneSplits_comm z y x).trans (Finset.card_eq_zero.mpr h0))
  have hnot_symm : ¬ (z + x = y ∧ z &&& x = 0) := fun ⟨h1, h2⟩ ↦
    hnot ⟨by omega, by rwa [Nat.land_comm]⟩
  have hle1 := hle x z hx hz h0 hnot
  have hle2 := hle z x hz hx h0_symm hnot_symm
  rw [card_distinctOneOneSplits_comm (z - 1) y x,
    card_distinctOneOneSplits_comm z y (x - 1)] at hle2; omega

private theorem odd_add_of_mem_ulamSet_aux (m : ℕ) (hm : ∀ k : ℕ, m ≠ 2 ^ (k + 1) - 2) :
    ∀ n x z : ℕ, x + z = n → binWord₂ x m z ∈ ulamSet → Odd (x + z) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x z hsum hw; by_contra hnot_odd
    have hev : Even (x + z) := Nat.not_odd_iff_even.mp hnot_odd
    have hev_n : n % 2 = 0 := by rw [Nat.even_iff] at hev; omega
    have hpseudo_of_pred : ∀ u v : ℕ, 0 < n → u + v = n - 1 →
        (binWord₂ u m v ∈ ulamSet ↔ IsPseudoUlam u m v) := fun u v hn0 huv ↦
      mem_ulamSet_binWord₂_iff_isPseudoUlam_of_not_pred
        (fun hu hmem ↦ Nat.not_odd_iff_even.mpr (by rw [Nat.even_iff]; omega)
          (ih (n - 2) (by omega) (u - 1) v (by omega) hmem))
        (fun hv hmem ↦ Nat.not_odd_iff_even.mpr (by rw [Nat.even_iff]; omega)
          (ih (n - 2) (by omega) u (v - 1) (by omega) hmem))
    rw [mem_ulamSet_binWord₂_iff_update] at hw
    rcases hw with ⟨hp, hnx, _⟩ | ⟨hpn, hxor⟩
    · obtain ⟨hx_pos, _, hpx, _⟩ := isPseudoUlam_sub_one_of_even hev hm hp
      exact hnx hx_pos ((hpseudo_of_pred (x - 1) z (by omega) (by omega)).mpr hpx)
    · obtain ⟨hx_pos, hz_pos⟩ := pos_of_isProbablyNotUlam_of_even hev hm hpn
      have h0 : distinctOneOneSplits x m z = ∅ :=
        Finset.card_eq_zero.mp (isProbablyNotUlam_iff.mp hpn)
      obtain ⟨hnot, _⟩ :=
        distinctOneOneSplits_eq_oneOneSplits_of_even_card_le_one hev hm (by rw [h0]; simp)
      have hcard_eq := card_distinctOneOneSplits_sub_one_comm_eq hx_pos hz_pos h0 hnot
      have heqv : binWord₂ (x - 1) m z ∈ ulamSet ↔ binWord₂ x m (z - 1) ∈ ulamSet := by
        rw [hpseudo_of_pred (x - 1) z (by omega) (by omega),
          hpseudo_of_pred x (z - 1) (by omega) (by omega),
          isPseudoUlam_iff, isPseudoUlam_iff, hcard_eq]
      rcases hxor with ⟨⟨_, hL⟩, hR⟩ | ⟨⟨_, hR⟩, hL⟩
      · exact hR ⟨hz_pos, heqv.mp hL⟩
      · exact hL ⟨hx_pos, heqv.mpr hR⟩

/-- Checkerboard lemma: if `binWord₂ x y z ∈ ulamSet` and `y ≠ 2 ^ (k + 1) - 2` for all `k > 0`,
then `x + z` is odd. -/
theorem odd_add_of_mem_ulamSet {x y z : ℕ} (hw : binWord₂ x y z ∈ ulamSet)
    (hy : ∀ k : ℕ, 0 < k → y ≠ 2 ^ (k + 1) - 2) : Odd (x + z) := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact (easy_cases_zero x z).mp hw
  · exact odd_add_of_mem_ulamSet_aux y
      (fun k ↦ by cases k with | zero => exact hy0 | succ m => exact hy (m + 1) (Nat.succ_pos m))
      (x + z) x z rfl hw

/-- If `y` is not Zumkeller, then `(x, z) ∈ ulamPairSet y ↔ Odd (x + z) ∧ culam y x z = 1`. -/
theorem mem_ulamPairSet_iff_of_not_isZumkeller {y x z : ℕ} (hy : ¬ IsZumkeller y) :
    (x, z) ∈ ulamPairSet y ↔ Odd (x + z) ∧ culam y x z = 1 := by
  rw [mem_ulamPairSet_iff]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [easy_cases_zero, culam_zero]
  · have hy_pos : 0 < y := Nat.pos_of_ne_zero hy0
    have hne : ∀ k : ℕ, 0 < k → y ≠ 2 ^ (k + 1) - 2 := fun k hk h ↦ by
      apply hy; rw [h, isZumkeller_iff_exists_two_pow_sub]
      exact ⟨k + 1, 0, by omega, by omega, by rw [pow_zero]; omega⟩
    have hpred : Odd (x + z) → ∀ u v : ℕ, u + v = x + z - 1 → binWord₂ u y v ∉ ulamSet :=
      fun hodd u v huv hm ↦
        Nat.not_odd_iff_even.mpr (by rw [Nat.odd_iff] at hodd; rw [Nat.even_iff]; omega)
          (odd_add_of_mem_ulamSet hm hne)
    constructor
    · intro hw; have hodd : Odd (x + z) := odd_add_of_mem_ulamSet hw hne
      refine ⟨hodd, (culam_eq_one_iff_isPseudoUlam_of_not_isZumkeller hy_pos hy).mpr ?_⟩
      exact (mem_ulamSet_binWord₂_iff_isPseudoUlam_of_not_pred
        (fun _ ↦ hpred hodd (x - 1) z (by omega))
        (fun _ ↦ hpred hodd x (z - 1) (by omega))).mp hw
    · rintro ⟨hodd, hc⟩
      have hp := (culam_eq_one_iff_isPseudoUlam_of_not_isZumkeller hy_pos hy).mp hc
      exact (mem_ulamSet_binWord₂_iff_isPseudoUlam_of_not_pred
        (fun _ ↦ hpred hodd (x - 1) z (by omega))
        (fun _ ↦ hpred hodd x (z - 1) (by omega))).mpr hp

/-! ### Almost-checkerboard for `y = 2 ^ (k + 1) - 2` -/

private theorem culamCount_two_pow_sub_one_eq_one_iff :
    ∀ k u v : ℕ, (oneOneSplits u (2 ^ k - 1) v).card = 1 ↔ (u + v) % 2 ^ k = 2 ^ k - 1
  | 0, u, v => by simp [← culamCount_def, Nat.mod_one]
  | k + 1, u, v => by
    let P := 2 ^ k; have hP : 1 ≤ P := Nat.one_le_two_pow
    have hP2 : 2 ^ (k + 1) = 2 * P := pow_succ' 2 k
    rcases Nat.even_or_odd (u + v) with hev | hodd
    · have hne : (u + v) % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1 := fun h ↦ by
        have hd : u + v = (2 * P) * ((u + v) / (2 * P)) + (2 * P - 1) := by
          have hdiv := (Nat.div_add_mod (u + v) (2 ^ (k + 1))).symm; rw [h, hP2] at hdiv; exact hdiv
        have hmul : ((2 * P) * ((u + v) / (2 * P))) % 2 = 0 := by rw [Nat.mul_assoc]; omega
        rw [Nat.even_iff] at hev; omega
      simp only [hne, iff_false]
      rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
        rcases Nat.mod_two_eq_zero_or_one v with hv | hv
      · intro hc; obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hc
        have ha_mem : a ∈ oneOneSplits u (2 ^ (k + 1) - 1) v := by
          rw [ha_eq]; exact Finset.mem_singleton_self a
        obtain ⟨hle, h1, h2⟩ := mem_oneOneSplits_iff.mp ha_mem
        let a' := if a % 2 = 0 then a + 1 else a - 1
        have ha'_mem : a' ∈ oneOneSplits u (2 ^ (k + 1) - 1) v := by
          rw [mem_oneOneSplits_iff]; rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
          · simp only [a', ha2, ↓reduceIte]
            refine ⟨by omega, (land_add_one_of_even_right hu ha2).mpr h1, ?_⟩
            rw [show 2 ^ (k + 1) - 1 - a = (2 ^ (k + 1) - 1 - (a + 1)) + 1 by omega] at h2
            exact (land_add_one_of_even (by omega) hv).mp h2
          · simp only [a', ha2, Nat.reduceEqDiff, ↓reduceIte]; refine ⟨by omega, ?_, ?_⟩
            · rw [show a = (a - 1) + 1 by omega] at h1
              exact (land_add_one_of_even_right hu (by omega)).mp h1
            · rw [show 2 ^ (k + 1) - 1 - (a - 1) = (2 ^ (k + 1) - 1 - a) + 1 by omega]
              exact (land_add_one_of_even (by omega) hv).mpr h2
        rw [ha_eq, Finset.mem_singleton] at ha'_mem
        dsimp [a'] at ha'_mem; split_ifs at ha'_mem <;> omega
      · rw [Nat.even_iff] at hev; omega
      · rw [Nat.even_iff] at hev; omega
      · intro hc; obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hc
        have ha_mem : a ∈ oneOneSplits u (2 ^ (k + 1) - 1) v := by
          rw [ha_eq]; exact Finset.mem_singleton_self a
        obtain ⟨hle, h1, h2⟩ := mem_oneOneSplits_iff.mp ha_mem
        rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
        · rw [show 2 ^ (k + 1) - 1 - a = 2 * (P - 1 - a / 2) + 1 by omega,
            two_mul_add_one_land_eq_zero_iff] at h2; omega
        · rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at h1; omega
    · have hcc := culamCount_eq_sub_one_of_odd (⟨P - 1, by omega⟩ : Odd (2 ^ (k + 1) - 1)) hodd
      rw [culamCount_def, culamCount_def, show 2 ^ (k + 1) - 1 - 1 = 2 * (P - 1) by omega,
        card_oneOneSplits_two_mul] at hcc
      have hnot : ¬ (u % 2 = 0 ∧ v % 2 = 0 ∧ 0 < P - 1) := fun h ↦ by
        rw [Nat.odd_iff] at hodd; omega
      simp only [hnot, ↓reduceIte, Nat.add_zero] at hcc
      rw [hcc, culamCount_two_pow_sub_one_eq_one_iff, two_mul_add_one_mod_two_pow_eq_sub_one_iff,
        show 2 * (u / 2 + v / 2) + 1 = u + v by rw [Nat.odd_iff] at hodd; omega]

private theorem card_oneOneSplits_two_pow_sub_one_eq_zero_of_add_eq :
    ∀ m u v : ℕ, u < 2 ^ m → v < 2 ^ m → u + v = 2 ^ m →
      (oneOneSplits u (2 ^ m - 1) v).card = 0
  | 0, u, v, hu, hv, hsum => by omega
  | m + 1, u, v, hu, hv, hsum => by
    let P := 2 ^ m; have hP : 1 ≤ P := Nat.one_le_two_pow
    have hP2 : 2 ^ (m + 1) = 2 * P := pow_succ' 2 m
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha; obtain ⟨hle, hua, hva⟩ := mem_oneOneSplits_iff.mp ha
    rcases Nat.mod_two_eq_zero_or_one u with hu2 | hu2 <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv2 | hv2
    · have ha_sub : (a / 2) ∈ oneOneSplits (u / 2) (P - 1) (v / 2) := by
        rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
        · rw [show a = 2 * (a / 2) by omega, land_two_mul_eq_zero_iff] at hua
          rw [show 2 ^ (m + 1) - 1 - a = 2 * (P - 1 - a / 2) + 1 by omega,
            two_mul_add_one_land_eq_zero_iff] at hva
          exact mem_oneOneSplits_iff.mpr ⟨by omega, hua, hva.2⟩
        · rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at hua
          rw [show 2 ^ (m + 1) - 1 - a = 2 * (P - 1 - a / 2) by omega,
            two_mul_land_eq_zero_iff] at hva
          exact mem_oneOneSplits_iff.mpr ⟨by omega, hua.2, hva⟩
      have h0 := card_oneOneSplits_two_pow_sub_one_eq_zero_of_add_eq m (u / 2) (v / 2)
        (by omega) (by omega) (by omega)
      rw [Finset.card_eq_zero] at h0; rw [h0] at ha_sub; simp at ha_sub
    · omega
    · omega
    · rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
      · rw [show 2 ^ (m + 1) - 1 - a = 2 * (P - 1 - a / 2) + 1 by omega,
          two_mul_add_one_land_eq_zero_iff] at hva; omega
      · rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at hua; omega

private theorem culamCount_two_pow_sub_two_recur {k x z : ℕ} (hk : 0 < k) :
    culamCount (2 ^ (k + 1) - 2) x z =
      culamCount (2 ^ k - 1) (x / 2) (z / 2) +
        if x % 2 = 0 ∧ z % 2 = 0 then culamCount (2 ^ k - 2) (x / 2) (z / 2) else 0 := by
  have hgt : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
  rw [culamCount_def, culamCount_def, culamCount_def,
    show 2 ^ (k + 1) - 2 = 2 * (2 ^ k - 1) by rw [pow_succ']; omega, card_oneOneSplits_two_mul]
  have h0 : 0 < 2 ^ k - 1 := by omega
  have hsub : 2 ^ k - 1 - 1 = 2 ^ k - 2 := by omega
  simp [h0, hsub]

/-- For `0 < k` and `Odd (x + z)`, `culamCount (2 ^ (k + 1) - 2) x z = 1` if and only if
`(x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1`. -/
theorem culamCount_two_pow_sub_two_eq_one_iff_of_odd {k x z : ℕ} (hk : 0 < k)
    (hodd : Odd (x + z)) :
    culamCount (2 ^ (k + 1) - 2) x z = 1 ↔ (x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := by
  rw [culamCount_two_pow_sub_two_recur hk]
  have hnot : ¬ (x % 2 = 0 ∧ z % 2 = 0) := fun ⟨hx, hz⟩ ↦ by rw [Nat.odd_iff] at hodd; omega
  simp only [hnot, ↓reduceIte, Nat.add_zero]
  rw [culamCount_def, culamCount_two_pow_sub_one_eq_one_iff,
    two_mul_add_one_mod_two_pow_eq_sub_one_iff,
    show 2 * (x / 2 + z / 2) + 1 = x + z by rw [Nat.odd_iff] at hodd; omega]

/-- For `0 < k` and `Even (x + z)`, `culamCount (2 ^ (k + 1) - 2) x z = 1` implies
`(x + z) % 2 ^ (k + 1) = 0`. -/
theorem mod_two_pow_eq_zero_of_culamCount_two_pow_sub_two_eq_one_of_even :
    ∀ k : ℕ, 0 < k → ∀ x z : ℕ, Even (x + z) →
      culamCount (2 ^ (k + 1) - 2) x z = 1 → (x + z) % 2 ^ (k + 1) = 0
  | 0, hk, _, _, _, _ => absurd hk (by omega)
  | 1, _, x, z, hev, hc => by
    rw [culamCount_two_pow_sub_two_recur (by decide)] at hc
    change (culamCount 1 (x / 2) (z / 2) +
        if x % 2 = 0 ∧ z % 2 = 0 then culamCount 0 (x / 2) (z / 2) else 0) = 1 at hc
    change (x + z) % 4 = 0
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · simp only [hx, hz, and_self, ↓reduceIte, culamCount_zero] at hc
      have hc0 : culamCount 1 (x / 2) (z / 2) = 0 := by omega
      have h0n : 0 ∉ oneOneSplits (x / 2) 1 (z / 2) := fun h ↦ by
        rw [culamCount_def] at hc0; have := Finset.card_pos.mpr ⟨0, h⟩; omega
      have h1n : 1 ∉ oneOneSplits (x / 2) 1 (z / 2) := fun h ↦ by
        rw [culamCount_def] at hc0; have := Finset.card_pos.mpr ⟨1, h⟩; omega
      rw [mem_oneOneSplits_iff, Nat.sub_zero, Nat.and_zero, Nat.land_comm,
        Nat.and_one_is_mod] at h0n
      rw [mem_oneOneSplits_iff, Nat.sub_self, Nat.zero_and, Nat.and_one_is_mod] at h1n
      simp only [Nat.zero_le, le_refl, true_and, and_true] at h0n h1n; omega
    · rw [Nat.even_iff] at hev; omega
    · rw [Nat.even_iff] at hev; omega
    · simp only [hx, hz, Nat.reduceEqDiff, and_self, ↓reduceIte, Nat.add_zero, culamCount_def] at hc
      have hm := (culamCount_two_pow_sub_one_eq_one_iff 1 (x / 2) (z / 2)).mp hc
      norm_num at hm; omega
  | m + 2, _, x, z, hev, hc => by
    rw [culamCount_two_pow_sub_two_recur (by omega)] at hc
    let P := 2 ^ (m + 2); have hP : 4 ≤ P := two_pow_succ_ge_four (Nat.succ_pos m)
    have hP2 : P % 2 = 0 := by dsimp [P]; rw [pow_succ']; omega
    have hP3 : 2 ^ (m + 2 + 1) = 2 * P := pow_succ' 2 (m + 2)
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · simp only [hx, hz, and_self, ↓reduceIte] at hc
      have hsplit : (culamCount (2 ^ (m + 2) - 1) (x / 2) (z / 2) = 1 ∧
          culamCount (2 ^ (m + 2) - 2) (x / 2) (z / 2) = 0) ∨
          (culamCount (2 ^ (m + 2) - 1) (x / 2) (z / 2) = 0 ∧
          culamCount (2 ^ (m + 2) - 2) (x / 2) (z / 2) = 1) := by omega
      rcases hsplit with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · rw [culamCount_def, culamCount_two_pow_sub_one_eq_one_iff] at hA
        have hodd : Odd (x / 2 + z / 2) := by
          have hd : x / 2 + z / 2 = P * ((x / 2 + z / 2) / P) + (P - 1) := by
            have hdiv := (Nat.div_add_mod (x / 2 + z / 2) (2 ^ (m + 2))).symm
            rw [hA] at hdiv; exact hdiv
          have hmul : (P * ((x / 2 + z / 2) / P)) % 2 = 0 := by rw [Nat.mul_mod, hP2]; simp
          rw [Nat.odd_iff, hd]; omega
        have h1 := (culamCount_two_pow_sub_two_eq_one_iff_of_odd (Nat.succ_pos m) hodd).mpr hA
        exact absurd (h1.symm.trans hB) (by decide)
      · rcases Nat.even_or_odd (x / 2 + z / 2) with hev' | hodd'
        · have hmod := mod_two_pow_eq_zero_of_culamCount_two_pow_sub_two_eq_one_of_even
            (m + 1) (Nat.succ_pos m) (x / 2) (z / 2) hev' hB
          have hd : x / 2 + z / 2 = P * ((x / 2 + z / 2) / P) := by
            have hdiv := (Nat.div_add_mod (x / 2 + z / 2) P).symm
            rw [hmod, Nat.add_zero] at hdiv; exact hdiv
          rw [show x + z = 2 * (x / 2 + z / 2) by omega, hd, hP3,
            show 2 * (P * ((x / 2 + z / 2) / P)) = (2 * P) * ((x / 2 + z / 2) / P) by ring]
          exact Nat.mul_mod_right _ _
        · have hmod := (culamCount_two_pow_sub_two_eq_one_iff_of_odd (Nat.succ_pos m) hodd').mp hB
          have h1 := (culamCount_two_pow_sub_one_eq_one_iff (m + 2) (x / 2) (z / 2)).mpr hmod
          rw [culamCount_def] at hA; exact absurd (h1.symm.trans hA) (by decide)
    · rw [Nat.even_iff] at hev; omega
    · rw [Nat.even_iff] at hev; omega
    · simp only [hx, hz, Nat.reduceEqDiff, and_self, ↓reduceIte, Nat.add_zero, culamCount_def] at hc
      rw [culamCount_two_pow_sub_one_eq_one_iff] at hc
      let q := (x / 2 + z / 2) / P
      have hd : x / 2 + z / 2 = P * q + (P - 1) := by
        have hdiv := (Nat.div_add_mod (x / 2 + z / 2) (2 ^ (m + 2))).symm
        rw [hc] at hdiv; exact hdiv
      have hstep : 2 * (P * q + (P - 1) + 1) = (2 * P) * (q + 1) := by
        have : P * q + (P - 1) + 1 = P * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [this]; ring
      rw [show x + z = 2 * (x / 2 + z / 2 + 1) by omega, hd, hP3, hstep]
      exact Nat.mul_mod_right _ _

/-- On the diagonal `x + z = 2 ^ (k + 1) - 2` (`0 < k`), `(x, z) ∈ ulamPairSet (2 ^ (k + 1) - 2)`
if and only if both `x` and `z` are even. -/
theorem mem_ulamPairSet_two_pow_sub_two_of_add_eq_sub_two {k x z : ℕ} (hk : 0 < k)
    (hsum : x + z = 2 ^ (k + 1) - 2) :
    (x, z) ∈ ulamPairSet (2 ^ (k + 1) - 2) ↔ Even x ∧ Even z := by
  let P := 2 ^ k; have hP : 2 ≤ P := Nat.one_lt_pow (by omega) (by decide)
  have hP2 : 2 ^ (k + 1) = 2 * P := pow_succ' 2 k
  rw [mem_ulamPairSet_iff, mem_ulamSet_binWord₂_iff_isPseudoUlam_of_not_pred
    (fun _ hm ↦ by have := not_too_small hm; omega)
    (fun _ hm ↦ by have := not_too_small hm; omega), isPseudoUlam_iff]
  rcases Nat.even_or_odd x with hx | hx <;> rcases Nat.even_or_odd z with hz | hz
  · simp only [hx, hz, and_self, iff_true]
    obtain ⟨x', rfl⟩ := hx; obtain ⟨z', rfl⟩ := hz
    have hxz' : x' + z' = P - 1 := by omega
    have hdisj' : x' &&& z' = 0 := by
      have hcomp := Nat.popcount_two_pow_sub_one_sub (n := z') (k := k) (by omega)
      rw [show 2 ^ k - 1 - z' = x' by omega, ← Nat.popcount_two_pow_sub_one k, ← hxz'] at hcomp
      exact Nat.popcount_add_eq_iff_land_eq_zero.mp hcomp.symm
    have hcc : culamCount (2 ^ (k + 1) - 2) (x' + x') (z' + z') = 2 := by
      rw [culamCount_two_pow_sub_two_recur hk]
      have hx2 : (x' + x') % 2 = 0 := by omega
      have hz2 : (z' + z') % 2 = 0 := by omega
      simp only [hx2, hz2, and_self, ↓reduceIte, show (x' + x') / 2 = x' by omega,
        show (z' + z') / 2 = z' by omega, culamCount_def]
      rw [card_oneOneSplits_eq_one_of_add_eq_two_pow_sub_one k x' z' (P - 1) hxz' (by omega),
        card_oneOneSplits_eq_one_of_add_eq_two_pow_sub_one k x' z' (P - 2) hxz' (by omega)]
    have hz_mem : z' + z' ∈ oneOneSplits (x' + x') (2 ^ (k + 1) - 2) (z' + z') := by
      rw [mem_oneOneSplits_iff]; refine ⟨by omega, ?_, ?_⟩
      · rw [show x' + x' = 2 * x' by omega, show z' + z' = 2 * z' by omega,
          land_two_mul_eq_zero_iff, Nat.mul_div_right _ (by decide)]; exact hdisj'
      · rw [show 2 ^ (k + 1) - 2 - (z' + z') = 2 * x' by omega, show z' + z' = 2 * z' by omega,
          two_mul_land_eq_zero_iff, Nat.mul_div_right _ (by decide)]; exact hdisj'
    have herase : distinctOneOneSplits (x' + x') (2 ^ (k + 1) - 2) (z' + z') =
        (oneOneSplits (x' + x') (2 ^ (k + 1) - 2) (z' + z')).erase (z' + z') := by
      ext a; simp only [Finset.mem_erase, mem_distinctOneOneSplits_iff, mem_oneOneSplits_iff]
      constructor
      · rintro ⟨h1, h2, h3, hne⟩; exact ⟨fun ha ↦ hne ⟨by omega, ha⟩, h1, h2, h3⟩
      · rintro ⟨hne, h1, h2, h3⟩; exact ⟨h1, h2, h3, fun ⟨_, ha⟩ ↦ hne ha⟩
    rw [herase, Finset.card_erase_of_mem hz_mem, ← culamCount_def, hcc]
  · rw [Nat.even_iff] at hx; rw [Nat.odd_iff] at hz; omega
  · rw [Nat.odd_iff] at hx; rw [Nat.even_iff] at hz; omega
  · simp only [show ¬ (Even x ∧ Even z) by
      rintro ⟨he, _⟩; exact Nat.not_odd_iff_even.mpr he hx, iff_false]
    have hne : x &&& z ≠ 0 := fun hc ↦ by
      have h0 := Nat.testBit_land x z 0; rw [hc, Nat.zero_testBit] at h0
      rw [Nat.odd_iff] at hx hz; simp [Nat.testBit_zero, hx, hz] at h0
    have heq : distinctOneOneSplits x (2 ^ (k + 1) - 2) z = oneOneSplits x (2 ^ (k + 1) - 2) z := by
      rw [distinctOneOneSplits_def, Finset.filter_eq_self]
      intro a ha; rw [mem_oneOneSplits_iff] at ha; rintro ⟨_, rfl⟩; exact hne ha.2.1
    rw [heq, show 2 ^ (k + 1) - 2 = 2 * (P - 1) by omega, card_oneOneSplits_two_mul]
    simp only [Nat.odd_iff.mp hx, Nat.odd_iff.mp hz, Nat.reduceEqDiff, false_and, ↓reduceIte,
      Nat.add_zero]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hPm : P = 2 * 2 ^ m := by dsimp [P]; exact pow_succ' 2 m
    have hsum' : x + z = 2 * 2 ^ (m + 1) - 2 := by
      have : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
      omega
    have hlt' : x / 2 + z / 2 < 2 ^ (m + 1) - 1 := by
      have hx1 : x % 2 = 1 := Nat.odd_iff.mp hx
      have hz1 : z % 2 = 1 := Nat.odd_iff.mp hz
      have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      omega
    exact card_oneOneSplits_ne_one_of_add_lt (k := m) (by omega)
      (by rw [pow_succ']; omega) hlt'

private theorem mem_ulamPairSet_two_pow_sub_two_of_add_eq_sub_one {k x z : ℕ} (hk : 0 < k)
    (hsum : x + z = 2 ^ (k + 1) - 1) : (x, z) ∉ ulamPairSet (2 ^ (k + 1) - 2) := by
  let P := 2 ^ (k + 1); have hP : 4 ≤ P := two_pow_succ_ge_four hk
  have hP2 : P % 2 = 0 := by dsimp [P]; rw [pow_succ']; omega
  have hodd : Odd (x + z) := by change x + z = P - 1 at hsum; rw [Nat.odd_iff]; omega
  wlog hx_odd : Odd x generalizing x z
  · have hz_odd : Odd z := by
      rw [Nat.odd_iff] at hodd ⊢; rw [Nat.not_odd_iff_even, Nat.even_iff] at hx_odd; omega
    rw [mem_ulamPairSet_comm]; exact this (by omega) (by rwa [Nat.add_comm]) hz_odd
  have hx_pos : 0 < x :=
    Nat.pos_of_ne_zero (fun h ↦ by rw [h] at hx_odd; exact absurd hx_odd (by decide))
  have hz_even : Even z := by rw [Nat.odd_iff] at hx_odd hodd; rw [Nat.even_iff]; omega
  have hpred : binWord₂ (x - 1) (P - 2) z ∈ ulamSet :=
    (mem_ulamPairSet_two_pow_sub_two_of_add_eq_sub_two hk (by omega)).mpr
      ⟨Nat.Odd.sub_odd hx_odd (by decide), hz_even⟩
  have hxzl : x &&& z = 0 := by
    have hcomp := Nat.popcount_two_pow_sub_one_sub (n := z) (k := k + 1) (by omega)
    rw [show P - 1 - z = x by omega, ← Nat.popcount_two_pow_sub_one (k + 1), ← hsum] at hcomp
    exact Nat.popcount_add_eq_iff_land_eq_zero.mp hcomp.symm
  have hz_mem : z ∈ distinctOneOneSplits x (P - 2) z := by
    rw [mem_distinctOneOneSplits_iff]; refine ⟨by omega, hxzl, ?_, fun h ↦ by omega⟩
    rw [show P - 2 - z = x - 1 by omega]
    exact (land_sub_one_of_odd (Nat.odd_iff.mp hx_odd) (Nat.even_iff.mp hz_even)).mpr hxzl
  exact not_mem_ulamSet_binWord₂_of_pred_of_nonempty hx_pos hpred ⟨z, hz_mem⟩

private theorem card_oneOneSplits_two_pow_sub_two_of_add_eq_pos :
    ∀ k : ℕ, 0 < k → ∀ x z : ℕ, 0 < x → 0 < z → x + z = 2 ^ (k + 1) →
      (oneOneSplits x (2 ^ (k + 1) - 2) z).card = 1
  | 0, hk, _, _, _, _, _ => absurd hk (by omega)
  | 1, _, x, z, hx, hz, hsum => by
    norm_num at hsum ⊢
    rcases show (x = 1 ∧ z = 3) ∨ (x = 2 ∧ z = 2) ∨ (x = 3 ∧ z = 1) by omega with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  | m + 2, _, x, z, hx, hz, hsum => by
    let P := 2 ^ (m + 2); have hP : 4 ≤ P := two_pow_succ_ge_four (Nat.succ_pos m)
    have hP2 : 2 ^ (m + 2 + 1) = 2 * P := pow_succ' 2 (m + 2)
    rw [show 2 ^ (m + 2 + 1) - 2 = 2 * (P - 1) by omega, card_oneOneSplits_two_mul]
    rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
      rcases Nat.mod_two_eq_zero_or_one z with hz2 | hz2
    · simp only [hx2, hz2, show 0 < P - 1 by omega, and_self, ↓reduceIte,
        show P - 1 - 1 = P - 2 by omega]
      have hsum' : x / 2 + z / 2 = P := by omega
      rw [card_oneOneSplits_two_pow_sub_one_eq_zero_of_add_eq (m + 2) (x / 2) (z / 2)
        (by omega) (by omega) hsum', Nat.zero_add]
      exact card_oneOneSplits_two_pow_sub_two_of_add_eq_pos (m + 1) (Nat.succ_pos m)
        (x / 2) (z / 2) (by omega) (by omega) hsum'
    · omega
    · omega
    · simp only [hx2, hz2, Nat.reduceEqDiff, false_and, and_false, ↓reduceIte, Nat.add_zero]
      exact card_oneOneSplits_eq_one_of_add_eq_two_pow_sub_one (m + 2) (x / 2) (z / 2)
        (P - 1) (by omega) (by omega)

/-- On `x + z = 2 ^ (k + 1)` (`0 < k`), `(x, z) ∈ ulamPairSet (2 ^ (k + 1) - 2)` if and only if
`0 < x ∧ 0 < z`. -/
theorem mem_ulamPairSet_two_pow_sub_two_of_add_eq {k x z : ℕ} (hk : 0 < k)
    (hsum : x + z = 2 ^ (k + 1)) :
    (x, z) ∈ ulamPairSet (2 ^ (k + 1) - 2) ↔ 0 < x ∧ 0 < z := by
  let P := 2 ^ (k + 1); have hP : 4 ≤ P := two_pow_succ_ge_four hk
  rw [mem_ulamPairSet_iff]; dsimp only
  rw [mem_ulamSet_binWord₂_iff_isPseudoUlam_of_not_pred
    (fun _ hm ↦ mem_ulamPairSet_two_pow_sub_two_of_add_eq_sub_one (x := x - 1) (z := z) hk
      (by omega) hm)
    (fun _ hm ↦ mem_ulamPairSet_two_pow_sub_two_of_add_eq_sub_one (x := x) (z := z - 1) hk
      (by omega) hm), isPseudoUlam_iff, distinctOneOneSplits_eq_oneOneSplits_of_ne (by omega)]
  constructor
  · intro hcard; by_contra hnot
    rcases show x = 0 ∨ z = 0 by omega with rfl | rfl
    · obtain rfl : z = P := by omega
      have h0 : 0 ∈ oneOneSplits 0 (P - 2) P := mem_oneOneSplits_iff.mpr ⟨Nat.zero_le _, by simp,
        by rw [Nat.sub_zero, Nat.land_comm, ← land_mod_two_pow_of_lt (m := k + 1) (by omega),
          Nat.mod_self, Nat.zero_and]⟩
      have h1 : 1 ∈ oneOneSplits 0 (P - 2) P := mem_oneOneSplits_iff.mpr ⟨by omega, by simp,
        by rw [Nat.land_comm, ← land_mod_two_pow_of_lt (m := k + 1) (by omega),
          Nat.mod_self, Nat.zero_and]⟩
      have h2 := Finset.one_lt_card.mpr ⟨0, h0, 1, h1, by decide⟩; rw [hcard] at h2; omega
    · obtain rfl : x = P := by omega
      have h0 : 0 ∈ oneOneSplits P (P - 2) 0 :=
        mem_oneOneSplits_iff.mpr ⟨Nat.zero_le _, by simp, by simp⟩
      have h1 : 1 ∈ oneOneSplits P (P - 2) 0 := mem_oneOneSplits_iff.mpr
        ⟨by omega, by rw [← land_mod_two_pow_of_lt (m := k + 1) (by omega), Nat.mod_self,
          Nat.zero_and], by simp⟩
      have h2 := Finset.one_lt_card.mpr ⟨0, h0, 1, h1, by decide⟩; rw [hcard] at h2; omega
  · rintro ⟨hx, hz⟩; exact card_oneOneSplits_two_pow_sub_two_of_add_eq_pos k hk x z hx hz hsum

private theorem not_mem_ulamPairSet_two_pow_sub_two_of_add_eq_succ {k x z : ℕ} (hk : 0 < k)
    (hsum : x + z = 2 ^ (k + 1) + 1) : (x, z) ∉ ulamPairSet (2 ^ (k + 1) - 2) := by
  let P := 2 ^ (k + 1); have hP : 4 ≤ P := two_pow_succ_ge_four hk
  have hP2 : P % 2 = 0 := by dsimp [P]; rw [pow_succ']; omega
  have h01 : ∀ u v : ℕ, u + v = P + 1 → (u = 0 ∨ u = 1) → (u, v) ∉ ulamPairSet (P - 2) := by
    rintro u v huv (rfl | rfl) hw
    · obtain rfl : v = P + 1 := by omega
      have h0 : 0 ∈ distinctOneOneSplits 0 (P - 2) (P + 1) := mem_distinctOneOneSplits_iff.mpr
        ⟨Nat.zero_le _, by simp, by
          rw [Nat.sub_zero, Nat.land_comm, show P + 1 = 1 + P by omega,
            land_add_two_pow_of_lt (m := k + 1) (by omega), Nat.land_comm,
            Nat.and_one_is_mod, show (P - 2) % 2 = 0 by omega], fun h ↦ by omega⟩
      have h2 : 2 ∈ distinctOneOneSplits 0 (P - 2) (P + 1) := mem_distinctOneOneSplits_iff.mpr
        ⟨by omega, by simp, by
          rw [Nat.land_comm, show P + 1 = 1 + P by omega,
            land_add_two_pow_of_lt (m := k + 1) (by omega), Nat.land_comm,
            Nat.and_one_is_mod, show (P - 2 - 2) % 2 = 0 by omega], fun h ↦ by omega⟩
      exact not_mem_ulamSet_binWord₂_of_nonUlamPrior
        (Finset.one_lt_card.mpr ⟨0, h0, 2, h2, by decide⟩) hw
    · obtain rfl : v = P := by omega
      have h0 : 0 ∈ distinctOneOneSplits 1 (P - 2) P := mem_distinctOneOneSplits_iff.mpr
        ⟨Nat.zero_le _, by simp, by
          rw [Nat.sub_zero, Nat.land_comm, ← land_mod_two_pow_of_lt (m := k + 1) (by omega),
            Nat.mod_self, Nat.zero_and], fun h ↦ by omega⟩
      have h2 : P - 2 ∈ distinctOneOneSplits 1 (P - 2) P := mem_distinctOneOneSplits_iff.mpr
        ⟨le_rfl, by rw [Nat.land_comm, Nat.and_one_is_mod, show (P - 2) % 2 = 0 by omega],
          by simp, fun h ↦ by omega⟩
      exact not_mem_ulamSet_binWord₂_of_nonUlamPrior
        (Finset.one_lt_card.mpr ⟨0, h0, P - 2, h2, by omega⟩) hw
  rcases show (x = 0 ∨ x = 1) ∨ (z = 0 ∨ z = 1) ∨ (1 < x ∧ 1 < z) by omega with
    hx01 | hz01 | ⟨hx1, hz1⟩
  · exact h01 x z hsum hx01
  · intro hw; rw [mem_ulamPairSet_comm] at hw; exact h01 z x (by omega) hz01 hw
  · exact not_mem_ulamSet_binWord₂_of_both_pred (by omega)
      ((mem_ulamPairSet_two_pow_sub_two_of_add_eq hk (x := x - 1) (z := z) (by omega)).mpr
        ⟨by omega, by omega⟩) (by omega)
      ((mem_ulamPairSet_two_pow_sub_two_of_add_eq hk (x := x) (z := z - 1) (by omega)).mpr
        ⟨by omega, by omega⟩)

/-- Beyond `x + z = 2 ^ (k + 1)` (`0 < k`), `(x, z) ∈ ulamPairSet (2 ^ (k + 1) - 2)` if and only
if `(x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1`. -/
theorem mem_ulamPairSet_two_pow_sub_two_of_two_pow_lt {k : ℕ} (hk : 0 < k) :
    ∀ {x z : ℕ}, 2 ^ (k + 1) < x + z →
      ((x, z) ∈ ulamPairSet (2 ^ (k + 1) - 2) ↔ (x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1) := by
  let P := 2 ^ (k + 1); have hP : 4 ≤ P := two_pow_succ_ge_four hk
  have hP2 : P % 2 = 0 := by dsimp [P]; rw [pow_succ']; omega
  have hall : ∀ n x z : ℕ, x + z = n → P < x + z →
      ((x, z) ∈ ulamPairSet (P - 2) ↔ (x + z) % P = P - 1) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x z hsum hgt
      rcases eq_or_lt_of_le (by omega : P + 1 ≤ x + z) with heq1 | hgt2
      · have hnot_mem := not_mem_ulamPairSet_two_pow_sub_two_of_add_eq_succ hk heq1.symm
        have hmod_ne : (P + 1) % P ≠ P - 1 := by
          rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        rw [← heq1]; exact iff_of_false hnot_mem hmod_ne
      · rcases Nat.even_or_odd (x + z) with hev | hodd
        · have hmod_ne' : (x + z) % P ≠ P - 1 := fun h ↦
            Nat.not_odd_iff_even.mpr hev (odd_of_mod_eq_sub_one (by omega) hP2 h)
          simp only [hmod_ne', iff_false]
          by_cases hdiv : (x + z) % P = 0
          · have h0_mem : ∀ v : ℕ, v = x + z → (0, v) ∉ ulamPairSet (P - 2) := by
              rintro v rfl hw
              have h0 : 0 ∈ distinctOneOneSplits 0 (P - 2) (x + z) := by
                rw [mem_distinctOneOneSplits_iff]
                refine ⟨Nat.zero_le _, by simp, ?_, fun h ↦ by omega⟩
                rw [Nat.sub_zero, Nat.land_comm,
                  ← land_mod_two_pow_of_lt (m := k + 1) (by omega), hdiv, Nat.zero_and]
              have h1 : 1 ∈ distinctOneOneSplits 0 (P - 2) (x + z) := by
                rw [mem_distinctOneOneSplits_iff]
                refine ⟨by omega, by simp, ?_, fun h ↦ by omega⟩
                rw [Nat.land_comm, ← land_mod_two_pow_of_lt (m := k + 1) (by omega), hdiv,
                  Nat.zero_and]
              exact not_mem_ulamSet_binWord₂_of_nonUlamPrior
                (Finset.one_lt_card.mpr ⟨0, h0, 1, h1, by decide⟩) hw
            rcases Nat.eq_zero_or_pos x with rfl | hx_pos
            · exact h0_mem z (by omega)
            · rcases Nat.eq_zero_or_pos z with rfl | hz_pos
              · intro hw; rw [mem_ulamPairSet_comm] at hw; exact h0_mem x (by omega) hw
              · have hmod_pred : (x - 1 + z) % P = P - 1 := by
                  let q := (x + z) / P
                  have hd : x + z = P * q := by
                    have hdm := (Nat.div_add_mod (x + z) P).symm
                    rw [hdiv, Nat.add_zero] at hdm; exact hdm
                  have hq : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by
                    rw [h0, Nat.mul_zero] at hd; omega
                  rw [show x - 1 + z = P * (q - 1) + (P - 1) by
                    have : P * q = P * (q - 1) + P := by
                      conv_lhs => rw [show q = q - 1 + 1 by omega, Nat.mul_add, Nat.mul_one]
                    omega, Nat.mul_add_mod]
                  exact Nat.mod_eq_of_lt (by omega)
                exact not_mem_ulamSet_binWord₂_of_both_pred hx_pos
                  ((ih (n - 1) (by omega) (x - 1) z (by omega) (by omega)).mpr hmod_pred)
                  hz_pos ((ih (n - 1) (by omega) x (z - 1) (by omega) (by omega)).mpr
                    (by rwa [show x + (z - 1) = x - 1 + z by omega]))
          · have hpred : ∀ u v : ℕ, u + v = x + z - 1 → binWord₂ u (P - 2) v ∉ ulamSet := by
              intro u v huv hm
              have hmod := (ih (n - 1) (by omega) u v (by omega) (by omega)).mp hm
              let q := (u + v) / P
              have hd : u + v = P * q + (P - 1) := by rw [← hmod]; exact (Nat.div_add_mod _ _).symm
              apply hdiv; rw [show x + z = P * (q + 1) by rw [Nat.mul_add, Nat.mul_one]; omega]
              exact Nat.mul_mod_right _ _
            intro hw
            have hp := (mem_ulamSet_binWord₂_iff_isPseudoUlam_of_not_pred
              (fun _ ↦ hpred (x - 1) z (by omega)) (fun _ ↦ hpred x (z - 1) (by omega))).mp hw
            rw [isPseudoUlam_iff, distinctOneOneSplits_eq_oneOneSplits_of_ne (by omega),
              ← culamCount_def] at hp
            exact hdiv (mod_two_pow_eq_zero_of_culamCount_two_pow_sub_two_eq_one_of_even
              k hk x z hev hp)
        · have hpred : ∀ u v : ℕ, u + v = x + z - 1 → binWord₂ u (P - 2) v ∉ ulamSet :=
            fun u v huv hm ↦ by
              have hmod := (ih (n - 1) (by omega) u v (by omega) (by omega)).mp hm
              have hodd' := odd_of_mod_eq_sub_one (by omega) hP2 hmod
              rw [Nat.odd_iff] at hodd hodd'; omega
          rw [mem_ulamPairSet_iff, mem_ulamSet_binWord₂_iff_isPseudoUlam_of_not_pred
            (fun _ ↦ hpred (x - 1) z (by omega)) (fun _ ↦ hpred x (z - 1) (by omega)),
            isPseudoUlam_iff, distinctOneOneSplits_eq_oneOneSplits_of_ne (by omega),
            ← culamCount_def]
          exact culamCount_two_pow_sub_two_eq_one_iff_of_odd hk hodd
  intro x z hgt; exact hall (x + z) x z rfl hgt

/-- Almost-checkerboard lemma: if `0 < k` and `(x, z) ∈ ulamPairSet (2 ^ (k + 1) - 2)`, then
`x + z` is odd or `x + z ∈ {2 ^ (k + 1) - 2, 2 ^ (k + 1)}`. -/
theorem mem_ulamPairSet_two_pow_sub_two_cases {k x z : ℕ} (hk : 0 < k)
    (hw : (x, z) ∈ ulamPairSet (2 ^ (k + 1) - 2)) :
    Odd (x + z) ∨ x + z = 2 ^ (k + 1) - 2 ∨ x + z = 2 ^ (k + 1) := by
  have hge : 2 ^ (k + 1) - 2 ≤ x + z := not_too_small hw
  rcases Nat.lt_trichotomy (x + z) (2 ^ (k + 1)) with hlt | heq | hgt
  · rcases eq_or_lt_of_le hge with h1 | h2
    · exact Or.inr (Or.inl h1.symm)
    · exact absurd hw (mem_ulamPairSet_two_pow_sub_two_of_add_eq_sub_one hk (by omega))
  · exact Or.inr (Or.inr heq)
  · have hmod := (mem_ulamPairSet_two_pow_sub_two_of_two_pow_lt hk hgt).mp hw
    have hP2 : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ']; omega
    exact Or.inl (odd_of_mod_eq_sub_one (Nat.two_pow_pos _) hP2 hmod)

/-! ### Biperiodicity and odd-even coincidence -/

private theorem oneOneSplits_mod_two_pow {y m : ℕ} (hy : y < 2 ^ m) (x z : ℕ) :
    oneOneSplits (x % 2 ^ m) y (z % 2 ^ m) = oneOneSplits x y z := by
  ext a; simp only [mem_oneOneSplits_iff]; constructor
  · rintro ⟨ha, h1, h2⟩
    exact ⟨ha, (land_mod_two_pow_of_lt (ha.trans_lt hy)).symm.trans h1,
      by rw [Nat.land_comm, ← land_mod_two_pow_of_lt (m := m) (by omega), Nat.land_comm]; exact h2⟩
  · rintro ⟨ha, h1, h2⟩
    exact ⟨ha, (land_mod_two_pow_of_lt (ha.trans_lt hy)).trans h1,
      by rw [Nat.land_comm, land_mod_two_pow_of_lt (m := m) (by omega), Nat.land_comm]; exact h2⟩

/-- Modular invariance of `culamCount`: if `y < 2 ^ m`, then
`culamCount y (x % 2 ^ m) (z % 2 ^ m) = culamCount y x z`. -/
theorem culamCount_mod_two_pow {y m : ℕ} (hy : y < 2 ^ m) (x z : ℕ) :
    culamCount y (x % 2 ^ m) (z % 2 ^ m) = culamCount y x z := by
  rw [culamCount_def, culamCount_def, oneOneSplits_mod_two_pow hy]

/-- Modular invariance of `culam`: if `y < 2 ^ m`, then
`culam y (x % 2 ^ m) (z % 2 ^ m) = culam y x z`. -/
theorem culam_mod_two_pow {y m : ℕ} (hy : y < 2 ^ m) (x z : ℕ) :
    culam y (x % 2 ^ m) (z % 2 ^ m) = culam y x z := by
  rw [culam_def, culam_def]; congr 2; exact culamCount_mod_two_pow hy x z

/-- If `2 ^ k ≤ y < 2 ^ (k + 1)`, then `culam y` is biperiodic with biperiod
`2 ^ (k + 1) × 2 ^ (k + 1)`. -/
theorem culam_biperiodic {y k : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) :
    IsBiperiodicFun (2 ^ (k + 1)) (2 ^ (k + 1)) (culam y) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (Nat.two_pow_pos k) hlo
  refine ⟨Nat.pos_of_ne_zero (by omega), Nat.pos_of_ne_zero (by omega), fun x z ↦ ⟨?_, ?_⟩⟩
  · rw [← culam_mod_two_pow hhi (x + 2 ^ (k + 1)) z, Nat.add_mod_right, culam_mod_two_pow hhi]
  · rw [← culam_mod_two_pow hhi x (z + 2 ^ (k + 1)), Nat.add_mod_right, culam_mod_two_pow hhi]

/-- If `2 ^ k ≤ y < 2 ^ (k + 1)` and `y` is not Zumkeller, then `ulamPairSet y` is biperiodic with
biperiod `2 ^ (k + 1) × 2 ^ (k + 1)`. -/
theorem ulamPairSet_biperiodic_of_not_isZumkeller {y k : ℕ} (hlo : 2 ^ k ≤ y)
    (hhi : y < 2 ^ (k + 1)) (hnz : ¬ IsZumkeller y) :
    IsBiperiodic (2 ^ (k + 1)) (2 ^ (k + 1)) (ulamPairSet y) := by
  have hcb := culam_biperiodic hlo hhi
  refine ⟨Nat.two_pow_pos (k + 1), Nat.two_pow_pos (k + 1), fun x z ↦ ⟨?_, ?_⟩⟩
  · simp only [mem_ulamPairSet_iff_of_not_isZumkeller hnz, (hcb.2.2 x z).1]
    rw [show x + 2 ^ (k + 1) + z = x + z + 2 * 2 ^ k by rw [pow_succ']; ring,
      Nat.odd_iff, Nat.add_mul_mod_self_left, ← Nat.odd_iff]
  · simp only [mem_ulamPairSet_iff_of_not_isZumkeller hnz, (hcb.2.2 x z).2]
    rw [show x + (z + 2 ^ (k + 1)) = x + z + 2 * 2 ^ k by rw [pow_succ']; ring,
      Nat.odd_iff, Nat.add_mul_mod_self_left, ← Nat.odd_iff]

/-- If `y` is odd and not Zumkeller, then `ulamPairSet y = ulamPairSet (y - 1)`. -/
theorem ulamPairSet_eq_sub_one_of_odd_not_isZumkeller {y : ℕ} (hodd : Odd y)
    (hnz : ¬ IsZumkeller y) : ulamPairSet y = ulamPairSet (y - 1) := by
  have hnz_sub : ¬ IsZumkeller (y - 1) := by
    intro hzm
    have hnot : ¬ ∀ k : ℕ, y - 1 ≠ 2 ^ (k + 1) - 2 := fun hall ↦
      (even_not_isZumkeller_of_ne_two_pow_sub_two (Nat.Odd.sub_odd hodd (by decide)) hall).2 hzm
    push Not at hnot; obtain ⟨k, hk⟩ := hnot
    have hk0 : 0 < k := by
      by_contra h0; obtain rfl : k = 0 := by omega
      have hpos := hzm.1; rw [hk] at hpos; norm_num at hpos
    have hlo : 2 ^ k ≤ y := by
      have : 2 ≤ 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
      rw [show y = 2 ^ (k + 1) - 1 by omega, pow_succ']; omega
    have hhi : y < 2 ^ (k + 1) := by have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega
    exact hnz ((isZumkeller_iff_cases hlo hhi).mpr (Or.inl (by omega)))
  ext ⟨x, z⟩
  rw [mem_ulamPairSet_iff_of_not_isZumkeller hnz, mem_ulamPairSet_iff_of_not_isZumkeller hnz_sub]
  refine and_congr_right fun hxz ↦ ?_
  rw [culam_def, culam_def]; simp only [Fin.ext_iff, culamCount_eq_sub_one_of_odd hodd hxz]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: `ulamPairSet 9` is biperiodic with biperiod `16 × 16`. -/
theorem isBiperiodic_ulamPairSet_nine : IsBiperiodic 16 16 (ulamPairSet 9) :=
  ulamPairSet_biperiodic_of_not_isZumkeller (k := 3) (by decide) (by decide) not_isZumkeller_nine

/-- Non-vacuity witness: `ulamPairSet 9 = ulamPairSet 8`. -/
theorem ulamPairSet_nine_eq_eight : ulamPairSet 9 = ulamPairSet 8 :=
  ulamPairSet_eq_sub_one_of_odd_not_isZumkeller ⟨4, rfl⟩ not_isZumkeller_nine

/-- Sharpness witness: `ulamPairSet 1` is not `(P, Q)`-biperiodic for any `P, Q : ℕ`. -/
theorem not_isBiperiodic_ulamPairSet_one (P Q : ℕ) : ¬ IsBiperiodic P Q (ulamPairSet 1) := by
  intro hbi
  have h0 : (0, 1) ∉ ulamPairSet 1 := by rw [mem_ulamPairSet_iff, easy_cases_one]; omega
  have hmem : (0 + 2 * P, 1) ∈ ulamPairSet 1 := by
    have hP := hbi.1; rw [mem_ulamPairSet_iff, easy_cases_one]; exact ⟨⟨P, by omega⟩, by omega⟩
  exact h0 ((hbi.add_mul_left 2 0 1).mp hmem)

/-- Counterexample witness for `special-cases.tex` (proof of part 2 of `\label{special-case}`):
`culamCount 2 3 5 = 1` even though `(3 + 5) % 4 = 0 ≠ 3` (while `(3, 5) ∉ ulamPairSet 2`). -/
theorem culamCount_two_three_five_eq_one :
    culamCount 2 3 5 = 1 ∧ (3 + 5) % 4 = 0 ∧ (3, 5) ∉ ulamPairSet 2 := by
  refine ⟨?_, by decide, ?_⟩
  · have hs : oneOneSplits 3 2 5 = {0} := by
      ext a; simp only [mem_oneOneSplits_iff, Finset.mem_singleton]; constructor
      · rintro ⟨ha, h1, h2⟩; interval_cases a <;> simp_all
      · rintro rfl; decide
    rw [culamCount_def, hs, Finset.card_singleton]
  · change (3, 5) ∉ ulamPairSet (2 ^ (1 + 1) - 2)
    rw [mem_ulamPairSet_two_pow_sub_two_of_two_pow_lt (k := 1) (by decide) (by decide)]; decide

/-- Sharpness witness for `0 < y` in `mem_ulam_not_zumkeller_add_eq`: at `y = 0, x = 0, z = 0`,
`¬ IsZumkeller 0` and `binWord₁ 0 0 ∈ ulamSet`, yet `culam 0 0 0 = 1 ≠ 2`. -/
theorem not_culam_zero_add_eq_two :
    ¬ IsZumkeller 0 ∧ binWord₁ 0 0 ∈ ulamSet ∧ culam 0 0 0 ≠ 2 :=
  ⟨not_isZumkeller_zero, (binWord₁_mem_ulamSet_iff_land_eq_zero 0 0).mpr rfl, by
    rw [culam_zero]; decide⟩

end Papers.arxiv_2211_14229
