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

public import Papers.arxiv_2211_14229.Parity

import PaperLib.Data.Nat.Popcount
import Mathlib.Tactic

/-!
# Special Cases of Two-`1` Ulam Words: Zumkeller Numbers and Imperfect Biperiodicity

Explicit characterization of `ulamPairSet y` for all Zumkeller numbers `y`, together with the
exact biperiodicity dichotomy, eventual biperiodicity outside the bottom-left block, and odd-even
coincidence outside the bottom-left block from `arXiv:2211.14229` (`namespace
Papers.arxiv_2211_14229`).

## Main declarations

* **Special cases for Zumkeller numbers (`\label{special-case}` / `\label{zumkeller}`)**:
  * `ulamPairSet_two_pow_sub_one`: explicit description of `ulamPairSet (2 ^ (k + 1) - 1)`.
  * `ulamPairSet_two_pow_sub_two`: explicit description of `ulamPairSet (2 ^ (k + 1) - 2)` for
    `0 < k`.
  * `ulamPairSet_two_pow_sub_two_pow_sub_one`: explicit description of
    `ulamPairSet (2 ^ (k + 1) - 2 ^ a - 1)` for `0 < a < k`.
  * `ulamPairSet_two_pow_sub_two_pow_sub_one_modEq`: modular-congruence form matching
    `\label{zumkeller}` in `introduction.tex`.
* **Biperiodicity and eventual biperiodicity**:
  * `isBiperiodic_ulamPairSet_iff_not_isZumkeller`: `ulamPairSet y` has a biperiod if and only if
    `y` is not a Zumkeller number.
  * `shift_mem_ulamPairSet_iff_of_isZumkeller`: shift invariance by `2 ^ (k + 1)` outside the
    bottom-left block `x < 2 ^ (k + 1) ∧ z < 2 ^ (k + 1)`.
  * `eventually_biperiodic_ulamPairSet_of_isZumkeller`: eventual `2 ^ (k + 1) × 2 ^ (k + 1)`
    biperiodicity of `ulamPairSet y` for Zumkeller `y` outside the bottom-left block.
* **Odd-even coincidence**:
  * `ulamPairSet_eqOn_outside_of_odd_isZumkeller`: agreement of `ulamPairSet y` and
    `ulamPairSet (y - 1)` outside the bottom-left block for odd Zumkeller `y`.
  * `odd_even_equal_intro`: combined odd-even coincidence statement for all odd `y` in
    `[2 ^ k, 2 ^ (k + 1))`.
* **Probably-not-Ulam elimination (`parity.tex:9, 16`)**:
  * `isPseudoUlam_of_mem_ulamSet`: every two-`1` Ulam word is pseudo-Ulam.
  * `not_mem_ulamSet_of_isProbablyNotUlam`: probably-not-Ulam words are never Ulam.
  * `not_mem_ulamSet_of_isNonUlamPrior`: words non-Ulam prior to the update step are never Ulam.
* **Witnesses**: `ulamPairSet_one_witnesses`, `ulamPairSet_five_witnesses`,
  `ulamPairSet_twenty_three_witnesses`, `ulamPairSet_thirty_witnesses`,
  `ulamPairSet_thirty_one_witnesses`, `not_mem_ulamPairSet_zero_zero`.

## Source correspondence

* `parity.tex`:
  * Elimination of `probably not Ulam` words (`parity.tex:9, 16`) —
    `isPseudoUlam_of_mem_ulamSet`, `not_mem_ulamSet_of_isProbablyNotUlam`,
    `not_mem_ulamSet_of_isNonUlamPrior`.
* `special-cases.tex`:
  * `\label{special-case}` — `ulamPairSet_two_pow_sub_one`, `ulamPairSet_two_pow_sub_two`,
    `ulamPairSet_two_pow_sub_two_pow_sub_one`.
  * Corollary to `\label{intro-biperiodic}` — `isBiperiodic_ulamPairSet_iff_not_isZumkeller`,
    `shift_mem_ulamPairSet_iff_of_isZumkeller`,
    `eventually_biperiodic_ulamPairSet_of_isZumkeller`.
* `appendix.tex`:
  * Section A.1 (proof of part 3 of `\label{zumkeller}`) —
    `ulamPairSet_two_pow_sub_two_pow_sub_one`.
* `introduction.tex`:
  * `\label{intro-biperiodic}` — `isBiperiodic_ulamPairSet_iff_not_isZumkeller`,
    `eventually_biperiodic_ulamPairSet_of_isZumkeller`.
  * `\label{odd-even-equal-intro}` — `ulamPairSet_eqOn_outside_of_odd_isZumkeller`,
    `odd_even_equal_intro`.
  * `\label{zumkeller}` — `ulamPairSet_two_pow_sub_one`, `ulamPairSet_two_pow_sub_two`,
    `ulamPairSet_two_pow_sub_two_pow_sub_one_modEq`.

## Formalization notes

* In `special-cases.tex` (`\label{special-case}`, part 2) and
  `introduction.tex` (`\label{zumkeller}`, item 2), the hypothesis `0 < k` is implicit so that
  `2 ^ (k + 1) - 2` is a positive Zumkeller number (`k = 0` yields `y = 0`, where `(0, 0)` is not
  in `ulamPairSet 0`). Accordingly, `ulamPairSet_two_pow_sub_two` assumes `0 < k`.
-/

@[expose] public section

namespace Papers.arxiv_2211_14229

/-! ### Bitwise, parity, and update-step helpers -/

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

private theorem odd_of_mod_eq_sub_one {s P : ℕ} (hP : 0 < P) (hP2 : P % 2 = 0)
    (h : s % P = P - 1) : Odd s := by
  have hd : s = P * (s / P) + (P - 1) := by
    have := (Nat.div_add_mod s P).symm; rw [h] at this; exact this
  have hmul : (P * (s / P)) % 2 = 0 := by rw [Nat.mul_mod, hP2]; simp
  rw [Nat.odd_iff, hd]; omega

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

private theorem mem_ulamPairSet_iff_odd_and_isPseudoUlam {x y z : ℕ}
    (hy : ∀ m : ℕ, 0 < m → y ≠ 2 ^ (m + 1) - 2) :
    (x, z) ∈ ulamPairSet y ↔ Odd (x + z) ∧ IsPseudoUlam x y z := by
  rw [mem_ulamPairSet_iff]; dsimp only
  have hpred : Odd (x + z) → ∀ u v : ℕ, u + v = x + z - 1 → binWord₂ u y v ∉ ulamSet :=
    fun hodd u v huv hm ↦
      Nat.not_odd_iff_even.mpr (by rw [Nat.odd_iff] at hodd; rw [Nat.even_iff]; omega)
        (odd_add_of_mem_ulamSet hm hy)
  constructor
  · intro hw
    have hodd : Odd (x + z) := odd_add_of_mem_ulamSet hw hy
    exact ⟨hodd, (mem_ulamSet_binWord₂_iff_isPseudoUlam_of_not_pred
      (fun _ ↦ hpred hodd (x - 1) z (by omega))
      (fun _ ↦ hpred hodd x (z - 1) (by omega))).mp hw⟩
  · rintro ⟨hodd, hp⟩
    exact (mem_ulamSet_binWord₂_iff_isPseudoUlam_of_not_pred
      (fun _ ↦ hpred hodd (x - 1) z (by omega))
      (fun _ ↦ hpred hodd x (z - 1) (by omega))).mpr hp

private theorem odd_ne_two_pow_sub_two {y : ℕ} (hodd : Odd y) :
    ∀ m : ℕ, 0 < m → y ≠ 2 ^ (m + 1) - 2 := by
  intro m hm heq
  have hpos : 2 ≤ 2 ^ m := Nat.one_lt_pow (by omega) (by decide)
  rw [heq, pow_succ', Nat.odd_iff] at hodd; omega

private theorem card_filter_parity_eq_of_iff (s t : Finset ℕ) (r : ℕ)
    (h1 : ∀ a ∈ s, a % 2 = r → a / 2 ∈ t) (h2 : ∀ b ∈ t, 2 * b + r ∈ s) (hr : r < 2) :
    (s.filter fun a ↦ a % 2 = r).card = t.card :=
  Finset.card_nbij' (fun a ↦ a / 2) (fun b ↦ 2 * b + r)
    (fun a ha ↦ by simp only [Finset.mem_coe, Finset.mem_filter] at ha; exact h1 a ha.1 ha.2)
    (fun b hb ↦ by simp only [Finset.mem_coe, Finset.mem_filter]; exact ⟨h2 b hb, by omega⟩)
    (fun a ha ↦ by simp only [Finset.mem_coe, Finset.mem_filter] at ha; dsimp only; omega)
    (fun _ _ ↦ by dsimp only; omega)

private theorem card_oneOneSplits_two_mul_add_one (x y' z : ℕ) :
    (oneOneSplits x (2 * y' + 1) z).card =
      (if z % 2 = 0 then (oneOneSplits (x / 2) y' (z / 2)).card else 0) +
      (if x % 2 = 0 then (oneOneSplits (x / 2) y' (z / 2)).card else 0) := by
  rw [← Finset.card_filter_add_card_filter_not (s := oneOneSplits x (2 * y' + 1) z) (· % 2 = 0)]
  congr 1
  · split_ifs with hz
    · refine card_filter_parity_eq_of_iff _ _ 0 (fun a ha hae ↦ ?_) (fun b hb ↦ ?_) (by omega)
      · rw [mem_oneOneSplits_iff] at ha ⊢; rcases ha with ⟨h1, h2, h3⟩
        rw [show a = 2 * (a / 2) by omega, land_two_mul_eq_zero_iff] at h2
        rw [show 2 * y' + 1 - a = 2 * (y' - a / 2) + 1 by omega,
          two_mul_add_one_land_eq_zero_iff] at h3
        exact ⟨by omega, h2, h3.2⟩
      · rw [mem_oneOneSplits_iff] at hb ⊢
        refine ⟨by omega, (land_two_mul_eq_zero_iff x b).mpr hb.2.1, ?_⟩
        rw [show 2 * y' + 1 - (2 * b + 0) = 2 * (y' - b) + 1 by omega,
          two_mul_add_one_land_eq_zero_iff]
        exact ⟨hz, hb.2.2⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hae; rw [mem_oneOneSplits_iff] at ha; have h3 := ha.2.2
      rw [show 2 * y' + 1 - a = 2 * ((2 * y' + 1 - a) / 2) + 1 by omega,
        two_mul_add_one_land_eq_zero_iff] at h3; exact hz h3.1
  · have hflt : (oneOneSplits x (2 * y' + 1) z).filter (fun a ↦ ¬ a % 2 = 0) =
        (oneOneSplits x (2 * y' + 1) z).filter (fun a ↦ a % 2 = 1) := by
      ext a; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by omega
    rw [hflt]; split_ifs with hx
    · refine card_filter_parity_eq_of_iff _ _ 1 (fun a ha hao ↦ ?_) (fun b hb ↦ ?_) (by omega)
      · rw [mem_oneOneSplits_iff] at ha ⊢; rcases ha with ⟨h1, h2, h3⟩
        rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at h2
        rw [show 2 * y' + 1 - a = 2 * (y' - a / 2) by omega, two_mul_land_eq_zero_iff] at h3
        exact ⟨by omega, h2.2, h3⟩
      · rw [mem_oneOneSplits_iff] at hb ⊢
        refine ⟨by omega, (land_two_mul_add_one_eq_zero_iff x b).mpr ⟨hx, hb.2.1⟩, ?_⟩
        rw [show 2 * y' + 1 - (2 * b + 1) = 2 * (y' - b) by omega, two_mul_land_eq_zero_iff]
        exact hb.2.2
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hao; rw [mem_oneOneSplits_iff] at ha; have h2 := ha.2.1
      rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at h2; exact hx h2.1

/-! ### Part 1 and Part 2 of Theorem `\label{special-case}` / `\label{zumkeller}` -/

private theorem card_distinctOneOneSplits_of_add_eq {x y z : ℕ} (hsum : x + z = y)
    (hdisj : x &&& z = 0) :
    (distinctOneOneSplits x y z).card = culamCount y x z - 1 := by
  have hz_mem : z ∈ oneOneSplits x y z := by
    rw [mem_oneOneSplits_iff, show y - z = x by omega]; exact ⟨by omega, hdisj, hdisj⟩
  have herase : distinctOneOneSplits x y z = (oneOneSplits x y z).erase z := by
    ext b; simp only [Finset.mem_erase, mem_distinctOneOneSplits_iff, mem_oneOneSplits_iff]
    exact ⟨fun ⟨h1, h2, h3, hne⟩ ↦ ⟨fun hb ↦ hne ⟨by omega, hb⟩, h1, h2, h3⟩,
      fun ⟨hne, h1, h2, h3⟩ ↦ ⟨h1, h2, h3, fun ⟨_, hb⟩ ↦ hne hb⟩⟩
  rw [herase, Finset.card_erase_of_mem hz_mem, ← culamCount_def]

private theorem land_eq_zero_of_add_eq_two_pow_sub_one {m u v : ℕ}
    (hsum : u + v = 2 ^ m - 1) : u &&& v = 0 := by
  have hv_lt : v < 2 ^ m := by have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
  have hcomp := Nat.popcount_two_pow_sub_one_sub (n := v) (k := m) hv_lt
  rw [show 2 ^ m - 1 - v = u by omega, ← Nat.popcount_two_pow_sub_one m, ← hsum] at hcomp
  exact Nat.popcount_add_eq_iff_land_eq_zero.mp hcomp.symm

/-- Part 1 of the Zumkeller classification: `(x, z) ∈ ulamPairSet (2 ^ (k + 1) - 1)` if and only if
`(x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1` and `x + z ≠ 2 ^ (k + 1) - 1`. -/
theorem ulamPairSet_two_pow_sub_one {k x z : ℕ} :
    (x, z) ∈ ulamPairSet (2 ^ (k + 1) - 1) ↔
      (x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 ∧ x + z ≠ 2 ^ (k + 1) - 1 := by
  cases k with
  | zero =>
    rw [mem_ulamPairSet_iff, show 2 ^ (0 + 1) - 1 = 1 from rfl, easy_cases_one, Nat.odd_iff]; omega
  | succ m =>
    have hm1 : 2 ≤ 2 ^ (m + 1) := Nat.one_lt_pow (by omega) (by decide)
    have hP2 : 2 ^ (m + 2) % 2 = 0 := by rw [pow_succ']; omega
    have hP4 : 4 ≤ 2 ^ (m + 2) := by rw [pow_succ']; omega
    have hy_odd : Odd (2 ^ (m + 2) - 1) := ⟨2 ^ (m + 1) - 1, by rw [pow_succ']; omega⟩
    change (x, z) ∈ ulamPairSet (2 ^ (m + 2) - 1) ↔
      (x + z) % 2 ^ (m + 2) = 2 ^ (m + 2) - 1 ∧ x + z ≠ 2 ^ (m + 2) - 1
    rw [mem_ulamPairSet_iff_odd_and_isPseudoUlam (odd_ne_two_pow_sub_two hy_odd)]
    by_cases hsum : x + z = 2 ^ (m + 2) - 1
    · refine iff_of_false ?_ (by intro ⟨_, hne⟩; exact hne hsum)
      rintro ⟨_, hp⟩
      rw [isPseudoUlam_iff,
        card_distinctOneOneSplits_of_add_eq hsum (land_eq_zero_of_add_eq_two_pow_sub_one hsum),
        culamCount_eq_sub_one_of_odd hy_odd (hsum ▸ hy_odd),
        show 2 ^ (m + 2) - 1 - 1 = 2 ^ (m + 2) - 2 by omega] at hp
      have hcc : culamCount (2 ^ (m + 2) - 2) x z = 1 :=
        (culamCount_two_pow_sub_two_eq_one_iff_of_odd (Nat.succ_pos m) (hsum ▸ hy_odd)).mpr
          (by rw [hsum]; exact Nat.mod_eq_of_lt (by change 2 ^ (m + 2) - 1 < 2 ^ (m + 2); omega))
      rw [hcc] at hp; omega
    · rw [isPseudoUlam_iff, distinctOneOneSplits_eq_oneOneSplits_of_ne hsum, ← culamCount_def]
      constructor
      · rintro ⟨hodd, hc⟩
        refine ⟨?_, hsum⟩
        rw [culamCount_eq_sub_one_of_odd hy_odd hodd,
          show 2 ^ (m + 2) - 1 - 1 = 2 ^ (m + 2) - 2 by omega] at hc
        exact (culamCount_two_pow_sub_two_eq_one_iff_of_odd (Nat.succ_pos m) hodd).mp hc
      · rintro ⟨hmod, _⟩
        have hodd : Odd (x + z) := odd_of_mod_eq_sub_one (by omega) hP2 hmod
        refine ⟨hodd, ?_⟩
        rw [culamCount_eq_sub_one_of_odd hy_odd hodd,
          show 2 ^ (m + 2) - 1 - 1 = 2 ^ (m + 2) - 2 by omega]
        exact (culamCount_two_pow_sub_two_eq_one_iff_of_odd (Nat.succ_pos m) hodd).mpr hmod

/-- Part 2 of the Zumkeller classification: for `0 < k`, `(x, z) ∈ ulamPairSet (2 ^ (k + 1) - 2)`
if and only if either `(x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1` with `x + z ≠ 2 ^ (k + 1) - 1`, or
`x + z = 2 ^ (k + 1) - 2` with `x, z` both even, or `x + z = 2 ^ (k + 1)` with `0 < x` and
`0 < z`. -/
theorem ulamPairSet_two_pow_sub_two {k x z : ℕ} (hk : 0 < k) :
    (x, z) ∈ ulamPairSet (2 ^ (k + 1) - 2) ↔
      ((x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 ∧ x + z ≠ 2 ^ (k + 1) - 1) ∨
      (x + z = 2 ^ (k + 1) - 2 ∧ Even x ∧ Even z) ∨
      (x + z = 2 ^ (k + 1) ∧ 0 < x ∧ 0 < z) := by
  have hP4 : 4 ≤ 2 ^ (k + 1) := by
    have : 2 ≤ 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
    rw [pow_succ']; omega
  have hP2 : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ']; omega
  rcases Nat.lt_trichotomy (x + z) (2 ^ (k + 1) - 2) with hlt | heq_sub2 | hgt_sub2
  · have hmod_ne : (x + z) % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    refine iff_of_false (fun hw ↦ absurd (not_too_small hw) (by omega)) ?_
    rintro (⟨hm, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩) <;> [exact hmod_ne hm; omega; omega]
  · rw [mem_ulamPairSet_two_pow_sub_two_of_add_eq_sub_two hk heq_sub2]
    have hmod_ne : (x + z) % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1 := by
      rw [heq_sub2, Nat.mod_eq_of_lt (by omega)]; omega
    exact ⟨fun ⟨hx, hz⟩ ↦ Or.inr (Or.inl ⟨heq_sub2, hx, hz⟩),
      by rintro (⟨hm, _⟩ | ⟨_, hx, hz⟩ | ⟨h2, _⟩) <;>
           [exact absurd hm hmod_ne; exact ⟨hx, hz⟩; omega]⟩
  · rcases eq_or_lt_of_le (by omega : 2 ^ (k + 1) - 1 ≤ x + z) with heq_sub1 | hge_P
    · have hnm : ∀ u v : ℕ, u + v = 2 ^ (k + 1) - 1 →
          (u, v) ∉ ulamPairSet (2 ^ (k + 1) - 2) := by
        intro u v huv
        have hodd_uv : Odd (u + v) := by rw [Nat.odd_iff, huv]; omega
        wlog hu_odd : Odd u generalizing u v
        · have hv_odd : Odd v := by
            rw [Nat.odd_iff] at hodd_uv ⊢
            rw [Nat.not_odd_iff_even, Nat.even_iff] at hu_odd; omega
          rw [mem_ulamPairSet_comm]; exact this v u (by omega) (by rwa [Nat.add_comm]) hv_odd
        have hu_pos : 0 < u :=
          Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hu_odd; exact absurd hu_odd (by decide)
        have hv_even : Even v := by rw [Nat.odd_iff] at hu_odd hodd_uv; rw [Nat.even_iff]; omega
        have hpred : binWord₂ (u - 1) (2 ^ (k + 1) - 2) v ∈ ulamSet :=
          (mem_ulamPairSet_two_pow_sub_two_of_add_eq_sub_two hk (by omega)).mpr
            ⟨Nat.Odd.sub_odd hu_odd (by decide), hv_even⟩
        have huzl := land_eq_zero_of_add_eq_two_pow_sub_one huv
        have hv_mem : v ∈ distinctOneOneSplits u (2 ^ (k + 1) - 2) v := by
          rw [mem_distinctOneOneSplits_iff]
          refine ⟨by omega, huzl, ?_, fun h ↦ by omega⟩
          rw [show 2 ^ (k + 1) - 2 - v = 2 * ((u - 1) / 2) by
            rw [Nat.odd_iff] at hu_odd; omega, two_mul_land_eq_zero_iff]
          rw [show u = 2 * ((u - 1) / 2) + 1 by rw [Nat.odd_iff] at hu_odd; omega,
            two_mul_add_one_land_eq_zero_iff] at huzl
          exact huzl.2
        rw [mem_ulamPairSet_iff, mem_ulamSet_binWord₂_iff_update, isProbablyNotUlam_iff,
          Finset.card_eq_zero]
        rintro (⟨_, hnu, _⟩ | ⟨h0, _⟩)
        · exact hnu hu_pos hpred
        · rw [h0] at hv_mem; simp at hv_mem
      exact iff_of_false (hnm x z heq_sub1.symm)
        (by rintro (⟨_, hne⟩ | ⟨h1, _⟩ | ⟨h2, _⟩) <;> omega)
    · rcases eq_or_lt_of_le (by omega : 2 ^ (k + 1) ≤ x + z) with heq_P | hgt_P
      · rw [mem_ulamPairSet_two_pow_sub_two_of_add_eq hk heq_P.symm]
        have hmod_ne : (x + z) % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1 := by
          rw [← heq_P, Nat.mod_self]; omega
        exact ⟨fun ⟨hx, hz⟩ ↦ Or.inr (Or.inr ⟨heq_P.symm, hx, hz⟩),
          by rintro (⟨hm, _⟩ | ⟨h1, _⟩ | ⟨_, hx, hz⟩) <;>
               [exact absurd hm hmod_ne; omega; exact ⟨hx, hz⟩]⟩
      · rw [mem_ulamPairSet_two_pow_sub_two_of_two_pow_lt hk hgt_P]
        exact ⟨fun hm ↦ Or.inl ⟨hm, by omega⟩,
          by rintro (⟨hm, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩) <;> [exact hm; omega; omega]⟩

/-! ### Part 3 of Theorem `\label{special-case}` / `\label{zumkeller}` (Appendix A.1) -/

private theorem card_oneOneSplits_two_pow_sub_two_of_lt_eq_one_iff {m u v : ℕ}
    (hm : 0 < m) (hu : u < 2 ^ (m + 1)) (hv : v < 2 ^ (m + 1)) :
    culamCount (2 ^ (m + 1) - 2) u v = 1 ↔ u + v = 2 ^ (m + 1) - 1 ∨ u + v = 2 ^ (m + 1) := by
  have hP4 : 4 ≤ 2 ^ (m + 1) := by
    have : 2 ≤ 2 ^ m := Nat.one_lt_pow (by omega) (by decide)
    rw [pow_succ']; omega
  have hP2 : 2 ^ (m + 1) % 2 = 0 := by rw [pow_succ']; omega
  rcases Nat.even_or_odd (u + v) with hev | hodd
  · constructor
    · intro hc
      have hmod := mod_two_pow_eq_zero_of_culamCount_two_pow_sub_two_eq_one_of_even m hm u v hev hc
      rcases eq_or_ne (u + v) 0 with h0 | hne0
      · obtain rfl : u = 0 := by omega
        obtain rfl : v = 0 := by omega
        have h0m : 0 ∈ oneOneSplits 0 (2 ^ (m + 1) - 2) 0 :=
          mem_oneOneSplits_iff.mpr ⟨Nat.zero_le _, by simp, by simp⟩
        have h1m : 1 ∈ oneOneSplits 0 (2 ^ (m + 1) - 2) 0 :=
          mem_oneOneSplits_iff.mpr ⟨by omega, by simp, by simp⟩
        have h2 := Finset.one_lt_card.mpr ⟨0, h0m, 1, h1m, by decide⟩
        rw [← culamCount_def, hc] at h2; omega
      · right
        have hd : u + v = 2 ^ (m + 1) * ((u + v) / 2 ^ (m + 1)) := by
          have := (Nat.div_add_mod (u + v) (2 ^ (m + 1))).symm
          rw [hmod, Nat.add_zero] at this; exact this
        have hq : (u + v) / 2 ^ (m + 1) = 1 := by
          have hq_pos : 0 < (u + v) / 2 ^ (m + 1) :=
            Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, Nat.mul_zero] at hd; omega
          have hq_lt : (u + v) / 2 ^ (m + 1) < 2 := by
            by_contra hge2
            have : 2 ^ (m + 1) * 2 ≤ 2 ^ (m + 1) * ((u + v) / 2 ^ (m + 1)) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          omega
        rw [hq, Nat.mul_one] at hd; exact hd
    · rintro (hsub1 | heqP)
      · rw [Nat.even_iff] at hev; omega
      · have hu_pos : 0 < u := by omega
        have hv_pos : 0 < v := by omega
        have hmem : (u, v) ∈ ulamPairSet (2 ^ (m + 1) - 2) :=
          (ulamPairSet_two_pow_sub_two hm).mpr (Or.inr (Or.inr ⟨heqP, hu_pos, hv_pos⟩))
        rw [mem_ulamPairSet_iff] at hmem; dsimp only at hmem
        have hp : IsPseudoUlam u (2 ^ (m + 1) - 2) v := by
          refine (mem_ulamSet_binWord₂_iff_isPseudoUlam_of_not_pred ?_ ?_).mp hmem
          · intro _ hm1
            have := (ulamPairSet_two_pow_sub_two hm (x := u - 1) (z := v)).mp hm1
            rcases this with ⟨_, hne⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
          · intro _ hm2
            have := (ulamPairSet_two_pow_sub_two hm (x := u) (z := v - 1)).mp hm2
            rcases this with ⟨_, hne⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
        rw [isPseudoUlam_iff, distinctOneOneSplits_eq_oneOneSplits_of_ne (by omega),
          ← culamCount_def] at hp
        exact hp
  · rw [culamCount_two_pow_sub_two_eq_one_iff_of_odd hm hodd]
    constructor
    · intro hmod
      left
      have hd : u + v = 2 ^ (m + 1) * ((u + v) / 2 ^ (m + 1)) + (2 ^ (m + 1) - 1) := by
        have := (Nat.div_add_mod (u + v) (2 ^ (m + 1))).symm; rw [hmod] at this; exact this
      have hq0 : (u + v) / 2 ^ (m + 1) = 0 := by
        by_contra hq_ne
        have : 2 ^ (m + 1) * 1 ≤ 2 ^ (m + 1) * ((u + v) / 2 ^ (m + 1)) :=
          Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hq_ne)
        omega
      rw [hq0, Nat.mul_zero, Nat.zero_add] at hd; exact hd
    · rintro (hsub1 | heqP)
      · rw [hsub1]; exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.odd_iff] at hodd; omega

private theorem add_eq_mul_add_iff_div_and_mod {D u v q : ℕ} (hD : 0 < D) :
    u + v = D * q + (D - 1) ↔ u % D + v % D = D - 1 ∧ u / D + v / D = q := by
  have hu := (Nat.div_add_mod u D).symm
  have hv := (Nat.div_add_mod v D).symm
  have huL : u % D < D := Nat.mod_lt u hD
  have hvL : v % D < D := Nat.mod_lt v hD
  have hsum_eq : u + v = D * (u / D + v / D) + (u % D + v % D) := by
    calc u + v = (D * (u / D) + u % D) + (D * (v / D) + v % D) := by rw [← hu, ← hv]
      _ = D * (u / D + v / D) + (u % D + v % D) := by ring
  constructor
  · intro h
    have heq : D * (u / D + v / D) + (u % D + v % D) = D * q + (D - 1) := hsum_eq.symm.trans h
    have hrem : (D * (u / D + v / D) + (u % D + v % D)) % D = (D * q + (D - 1)) % D :=
      congrArg (· % D) heq
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : D - 1 < D)] at hrem
    have hmod : u % D + v % D = D - 1 := by
      by_cases hlt : u % D + v % D < D
      · rwa [Nat.mod_eq_of_lt hlt] at hrem
      · have hd := (Nat.div_add_mod (u % D + v % D) D).symm
        have hq1 : (u % D + v % D) / D = 1 := by
          have hge1 : 1 ≤ (u % D + v % D) / D := (Nat.le_div_iff_mul_le hD).mpr (by omega)
          have hlt2 : (u % D + v % D) / D < 2 := (Nat.div_lt_iff_lt_mul hD).mpr (by omega)
          omega
        rw [hq1, Nat.mul_one, hrem] at hd; omega
    refine ⟨hmod, Nat.eq_of_mul_eq_mul_left hD ?_⟩
    omega
  · rintro ⟨hmod, hdiv⟩
    rw [hsum_eq, hdiv, hmod]

private theorem mod_two_pow_succ_eq_two_mul_add_mod_two (u a : ℕ) :
    u % 2 ^ (a + 1) = 2 * ((u / 2) % 2 ^ a) + u % 2 := by
  have h1 := (Nat.div_add_mod u 2).symm
  have h2 := (Nat.div_add_mod (u / 2) (2 ^ a)).symm
  have hlt : 2 * ((u / 2) % 2 ^ a) + u % 2 < 2 ^ (a + 1) := by
    have := Nat.mod_lt (u / 2) (Nat.two_pow_pos a); rw [pow_succ']; omega
  conv_lhs =>
    rw [h1, h2, show 2 * (2 ^ a * ((u / 2) / 2 ^ a) + (u / 2) % 2 ^ a) + u % 2 =
      2 ^ (a + 1) * ((u / 2) / 2 ^ a) + (2 * ((u / 2) % 2 ^ a) + u % 2) by rw [pow_succ']; ring]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem two_pow_sub_two_pow_sub_one_succ {m a : ℕ} (hm : 0 < m) :
    2 ^ (m + (a + 1) + 1) - 2 ^ (a + 1) - 1 = 2 * (2 ^ (m + a + 1) - 2 ^ a - 1) + 1 := by
  have hmul : 2 ^ (a + 1) * 2 ≤ 2 ^ (a + 1) * 2 ^ (m + 1) :=
    Nat.mul_le_mul_left _ (Nat.one_lt_pow (by omega) (by decide))
  have hpos : 2 ≤ 2 ^ (a + 1) := Nat.one_lt_pow (by omega) (by decide)
  have heq_p : 2 ^ (m + (a + 1) + 1) = 2 ^ (a + 1) * 2 ^ (m + 1) := by
    rw [← pow_add, show (a + 1) + (m + 1) = m + (a + 1) + 1 by omega]
  have h1 : 2 ^ (m + (a + 1) + 1) = 2 * 2 ^ (m + a + 1) := by
    rw [show m + (a + 1) + 1 = (m + a + 1) + 1 by omega, pow_succ']
  have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := pow_succ' 2 a
  omega

private theorem culamCount_two_pow_sub_two_pow_sub_one_of_mod_add_eq :
    ∀ a : ℕ, ∀ m x z : ℕ, 0 < m → x % 2 ^ a + z % 2 ^ a = 2 ^ a - 1 →
      culamCount (2 ^ (m + a + 1) - 2 ^ a - 1) x z =
        culamCount (2 ^ (m + 1) - 2) (x / 2 ^ a) (z / 2 ^ a)
  | 0, m, x, z, _, _ => by
    rw [Nat.add_zero, pow_zero, Nat.div_one, Nat.div_one,
      show 2 ^ (m + 1) - 1 - 1 = 2 ^ (m + 1) - 2 by omega]
  | a + 1, m, x, z, hm, hmod_sum => by
    have hpos_2a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    rw [mod_two_pow_succ_eq_two_mul_add_mod_two x a, mod_two_pow_succ_eq_two_mul_add_mod_two z a,
      pow_succ' 2 a] at hmod_sum
    have hpar : (x % 2 = 0 ∧ z % 2 = 1) ∨ (x % 2 = 1 ∧ z % 2 = 0) := by omega
    have ih := culamCount_two_pow_sub_two_pow_sub_one_of_mod_add_eq a m (x / 2) (z / 2) hm
      (by omega)
    rw [culamCount_def, two_pow_sub_two_pow_sub_one_succ hm, card_oneOneSplits_two_mul_add_one,
      ← culamCount_def, ih, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
    rcases hpar with ⟨hx2, hz2⟩ | ⟨hx2, hz2⟩ <;> simp [hx2, hz2]

private theorem culamCount_two_pow_sub_two_pow_sub_one_ne_one_of_mod_add_ne :
    ∀ a : ℕ, ∀ m x z : ℕ, 0 < m → x % 2 ^ a + z % 2 ^ a ≠ 2 ^ a - 1 →
      culamCount (2 ^ (m + a + 1) - 2 ^ a - 1) x z ≠ 1
  | 0, _, x, z, _, hne => absurd (by simp [pow_zero, Nat.mod_one]) hne
  | a + 1, m, x, z, hm, hne => by
    rw [culamCount_def, two_pow_sub_two_pow_sub_one_succ hm, card_oneOneSplits_two_mul_add_one,
      ← culamCount_def]
    have hx_mod := mod_two_pow_succ_eq_two_mul_add_mod_two x a
    have hz_mod := mod_two_pow_succ_eq_two_mul_add_mod_two z a
    have hpos_2a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h2a1 : 2 ^ (a + 1) = 2 * 2 ^ a := pow_succ' 2 a
    rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
      rcases Nat.mod_two_eq_zero_or_one z with hz2 | hz2
    · simp only [hx2, hz2, ↓reduceIte]; omega
    · simp only [hx2, hz2, Nat.reduceEqDiff, ↓reduceIte, Nat.zero_add]
      exact culamCount_two_pow_sub_two_pow_sub_one_ne_one_of_mod_add_ne a m (x / 2) (z / 2) hm
        fun h ↦ hne (by rw [hx_mod, hz_mod]; omega)
    · simp only [hx2, hz2, Nat.reduceEqDiff, ↓reduceIte, Nat.add_zero]
      exact culamCount_two_pow_sub_two_pow_sub_one_ne_one_of_mod_add_ne a m (x / 2) (z / 2) hm
        fun h ↦ hne (by rw [hx_mod, hz_mod]; omega)
    · simp only [hx2, hz2, Nat.reduceEqDiff, ↓reduceIte, Nat.add_zero]; decide

private theorem culamCount_two_pow_sub_two_pow_sub_one_eq_one_iff (a m x z : ℕ) (hm : 0 < m) :
    culamCount (2 ^ (m + a + 1) - 2 ^ a - 1) x z = 1 ↔
      x % 2 ^ a + z % 2 ^ a = 2 ^ a - 1 ∧
        culamCount (2 ^ (m + 1) - 2) (x / 2 ^ a) (z / 2 ^ a) = 1 := by
  by_cases h : x % 2 ^ a + z % 2 ^ a = 2 ^ a - 1
  · rw [culamCount_two_pow_sub_two_pow_sub_one_of_mod_add_eq a m x z hm h, and_iff_right h]
  · exact iff_of_false (culamCount_two_pow_sub_two_pow_sub_one_ne_one_of_mod_add_ne a m x z hm h)
      fun hc ↦ h hc.1

private theorem testBit_eq_false_iff_mod_lt {x a : ℕ} :
    x % 2 ^ (a + 1) < 2 ^ a ↔ x.testBit a = false := by
  have hbit : x.testBit a = (x % 2 ^ (a + 1)).testBit a := by
    rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_and,
      Nat.testBit_two_pow_sub_one, decide_eq_true (Nat.lt_succ_self a), Bool.and_true]
  rw [hbit]
  have hlt_2a1 : x % 2 ^ (a + 1) < 2 ^ (a + 1) := Nat.mod_lt x (Nat.two_pow_pos _)
  have hPa1 : 2 ^ (a + 1) = 2 * 2 ^ a := pow_succ' 2 a
  refine ⟨Nat.testBit_eq_false_of_lt, fun hbf ↦ ?_⟩
  by_contra hge
  have hdisj_a : (x % 2 ^ (a + 1) - 2 ^ a) &&& 2 ^ a = 0 := by
    rw [← Nat.and_two_pow_sub_one_of_lt_two_pow (show x % 2 ^ (a + 1) - 2 ^ a < 2 ^ a by omega),
      Nat.land_assoc, Nat.land_comm (2 ^ a - 1) (2 ^ a), Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_self, Nat.and_zero]
  have hd : ((x % 2 ^ (a + 1) - 2 ^ a) + 2 ^ a).testBit a = true := by
    rw [Nat.add_eq_lor_iff.mpr hdisj_a, Nat.testBit_lor, Nat.testBit_two_pow_self, Bool.or_true]
  rw [show (x % 2 ^ (a + 1) - 2 ^ a) + 2 ^ a = x % 2 ^ (a + 1) by omega, hbf] at hd; cases hd

private theorem even_div_two_pow_of_mod_lt {u a : ℕ} (h : u % 2 ^ (a + 1) < 2 ^ a) :
    Even (u / 2 ^ a) := by
  have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
  have h1 := (Nat.div_add_mod u (2 ^ (a + 1))).symm
  have h2 : u / 2 ^ a = 2 * (u / 2 ^ (a + 1)) + (u % 2 ^ (a + 1)) / 2 ^ a := by
    conv_lhs =>
      rw [h1, show 2 ^ (a + 1) * (u / 2 ^ (a + 1)) + u % 2 ^ (a + 1) =
        u % 2 ^ (a + 1) + 2 ^ a * (2 * (u / 2 ^ (a + 1))) by rw [pow_succ]; ring]
    rw [Nat.add_mul_div_left _ _ hpos, Nat.add_comm]
  rw [Nat.even_iff, h2, Nat.div_eq_of_lt h]; omega

private theorem land_eq_zero_iff_mod_lt_of_add_eq_two_pow_sub {k a x z : ℕ}
    (ha : 0 < a) (hak : a < k) (hsum : x + z = 2 ^ (k + 1) - 2 ^ a - 1) :
    x &&& z = 0 ↔ x % 2 ^ (a + 1) < 2 ^ a := by
  have h2a_lt : 2 ^ a < 2 ^ k := Nat.pow_lt_pow_right (by decide) hak
  have hPk : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have hpos_a : 2 ≤ 2 ^ a := Nat.one_lt_pow (by omega) (by decide)
  have hy_bit_a : (2 ^ (k + 1) - 2 ^ a - 1).testBit a = false := by
    rw [show 2 ^ (k + 1) - 2 ^ a - 1 = 2 ^ (k + 1) - (2 ^ a + 1) by omega,
      Nat.testBit_two_pow_sub_succ (by omega)]
    simp [Nat.testBit_two_pow_self]
  rw [testBit_eq_false_iff_mod_lt]
  constructor
  · intro hdisj
    have hbt := hy_bit_a
    rw [← hsum, Nat.add_eq_lor_iff.mpr hdisj, Nat.testBit_lor, Bool.or_eq_false_iff] at hbt
    exact hbt.1
  · intro hx_fa
    have hxa : x &&& 2 ^ a = 0 := by
      rw [Nat.eq_iff_testBit_eq]; intro i
      rw [Nat.testBit_land, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hia : a = i
      · subst hia; simp [hx_fa]
      · simp [hia]
    have hx_add_lt : x + 2 ^ a < 2 ^ (k + 1) := by omega
    have hz_eq : z = 2 ^ (k + 1) - (x + 2 ^ a + 1) := by omega
    rw [Nat.eq_iff_testBit_eq]; intro i
    rw [Nat.testBit_land, Nat.zero_testBit, hz_eq, Nat.testBit_two_pow_sub_succ hx_add_lt,
      Nat.add_eq_lor_iff.mpr hxa, Nat.testBit_lor]
    cases x.testBit i <;> simp

/-- Part 3 of the Zumkeller classification: for `0 < a < k` and `y = 2 ^ (k + 1) - 2 ^ a - 1`,
`(x, z) ∈ ulamPairSet y` if and only if either `x + z = y` with `x % 2 ^ (a + 1) < 2 ^ a`, or
the reductions `x' = x % 2 ^ (k + 1)` and `z' = z % 2 ^ (k + 1)` satisfy
`x' + z' = 2 ^ (k + 1) - 1` or `x' + z' = 2 ^ (k + 1) + 2 ^ a - 1`. -/
theorem ulamPairSet_two_pow_sub_two_pow_sub_one {k a x z : ℕ} (ha : 0 < a) (hak : a < k) :
    (x, z) ∈ ulamPairSet (2 ^ (k + 1) - 2 ^ a - 1) ↔
      (x + z = 2 ^ (k + 1) - 2 ^ a - 1 ∧ x % 2 ^ (a + 1) < 2 ^ a) ∨
      x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 ∨
      x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 1) + 2 ^ a - 1 := by
  have hm_pos : 0 < k - a := by omega
  have ha_pos : 2 ≤ 2 ^ a := Nat.one_lt_pow (by omega) (by decide)
  have hm_ge : 2 ≤ 2 ^ (k - a) := Nat.one_lt_pow (by omega) (by decide)
  have hm1_ge : 4 ≤ 2 ^ (k - a + 1) := by rw [pow_succ']; omega
  have hPk_split : 2 ^ (k + 1) = 2 ^ a * 2 ^ (k - a + 1) := by
    rw [← pow_add, show a + (k - a + 1) = k + 1 by omega]
  have hy_lt : 2 ^ (k + 1) - 2 ^ a - 1 < 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega
  have hy_odd : Odd (2 ^ (k + 1) - 2 ^ a - 1) := by
    have h1 : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ']; omega
    have h2 : 2 ^ a % 2 = 0 := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha; rw [pow_succ']; omega
    have hge : 2 ^ a + 1 < 2 ^ (k + 1) := by
      rw [hPk_split]; have := Nat.mul_le_mul_left (2 ^ a) hm1_ge; omega
    rw [Nat.odd_iff]; omega
  rw [mem_ulamPairSet_iff_odd_and_isPseudoUlam (odd_ne_two_pow_sub_two hy_odd)]
  by_cases hsum : x + z = 2 ^ (k + 1) - 2 ^ a - 1
  · have hx_lt : x < 2 ^ (k + 1) := by omega
    have hz_lt : z < 2 ^ (k + 1) := by omega
    have hnot_r1 : x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1 := by
      rw [Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hz_lt]; omega
    have hnot_r2 : x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ≠ 2 ^ (k + 1) + 2 ^ a - 1 := by
      rw [Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hz_lt]; omega
    simp only [hsum, hy_odd, true_and, hnot_r1, hnot_r2, or_self, or_false]
    rw [isPseudoUlam_iff, ← land_eq_zero_iff_mod_lt_of_add_eq_two_pow_sub ha hak hsum]
    by_cases hdisj : x &&& z = 0
    · simp only [hdisj, iff_true]
      have hx_mod_lt : x % 2 ^ (a + 1) < 2 ^ a :=
        (land_eq_zero_iff_mod_lt_of_add_eq_two_pow_sub ha hak hsum).mp hdisj
      have hz_disj : z &&& x = 0 := by rw [Nat.land_comm]; exact hdisj
      have hz_mod_lt : z % 2 ^ (a + 1) < 2 ^ a :=
        (land_eq_zero_iff_mod_lt_of_add_eq_two_pow_sub ha hak (by omega)).mp hz_disj
      have hy_mul : 2 ^ (k + 1) - 2 ^ a - 1 = 2 ^ a * (2 ^ (k - a + 1) - 2) + (2 ^ a - 1) := by
        rw [Nat.mul_sub_left_distrib, ← hPk_split]
        have : 2 ^ a * 2 ≤ 2 ^ (k + 1) := by
          rw [hPk_split]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      obtain ⟨hmod_sum, hdiv_sum⟩ := (add_eq_mul_add_iff_div_and_mod (by omega)).mp
        (hsum.trans hy_mul)
      have hpeel := culamCount_two_pow_sub_two_pow_sub_one_of_mod_add_eq
        a (k - a) x z hm_pos hmod_sum
      rw [show k - a + a + 1 = k + 1 by omega] at hpeel
      have hmem_u : (x / 2 ^ a, z / 2 ^ a) ∈ ulamPairSet (2 ^ (k - a + 1) - 2) :=
        (mem_ulamPairSet_two_pow_sub_two_of_add_eq_sub_two hm_pos hdiv_sum).mpr
          ⟨even_div_two_pow_of_mod_lt hx_mod_lt, even_div_two_pow_of_mod_lt hz_mod_lt⟩
      rw [mem_ulamPairSet_iff] at hmem_u; dsimp only at hmem_u
      have hp_u :
          (distinctOneOneSplits (x / 2 ^ a) (2 ^ (k - a + 1) - 2) (z / 2 ^ a)).card = 1 := by
        rw [← isPseudoUlam_iff]
        exact (mem_ulamSet_binWord₂_iff_isPseudoUlam_of_not_pred
          (fun _ hm1 ↦ absurd (not_too_small hm1) (by omega))
          (fun _ hm2 ↦ absurd (not_too_small hm2) (by omega))).mp hmem_u
      have hdisj_u : (x / 2 ^ a) &&& (z / 2 ^ a) = 0 := by
        rw [Nat.eq_iff_testBit_eq]; intro i
        have hbi := Nat.testBit_land x z (i + a)
        rw [hdisj, Nat.zero_testBit] at hbi
        rw [Nat.testBit_land, Nat.zero_testBit, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
        exact hbi.symm
      rw [card_distinctOneOneSplits_of_add_eq hdiv_sum hdisj_u] at hp_u
      rw [card_distinctOneOneSplits_of_add_eq hsum hdisj, hpeel]; omega
    · simp only [hdisj, iff_false]
      have heq_sp : distinctOneOneSplits x (2 ^ (k + 1) - 2 ^ a - 1) z =
          oneOneSplits x (2 ^ (k + 1) - 2 ^ a - 1) z := by
        rw [distinctOneOneSplits_def, Finset.filter_eq_self]
        intro b hb; rw [mem_oneOneSplits_iff] at hb; rintro ⟨_, rfl⟩; exact hdisj hb.2.1
      rw [heq_sp, ← culamCount_def, show k + 1 = (k - a) + a + 1 by omega,
        culamCount_two_pow_sub_two_pow_sub_one_eq_one_iff a (k - a) x z hm_pos]
      have hx_div_lt : x / 2 ^ a < 2 ^ (k - a + 1) :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm, ← hPk_split]; exact hx_lt)
      have hz_div_lt : z / 2 ^ a < 2 ^ (k - a + 1) :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm, ← hPk_split]; exact hz_lt)
      rw [card_oneOneSplits_two_pow_sub_two_of_lt_eq_one_iff hm_pos hx_div_lt hz_div_lt]
      intro hcomb
      rcases hcomb.2 with hdiv1 | hdiv2
      · have htot := (add_eq_mul_add_iff_div_and_mod (by omega)).mpr ⟨hcomb.1, hdiv1⟩
        rw [Nat.mul_sub_one, ← hPk_split] at htot
        have : 2 ^ a ≤ 2 ^ (k + 1) := by
          rw [hPk_split]; exact le_mul_of_one_le_right (by omega) (by omega)
        omega
      · have htot := (add_eq_mul_add_iff_div_and_mod (by omega)).mpr ⟨hcomb.1, hdiv2⟩
        rw [← hPk_split] at htot; omega
  · simp only [hsum, false_and, false_or]
    rw [isPseudoUlam_iff, distinctOneOneSplits_eq_oneOneSplits_of_ne hsum, ← culamCount_def,
      ← culamCount_mod_two_pow hy_lt x z]
    have hx'_lt : x % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt x (Nat.two_pow_pos _)
    have hz'_lt : z % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt z (Nat.two_pow_pos _)
    have hu_lt : (x % 2 ^ (k + 1)) / 2 ^ a < 2 ^ (k - a + 1) :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm, ← hPk_split]; exact hx'_lt)
    have hv_lt : (z % 2 ^ (k + 1)) / 2 ^ a < 2 ^ (k - a + 1) :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm, ← hPk_split]; exact hz'_lt)
    have hpar_eq : Odd (x + z) ↔ Odd (x % 2 ^ (k + 1) + z % 2 ^ (k + 1)) := by
      have hx_div := (Nat.div_add_mod x (2 ^ (k + 1))).symm
      have hz_div := (Nat.div_add_mod z (2 ^ (k + 1))).symm
      have hP2 : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ']; omega
      have hmx : (2 ^ (k + 1) * (x / 2 ^ (k + 1))) % 2 = 0 := by rw [Nat.mul_mod, hP2]; simp
      have hmz : (2 ^ (k + 1) * (z / 2 ^ (k + 1))) % 2 = 0 := by rw [Nat.mul_mod, hP2]; simp
      rw [Nat.odd_iff, Nat.odd_iff]; omega
    rw [hpar_eq]
    have h1_rhs : 2 ^ (k + 1) - 1 = 2 ^ a * (2 ^ (k - a + 1) - 1) + (2 ^ a - 1) := by
      rw [Nat.mul_sub_one, ← hPk_split]
      have : 2 ^ a ≤ 2 ^ (k + 1) := by
        rw [hPk_split]; exact le_mul_of_one_le_right (by omega) (by omega)
      omega
    have h2_rhs : 2 ^ (k + 1) + 2 ^ a - 1 = 2 ^ a * 2 ^ (k - a + 1) + (2 ^ a - 1) := by
      rw [← hPk_split]; omega
    have hcc_iff :
        culamCount (2 ^ (k + 1) - 2 ^ a - 1) (x % 2 ^ (k + 1)) (z % 2 ^ (k + 1)) = 1 ↔
          x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 ∨
          x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 1) + 2 ^ a - 1 := by
      conv_lhs =>
        rw [show 2 ^ (k + 1) - 2 ^ a - 1 = 2 ^ ((k - a) + a + 1) - 2 ^ a - 1 by
          rw [show (k - a) + a + 1 = k + 1 by omega],
          culamCount_two_pow_sub_two_pow_sub_one_eq_one_iff a (k - a) _ _ hm_pos,
          card_oneOneSplits_two_pow_sub_two_of_lt_eq_one_iff hm_pos hu_lt hv_lt]
      rw [and_or_left, ← add_eq_mul_add_iff_div_and_mod (by omega),
        ← add_eq_mul_add_iff_div_and_mod (by omega), ← h1_rhs, ← h2_rhs]
    rw [hcc_iff]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    have hP2 : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ']; omega
    have h2a2 : 2 ^ a % 2 = 0 := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha; rw [pow_succ']; omega
    rcases h with h1 | h2 <;> (rw [Nat.odd_iff]; omega)

/-- Modular-congruence form of Part 3 matching `\label{zumkeller}` in `introduction.tex`:
for `0 < a < k` and `y = 2 ^ (k + 1) - 2 ^ a - 1`, `(x, z) ∈ ulamPairSet y` if and only if either
`x + z = y` with `x % 2 ^ (a + 1) < 2 ^ a`, or `(x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1`, or
`x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 1) + 2 ^ a - 1`. -/
theorem ulamPairSet_two_pow_sub_two_pow_sub_one_modEq {k a x z : ℕ} (ha : 0 < a) (hak : a < k) :
    (x, z) ∈ ulamPairSet (2 ^ (k + 1) - 2 ^ a - 1) ↔
      (x + z = 2 ^ (k + 1) - 2 ^ a - 1 ∧ x % 2 ^ (a + 1) < 2 ^ a) ∨
      (x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 ∨
      x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 1) + 2 ^ a - 1 := by
  rw [ulamPairSet_two_pow_sub_two_pow_sub_one ha hak]
  have hmod_iff : x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 ↔
      (x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := by
    have hP : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hx' : x % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt x hP
    have hz' : z % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt z hP
    rw [Nat.add_mod x z (2 ^ (k + 1))]
    constructor
    · intro h; rw [h]; exact Nat.mod_eq_of_lt (by omega)
    · intro h
      have hd := (Nat.div_add_mod (x % 2 ^ (k + 1) + z % 2 ^ (k + 1)) (2 ^ (k + 1))).symm
      rw [h] at hd
      have hq : (x % 2 ^ (k + 1) + z % 2 ^ (k + 1)) / 2 ^ (k + 1) = 0 := by
        by_contra hq_ne
        have : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) *
            ((x % 2 ^ (k + 1) + z % 2 ^ (k + 1)) / 2 ^ (k + 1)) :=
          Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hq_ne)
        omega
      rw [hq, Nat.mul_zero, Nat.zero_add] at hd; exact hd
  rw [hmod_iff]

/-! ### Biperiodicity dichotomy and eventual biperiodicity -/

private theorem not_isBiperiodic_of_isZumkeller {y k P Q : ℕ}
    (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) (hz : IsZumkeller y) :
    ¬ IsBiperiodic P Q (ulamPairSet y) := by
  intro hbi
  have hP_pos : 0 < P := hbi.1
  have hPk_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  rcases isZumkeller_cases hz hlo hhi with rfl | ⟨hk, rfl⟩ | ⟨a, ha, hak, rfl⟩
  · have hnot : (0, 2 ^ (k + 1) - 1) ∉ ulamPairSet (2 ^ (k + 1) - 1) := by
      rw [ulamPairSet_two_pow_sub_one]; omega
    have hmem : (0 + 2 ^ (k + 1) * P, 2 ^ (k + 1) - 1) ∈ ulamPairSet (2 ^ (k + 1) - 1) := by
      have hmul : 2 ^ (k + 1) ≤ 2 ^ (k + 1) * P := Nat.le_mul_of_pos_right _ hP_pos
      rw [ulamPairSet_two_pow_sub_one, Nat.zero_add, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      exact ⟨rfl, by omega⟩
    exact hnot ((hbi.add_mul_left (2 ^ (k + 1)) 0 (2 ^ (k + 1) - 1)).mp hmem)
  · have hP4 : 4 ≤ 2 ^ (k + 1) := by
      have : 2 ≤ 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
      rw [pow_succ']; omega
    have hnot : (0, 2 ^ (k + 1) - 1) ∉ ulamPairSet (2 ^ (k + 1) - 2) := by
      rw [ulamPairSet_two_pow_sub_two hk]; rintro (⟨_, hne⟩ | ⟨h1, _⟩ | ⟨h2, _⟩) <;> omega
    have hmem : (0 + 2 ^ (k + 1) * P, 2 ^ (k + 1) - 1) ∈ ulamPairSet (2 ^ (k + 1) - 2) := by
      have hmul : 2 ^ (k + 1) ≤ 2 ^ (k + 1) * P := Nat.le_mul_of_pos_right _ hP_pos
      rw [ulamPairSet_two_pow_sub_two hk]; refine Or.inl ⟨?_, by omega⟩
      rw [Nat.zero_add, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact hnot ((hbi.add_mul_left (2 ^ (k + 1)) 0 (2 ^ (k + 1) - 1)).mp hmem)
  · have h2a_lt : 2 ^ a < 2 ^ k := Nat.pow_lt_pow_right (by decide) hak
    have hPk : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hpos_a : 2 ≤ 2 ^ a := Nat.one_lt_pow (by omega) (by decide)
    have hmem : (0, 2 ^ (k + 1) - 2 ^ a - 1) ∈ ulamPairSet (2 ^ (k + 1) - 2 ^ a - 1) := by
      rw [ulamPairSet_two_pow_sub_two_pow_sub_one ha hak]; exact Or.inl ⟨by omega, by simp⟩
    have hnot : (0 + 2 ^ (k + 1) * P, 2 ^ (k + 1) - 2 ^ a - 1) ∉
        ulamPairSet (2 ^ (k + 1) - 2 ^ a - 1) := by
      rw [ulamPairSet_two_pow_sub_two_pow_sub_one ha hak, Nat.zero_add, Nat.mul_mod_right,
        Nat.mod_eq_of_lt (by omega : 2 ^ (k + 1) - 2 ^ a - 1 < 2 ^ (k + 1))]
      have hmul : 2 ^ (k + 1) ≤ 2 ^ (k + 1) * P := Nat.le_mul_of_pos_right _ hP_pos
      rintro (⟨h1, _⟩ | h2 | h3) <;> omega
    exact hnot ((hbi.add_mul_left (2 ^ (k + 1)) 0 (2 ^ (k + 1) - 2 ^ a - 1)).mpr hmem)

/-- Part 1 of `\label{intro-biperiodic}`: for `2 ^ k ≤ y < 2 ^ (k + 1)`, `ulamPairSet y` has a
biperiod if and only if `y` is not a Zumkeller number (in which case it has biperiod
`2 ^ (k + 1) × 2 ^ (k + 1)` via `ulamPairSet_biperiodic_of_not_isZumkeller`). -/
theorem isBiperiodic_ulamPairSet_iff_not_isZumkeller {y k : ℕ}
    (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) :
    (∃ P Q, IsBiperiodic P Q (ulamPairSet y)) ↔ ¬ IsZumkeller y :=
  ⟨fun ⟨_, _, hbi⟩ hz ↦ not_isBiperiodic_of_isZumkeller hlo hhi hz hbi,
    fun hnz ↦ ⟨2 ^ (k + 1), 2 ^ (k + 1), ulamPairSet_biperiodic_of_not_isZumkeller hlo hhi hnz⟩⟩

/-- Shift invariance outside the bottom-left block for Zumkeller `y`: whenever
`2 ^ k ≤ y < 2 ^ (k + 1)` and `¬ (x < 2 ^ (k + 1) ∧ z < 2 ^ (k + 1))`, shifting either coordinate
by `2 ^ (k + 1)` preserves membership in `ulamPairSet y`. -/
theorem shift_mem_ulamPairSet_iff_of_isZumkeller {y k x z : ℕ}
    (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) (hz : IsZumkeller y)
    (hout : ¬ (x < 2 ^ (k + 1) ∧ z < 2 ^ (k + 1))) :
    ((x + 2 ^ (k + 1), z) ∈ ulamPairSet y ↔ (x, z) ∈ ulamPairSet y) ∧
    ((x, z + 2 ^ (k + 1)) ∈ ulamPairSet y ↔ (x, z) ∈ ulamPairSet y) := by
  have h1L : (x + 2 ^ (k + 1) + z) % 2 ^ (k + 1) = (x + z) % 2 ^ (k + 1) := by
    rw [show x + 2 ^ (k + 1) + z = (x + z) + 2 ^ (k + 1) by omega, Nat.add_mod_right]
  have h1R : (x + (z + 2 ^ (k + 1))) % 2 ^ (k + 1) = (x + z) % 2 ^ (k + 1) := by
    rw [← Nat.add_assoc, Nat.add_mod_right]
  have hsum_ge : 2 ^ (k + 1) ≤ x + z := by omega
  rcases isZumkeller_cases hz hlo hhi with rfl | ⟨hk, rfl⟩ | ⟨a, ha, hak, rfl⟩
  · have hP : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    simp only [ulamPairSet_two_pow_sub_one, h1L, h1R]
    exact ⟨⟨fun h ↦ ⟨h.1, by omega⟩, fun h ↦ ⟨h.1, by omega⟩⟩,
      ⟨fun h ↦ ⟨h.1, by omega⟩, fun h ↦ ⟨h.1, by omega⟩⟩⟩
  · have hP4 : 4 ≤ 2 ^ (k + 1) := by
      have : 2 ≤ 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
      rw [pow_succ']; omega
    have hval : ∀ u v : ℕ, ¬ (u < 2 ^ (k + 1) ∧ v < 2 ^ (k + 1)) →
        ((u, v) ∈ ulamPairSet (2 ^ (k + 1) - 2) ↔
          (u + v) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1) := fun u v huv ↦ by
      rw [ulamPairSet_two_pow_sub_two hk]
      refine ⟨?_, fun hm ↦ Or.inl ⟨hm, by omega⟩⟩
      rintro (⟨hm, _⟩ | ⟨h1, _⟩ | ⟨h2, _, _⟩) <;> [exact hm; omega; omega]
    rw [hval (x + 2 ^ (k + 1)) z (by omega), hval x (z + 2 ^ (k + 1)) (by omega),
      hval x z hout, h1L, h1R]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have hpos_a : 2 ≤ 2 ^ a := Nat.one_lt_pow (by omega) (by decide)
    have hlt_a : 2 ^ a < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hval : ∀ u v : ℕ, ¬ (u < 2 ^ (k + 1) ∧ v < 2 ^ (k + 1)) →
        ((u, v) ∈ ulamPairSet (2 ^ (k + 1) - 2 ^ a - 1) ↔
          (u + v) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 ∨
          u % 2 ^ (k + 1) + v % 2 ^ (k + 1) = 2 ^ (k + 1) + 2 ^ a - 1) := fun u v huv ↦ by
      rw [ulamPairSet_two_pow_sub_two_pow_sub_one_modEq ha hak]
      refine ⟨?_, fun h ↦ Or.inr h⟩
      rintro (⟨h1, _⟩ | h2 | h3) <;> [omega; exact Or.inl h2; exact Or.inr h3]
    rw [hval (x + 2 ^ (k + 1)) z (by omega), hval x (z + 2 ^ (k + 1)) (by omega),
      hval x z hout, h1L, h1R, Nat.add_mod_right, Nat.add_mod_right]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- Part 2 of `\label{intro-biperiodic}`: if `2 ^ k ≤ y < 2 ^ (k + 1)` and `y` is a Zumkeller
number, then `ulamPairSet y` agrees outside the bottom-left block
`{(x, z) | x < 2 ^ (k + 1) ∧ z < 2 ^ (k + 1)}` with a `2 ^ (k + 1) × 2 ^ (k + 1)`-biperiodic set
`S ⊆ ℕ × ℕ`. -/
theorem eventually_biperiodic_ulamPairSet_of_isZumkeller {y k : ℕ}
    (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) (hz : IsZumkeller y) :
    ∃ S : Set (ℕ × ℕ), IsBiperiodic (2 ^ (k + 1)) (2 ^ (k + 1)) S ∧
      ∀ x z, ¬ (x < 2 ^ (k + 1) ∧ z < 2 ^ (k + 1)) →
        ((x, z) ∈ ulamPairSet y ↔ (x, z) ∈ S) :=
  ⟨{p | (p.1 + 2 ^ (k + 1), p.2) ∈ ulamPairSet y},
    ⟨Nat.two_pow_pos (k + 1), Nat.two_pow_pos (k + 1), fun _ _ ↦
      ⟨by simp only [Set.mem_ofPred_eq]
          exact (shift_mem_ulamPairSet_iff_of_isZumkeller hlo hhi hz (by omega)).1,
       by simp only [Set.mem_ofPred_eq]
          exact (shift_mem_ulamPairSet_iff_of_isZumkeller hlo hhi hz (by omega)).2⟩⟩,
    fun _ _ hout ↦ by
      simp only [Set.mem_ofPred_eq]
      exact (shift_mem_ulamPairSet_iff_of_isZumkeller hlo hhi hz hout).1.symm⟩

/-! ### Odd-even coincidence outside the bottom-left block -/

/-- For odd Zumkeller `y` with `2 ^ k ≤ y < 2 ^ (k + 1)`, `ulamPairSet y` and
`ulamPairSet (y - 1)` coincide at every pair `(x, z)` outside the bottom-left block
`x < 2 ^ (k + 1) ∧ z < 2 ^ (k + 1)`. -/
theorem ulamPairSet_eqOn_outside_of_odd_isZumkeller {y k x z : ℕ}
    (hodd : Odd y) (hz : IsZumkeller y) (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1))
    (hout : ¬ (x < 2 ^ (k + 1) ∧ z < 2 ^ (k + 1))) :
    (x, z) ∈ ulamPairSet y ↔ (x, z) ∈ ulamPairSet (y - 1) := by
  have hsum_ge : 2 ^ (k + 1) ≤ x + z := by omega
  rcases isZumkeller_cases hz hlo hhi with rfl | ⟨hk, hy_eq⟩ | ⟨a, ha, hak, rfl⟩
  · cases k with
    | zero =>
      change (x, z) ∈ ulamPairSet (2 ^ (0 + 1) - 1) ↔ (x, z) ∈ ulamPairSet 0
      rw [ulamPairSet_two_pow_sub_one, mem_ulamPairSet_iff, easy_cases_zero]
      simp only [show 2 ^ (0 + 1) = 2 from rfl, Nat.odd_iff]; omega
    | succ m =>
      have hm_pos : 0 < m + 1 := Nat.succ_pos m
      have hP4 : 4 ≤ 2 ^ (m + 2) := by
        have : 2 ≤ 2 ^ (m + 1) := Nat.one_lt_pow (by omega) (by decide)
        rw [pow_succ']; omega
      change (x, z) ∈ ulamPairSet (2 ^ (m + 2) - 1) ↔
        (x, z) ∈ ulamPairSet (2 ^ (m + 2) - 1 - 1)
      have hsub_eq : 2 ^ (m + 2) - 1 - 1 = 2 ^ ((m + 1) + 1) - 2 := by
        change 2 ^ (m + 2) - 1 - 1 = 2 ^ (m + 2) - 2; omega
      rw [hsub_eq, ulamPairSet_two_pow_sub_one (k := m + 1), ulamPairSet_two_pow_sub_two hm_pos]
      change ¬ (x < 2 ^ (m + 2) ∧ z < 2 ^ (m + 2)) at hout
      change 2 ^ (m + 2) ≤ x + z at hsum_ge
      exact ⟨fun h ↦ Or.inl h,
        by rintro (h | ⟨h1, _⟩ | ⟨h2, _, _⟩) <;> [exact h; omega; omega]⟩
  · exfalso; exact odd_ne_two_pow_sub_two hodd k hk hy_eq
  · have hpos_a : 2 ≤ 2 ^ a := Nat.one_lt_pow (by omega) (by decide)
    have h2a1_le : 2 ^ a * 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) hak; rwa [pow_succ] at this
    have hPk : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hnz_sub : ¬ IsZumkeller (2 ^ (k + 1) - 2 ^ a - 1 - 1) := fun hzm ↦ by
      rcases isZumkeller_cases hzm (k := k) (by omega) (by omega) with
        h1 | ⟨_, h2⟩ | ⟨b, hb, hbk, h3⟩
      · omega
      · omega
      · obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
        obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
        have h2b_lt : 2 ^ (b' + 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) hbk
        rw [pow_succ' _ b'] at h3 h2b_lt
        rw [pow_succ' _ a'] at h3 hpos_a h2a1_le; omega
    rw [mem_ulamPairSet_iff_odd_and_isPseudoUlam (odd_ne_two_pow_sub_two hodd),
      mem_ulamPairSet_iff_of_not_isZumkeller hnz_sub]
    refine and_congr_right fun hodd_xz ↦ ?_
    rw [isPseudoUlam_iff, distinctOneOneSplits_eq_oneOneSplits_of_ne (by omega),
      ← culamCount_def, culamCount_eq_sub_one_of_odd hodd hodd_xz, culam_def, Fin.ext_iff]
    change culamCount (2 ^ (k + 1) - 2 ^ a - 1 - 1) x z = 1 ↔
      min (culamCount (2 ^ (k + 1) - 2 ^ a - 1 - 1) x z) 2 = 1; omega

/-- Combined statement of `\label{odd-even-equal-intro}`: for odd `y` with
`2 ^ k ≤ y < 2 ^ (k + 1)`, `ulamPairSet y = ulamPairSet (y - 1)` when `y` is not Zumkeller, and
for Zumkeller `y` the two sets coincide at all `(x, z)` outside the bottom-left block
`x < 2 ^ (k + 1) ∧ z < 2 ^ (k + 1)`. -/
theorem odd_even_equal_intro {y k : ℕ} (hodd : Odd y) (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) :
    (¬ IsZumkeller y → ulamPairSet y = ulamPairSet (y - 1)) ∧
    (IsZumkeller y → ∀ x z, ¬ (x < 2 ^ (k + 1) ∧ z < 2 ^ (k + 1)) →
      ((x, z) ∈ ulamPairSet y ↔ (x, z) ∈ ulamPairSet (y - 1))) :=
  ⟨ulamPairSet_eq_sub_one_of_odd_not_isZumkeller hodd,
    fun hz _ _ hout ↦ ulamPairSet_eqOn_outside_of_odd_isZumkeller hodd hz hlo hhi hout⟩

/-! ### Elimination of probably-not-Ulam words (`parity.tex:9, 16`) -/

/-- Every two-`1` Ulam word `binWord₂ x y z ∈ ulamSet` is pseudo-Ulam (`parity.tex:9, 16`). -/
theorem isPseudoUlam_of_mem_ulamSet {x y z : ℕ} (hw : binWord₂ x y z ∈ ulamSet) :
    IsPseudoUlam x y z := by
  by_cases hy : ∀ k : ℕ, 0 < k → y ≠ 2 ^ (k + 1) - 2
  · exact ((mem_ulamPairSet_iff_odd_and_isPseudoUlam hy).mp hw).2
  · push Not at hy
    obtain ⟨k, hk, rfl⟩ := hy
    have hmem : (x, z) ∈ ulamPairSet (2 ^ (k + 1) - 2) := hw
    rw [ulamPairSet_two_pow_sub_two hk] at hmem
    have hP4 : 4 ≤ 2 ^ (k + 1) := by
      have : 2 ≤ 2 ^ k := Nat.one_lt_pow hk.ne' (by decide)
      rw [pow_succ']; omega
    have hP2 : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ']; omega
    rcases hmem with ⟨hmod, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
    · have hodd : Odd (x + z) := odd_of_mod_eq_sub_one (by omega) hP2 hmod
      have hne_y : x + z ≠ 2 ^ (k + 1) - 2 := by rw [Nat.odd_iff] at hodd; omega
      rw [isPseudoUlam_iff, distinctOneOneSplits_eq_oneOneSplits_of_ne hne_y, ← culamCount_def]
      exact (culamCount_two_pow_sub_two_eq_one_iff_of_odd hk hodd).mpr hmod
    · exact (mem_ulamSet_binWord₂_iff_isPseudoUlam_of_not_pred
        (fun _ hm ↦ absurd (not_too_small hm) (by omega))
        (fun _ hm ↦ absurd (not_too_small hm) (by omega))).mp hw
    · refine (mem_ulamSet_binWord₂_iff_isPseudoUlam_of_not_pred ?_ ?_).mp hw
      · intro _ hm1
        have h1 := (ulamPairSet_two_pow_sub_two hk (x := x - 1) (z := z)).mp hm1
        rcases h1 with ⟨_, hne⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
      · intro _ hm2
        have h2 := (ulamPairSet_two_pow_sub_two hk (x := x) (z := z - 1)).mp hm2
        rcases h2 with ⟨_, hne⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega

/-- Probably-not-Ulam words are never Ulam (`parity.tex:9, 16`). -/
theorem not_mem_ulamSet_of_isProbablyNotUlam {x y z : ℕ} (h : IsProbablyNotUlam x y z) :
    binWord₂ x y z ∉ ulamSet := fun hw ↦ by
  have hp := isPseudoUlam_of_mem_ulamSet hw
  rw [isPseudoUlam_iff] at hp
  rw [isProbablyNotUlam_iff] at h
  omega

/-- Words that are non-Ulam prior to the update step are never Ulam (`parity.tex:9, 12`). -/
theorem not_mem_ulamSet_of_isNonUlamPrior {x y z : ℕ} (h : IsNonUlamPrior x y z) :
    binWord₂ x y z ∉ ulamSet := fun hw ↦ by
  have hp := isPseudoUlam_of_mem_ulamSet hw
  rw [isPseudoUlam_iff] at hp
  rw [isNonUlamPrior_iff] at h
  omega

/-! ### Non-vacuity and concrete benchmark witnesses -/

/-- Concrete witnesses for `y = 1` (`k = 0` in `ulamPairSet_two_pow_sub_one`): `(1, 0)` is excluded
as an impurity on `x + z = 1`, whereas `(1, 2) ∈ ulamPairSet 1` and `(1, 2) ∈ ulamPairSet 0`. -/
theorem ulamPairSet_one_witnesses :
    (1, 0) ∉ ulamPairSet 1 ∧ (1, 0) ∈ ulamPairSet 0 ∧
    (1, 2) ∈ ulamPairSet 1 ∧ (1, 2) ∈ ulamPairSet 0 :=
  ⟨by rw [show (1 : ℕ) = 2 ^ (0 + 1) - 1 from rfl, ulamPairSet_two_pow_sub_one]; omega,
   by rw [mem_ulamPairSet_iff, easy_cases_zero]; decide,
   by rw [show (1 : ℕ) = 2 ^ (0 + 1) - 1 from rfl, ulamPairSet_two_pow_sub_one]; decide,
   by rw [mem_ulamPairSet_iff, easy_cases_zero]; decide⟩

/-- Concrete witnesses for `y = 5` (`k = 2, a = 1` in `ulamPairSet_two_pow_sub_two_pow_sub_one`):
`(1, 4) ∈ ulamPairSet 5` on the impurity diagonal (`1 % 4 < 2`), `(2, 3) ∉ ulamPairSet 5`
(`2 % 4 ≥ 2`), and `(3, 6) ∈ ulamPairSet 5` on the periodic diagonal `x' + z' = 9`. -/
theorem ulamPairSet_five_witnesses :
    IsZumkeller 5 ∧ (1, 4) ∈ ulamPairSet 5 ∧ (2, 3) ∉ ulamPairSet 5 ∧
    (3, 6) ∈ ulamPairSet 5 ∧ (9, 4) ∉ ulamPairSet 5 := by
  have hy5 : (5 : ℕ) = 2 ^ (2 + 1) - 2 ^ 1 - 1 := rfl
  refine ⟨isZumkeller_five, ?_, ?_, ?_, ?_⟩ <;>
    rw [hy5, ulamPairSet_two_pow_sub_two_pow_sub_one (by decide) (by decide)] <;> decide

/-- Concrete witnesses for Figure `\label{fig:23}` (`y = 23 = 2 ^ 5 - 2 ^ 3 - 1`, `k = 4, a = 3`):
checkerboard segments on `x + z = 23` inside the bottom-left `32 × 32` block and agreement with
`ulamPairSet 22` outside it. -/
theorem ulamPairSet_twenty_three_witnesses :
    IsZumkeller 23 ∧ (7, 16) ∈ ulamPairSet 23 ∧ (8, 15) ∉ ulamPairSet 23 ∧
    (40, 31) ∈ ulamPairSet 23 ∧ (40, 31) ∈ ulamPairSet 22 := by
  have hz23 : IsZumkeller 23 := by rw [isZumkeller_iff]; decide
  have hy23 : (23 : ℕ) = 2 ^ (4 + 1) - 2 ^ 3 - 1 := rfl
  have hm40 : (40, 31) ∈ ulamPairSet 23 := by
    rw [hy23, ulamPairSet_two_pow_sub_two_pow_sub_one (by decide) (by decide)]; decide
  refine ⟨hz23, ?_, ?_, hm40,
    (ulamPairSet_eqOn_outside_of_odd_isZumkeller (k := 4) ⟨11, rfl⟩ hz23
      (by decide) (by decide) (by decide)).mp hm40⟩ <;>
    rw [hy23, ulamPairSet_two_pow_sub_two_pow_sub_one (by decide) (by decide)] <;> decide

/-- Concrete witnesses for Figure `\label{fig:30}` (`y = 30 = 2 ^ 5 - 2`, `k = 4`): even points on
`x + z = 30`, interior points on `x + z = 32`, exclusion on `x + z = 31`, and periodic diagonal
`x + z = 63`. -/
theorem ulamPairSet_thirty_witnesses :
    IsZumkeller 30 ∧ (14, 16) ∈ ulamPairSet 30 ∧ (15, 16) ∉ ulamPairSet 30 ∧
    (15, 17) ∈ ulamPairSet 30 ∧ (32, 31) ∈ ulamPairSet 30 := by
  have hz30 : IsZumkeller 30 := by rw [isZumkeller_iff]; decide
  have hy30 : (30 : ℕ) = 2 ^ (4 + 1) - 2 := rfl
  refine ⟨hz30, ?_, ?_, ?_, ?_⟩ <;>
    rw [hy30, ulamPairSet_two_pow_sub_two (by decide)] <;> decide

/-- Concrete witnesses for Figure `\label{fig:31}` (`y = 31 = 2 ^ 5 - 1`, `k = 4`): missing main
diagonal `x + z = 31`, presence on `x + z = 63`, and coincidence with `ulamPairSet 30` outside the
`32 × 32` bottom-left block. -/
theorem ulamPairSet_thirty_one_witnesses :
    IsZumkeller 31 ∧ (15, 16) ∉ ulamPairSet 31 ∧ (32, 31) ∈ ulamPairSet 31 ∧
    ((32, 0) ∉ ulamPairSet 31 ∧ (32, 0) ∉ ulamPairSet 30) := by
  have hz31 : IsZumkeller 31 := by rw [isZumkeller_iff]; decide
  have hy31 : (31 : ℕ) = 2 ^ (4 + 1) - 1 := rfl
  have h32 : (32, 0) ∉ ulamPairSet 31 := by rw [hy31, ulamPairSet_two_pow_sub_one]; decide
  refine ⟨hz31, ?_, ?_, h32, fun hm ↦ h32
    ((ulamPairSet_eqOn_outside_of_odd_isZumkeller (k := 4) ⟨15, rfl⟩ hz31
      (by decide) (by decide) (by decide)).mpr hm)⟩ <;>
    rw [hy31, ulamPairSet_two_pow_sub_one] <;> decide

/-- Sharpness witness for `0 < k` in `ulamPairSet_two_pow_sub_two`: at `k = 0`, `2 ^ (0 + 1) - 2 =
0` and `(0, 0) ∉ ulamPairSet 0` even though `0 + 0 = 2 ^ (0 + 1) - 2` with `0` even. -/
theorem not_mem_ulamPairSet_zero_zero :
    (0, 0) ∉ ulamPairSet (2 ^ (0 + 1) - 2) ∧ 0 + 0 = 2 ^ (0 + 1) - 2 ∧ Even 0 := by
  refine ⟨?_, rfl, ⟨0, rfl⟩⟩
  rw [show 2 ^ (0 + 1) - 2 = 0 from rfl, mem_ulamPairSet_iff, easy_cases_zero]; decide

end Papers.arxiv_2211_14229
