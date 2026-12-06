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

public import Papers.arxiv_2211_14229.ZumkellerCases
public import Papers.arxiv_2211_14229.TensorStructure

import PaperLib.Data.Nat.Popcount
import Mathlib.Tactic

/-!
# Sharp Bounds, Filled Diagonals, and Minimal Biperiods for Two-`1` Ulam Words

Formalization of the sharp lower and upper diagonal bounds, the two filled bounding diagonals,
and the minimal biperiod remark
(`parity.tex:300-302`) for two-`1` binary Ulam words from `arXiv:2211.14229`
(`namespace Papers.arxiv_2211_14229`).

## Main declarations

* **Sharp lower bound (`consequences.tex:6`, `introduction.tex:302`)**:
  `add_ge_two_pow_sub_one_of_culam_eq_one`, `cute_thm_part1`, `isZumkeller_of_mem_ulamPairSet_lt`.
* **Sharp upper bound (`consequences.tex:7`,
  `introduction.tex:305`)**: `culam_eq_zero_of_lt_mod_add_mod`, `mod_add_mod_le_of_culam_eq_one`,
  `cute_thm_part2`.
* **Filled lower diagonal (`consequences.tex:8`, `introduction.tex:306`)**:
  `mod_add_mod_eq_sub_one_iff`, `culam_eq_one_of_mod_add_mod_eq_sub_one`, `cute_thm_part3`.
* **Filled upper diagonal, sharp repair, and bundled theorem (`consequences.tex:3-10`,
  `introduction.tex:299-307`)**: `culam_eq_one_of_upper_diagonal`, `cute_thm_part4`,
  `not_cute_thm_part4_literal`, `not_mem_ulamPairSet_two_one_two`, `cute_thm`,
  `consequential_properties`.
* **Minimal biperiod (`parity.tex:300-302`)**: `mem_ulamPairSet_zero_right_iff`,
  `mem_ulamPairSet_zero_left_iff`, `two_pow_succ_dvd_of_isBiperiodic_ulamPairSet`,
  `two_pow_succ_le_of_isBiperiodic_ulamPairSet`.
* **Witness for Figure `\label{fig:117}`**: `ulamPairSet_117_witness`.

## Source correspondence

* `consequences.tex`:
  * `\label{cute-thm}` — `cute_thm_part1`, `cute_thm_part2`, `cute_thm_part3`, `cute_thm_part4`,
    `cute_thm`.
  * `\label{helpful-upper-bound}` — `mod_add_mod_le_of_culam_eq_one`, `cute_thm_part2`.
* `introduction.tex`:
  * `\label{consequential-properties}` / `\label{not-too-small-improved}` —
    `isZumkeller_of_mem_ulamPairSet_lt`, `consequential_properties`.
  * Figure `\label{fig:117}` (`\ulam[117]`) — `ulamPairSet_117_witness`.
* `parity.tex`:
  * Remark after `\label{biperiodic}` (`parity.tex:300-302`) — `mem_ulamPairSet_zero_right_iff`,
    `mem_ulamPairSet_zero_left_iff`, `two_pow_succ_dvd_of_isBiperiodic_ulamPairSet`,
    `two_pow_succ_le_of_isBiperiodic_ulamPairSet`.

## Formalization notes

* In `consequences.tex:9` (part 4 of `\label{cute-thm}`), the
  statement asserts `(x, z) ∈ ulamPairSet y` for all `y` on the upper odd diagonal, omitting the
  exception `x + z ≠ 2 ^ (k + 1) - 1` when `y ∈ {2 ^ (k + 1) - 1, 2 ^ (k + 1) - 2}` (which is
  present in `introduction.tex:306`). This literal claim fails at `(y, k, x, z) = (1, 0, 0, 1)`
  (`not_cute_thm_part4_literal`) and `(2, 1, 1, 2)` (`not_mem_ulamPairSet_two_one_two`);
  `cute_thm_part4` proves the sharp repaired statement.
-/

public section

namespace Papers.arxiv_2211_14229

/-! ### Arithmetic, bitwise, and parity helpers -/

private theorem culam_eq_one_iff_culamCount_eq_one {y x z : ℕ} :
    culam y x z = 1 ↔ culamCount y x z = 1 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [culam_def] at hv; dsimp only at hv; omega
  · intro h
    apply Fin.ext; rw [culam_def]; change min (culamCount y x z) 2 = 1; rw [h]; rfl

private theorem culam_eq_sub_one_of_odd {y x z : ℕ} (hy : Odd y) (hxz : Odd (x + z)) :
    culam y x z = culam (y - 1) x z := by
  apply Fin.ext; rw [culam_def, culam_def]
  change min (culamCount y x z) 2 = min (culamCount (y - 1) x z) 2
  rw [culamCount_eq_sub_one_of_odd hy hxz]

private theorem land_two_mul_eq_zero_iff (x a : ℕ) :
    x &&& (2 * a) = 0 ↔ (x / 2) &&& a = 0 := by
  rw [show 2 * a = Nat.bit false a from rfl]
  conv_lhs => rw [← Nat.bit_bodd_div2 x, Nat.land_bit, Nat.div2_val]; simp

private theorem land_two_mul_add_one_eq_zero_iff (x a : ℕ) :
    x &&& (2 * a + 1) = 0 ↔ x % 2 = 0 ∧ (x / 2) &&& a = 0 := by
  rw [show 2 * a + 1 = Nat.bit true a from rfl]
  conv_lhs => rw [← Nat.bit_bodd_div2 x, Nat.land_bit, Nat.div2_val]
  rw [Nat.bit_eq_zero_iff, Bool.and_true, Nat.mod_two_of_bodd]; cases x.bodd <;> simp

private theorem land_add_one_of_even {x a : ℕ} (hx : x % 2 = 0) (ha : a % 2 = 0) :
    x &&& (a + 1) = 0 ↔ x &&& a = 0 := by
  rw [show a + 1 = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff,
    show a = 2 * (a / 2) by omega, land_two_mul_eq_zero_iff]
  simp [hx]

private theorem odd_add_of_odd_of_culam_eq_one {y x z : ℕ} (hy : Odd y)
    (hc : culam y x z = 1) : Odd (x + z) := by
  rw [culam_eq_one_iff_culamCount_eq_one, culamCount_def] at hc
  by_contra hnot
  rw [Nat.not_odd_iff_even, Nat.even_iff] at hnot
  obtain ⟨y', rfl⟩ := hy
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
  · let S := oneOneSplits x (2 * y' + 1) z
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (· % 2 = 0)
    have hbij : (S.filter fun a ↦ a % 2 = 0).card = (S.filter fun a ↦ ¬ a % 2 = 0).card := by
      refine Finset.card_nbij' (fun a ↦ a + 1) (fun b ↦ b - 1) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [S, Finset.mem_coe, Finset.mem_filter, mem_oneOneSplits_iff] at ha ⊢
        obtain ⟨⟨hle, hxa, hza⟩, ha2⟩ := ha
        refine ⟨⟨by omega, (land_add_one_of_even hx ha2).mpr hxa, ?_⟩, by omega⟩
        rw [Nat.land_comm] at hza ⊢
        have hb2 : (2 * y' + 1 - (a + 1)) % 2 = 0 := by omega
        rw [show 2 * y' + 1 - a = (2 * y' + 1 - (a + 1)) + 1 by omega,
          land_add_one_of_even hz hb2] at hza
        exact hza
      · intro b hb
        simp only [S, Finset.mem_coe, Finset.mem_filter, mem_oneOneSplits_iff] at hb ⊢
        obtain ⟨⟨hle, hxb, hzb⟩, hb2⟩ := hb
        have hb1 : (b - 1) % 2 = 0 := by omega
        refine ⟨⟨by omega, ?_, ?_⟩, hb1⟩
        · rw [show b = (b - 1) + 1 by omega, land_add_one_of_even hx hb1] at hxb; exact hxb
        · rw [Nat.land_comm] at hzb ⊢
          rw [show 2 * y' + 1 - (b - 1) = (2 * y' + 1 - b) + 1 by omega,
            land_add_one_of_even hz (by omega)]
          exact hzb
      · intro _ _; dsimp only; omega
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_filter] at hb; dsimp only; omega
    change S.card = 1 at hc
    omega
  · omega
  · omega
  · have hempty : oneOneSplits x (2 * y' + 1) z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha; rw [mem_oneOneSplits_iff] at ha
      rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
      · have hzb := ha.2.2
        rw [Nat.land_comm, show 2 * y' + 1 - a = 2 * ((2 * y' + 1 - a) / 2) + 1 by omega,
          land_two_mul_add_one_eq_zero_iff] at hzb
        omega
      · have hxa := ha.2.1
        rw [show a = 2 * (a / 2) + 1 by omega, land_two_mul_add_one_eq_zero_iff] at hxa
        omega
    rw [hempty, Finset.card_empty] at hc; omega

private theorem exists_two_pow_mul_odd :
    ∀ n : ℕ, 0 < n → Even n → ∃ d m : ℕ, 0 < d ∧ Odd m ∧ n = 2 ^ d * m := by
  intro n
  refine Nat.strongRecOn n fun n ih hpos hev ↦ ?_
  obtain ⟨q, rfl⟩ := hev
  have hq : 0 < q := by omega
  rcases Nat.even_or_odd q with hqev | hqodd
  · obtain ⟨d, m, hd, hm, hqm⟩ := ih q (by omega) hq hqev
    refine ⟨d + 1, m, Nat.succ_pos d, hm, ?_⟩
    rw [hqm, pow_succ']; ring
  · exact ⟨1, q, Nat.one_pos, hqodd, by rw [pow_one]; ring⟩

private theorem factor_even_ne_two_pow {y k : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1))
    (hne : y ≠ 2 ^ k) (hev : Even y) :
    ∃ d y' : ℕ, 0 < d ∧ d < k ∧ Odd y' ∧ y = 2 ^ d * y' ∧ y' < y ∧
      2 ^ (k - d) ≤ y' - 1 ∧ y' < 2 ^ (k - d + 1) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (Nat.two_pow_pos k) hlo
  obtain ⟨d, y', hd, hy'_odd, rfl⟩ := exists_two_pow_mul_odd y hy_pos hev
  have hy'_pos : 0 < y' := hy'_odd.pos
  have hdk : d < k := by
    by_contra hge
    have hkd : k ≤ d := Nat.le_of_not_lt hge
    rcases eq_or_lt_of_le hkd with rfl | hlt
    · have hy'lt : y' < 2 := by
        rw [pow_succ] at hhi
        exact Nat.lt_of_mul_lt_mul_left hhi
      have hy'1 : y' = 1 := by omega
      rw [hy'1, mul_one] at hne; exact hne rfl
    · have h1 : 2 ^ (k + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hlt
      have h2 : 2 ^ d ≤ 2 ^ d * y' := Nat.le_mul_of_pos_right _ hy'_pos
      omega
  have h2d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
  have h2d_ge2 : 2 ≤ 2 ^ d := Nat.one_lt_pow (by omega) (by decide)
  have hlo' : 2 ^ (k - d) ≤ y' := by
    refine Nat.le_of_mul_le_mul_left ?_ h2d_pos
    rwa [← pow_add, show d + (k - d) = k by omega]
  have hhi' : y' < 2 ^ (k - d + 1) := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ d) ?_
    rwa [← pow_add, show d + (k - d + 1) = k + 1 by omega]
  have hy'_ne : y' ≠ 2 ^ (k - d) := by
    intro heq
    have hkd_pos : 0 < k - d := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hkd_pos
    rw [heq, hm, pow_succ', Nat.odd_iff] at hy'_odd; omega
  have hy'_lt : y' < 2 ^ d * y' := by
    have : 2 * y' ≤ 2 ^ d * y' := Nat.mul_le_mul_right y' h2d_ge2
    omega
  exact ⟨d, y', hd, hdk, hy'_odd, rfl, hy'_lt, by omega, hhi'⟩

private theorem mod_two_pow_split {u k d : ℕ} (hdk : d < k) :
    u % 2 ^ (k + 1) = 2 ^ d * ((u / 2 ^ d) % 2 ^ (k - d + 1)) + u % 2 ^ d := by
  have hpow : 2 ^ (k + 1) = 2 ^ d * 2 ^ (k - d + 1) := by
    rw [← pow_add, show d + (k - d + 1) = k + 1 by omega]
  rw [hpow, Nat.mod_mul, Nat.add_comm]

private theorem cavemanAdd_mul_ne_one_of_ne_one {a b e₁ e₂ : Fin 3} (ha : a ≠ 1) (hb : b ≠ 1) :
    cavemanAdd (cavemanMul a e₁) (cavemanMul b e₂) ≠ 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases e₁ <;> fin_cases e₂ <;> simp_all

private theorem cavemanAdd_mul_self_ne_one {c e₁ : Fin 3} (he : e₁ ≠ 0) :
    cavemanAdd (cavemanMul c e₁) (cavemanMul c 1) ≠ 1 := by
  fin_cases c <;> fin_cases e₁ <;> simp_all

private theorem odd_iff_odd_mod_two_pow {x z k : ℕ} :
    Odd (x + z) ↔ Odd (x % 2 ^ (k + 1) + z % 2 ^ (k + 1)) := by
  have hP2 : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ']; omega
  have hx := (Nat.div_add_mod x (2 ^ (k + 1))).symm
  have hz := (Nat.div_add_mod z (2 ^ (k + 1))).symm
  have hmx : (2 ^ (k + 1) * (x / 2 ^ (k + 1))) % 2 = 0 := by rw [Nat.mul_mod, hP2]; simp
  have hmz : (2 ^ (k + 1) * (z / 2 ^ (k + 1))) % 2 = 0 := by rw [Nat.mul_mod, hP2]; simp
  rw [Nat.odd_iff, Nat.odd_iff]; omega

private theorem tileE₁_eq_one_of_add_eq_two_pow_sub_two_or_sub_three {d : ℕ}
    {p : Fin (2 ^ d) × Fin (2 ^ d)} (hd : 0 < d)
    (hsum : p.1.val + p.2.val = 2 ^ d - 2 ∨ p.1.val + p.2.val = 2 ^ d - 3) :
    tileE₁ d p = 1 := by
  rcases hsum with h2 | h3
  · exact tileE₁_eq_one_of_add_eq_two_pow_sub_two hd h2
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with rfl | hd2
    · exact tileE₁_eq_one_of_add_eq_two_pow_sub_two hd (by simpa using h3)
    · have h2d4 : 4 ≤ 2 ^ d := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ d)
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        rw [pow_add]; omega
      have hlt : p.1.val + p.2.val < 2 ^ d - 1 := by omega
      rw [tileE₁_eq_one_iff]; refine ⟨hlt, ?_⟩
      obtain ⟨he, hxe, hze, hmax⟩ := maxZeroPairBit_of_add_lt hlt
      set e := maxZeroPairBit d p.1.val p.2.val
      set u := p.1.val / 2 ^ (e + 1)
      set v := p.2.val / 2 ^ (e + 1)
      have hpow : 2 ^ (e + 1) * 2 ^ (d - e - 1) = 2 ^ d := by
        rw [← pow_add, show e + 1 + (d - e - 1) = d by omega]
      have hu_lt : u < 2 ^ (d - e - 1) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), mul_comm, hpow]; exact p.1.isLt
      have hv_lt : v < 2 ^ (d - e - 1) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), mul_comm, hpow]; exact p.2.isLt
      have hor_lt : u ||| v < 2 ^ (d - e - 1) := Nat.or_lt_two_pow hu_lt hv_lt
      have hor_eq : u ||| v = 2 ^ (d - e - 1) - 1 := by
        rw [Nat.eq_iff_testBit_eq]; intro j
        by_cases hj : j < d - e - 1
        · rw [Nat.testBit_two_pow_sub_one, decide_eq_true hj, Nat.testBit_lor,
            Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
          have hnf := hmax (e + 1 + j) (by omega) (by omega)
          simp only [mod_pow_succ_lt_iff_testBit_eq_false] at hnf
          rw [show j + (e + 1) = e + 1 + j by omega]
          cases hx : p.1.val.testBit (e + 1 + j) <;> simp_all
        · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hor_lt
              (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj))),
            Nat.testBit_two_pow_sub_one, decide_eq_false hj]
      have hdiv_ge : 2 ^ (d - e - 1) - 1 ≤ u + v := by
        have := Nat.lor_add_land u v; omega
      have hdiv_lt : u + v < 2 ^ (d - e - 1) := by
        by_contra hge
        have hm := Nat.mul_le_mul_left (2 ^ (e + 1)) (Nat.le_of_not_lt hge)
        rw [hpow, Nat.mul_add] at hm
        have h1 : 2 ^ (e + 1) * u ≤ p.1.val := Nat.mul_div_le p.1.val (2 ^ (e + 1))
        have h2 : 2 ^ (e + 1) * v ≤ p.2.val := Nat.mul_div_le p.2.val (2 ^ (e + 1))
        omega
      have hdiv_eq : u + v = 2 ^ (d - e - 1) - 1 := by omega
      have hmul : 2 ^ (e + 1) * (u + v) = 2 ^ d - 2 ^ (e + 1) := by
        rw [hdiv_eq, Nat.mul_sub_left_distrib, Nat.mul_one, hpow]
      have hmod : ∀ w, w % 2 ^ (e + 1) < 2 ^ e → w % 2 ^ (e + 1) = w % 2 ^ e := fun w hw ↦ by
        rw [← Nat.mod_eq_of_lt hw, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ e))]
      have hm1 := hmod _ hxe
      have hm2 := hmod _ hze
      have hdm1 : 2 ^ (e + 1) * u + p.1.val % 2 ^ (e + 1) = p.1.val :=
        Nat.div_add_mod p.1.val (2 ^ (e + 1))
      have hdm2 : 2 ^ (e + 1) * v + p.2.val % 2 ^ (e + 1) = p.2.val :=
        Nat.div_add_mod p.2.val (2 ^ (e + 1))
      have hle_pow : 2 ^ (e + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      have h2e1 : 2 ^ (e + 1) = 2 * 2 ^ e := pow_succ' 2 e
      rw [Nat.mul_add] at hmul
      rcases Nat.eq_zero_or_pos e with he0 | hepos
      · simp [he0]
      · have h2e2 : 2 ≤ 2 ^ e := Nat.one_lt_pow (by omega) (by decide)
        omega

/-! ### Part 1: Sharp lower bound (`consequences.tex:6`, `introduction.tex:302`) -/

/-- Whenever `2 ^ k ≤ y < 2 ^ (k + 1)` and `culam y x z = 1`, we have `2 ^ (k + 1) - 1 ≤ x + z`. -/
theorem add_ge_two_pow_sub_one_of_culam_eq_one {y k x z : ℕ}
    (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) (hc : culam y x z = 1) :
    2 ^ (k + 1) - 1 ≤ x + z := by
  induction y using Nat.strongRecOn generalizing k x z with
  | ind y ih =>
    by_cases hpow : y = 2 ^ k
    · subst hpow
      by_contra hlt
      push Not at hlt
      have hPk : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      obtain ⟨hp0, _, hp1, hp2, _⟩ := structure_of_power_two_even k
      by_cases hx : x < 2 ^ k
      · by_cases hz : z < 2 ^ k
        · have h0 := congrFun hp0 (⟨x, hx⟩, ⟨z, hz⟩)
          simp only [culamPart_zero, cavemanBlockSMul_apply, tileE₂_apply] at h0
          rw [h0] at hc; exact absurd hc (by decide)
        · have hz' : z - 2 ^ k < 2 ^ k := by omega
          have h2 := congrFun hp2 (⟨x, hx⟩, ⟨z - 2 ^ k, hz'⟩)
          simp only [culamPart_two, cavemanBlockAdd_apply, tileE₂_apply,
            show 2 ^ k + (z - 2 ^ k) = z by omega] at h2
          have hne0 : tileE₁ k (⟨x, hx⟩, ⟨z - 2 ^ k, hz'⟩) ≠ 0 :=
            tileE₁_ne_zero_of_add_lt (by dsimp only; omega)
          rw [h2] at hc
          generalize tileE₁ k (⟨x, hx⟩, ⟨z - 2 ^ k, hz'⟩) = t at hne0 hc
          fin_cases t
          · exact absurd rfl hne0
          · exact absurd hc (by decide)
          · exact absurd hc (by decide)
      · have hz : z < 2 ^ k := by omega
        have hx' : x - 2 ^ k < 2 ^ k := by omega
        have h1 := congrFun hp1 (⟨x - 2 ^ k, hx'⟩, ⟨z, hz⟩)
        simp only [culamPart_one, cavemanBlockAdd_apply, tileE₂_apply,
          show 2 ^ k + (x - 2 ^ k) = x by omega] at h1
        have hne0 : tileE₁ k (⟨x - 2 ^ k, hx'⟩, ⟨z, hz⟩) ≠ 0 :=
          tileE₁_ne_zero_of_add_lt (by dsimp only; omega)
        rw [h1] at hc
        generalize tileE₁ k (⟨x - 2 ^ k, hx'⟩, ⟨z, hz⟩) = t at hne0 hc
        fin_cases t
        · exact absurd rfl hne0
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
    · rcases Nat.even_or_odd y with hev | hodd
      · obtain ⟨d, y', hd, hdk, hy'_odd, rfl, hy'_lt, hy'sub_lo, hy'_hi⟩ :=
          factor_even_ne_two_pow hlo hhi hpow hev
        by_contra hlt
        push Not at hlt
        have h2d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
        have hpow_split : 2 ^ (k + 1) = 2 ^ d * 2 ^ (k - d + 1) := by
          rw [← pow_add, show d + (k - d + 1) = k + 1 by omega]
        have hx_dm := Nat.div_add_mod x (2 ^ d)
        have hz_dm := Nat.div_add_mod z (2 ^ d)
        have hdiv_le : x / 2 ^ d + z / 2 ^ d ≤ 2 ^ (k - d + 1) - 1 := by
          have h1 : 2 ^ d * (x / 2 ^ d + z / 2 ^ d) < 2 ^ d * 2 ^ (k - d + 1) := by
            rw [Nat.mul_add, ← hpow_split]; omega
          have h2 : x / 2 ^ d + z / 2 ^ d < 2 ^ (k - d + 1) := Nat.lt_of_mul_lt_mul_left h1
          omega
        have had := adding_to_right_even hd hy'_odd x z
        rw [had] at hc
        rcases eq_or_lt_of_le hdiv_le with heq | hdiv_lt
        · have hmul_eq : 2 ^ d * (2 ^ (k - d + 1) - 1) = 2 ^ (k + 1) - 2 ^ d := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow_split]
          have h2d_le : 2 ^ d ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have hrem_lt : x % 2 ^ d + z % 2 ^ d < 2 ^ d - 1 := by
            have : 2 ^ d * (x / 2 ^ d + z / 2 ^ d) = 2 ^ (k + 1) - 2 ^ d := by rw [heq, hmul_eq]
            rw [Nat.mul_add] at this; omega
          have hne0 : tileE₁ d (⟨x % 2 ^ d, Nat.mod_lt x h2d_pos⟩,
              ⟨z % 2 ^ d, Nat.mod_lt z h2d_pos⟩) ≠ 0 :=
            tileE₁_ne_zero_of_add_lt (by dsimp only; exact hrem_lt)
          have hodd_div : Odd (x / 2 ^ d + z / 2 ^ d) := by
            have h2k : 2 ^ (k - d + 1) = 2 * 2 ^ (k - d) := pow_succ' 2 (k - d)
            have h1k : 1 ≤ 2 ^ (k - d) := Nat.one_le_two_pow
            rw [heq, Nat.odd_iff]; omega
          rw [← culam_eq_sub_one_of_odd hy'_odd hodd_div, tileE₂_apply] at hc
          exact cavemanAdd_mul_self_ne_one hne0 hc
        · have hne1 : culam (y' - 1) (x / 2 ^ d) (z / 2 ^ d) ≠ 1 := fun h1 ↦ by
            have := ih (y' - 1) (by omega) hy'sub_lo (by omega) h1; omega
          have hne2 : culam y' (x / 2 ^ d) (z / 2 ^ d) ≠ 1 := fun h1 ↦ by
            have := ih y' hy'_lt (by omega) hy'_hi h1; omega
          exact cavemanAdd_mul_ne_one_of_ne_one hne1 hne2 hc
      · have hodd_xz : Odd (x + z) := odd_add_of_odd_of_culam_eq_one hodd hc
        rw [culam_eq_sub_one_of_odd hodd hodd_xz] at hc
        exact ih (y - 1) (by omega) (by omega) (by omega) hc

/-- Part 1 of `\label{cute-thm}` (`consequences.tex:6`): if `2 ^ k ≤ y < 2 ^ (k + 1)` and `y` is
not a Zumkeller number, then `(x, z) ∈ ulamPairSet y` implies `2 ^ (k + 1) - 1 ≤ x + z`. -/
theorem cute_thm_part1 {y k x z : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1))
    (hnz : ¬ IsZumkeller y) (hmem : (x, z) ∈ ulamPairSet y) :
    2 ^ (k + 1) - 1 ≤ x + z :=
  add_ge_two_pow_sub_one_of_culam_eq_one hlo hhi
    ((mem_ulamPairSet_iff_of_not_isZumkeller hnz).mp hmem).2

/-- Contrapositive form of Part 1 (`\label{not-too-small-improved}`, `introduction.tex:302`): if
`2 ^ k ≤ y < 2 ^ (k + 1)` and `(x, z) ∈ ulamPairSet y` with `x + z < 2 ^ (k + 1) - 1`, then `y`
is a Zumkeller number. -/
theorem isZumkeller_of_mem_ulamPairSet_lt {y k x z : ℕ} (hlo : 2 ^ k ≤ y)
    (hhi : y < 2 ^ (k + 1)) (hmem : (x, z) ∈ ulamPairSet y) (hlt : x + z < 2 ^ (k + 1) - 1) :
    IsZumkeller y := by
  by_contra hnz
  have := cute_thm_part1 hlo hhi hnz hmem
  omega

/-! ### Part 2: Sharp upper bound (`consequences.tex:7`) -/

/-- Strong upper diagonal vanishing: whenever `y < 2 ^ (k + 1)` and
`2 ^ (k + 2) - y - 2 < x % 2 ^ (k + 1) + z % 2 ^ (k + 1)`, we have `culam y x z = 0`. -/
theorem culam_eq_zero_of_lt_mod_add_mod {y k x z : ℕ} (hhi : y < 2 ^ (k + 1))
    (hgt : 2 ^ (k + 2) - y - 2 < x % 2 ^ (k + 1) + z % 2 ^ (k + 1)) :
    culam y x z = 0 := by
  rw [← culam_mod_two_pow hhi]
  have hempty : oneOneSplits (x % 2 ^ (k + 1)) y (z % 2 ^ (k + 1)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    obtain ⟨ha_le, hxa, hza⟩ := mem_oneOneSplits_iff.mp ha
    have hx_lt : x % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt x (Nat.two_pow_pos _)
    have hz_lt : z % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt z (Nat.two_pow_pos _)
    have h1 : x % 2 ^ (k + 1) + a < 2 ^ (k + 1) := by
      rw [Nat.add_eq_lor_iff.mpr hxa]
      exact Nat.or_lt_two_pow hx_lt (lt_of_le_of_lt ha_le hhi)
    have h2 : (y - a) + z % 2 ^ (k + 1) < 2 ^ (k + 1) := by
      rw [Nat.add_eq_lor_iff.mpr hza]
      exact Nat.or_lt_two_pow (lt_of_le_of_lt (Nat.sub_le y a) hhi) hz_lt
    have hP2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
    omega
  apply Fin.ext
  rw [culam_def]
  change min (culamCount y (x % 2 ^ (k + 1)) (z % 2 ^ (k + 1))) 2 = 0
  rw [culamCount_def, hempty, Finset.card_empty]
  rfl

/-- Upper diagonal bound for `culam`: whenever `2 ^ k ≤ y < 2 ^ (k + 1)` and `culam y x z = 1`,
the reductions modulo `2 ^ (k + 1)` satisfy
`x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ≤ 2 ^ (k + 2) - y - 2`. -/
theorem mod_add_mod_le_of_culam_eq_one {y k x z : ℕ} (_hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1))
    (hc : culam y x z = 1) :
    x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ≤ 2 ^ (k + 2) - y - 2 := by
  by_contra hgt
  push Not at hgt
  have h0 := culam_eq_zero_of_lt_mod_add_mod hhi hgt
  rw [h0] at hc
  exact absurd hc (by decide)

/-- Part 2 of `\label{cute-thm}` (`consequences.tex:7`,
`introduction.tex:305`): if `2 ^ k ≤ y < 2 ^ (k + 1)` and `(x, z) ∈ ulamPairSet y`, then
`2 ^ (k + 1) - 1 ≤ x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ≤ 2 ^ (k + 2) - y - 2`, except when `y` is
Zumkeller and `x + z ∈ {y, y + 1, y + 2}`. -/
theorem cute_thm_part2 {y k x z : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1))
    (hmem : (x, z) ∈ ulamPairSet y) :
    (¬ IsZumkeller y →
      2 ^ (k + 1) - 1 ≤ x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ∧
        x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ≤ 2 ^ (k + 2) - y - 2) ∧
    (IsZumkeller y →
      x + z = y ∨ x + z = y + 1 ∨ x + z = y + 2 ∨
        (2 ^ (k + 1) - 1 ≤ x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ∧
          x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ≤ 2 ^ (k + 2) - y - 2)) := by
  have hP2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
  have hP1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  constructor
  · intro hnz
    have hc : culam y x z = 1 := ((mem_ulamPairSet_iff_of_not_isZumkeller hnz).mp hmem).2
    have hcm : culam y (x % 2 ^ (k + 1)) (z % 2 ^ (k + 1)) = 1 := by
      rwa [culam_mod_two_pow hhi]
    exact ⟨add_ge_two_pow_sub_one_of_culam_eq_one hlo hhi hcm,
      mod_add_mod_le_of_culam_eq_one hlo hhi hc⟩
  · intro hz
    have hmod_eq : ∀ u v : ℕ, (u + v) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 →
        u % 2 ^ (k + 1) + v % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := fun u v h ↦ by
      have hu : u % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt u (Nat.two_pow_pos _)
      have hv : v % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt v (Nat.two_pow_pos _)
      rw [Nat.add_mod] at h
      have hdm := (Nat.div_add_mod (u % 2 ^ (k + 1) + v % 2 ^ (k + 1)) (2 ^ (k + 1))).symm
      rw [h] at hdm
      have hq : (u % 2 ^ (k + 1) + v % 2 ^ (k + 1)) / 2 ^ (k + 1) = 0 := by
        by_contra hq0
        have : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) *
            ((u % 2 ^ (k + 1) + v % 2 ^ (k + 1)) / 2 ^ (k + 1)) :=
          Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hq0)
        omega
      rw [hq, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm
    rcases isZumkeller_cases hz hlo hhi with rfl | ⟨hk, rfl⟩ | ⟨a, ha, hak, rfl⟩
    · rw [ulamPairSet_two_pow_sub_one] at hmem
      have hm := hmod_eq x z hmem.1
      exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · rw [ulamPairSet_two_pow_sub_two hk] at hmem
      have h2k : 2 ≤ 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
      rcases hmem with ⟨hm, _⟩ | ⟨hsum, _⟩ | ⟨hsum, _⟩
      · have hm' := hmod_eq x z hm
        exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · exact Or.inl hsum
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    · rw [ulamPairSet_two_pow_sub_two_pow_sub_one ha hak] at hmem
      have h2a_lt : 2 ^ a < 2 ^ k := Nat.pow_lt_pow_right (by decide) hak
      have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      rcases hmem with ⟨hsum, _⟩ | h1 | h2
      · exact Or.inl hsum
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-! ### Part 3: Filled lower diagonal (`consequences.tex:8`, `introduction.tex:306`) -/

/-- For positive modulus `P`, `(x + z) % P = P - 1` holds if and only if
`x % P + z % P = P - 1`. -/
theorem mod_add_mod_eq_sub_one_iff {P x z : ℕ} (hP : 0 < P) :
    (x + z) % P = P - 1 ↔ x % P + z % P = P - 1 := by
  have hx : x % P < P := Nat.mod_lt x hP
  have hz : z % P < P := Nat.mod_lt z hP
  rw [Nat.add_mod]
  constructor
  · intro h
    have hdm := (Nat.div_add_mod (x % P + z % P) P).symm
    rw [h] at hdm
    have hq : (x % P + z % P) / P = 0 := by
      by_contra hq0
      have : P * 1 ≤ P * ((x % P + z % P) / P) := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hq0)
      omega
    rw [hq, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm
  · intro h
    rw [h]; exact Nat.mod_eq_of_lt (by omega)

/-- Whenever `2 ^ k ≤ y < 2 ^ (k + 1)` and `x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 1) - 1`,
we have `culam y x z = 1`. -/
theorem culam_eq_one_of_mod_add_mod_eq_sub_one {y k x z : ℕ}
    (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1))
    (hsum : x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 1) - 1) :
    culam y x z = 1 := by
  induction y using Nat.strongRecOn generalizing k x z with
  | ind y ih =>
    by_cases hpow : y = 2 ^ k
    · subst hpow
      rw [← culam_mod_two_pow hhi]
      set x' := x % 2 ^ (k + 1)
      set z' := z % 2 ^ (k + 1)
      have hPk : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      obtain ⟨_, _, hp1, hp2, _⟩ := structure_of_power_two_even k
      by_cases hx : x' < 2 ^ k
      · have hz_ge : 2 ^ k ≤ z' := by omega
        have hz_lt : z' - 2 ^ k < 2 ^ k := by omega
        have h2 := congrFun hp2 (⟨x', hx⟩, ⟨z' - 2 ^ k, hz_lt⟩)
        simp only [culamPart_two, cavemanBlockAdd_apply, tileE₂_apply,
          show 2 ^ k + (z' - 2 ^ k) = z' by omega] at h2
        rw [h2, tileE₁_eq_zero_of_le (by dsimp only; omega)]; decide
      · have hz : z' < 2 ^ k := by omega
        have hx_lt : x' - 2 ^ k < 2 ^ k := by omega
        have h1 := congrFun hp1 (⟨x' - 2 ^ k, hx_lt⟩, ⟨z', hz⟩)
        simp only [culamPart_one, cavemanBlockAdd_apply, tileE₂_apply,
          show 2 ^ k + (x' - 2 ^ k) = x' by omega] at h1
        rw [h1, tileE₁_eq_zero_of_le (by dsimp only; omega)]; decide
    · rcases Nat.even_or_odd y with hev | hodd
      · obtain ⟨d, y', hd, hdk, hy'_odd, rfl, hy'_lt, hy'sub_lo, hy'_hi⟩ :=
          factor_even_ne_two_pow hlo hhi hpow hev
        rw [mod_two_pow_split (u := x) hdk, mod_two_pow_split (u := z) hdk] at hsum
        have h2d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
        have hx'' : x % 2 ^ d < 2 ^ d := Nat.mod_lt x h2d_pos
        have hz'' : z % 2 ^ d < 2 ^ d := Nat.mod_lt z h2d_pos
        have hpow_split : 2 ^ (k + 1) = 2 ^ d * 2 ^ (k - d + 1) := by
          rw [← pow_add, show d + (k - d + 1) = k + 1 by omega]
        have hmul_sub : 2 ^ d * (2 ^ (k - d + 1) - 1) = 2 ^ (k + 1) - 2 ^ d := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow_split]
        have h2d_le : 2 ^ d ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hrem_mod : (x % 2 ^ d + z % 2 ^ d) % 2 ^ d = 2 ^ d - 1 := by
          have harg := congrArg (· % 2 ^ d) hsum
          have hlin : 2 ^ d * (x / 2 ^ d % 2 ^ (k - d + 1)) + x % 2 ^ d +
              (2 ^ d * (z / 2 ^ d % 2 ^ (k - d + 1)) + z % 2 ^ d) =
              2 ^ d * (x / 2 ^ d % 2 ^ (k - d + 1) + z / 2 ^ d % 2 ^ (k - d + 1)) +
              (x % 2 ^ d + z % 2 ^ d) := by ring
          rw [hlin, Nat.mul_add_mod] at harg
          have hsub_eq : 2 ^ (k + 1) - 1 = 2 ^ d * (2 ^ (k - d + 1) - 1) + (2 ^ d - 1) := by omega
          rw [hsub_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ d - 1 < 2 ^ d)] at harg
          exact harg
        have hrem_eq : x % 2 ^ d + z % 2 ^ d = 2 ^ d - 1 := by
          have := (mod_add_mod_eq_sub_one_iff h2d_pos (x := x) (z := z)).mp
            (by rwa [Nat.add_mod])
          exact this
        have hdiv_eq : x / 2 ^ d % 2 ^ (k - d + 1) + z / 2 ^ d % 2 ^ (k - d + 1) =
            2 ^ (k - d + 1) - 1 := by
          apply Nat.eq_of_mul_eq_mul_left h2d_pos
          rw [Nat.mul_add, hmul_sub]; omega
        have hc1 : culam (y' - 1) (x / 2 ^ d) (z / 2 ^ d) = 1 :=
          ih (y' - 1) (by omega) hy'sub_lo (by omega) hdiv_eq
        have hc2 : culam y' (x / 2 ^ d) (z / 2 ^ d) = 1 :=
          ih y' hy'_lt (by omega) hy'_hi hdiv_eq
        rw [adding_to_right_even hd hy'_odd x z, hc1, hc2, tileE₂_apply,
          tileE₁_eq_zero_of_le (by dsimp only; omega)]
        decide
      · have hodd_xz : Odd (x + z) := by
          rw [odd_iff_odd_mod_two_pow (k := k), hsum, Nat.odd_iff]
          have hPk : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
          have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
        rw [culam_eq_sub_one_of_odd hodd hodd_xz]
        exact ih (y - 1) (by omega) (by omega) (by omega) hsum

/-- Part 3 of `\label{cute-thm}` (`consequences.tex:8`, `introduction.tex:306`): if
`2 ^ k ≤ y < 2 ^ (k + 1)` and `(x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1`, then
`(x, z) ∈ ulamPairSet y`, except when `y ∈ {2 ^ (k + 1) - 1, 2 ^ (k + 1) - 2}` and
`x + z = 2 ^ (k + 1) - 1`. -/
theorem cute_thm_part3 {y k x z : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1))
    (hmod : (x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1) :
    (y ≠ 2 ^ (k + 1) - 1 ∧ y ≠ 2 ^ (k + 1) - 2 → (x, z) ∈ ulamPairSet y) ∧
    ((y = 2 ^ (k + 1) - 1 ∨ y = 2 ^ (k + 1) - 2) →
      x + z ≠ 2 ^ (k + 1) - 1 → (x, z) ∈ ulamPairSet y) := by
  have hsum : x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 :=
    (mod_add_mod_eq_sub_one_iff (Nat.two_pow_pos (k + 1))).mp hmod
  constructor
  · rintro ⟨hy1, hy2⟩
    by_cases hz : IsZumkeller y
    · rcases isZumkeller_cases hz hlo hhi with rfl | ⟨_, rfl⟩ | ⟨a, ha, hak, rfl⟩
      · exact absurd rfl hy1
      · exact absurd rfl hy2
      · exact (ulamPairSet_two_pow_sub_two_pow_sub_one_modEq ha hak).mpr
          (Or.inr (Or.inl hmod))
    · rw [mem_ulamPairSet_iff_of_not_isZumkeller hz]
      have hodd : Odd (x + z) := by
        rw [odd_iff_odd_mod_two_pow (k := k), hsum, Nat.odd_iff]
        have hPk : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
        have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      exact ⟨hodd, culam_eq_one_of_mod_add_mod_eq_sub_one hlo hhi hsum⟩
  · rintro (rfl | rfl) hne
    · exact ulamPairSet_two_pow_sub_one.mpr ⟨hmod, hne⟩
    · have hk : 0 < k := by
        by_contra hk0
        obtain rfl : k = 0 := by omega
        simp at hlo
      exact (ulamPairSet_two_pow_sub_two hk).mpr (Or.inl ⟨hmod, hne⟩)

/-! ### Part 4: Filled upper diagonal, Case-1 disproof, and bundled theorems -/

/-- Upper diagonal evaluation of `culam`: for `2 ^ k ≤ y < 2 ^ (k + 1)`, `culam y x z = 1` on the
upper diagonal `x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 2) - y - 2` (and also on
`2 ^ (k + 2) - y - 3` when `y` is even). -/
theorem culam_eq_one_of_upper_diagonal {y k x z : ℕ}
    (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1))
    (hdiag : (Odd y ∧ x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 2) - y - 2) ∨
      (Even y ∧ (x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 2) - y - 2 ∨
        x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 2) - y - 3))) :
    culam y x z = 1 := by
  induction y using Nat.strongRecOn generalizing k x z with
  | ind y ih =>
    by_cases hpow : y = 2 ^ k
    · subst hpow
      rw [← culam_mod_two_pow hhi]
      set x' := x % 2 ^ (k + 1)
      set z' := z % 2 ^ (k + 1)
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rcases hdiag with ⟨_, hs⟩ | ⟨hev, _⟩
        · have hxs : x' + z' = 1 := by simpa using hs
          rw [pow_zero, culam_one_eq_if]
          rcases show (x' = 0 ∧ z' = 1) ∨ (x' = 1 ∧ z' = 0) by omega with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        · exact absurd hev (by decide)
      · have hev2k : Even (2 ^ k) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [pow_succ']; exact even_two_mul _
        have hs : x' + z' = 2 ^ (k + 2) - 2 ^ k - 2 ∨ x' + z' = 2 ^ (k + 2) - 2 ^ k - 3 := by
          rcases hdiag with ⟨hodd, _⟩ | ⟨_, hs⟩
          · exact absurd hodd (Nat.not_odd_iff_even.mpr hev2k)
          · exact hs
        have h2k : 2 ≤ 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
        have hP1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
        have hP2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_succ', pow_succ']; ring
        have hx'_lt : x' < 2 ^ (k + 1) := Nat.mod_lt x (Nat.two_pow_pos _)
        have hz'_lt : z' < 2 ^ (k + 1) := Nat.mod_lt z (Nat.two_pow_pos _)
        obtain ⟨_, _, hp1, hp2, hp3⟩ := structure_of_power_two_even k
        by_cases hx : x' < 2 ^ k
        · have hz_ge : 2 ^ k ≤ z' := by omega
          have hz_lt : z' - 2 ^ k < 2 ^ k := by omega
          have h2 := congrFun hp2 (⟨x', hx⟩, ⟨z' - 2 ^ k, hz_lt⟩)
          simp only [culamPart_two, cavemanBlockAdd_apply, tileE₂_apply,
            show 2 ^ k + (z' - 2 ^ k) = z' by omega] at h2
          rw [h2, tileE₁_eq_zero_of_le (by dsimp only; omega)]; decide
        · by_cases hz : z' < 2 ^ k
          · have hx_lt : x' - 2 ^ k < 2 ^ k := by omega
            have h1 := congrFun hp1 (⟨x' - 2 ^ k, hx_lt⟩, ⟨z', hz⟩)
            simp only [culamPart_one, cavemanBlockAdd_apply, tileE₂_apply,
              show 2 ^ k + (x' - 2 ^ k) = x' by omega] at h1
            rw [h1, tileE₁_eq_zero_of_le (by dsimp only; omega)]; decide
          · have hx_lt : x' - 2 ^ k < 2 ^ k := by omega
            have hz_lt : z' - 2 ^ k < 2 ^ k := by omega
            have h3 := congrFun hp3 (⟨x' - 2 ^ k, hx_lt⟩, ⟨z' - 2 ^ k, hz_lt⟩)
            simp only [culamPart_three, show 2 ^ k + (x' - 2 ^ k) = x' by omega,
              show 2 ^ k + (z' - 2 ^ k) = z' by omega] at h3
            rw [h3]
            exact tileE₁_eq_one_of_add_eq_two_pow_sub_two_or_sub_three hk (by dsimp only; omega)
    · rcases Nat.even_or_odd y with hev | hodd
      · obtain ⟨d, y', hd, hdk, hy'_odd, rfl, hy'_lt, hy'sub_lo, hy'_hi⟩ :=
          factor_even_ne_two_pow hlo hhi hpow hev
        have hs : x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 2) - 2 ^ d * y' - 2 ∨
            x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 2) - 2 ^ d * y' - 3 := by
          rcases hdiag with ⟨hodd', _⟩ | ⟨_, hs⟩
          · exact absurd hodd' (Nat.not_odd_iff_even.mpr hev)
          · exact hs
        rw [mod_two_pow_split (u := x) hdk, mod_two_pow_split (u := z) hdk] at hs
        have h2d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
        have h2d_ge2 : 2 ≤ 2 ^ d := Nat.one_lt_pow (by omega) (by decide)
        have hx'' : x % 2 ^ d < 2 ^ d := Nat.mod_lt x h2d_pos
        have hz'' : z % 2 ^ d < 2 ^ d := Nat.mod_lt z h2d_pos
        have hpow2 : 2 ^ (k + 2) = 2 ^ d * 2 ^ (k - d + 2) := by
          rw [← pow_add, show d + (k - d + 2) = k + 2 by omega]
        have hM_ge : 4 ≤ 2 ^ (k - d + 2) - y' := by
          have h1 : 2 ^ (k - d + 2) = 2 * 2 ^ (k - d + 1) := pow_succ' 2 (k - d + 1)
          have h2 : 4 ≤ 2 ^ (k - d + 1) := by
            have : 2 ≤ 2 ^ (k - d) := Nat.one_lt_pow (by omega) (by decide)
            rw [pow_succ']; omega
          omega
        set S := x / 2 ^ d % 2 ^ (k - d + 1) + z / 2 ^ d % 2 ^ (k - d + 1)
        set R := x % 2 ^ d + z % 2 ^ d
        set M := 2 ^ (k - d + 2) - y'
        have hlin : 2 ^ d * S + R = 2 ^ d * M - 2 ∨ 2 ^ d * S + R = 2 ^ d * M - 3 := by
          have h1 : 2 ^ d * (x / 2 ^ d % 2 ^ (k - d + 1)) + x % 2 ^ d +
              (2 ^ d * (z / 2 ^ d % 2 ^ (k - d + 1)) + z % 2 ^ d) = 2 ^ d * S + R := by
            dsimp [S, R]; ring
          have h2 : 2 ^ (k + 2) - 2 ^ d * y' = 2 ^ d * M := by
            dsimp [M]; rw [Nat.mul_sub_left_distrib, ← hpow2]
          rw [h1, h2] at hs
          exact hs
        have hSR_cases :
            (S = M - 2 ∧ 2 ^ d - 1 ≤ R) ∨
            (S = M - 1 ∧ (R = 2 ^ d - 2 ∨ R = 2 ^ d - 3)) := by
          have hltM : S < M := by
            by_contra hge
            have hle : 2 ^ d * M ≤ 2 ^ d * S := Nat.mul_le_mul_left _ (Nat.le_of_not_lt hge)
            have hM8 : 8 ≤ 2 ^ d * M := Nat.mul_le_mul h2d_ge2 hM_ge
            omega
          have hgeM2 : M - 2 ≤ S := by
            by_contra hlt2
            have hle3 : S ≤ M - 3 := by omega
            have hmul3 : 2 ^ d * S ≤ 2 ^ d * (M - 3) := Nat.mul_le_mul_left _ hle3
            have hsub3 : 2 ^ d * (M - 3) + 3 * 2 ^ d = 2 ^ d * M := by
              rw [show 3 * 2 ^ d = 2 ^ d * 3 by ring, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            omega
          rcases show S = M - 2 ∨ S = M - 1 by omega with hS2 | hS1
          · left
            have hsub2 : 2 ^ d * (M - 2) + 2 * 2 ^ d = 2 ^ d * M := by
              rw [show 2 * 2 ^ d = 2 ^ d * 2 by ring, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            rw [hS2] at hlin
            exact ⟨hS2, by omega⟩
          · right
            have hsub1 : 2 ^ d * (M - 1) + 2 ^ d = 2 ^ d * M := by
              rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
            rw [hS1] at hlin
            refine ⟨hS1, ?_⟩
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with rfl | hd2
            · have h2d2 : 2 ^ 1 = 2 := rfl; omega
            · have h2d4 : 4 ≤ 2 ^ d := by
                obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ d)
                have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                rw [pow_add]; omega
              omega
        rw [adding_to_right_even hd hy'_odd x z, tileE₂_apply]
        rcases hSR_cases with ⟨hS2, hRge⟩ | ⟨hS1, hReq⟩
        · have hc2 : culam y' (x / 2 ^ d) (z / 2 ^ d) = 1 :=
            ih y' hy'_lt (by omega) hy'_hi (Or.inl ⟨hy'_odd, hS2⟩)
          rw [hc2, tileE₁_eq_zero_of_le (by dsimp only; exact hRge)]; simp
        · have hc2 : culam y' (x / 2 ^ d) (z / 2 ^ d) = 0 :=
            culam_eq_zero_of_lt_mod_add_mod hy'_hi (by dsimp [S, M] at hS1; omega)
          have hy'sub_ev : Even (y' - 1) := Nat.Odd.sub_odd hy'_odd (by decide)
          have hc1 : culam (y' - 1) (x / 2 ^ d) (z / 2 ^ d) = 1 :=
            ih (y' - 1) (by omega) hy'sub_lo (by omega)
              (Or.inr ⟨hy'sub_ev, Or.inl (by dsimp [S, M] at hS1; omega)⟩)
          have he1 : tileE₁ d (⟨x % 2 ^ d, hx''⟩, ⟨z % 2 ^ d, hz''⟩) = 1 :=
            tileE₁_eq_one_of_add_eq_two_pow_sub_two_or_sub_three hd (by dsimp only; exact hReq)
          rw [hc1, hc2, he1]; decide
      · have hs : x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 2) - y - 2 := by
          rcases hdiag with ⟨_, hs⟩ | ⟨hev', _⟩
          · exact hs
          · exact absurd hodd (Nat.not_odd_iff_even.mpr hev')
        have hodd_xz : Odd (x + z) := by
          rw [odd_iff_odd_mod_two_pow (k := k), hs, Nat.odd_iff]
          have hP2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
          have hy_odd2 : y % 2 = 1 := Nat.odd_iff.mp hodd
          omega
        have hysub_ev : Even (y - 1) := Nat.Odd.sub_odd hodd (by decide)
        rw [culam_eq_sub_one_of_odd hodd hodd_xz]
        exact ih (y - 1) (by omega) (k := k) (by omega) (by omega)
          (Or.inr ⟨hysub_ev, Or.inr (by omega)⟩)

/-- Sharp repair of Part 4 of `\label{cute-thm}` (`consequences.tex:9`, `introduction.tex:306`):
for `2 ^ k ≤ y < 2 ^ (k + 1)`, if `x % 2 ^ (k + 1) + z % 2 ^ (k + 1)` is odd and equals either
`2 ^ (k + 2) - y - 2` or `2 ^ (k + 2) - y - 3`, then `(x, z) ∈ ulamPairSet y`, except when
`y ∈ {2 ^ (k + 1) - 1, 2 ^ (k + 1) - 2}` and `x + z = 2 ^ (k + 1) - 1`. -/
theorem cute_thm_part4 {y k x z : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1))
    (hodd : Odd (x % 2 ^ (k + 1) + z % 2 ^ (k + 1)))
    (hdiag : x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 2) - y - 2 ∨
      x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 2) - y - 3)
    (hsharp : (y ≠ 2 ^ (k + 1) - 1 ∧ y ≠ 2 ^ (k + 1) - 2) ∨ x + z ≠ 2 ^ (k + 1) - 1) :
    (x, z) ∈ ulamPairSet y := by
  have hP2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
  have hP1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  by_cases hz : IsZumkeller y
  · rcases isZumkeller_cases hz hlo hhi with rfl | ⟨hk, rfl⟩ | ⟨a, ha, hak, rfl⟩
    · have hsum : x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := by
        rw [Nat.odd_iff] at hodd; omega
      have hmod : (x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 :=
        (mod_add_mod_eq_sub_one_iff (Nat.two_pow_pos (k + 1))).mpr hsum
      have hne : x + z ≠ 2 ^ (k + 1) - 1 :=
        hsharp.elim (fun h ↦ absurd rfl h.1) id
      exact ulamPairSet_two_pow_sub_one.mpr ⟨hmod, hne⟩
    · have h2k : 2 ≤ 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
      have hsum : x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := by
        rw [Nat.odd_iff] at hodd; omega
      have hmod : (x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 :=
        (mod_add_mod_eq_sub_one_iff (Nat.two_pow_pos (k + 1))).mpr hsum
      have hne : x + z ≠ 2 ^ (k + 1) - 1 :=
        hsharp.elim (fun h ↦ absurd rfl h.2) id
      exact (ulamPairSet_two_pow_sub_two hk).mpr (Or.inl ⟨hmod, hne⟩)
    · have h2a_lt : 2 ^ a < 2 ^ k := Nat.pow_lt_pow_right (by decide) hak
      have h2a_ev : 2 ^ a % 2 = 0 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha; rw [pow_succ']; omega
      have h2a_ge2 : 2 ≤ 2 ^ a := Nat.one_lt_pow (by omega) (by decide)
      have hsum : x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 1) + 2 ^ a - 1 := by
        rw [Nat.odd_iff] at hodd; omega
      exact (ulamPairSet_two_pow_sub_two_pow_sub_one ha hak).mpr (Or.inr (Or.inr hsum))
  · rw [mem_ulamPairSet_iff_of_not_isZumkeller hz]
    refine ⟨(odd_iff_odd_mod_two_pow (k := k)).mpr hodd,
      culam_eq_one_of_upper_diagonal hlo hhi ?_⟩
    rcases Nat.even_or_odd y with hev | hy_odd
    · exact Or.inr ⟨hev, hdiag⟩
    · left
      refine ⟨hy_odd, ?_⟩
      rw [Nat.odd_iff] at hodd hy_odd; omega

/-- Counterexample disproof for the literal statement of Part 4 of `\label{cute-thm}`
(`consequences.tex:9`): at `(y, k, x, z) = (1, 0, 0, 1)`, `2 ^ 0 ≤ 1 < 2 ^ 1` and
`0 % 2 + 1 % 2 = 1 = 2 ^ 2 - 1 - 2` is odd, yet `(0, 1) ∉ ulamPairSet 1`. -/
theorem not_cute_thm_part4_literal :
    ¬ (∀ y k x z, 2 ^ k ≤ y → y < 2 ^ (k + 1) →
      Odd (x % 2 ^ (k + 1) + z % 2 ^ (k + 1)) →
      (x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 2) - y - 2 ∨
        x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 2) - y - 3) →
      (x, z) ∈ ulamPairSet y) := by
  intro hall
  have hmem := hall 1 0 0 1 (by decide) (by decide) ⟨0, rfl⟩ (Or.inl (by decide))
  rw [mem_ulamPairSet_iff, easy_cases_one] at hmem
  omega

/-- Second concrete boundary counterexample to the literal Part 4 statement (`consequences.tex:9`):
at `(y, k, x, z) = (2, 1, 1, 2)`, `1 % 4 + 2 % 4 = 3 = 2 ^ 3 - 2 - 3` is odd, yet
`(1, 2) ∉ ulamPairSet 2`. -/
theorem not_mem_ulamPairSet_two_one_two : (1, 2) ∉ ulamPairSet 2 := by
  have h := ulamPairSet_two_pow_sub_two (k := 1) (x := 1) (z := 2) Nat.one_pos
  simp only [show 2 ^ (1 + 1) = 4 from rfl] at h
  rw [h]
  rintro (⟨_, hne⟩ | ⟨h1, _⟩ | ⟨h2, _⟩) <;> omega

/-- Bundled Theorem `\label{cute-thm}` (`consequences.tex:3-10`) combining all four sharp parts
for `2 ^ k ≤ y < 2 ^ (k + 1)`. -/
theorem cute_thm {y k x z : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) :
    (¬ IsZumkeller y → (x, z) ∈ ulamPairSet y → 2 ^ (k + 1) - 1 ≤ x + z) ∧
    ((x, z) ∈ ulamPairSet y →
      (¬ IsZumkeller y →
        2 ^ (k + 1) - 1 ≤ x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ∧
          x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ≤ 2 ^ (k + 2) - y - 2) ∧
      (IsZumkeller y →
        x + z = y ∨ x + z = y + 1 ∨ x + z = y + 2 ∨
          (2 ^ (k + 1) - 1 ≤ x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ∧
            x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ≤ 2 ^ (k + 2) - y - 2))) ∧
    ((x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 →
      (y ≠ 2 ^ (k + 1) - 1 ∧ y ≠ 2 ^ (k + 1) - 2 → (x, z) ∈ ulamPairSet y) ∧
      ((y = 2 ^ (k + 1) - 1 ∨ y = 2 ^ (k + 1) - 2) →
        x + z ≠ 2 ^ (k + 1) - 1 → (x, z) ∈ ulamPairSet y)) ∧
    (Odd (x % 2 ^ (k + 1) + z % 2 ^ (k + 1)) →
      (x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 2) - y - 2 ∨
        x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 2) - y - 3) →
      ((y ≠ 2 ^ (k + 1) - 1 ∧ y ≠ 2 ^ (k + 1) - 2) ∨ x + z ≠ 2 ^ (k + 1) - 1) →
      (x, z) ∈ ulamPairSet y) :=
  ⟨fun hnz hm ↦ cute_thm_part1 hlo hhi hnz hm,
    fun hm ↦ cute_thm_part2 hlo hhi hm,
    fun hmod ↦ cute_thm_part3 hlo hhi hmod,
    fun hodd hdiag hsharp ↦ cute_thm_part4 hlo hhi hodd hdiag hsharp⟩

/-- Proposition `\label{consequential-properties}` (`introduction.tex:299-307`), using the closed
floor formula `2 * ((2 ^ (k + 2) - y - 3) / 2) + 1` for the upper odd diagonal. -/
theorem consequential_properties {y k x z : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) :
    ((x, z) ∈ ulamPairSet y → x + z < 2 ^ (k + 1) - 1 → IsZumkeller y) ∧
    ((x, z) ∈ ulamPairSet y →
      (¬ IsZumkeller y →
        2 ^ (k + 1) - 1 ≤ x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ∧
          x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ≤ 2 ^ (k + 2) - y - 2) ∧
      (IsZumkeller y →
        x + z = y ∨ x + z = y + 1 ∨ x + z = y + 2 ∨
          (2 ^ (k + 1) - 1 ≤ x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ∧
            x % 2 ^ (k + 1) + z % 2 ^ (k + 1) ≤ 2 ^ (k + 2) - y - 2))) ∧
    (((x + z) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 ∨
        x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 * ((2 ^ (k + 2) - y - 3) / 2) + 1) →
      ((y ≠ 2 ^ (k + 1) - 1 ∧ y ≠ 2 ^ (k + 1) - 2) ∨ x + z ≠ 2 ^ (k + 1) - 1) →
      (x, z) ∈ ulamPairSet y) := by
  refine ⟨fun hm hlt ↦ isZumkeller_of_mem_ulamPairSet_lt hlo hhi hm hlt,
    fun hm ↦ cute_thm_part2 hlo hhi hm, ?_⟩
  rintro (hmod | hfl) hsharp
  · rcases hsharp with hne | hsum
    · exact (cute_thm_part3 hlo hhi hmod).1 hne
    · by_cases hy : y = 2 ^ (k + 1) - 1 ∨ y = 2 ^ (k + 1) - 2
      · exact (cute_thm_part3 hlo hhi hmod).2 hy hsum
      · push Not at hy; exact (cute_thm_part3 hlo hhi hmod).1 hy
  · have hodd : Odd (x % 2 ^ (k + 1) + z % 2 ^ (k + 1)) := ⟨(2 ^ (k + 2) - y - 3) / 2, hfl⟩
    have hdiag : x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 2) - y - 2 ∨
        x % 2 ^ (k + 1) + z % 2 ^ (k + 1) = 2 ^ (k + 2) - y - 3 := by
      have hP2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
      have hP1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    exact cute_thm_part4 hlo hhi hodd hdiag hsharp

/-! ### Minimal biperiod remark (`parity.tex:300-302`) -/

/-- Border characterization along `z = 0` (`parity.tex:300-302`): for `2 ^ k ≤ y < 2 ^ (k + 1)`
and non-Zumkeller `y`, `(x, 0) ∈ ulamPairSet y` iff `x % 2 ^ (k + 1) = 2 ^ (k + 1) - 1`. -/
theorem mem_ulamPairSet_zero_right_iff {y k x : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1))
    (hnz : ¬ IsZumkeller y) :
    (x, 0) ∈ ulamPairSet y ↔ x % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := by
  constructor
  · intro hmem
    have hlo' := ((cute_thm_part2 hlo hhi hmem).1 hnz).1
    have hlt := Nat.mod_lt x (Nat.two_pow_pos (k + 1))
    rw [Nat.zero_mod, Nat.add_zero] at hlo'
    omega
  · intro hmod
    have hy1 : y ≠ 2 ^ (k + 1) - 1 := by
      rintro rfl
      exact hnz ((isZumkeller_iff_cases hlo hhi).mpr (Or.inl rfl))
    have hy2 : y ≠ 2 ^ (k + 1) - 2 := by
      rintro rfl
      have hk : 0 < k := by
        by_contra hk0
        obtain rfl : k = 0 := by omega
        norm_num at hlo
      exact hnz ((isZumkeller_iff_cases hlo hhi).mpr (Or.inr (Or.inl ⟨hk, rfl⟩)))
    exact (cute_thm_part3 hlo hhi (by simpa using hmod)).1 ⟨hy1, hy2⟩

/-- Border characterization along `x = 0` (`parity.tex:300-302`): for `2 ^ k ≤ y < 2 ^ (k + 1)`
and non-Zumkeller `y`, `(0, z) ∈ ulamPairSet y` iff `z % 2 ^ (k + 1) = 2 ^ (k + 1) - 1`. -/
theorem mem_ulamPairSet_zero_left_iff {y k z : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1))
    (hnz : ¬ IsZumkeller y) :
    (0, z) ∈ ulamPairSet y ↔ z % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := by
  rw [mem_ulamPairSet_comm]
  exact mem_ulamPairSet_zero_right_iff hlo hhi hnz

/-- Divisibility of any biperiod by `2 ^ (k + 1)` (`parity.tex:300-302`): if
`2 ^ k ≤ y < 2 ^ (k + 1)` is not Zumkeller and `ulamPairSet y` is `(P, Q)`-biperiodic, then
`2 ^ (k + 1) ∣ P` and `2 ^ (k + 1) ∣ Q`. -/
theorem two_pow_succ_dvd_of_isBiperiodic_ulamPairSet {y k P Q : ℕ}
    (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) (hnz : ¬ IsZumkeller y)
    (hbi : IsBiperiodic P Q (ulamPairSet y)) :
    2 ^ (k + 1) ∣ P ∧ 2 ^ (k + 1) ∣ Q := by
  have hM : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
  have hmod_self : (2 ^ (k + 1) - 1) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hdvd : ∀ R : ℕ, (2 ^ (k + 1) - 1 + R) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 →
      2 ^ (k + 1) ∣ R := fun R hR ↦ by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hRlt := Nat.mod_lt R hM
    rw [Nat.add_mod, hmod_self] at hR
    by_cases h0 : R % 2 ^ (k + 1) = 0
    · exact h0
    · have hge : 2 ^ (k + 1) ≤ 2 ^ (k + 1) - 1 + R % 2 ^ (k + 1) := by omega
      have hsub : (2 ^ (k + 1) - 1 + R % 2 ^ (k + 1)) % 2 ^ (k + 1) = R % 2 ^ (k + 1) - 1 := by
        rw [show 2 ^ (k + 1) - 1 + R % 2 ^ (k + 1) = 2 ^ (k + 1) + (R % 2 ^ (k + 1) - 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hR; omega
  constructor
  · have hm : (2 ^ (k + 1) - 1, 0) ∈ ulamPairSet y :=
      (mem_ulamPairSet_zero_right_iff hlo hhi hnz).mpr hmod_self
    have hmP : (2 ^ (k + 1) - 1 + P, 0) ∈ ulamPairSet y :=
      (hbi.2.2 (2 ^ (k + 1) - 1) 0).1.mpr hm
    exact hdvd P ((mem_ulamPairSet_zero_right_iff hlo hhi hnz).mp hmP)
  · have hm : (0, 2 ^ (k + 1) - 1) ∈ ulamPairSet y :=
      (mem_ulamPairSet_zero_left_iff hlo hhi hnz).mpr hmod_self
    have hmQ : (0, 2 ^ (k + 1) - 1 + Q) ∈ ulamPairSet y :=
      (hbi.2.2 0 (2 ^ (k + 1) - 1)).2.mpr hm
    exact hdvd Q ((mem_ulamPairSet_zero_left_iff hlo hhi hnz).mp hmQ)

/-- Minimality of the biperiod `2 ^ (k + 1) × 2 ^ (k + 1)` (`parity.tex:300-302`): if
`2 ^ k ≤ y < 2 ^ (k + 1)` is not Zumkeller and `ulamPairSet y` is `(P, Q)`-biperiodic, then
`2 ^ (k + 1) ≤ P` and `2 ^ (k + 1) ≤ Q`. -/
theorem two_pow_succ_le_of_isBiperiodic_ulamPairSet {y k P Q : ℕ}
    (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) (hnz : ¬ IsZumkeller y)
    (hbi : IsBiperiodic P Q (ulamPairSet y)) :
    2 ^ (k + 1) ≤ P ∧ 2 ^ (k + 1) ≤ Q := by
  obtain ⟨hP, hQ⟩ := two_pow_succ_dvd_of_isBiperiodic_ulamPairSet hlo hhi hnz hbi
  exact ⟨Nat.le_of_dvd hbi.1 hP, Nat.le_of_dvd hbi.2.1 hQ⟩

/-! ### Concrete witness for Figure `\label{fig:117}` (`\ulam[117]`) -/

/-- Witness for Figure `\label{fig:117}` (`introduction.tex:293`): `117` is not Zumkeller, every
`(x, z) ∈ ulamPairSet 117` satisfies `127 ≤ x % 128 + z % 128 ≤ 137`, and both bounding diagonals
are realized by `(64, 63)` and `(64, 73)`. -/
theorem ulamPairSet_117_witness :
    ¬ IsZumkeller 117 ∧
      (∀ x z, (x, z) ∈ ulamPairSet 117 → 127 ≤ x % 128 + z % 128 ∧ x % 128 + z % 128 ≤ 137) ∧
      (64, 63) ∈ ulamPairSet 117 ∧ (64, 73) ∈ ulamPairSet 117 := by
  have hnz : ¬ IsZumkeller 117 := by rw [isZumkeller_iff]; decide
  have hlo : 2 ^ 6 ≤ 117 := by decide
  have hhi : 117 < 2 ^ (6 + 1) := by decide
  refine ⟨hnz, fun x z hm ↦ ?_, ?_, ?_⟩
  · have h := (cute_thm_part2 hlo hhi hm).1 hnz
    simpa using h
  · exact (cute_thm_part3 hlo hhi (by decide)).1 ⟨by decide, by decide⟩
  · exact cute_thm_part4 hlo hhi ⟨68, by decide⟩ (Or.inl (by decide))
      (Or.inl ⟨by decide, by decide⟩)

end Papers.arxiv_2211_14229
