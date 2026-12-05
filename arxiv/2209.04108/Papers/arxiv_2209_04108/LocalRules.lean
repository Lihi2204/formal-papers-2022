module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michael De Vlieger, Thomas Scheuerle, Rémy Sigrist, N. J. A. Sloane, and Walter Trump,
"The Binary Two-Up Sequence", arXiv:2209.04108 (v1), https://arxiv.org/abs/2209.04108.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04108.BasePrefix

/-!
# Symbolic Local-Algorithm Transition Rules (`V / W → V W` and `X U → V W X U`)

This module formalizes the local algorithm from Section 4.1 (`\label{SecLocal}`) and the
Appendix (`\label{TableXUgives}`) of De Vlieger, Scheuerle, Sigrist, Sloane, and Trump,
*The Binary Two-Up Sequence* (`arXiv:2209.04108v1`).

## Main declarations

* `BinaryTwoUp.LocalBoundaryAt`: end-of-atom boundary state invariant at even index `m`, recording
  the two ordered free `1`-bit exponents `{t, u}` (`t < u`), atom termination `IsAtomEnd m`, and
  the next unused power-of-`2` exponent `nextExp m = z` (`u < z`).
* `BinaryTwoUp.IsVWInputBlockAt`: symbolic exponent-pattern invariant characterizing a `6`-term
  `V` or `W` atom block `[b, c], [d], [d + 1], [d + 2], [e, f], [d + 3]`.
* `BinaryTwoUp.IsXUInputBlockAt`: symbolic exponent-pattern invariant characterizing a `12`-term
  `X U` pair of atoms satisfying the ancestor property `HasAncestorPropertyAt (n + 6)`.
* `BinaryTwoUp.local_six_to_VW`: symbolic transition showing that any `V` or `W` block at
  `n, ..., n + 5` produces the `12`-term word `V W` at `2 * n - 1, ..., 2 * n + 10`, preserves
  the local boundary invariant, and outputs valid `V` and `W` input blocks (Table 11
  `\label{MyFig4b}`).
* `BinaryTwoUp.local_XU_to_VWXU`: symbolic transition showing that any `X U` block at
  `n, ..., n + 11` with the ancestor property produces the `24`-term word `V W X U` at
  `2 * n - 1, ..., 2 * n + 22`, preserves the local boundary invariant, propagates the ancestor
  property to `2 * n + 17`, and outputs valid `V`, `W`, and `X U` input blocks (Table 13 and
  Appendix `\label{TableXUgives}`).

## Source correspondence

* Section 4.1 (`\label{SecLocal}`, `\label{MyFig4b}`, `\label{Table13}`) —
  `BinaryTwoUp.LocalBoundaryAt`, `BinaryTwoUp.IsVWInputBlockAt`, `BinaryTwoUp.local_six_to_VW`
* Section 4.2 & Appendix (`\label{SecBase}`, `\label{TableXUgives}`) —
  `BinaryTwoUp.IsXUInputBlockAt`, `BinaryTwoUp.local_XU_to_VWXU`
-/

public section

namespace Papers.arxiv_2209_04108.BinaryTwoUp

/-! ### Reusable single-step transition helpers -/

private theorem mem_image_Iic_of_le {m k : ℕ} (hk : k ≤ m) :
    binaryTwoUp k ∈ (Finset.Iic m).image binaryTwoUp :=
  Finset.mem_image.mpr ⟨k, Finset.mem_Iic.mpr hk, rfl⟩

private theorem mem_image_Iic_mono {m₁ m₂ v : ℕ} (hm : m₁ ≤ m₂)
    (hv : v ∈ (Finset.Iic m₁).image binaryTwoUp) :
    v ∈ (Finset.Iic m₂).image binaryTwoUp := by
  rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
  exact mem_image_Iic_of_le ((Finset.mem_Iic.mp hk).trans hm)

private theorem not_mem_Iic_extend_of_step {m₁ m₂ v : ℕ}
    (hnot : v ∉ (Finset.Iic m₁).image binaryTwoUp)
    (hmid : ∀ j, m₁ < j → j ≤ m₂ → binaryTwoUp j ≠ v) :
    v ∉ (Finset.Iic m₂).image binaryTwoUp := by
  rw [Finset.mem_image]
  rintro ⟨j, hj, hEq⟩
  have hj_le := Finset.mem_Iic.mp hj
  by_cases hj1 : j ≤ m₁
  · exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_Iic.mpr hj1, hEq⟩)
  · exact hmid j (by omega) hj_le hEq

private theorem not_isAtomEnd_of_odd {m : ℕ} (hodd : m % 2 = 1) : ¬ IsAtomEnd m := by
  rw [isAtomEnd_iff, Nat.even_iff]; omega

private theorem step_odd_free_pair {t a b : ℕ}
    (hfree : freeBitsAfter (2 * t) = {a, b}) (hab : a ≠ b)
    (hnew : 2 ^ a + 2 ^ b ∉ (Finset.Iic (2 * t)).image binaryTwoUp) :
    binaryTwoUp (2 * t + 1) = twoPowPair a b ∧
      freeBitsAfter (2 * t + 1) = ∅ ∧
      nextExp (2 * t + 1) = nextExp (2 * t) := by
  have hcard : (freeBitsAfter (2 * t)).card = 2 := by rw [hfree, Finset.card_pair hab]
  have hsum : (∑ i ∈ freeBitsAfter (2 * t), 2 ^ i) = twoPowPair a b := by
    rw [hfree, Finset.sum_pair hab, twoPowPair_def]
  have hns : IsNewFreeSum (2 * t) (freeBitsAfter (2 * t)) :=
    isNewFreeSum_iff.mpr ⟨by rw [hfree]; simp, Finset.Subset.rfl, by rwa [hsum, twoPowPair_def]⟩
  have hval : binaryTwoUp (2 * t + 1) = twoPowPair a b := by
    rw [binaryTwoUp_succ_eq_of_card_freeBitsAfter_eq_two hcard hns, hsum]
  have hbits : Finset.equivBitIndices (binaryTwoUp (2 * t + 1)) = {a, b} := by
    rw [hval, equivBitIndices_twoPowPair hab]
  have hfree' : freeBitsAfter (2 * t + 1) = ∅ := by
    rw [freeBitsAfter_two_mul_add_one_of_subset (by rw [hbits, hfree]), hfree, hbits,
      Finset.sdiff_self]
  have hpop : 2 ≤ (binaryTwoUp (2 * t + 1)).popcount := by
    rw [hval, popcount_twoPowPair hab]
  exact ⟨hval, hfree', nextExp_succ_of_two_le_popcount hpop⟩

private theorem nextExp_two_mul_of_two_pow {t e : ℕ} (ht : 1 ≤ t)
    (hval : binaryTwoUp (2 * t) = 2 ^ e) :
    nextExp (2 * t) = nextExp (2 * t - 1) + 1 := by
  have hsucc : 2 * t - 1 + 1 = 2 * t := by omega
  have hpop : (binaryTwoUp (2 * t - 1 + 1)).popcount = 1 := by
    rw [hsucc, hval, Nat.popcount_two_pow]
  have h := nextExp_succ_of_popcount_eq_one hpop
  rwa [hsucc] at h

private theorem step_even_free_empty_pow {t d : ℕ} (ht : 1 ≤ t)
    (hfree : freeBitsAfter (2 * t - 1) = ∅) (hbt : binaryTwoUp t = 2 ^ d) :
    binaryTwoUp (2 * t) = 2 ^ nextExp (2 * t - 1) ∧
      freeBitsAfter (2 * t) = {d} ∧
      nextExp (2 * t) = nextExp (2 * t - 1) + 1 ∧
      ¬ IsAtomEnd (2 * t) := by
  have hsucc : 2 * t - 1 + 1 = 2 * t := by omega
  have hval : binaryTwoUp (2 * t) = 2 ^ nextExp (2 * t - 1) := by
    rw [← hsucc]
    exact binaryTwoUp_succ_eq_two_pow_of_card_freeBitsAfter_le_one (by rw [hfree]; simp)
  have hbits : Finset.equivBitIndices (binaryTwoUp t) = {d} := by
    rw [hbt]; ext; simp
  have hfree' : freeBitsAfter (2 * t) = {d} := by
    rw [freeBitsAfter_two_mul_of_two_pow ht hval, hfree, hbits, Finset.empty_union]
  have hnot_end : ¬ IsAtomEnd (2 * t) := by
    rw [isAtomEnd_iff, hfree', Finset.card_singleton]; omega
  exact ⟨hval, hfree', nextExp_two_mul_of_two_pow ht hval, hnot_end⟩

private theorem step_even_free_empty_pair {t b c : ℕ} (ht : 1 ≤ t)
    (hfree : freeBitsAfter (2 * t - 1) = ∅) (hbt : binaryTwoUp t = twoPowPair b c) (hbc : b ≠ c) :
    binaryTwoUp (2 * t) = 2 ^ nextExp (2 * t - 1) ∧
      freeBitsAfter (2 * t) = {b, c} ∧
      nextExp (2 * t) = nextExp (2 * t - 1) + 1 ∧
      ¬ IsAtomEnd (2 * t) := by
  have hsucc : 2 * t - 1 + 1 = 2 * t := by omega
  have hval : binaryTwoUp (2 * t) = 2 ^ nextExp (2 * t - 1) := by
    rw [← hsucc]
    exact binaryTwoUp_succ_eq_two_pow_of_card_freeBitsAfter_le_one (by rw [hfree]; simp)
  have hbits : Finset.equivBitIndices (binaryTwoUp t) = {b, c} := by
    rw [hbt, equivBitIndices_twoPowPair hbc]
  have hfree' : freeBitsAfter (2 * t) = {b, c} := by
    rw [freeBitsAfter_two_mul_of_two_pow ht hval, hfree, hbits, Finset.empty_union]
  have hnot_end : ¬ IsAtomEnd (2 * t) := by
    rw [isAtomEnd_iff, hfree', Finset.sum_pair hbc]
    rintro ⟨_, _, _, hnot⟩
    have hmem : 2 ^ b + 2 ^ c ∈ (Finset.Iic (2 * t)).image binaryTwoUp := by
      rw [← twoPowPair_def, ← hbt]; exact mem_image_Iic_of_le (by omega)
    exact hnot hmem
  exact ⟨hval, hfree', nextExp_two_mul_of_two_pow ht hval, hnot_end⟩

private theorem not_isNewFreeSum_of_free_pair_old {m b c : ℕ}
    (hfree : freeBitsAfter m = {b, c})
    (hold : 2 ^ b + 2 ^ c ∈ (Finset.Iic m).image binaryTwoUp) :
    ∀ S, ¬ IsNewFreeSum m S := by
  intro S hS
  have h2 : 2 ≤ S.card := two_le_card_of_isNewFreeSum hS
  have hsub : S ⊆ {b, c} := hfree ▸ (isNewFreeSum_iff.mp hS).2.1
  have hcard_le : ({b, c} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  obtain rfl : S = {b, c} := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hbc : b ≠ c := by
    intro hEq; subst hEq; simp at h2
  rw [isNewFreeSum_iff, Finset.sum_pair hbc] at hS
  exact hS.2.2 hold

private theorem step_odd_free_pair_old {t b c : ℕ}
    (hfree : freeBitsAfter (2 * t) = {b, c})
    (hold : 2 ^ b + 2 ^ c ∈ (Finset.Iic (2 * t)).image binaryTwoUp) :
    binaryTwoUp (2 * t + 1) = 2 ^ nextExp (2 * t) ∧
      freeBitsAfter (2 * t + 1) = {b, c} ∧
      nextExp (2 * t + 1) = nextExp (2 * t) + 1 := by
  have hval := binaryTwoUp_succ_eq_two_pow_of_forall_not_isNewFreeSum
    (not_isNewFreeSum_of_free_pair_old hfree hold)
  have hfree' := (freeBitsAfter_two_mul_add_one_of_two_pow hval).trans hfree
  have hpop : (binaryTwoUp (2 * t + 1)).popcount = 1 := by rw [hval, Nat.popcount_two_pow]
  exact ⟨hval, hfree', nextExp_succ_of_popcount_eq_one hpop⟩

private theorem step_even_free_pair_old_pow {t b c d : ℕ} (ht : 1 ≤ t)
    (hfree : freeBitsAfter (2 * t - 1) = {b, c})
    (hold : 2 ^ b + 2 ^ c ∈ (Finset.Iic (2 * t - 1)).image binaryTwoUp)
    (hbt : binaryTwoUp t = 2 ^ d) (hbc : b ≠ c) (hdb : d ≠ b) (hdc : d ≠ c) :
    binaryTwoUp (2 * t) = 2 ^ nextExp (2 * t - 1) ∧
      freeBitsAfter (2 * t) = {b, c, d} ∧
      nextExp (2 * t) = nextExp (2 * t - 1) + 1 ∧
      ¬ IsAtomEnd (2 * t) := by
  have hsucc : 2 * t - 1 + 1 = 2 * t := by omega
  have hval : binaryTwoUp (2 * t) = 2 ^ nextExp (2 * t - 1) := by
    rw [← hsucc]
    exact binaryTwoUp_succ_eq_two_pow_of_forall_not_isNewFreeSum
      (not_isNewFreeSum_of_free_pair_old hfree hold)
  have hbits : Finset.equivBitIndices (binaryTwoUp t) = {d} := by rw [hbt]; ext; simp
  have hfree' : freeBitsAfter (2 * t) = {b, c, d} := by
    rw [freeBitsAfter_two_mul_of_two_pow ht hval, hfree, hbits]
    ext x; simp
  have hcard3 : ({b, c, d} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hbc, hdb.symm]),
      Finset.card_insert_of_notMem (by simp [hdc.symm]), Finset.card_singleton]
  have hnot_end : ¬ IsAtomEnd (2 * t) := by
    rw [isAtomEnd_iff, hfree', hcard3]; omega
  exact ⟨hval, hfree', nextExp_two_mul_of_two_pow ht hval, hnot_end⟩

private theorem sum_pair_le_of_subset_triple {m b c d : ℕ} {T : Finset ℕ}
    (hsub : T ⊆ {b, c, d}) (h2 : 2 ≤ T.card) (hbc : b < c) (hdb : d ≠ b) (hdc : d ≠ c)
    (hold : 2 ^ b + 2 ^ c ∈ (Finset.Iic m).image binaryTwoUp)
    (hnot_img : (∑ i ∈ T, 2 ^ i) ∉ (Finset.Iic m).image binaryTwoUp) :
    2 ^ b + 2 ^ d ≤ ∑ i ∈ T, 2 ^ i := by
  have hcard3 : ({b, c, d} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hbc.ne, hdb.symm]),
      Finset.card_insert_of_notMem (by simp [hdc.symm]), Finset.card_singleton]
  have hle3 : T.card ≤ 3 := hcard3 ▸ Finset.card_le_card hsub
  rcases eq_or_lt_of_le hle3 with h3 | hlt3
  · obtain rfl : T = {b, c, d} := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [Finset.sum_insert (by simp [hbc.ne, hdb.symm]),
      Finset.sum_insert (by simp [hdc.symm]), Finset.sum_singleton]
    linarith [Nat.two_pow_pos c]
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (by omega : T.card = 2)
    rw [Finset.sum_pair hxy] at hnot_img ⊢
    have hx : x = b ∨ x = c ∨ x = d := by simpa using hsub (by simp)
    have hy : y = b ∨ y = c ∨ y = d := by simpa using hsub (by simp)
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> subst x y
    · exact absurd rfl hxy
    · exact absurd hold hnot_img
    · exact le_rfl
    · exact absurd hold (by rwa [add_comm] at hnot_img)
    · exact absurd rfl hxy
    · exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hbc.le) _
    · exact add_comm (2 ^ b) (2 ^ d) ▸ le_rfl
    · calc
        2 ^ b + 2 ^ d = 2 ^ d + 2 ^ b := add_comm _ _
        _ ≤ 2 ^ d + 2 ^ c := Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) hbc.le) _
    · exact absurd rfl hxy

private theorem step_odd_free_triple_new_two {t b c d : ℕ}
    (hfree : freeBitsAfter (2 * t) = {b, c, d}) (hbc : b < c) (hdb : d ≠ b) (hdc : d ≠ c)
    (hold : 2 ^ b + 2 ^ c ∈ (Finset.Iic (2 * t)).image binaryTwoUp)
    (hnew : 2 ^ b + 2 ^ d ∉ (Finset.Iic (2 * t)).image binaryTwoUp) :
    binaryTwoUp (2 * t + 1) = twoPowPair b d ∧
      freeBitsAfter (2 * t + 1) = {c} ∧
      nextExp (2 * t + 1) = nextExp (2 * t) := by
  have hS : IsNewFreeSum (2 * t) {b, d} := by
    rw [isNewFreeSum_iff, hfree, Finset.sum_pair hdb.symm]
    refine ⟨by simp, fun x hx ↦ ?_, hnew⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hval : binaryTwoUp (2 * t + 1) = twoPowPair b d := by
    rw [binaryTwoUp_succ_eq_of_isNewFreeSum hS fun T hT ↦ ?_, Finset.sum_pair hdb.symm,
      twoPowPair_def]
    rw [Finset.sum_pair hdb.symm]
    obtain ⟨_, hsubT, hnotT⟩ := isNewFreeSum_iff.mp hT
    exact sum_pair_le_of_subset_triple (hfree ▸ hsubT) (two_le_card_of_isNewFreeSum hT)
      hbc hdb hdc hold hnotT
  have hbits : Finset.equivBitIndices (binaryTwoUp (2 * t + 1)) = {b, d} := by
    rw [hval, equivBitIndices_twoPowPair hdb.symm]
  have hfree' : freeBitsAfter (2 * t + 1) = {c} := by
    rw [freeBitsAfter_two_mul_add_one_of_subset (by
      rw [hbits, hfree]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp), hfree, hbits]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    have hbc' : b ≠ c := hbc.ne
    grind
  have hpop : 2 ≤ (binaryTwoUp (2 * t + 1)).popcount := by
    rw [hval, popcount_twoPowPair hdb.symm]
  exact ⟨hval, hfree', nextExp_succ_of_two_le_popcount hpop⟩

private theorem step_odd_free_triple_new_one {t u v w : ℕ}
    (hfree : freeBitsAfter (2 * t) = {u, v, w}) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hold_vw : 2 ^ v + 2 ^ w ∈ (Finset.Iic (2 * t)).image binaryTwoUp)
    (hold_uv : 2 ^ u + 2 ^ v ∈ (Finset.Iic (2 * t)).image binaryTwoUp)
    (hnew_uw : 2 ^ u + 2 ^ w ∉ (Finset.Iic (2 * t)).image binaryTwoUp) :
    binaryTwoUp (2 * t + 1) = twoPowPair u w ∧
      freeBitsAfter (2 * t + 1) = {v} ∧
      nextExp (2 * t + 1) = nextExp (2 * t) := by
  have hS : IsNewFreeSum (2 * t) {u, w} := by
    rw [isNewFreeSum_iff, hfree, Finset.sum_pair huw]
    refine ⟨by simp, fun x hx ↦ ?_, hnew_uw⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hcard3 : ({u, v, w} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
      Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
  have hval : binaryTwoUp (2 * t + 1) = twoPowPair u w := by
    rw [binaryTwoUp_succ_eq_of_isNewFreeSum hS fun T hT ↦ ?_, Finset.sum_pair huw,
      twoPowPair_def]
    rw [Finset.sum_pair huw]
    obtain ⟨_, hsubT, hnot⟩ := isNewFreeSum_iff.mp hT
    have hsub : T ⊆ {u, v, w} := hfree ▸ hsubT
    have h2 : 2 ≤ T.card := two_le_card_of_isNewFreeSum hT
    have hle3 : T.card ≤ 3 := hcard3 ▸ Finset.card_le_card hsub
    rcases eq_or_lt_of_le hle3 with h3 | hlt3
    · obtain rfl : T = {u, v, w} := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_insert (by simp [hvw]),
        Finset.sum_singleton]
      linarith [Nat.two_pow_pos v]
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (by omega : T.card = 2)
      rw [Finset.sum_pair hxy] at hnot ⊢
      have hx : x = u ∨ x = v ∨ x = w := by simpa using hsub (by simp)
      have hy : y = u ∨ y = v ∨ y = w := by simpa using hsub (by simp)
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> subst x y
      · exact absurd rfl hxy
      · exact absurd hold_uv hnot
      · exact le_rfl
      · exact absurd hold_uv (by rwa [add_comm] at hnot)
      · exact absurd rfl hxy
      · exact absurd hold_vw hnot
      · exact add_comm (2 ^ u) (2 ^ w) ▸ le_rfl
      · exact absurd hold_vw (by rwa [add_comm] at hnot)
      · exact absurd rfl hxy
  have hbits : Finset.equivBitIndices (binaryTwoUp (2 * t + 1)) = {u, w} := by
    rw [hval, equivBitIndices_twoPowPair huw]
  have hfree' : freeBitsAfter (2 * t + 1) = {v} := by
    rw [freeBitsAfter_two_mul_add_one_of_subset (by
      rw [hbits, hfree]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp), hfree, hbits]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    grind
  have hpop : 2 ≤ (binaryTwoUp (2 * t + 1)).popcount := by
    rw [hval, popcount_twoPowPair huw]
  exact ⟨hval, hfree', nextExp_succ_of_two_le_popcount hpop⟩

private theorem step_odd_free_single {t c : ℕ} (hfree : freeBitsAfter (2 * t) = {c}) :
    binaryTwoUp (2 * t + 1) = 2 ^ nextExp (2 * t) ∧
      freeBitsAfter (2 * t + 1) = {c} ∧
      nextExp (2 * t + 1) = nextExp (2 * t) + 1 := by
  have hval := binaryTwoUp_succ_eq_two_pow_of_card_freeBitsAfter_le_one (by rw [hfree]; simp)
  have hfree' := (freeBitsAfter_two_mul_add_one_of_two_pow hval).trans hfree
  have hpop : (binaryTwoUp (2 * t + 1)).popcount = 1 := by rw [hval, Nat.popcount_two_pow]
  exact ⟨hval, hfree', nextExp_succ_of_popcount_eq_one hpop⟩

private theorem step_even_free_single_pow {t c e : ℕ} (ht : 1 ≤ t)
    (hfree : freeBitsAfter (2 * t - 1) = {c}) (hbt : binaryTwoUp t = 2 ^ e) (hce : c ≠ e) :
    binaryTwoUp (2 * t) = 2 ^ nextExp (2 * t - 1) ∧
      freeBitsAfter (2 * t) = {c, e} ∧
      nextExp (2 * t) = nextExp (2 * t - 1) + 1 ∧
      IsAtomEnd (2 * t) := by
  have hsucc : 2 * t - 1 + 1 = 2 * t := by omega
  have hval : binaryTwoUp (2 * t) = 2 ^ nextExp (2 * t - 1) := by
    rw [← hsucc]
    exact binaryTwoUp_succ_eq_two_pow_of_card_freeBitsAfter_le_one (by rw [hfree]; simp)
  have hbits : Finset.equivBitIndices (binaryTwoUp t) = {e} := by rw [hbt]; ext; simp
  have hfree' : freeBitsAfter (2 * t) = {c, e} := by
    rw [freeBitsAfter_two_mul_of_two_pow ht hval, hfree, hbits]; ext x; simp
  have hnot_img : 2 ^ c + 2 ^ e ∉ (Finset.Iic (2 * t)).image binaryTwoUp := by
    rw [Finset.mem_image]
    rintro ⟨m, hm, hEq⟩
    exact ne_binaryTwoUp_of_two_pow_freed hbt hce (fun j hj1 hj2 ↦ by omega)
      (Finset.mem_Iic.mp hm) hEq.symm
  have hend : IsAtomEnd (2 * t) := by
    rw [isAtomEnd_iff, hfree', Finset.card_pair hce, Finset.sum_pair hce]
    exact ⟨by omega, ⟨t, by omega⟩, rfl, hnot_img⟩
  exact ⟨hval, hfree', nextExp_two_mul_of_two_pow ht hval, hend⟩

private theorem step_even_free_single_pair {t d e f : ℕ} (ht : 1 ≤ t)
    (hfree : freeBitsAfter (2 * t - 1) = {d}) (hbt : binaryTwoUp t = twoPowPair e f)
    (hef : e ≠ f) (hde : d ≠ e) (hdf : d ≠ f) :
    binaryTwoUp (2 * t) = 2 ^ nextExp (2 * t - 1) ∧
      freeBitsAfter (2 * t) = {d, e, f} ∧
      nextExp (2 * t) = nextExp (2 * t - 1) + 1 ∧
      ¬ IsAtomEnd (2 * t) := by
  have hsucc : 2 * t - 1 + 1 = 2 * t := by omega
  have hval : binaryTwoUp (2 * t) = 2 ^ nextExp (2 * t - 1) := by
    rw [← hsucc]
    exact binaryTwoUp_succ_eq_two_pow_of_card_freeBitsAfter_le_one (by rw [hfree]; simp)
  have hbits : Finset.equivBitIndices (binaryTwoUp t) = {e, f} := by
    rw [hbt, equivBitIndices_twoPowPair hef]
  have hfree' : freeBitsAfter (2 * t) = {d, e, f} := by
    rw [freeBitsAfter_two_mul_of_two_pow ht hval, hfree, hbits]
    ext x; simp; tauto
  have hcard3 : ({d, e, f} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hde, hdf]),
      Finset.card_insert_of_notMem (by simp [hef]), Finset.card_singleton]
  have hnot_end : ¬ IsAtomEnd (2 * t) := by
    rw [isAtomEnd_iff, hfree', hcard3]; omega
  exact ⟨hval, hfree', nextExp_two_mul_of_two_pow ht hval, hnot_end⟩

/-! ### Boundary and symbolic input-block invariants -/

/-- End-of-atom local boundary invariant at even index `m`: `2 ≤ m`, `Even m`,
`freeBitsAfter m = {t, u}` with `t < u`, `IsAtomEnd m`, and `nextExp m = z` with `u < z`. -/
def LocalBoundaryAt (m t u z : ℕ) : Prop :=
  2 ≤ m ∧ Even m ∧ t < u ∧ u < z ∧
    freeBitsAfter m = {t, u} ∧ IsAtomEnd m ∧ nextExp m = z

/-- Definitional expansion of `BinaryTwoUp.LocalBoundaryAt`. -/
theorem localBoundaryAt_def (m t u z : ℕ) :
    LocalBoundaryAt m t u z =
      (2 ≤ m ∧ Even m ∧ t < u ∧ u < z ∧
        freeBitsAfter m = {t, u} ∧ IsAtomEnd m ∧ nextExp m = z) := by rfl

/-- Logical equivalence characterizing `BinaryTwoUp.LocalBoundaryAt`. -/
@[simp, grind =]
theorem localBoundaryAt_iff {m t u z : ℕ} :
    LocalBoundaryAt m t u z ↔
      2 ≤ m ∧ Even m ∧ t < u ∧ u < z ∧
        freeBitsAfter m = {t, u} ∧ IsAtomEnd m ∧ nextExp m = z := by rfl

/-- Symbolic exponent pattern of a `6`-term `V` or `W` atom block at `n, ..., n + 5`:
`[b, c], [d], [d + 1], [d + 2], [e, f], [d + 3]` with `b < c < d` and `e < f ≤ d`. -/
def IsVWInputBlockAt (n b c d e f : ℕ) : Prop :=
  b < c ∧ c < d ∧ e < f ∧ f ≤ d ∧
    binaryTwoUp n = twoPowPair b c ∧
    binaryTwoUp (n + 1) = 2 ^ d ∧
    binaryTwoUp (n + 2) = 2 ^ (d + 1) ∧
    binaryTwoUp (n + 3) = 2 ^ (d + 2) ∧
    binaryTwoUp (n + 4) = twoPowPair e f ∧
    binaryTwoUp (n + 5) = 2 ^ (d + 3)

/-- Definitional expansion of `BinaryTwoUp.IsVWInputBlockAt`. -/
theorem isVWInputBlockAt_def (n b c d e f : ℕ) :
    IsVWInputBlockAt n b c d e f =
      (b < c ∧ c < d ∧ e < f ∧ f ≤ d ∧
        binaryTwoUp n = twoPowPair b c ∧
        binaryTwoUp (n + 1) = 2 ^ d ∧
        binaryTwoUp (n + 2) = 2 ^ (d + 1) ∧
        binaryTwoUp (n + 3) = 2 ^ (d + 2) ∧
        binaryTwoUp (n + 4) = twoPowPair e f ∧
        binaryTwoUp (n + 5) = 2 ^ (d + 3)) := by rfl

/-- Logical equivalence characterizing `BinaryTwoUp.IsVWInputBlockAt`. -/
@[simp, grind =]
theorem isVWInputBlockAt_iff {n b c d e f : ℕ} :
    IsVWInputBlockAt n b c d e f ↔
      b < c ∧ c < d ∧ e < f ∧ f ≤ d ∧
        binaryTwoUp n = twoPowPair b c ∧
        binaryTwoUp (n + 1) = 2 ^ d ∧
        binaryTwoUp (n + 2) = 2 ^ (d + 1) ∧
        binaryTwoUp (n + 3) = 2 ^ (d + 2) ∧
        binaryTwoUp (n + 4) = twoPowPair e f ∧
        binaryTwoUp (n + 5) = 2 ^ (d + 3) := by rfl

/-- Symbolic exponent pattern of a `12`-term `X U` block at `n, ..., n + 11` with
`HasAncestorPropertyAt (n + 6)`: its first six terms match `IsVWInputBlockAt n b c d e f`,
followed by `[t', u'], [d + 4], [v', w'], [d + 5], [d + 6], [d + 7]` with
`t' < u' < w' < d`, `v' < w'`, and `u' ≠ v'`. -/
def IsXUInputBlockAt (n b c d e f t' u' v' w' : ℕ) : Prop :=
  IsVWInputBlockAt n b c d e f ∧
    t' < u' ∧ v' < w' ∧ u' < w' ∧ u' ≠ v' ∧ w' < d ∧
    binaryTwoUp (n + 6) = twoPowPair t' u' ∧
    binaryTwoUp (n + 7) = 2 ^ (d + 4) ∧
    binaryTwoUp (n + 8) = twoPowPair v' w' ∧
    binaryTwoUp (n + 9) = 2 ^ (d + 5) ∧
    binaryTwoUp (n + 10) = 2 ^ (d + 6) ∧
    binaryTwoUp (n + 11) = 2 ^ (d + 7) ∧
    HasAncestorPropertyAt (n + 6)

/-- Definitional expansion of `BinaryTwoUp.IsXUInputBlockAt`. -/
theorem isXUInputBlockAt_def (n b c d e f t' u' v' w' : ℕ) :
    IsXUInputBlockAt n b c d e f t' u' v' w' =
      (IsVWInputBlockAt n b c d e f ∧
        t' < u' ∧ v' < w' ∧ u' < w' ∧ u' ≠ v' ∧ w' < d ∧
        binaryTwoUp (n + 6) = twoPowPair t' u' ∧
        binaryTwoUp (n + 7) = 2 ^ (d + 4) ∧
        binaryTwoUp (n + 8) = twoPowPair v' w' ∧
        binaryTwoUp (n + 9) = 2 ^ (d + 5) ∧
        binaryTwoUp (n + 10) = 2 ^ (d + 6) ∧
        binaryTwoUp (n + 11) = 2 ^ (d + 7) ∧
        HasAncestorPropertyAt (n + 6)) := by rfl

/-- Logical equivalence characterizing `BinaryTwoUp.IsXUInputBlockAt`. -/
@[simp, grind =]
theorem isXUInputBlockAt_iff {n b c d e f t' u' v' w' : ℕ} :
    IsXUInputBlockAt n b c d e f t' u' v' w' ↔
      IsVWInputBlockAt n b c d e f ∧
        t' < u' ∧ v' < w' ∧ u' < w' ∧ u' ≠ v' ∧ w' < d ∧
        binaryTwoUp (n + 6) = twoPowPair t' u' ∧
        binaryTwoUp (n + 7) = 2 ^ (d + 4) ∧
        binaryTwoUp (n + 8) = twoPowPair v' w' ∧
        binaryTwoUp (n + 9) = 2 ^ (d + 5) ∧
        binaryTwoUp (n + 10) = 2 ^ (d + 6) ∧
        binaryTwoUp (n + 11) = 2 ^ (d + 7) ∧
        HasAncestorPropertyAt (n + 6) := by rfl

/-! ### Log-code assembly helpers -/

private theorem segmentLogCode_cons_of_le {s e : ℕ} (h : s ≤ e) :
    segmentLogCode s e = stepLogEntries s ++ segmentLogCode (s + 1) e := by
  rw [segmentLogCode_def, listIcc_eq_cons h, List.flatMap_cons, segmentLogCode_def]

private theorem segmentLogCode_singleton (s : ℕ) :
    segmentLogCode s s = stepLogEntries s := by
  rw [segmentLogCode_def, listIcc_self, List.flatMap_singleton]

private theorem stepLogEntries_odd_pow {m e : ℕ} (hodd : m % 2 = 1)
    (hm : binaryTwoUp m = 2 ^ e) :
    stepLogEntries m = [.added 1] := by
  rw [stepLogEntries_def, ite_eq_right (by omega), hm, Nat.popcount_two_pow]

private theorem stepLogEntries_odd_pair {m a b : ℕ} (hodd : m % 2 = 1)
    (hm : binaryTwoUp m = twoPowPair a b) (hab : a ≠ b) :
    stepLogEntries m = [.added 2] := by
  rw [stepLogEntries_def, ite_eq_right (by omega), hm, popcount_twoPowPair hab]

private theorem stepLogEntries_even_pow_pow {m e f : ℕ} (heven : m % 2 = 0)
    (hm : binaryTwoUp m = 2 ^ e) (hhalf : binaryTwoUp (m / 2) = 2 ^ f) :
    stepLogEntries m = [.added 1, .freed 1] := by
  rw [stepLogEntries_def, ite_eq_left heven, hm, hhalf, Nat.popcount_two_pow, Nat.popcount_two_pow]

private theorem stepLogEntries_even_pow_pair {m e a b : ℕ} (heven : m % 2 = 0)
    (hm : binaryTwoUp m = 2 ^ e) (hhalf : binaryTwoUp (m / 2) = twoPowPair a b)
    (hab : a ≠ b) :
    stepLogEntries m = [.added 1, .freed 2] := by
  rw [stepLogEntries_def, ite_eq_left heven, hm, hhalf, Nat.popcount_two_pow,
    popcount_twoPowPair hab]

/-! ### Local rule `V / W → V W` (Table 11 `\label{MyFig4b}`) -/

private theorem local_six_step_V {n t u z b c d : ℕ} (hn : 2 ≤ n)
    (hbnd : LocalBoundaryAt (2 * n - 2) t u z)
    (hbc : b < c) (hcd : c < d) (hdz : d ≤ z)
    (ha0 : binaryTwoUp n = twoPowPair b c)
    (ha1 : binaryTwoUp (n + 1) = 2 ^ d)
    (ha2 : binaryTwoUp (n + 2) = 2 ^ (d + 1)) :
    IsAtomAt .V (2 * n - 1) ∧
      LocalBoundaryAt (2 * n + 4) c (d + 1) (z + 4) ∧
      binaryTwoUp (2 * n - 1) = twoPowPair t u ∧
      binaryTwoUp (2 * n) = 2 ^ z ∧
      binaryTwoUp (2 * n + 1) = 2 ^ (z + 1) ∧
      binaryTwoUp (2 * n + 2) = 2 ^ (z + 2) ∧
      binaryTwoUp (2 * n + 3) = twoPowPair b d ∧
      binaryTwoUp (2 * n + 4) = 2 ^ (z + 3) := by
  obtain ⟨_, _, htu, huz, hfree0, hend0, hnext0⟩ := localBoundaryAt_iff.mp hbnd
  have hnot0 : 2 ^ t + 2 ^ u ∉ (Finset.Iic (2 * n - 2)).image binaryTwoUp := by
    have h := (isAtomEnd_iff.mp hend0).2.2.2
    rwa [hfree0, Finset.sum_pair htu.ne] at h
  have ht0 : 2 * (n - 1) = 2 * n - 2 := by omega
  obtain ⟨hv1, hf1, hn1⟩ := step_odd_free_pair (t := n - 1) (ht0 ▸ hfree0) htu.ne (ht0 ▸ hnot0)
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega] at hv1 hf1 hn1
  rw [ht0, hnext0] at hn1
  obtain ⟨hv2, hf2, hn2, hne2⟩ := step_even_free_empty_pair (t := n) (by omega) hf1 ha0 hbc.ne
  rw [hn1] at hv2 hn2
  have hold_bc_2n : 2 ^ b + 2 ^ c ∈ (Finset.Iic (2 * n)).image binaryTwoUp := by
    rw [← twoPowPair_def, ← ha0]; exact mem_image_Iic_of_le (by omega)
  obtain ⟨hv3, hf3, hn3⟩ := step_odd_free_pair_old (t := n) hf2 hold_bc_2n
  rw [hn2] at hv3 hn3
  have hidx1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  obtain ⟨hv4, hf4, hn4, hne4⟩ := step_even_free_pair_old_pow (t := n + 1) (by omega)
    (hidx1.symm ▸ hf3) (hidx1.symm ▸ mem_image_Iic_mono (by omega) hold_bc_2n)
    ha1 hbc.ne (by omega) (by omega)
  rw [hidx1, hn3] at hv4 hn4
  rw [show 2 * (n + 1) = 2 * n + 2 by omega] at hv4 hf4 hn4 hne4
  have hnot_bd : 2 ^ b + 2 ^ d ∉ (Finset.Iic (2 * (n + 1))).image binaryTwoUp := by
    rw [Finset.mem_image]
    rintro ⟨m, hm, hEq⟩
    exact ne_binaryTwoUp_of_two_pow_freed ha1 (by omega) (fun j hj1 hj2 ↦ by omega)
      (Finset.mem_Iic.mp hm) hEq.symm
  have hidx2 : 2 * (n + 1) = 2 * n + 2 := by omega
  obtain ⟨hv5, hf5, hn5⟩ := step_odd_free_triple_new_two (t := n + 1)
    (hidx2.symm ▸ hf4) hbc (by omega) (by omega)
    (mem_image_Iic_mono (by omega) hold_bc_2n) hnot_bd
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at hv5 hf5 hn5
  rw [hidx2, hn4] at hn5
  have hidx3 : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
  obtain ⟨hv6, hf6, hn6, he6⟩ := step_even_free_single_pow (t := n + 2) (by omega)
    (hidx3.symm ▸ hf5) ha2 (by omega)
  rw [hidx3, hn5] at hv6 hn6
  rw [show 2 * (n + 2) = 2 * n + 4 by omega] at hv6 hf6 hn6 he6
  have hcodeV : segmentLogCode (2 * n - 1) (2 * n + 4) = AtomType.V.code := by
    rw [segmentLogCode_cons_of_le (by omega), show 2 * n - 1 + 1 = 2 * n by omega,
      segmentLogCode_cons_of_le (by omega), segmentLogCode_cons_of_le (by omega),
      segmentLogCode_cons_of_le (by omega), segmentLogCode_cons_of_le (by omega),
      segmentLogCode_singleton,
      stepLogEntries_odd_pair (by omega) hv1 htu.ne,
      stepLogEntries_even_pow_pair (by omega) hv2 (by simpa using ha0) hbc.ne,
      stepLogEntries_odd_pow (by omega) hv3,
      stepLogEntries_even_pow_pow (by omega) hv4
        (by simpa [show (2 * n + 2) / 2 = n + 1 by omega] using ha1),
      stepLogEntries_odd_pair (by omega) hv5 (by omega),
      stepLogEntries_even_pow_pow (by omega) hv6
        (by simpa [show (2 * n + 4) / 2 = n + 2 by omega] using ha2)]
    simp
  have hatomV : IsAtomAt .V (2 * n - 1) := by
    rw [isAtomAt_iff, show 2 * n - 1 + AtomType.V.termLength - 1 = 2 * n + 4 by simp; omega]
    refine ⟨by omega, Nat.odd_iff.mpr (by omega), hcodeV, he6, fun m hm ↦ ?_⟩
    rw [Finset.mem_Ico] at hm
    rcases (by omega : m = 2 * n - 1 ∨ m = 2 * n ∨ m = 2 * n + 1 ∨ m = 2 * n + 2 ∨
      m = 2 * n + 3) with rfl | rfl | rfl | rfl | rfl
    · exact not_isAtomEnd_of_odd (by omega)
    · exact hne2
    · exact not_isAtomEnd_of_odd (by omega)
    · exact hne4
    · exact not_isAtomEnd_of_odd (by omega)
  have hbnd4 : LocalBoundaryAt (2 * n + 4) c (d + 1) (z + 4) :=
    localBoundaryAt_iff.mpr ⟨by omega, ⟨n + 2, by omega⟩, by omega, by omega, hf6, he6, hn6⟩
  exact ⟨hatomV, hbnd4, hv1, hv2, hv3, hv4, hv5, hv6⟩

private theorem local_six_step_W {n c d e f z : ℕ} (hn : 2 ≤ n)
    (hbnd4 : LocalBoundaryAt (2 * n + 4) c (d + 1) (z + 4))
    (hef : e < f) (hfd : f ≤ d)
    (ha3 : binaryTwoUp (n + 3) = 2 ^ (d + 2))
    (ha4 : binaryTwoUp (n + 4) = twoPowPair e f)
    (ha5 : binaryTwoUp (n + 5) = 2 ^ (d + 3)) :
    IsAtomAt .W (2 * n + 5) ∧
      LocalBoundaryAt (2 * n + 10) f (d + 3) (z + 8) ∧
      binaryTwoUp (2 * n + 5) = twoPowPair c (d + 1) ∧
      binaryTwoUp (2 * n + 6) = 2 ^ (z + 4) ∧
      binaryTwoUp (2 * n + 7) = 2 ^ (z + 5) ∧
      binaryTwoUp (2 * n + 8) = 2 ^ (z + 6) ∧
      binaryTwoUp (2 * n + 9) = twoPowPair e (d + 2) ∧
      binaryTwoUp (2 * n + 10) = 2 ^ (z + 7) := by
  obtain ⟨_, _, _, _, hf6, he6, hn6⟩ := localBoundaryAt_iff.mp hbnd4
  have hnot_cd1 : 2 ^ c + 2 ^ (d + 1) ∉ (Finset.Iic (2 * (n + 2))).image binaryTwoUp := by
    have h := (isAtomEnd_iff.mp he6).2.2.2
    rwa [hf6, Finset.sum_pair (by omega : c ≠ d + 1)] at h
  have hidx4 : 2 * (n + 2) = 2 * n + 4 := by omega
  obtain ⟨hv7, hf7, hn7⟩ := step_odd_free_pair (t := n + 2)
    (hidx4.symm ▸ hf6) (by omega) hnot_cd1
  rw [show 2 * (n + 2) + 1 = 2 * n + 5 by omega] at hv7 hf7 hn7
  rw [hidx4, hn6] at hn7
  have hidx5 : 2 * (n + 3) - 1 = 2 * n + 5 := by omega
  obtain ⟨hv8, hf8, hn8, hne8⟩ := step_even_free_empty_pow (t := n + 3) (by omega)
    (hidx5.symm ▸ hf7) ha3
  rw [hidx5, hn7] at hv8 hn8
  rw [show 2 * (n + 3) = 2 * n + 6 by omega] at hv8 hf8 hn8 hne8
  have hidx6 : 2 * (n + 3) = 2 * n + 6 := by omega
  obtain ⟨hv9, hf9, hn9⟩ := step_odd_free_single (t := n + 3) (hidx6.symm ▸ hf8)
  rw [show 2 * (n + 3) + 1 = 2 * n + 7 by omega] at hv9 hf9 hn9
  rw [hidx6, hn8] at hv9 hn9
  have hidx7 : 2 * (n + 4) - 1 = 2 * n + 7 := by omega
  obtain ⟨hv10, hf10, hn10, hne10⟩ := step_even_free_single_pair (t := n + 4) (by omega)
    (hidx7.symm ▸ hf9) ha4 hef.ne (by omega) (by omega)
  rw [hidx7, hn9] at hv10 hn10
  rw [show 2 * (n + 4) = 2 * n + 8 by omega] at hv10 hf10 hn10 hne10
  have hold_ef : 2 ^ e + 2 ^ f ∈ (Finset.Iic (2 * (n + 4))).image binaryTwoUp := by
    rw [← twoPowPair_def, ← ha4]; exact mem_image_Iic_of_le (by omega)
  have hnot_ed2 : 2 ^ e + 2 ^ (d + 2) ∉ (Finset.Iic (2 * (n + 4))).image binaryTwoUp := by
    rw [Finset.mem_image]
    rintro ⟨m, hm, hEq⟩
    refine ne_binaryTwoUp_of_two_pow_freed ha3 (by omega) (fun j hj1 hj2 ↦ ?_)
      (Finset.mem_Iic.mp hm) hEq.symm
    rcases (by omega : j = 2 * n + 7 ∨ j = 2 * n + 8) with rfl | rfl
    · rw [hv9, Nat.testBit_two_pow]; simp; omega
    · rw [hv10, Nat.testBit_two_pow]; simp; omega
  have hidx8 : 2 * (n + 4) = 2 * n + 8 := by omega
  obtain ⟨hv11, hf11, hn11⟩ := step_odd_free_triple_new_two (t := n + 4)
    (hidx8.symm ▸ (show freeBitsAfter (2 * n + 8) = {e, f, d + 2} by
      rw [hf10, Finset.insert_comm (d + 2) e, Finset.pair_comm]))
    hef (by omega) (by omega) hold_ef hnot_ed2
  rw [show 2 * (n + 4) + 1 = 2 * n + 9 by omega] at hv11 hf11 hn11
  rw [hidx8, hn10] at hn11
  have hidx9 : 2 * (n + 5) - 1 = 2 * n + 9 := by omega
  obtain ⟨hv12, hf12, hn12, he12⟩ := step_even_free_single_pow (t := n + 5) (by omega)
    (hidx9.symm ▸ hf11) ha5 (by omega)
  rw [hidx9, hn11] at hv12 hn12
  rw [show 2 * (n + 5) = 2 * n + 10 by omega] at hv12 hf12 hn12 he12
  have hcodeW : segmentLogCode (2 * n + 5) (2 * n + 10) = AtomType.W.code := by
    rw [segmentLogCode_cons_of_le (by omega), segmentLogCode_cons_of_le (by omega),
      segmentLogCode_cons_of_le (by omega), segmentLogCode_cons_of_le (by omega),
      segmentLogCode_cons_of_le (by omega), segmentLogCode_singleton,
      stepLogEntries_odd_pair (by omega) hv7 (by omega),
      stepLogEntries_even_pow_pow (by omega) hv8
        (by simpa [show (2 * n + 6) / 2 = n + 3 by omega] using ha3),
      stepLogEntries_odd_pow (by omega) hv9,
      stepLogEntries_even_pow_pair (by omega) hv10
        (by simpa [show (2 * n + 8) / 2 = n + 4 by omega] using ha4) hef.ne,
      stepLogEntries_odd_pair (by omega) hv11 (by omega),
      stepLogEntries_even_pow_pow (by omega) hv12
        (by simpa [show (2 * n + 10) / 2 = n + 5 by omega] using ha5)]
    simp
  have hatomW : IsAtomAt .W (2 * n + 5) := by
    rw [isAtomAt_iff, show 2 * n + 5 + AtomType.W.termLength - 1 = 2 * n + 10 by simp]
    refine ⟨by omega, Nat.odd_iff.mpr (by omega), hcodeW, he12, fun m hm ↦ ?_⟩
    rw [Finset.mem_Ico] at hm
    rcases (by omega : m = 2 * n + 5 ∨ m = 2 * n + 6 ∨ m = 2 * n + 7 ∨ m = 2 * n + 8 ∨
      m = 2 * n + 9) with rfl | rfl | rfl | rfl | rfl
    · exact not_isAtomEnd_of_odd (by omega)
    · exact hne8
    · exact not_isAtomEnd_of_odd (by omega)
    · exact hne10
    · exact not_isAtomEnd_of_odd (by omega)
  have hbnd10 : LocalBoundaryAt (2 * n + 10) f (d + 3) (z + 8) :=
    localBoundaryAt_iff.mpr ⟨by omega, ⟨n + 5, by omega⟩, by omega, by omega, hf12, he12, hn12⟩
  exact ⟨hatomW, hbnd10, hv7, hv8, hv9, hv10, hv11, hv12⟩

/-- **Local Rule `V / W → V W`** (Table 11 `\label{MyFig4b}`):
given a valid boundary at `2 * n - 2` with free bits `{t, u}` (`t < u < z = nextExp (2 * n - 2)`)
and a `6`-term `V` or `W` block at `n, ..., n + 5` with `d ≤ z`, the local algorithm produces
the `12`-term word `V W` at `2 * n - 1, ..., 2 * n + 10`, advances the boundary invariant to
`LocalBoundaryAt (2 * n + 10) f (d + 3) (z + 8)`, and emits valid `V` and `W` input blocks. -/
theorem local_six_to_VW {n t u z b c d e f : ℕ} (hn : 2 ≤ n)
    (hbnd : LocalBoundaryAt (2 * n - 2) t u z)
    (hblk : IsVWInputBlockAt n b c d e f) (hdz : d ≤ z) :
    MatchesAtomWordAt (2 * n - 1) [.V, .W] ∧
      LocalBoundaryAt (2 * n + 10) f (d + 3) (z + 8) ∧
      IsVWInputBlockAt (2 * n - 1) t u z b d ∧
      IsVWInputBlockAt (2 * n + 5) c (d + 1) (z + 4) e (d + 2) := by
  obtain ⟨_, _, htu, huz, _, _, _⟩ := localBoundaryAt_iff.mp hbnd
  obtain ⟨hbc, hcd, hef, hfd, ha0, ha1, ha2, ha3, ha4, ha5⟩ := isVWInputBlockAt_iff.mp hblk
  obtain ⟨hatomV, hbnd4, hv1, hv2, hv3, hv4, hv5, hv6⟩ :=
    local_six_step_V hn hbnd hbc hcd hdz ha0 ha1 ha2
  obtain ⟨hatomW, hbnd', hv7, hv8, hv9, hv10, hv11, hv12⟩ :=
    local_six_step_W hn hbnd4 hef hfd ha3 ha4 ha5
  have hmatch : MatchesAtomWordAt (2 * n - 1) [.V, .W] := by
    rw [matchesAtomWordAt_cons, matchesAtomWordAt_cons, matchesAtomWordAt_nil,
      show 2 * n - 1 + AtomType.V.termLength = 2 * n + 5 by simp; omega]
    exact ⟨hatomV, hatomW, trivial⟩
  have hblkV : IsVWInputBlockAt (2 * n - 1) t u z b d :=
    isVWInputBlockAt_iff.mpr ⟨htu, huz, by omega, by omega, hv1,
      by simpa [show 2 * n - 1 + 1 = 2 * n by omega] using hv2,
      by simpa [show 2 * n - 1 + 2 = 2 * n + 1 by omega] using hv3,
      by simpa [show 2 * n - 1 + 3 = 2 * n + 2 by omega] using hv4,
      by simpa [show 2 * n - 1 + 4 = 2 * n + 3 by omega] using hv5,
      by simpa [show 2 * n - 1 + 5 = 2 * n + 4 by omega] using hv6⟩
  have hblkW : IsVWInputBlockAt (2 * n + 5) c (d + 1) (z + 4) e (d + 2) :=
    isVWInputBlockAt_iff.mpr ⟨by omega, by omega, by omega, by omega, hv7,
      by simpa [show 2 * n + 5 + 1 = 2 * n + 6 by omega] using hv8,
      by simpa [show 2 * n + 5 + 2 = 2 * n + 7 by omega] using hv9,
      by simpa [show 2 * n + 5 + 3 = 2 * n + 8 by omega] using hv10,
      by rw [show 2 * n + 5 + 4 = 2 * n + 9 by omega, hv11, twoPowPair_comm],
      by simpa [show 2 * n + 5 + 5 = 2 * n + 10 by omega] using hv12⟩
  exact ⟨hmatch, hbnd', hblkV, hblkW⟩

/-! ### Local rule `X U → V W X U` (Table 13 and Appendix `\label{TableXUgives}`) -/

private theorem two_pow_ne_twoPowPair {e a b : ℕ} (hab : a ≠ b) : 2 ^ e ≠ twoPowPair a b := by
  intro hEq
  have hpop := congrArg Nat.popcount hEq
  rw [Nat.popcount_two_pow, popcount_twoPowPair hab] at hpop
  omega

private theorem local_XU_step_X {n d f z t' u' v' w' : ℕ} (hn : 7 ≤ n)
    (hbnd10 : LocalBoundaryAt (2 * n + 10) f (d + 3) (z + 8))
    (ht'u' : t' < u') (hv'w' : v' < w') (hu'w' : u' < w') (hu'v' : u' ≠ v') (hw'd : w' < d)
    (ha6 : binaryTwoUp (n + 6) = twoPowPair t' u')
    (ha7 : binaryTwoUp (n + 7) = 2 ^ (d + 4))
    (ha8 : binaryTwoUp (n + 8) = twoPowPair v' w')
    (ha9 : binaryTwoUp (n + 9) = 2 ^ (d + 5))
    (hanc : HasAncestorPropertyAt (n + 6))
    (hnot_u'w'10 : 2 ^ u' + 2 ^ w' ∉ (Finset.Iic (2 * n + 10)).image binaryTwoUp) :
    IsAtomAt .X (2 * n + 11) ∧
      LocalBoundaryAt (2 * n + 18) v' (d + 5) (z + 13) ∧
      binaryTwoUp (2 * n + 11) = twoPowPair f (d + 3) ∧
      binaryTwoUp (2 * n + 12) = 2 ^ (z + 8) ∧
      binaryTwoUp (2 * n + 13) = 2 ^ (z + 9) ∧
      binaryTwoUp (2 * n + 14) = 2 ^ (z + 10) ∧
      binaryTwoUp (2 * n + 15) = twoPowPair t' (d + 4) ∧
      binaryTwoUp (2 * n + 16) = 2 ^ (z + 11) ∧
      binaryTwoUp (2 * n + 17) = twoPowPair u' w' ∧
      binaryTwoUp (2 * n + 18) = 2 ^ (z + 12) := by
  obtain ⟨_, _, hfd3, hd3z8, hf12, he12, hn12⟩ := localBoundaryAt_iff.mp hbnd10
  have hnot_fd3 : 2 ^ f + 2 ^ (d + 3) ∉ (Finset.Iic (2 * n + 10)).image binaryTwoUp := by
    have h := (isAtomEnd_iff.mp he12).2.2.2
    rwa [hf12, Finset.sum_pair hfd3.ne] at h
  have ht5 : 2 * (n + 5) = 2 * n + 10 := by omega
  obtain ⟨hv13, hf13, hn13⟩ := step_odd_free_pair (t := n + 5) (ht5 ▸ hf12) hfd3.ne
    (ht5 ▸ hnot_fd3)
  rw [show 2 * (n + 5) + 1 = 2 * n + 11 by omega] at hv13 hf13 hn13
  rw [ht5, hn12] at hn13
  have hidx10 : 2 * (n + 6) - 1 = 2 * n + 11 := by omega
  obtain ⟨hv14, hf14, hn14, hne14⟩ := step_even_free_empty_pair (t := n + 6) (by omega)
    (hidx10.symm ▸ hf13) ha6 ht'u'.ne
  rw [hidx10, hn13] at hv14 hn14
  rw [show 2 * (n + 6) = 2 * n + 12 by omega] at hv14 hf14 hn14 hne14
  have hold_t'u' : 2 ^ t' + 2 ^ u' ∈ (Finset.Iic (2 * n + 12)).image binaryTwoUp := by
    rw [← twoPowPair_def, ← ha6]; exact mem_image_Iic_of_le (by omega)
  have hidx11 : 2 * (n + 6) = 2 * n + 12 := by omega
  obtain ⟨hv15, hf15, hn15⟩ := step_odd_free_pair_old (t := n + 6)
    (hidx11.symm ▸ hf14) (hidx11.symm ▸ hold_t'u')
  rw [show 2 * (n + 6) + 1 = 2 * n + 13 by omega] at hv15 hf15 hn15
  rw [hidx11, hn14] at hv15 hn15
  have hidx12 : 2 * (n + 7) - 1 = 2 * n + 13 := by omega
  obtain ⟨hv16, hf16, hn16, hne16⟩ := step_even_free_pair_old_pow (t := n + 7) (by omega)
    (hidx12.symm ▸ hf15) (hidx12.symm ▸ mem_image_Iic_mono (by omega) hold_t'u')
    ha7 ht'u'.ne (by omega) (by omega)
  rw [hidx12, hn15] at hv16 hn16
  rw [show 2 * (n + 7) = 2 * n + 14 by omega] at hv16 hf16 hn16 hne16
  have hnot_t'd4 : 2 ^ t' + 2 ^ (d + 4) ∉ (Finset.Iic (2 * (n + 7))).image binaryTwoUp := by
    rw [Finset.mem_image]
    rintro ⟨m, hm, hEq⟩
    exact ne_binaryTwoUp_of_two_pow_freed ha7 (by omega) (fun j hj1 hj2 ↦ by omega)
      (Finset.mem_Iic.mp hm) hEq.symm
  have hidx13 : 2 * (n + 7) = 2 * n + 14 := by omega
  obtain ⟨hv17, hf17, hn17⟩ := step_odd_free_triple_new_two (t := n + 7)
    (hidx13.symm ▸ hf16) ht'u' (by omega) (by omega)
    (mem_image_Iic_mono (by omega) hold_t'u') hnot_t'd4
  rw [show 2 * (n + 7) + 1 = 2 * n + 15 by omega] at hv17 hf17 hn17
  rw [hidx13, hn16] at hn17
  have hidx14 : 2 * (n + 8) - 1 = 2 * n + 15 := by omega
  obtain ⟨hv18, hf18, hn18, hne18⟩ := step_even_free_single_pair (t := n + 8) (by omega)
    (hidx14.symm ▸ hf17) ha8 hv'w'.ne hu'v' hu'w'.ne
  rw [hidx14, hn17] at hv18 hn18
  rw [show 2 * (n + 8) = 2 * n + 16 by omega] at hv18 hf18 hn18 hne18
  have hold_v'w' : 2 ^ v' + 2 ^ w' ∈ (Finset.Iic (2 * n + 16)).image binaryTwoUp := by
    rw [← twoPowPair_def, ← ha8]; exact mem_image_Iic_of_le (by omega)
  have hold_u'v' : 2 ^ u' + 2 ^ v' ∈ (Finset.Iic (2 * n + 16)).image binaryTwoUp := by
    obtain ⟨_, _, _, t₁, u₁, v₁, w₁, _, m₁, ht₁u₁, hv₁w₁, _, hm₁_lt, h0, _, h2, _, _, _, hm₁, _⟩ :=
      hasAncestorPropertyAt_iff.mp hanc
    rw [ha6, ← twoPowPair_def] at h0
    rw [show n + 6 + 2 = n + 8 by omega, ha8, ← twoPowPair_def] at h2
    obtain ⟨_, rfl⟩ := (twoPowPair_eq_twoPowPair_iff ht'u' ht₁u₁).mp h0
    obtain ⟨rfl, _⟩ := (twoPowPair_eq_twoPowPair_iff hv'w' hv₁w₁).mp h2
    rw [← hm₁]; exact mem_image_Iic_of_le (by omega)
  have hnot_u'w'16 : 2 ^ u' + 2 ^ w' ∉ (Finset.Iic (2 * n + 16)).image binaryTwoUp := by
    refine not_mem_Iic_extend_of_step hnot_u'w'10 fun j hj1 hj2 ↦ ?_
    rw [← twoPowPair_def u' w']
    rcases (by omega : j = 2 * n + 11 ∨ j = 2 * n + 12 ∨ j = 2 * n + 13 ∨ j = 2 * n + 14 ∨
      j = 2 * n + 15 ∨ j = 2 * n + 16) with rfl | rfl | rfl | rfl | rfl | rfl
    · intro h; rw [hv13, twoPowPair_eq_twoPowPair_iff hfd3 hu'w'] at h; omega
    · rw [hv14]; exact two_pow_ne_twoPowPair hu'w'.ne
    · rw [hv15]; exact two_pow_ne_twoPowPair hu'w'.ne
    · rw [hv16]; exact two_pow_ne_twoPowPair hu'w'.ne
    · intro h; rw [hv17, twoPowPair_eq_twoPowPair_iff (by omega : t' < d + 4) hu'w'] at h; omega
    · rw [hv18]; exact two_pow_ne_twoPowPair hu'w'.ne
  have hidx15 : 2 * (n + 8) = 2 * n + 16 := by omega
  obtain ⟨hv19, hf19, hn19⟩ := step_odd_free_triple_new_one (t := n + 8)
    (hidx15.symm ▸ hf18) hu'v' hu'w'.ne hv'w'.ne
    (hidx15.symm ▸ hold_v'w') (hidx15.symm ▸ hold_u'v') (hidx15.symm ▸ hnot_u'w'16)
  rw [show 2 * (n + 8) + 1 = 2 * n + 17 by omega] at hv19 hf19 hn19
  rw [hidx15, hn18] at hn19
  have hidx16 : 2 * (n + 9) - 1 = 2 * n + 17 := by omega
  obtain ⟨hv20, hf20, hn20, he20⟩ := step_even_free_single_pow (t := n + 9) (by omega)
    (hidx16.symm ▸ hf19) ha9 (by omega)
  rw [hidx16, hn19] at hv20 hn20
  rw [show 2 * (n + 9) = 2 * n + 18 by omega] at hv20 hf20 hn20 he20
  have hcodeX : segmentLogCode (2 * n + 11) (2 * n + 18) = AtomType.X.code := by
    rw [segmentLogCode_cons_of_le (by omega), segmentLogCode_cons_of_le (by omega),
      segmentLogCode_cons_of_le (by omega), segmentLogCode_cons_of_le (by omega),
      segmentLogCode_cons_of_le (by omega), segmentLogCode_cons_of_le (by omega),
      segmentLogCode_cons_of_le (by omega), segmentLogCode_singleton,
      stepLogEntries_odd_pair (by omega) hv13 hfd3.ne,
      stepLogEntries_even_pow_pair (by omega) hv14
        (by simpa [show (2 * n + 12) / 2 = n + 6 by omega] using ha6) ht'u'.ne,
      stepLogEntries_odd_pow (by omega) hv15,
      stepLogEntries_even_pow_pow (by omega) hv16
        (by simpa [show (2 * n + 14) / 2 = n + 7 by omega] using ha7),
      stepLogEntries_odd_pair (by omega) hv17 (by omega),
      stepLogEntries_even_pow_pair (by omega) hv18
        (by simpa [show (2 * n + 16) / 2 = n + 8 by omega] using ha8) hv'w'.ne,
      stepLogEntries_odd_pair (by omega) hv19 hu'w'.ne,
      stepLogEntries_even_pow_pow (by omega) hv20
        (by simpa [show (2 * n + 18) / 2 = n + 9 by omega] using ha9)]
    simp
  have hatomX : IsAtomAt .X (2 * n + 11) := by
    rw [isAtomAt_iff, show 2 * n + 11 + AtomType.X.termLength - 1 = 2 * n + 18 by simp]
    refine ⟨by omega, Nat.odd_iff.mpr (by omega), hcodeX, he20, fun m hm ↦ ?_⟩
    rw [Finset.mem_Ico] at hm
    rcases (by omega : m = 2 * n + 11 ∨ m = 2 * n + 12 ∨ m = 2 * n + 13 ∨ m = 2 * n + 14 ∨
      m = 2 * n + 15 ∨ m = 2 * n + 16 ∨ m = 2 * n + 17) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_isAtomEnd_of_odd (by omega)
    · exact hne14
    · exact not_isAtomEnd_of_odd (by omega)
    · exact hne16
    · exact not_isAtomEnd_of_odd (by omega)
    · exact hne18
    · exact not_isAtomEnd_of_odd (by omega)
  have hbnd18 : LocalBoundaryAt (2 * n + 18) v' (d + 5) (z + 13) :=
    localBoundaryAt_iff.mpr ⟨by omega, ⟨n + 9, by omega⟩, by omega, by omega, hf20, he20, hn20⟩
  exact ⟨hatomX, hbnd18, hv13, hv14, hv15, hv16, hv17, hv18, hv19, hv20⟩

private theorem local_XU_step_U {n d z u' v' w' : ℕ} (hn : 7 ≤ n)
    (hatomX : IsAtomAt .X (2 * n + 11))
    (hbnd18 : LocalBoundaryAt (2 * n + 18) v' (d + 5) (z + 13))
    (hv'w' : v' < w') (hu'w' : u' < w') (hw'd : w' < d)
    (ha8 : binaryTwoUp (n + 8) = twoPowPair v' w')
    (ha9 : binaryTwoUp (n + 9) = 2 ^ (d + 5))
    (ha10 : binaryTwoUp (n + 10) = 2 ^ (d + 6))
    (ha11 : binaryTwoUp (n + 11) = 2 ^ (d + 7))
    (hv19 : binaryTwoUp (2 * n + 17) = twoPowPair u' w')
    (hv20 : binaryTwoUp (2 * n + 18) = 2 ^ (z + 12)) :
    IsAtomAt .U (2 * n + 19) ∧
      LocalBoundaryAt (2 * n + 22) (d + 6) (d + 7) (z + 16) ∧
      HasAncestorPropertyAt (2 * n + 17) ∧
      binaryTwoUp (2 * n + 19) = twoPowPair v' (d + 5) ∧
      binaryTwoUp (2 * n + 20) = 2 ^ (z + 13) ∧
      binaryTwoUp (2 * n + 21) = 2 ^ (z + 14) ∧
      binaryTwoUp (2 * n + 22) = 2 ^ (z + 15) := by
  obtain ⟨_, _, hv'd5, hd5z13, hf20, he20, hn20⟩ := localBoundaryAt_iff.mp hbnd18
  have hnot_v'd5 : 2 ^ v' + 2 ^ (d + 5) ∉ (Finset.Iic (2 * (n + 9))).image binaryTwoUp := by
    have h := (isAtomEnd_iff.mp he20).2.2.2
    rwa [hf20, Finset.sum_pair hv'd5.ne] at h
  have hidx17 : 2 * (n + 9) = 2 * n + 18 := by omega
  obtain ⟨hv21, hf21, hn21⟩ := step_odd_free_pair (t := n + 9)
    (hidx17.symm ▸ hf20) hv'd5.ne hnot_v'd5
  rw [show 2 * (n + 9) + 1 = 2 * n + 19 by omega] at hv21 hf21 hn21
  rw [hidx17, hn20] at hn21
  have hidx18 : 2 * (n + 10) - 1 = 2 * n + 19 := by omega
  obtain ⟨hv22, hf22, hn22, hne22⟩ := step_even_free_empty_pow (t := n + 10) (by omega)
    (hidx18.symm ▸ hf21) ha10
  rw [hidx18, hn21] at hv22 hn22
  rw [show 2 * (n + 10) = 2 * n + 20 by omega] at hv22 hf22 hn22 hne22
  have hidx19 : 2 * (n + 10) = 2 * n + 20 := by omega
  obtain ⟨hv23, hf23, hn23⟩ := step_odd_free_single (t := n + 10) (hidx19.symm ▸ hf22)
  rw [show 2 * (n + 10) + 1 = 2 * n + 21 by omega] at hv23 hf23 hn23
  rw [hidx19, hn22] at hv23 hn23
  have hidx20 : 2 * (n + 11) - 1 = 2 * n + 21 := by omega
  obtain ⟨hv24, hf24, hn24, he24⟩ := step_even_free_single_pow (t := n + 11) (by omega)
    (hidx20.symm ▸ hf23) ha11 (by omega)
  rw [hidx20, hn23] at hv24 hn24
  rw [show 2 * (n + 11) = 2 * n + 22 by omega] at hv24 hf24 hn24 he24
  have hcodeU : segmentLogCode (2 * n + 19) (2 * n + 22) = AtomType.U.code := by
    rw [segmentLogCode_cons_of_le (by omega), segmentLogCode_cons_of_le (by omega),
      segmentLogCode_cons_of_le (by omega), segmentLogCode_singleton,
      stepLogEntries_odd_pair (by omega) hv21 hv'd5.ne,
      stepLogEntries_even_pow_pow (by omega) hv22
        (by simpa [show (2 * n + 20) / 2 = n + 10 by omega] using ha10),
      stepLogEntries_odd_pow (by omega) hv23,
      stepLogEntries_even_pow_pow (by omega) hv24
        (by simpa [show (2 * n + 22) / 2 = n + 11 by omega] using ha11)]
    simp
  have hatomU : IsAtomAt .U (2 * n + 19) := by
    rw [isAtomAt_iff, show 2 * n + 19 + AtomType.U.termLength - 1 = 2 * n + 22 by simp]
    refine ⟨by omega, Nat.odd_iff.mpr (by omega), hcodeU, he24, fun m hm ↦ ?_⟩
    rw [Finset.mem_Ico] at hm
    rcases (by omega : m = 2 * n + 19 ∨ m = 2 * n + 20 ∨ m = 2 * n + 21) with rfl | rfl | rfl
    · exact not_isAtomEnd_of_odd (by omega)
    · exact hne22
    · exact not_isAtomEnd_of_odd (by omega)
  have hnot_w'd5_18 : 2 ^ w' + 2 ^ (d + 5) ∉ (Finset.Iic (2 * n + 18)).image binaryTwoUp := by
    rw [Finset.mem_image]
    rintro ⟨m, hm, hEq⟩
    exact ne_binaryTwoUp_of_two_pow_freed ha9 (by omega) (fun j hj1 hj2 ↦ by omega)
      (Finset.mem_Iic.mp hm) hEq.symm
  have hnot_w'd5_22 : 2 ^ w' + 2 ^ (d + 5) ∉ (Finset.Iic (2 * n + 22)).image binaryTwoUp := by
    refine not_mem_Iic_extend_of_step hnot_w'd5_18 fun j hj1 hj2 ↦ ?_
    rw [← twoPowPair_def w' (d + 5)]
    rcases (by omega : j = 2 * n + 19 ∨ j = 2 * n + 20 ∨ j = 2 * n + 21 ∨ j = 2 * n + 22) with
      rfl | rfl | rfl | rfl
    · intro h; rw [hv21, twoPowPair_eq_twoPowPair_iff hv'd5 (by omega : w' < d + 5)] at h; omega
    · rw [hv22]; exact two_pow_ne_twoPowPair (by omega)
    · rw [hv23]; exact two_pow_ne_twoPowPair (by omega)
    · rw [hv24]; exact two_pow_ne_twoPowPair (by omega)
  have hanc' : HasAncestorPropertyAt (2 * n + 17) := by
    rw [hasAncestorPropertyAt_iff, show 2 * n + 17 - 6 = 2 * n + 11 by omega,
      show 2 * n + 17 + 2 = 2 * n + 19 by omega]
    refine ⟨hatomX, hatomU, by omega, u', w', v', d + 5, z + 12, n + 8,
      hu'w', hv'd5, by omega, by omega,
      twoPowPair_def u' w' ▸ hv19, hv20,
      by rw [show 2 * n + 17 + 2 = 2 * n + 19 by omega, hv21, twoPowPair_def],
      by simpa [show 2 * n + 17 + 3 = 2 * n + 20 by omega] using hv22,
      by simpa [show 2 * n + 17 + 4 = 2 * n + 21 by omega, add_assoc] using hv23,
      by simpa [show 2 * n + 17 + 5 = 2 * n + 22 by omega, add_assoc] using hv24,
      by rw [ha8, twoPowPair_def, add_comm],
      by simpa [show 2 * n + 17 + 5 = 2 * n + 22 by omega] using hnot_w'd5_22⟩
  have hbnd22 : LocalBoundaryAt (2 * n + 22) (d + 6) (d + 7) (z + 16) :=
    localBoundaryAt_iff.mpr ⟨by omega, ⟨n + 11, by omega⟩, by omega, by omega, hf24, he24, hn24⟩
  exact ⟨hatomU, hbnd22, hanc', hv21, hv22, hv23, hv24⟩

/-- **Local Rule `X U → V W X U`** (Table 13 and Appendix `\label{TableXUgives}`):
given a valid boundary at `2 * n - 2` (`7 ≤ n`) with `d ≤ z` and a `12`-term `X U` block at
`n, ..., n + 11` satisfying `HasAncestorPropertyAt (n + 6)` and
`2 ^ u' + 2 ^ w' ∉ (Finset.Iic (2 * n - 2)).image binaryTwoUp`, the local algorithm produces the
`24`-term word `V W X U` at `2 * n - 1, ..., 2 * n + 22`, advances the boundary invariant to
`LocalBoundaryAt (2 * n + 22) (d + 6) (d + 7) (z + 16)`, propagates the ancestor property to
`HasAncestorPropertyAt (2 * n + 17)`, and emits valid `V`, `W`, and `X U` input blocks. -/
theorem local_XU_to_VWXU {n t u z b c d e f t' u' v' w' : ℕ} (hn : 7 ≤ n)
    (hbnd : LocalBoundaryAt (2 * n - 2) t u z)
    (hblk : IsXUInputBlockAt n b c d e f t' u' v' w') (hdz : d ≤ z)
    (hnot_uw0 : 2 ^ u' + 2 ^ w' ∉ (Finset.Iic (2 * n - 2)).image binaryTwoUp)
    (hnot_tu : twoPowPair t u ≠ twoPowPair u' w') :
    MatchesAtomWordAt (2 * n - 1) [.V, .W, .X, .U] ∧
      LocalBoundaryAt (2 * n + 22) (d + 6) (d + 7) (z + 16) ∧
      IsVWInputBlockAt (2 * n - 1) t u z b d ∧
      IsVWInputBlockAt (2 * n + 5) c (d + 1) (z + 4) e (d + 2) ∧
      IsXUInputBlockAt (2 * n + 11) f (d + 3) (z + 8) t' (d + 4) u' w' v' (d + 5) := by
  obtain ⟨hvw, ht'u', hv'w', hu'w', hu'v', hw'd, ha6, ha7, ha8, ha9, ha10, ha11, hanc⟩ :=
    isXUInputBlockAt_iff.mp hblk
  obtain ⟨hmatchVW, hbnd10, hblkV, hblkW⟩ := local_six_to_VW (by omega) hbnd hvw (by omega)
  obtain ⟨_, _, hfd3, hd3z8, _, _, _⟩ := localBoundaryAt_iff.mp hbnd10
  have hnot_u'w'10 : 2 ^ u' + 2 ^ w' ∉ (Finset.Iic (2 * n + 10)).image binaryTwoUp := by
    obtain ⟨_, _, _, _, hv1, hv2, hv3, hv4, hv5, hv6⟩ := isVWInputBlockAt_iff.mp hblkV
    obtain ⟨_, _, _, _, hw1, hw2, hw3, hw4, hw5, hw6⟩ := isVWInputBlockAt_iff.mp hblkW
    refine not_mem_Iic_extend_of_step hnot_uw0 fun j hj1 hj2 ↦ ?_
    rw [← twoPowPair_def u' w']
    rcases (by omega : j = 2 * n - 1 ∨ j = 2 * n ∨ j = 2 * n + 1 ∨ j = 2 * n + 2 ∨
      j = 2 * n + 3 ∨ j = 2 * n + 4 ∨ j = 2 * n + 5 ∨ j = 2 * n + 6 ∨ j = 2 * n + 7 ∨
      j = 2 * n + 8 ∨ j = 2 * n + 9 ∨ j = 2 * n + 10) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hv1]; exact hnot_tu
    · rw [show 2 * n = 2 * n - 1 + 1 by omega, hv2]; exact two_pow_ne_twoPowPair hu'w'.ne
    · rw [show 2 * n + 1 = 2 * n - 1 + 2 by omega, hv3]; exact two_pow_ne_twoPowPair hu'w'.ne
    · rw [show 2 * n + 2 = 2 * n - 1 + 3 by omega, hv4]; exact two_pow_ne_twoPowPair hu'w'.ne
    · rw [show 2 * n + 3 = 2 * n - 1 + 4 by omega, hv5]
      intro h; rw [twoPowPair_eq_twoPowPair_iff (by omega : b < d) hu'w'] at h; omega
    · rw [show 2 * n + 4 = 2 * n - 1 + 5 by omega, hv6]; exact two_pow_ne_twoPowPair hu'w'.ne
    · intro h; rw [hw1, twoPowPair_eq_twoPowPair_iff (by omega : c < d + 1) hu'w'] at h; omega
    · rw [show 2 * n + 6 = 2 * n + 5 + 1 by omega, hw2]; exact two_pow_ne_twoPowPair hu'w'.ne
    · rw [show 2 * n + 7 = 2 * n + 5 + 2 by omega, hw3]; exact two_pow_ne_twoPowPair hu'w'.ne
    · rw [show 2 * n + 8 = 2 * n + 5 + 3 by omega, hw4]; exact two_pow_ne_twoPowPair hu'w'.ne
    · rw [show 2 * n + 9 = 2 * n + 5 + 4 by omega, hw5]
      intro h; rw [twoPowPair_eq_twoPowPair_iff (by omega : e < d + 2) hu'w'] at h; omega
    · rw [show 2 * n + 10 = 2 * n + 5 + 5 by omega, hw6]; exact two_pow_ne_twoPowPair hu'w'.ne
  obtain ⟨hatomX, hbnd18, hv13, hv14, hv15, hv16, hv17, hv18, hv19, hv20⟩ :=
    local_XU_step_X hn hbnd10 ht'u' hv'w' hu'w' hu'v' hw'd ha6 ha7 ha8 ha9 hanc hnot_u'w'10
  obtain ⟨hatomU, hbnd22, hanc', hv21, hv22, hv23, hv24⟩ :=
    local_XU_step_U hn hatomX hbnd18 hv'w' hu'w' hw'd ha8 ha9 ha10 ha11 hv19 hv20
  have hmatch : MatchesAtomWordAt (2 * n - 1) [.V, .W, .X, .U] := by
    rw [show ([AtomType.V, .W, .X, .U] : List AtomType) = [.V, .W] ++ [.X, .U] from rfl,
      matchesAtomWordAt_append,
      show 2 * n - 1 + wordTermLength [.V, .W] = 2 * n + 11 by simp; omega]
    refine ⟨hmatchVW, ?_⟩
    rw [matchesAtomWordAt_cons, matchesAtomWordAt_cons, matchesAtomWordAt_nil]
    exact ⟨hatomX, by simpa [show 2 * n + 11 + AtomType.X.termLength = 2 * n + 19 by simp]
      using hatomU, trivial⟩
  have hblkXU : IsXUInputBlockAt (2 * n + 11) f (d + 3) (z + 8) t' (d + 4) u' w' v' (d + 5) :=
    isXUInputBlockAt_iff.mpr ⟨isVWInputBlockAt_iff.mpr ⟨hfd3, hd3z8, by omega, by omega, hv13,
      by simpa [show 2 * n + 11 + 1 = 2 * n + 12 by omega] using hv14,
      by simpa [show 2 * n + 11 + 2 = 2 * n + 13 by omega] using hv15,
      by simpa [show 2 * n + 11 + 3 = 2 * n + 14 by omega] using hv16,
      by simpa [show 2 * n + 11 + 4 = 2 * n + 15 by omega] using hv17,
      by simpa [show 2 * n + 11 + 5 = 2 * n + 16 by omega] using hv18⟩,
      hu'w', by omega, by omega, hv'w'.ne', by omega,
      by simpa [show 2 * n + 11 + 6 = 2 * n + 17 by omega] using hv19,
      by simpa [show 2 * n + 11 + 7 = 2 * n + 18 by omega] using hv20,
      by simpa [show 2 * n + 11 + 8 = 2 * n + 19 by omega] using hv21,
      by simpa [show 2 * n + 11 + 9 = 2 * n + 20 by omega] using hv22,
      by simpa [show 2 * n + 11 + 10 = 2 * n + 21 by omega] using hv23,
      by simpa [show 2 * n + 11 + 11 = 2 * n + 22 by omega] using hv24,
      by simpa [show 2 * n + 11 + 6 = 2 * n + 17 by omega] using hanc'⟩
  exact ⟨hmatch, hbnd22, hblkV, hblkW, hblkXU⟩

end Papers.arxiv_2209_04108.BinaryTwoUp
