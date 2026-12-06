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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2209_04108.BlockSpectra

/-!
# Explicit Atom Spectra (`Section 6`, Theorems 6.1–6.4)

This module formalizes Section 6 of De Vlieger, Scheuerle, Sigrist, Sloane,
and Trump, *The Binary Two-Up Sequence* (`arXiv:2209.04108v1`), giving explicit formulas for every
term (and the immediately following linking term) of atoms of types `U`, `X`, `V`, and `W`, the
recursive fifth-term origin for `W(k, j)`, and the base-`2` log-linear slope bounds of Section 6.5.

## Main declarations

* `BinaryTwoUp.theorem_6_2_atom_U`: **Theorem 6.1 (repaired)** explicit spectrum of
  `U(k)` for `k ≥ 1`, with counterexamples `erratum_thU_counterexample_k1` and
  `erratum_thU_counterexample_k4` to the unamended TeX parameters.
* `BinaryTwoUp.theorem_6_3_atom_X`: **Theorem 6.2 (repaired)** explicit spectrum of
  `X(k)` for `k ≥ 10`, with counterexample `erratum_thX_counterexample` to the `n + 5` and `n + 7`
  exponents in the source TeX.
* `BinaryTwoUp.theorem_6_4_atom_V_zero`, `BinaryTwoUp.theorem_6_4_atom_V_pos`: **Theorem 6.3**
  explicit spectra of `V(k, 0)` and `V(k, j)` (`j > 0`) for `k ≥ 0`.
* `BinaryTwoUp.theorem_6_5_atom_W`, `BinaryTwoUp.theorem_6_5_fifth_term_origin`: **Theorem 6.4**
  explicit spectrum of `W(k, j)` and the recursive fifth-term index origin in
  `X(k + 2)`, `V(k - 2, j / 2)`, or `W(k - 2, j / 2)`.
* `BinaryTwoUp.logb_twoPowPair_bounds`, `BinaryTwoUp.atom_X_sixth_term_log_ratio`,
  `BinaryTwoUp.atom_U_log_slope_bounds`: base-`2` logarithmic bounds explaining the `1/3`,
  `2/3`, and `1/6` log-linear lines of Section 6.5.

## Source correspondence

* Section 6.1 (Theorem 6.1) — `theorem_6_2_atom_U`
* Section 6.2 (Theorem 6.2) — `theorem_6_3_atom_X`
* Section 6.3 (Theorem 6.3) — `theorem_6_4_atom_V_zero`,
  `theorem_6_4_atom_V_pos`
* Section 6.4 (Theorem 6.4) — `theorem_6_5_atom_W`,
  `theorem_6_5_fifth_term_origin`
* Section 6.5 — `logb_twoPowPair_bounds`, `atom_X_sixth_term_log_ratio`,
  `atom_U_log_slope_bounds`
-/

public section

namespace Papers.arxiv_2209_04108.BinaryTwoUp

private theorem binaryTwoUp_succ_of_atomEnd_pair {t a b : ℕ} (hab : a ≠ b)
    (hfree : freeBitsAfter (2 * t) = {a, b}) (hend : IsAtomEnd (2 * t)) :
    binaryTwoUp (2 * t + 1) = 2 ^ a + 2 ^ b := by
  have hcard : (freeBitsAfter (2 * t)).card = 2 := by rw [hfree, Finset.card_pair hab]
  have hsum : (∑ i ∈ freeBitsAfter (2 * t), 2 ^ i) = 2 ^ a + 2 ^ b := by
    rw [hfree, Finset.sum_pair hab]
  have hnot := (isAtomEnd_iff.mp hend).2.2.2
  have hns : IsNewFreeSum (2 * t) (freeBitsAfter (2 * t)) :=
    isNewFreeSum_iff.mpr ⟨by rw [hfree]; simp, Finset.Subset.rfl, hnot⟩
  rw [binaryTwoUp_succ_eq_of_card_freeBitsAfter_eq_two hcard hns, hsum]

private theorem matchesAtomWordAt_rep_vw_xu :
    ∀ {m s : ℕ}, MatchesAtomWordAt s ((List.replicate m [.V, .W]).flatten ++ [.X, .U]) →
      (∀ j < m, IsAtomAt .V (s + 12 * j) ∧ IsAtomAt .W (s + 12 * j + 6)) ∧
        IsAtomAt .X (s + 12 * m) ∧ IsAtomAt .U (s + 12 * m + 8)
  | 0, s, hm => by
    simp only [List.replicate_zero, List.flatten_nil, List.nil_append,
      matchesAtomWordAt_cons, matchesAtomWordAt_nil, and_true, Nat.mul_zero,
      Nat.add_zero] at hm ⊢
    exact ⟨fun j hj ↦ by omega, hm.1, by simpa using hm.2⟩
  | m + 1, s, hm => by
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, matchesAtomWordAt_append] at hm
    have hlen : s + wordTermLength [AtomType.V, .W] = s + 12 := by simp
    rw [hlen] at hm
    have hvw0 : IsAtomAt .V s ∧ IsAtomAt .W (s + 6) := by
      have h1 := hm.1
      rw [matchesAtomWordAt_cons, matchesAtomWordAt_cons, matchesAtomWordAt_nil] at h1
      exact ⟨h1.1, by simpa using h1.2.1⟩
    obtain ⟨hmid, hx, hu⟩ := matchesAtomWordAt_rep_vw_xu hm.2
    refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
    · cases j with
      | zero => simpa using hvw0
      | succ j' =>
        simpa [show s + 12 + 12 * j' = s + 12 * (j' + 1) by omega,
          show s + 12 + 12 * j' + 6 = s + 12 * (j' + 1) + 6 by omega] using hmid j' (by omega)
    · simpa [show s + 12 + 12 * m = s + 12 * (m + 1) by omega] using hx
    · simpa [show s + 12 + 12 * m + 8 = s + 12 * (m + 1) + 8 by omega] using hu

/-! ### Theorem 6.1: Atoms of type `U` -/

/-- **Theorem 6.1 (repaired)**: for every `k ≥ 1`, the atom `U(k)` consists of the
four terms `a(n)` through `a(n + 3)` where `n = 12 * μ(k + 1) - 3`, with
- `a(n) = 2 ^ r + 2 ^ s` where `r = 2 * μ(k + 1) - 1` (`1 ≤ k ≤ 3`) or `r = 4 * μ(k + 1) - 1`
  (`k ≥ 4`), and `s = 7` (`k = 1`), `s = 11` (`k ≥ 2` even), or `s = 15` (`k ≥ 3` odd);
- `a(n + 1) = 2 ^ t`, `a(n + 2) = 2 ^ (t + 1)`, `a(n + 3) = 2 ^ (t + 2)` where
  `t = 8 * μ(k + 1) - 1`;
- the next term after `U(k)` ends is `a(n + 4) = 2 ^ u + 2 ^ v` where `u = 2 * μ(k + 3)` and
  `v = 2 * μ(k + 3) + 1`. -/
theorem theorem_6_2_atom_U {k : ℕ} (hk : 1 ≤ k) :
    let n := 12 * muSeq (k + 1) - 3
    let r := if k ≤ 3 then 2 * muSeq (k + 1) - 1 else 4 * muSeq (k + 1) - 1
    let s := if k = 1 then 7 else if k % 2 = 0 then 11 else 15
    let t := 8 * muSeq (k + 1) - 1
    let u := 2 * muSeq (k + 3)
    let v := 2 * muSeq (k + 3) + 1
    IsAtomAt .U n ∧
      binaryTwoUp n = 2 ^ r + 2 ^ s ∧
      binaryTwoUp (n + 1) = 2 ^ t ∧
      binaryTwoUp (n + 2) = 2 ^ (t + 1) ∧
      binaryTwoUp (n + 3) = 2 ^ (t + 2) ∧
      binaryTwoUp (n + 4) = 2 ^ u + 2 ^ v := by
  dsimp only
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | hk4
  · obtain ⟨hu1, h21, h22, h23, h24, hf24, he24, _⟩ := terms_atom_U_1
    have h25 : binaryTwoUp 25 = 2 ^ 8 + 2 ^ 9 :=
      binaryTwoUp_succ_of_atomEnd_pair (t := 12) (by decide) hf24 he24
    have hmu2 : muSeq (1 + 1) = 2 := by simp [muSeq_initial_values]
    have hmu4 : muSeq (1 + 3) = 4 := by simp [muSeq_initial_values]
    rw [hmu2, hmu4]
    simp only [↓reduceIte, show (1 : ℕ) ≤ 3 by decide, show 12 * 2 - 3 = 21 by decide,
      show 2 * 2 - 1 = 3 by decide, show 8 * 2 - 1 = 15 by decide, show 15 + 1 = 16 by decide,
      show 15 + 2 = 17 by decide, show 2 * 4 = 8 by decide, show 8 + 1 = 9 by decide]
    rw [h21, h22, h23, h24, h25, twoPowPair_def]
    exact ⟨hu1, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨hu1, h33, h34, h35, h36, hf36, he36, _⟩ := terms_atom_U_2
    have h37 : binaryTwoUp 37 = 2 ^ 12 + 2 ^ 13 :=
      binaryTwoUp_succ_of_atomEnd_pair (t := 18) (by decide) hf36 he36
    have hmu3 : muSeq (2 + 1) = 3 := by simp [muSeq_initial_values]
    have hmu5 : muSeq (2 + 3) = 6 := by simp [muSeq_initial_values]
    rw [hmu3, hmu5]
    simp only [↓reduceIte, show (2 : ℕ) ≤ 3 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (2 : ℕ) % 2 = 0 by decide, show 12 * 3 - 3 = 33 by decide,
      show 2 * 3 - 1 = 5 by decide, show 8 * 3 - 1 = 23 by decide, show 23 + 1 = 24 by decide,
      show 23 + 2 = 25 by decide, show 2 * 6 = 12 by decide, show 12 + 1 = 13 by decide]
    rw [h33, h34, h35, h36, h37, twoPowPair_def]
    exact ⟨hu1, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨hu1, h45, h46, h47, h48, hf48, he48, _⟩ := terms_atom_U_3
    have h49 : binaryTwoUp 49 = 2 ^ 16 + 2 ^ 17 :=
      binaryTwoUp_succ_of_atomEnd_pair (t := 24) (by decide) hf48 he48
    have hmu4 : muSeq (3 + 1) = 4 := by simp [muSeq_initial_values]
    have hmu6 : muSeq (3 + 3) = 8 := by simp [muSeq_initial_values]
    rw [hmu4, hmu6]
    simp only [↓reduceIte, show (3 : ℕ) ≤ 3 by decide, show (3 : ℕ) ≠ 1 by decide,
      show ¬((3 : ℕ) % 2 = 0) by decide, show 12 * 4 - 3 = 45 by decide,
      show 2 * 4 - 1 = 7 by decide, show 8 * 4 - 1 = 31 by decide, show 31 + 1 = 32 by decide,
      show 31 + 2 = 33 by decide, show 2 * 8 = 16 by decide, show 16 + 1 = 17 by decide]
    rw [h45, h46, h47, h48, h49, twoPowPair_def]
    exact ⟨hu1, rfl, rfl, rfl, rfl, rfl⟩
  · set B := k / 2
    have hB : 2 ≤ B := by omega
    obtain ⟨hL, hR⟩ := blockSpectra hB
    have hv := isValidRBlock hB
    rw [isValidRBlock_def, isValidHalfBlock_def, isValidHalfBlock_def] at hv
    obtain ⟨hvL, hvR⟩ := hv
    have hnot_le3 : ¬(k ≤ 3) := by omega
    simp only [hnot_le3, ↓reduceIte]
    by_cases hkev : k % 2 = 0
    · have hk_eq : k = (2 * B - 4) + 4 := by omega
      obtain ⟨_, _, _, _, _, t', u', v', w', hXU, hB2, hB3, hB4, hB5⟩ := hL
      rw [XUSpectrumAt_def] at hXU
      have hw'_eq : w' = 8 * (muSeq ((2 * B - 4) + 3) - 1) + 7 := by
        by_cases hB2_eq : B = 2
        · rw [hB2_eq] at hB2 ⊢; obtain ⟨_, _, _, _, hw'⟩ := (hB2 rfl).1 rfl
          have hmu3 : muSeq 3 = 3 := by simp [muSeq_initial_values]
          rw [hw', hmu3]
        · by_cases hB3_eq : B = 3
          · rw [hB3_eq] at hB3 ⊢; obtain ⟨_, _, _, _, hw'⟩ := (hB3 rfl).1 rfl
            have hmu5 : muSeq 5 = 6 := by simp [muSeq_initial_values]
            rw [hw', hmu5]
          · by_cases hB4_eq : B = 4
            · rw [hB4_eq] at hB4 ⊢; obtain ⟨_, _, _, _, hw'⟩ := (hB4 rfl).1 rfl
              have hmu7 : muSeq 7 = 12 := by simp [muSeq_initial_values]
              rw [hw', hmu7]
            · obtain ⟨_, _, _, hw', _, _⟩ := hB5 (by omega); exact hw'
      have hv'_eq : v' = 11 := by
        by_cases hB2_eq : B = 2
        · rw [hB2_eq] at hB2; exact (hB2 rfl).1 rfl |>.2.2.2.1
        · by_cases hB3_eq : B = 3
          · rw [hB3_eq] at hB3; exact (hB3 rfl).1 rfl |>.2.2.2.1
          · by_cases hB4_eq : B = 4
            · rw [hB4_eq] at hB4; exact (hB4 rfl).1 rfl |>.2.2.2.1
            · obtain ⟨_, _, _, _, hv, _⟩ := hB5 (by omega); exact hv (by omega)
      have hmu_k1 : muSeq (k + 1) = 2 * muSeq ((2 * B - 4) + 3) := by
        rw [hk_eq, show (2 * B - 4) + 4 + 1 = ((2 * B - 4) + 3) + 2 by omega]
        exact muSeq_add_two (by omega)
      have hmu_pos : 1 ≤ muSeq ((2 * B - 4) + 3) := by
        rw [show (2 * B - 4) + 3 = 2 * (B - 1) + 1 by omega, muSeq_two_mul_add_one (by omega)]
        have := Nat.one_le_two_pow (n := B - 1 - 1); omega
      have hmu_k3 : muSeq (k + 3) = 2 * muSeq (k + 1) := by
        rw [show k + 3 = (k + 1) + 2 by omega]; exact muSeq_add_two (by omega)
      have hn_eq : 12 * muSeq (k + 1) - 3 = blockRStart B + 12 * (2 ^ (B - 1) - 1) + 8 := by
        rw [blockRStart_def, muSeq_two_mul (by omega), hmu_k1,
          show (2 * B - 4) + 3 = 2 * (B - 1) + 1 by omega, muSeq_two_mul_add_one (by omega),
          show B - 1 - 1 = B - 2 by omega, two_pow_sub_one_mul hB]
        have hpos2 : 1 ≤ 2 ^ (B - 2) := Nat.one_le_two_pow
        have hpow2 : 2 ^ (B - 1) = 2 * 2 ^ (B - 2) := by
          rcases Nat.exists_eq_add_of_le' hB with ⟨r, hr⟩
          rw [hr]; simp [pow_add]; ring
        omega
      obtain ⟨_, _, _, _, _, _, _, _, ha8, ha9, ha10, ha11⟩ := hXU
      have hvR0 := hR.2.1
      have hnext : binaryTwoUp (blockRStart B + 12 * (2 ^ (B - 1) - 1) + 12) =
          2 ^ (2 * muSeq (k + 3)) + 2 ^ (2 * muSeq (k + 3) + 1) := by
        have hv := (isVWInputBlockAt_iff.mp hvR0).2.2.2.2.1
        have hidx : blockRStart B + 12 * 2 ^ (B - 1) =
            blockRStart B + 12 * (2 ^ (B - 1) - 1) + 12 := by
          have := Nat.one_le_two_pow (n := B - 1); omega
        rw [hidx] at hv
        rw [hv, twoPowPair_def, show (2 * B - 3) + 4 = k + 1 by omega, hmu_k3]
        congr 1 <;> ring
      have hatomU : IsAtomAt .U (blockRStart B + 12 * (2 ^ (B - 1) - 1) + 8) :=
        (matchesAtomWordAt_rep_vw_xu hvL.2.2.1).2.2
      simp only [show k ≠ 1 by omega, hkev, ↓reduceIte, hn_eq]
      refine ⟨hatomU, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ha8, twoPowPair_def, hv'_eq, hw'_eq, hmu_k1,
          show 4 * (2 * muSeq ((2 * B - 4) + 3)) - 1 = 8 * (muSeq ((2 * B - 4) + 3) - 1) + 7
            by omega]
        ring
      · rw [ha9, hmu_k1,
          show 8 * (2 * muSeq ((2 * B - 4) + 3)) - 1 =
            16 * (muSeq ((2 * B - 4) + 3) - 1) + 15 by omega]
      · rw [ha10, hmu_k1,
          show 8 * (2 * muSeq ((2 * B - 4) + 3)) - 1 + 1 =
            16 * (muSeq ((2 * B - 4) + 3) - 1) + 16 by omega]
      · rw [ha11, hmu_k1,
          show 8 * (2 * muSeq ((2 * B - 4) + 3)) - 1 + 2 =
            16 * (muSeq ((2 * B - 4) + 3) - 1) + 17 by omega]
      · simpa [show blockRStart B + 12 * (2 ^ (B - 1) - 1) + 8 + 4 =
          blockRStart B + 12 * (2 ^ (B - 1) - 1) + 12 by omega] using hnext
    · have hk_eq : k = (2 * B - 3) + 4 := by omega
      obtain ⟨_, _, _, _, _, t', u', v', w', hXU, hB2, hB3, hB4, hB5⟩ := hR
      rw [XUSpectrumAt_def] at hXU
      have hw'_eq : w' = 8 * (muSeq ((2 * B - 3) + 3) - 1) + 7 := by
        by_cases hB2_eq : B = 2
        · rw [hB2_eq] at hB2 ⊢; obtain ⟨_, _, _, _, hw'⟩ := (hB2 rfl).2 rfl
          have hmu4 : muSeq 4 = 4 := by simp [muSeq_initial_values]
          rw [hw', hmu4]
        · by_cases hB3_eq : B = 3
          · rw [hB3_eq] at hB3 ⊢; obtain ⟨_, _, _, _, hw'⟩ := (hB3 rfl).2 rfl
            have hmu6 : muSeq 6 = 8 := by simp [muSeq_initial_values]
            rw [hw', hmu6]
          · by_cases hB4_eq : B = 4
            · rw [hB4_eq] at hB4 ⊢; obtain ⟨_, _, _, _, hw'⟩ := (hB4 rfl).2 rfl
              have hmu8 : muSeq 8 = 16 := by simp [muSeq_initial_values]
              rw [hw', hmu8]
            · obtain ⟨_, _, _, hw', _, _⟩ := hB5 (by omega); exact hw'
      have hv'_eq : v' = 15 := by
        by_cases hB2_eq : B = 2
        · rw [hB2_eq] at hB2; exact (hB2 rfl).2 rfl |>.2.2.2.1
        · by_cases hB3_eq : B = 3
          · rw [hB3_eq] at hB3; exact (hB3 rfl).2 rfl |>.2.2.2.1
          · by_cases hB4_eq : B = 4
            · rw [hB4_eq] at hB4; exact (hB4 rfl).2 rfl |>.2.2.2.1
            · obtain ⟨_, _, _, _, _, hv⟩ := hB5 (by omega); exact hv (by omega)
      have hmu_k1 : muSeq (k + 1) = 2 * muSeq ((2 * B - 3) + 3) := by
        rw [hk_eq, show (2 * B - 3) + 4 + 1 = ((2 * B - 3) + 3) + 2 by omega]
        exact muSeq_add_two (by omega)
      have hmu_pos : 1 ≤ muSeq ((2 * B - 3) + 3) := by
        rw [show (2 * B - 3) + 3 = 2 * B by omega, muSeq_two_mul (by omega)]
        exact Nat.one_le_two_pow
      have hmu_k3 : muSeq (k + 3) = 2 * muSeq (k + 1) := by
        rw [show k + 3 = (k + 1) + 2 by omega]; exact muSeq_add_two (by omega)
      have hn_eq : 12 * muSeq (k + 1) - 3 =
          blockRStart B + 12 * 2 ^ (B - 1) + 12 * (2 ^ (B - 1) - 1) + 8 := by
        have hpow1 : 2 ^ B = 2 * 2 ^ (B - 1) := two_pow_sub_one_mul hB
        rw [blockRStart_def, muSeq_two_mul (by omega), hmu_k1,
          show (2 * B - 3) + 3 = 2 * B by omega, muSeq_two_mul (by omega)]
        have hpos : 1 ≤ 2 ^ (B - 1) := Nat.one_le_two_pow
        omega
      obtain ⟨_, _, _, _, _, _, _, _, ha8, ha9, ha10, ha11⟩ := hXU
      have hvL_next := (blockSpectra (B := B + 1) (by omega)).1.2.1
      have hnext :
          binaryTwoUp (blockRStart B + 12 * 2 ^ (B - 1) + 12 * (2 ^ (B - 1) - 1) + 12) =
            2 ^ (2 * muSeq (k + 3)) + 2 ^ (2 * muSeq (k + 3) + 1) := by
        have hv := (isVWInputBlockAt_iff.mp hvL_next).2.2.2.2.1
        have hidx : blockRStart (B + 1) =
            blockRStart B + 12 * 2 ^ (B - 1) + 12 * (2 ^ (B - 1) - 1) + 12 := by
          have hpow1 : 2 ^ (B + 1) = 4 * 2 ^ (B - 1) := by
            rw [pow_succ', two_pow_sub_one_mul hB]; ring
          have hpow2 : 2 ^ B = 2 * 2 ^ (B - 1) := two_pow_sub_one_mul hB
          rw [blockRStart_def, blockRStart_def, muSeq_two_mul (by omega), muSeq_two_mul (by omega)]
          have hpos : 1 ≤ 2 ^ (B - 1) := Nat.one_le_two_pow
          omega
        rw [hidx] at hv
        rw [hv, twoPowPair_def, show 2 * (B + 1) - 4 + 4 = k + 1 by omega, hmu_k3]
        congr 1 <;> ring
      have hatomU :
          IsAtomAt .U (blockRStart B + 12 * 2 ^ (B - 1) + 12 * (2 ^ (B - 1) - 1) + 8) :=
        (matchesAtomWordAt_rep_vw_xu hvR.2.2.1).2.2
      simp only [show k ≠ 1 by omega, hkev, ↓reduceIte, hn_eq]
      refine ⟨hatomU, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ha8, twoPowPair_def, hv'_eq, hw'_eq, hmu_k1,
          show 4 * (2 * muSeq ((2 * B - 3) + 3)) - 1 = 8 * (muSeq ((2 * B - 3) + 3) - 1) + 7
            by omega]
        ring
      · rw [ha9, hmu_k1,
          show 8 * (2 * muSeq ((2 * B - 3) + 3)) - 1 =
            16 * (muSeq ((2 * B - 3) + 3) - 1) + 15 by omega]
      · rw [ha10, hmu_k1,
          show 8 * (2 * muSeq ((2 * B - 3) + 3)) - 1 + 1 =
            16 * (muSeq ((2 * B - 3) + 3) - 1) + 16 by omega]
      · rw [ha11, hmu_k1,
          show 8 * (2 * muSeq ((2 * B - 3) + 3)) - 1 + 2 =
            16 * (muSeq ((2 * B - 3) + 3) - 1) + 17 by omega]
      · simpa [show blockRStart B + 12 * 2 ^ (B - 1) + 12 * (2 ^ (B - 1) - 1) + 8 + 4 =
          blockRStart B + 12 * 2 ^ (B - 1) + 12 * (2 ^ (B - 1) - 1) + 12 by omega] using hnext

/-- **Source Erratum Counterexample 1 (Theorem 6.1, `k = 1`, `arXiv:2209.04108v1`)**:
at `k = 1` (`n = 12 * muSeq 2 - 3 = 21`), the unamended Theorem 6.1 formulas give
`a(21) = 2 ^ (2 * muSeq 2 - 1) + 2 ^ 15 = 32776`, `a(23) = a(22) + 1 = 32769`,
`a(24) = a(22) + 2 = 32770`, and `a(25) = 2 ^ (2 * muSeq 4 - 1) + 2 ^ (2 * muSeq 4 + 1) = 640`,
whereas actually `binaryTwoUp 21 = 136`, `binaryTwoUp 23 = 2 ^ 16`, `binaryTwoUp 24 = 2 ^ 17`,
and `binaryTwoUp 25 = 768`. -/
theorem erratum_thU_counterexample_k1 :
    let k := 1
    let n := 12 * muSeq (k + 1) - 3
    n = 21 ∧
      binaryTwoUp n ≠ 2 ^ (2 * muSeq (k + 1) - 1) + 2 ^ 15 ∧
      binaryTwoUp (n + 2) ≠ binaryTwoUp (n + 1) + 1 ∧
      binaryTwoUp (n + 3) ≠ binaryTwoUp (n + 1) + 2 ∧
      binaryTwoUp (n + 4) ≠ 2 ^ (2 * muSeq (k + 3) - 1) + 2 ^ (2 * muSeq (k + 3) + 1) := by
  dsimp only
  have h := theorem_6_2_atom_U (k := 1) le_rfl
  simp only [show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) + 3 = 4 from rfl,
    muSeq_initial_values] at h ⊢
  obtain ⟨_, h21, h22, h23, h24, h25⟩ := h
  rw [h21, h22, h23, h24, h25]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **Source Erratum Counterexample 2 (Theorem 6.1, `k = 4`, `arXiv:2209.04108v1`)**:
at `k = 4` (`n = 12 * muSeq 5 - 3 = 69`), the unamended formula `r = 2 * muSeq (k + 1) - 1 = 11`
would yield `2 ^ 11 + 2 ^ 11 = 4096`, whereas `binaryTwoUp 69 = 2 ^ 23 + 2 ^ 11`
(`r = 4 * muSeq 5 - 1 = 23`). -/
theorem erratum_thU_counterexample_k4 :
    let k := 4
    let n := 12 * muSeq (k + 1) - 3
    n = 69 ∧
      binaryTwoUp n ≠ 2 ^ (2 * muSeq (k + 1) - 1) + 2 ^ 11 ∧
      binaryTwoUp n = 2 ^ (4 * muSeq (k + 1) - 1) + 2 ^ 11 := by
  dsimp only
  have h := theorem_6_2_atom_U (k := 4) (by omega)
  have hmu5 : muSeq (4 + 1) = 6 := by simp [muSeq_initial_values]
  rw [hmu5] at h ⊢
  simp only [show ¬((4 : ℕ) ≤ 3) by decide, show (4 : ℕ) ≠ 1 by decide,
    show (4 : ℕ) % 2 = 0 by decide, ↓reduceIte, show 12 * 6 - 3 = 69 by decide,
    show 2 * 6 - 1 = 11 by decide, show 4 * 6 - 1 = 23 by decide] at h ⊢
  obtain ⟨_, h69, _, _, _, _⟩ := h
  rw [h69]
  refine ⟨trivial, ?_, rfl⟩
  intro heq
  have hpop := congrArg Nat.popcount heq
  rw [← twoPowPair_def, popcount_twoPowPair (by decide : 23 ≠ 11),
    show 2 ^ 11 + 2 ^ 11 = 2 ^ 12 by ring, Nat.popcount_two_pow] at hpop
  omega

/-! ### Theorem 6.2: Atoms of type `X` -/

/-- **Theorem 6.2 (repaired)**: for every `k ≥ 10`, the atom `X(k)` consists of
the eight terms `a(n)` through `a(n + 7)` where `n = 12 * μ(k + 1) - 11` and `x = μ(k - 1) - 1`:
- `a(n) = 2 ^ (4 * x + 2) + 2 ^ (8 * x + 5)`
- `a(n + 1) = 2 ^ (16 * x + 10)`
- `a(n + 2) = 2 ^ (16 * x + 11)`
- `a(n + 3) = 2 ^ (16 * x + 12)`
- `a(n + 4) = 2 ^ x + 2 ^ (8 * x + 6)`
- `a(n + 5) = 2 ^ (16 * x + 13)`
- `a(n + 6) = 2 ^ (2 * x + 1) + 2 ^ (4 * x + 3)`
- `a(n + 7) = 2 ^ (16 * x + 14)`
- the next term after `X(k)` ends is `a(n + 8) = 2 ^ s + 2 ^ (8 * x + 7)` where `s = 11` if `k`
  is even and `s = 15` if `k` is odd. -/
theorem theorem_6_3_atom_X {k : ℕ} (hk : 10 ≤ k) :
    let n := 12 * muSeq (k + 1) - 11
    let x := muSeq (k - 1) - 1
    let s := if k % 2 = 0 then 11 else 15
    IsAtomAt .X n ∧
      binaryTwoUp n = 2 ^ (4 * x + 2) + 2 ^ (8 * x + 5) ∧
      binaryTwoUp (n + 1) = 2 ^ (16 * x + 10) ∧
      binaryTwoUp (n + 2) = 2 ^ (16 * x + 11) ∧
      binaryTwoUp (n + 3) = 2 ^ (16 * x + 12) ∧
      binaryTwoUp (n + 4) = 2 ^ x + 2 ^ (8 * x + 6) ∧
      binaryTwoUp (n + 5) = 2 ^ (16 * x + 13) ∧
      binaryTwoUp (n + 6) = 2 ^ (2 * x + 1) + 2 ^ (4 * x + 3) ∧
      binaryTwoUp (n + 7) = 2 ^ (16 * x + 14) ∧
      binaryTwoUp (n + 8) = 2 ^ s + 2 ^ (8 * x + 7) := by
  dsimp only
  set B := k / 2
  have hB : 5 ≤ B := by omega
  obtain ⟨hL, hR⟩ := blockSpectra (B := B) (by omega)
  have hv := isValidRBlock (k := B) (by omega)
  rw [isValidRBlock_def, isValidHalfBlock_def, isValidHalfBlock_def] at hv
  obtain ⟨hvL, hvR⟩ := hv
  by_cases hkev : k % 2 = 0
  · obtain ⟨_, _, _, _, s₄, t', u', v', w', hXU, _, _, _, hB5⟩ := hL
    rw [XUSpectrumAt_def] at hXU
    obtain ⟨hs₄, ht', hu', hw', hv_even, _⟩ := hB5 hB
    have hv' : v' = 11 := hv_even (by omega)
    have hk_eq : k - 1 = (2 * B - 4) + 3 := by omega
    have hn_eq : 12 * muSeq (k + 1) - 11 = blockRStart B + 12 * (2 ^ (B - 1) - 1) := by
      have hpow1 : 2 ^ B = 2 * 2 ^ (B - 1) := two_pow_sub_one_mul (by omega)
      rw [blockRStart_def, muSeq_two_mul (by omega),
        show k + 1 = 2 * B + 1 by omega, muSeq_two_mul_add_one (by omega)]
      have hpos1 : 1 ≤ 2 ^ (B - 1) := Nat.one_le_two_pow
      omega
    obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, _, _, _⟩ := hXU
    have hatomX : IsAtomAt .X (blockRStart B + 12 * (2 ^ (B - 1) - 1)) :=
      (matchesAtomWordAt_rep_vw_xu hvL.2.2.1).2.1
    simp only [hkev, ↓reduceIte, hn_eq, hk_eq]
    refine ⟨hatomX, ?_, ha1, ha2, ha3, ?_, ha5, ?_, ha7, ?_⟩
    · rw [ha0, twoPowPair_def]
    · rw [ha4, twoPowPair_def, hs₄]
    · rw [ha6, twoPowPair_def, ht', hu']
    · rw [ha8, twoPowPair_def, hv', hw']
  · obtain ⟨_, _, _, _, s₄, t', u', v', w', hXU, _, _, _, hB5⟩ := hR
    rw [XUSpectrumAt_def] at hXU
    obtain ⟨hs₄, ht', hu', hw', _, hv_odd⟩ := hB5 hB
    have hv' : v' = 15 := hv_odd (by omega)
    have hk_eq : k - 1 = (2 * B - 3) + 3 := by omega
    have hn_eq : 12 * muSeq (k + 1) - 11 =
        blockRStart B + 12 * 2 ^ (B - 1) + 12 * (2 ^ (B - 1) - 1) := by
      have hpow1 : 2 ^ B = 2 * 2 ^ (B - 1) := two_pow_sub_one_mul (by omega)
      rw [blockRStart_def, muSeq_two_mul (by omega),
        show k + 1 = 2 * (B + 1) by omega, muSeq_two_mul (by omega), pow_succ']
      have hpos1 : 1 ≤ 2 ^ (B - 1) := Nat.one_le_two_pow
      omega
    obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, _, _, _⟩ := hXU
    have hatomX : IsAtomAt .X (blockRStart B + 12 * 2 ^ (B - 1) + 12 * (2 ^ (B - 1) - 1)) :=
      (matchesAtomWordAt_rep_vw_xu hvR.2.2.1).2.1
    simp only [hkev, ↓reduceIte, hn_eq, hk_eq]
    refine ⟨hatomX, ?_, ha1, ha2, ha3, ?_, ha5, ?_, ha7, ?_⟩
    · rw [ha0, twoPowPair_def]
    · rw [ha4, twoPowPair_def, hs₄]
    · rw [ha6, twoPowPair_def, ht', hu']
    · rw [ha8, twoPowPair_def, hv', hw']

/-- **Source Erratum Counterexample (Theorem 6.2, `k = 10`, `arXiv:2209.04108v1`)**:
at `k = 10` (`n = 565`, `x = 23`), the unamended Theorem 6.2 formulas state
`a(n + 5) = 2 ^ (16 * x + 14) = 2 ^ 382` and `a(n + 7) = 2 ^ (16 * x + 15) = 2 ^ 383`,
whereas `binaryTwoUp 570 = 2 ^ 381` (`16 * x + 13`) and `binaryTwoUp 572 = 2 ^ 382`
(`16 * x + 14`). -/
theorem erratum_thX_counterexample :
    let k := 10
    let n := 12 * muSeq (k + 1) - 11
    let x := muSeq (k - 1) - 1
    n = 565 ∧ x = 23 ∧
      binaryTwoUp (n + 5) ≠ 2 ^ (16 * x + 14) ∧
      binaryTwoUp (n + 7) ≠ 2 ^ (16 * x + 15) := by
  dsimp only
  have h := theorem_6_3_atom_X (k := 10) le_rfl
  have hmu11 : muSeq 11 = 48 := by
    simpa using muSeq_two_mul_add_one (k := 5) (by omega)
  have hmu9 : muSeq 9 = 24 := by
    simpa using muSeq_two_mul_add_one (k := 4) (by omega)
  simp only [show (10 : ℕ) + 1 = 11 from rfl, show (10 : ℕ) - 1 = 9 from rfl,
    hmu11, hmu9] at h ⊢
  rw [show 12 * 48 - 11 = 565 by decide, show 24 - 1 = 23 by decide] at h ⊢
  obtain ⟨_, _, _, _, _, _, h570, _, h572, _⟩ := h
  refine ⟨trivial, trivial, ?_, ?_⟩
  · rw [h570]
    intro heq
    have hlog := congrArg (Nat.log 2) heq
    rw [Nat.log_pow (by decide : 1 < 2), Nat.log_pow (by decide : 1 < 2)] at hlog
    omega
  · rw [h572]
    intro heq
    have hlog := congrArg (Nat.log 2) heq
    rw [Nat.log_pow (by decide : 1 < 2), Nat.log_pow (by decide : 1 < 2)] at hlog
    omega

/-! ### Theorem 6.3: Atoms of type `V` -/

/-- **Theorem 6.3 (case `j = 0`)**: for every `k ≥ 0`, the atom `V(k, 0)` consists
of the six terms `a(n)` through `a(n + 5)` where `n = 12 * μ(k + 4) + 1` and `x = 2 * μ(k + 4)`:
- `a(n) = 2 ^ (2 * x) + 2 ^ (2 * x + 1)`
- `a(n + 1) = 2 ^ (4 * x + 2)`, `a(n + 2) = 2 ^ (4 * x + 3)`, `a(n + 3) = 2 ^ (4 * x + 4)`
- `a(n + 4) = 2 ^ x + 2 ^ (2 * x + 2)`, `a(n + 5) = 2 ^ (4 * x + 5)`
- the next term after `V(k, 0)` ends is `a(n + 6) = 2 ^ (x + 1) + 2 ^ (2 * x + 3)`. -/
theorem theorem_6_4_atom_V_zero (k : ℕ) :
    let n := 12 * muSeq (k + 4) + 1
    let x := 2 * muSeq (k + 4)
    IsAtomAt .V n ∧
      binaryTwoUp n = 2 ^ (2 * x) + 2 ^ (2 * x + 1) ∧
      binaryTwoUp (n + 1) = 2 ^ (4 * x + 2) ∧
      binaryTwoUp (n + 2) = 2 ^ (4 * x + 3) ∧
      binaryTwoUp (n + 3) = 2 ^ (4 * x + 4) ∧
      binaryTwoUp (n + 4) = 2 ^ x + 2 ^ (2 * x + 2) ∧
      binaryTwoUp (n + 5) = 2 ^ (4 * x + 5) ∧
      binaryTwoUp (n + 6) = 2 ^ (x + 1) + 2 ^ (2 * x + 3) := by
  dsimp only
  obtain ⟨B, hB_eq⟩ : ∃ B, B = k / 2 + 2 := ⟨k / 2 + 2, rfl⟩
  have hB : 2 ≤ B := by omega
  have hpowB : 1 ≤ 2 ^ (B - 1) - 1 := by
    have : 2 ≤ 2 ^ (B - 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨hL, hR⟩ := blockSpectra hB
  have hv := isValidRBlock hB
  rw [isValidRBlock_def, isValidHalfBlock_def, isValidHalfBlock_def] at hv
  obtain ⟨hvL, hvR⟩ := hv
  by_cases hkev : k % 2 = 0
  · have hk_eq : k = 2 * B - 4 := by omega
    obtain ⟨_, hV₀, ⟨y₀, hW₀⟩, _, _⟩ := hL
    have hn_eq : 12 * muSeq (k + 4) + 1 = blockRStart B := by
      rw [blockRStart_def, hk_eq, muSeq_even_four_add hB, muSeq_two_mul (by omega)]
    obtain ⟨_, _, _, _, ha0, ha1, ha2, ha3, ha4, ha5⟩ := isVWInputBlockAt_iff.mp hV₀
    obtain ⟨_, _, _, _, ha6, _, _, _, _, _⟩ := isVWInputBlockAt_iff.mp hW₀
    have hatomV : IsAtomAt .V (blockRStart B) := by
      simpa using ((matchesAtomWordAt_rep_vw_xu hvL.2.2.1).1 0 hpowB).1
    rw [hn_eq]
    refine ⟨hatomV, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ha0, twoPowPair_def, ← hk_eq]; congr 1 <;> ring
    · rw [ha1, ← hk_eq]; congr 1; ring
    · rw [ha2, ← hk_eq]; congr 1; ring
    · rw [ha3, ← hk_eq]; congr 1; ring
    · rw [ha4, twoPowPair_def, ← hk_eq]; congr 1; ring
    · rw [ha5, ← hk_eq]; congr 1; ring
    · rw [ha6, twoPowPair_def, ← hk_eq]; congr 1; ring
  · have hk_eq : k = 2 * B - 3 := by omega
    obtain ⟨_, hV₀, ⟨y₀, hW₀⟩, _, _⟩ := hR
    have hn_eq : 12 * muSeq (k + 4) + 1 = blockRStart B + 12 * 2 ^ (B - 1) := by
      have hpow := two_pow_sub_one_mul hB
      rw [blockRStart_def, hk_eq, muSeq_odd_four_add hB, muSeq_two_mul (by omega)]
      omega
    obtain ⟨_, _, _, _, ha0, ha1, ha2, ha3, ha4, ha5⟩ := isVWInputBlockAt_iff.mp hV₀
    obtain ⟨_, _, _, _, ha6, _, _, _, _, _⟩ := isVWInputBlockAt_iff.mp hW₀
    have hatomV : IsAtomAt .V (blockRStart B + 12 * 2 ^ (B - 1)) := by
      simpa using ((matchesAtomWordAt_rep_vw_xu hvR.2.2.1).1 0 hpowB).1
    rw [hn_eq]
    refine ⟨hatomV, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ha0, twoPowPair_def, ← hk_eq]; congr 1 <;> ring
    · rw [ha1, ← hk_eq]; congr 1; ring
    · rw [ha2, ← hk_eq]; congr 1; ring
    · rw [ha3, ← hk_eq]; congr 1; ring
    · rw [ha4, twoPowPair_def, ← hk_eq]; congr 1; ring
    · rw [ha5, ← hk_eq]; congr 1; ring
    · rw [ha6, twoPowPair_def, ← hk_eq]; congr 1; ring

/-- **Theorem 6.3 (case `j > 0`)**: for every `k ≥ 0` and
`1 ≤ j ≤ 2 ^ (k / 2 + 1) - 2`, the atom `V(k, j)` consists of the six terms `a(n)` through
`a(n + 5)` where `n = 12 * μ(k + 4) + 12 * j + 1` and `x = μ(k + 4) + j`:
- `a(n) = 2 ^ (2 * x) + 2 ^ (4 * x + 1)`
- `a(n + 1) = 2 ^ (8 * x + 2)`, `a(n + 2) = 2 ^ (8 * x + 3)`, `a(n + 3) = 2 ^ (8 * x + 4)`
- `a(n + 4) = 2 ^ x + 2 ^ (4 * x + 2)`, `a(n + 5) = 2 ^ (8 * x + 5)`
- the next term after `V(k, j)` ends is `a(n + 6) = 2 ^ (2 * x + 1) + 2 ^ (4 * x + 3)`. -/
theorem theorem_6_4_atom_V_pos {k j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2 ^ (k / 2 + 1) - 2) :
    let n := 12 * muSeq (k + 4) + 12 * j + 1
    let x := muSeq (k + 4) + j
    IsAtomAt .V n ∧
      binaryTwoUp n = 2 ^ (2 * x) + 2 ^ (4 * x + 1) ∧
      binaryTwoUp (n + 1) = 2 ^ (8 * x + 2) ∧
      binaryTwoUp (n + 2) = 2 ^ (8 * x + 3) ∧
      binaryTwoUp (n + 3) = 2 ^ (8 * x + 4) ∧
      binaryTwoUp (n + 4) = 2 ^ x + 2 ^ (4 * x + 2) ∧
      binaryTwoUp (n + 5) = 2 ^ (8 * x + 5) ∧
      binaryTwoUp (n + 6) = 2 ^ (2 * x + 1) + 2 ^ (4 * x + 3) := by
  dsimp only
  obtain ⟨B, hB_eq⟩ : ∃ B, B = k / 2 + 2 := ⟨k / 2 + 2, rfl⟩
  have hB : 2 ≤ B := by omega
  have hjB : j ≤ 2 ^ (B - 1) - 2 := by simpa [show B - 1 = k / 2 + 1 by omega] using hj2
  have hpowB1 : 2 ≤ 2 ^ (B - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hj_lt : j < 2 ^ (B - 1) - 1 := by omega
  obtain ⟨hL, hR⟩ := blockSpectra hB
  have hv := isValidRBlock hB
  rw [isValidRBlock_def, isValidHalfBlock_def, isValidHalfBlock_def] at hv
  obtain ⟨hvL, hvR⟩ := hv
  by_cases hkev : k % 2 = 0
  · have hk_eq : k = 2 * B - 4 := by omega
    obtain ⟨_, _, _, hVW_mid, _⟩ := hL
    obtain ⟨y_j, hV_j, hW_j⟩ := hVW_mid j hj1 hjB
    have hn_eq : 12 * muSeq (k + 4) + 12 * j + 1 = blockRStart B + 12 * j := by
      rw [blockRStart_def, hk_eq, muSeq_even_four_add hB, muSeq_two_mul (by omega)]; omega
    obtain ⟨_, _, _, _, ha0, ha1, ha2, ha3, ha4, ha5⟩ := isVWInputBlockAt_iff.mp hV_j
    obtain ⟨_, _, _, _, ha6, _, _, _, _, _⟩ := isVWInputBlockAt_iff.mp hW_j
    have hatomV : IsAtomAt .V (blockRStart B + 12 * j) :=
      ((matchesAtomWordAt_rep_vw_xu hvL.2.2.1).1 j hj_lt).1
    rw [hn_eq]
    refine ⟨hatomV, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ha0, twoPowPair_def, ← hk_eq]
    · rw [ha1, ← hk_eq]
    · rw [ha2, ← hk_eq]
    · rw [ha3, ← hk_eq]
    · rw [ha4, twoPowPair_def, ← hk_eq]
    · rw [ha5, ← hk_eq]
    · rw [ha6, twoPowPair_def, ← hk_eq,
        show 2 * muSeq (k + 4) + 2 * j + 1 = 2 * (muSeq (k + 4) + j) + 1 by omega,
        show 4 * muSeq (k + 4) + 4 * j + 3 = 4 * (muSeq (k + 4) + j) + 3 by omega]
  · have hk_eq : k = 2 * B - 3 := by omega
    obtain ⟨_, _, _, hVW_mid, _⟩ := hR
    obtain ⟨y_j, hV_j, hW_j⟩ := hVW_mid j hj1 hjB
    have hn_eq : 12 * muSeq (k + 4) + 12 * j + 1 =
        blockRStart B + 12 * 2 ^ (B - 1) + 12 * j := by
      have hpow := two_pow_sub_one_mul hB
      rw [blockRStart_def, hk_eq, muSeq_odd_four_add hB, muSeq_two_mul (by omega)]
      omega
    obtain ⟨_, _, _, _, ha0, ha1, ha2, ha3, ha4, ha5⟩ := isVWInputBlockAt_iff.mp hV_j
    obtain ⟨_, _, _, _, ha6, _, _, _, _, _⟩ := isVWInputBlockAt_iff.mp hW_j
    have hatomV : IsAtomAt .V (blockRStart B + 12 * 2 ^ (B - 1) + 12 * j) :=
      ((matchesAtomWordAt_rep_vw_xu hvR.2.2.1).1 j hj_lt).1
    rw [hn_eq]
    refine ⟨hatomV, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ha0, twoPowPair_def, ← hk_eq]
    · rw [ha1, ← hk_eq]
    · rw [ha2, ← hk_eq]
    · rw [ha3, ← hk_eq]
    · rw [ha4, twoPowPair_def, ← hk_eq]
    · rw [ha5, ← hk_eq]
    · rw [ha6, twoPowPair_def, ← hk_eq,
        show 2 * muSeq (k + 4) + 2 * j + 1 = 2 * (muSeq (k + 4) + j) + 1 by omega,
        show 4 * muSeq (k + 4) + 4 * j + 3 = 4 * (muSeq (k + 4) + j) + 3 by omega]

/-! ### Theorem 6.4: Atoms of type `W` and fifth-term recursion -/

private theorem muSeq_two : muSeq 2 = 2 := by
  simpa using muSeq_two_mul (k := 1) (by decide)

private theorem muSeq_three : muSeq 3 = 3 := by
  simpa using muSeq_two_mul_add_one (k := 1) (by decide)

private theorem muSeq_four : muSeq 4 = 4 := by
  simpa using muSeq_two_mul (k := 2) (by decide)

private theorem muSeq_five : muSeq 5 = 6 := by
  simpa using muSeq_two_mul_add_one (k := 2) (by decide)

private theorem muSeq_six : muSeq 6 = 8 := by
  simpa using muSeq_two_mul (k := 3) (by decide)

private theorem muSeq_seven : muSeq 7 = 12 := by
  simpa using muSeq_two_mul_add_one (k := 3) (by decide)

private theorem muSeq_eight : muSeq 8 = 16 := by
  simpa using muSeq_two_mul (k := 4) (by decide)

private theorem atom_X_fifth_term_even {r : ℕ} (hr : 4 ≤ r) (hrev : r % 2 = 0) :
    let m := (12 * muSeq (r + 1) - 11) + 4
    let x := 8 * (muSeq (r - 1) - 1) + 6
    ∃ y < x, binaryTwoUp m = 2 ^ y + 2 ^ x := by
  dsimp only
  set B := r / 2
  have hB2 : 2 ≤ B := by omega
  obtain ⟨hL, _⟩ := blockSpectra hB2
  obtain ⟨_, _, _, _, s₄, _, _, _, _, hXU, hB2_c, hB3_c, hB4_c, hB5_c⟩ := hL
  have ha4 := hXU.2.2.2.2.1
  have hidx : blockRStart B + 12 * (2 ^ (B - 1) - 1) + 4 = 12 * muSeq (r + 1) - 11 + 4 := by
    have hpow := two_pow_sub_one_mul hB2
    rw [blockRStart_def, muSeq_two_mul (by omega),
      show r + 1 = 2 * B + 1 by omega, muSeq_two_mul_add_one (by omega)]
    have hpos : 1 ≤ 2 ^ (B - 1) := Nat.one_le_two_pow
    omega
  rw [hidx] at ha4
  rw [show (2 * B - 4) + 3 = r - 1 by omega] at ha4 hB5_c
  have hmu_pos : 1 ≤ muSeq (r - 1) := muSeq_pos (r - 1)
  have hs4_lt : s₄ < 8 * (muSeq (r - 1) - 1) + 6 := by
    by_cases hB_eq2 : B = 2
    · obtain ⟨hs4_eq, _⟩ := (hB2_c hB_eq2).1 (by omega)
      have hmu3 : muSeq (r - 1) = 3 := by rw [show r - 1 = 3 by omega]; exact muSeq_three
      rw [hs4_eq, hmu3]; decide
    · by_cases hB_eq3 : B = 3
      · obtain ⟨hs4_eq, _⟩ := (hB3_c hB_eq3).1 (by omega)
        have hmu5 : muSeq (r - 1) = 6 := by rw [show r - 1 = 5 by omega]; exact muSeq_five
        rw [hs4_eq, hmu5]; decide
      · by_cases hB_eq4 : B = 4
        · obtain ⟨hs4_eq, _⟩ := (hB4_c hB_eq4).1 (by omega)
          have hmu7 : muSeq (r - 1) = 12 := by rw [show r - 1 = 7 by omega]; exact muSeq_seven
          rw [hs4_eq, hmu7]; decide
        · obtain ⟨hs4_eq, _⟩ := hB5_c (by omega); omega
  exact ⟨s₄, hs4_lt, ha4.trans (twoPowPair_def _ _)⟩

private theorem atom_X_fifth_term_odd {r : ℕ} (hr : 4 ≤ r) (hrodd : r % 2 = 1) :
    let m := (12 * muSeq (r + 1) - 11) + 4
    let x := 8 * (muSeq (r - 1) - 1) + 6
    ∃ y < x, binaryTwoUp m = 2 ^ y + 2 ^ x := by
  dsimp only
  set B := r / 2
  have hB2 : 2 ≤ B := by omega
  obtain ⟨_, hR⟩ := blockSpectra hB2
  obtain ⟨_, _, _, _, s₄, _, _, _, _, hXU, hB2_c, hB3_c, hB4_c, hB5_c⟩ := hR
  have ha4 := hXU.2.2.2.2.1
  have hidx : blockRStart B + 12 * 2 ^ (B - 1) + 12 * (2 ^ (B - 1) - 1) + 4 =
      12 * muSeq (r + 1) - 11 + 4 := by
    have hpow := two_pow_sub_one_mul hB2
    rw [blockRStart_def, muSeq_two_mul (by omega),
      show r + 1 = 2 * (B + 1) by omega, muSeq_two_mul (by omega), pow_succ']
    have hpos : 1 ≤ 2 ^ (B - 1) := Nat.one_le_two_pow
    omega
  rw [hidx] at ha4
  rw [show (2 * B - 3) + 3 = r - 1 by omega] at ha4 hB5_c
  have hmu_pos : 1 ≤ muSeq (r - 1) := muSeq_pos (r - 1)
  have hs4_lt : s₄ < 8 * (muSeq (r - 1) - 1) + 6 := by
    by_cases hB_eq2 : B = 2
    · obtain ⟨hs4_eq, _⟩ := (hB2_c hB_eq2).2 (by omega)
      have hmu4 : muSeq (r - 1) = 4 := by rw [show r - 1 = 4 by omega]; exact muSeq_four
      rw [hs4_eq, hmu4]; decide
    · by_cases hB_eq3 : B = 3
      · obtain ⟨hs4_eq, _⟩ := (hB3_c hB_eq3).2 (by omega)
        have hmu6 : muSeq (r - 1) = 8 := by rw [show r - 1 = 6 by omega]; exact muSeq_six
        rw [hs4_eq, hmu6]; decide
      · by_cases hB_eq4 : B = 4
        · obtain ⟨hs4_eq, _⟩ := (hB4_c hB_eq4).2 (by omega)
          have hmu8 : muSeq (r - 1) = 16 := by rw [show r - 1 = 8 by omega]; exact muSeq_eight
          rw [hs4_eq, hmu8]; decide
        · obtain ⟨hs4_eq, _⟩ := hB5_c (by omega); omega
  exact ⟨s₄, hs4_lt, ha4.trans (twoPowPair_def _ _)⟩

private theorem atom_X_fifth_term {r : ℕ} (hr : 4 ≤ r) :
    let m := (12 * muSeq (r + 1) - 11) + 4
    let x := 8 * (muSeq (r - 1) - 1) + 6
    ∃ y < x, binaryTwoUp m = 2 ^ y + 2 ^ x := by
  by_cases hrev : r % 2 = 0
  · exact atom_X_fifth_term_even hr hrev
  · exact atom_X_fifth_term_odd hr (by omega)

/-- **Fifth-Term Origin of `W(k, j)` (Section 6.4)**: for `k ≥ 0` and
`0 ≤ j ≤ 2 ^ (k / 2 + 1) - 2`, let `n = 12 * μ(k + 4) + 12 * j + 7` and `m = (n + 3) / 2`.
- If `j = 2 ^ (k / 2 + 1) - 2`, then `m = (12 * μ((k + 2) + 1) - 11) + 4` is the fifth term
  index of `X(k + 2)`.
- If `j < 2 ^ (k / 2 + 1) - 2` and `j` is even, then `k ≥ 2` and
  `m = (12 * μ((k - 2) + 4) + 12 * (j / 2) + 1) + 4` is the fifth term index of `V(k - 2, j / 2)`.
- If `j < 2 ^ (k / 2 + 1) - 2` and `j` is odd, then `k ≥ 2` and
  `m = (12 * μ((k - 2) + 4) + 12 * (j / 2) + 7) + 4` is the fifth term index of
  `W(k - 2, j / 2)`. -/
theorem theorem_6_5_fifth_term_origin {k j : ℕ} (hj : j ≤ 2 ^ (k / 2 + 1) - 2) :
    let n := 12 * muSeq (k + 4) + 12 * j + 7
    let m := (n + 3) / 2
    (j = 2 ^ (k / 2 + 1) - 2 → m = (12 * muSeq ((k + 2) + 1) - 11) + 4) ∧
      (j < 2 ^ (k / 2 + 1) - 2 → j % 2 = 0 →
        2 ≤ k ∧ m = (12 * muSeq ((k - 2) + 4) + 12 * (j / 2) + 1) + 4) ∧
      (j < 2 ^ (k / 2 + 1) - 2 → j % 2 = 1 →
        2 ≤ k ∧ m = (12 * muSeq ((k - 2) + 4) + 12 * (j / 2) + 7) + 4) := by
  dsimp only
  have hmu_step : muSeq (k + 4) = 2 * muSeq (k + 2) := by
    rw [show k + 4 = (k + 2) + 2 by omega]; exact muSeq_add_two (by omega)
  have hmu_pos : 1 ≤ muSeq (k + 2) := muSeq_pos (k + 2)
  refine ⟨fun hj_max ↦ ?_, fun hj_lt hev ↦ ?_, fun hj_lt hodd ↦ ?_⟩
  · have hpow : 2 ≤ 2 ^ (k / 2 + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (k / 2 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hj_max, hmu_step]
    by_cases hk0 : k = 0
    · subst hk0; simp [muSeq_two, muSeq_three]
    · by_cases hkev : k % 2 = 0
      · rw [show (k + 2) + 1 = 2 * (k / 2 + 1) + 1 by omega,
          show k + 2 = 2 * (k / 2 + 1) by omega, muSeq_two_mul (by omega),
          muSeq_two_mul_add_one (by omega), show k / 2 + 1 - 1 = k / 2 by omega, pow_succ']
        have hpos : 1 ≤ 2 ^ (k / 2) := Nat.one_le_two_pow
        omega
      · rw [show (k + 2) + 1 = 2 * (k / 2 + 2) by omega,
          show k + 2 = 2 * (k / 2 + 1) + 1 by omega, muSeq_two_mul_add_one (by omega),
          muSeq_two_mul (by omega), show k / 2 + 1 - 1 = k / 2 by omega,
          show k / 2 + 2 = (k / 2) + 1 + 1 by omega, pow_succ', pow_succ']
        have hpos : 1 ≤ 2 ^ (k / 2) := Nat.one_le_two_pow
        omega
  · have hk2 : 2 ≤ k := by
      by_contra hlt
      have : k / 2 + 1 = 1 := by omega
      rw [this] at hj_lt; simp at hj_lt
    rw [show (k - 2) + 4 = k + 2 by omega, hmu_step]; omega
  · have hk2 : 2 ≤ k := by
      by_contra hlt
      have : k / 2 + 1 = 1 := by omega
      rw [this] at hj_lt; simp at hj_lt
    rw [show (k - 2) + 4 = k + 2 by omega, hmu_step]; omega

private theorem equivBitIndices_subset_freeBitsAfter_of_pair {t a b : ℕ} (hab : a ≠ b)
    (hval : binaryTwoUp (2 * t + 1) = twoPowPair a b) :
    ({a, b} : Finset ℕ) ⊆ freeBitsAfter (2 * t) := by
  intro e he
  rw [freeBitsAfter_def, Finset.mem_sdiff]
  refine ⟨?_, ?_⟩
  · by_contra hnot
    have hadm : IsStepAdmissible binaryTwoUp (2 * t + 1) (2 ^ e) := by
      rw [isStepAdmissible_iff]
      refine ⟨fun k hk ↦ ?_, fun k hklo hkhi ↦ ?_⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk1
        · rw [binaryTwoUp_zero]; exact (Nat.two_pow_pos e).ne'
        · intro heq
          exact hnot (mem_usedBitsUpTo.mpr
            ⟨k, hk1, by omega, by rw [← heq]; exact Nat.testBit_two_pow_self⟩)
      · rw [binPerp_def]; intro c
        by_cases hce : c = e
        · subst hce
          cases hkc : (binaryTwoUp k).testBit c
          · exact Or.inr rfl
          · exact absurd (mem_usedBitsUpTo.mpr ⟨k, by omega, by omega, hkc⟩) hnot
        · exact Or.inl (by simp [Ne.symm hce])
    have hmin := binaryTwoUp_le_of_isStepAdmissible hadm
    rw [hval, twoPowPair_def] at hmin
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    have ha := Nat.one_le_two_pow (n := a)
    have hb := Nat.one_le_two_pow (n := b)
    rcases he with rfl | rfl <;> omega
  · intro hblk
    rcases mem_blockedBitsBefore.mp hblk with ⟨k, hklo, hkhi, hkb⟩
    have hperp := binaryTwoUp_perp (n := 2 * t + 1) (k := k) (by omega) (by omega)
    rw [binPerp_def] at hperp
    have hbit : (binaryTwoUp (2 * t + 1)).testBit e = true := by
      have : e ∈ Finset.equivBitIndices (binaryTwoUp (2 * t + 1)) := by
        rw [hval, equivBitIndices_twoPowPair hab]; exact he
      simpa [Finset.equivBitIndices_apply] using this
    rcases hperp e with h1 | h2
    · exact Bool.false_ne_true (h1.symm.trans hbit)
    · exact Bool.false_ne_true (h2.symm.trans hkb)

private theorem w_atom_fifth_term_y_eq {n_w x y y_m : ℕ}
    (hodd : n_w % 2 = 1) (hx_pos : 1 ≤ x) (hyx2 : y < 2 * x) (hym_x : y_m < x)
    (hend_prev : IsAtomEnd (n_w - 1))
    (hatomW : IsAtomAt .W n_w)
    (ha0 : binaryTwoUp n_w = twoPowPair (x - 1) (2 * x - 1))
    (ha1 : binaryTwoUp (n_w + 1) = 2 ^ (4 * x - 2))
    (ha2 : binaryTwoUp (n_w + 2) = 2 ^ (4 * x - 1))
    (ha3 : binaryTwoUp (n_w + 3) = 2 ^ (4 * x))
    (ha4 : binaryTwoUp (n_w + 4) = twoPowPair y (2 * x))
    (hm : binaryTwoUp ((n_w + 3) / 2) = 2 ^ x + 2 ^ y_m) :
    y = y_m := by
  have hnw_ge3 : 3 ≤ n_w := by
    by_contra hlt
    obtain rfl : n_w = 1 := by omega
    rw [binaryTwoUp_one, twoPowPair_def] at ha0
    have h1 := Nat.one_le_two_pow (n := x - 1)
    have h2 := Nat.one_le_two_pow (n := 2 * x - 1)
    omega
  set t₀ := (n_w - 1) / 2
  have hn_eq0 : n_w - 1 = 2 * t₀ := by omega
  have hn_eq1 : n_w = 2 * t₀ + 1 := by omega
  have hsub0 : ({x - 1, 2 * x - 1} : Finset ℕ) ⊆ freeBitsAfter (2 * t₀) :=
    equivBitIndices_subset_freeBitsAfter_of_pair (by omega) (hn_eq1 ▸ ha0)
  have hcard0 : (freeBitsAfter (2 * t₀)).card = 2 := by
    rw [← hn_eq0]; exact (isAtomEnd_iff.mp hend_prev).2.2.1
  have hfree0 : freeBitsAfter (2 * t₀) = {x - 1, 2 * x - 1} :=
    (Finset.eq_of_subset_of_card_le hsub0 (by
      rw [hcard0, Finset.card_pair (by omega : x - 1 ≠ 2 * x - 1)])).symm
  have hsub_nw : Finset.equivBitIndices (binaryTwoUp (2 * t₀ + 1)) ⊆ freeBitsAfter (2 * t₀) := by
    rw [← hn_eq1, ha0, equivBitIndices_twoPowPair (by omega)]
    exact hsub0
  have hfree_nw : freeBitsAfter n_w = ∅ := by
    rw [hn_eq1, freeBitsAfter_two_mul_add_one_of_subset hsub_nw, hfree0, ← hn_eq1, ha0,
      equivBitIndices_twoPowPair (by omega), Finset.sdiff_self]
  set m := (n_w + 3) / 2
  have hm_eq : n_w + 3 = 2 * m := by omega
  have hnw1_eq : n_w + 1 = 2 * (m - 1) := by omega
  have hnw2_eq : n_w + 2 = 2 * (m - 1) + 1 := by omega
  have hnext_nw : nextExp n_w = 4 * x - 2 := by
    have hp := binaryTwoUp_eq_two_pow_nextExp_of_popcount_eq_one (n := n_w)
      (by rw [ha1, Nat.popcount_two_pow])
    rw [ha1] at hp
    exact Nat.pow_right_injective (by decide : 1 < 2) hp.symm
  have hfree_nw1 : freeBitsAfter (n_w + 1) = Finset.equivBitIndices (binaryTwoUp (m - 1)) := by
    have hstep := freeBitsAfter_two_mul_of_two_pow (t := m - 1) (by omega)
      (by rw [← hnw1_eq, Nat.add_sub_cancel, hnext_nw]; exact ha1)
    rw [← hnw1_eq, Nat.add_sub_cancel, hfree_nw, Finset.empty_union] at hstep
    exact hstep
  have hpop_m1 : (binaryTwoUp (m - 1)).popcount = 1 := by
    have hcode := (isAtomAt_iff.mp hatomW).2.2.1
    have hstep0 : stepLogEntries n_w = [.added 2] := by
      rw [stepLogEntries_def, ite_eq_right (by omega), ha0, popcount_twoPowPair (by omega)]
    have hstep1 : stepLogEntries (n_w + 1) =
        [.added (binaryTwoUp (n_w + 1)).popcount,
          .freed (binaryTwoUp ((n_w + 1) / 2)).popcount] := by
      rw [stepLogEntries_def, ite_eq_left (by omega)]
    rw [AtomType.code_W, AtomType.termLength_W, segmentLogCode_def,
      listIcc_eq_cons, List.flatMap_cons,
      listIcc_eq_cons, List.flatMap_cons, hstep0, hstep1, ha1,
      Nat.popcount_two_pow, show (n_w + 1) / 2 = m - 1 by omega] at hcode
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hcode
      exact LogEntry.freed.inj hcode.2.2.1
    · omega
    · omega
  have hcard_nw1 : (freeBitsAfter (n_w + 1)).card = 1 := by
    rw [hfree_nw1, ← Nat.popcount_def, hpop_m1]
  obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp hcard_nw1
  have hnext_nw1 : nextExp (n_w + 1) = 4 * x - 1 := by
    have hp := binaryTwoUp_eq_two_pow_nextExp_of_popcount_eq_one (n := n_w + 1)
      (by rw [ha2, Nat.popcount_two_pow])
    rw [ha2] at hp
    exact Nat.pow_right_injective (by decide : 1 < 2) hp.symm
  have hfree_nw2 : freeBitsAfter (n_w + 2) = {b₀} := by
    have hstep := freeBitsAfter_two_mul_add_one_of_two_pow (t := m - 1)
      (by rw [← hnw2_eq, show 2 * (m - 1) = n_w + 1 by omega, hnext_nw1]; exact ha2)
    rw [← hnw2_eq, show 2 * (m - 1) = n_w + 1 by omega, hb₀] at hstep
    exact hstep
  have hnext_nw2 : nextExp (n_w + 2) = 4 * x := by
    have hp := binaryTwoUp_eq_two_pow_nextExp_of_popcount_eq_one (n := n_w + 2)
      (by rw [ha3, Nat.popcount_two_pow])
    rw [ha3] at hp
    exact Nat.pow_right_injective (by decide : 1 < 2) hp.symm
  have hfree_2m : freeBitsAfter (2 * m) = {b₀} ∪ {y_m, x} := by
    have hstep := freeBitsAfter_two_mul_of_two_pow (t := m) (by omega)
      (by rw [← hm_eq, show n_w + 3 - 1 = n_w + 2 by omega, hnext_nw2]; exact ha3)
    rw [← hm_eq, show n_w + 3 - 1 = n_w + 2 by omega, hfree_nw2, hm, ← twoPowPair_def,
      equivBitIndices_twoPowPair (by omega : x ≠ y_m), Finset.pair_comm] at hstep
    rwa [hm_eq] at hstep
  have hsub_2m : ({y, 2 * x} : Finset ℕ) ⊆ {b₀} ∪ {y_m, x} := by
    rw [← hfree_2m]
    exact equivBitIndices_subset_freeBitsAfter_of_pair (by omega) (by rw [← hm_eq]; exact ha4)
  have h2x_mem : 2 * x ∈ ({b₀} ∪ {y_m, x} : Finset ℕ) := hsub_2m (by simp)
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at h2x_mem
  have hb₀_eq : b₀ = 2 * x := by omega
  have hy_mem : y ∈ ({b₀} ∪ {y_m, x} : Finset ℕ) := hsub_2m (by simp)
  simp only [hb₀_eq, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hy_mem
  have hbits_m1 : Finset.equivBitIndices (binaryTwoUp (m - 1)) = {2 * x} := by
    rw [← hfree_nw1, hb₀, hb₀_eq]
  have hbm1 : binaryTwoUp (m - 1) = 2 ^ (2 * x) :=
    Finset.equivBitIndices.injective (by rw [hbits_m1]; ext; simp)
  have hclear_2x : ∀ j, 2 * (m - 1) < j → j ≤ 2 * m → (binaryTwoUp j).testBit (2 * x) = false := by
    intro j hj1 hj2
    rcases (by omega : j = n_w + 2 ∨ j = n_w + 3) with rfl | rfl
    · rw [ha2, Nat.testBit_two_pow]; simp; omega
    · rw [ha3, Nat.testBit_two_pow]; simp; omega
  have hadm_ym : IsStepAdmissible binaryTwoUp (2 * m + 1) (2 ^ y_m + 2 ^ (2 * x)) := by
    rw [isStepAdmissible_iff]
    refine ⟨fun i hi ↦
      ne_binaryTwoUp_of_two_pow_freed hbm1 (by omega : y_m ≠ 2 * x) hclear_2x (by omega),
      fun k hklo hkhi ↦ ?_⟩
    rw [binPerp_def]; intro c
    by_cases hc : c = y_m ∨ c = 2 * x
    · right
      have hc_free : c ∈ freeBitsAfter (2 * m) := by
        rw [hfree_2m, hb₀_eq]; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        rcases hc with rfl | rfl <;> tauto
      have hc_nblk := (Finset.mem_sdiff.mp (freeBitsAfter_def (2 * m) ▸ hc_free)).2
      cases hkc : (binaryTwoUp k).testBit c
      · rfl
      · exact absurd (mem_blockedBitsBefore.mpr ⟨k, hklo, hkhi, hkc⟩) hc_nblk
    · left
      rw [← Finset.sum_pair (by omega : y_m ≠ 2 * x), Nat.testBit_sum_two_pow]
      simp [hc]
  have hle_ym : binaryTwoUp (n_w + 4) ≤ 2 ^ y_m + 2 ^ (2 * x) := by
    rw [show n_w + 4 = 2 * m + 1 by omega]
    exact binaryTwoUp_le_of_isStepAdmissible hadm_ym
  rw [ha4, twoPowPair_def] at hle_ym
  have hy_ne_x : y ≠ x := by
    intro hyx
    subst hyx
    have hpow_lt : 2 ^ y_m < 2 ^ y := Nat.pow_lt_pow_right (by decide : 1 < 2) hym_x
    omega
  omega

private def AtomWSpec (k j : ℕ) : Prop :=
  let n := 12 * muSeq (k + 4) + 12 * j + 7
  let m := (n + 3) / 2
  let x := 2 * muSeq (k + 4) + 2 * j + 2
  IsAtomAt .W n ∧
    ∃ y < x,
      binaryTwoUp m = 2 ^ x + 2 ^ y ∧
      binaryTwoUp n = 2 ^ (x - 1) + 2 ^ (2 * x - 1) ∧
      binaryTwoUp (n + 1) = 2 ^ (4 * x - 2) ∧
      binaryTwoUp (n + 2) = 2 ^ (4 * x - 1) ∧
      binaryTwoUp (n + 3) = 2 ^ (4 * x) ∧
      binaryTwoUp (n + 4) = 2 ^ y + 2 ^ (2 * x) ∧
      binaryTwoUp (n + 5) = 2 ^ (4 * x + 1) ∧
      binaryTwoUp (n + 6) = 2 ^ x + 2 ^ (2 * x + 1)

private theorem theorem_6_5_atom_W_fifth_term {k j : ℕ} (hj : j ≤ 2 ^ (k / 2 + 1) - 2)
    (ih : ∀ k' < k, ∀ j' ≤ 2 ^ (k' / 2 + 1) - 2, AtomWSpec k' j') :
    ∃ y < 2 * muSeq (k + 4) + 2 * j + 2,
      binaryTwoUp ((12 * muSeq (k + 4) + 12 * j + 7 + 3) / 2) =
        2 ^ (2 * muSeq (k + 4) + 2 * j + 2) + 2 ^ y := by
  have hmu_step : muSeq (k + 4) = 2 * muSeq (k + 2) := by
    rw [show k + 4 = (k + 2) + 2 by omega]; exact muSeq_add_two (by omega)
  obtain ⟨h_max, h_even, h_odd⟩ := theorem_6_5_fifth_term_origin hj
  by_cases hj_max : j = 2 ^ (k / 2 + 1) - 2
  · rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
    · obtain rfl : j = 0 := by simpa using hj_max
      refine ⟨0, ?_, ?_⟩
      · rw [muSeq_four]; decide
      · rw [muSeq_four, show (12 * 4 + 12 * 0 + 7 + 3) / 2 = 29 by decide,
          show 2 * 4 + 2 * 0 + 2 = 10 by decide, binaryTwoUp_29, twoPowPair_def, add_comm]
    · obtain rfl : j = 0 := by simpa using hj_max
      refine ⟨2, ?_, ?_⟩
      · rw [muSeq_five]; decide
      · rw [muSeq_five, show (12 * 6 + 12 * 0 + 7 + 3) / 2 = 41 by decide,
          show 2 * 6 + 2 * 0 + 2 = 14 by decide, binaryTwoUp_41, twoPowPair_def, add_comm]
    · rw [h_max hj_max]
      have hx5 := atom_X_fifth_term (r := k + 2) (by omega)
      dsimp only at hx5
      obtain ⟨y₅, hy₅_lt, hx5_eq⟩ := hx5
      have hx_eq : 8 * (muSeq ((k + 2) - 1) - 1) + 6 = 2 * muSeq (k + 4) + 2 * j + 2 := by
        rw [show (k + 2) - 1 = k + 1 by omega, hj_max, hmu_step]
        by_cases hkev : k % 2 = 0
        · rw [show k + 2 = 2 * (k / 2 + 1) by omega,
            show k + 1 = 2 * (k / 2) + 1 by omega,
            muSeq_two_mul (by omega), muSeq_two_mul_add_one (by omega)]
          have hpow1 : 2 ^ (k / 2 + 1) = 4 * 2 ^ (k / 2 - 1) := by
            rw [show k / 2 + 1 = (k / 2 - 1) + 2 by omega, pow_add]; ring
          have hpow2 : 2 ^ (k / 2) = 2 * 2 ^ (k / 2 - 1) := by
            conv_lhs => rw [show k / 2 = (k / 2 - 1) + 1 by omega]
            rw [pow_succ']
          have hpos : 1 ≤ 2 ^ (k / 2 - 1) := Nat.one_le_two_pow
          omega
        · rw [show k + 2 = 2 * (k / 2 + 1) + 1 by omega,
            show k + 1 = 2 * (k / 2 + 1) by omega,
            muSeq_two_mul_add_one (by omega), muSeq_two_mul (by omega),
            show k / 2 + 1 - 1 = k / 2 by omega, pow_succ']
          have hpos : 1 ≤ 2 ^ (k / 2) := Nat.one_le_two_pow
          omega
      refine ⟨y₅, by omega, ?_⟩
      rw [hx5_eq, hx_eq, add_comm]
  · by_cases hev : j % 2 = 0
    · obtain ⟨hk2, hm_eq⟩ := h_even (by omega) hev
      rw [hm_eq]
      by_cases hj0 : j = 0
      · subst hj0
        have hv0 := theorem_6_4_atom_V_zero (k - 2)
        dsimp only at hv0
        have hx_eq : 2 * (2 * muSeq ((k - 2) + 4)) + 2 = 2 * muSeq (k + 4) + 2 * 0 + 2 := by
          rw [show (k - 2) + 4 = k + 2 by omega, hmu_step]
        refine ⟨2 * muSeq ((k - 2) + 4), by omega, ?_⟩
        rw [hv0.2.2.2.2.2.1, hx_eq, add_comm]
      · have hjp1 : 1 ≤ j / 2 := by omega
        have hjp2 : j / 2 ≤ 2 ^ ((k - 2) / 2 + 1) - 2 := by
          have hpow2 : 2 ^ (k / 2 + 1) = 2 * 2 ^ ((k - 2) / 2 + 1) := by
            rw [show k / 2 + 1 = ((k - 2) / 2 + 1) + 1 by omega, pow_succ']
          omega
        have hvp := theorem_6_4_atom_V_pos (k := k - 2) (j := j / 2) hjp1 hjp2
        dsimp only at hvp
        have hx_eq : 4 * (muSeq ((k - 2) + 4) + j / 2) + 2 =
            2 * muSeq (k + 4) + 2 * j + 2 := by
          rw [show (k - 2) + 4 = k + 2 by omega, hmu_step]; omega
        refine ⟨muSeq ((k - 2) + 4) + j / 2, by omega, ?_⟩
        rw [hvp.2.2.2.2.2.1, hx_eq, add_comm]
    · obtain ⟨hk2, hm_eq⟩ := h_odd (by omega) (by omega)
      rw [hm_eq]
      have hjp : j / 2 ≤ 2 ^ ((k - 2) / 2 + 1) - 2 := by
        have hpow2 : 2 ^ (k / 2 + 1) = 2 * 2 ^ ((k - 2) / 2 + 1) := by
          rw [show k / 2 + 1 = ((k - 2) / 2 + 1) + 1 by omega, pow_succ']
        omega
      have hw_prev := ih (k - 2) (by omega) (j / 2) hjp
      dsimp only [AtomWSpec] at hw_prev
      obtain ⟨_, y', hy', _, _, _, _, _, ha4_prev, _, _⟩ := hw_prev
      have hx_eq : 2 * (2 * muSeq ((k - 2) + 4) + 2 * (j / 2) + 2) =
          2 * muSeq (k + 4) + 2 * j + 2 := by
        rw [show (k - 2) + 4 = k + 2 by omega, hmu_step]; omega
      refine ⟨y', by omega, ?_⟩
      rw [ha4_prev, hx_eq, add_comm]

private theorem theorem_6_5_atom_W_even {k j : ℕ} (hkev : k % 2 = 0)
    (hj : j ≤ 2 ^ (k / 2 + 1) - 2)
    (hm_spec : ∃ y < 2 * muSeq (k + 4) + 2 * j + 2,
      binaryTwoUp ((12 * muSeq (k + 4) + 12 * j + 7 + 3) / 2) =
        2 ^ (2 * muSeq (k + 4) + 2 * j + 2) + 2 ^ y) :
    AtomWSpec k j := by
  dsimp only [AtomWSpec]
  set B := k / 2 + 2
  have hB : 2 ≤ B := by omega
  have hjB : j ≤ 2 ^ (B - 1) - 2 := by simpa [show B - 1 = k / 2 + 1 by omega] using hj
  have hpowB1 : 2 ≤ 2 ^ (B - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hj_lt : j < 2 ^ (B - 1) - 1 := by omega
  obtain ⟨y_m, hy_m, hm_val_orig⟩ := hm_spec
  obtain ⟨hL, _⟩ := blockSpectra hB
  have hv := isValidRBlock hB
  rw [isValidRBlock_def, isValidHalfBlock_def, isValidHalfBlock_def] at hv
  obtain ⟨hvL, _⟩ := hv
  have hmu_k4_pos : 1 ≤ muSeq (k + 4) := muSeq_pos (k + 4)
  have hk_eq : k = 2 * B - 4 := by omega
  obtain ⟨_, _, ⟨y₀, hW₀⟩, hVW_mid, s₄, t', u', v', w', hXU, _⟩ := hL
  have hn_eq : 12 * muSeq (k + 4) + 12 * j + 7 = blockRStart B + 12 * j + 6 := by
    rw [blockRStart_def, hk_eq, muSeq_even_four_add hB, muSeq_two_mul (by omega)]; omega
  have hatomV : IsAtomAt .V (blockRStart B + 12 * j) :=
    ((matchesAtomWordAt_rep_vw_xu hvL.2.2.1).1 j hj_lt).1
  have hend_prev : IsAtomEnd (blockRStart B + 12 * j + 6 - 1) := by
    have he := (isAtomAt_iff.mp hatomV).2.2.2.1
    simpa [show blockRStart B + 12 * j + 6 - 1 =
      blockRStart B + 12 * j + AtomType.V.termLength - 1 by simp] using he
  have hatomW : IsAtomAt .W (blockRStart B + 12 * j + 6) :=
    ((matchesAtomWordAt_rep_vw_xu hvL.2.2.1).1 j hj_lt).2
  have hW_blk : ∃ y, IsVWInputBlockAt (blockRStart B + 12 * j + 6)
      (2 * muSeq ((2 * B - 4) + 4) + 2 * j + 1)
      (4 * muSeq ((2 * B - 4) + 4) + 4 * j + 3)
      (8 * muSeq ((2 * B - 4) + 4) + 8 * j + 6) y
      (4 * muSeq ((2 * B - 4) + 4) + 4 * j + 4) := by
    by_cases hj0 : j = 0
    · subst hj0; exact ⟨y₀, by simpa using hW₀⟩
    · obtain ⟨y_j, _, hW_j⟩ := hVW_mid j (by omega) hjB
      exact ⟨y_j, hW_j⟩
  obtain ⟨y, hW⟩ := hW_blk
  obtain ⟨_, _, hy_lt, hyf, ha0, ha1, ha2, ha3, ha4, ha5⟩ := isVWInputBlockAt_iff.mp hW
  rw [← hk_eq] at hy_lt
  have hnext6 : binaryTwoUp (blockRStart B + 12 * j + 12) =
      2 ^ (2 * muSeq (k + 4) + 2 * j + 2) + 2 ^ (2 * (2 * muSeq (k + 4) + 2 * j + 2) + 1) := by
    by_cases hj_last : j = 2 ^ (B - 1) - 2
    · subst hj_last
      have ha0_xu := hXU.1
      have hidx : blockRStart B + 12 * (2 ^ (B - 1) - 1) =
          blockRStart B + 12 * (2 ^ (B - 1) - 2) + 12 := by omega
      rw [hidx] at ha0_xu
      have hmu_sum : muSeq ((2 * B - 4) + 4) + (2 ^ (B - 1) - 2) =
          2 * (muSeq ((2 * B - 4) + 3) - 1) := by
        rw [muSeq_even_four_add hB, show (2 * B - 4) + 3 = 2 * (B - 1) + 1 by omega,
          muSeq_two_mul_add_one (by omega), show B - 1 - 1 = B - 2 by omega,
          two_pow_sub_one_mul hB]
        have hpow2 : 2 ^ (B - 1) = 2 * 2 ^ (B - 2) := by
          rcases Nat.exists_eq_add_of_le' hB with ⟨r, hr⟩
          rw [hr]; simp [pow_add]; ring
        have hpos2 : 1 ≤ 2 ^ (B - 2) := Nat.one_le_two_pow
        omega
      rw [ha0_xu, twoPowPair_def, hk_eq]
      exact congrArg₂ (fun a b ↦ 2 ^ a + 2 ^ b) (by omega) (by omega)
    · obtain ⟨_, hV_next, _⟩ := hVW_mid (j + 1) (by omega) (by omega)
      have ha0_v := (isVWInputBlockAt_iff.mp hV_next).2.2.2.2.1
      rw [show blockRStart B + 12 * (j + 1) = blockRStart B + 12 * j + 12 by omega] at ha0_v
      rw [ha0_v, twoPowPair_def, hk_eq]
      exact congrArg₂ (fun a b ↦ 2 ^ a + 2 ^ b) (by omega) (by omega)
  have ha0' : binaryTwoUp (blockRStart B + 12 * j + 6) =
      twoPowPair ((2 * muSeq (k + 4) + 2 * j + 2) - 1)
        (2 * (2 * muSeq (k + 4) + 2 * j + 2) - 1) := by
    rw [ha0, ← hk_eq]; congr 1; omega
  have ha1' : binaryTwoUp (blockRStart B + 12 * j + 6 + 1) =
      2 ^ (4 * (2 * muSeq (k + 4) + 2 * j + 2) - 2) := by
    rw [ha1, ← hk_eq]; exact congrArg (2 ^ ·) (by omega)
  have ha2' : binaryTwoUp (blockRStart B + 12 * j + 6 + 2) =
      2 ^ (4 * (2 * muSeq (k + 4) + 2 * j + 2) - 1) := by
    rw [ha2, ← hk_eq]; exact congrArg (2 ^ ·) (by omega)
  have ha3' : binaryTwoUp (blockRStart B + 12 * j + 6 + 3) =
      2 ^ (4 * (2 * muSeq (k + 4) + 2 * j + 2)) := by
    rw [ha3, ← hk_eq]; exact congrArg (2 ^ ·) (by omega)
  have ha4' : binaryTwoUp (blockRStart B + 12 * j + 6 + 4) =
      twoPowPair y (2 * (2 * muSeq (k + 4) + 2 * j + 2)) := by
    rw [ha4, ← hk_eq]; congr 1; omega
  have hy_eq : y = y_m :=
    w_atom_fifth_term_y_eq (by rw [blockRStart_def]; omega) (by omega) (by omega) hy_m
      hend_prev hatomW ha0' ha1' ha2' ha3' ha4' (by rwa [hn_eq] at hm_val_orig)
  rw [hn_eq]
  refine ⟨hatomW, y_m, hy_m, by rwa [hn_eq] at hm_val_orig, ?_, ha1', ha2', ha3', ?_, ?_, ?_⟩
  · rw [ha0', twoPowPair_def]
  · rw [ha4', hy_eq, twoPowPair_def]
  · rw [ha5, ← hk_eq]; exact congrArg (2 ^ ·) (by omega)
  · simpa [show blockRStart B + 12 * j + 6 + 6 = blockRStart B + 12 * j + 12 by omega]
      using hnext6

private theorem theorem_6_5_atom_W_odd {k j : ℕ} (hkodd : k % 2 = 1)
    (hj : j ≤ 2 ^ (k / 2 + 1) - 2)
    (hm_spec : ∃ y < 2 * muSeq (k + 4) + 2 * j + 2,
      binaryTwoUp ((12 * muSeq (k + 4) + 12 * j + 7 + 3) / 2) =
        2 ^ (2 * muSeq (k + 4) + 2 * j + 2) + 2 ^ y) :
    AtomWSpec k j := by
  dsimp only [AtomWSpec]
  set B := k / 2 + 2
  have hB : 2 ≤ B := by omega
  have hjB : j ≤ 2 ^ (B - 1) - 2 := by simpa [show B - 1 = k / 2 + 1 by omega] using hj
  have hpowB1 : 2 ≤ 2 ^ (B - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hj_lt : j < 2 ^ (B - 1) - 1 := by omega
  obtain ⟨y_m, hy_m, hm_val_orig⟩ := hm_spec
  obtain ⟨_, hR⟩ := blockSpectra hB
  have hv := isValidRBlock hB
  rw [isValidRBlock_def, isValidHalfBlock_def, isValidHalfBlock_def] at hv
  obtain ⟨_, hvR⟩ := hv
  have hmu_k4_pos : 1 ≤ muSeq (k + 4) := muSeq_pos (k + 4)
  have hk_eq : k = 2 * B - 3 := by omega
  obtain ⟨_, _, ⟨y₀, hW₀⟩, hVW_mid, s₄, t', u', v', w', hXU, _⟩ := hR
  have hn_eq : 12 * muSeq (k + 4) + 12 * j + 7 =
      blockRStart B + 12 * 2 ^ (B - 1) + 12 * j + 6 := by
    have hpow := two_pow_sub_one_mul hB
    rw [blockRStart_def, hk_eq, muSeq_odd_four_add hB, muSeq_two_mul (by omega)]
    omega
  have hatomV : IsAtomAt .V (blockRStart B + 12 * 2 ^ (B - 1) + 12 * j) :=
    ((matchesAtomWordAt_rep_vw_xu hvR.2.2.1).1 j hj_lt).1
  have hend_prev : IsAtomEnd (blockRStart B + 12 * 2 ^ (B - 1) + 12 * j + 6 - 1) := by
    have he := (isAtomAt_iff.mp hatomV).2.2.2.1
    simpa [show blockRStart B + 12 * 2 ^ (B - 1) + 12 * j + 6 - 1 =
      blockRStart B + 12 * 2 ^ (B - 1) + 12 * j + AtomType.V.termLength - 1 by simp]
      using he
  have hatomW : IsAtomAt .W (blockRStart B + 12 * 2 ^ (B - 1) + 12 * j + 6) :=
    ((matchesAtomWordAt_rep_vw_xu hvR.2.2.1).1 j hj_lt).2
  have hW_blk : ∃ y, IsVWInputBlockAt (blockRStart B + 12 * 2 ^ (B - 1) + 12 * j + 6)
      (2 * muSeq ((2 * B - 3) + 4) + 2 * j + 1)
      (4 * muSeq ((2 * B - 3) + 4) + 4 * j + 3)
      (8 * muSeq ((2 * B - 3) + 4) + 8 * j + 6) y
      (4 * muSeq ((2 * B - 3) + 4) + 4 * j + 4) := by
    by_cases hj0 : j = 0
    · subst hj0; exact ⟨y₀, by simpa using hW₀⟩
    · obtain ⟨y_j, _, hW_j⟩ := hVW_mid j (by omega) hjB
      exact ⟨y_j, hW_j⟩
  obtain ⟨y, hW⟩ := hW_blk
  obtain ⟨_, _, hy_lt, hyf, ha0, ha1, ha2, ha3, ha4, ha5⟩ := isVWInputBlockAt_iff.mp hW
  rw [← hk_eq] at hy_lt
  have hnext6 : binaryTwoUp (blockRStart B + 12 * 2 ^ (B - 1) + 12 * j + 12) =
      2 ^ (2 * muSeq (k + 4) + 2 * j + 2) + 2 ^ (2 * (2 * muSeq (k + 4) + 2 * j + 2) + 1) := by
    by_cases hj_last : j = 2 ^ (B - 1) - 2
    · subst hj_last
      have ha0_xu := hXU.1
      have hidx : blockRStart B + 12 * 2 ^ (B - 1) + 12 * (2 ^ (B - 1) - 1) =
          blockRStart B + 12 * 2 ^ (B - 1) + 12 * (2 ^ (B - 1) - 2) + 12 := by omega
      rw [hidx] at ha0_xu
      have hmu_sum : muSeq ((2 * B - 3) + 4) + (2 ^ (B - 1) - 2) =
          2 * (muSeq ((2 * B - 3) + 3) - 1) := by
        rw [muSeq_odd_four_add hB, show (2 * B - 3) + 3 = 2 * B by omega,
          muSeq_two_mul (by omega), two_pow_sub_one_mul hB]
        omega
      rw [ha0_xu, twoPowPair_def, hk_eq]
      exact congrArg₂ (fun a b ↦ 2 ^ a + 2 ^ b) (by omega) (by omega)
    · obtain ⟨_, hV_next, _⟩ := hVW_mid (j + 1) (by omega) (by omega)
      have ha0_v := (isVWInputBlockAt_iff.mp hV_next).2.2.2.2.1
      rw [show blockRStart B + 12 * 2 ^ (B - 1) + 12 * (j + 1) =
        blockRStart B + 12 * 2 ^ (B - 1) + 12 * j + 12 by omega] at ha0_v
      rw [ha0_v, twoPowPair_def, hk_eq]
      exact congrArg₂ (fun a b ↦ 2 ^ a + 2 ^ b) (by omega) (by omega)
  have ha0' : binaryTwoUp (blockRStart B + 12 * 2 ^ (B - 1) + 12 * j + 6) =
      twoPowPair ((2 * muSeq (k + 4) + 2 * j + 2) - 1)
        (2 * (2 * muSeq (k + 4) + 2 * j + 2) - 1) := by
    rw [ha0, ← hk_eq]; congr 1; omega
  have ha1' : binaryTwoUp (blockRStart B + 12 * 2 ^ (B - 1) + 12 * j + 6 + 1) =
      2 ^ (4 * (2 * muSeq (k + 4) + 2 * j + 2) - 2) := by
    rw [ha1, ← hk_eq]; exact congrArg (2 ^ ·) (by omega)
  have ha2' : binaryTwoUp (blockRStart B + 12 * 2 ^ (B - 1) + 12 * j + 6 + 2) =
      2 ^ (4 * (2 * muSeq (k + 4) + 2 * j + 2) - 1) := by
    rw [ha2, ← hk_eq]; exact congrArg (2 ^ ·) (by omega)
  have ha3' : binaryTwoUp (blockRStart B + 12 * 2 ^ (B - 1) + 12 * j + 6 + 3) =
      2 ^ (4 * (2 * muSeq (k + 4) + 2 * j + 2)) := by
    rw [ha3, ← hk_eq]; exact congrArg (2 ^ ·) (by omega)
  have ha4' : binaryTwoUp (blockRStart B + 12 * 2 ^ (B - 1) + 12 * j + 6 + 4) =
      twoPowPair y (2 * (2 * muSeq (k + 4) + 2 * j + 2)) := by
    rw [ha4, ← hk_eq]; congr 1; omega
  have hy_eq : y = y_m :=
    w_atom_fifth_term_y_eq (by rw [blockRStart_def]; omega) (by omega) (by omega) hy_m
      hend_prev hatomW ha0' ha1' ha2' ha3' ha4' (by rwa [hn_eq] at hm_val_orig)
  rw [hn_eq]
  refine ⟨hatomW, y_m, hy_m, by rwa [hn_eq] at hm_val_orig, ?_, ha1', ha2', ha3', ?_, ?_, ?_⟩
  · rw [ha0', twoPowPair_def]
  · rw [ha4', hy_eq, twoPowPair_def]
  · rw [ha5, ← hk_eq]; exact congrArg (2 ^ ·) (by omega)
  · simpa [show blockRStart B + 12 * 2 ^ (B - 1) + 12 * j + 6 + 6 =
      blockRStart B + 12 * 2 ^ (B - 1) + 12 * j + 12 by omega] using hnext6

/-- **Theorem 6.4**: for every `k ≥ 0` and `0 ≤ j ≤ 2 ^ (k / 2 + 1) - 2`, the
atom `W(k, j)` consists of the six terms `a(n)` through `a(n + 5)` where
`n = 12 * μ(k + 4) + 12 * j + 7`. Setting `m = (n + 3) / 2` and `x = 2 * μ(k + 4) + 2 * j + 2`,
the earlier term `a(m)` has weight `2`, `a(m) = 2 ^ x + 2 ^ y` with `y < x`, and:
- `a(n) = 2 ^ (x - 1) + 2 ^ (2 * x - 1)`
- `a(n + 1) = 2 ^ (4 * x - 2)`, `a(n + 2) = 2 ^ (4 * x - 1)`, `a(n + 3) = 2 ^ (4 * x)`
- `a(n + 4) = 2 ^ y + 2 ^ (2 * x)`, `a(n + 5) = 2 ^ (4 * x + 1)`
- the next term after `W(k, j)` ends is `a(n + 6) = 2 ^ x + 2 ^ (2 * x + 1)`. -/
theorem theorem_6_5_atom_W {k j : ℕ} (hj : j ≤ 2 ^ (k / 2 + 1) - 2) :
    let n := 12 * muSeq (k + 4) + 12 * j + 7
    let m := (n + 3) / 2
    let x := 2 * muSeq (k + 4) + 2 * j + 2
    IsAtomAt .W n ∧
      ∃ y < x,
        binaryTwoUp m = 2 ^ x + 2 ^ y ∧
        binaryTwoUp n = 2 ^ (x - 1) + 2 ^ (2 * x - 1) ∧
        binaryTwoUp (n + 1) = 2 ^ (4 * x - 2) ∧
        binaryTwoUp (n + 2) = 2 ^ (4 * x - 1) ∧
        binaryTwoUp (n + 3) = 2 ^ (4 * x) ∧
        binaryTwoUp (n + 4) = 2 ^ y + 2 ^ (2 * x) ∧
        binaryTwoUp (n + 5) = 2 ^ (4 * x + 1) ∧
        binaryTwoUp (n + 6) = 2 ^ x + 2 ^ (2 * x + 1) := by
  have hm_spec := theorem_6_5_atom_W_fifth_term hj
    (fun k' _ j' hj' ↦ theorem_6_5_atom_W hj')
  by_cases hkev : k % 2 = 0
  · exact theorem_6_5_atom_W_even hkev hj hm_spec
  · exact theorem_6_5_atom_W_odd (by omega) hj hm_spec
termination_by k
decreasing_by omega

/-! ### Section 6.5: Base-`2` log-linear slope bounds -/

/-- **Logarithmic bracket for weight-`2` terms (Section 6.5)**: whenever
`a < b`, `b ≤ log₂(2 ^ a + 2 ^ b) < b + 1`. -/
theorem logb_twoPowPair_bounds {a b : ℕ} (hab : a < b) :
    (b : ℝ) ≤ Real.logb 2 (twoPowPair a b) ∧ Real.logb 2 (twoPowPair a b) < (b : ℝ) + 1 := by
  have h1 : (1 : ℝ) < 2 := by norm_num
  have hpos : (0 : ℝ) < (twoPowPair a b : ℝ) := by
    exact_mod_cast (by rw [twoPowPair_def]; exact Nat.add_pos_left (Nat.two_pow_pos a) _)
  refine ⟨(Real.le_logb_iff_rpow_le h1 hpos).mpr ?_, (Real.logb_lt_iff_lt_rpow h1 hpos).mpr ?_⟩
  · have hnat : 2 ^ b ≤ twoPowPair a b := by rw [twoPowPair_def]; exact Nat.le_add_left _ _
    have hreal : ((2 ^ b : ℕ) : ℝ) ≤ (twoPowPair a b : ℝ) := by exact_mod_cast hnat
    simpa [Real.rpow_natCast] using hreal
  · have hnat : twoPowPair a b < 2 ^ (b + 1) := by
      rw [twoPowPair_def, pow_succ']
      have : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) hab
      omega
    have hreal : (twoPowPair a b : ℝ) < ((2 ^ (b + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hcast : (b : ℝ) + 1 = ((b + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, Real.rpow_natCast]
    simpa using hreal

/-- **Section 6.5 Exceptional `1/6`-Slope Line in `X(k)`**: for `k ≥ 10`,
at `n = 12 * μ(k + 1) - 11 = 24 * x + 13` (`x = μ(k - 1) - 1`), the seventh term `a(n + 6)`
(`n + 6 = 24 * x + 19`) of `X(k)` lies on the exceptional `1/6`-slope line, satisfying
`4 * x + 3 ≤ log₂ a(n + 6) < 4 * x + 4` (giving asymptotic slope `(4 * x) / (24 * x) = 1 / 6`),
while the fifth term `a(n + 4)` (`n + 4 = 24 * x + 17`) satisfies
`8 * x + 6 ≤ log₂ a(n + 4) < 8 * x + 7` (slope `1 / 3`) and the second term `a(n + 1)`
(`n + 1 = 24 * x + 14`) satisfies `log₂ a(n + 1) = 16 * x + 10` (slope `2 / 3`). -/
theorem atom_X_sixth_term_log_ratio {k : ℕ} (hk : 10 ≤ k) :
    let n := 12 * muSeq (k + 1) - 11
    let x := muSeq (k - 1) - 1
    n = 24 * x + 13 ∧
      ((4 * x + 3 : ℕ) : ℝ) ≤ Real.logb 2 (binaryTwoUp (n + 6)) ∧
      Real.logb 2 (binaryTwoUp (n + 6)) < ((4 * x + 3 : ℕ) : ℝ) + 1 ∧
      ((8 * x + 6 : ℕ) : ℝ) ≤ Real.logb 2 (binaryTwoUp (n + 4)) ∧
      Real.logb 2 (binaryTwoUp (n + 4)) < ((8 * x + 6 : ℕ) : ℝ) + 1 ∧
      Real.logb 2 (binaryTwoUp (n + 1)) = ((16 * x + 10 : ℕ) : ℝ) := by
  dsimp only
  have hmu_eq : muSeq (k + 1) = 2 * muSeq (k - 1) := by
    rw [show k + 1 = (k - 1) + 2 by omega]
    exact muSeq_add_two (by omega)
  have hmu_pos : 1 ≤ muSeq (k - 1) := muSeq_pos (k - 1)
  have hn_eq : 12 * muSeq (k + 1) - 11 = 24 * (muSeq (k - 1) - 1) + 13 := by
    rw [hmu_eq]; omega
  obtain ⟨_, _, ha1, _, _, ha4, _, ha6, _, _⟩ := theorem_6_3_atom_X hk
  have hb6 := logb_twoPowPair_bounds
    (by omega : 2 * (muSeq (k - 1) - 1) + 1 < 4 * (muSeq (k - 1) - 1) + 3)
  have hb4 := logb_twoPowPair_bounds
    (by omega : muSeq (k - 1) - 1 < 8 * (muSeq (k - 1) - 1) + 6)
  rw [twoPowPair_def] at hb6 hb4
  refine ⟨hn_eq, ha6 ▸ hb6.1, ha6 ▸ hb6.2, ha4 ▸ hb4.1, ha4 ▸ hb4.2, ?_⟩
  rw [ha1]
  have hcast : ((2 ^ (16 * (muSeq (k - 1) - 1) + 10) : ℕ) : ℝ) =
      (2 : ℝ) ^ (16 * (muSeq (k - 1) - 1) + 10) := by norm_num
  rw [hcast, Real.logb_pow]
  norm_num

/-- **Section 6.5 Log-Plot Slopes for `U(k)`**: as a consequence of the
amended Theorem 6.1 exponent `r = 4 * μ(k + 1) - 1` (`k ≥ 4`), for every `k ≥ 1` at
`n = 12 * μ(k + 1) - 3`, all four terms of `U(k)` lie on the `1/3` and `2/3` lines
(`n / 3 ≤ log₂ a(n) < n / 3 + 1` and `log₂ a(n + i) = (2 * (n + i) + i) / 3` for `i = 1, 2, 3`),
with no term on `n / 6`. -/
theorem atom_U_log_slope_bounds {k : ℕ} (hk : 1 ≤ k) :
    let n := 12 * muSeq (k + 1) - 3
    (n : ℝ) / 3 ≤ Real.logb 2 (binaryTwoUp n) ∧
      Real.logb 2 (binaryTwoUp n) < (n : ℝ) / 3 + 1 ∧
      Real.logb 2 (binaryTwoUp (n + 1)) = (2 * ((n + 1 : ℕ) : ℝ) + 1) / 3 ∧
      Real.logb 2 (binaryTwoUp (n + 2)) = (2 * ((n + 2 : ℕ) : ℝ) + 2) / 3 ∧
      Real.logb 2 (binaryTwoUp (n + 3)) = (2 * ((n + 3 : ℕ) : ℝ) + 3) / 3 := by
  dsimp only
  obtain ⟨_, ha0, ha1, ha2, ha3, _⟩ := theorem_6_2_atom_U hk
  set m := muSeq (k + 1)
  have hm_pos : 1 ≤ m := muSeq_pos (k + 1)
  have hpow_bound : ∀ e, ((2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ e := fun _ ↦ by norm_num
  have ha0_bounds : ((4 * m - 1 : ℕ) : ℝ) ≤ Real.logb 2 (binaryTwoUp (12 * m - 3)) ∧
      Real.logb 2 (binaryTwoUp (12 * m - 3)) < ((4 * m - 1 : ℕ) : ℝ) + 1 := by
    rw [ha0]
    by_cases hk1 : k = 1
    · subst hk1
      have hm2 : m = 2 := by simp [m, muSeq_initial_values]
      rw [hm2]
      simpa [twoPowPair_def, add_comm] using logb_twoPowPair_bounds (by decide : 3 < 7)
    · by_cases hk2 : k = 2
      · subst hk2
        have hm3 : m = 3 := by simp [m, muSeq_initial_values]
        rw [hm3]
        simpa [twoPowPair_def, add_comm] using logb_twoPowPair_bounds (by decide : 5 < 11)
      · by_cases hk3 : k = 3
        · subst hk3
          have hm4 : m = 4 := by simp [m, muSeq_initial_values]
          rw [hm4]
          simpa [twoPowPair_def, add_comm] using logb_twoPowPair_bounds (by decide : 7 < 15)
        · have hk4 : 4 ≤ k := by omega
          have hm6 : 6 ≤ m := by
            have h5 : muSeq 5 = 6 := by simp [muSeq_initial_values]
            have hle : muSeq 5 ≤ muSeq (k + 1) :=
              strictMonoOn_muSeq.monotoneOn (by simp) (by simp) (by omega)
            omega
          simp only [show ¬(k ≤ 3) by omega, ↓reduceIte]
          have hs_lt : (if k = 1 then 7 else if k % 2 = 0 then 11 else 15) < 4 * m - 1 := by
            split_ifs <;> omega
          simpa [twoPowPair_def, add_comm] using logb_twoPowPair_bounds hs_lt
  have hcast_n : (((12 * m - 3 : ℕ) : ℝ) / 3) = ((4 * m - 1 : ℕ) : ℝ) := by
    have hnat : 12 * m - 3 = 3 * (4 * m - 1) := by omega
    rw [hnat]
    push_cast
    ring
  have hlog1 : Real.logb 2 (binaryTwoUp (12 * m - 3 + 1)) = ((8 * m - 1 : ℕ) : ℝ) := by
    rw [ha1, hpow_bound, Real.logb_pow]; norm_num
  have hlog2 : Real.logb 2 (binaryTwoUp (12 * m - 3 + 2)) = ((8 * m - 1 + 1 : ℕ) : ℝ) := by
    rw [ha2, hpow_bound, Real.logb_pow]; norm_num
  have hlog3 : Real.logb 2 (binaryTwoUp (12 * m - 3 + 3)) = ((8 * m - 1 + 2 : ℕ) : ℝ) := by
    rw [ha3, hpow_bound, Real.logb_pow]; norm_num
  refine ⟨hcast_n ▸ ha0_bounds.1, hcast_n ▸ ha0_bounds.2, ?_, ?_, ?_⟩
  · rw [hlog1]
    have h1 : (12 * m - 3 + 1 : ℕ) = 12 * m - 2 := by omega
    have h2 : (8 * m - 1 : ℕ) = 8 * m - 1 := rfl
    rw [h1]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    linarith
  · rw [hlog2]
    have h1 : (12 * m - 3 + 2 : ℕ) = 12 * m - 1 := by omega
    rw [h1, show 8 * m - 1 + 1 = 8 * m by omega]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  · rw [hlog3]
    have h1 : (12 * m - 3 + 3 : ℕ) = 12 * m := by omega
    rw [h1, show 8 * m - 1 + 2 = 8 * m + 1 by omega]
    push_cast
    ring

end Papers.arxiv_2209_04108.BinaryTwoUp
