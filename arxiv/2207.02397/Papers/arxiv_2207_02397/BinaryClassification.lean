module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahim Rahim, Nicholas J. Cavenagh,
   "Row-column factorial designs with strength at least 2", arXiv:2207.02397,
   https://arxiv.org/abs/2207.02397, DOI: https://doi.org/10.1016/j.laa.2023.02.018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrthogonalArray.Hadamard
public import PaperLib.Combinatorics.OrthogonalArray.HadamardSubarray
public import PaperLib.Combinatorics.OrthogonalArray.Linear
public import Papers.arxiv_2207_02397.BinaryAbelian
public import Papers.arxiv_2207_02397.BinaryRearrangement
public import Papers.arxiv_2207_02397.BinarySpecifics
public import Papers.arxiv_2207_02397.Closure
public import Papers.arxiv_2207_02397.PrimePowerStrengthTwo

/-!
# Classification of Strength-2 Binary Designs (`4m` Rows) and Conjecture 2

Formalization of Theorems 8 and 9 of Section 5 (necessary and sufficient conditions for
$I_k(4m, 2^a b, 2, 2)$ with odd `m` under Conjecture 1 and unconditionally for `m ≤ 5`), together
with unconditional confirmation of `OrthogonalArray.BinaryStrengthTwoHadamardConjecture`
(Conjecture 2, imported from `PaperLib.Combinatorics.OrthogonalArray.FactorialDesign`) for
`1 ≤ m ≤ 5` and its `m = 6` (`12 ≤ k ≤ 20`) partial cases from Section 7 of Fahim Rahim and
Nicholas J. Cavenagh, *Row-column factorial designs with strength at least $2$*
(`arXiv:2207.02397`), under standard Lean axioms.

## Main declarations

Under `namespace Papers.arxiv_2207_02397`:
- `existsRCFD_four_mul_two_pow_mul_iff_of_hadamardOrthogonalSubarrayConjecture`:
  Theorem 8, conditional classification for odd `m`, odd `b`.
- `erratum_thisisalabel_boundvar_counterexample`: genuine counterexample at `(3, 4, 12, 2, 2)`
  showing why the excluded family in `main.tex` `line 1379` requires a freshly bound odd parameter
  rather than capturing the outer `m`.
- `existsRCFD_four_mul_two_pow_mul_iff_of_le_five`, `existsRCFD_of_isAdmissible_of_le_five`:
  Theorem 9, unconditional classification for `m ≤ 5` and odd `b`.
- `erratum_section5main_counterexample`: refutation `¬ ExistsRCFD 7 8 8 2 2` of the proof typo in
  `main.tex` `line 1448`.
- `erratum_conj2_k_lt_two_counterexample`: boundary sharpness `¬ ExistsRCFD 1 8 8 2 2` when `k < 2`
  for Conjecture 2 (`OrthogonalArray.BinaryStrengthTwoHadamardConjecture`).
- `conjecture2_of_le_five`, `conjecture2_of_le_five_unconditional`,
  `existsRCFD_twentyFour_two_pow_add_three`: Section 7 confirmations of Conjecture 2 for `1 ≤ m ≤ 5`
  and $I_{k+3}(24, 2^k, 2, 2)$ (`12 ≤ k ≤ 20`).

## Source correspondence

`main.tex` (`lines 1372–1456, 1682–1693`):
- Theorem 8 (, `lines 1374–1435`):
  `existsRCFD_four_mul_two_pow_mul_iff_of_hadamardOrthogonalSubarrayConjecture`,
  `erratum_thisisalabel_boundvar_counterexample`.
- Theorem 9 (, `lines 1437–1456`):
  `existsRCFD_four_mul_two_pow_mul_iff_of_le_five`, `existsRCFD_of_isAdmissible_of_le_five`,
  `erratum_section5main_counterexample`.
- Conjecture 2 (`lines 1684–1686`): uses `OrthogonalArray.BinaryStrengthTwoHadamardConjecture`
  from `PaperLib.Combinatorics.OrthogonalArray.FactorialDesign`; boundary sharpness in
  `erratum_conj2_k_lt_two_counterexample`.
- Section 7 partial confirmations (`lines 1688–1692`): `conjecture2_of_le_five`,
  `conjecture2_of_le_five_unconditional`, `existsRCFD_twentyFour_two_pow_add_three`.

## Formalization Notes

- Theorem 8 (, `line 1379`) reuses the outer variable `m` inside
  $\{(3, 4m, 4, 2, 2), (3, 4, 4m, 2, 2) \mid m \text{ is odd}\}$: if `m` were captured rather than
  freshly quantified, `(k, m, a, b) = (3, 1, 2, 3)` would leave `(3, 4, 12, 2, 2)` unexcluded even
  though `¬ ExistsRCFD 3 4 12 2 2` (`erratum_thisisalabel_boundvar_counterexample`).
- Theorem 9 (, `line 1448`) states in its proof that $I_7(8, 8, 2, 2)$ exists
  by Theorem 5, which is false since $2^7 = 128 \nmid 64 = 8 \cdot 8$
  (`erratum_section5main_counterexample`); the theorem itself still holds unconditionally using
  $I_6(8, 8, 2, 2)$ and $I_7(8, 16, 2, 2)$.
- Conjecture 2 (`lines 1684–1686`) tacitly assumes `1 ≤ m` and `2 ≤ k` (`¬ ExistsRCFD 1 8 8 2 2`,
  `erratum_conj2_k_lt_two_counterexample`).
-/

public section

namespace Papers.arxiv_2207_02397

open OrthogonalArray Matrix RowColFactorialDesign

/-! ### Divisibility, admissibility, and gluing helpers for `(4 * m) × (2 ^ a * b)` -/

private lemma two_pow_dvd_two_pow_mul_odd {k a b : ℕ} (hb : Odd b) (hdvd : 2 ^ k ∣ 2 ^ a * b) :
    k ≤ a := by
  have hcop : Nat.Coprime (2 ^ k) b := (Nat.coprime_two_left.mpr hb).pow_left k
  have hpow : 2 ^ k ∣ 2 ^ a := hcop.dvd_of_dvd_mul_right hdvd
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hpow

private lemma isAdmissible_four_mul_two_pow_mul_bounds {k m a b : ℕ} (hb : Odd b)
    (hAdm : IsAdmissibleRCFD k (4 * m) (2 ^ a * b) 2 2) :
    2 ≤ k ∧ 1 ≤ m ∧ 1 ≤ b ∧ 2 ≤ a ∧ k ≤ 4 * m - 1 ∧ k ≤ 2 ^ a * b - 1 := by
  have htriv := hAdm.triviality
  have hm_pos : 0 < 4 * m := hAdm.pos_rows
  have hb_pos : 1 ≤ b := hb.pos
  have ha2 : 2 ≤ a := two_pow_dvd_two_pow_mul_odd hb (by simpa using htriv.2.1)
  have hr := (isAdmissibleRCFD_iff.mp hAdm).2.1.degree_add_one_le_of_binary_two
  have hc := (isAdmissibleRCFD_iff.mp hAdm).2.2.degree_add_one_le_of_binary_two
  refine ⟨htriv.2.2.2, by omega, hb_pos, ha2, by omega, by omega⟩

private lemma two_pow_le_add_two_of_admissible {k m a b : ℕ} (hm : Odd m) (hb : Odd b)
    (hAdm : IsAdmissibleRCFD k (4 * m) (2 ^ a * b) 2 2) : k ≤ a + 2 := by
  have hprod : 4 * m * (2 ^ a * b) = 2 ^ (a + 2) * (m * b) := by
    rw [pow_add, show (2 ^ 2 : ℕ) = 4 by decide]; ring
  have hdvd : 2 ^ k ∣ 2 ^ (a + 2) * (m * b) := hprod ▸ hAdm.triviality.2.2.1
  exact two_pow_dvd_two_pow_mul_odd (hm.mul hb) hdvd

private lemma existsRCFD_add_eight_rows {k n : ℕ}
    (h12 : ExistsRCFD k 12 n 2 2) (h8 : ExistsRCFD k 8 n 2 2)
    {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) : ExistsRCFD k (4 * m) n 2 2 := by
  obtain ⟨x, rfl⟩ : ∃ x, m = 3 + 2 * x := ⟨(m - 3) / 2, by obtain ⟨t, rfl⟩ := hm_odd; omega⟩
  clear hm_odd hm3
  induction x with
  | zero => simpa using h12
  | succ x ih =>
    have hmul : 4 * (3 + 2 * (x + 1)) = 4 * (3 + 2 * x) + 8 := by ring
    rw [hmul]
    exact ExistsRCFD.add_rows ih h8

private lemma existsRCFD_add_eight_cols {k m : ℕ}
    (h12 : ExistsRCFD k m 12 2 2) (h8 : ExistsRCFD k m 8 2 2)
    {b : ℕ} (hb_odd : Odd b) (hb3 : 3 ≤ b) : ExistsRCFD k m (4 * b) 2 2 :=
  (existsRCFD_add_eight_rows h12.symm h8.symm hb_odd hb3).symm

private lemma existsRCFD_blowup_two_pow_mul {k m c a b : ℕ} (hca : c ≤ a) (hb : 1 ≤ b)
    (h : ExistsRCFD k (4 * m) (2 ^ c) 2 2) : ExistsRCFD k (4 * m) (2 ^ a * b) 2 2 := by
  have hn' : 1 ≤ 2 ^ (a - c) * b := Nat.mul_pos (Nat.one_le_pow (a - c) 2 (by decide)) hb
  have hbl := ExistsRCFD.blowup le_rfl hn' h
  have heq : 2 ^ c * (2 ^ (a - c) * b) = 2 ^ a * b := by
    rw [← mul_assoc, ← pow_add, show c + (a - c) = a by omega]
  simpa [heq] using hbl

private lemma existsRCFD_two_four_four : ExistsRCFD 2 4 4 2 2 :=
  (existsRCFD_pow_two_iff (q := 2) (M := 2) (N := 2) (k := 2)
    (by decide) le_rfl le_rfl le_rfl).mpr ⟨by decide, by decide, by decide⟩

private lemma existsRCFD_three_four_eight : ExistsRCFD 3 4 8 2 2 :=
  (existsRCFD_pow_two_iff (q := 2) (M := 2) (N := 3) (k := 3)
    (by decide) le_rfl (by decide) (by decide)).mpr ⟨by decide, by decide, by decide⟩

private lemma existsRCFD_three_four_sixteen : ExistsRCFD 3 4 16 2 2 :=
  (existsRCFD_pow_two_iff (q := 2) (M := 2) (N := 4) (k := 3)
    (by decide) le_rfl (by decide) (by decide)).mpr ⟨by decide, by decide, by decide⟩

private lemma existsRCFD_six_eight_eight : ExistsRCFD 6 8 8 2 2 :=
  (existsRCFD_pow_two_iff (q := 2) (M := 3) (N := 3) (k := 6)
    (by decide) (by decide) le_rfl (by decide)).mpr ⟨by decide, by decide, by decide⟩

private lemma existsRCFD_seven_eight_sixteen : ExistsRCFD 7 8 16 2 2 :=
  (existsRCFD_pow_two_iff (q := 2) (M := 3) (N := 4) (k := 7)
    (by decide) (by decide) (by decide) (by decide)).mpr ⟨by decide, by decide, by decide⟩

private lemma existsRCFD_two_four_mul {m a b : ℕ} (hm : 1 ≤ m) (ha : 2 ≤ a) (hb : 1 ≤ b) :
    ExistsRCFD 2 (4 * m) (2 ^ a * b) 2 2 := by
  have hn' : 1 ≤ 2 ^ (a - 2) * b := Nat.mul_pos (Nat.one_le_pow (a - 2) 2 (by decide)) hb
  have hbl := ExistsRCFD.blowup hm hn' existsRCFD_two_four_four
  have heq : 4 * (2 ^ (a - 2) * b) = 2 ^ a * b := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← mul_assoc, ← pow_add, show 2 + (a - 2) = a by omega]
  simpa [heq] using hbl

private lemma existsRCFD_four_mul_two_pow_mul_of_odd_le_seven {k m a b : ℕ}
    (hm_odd : Odd m) (hb_odd : Odd b) (hk7 : k ≤ 7)
    (hAdm : IsAdmissibleRCFD k (4 * m) (2 ^ a * b) 2 2)
    (hne1 : ∀ r : ℕ, Odd r → (k, 4 * m, 2 ^ a * b, 2, 2) ≠ (3, 4 * r, 4, 2, 2))
    (hne2 : ∀ r : ℕ, Odd r → (k, 4 * m, 2 ^ a * b, 2, 2) ≠ (3, 4, 4 * r, 2, 2)) :
    ExistsRCFD k (4 * m) (2 ^ a * b) 2 2 := by
  obtain ⟨hk2, hm1, hb1, ha2, hk4m, hkab⟩ := isAdmissible_four_mul_two_pow_mul_bounds hb_odd hAdm
  have hka := two_pow_le_add_two_of_admissible hm_odd hb_odd hAdm
  by_cases hk_eq2 : k = 2
  · subst hk_eq2
    exact existsRCFD_two_four_mul hm1 ha2 hb1
  · have hk3 : 3 ≤ k := by omega
    by_cases hm_eq1 : m = 1
    · subst hm_eq1
      have hk3_eq : k = 3 := by omega
      subst hk3_eq
      have ha3 : 3 ≤ a := by
        by_contra hlt
        obtain rfl : a = 2 := by omega
        exact absurd rfl (hne2 b hb_odd)
      exact existsRCFD_blowup_two_pow_mul ha3 hb1 existsRCFD_three_four_eight
    · have hm3 : 3 ≤ m := by obtain ⟨t, rfl⟩ := hm_odd; omega
      by_cases ha_eq2 : a = 2
      · subst ha_eq2
        by_cases hb_eq1 : b = 1
        · subst hb_eq1
          have hk3_eq : k = 3 := by omega
          subst hk3_eq
          exact absurd rfl (hne1 m hm_odd)
        · have hb3 : 3 ≤ b := by obtain ⟨t, rfl⟩ := hb_odd; omega
          have h12_12 : ExistsRCFD 4 12 12 2 2 := existsRCFD_four_twelve_twelve_two_two
          have h8_12 : ExistsRCFD 4 8 12 2 2 :=
            ExistsRCFD.mono_degree (by decide) (by decide) existsRCFD_five_twelve_eight_two_two.symm
          have h12_8 : ExistsRCFD 4 12 8 2 2 :=
            ExistsRCFD.mono_degree (by decide) (by decide) existsRCFD_five_twelve_eight_two_two
          have h8_8 : ExistsRCFD 4 8 8 2 2 :=
            ExistsRCFD.mono_degree (by decide) (by decide) existsRCFD_six_eight_eight
          have hm12 := existsRCFD_add_eight_rows h12_12 h8_12 hm_odd hm3
          have hm8 := existsRCFD_add_eight_rows h12_8 h8_8 hm_odd hm3
          have h4 := existsRCFD_add_eight_cols hm12 hm8 hb_odd hb3
          have h4' : ExistsRCFD 4 (4 * m) (2 ^ 2 * b) 2 2 := by
            simpa [show (2 ^ 2 : ℕ) = 4 by decide] using h4
          exact ExistsRCFD.mono_degree hk2 (by omega) h4'
      · rcases (by omega : a = 3 ∨ a = 4 ∨ 5 ≤ a) with rfl | rfl | ha5
        · have h5_8 : ExistsRCFD 5 8 8 2 2 :=
            ExistsRCFD.mono_degree (by decide) (by decide) existsRCFD_six_eight_eight
          have h5m := existsRCFD_add_eight_rows existsRCFD_five_twelve_eight_two_two h5_8 hm_odd hm3
          exact ExistsRCFD.mono_degree hk2 (by omega)
            (existsRCFD_blowup_two_pow_mul le_rfl hb1 h5m)
        · have h6_16 : ExistsRCFD 6 8 16 2 2 := by
            simpa using ExistsRCFD.blowup le_rfl (by decide : 1 ≤ 2) existsRCFD_six_eight_eight
          have h6m := existsRCFD_add_eight_rows existsRCFD_six_twelve_sixteen_two_two h6_16 hm_odd
            hm3
          exact ExistsRCFD.mono_degree hk2 (by omega)
            (existsRCFD_blowup_two_pow_mul le_rfl hb1 h6m)
        · have h7_32 : ExistsRCFD 7 8 32 2 2 := by
            simpa using ExistsRCFD.blowup le_rfl (by decide : 1 ≤ 2) existsRCFD_seven_eight_sixteen
          have h7m := existsRCFD_add_eight_rows existsRCFD_seven_twelve_thirtyTwo_two_two h7_32
            hm_odd hm3
          exact ExistsRCFD.mono_degree hk2 hk7 (existsRCFD_blowup_two_pow_mul ha5 hb1 h7m)

/-! ### Section 5 classification: Theorem 8 & Theorem 9 -/

/-- **Theorem 8 (, `lines 1374–1435`)**: assuming Conjecture 1
(`HadamardOrthogonalSubarrayConjecture`), for odd `m` and odd `b`, a binary strength-`2`
row-column factorial design $I_k(4m, 2^a b, 2, 2)$ exists iff `(k, 4*m, 2^a*b, 2, 2)` is admissible
and not in the excluded families `(3, 4*r, 4, 2, 2)` or `(3, 4, 4*r, 2, 2)` (`Odd r`). -/
theorem existsRCFD_four_mul_two_pow_mul_iff_of_hadamardOrthogonalSubarrayConjecture
    (hConj : HadamardOrthogonalSubarrayConjecture) {k m a b : ℕ}
    (hm_odd : Odd m) (hb_odd : Odd b) :
    ExistsRCFD k (4 * m) (2 ^ a * b) 2 2 ↔
      IsAdmissibleRCFD k (4 * m) (2 ^ a * b) 2 2 ∧
        (∀ r : ℕ, Odd r → (k, 4 * m, 2 ^ a * b, 2, 2) ≠ (3, 4 * r, 4, 2, 2)) ∧
        (∀ r : ℕ, Odd r → (k, 4 * m, 2 ^ a * b, 2, 2) ≠ (3, 4, 4 * r, 2, 2)) := by
  refine ⟨fun h ↦ ⟨ExistsRCFD.isAdmissible h, fun r hr heq ↦ ?_, fun r hr heq ↦ ?_⟩,
    fun ⟨hAdm, hne1, hne2⟩ ↦ ?_⟩
  · simp only [Prod.mk.injEq, and_true] at heq
    rcases heq with ⟨rfl, hm_eq, ha_eq⟩
    rw [hm_eq, ha_eq] at h
    exact not_existsRCFD_three_four_mul_odd_four hr h
  · simp only [Prod.mk.injEq, and_true] at heq
    rcases heq with ⟨rfl, hm_eq, ha_eq⟩
    rw [hm_eq, ha_eq] at h
    exact not_existsRCFD_three_four_four_mul_odd hr h
  · by_cases hk7 : k ≤ 7
    · exact existsRCFD_four_mul_two_pow_mul_of_odd_le_seven hm_odd hb_odd hk7 hAdm hne1 hne2
    · obtain ⟨_, _, hb1, _, hk4m, _⟩ := isAdmissible_four_mul_two_pow_mul_bounds hb_odd hAdm
      have hka := two_pow_le_add_two_of_admissible hm_odd hb_odd hAdm
      have hm3 : 3 ≤ m := by obtain ⟨t, rfl⟩ := hm_odd; omega
      have hsub := existsRCFD_four_mul_of_hadamardOrthogonalSubarrayConjecture hConj hm_odd hm3
        (by omega : 8 ≤ k) hk4m
      exact existsRCFD_blowup_two_pow_mul (by omega : k - 2 ≤ a) hb1 hsub

/-- Counterexample showing why `main.tex` `line 1379` requires a freshly quantified odd parameter
`r`: if `m` were captured from the outer scope, `(k, m, a, b) = (3, 1, 2, 3)` satisfies all
hypotheses and avoids `(3, 4*1, 4, 2, 2)` and `(3, 4, 4*1, 2, 2)`, yet `¬ ExistsRCFD 3 4 12 2 2`. -/
theorem erratum_thisisalabel_boundvar_counterexample :
    Odd 1 ∧ Odd 3 ∧ IsAdmissibleRCFD 3 (4 * 1) (2 ^ 2 * 3) 2 2 ∧
      (3, 4 * 1, 2 ^ 2 * 3, 2, 2) ≠ (3, 4 * 1, 4, 2, 2) ∧
      (3, 4 * 1, 2 ^ 2 * 3, 2, 2) ≠ (3, 4, 4 * 1, 2, 2) ∧
      ¬ ExistsRCFD 3 (4 * 1) (2 ^ 2 * 3) 2 2 := by
  have hoa4 : ExistsOA 4 3 2 2 :=
    existsOA_four_mul_pred_two_of_le_five (m := 1) (by decide) (by decide)
  have hoa12 : ExistsOA 12 3 2 2 :=
    (existsOA_four_mul_pred_two_of_le_five (m := 3) (by decide) (by decide)).mono_degree
      (by decide) (by decide)
  refine ⟨by decide, by decide, isAdmissibleRCFD_iff.mpr ⟨by decide, hoa4, hoa12⟩, by decide,
    by decide, ?_⟩
  simpa using not_existsRCFD_three_four_four_mul_odd (b := 3) (by decide)

private lemma existsRCFD_of_isAdmissible_of_even_two_or_four {k m a b : ℕ}
    (hm_eq : m = 2 ∨ m = 4) (hb_odd : Odd b)
    (hAdm : IsAdmissibleRCFD k (4 * m) (2 ^ a * b) 2 2) :
    ExistsRCFD k (4 * m) (2 ^ a * b) 2 2 := by
  obtain ⟨hk2, _, hb1, ha2, hk4m, _⟩ := isAdmissible_four_mul_two_pow_mul_bounds hb_odd hAdm
  by_cases hk_eq2 : k = 2
  · subst hk_eq2
    rcases hm_eq with rfl | rfl <;> exact existsRCFD_two_four_mul (by omega) ha2 hb1
  · have hk3 : 3 ≤ k := by omega
    rcases hm_eq with rfl | rfl
    · have hprod : 4 * 2 * (2 ^ a * b) = 2 ^ (a + 3) * b := by
        rw [pow_add, show 4 * 2 = 2 ^ 3 by decide]; ring
      have hka : k ≤ a + 3 :=
        two_pow_dvd_two_pow_mul_odd hb_odd (hprod ▸ hAdm.triviality.2.2.1)
      by_cases ha_eq2 : a = 2
      · subst ha_eq2
        by_cases hb_eq1 : b = 1
        · subst hb_eq1
          have hk3_eq : k = 3 := by omega
          subst hk3_eq
          simpa using existsRCFD_three_four_eight.symm
        · have hb3 : 3 ≤ b := by obtain ⟨t, rfl⟩ := hb_odd; omega
          have h5_8 : ExistsRCFD 5 8 8 2 2 :=
            ExistsRCFD.mono_degree (by decide) (by decide) existsRCFD_six_eight_eight
          have h5 := (existsRCFD_add_eight_rows existsRCFD_five_twelve_eight_two_two h5_8
            hb_odd hb3).symm
          have h5' : ExistsRCFD 5 (4 * 2) (2 ^ 2 * b) 2 2 := by
            simpa [show (2 ^ 2 : ℕ) = 4 by decide] using h5
          exact ExistsRCFD.mono_degree hk2 (by omega) h5'
      · rcases (by omega : a = 3 ∨ 4 ≤ a) with rfl | ha4
        · exact ExistsRCFD.mono_degree hk2 (by omega)
            (existsRCFD_blowup_two_pow_mul le_rfl hb1 existsRCFD_six_eight_eight)
        · exact ExistsRCFD.mono_degree hk2 (by omega)
            (existsRCFD_blowup_two_pow_mul ha4 hb1 existsRCFD_seven_eight_sixteen)
    · have hprod : 4 * 4 * (2 ^ a * b) = 2 ^ (a + 4) * b := by
        rw [pow_add, show 4 * 4 = 2 ^ 4 by decide]; ring
      have hka : k ≤ a + 4 :=
        two_pow_dvd_two_pow_mul_odd hb_odd (hprod ▸ hAdm.triviality.2.2.1)
      by_cases ha_eq2 : a = 2
      · subst ha_eq2
        by_cases hb_eq1 : b = 1
        · subst hb_eq1
          have hk3_eq : k = 3 := by omega
          subst hk3_eq
          simpa using existsRCFD_three_four_sixteen.symm
        · have hb3 : 3 ≤ b := by obtain ⟨t, rfl⟩ := hb_odd; omega
          have h6_16 : ExistsRCFD 6 8 16 2 2 := by
            simpa using ExistsRCFD.blowup le_rfl (by decide : 1 ≤ 2) existsRCFD_six_eight_eight
          have h6 := (existsRCFD_add_eight_rows existsRCFD_six_twelve_sixteen_two_two h6_16
            hb_odd hb3).symm
          have h6' : ExistsRCFD 6 (4 * 4) (2 ^ 2 * b) 2 2 := by
            simpa [show (2 ^ 2 : ℕ) = 4 by decide] using h6
          exact ExistsRCFD.mono_degree hk2 (by omega) h6'
      · rcases (by omega : a = 3 ∨ 4 ≤ a) with rfl | ha4
        · exact ExistsRCFD.mono_degree hk2 (by omega)
            (existsRCFD_blowup_two_pow_mul (c := 3) le_rfl hb1 existsRCFD_seven_eight_sixteen.symm)
        · let a' := min a 11
          have ha'4 : 4 ≤ a' := le_min ha4 (by decide)
          have ha'_le_a : a' ≤ a := min_le_left a 11
          have hk_sum : k ≤ 4 + a' := by
            have : 4 + a' = min (a + 4) 15 := by omega
            rw [this]; exact le_min hka (by omega)
          have hpow16 : ExistsRCFD k (2 ^ 4) (2 ^ a') 2 2 :=
            (existsRCFD_pow_two_iff (q := 2) (M := 4) (N := a') (k := k)
              (by decide) (by decide) ha'4 hk2).mpr ⟨hk_sum, by omega, by simp [Prod.mk.injEq]⟩
          have h16 : ExistsRCFD k (4 * 4) (2 ^ a') 2 2 := by
            simpa [show (2 ^ 4 : ℕ) = 4 * 4 by decide] using hpow16
          exact existsRCFD_blowup_two_pow_mul ha'_le_a hb1 h16

/-- **Theorem 9 (, `lines 1437–1456`)**: unconditionally (under standard
Lean axioms), for every `m ≤ 5` and odd `b`, `ExistsRCFD k (4 * m) (2 ^ a * b) 2 2` holds iff
`(k, 4 * m, 2 ^ a * b, 2, 2)` is admissible and not `(3, 4 * r, 4, 2, 2)` or `(3, 4, 4 * r, 2, 2)`
for odd `r`. -/
theorem existsRCFD_four_mul_two_pow_mul_iff_of_le_five {k m a b : ℕ}
    (hm5 : m ≤ 5) (hb_odd : Odd b) :
    ExistsRCFD k (4 * m) (2 ^ a * b) 2 2 ↔
      IsAdmissibleRCFD k (4 * m) (2 ^ a * b) 2 2 ∧
        (∀ r : ℕ, Odd r → (k, 4 * m, 2 ^ a * b, 2, 2) ≠ (3, 4 * r, 4, 2, 2)) ∧
        (∀ r : ℕ, Odd r → (k, 4 * m, 2 ^ a * b, 2, 2) ≠ (3, 4, 4 * r, 2, 2)) := by
  refine ⟨fun h ↦ ⟨ExistsRCFD.isAdmissible h, fun r hr heq ↦ ?_, fun r hr heq ↦ ?_⟩,
    fun ⟨hAdm, hne1, hne2⟩ ↦ ?_⟩
  · simp only [Prod.mk.injEq, and_true] at heq
    rcases heq with ⟨rfl, hm_eq, ha_eq⟩
    rw [hm_eq, ha_eq] at h
    exact not_existsRCFD_three_four_mul_odd_four hr h
  · simp only [Prod.mk.injEq, and_true] at heq
    rcases heq with ⟨rfl, hm_eq, ha_eq⟩
    rw [hm_eq, ha_eq] at h
    exact not_existsRCFD_three_four_four_mul_odd hr h
  · have hm_pos : 1 ≤ m := (isAdmissible_four_mul_two_pow_mul_bounds hb_odd hAdm).2.1
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl | rfl | rfl
    · have hk7 : k ≤ 7 := by
        have := (isAdmissible_four_mul_two_pow_mul_bounds hb_odd hAdm).2.2.2.2.1; omega
      exact existsRCFD_four_mul_two_pow_mul_of_odd_le_seven (by decide) hb_odd hk7 hAdm hne1 hne2
    · exact existsRCFD_of_isAdmissible_of_even_two_or_four (Or.inl rfl) hb_odd hAdm
    · by_cases hk7 : k ≤ 7
      · exact existsRCFD_four_mul_two_pow_mul_of_odd_le_seven (by decide) hb_odd hk7 hAdm hne1 hne2
      · obtain ⟨_, _, hb1, _, hk4m, _⟩ := isAdmissible_four_mul_two_pow_mul_bounds hb_odd hAdm
        have hka := two_pow_le_add_two_of_admissible (by decide : Odd 3) hb_odd hAdm
        have hsub := (existsAbelianRCFD_twelve_two_pow_sub_two (k := k)
          (by omega) (by omega)).existsRCFD
        exact existsRCFD_blowup_two_pow_mul (by omega : k - 2 ≤ a) hb1 (by simpa using hsub)
    · exact existsRCFD_of_isAdmissible_of_even_two_or_four (Or.inr rfl) hb_odd hAdm
    · by_cases hk7 : k ≤ 7
      · exact existsRCFD_four_mul_two_pow_mul_of_odd_le_seven (by decide) hb_odd hk7 hAdm hne1 hne2
      · obtain ⟨_, _, hb1, _, hk4m, _⟩ := isAdmissible_four_mul_two_pow_mul_bounds hb_odd hAdm
        have hka := two_pow_le_add_two_of_admissible (by decide : Odd 5) hb_odd hAdm
        have hsub := (existsAbelianRCFD_twenty_two_pow_sub_two (k := k)
          (by omega) (by omega)).existsRCFD
        exact existsRCFD_blowup_two_pow_mul (by omega : k - 2 ≤ a) hb1 (by simpa using hsub)

/-- Direct forward implication form of Theorem 9. -/
theorem existsRCFD_of_isAdmissible_of_le_five {k m a b : ℕ} (hm5 : m ≤ 5) (hb_odd : Odd b)
    (hAdm : IsAdmissibleRCFD k (4 * m) (2 ^ a * b) 2 2)
    (hne1 : ∀ r : ℕ, Odd r → (k, 4 * m, 2 ^ a * b, 2, 2) ≠ (3, 4 * r, 4, 2, 2))
    (hne2 : ∀ r : ℕ, Odd r → (k, 4 * m, 2 ^ a * b, 2, 2) ≠ (3, 4, 4 * r, 2, 2)) :
    ExistsRCFD k (4 * m) (2 ^ a * b) 2 2 :=
  (existsRCFD_four_mul_two_pow_mul_iff_of_le_five hm5 hb_odd).mpr ⟨hAdm, hne1, hne2⟩

/-- Counterexample refuting the proof claim at `main.tex` `line 1448` that $I_7(8, 8, 2, 2)$ exists:
$2^7 = 128 \nmid 64 = 8 \cdot 8$. -/
theorem erratum_section5main_counterexample : ¬ ExistsRCFD 7 8 8 2 2 := fun h ↦ by
  have hdvd : 2 ^ 7 ∣ 8 * 8 := (ExistsRCFD.isAdmissible h).triviality.2.2.1
  revert hdvd; decide

/-! ### Section 7 Conjecture 2 and partial confirmations -/

/-- Sharpness note for Conjecture 2 (`OrthogonalArray.BinaryStrengthTwoHadamardConjecture`): the
tacit strength requirement `2 ≤ k` is necessary since no strength-`2` design can have fewer than `2`
factors (`¬ ExistsRCFD 1 8 8 2 2`). -/
theorem erratum_conj2_k_lt_two_counterexample : ¬ ExistsRCFD 1 8 8 2 2 := fun h ↦
  absurd h.le_degree (by decide)

private lemma exists_eq_two_pow_mul_odd {n : ℕ} (hn : 0 < n) :
    ∃ c b : ℕ, Odd b ∧ n = 2 ^ c * b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
    · have hk_pos : 0 < k := by omega
      have hk_lt : k < k + k := by omega
      obtain ⟨c, b, hb, hkeq⟩ := ih k hk_lt hk_pos
      refine ⟨c + 1, b, hb, ?_⟩
      rw [hkeq, pow_succ']; ring
    · exact ⟨0, n, hodd, by simp⟩

private lemma existsOA_four_mul_odd_three_le {b : ℕ} (hb_odd : Odd b) (hb3 : 3 ≤ b) :
    ExistsOA (4 * b) 7 2 2 := by
  have hoa12 : ExistsOA 12 7 2 2 :=
    (existsOA_four_mul_pred_two_of_le_five (m := 3) (by decide) (by decide)).mono_degree
      (by decide) (by decide)
  have hoa8 : ExistsOA 8 7 2 2 :=
    existsOA_four_mul_pred_two_of_le_five (m := 2) (by decide) (by decide)
  obtain ⟨x, rfl⟩ : ∃ x, b = 3 + 2 * x := ⟨(b - 3) / 2, by obtain ⟨t, rfl⟩ := hb_odd; omega⟩
  clear hb_odd hb3
  induction x with
  | zero => simpa using hoa12
  | succ x ih =>
    have hmul : 4 * (3 + 2 * (x + 1)) = 4 * (3 + 2 * x) + 8 := by ring
    rw [hmul]
    exact ih.add_rows hoa8

/-- **Conjecture 2 restricted to `1 ≤ m ≤ 5` (`main.tex` `line 1688`)**: assuming
`ExistsHadamardMatrix (4 * m)` and the remaining hypotheses of
`BinaryStrengthTwoHadamardConjecture`, `ExistsRCFD k (4 * m) (4 * n) 2 2` holds unconditionally. -/
theorem conjecture2_of_le_five {m n k : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5)
    (hmn : m ≤ n) (hk2 : 2 ≤ k) (hH : ExistsHadamardMatrix (4 * m))
    (hdvd : 2 ^ k ∣ 16 * m * n) (hk4m : k ≤ 4 * m - 1)
    (hne : ¬ (m = 1 ∧ Odd n)) : ExistsRCFD k (4 * m) (4 * n) 2 2 := by
  obtain ⟨c, b, hb_odd, hn_eq⟩ := exists_eq_two_pow_mul_odd (lt_of_lt_of_le hm1 hmn)
  let a := c + 2
  have ha2 : 2 ≤ a := by omega
  have h4n_eq : 4 * n = 2 ^ a * b := by
    rw [hn_eq]; dsimp [a]; rw [pow_add, show (2 ^ 2 : ℕ) = 4 by decide]; ring
  rw [h4n_eq]
  have hdvd' : 2 ^ k ∣ 4 * m * (2 ^ a * b) := by
    rwa [show 4 * m * (2 ^ a * b) = 16 * m * n by rw [← h4n_eq]; ring]
  have hoa_m : ExistsOA (4 * m) k 2 2 :=
    ((existsHadamardMatrix_four_mul_iff_existsOA_two hm1).mp hH).mono_degree hk2 hk4m
  have h15_odd : Odd 15 := ⟨7, rfl⟩
  have hoa_n : ExistsOA (2 ^ a * b) k 2 2 := by
    by_cases hc0 : c = 0
    · have ha_eq2 : a = 2 := by omega
      have hn_b : n = b := by rw [hn_eq, hc0]; simp
      have hm2 : 2 ≤ m := by
        by_contra hlt
        exact hne ⟨by omega, hn_b ▸ hb_odd⟩
      have hb3 : 3 ≤ b := by obtain ⟨t, rfl⟩ := hb_odd; omega
      have h4m_dvd : 4 * m ∣ 2 ^ 4 * 15 := by
        rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl | rfl <;> decide
      have hk_le6 : k ≤ 6 := by
        have h1 : 4 * m * (2 ^ 2 * b) ∣ 2 ^ 4 * 15 * (2 ^ 2 * b) :=
          Nat.mul_dvd_mul_right h4m_dvd _
        have h6 : 2 ^ k ∣ 2 ^ 6 * (15 * b) := by
          have heq : 4 * m * (2 ^ 2 * b) ∣ 2 ^ 6 * (15 * b) := by
            rwa [show 2 ^ 4 * 15 * (2 ^ 2 * b) = 2 ^ 6 * (15 * b) by ring] at h1
          exact dvd_trans (ha_eq2 ▸ hdvd') heq
        exact two_pow_dvd_two_pow_mul_odd (h15_odd.mul hb_odd) h6
      have hoa4b := (existsOA_four_mul_odd_three_le hb_odd hb3).mono_degree hk2 (by omega)
      rwa [ha_eq2, show (2 ^ 2 : ℕ) = 4 by decide]
    · have hc1 : 1 ≤ c := by omega
      have h4m_dvd : 4 * m ∣ 2 ^ 4 * 15 := by
        rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with
          rfl | rfl | rfl | rfl | rfl <;> decide
      have hk_lea4 : k ≤ a + 4 := by
        have h1 : 4 * m * (2 ^ a * b) ∣ 2 ^ 4 * 15 * (2 ^ a * b) :=
          Nat.mul_dvd_mul_right h4m_dvd _
        have heq : 4 * m * (2 ^ a * b) ∣ 2 ^ (a + 4) * (15 * b) := by
          rwa [show 2 ^ 4 * 15 * (2 ^ a * b) = 2 ^ (a + 4) * (15 * b) by rw [pow_add]; ring] at h1
        exact two_pow_dvd_two_pow_mul_odd (h15_odd.mul hb_odd) (dvd_trans hdvd' heq)
      have hk_pow : k ≤ (2 ^ a - 1) / (2 - 1) := by
        rw [Nat.div_one]
        rcases (by omega : a = 3 ∨ a = 4 ∨ 5 ≤ a) with ha3 | ha4 | ha5
        · rw [ha3]; omega
        · rw [ha4]; omega
        · have h32 : 2 ^ 5 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha5
          omega
      have hoa2a : ExistsOA (2 ^ a) k 2 2 :=
        existsOA_pow_two_of_isPrimePow (by decide : IsPrimePow 2) hk2 hk_pow
      exact hoa2a.rows_mul hb_odd.pos
  have hAdm : IsAdmissibleRCFD k (4 * m) (2 ^ a * b) 2 2 :=
    isAdmissibleRCFD_iff.mpr ⟨hdvd', hoa_m, hoa_n⟩
  refine existsRCFD_of_isAdmissible_of_le_five hm5 hb_odd hAdm (fun r hr heq ↦ ?_)
    (fun r hr heq ↦ ?_)
  · rcases Prod.ext_iff.mp heq with ⟨_, hrest1⟩
    rcases Prod.ext_iff.mp hrest1 with ⟨_, hrest2⟩
    rcases Prod.ext_iff.mp hrest2 with ⟨h2ab, _⟩
    dsimp only at h2ab
    have ha_eq2 : a = 2 := by
      by_contra hne_a
      have ha3 : 3 ≤ a := by omega
      have h8 : 8 ≤ 2 ^ a := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) ha3)
      have hle4 : 2 ^ a ≤ 2 ^ a * b := Nat.le_mul_of_pos_right _ hb_odd.pos
      omega
    have hb1 : b = 1 := by rw [ha_eq2] at h2ab; omega
    have hc0 : c = 0 := by omega
    have hn1 : n = 1 := by rw [hn_eq, hc0, hb1]; simp
    exact hne ⟨by omega, hn1 ▸ ⟨0, rfl⟩⟩
  · rcases Prod.ext_iff.mp heq with ⟨_, hrest1⟩
    rcases Prod.ext_iff.mp hrest1 with ⟨h4m, hrest2⟩
    rcases Prod.ext_iff.mp hrest2 with ⟨h2ab, _⟩
    dsimp only at h4m h2ab
    have hm_eq1 : m = 1 := by omega
    have hc0 : c = 0 := by
      by_contra hne_c
      have ha3 : 3 ≤ a := by omega
      have hdvd8 : 8 ∣ 4 * r := h2ab ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ha3) b
      have h2r : 2 ∣ r := by omega
      exact absurd h2r hr.not_two_dvd_nat
    have hnb : n = b := by rw [hn_eq, hc0]; simp
    exact hne ⟨hm_eq1, hnb ▸ hb_odd⟩

/-- Unconditional confirmation of Conjecture 2 for `1 ≤ m ≤ 5` (`main.tex` `line 1688`),
discharging `ExistsHadamardMatrix (4 * m)` via Paley / Sylvester matrices. -/
theorem conjecture2_of_le_five_unconditional {m n k : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5)
    (hmn : m ≤ n) (hk2 : 2 ≤ k) (hdvd : 2 ^ k ∣ 16 * m * n) (hk4m : k ≤ 4 * m - 1)
    (hne : ¬ (m = 1 ∧ Odd n)) : ExistsRCFD k (4 * m) (4 * n) 2 2 :=
  conjecture2_of_le_five hm1 hm5 hmn hk2
    (existsHadamardMatrix_four_mul_of_le_five hm1 hm5) hdvd hk4m hne

/-- Section 7 partial confirmation for `m = 6` (`main.tex` `lines 1691–1692`):
$I_{k+3}(24, 2^k, 2, 2)$ exists for `12 ≤ k ≤ 20`. -/
theorem existsRCFD_twentyFour_two_pow_add_three {k : ℕ} (hk12 : 12 ≤ k) (hk20 : k ≤ 20) :
    ExistsRCFD (k + 3) 24 (2 ^ k) 2 2 := by
  have h := existsRCFD_of_existsHadamardMatrix_four_mul (b := 3) (α := 3)
    (by decide) existsHadamardMatrix_twelve (by decide) (by omega) (by omega)
  simpa using h

end Papers.arxiv_2207_02397
