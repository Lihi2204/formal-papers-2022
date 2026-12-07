module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_14152.AlgorithmBounds

/-!
# Certified Small-`n` Algorithm Descent Bounds (`5 ≤ n < 400`) and `H_{200}` Brackets

This module certifies the exact relationship between the harmonic starting value `aSeq n`,
`inV1Locus n`, and the unique `v1Cost` minimizer `kStar n` for every integer `5 ≤ n < 400` via
eight chunked `decide` computations, while simultaneously certifying tight rational brackets for
the 200th harmonic partial sum `harmonicSqSumQ 200`. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `small_n_algo_spec`: for every `5 ≤ n < 400`, `aSeq n ≤ kStar n`,
  `inV1Locus n (aSeq n) ∨ inV1Locus n (aSeq n + 1)`, and
  `¬ inV1Locus n (kStar n + 1) ∨ v1Cost n (kStar n) < v1Cost n (kStar n + 1)`.
- `harmonicSqSumQ_200_bounds`: exact rational enclosure
  `163994565 / 100000000 ≤ harmonicSqSumQ 200 ≤ 163994750 / 100000000`.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Section 4 (Definition 4.7 and Subsection 4.9 Algorithm `(i)–(iv)`, lines 874–908): small-`n`
    verification of starting admissibility, descent direction, and strict uniqueness of
    `kStar n` for `5 ≤ n < 400`, plus `H_{200}` bounds preparing the `400 ≤ n` analytic proof.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2207_14152

private lemma v1RatXY_eq (X Y : ℝ) :
    v1RatXY X Y =
      (X ^ 4 * Y ^ 2 + 2 * X ^ 4 + 4 * X ^ 2 * Y ^ 4 - 20 * X ^ 2 * Y ^ 2 + 54 * X ^ 2 -
          4 * Y ^ 4 + 27 * Y ^ 2) /
        (96 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 2) := rfl

private lemma v1IrrXY_eq (X Y : ℝ) :
    v1IrrXY X Y =
      X * Y * (X ^ 2 - 2 * Y ^ 2 + 9) /
        (48 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 2) := rfl

private lemma v1Cost_eq (n k : ℕ) :
    v1Cost n k =
      let X : ℝ := 2 * (k : ℝ) + 1
      let Y : ℝ := (n : ℝ) - 2 * (k : ℝ) - 1
      v1RatXY X Y - v1IrrXY X Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9)) := rfl

/-! ### Exact Integer `V1` Comparison and `checkSmallOne` Soundness -/

private def inV1B (n k : ℕ) : Bool :=
  (1 ≤ k) && (k < n / 2) && (3 * k ≤ n) && (2 * (n - 2 * k - 1) ^ 2 < (2 * k + 1) ^ 2)

private lemma inV1B_eq_true_iff (n k : ℕ) : inV1B n k = true ↔ inV1Locus n k := by
  simp only [inV1B, Bool.and_eq_true, decide_eq_true_eq, inV1Locus_def, and_assoc]

private def v1PartsZ (n k : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let X : ℤ := 2 * (k : ℤ) + 1
  let Y : ℤ := (n : ℤ) - 2 * (k : ℤ) - 1
  let X2 := X * X
  let Y2 := Y * Y
  let d := X2 * Y2 - 2 * X2 + Y2
  let S := 2 * (X2 - 2 * Y2 + 9)
  let r := X2 * X2 * Y2 + 2 * X2 * X2 + 4 * X2 * Y2 * Y2 -
    20 * X2 * Y2 + 54 * X2 - 4 * Y2 * Y2 + 27 * Y2
  let b := 2 * X * Y * (X2 - 2 * Y2 + 9)
  (r, b, d * d, S)

private lemma v1PartsZ_alg {X Y S d : ℝ} (hd : d ≠ 0) :
    96 * (d * d) *
        ((X ^ 4 * Y ^ 2 + 2 * X ^ 4 + 4 * X ^ 2 * Y ^ 4 - 20 * X ^ 2 * Y ^ 2 + 54 * X ^ 2 -
            4 * Y ^ 4 + 27 * Y ^ 2) / (96 * d ^ 2) -
          X * Y * (X ^ 2 - 2 * Y ^ 2 + 9) / (48 * d ^ 2) * S) =
      X ^ 2 * X ^ 2 * Y ^ 2 + 2 * X ^ 2 * X ^ 2 + 4 * X ^ 2 * Y ^ 2 * Y ^ 2 -
        20 * X ^ 2 * Y ^ 2 + 54 * X ^ 2 - 4 * Y ^ 2 * Y ^ 2 + 27 * Y ^ 2 -
        2 * X * Y * (X ^ 2 - 2 * Y ^ 2 + 9) * S := by
  field_simp [hd]
  ring

private lemma v1PartsZ_sound {n k : ℕ} (hin : inV1Locus n k) :
    let p := v1PartsZ n k
    0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧
      96 * (p.2.2.1 : ℝ) * v1Cost n k = (p.1 : ℝ) - (p.2.1 : ℝ) * Real.sqrt (p.2.2.2 : ℝ) := by
  obtain ⟨hk1, hkN, _, hsq⟩ := hin
  have h2k : 2 * k + 1 ≤ n := by omega
  let X : ℤ := 2 * (k : ℤ) + 1
  let Y : ℤ := (n : ℤ) - 2 * (k : ℤ) - 1
  have hX3 : 3 ≤ X := by dsimp only [X]; omega
  have hY1 : 1 ≤ Y := by dsimp only [Y]; omega
  have hXY_sq : 2 * Y ^ 2 < X ^ 2 := by
    have h1 : (2 * ((n - 2 * k - 1 : ℕ) : ℤ) ^ 2) < ((2 * k + 1 : ℕ) : ℤ) ^ 2 := by
      exact_mod_cast hsq
    have hY_nat : ((n - 2 * k - 1 : ℕ) : ℤ) = Y := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hX_nat : ((2 * k + 1 : ℕ) : ℤ) = X := by push_cast; ring
    rw [hY_nat, hX_nat] at h1
    exact h1
  have hd_ne : X * X * (Y * Y) - 2 * (X * X) + Y * Y ≠ 0 := by
    rcases (by omega : Y = 1 ∨ 2 ≤ Y) with hYeq1 | hY2
    · rw [hYeq1]; nlinarith
    · have hY2p : 0 < Y * Y - 2 := by nlinarith
      have hX2p : 0 < X * X := by nlinarith
      have h1 : 0 < X * X * (Y * Y - 2) + Y * Y := by nlinarith
      linarith
  have hden_pos : 0 < (X * X * (Y * Y) - 2 * (X * X) + Y * Y) *
      (X * X * (Y * Y) - 2 * (X * X) + Y * Y) := mul_self_pos.mpr hd_ne
  have hQ_pos : 0 < X * X - 2 * (Y * Y) + 9 := by nlinarith [sq X, sq Y]
  have hb_pos : 0 < 2 * X * Y * (X * X - 2 * (Y * Y) + 9) := by positivity
  have hS_pos : 0 < 2 * (X * X - 2 * (Y * Y) + 9) := by positivity
  refine ⟨hb_pos, hden_pos, hS_pos, ?_⟩
  have hd_ne_r : ((X : ℝ) ^ 2 * (Y : ℝ) ^ 2 - 2 * (X : ℝ) ^ 2 + (Y : ℝ) ^ 2) ≠ 0 := by
    exact_mod_cast (by simpa only [← sq] using hd_ne)
  rw [v1Cost_eq]
  dsimp only
  rw [v1RatXY_eq, v1IrrXY_eq]
  have hX_r : 2 * (k : ℝ) + 1 = (X : ℝ) := by dsimp only [X]; push_cast; ring
  have hY_r : (n : ℝ) - 2 * (k : ℝ) - 1 = (Y : ℝ) := by dsimp only [Y]; push_cast; ring
  dsimp only [v1PartsZ]
  push_cast
  simp only [hX_r, hY_r]
  have hsqX : (X : ℝ) * (X : ℝ) = (X : ℝ) ^ 2 := (sq _).symm
  have hsqY : (Y : ℝ) * (Y : ℝ) = (Y : ℝ) ^ 2 := (sq _).symm
  rw [hsqX, hsqY]
  exact v1PartsZ_alg hd_ne_r

private def checkV1LtPure (n k₁ k₂ : ℕ) : Bool :=
  let (r₁, b₁, den₁, S₁) := v1PartsZ n k₁
  let (r₂, b₂, den₂, S₂) := v1PartsZ n k₂
  let R := r₁ * den₂ - r₂ * den₁
  let U := b₁ * den₂
  let V := b₂ * den₁
  if 0 ≤ R then
    let M := U ^ 2 * S₁ - R ^ 2 - V ^ 2 * S₂
    (0 < M) && (4 * R ^ 2 * V ^ 2 * S₂ < M ^ 2)
  else
    let P := -R
    let M := V ^ 2 * S₂ - P ^ 2 - U ^ 2 * S₁
    (M ≤ 0) || (M ^ 2 < 4 * P ^ 2 * U ^ 2 * S₁)

private lemma checkV1LtPure_sound {n k₁ k₂ : ℕ} (h1 : inV1Locus n k₁) (h2 : inV1Locus n k₂)
    (hchk : checkV1LtPure n k₁ k₂ = true) : v1Cost n k₁ < v1Cost n k₂ := by
  obtain ⟨hb1, hden1, hS1, heq1⟩ := v1PartsZ_sound h1
  obtain ⟨hb2, hden2, hS2, heq2⟩ := v1PartsZ_sound h2
  let p₁ := v1PartsZ n k₁
  let p₂ := v1PartsZ n k₂
  let r₁ := p₁.1; let b₁ := p₁.2.1; let den₁ := p₁.2.2.1; let S₁ := p₁.2.2.2
  let r₂ := p₂.1; let b₂ := p₂.2.1; let den₂ := p₂.2.2.1; let S₂ := p₂.2.2.2
  let R : ℤ := r₁ * den₂ - r₂ * den₁
  let U : ℤ := b₁ * den₂
  let V : ℤ := b₂ * den₁
  have hden1_r : (0 : ℝ) < den₁ := Int.cast_pos.mpr hden1
  have hden2_r : (0 : ℝ) < den₂ := Int.cast_pos.mpr hden2
  have hU_pos : (0 : ℝ) < U := Int.cast_pos.mpr (mul_pos hb1 hden2)
  have hV_pos : (0 : ℝ) < V := Int.cast_pos.mpr (mul_pos hb2 hden1)
  have hS1_pos : (0 : ℝ) < S₁ := Int.cast_pos.mpr hS1
  have hS2_pos : (0 : ℝ) < S₂ := Int.cast_pos.mpr hS2
  have hsq1 : Real.sqrt (S₁ : ℝ) ^ 2 = (S₁ : ℝ) := Real.sq_sqrt hS1_pos.le
  have hsq2 : Real.sqrt (S₂ : ℝ) ^ 2 = (S₂ : ℝ) := Real.sq_sqrt hS2_pos.le
  suffices hgoal : (R : ℝ) + (V : ℝ) * Real.sqrt (S₂ : ℝ) < (U : ℝ) * Real.sqrt (S₁ : ℝ) by
    have hdiff : 96 * (den₁ : ℝ) * (den₂ : ℝ) * (v1Cost n k₁ - v1Cost n k₂) =
        (R : ℝ) - ((U : ℝ) * Real.sqrt (S₁ : ℝ) - (V : ℝ) * Real.sqrt (S₂ : ℝ)) := by
      have hid : 96 * (den₁ : ℝ) * (den₂ : ℝ) * (v1Cost n k₁ - v1Cost n k₂) =
          (den₂ : ℝ) * (96 * (den₁ : ℝ) * v1Cost n k₁) -
            (den₁ : ℝ) * (96 * (den₂ : ℝ) * v1Cost n k₂) := by ring
      rw [hid, heq1, heq2]
      dsimp only [R, U, V]
      push_cast
      ring
    have hneg : 96 * (den₁ : ℝ) * (den₂ : ℝ) * (v1Cost n k₁ - v1Cost n k₂) < 0 := by
      linarith only [hdiff, hgoal]
    have hfac : 0 < 96 * (den₁ : ℝ) * (den₂ : ℝ) := by positivity
    nlinarith only [hneg, hfac]
  dsimp only [checkV1LtPure] at hchk
  change (if 0 ≤ R then _ else _) = true at hchk
  split_ifs at hchk with hR
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hM, hsq_lt⟩
    have hR_r : (0 : ℝ) ≤ R := by exact_mod_cast hR
    have hM_r : (0 : ℝ) < (U : ℝ) ^ 2 * (S₁ : ℝ) - (R : ℝ) ^ 2 - (V : ℝ) ^ 2 * (S₂ : ℝ) := by
      exact_mod_cast hM
    have hsq_r : 4 * (R : ℝ) ^ 2 * (V : ℝ) ^ 2 * (S₂ : ℝ) <
        ((U : ℝ) ^ 2 * (S₁ : ℝ) - (R : ℝ) ^ 2 - (V : ℝ) ^ 2 * (S₂ : ℝ)) ^ 2 := by
      exact_mod_cast hsq_lt
    have h2RV_nn : 0 ≤ 2 * (R : ℝ) * (V : ℝ) * Real.sqrt (S₂ : ℝ) := by positivity
    have h2RV_sq : (2 * (R : ℝ) * (V : ℝ) * Real.sqrt (S₂ : ℝ)) ^ 2 =
        4 * (R : ℝ) ^ 2 * (V : ℝ) ^ 2 * (S₂ : ℝ) := by
      nlinarith [hsq2]
    have h2RV_lt : 2 * (R : ℝ) * (V : ℝ) * Real.sqrt (S₂ : ℝ) <
        (U : ℝ) ^ 2 * (S₁ : ℝ) - (R : ℝ) ^ 2 - (V : ℝ) ^ 2 * (S₂ : ℝ) := by
      nlinarith only [h2RV_nn, hM_r, h2RV_sq, hsq_r]
    have hsq_goal : ((R : ℝ) + (V : ℝ) * Real.sqrt (S₂ : ℝ)) ^ 2 <
        ((U : ℝ) * Real.sqrt (S₁ : ℝ)) ^ 2 := by
      nlinarith only [h2RV_lt, hsq1, hsq2]
    have hL_nn : 0 ≤ (R : ℝ) + (V : ℝ) * Real.sqrt (S₂ : ℝ) := by positivity
    have hU_nn : 0 ≤ (U : ℝ) * Real.sqrt (S₁ : ℝ) := by positivity
    nlinarith only [hsq_goal, hL_nn, hU_nn]
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    have hP_pos : (0 : ℝ) < -R := by
      have : R < 0 := not_le.mp hR
      exact_mod_cast (by omega : 0 < -R)
    have h2PU_pos : 0 < 2 * (-(R : ℝ)) * (U : ℝ) * Real.sqrt (S₁ : ℝ) := by positivity
    have hM_lt : (V : ℝ) ^ 2 * (S₂ : ℝ) - (-(R : ℝ)) ^ 2 - (U : ℝ) ^ 2 * (S₁ : ℝ) <
        2 * (-(R : ℝ)) * (U : ℝ) * Real.sqrt (S₁ : ℝ) := by
      rcases hchk with hM | hsq_lt
      · have hM_r : (V : ℝ) ^ 2 * (S₂ : ℝ) - (-(R : ℝ)) ^ 2 - (U : ℝ) ^ 2 * (S₁ : ℝ) ≤ 0 := by
          exact_mod_cast hM
        linarith only [hM_r, h2PU_pos]
      · have hsq_r : ((V : ℝ) ^ 2 * (S₂ : ℝ) - (-(R : ℝ)) ^ 2 - (U : ℝ) ^ 2 * (S₁ : ℝ)) ^ 2 <
            4 * (-(R : ℝ)) ^ 2 * (U : ℝ) ^ 2 * (S₁ : ℝ) := by
          exact_mod_cast hsq_lt
        have h2PU_sq : (2 * (-(R : ℝ)) * (U : ℝ) * Real.sqrt (S₁ : ℝ)) ^ 2 =
            4 * (-(R : ℝ)) ^ 2 * (U : ℝ) ^ 2 * (S₁ : ℝ) := by
          nlinarith [hsq1]
        nlinarith only [h2PU_pos, h2PU_sq, hsq_r]
    have hsq_goal : ((V : ℝ) * Real.sqrt (S₂ : ℝ)) ^ 2 <
        (-(R : ℝ) + (U : ℝ) * Real.sqrt (S₁ : ℝ)) ^ 2 := by
      nlinarith only [hM_lt, hsq1, hsq2]
    have hL_nn : 0 ≤ (V : ℝ) * Real.sqrt (S₂ : ℝ) := by positivity
    have hU_nn : 0 ≤ -(R : ℝ) + (U : ℝ) * Real.sqrt (S₁ : ℝ) := by positivity
    have hlt : (V : ℝ) * Real.sqrt (S₂ : ℝ) < -(R : ℝ) + (U : ℝ) * Real.sqrt (S₁ : ℝ) := by
      nlinarith only [hsq_goal, hL_nn, hU_nn]
    linarith only [hlt]

private def checkSmallOne (n aVal ks : ℕ) : Bool :=
  inV1B n ks &&
  (!inV1B n (ks - 1) || checkV1LtPure n ks (ks - 1)) &&
  (!inV1B n (ks + 1) || checkV1LtPure n ks (ks + 1)) &&
  (aVal ≤ ks) &&
  (inV1B n aVal || inV1B n (aVal + 1))

private lemma checkSmallOne_sound {n aVal ks : ℕ} (hn : 5 ≤ n) (ha : aSeq n = aVal)
    (hchk : checkSmallOne n aVal ks = true) :
    aSeq n ≤ kStar n ∧ (inV1Locus n (aSeq n) ∨ inV1Locus n (aSeq n + 1)) ∧
      (¬ inV1Locus n (kStar n + 1) ∨ v1Cost n (kStar n) < v1Cost n (kStar n + 1)) := by
  simp only [checkSmallOne, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hksB, hpredB⟩, hsuccB⟩, hale⟩, haB⟩
  have hks_in : inV1Locus n ks := (inV1B_eq_true_iff n ks).mp hksB
  have hpred : ¬ inV1Locus n (ks - 1) ∨ v1Cost n ks < v1Cost n (ks - 1) := by
    rcases hpredB with hp | hp
    · exact Or.inl ((inV1B_eq_true_iff n (ks - 1)).not.mp (by simp [hp]))
    · by_cases hin : inV1Locus n (ks - 1)
      · exact Or.inr (checkV1LtPure_sound hks_in hin hp)
      · exact Or.inl hin
  have hsucc : ¬ inV1Locus n (ks + 1) ∨ v1Cost n ks < v1Cost n (ks + 1) := by
    rcases hsuccB with hs | hs
    · exact Or.inl ((inV1B_eq_true_iff n (ks + 1)).not.mp (by simp [hs]))
    · by_cases hin : inV1Locus n (ks + 1)
      · exact Or.inr (checkV1LtPure_sound hks_in hin hs)
      · exact Or.inl hin
  have hL := L1_spec hn
  have hkS := kStar_spec hn
  have hks_range := (hL.2.2.2 ks).mp hks_in
  have hks_eq : ks = kStar n := by
    rcases lt_trichotomy ks (kStar n) with hlt | heq | hgt
    · have hin1 : inV1Locus n (ks + 1) := (hL.2.2.2 _).mpr ⟨by omega, by omega⟩
      rcases hsucc with hnot | hlt1
      · exact absurd hin1 hnot
      · have hdec := v1Cost_strict_dec_below_kStar hn ks hks_range.1 hlt
        linarith only [hlt1, hdec]
    · exact heq
    · have hin1 : inV1Locus n (ks - 1) := (hL.2.2.2 _).mpr ⟨by omega, by omega⟩
      rcases hpred with hnot | hlt1
      · exact absurd hin1 hnot
      · rcases eq_or_lt_of_le (by omega : kStar n ≤ ks - 1) with heq1 | hlt2
        · have hle := hkS.2.2.2.1 ks hks_in
          rw [heq1] at hle
          linarith only [hlt1, hle]
        · have hinc := v1Cost_strict_inc_above_kStar hn (ks - 1) hlt2 (by omega)
          rw [show ks - 1 + 1 = ks by omega] at hinc
          linarith only [hlt1, hinc]
  subst ks
  have ha_in : inV1Locus n (aSeq n) ∨ inV1Locus n (aSeq n + 1) := by
    rw [ha]
    rcases haB with h | h
    · exact Or.inl ((inV1B_eq_true_iff n aVal).mp h)
    · exact Or.inr ((inV1B_eq_true_iff n (aVal + 1)).mp h)
  exact ⟨ha ▸ hale, ha_in, hsucc⟩

/-! ### Integer Harmonic Sums and Chunked `decide` Soundness (`5 ≤ n < 400`) -/

private def natHarmonicLo' (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => natHarmonicLo' D n + D / (n + 1) ^ 2

private def natHarmonicHi' (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => natHarmonicHi' D n + (D + (n + 1) ^ 2 - 1) / (n + 1) ^ 2

private lemma harmonicSqSumQ_pos' {N : ℕ} (hN : 1 ≤ N) : 0 < harmonicSqSumQ N := by
  rw [harmonicSqSumQ_def]
  exact Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, by norm_num⟩

private lemma harmonicSqSumQ_succ' (N : ℕ) :
    harmonicSqSumQ (N + 1) = harmonicSqSumQ N + 1 / ((N + 1 : ℕ) : ℚ) ^ 2 := by
  rw [harmonicSqSumQ_def, harmonicSqSumQ_def, Finset.sum_Icc_succ_top (by omega)]

private lemma natHarmonic_bounds' {D : ℕ} (hD : 0 < D) (N : ℕ) :
    (natHarmonicLo' D N : ℚ) / (D : ℚ) ≤ harmonicSqSumQ N ∧
      harmonicSqSumQ N ≤ (natHarmonicHi' D N : ℚ) / (D : ℚ) := by
  have hDr : (0 : ℚ) < D := Nat.cast_pos.mpr hD
  induction N with
  | zero => simp [natHarmonicLo', natHarmonicHi', harmonicSqSumQ_def]
  | succ N ih =>
    rw [natHarmonicLo', natHarmonicHi', harmonicSqSumQ_succ']
    have hm_pos : 0 < (N + 1) ^ 2 := by positivity
    have hm_r : (0 : ℚ) < ((N + 1 : ℕ) : ℚ) ^ 2 := by positivity
    have hlo_nat : (D / (N + 1) ^ 2) * (N + 1) ^ 2 ≤ D := Nat.div_mul_le_self D _
    have hlo_q : ((D / (N + 1) ^ 2 : ℕ) : ℚ) / (D : ℚ) ≤ 1 / ((N + 1 : ℕ) : ℚ) ^ 2 := by
      rw [div_le_div_iff₀ hDr hm_r]
      have : ((D / (N + 1) ^ 2 : ℕ) : ℚ) * ((N + 1 : ℕ) : ℚ) ^ 2 ≤ (D : ℚ) := by
        exact_mod_cast hlo_nat
      linarith
    have hlt_nat : D + (N + 1) ^ 2 - 1 <
        ((D + (N + 1) ^ 2 - 1) / (N + 1) ^ 2) * (N + 1) ^ 2 + (N + 1) ^ 2 :=
      Nat.lt_div_mul_add hm_pos
    have hhi_nat : D ≤ ((D + (N + 1) ^ 2 - 1) / (N + 1) ^ 2) * (N + 1) ^ 2 := by omega
    have hhi_q : 1 / ((N + 1 : ℕ) : ℚ) ^ 2 ≤
        (((D + (N + 1) ^ 2 - 1) / (N + 1) ^ 2 : ℕ) : ℚ) / (D : ℚ) := by
      rw [div_le_div_iff₀ hm_r hDr]
      have : (D : ℚ) ≤ (((D + (N + 1) ^ 2 - 1) / (N + 1) ^ 2 : ℕ) : ℚ) *
          ((N + 1 : ℕ) : ℚ) ^ 2 := by
        exact_mod_cast hhi_nat
      linarith
    push_cast at hlo_q hhi_q ⊢
    rw [add_div, add_div]
    exact ⟨by linarith [ih.1, hlo_q], by linarith [ih.2, hhi_q]⟩

private lemma aSeq_eq_of_bounds' {n k : ℕ} (hn : 2 ≤ n)
    (hlo : (k : ℚ) * harmonicSqSumQ (n / 2) ≤ ((n / 2 : ℕ) : ℚ))
    (hhi : ((n / 2 : ℕ) : ℚ) < ((k + 1 : ℕ) : ℚ) * harmonicSqSumQ (n / 2)) :
    aSeq n = k := by
  have hn1 : ¬ n ≤ 1 := by omega
  have hH : 0 < harmonicSqSumQ (n / 2) := harmonicSqSumQ_pos' (by omega)
  rw [aSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn1]
  refine Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) hH.le) |>.mpr ⟨?_, ?_⟩
  · exact (le_div_iff₀ hH).mpr hlo
  · exact (div_lt_iff₀ hH).mpr (by simpa using hhi)

private def checkChunk (N lo hi loEnd hiEnd : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => (lo == loEnd) && (hi == hiEnd)
  | a :: aRest, k0 :: k1 :: kRest =>
      let D := 100000000
      let lo' := lo + D / N ^ 2
      let hi' := hi + (D + N ^ 2 - 1) / N ^ 2
      (a * hi' ≤ N * D) && (N * D < (a + 1) * lo') &&
      (!(5 ≤ 2 * N && 2 * N < 400) || checkSmallOne (2 * N) a k0) &&
      (!(5 ≤ 2 * N + 1 && 2 * N + 1 < 400) || checkSmallOne (2 * N + 1) a k1) &&
      checkChunk (N + 1) lo' hi' loEnd hiEnd aRest kRest
  | _, _ => false

private lemma checkChunk_sound (N lo hi loEnd hiEnd : ℕ) (hN : 1 ≤ N)
    (hlo : lo = natHarmonicLo' 100000000 (N - 1))
    (hhi : hi = natHarmonicHi' 100000000 (N - 1))
    (aC kC : List ℕ) (hchk : checkChunk N lo hi loEnd hiEnd aC kC = true) :
    natHarmonicLo' 100000000 (N - 1 + aC.length) = loEnd ∧
    natHarmonicHi' 100000000 (N - 1 + aC.length) = hiEnd ∧
    ∀ i, i < aC.length →
      (5 ≤ 2 * (N + i) → 2 * (N + i) < 400 →
        aSeq (2 * (N + i)) ≤ kStar (2 * (N + i)) ∧
        (inV1Locus (2 * (N + i)) (aSeq (2 * (N + i))) ∨
          inV1Locus (2 * (N + i)) (aSeq (2 * (N + i)) + 1)) ∧
        (¬ inV1Locus (2 * (N + i)) (kStar (2 * (N + i)) + 1) ∨
          v1Cost (2 * (N + i)) (kStar (2 * (N + i))) <
            v1Cost (2 * (N + i)) (kStar (2 * (N + i)) + 1))) ∧
      (5 ≤ 2 * (N + i) + 1 → 2 * (N + i) + 1 < 400 →
        aSeq (2 * (N + i) + 1) ≤ kStar (2 * (N + i) + 1) ∧
        (inV1Locus (2 * (N + i) + 1) (aSeq (2 * (N + i) + 1)) ∨
          inV1Locus (2 * (N + i) + 1) (aSeq (2 * (N + i) + 1) + 1)) ∧
        (¬ inV1Locus (2 * (N + i) + 1) (kStar (2 * (N + i) + 1) + 1) ∨
          v1Cost (2 * (N + i) + 1) (kStar (2 * (N + i) + 1)) <
            v1Cost (2 * (N + i) + 1) (kStar (2 * (N + i) + 1) + 1))) := by
  induction aC generalizing N lo hi kC with
  | nil =>
    cases kC with
    | nil =>
      simp only [checkChunk, Bool.and_eq_true, beq_iff_eq] at hchk
      refine ⟨?_, ?_, fun i hiL ↦ by simp at hiL⟩
      · simpa [← hlo] using hchk.1
      · simpa [← hhi] using hchk.2
    | cons _ _ => simp [checkChunk] at hchk
  | cons a aRest ih =>
    rcases kC with _ | ⟨k0, _ | ⟨k1, kRest⟩⟩
    · simp [checkChunk] at hchk
    · simp [checkChunk] at hchk
    · simp only [checkChunk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨hle, hlt⟩, hk0⟩, hk1⟩, hrest⟩
      have hN1 : N - 1 + 1 = N := by omega
      have hlo' : lo + 100000000 / N ^ 2 = natHarmonicLo' 100000000 N := by
        conv_rhs => rw [← hN1, natHarmonicLo']
        rw [hlo, hN1]
      have hhi' : hi + (100000000 + N ^ 2 - 1) / N ^ 2 = natHarmonicHi' 100000000 N := by
        conv_rhs => rw [← hN1, natHarmonicHi']
        rw [hhi, hN1]
      have ih' := ih (N + 1) (lo + 100000000 / N ^ 2) (hi + (100000000 + N ^ 2 - 1) / N ^ 2)
        (by omega) (by simpa [Nat.add_sub_cancel] using hlo')
        (by simpa [Nat.add_sub_cancel] using hhi') kRest hrest
      have hlen : N - 1 + (a :: aRest).length = (N + 1) - 1 + aRest.length := by
        simp; omega
      refine ⟨hlen ▸ ih'.1, hlen ▸ ih'.2.1, fun i hiL ↦ ?_⟩
      rcases i with _ | i
      · simp only [Nat.add_zero]
        have hbd := natHarmonic_bounds' (D := 100000000) (by norm_num) N
        have hDr : (0 : ℚ) < 100000000 := by norm_num
        have hlo_q : (N : ℚ) < ((a + 1 : ℕ) : ℚ) * harmonicSqSumQ N := by
          have hlt_q : (N : ℚ) * (100000000 : ℚ) <
              ((a + 1 : ℕ) : ℚ) * (natHarmonicLo' 100000000 N : ℚ) := by
            exact_mod_cast (hlo' ▸ hlt)
          have h1 : (N : ℚ) <
              ((a + 1 : ℕ) : ℚ) * ((natHarmonicLo' 100000000 N : ℚ) / 100000000) := by
            rw [← mul_div_assoc, lt_div_iff₀ hDr]; exact hlt_q
          nlinarith [hbd.1, show (0 : ℚ) ≤ ((a + 1 : ℕ) : ℚ) by positivity]
        have hhi_q : (a : ℚ) * harmonicSqSumQ N ≤ (N : ℚ) := by
          have hle_q : (a : ℚ) * (natHarmonicHi' 100000000 N : ℚ) ≤
              (N : ℚ) * (100000000 : ℚ) := by
            exact_mod_cast (hhi' ▸ hle)
          have h1 : (a : ℚ) * ((natHarmonicHi' 100000000 N : ℚ) / 100000000) ≤ (N : ℚ) := by
            rw [← mul_div_assoc, div_le_iff₀ hDr]; exact hle_q
          nlinarith [hbd.2, show (0 : ℚ) ≤ (a : ℚ) by positivity]
        have hd0 : (2 * N) / 2 = N := by omega
        have hd1 : (2 * N + 1) / 2 = N := by omega
        have ha0 : aSeq (2 * N) = a :=
          aSeq_eq_of_bounds' (by omega) (by simpa [hd0] using hhi_q) (by simpa [hd0] using hlo_q)
        have ha1 : aSeq (2 * N + 1) = a :=
          aSeq_eq_of_bounds' (by omega) (by simpa [hd1] using hhi_q) (by simpa [hd1] using hlo_q)
        constructor
        · intro h5 h400
          have hk0' : checkSmallOne (2 * N) a k0 = true := by
            rcases hk0 with hk0 | hk0
            · exfalso; simp [h5, h400] at hk0
            · exact hk0
          exact checkSmallOne_sound h5 ha0 hk0'
        · intro h5 h400
          have hk1' : checkSmallOne (2 * N + 1) a k1 = true := by
            rcases hk1 with hk1 | hk1
            · exfalso; simp [h5, h400] at hk1
            · exact hk1
          exact checkSmallOne_sound h5 ha1 hk1'
      · have hi' : i < aRest.length := by simpa using hiL
        have hstep := ih'.2.2 i hi'
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep

private def aC0 : List ℕ :=
  [1, 1, 2, 2, 3, 4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15]
private def kC0 : List ℕ :=
  [0, 0, 0, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 9, 9, 9,
   10, 10, 10, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15]
private lemma chk0 : checkChunk 1 0 0 160572332 160572348 aC0 kC0 = true := by decide

private def aC1 : List ℕ :=
  [16, 16, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 24, 24, 25, 25, 26, 27, 27, 28, 28, 29,
   30, 30]
private def kC1 : List ℕ :=
  [16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 22,
   23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 30,
   30, 30, 30, 31]
private lemma chk1 :
    checkChunk 26 160572332 160572348 162513256 162513295 aC1 kC1 = true := by decide

private def aC2 : List ℕ :=
  [31, 31, 32, 33, 33, 34, 35, 35, 36, 36, 37, 38, 38, 39, 39, 40, 41, 41, 42, 42, 43, 44, 44,
   45, 45]
private def kC2 : List ℕ :=
  [31, 31, 32, 32, 32, 33, 33, 33, 34, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38,
   38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45,
   45, 45, 46, 46]
private lemma chk2 :
    checkChunk 51 162513256 162513295 163168892 163168956 aC2 kC2 = true := by decide

private def aC3 : List ℕ :=
  [46, 47, 47, 48, 49, 49, 50, 50, 51, 52, 52, 53, 53, 54, 55, 55, 56, 56, 57, 58, 58, 59, 59,
   60, 61]
private def kC3 : List ℕ :=
  [46, 47, 47, 47, 48, 48, 48, 49, 49, 49, 49, 50, 50, 50, 51, 51, 51, 52, 52, 52, 53, 53, 53,
   53, 54, 54, 54, 55, 55, 55, 56, 56, 56, 57, 57, 57, 57, 58, 58, 58, 59, 59, 59, 60, 60, 60,
   61, 61, 61, 61]
private lemma chk3 :
    checkChunk 76 163168892 163168956 163498349 163498436 aC3 kC3 = true := by decide

private def aC4 : List ℕ :=
  [61, 62, 62, 63, 64, 64, 65, 66, 66, 67, 67, 68, 69, 69, 70, 70, 71, 72, 72, 73, 73, 74, 75,
   75, 76]
private def kC4 : List ℕ :=
  [62, 62, 62, 63, 63, 63, 64, 64, 64, 65, 65, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69,
   69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 76,
   76, 76, 76, 77]
private lemma chk4 :
    checkChunk 101 163498349 163498436 163696543 163696654 aC4 kC4 = true := by decide

private def aC5 : List ℕ :=
  [76, 77, 78, 78, 79, 80, 80, 81, 81, 82, 83, 83, 84, 84, 85, 86, 86, 87, 87, 88, 89, 89, 90,
   90, 91]
private def kC5 : List ℕ :=
  [77, 77, 78, 78, 78, 79, 79, 79, 80, 80, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84,
   84, 84, 85, 85, 85, 86, 86, 86, 87, 87, 87, 88, 88, 88, 88, 89, 89, 89, 90, 90, 90, 91, 91,
   91, 92, 92, 92]
private lemma chk5 :
    checkChunk 126 163696543 163696654 163828891 163829027 aC5 kC5 = true := by decide

private def aC6 : List ℕ :=
  [92, 92, 93, 93, 94, 95, 95, 96, 97, 97, 98, 98, 99, 100, 100, 101, 101, 102, 103, 103, 104,
   104, 105, 106, 106]
private def kC6 : List ℕ :=
  [92, 93, 93, 93, 94, 94, 94, 95, 95, 95, 96, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99,
   99, 100, 100, 100, 101, 101, 101, 102, 102, 102, 103, 103, 103, 103, 104, 104, 104, 105, 105,
   105, 106, 106, 106, 107, 107, 107, 107]
private lemma chk6 :
    checkChunk 151 163828891 163829027 163923529 163923690 aC6 kC6 = true := by decide

private def aC7 : List ℕ :=
  [107, 107, 108, 109, 109, 110, 111, 111, 112, 112, 113, 114, 114, 115, 115, 116, 117, 117,
   118, 118, 119, 120, 120, 121, 121]
private def kC7 : List ℕ :=
  [108, 108, 108, 109, 109, 109, 110, 110, 110, 111, 111, 111, 111, 112, 112, 112, 113, 113,
   113, 114, 114, 114, 115, 115, 115, 115, 116, 116, 116, 117, 117, 117, 118, 118, 118, 119,
   119, 119, 119, 120, 120, 120, 121, 121, 121, 122, 122, 122, 0, 0]
private lemma chk7 :
    checkChunk 176 163923529 163923690 163994565 163994750 aC7 kC7 = true := by decide

private lemma chunk_chain_props :
    natHarmonicLo' 100000000 200 = 163994565 ∧
    natHarmonicHi' 100000000 200 = 163994750 ∧
    ∀ {n : ℕ}, 5 ≤ n → n < 400 →
      aSeq n ≤ kStar n ∧ (inV1Locus n (aSeq n) ∨ inV1Locus n (aSeq n + 1)) ∧
        (¬ inV1Locus n (kStar n + 1) ∨ v1Cost n (kStar n) < v1Cost n (kStar n + 1)) := by
  have c0 := checkChunk_sound 1 0 0 _ _ le_rfl rfl rfl aC0 kC0 chk0
  have c1 := checkChunk_sound 26 _ _ _ _ (by norm_num) c0.1.symm c0.2.1.symm aC1 kC1 chk1
  have c2 := checkChunk_sound 51 _ _ _ _ (by norm_num) c1.1.symm c1.2.1.symm aC2 kC2 chk2
  have c3 := checkChunk_sound 76 _ _ _ _ (by norm_num) c2.1.symm c2.2.1.symm aC3 kC3 chk3
  have c4 := checkChunk_sound 101 _ _ _ _ (by norm_num) c3.1.symm c3.2.1.symm aC4 kC4 chk4
  have c5 := checkChunk_sound 126 _ _ _ _ (by norm_num) c4.1.symm c4.2.1.symm aC5 kC5 chk5
  have c6 := checkChunk_sound 151 _ _ _ _ (by norm_num) c5.1.symm c5.2.1.symm aC6 kC6 chk6
  have c7 := checkChunk_sound 176 _ _ _ _ (by norm_num) c6.1.symm c6.2.1.symm aC7 kC7 chk7
  refine ⟨c7.1, c7.2.1, fun {n} hn5 hn400 ↦ ?_⟩
  have hdispatch : ∀ {N : ℕ} (hN : N ≤ n / 2) (hhi : n / 2 < N + 25),
      (∀ i, i < 25 →
        (5 ≤ 2 * (N + i) → 2 * (N + i) < 400 →
          aSeq (2 * (N + i)) ≤ kStar (2 * (N + i)) ∧
          (inV1Locus (2 * (N + i)) (aSeq (2 * (N + i))) ∨
            inV1Locus (2 * (N + i)) (aSeq (2 * (N + i)) + 1)) ∧
          (¬ inV1Locus (2 * (N + i)) (kStar (2 * (N + i)) + 1) ∨
            v1Cost (2 * (N + i)) (kStar (2 * (N + i))) <
              v1Cost (2 * (N + i)) (kStar (2 * (N + i)) + 1))) ∧
        (5 ≤ 2 * (N + i) + 1 → 2 * (N + i) + 1 < 400 →
          aSeq (2 * (N + i) + 1) ≤ kStar (2 * (N + i) + 1) ∧
          (inV1Locus (2 * (N + i) + 1) (aSeq (2 * (N + i) + 1)) ∨
            inV1Locus (2 * (N + i) + 1) (aSeq (2 * (N + i) + 1) + 1)) ∧
          (¬ inV1Locus (2 * (N + i) + 1) (kStar (2 * (N + i) + 1) + 1) ∨
            v1Cost (2 * (N + i) + 1) (kStar (2 * (N + i) + 1)) <
              v1Cost (2 * (N + i) + 1) (kStar (2 * (N + i) + 1) + 1)))) →
      aSeq n ≤ kStar n ∧ (inV1Locus n (aSeq n) ∨ inV1Locus n (aSeq n + 1)) ∧
        (¬ inV1Locus n (kStar n + 1) ∨ v1Cost n (kStar n) < v1Cost n (kStar n + 1)) := by
    intro N hN hhi hfor
    have hp := hfor (n / 2 - N) (by omega)
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have heq : 2 * (N + (n / 2 - N)) = n := by omega
      exact heq ▸ hp.1 (by omega) (by omega)
    · have heq : 2 * (N + (n / 2 - N)) + 1 = n := by omega
      exact heq ▸ hp.2 (by omega) (by omega)
  by_cases h26 : n / 2 < 26
  · exact hdispatch (N := 1) (by omega) (by omega) c0.2.2
  · by_cases h51 : n / 2 < 51
    · exact hdispatch (N := 26) (by omega) (by omega) c1.2.2
    · by_cases h76 : n / 2 < 76
      · exact hdispatch (N := 51) (by omega) (by omega) c2.2.2
      · by_cases h101 : n / 2 < 101
        · exact hdispatch (N := 76) (by omega) (by omega) c3.2.2
        · by_cases h126 : n / 2 < 126
          · exact hdispatch (N := 101) (by omega) (by omega) c4.2.2
          · by_cases h151 : n / 2 < 151
            · exact hdispatch (N := 126) (by omega) (by omega) c5.2.2
            · by_cases h176 : n / 2 < 176
              · exact hdispatch (N := 151) (by omega) (by omega) c6.2.2
              · exact hdispatch (N := 176) (by omega) (by omega) c7.2.2

/-- Certified small-`n` starting, locus, and strict-minimizer bounds for all `5 ≤ n < 400`. -/
theorem small_n_algo_spec {n : ℕ} (hn5 : 5 ≤ n) (hn400 : n < 400) :
    aSeq n ≤ kStar n ∧ (inV1Locus n (aSeq n) ∨ inV1Locus n (aSeq n + 1)) ∧
      (¬ inV1Locus n (kStar n + 1) ∨ v1Cost n (kStar n) < v1Cost n (kStar n + 1)) :=
  chunk_chain_props.2.2 hn5 hn400

/-- Certified rational enclosure `163994565 / 10^8 ≤ harmonicSqSumQ 200 ≤ 163994750 / 10^8`. -/
theorem harmonicSqSumQ_200_bounds :
    (163994565 : ℚ) / 100000000 ≤ harmonicSqSumQ 200 ∧
      harmonicSqSumQ 200 ≤ 163994750 / 100000000 := by
  have hbd := natHarmonic_bounds' (D := 100000000) (by norm_num) 200
  rw [chunk_chain_props.1, chunk_chain_props.2.1] at hbd
  exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩

end Papers.arxiv_2207_14152
