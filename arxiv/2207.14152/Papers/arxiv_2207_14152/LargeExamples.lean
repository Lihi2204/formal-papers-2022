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

public import Papers.arxiv_2207_14152.Algorithm

/-!
# Large Examples (`n = 50`, `n = 1001`) and Symmetric Reconstruction Summary

This module completes Subsection 4.9 (`arXiv:2207.14152v2`) by verifying the local-descent
algorithm (`algoRun`) and unique global symmetric left-interval site counts `(k, m)` for `n = 50`
(`a(50) = 15`, `k = 15`, `m = 10`) and `n = 1001` (`a(1001) = 304`, `k = 307`, `m = 193`), together
with the resulting symmetric reconstruction corollaries via Remark 4.8.

## Main declarations

- `FEven_fifteen_ten_lt`, `FEven_thirteen_twelve_eq_top`, `FEven_fourteen_eleven_eq_top`,
  `lt_FEven_sixteen_nine`, `lt_FEven_seventeen_eight`: branch evaluations and brackets for `n = 50`.
- `algoRun_fifty`, `example_fifty_left_card`, `example_fifty_reconstruction`: Subsection 4.9
  algorithm termination `algoRun 50 = 15`, global symmetric optimality of `(k, m) = (15, 10)`,
  and codebook reconstruction for `n = 50`.
- `FOdd_three_hundred_seven_lt`, `algoRun_1001`, `example_1001_left_card`,
  `example_1001_reconstruction`: Subsection 4.9 multi-step algorithm trajectory `304 → 305 → 306 →
  307`, global symmetric optimality of `(k, m) = (307, 193)`, and codebook reconstruction for
  `n = 1001`.
- `prop56_discrepancy_counterexample`: explicit witness showing Proposition 2.5
  both requires the endpoint constraint `b ∈ α` (`1/192 < 1/108`) and gives the unnormalized value
  `1/432` rather than the normalized conditional value `1/108`.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Subsection 4.9 (line 908): `n = 50` (`algoRun_fifty`, `example_fifty_left_card`) and
    `n = 1001` (`algoRun_1001`, `example_1001_left_card`), plus reconstruction summary via
    Remark 4.8.
  - Section 2 (Proposition 2.5, lines 381–430): `prop56_discrepancy_counterexample`.

## Formalization Notes

- For `n = 50`, `FEven 13 12 = ⊤` and `FEven 14 11 = ⊤` (neither `V1` nor `V2` has a real
  straddling root); see `SymmetricReduction.lean` regarding Definition 4.6.
- Subsection 4.9 concludes for all `n ≥ 5` that `(k, m)` is determined by `a(n)` and the local
  descent algorithm; global symmetric optimality at `(k, m)` for `n = 50` and `n = 1001` is proved
  explicitly here via tail convexity bounds and certified quadratic brackets.
- Proposition 2.5 requires `b ∈ α` and normalization by `P([a, b]) = t(b - a)`
  (`prop56_discrepancy_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Subsection 4.9 Example: `n = 50` (`N = 25`, `a(50) = 15`, `k = 15`, `m = 10`) -/

private lemma aSeq_fifty : aSeq 50 = 15 := by
  have h := congrArg (fun L ↦ L[49]?) aSeq_values_one_to_fifty
  simpa using h

/-- Upper bound `FEven 15 10 < 71815 / 10^9` from the `V1(15, 10)` root bracket
`c ∈ (50758 / 10^5, 50759 / 10^5)`. -/
theorem FEven_fifteen_ten_lt :
    FEven 15 10 < ((71815 / 1000000000 : ℝ) : WithTop ℝ) :=
  FEven_lt_of_V1_bracket (k := 15) (m := 10) (by norm_num) (by norm_num)
    (d := 100000) (lo := 50758) (hi := 50759) (numLb := 71815) (denLb := 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)

/-- For `n = 50`, `FEven 13 12 = ⊤` (no real straddling root in `V1` or `V2`). -/
theorem FEven_thirteen_twelve_eq_top : FEven 13 12 = ⊤ := by
  rw [FEven_def]
  have h1 : V1EvenSet 13 12 = ∅ := V1EvenSet_eq_empty_of_noRoot (by norm_num) (by norm_num)
    fun c _ _ ↦ no_straddleQuad_root_of_cert (by decide : checkNoRealRoot 13 22 = true) c
  have h2 : V2EvenSet 13 12 = ∅ := V2EvenSet_eq_empty_of_noRoot (by norm_num) (by norm_num)
    fun c _ _ ↦ no_straddleQuad_root_of_cert (by decide : checkNoRealRoot 12 24 = true) c
  rw [optSetVal_of_empty h1, optSetVal_of_empty h2, min_self]

/-- For `n = 50`, `FEven 14 11 = ⊤` (no real straddling root in `V1` or `V2`). -/
theorem FEven_fourteen_eleven_eq_top : FEven 14 11 = ⊤ := by
  rw [FEven_def]
  have h1 : V1EvenSet 14 11 = ∅ := V1EvenSet_eq_empty_of_noRoot (by norm_num) (by norm_num)
    fun c _ _ ↦ no_straddleQuad_root_of_cert (by decide : checkNoRealRoot 14 20 = true) c
  have h2 : V2EvenSet 14 11 = ∅ := V2EvenSet_eq_empty_of_noRoot (by norm_num) (by norm_num)
    fun c _ _ ↦ no_straddleQuad_root_of_cert (by decide : checkNoRealRoot 13 22 = true) c
  rw [optSetVal_of_empty h1, optSetVal_of_empty h2, min_self]

/-- Lower bound `71815 / 10^9 < FEven 16 9` certifying both `V1(16, 9)` and `V2(16, 9)`. -/
theorem lt_FEven_sixteen_nine :
    ((71815 / 1000000000 : ℝ) : WithTop ℝ) < FEven 16 9 := by
  rw [FEven_def]
  refine lt_min ?_ ?_
  · exact lt_optSetVal_V1Even_of_cert (k := 16) (m := 9) (by norm_num) (by norm_num)
      (d := 1000) (lo1 := 483) (hi1 := 484) (lo2 := 512) (hi2 := 513)
      (numUb := 71815) (denUb := 1000000000) (by decide)
  · exact lt_optSetVal_V2Even_of_cert (k := 16) (m := 9) (by norm_num) (by norm_num)
      (d := 100) (lo1 := 48) (hi1 := 49) (lo2 := 50) (hi2 := 51)
      (numUb := 71815) (denUb := 1000000000) (checkRight := false)
      (by norm_num) (by decide) (by norm_num)

/-- Lower bound `71815 / 10^9 < FEven 17 8` certifying both `V1(17, 8)` and `V2(17, 8)`. -/
theorem lt_FEven_seventeen_eight :
    ((71815 / 1000000000 : ℝ) : WithTop ℝ) < FEven 17 8 := by
  rw [FEven_def]
  refine lt_min ?_ ?_
  · exact lt_optSetVal_V1Even_of_cert (k := 17) (m := 8) (by norm_num) (by norm_num)
      (d := 100) (lo1 := 47) (hi1 := 48) (lo2 := 51) (hi2 := 52)
      (numUb := 71815) (denUb := 1000000000) (by decide)
  · exact lt_optSetVal_V2Even_of_cert (k := 17) (m := 8) (by norm_num) (by norm_num)
      (d := 100) (lo1 := 48) (hi1 := 49) (lo2 := 51) (hi2 := 52)
      (numUb := 71815) (denUb := 1000000000) (checkRight := false)
      (by norm_num) (by decide) (by norm_num)

/-- Subsection 4.9 (`n = 50`): `aSeq 50 = 15` and Algorithm `(i)–(iv)` terminates immediately at
`algoRun 50 = 15`. -/
theorem algoRun_fifty : algoRun 50 = 15 := by
  refine algoRun_eq_of_iterate (t := 0) (by norm_num) (by simpa using aSeq_fifty) ?_
  rw [algoStep_eq_self_iff,
    algoCost_even (by decide) (by norm_num) (by norm_num),
    algoCost_even (by decide) (by norm_num) (by norm_num),
    algoCost_even (by decide) (by norm_num) (by norm_num)]
  simp only [show (50 : ℕ) / 2 - (15 - 1) = 11 by norm_num,
    show (50 : ℕ) / 2 - 15 = 10 by norm_num,
    show (50 : ℕ) / 2 - (15 + 1) = 9 by norm_num]
  refine ⟨?_, ?_⟩
  · rw [FEven_fourteen_eleven_eq_top]; exact not_lt.mpr le_top
  · exact not_lt.mpr (FEven_fifteen_ten_lt.trans lt_FEven_sixteen_nine).le

/-- Subsection 4.9 (`n = 50`): every optimal symmetric $50$-means has exactly `k = 15` sites in
$[0, 1/2]$ and `m = 10` sites in $(1/2, 3/4)$. -/
theorem example_fifty_left_card {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 50 α) :
    (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = 15 ∧
      (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = 10 := by
  refine isOptimalSymmetricQuantizer_even_left_card_eq (N := 25) (k₀ := 15) (by norm_num)
    (by norm_num) (by norm_num) (fun k hk1 hk25 hne ↦ ?_) hopt
  by_cases hle12 : k ≤ 12
  · exact FEven_fifteen_ten_lt.trans (lt_FEven_left_tail (N := 25) (p₀ := 12) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) k hk1 hle12)
  · by_cases hge18 : 18 ≤ k
    · exact FEven_fifteen_ten_lt.trans (lt_FEven_right_tail (N := 25) (p₀ := 17) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) k hge18 hk25)
    · have hk_cases : k = 13 ∨ k = 14 ∨ k = 16 ∨ k = 17 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · exact FEven_fifteen_ten_lt.trans_le (FEven_thirteen_twelve_eq_top ▸ le_top)
      · exact FEven_fifteen_ten_lt.trans_le (FEven_fourteen_eleven_eq_top ▸ le_top)
      · exact FEven_fifteen_ten_lt.trans lt_FEven_sixteen_nine
      · exact FEven_fifteen_ten_lt.trans lt_FEven_seventeen_eight

/-- Subsection 4.9 (`n = 50`): symmetric reconstruction corollary showing that every optimal
symmetric $50$-means reconstructs from `(k, m) = (15, 10)` via Remark 4.8. -/
theorem example_fifty_reconstruction {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 50 α) :
    let k := (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
    let m := (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card
    k = 15 ∧ m = 10 ∧
      ∃ (a : Fin 15 → ℝ) (b : Fin 10 → ℝ),
        IsSymmSplitEven α a b ∧ IsCentroidalCodebook (overlapUniformMeasure (1 / 2)) α ∧
        (let L := Finset.univ.image a ∪ Finset.univ.image b
         α = L ∪ L.image (fun x ↦ 3 / 2 - x)) ∧
        FEven 15 10 = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) := by
  obtain ⟨hk_eq, hm_eq⟩ := example_fifty_left_card hopt
  obtain ⟨-, -, -, ⟨a, b, hsplit, hcent, hrecon, hF, -⟩⟩ :=
    rem90_reconstruction_even (N := 25) (by norm_num) hopt
  have hmain : ∀ {k' m' : ℕ} (hk' : k' = 15) (hm' : m' = 10)
      (a' : Fin k' → ℝ) (b' : Fin m' → ℝ),
      IsSymmSplitEven α a' b' → IsCentroidalCodebook (overlapUniformMeasure (1 / 2)) α →
      (let L := Finset.univ.image a' ∪ Finset.univ.image b'
       α = L ∪ L.image (fun x ↦ 3 / 2 - x)) →
      FEven k' (25 - k') = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) →
      k' = 15 ∧ m' = 10 ∧
        ∃ (a : Fin 15 → ℝ) (b : Fin 10 → ℝ),
          IsSymmSplitEven α a b ∧ IsCentroidalCodebook (overlapUniformMeasure (1 / 2)) α ∧
          (let L := Finset.univ.image a ∪ Finset.univ.image b
           α = L ∪ L.image (fun x ↦ 3 / 2 - x)) ∧
          FEven 15 10 = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) := by
    rintro _ _ rfl rfl a' b' hs hc hr hf
    exact ⟨rfl, rfl, a', b', hs, hc, hr, hf⟩
  have hres := hmain (m' := 25 - _) hk_eq (by omega) a b hsplit hcent hrecon hF
  exact ⟨hk_eq, hm_eq, hres.2.2⟩

/-! ### Subsection 4.9 Example: `n = 1001` (`N = 500`, `a(1001) = 304`, `k = 307`, `m = 193`) -/

private structure OddWindowCert where
  k : ℕ
  d1 : ℤ
  lo11 : ℤ
  hi11 : ℤ
  lo12 : ℤ
  hi12 : ℤ
  d2 : ℤ
  lo21 : ℤ
  hi21 : ℤ
  lo22 : ℤ
  hi22 : ℤ

private def checkOddWindowEntry (e : OddWindowCert) : Bool :=
  let k := e.k
  let m := 500 - k
  (2 ≤ k) && (k < 500) &&
    checkStraddleEntry k (2 * (m - 1) + 1) e.d1 e.lo11 e.hi11 e.lo12 e.hi12
      180027 1000000000000 true &&
    (0 < e.d2) && (e.d2 ≤ 2 * e.lo22) &&
    checkStraddleEntry (k - 1) (2 * m + 1) e.d2 e.lo21 e.hi21 e.lo22 e.hi22
      180027 1000000000000 false

private lemma checkOddWindowEntry_sound {e : OddWindowCert} (h : checkOddWindowEntry e = true) :
    ((180027 / 1000000000000 : ℝ) : WithTop ℝ) < FOdd e.k (500 - e.k) := by
  simp only [checkOddWindowEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hk2, hk500⟩, h1⟩, hd2⟩, hsplit⟩, h2⟩
  rw [FOdd_def]
  exact lt_min
    (lt_optSetVal_V1Odd_of_cert (by omega) (by omega) h1)
    (lt_optSetVal_V2Odd_of_cert hk2 (by omega) hd2 h2 (fun _ ↦ hsplit))

private def oddWindowCerts : List OddWindowCert :=
  [ ⟨298, 10000, 4997, 4998, 5002, 5003, 10000, 4997, 4998, 5002, 5003⟩,
    ⟨299, 10000, 4997, 4998, 5002, 5003, 10000, 4997, 4998, 5002, 5003⟩,
    ⟨300, 10000, 4996, 4997, 5002, 5003, 10000, 4997, 4998, 5002, 5003⟩,
    ⟨301, 10000, 4996, 4997, 5003, 5004, 10000, 4996, 4997, 5002, 5003⟩,
    ⟨302, 10000, 4996, 4997, 5003, 5004, 10000, 4996, 4997, 5003, 5004⟩,
    ⟨303, 10000, 4996, 4997, 5003, 5004, 10000, 4996, 4997, 5003, 5004⟩,
    ⟨304, 10000, 4996, 4997, 5003, 5004, 10000, 4996, 4997, 5003, 5004⟩,
    ⟨305, 10000, 4996, 4997, 5003, 5004, 10000, 4996, 4997, 5003, 5004⟩,
    ⟨306, 100000, 49958, 49959, 50040, 50041, 10000, 4996, 4997, 5003, 5004⟩,
    ⟨308, 10000, 4995, 4996, 5004, 5005, 10000, 4995, 4996, 5004, 5005⟩,
    ⟨309, 10000, 4995, 4996, 5004, 5005, 10000, 4995, 4996, 5004, 5005⟩,
    ⟨310, 10000, 4995, 4996, 5004, 5005, 10000, 4995, 4996, 5004, 5005⟩,
    ⟨311, 10000, 4995, 4996, 5004, 5005, 10000, 4995, 4996, 5004, 5005⟩,
    ⟨312, 10000, 4995, 4996, 5004, 5005, 10000, 4995, 4996, 5004, 5005⟩,
    ⟨313, 10000, 4994, 4995, 5005, 5006, 10000, 4995, 4996, 5004, 5005⟩,
    ⟨314, 10000, 4994, 4995, 5005, 5006, 10000, 4994, 4995, 5005, 5006⟩,
    ⟨315, 10000, 4994, 4995, 5005, 5006, 10000, 4994, 4995, 5005, 5006⟩,
    ⟨316, 10000, 4994, 4995, 5005, 5006, 10000, 4994, 4995, 5005, 5006⟩ ]

private lemma oddWindowCerts_all : oddWindowCerts.all checkOddWindowEntry = true := by
  decide

private lemma oddWindowCerts_keys :
    (List.range' 298 19).all (fun k ↦ k == 307 || (oddWindowCerts.map OddWindowCert.k).elem k) =
      true := by
  decide

private lemma lt_FOdd_window {k : ℕ} (hk1 : 298 ≤ k) (hk2 : k ≤ 316) (hne : k ≠ 307) :
    ((180027 / 1000000000000 : ℝ) : WithTop ℝ) < FOdd k (500 - k) := by
  have hk_in : k ∈ List.range' 298 19 := List.mem_range'.mpr ⟨k - 298, by omega, by omega⟩
  have hcov := List.all_eq_true.mp oddWindowCerts_keys k hk_in
  simp only [Bool.or_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hcov
  have hmem : k ∈ oddWindowCerts.map OddWindowCert.k := hcov.resolve_left hne
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  exact checkOddWindowEntry_sound (List.all_eq_true.mp oddWindowCerts_all e he)

private lemma FOdd_304_196_lt :
    FOdd 304 196 < ((18012 / 100000000000 : ℝ) : WithTop ℝ) :=
  FOdd_lt_of_V1_bracket (k := 304) (m := 196) (by norm_num) (by norm_num)
    (d := 100000) (lo := 50036) (hi := 50037) (numLb := 18012) (denLb := 100000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)

private lemma FOdd_305_195_lt :
    FOdd 305 195 < ((18007 / 100000000000 : ℝ) : WithTop ℝ) :=
  FOdd_lt_of_V1_bracket (k := 305) (m := 195) (by norm_num) (by norm_num)
    (d := 100000) (lo := 50038) (hi := 50039) (numLb := 18007) (denLb := 100000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)

private lemma FOdd_306_194_lt :
    FOdd 306 194 < ((180045 / 1000000000000 : ℝ) : WithTop ℝ) :=
  FOdd_lt_of_V1_bracket (k := 306) (m := 194) (by norm_num) (by norm_num)
    (d := 100000) (lo := 50040) (hi := 50041) (numLb := 180045) (denLb := 1000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)

/-- Upper bound `FOdd 307 193 < 180027 / 10^12` from the `V1(307, 193)` root bracket
`c ∈ (500417 / 10^6, 500418 / 10^6)`. -/
theorem FOdd_three_hundred_seven_lt :
    FOdd 307 193 < ((180027 / 1000000000000 : ℝ) : WithTop ℝ) :=
  FOdd_lt_of_V1_bracket (k := 307) (m := 193) (by norm_num) (by norm_num)
    (d := 1000000) (lo := 500417) (hi := 500418) (numLb := 180027) (denLb := 1000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)

private lemma lt_FOdd_303_197 :
    ((18012 / 100000000000 : ℝ) : WithTop ℝ) < FOdd 303 197 := by
  rw [FOdd_def]
  refine lt_min ?_ ?_
  · exact lt_optSetVal_V1Odd_of_cert (k := 303) (m := 197) (by norm_num) (by norm_num)
      (d := 10000) (lo1 := 4996) (hi1 := 4997) (lo2 := 5003) (hi2 := 5004)
      (numUb := 18012) (denUb := 100000000000) (by decide)
  · exact lt_optSetVal_V2Odd_of_cert (k := 303) (m := 197) (by norm_num) (by norm_num)
      (d := 10000) (lo1 := 4996) (hi1 := 4997) (lo2 := 5003) (hi2 := 5004)
      (numUb := 18012) (denUb := 100000000000) (checkRight := false)
      (by norm_num) (by decide) (by norm_num)

private lemma lt_FOdd_304_196 :
    ((18007 / 100000000000 : ℝ) : WithTop ℝ) < FOdd 304 196 := by
  rw [FOdd_def]
  refine lt_min ?_ ?_
  · exact lt_optSetVal_V1Odd_of_cert (k := 304) (m := 196) (by norm_num) (by norm_num)
      (d := 10000) (lo1 := 4996) (hi1 := 4997) (lo2 := 5003) (hi2 := 5004)
      (numUb := 18007) (denUb := 100000000000) (by decide)
  · exact lt_optSetVal_V2Odd_of_cert (k := 304) (m := 196) (by norm_num) (by norm_num)
      (d := 10000) (lo1 := 4996) (hi1 := 4997) (lo2 := 5003) (hi2 := 5004)
      (numUb := 18007) (denUb := 100000000000) (checkRight := false)
      (by norm_num) (by decide) (by norm_num)

private lemma lt_FOdd_305_195 :
    ((180045 / 1000000000000 : ℝ) : WithTop ℝ) < FOdd 305 195 := by
  rw [FOdd_def]
  refine lt_min ?_ ?_
  · exact lt_optSetVal_V1Odd_of_cert (k := 305) (m := 195) (by norm_num) (by norm_num)
      (d := 10000) (lo1 := 4996) (hi1 := 4997) (lo2 := 5003) (hi2 := 5004)
      (numUb := 180045) (denUb := 1000000000000) (by decide)
  · exact lt_optSetVal_V2Odd_of_cert (k := 305) (m := 195) (by norm_num) (by norm_num)
      (d := 10000) (lo1 := 4996) (hi1 := 4997) (lo2 := 5003) (hi2 := 5004)
      (numUb := 180045) (denUb := 1000000000000) (checkRight := false)
      (by norm_num) (by decide) (by norm_num)

private lemma algoStep_1001_304 : algoStep 1001 304 = 305 := by
  rw [algoStep_def,
    algoCost_odd (by decide) (by norm_num) (by norm_num),
    algoCost_odd (by decide) (by norm_num) (by norm_num),
    algoCost_odd (by decide) (by norm_num) (by norm_num)]
  simp only [show (1001 : ℕ) / 2 - (304 - 1) = 197 by norm_num,
    show (1001 : ℕ) / 2 - 304 = 196 by norm_num,
    show (1001 : ℕ) / 2 - (304 + 1) = 195 by norm_num]
  have h1 : ¬ FOdd 303 197 < FOdd 304 196 :=
    not_lt.mpr (FOdd_304_196_lt.trans lt_FOdd_303_197).le
  have h2 : FOdd 305 195 < FOdd 304 196 :=
    FOdd_305_195_lt.trans lt_FOdd_304_196
  simp only [h1, h2, ↓reduceIte]

private lemma algoStep_1001_305 : algoStep 1001 305 = 306 := by
  rw [algoStep_def,
    algoCost_odd (by decide) (by norm_num) (by norm_num),
    algoCost_odd (by decide) (by norm_num) (by norm_num),
    algoCost_odd (by decide) (by norm_num) (by norm_num)]
  simp only [show (1001 : ℕ) / 2 - (305 - 1) = 196 by norm_num,
    show (1001 : ℕ) / 2 - 305 = 195 by norm_num,
    show (1001 : ℕ) / 2 - (305 + 1) = 194 by norm_num]
  have h1 : ¬ FOdd 304 196 < FOdd 305 195 :=
    not_lt.mpr (FOdd_305_195_lt.trans lt_FOdd_304_196).le
  have h2 : FOdd 306 194 < FOdd 305 195 :=
    FOdd_306_194_lt.trans lt_FOdd_305_195
  simp only [h1, h2, ↓reduceIte]

private lemma algoStep_1001_306 : algoStep 1001 306 = 307 := by
  rw [algoStep_def,
    algoCost_odd (by decide) (by norm_num) (by norm_num),
    algoCost_odd (by decide) (by norm_num) (by norm_num),
    algoCost_odd (by decide) (by norm_num) (by norm_num)]
  simp only [show (1001 : ℕ) / 2 - (306 - 1) = 195 by norm_num,
    show (1001 : ℕ) / 2 - 306 = 194 by norm_num,
    show (1001 : ℕ) / 2 - (306 + 1) = 193 by norm_num]
  have h1 : ¬ FOdd 305 195 < FOdd 306 194 :=
    not_lt.mpr (FOdd_306_194_lt.trans lt_FOdd_305_195).le
  have h2 : FOdd 307 193 < FOdd 306 194 :=
    FOdd_three_hundred_seven_lt.trans (lt_FOdd_window (by norm_num) (by norm_num) (by norm_num))
  simp only [h1, h2, ↓reduceIte]

private lemma algoStep_1001_307 : algoStep 1001 307 = 307 := by
  rw [algoStep_eq_self_iff,
    algoCost_odd (by decide) (by norm_num) (by norm_num),
    algoCost_odd (by decide) (by norm_num) (by norm_num),
    algoCost_odd (by decide) (by norm_num) (by norm_num)]
  simp only [show (1001 : ℕ) / 2 - (307 - 1) = 194 by norm_num,
    show (1001 : ℕ) / 2 - 307 = 193 by norm_num,
    show (1001 : ℕ) / 2 - (307 + 1) = 192 by norm_num]
  refine ⟨not_lt.mpr ?_, not_lt.mpr ?_⟩
  · exact (FOdd_three_hundred_seven_lt.trans
      (lt_FOdd_window (by norm_num) (by norm_num) (by norm_num))).le
  · exact (FOdd_three_hundred_seven_lt.trans
      (lt_FOdd_window (by norm_num) (by norm_num) (by norm_num))).le

/-- Subsection 4.9 (`n = 1001`): starting from `aSeq 1001 = 304`, Algorithm `(i)–(iv)` steps
`304 → 305 → 306 → 307` and terminates at `algoRun 1001 = 307`. -/
theorem algoRun_1001 : algoRun 1001 = 307 := by
  refine algoRun_eq_of_iterate (t := 3) (by norm_num) ?_ algoStep_1001_307
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
    aSeq_1001, algoStep_1001_304, algoStep_1001_305, algoStep_1001_306]

/-- Subsection 4.9 (`n = 1001`): every optimal symmetric $1001$-means has exactly `k = 307` sites
in $[0, 1/2]$ and `m = 193` sites in $(1/2, 3/4)$. -/
theorem example_1001_left_card {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 1001 α) :
    (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = 307 ∧
      (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = 193 := by
  refine isOptimalSymmetricQuantizer_odd_left_card_eq (N := 500) (k₀ := 307) (by norm_num)
    (by norm_num) (by norm_num) (fun k hk1 hk500 hne ↦ ?_) hopt
  by_cases hle297 : k ≤ 297
  · exact FOdd_three_hundred_seven_lt.trans
      (lt_FOdd_left_tail (N := 500) (p₀ := 297) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) k hk1 hle297)
  · by_cases hge317 : 317 ≤ k
    · exact FOdd_three_hundred_seven_lt.trans
        (lt_FOdd_right_tail (N := 500) (p₀ := 316) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) k hge317 hk500)
    · exact FOdd_three_hundred_seven_lt.trans
        (lt_FOdd_window (by omega) (by omega) hne)

/-- Subsection 4.9 (`n = 1001`): symmetric reconstruction corollary showing that every optimal
symmetric $1001$-means reconstructs from `(k, m) = (307, 193)` and `3/4` via Remark 4.8. -/
theorem example_1001_reconstruction {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 1001 α) :
    let k := (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
    let m := (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card
    k = 307 ∧ m = 193 ∧
      ∃ (a : Fin 307 → ℝ) (b : Fin 193 → ℝ),
        IsSymmSplitOdd α a b ∧ IsCentroidalCodebook (overlapUniformMeasure (1 / 2)) α ∧
        (let L := insert (3 / 4 : ℝ) (Finset.univ.image a ∪ Finset.univ.image b)
         α = L ∪ L.image (fun x ↦ 3 / 2 - x)) ∧
        FOdd 307 193 = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) := by
  obtain ⟨hk_eq, hm_eq⟩ := example_1001_left_card hopt
  obtain ⟨-, -, -, ⟨a, b, hsplit, hcent, hrecon, hF, -⟩⟩ :=
    rem90_reconstruction_odd (N := 500) (by norm_num) hopt
  have hmain : ∀ {k' m' : ℕ} (hk' : k' = 307) (hm' : m' = 193)
      (a' : Fin k' → ℝ) (b' : Fin m' → ℝ),
      IsSymmSplitOdd α a' b' → IsCentroidalCodebook (overlapUniformMeasure (1 / 2)) α →
      (let L := insert (3 / 4 : ℝ) (Finset.univ.image a' ∪ Finset.univ.image b')
       α = L ∪ L.image (fun x ↦ 3 / 2 - x)) →
      FOdd k' (500 - k') = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) →
      k' = 307 ∧ m' = 193 ∧
        ∃ (a : Fin 307 → ℝ) (b : Fin 193 → ℝ),
          IsSymmSplitOdd α a b ∧ IsCentroidalCodebook (overlapUniformMeasure (1 / 2)) α ∧
          (let L := insert (3 / 4 : ℝ) (Finset.univ.image a ∪ Finset.univ.image b)
           α = L ∪ L.image (fun x ↦ 3 / 2 - x)) ∧
          FOdd 307 193 = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) := by
    rintro _ _ rfl rfl a' b' hs hc hr hf
    exact ⟨rfl, rfl, a', b', hs, hc, hr, hf⟩
  have hres := hmain (m' := 500 - _) hk_eq (by omega) a b hsplit hcent hrecon hF
  exact ⟨hk_eq, hm_eq, hres.2.2⟩

/-! ### Proposition 2.5 Discrepancy Counterexample -/

/-- Witness for Proposition 2.5: on
`P_cond = (overlapUniformMeasure (1 / 2))[|Icc 0 (1 / 2)]` (`t = 1 / 2`, `[a, b] = [0, 1 / 2]`,
`n = 1`), the endpoint-constrained $2$-means containing `1 / 2` has normalized distortion
`1 / 108`, which differs from the unnormalized formula `(1/2)^3 * (1/2) / (3 * 3^2) = 1 / 432`
and strictly exceeds the unconstrained $2$-nd quantization error `1 / 192`. -/
theorem prop56_discrepancy_counterexample :
    let P_cond : Measure ℝ := (overlapUniformMeasure (1 / 2))[|Icc (0 : ℝ) (1 / 2)]
    let α_end : Finset ℝ := rightEndpointUniformCodebook 0 (1 / 2) 1
    (1 / 2 : ℝ) ∈ α_end ∧ α_end.card = 2 ∧
      distortionError P_cond α_end = 1 / 108 ∧
      quantizationError 2 P_cond = 1 / 192 ∧
      quantizationError 2 P_cond < distortionError P_cond α_end ∧
      (1 / 2 - (0 : ℝ)) ^ 3 * (1 / 2) / (3 * (2 * (1 : ℝ) + 1) ^ 2) = 1 / 432 ∧
      distortionError P_cond α_end ≠
        (1 / 2 - (0 : ℝ)) ^ 3 * (1 / 2) / (3 * (2 * (1 : ℝ) + 1) ^ 2) := by
  intro P_cond α_end
  have hcond : P_cond = TauCeti.Probability.uniformMeasure 0 (1 / 2) :=
    prop55_normalized_counterexample.1
  have hmem : (1 / 2 : ℝ) ∈ α_end := mem_rightEndpointUniformCodebook_self 0 (1 / 2) 1
  have hcard : α_end.card = 2 :=
    rightEndpointUniformCodebook_card (a := 0) (b := 1 / 2) (by norm_num) 1
  have h56 : distortionError P_cond α_end = 1 / 108 := by
    rw [hcond]
    have h := (prop56_normalized (a := (0 : ℝ)) (b := 1 / 2) (by norm_num) 1).1
    norm_num at h; exact h
  have h55 : quantizationError 2 P_cond = 1 / 192 := by
    rw [hcond]
    have h := (prop55_normalized (a := (0 : ℝ)) (b := 1 / 2) (by norm_num)
      (by norm_num : 1 ≤ 2)).2.1
    norm_num at h; exact h
  refine ⟨hmem, hcard, h56, h55, by rw [h55, h56]; norm_num, by norm_num, by rw [h56]; norm_num⟩

end Papers.arxiv_2207_14152
