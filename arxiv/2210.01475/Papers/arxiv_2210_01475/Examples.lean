module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Chowdhury, "Designing a parallel
   suffix sort", arXiv:2210.01475, https://arxiv.org/abs/2210.01475. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01475.BitBuffer

/-!
# Worked Examples (Sections 4 & 6.5) and Joint Non-Vacuity Witnesses

Formally verifies all concrete worked examples from Sections 4.1, 4.2, 4.3, and 6.5 of
Kunal Chowdhury, *"Designing a parallel suffix sort"* (`arXiv:2210.01475`,
`paper.md`), together with an unconditional non-degenerate
joint non-vacuity witness for all main predicates and theorems.

## Main results

* `Papers.arxiv_2210_01475.example_4_1_babaabcbabaa`: Tables 1.1 & 1.2 (`"babaabcbabaa"`).
* `Papers.arxiv_2210_01475.example_4_2_twinstwins`: Tables 2.1 & 2.2 (`"twinstwins"`).
* `Papers.arxiv_2210_01475.example_4_3_aacaagtttacaagc`: Tables 3.1 & 3.2 (`"aacaagtttacaagc"`).
* `Papers.arxiv_2210_01475.example_6_5_comparison`: Section 6.5 bitwise comparison example.
* `Papers.arxiv_2210_01475.joint_nonvacuity_witness`: unconditional joint non-vacuity witness
  on a non-degenerate 15-character `Fin 26` string.
-/

public section

namespace Papers.arxiv_2210_01475

/-- Helper lemma to verify `bucketSuffixSort s = expected` from `IsSuffixArray s expected`. -/
private theorem bucketSuffixSort_eq_of_isSuffixArray {α : Type*} [LinearOrder α]
    {s : List α} {sa : List ℕ} (h : Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray s sa) :
    bucketSuffixSort s = sa :=
  (isSuffixArray_bucketSuffixSort s).unique h

/-- Shared factorization of the `"aagtttacaagc"` pattern over any four ordered characters. -/
private theorem factorize_aagtttacaagc {α : Type*} [LinearOrder α] {a c g t : α}
    (hac : a < c) (hcg : c < g) (hgt : g < t) :
    factorize [a, a, g, t, t, t, a, c, a, a, g, c] =
      [⟨[a], 2⟩, ⟨[g, t], 1⟩, ⟨[t], 2⟩, ⟨[a, c], 1⟩, ⟨[a], 2⟩, ⟨[g], 1⟩, ⟨[c], 1⟩] := by
  have hag : a < g := lt_trans hac hcg
  rw [factorize_cons_cons_eq, takeEqRun_cons_ne (ne_of_gt hag),
      factorize_cons_cons_lt hgt, takeIncRun_cons_not_lt (lt_irrefl t),
      factorize_cons_cons_eq, takeEqRun_cons_ne (ne_of_lt (lt_trans hag hgt)),
      factorize_cons_cons_lt hac, takeIncRun_cons_not_lt (not_lt_of_gt hac),
      factorize_cons_cons_eq, takeEqRun_cons_ne (ne_of_gt hag),
      factorize_cons_cons_gt hcg, factorize_singleton]

/-- Shared factorization of the `"aacaagtttacaagc"` pattern over any four ordered characters. -/
private theorem factorize_aacaagtttacaagc {α : Type*} [LinearOrder α] {a c g t : α}
    (hac : a < c) (hcg : c < g) (hgt : g < t) :
    factorize [a, a, c, a, a, g, t, t, t, a, c, a, a, g, c] =
      [⟨[a], 2⟩, ⟨[c], 1⟩, ⟨[a], 2⟩, ⟨[g, t], 1⟩, ⟨[t], 2⟩,
       ⟨[a, c], 1⟩, ⟨[a], 2⟩, ⟨[g], 1⟩, ⟨[c], 1⟩] := by
  rw [factorize_cons_cons_eq, takeEqRun_cons_ne (ne_of_gt hac),
      factorize_cons_cons_gt hac, factorize_aagtttacaagc hac hcg hgt]

/-- **Section 4.1 Worked Example (`paper.md:76-90`, Tables 1.1 & 1.2)**:
for `s = "babaabcbabaa"` (`a = 0, b = 1, c = 2` in `Fin 3`), verifies both the Table 1.1
polynomial factorization `x.(1.x).2.(x.x^2).x.(1.x).2` and the exact Table 1.2 sorted suffix
order `[11, 10, 3, 8, 1, 4, 9, 2, 7, 0, 5, 6]`. -/
theorem example_4_1_babaabcbabaa :
    let s : List (Fin 3) := [1, 0, 1, 0, 0, 1, 2, 1, 0, 1, 0, 0]
    let sa : List ℕ := [11, 10, 3, 8, 1, 4, 9, 2, 7, 0, 5, 6]
    factorize s =
      [⟨[1], 1⟩, ⟨[0, 1], 1⟩, ⟨[0], 2⟩, ⟨[1, 2], 1⟩, ⟨[1], 1⟩, ⟨[0, 1], 1⟩, ⟨[0], 2⟩] ∧
    bucketSuffixSort s = sa ∧
    Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray s sa := by
  have hsa : Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray
      ([1, 0, 1, 0, 0, 1, 2, 1, 0, 1, 0, 0] : List (Fin 3))
      [11, 10, 3, 8, 1, 4, 9, 2, 7, 0, 5, 6] := by
    decide
  refine ⟨?_, bucketSuffixSort_eq_of_isSuffixArray hsa, hsa⟩
  rw [factorize_cons_cons_gt (by decide), factorize_cons_cons_lt (by decide),
      takeIncRun_cons_not_lt (by decide), factorize_cons_cons_eq,
      takeEqRun_cons_ne (by decide), factorize_cons_cons_lt (by decide),
      takeIncRun_cons_not_lt (by decide), factorize_cons_cons_gt (by decide),
      factorize_cons_cons_lt (by decide), takeIncRun_cons_not_lt (by decide),
      factorize_cons_cons_eq, takeEqRun_nil, factorize_nil]

/-- **Section 4.2 Worked Example (`paper.md:92-104`, Tables 2.1 & 2.2)**:
for `s = "twinstwins"` (`i = 0, n = 1, s = 2, t = 3, w = 4` in `Fin 5`), verifies both the
Table 2.1 polynomial factorization `(x^3.x^4).(1.x.x^2.x^3.x^4).(1.x.x^2)` and the exact
Table 2.2 sorted suffix order `[7, 2, 8, 3, 9, 4, 5, 0, 6, 1]`. -/
theorem example_4_2_twinstwins :
    let s : List (Fin 5) := [3, 4, 0, 1, 2, 3, 4, 0, 1, 2]
    let sa : List ℕ := [7, 2, 8, 3, 9, 4, 5, 0, 6, 1]
    factorize s = [⟨[3, 4], 1⟩, ⟨[0, 1, 2, 3, 4], 1⟩, ⟨[0, 1, 2], 1⟩] ∧
    bucketSuffixSort s = sa ∧
    Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray s sa := by
  have hsa : Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray
      ([3, 4, 0, 1, 2, 3, 4, 0, 1, 2] : List (Fin 5))
      [7, 2, 8, 3, 9, 4, 5, 0, 6, 1] := by
    decide
  refine ⟨?_, bucketSuffixSort_eq_of_isSuffixArray hsa, hsa⟩
  rw [factorize_cons_cons_lt (by decide), takeIncRun_cons_not_lt (by decide),
      factorize_cons_cons_lt (by decide), takeIncRun_cons_lt (by decide),
      takeIncRun_cons_lt (by decide), takeIncRun_cons_lt (by decide),
      takeIncRun_cons_not_lt (by decide), factorize_cons_cons_lt (by decide),
      takeIncRun_cons_lt (by decide), takeIncRun_nil, factorize_nil]

/-- **Section 4.3 Worked Example (`paper.md:106-118`, Tables 3.1 & 3.2)**:
for `s = "aacaagtttacaagc"` (`a = 0, c = 1, g = 2, t = 3` in `Fin 4`), verifies both the
Table 3.1 polynomial factorization `2.x.2.(x^2.x^3).2x^3.(1.x).2.x^2.x` and the exact
Table 3.2 sorted suffix order `[0, 11, 3, 9, 1, 12, 4, 14, 10, 2, 13, 5, 8, 7, 6]`. -/
theorem example_4_3_aacaagtttacaagc :
    let s : List (Fin 4) := [0, 0, 1, 0, 0, 2, 3, 3, 3, 0, 1, 0, 0, 2, 1]
    let sa : List ℕ := [0, 11, 3, 9, 1, 12, 4, 14, 10, 2, 13, 5, 8, 7, 6]
    factorize s =
      [⟨[0], 2⟩, ⟨[1], 1⟩, ⟨[0], 2⟩, ⟨[2, 3], 1⟩, ⟨[3], 2⟩,
       ⟨[0, 1], 1⟩, ⟨[0], 2⟩, ⟨[2], 1⟩, ⟨[1], 1⟩] ∧
    bucketSuffixSort s = sa ∧
    Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray s sa := by
  have hsa : Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray
      ([0, 0, 1, 0, 0, 2, 3, 3, 3, 0, 1, 0, 0, 2, 1] : List (Fin 4))
      [0, 11, 3, 9, 1, 12, 4, 14, 10, 2, 13, 5, 8, 7, 6] := by
    decide
  exact ⟨factorize_aacaagtttacaagc (by decide) (by decide) (by decide),
    bucketSuffixSort_eq_of_isSuffixArray hsa, hsa⟩

/-- **Section 6.5 Worked Comparison Example (`paper.md:310-341`)**:
verifies the exact bitwise XOR (`0b00010 ^^^ 0b01100 = 0b01110`), rightmost set bit (`0b00010`),
and buffer comparison of `2.x.2.(x^2.x^3).2x^3.(1.x).2.x^2.x` (`"aacaagtttacaagc"`) vs
`2.(x^2.x^3).2x^3.(1.x).2.x^2.x` (`"aagtttacaagc"`). -/
theorem example_6_5_comparison :
    let u : List (Fin 26) := [0, 0, 1, 0, 0, 2, 3, 3, 3, 0, 1, 0, 0, 2, 1]
    let v : List (Fin 26) := [0, 0, 2, 3, 3, 3, 0, 1, 0, 0, 2, 1]
    encodeKey32 [1] = 2#32 ∧
    encodeKey32 [2, 3] = 12#32 ∧
    (encodeKey32 [1] ^^^ encodeKey32 [2, 3]) = 14#32 ∧
    rightmostSetBit (encodeKey32 [1] ^^^ encodeKey32 [2, 3]) = 2#32 ∧
    paperBitCmpLt (encodeKey32 [1]) (encodeKey32 [2, 3]) = true ∧
    repairedBufferLt (encodePolyBuffer (factorize u)) (encodePolyBuffer (factorize v)) = true ∧
    u < v := by
  let u : List (Fin 26) := [0, 0, 1, 0, 0, 2, 3, 3, 3, 0, 1, 0, 0, 2, 1]
  let v : List (Fin 26) := [0, 0, 2, 3, 3, 3, 0, 1, 0, 0, 2, 1]
  have hu_fit : AllRunsFit6Bit u := by
    rw [allRunsFit6Bit_iff, factorize_aacaagtttacaagc (by decide) (by decide) (by decide)]
    decide
  have hv_fit : AllRunsFit6Bit v := by
    rw [allRunsFit6Bit_iff, factorize_aagtttacaagc (by decide) (by decide) (by decide)]
    decide
  have huv : u < v :=
    List.Lex.cons (List.Lex.cons (List.Lex.rel (by decide)))
  refine ⟨?_, ?_, ?_, ?_, ?_, (repairedBufferLt_iff_lt hu_fit hv_fit).mpr huv, huv⟩
  · simp [encodeKey32_cons, encodeKey32_nil]
  · simp [encodeKey32_cons, encodeKey32_nil]
  · simp [encodeKey32_cons, encodeKey32_nil]
  · rw [rightmostSetBit_eq]; simp [encodeKey32_cons, encodeKey32_nil]
  · rw [paperBitCmpLt_eq, rightmostSetBit_eq]; simp [encodeKey32_cons, encodeKey32_nil]

/-- Unconditional non-degenerate joint non-vacuity witness on `"aacaagtttacaagc"` over `Fin 26`:
simultaneously satisfies `AllRunsFit6Bit`, `IsCanonicalRle`, `PolyFactor.IsValid` (with both
repeated and strictly increasing factors), `IsPerfectXorDivision`, `IsSuffixArray`, and
`repairedBufferLt`. -/
theorem joint_nonvacuity_witness :
    let s : List (Fin 26) := [0, 0, 1, 0, 0, 2, 3, 3, 3, 0, 1, 0, 0, 2, 1]
    AllRunsFit6Bit s ∧
    IsCanonicalRle (rleEncode s) ∧
    (∀ f ∈ factorize s, f.IsValid) ∧
    IsPerfectXorDivision (xorDivide (encodeFactor32 ⟨[0], 2⟩) (encodeKey32 [0])) ∧
    Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray s (bucketSuffixSort s) ∧
    repairedBufferLt (encodePolyBuffer (factorize s))
      (encodePolyBuffer (factorize (s.drop 3))) = true := by
  let s : List (Fin 26) := [0, 0, 1, 0, 0, 2, 3, 3, 3, 0, 1, 0, 0, 2, 1]
  have hs_fit : AllRunsFit6Bit s := by
    rw [allRunsFit6Bit_iff, factorize_aacaagtttacaagc (by decide) (by decide) (by decide)]
    decide
  have hdrop_fit : AllRunsFit6Bit (s.drop 3) := by
    rw [allRunsFit6Bit_iff,
        show s.drop 3 = [0, 0, 2, 3, 3, 3, 0, 1, 0, 0, 2, 1] from rfl,
        factorize_aagtttacaagc (by decide) (by decide) (by decide)]
    decide
  have hval0 : (⟨[0], 2⟩ : PolyFactor (Fin 26)).IsValid := by
    rw [PolyFactor.isValid_iff]
    exact ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, Nat.succ_le_succ (Nat.zero_le _),
      fun _ ↦ rfl⟩
  have hlt : s < s.drop 3 :=
    List.Lex.cons (List.Lex.cons (List.Lex.rel (by decide)))
  exact ⟨hs_fit, isCanonicalRle_rleEncode s, factorize_valid s,
    (isPerfectXorDivision_iff_key_eq hval0 (List.pairwise_singleton _ _)).mpr rfl,
    isSuffixArray_bucketSuffixSort s,
    (repairedBufferLt_iff_lt hs_fit hdrop_fit).mpr hlt⟩

end Papers.arxiv_2210_01475
