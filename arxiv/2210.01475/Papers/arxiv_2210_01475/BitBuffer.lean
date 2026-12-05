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

public import Papers.arxiv_2210_01475.BucketSort
import Mathlib.Data.Nat.Bitwise

/-!
# 32-Bit Factor Buffers, XOR Division, and Bitwise Comparison (Section 6)

Formalizes Section 6 (6.1–6.4: 32-bit factor encoding, polynomial buffer representation,
XOR polynomial division, minimum differing index, rightmost-set-bit formula `n & ~(n - 1)`,
and polynomial buffer comparison) of Kunal Chowdhury, *"Designing a parallel suffix sort"*
(`arXiv:2210.01475`, `paper.md`).

## Main results

* `Papers.arxiv_2210_01475.decodeKey32_encodeKey32`, `decodeFactor32_encodeFactor32`,
  `encodePolyBuffer_decode_roundtrip`: lossless 32-bit factor and buffer encoding on `Fin 26`
  for runs `< 64` (Sections 6.1 & 6.2).
* `Papers.arxiv_2210_01475.isPerfectXorDivision_iff_key_eq`, `xorDivide_eq_zero_iff`,
  `xorDivide_coeff_extract`: exact correctness of XOR polynomial division (Section 6.3).
* `Papers.arxiv_2210_01475.firstDiffIdx_eq_some_iff`, `firstDiffIdx_eq_none_iff`,
  `firstDiffIdx_le_of_ne`: exact specification of minimum differing index / parallel
  `atomicMin` reduction (Section 6.4 Step 1).
* `Papers.arxiv_2210_01475.rightmostSetBit_getLsbD_iff`,
  `rightmostSetBit_eq_one_shiftLeft`, `rightmostSetBit_xor_least_diff`: exact bit-level
  correctness of `n & ~(n - 1)` for arbitrary bit-width `w` (Section 6.4 Step 3).
* `Papers.arxiv_2210_01475.paperBitCmpLt_prefix_counterexample`,
  `paperBitCmpLt_coeff_counterexample`, `paperBitCmpLt_iff_lt_of_not_prefix`: formal
  counterexamples for prefix factors and top-6-bit coefficients in literal Section 6.4 Step 4
  (`paper.md:307`), plus the exact non-prefix sufficiency theorem where Step 4 holds.
* `Papers.arxiv_2210_01475.repairedMaskLt_iff_lt` and `repairedBufferLt_iff_lt`:
  4-operation bitwise mask comparator and full buffer comparator matching lexicographic string
  order `u < v` on all strings over `Fin 26` satisfying `AllRunsFit6Bit`.
-/

public section

namespace Papers.arxiv_2210_01475

section BitPacking

private theorem bitvec_getLsbD_of_ge {w : ℕ} (x : BitVec w) {j : ℕ} (hj : w ≤ j) :
    x.getLsbD j = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_eq_false_of_lt
    (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hj))

/-- Bit `j` of `1#32 <<< m` (for `m < 32`) is `true` iff `j = m`. -/
private theorem one_shiftLeft_getLsbD {m : ℕ} (hm : m < 32) (j : ℕ) :
    (1#32 <<< m).getLsbD j = decide (j = m) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hj : j = m
  · subst hj
    simp [hm]
  · by_cases hlt : j < 32
    · by_cases hjm : j < m
      · simp [hlt, hjm, hj]
      · have hpos : 0 < j - m := by omega
        have h1 : (1#32).getLsbD (j - m) = false := by
          rw [BitVec.getLsbD_one]
          simp [Nat.ne_of_gt hpos]
        simp [hlt, hjm, hj, h1]
    · simp [hlt, hj]

/-- Bit `j` of `encodeKey32 k` is set iff some `c ∈ k` has `c.val = j` (Section 6.1). -/
theorem encodeKey32_getLsbD (k : List (Fin 26)) (j : ℕ) :
    (encodeKey32 k).getLsbD j = true ↔ ∃ c ∈ k, c.val = j := by
  induction k with
  | nil => simp
  | cons c cs ih =>
    rw [encodeKey32_cons, BitVec.getLsbD_or, Bool.or_eq_true,
        one_shiftLeft_getLsbD (by omega), decide_eq_true_eq, ih]
    constructor
    · rintro (rfl | ⟨c', hc', rfl⟩)
      · exact ⟨c, List.mem_cons_self .., rfl⟩
      · exact ⟨c', List.mem_cons_of_mem _ hc', rfl⟩
    · rintro ⟨c', hc', rfl⟩
      rcases List.mem_cons.mp hc' with rfl | hc''
      · exact Or.inl rfl
      · exact Or.inr ⟨c', hc'', rfl⟩

/-- `encodeKey32 k` never sets bits at positions `≥ 26`. -/
theorem encodeKey32_getLsbD_of_ge_26 (k : List (Fin 26)) {j : ℕ} (hj : 26 ≤ j) :
    (encodeKey32 k).getLsbD j = false := by
  cases h : (encodeKey32 k).getLsbD j with
  | false => rfl
  | true =>
    rcases (encodeKey32_getLsbD k j).mp h with ⟨c, _, rfl⟩
    exact absurd c.isLt (by omega)

/-- `encodeKey32 k` is fixed by masking with `low26Mask`. -/
theorem encodeKey32_and_low26Mask (k : List (Fin 26)) :
    encodeKey32 k &&& low26Mask = encodeKey32 k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, low26Mask_getLsbD i hi]
  by_cases hi26 : i < 26
  · simp [hi26]
  · rw [encodeKey32_getLsbD_of_ge_26 k (by omega)]
    simp [hi26]

/-- Decoding the lower 26 bits of `encodeKey32 k` recovers any strictly increasing key `k`
(Section 6.1). -/
theorem decodeKey32_encodeKey32 {k : List (Fin 26)} (hk : k.Pairwise (· < ·)) :
    decodeKey32 (encodeKey32 k) = k := by
  have hpw_fr : (List.finRange 26).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact hij
  have hpw_dec : (decodeKey32 (encodeKey32 k)).Pairwise (· < ·) := by
    rw [decodeKey32_eq]
    exact hpw_fr.filter _
  have hmem : ∀ c : Fin 26, c ∈ decodeKey32 (encodeKey32 k) ↔ c ∈ k := by
    intro c
    rw [decodeKey32_eq, List.mem_filter]
    simp only [List.mem_finRange, true_and]
    rw [encodeKey32_getLsbD]
    constructor
    · rintro ⟨c', hc', heq⟩
      have : c' = c := Fin.ext heq
      rwa [← this]
    · intro hc
      exact ⟨c, hc, rfl⟩
  have hperm : (decodeKey32 (encodeKey32 k)).Perm k :=
    (List.perm_ext_iff_of_nodup
      (hpw_dec.imp fun h ↦ ne_of_lt h) (hk.imp fun h ↦ ne_of_lt h)).mpr hmem
  exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ absurd (lt_trans hab hba) (lt_irrefl _))
    hpw_dec hk

/-- Masking `encodeFactor32 f` with `low26Mask` strips the top 6 coefficient bits and returns
`encodeKey32 f.key`. -/
theorem encodeFactor32_and_low26Mask (f : PolyFactor (Fin 26)) :
    encodeFactor32 f &&& low26Mask = encodeKey32 f.key := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [encodeFactor32_eq, BitVec.getLsbD_and, BitVec.getLsbD_or, low26Mask_getLsbD i hi]
  by_cases hi26 : i < 26
  · have hsh :
        ((if f.coeff ≤ 1 then 0#32 else BitVec.ofNat 32 f.coeff) <<< 26).getLsbD i = false := by
      rw [BitVec.getLsbD_shiftLeft]
      simp [hi26]
    simp [hi26, hsh]
  · rw [encodeKey32_getLsbD_of_ge_26 f.key (by omega)]
    simp [hi26]

/-- Right-shifting `encodeFactor32 f` by 26 extracts the stored 6-bit coefficient field
(`0` when `f.coeff ≤ 1`, else `f.coeff`, provided `f.coeff < 64`). -/
theorem encodeFactor32_ushiftRight_26 (f : PolyFactor (Fin 26)) (hc : f.coeff < 64) :
    (encodeFactor32 f >>> 26).toNat = if f.coeff ≤ 1 then 0 else f.coeff := by
  let v : BitVec 32 := if f.coeff ≤ 1 then 0#32 else BitVec.ofNat 32 f.coeff
  have hv_lt : v.toNat < 64 := by
    by_cases h1 : f.coeff ≤ 1
    · simp [v, h1]
    · simp only [v, h1, ↓reduceIte, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hc
  have hbv : encodeFactor32 f >>> 26 = v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeFactor32_eq, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or]
    by_cases hi6 : i < 6
    · have h26 : 26 ≤ 26 + i := by omega
      have h32 : 26 + i < 32 := by omega
      rw [encodeKey32_getLsbD_of_ge_26 f.key h26, Bool.false_or, BitVec.getLsbD_shiftLeft]
      have hsub : 26 + i - 26 = i := by omega
      simp [v, h32, hsub]
    · have hge : 32 ≤ 26 + i := by omega
      rw [bitvec_getLsbD_of_ge _ hge, bitvec_getLsbD_of_ge _ hge, Bool.or_self]
      symm
      rw [BitVec.getLsbD]
      exact Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hv_lt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ i)))
  rw [hbv]
  by_cases h1 : f.coeff ≤ 1
  · simp [v, h1]
  · simp only [v, h1, ↓reduceIte, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

/-- Exact round-trip decoding of a valid 32-bit factor with `f.coeff < 64` (Section 6.1). -/
theorem decodeFactor32_encodeFactor32 {f : PolyFactor (Fin 26)} (hv : f.IsValid)
    (hc : f.coeff < 64) : decodeFactor32 (encodeFactor32 f) = f := by
  rw [PolyFactor.isValid_iff] at hv
  rw [decodeFactor32_eq]
  apply PolyFactor.ext
  · dsimp only
    rw [decodeKey32_eq]
    have hkey : (List.finRange 26).filter (fun c ↦ (encodeFactor32 f).getLsbD c.val) =
        (List.finRange 26).filter (fun c ↦ (encodeKey32 f.key).getLsbD c.val) := by
      refine List.filter_congr fun c _ ↦ ?_
      have h := congrArg (fun w : BitVec 32 ↦ w.getLsbD c.val) (encodeFactor32_and_low26Mask f)
      rw [BitVec.getLsbD_and, low26Mask_getLsbD c.val (by omega)] at h
      simpa [c.isLt] using h
    rw [hkey, ← decodeKey32_eq, decodeKey32_encodeKey32 hv.2.1]
  · dsimp only
    rw [decodeCoeff32_eq, encodeFactor32_ushiftRight_26 f hc]
    have : 1 ≤ f.coeff := hv.2.2.1
    by_cases h1 : f.coeff ≤ 1
    · have : f.coeff = 1 := by omega
      simp [this]
    · have hne0 : f.coeff ≠ 0 := by omega
      simp [h1, hne0]

/-- Round-trip decoding of a Section 6.2 `PolyBuffer`: decoding each word of
`encodePolyBuffer (factorize s)` recovers `factorize s` whenever `AllRunsFit6Bit s`. -/
theorem encodePolyBuffer_decode_roundtrip {s : List (Fin 26)} (hs : AllRunsFit6Bit s) :
    (encodePolyBuffer (factorize s)).words.map decodeFactor32 = factorize s := by
  rw [encodePolyBuffer_words, List.map_map]
  have hid : ∀ f ∈ factorize s, (decodeFactor32 ∘ encodeFactor32) f = id f := fun f hf ↦
    decodeFactor32_encodeFactor32 (factorize_valid s f hf) ((allRunsFit6Bit_iff s).mp hs f hf)
  rw [List.map_congr_left hid, List.map_id]

end BitPacking

section XorDivision

private theorem bv_xor_and_distrib_right {w : ℕ} (a b c : BitVec w) :
    (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem bv_ushiftRight_xor {w : ℕ} (a b : BitVec w) (k : ℕ) :
    (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

/-- Simplification of `IsPerfectXorDivision`: `r = 0 ∨ r &&& low26Mask = 0` is equivalent to
`r &&& low26Mask = 0`. -/
theorem isPerfectXorDivision_iff_and_eq_zero (r : BitVec 32) :
    IsPerfectXorDivision r ↔ r &&& low26Mask = 0#32 := by
  rw [isPerfectXorDivision_iff]
  constructor
  · rintro (rfl | h)
    · simp
    · exact h
  · exact Or.inr

/-- **Section 6.3 Exact Correctness (`paper.md:290-295`)**: XORing an encoded valid factor `f`
with an encoded strictly increasing bucket key `b` produces a perfect XOR division (zero or
only the top 6 bits populated) if and only if `f.key = b`. -/
theorem isPerfectXorDivision_iff_key_eq {f : PolyFactor (Fin 26)} (hf : f.IsValid)
    {b : List (Fin 26)} (hb : b.Pairwise (· < ·)) :
    IsPerfectXorDivision (xorDivide (encodeFactor32 f) (encodeKey32 b)) ↔ f.key = b := by
  rw [isPerfectXorDivision_iff_and_eq_zero, xorDivide_eq, bv_xor_and_distrib_right,
      encodeFactor32_and_low26Mask, encodeKey32_and_low26Mask, BitVec.xor_eq_zero_iff]
  constructor
  · intro heq
    have hd := congrArg decodeKey32 heq
    rw [decodeKey32_encodeKey32 ((PolyFactor.isValid_iff f).mp hf).2.1,
        decodeKey32_encodeKey32 hb] at hd
    exact hd
  · intro h; rw [h]

/-- Section 6.3 zero-result characterization: `xorDivide` equals `0` iff the factor matches the
bucket key AND has coefficient `1` (no repetition). -/
theorem xorDivide_eq_zero_iff {f : PolyFactor (Fin 26)} (hf : f.IsValid) (hc : f.coeff < 64)
    {b : List (Fin 26)} (hb : b.Pairwise (· < ·)) :
    xorDivide (encodeFactor32 f) (encodeKey32 b) = 0#32 ↔ f.key = b ∧ f.coeff = 1 := by
  rw [xorDivide_eq, BitVec.xor_eq_zero_iff]
  constructor
  · intro heq
    have hkey : f.key = b := by
      have hmask := congrArg (fun w ↦ w &&& low26Mask) heq
      rw [encodeFactor32_and_low26Mask, encodeKey32_and_low26Mask] at hmask
      have hd := congrArg decodeKey32 hmask
      rw [decodeKey32_encodeKey32 ((PolyFactor.isValid_iff f).mp hf).2.1,
          decodeKey32_encodeKey32 hb] at hd
      exact hd
    have hsh := congrArg (fun w : BitVec 32 ↦ (w >>> 26).toNat) heq
    rw [encodeFactor32_ushiftRight_26 f hc] at hsh
    have hb0 : (encodeKey32 b >>> 26).toNat = 0 := by
      have h0 : encodeKey32 b >>> 26 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
        exact encodeKey32_getLsbD_of_ge_26 b (by omega)
      rw [h0]; rfl
    rw [hb0] at hsh
    have hge1 : 1 ≤ f.coeff := ((PolyFactor.isValid_iff f).mp hf).2.2.1
    by_cases h1 : f.coeff ≤ 1
    · exact ⟨hkey, by omega⟩
    · simp only [h1, ↓reduceIte] at hsh
      omega
  · rintro ⟨rfl, hc1⟩
    rw [encodeFactor32_eq, hc1]
    simp

/-- Section 6.3 coefficient extraction: when dividing a valid factor `f` (`f.coeff < 64`) by its
own bucket key `f.key`, the top 6 bits of `xorDivide` hold `0` (if `f.coeff = 1`) or `f.coeff`
(if `2 ≤ f.coeff < 64`). -/
theorem xorDivide_coeff_extract {f : PolyFactor (Fin 26)} (hf : f.IsValid) (hc : f.coeff < 64) :
    (xorDivide (encodeFactor32 f) (encodeKey32 f.key) >>> 26).toNat =
      if f.coeff = 1 then 0 else f.coeff := by
  have hb0 : encodeKey32 f.key >>> 26 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    exact encodeKey32_getLsbD_of_ge_26 f.key (by omega)
  rw [xorDivide_eq, bv_ushiftRight_xor, hb0, BitVec.xor_zero,
      encodeFactor32_ushiftRight_26 f hc]
  have hge1 : 1 ≤ f.coeff := ((PolyFactor.isValid_iff f).mp hf).2.2.1
  by_cases h1 : f.coeff = 1
  · simp [h1]
  · have hnot : ¬ f.coeff ≤ 1 := by omega
    simp [h1, hnot]

end XorDivision

section FirstDiffAndRightmostBit

/-- `firstDiffIdx a b = none` iff `a` and `b` agree on all common indices (one is a prefix of
the other). -/
theorem firstDiffIdx_eq_none_iff :
    ∀ (a b : List (BitVec 32)),
      firstDiffIdx a b = none ↔ ∀ i (ha : i < a.length) (hb : i < b.length), a[i] = b[i] := by
  intro a
  induction a with
  | nil =>
    intro b
    simp only [firstDiffIdx_nil_left, true_iff]
    intro i ha; simp at ha
  | cons x xs ih =>
    intro b
    cases b with
    | nil =>
      simp only [firstDiffIdx_nil_right, true_iff]
      intro i _ hb; simp at hb
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        rw [firstDiffIdx_cons_cons_eq, Option.map_eq_none_iff, ih ys]
        constructor
        · intro h i ha hb
          cases i with
          | zero => rfl
          | succ k =>
            simp only [List.length_cons] at ha hb
            exact h k (by omega) (by omega)
        · intro h k hk1 hk2
          exact h (k + 1) (by simp; omega) (by simp; omega)
      · rw [firstDiffIdx_cons_cons_ne hxy]
        constructor
        · intro h; cases h
        · intro h
          exact absurd (h 0 (by simp) (by simp)) hxy

/-- Exact specification of Section 6.4 Step 1 (`firstDiffIdx`): `firstDiffIdx a b = some i`
iff `i` is the minimum index where `a` and `b` differ. -/
theorem firstDiffIdx_eq_some_iff :
    ∀ (a b : List (BitVec 32)) (i : ℕ),
      firstDiffIdx a b = some i ↔
        ∃ (ha : i < a.length) (hb : i < b.length),
          a[i] ≠ b[i] ∧ ∀ j (hji : j < i),
            a[j]'(lt_trans hji ha) = b[j]'(lt_trans hji hb) := by
  intro a
  induction a with
  | nil =>
    intro b i
    simp only [firstDiffIdx_nil_left, reduceCtorEq, false_iff]
    rintro ⟨ha, _⟩; simp at ha
  | cons x xs ih =>
    intro b i
    cases b with
    | nil =>
      simp only [firstDiffIdx_nil_right, reduceCtorEq, false_iff]
      rintro ⟨_, hb, _⟩; simp at hb
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        rw [firstDiffIdx_cons_cons_eq]
        cases i with
        | zero =>
          simp only [Option.map_eq_some_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            exists_false, false_iff]
          rintro ⟨_, _, hne, _⟩
          exact hne rfl
        | succ k =>
          simp only [Option.map_eq_some_iff, Nat.add_right_cancel_iff, exists_eq_right, ih ys]
          constructor
          · rintro ⟨hk1, hk2, hne, hprev⟩
            refine ⟨by simp; omega, by simp; omega, hne, ?_⟩
            intro j hj
            cases j with
            | zero => rfl
            | succ m => exact hprev m (by omega)
          · rintro ⟨hk1, hk2, hne, hprev⟩
            simp only [List.length_cons] at hk1 hk2
            refine ⟨by omega, by omega, hne, ?_⟩
            intro j hj
            exact hprev (j + 1) (by omega)
      · rw [firstDiffIdx_cons_cons_ne hxy]
        cases i with
        | zero =>
          simp only [true_iff]
          refine ⟨by simp, by simp, hxy, ?_⟩
          intro j hj; omega
        | succ k =>
          simp only [Option.some.injEq, Nat.zero_ne_add_one, false_iff]
          rintro ⟨_, _, _, hprev⟩
          exact hxy (hprev 0 (Nat.zero_lt_succ k))

/-- Parallel `atomicMin` property (Section 6.4 Step 1): whenever `firstDiffIdx a b = some i`,
`i` is at most every index `k` where `a` and `b` differ. -/
theorem firstDiffIdx_le_of_ne {a b : List (BitVec 32)} {i k : ℕ}
    (h : firstDiffIdx a b = some i) (hka : k < a.length) (hkb : k < b.length)
    (hne : a[k] ≠ b[k]) : i ≤ k := by
  rcases (firstDiffIdx_eq_some_iff a b i).mp h with ⟨_, _, _, hprev⟩
  by_contra hlt
  exact hne (hprev k (Nat.lt_of_not_ge hlt))

/-- Helper: decomposing a positive natural number at its least set bit `k`. -/
private theorem exists_least_set_bit {m : ℕ} (hm : 0 < m) :
    ∃ k, m.testBit k = true ∧ ∀ i < k, m.testBit i = false := by
  have hex : ∃ k, m.testBit k = true := by
    by_contra hall
    push Not at hall
    have hm0 : m = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simpa using hall i
    omega
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi ↦ Bool.eq_false_iff.mpr (Nat.find_min hex hi)⟩

/-- Helper: if `k` is the least set bit of `m`, then `m = 2^(k + 1) * q + 2^k` for some `q`. -/
private theorem eq_two_pow_mul_add_of_least_set_bit {m k : ℕ}
    (hk : m.testBit k = true) (hmin : ∀ i < k, m.testBit i = false) :
    ∃ q, m = 2 ^ (k + 1) * q + 2 ^ k := by
  have hmod : m % 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < k
    · simp [hi, hmin i hi]
    · simp [hi]
  have hdvd : 2 ^ k ∣ m := Nat.dvd_of_mod_eq_zero hmod
  rcases hdvd with ⟨d, rfl⟩
  have hodd : d % 2 = 1 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)] at hk
    simpa [Nat.and_one_is_mod] using hk
  refine ⟨d / 2, ?_⟩
  have hd : d = 2 * (d / 2) + 1 := by omega
  calc
    2 ^ k * d = 2 ^ k * (2 * (d / 2) + 1) := by rw [← hd]
    _ = 2 ^ k * (2 * (d / 2)) + 2 ^ k * 1 := Nat.mul_add _ _ _
    _ = (2 ^ k * 2) * (d / 2) + 2 ^ k := by rw [Nat.mul_assoc, Nat.mul_one]
    _ = 2 ^ (k + 1) * (d / 2) + 2 ^ k := by rw [Nat.pow_succ]

/-- Helper: bit `j` of `2^(k + 1) * q + (2^k - 1)` vs `2^(k + 1) * q + 2^k`. -/
private theorem testBit_sub_one_at_least_set_bit {m k : ℕ}
    (hk : m.testBit k = true) (hmin : ∀ i < k, m.testBit i = false) (j : ℕ) :
    (m - 1).testBit j = if j < k then true else if j = k then false else m.testBit j := by
  rcases eq_two_pow_mul_add_of_least_set_bit hk hmin with ⟨q, rfl⟩
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hsub : 2 ^ (k + 1) * q + 2 ^ k - 1 = 2 ^ (k + 1) * q + (2 ^ k - 1) := by omega
  rw [hsub]
  have hpow : 2 ^ (k + 1) * q = 2 ^ k * (2 * q) := by
    rw [Nat.pow_succ, Nat.mul_assoc]
  by_cases hlt : j < k
  · simp only [hlt, ↓reduceIte]
    rw [hpow, Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ k - 1 < 2 ^ k)]
    simp [hlt, Nat.testBit_two_pow_sub_one]
  · by_cases heq : j = k
    · subst heq
      simp only [lt_irrefl, ↓reduceIte]
      rw [hpow, Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ j - 1 < 2 ^ j)]
      simp
    · have hgt : k < j := by omega
      simp only [hlt, heq, ↓reduceIte]
      have hdiv1 : (2 ^ (k + 1) * q + (2 ^ k - 1)) / 2 ^ j =
          (2 ^ (k + 1) * q + 2 ^ k) / 2 ^ j := by
        obtain ⟨r, rfl⟩ : ∃ r, j = (k + 1) + r := ⟨j - (k + 1), by omega⟩
        rw [Nat.pow_add 2 (k + 1) r, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
        have h1 : (2 ^ (k + 1) * q + (2 ^ k - 1)) / 2 ^ (k + 1) = q := by
          rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (by rw [Nat.pow_succ]; omega), Nat.add_zero]
        have h2 : (2 ^ (k + 1) * q + 2 ^ k) / 2 ^ (k + 1) = q := by
          rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (by rw [Nat.pow_succ]; omega), Nat.add_zero]
        rw [h1, h2]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv1]

/-- **Section 6.4 Step 3 Exact Bitvector Theorem (`paper.md:306`)**: for any bit-width `w`, any
word `n : BitVec w`, and any bit position `j < w`, bit `j` of
`rightmostSetBit n = n &&& ~~~(n - 1)` is set if and only if `j` is the least set bit of `n`. -/
theorem rightmostSetBit_getLsbD_iff {w : ℕ} (n : BitVec w) {j : ℕ} (hj : j < w) :
    (rightmostSetBit n).getLsbD j = true ↔
      n.getLsbD j = true ∧ ∀ i < j, n.getLsbD i = false := by
  rw [rightmostSetBit_eq, BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hn : n = 0#w
  · subst hn; simp
  · have hpos : 0 < n.toNat := by
      by_contra h0
      have : n.toNat = 0 := by omega
      exact hn (BitVec.eq_of_toNat_eq (by simpa using this))
    rcases exists_least_set_bit hpos with ⟨k, hk, hmin⟩
    have h1w : (1 : BitVec w) = 1#w := rfl
    have hsub_toNat : (n - 1).toNat = n.toNat - 1 := by
      rw [h1w, BitVec.toNat_sub]
      have h1 : (1#w).toNat = 1 % 2 ^ w := BitVec.toNat_ofNat 1 w
      have hw : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
      rw [Nat.mod_eq_of_lt hw] at h1
      rw [h1]
      have : n.toNat < 2 ^ w := n.isLt
      have : 2 ^ w - 1 + n.toNat = 2 ^ w + (n.toNat - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have htest : (n - 1).getLsbD j =
        if j < k then true else if j = k then false else n.getLsbD j := by
      rw [BitVec.getLsbD, hsub_toNat, testBit_sub_one_at_least_set_bit hk hmin j]
      rfl
    have hnj : n.getLsbD j = n.toNat.testBit j := rfl
    have hni : ∀ i < j, n.getLsbD i = n.toNat.testBit i := fun _ _ ↦ rfl
    rw [htest]
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true, false_iff,
                 not_and]
      intro htrue
      rw [hnj] at htrue
      exact absurd htrue (by rw [hmin j hjk]; decide)
    · by_cases heq : j = k
      · subst heq
        simp only [lt_irrefl, ↓reduceIte, hj, decide_true, Bool.not_false, Bool.and_true, hnj, hk,
                   true_iff, true_and]
        intro i hi
        rw [hni i hi]
        exact hmin i hi
      · have hgt : k < j := by omega
        simp only [hjk, heq, ↓reduceIte, hj, decide_true, Bool.true_and, Bool.and_not_self,
                   Bool.false_eq_true, false_iff, not_and]
        intro _ hall
        have := hall k hgt
        rw [hni k hgt, hk] at this
        exact Bool.noConfusion this

/-- If `k < w` is the least set bit of `n : BitVec w`, then `rightmostSetBit n = 1#w <<< k`. -/
theorem rightmostSetBit_eq_one_shiftLeft {w : ℕ} {n : BitVec w} {k : ℕ} (hk : k < w)
    (hset : n.getLsbD k = true) (hmin : ∀ i < k, n.getLsbD i = false) :
    rightmostSetBit n = 1#w <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : (1#w <<< k).getLsbD i = decide (i = k) := by
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hik : i = k
    · subst hik; simp [hk, show 0 < w by omega]
    · by_cases hlt : i < k
      · simp [hi, hlt, hik]
      · have hpos : 0 < i - k := by omega
        have h1' : (1#w).getLsbD (i - k) = false := by
          rw [BitVec.getLsbD_one]
          simp [Nat.ne_of_gt hpos]
        simp [hi, hlt, hik, h1']
  rw [h1]
  cases h : (rightmostSetBit n).getLsbD i with
  | true =>
    rcases (rightmostSetBit_getLsbD_iff n hi).mp h with ⟨hi_set, hi_min⟩
    have heq : i = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hmin i hlt] at hi_set; exact Bool.noConfusion hi_set
      · rw [hi_min k hgt] at hset; exact Bool.noConfusion hset
    simp [heq]
  | false =>
    by_cases hik : i = k
    · subst hik
      have htrue := (rightmostSetBit_getLsbD_iff n hk).mpr ⟨hset, hmin⟩
      rw [h] at htrue
      exact Bool.noConfusion htrue
    · simp [hik]

/-- Section 6.4 Steps 2–3: for any two distinct `w`-bit words `w₁ ≠ w₂`,
`rightmostSetBit (w₁ ^^^ w₂)` has a unique set bit, located at the least index where `w₁` and
`w₂` differ. -/
theorem rightmostSetBit_xor_least_diff {w : ℕ} {w₁ w₂ : BitVec w} (hne : w₁ ≠ w₂) :
    ∃ k < w,
      rightmostSetBit (w₁ ^^^ w₂) = 1#w <<< k ∧
      w₁.getLsbD k ≠ w₂.getLsbD k ∧
      ∀ i < k, w₁.getLsbD i = w₂.getLsbD i := by
  have hxor_ne : w₁ ^^^ w₂ ≠ 0#w := fun h ↦ hne (BitVec.xor_eq_zero_iff.mp h)
  have hpos : 0 < (w₁ ^^^ w₂).toNat := by
    by_contra h0
    have hz : (w₁ ^^^ w₂).toNat = 0 := by omega
    exact hxor_ne (BitVec.eq_of_toNat_eq (by simpa using hz))
  rcases exists_least_set_bit hpos with ⟨k, hk, hmin⟩
  have hkw : k < w := by
    by_contra hge
    have : (w₁ ^^^ w₂).toNat.testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (w₁ ^^^ w₂).isLt
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
    rw [this] at hk
    exact Bool.noConfusion hk
  have hset : (w₁ ^^^ w₂).getLsbD k = true := hk
  have hmin' : ∀ i < k, (w₁ ^^^ w₂).getLsbD i = false := hmin
  refine ⟨k, hkw, rightmostSetBit_eq_one_shiftLeft hkw hset hmin', ?_, ?_⟩
  · rw [BitVec.getLsbD_xor] at hset
    cases h1 : w₁.getLsbD k <;> cases h2 : w₂.getLsbD k <;> simp [h1, h2] at hset ⊢
  · intro i hi
    have hf := hmin' i hi
    rw [BitVec.getLsbD_xor] at hf
    cases h1 : w₁.getLsbD i <;> cases h2 : w₂.getLsbD i <;> simp [h1, h2] at hf ⊢

/-- For any nonempty strictly increasing key `c :: cs : List (Fin 26)`, `rightmostSetBit` of its
32-bit mask isolates `1#32 <<< c.val` (the smallest character). -/
theorem rightmostSetBit_encodeKey32_cons {c : Fin 26} {cs : List (Fin 26)}
    (h : (c :: cs).Pairwise (· < ·)) :
    rightmostSetBit (encodeKey32 (c :: cs)) = 1#32 <<< c.val := by
  refine rightmostSetBit_eq_one_shiftLeft (by omega) ?_ ?_
  · exact (encodeKey32_getLsbD (c :: cs) c.val).mpr ⟨c, List.mem_cons_self .., rfl⟩
  · intro i hi
    cases hbit : (encodeKey32 (c :: cs)).getLsbD i with
    | false => rfl
    | true =>
      rcases (encodeKey32_getLsbD (c :: cs) i).mp hbit with ⟨d, hd, rfl⟩
      rcases List.mem_cons.mp hd with rfl | hd'
      · omega
      · have hcd : c < d := List.rel_of_pairwise_cons h hd'
        exact absurd hcd (by omega)

end FirstDiffAndRightmostBit

section BitwiseComparisonTheorems

/-- Helper: `(1#32 <<< m).toNat = 2 ^ m` for `m < 32`. -/
private theorem toNat_one_shiftLeft {m : ℕ} (hm : m < 32) : (1#32 <<< m).toNat = 2 ^ m := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 32), Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hm)

/-- Helper: if bit `d` of `m : ℕ` is set, then `2 ^ d ≤ m`. -/
private theorem two_pow_le_of_testBit {m d : ℕ} (h : m.testBit d = true) : 2 ^ d ≤ m := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at h
  have hne : m / 2 ^ d ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  have hge1 : 1 ≤ m / 2 ^ d := Nat.pos_of_ne_zero hne
  have h1 : 2 ^ d * 1 ≤ 2 ^ d * (m / 2 ^ d) := Nat.mul_le_mul_left (2 ^ d) hge1
  have h2 : 2 ^ d * (m / 2 ^ d) ≤ m := Nat.mul_div_le m (2 ^ d)
  omega

/-- Helper: if every set bit of `m : ℕ` is `< k`, then `m < 2 ^ k`. -/
private theorem lt_two_pow_of_testBit {m k : ℕ} (h : ∀ j, m.testBit j = true → j < k) :
    m < 2 ^ k := by
  by_contra hge
  have hdiv : 0 < m / 2 ^ k := Nat.div_pos (Nat.le_of_not_lt hge) (Nat.two_pow_pos k)
  rcases exists_least_set_bit hdiv with ⟨r, hr, _⟩
  have htest : m.testBit (k + r) = true := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hr
  have := h (k + r) htest
  omega

/-- Key bridge lemma: for any `k : List (Fin 26)` and `c : Fin 26` with `c ∉ k`,
`(1#32 <<< c.val) < encodeKey32 k` iff `k` contains an element strictly greater than `c`. -/
private theorem one_shiftLeft_lt_encodeKey32_iff {k : List (Fin 26)} {c : Fin 26} (hc : c ∉ k) :
    (1#32 <<< c.val) < encodeKey32 k ↔ ∃ d ∈ k, c < d := by
  rw [BitVec.lt_def, toNat_one_shiftLeft (by omega)]
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have hbound : (encodeKey32 k).toNat < 2 ^ c.val := by
      refine lt_two_pow_of_testBit fun j hj ↦ ?_
      have hget : (encodeKey32 k).getLsbD j = true := hj
      rcases (encodeKey32_getLsbD k j).mp hget with ⟨d, hd, rfl⟩
      have hle : d ≤ c := hno d hd
      have hne : d ≠ c := fun heq ↦ hc (heq ▸ hd)
      exact show d < c from lt_of_le_of_ne hle hne
    omega
  · rintro ⟨d, hd, hcd⟩
    have hget : (encodeKey32 k).getLsbD d.val = true :=
      (encodeKey32_getLsbD k d.val).mpr ⟨d, hd, rfl⟩
    have hle := two_pow_le_of_testBit hget
    have hpow : 2 ^ c.val < 2 ^ d.val := Nat.pow_lt_pow_right (by omega) hcd
    omega

/-- Opposite-direction bridge: for `c ∉ k`, `encodeKey32 k < 1#32 <<< c.val` iff every element
of `k` is strictly smaller than `c`. -/
private theorem encodeKey32_lt_one_shiftLeft_iff {k : List (Fin 26)} {c : Fin 26} (hc : c ∉ k) :
    encodeKey32 k < (1#32 <<< c.val) ↔ ∀ d ∈ k, d < c := by
  have hne : encodeKey32 k ≠ 1#32 <<< c.val := by
    intro heq
    have h := congrArg (fun w : BitVec 32 ↦ w.getLsbD c.val) heq
    rw [one_shiftLeft_getLsbD (by omega)] at h
    simp only [decide_true] at h
    rcases (encodeKey32_getLsbD k c.val).mp h with ⟨d, hd, hval⟩
    exact hc (Fin.ext hval ▸ hd)
  constructor
  · intro hlt d hd
    by_contra hge
    have hcd : c < d := lt_of_le_of_ne (not_lt.mp hge) (fun heq ↦ hc (heq ▸ hd))
    have hgt := (one_shiftLeft_lt_encodeKey32_iff hc).mpr ⟨d, hd, hcd⟩
    rw [BitVec.lt_def] at hlt hgt
    omega
  · intro hall
    by_contra hnot
    have hgt : 1#32 <<< c.val < encodeKey32 k := by
      rw [BitVec.lt_def] at hnot ⊢
      have hneq : (encodeKey32 k).toNat ≠ (1#32 <<< c.val).toNat :=
        fun h ↦ hne (BitVec.eq_of_toNat_eq h)
      omega
    rcases (one_shiftLeft_lt_encodeKey32_iff hc).mp hgt with ⟨d, hd, hcd⟩
    exact lt_asymm hcd (hall d hd)

/-- Helper: splitting a strictly increasing list at threshold `c`. -/
private theorem pairwise_split_at (c : Fin 26) :
    ∀ (l : List (Fin 26)), l.Pairwise (· < ·) →
      l = l.filter (fun x ↦ decide (x < c)) ++ l.filter (fun x ↦ decide (c ≤ x)) := by
  intro l hl
  induction l with
  | nil => simp
  | cons a as ih =>
    have htail := List.Pairwise.of_cons hl
    by_cases hac : a < c
    · have hnot : ¬ c ≤ a := not_le.mpr hac
      simp only [List.filter_cons, hac, decide_true, hnot, decide_false]
      exact congrArg (a :: ·) (ih htail)
    · have hca : c ≤ a := not_lt.mp hac
      have hall_ge : ∀ x ∈ as, c ≤ x := fun x hx ↦
        le_trans hca (le_of_lt (List.rel_of_pairwise_cons hl hx))
      have hf1 : as.filter (fun x ↦ decide (x < c)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [not_lt.mpr (hall_ge x hx)]
      have hf2 : as.filter (fun x ↦ decide (c ≤ x)) = as :=
        List.filter_eq_self.mpr fun x hx ↦ by simp [hall_ge x hx]
      simp [hac, hca, hf1, hf2]

/-- Helper: lexicographic order on strictly increasing lists characterized by the least element
of their symmetric difference. -/
private theorem pairwise_lt_iff_of_least_symm_diff {k₁ k₂ : List (Fin 26)}
    (hk₁ : k₁.Pairwise (· < ·)) (hk₂ : k₂.Pairwise (· < ·))
    {c : Fin 26} (hagree : ∀ x : Fin 26, x < c → (x ∈ k₁ ↔ x ∈ k₂)) :
    (c ∈ k₁ → c ∉ k₂ → (k₁ < k₂ ↔ ∃ d ∈ k₂, c < d)) ∧
    (c ∉ k₁ → c ∈ k₂ → (k₁ < k₂ ↔ ∀ d ∈ k₁, d < c)) := by
  have hpref_eq :
      k₁.filter (fun x ↦ decide (x < c)) = k₂.filter (fun x ↦ decide (x < c)) := by
    have hpw1 := hk₁.filter (fun x ↦ decide (x < c))
    have hpw2 := hk₂.filter (fun x ↦ decide (x < c))
    have hmem : ∀ x, x ∈ k₁.filter (fun x ↦ decide (x < c)) ↔
        x ∈ k₂.filter (fun x ↦ decide (x < c)) := by
      intro x
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨hx1, hxc⟩ ↦ ⟨(hagree x hxc).mp hx1, hxc⟩,
             fun ⟨hx2, hxc⟩ ↦ ⟨(hagree x hxc).mpr hx2, hxc⟩⟩
    exact ((List.perm_ext_iff_of_nodup
      (hpw1.imp fun h ↦ ne_of_lt h) (hpw2.imp fun h ↦ ne_of_lt h)).mpr hmem).eq_of_pairwise
      (fun _ _ _ _ hab hba ↦ absurd (lt_trans hab hba) (lt_irrefl _)) hpw1 hpw2
  have hlt_suffix :
      k₁ < k₂ ↔
        k₁.filter (fun x ↦ decide (c ≤ x)) < k₂.filter (fun x ↦ decide (c ≤ x)) := by
    conv_lhs => rw [pairwise_split_at c k₁ hk₁, pairwise_split_at c k₂ hk₂, hpref_eq]
    induction k₂.filter (fun x ↦ decide (x < c)) with
    | nil => simp
    | cons a as ih =>
      simp only [List.cons_append]
      constructor
      · intro h
        cases h with
        | rel hlt => exact absurd hlt (lt_irrefl a)
        | cons htail => exact ih.mp htail
      · intro h; exact List.Lex.cons (ih.mpr h)
  have hhead_mem : ∀ (l : List (Fin 26)), l.Pairwise (· < ·) → c ∈ l →
      ∃ rs, l.filter (fun x ↦ decide (c ≤ x)) = c :: rs := by
    intro l hl hc
    have hpw := hl.filter (fun x ↦ decide (c ≤ x))
    have hcmem : c ∈ l.filter (fun x ↦ decide (c ≤ x)) := by simp [hc]
    cases hf : l.filter (fun x ↦ decide (c ≤ x)) with
    | nil => rw [hf] at hcmem; exact nomatch hcmem
    | cons y ys =>
      rw [hf] at hpw hcmem
      have hy : c ≤ y := by
        have hmemy : y ∈ l.filter (fun x ↦ decide (c ≤ x)) := by
          rw [hf]; exact List.mem_cons_self ..
        exact of_decide_eq_true (List.mem_filter.mp hmemy).2
      rcases List.mem_cons.mp hcmem with rfl | hcy
      · exact ⟨ys, rfl⟩
      · have hyc : y < c := List.rel_of_pairwise_cons hpw hcy
        exact absurd (lt_of_le_of_lt hy hyc) (lt_irrefl c)
  have hhead_not_mem : ∀ (l : List (Fin 26)), c ∉ l →
      (l.filter (fun x ↦ decide (c ≤ x)) = [] ↔ ∀ d ∈ l, d < c) ∧
      (∀ d ds, l.filter (fun x ↦ decide (c ≤ x)) = d :: ds → c < d) := by
    intro l hnc
    constructor
    · rw [List.filter_eq_nil_iff]
      simp only [decide_eq_true_eq, not_le]
    · intro d ds hf
      have hmemd : d ∈ l.filter (fun x ↦ decide (c ≤ x)) := by rw [hf]; exact List.mem_cons_self ..
      rcases List.mem_filter.mp hmemd with ⟨hdl, hcd⟩
      have hne : c ≠ d := fun heq ↦ hnc (heq ▸ hdl)
      exact lt_of_le_of_ne (of_decide_eq_true hcd) hne
  constructor
  · intro hc1 hnc2
    rw [hlt_suffix]
    rcases hhead_mem k₁ hk₁ hc1 with ⟨rs1, hr1⟩
    rw [hr1]
    rcases hhead_not_mem k₂ hnc2 with ⟨hnil, hgt⟩
    cases hr2 : k₂.filter (fun x ↦ decide (c ≤ x)) with
    | nil =>
      have hall := hnil.mp hr2
      constructor
      · intro h; exact nomatch h
      · rintro ⟨d, hd, hcd⟩; exact absurd (hall d hd) (not_lt_of_gt hcd)
    | cons d ds =>
      have hcd := hgt d ds hr2
      have hmemd : d ∈ k₂ := by
        have : d ∈ k₂.filter (fun x ↦ decide (c ≤ x)) := by rw [hr2]; exact List.mem_cons_self ..
        exact (List.mem_filter.mp this).1
      exact ⟨fun _ ↦ ⟨d, hmemd, hcd⟩, fun _ ↦ List.Lex.rel hcd⟩
  · intro hnc1 hc2
    rw [hlt_suffix]
    rcases hhead_mem k₂ hk₂ hc2 with ⟨rs2, hr2⟩
    rw [hr2]
    rcases hhead_not_mem k₁ hnc1 with ⟨hnil, hgt⟩
    cases hr1 : k₁.filter (fun x ↦ decide (c ≤ x)) with
    | nil =>
      exact ⟨fun _ ↦ hnil.mp hr1, fun _ ↦ List.Lex.nil⟩
    | cons d ds =>
      have hcd := hgt d ds hr1
      have hmemd : d ∈ k₁ := by
        have : d ∈ k₁.filter (fun x ↦ decide (c ≤ x)) := by rw [hr1]; exact List.mem_cons_self ..
        exact (List.mem_filter.mp this).1
      constructor
      · intro h
        cases h with
        | rel hdc => exact absurd (lt_trans hcd hdc) (lt_irrefl c)
        | cons _ => exact absurd hcd (lt_irrefl c)
      · intro hall
        exact absurd (hall d hmemd) (not_lt_of_gt hcd)

/-- Helper: bit test `(encodeKey32 k &&& (1#32 <<< c.val)) != 0#32` iff `c ∈ k`. -/
private theorem encodeKey32_and_one_shiftLeft_bne_zero (k : List (Fin 26)) (c : Fin 26) :
    ((encodeKey32 k &&& (1#32 <<< c.val)) != 0#32) = true ↔ c ∈ k := by
  rw [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    by_contra hnc
    apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [BitVec.getLsbD_and, one_shiftLeft_getLsbD (by omega), BitVec.getLsbD_zero]
    by_cases hic : i = c.val
    · rw [hic]
      have hfalse : (encodeKey32 k).getLsbD c.val = false := by
        cases hb : (encodeKey32 k).getLsbD c.val with
        | false => rfl
        | true =>
          rcases (encodeKey32_getLsbD k c.val).mp hb with ⟨y, hy, hxy⟩
          exact absurd (Fin.ext hxy ▸ hy) hnc
      simp [hfalse]
    · simp [hic]
  · intro hc_mem h0
    have h := congrArg (fun w : BitVec 32 ↦ w.getLsbD c.val) h0
    rw [BitVec.getLsbD_and, one_shiftLeft_getLsbD (by omega), BitVec.getLsbD_zero] at h
    have hset : (encodeKey32 k).getLsbD c.val = true :=
      (encodeKey32_getLsbD k c.val).mpr ⟨c, hc_mem, rfl⟩
    simp [hset] at h

/-- **Exact 4-Operation Bitwise Repair of Section 6.4 (`paper.md:304-308`)**:
for ALL strictly increasing factor keys `k₁, k₂ : List (Fin 26)` (including prefix pairs and
empty keys), `repairedMaskLt (encodeKey32 k₁) (encodeKey32 k₂) = true ↔ k₁ < k₂`. -/
theorem repairedMaskLt_iff_lt {k₁ k₂ : List (Fin 26)}
    (hk₁ : k₁.Pairwise (· < ·)) (hk₂ : k₂.Pairwise (· < ·)) :
    repairedMaskLt (encodeKey32 k₁) (encodeKey32 k₂) = true ↔ k₁ < k₂ := by
  rw [repairedMaskLt_eq]
  by_cases heq : encodeKey32 k₁ = encodeKey32 k₂
  · have hk : k₁ = k₂ := by
      have hd := congrArg decodeKey32 heq
      rwa [decodeKey32_encodeKey32 hk₁, decodeKey32_encodeKey32 hk₂] at hd
    subst hk
    simp only [BitVec.xor_self]
    have h0 : rightmostSetBit 0#32 = 0#32 := by rw [rightmostSetBit_eq]; simp
    rw [h0]
    simp
  · rcases rightmostSetBit_xor_least_diff heq with ⟨j, hj32, hlsb, hdiff, hagree_bits⟩
    have hj26 : j < 26 := by
      by_contra hge
      have hge' : 26 ≤ j := by omega
      exact hdiff ((encodeKey32_getLsbD_of_ge_26 k₁ hge').trans
        (encodeKey32_getLsbD_of_ge_26 k₂ hge').symm)
    let c : Fin 26 := ⟨j, hj26⟩
    have hagree : ∀ x : Fin 26, x < c → (x ∈ k₁ ↔ x ∈ k₂) := by
      intro x hxc
      have hb := hagree_bits x.val hxc
      have h1 : x ∈ k₁ ↔ (encodeKey32 k₁).getLsbD x.val = true := by
        rw [encodeKey32_getLsbD]
        exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ Fin.ext hxy ▸ hy⟩
      have h2 : x ∈ k₂ ↔ (encodeKey32 k₂).getLsbD x.val = true := by
        rw [encodeKey32_getLsbD]
        exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ Fin.ext hxy ▸ hy⟩
      rw [h1, h2, hb]
    dsimp only
    rw [hlsb]
    rcases pairwise_lt_iff_of_least_symm_diff hk₁ hk₂ hagree with ⟨h12, h21⟩
    by_cases hc1 : c ∈ k₁
    · have hnc2 : c ∉ k₂ := by
        intro hc2
        have hb1 : (encodeKey32 k₁).getLsbD c.val = true :=
          (encodeKey32_getLsbD k₁ c.val).mpr ⟨c, hc1, rfl⟩
        have hb2 : (encodeKey32 k₂).getLsbD c.val = true :=
          (encodeKey32_getLsbD k₂ c.val).mpr ⟨c, hc2, rfl⟩
        exact hdiff (hb1.trans hb2.symm)
      have hcond : ((encodeKey32 k₁ &&& (1#32 <<< c.val)) != 0#32) = true :=
        (encodeKey32_and_one_shiftLeft_bne_zero k₁ c).mpr hc1
      rw [show (1#32 <<< j) = (1#32 <<< c.val) from rfl, hcond]
      simp only [↓reduceIte, decide_eq_true_eq]
      rw [one_shiftLeft_lt_encodeKey32_iff hnc2, h12 hc1 hnc2]
    · have hc2 : c ∈ k₂ := by
        by_contra hnc2
        have hb1 : (encodeKey32 k₁).getLsbD c.val = false := by
          cases hb : (encodeKey32 k₁).getLsbD c.val with
          | false => rfl
          | true =>
            rcases (encodeKey32_getLsbD k₁ c.val).mp hb with ⟨y, hy, hxy⟩
            exact absurd (Fin.ext hxy ▸ hy) hc1
        have hb2 : (encodeKey32 k₂).getLsbD c.val = false := by
          cases hb : (encodeKey32 k₂).getLsbD c.val with
          | false => rfl
          | true =>
            rcases (encodeKey32_getLsbD k₂ c.val).mp hb with ⟨y, hy, hxy⟩
            exact absurd (Fin.ext hxy ▸ hy) hnc2
        exact hdiff (hb1.trans hb2.symm)
      have hcond : ((encodeKey32 k₁ &&& (1#32 <<< c.val)) != 0#32) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hc1 ((encodeKey32_and_one_shiftLeft_bne_zero k₁ c).mp h)
      rw [show (1#32 <<< j) = (1#32 <<< c.val) from rfl, hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      rw [encodeKey32_lt_one_shiftLeft_iff hc1, h21 hc1 hc2]

/-- **Exact Sufficiency Regime for Literal Section 6.4 Step 4 (`paper.md:304-308`)**:
for strictly increasing factor keys `k₁, k₂ : List (Fin 26)` such that neither is a prefix of
the other, `paperBitCmpLt (encodeKey32 k₁) (encodeKey32 k₂) = true ↔ k₁ < k₂`. -/
theorem paperBitCmpLt_iff_lt_of_not_prefix {k₁ k₂ : List (Fin 26)}
    (hk₁ : k₁.Pairwise (· < ·)) (hk₂ : k₂.Pairwise (· < ·))
    (hnp₁ : ¬ k₁ <+: k₂) (hnp₂ : ¬ k₂ <+: k₁) :
    paperBitCmpLt (encodeKey32 k₁) (encodeKey32 k₂) = true ↔ k₁ < k₂ := by
  rw [← repairedMaskLt_iff_lt hk₁ hk₂, paperBitCmpLt_eq, repairedMaskLt_eq]
  have hne : encodeKey32 k₁ ≠ encodeKey32 k₂ := by
    intro heq
    have hk : k₁ = k₂ := by
      have hd := congrArg decodeKey32 heq
      rwa [decodeKey32_encodeKey32 hk₁, decodeKey32_encodeKey32 hk₂] at hd
    exact hnp₁ (hk ▸ List.prefix_rfl)
  rcases rightmostSetBit_xor_least_diff hne with ⟨j, hj32, hlsb, hdiff, hagree_bits⟩
  have hj26 : j < 26 := by
    by_contra hge
    have hge' : 26 ≤ j := by omega
    exact hdiff ((encodeKey32_getLsbD_of_ge_26 k₁ hge').trans
      (encodeKey32_getLsbD_of_ge_26 k₂ hge').symm)
  let c : Fin 26 := ⟨j, hj26⟩
  have hagree : ∀ x : Fin 26, x < c → (x ∈ k₁ ↔ x ∈ k₂) := by
    intro x hxc
    have hb := hagree_bits x.val hxc
    have h1 : x ∈ k₁ ↔ (encodeKey32 k₁).getLsbD x.val = true := by
      rw [encodeKey32_getLsbD]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ Fin.ext hxy ▸ hy⟩
    have h2 : x ∈ k₂ ↔ (encodeKey32 k₂).getLsbD x.val = true := by
      rw [encodeKey32_getLsbD]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ Fin.ext hxy ▸ hy⟩
    rw [h1, h2, hb]
  have hpref_of_all_lt : ∀ (a b : List (Fin 26)), a.Pairwise (· < ·) → b.Pairwise (· < ·) →
      (∀ x : Fin 26, x < c → (x ∈ a ↔ x ∈ b)) → (∀ d ∈ a, d < c) → a <+: b := by
    intro a b ha hb hag hall
    have heq_ab : a = b.filter (fun x ↦ decide (x < c)) := by
      have hpw_b := hb.filter (fun x ↦ decide (x < c))
      have hmem : ∀ x, x ∈ a ↔ x ∈ b.filter (fun x ↦ decide (x < c)) := by
        intro x
        rw [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun hxa ↦ ⟨(hag x (hall x hxa)).mp hxa, hall x hxa⟩,
               fun ⟨hxb, hxc⟩ ↦ (hag x hxc).mpr hxb⟩
      exact ((List.perm_ext_iff_of_nodup
        (ha.imp fun h ↦ ne_of_lt h) (hpw_b.imp fun h ↦ ne_of_lt h)).mpr hmem).eq_of_pairwise
        (fun _ _ _ _ hab hba ↦ absurd (lt_trans hab hba) (lt_irrefl _)) ha hpw_b
    exact ⟨b.filter (fun x ↦ decide (c ≤ x)), by rw [heq_ab, ← pairwise_split_at c b hb]⟩
  dsimp only
  rw [hlsb, show (1#32 <<< j) = (1#32 <<< c.val) from rfl]
  by_cases hcond : ((encodeKey32 k₁ &&& (1#32 <<< c.val)) != 0#32) = true
  · rw [hcond]
    simp only [↓reduceIte, true_iff, decide_eq_true_eq]
    have hc1 : c ∈ k₁ := (encodeKey32_and_one_shiftLeft_bne_zero k₁ c).mp hcond
    have hnc2 : c ∉ k₂ := by
      intro hc2
      have hb1 := (encodeKey32_getLsbD k₁ c.val).mpr ⟨c, hc1, rfl⟩
      have hb2 := (encodeKey32_getLsbD k₂ c.val).mpr ⟨c, hc2, rfl⟩
      exact hdiff (hb1.trans hb2.symm)
    rw [one_shiftLeft_lt_encodeKey32_iff hnc2]
    by_contra hno
    push Not at hno
    have hall : ∀ d ∈ k₂, d < c := fun d hd ↦
      lt_of_le_of_ne (hno d hd) (fun heq ↦ hnc2 (heq ▸ hd))
    exact hnp₂ (hpref_of_all_lt k₂ k₁ hk₂ hk₁ (fun x hx ↦ (hagree x hx).symm) hall)
  · have hcf : ((encodeKey32 k₁ &&& (1#32 <<< c.val)) != 0#32) = false :=
      Bool.eq_false_iff.mpr hcond
    rw [hcf]
    simp only [Bool.false_eq_true, ↓reduceIte, false_iff, decide_eq_true_eq]
    have hnc1 : c ∉ k₁ := fun hc1 ↦
      hcond ((encodeKey32_and_one_shiftLeft_bne_zero k₁ c).mpr hc1)
    rw [encodeKey32_lt_one_shiftLeft_iff hnc1]
    intro hall
    exact hnp₁ (hpref_of_all_lt k₁ k₂ hk₁ hk₂ hagree hall)

/-- **Counterexample 1 to Literal Section 6.4 Step 4 (`paper.md:307`)**:
on the prefix pair `k₁ = [0, 1]` (`1.x`, leading factor of `"abaa"` in Table 1.1) and
`k₂ = [0, 1, 2]` (`1.x.x^2`, leading factor of `"abcbabaa"` in Table 1.1), `k₁ < k₂`
lexicographically, yet `paperBitCmpLt` reverses the order. -/
theorem paperBitCmpLt_prefix_counterexample :
    let k₁ : List (Fin 26) := [0, 1]
    let k₂ : List (Fin 26) := [0, 1, 2]
    k₁ < k₂ ∧
      paperBitCmpLt (encodeKey32 k₁) (encodeKey32 k₂) = false ∧
      paperBitCmpLt (encodeKey32 k₂) (encodeKey32 k₁) = true := by
  refine ⟨List.Lex.cons (List.Lex.cons List.Lex.nil), ?_, ?_⟩
  · rw [paperBitCmpLt_eq, rightmostSetBit_eq]
    simp only [encodeKey32_cons, encodeKey32_nil]
    decide
  · rw [paperBitCmpLt_eq, rightmostSetBit_eq]
    simp only [encodeKey32_cons, encodeKey32_nil]
    decide

/-- **Counterexample 2 to Literal Section 6.4 Step 4 (`paper.md:307`)**:
on repeated factors `2`, `3`, `4` of character `0` (with coefficients stored in the top 6 bits),
`paperBitCmpLt` orders `3 < 2` (reversing `"aa" < "aaa"`) while also giving `2 < 4` and
`3 < 4`. -/
theorem paperBitCmpLt_coeff_counterexample :
    let w₂ := encodeFactor32 ⟨[0], 2⟩
    let w₃ := encodeFactor32 ⟨[0], 3⟩
    let w₄ := encodeFactor32 ⟨[0], 4⟩
    paperBitCmpLt w₃ w₂ = true ∧ paperBitCmpLt w₂ w₄ = true ∧ paperBitCmpLt w₃ w₄ = true := by
  simp only [paperBitCmpLt_eq, rightmostSetBit_eq, encodeFactor32_eq, encodeKey32_cons,
             encodeKey32_nil]
  decide

/-- Helper: `getD` at an in-bounds index equals `getElem`. -/
private theorem getD_eq_getElem {β : Type*} (l : List β) (d : β) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Helper: `1#32 <<< d.val < 1#32 <<< c.val ↔ d < c` for `d, c : Fin 26`. -/
private theorem one_shiftLeft_lt_one_shiftLeft_iff (d c : Fin 26) :
    (1#32 <<< d.val) < (1#32 <<< c.val) ↔ d < c := by
  rw [BitVec.lt_def, toNat_one_shiftLeft (by omega), toNat_one_shiftLeft (by omega)]
  exact ⟨fun h ↦ (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h,
         fun h ↦ Nat.pow_lt_pow_right (by omega) h⟩

/-- Helper: decoding a nonempty valid factor list starts with the head of its first key. -/
private theorem polyDecode_head_eq {f : PolyFactor (Fin 26)} {fs : List (PolyFactor (Fin 26))}
    (hf : f.IsValid) {c : Fin 26} {cs : List (Fin 26)} (hk : f.key = c :: cs) :
    ∃ rest, polyDecode (f :: fs) = c :: rest := by
  rw [PolyFactor.isValid_iff] at hf
  rw [polyDecode_cons]
  by_cases h1 : f.coeff = 1
  · have hf_eq : f = PolyFactor.mk (c :: cs) 1 := PolyFactor.ext hk h1
    rw [hf_eq, PolyFactor.decode_coeff_one, List.cons_append]
    exact ⟨_, rfl⟩
  · have hgt : 1 < f.coeff := by omega
    have hlen1 : f.key.length = 1 := hf.2.2.2 hgt
    rw [hk] at hlen1
    cases cs with
    | nil =>
      have hf_eq : f = PolyFactor.mk [c] f.coeff := PolyFactor.ext hk rfl
      rw [hf_eq, PolyFactor.decode_singleton]
      cases hm : f.coeff with
      | zero => omega
      | succ k =>
        rw [List.replicate_succ, List.cons_append]
        exact ⟨_, rfl⟩
    | cons _ _ => simp at hlen1

/-- Helper: appending a common prefix cancels under `<`. -/
private theorem append_left_lt_iff_fin {p u v : List (Fin 26)} :
    p ++ u < p ++ v ↔ u < v := by
  induction p with
  | nil => simp
  | cons a as ih =>
    rw [List.cons_append, List.cons_append]
    constructor
    · intro h
      cases h with
      | rel hlt => exact absurd hlt (lt_irrefl a)
      | cons htail => exact ih.mp htail
    · intro h; exact List.Lex.cons (ih.mpr h)

/-- **Full Repaired Section 6.4 Theorem (`paper.md:296-308`)**:
for ALL strings `u, v : List (Fin 26)` whose consecutive runs fit in 6 bits (`AllRunsFit6Bit`),
`repairedBufferLt (encodePolyBuffer (factorize u)) (encodePolyBuffer (factorize v)) = true`
if and only if `u < v` lexicographically. -/
theorem repairedBufferLt_iff_lt {u v : List (Fin 26)}
    (hu : AllRunsFit6Bit u) (hv : AllRunsFit6Bit v) :
    repairedBufferLt (encodePolyBuffer (factorize u)) (encodePolyBuffer (factorize v)) = true ↔
      u < v := by
  let P := factorize u
  let Q := factorize v
  let b₁ := encodePolyBuffer P
  let b₂ := encodePolyBuffer Q
  have hPu : polyDecode P = u := polyDecode_factorize u
  have hQv : polyDecode Q = v := polyDecode_factorize v
  have hvalP : ∀ f ∈ P, f.IsValid := factorize_valid u
  have hvalQ : ∀ f ∈ Q, f.IsValid := factorize_valid v
  have hcP : ∀ f ∈ P, f.coeff < 64 := (allRunsFit6Bit_iff u).mp hu
  have hcQ : ∀ f ∈ Q, f.coeff < 64 := (allRunsFit6Bit_iff v).mp hv
  have hinj : ∀ f ∈ P, ∀ g ∈ Q, encodeFactor32 f = encodeFactor32 g → f = g := by
    intro f hf g hg heq
    have hd := congrArg decodeFactor32 heq
    rw [decodeFactor32_encodeFactor32 (hvalP f hf) (hcP f hf),
        decodeFactor32_encodeFactor32 (hvalQ g hg) (hcQ g hg)] at hd
    exact hd
  cases hdiff : firstDiffIdx b₁.words b₂.words with
  | none =>
    rw [repairedBufferLt_none hdiff]
    simp only [b₁, b₂, encodePolyBuffer_size, decide_eq_true_eq]
    have hall := (firstDiffIdx_eq_none_iff _ _).mp hdiff
    have hagree : ∀ j (h1 : j < P.length) (h2 : j < Q.length), P[j] = Q[j] := by
      intro j h1 h2
      have hw := hall j (by simpa [b₁] using h1) (by simpa [b₂] using h2)
      simp only [b₁, b₂, encodePolyBuffer_words, List.getElem_map] at hw
      exact hinj P[j] (List.getElem_mem h1) Q[j] (List.getElem_mem h2) hw
    have hlen_dec_pos : ∀ (L : List (PolyFactor (Fin 26))),
        (∀ f ∈ L, f.IsValid) → L ≠ [] → polyDecode L ≠ [] := by
      intro L hL hne
      cases L with
      | nil => exact absurd rfl hne
      | cons f fs =>
        have hfv := (PolyFactor.isValid_iff f).mp (hL f (List.mem_cons_self ..))
        cases hk : f.key with
        | nil => exact absurd hk hfv.1
        | cons c cs =>
          rcases polyDecode_head_eq (hL f (List.mem_cons_self ..)) hk with ⟨_, heq⟩
          rw [heq]; exact List.cons_ne_nil _ _
    by_cases hlt : P.length < Q.length
    · simp only [hlt, true_iff]
      have htake : Q.take P.length = P := by
        apply List.ext_getElem
        · simp [Nat.le_of_lt hlt]
        · intro j hj1 hj2
          rw [List.getElem_take]
          exact (hagree j hj2 (lt_trans hj2 hlt)).symm
      have hQsplit : Q = P ++ Q.drop P.length := by
        have h := (List.take_append_drop P.length Q).symm
        rwa [htake] at h
      have hdrop_ne : Q.drop P.length ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hdec_ne : polyDecode (Q.drop P.length) ≠ [] :=
        hlen_dec_pos _ (fun f hf ↦ hvalQ f (List.mem_of_mem_drop hf)) hdrop_ne
      rw [← hPu, ← hQv, hQsplit, polyDecode_append]
      conv_lhs => rw [← List.append_nil (polyDecode P)]
      rw [append_left_lt_iff_fin]
      cases hrem : polyDecode (Q.drop P.length) with
      | nil => exact absurd hrem hdec_ne
      | cons _ _ => exact List.Lex.nil
    · simp only [hlt, false_iff]
      have hle : Q.length ≤ P.length := Nat.le_of_not_lt hlt
      have htake : P.take Q.length = Q := by
        apply List.ext_getElem
        · simp [hle]
        · intro j hj1 hj2
          rw [List.getElem_take]
          exact hagree j (lt_of_lt_of_le hj2 hle) hj2
      have hPsplit : P = Q ++ P.drop Q.length := by
        have h := (List.take_append_drop Q.length P).symm
        rwa [htake] at h
      rw [← hPu, ← hQv, hPsplit, polyDecode_append]
      intro hlt_uv
      have hlt_nil : polyDecode (P.drop Q.length) < [] := by
        rw [← append_left_lt_iff_fin (p := polyDecode Q), List.append_nil]
        exact hlt_uv
      cases hdec : polyDecode (P.drop Q.length) with
      | nil => rw [hdec] at hlt_nil; cases hlt_nil
      | cons _ _ => rw [hdec] at hlt_nil; cases hlt_nil
  | some i =>
    rw [repairedBufferLt_some hdiff]
    rcases (firstDiffIdx_eq_some_iff _ _ i).mp hdiff with ⟨hi1, hi2, hne_w, hprev_w⟩
    simp only [b₁, b₂, encodePolyBuffer_words, List.length_map] at hi1 hi2
    have htake : P.take i = Q.take i := by
      apply List.ext_getElem
      · simp [Nat.le_of_lt hi1, Nat.le_of_lt hi2]
      · intro j hj1 hj2
        rw [List.getElem_take, List.getElem_take]
        have hj_lt : j < i := by
          simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi1)] at hj1
          exact hj1
        have hw := hprev_w j hj_lt
        simp only [b₁, b₂, encodePolyBuffer_words, List.getElem_map] at hw
        exact hinj P[j] (List.getElem_mem (lt_trans hj_lt hi1))
          Q[j] (List.getElem_mem (lt_trans hj_lt hi2)) hw
    let u' := polyDecode (P.drop i)
    let v' := polyDecode (Q.drop i)
    have hsplit_u : u = polyDecode (P.take i) ++ u' := by
      rw [← hPu, ← polyDecode_append, List.take_append_drop]
    have hsplit_v : v = polyDecode (P.take i) ++ v' := by
      rw [← hQv, htake, ← polyDecode_append, List.take_append_drop]
    rw [hsplit_u, hsplit_v, append_left_lt_iff_fin]
    have hfu' : factorize u' = P[i] :: P.drop (i + 1) := by
      have hdrop := factorize_drop_eq u i
      rw [← List.drop_eq_getElem_cons hi1]
      exact hdrop.symm
    have hfv' : factorize v' = Q[i] :: Q.drop (i + 1) := by
      have hdrop := factorize_drop_eq v i
      rw [← List.drop_eq_getElem_cons hi2]
      exact hdrop.symm
    have hnu' : u' ≠ [] := by
      intro h; rw [h, factorize_nil] at hfu'; cases hfu'
    have hnv' : v' ≠ [] := by
      intro h; rw [h, factorize_nil] at hfv'; cases hfv'
    have hbk_u' : bucketKey u' = P[i].key := bucketKey_of_factorize_cons hfu'
    have hbk_v' : bucketKey v' = Q[i].key := bucketKey_of_factorize_cons hfv'
    have hlc_u' : leadingCoeff u' = P[i].coeff := leadingCoeff_of_factorize_cons hfu'
    have hlc_v' : leadingCoeff v' = Q[i].coeff := leadingCoeff_of_factorize_cons hfv'
    have hres_u' : residueString u' = polyDecode (P.drop (i + 1)) := by
      rw [residueString_eq_polyDecode_factorResidue, factorResidue_of_factorize_cons hfu']
    have hres_v' : residueString v' = polyDecode (Q.drop (i + 1)) := by
      rw [residueString_eq_polyDecode_factorResidue, factorResidue_of_factorize_cons hfv']
    have hw₁ : b₁.words.getD i 0#32 = encodeFactor32 P[i] := by
      rw [getD_eq_getElem _ _ (by simpa [b₁] using hi1)]
      simp only [b₁, encodePolyBuffer_words, List.getElem_map]
    have hw₂ : b₂.words.getD i 0#32 = encodeFactor32 Q[i] := by
      rw [getD_eq_getElem _ _ (by simpa [b₂] using hi2)]
      simp only [b₂, encodePolyBuffer_words, List.getElem_map]
    have hm₁ : (b₁.words.getD i 0#32) &&& low26Mask = encodeKey32 P[i].key := by
      rw [hw₁, encodeFactor32_and_low26Mask]
    have hm₂ : (b₂.words.getD i 0#32) &&& low26Mask = encodeKey32 Q[i].key := by
      rw [hw₂, encodeFactor32_and_low26Mask]
    have hvalPi : P[i].IsValid := hvalP P[i] (List.getElem_mem hi1)
    have hvalQi : Q[i].IsValid := hvalQ Q[i] (List.getElem_mem hi2)
    have hcPi : P[i].coeff < 64 := hcP P[i] (List.getElem_mem hi1)
    have hcQi : Q[i].coeff < 64 := hcQ Q[i] (List.getElem_mem hi2)
    dsimp only
    rw [hm₁, hm₂]
    by_cases hkey_ne : encodeKey32 P[i].key ≠ encodeKey32 Q[i].key
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hkey_ne)]
      have hpk1 := ((PolyFactor.isValid_iff _).mp hvalPi).2.1
      have hpk2 := ((PolyFactor.isValid_iff _).mp hvalQi).2.1
      rw [repairedMaskLt_iff_lt hpk1 hpk2, ← hbk_u', ← hbk_v']
      constructor
      · exact lt_of_bucketKey_lt hnu'
      · intro hlt_uv'
        by_contra hnot
        have hle := not_lt.mp hnot
        rcases hle.eq_or_lt with heq_bk | hgt_bk
        · rw [hbk_u', hbk_v'] at heq_bk
          exact hkey_ne (congrArg encodeKey32 heq_bk.symm)
        · exact lt_asymm hlt_uv' (lt_of_bucketKey_lt hnv' hgt_bk)
    · push Not at hkey_ne
      simp only [hkey_ne, ne_eq, not_true_eq_false, ↓reduceIte]
      have hpk1 := ((PolyFactor.isValid_iff _).mp hvalPi).2.1
      have hpk2 := ((PolyFactor.isValid_iff _).mp hvalQi).2.1
      have hkeq : P[i].key = Q[i].key := by
        have hd := congrArg decodeKey32 hkey_ne
        rwa [decodeKey32_encodeKey32 hpk1, decodeKey32_encodeKey32 hpk2] at hd
      have hbk_eq : bucketKey u' = bucketKey v' := by rw [hbk_u', hbk_v', hkeq]
      have hdec_c1 : decodeCoeff32 (b₁.words.getD i 0#32) = P[i].coeff := by
        rw [hw₁]
        have h := congrArg PolyFactor.coeff (decodeFactor32_encodeFactor32 hvalPi hcPi)
        rwa [decodeFactor32_eq] at h
      have hdec_c2 : decodeCoeff32 (b₂.words.getD i 0#32) = Q[i].coeff := by
        rw [hw₂]
        have h := congrArg PolyFactor.coeff (decodeFactor32_encodeFactor32 hvalQi hcQi)
        rwa [decodeFactor32_eq] at h
      rw [hdec_c1, hdec_c2]
      have hcoeff_ne : P[i].coeff ≠ Q[i].coeff := by
        intro hc_eq
        have hfeq : P[i] = Q[i] := PolyFactor.ext hkeq hc_eq
        simp only [b₁, b₂, encodePolyBuffer_words, List.getElem_map] at hne_w
        exact hne_w (congrArg encodeFactor32 hfeq)
      have hlen1 : P[i].key.length = 1 := by
        have h1 := ((PolyFactor.isValid_iff _).mp hvalPi).2.2
        have h2 := ((PolyFactor.isValid_iff _).mp hvalQi).2.2
        by_cases hgt1 : 1 < P[i].coeff
        · exact h1.2 hgt1
        · have hgt2 : 1 < Q[i].coeff := by omega
          rw [hkeq]
          exact h2.2 hgt2
      rcases List.length_eq_one_iff.mp hlen1 with ⟨c, hkc⟩
      have hm1_val : encodeKey32 Q[i].key = 1#32 <<< c.val := by
        rw [← hkeq, hkc, encodeKey32_cons, encodeKey32_nil, BitVec.or_zero]
      rw [← bucketEntryLt_iff_lt hnu' hnv' hbk_eq, bucketEntryLt_iff, hlc_u', hlc_v', hbk_u', hkc]
      simp only [hcoeff_ne, ↓reduceIte]
      by_cases hclt : P[i].coeff < Q[i].coeff
      · simp only [hclt, ↓reduceIte, b₁, encodePolyBuffer_size]
        by_cases hi1' : i + 1 < P.length
        · simp only [hi1', ↓reduceIte, decide_eq_true_eq]
          have hwn : (encodePolyBuffer P).words.getD (i + 1) 0#32 = encodeFactor32 P[i + 1] := by
            rw [getD_eq_getElem _ _ (by simpa using hi1')]
            simp
          have hvalNext := hvalP P[i + 1] (List.getElem_mem hi1')
          cases hknext : P[i + 1].key with
          | nil => exact absurd hknext ((PolyFactor.isValid_iff _).mp hvalNext).1
          | cons d ds =>
            have hpwNext : (d :: ds).Pairwise (· < ·) :=
              hknext ▸ ((PolyFactor.isValid_iff _).mp hvalNext).2.1
            have hdrop_eq : P.drop (i + 1) = P[i + 1] :: P.drop (i + 2) :=
              List.drop_eq_getElem_cons hi1'
            rcases polyDecode_head_eq hvalNext hknext with ⟨rest, hdec_rest⟩
            rw [hres_u', hdrop_eq, hdec_rest, hwn, encodeFactor32_and_low26Mask, hknext,
                rightmostSetBit_encodeKey32_cons hpwNext, hm1_val,
                one_shiftLeft_lt_one_shiftLeft_iff]
        · simp only [hi1', ↓reduceIte, true_iff]
          have hnil : P.drop (i + 1) = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hi1')
          rw [hres_u', hnil, polyDecode_nil]
          trivial
      · simp only [hclt, ↓reduceIte, b₂, encodePolyBuffer_size]
        by_cases hi2' : i + 1 < Q.length
        · simp only [hi2', ↓reduceIte, decide_eq_true_eq]
          have hwn : (encodePolyBuffer Q).words.getD (i + 1) 0#32 = encodeFactor32 Q[i + 1] := by
            rw [getD_eq_getElem _ _ (by simpa using hi2')]
            simp
          have hvalNext := hvalQ Q[i + 1] (List.getElem_mem hi2')
          cases hknext : Q[i + 1].key with
          | nil => exact absurd hknext ((PolyFactor.isValid_iff _).mp hvalNext).1
          | cons d ds =>
            have hpwNext : (d :: ds).Pairwise (· < ·) :=
              hknext ▸ ((PolyFactor.isValid_iff _).mp hvalNext).2.1
            have hdrop_eq : Q.drop (i + 1) = Q[i + 1] :: Q.drop (i + 2) :=
              List.drop_eq_getElem_cons hi2'
            rcases polyDecode_head_eq hvalNext hknext with ⟨rest, hdec_rest⟩
            rw [hres_v', hdrop_eq, hdec_rest, hwn, encodeFactor32_and_low26Mask, hknext,
                rightmostSetBit_encodeKey32_cons hpwNext, hm1_val,
                one_shiftLeft_lt_one_shiftLeft_iff]
        · simp only [hi2', ↓reduceIte, Bool.false_eq_true, false_iff]
          have hnil : Q.drop (i + 1) = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hi2')
          rw [hres_v', hnil, polyDecode_nil]
          exact id

end BitwiseComparisonTheorems

end Papers.arxiv_2210_01475
