module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02283.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise

/-!
# Maximal Square Matrices Base Infrastructure (`arXiv:2203.02283`)

This module provides the shared Section 5 infrastructure for decoding, verifying, and
distinguishing the maximal square `(0, 1)`-matrices in Jeremy Tan, *An attack on Zarankiewicz's
problem through SAT solving* (`arXiv:2203.02283`):

1. Verbatim Base64 matrix decoding (`decodeBase64Matrix`, `main.tex:419-420`).
2. Verified fast row-bitmask `(a, b)`-admissibility, row/column sum, total weight, and
   permutation-symmetry checkers.
3. Exact isomorphism (`MatrixIso`) and symmetric-presentation (`HasSymmetricPresentation`)
   predicates together with permutation- and transpose-invariant signature functionals separating
   all multi-matrix buckets and refuting symmetric presentations on all `*`-marked encodings.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2203_02283

/-! ### 1. Verbatim Base64 Binary Matrix Decoder (`main.tex:419-420`) -/

/-- Value (`0..63`) of a single Base64 character. -/
@[expose] def b64CharVal (c : Char) : ℕ :=
  if 'A' ≤ c ∧ c ≤ 'Z' then c.toNat - 'A'.toNat
  else if 'a' ≤ c ∧ c ≤ 'z' then c.toNat - 'a'.toNat + 26
  else if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat + 52
  else if c == '+' then 62
  else if c == '/' then 63
  else 0

/-- Decode a Base64 character list into its raw byte sequence (`0..255`). -/
@[expose] def decodeB64Groups : List Char → List ℕ
  | c₀ :: c₁ :: c₂ :: c₃ :: rest =>
    let v₀ := b64CharVal c₀
    let v₁ := b64CharVal c₁
    let b₀ := ((v₀ <<< 2) ||| (v₁ >>> 4)) &&& 255
    if c₂ == '=' then [b₀]
    else
      let v₂ := b64CharVal c₂
      let b₁ := (((v₁ &&& 15) <<< 4) ||| (v₂ >>> 2)) &&& 255
      if c₃ == '=' then [b₀, b₁]
      else
        let v₃ := b64CharVal c₃
        let b₂ := (((v₂ &&& 3) <<< 6) ||| v₃) &&& 255
        b₀ :: b₁ :: b₂ :: decodeB64Groups rest
  | _ => []

/-- Decode a Base64 string encoding an `m × n` `(0, 1)`-matrix stored row-major with
little-endian bit order within each byte (`main.tex:419-420`). -/
@[expose] def decodeBase64Matrix (m n : ℕ) (s : String) : Matrix (Fin m) (Fin n) Bool :=
  let bytes := decodeB64Groups s.toList
  Matrix.of fun i j ↦
    let idx := i.1 * n + j.1
    (bytes.getD (idx / 8) 0).testBit (idx % 8)

/-! ### 2. Fast Bitmask Row Checkers (`IsAdmissible`, Weight, Row/Col Sums, Symmetry) -/

/-- Number of set bits of `u` below position `k`. -/
@[expose] def bitPopcount (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bitPopcount u k + if u.testBit k then 1 else 0

/-- Sparse bitmask popcount clearing one set bit per step (`O(popcount)`). -/
@[expose] def popcountFast : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, u => if u == 0 then 0 else 1 + popcountFast fuel (u &&& (u - 1))

/-- Bitmask representation of one row of a binary matrix. -/
@[expose] def rowMaskFin {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) : ℕ :=
  (List.finRange n).foldl (fun acc j ↦ if M i j then acc ||| (1 <<< j.1) else acc) 0

/-- Row-bitmask list of an `m × n` binary matrix. -/
@[expose] def matRowMasks {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : List ℕ :=
  (List.finRange m).map (rowMaskFin M)

/-- Column-bitmask list of an `m × n` binary matrix. -/
@[expose] def matColMasks {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : List ℕ :=
  matRowMasks Mᵀ

private lemma testBit_one_shiftLeft_mm (r j : ℕ) :
    (1 <<< r).testBit j = decide (j = r) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : r = j
  · subst h; simp
  · have h' : j ≠ r := Ne.symm h; simp [h, h']

private lemma foldl_rowMask_testBit {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    ∀ (l : List (Fin n)) (acc : ℕ) (k : ℕ),
      (l.foldl (fun a j ↦ if M i j then a ||| (1 <<< j.1) else a) acc).testBit k = true ↔
        acc.testBit k = true ∨ ∃ j ∈ l, M i j = true ∧ j.1 = k := by
  intro l
  induction l with
  | nil => intro acc k; simp
  | cons j₀ ls ih =>
    intro acc k
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    split_ifs with hM
    · rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_mm, decide_eq_true_eq]
      constructor
      · rintro ((hacc | rfl) | ⟨j, hj, hMj, hjk⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨j₀, Or.inl rfl, hM, rfl⟩
        · exact Or.inr ⟨j, Or.inr hj, hMj, hjk⟩
      · rintro (hacc | ⟨j, rfl | hj, hMj, rfl⟩)
        · exact Or.inl (Or.inl hacc)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨j, hj, hMj, rfl⟩
    · constructor
      · rintro (hacc | ⟨j, hj, hMj, hjk⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨j, Or.inr hj, hMj, hjk⟩
      · rintro (hacc | ⟨j, rfl | hj, hMj, rfl⟩)
        · exact Or.inl hacc
        · exact absurd hMj (by simp [hM])
        · exact Or.inr ⟨j, hj, hMj, rfl⟩

private lemma rowMaskFin_testBit {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) :
    (rowMaskFin M i).testBit j.1 = M i j := by
  have h := (foldl_rowMask_testBit M i (List.finRange n) 0 j.1)
  cases hM : M i j
  · refine Bool.eq_false_iff.mpr fun ht ↦ ?_
    rcases h.mp ht with hz | ⟨j', _, hM', hj'⟩
    · simp at hz
    · have : j' = j := Fin.ext hj'
      subst this; simp [hM] at hM'
  · exact h.mpr (Or.inr ⟨j, List.mem_finRange j, hM, rfl⟩)

private lemma rowMaskFin_lt {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    rowMaskFin M i < 2 ^ n := by
  have hgen : ∀ (l : List (Fin n)) (acc : ℕ), acc < 2 ^ n →
      l.foldl (fun a j ↦ if M i j then a ||| (1 <<< j.1) else a) acc < 2 ^ n := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons j₀ ls ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · have hsh : 1 <<< j₀.1 < 2 ^ n := by
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by omega) j₀.2
        exact Nat.or_lt_two_pow hacc hsh
      · exact hacc
  exact hgen (List.finRange n) 0 (Nat.two_pow_pos n)

private lemma rowMaskFin_inj_bit {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m)
    {k : ℕ} (hk : k < n) :
    (rowMaskFin M i).testBit k = M i ⟨k, hk⟩ :=
  rowMaskFin_testBit M i ⟨k, hk⟩

/-- Check that bitmask `w` has at most `k` set bits. -/
@[expose] def atMostBits : ℕ → ℕ → Bool
  | 0, w => w == 0
  | k + 1, w => (w == 0) || atMostBits k (w &&& (w - 1))

private lemma exists_clear_bit_full :
    ∀ w : ℕ, 0 < w → ∃ t₀ : ℕ, w.testBit t₀ = true ∧
      (w &&& (w - 1)).testBit t₀ = false ∧
      ∀ j : ℕ, j ≠ t₀ → (w &&& (w - 1)).testBit j = w.testBit j := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hodd : w % 2 = 1
    · refine ⟨0, ?_, ?_, fun j hj ↦ ?_⟩
      · rw [Nat.testBit_zero]; simp [hodd]
      · rw [Nat.testBit_land, Nat.testBit_zero, Nat.testBit_zero]
        simp [show (w - 1) % 2 = 0 by omega]
      · rcases Nat.exists_eq_succ_of_ne_zero hj with ⟨k, rfl⟩
        have hd : (w - 1) / 2 = w / 2 := by omega
        rw [Nat.testBit_land, ← Nat.testBit_div_two w k, ← Nat.testBit_div_two (w - 1) k, hd,
          Bool.and_self]
    · have hdiv_pos : 0 < w / 2 := by omega
      have hdiv_lt : w / 2 < w := Nat.div_lt_self hw (by omega)
      rcases ih (w / 2) hdiv_lt hdiv_pos with ⟨t₀, ht₀, hclr₀, hclear⟩
      refine ⟨t₀ + 1, ?_, ?_, fun j hj ↦ ?_⟩
      · rw [← Nat.testBit_div_two]; exact ht₀
      · have hd : (w - 1) / 2 = w / 2 - 1 := by omega
        rw [Nat.testBit_land, ← Nat.testBit_div_two w t₀, ← Nat.testBit_div_two (w - 1) t₀, hd,
          ← Nat.testBit_land]
        exact hclr₀
      · rcases eq_or_ne j 0 with rfl | hj0
        · have h0 : w.testBit 0 = false := by
            rw [Nat.testBit_zero]; simp [show w % 2 = 0 by omega]
          rw [Nat.testBit_land, h0, Bool.false_and]
        · rcases Nat.exists_eq_succ_of_ne_zero hj0 with ⟨k, rfl⟩
          have hkne : k ≠ t₀ := fun h ↦ hj (congrArg Nat.succ h)
          have hd : (w - 1) / 2 = w / 2 - 1 := by omega
          rw [Nat.testBit_land, ← Nat.testBit_div_two w k, ← Nat.testBit_div_two (w - 1) k, hd]
          have hc := hclear k hkne
          rw [Nat.testBit_land] at hc
          exact hc

private lemma exists_clear_bit (w : ℕ) (hw : 0 < w) :
    ∃ t₀ : ℕ, w.testBit t₀ = true ∧
      ∀ j : ℕ, j ≠ t₀ → (w &&& (w - 1)).testBit j = w.testBit j :=
  let ⟨t₀, h1, _, h2⟩ := exists_clear_bit_full w hw
  ⟨t₀, h1, h2⟩

private lemma atMostBits_sound :
    ∀ k w : ℕ, ∀ {n : ℕ} (T : Finset (Fin n)),
      atMostBits k w = true → (∀ j ∈ T, w.testBit j.1 = true) → T.card ≤ k := by
  intro k
  induction k with
  | zero =>
    intro w n T hchk hmem
    have hw : w = 0 := beq_iff_eq.mp hchk
    subst hw
    have hT : T = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦ by
      have := hmem j hj; simp at this
    rw [hT]; simp
  | succ k ih =>
    intro w n T hchk hmem
    rcases Bool.or_eq_true _ _ |>.mp hchk with hz | hrec
    · have hw : w = 0 := beq_iff_eq.mp hz
      subst hw
      have hT : T = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦ by
        have := hmem j hj; simp at this
      rw [hT]; simp
    · by_cases hw0 : w = 0
      · subst hw0
        have hT : T = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦ by
          have := hmem j hj; simp at this
        rw [hT]; simp
      · rcases exists_clear_bit w (Nat.pos_of_ne_zero hw0) with ⟨t₀, _, hclear⟩
        by_cases hhit : ∃ j₀ ∈ T, j₀.1 = t₀
        · rcases hhit with ⟨j₀, hj₀T, hj₀val⟩
          have herase : (T.erase j₀).card ≤ k := by
            refine ih (w &&& (w - 1)) (T.erase j₀) hrec fun j hj ↦ ?_
            rcases Finset.mem_erase.mp hj with ⟨hjne, hjT⟩
            have hne : j.1 ≠ t₀ := fun h ↦ hjne (Fin.ext (h.trans hj₀val.symm))
            rw [hclear j.1 hne]
            exact hmem j hjT
          have hcard := Finset.card_erase_add_one hj₀T
          omega
        · push Not at hhit
          have hT : T.card ≤ k := ih (w &&& (w - 1)) T hrec fun j hj ↦ by
            rw [hclear j.1 (hhit j hj)]
            exact hmem j hj
          omega

/-- Recursively check that every `remA` rows from `rows` intersected with `currMask` leave at
most `b - 1` common columns. -/
@[expose] def checkRowsRec : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, b, currMask, _ => atMostBits (b - 1) currMask
  | _ + 1, _, _, [] => true
  | remA + 1, b, currMask, r :: rs =>
    checkRowsRec remA b (currMask &&& r) rs && checkRowsRec (remA + 1) b currMask rs

/-- Fast bitmask checker verifying `(a, b)`-admissibility of a binary matrix. -/
@[expose] def checkMatrixAdmissible {m n : ℕ} (a b : ℕ) (M : Matrix (Fin m) (Fin n) Bool) : Bool :=
  (1 ≤ a) && (1 ≤ b) && checkRowsRec a b ((1 <<< n) - 1) (matRowMasks M)

private lemma testBit_two_pow_sub_one {n k : ℕ} (hk : k < n) :
    ((1 <<< n) - 1).testBit k = true := by
  have h1 : (1 <<< n) - 1 = 2 ^ n - 1 := by rw [Nat.shiftLeft_eq, one_mul]
  rw [h1, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

private lemma checkRowsRec_sound {b : ℕ} (hb : 1 ≤ b) {n : ℕ} :
    ∀ (rows : List ℕ) (remA currMask : ℕ)
      (R : Finset (Fin rows.length)) (C : Finset (Fin n)),
      checkRowsRec remA b currMask rows = true →
      R.card = remA →
      C.card = b →
      (∀ j ∈ C, currMask.testBit j.1 = true) →
      (∀ i ∈ R, ∀ j ∈ C, (rows[i.1]).testBit j.1 = true) →
      False := by
  intro rows
  induction rows with
  | nil =>
    intro remA currMask R C hchk hRc hCc hmask _
    cases remA with
    | zero =>
      dsimp [checkRowsRec] at hchk
      have hle := atMostBits_sound (b - 1) currMask C hchk hmask
      omega
    | succ remA =>
      have : R.card ≤ 0 := by simpa using Finset.card_le_univ R
      omega
  | cons r rs ih =>
    intro remA currMask R C hchk hRc hCc hmask hrows
    cases remA with
    | zero =>
      dsimp [checkRowsRec] at hchk
      have hle := atMostBits_sound (b - 1) currMask C hchk hmask
      omega
    | succ remA =>
      simp only [checkRowsRec, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hwith, hskip⟩
      let zeroIdx : Fin (r :: rs).length := ⟨0, by simp⟩
      by_cases hz : zeroIdx ∈ R
      · let emb : {x : Fin (r :: rs).length // x ∈ R.erase zeroIdx} ↪ Fin rs.length :=
          ⟨fun x ↦ ⟨x.1.1 - 1, by
            have hlt := x.1.2
            have hne : x.1 ≠ zeroIdx := (Finset.mem_erase.mp x.2).1
            have hpos : x.1.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
            simp only [List.length_cons] at hlt
            omega⟩, fun x y hxy ↦ by
            apply Subtype.ext; apply Fin.ext
            have hxne : x.1 ≠ zeroIdx := (Finset.mem_erase.mp x.2).1
            have hyne : y.1 ≠ zeroIdx := (Finset.mem_erase.mp y.2).1
            have h1 := congrArg Fin.val hxy
            dsimp at h1
            have hx0 : 0 < x.1.1 := Nat.pos_of_ne_zero (fun h ↦ hxne (Fin.ext h))
            have hy0 : 0 < y.1.1 := Nat.pos_of_ne_zero (fun h ↦ hyne (Fin.ext h))
            omega⟩
        let R' : Finset (Fin rs.length) := (R.erase zeroIdx).attach.map emb
        have hR'c : R'.card = remA := by
          rw [Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem hz, hRc]
          simp
        refine ih remA (currMask &&& r) R' C hwith hR'c hCc ?_ ?_
        · intro j hj
          rw [Nat.testBit_land, hmask j hj, Bool.true_and]
          exact hrows zeroIdx hz j hj
        · intro i hi j hj
          rcases Finset.mem_map.mp hi with ⟨⟨x, hx⟩, _, rfl⟩
          have hxR : x ∈ R := Finset.mem_of_mem_erase hx
          have hxne : x ≠ zeroIdx := (Finset.mem_erase.mp hx).1
          have hxpos : 0 < x.1 := Nat.pos_of_ne_zero (fun h ↦ hxne (Fin.ext h))
          have hmem := hrows x hxR j hj
          have hget : rs[x.1 - 1]'(by have := x.2; simp at this; omega) = (r :: rs)[x.1] := by
            rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hxpos) with ⟨k, hk⟩
            simp [hk]
          change (rs[x.1 - 1]'(by have := x.2; simp at this; omega)).testBit j.1 = true
          rw [hget]
          exact hmem
      · let emb : {x : Fin (r :: rs).length // x ∈ R} ↪ Fin rs.length :=
          ⟨fun x ↦ ⟨x.1.1 - 1, by
            have hlt := x.1.2
            have hne : x.1 ≠ zeroIdx := fun h ↦ hz (h ▸ x.2)
            have hpos : x.1.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
            simp only [List.length_cons] at hlt
            omega⟩, fun x y hxy ↦ by
            apply Subtype.ext; apply Fin.ext
            have hxne : x.1 ≠ zeroIdx := fun h ↦ hz (h ▸ x.2)
            have hyne : y.1 ≠ zeroIdx := fun h ↦ hz (h ▸ y.2)
            have h1 := congrArg Fin.val hxy
            dsimp at h1
            have hx0 : 0 < x.1.1 := Nat.pos_of_ne_zero (fun h ↦ hxne (Fin.ext h))
            have hy0 : 0 < y.1.1 := Nat.pos_of_ne_zero (fun h ↦ hyne (Fin.ext h))
            omega⟩
        let R' : Finset (Fin rs.length) := R.attach.map emb
        have hR'c : R'.card = remA + 1 := by
          rw [Finset.card_map, Finset.card_attach, hRc]
        refine ih (remA + 1) currMask R' C hskip hR'c hCc hmask ?_
        · intro i hi j hj
          rcases Finset.mem_map.mp hi with ⟨⟨x, hx⟩, _, rfl⟩
          have hxne : x ≠ zeroIdx := fun h ↦ hz (h ▸ hx)
          have hxpos : 0 < x.1 := Nat.pos_of_ne_zero (fun h ↦ hxne (Fin.ext h))
          have hmem := hrows x hx j hj
          have hget : rs[x.1 - 1]'(by have := x.2; simp at this; omega) = (r :: rs)[x.1] := by
            rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hxpos) with ⟨k, hk⟩
            simp [hk]
          change (rs[x.1 - 1]'(by have := x.2; simp at this; omega)).testBit j.1 = true
          rw [hget]
          exact hmem

/-- Soundness of `checkMatrixAdmissible`: if it returns `true`, `M` is `(a, b)`-admissible. -/
theorem isAdmissible_of_check {m n a b : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    (hchk : checkMatrixAdmissible a b M = true) : IsAdmissible a b M := by
  simp only [checkMatrixAdmissible, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨_, hb⟩, hrows⟩
  rw [isAdmissible_def, hasAllOneMinor_iff]
  rintro ⟨R, C, hRc, hCc, hM⟩
  have hlen : (matRowMasks M).length = m := by simp [matRowMasks]
  let castEmb : Fin m ↪ Fin (matRowMasks M).length := ⟨Fin.cast hlen.symm, Fin.cast_injective _⟩
  let R' : Finset (Fin (matRowMasks M).length) := R.map castEmb
  refine checkRowsRec_sound hb (matRowMasks M) a ((1 <<< n) - 1) R' C hrows
    (by simp [R', hRc]) hCc (fun j _ ↦ testBit_two_pow_sub_one j.2) fun i hi j hj ↦ ?_
  rcases Finset.mem_map.mp hi with ⟨i₀, hi₀R, rfl⟩
  have hget : (matRowMasks M)[(castEmb i₀).1] = rowMaskFin M i₀ := by
    simp only [matRowMasks, List.getElem_map, List.getElem_finRange]
    congr 1
  rw [hget, rowMaskFin_testBit]
  exact hM i₀ hi₀R j hj

/-- Insert `x` into a descending list of natural numbers. -/
@[expose] def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≥ y then x :: y :: ys else y :: insertDesc x ys

/-- Structural descending insertion sort on natural-number lists (kernel-reducible). -/
@[expose] def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

private lemma insertDesc_perm (x : ℕ) (l : List ℕ) : (insertDesc x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    dsimp [insertDesc]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private lemma sortDesc_perm (l : List ℕ) : (sortDesc l).Perm l := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih => exact (insertDesc_perm x (sortDesc xs)).trans (List.Perm.cons x ih)

private lemma bitPopcount_eq_sum (u : ℕ) :
    ∀ k, bitPopcount u k = ∑ i ∈ Finset.range k, if u.testBit i then 1 else 0
  | 0 => by simp [bitPopcount]
  | k + 1 => by rw [bitPopcount, bitPopcount_eq_sum u k, Finset.sum_range_succ]

private lemma bitPopcount_le (u : ℕ) : ∀ k, bitPopcount u k ≤ k
  | 0 => by simp [bitPopcount]
  | k + 1 => by
    rw [bitPopcount]
    have := bitPopcount_le u k
    split_ifs <;> omega

private lemma testBit_lt_of_lt_two_pow {u n t : ℕ} (hu : u < 2 ^ n) (ht : u.testBit t = true) :
    t < n := by
  by_contra hnt
  have hpow : 2 ^ n ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hnt)
  have hult : u < 2 ^ t := Nat.lt_of_lt_of_le hu hpow
  have hfalse : u.testBit t = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hult]
    decide
  rw [ht] at hfalse
  contradiction

private lemma land_lt_two_pow : ∀ (n a b : ℕ), a < 2 ^ n → a &&& b < 2 ^ n
  | 0, a, b, ha => by
    have : a = 0 := by omega
    subst this; simp
  | n + 1, a, b, ha => by
    have ha2 : a / 2 < 2 ^ n := by omega
    have ih := land_lt_two_pow n (a / 2) (b / 2) ha2
    have hdiv : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp [Nat.testBit_div_two]
    omega

private lemma bitPopcount_land_pred {u n : ℕ} (hu : 0 < u) (hult : u < 2 ^ n) :
    bitPopcount u n = 1 + bitPopcount (u &&& (u - 1)) n := by
  rcases exists_clear_bit_full u hu with ⟨t₀, ht₀, hclr₀, hother⟩
  have ht₀_lt : t₀ < n := testBit_lt_of_lt_two_pow hult ht₀
  rw [bitPopcount_eq_sum, bitPopcount_eq_sum,
    ← Finset.add_sum_erase (Finset.range n) (fun i ↦ if u.testBit i then 1 else 0)
      (Finset.mem_range.mpr ht₀_lt),
    ← Finset.add_sum_erase (Finset.range n) (fun i ↦ if (u &&& (u - 1)).testBit i then 1 else 0)
      (Finset.mem_range.mpr ht₀_lt)]
  have hrest : ∑ i ∈ (Finset.range n).erase t₀, (if (u &&& (u - 1)).testBit i then 1 else 0) =
      ∑ i ∈ (Finset.range n).erase t₀, (if u.testBit i then 1 else 0) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [hother i (Finset.mem_erase.mp hi).1]
  rw [hrest]
  simp only [ht₀, hclr₀, ↓reduceIte, Bool.false_eq_true, zero_add]

private lemma popcountFast_eq_bitPopcount :
    ∀ (fuel n u : ℕ), u < 2 ^ n → bitPopcount u n ≤ fuel → popcountFast fuel u = bitPopcount u n
  | 0, n, u, hult, hle => by
    by_cases hu0 : u = 0
    · subst hu0
      have hb0 : bitPopcount 0 n = 0 := by
        rw [bitPopcount_eq_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by simp
      simp [popcountFast, hb0]
    · have h1 := bitPopcount_land_pred (Nat.pos_of_ne_zero hu0) hult
      omega
  | fuel + 1, n, u, hult, hle => by
    dsimp [popcountFast]
    by_cases hu0 : u = 0
    · subst hu0
      have hb0 : bitPopcount 0 n = 0 := by
        rw [bitPopcount_eq_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by simp
      simp [hb0]
    · have hupos : 0 < u := Nat.pos_of_ne_zero hu0
      have hpred := bitPopcount_land_pred hupos hult
      have hlt_land : u &&& (u - 1) < 2 ^ n := land_lt_two_pow n u (u - 1) hult
      have ih := popcountFast_eq_bitPopcount fuel n (u &&& (u - 1)) hlt_land (by omega)
      simp [hu0, ih, hpred]

/-- Check whether `M` has total weight `w`, sorted row sums `rs`, and sorted col sums `cs`. -/
@[expose] def checkWeightAndSums {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (w : ℕ)
    (rs : List ℕ) (cs : List ℕ) : Bool :=
  let rm := matRowMasks M
  let cm := matColMasks M
  let rSums := sortDesc (rm.map (popcountFast n))
  let cSums := sortDesc (cm.map (popcountFast m))
  (rSums.sum == w) && (rSums == rs) && (cSums == cs)

private lemma bitPopcount_rowMaskFin {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    bitPopcount (rowMaskFin M i) n = rowSum M i := by
  rw [bitPopcount_eq_sum, rowSum_eq_sum,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ if (rowMaskFin M i).testBit k then 1 else 0) n]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [rowMaskFin_inj_bit M i j.2]

private lemma popcountFast_rowMaskFin {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    popcountFast n (rowMaskFin M i) = rowSum M i := by
  rw [popcountFast_eq_bitPopcount n n (rowMaskFin M i) (rowMaskFin_lt M i)
    (bitPopcount_le _ _)]
  exact bitPopcount_rowMaskFin M i

private lemma rowSums_map_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    (matRowMasks M).map (popcountFast n) = (List.finRange m).map (rowSum M) := by
  simp only [matRowMasks, List.map_map]
  refine List.map_congr_left fun i _ ↦ popcountFast_rowMaskFin M i

private lemma colSums_map_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    (matColMasks M).map (popcountFast m) = (List.finRange n).map (colSum M) := by
  simp only [matColMasks, rowSums_map_eq]
  refine List.map_congr_left fun j _ ↦ rowSum_transpose M j

private lemma sum_map_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [Finset.sum_eq_multiset_sum, Fin.univ_def, Multiset.map_coe, Multiset.sum_coe]

private lemma list_sum_sortDesc (l : List ℕ) : (sortDesc l).sum = l.sum :=
  (sortDesc_perm l).sum_eq

/-- Soundness of `checkWeightAndSums`: `onesCount M = w`, sorted row sums = `rs`, and sorted
column sums = `cs` (in the sense of `Multiset` equality with `List.ofFn`). -/
theorem weight_and_sums_of_check {m n : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {w : ℕ} {rs cs : List ℕ}
    (hchk : checkWeightAndSums M w rs cs = true) :
    onesCount M = w ∧
      Multiset.ofList (List.ofFn (rowSum M)) = Multiset.ofList rs ∧
      Multiset.ofList (List.ofFn (colSum M)) = Multiset.ofList cs := by
  simp only [checkWeightAndSums, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hsum, hrs⟩, hcs⟩
  have hrp := sortDesc_perm ((matRowMasks M).map (popcountFast n))
  have hcp := sortDesc_perm ((matColMasks M).map (popcountFast m))
  rw [hrs] at hrp
  rw [hcs] at hcp
  rw [rowSums_map_eq] at hrp
  rw [colSums_map_eq] at hcp
  refine ⟨?_, ?_, ?_⟩
  · rw [onesCount_def, ← sum_map_finRange (rowSum M), ← rowSums_map_eq,
      ← list_sum_sortDesc, hsum]
  · rw [List.ofFn_eq_map]
    exact Multiset.coe_eq_coe.mpr hrp.symm
  · rw [List.ofFn_eq_map]
    exact Multiset.coe_eq_coe.mpr hcp.symm

/-! ### 3. Matrix Isomorphism, Symmetry Presentations, and Signatures -/

/-- Matrix isomorphism up to row/column permutations and matrix transpose (`main.tex:417`). -/
def MatrixIso {m : ℕ} (A B : Matrix (Fin m) (Fin m) Bool) : Prop :=
  (∃ σ τ : Equiv.Perm (Fin m), A.submatrix σ τ = B) ∨
    (∃ σ τ : Equiv.Perm (Fin m), A.submatrix σ τ = Bᵀ)

lemma matrixIso_iff {m : ℕ} (A B : Matrix (Fin m) (Fin m) Bool) :
    MatrixIso A B ↔
      (∃ σ τ : Equiv.Perm (Fin m), A.submatrix σ τ = B) ∨
        (∃ σ τ : Equiv.Perm (Fin m), A.submatrix σ τ = Bᵀ) := by
  unfold MatrixIso; rfl

/-- A square matrix admits a symmetric presentation up to row and column permutations
(`main.tex:421`). -/
def HasSymmetricPresentation {m : ℕ} (M : Matrix (Fin m) (Fin m) Bool) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin m), M.submatrix σ τ = (M.submatrix σ τ)ᵀ

lemma hasSymmetricPresentation_iff {m : ℕ} (M : Matrix (Fin m) (Fin m) Bool) :
    HasSymmetricPresentation M ↔
      ∃ σ τ : Equiv.Perm (Fin m), M.submatrix σ τ = (M.submatrix σ τ)ᵀ := by
  unfold HasSymmetricPresentation; rfl

/-- Any literally symmetric matrix (`Mᵀ = M`) has a symmetric presentation. -/
theorem hasSymmetricPresentation_of_transpose_eq {m : ℕ} {M : Matrix (Fin m) (Fin m) Bool}
    (h : Mᵀ = M) : HasSymmetricPresentation M :=
  ⟨Equiv.refl _, Equiv.refl _, by ext i j; exact congrArg (fun X ↦ X i j) h.symm⟩

/-- Check that `p` encodes a permutation of `0..m-1` making `i, j ↦ M[p[i]][j]` symmetric. -/
@[expose] def checkRowPermSym {m : ℕ} (M : Matrix (Fin m) (Fin m) Bool) (p : List ℕ) : Bool :=
  (p.length == m) &&
  ((List.finRange m).all fun k ↦ p.count k.1 == 1) &&
  ((List.finRange m).all fun i ↦ (List.finRange m).all fun j ↦
    if h : p.getD i.1 0 < m ∧ p.getD j.1 0 < m then
      M ⟨p.getD i.1 0, h.1⟩ j == M ⟨p.getD j.1 0, h.2⟩ i
    else false)

/-- Soundness of `checkRowPermSym`: a valid row permutation witness yields a symmetric
presentation `M.submatrix σ (Equiv.refl _)`. -/
theorem hasSymmetricPresentation_of_checkRowPermSym {m : ℕ} {M : Matrix (Fin m) (Fin m) Bool}
    {p : List ℕ} (hchk : checkRowPermSym M p = true) : HasSymmetricPresentation M := by
  simp only [checkRowPermSym, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨hlen, hcnt⟩, hsym⟩
  have hlt : ∀ i : Fin m, p.getD i.1 0 < m := fun i ↦ by
    have hs := hsym i (List.mem_finRange i) i (List.mem_finRange i)
    by_contra hnot
    simp only [hnot, and_self, ↓reduceDIte, Bool.false_eq_true] at hs
  let f : Fin m → Fin m := fun i ↦ ⟨p.getD i.1 0, hlt i⟩
  have hmem_p : ∀ k : Fin m, k.1 ∈ p := fun k ↦ by
    have hk := hcnt k (List.mem_finRange k)
    exact List.count_pos_iff.mp (by omega)
  have hsurj : Function.Surjective f := fun k ↦ by
    rcases List.getElem_of_mem (hmem_p k) with ⟨idx, hidx, hval⟩
    have hidxm : idx < m := by omega
    refine ⟨⟨idx, hidxm⟩, Fin.ext ?_⟩
    simpa [f, List.getD_eq_getElem?_getD, hidx] using hval
  have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f hbij
  refine ⟨σ, Equiv.refl _, ?_⟩
  ext i j
  have hs := hsym i (List.mem_finRange i) j (List.mem_finRange j)
  have hlt_i : p.getD i.1 0 < m := hlt i
  have hlt_j : p.getD j.1 0 < m := hlt j
  simp only [hlt_i, hlt_j, and_self, ↓reduceDIte, beq_iff_eq] at hs
  simpa [Matrix.submatrix_apply, Matrix.transpose_apply, σ, Equiv.ofBijective_apply, f] using hs

/-- Number of common `true` entries in rows `i` and `j` of `M`. -/
private def rowDot {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i j : Fin m) : ℕ :=
  ∑ k : Fin n, if M i k && M j k then 1 else 0

private lemma rowDot_submatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (i j : Fin m) :
    rowDot (M.submatrix σ τ) i j = rowDot M (σ i) (σ j) := by
  simp only [rowDot, Matrix.submatrix_apply]
  exact Equiv.sum_comp τ fun k ↦ if M (σ i) k && M (σ j) k then 1 else 0

private lemma rowSum_submatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (i : Fin m) :
    rowSum (M.submatrix σ τ) i = rowSum M (σ i) := by
  simp only [rowSum_eq_sum, Matrix.submatrix_apply]
  exact Equiv.sum_comp τ fun k ↦ if M (σ i) k then 1 else 0

/-- Four-tuple of permutation-invariant row-degree and pairwise-dot moments. -/
private def sideMom {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : ℕ × ℕ × ℕ × ℕ :=
  ( ∑ i : Fin m, rowSum M i ^ 2,
    ∑ i : Fin m, rowSum M i ^ 3,
    ∑ i : Fin m, (rowSum M i + 1) ^ 2 *
      ∑ j : Fin m, (rowSum M j + 1) * (rowDot M i j + 1) ^ 2,
    ∑ i : Fin m, (∑ j : Fin m, (rowSum M j + 1) * (rowDot M i j + 1) ^ 2) ^ 2 )

private lemma sideMom_submatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    sideMom (M.submatrix σ τ) = sideMom M := by
  dsimp [sideMom]
  have hr : ∀ i, rowSum (M.submatrix σ τ) i = rowSum M (σ i) := rowSum_submatrix M σ τ
  have hd : ∀ i j, rowDot (M.submatrix σ τ) i j = rowDot M (σ i) (σ j) := rowDot_submatrix M σ τ
  simp only [hr, hd]
  have h1 : ∑ i : Fin m, rowSum M (σ i) ^ 2 = ∑ i : Fin m, rowSum M i ^ 2 :=
    Equiv.sum_comp σ fun i ↦ rowSum M i ^ 2
  have h2 : ∑ i : Fin m, rowSum M (σ i) ^ 3 = ∑ i : Fin m, rowSum M i ^ 3 :=
    Equiv.sum_comp σ fun i ↦ rowSum M i ^ 3
  have hinner : ∀ i : Fin m,
      ∑ j : Fin m, (rowSum M (σ j) + 1) * (rowDot M (σ i) (σ j) + 1) ^ 2 =
        ∑ j : Fin m, (rowSum M j + 1) * (rowDot M (σ i) j + 1) ^ 2 := fun i ↦
    Equiv.sum_comp σ fun j ↦ (rowSum M j + 1) * (rowDot M (σ i) j + 1) ^ 2
  have h3 : (∑ i : Fin m, (rowSum M (σ i) + 1) ^ 2 *
        ∑ j : Fin m, (rowSum M (σ j) + 1) * (rowDot M (σ i) (σ j) + 1) ^ 2) =
      ∑ i : Fin m, (rowSum M i + 1) ^ 2 *
        ∑ j : Fin m, (rowSum M j + 1) * (rowDot M i j + 1) ^ 2 := by
    simp_rw [hinner]
    exact Equiv.sum_comp σ fun i ↦ (rowSum M i + 1) ^ 2 *
      ∑ j : Fin m, (rowSum M j + 1) * (rowDot M i j + 1) ^ 2
  have h4 : (∑ i : Fin m,
        (∑ j : Fin m, (rowSum M (σ j) + 1) * (rowDot M (σ i) (σ j) + 1) ^ 2) ^ 2) =
      ∑ i : Fin m,
        (∑ j : Fin m, (rowSum M j + 1) * (rowDot M i j + 1) ^ 2) ^ 2 := by
    simp_rw [hinner]
    exact Equiv.sum_comp σ fun i ↦
      (∑ j : Fin m, (rowSum M j + 1) * (rowDot M i j + 1) ^ 2) ^ 2
  rw [h1, h2, h3, h4]

/-- Sum of squared per-row triple counts (invariant under all row and column permutations). -/
private def triRowSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  ∑ i : Fin m, (∑ j : Fin m, ∑ k : Fin m, rowDot M i j * rowDot M i k * rowDot M j k) ^ 2

private lemma triRowSq_submatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    triRowSq (M.submatrix σ τ) = triRowSq M := by
  dsimp [triRowSq]
  simp_rw [rowDot_submatrix]
  have h1 : ∀ i j : Fin m,
      (∑ k : Fin m, rowDot M (σ i) (σ j) * rowDot M (σ i) (σ k) * rowDot M (σ j) (σ k)) =
        ∑ k : Fin m, rowDot M (σ i) (σ j) * rowDot M (σ i) k * rowDot M (σ j) k :=
    fun i j ↦ Equiv.sum_comp σ fun k ↦ rowDot M (σ i) (σ j) * rowDot M (σ i) k * rowDot M (σ j) k
  simp_rw [h1]
  have h2 : ∀ i : Fin m,
      (∑ j : Fin m, ∑ k : Fin m, rowDot M (σ i) (σ j) * rowDot M (σ i) k *
          rowDot M (σ j) k) =
        ∑ j : Fin m, ∑ k : Fin m, rowDot M (σ i) j * rowDot M (σ i) k * rowDot M j k :=
    fun i ↦ Equiv.sum_comp σ fun j ↦
      ∑ k : Fin m, rowDot M (σ i) j * rowDot M (σ i) k * rowDot M j k
  simp_rw [h2]
  exact Equiv.sum_comp σ fun i ↦
    (∑ j : Fin m, ∑ k : Fin m, rowDot M i j * rowDot M i k * rowDot M j k) ^ 2

/-- Fast bitmask evaluation of `sideMom` on a row-mask list of width `n`. -/
@[expose] def fastSideMom (rows : List ℕ) (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let degs := rows.map (popcountFast n)
  let dots := rows.map fun rᵢ ↦ rows.map fun rⱼ ↦ popcountFast n (rᵢ &&& rⱼ)
  let m1 := (degs.map fun d ↦ d ^ 2).sum
  let m2 := (degs.map fun d ↦ d ^ 3).sum
  let rowScores := dots.map fun ds ↦
    ((List.zip degs ds).map fun (dⱼ, c) ↦ (dⱼ + 1) * (c + 1) ^ 2).sum
  let m3 := ((List.zip degs rowScores).map fun (dᵢ, s) ↦ (dᵢ + 1) ^ 2 * s).sum
  let m4 := (rowScores.map fun s ↦ s ^ 2).sum
  (m1, m2, m3, m4)

/-- Fast bitmask evaluation of `triRowSq` on a row-mask list of width `n`. -/
@[expose] def fastTriRowSq (rows : List ℕ) (n : ℕ) : ℕ :=
  let dots := rows.map fun rᵢ ↦ rows.map fun rⱼ ↦ popcountFast n (rᵢ &&& rⱼ)
  (dots.map fun di ↦
    (((List.zip di dots).map fun (dij, dj) ↦
      ((List.zip di dj).map fun (dik, djk) ↦ dij * dik * djk).sum).sum) ^ 2).sum

private lemma bitPopcount_land_rowMaskFin {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i j : Fin m) :
    bitPopcount (rowMaskFin M i &&& rowMaskFin M j) n = rowDot M i j := by
  rw [bitPopcount_eq_sum, rowDot,
    ← Fin.sum_univ_eq_sum_range
      (fun k ↦ if (rowMaskFin M i &&& rowMaskFin M j).testBit k then 1 else 0) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Nat.testBit_land, rowMaskFin_inj_bit M i k.2, rowMaskFin_inj_bit M j k.2]

private lemma popcountFast_land_rowMaskFin {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i j : Fin m) :
    popcountFast n (rowMaskFin M i &&& rowMaskFin M j) = rowDot M i j := by
  rw [popcountFast_eq_bitPopcount n n (rowMaskFin M i &&& rowMaskFin M j)
    (land_lt_two_pow n _ _ (rowMaskFin_lt M i)) (bitPopcount_le _ _)]
  exact bitPopcount_land_rowMaskFin M i j

private lemma sum_zipWith_finRange {α : Type*} {m : ℕ} (f : Fin m → ℕ) (g : Fin m → α)
    (h : ℕ → α → ℕ) :
    ((List.zip ((List.finRange m).map f) ((List.finRange m).map g)).map fun (x, y) ↦ h x y).sum =
      ∑ i : Fin m, h (f i) (g i) := by
  rw [← sum_map_finRange (fun i ↦ h (f i) (g i))]
  congr 1
  induction List.finRange m with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma fastSideMom_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    fastSideMom (matRowMasks M) n = sideMom M := by
  dsimp [fastSideMom, sideMom]
  have hdegs : (matRowMasks M).map (popcountFast n) = (List.finRange m).map (rowSum M) :=
    rowSums_map_eq M
  have hdots : ((matRowMasks M).map fun rᵢ ↦ (matRowMasks M).map fun rⱼ ↦
        popcountFast n (rᵢ &&& rⱼ)) =
      (List.finRange m).map fun i ↦ (List.finRange m).map fun j ↦ rowDot M i j := by
    simp only [matRowMasks, List.map_map]
    refine List.map_congr_left fun i _ ↦ List.map_congr_left fun j _ ↦ ?_
    exact popcountFast_land_rowMaskFin M i j
  rw [hdegs, hdots]
  have hm1 : (((List.finRange m).map (rowSum M)).map fun d ↦ d ^ 2).sum =
      ∑ i : Fin m, rowSum M i ^ 2 := by
    rw [List.map_map, sum_map_finRange]; rfl
  have hm2 : (((List.finRange m).map (rowSum M)).map fun d ↦ d ^ 3).sum =
      ∑ i : Fin m, rowSum M i ^ 3 := by
    rw [List.map_map, sum_map_finRange]; rfl
  have hscores :
      (((List.finRange m).map fun i ↦ (List.finRange m).map fun j ↦ rowDot M i j).map fun ds ↦
        ((List.zip ((List.finRange m).map (rowSum M)) ds).map
          fun (dⱼ, c) ↦ (dⱼ + 1) * (c + 1) ^ 2).sum) =
      (List.finRange m).map fun i ↦
        ∑ j : Fin m, (rowSum M j + 1) * (rowDot M i j + 1) ^ 2 := by
    rw [List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    exact sum_zipWith_finRange (rowSum M) (rowDot M i) (fun d c ↦ (d + 1) * (c + 1) ^ 2)
  rw [hm1, hm2, hscores]
  have hm3 : ((List.zip ((List.finRange m).map (rowSum M)) ((List.finRange m).map fun i ↦
        ∑ j : Fin m, (rowSum M j + 1) * (rowDot M i j + 1) ^ 2)).map
        fun (dᵢ, s) ↦ (dᵢ + 1) ^ 2 * s).sum =
      ∑ i : Fin m, (rowSum M i + 1) ^ 2 *
        ∑ j : Fin m, (rowSum M j + 1) * (rowDot M i j + 1) ^ 2 :=
    sum_zipWith_finRange (rowSum M)
      (fun i ↦ ∑ j : Fin m, (rowSum M j + 1) * (rowDot M i j + 1) ^ 2)
      (fun d s ↦ (d + 1) ^ 2 * s)
  have hm4 : (((List.finRange m).map fun i ↦
        ∑ j : Fin m, (rowSum M j + 1) * (rowDot M i j + 1) ^ 2).map fun s ↦ s ^ 2).sum =
      ∑ i : Fin m, (∑ j : Fin m, (rowSum M j + 1) * (rowDot M i j + 1) ^ 2) ^ 2 := by
    rw [List.map_map, sum_map_finRange]; rfl
  rw [hm3, hm4]

private lemma fastTriRowSq_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    fastTriRowSq (matRowMasks M) n = triRowSq M := by
  dsimp [fastTriRowSq, triRowSq]
  have hdots : ((matRowMasks M).map fun rᵢ ↦ (matRowMasks M).map fun rⱼ ↦
        popcountFast n (rᵢ &&& rⱼ)) =
      (List.finRange m).map fun i ↦ (List.finRange m).map fun j ↦ rowDot M i j := by
    simp only [matRowMasks, List.map_map]
    refine List.map_congr_left fun i _ ↦ List.map_congr_left fun j _ ↦ ?_
    exact popcountFast_land_rowMaskFin M i j
  rw [hdots, List.map_map, ← sum_map_finRange]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  dsimp [Function.comp]
  congr 1
  refine sum_zipWith_finRange (rowDot M i) (fun j ↦ (List.finRange m).map (rowDot M j))
    (fun dij dj ↦ ((List.zip ((List.finRange m).map (rowDot M i)) dj).map
      fun (dik, djk) ↦ dij * dik * djk).sum) |>.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact sum_zipWith_finRange (rowDot M i) (rowDot M j) (fun dik djk ↦ rowDot M i j * dik * djk)

/-- Fast non-symmetric check via `sideMom M ≠ sideMom Mᵀ`. -/
@[expose] def checkNotSym {m : ℕ} (M : Matrix (Fin m) (Fin m) Bool) : Bool :=
  fastSideMom (matRowMasks M) m != fastSideMom (matColMasks M) m

/-- Soundness of `checkNotSym`: if `sideMom M ≠ sideMom Mᵀ`, `M` has no symmetric
presentation. -/
theorem not_hasSymmetricPresentation_of_check {m : ℕ} {M : Matrix (Fin m) (Fin m) Bool}
    (hchk : checkNotSym M = true) : ¬ HasSymmetricPresentation M := by
  intro ⟨σ, τ, hsym⟩
  simp only [checkNotSym, bne_iff_ne, ne_eq, fastSideMom_eq, matColMasks] at hchk
  apply hchk
  have h1 : sideMom (M.submatrix σ τ) = sideMom ((M.submatrix σ τ)ᵀ) := congrArg sideMom hsym
  have h2 : (M.submatrix σ τ)ᵀ = Mᵀ.submatrix τ σ := by ext i j; rfl
  rw [sideMom_submatrix, h2, sideMom_submatrix] at h1
  exact h1

/-- Fast pairwise non-isomorphism check separating all matrices by `(sideMom, triRowSq)`. -/
@[expose] def checkNotMatrixIso {m : ℕ} (A B : Matrix (Fin m) (Fin m) Bool) (useTri : Bool) :
    Bool :=
  let sa := (fastSideMom (matRowMasks A) m, if useTri then fastTriRowSq (matRowMasks A) m else 0)
  let sat := (fastSideMom (matColMasks A) m, if useTri then fastTriRowSq (matColMasks A) m else 0)
  let sb := (fastSideMom (matRowMasks B) m, if useTri then fastTriRowSq (matRowMasks B) m else 0)
  let sbt := (fastSideMom (matColMasks B) m, if useTri then fastTriRowSq (matColMasks B) m else 0)
  !((sa == sb && sat == sbt) || (sa == sbt && sat == sb))

/-- Soundness of `checkNotMatrixIso`: if it returns `true`, `A` and `B` are not isomorphic
(including transpose). -/
theorem not_matrixIso_of_check {m : ℕ} {A B : Matrix (Fin m) (Fin m) Bool} {useTri : Bool}
    (hchk : checkNotMatrixIso A B useTri = true) : ¬ MatrixIso A B := by
  intro hiso
  dsimp [checkNotMatrixIso] at hchk
  simp only [fastSideMom_eq, fastTriRowSq_eq, matColMasks] at hchk
  have hs : (sideMom A = sideMom B ∧ sideMom Aᵀ = sideMom Bᵀ ∧
        triRowSq A = triRowSq B ∧ triRowSq Aᵀ = triRowSq Bᵀ) ∨
      (sideMom A = sideMom Bᵀ ∧ sideMom Aᵀ = sideMom B ∧
        triRowSq A = triRowSq Bᵀ ∧ triRowSq Aᵀ = triRowSq B) := by
    rcases hiso with ⟨σ, τ, rfl⟩ | ⟨σ, τ, hT⟩
    · left
      have h2 : (A.submatrix σ τ)ᵀ = Aᵀ.submatrix τ σ := by ext i j; rfl
      rw [sideMom_submatrix, triRowSq_submatrix, h2, sideMom_submatrix, triRowSq_submatrix]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · right
      have hsub : A.submatrix σ τ = Bᵀ := hT
      have hsubT : (A.submatrix σ τ)ᵀ = B := by rw [hsub, Matrix.transpose_transpose]
      have h1 : sideMom A = sideMom Bᵀ := by rw [← sideMom_submatrix A σ τ, hsub]
      have ht1 : triRowSq A = triRowSq Bᵀ := by rw [← triRowSq_submatrix A σ τ, hsub]
      have hx : (A.submatrix σ τ)ᵀ = Aᵀ.submatrix τ σ := by ext i j; rfl
      have h2 : sideMom Aᵀ = sideMom B := by
        rw [← sideMom_submatrix Aᵀ τ σ, ← hx, hsubT]
      have ht2 : triRowSq Aᵀ = triRowSq B := by
        rw [← triRowSq_submatrix Aᵀ τ σ, ← hx, hsubT]
      exact ⟨h1, h2, ht1, ht2⟩
  rcases hs with ⟨h1, h2, ht1, ht2⟩ | ⟨h1, h2, ht1, ht2⟩
  · cases useTri <;> simp [h1, h2, ht1, ht2] at hchk
  · cases useTri <;> simp [h1, h2, ht1, ht2] at hchk

/-- Cached signature `(rowSig, colSig)` of a square matrix. -/
@[expose] def matIsoSig {m : ℕ} (useTri : Bool) (M : Matrix (Fin m) (Fin m) Bool) :
    ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  ((fastSideMom (matRowMasks M) m, if useTri then fastTriRowSq (matRowMasks M) m else 0),
   (fastSideMom (matColMasks M) m, if useTri then fastTriRowSq (matColMasks M) m else 0))

/-- Compare two cached matrix signatures; returns `true` only if non-isomorphic. -/
@[expose] def sigPairDistinct
    (x y : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ((ℕ × ℕ × ℕ × ℕ) × ℕ)) : Bool :=
  !((x.1 == y.1 && x.2 == y.2) || (x.1 == y.2 && x.2 == y.1))

/-- Pairwise check on cached signatures. -/
@[expose] def checkSigListNotIso :
    List (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ((ℕ × ℕ × ℕ × ℕ) × ℕ)) → Bool
  | [] => true
  | x :: xs => (xs.all (sigPairDistinct x)) && checkSigListNotIso xs

/-- Cached pairwise non-isomorphism checker for a list of square matrices. -/
@[expose] def checkListNotMatrixIso {m : ℕ} (useTri : Bool)
    (ms : List (Matrix (Fin m) (Fin m) Bool)) : Bool :=
  checkSigListNotIso (ms.map (matIsoSig useTri))

private lemma checkNotMatrixIso_eq_sigPairDistinct {m : ℕ} (useTri : Bool)
    (A B : Matrix (Fin m) (Fin m) Bool) :
    checkNotMatrixIso A B useTri =
      sigPairDistinct (matIsoSig useTri A) (matIsoSig useTri B) := rfl

/-- Soundness of `checkListNotMatrixIso`: a `true` result implies all matrices in `ms` are
pairwise non-isomorphic (`List.Pairwise (fun A B ↦ ¬ MatrixIso A B) ms`). -/
theorem pairwise_not_matrixIso_of_check {m : ℕ} {useTri : Bool}
    {ms : List (Matrix (Fin m) (Fin m) Bool)}
    (hchk : checkListNotMatrixIso useTri ms = true) :
    ms.Pairwise (fun A B ↦ ¬ MatrixIso A B) := by
  dsimp [checkListNotMatrixIso] at hchk
  induction ms with
  | nil => simp
  | cons A ms ih =>
    simp only [List.map_cons, checkSigListNotIso, Bool.and_eq_true, List.all_eq_true,
      List.mem_map] at hchk
    rcases hchk with ⟨hall, hrest⟩
    refine List.pairwise_cons.mpr ⟨fun B hB ↦ ?_, ih hrest⟩
    have hsig : sigPairDistinct (matIsoSig useTri A) (matIsoSig useTri B) = true :=
      hall (matIsoSig useTri B) ⟨B, hB, rfl⟩
    rw [← checkNotMatrixIso_eq_sigPairDistinct] at hsig
    exact not_matrixIso_of_check hsig

/-! ### 4. Linear-Pass Base64 Row-Mask Bridge for Fast Verification -/

/-- Pack a list of bytes (`< 256`) into a single little-endian natural number bit stream. -/
@[expose] def b64BitStream (bytes : List ℕ) : ℕ :=
  bytes.foldr (fun b acc ↦ (acc <<< 8) ||| (b &&& 255)) 0

/-- Extract one `n`-bit row mask starting at bit `start` from `bytes` without building a
full-stream `Nat`. -/
@[expose] def b64ChunkMask (mask n : ℕ) (bytes : List ℕ) (start : ℕ) : ℕ :=
  let byteIdx := start / 8
  let bitOff := start % 8
  let numBytes := (bitOff + n + 7) / 8
  let chunk := b64BitStream ((bytes.drop byteIdx).take numBytes)
  (chunk >>> bitOff) &&& mask

/-- Extract `k` consecutive `n`-bit row masks from `bytes` starting at bit offset `start`. -/
@[expose] def b64ChunkLoop (mask n : ℕ) (bytes : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, start => b64ChunkMask mask n bytes start :: b64ChunkLoop mask n bytes k (start + n)

/-- Extract the row-bitmask list from a Base64 string using bounded per-row byte chunks. -/
@[expose] def b64RowMasks (m n : ℕ) (s : String) : List ℕ :=
  b64ChunkLoop ((1 <<< n) - 1) n (decodeB64Groups s.toList) m 0

/-- Recursive column-mask extraction from a row-mask list `rows` for column `j`. -/
@[expose] def colMaskFromRows (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => (if r.testBit j then 1 else 0) ||| ((colMaskFromRows j rs) <<< 1)

/-- Fast bitmask matrix transpose operating directly on row bitmasks. -/
@[expose] def rowMasksTranspose (n : ℕ) (rows : List ℕ) : List ℕ :=
  (List.finRange n).map fun j ↦ colMaskFromRows j.1 rows

private lemma decodeB64Groups_lt_256 :
    ∀ (cs : List Char), ∀ b ∈ decodeB64Groups cs, b < 256
  | c₀ :: c₁ :: c₂ :: c₃ :: rest => by
    intro b hb
    simp only [decodeB64Groups] at hb
    have hlt256 : ∀ x : ℕ, x &&& 255 < 256 := fun x ↦ by
      have hx : x &&& (2 ^ 8 - 1) = x % 2 ^ 8 := Nat.and_two_pow_sub_one_eq_mod x 8
      change x &&& (2 ^ 8 - 1) < 2 ^ 8
      rw [hx]
      exact Nat.mod_lt _ (by norm_num)
    split_ifs at hb with hc₂ hc₃
    · simp only [List.mem_singleton] at hb
      subst hb; exact hlt256 _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> exact hlt256 _
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | rfl | hmem
      · exact hlt256 _
      · exact hlt256 _
      · exact hlt256 _
      · exact decodeB64Groups_lt_256 rest _ hmem
  | [] | [_] | [_, _] | [_, _, _] => by
    intro b hb; simp [decodeB64Groups] at hb

private lemma testBit_shiftLeft_add_lt {a b k : ℕ} (hb : b < 256) :
    ((a <<< 8) ||| b).testBit k =
      if k < 8 then b.testBit k else a.testBit (k - 8) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < 8
  · have hge : ¬ (8 ≤ k) := by omega
    simp [hk, hge]
  · have hge : 8 ≤ k := by omega
    have hb2 : b < 2 ^ 8 := hb
    have hbf : b.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb2 (Nat.pow_le_pow_right (by norm_num) hge))
    simp [hk, hge, hbf]

private lemma testBit_b64BitStream (bytes : List ℕ) (hb : ∀ b ∈ bytes, b < 256) :
    ∀ k : ℕ, (b64BitStream bytes).testBit k = (bytes.getD (k / 8) 0).testBit (k % 8) := by
  induction bytes with
  | nil => intro k; simp [b64BitStream]
  | cons b bs ih =>
    intro k
    have hb0 : b < 256 := hb b (by simp)
    have hbs : ∀ x ∈ bs, x < 256 := fun x hx ↦ hb x (by simp [hx])
    have hand : b &&& 255 = b := Nat.and_two_pow_sub_one_eq_mod b 8 |>.trans (Nat.mod_eq_of_lt hb0)
    change (((b64BitStream bs) <<< 8) ||| (b &&& 255)).testBit k = _
    rw [hand, testBit_shiftLeft_add_lt hb0]
    by_cases hk : k < 8
    · have hk8 : k / 8 = 0 := Nat.div_eq_of_lt hk
      have hkm : k % 8 = k := Nat.mod_eq_of_lt hk
      simp [hk, hk8, hkm]
    · have hge : 8 ≤ k := by omega
      have hdiv : k / 8 = (k - 8) / 8 + 1 := by omega
      have hmod : k % 8 = (k - 8) % 8 := by omega
      simp only [hk, ↓reduceIte, hdiv, hmod, List.getD_cons_succ]
      exact ih hbs (k - 8)

private lemma b64ChunkLoop_length (mask n : ℕ) (bytes : List ℕ) :
    ∀ k start : ℕ, (b64ChunkLoop mask n bytes k start).length = k
  | 0, _ => rfl
  | k + 1, start => by simp [b64ChunkLoop, b64ChunkLoop_length mask n bytes k (start + n)]

private lemma b64ChunkLoop_getElem (mask n : ℕ) (bytes : List ℕ) :
    ∀ (k start r : ℕ) (hr : r < k),
      (b64ChunkLoop mask n bytes k start)[r]'(by rw [b64ChunkLoop_length]; exact hr) =
        b64ChunkMask mask n bytes (start + r * n)
  | 0, _, _, hr => by omega
  | k + 1, start, 0, _ => by simp [b64ChunkLoop]
  | k + 1, start, r + 1, hr => by
    simp only [b64ChunkLoop, List.getElem_cons_succ]
    rw [b64ChunkLoop_getElem mask n bytes k (start + n) r (by omega)]
    congr 1
    ring

private lemma b64ChunkMask_testBit (n : ℕ) (bytes : List ℕ) (hb : ∀ b ∈ bytes, b < 256)
    (start k : ℕ) (hk : k < n) :
    (b64ChunkMask ((1 <<< n) - 1) n bytes start).testBit k =
      (bytes.getD ((start + k) / 8) 0).testBit ((start + k) % 8) := by
  dsimp only [b64ChunkMask]
  rw [Nat.testBit_land, Nat.testBit_shiftRight]
  have hmask : ((1 <<< n) - 1).testBit k = true := testBit_two_pow_sub_one hk
  rw [hmask, Bool.and_true]
  have hsub : ∀ x ∈ ((bytes.drop (start / 8)).take ((start % 8 + n + 7) / 8)), x < 256 :=
    fun x hx ↦ hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  rw [testBit_b64BitStream _ hsub]
  have hjlt : (start % 8 + k) / 8 < (start % 8 + n + 7) / 8 := by omega
  have hgetD : (((bytes.drop (start / 8)).take ((start % 8 + n + 7) / 8)).getD
      ((start % 8 + k) / 8) 0) = bytes.getD ((start + k) / 8) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hjlt, List.getElem?_drop]
    congr 2
    omega
  rw [hgetD]
  congr 1
  omega

private lemma b64RowMasks_eq (m n : ℕ) (s : String) :
    b64RowMasks m n s = matRowMasks (decodeBase64Matrix m n s) := by
  have hlen : (b64RowMasks m n s).length =
      (matRowMasks (decodeBase64Matrix m n s)).length := by
    simp [b64RowMasks, matRowMasks, b64ChunkLoop_length]
  refine List.ext_getElem hlen fun i h1 _ ↦ ?_
  dsimp only [b64RowMasks] at h1 ⊢
  have him : i < m := by simpa [b64ChunkLoop_length] using h1
  rw [b64ChunkLoop_getElem _ _ _ _ _ i him, zero_add]
  simp only [matRowMasks, List.getElem_map, List.getElem_finRange]
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  by_cases hkn : k < n
  · rw [b64ChunkMask_testBit n _ (decodeB64Groups_lt_256 _) (i * n) k hkn]
    have hidx : ((decodeB64Groups s.toList).getD ((i * n + k) / 8) 0).testBit
        ((i * n + k) % 8) = (decodeBase64Matrix m n s) ⟨i, him⟩ ⟨k, hkn⟩ := rfl
    rw [hidx, ← rowMaskFin_inj_bit (decodeBase64Matrix m n s) ⟨i, him⟩ hkn]
    rfl
  · have hkge : n ≤ k := by omega
    have hmask : ((1 <<< n) - 1).testBit k = false := by
      have hlt : (1 <<< n) - 1 < 2 ^ n := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.sub_lt (Nat.two_pow_pos n) (by omega)
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hkge))
    dsimp only [b64ChunkMask]
    rw [Nat.testBit_land, hmask, Bool.and_false]
    symm
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (rowMaskFin_lt _ _) (Nat.pow_le_pow_right (by norm_num) hkge))

private lemma colMaskFromRows_testBit (j : ℕ) (rs : List ℕ) (k : ℕ) :
    (colMaskFromRows j rs).testBit k =
      if h : k < rs.length then (rs[k]'h).testBit j else false := by
  induction rs generalizing k with
  | nil => simp [colMaskFromRows]
  | cons r rs ih =>
    cases k with
    | zero =>
      dsimp only [colMaskFromRows]
      cases hrb : r.testBit j <;> simp [hrb]
    | succ k =>
      dsimp only [colMaskFromRows]
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1 : (if r.testBit j = true then 1 else 0).testBit (k + 1) = false := by
        cases r.testBit j
        · simp
        · exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      have hle : (1 ≤ k + 1) := by omega
      simp only [h1, Bool.false_or, hle, decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, List.getElem_cons_succ, Nat.succ_lt_succ_iff]
      exact ih k

private lemma rowMasksTranspose_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    rowMasksTranspose n (matRowMasks M) = matColMasks M := by
  simp only [rowMasksTranspose, matColMasks, matRowMasks]
  refine List.map_congr_left fun j _ ↦ Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [colMaskFromRows_testBit]
  by_cases him : i < m
  · have hlen : ((List.finRange m).map (rowMaskFin M)).length = m := by simp
    simp only [hlen, him, ↓reduceDIte, List.getElem_map, List.getElem_finRange]
    rw [rowMaskFin_testBit M _ j, rowMaskFin_inj_bit Mᵀ j him]
    exact congrArg (fun x ↦ M x j) (Fin.ext rfl)
  · have hge : m ≤ i := by omega
    have hlen : ((List.finRange m).map (rowMaskFin M)).length = m := by simp
    have hrf : (rowMaskFin Mᵀ j).testBit i = false :=
      Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (rowMaskFin_lt _ _) (Nat.pow_le_pow_right (by norm_num) hge))
    simp [hlen, him, hrf]

/-- Fast `(a, b)`-admissibility check operating directly on a Base64 string. -/
@[expose] def checkB64Admissible (a b m n : ℕ) (s : String) : Bool :=
  (1 ≤ a) && (1 ≤ b) && checkRowsRec a b ((1 <<< n) - 1) (b64RowMasks m n s)

/-- Soundness of `checkB64Admissible`: a `true` check guarantees `(a, b)`-admissibility of
`decodeBase64Matrix m n s`. -/
theorem isAdmissible_decodeBase64_of_check {a b m n : ℕ} {s : String}
    (hchk : checkB64Admissible a b m n s = true) :
    IsAdmissible a b (decodeBase64Matrix m n s) := by
  refine isAdmissible_of_check ?_
  simpa only [checkB64Admissible, checkMatrixAdmissible, b64RowMasks_eq] using hchk

/-- Fast weight and sorted row/column-sum checker on a Base64 string. -/
@[expose] def checkB64WeightAndSums (m n w : ℕ) (rs cs : List ℕ) (s : String) : Bool :=
  let rm := b64RowMasks m n s
  let cm := rowMasksTranspose n rm
  let rSums := sortDesc (rm.map (popcountFast n))
  let cSums := sortDesc (cm.map (popcountFast m))
  (rSums.sum == w) && (rSums == rs) && (cSums == cs)

/-- Soundness of `checkB64WeightAndSums`. -/
theorem weight_and_sums_decodeBase64_of_check {m n w : ℕ} {rs cs : List ℕ} {s : String}
    (hchk : checkB64WeightAndSums m n w rs cs s = true) :
    onesCount (decodeBase64Matrix m n s) = w ∧
      Multiset.ofList (List.ofFn (rowSum (decodeBase64Matrix m n s))) = Multiset.ofList rs ∧
      Multiset.ofList (List.ofFn (colSum (decodeBase64Matrix m n s))) = Multiset.ofList cs := by
  refine weight_and_sums_of_check ?_
  simpa only [checkB64WeightAndSums, checkWeightAndSums, b64RowMasks_eq, rowMasksTranspose_eq]
    using hchk

/-- Fast check that a Base64-encoded square matrix is literally symmetric (`Mᵀ = M`). -/
@[expose] def checkB64SymEq (m : ℕ) (s : String) : Bool :=
  let rm := b64RowMasks m m s
  rm == rowMasksTranspose m rm

/-- Soundness of `checkB64SymEq`: equality of bitmask rows and columns implies `Mᵀ = M`. -/
theorem hasSymmetricPresentation_decodeBase64_of_symEq {m : ℕ} {s : String}
    (hchk : checkB64SymEq m s = true) :
    HasSymmetricPresentation (decodeBase64Matrix m m s) := by
  simp only [checkB64SymEq, b64RowMasks_eq, rowMasksTranspose_eq, beq_iff_eq] at hchk
  refine hasSymmetricPresentation_of_transpose_eq ?_
  ext i j
  have hbit := congrArg (fun l ↦ (l.getD i.1 0).testBit j.1) hchk
  have hrm : (matRowMasks (decodeBase64Matrix m m s)).getD i.1 0 =
      rowMaskFin (decodeBase64Matrix m m s) i := by
    have hi : i.1 < (matRowMasks (decodeBase64Matrix m m s)).length := by
      simp [matRowMasks]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp only [Option.getD_some, matRowMasks, List.getElem_map, List.getElem_finRange]
    congr 1
  have hcm : (matColMasks (decodeBase64Matrix m m s)).getD i.1 0 =
      rowMaskFin (decodeBase64Matrix m m s)ᵀ i := by
    have hi : i.1 < (matColMasks (decodeBase64Matrix m m s)).length := by
      simp [matColMasks, matRowMasks]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp only [Option.getD_some, matColMasks, matRowMasks, List.getElem_map, List.getElem_finRange]
    congr 1
  rw [hrm, hcm, rowMaskFin_testBit, rowMaskFin_testBit] at hbit
  exact hbit.symm

/-- Fast check that permutation `p` sends a Base64-encoded square matrix to a symmetric matrix. -/
@[expose] def checkB64RowPermSym (m : ℕ) (s : String) (p : List ℕ) : Bool :=
  let rm := b64RowMasks m m s
  (p.length == m) &&
  ((List.finRange m).all fun k ↦ p.count k.1 == 1) &&
  ((List.finRange m).all fun i ↦ (List.finRange m).all fun j ↦
    if _h : p.getD i.1 0 < m ∧ p.getD j.1 0 < m then
      (rm.getD (p.getD i.1 0) 0).testBit j.1 == (rm.getD (p.getD j.1 0) 0).testBit i.1
    else false)

/-- Soundness of `checkB64RowPermSym`. -/
theorem hasSymmetricPresentation_decodeBase64_of_rowPerm {m : ℕ} {s : String} {p : List ℕ}
    (hchk : checkB64RowPermSym m s p = true) :
    HasSymmetricPresentation (decodeBase64Matrix m m s) := by
  refine hasSymmetricPresentation_of_checkRowPermSym (p := p) ?_
  have hbit : ∀ k : ℕ, (hk : k < m) → ∀ j : Fin m,
      ((b64RowMasks m m s).getD k 0).testBit j.1 = (decodeBase64Matrix m m s) ⟨k, hk⟩ j := by
    intro k hk j
    rw [b64RowMasks_eq]
    have hlen : k < (matRowMasks (decodeBase64Matrix m m s)).length := by
      simpa [matRowMasks] using hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    simp only [Option.getD_some, matRowMasks, List.getElem_map, List.getElem_finRange]
    exact rowMaskFin_testBit _ ⟨k, hk⟩ j
  simp only [checkB64RowPermSym, checkRowPermSym, Bool.and_eq_true, List.all_eq_true] at hchk ⊢
  refine ⟨hchk.1, fun i hi j hj ↦ ?_⟩
  have h := hchk.2 i hi j hj
  split_ifs at h ⊢ with hlt
  · simp only [hbit _ hlt.1 j, hbit _ hlt.2 i] at h
    exact h

/-- Fast non-symmetry check directly on a Base64 string. -/
@[expose] def checkB64NotSym (m : ℕ) (s : String) : Bool :=
  let rm := b64RowMasks m m s
  fastSideMom rm m != fastSideMom (rowMasksTranspose m rm) m

/-- Soundness of `checkB64NotSym`. -/
theorem not_hasSymmetricPresentation_decodeBase64_of_check {m : ℕ} {s : String}
    (hchk : checkB64NotSym m s = true) :
    ¬ HasSymmetricPresentation (decodeBase64Matrix m m s) := by
  refine not_hasSymmetricPresentation_of_check ?_
  simpa only [checkB64NotSym, checkNotSym, b64RowMasks_eq, rowMasksTranspose_eq] using hchk

/-- Fast cached Base64 matrix signature. -/
@[expose] def b64IsoSig (useTri : Bool) (m : ℕ) (s : String) :
    ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  let rm := b64RowMasks m m s
  let cm := rowMasksTranspose m rm
  ((fastSideMom rm m, if useTri then fastTriRowSq rm m else 0),
   (fastSideMom cm m, if useTri then fastTriRowSq cm m else 0))

/-- Fast cached pairwise non-isomorphism check on a list of Base64 strings. -/
@[expose] def checkB64ListNotIso (useTri : Bool) (m : ℕ) (ss : List String) : Bool :=
  checkSigListNotIso (ss.map (b64IsoSig useTri m))

private lemma b64IsoSig_eq (useTri : Bool) (m : ℕ) (s : String) :
    b64IsoSig useTri m s = matIsoSig useTri (decodeBase64Matrix m m s) := by
  simp only [b64IsoSig, matIsoSig, b64RowMasks_eq, rowMasksTranspose_eq]

/-- Soundness of `checkB64ListNotIso`. -/
theorem pairwise_not_matrixIso_decodeBase64_of_check {m : ℕ} {useTri : Bool} {ss : List String}
    (hchk : checkB64ListNotIso useTri m ss = true) :
    (ss.map (decodeBase64Matrix m m)).Pairwise (fun A B ↦ ¬ MatrixIso A B) := by
  refine pairwise_not_matrixIso_of_check (useTri := useTri) ?_
  dsimp [checkListNotMatrixIso]
  rw [List.map_map]
  have hfun : (matIsoSig useTri ∘ decodeBase64Matrix m m) = b64IsoSig useTri m := by
    funext s; exact (b64IsoSig_eq useTri m s).symm
  rw [hfun]
  exact hchk

end Papers.arxiv_2203_02283
