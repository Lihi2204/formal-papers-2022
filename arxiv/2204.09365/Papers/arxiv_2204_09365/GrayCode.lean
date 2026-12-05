module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Barcucci, Antonio Bernini, Stefano
   Bilotta, Renzo Pinzani, "A Construction for Variable Dimension Strong Non-Overlapping
   Matrices", arXiv:2204.09365, https://arxiv.org/abs/2204.09365, DOI:
   https://doi.org/10.4204/EPTCS.386.4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.GrayCode
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2204_09365.Construction

/-!
# Reflected Matrix Gray Codes for Fixed-Dimension Strong Non-Overlapping Matrices

Gray code listings for fixed-dimension strong non-overlapping matrix sets constructed from a
non-overlapping word Gray code (`arXiv:2204.09365`, Section 4):

1. **Matrix and word Hamming distances (`matrixHammingDist`, `wordHammingDist`)**:
   entrywise matrix Hamming distance on `hammingDist`, row-sum formula
   `matrixHammingDist_eq_sum_rows`, finite-word Hamming distance, and canonical bridges
   `wordHammingDist_ofFn`, `wordHammingDist_rowWord`, and
   `isHammingStep_iff_wordHammingDist_eq_one`.
2. **Gray code predicates (`IsWordKGrayCode`, `IsWordGrayCode`, `IsMatrixKGrayCode`,
   `IsMatrixGrayCode`)**: duplicate-free exhaustive listings with equal-length positive bounded
   adjacent Hamming distances, with strict `1`-Gray word codes defined directly via canonical
   `List.IsGrayCode` from `PaperLib.Combinatorics.Words.GrayCode`.
3. **Inner-row slices and framing bijection (`innerRowMatrices`, `innerRowMatricesFinset`,
   `singleRowMatrix`, `prependRow`, `borderRows`, `stripBorderRows`)**: the `h × s` set `N_{h, s}`
   of cardinality `t ^ h` and its isometric `borderRows` bijection onto `fixedDimMatrices`.
4. **Reflected matrix Gray codes (`grayCodeBlock`, `grayCodeInner`, `grayCodeFramed`)**:
   recursive construction `GN_{h, s}` and framed code `GM_{h+2, s}`, parity endpoints of the final
   `w_t`-block, proofs of `IsMatrixKGrayCode` / `IsMatrixGrayCode` and `IsStrongNonOverlappingSet`,
   and a concrete quaternary length-`3` witness.

## Main declarations

- `Papers.arxiv_2204_09365.matrixHammingDist`, `Papers.arxiv_2204_09365.wordHammingDist`,
  `Papers.arxiv_2204_09365.isHammingStep_iff_wordHammingDist_eq_one`,
  `Papers.arxiv_2204_09365.IsWordKGrayCode`, `Papers.arxiv_2204_09365.IsWordGrayCode`,
  `Papers.arxiv_2204_09365.isWordGrayCode_iff_isWordKGrayCode_one`,
  `Papers.arxiv_2204_09365.IsMatrixKGrayCode`, `Papers.arxiv_2204_09365.IsMatrixGrayCode`.
- `Papers.arxiv_2204_09365.innerRowMatrices`, `Papers.arxiv_2204_09365.innerRowMatricesFinset`,
  `Papers.arxiv_2204_09365.card_innerRowMatricesFinset`,
  `Papers.arxiv_2204_09365.singleRowMatrix`, `Papers.arxiv_2204_09365.prependRow`,
  `Papers.arxiv_2204_09365.borderRows`, `Papers.arxiv_2204_09365.stripBorderRows`,
  `Papers.arxiv_2204_09365.image_borderRows_innerRowMatrices`.
- `Papers.arxiv_2204_09365.grayCodeBlock`, `Papers.arxiv_2204_09365.grayCodeInner`,
  `Papers.arxiv_2204_09365.grayCodeInner_one`,
  `Papers.arxiv_2204_09365.lastBlock_endpoints_grayCodeInner_of_even`,
  `Papers.arxiv_2204_09365.lastBlock_endpoints_grayCodeInner_of_odd`,
  `Papers.arxiv_2204_09365.grayCodeFramed`,
  `Papers.arxiv_2204_09365.isMatrixKGrayCode_grayCodeInner`,
  `Papers.arxiv_2204_09365.isMatrixGrayCode_grayCodeInner`,
  `Papers.arxiv_2204_09365.isMatrixKGrayCode_grayCodeFramed`,
  `Papers.arxiv_2204_09365.isMatrixGrayCode_grayCodeFramed`,
  `Papers.arxiv_2204_09365.isStrongNonOverlappingSet_and_isMatrixGrayCode_grayCodeFramed`,
  `Papers.arxiv_2204_09365.quaternary_grayCodeFramed_witness`,
  `Papers.arxiv_2204_09365.not_exists_isMatrixGrayCode_quaternary_bad_pair`.

## Source correspondence

Corresponds to Section 4 (`Conclusions`, lines 729–871) of
`Revision_for_AFL_2023.tex` (`arXiv:2204.09365`):
- Word Gray code `GV^s` (`t > 0`, lines 736–742): `IsWordKGrayCode`, `IsWordGrayCode`.
- Sets `M_{h+2, s}` and `N_{h, s}` of size `q = t^h` (lines 742–778): `innerRowMatrices`,
  `innerRowMatricesFinset`, `card_innerRowMatricesFinset`, `borderRows`, `stripBorderRows`,
  `image_borderRows_innerRowMatrices`, `card_fixedDimMatricesFinset_eq_card_innerRowMatricesFinset`.
- Recursive reflected Gray code `GN_{h, s}` and parity index `\ell` (lines 779–846):
  `singleRowMatrix`, `prependRow`, `grayCodeBlock`, `grayCodeInner`, `grayCodeInner_one`,
  `lastBlock_endpoints_grayCodeInner_of_even`, `lastBlock_endpoints_grayCodeInner_of_odd`,
  `isMatrixKGrayCode_grayCodeInner`, `isMatrixGrayCode_grayCodeInner`.
- Framed Gray code `GM_{h+2, s}` (lines 848–870): `grayCodeFramed`,
  `isMatrixKGrayCode_grayCodeFramed`, `isMatrixGrayCode_grayCodeFramed`,
  `isStrongNonOverlappingSet_and_isMatrixKGrayCode_grayCodeFramed`,
  `isStrongNonOverlappingSet_and_isMatrixGrayCode_grayCodeFramed`,
  `quaternary_grayCodeFramed_witness`, `not_exists_isMatrixGrayCode_quaternary_bad_pair`.

## Formalization Notes

In Section 4 (`Conclusions`, lines 736–743 of `Revision_for_AFL_2023.tex`), given a Gray code
`GV^s = {w_1, w_2, ..., w_t, w_{t+1}, w_{t+2}}` (`t > 0`), the text writes: "We choose two strings
from `GV^s`. Without loss of generality, we choose `w_{t+1}` and `w_{t+2}`", and subsequently uses
that `w_1, w_2, ..., w_t` is a Gray code (line 846). Deleting two interior words from a strict
`1`-Gray code need not leave a Gray code on the remaining `t` words:
`not_exists_isMatrixGrayCode_quaternary_bad_pair` exhibits a quaternary non-overlapping `1`-Gray
code of length `4` from which choosing `w_1` and `w_3` leaves two words at Hamming distance `2`, so
no `1`-Gray code exists for the resulting `3 × 3` matrix slice. Taking the trailing pair
`w_{t+1}, w_{t+2}` of `GV^s = words ++ [wTop, wBot]` (as written explicitly in Eq. (738) and lines
742–870) ensures `words` remains a Gray code and all claims hold (`isMatrixGrayCode_grayCodeInner`,
`isMatrixGrayCode_grayCodeFramed`).
-/

public section

namespace List
export PaperLib.List (IsHammingStep IsGrayCode)
end List

namespace Papers.arxiv_2204_09365

section HammingDistances
variable {m s : ℕ} {α : Type*} [DecidableEq α]

private lemma hammingDist_eq_card_filter {ι : Type*} [Fintype ι] (x y : ι → α) :
    hammingDist x y = (Finset.univ.filter fun i ↦ x i ≠ y i).card := rfl

/-- Entrywise Hamming distance between two `m × s` matrices over `α`. -/
def matrixHammingDist (A B : Matrix (Fin m) (Fin s) α) : ℕ :=
  hammingDist (Function.uncurry A) (Function.uncurry B)

lemma matrixHammingDist_def (A B : Matrix (Fin m) (Fin s) α) :
    matrixHammingDist A B = hammingDist (Function.uncurry A) (Function.uncurry B) := by rfl

@[simp, grind =] theorem matrixHammingDist_self (A : Matrix (Fin m) (Fin s) α) :
    matrixHammingDist A A = 0 := by
  rw [matrixHammingDist_def, hammingDist_self]

theorem matrixHammingDist_comm (A B : Matrix (Fin m) (Fin s) α) :
    matrixHammingDist A B = matrixHammingDist B A := by
  rw [matrixHammingDist_def, matrixHammingDist_def, hammingDist_comm]

@[simp, grind =] theorem matrixHammingDist_eq_zero_iff {A B : Matrix (Fin m) (Fin s) α} :
    matrixHammingDist A B = 0 ↔ A = B := by
  rw [matrixHammingDist_def, hammingDist_eq_zero]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ congr_fun h (i, j), fun h ↦ h ▸ rfl⟩

@[simp, grind =] theorem matrixHammingDist_pos_iff {A B : Matrix (Fin m) (Fin s) α} :
    0 < matrixHammingDist A B ↔ A ≠ B := by
  rw [Nat.pos_iff_ne_zero, ne_eq, matrixHammingDist_eq_zero_iff]

/-- Matrix Hamming distance decomposes as the sum of row Hamming distances. -/
theorem matrixHammingDist_eq_sum_rows (A B : Matrix (Fin m) (Fin s) α) :
    matrixHammingDist A B = ∑ i : Fin m, hammingDist (A i) (B i) := by
  rw [matrixHammingDist_def, hammingDist_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hammingDist_eq_card_filter, Finset.card_filter]; rfl

/-- Positionwise Hamming distance between finite words `u, v : List α`. -/
def wordHammingDist (u v : List α) : ℕ :=
  ((Finset.range (max u.length v.length)).filter (fun j ↦ u[j]? ≠ v[j]?)).card

lemma wordHammingDist_def (u v : List α) :
    wordHammingDist u v =
      ((Finset.range (max u.length v.length)).filter (fun j ↦ u[j]? ≠ v[j]?)).card := by rfl

@[simp, grind =] theorem wordHammingDist_self (u : List α) : wordHammingDist u u = 0 := by
  rw [wordHammingDist_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ h ↦ h rfl

theorem wordHammingDist_comm (u v : List α) : wordHammingDist u v = wordHammingDist v u := by
  rw [wordHammingDist_def, wordHammingDist_def, max_comm]
  congr 1; ext j; simp [ne_comm]

@[simp, grind =] theorem wordHammingDist_eq_zero_iff {u v : List α} :
    wordHammingDist u v = 0 ↔ u = v := by
  rw [wordHammingDist_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ List.ext_getElem? fun j ↦ ?_, fun h ↦ h ▸ fun _ _ hn ↦ hn rfl⟩
  by_cases hj : j < max u.length v.length
  · exact not_not.mp (h (Finset.mem_range.mpr hj))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

@[simp, grind =] theorem wordHammingDist_pos_iff {u v : List α} :
    0 < wordHammingDist u v ↔ u ≠ v := by
  rw [Nat.pos_iff_ne_zero, ne_eq, wordHammingDist_eq_zero_iff]

/-- On equal-length words `List.ofFn f` and `List.ofFn g`, `wordHammingDist` agrees with
`hammingDist f g`. -/
theorem wordHammingDist_ofFn (f g : Fin s → α) :
    wordHammingDist (List.ofFn f) (List.ofFn g) = hammingDist f g := by
  rw [wordHammingDist_def, hammingDist_eq_card_filter, Finset.card_filter, Finset.card_filter]
  simp only [List.length_ofFn, max_self]
  rw [← Fin.sum_univ_eq_sum_range (n := s)
    (fun j ↦ if (List.ofFn f)[j]? ≠ (List.ofFn g)[j]? then 1 else 0)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- On matrix row words, `wordHammingDist` equals the `hammingDist` of the corresponding rows. -/
theorem wordHammingDist_rowWord (A B : Matrix (Fin m) (Fin s) α) (i : Fin m) :
    wordHammingDist (rowWord A i) (rowWord B i) = hammingDist (A i) (B i) := by
  rw [rowWord_def, rowWord_def, wordHammingDist_ofFn]

/-- Two words form a single Hamming step (`List.IsHammingStep`) if and only if they have equal
length and `wordHammingDist u v = 1`. -/
theorem isHammingStep_iff_wordHammingDist_eq_one {u v : List α} :
    List.IsHammingStep u v ↔ u.length = v.length ∧ wordHammingDist u v = 1 := by
  rw [PaperLib.List.isHammingStep_def, wordHammingDist_def]
  constructor
  · rintro ⟨hlen, i, hi, hne, hother⟩
    refine ⟨hlen, ?_⟩
    have hfilt : (Finset.range (max u.length v.length)).filter (fun j ↦ u[j]? ≠ v[j]?) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hlen, max_self]
      exact ⟨fun ⟨_, hj⟩ ↦ by_contra fun hji ↦ hj (hother j hji),
        fun hji ↦ hji ▸ ⟨hlen ▸ hi, hne⟩⟩
    rw [hfilt, Finset.card_singleton]
  · rintro ⟨hlen, hcard⟩
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcard
    have hi_mem : i ∈ (Finset.range (max u.length v.length)).filter (fun j ↦ u[j]? ≠ v[j]?) := by
      rw [hi_eq]; exact Finset.mem_singleton_self i
    rw [Finset.mem_filter, Finset.mem_range, hlen, max_self] at hi_mem
    refine ⟨hlen, i, hlen ▸ hi_mem.1, hi_mem.2, fun j hji ↦ ?_⟩
    by_cases hj : j < v.length
    · by_contra hne
      have hj_mem : j ∈ (Finset.range (max u.length v.length)).filter (fun k ↦ u[k]? ≠ v[k]?) := by
        rw [Finset.mem_filter, Finset.mem_range, hlen, max_self]; exact ⟨hj, hne⟩
      rw [hi_eq, Finset.mem_singleton] at hj_mem
      exact hji hj_mem
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end HammingDistances

section GrayCodePredicates
variable {m s : ℕ} {α : Type*} [DecidableEq α]

/-- A duplicate-free exhaustive listing `L` of `V` whose adjacent words have equal length and
positive Hamming distance at most `k`. -/
def IsWordKGrayCode (k : ℕ) (V : Set (List α)) (L : List (List α)) : Prop :=
  L.Nodup ∧ {w | w ∈ L} = V ∧
    ∀ (i : ℕ) (hi : i + 1 < L.length),
      L[i].length = L[i + 1].length ∧
        0 < wordHammingDist L[i] L[i + 1] ∧ wordHammingDist L[i] L[i + 1] ≤ k

lemma isWordKGrayCode_def (k : ℕ) (V : Set (List α)) (L : List (List α)) :
    IsWordKGrayCode k V L ↔ L.Nodup ∧ {w | w ∈ L} = V ∧
      ∀ (i : ℕ) (hi : i + 1 < L.length),
        L[i].length = L[i + 1].length ∧
          0 < wordHammingDist L[i] L[i + 1] ∧ wordHammingDist L[i] L[i + 1] ≤ k := by rfl

@[simp, grind =] theorem isWordKGrayCode_iff {k : ℕ} {V : Set (List α)} {L : List (List α)} :
    IsWordKGrayCode k V L ↔ L.Nodup ∧ {w | w ∈ L} = V ∧
      ∀ (i : ℕ) (hi : i + 1 < L.length),
        L[i].length = L[i + 1].length ∧
          0 < wordHammingDist L[i] L[i + 1] ∧ wordHammingDist L[i] L[i + 1] ≤ k := by rfl

/-- Strict `1`-Gray code of words, defined on the canonical `List.IsGrayCode` predicate from
`PaperLib.Combinatorics.Words.GrayCode` together with exhaustiveness `{w | w ∈ L} = V`. -/
def IsWordGrayCode (V : Set (List α)) (L : List (List α)) : Prop :=
  L.IsGrayCode ∧ {w | w ∈ L} = V

omit [DecidableEq α] in
lemma isWordGrayCode_def (V : Set (List α)) (L : List (List α)) :
    IsWordGrayCode V L ↔ L.IsGrayCode ∧ {w | w ∈ L} = V := by rfl

/-- `IsWordGrayCode` coincides unconditionally with `IsWordKGrayCode 1`. -/
theorem isWordGrayCode_iff_isWordKGrayCode_one {V : Set (List α)} {L : List (List α)} :
    IsWordGrayCode V L ↔ IsWordKGrayCode 1 V L := by
  rw [isWordGrayCode_def, PaperLib.List.isGrayCode_def, List.isChain_iff_getElem,
    isWordKGrayCode_iff]
  refine ⟨fun ⟨⟨hnodup, hchain⟩, hset⟩ ↦ ⟨hnodup, hset, fun i hi ↦ ?_⟩,
    fun ⟨hnodup, hset, hstep⟩ ↦ ⟨⟨hnodup, fun i hi ↦ ?_⟩, hset⟩⟩
  · obtain ⟨hlen, hdist⟩ := isHammingStep_iff_wordHammingDist_eq_one.mp (hchain i hi)
    exact ⟨hlen, by omega, by omega⟩
  · obtain ⟨hlen, hpos, hle⟩ := hstep i hi
    exact isHammingStep_iff_wordHammingDist_eq_one.mpr ⟨hlen, by omega⟩

@[simp, grind =] theorem isWordGrayCode_iff {V : Set (List α)} {L : List (List α)} :
    IsWordGrayCode V L ↔ L.Nodup ∧ {w | w ∈ L} = V ∧
      ∀ (i : ℕ) (hi : i + 1 < L.length),
        L[i].length = L[i + 1].length ∧ wordHammingDist L[i] L[i + 1] = 1 := by
  rw [isWordGrayCode_iff_isWordKGrayCode_one, isWordKGrayCode_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by omega

/-- A duplicate-free exhaustive listing `L` of `S` whose adjacent `m × s` matrices have positive
Hamming distance at most `k`. -/
def IsMatrixKGrayCode (k : ℕ) (S : Set (Matrix (Fin m) (Fin s) α))
    (L : List (Matrix (Fin m) (Fin s) α)) : Prop :=
  L.Nodup ∧ {A | A ∈ L} = S ∧
    ∀ (i : ℕ) (hi : i + 1 < L.length),
      0 < matrixHammingDist L[i] L[i + 1] ∧ matrixHammingDist L[i] L[i + 1] ≤ k

lemma isMatrixKGrayCode_def (k : ℕ) (S : Set (Matrix (Fin m) (Fin s) α))
    (L : List (Matrix (Fin m) (Fin s) α)) :
    IsMatrixKGrayCode k S L ↔ L.Nodup ∧ {A | A ∈ L} = S ∧
      ∀ (i : ℕ) (hi : i + 1 < L.length),
        0 < matrixHammingDist L[i] L[i + 1] ∧ matrixHammingDist L[i] L[i + 1] ≤ k := by rfl

@[simp, grind =] theorem isMatrixKGrayCode_iff {k : ℕ} {S : Set (Matrix (Fin m) (Fin s) α)}
    {L : List (Matrix (Fin m) (Fin s) α)} :
    IsMatrixKGrayCode k S L ↔ L.Nodup ∧ {A | A ∈ L} = S ∧
      ∀ (i : ℕ) (hi : i + 1 < L.length),
        0 < matrixHammingDist L[i] L[i + 1] ∧ matrixHammingDist L[i] L[i + 1] ≤ k := by rfl

/-- Strict `1`-Gray code of `m × s` matrices (`k = 1`), where consecutive matrices differ in
exactly one entry. -/
def IsMatrixGrayCode (S : Set (Matrix (Fin m) (Fin s) α))
    (L : List (Matrix (Fin m) (Fin s) α)) : Prop :=
  IsMatrixKGrayCode 1 S L

lemma isMatrixGrayCode_def (S : Set (Matrix (Fin m) (Fin s) α))
    (L : List (Matrix (Fin m) (Fin s) α)) :
    IsMatrixGrayCode S L ↔ IsMatrixKGrayCode 1 S L := by rfl

@[simp, grind =] theorem isMatrixGrayCode_iff {S : Set (Matrix (Fin m) (Fin s) α)}
    {L : List (Matrix (Fin m) (Fin s) α)} :
    IsMatrixGrayCode S L ↔ L.Nodup ∧ {A | A ∈ L} = S ∧
      ∀ (i : ℕ) (hi : i + 1 < L.length), matrixHammingDist L[i] L[i + 1] = 1 := by
  rw [isMatrixGrayCode_def, isMatrixKGrayCode_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by omega

end GrayCodePredicates

section InnerRowMatricesAndFraming
variable {h s : ℕ} {α : Type*}

/-- The set of `h × s` inner-row matrices whose rows all belong to `V \ {wTop, wBot}`. -/
def innerRowMatrices (V : Set (List α)) (wTop wBot : List α) (h s : ℕ) :
    Set (Matrix (Fin h) (Fin s) α) :=
  {A | ∀ i : Fin h, rowWord A i ∈ V ∧ rowWord A i ≠ wTop ∧ rowWord A i ≠ wBot}

lemma innerRowMatrices_def (V : Set (List α)) (wTop wBot : List α) (h s : ℕ) :
    innerRowMatrices V wTop wBot h s =
      {A | ∀ i : Fin h, rowWord A i ∈ V ∧ rowWord A i ≠ wTop ∧ rowWord A i ≠ wBot} := by rfl

@[simp, grind =] theorem mem_innerRowMatrices_iff {V : Set (List α)} {wTop wBot : List α}
    {A : Matrix (Fin h) (Fin s) α} :
    A ∈ innerRowMatrices V wTop wBot h s ↔
      ∀ i : Fin h, rowWord A i ∈ V ∧ rowWord A i ≠ wTop ∧ rowWord A i ≠ wBot := by rfl

/-- Computable `Finset` of `h × s` inner-row matrices with rows in `V \ {wTop, wBot}`. -/
def innerRowMatricesFinset [DecidableEq α] (V : Finset (List α)) (wTop wBot : List α)
    (h s : ℕ) : Finset (Matrix (Fin h) (Fin s) α) :=
  let inner := ((V.filter fun w ↦ w.length = s).erase wTop).erase wBot
  let toMat : (Fin h → {w // w ∈ inner}) → Matrix (Fin h) (Fin s) α := fun g ↦
    ofRowWords (fun i ↦ (g i).1) fun i ↦
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (g i).2))).2
  have hInj : Function.Injective toMat := fun g₁ g₂ heq ↦ funext fun i ↦ Subtype.ext <| by
    simpa only [toMat, rowWord_ofRowWords] using congrArg (fun M ↦ rowWord M i) heq
  (Fintype.piFinset fun _ : Fin h ↦ inner.attach).map ⟨toMat, hInj⟩

@[simp, grind =] theorem coe_innerRowMatricesFinset [DecidableEq α] (V : Finset (List α))
    (wTop wBot : List α) (h s : ℕ) :
    (innerRowMatricesFinset V wTop wBot h s : Set (Matrix (Fin h) (Fin s) α)) =
      innerRowMatrices (V : Set (List α)) wTop wBot h s := by
  ext A; rw [Finset.mem_coe, mem_innerRowMatrices_iff]; dsimp only [innerRowMatricesFinset]
  rw [Finset.mem_map]; constructor
  · rintro ⟨g, _, rfl⟩ i
    erw [Function.Embedding.coeFn_mk]; rw [rowWord_ofRowWords]
    have h1 := Finset.mem_erase.mp (g i).2
    have h2 := Finset.mem_erase.mp h1.2
    exact ⟨(Finset.mem_filter.mp h2.2).1, h2.1, h1.1⟩
  · intro hA
    refine ⟨fun i ↦ ⟨rowWord A i, ?_⟩,
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_attach _ _, ?_⟩
    · have hi := hA i
      exact Finset.mem_erase.mpr ⟨hi.2.2, Finset.mem_erase.mpr
        ⟨hi.2.1, Finset.mem_filter.mpr ⟨hi.1, length_rowWord A i⟩⟩⟩
    · erw [Function.Embedding.coeFn_mk]; exact ofRowWords_rowWord A fun i ↦ length_rowWord A i

@[simp, grind =] theorem mem_innerRowMatricesFinset_iff [DecidableEq α] {V : Finset (List α)}
    {wTop wBot : List α} {A : Matrix (Fin h) (Fin s) α} :
    A ∈ innerRowMatricesFinset V wTop wBot h s ↔
      A ∈ innerRowMatrices (V : Set (List α)) wTop wBot h s := by
  rw [← Finset.mem_coe, coe_innerRowMatricesFinset]

/-- When `V` consists of length-`s` words containing distinct `wTop` and `wBot`,
`innerRowMatricesFinset V wTop wBot h s` has cardinality `(V.card - 2) ^ h`. -/
theorem card_innerRowMatricesFinset [DecidableEq α] (V : Finset (List α)) (wTop wBot : List α)
    (h s : ℕ) (hTop : wTop ∈ V) (hBot : wBot ∈ V) (hNe : wTop ≠ wBot)
    (hlen : ∀ w ∈ V, w.length = s) :
    (innerRowMatricesFinset V wTop wBot h s).card = (V.card - 2) ^ h := by
  dsimp only [innerRowMatricesFinset]
  rw [Finset.card_map, Fintype.card_piFinset, Finset.prod_const, Finset.card_attach,
    Finset.card_univ, Fintype.card_fin, Finset.filter_true_of_mem hlen]
  have hc1 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hNe.symm, hBot⟩)
  have hc2 := Finset.card_erase_of_mem hTop
  have hcard : ((V.erase wTop).erase wBot).card = V.card - 2 := by omega
  rw [hcard]

/-- View a length-`s` word `w` as a `1 × s` row matrix. -/
def singleRowMatrix (w : List α) (hw : w.length = s) : Matrix (Fin 1) (Fin s) α :=
  ofRowWords (fun _ ↦ w) (fun _ ↦ hw)

lemma singleRowMatrix_def (w : List α) (hw : w.length = s) :
    singleRowMatrix w hw = ofRowWords (fun _ ↦ w) (fun _ ↦ hw) := by rfl

@[simp, grind =] theorem rowWord_singleRowMatrix (w : List α) (hw : w.length = s) (i : Fin 1) :
    rowWord (singleRowMatrix w hw) i = w := by
  rw [singleRowMatrix_def, rowWord_ofRowWords]

theorem matrixHammingDist_singleRowMatrix [DecidableEq α] (u v : List α)
    (hu : u.length = s) (hv : v.length = s) :
    matrixHammingDist (singleRowMatrix u hu) (singleRowMatrix v hv) = wordHammingDist u v := by
  rw [matrixHammingDist_eq_sum_rows, Fin.sum_univ_one, ← wordHammingDist_rowWord,
    rowWord_singleRowMatrix, rowWord_singleRowMatrix]

/-- Prepend a length-`s` word `w` as top row above an `h × s` matrix `A`. -/
def prependRow (w : List α) (hw : w.length = s) (A : Matrix (Fin h) (Fin s) α) :
    Matrix (Fin (h + 1)) (Fin s) α :=
  ofRowWords (Fin.cons w (rowWord A)) (Fin.cons hw (length_rowWord A))

lemma prependRow_def (w : List α) (hw : w.length = s) (A : Matrix (Fin h) (Fin s) α) :
    prependRow w hw A =
      ofRowWords (Fin.cons w (rowWord A)) (Fin.cons hw (length_rowWord A)) := by rfl

@[simp, grind =] theorem rowWord_prependRow_zero (w : List α) (hw : w.length = s)
    (A : Matrix (Fin h) (Fin s) α) : rowWord (prependRow w hw A) 0 = w := by
  rw [prependRow_def, rowWord_ofRowWords, Fin.cons_zero]

@[simp, grind =] theorem rowWord_prependRow_succ (w : List α) (hw : w.length = s)
    (A : Matrix (Fin h) (Fin s) α) (i : Fin h) :
    rowWord (prependRow w hw A) i.succ = rowWord A i := by
  rw [prependRow_def, rowWord_ofRowWords, Fin.cons_succ]

@[simp, grind =] theorem prependRow_succ_apply (w : List α) (hw : w.length = s)
    (A : Matrix (Fin h) (Fin s) α) (i : Fin h) : prependRow w hw A i.succ = A i := by
  have hrow := rowWord_prependRow_succ w hw A i
  rwa [rowWord_def, rowWord_def, List.ofFn_inj] at hrow

theorem prependRow_eq_iff {u v : List α} (hu : u.length = s) (hv : v.length = s)
    {A B : Matrix (Fin h) (Fin s) α} :
    prependRow u hu A = prependRow v hv B ↔ u = v ∧ A = B := by
  refine ⟨fun h ↦ ⟨?_, eq_of_forall_rowWord_eq fun i ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
  · simpa only [rowWord_prependRow_zero] using congrArg (fun M ↦ rowWord M 0) h
  · simpa only [rowWord_prependRow_succ] using congrArg (fun M ↦ rowWord M i.succ) h

/-- Entrywise Hamming distance of row-prepended matrices splits into top-row plus tail distance. -/
theorem matrixHammingDist_prependRow [DecidableEq α] (u v : List α)
    (hu : u.length = s) (hv : v.length = s) (A B : Matrix (Fin h) (Fin s) α) :
    matrixHammingDist (prependRow u hu A) (prependRow v hv B) =
      wordHammingDist u v + matrixHammingDist A B := by
  rw [matrixHammingDist_eq_sum_rows, Fin.sum_univ_succ, ← wordHammingDist_rowWord,
    rowWord_prependRow_zero, rowWord_prependRow_zero, matrixHammingDist_eq_sum_rows]
  simp only [prependRow_succ_apply]

@[simp, grind =] theorem matrixHammingDist_prependRow_same_top [DecidableEq α] (w : List α)
    (hw : w.length = s) (A B : Matrix (Fin h) (Fin s) α) :
    matrixHammingDist (prependRow w hw A) (prependRow w hw B) = matrixHammingDist A B := by
  rw [matrixHammingDist_prependRow, wordHammingDist_self, zero_add]

@[simp, grind =] theorem matrixHammingDist_prependRow_same_tail [DecidableEq α] (u v : List α)
    (hu : u.length = s) (hv : v.length = s) (A : Matrix (Fin h) (Fin s) α) :
    matrixHammingDist (prependRow u hu A) (prependRow v hv A) = wordHammingDist u v := by
  rw [matrixHammingDist_prependRow, matrixHammingDist_self, add_zero]

/-- Frame an `h × s` inner matrix `A` with top row `wTop` and bottom row `wBot`. -/
def borderRows (wTop wBot : List α) (hTop : wTop.length = s) (hBot : wBot.length = s)
    (A : Matrix (Fin h) (Fin s) α) : Matrix (Fin (h + 2)) (Fin s) α :=
  ofRowWords
    (fun i : Fin (h + 2) ↦
      if h0 : i.1 = 0 then wTop
      else if hi : i.1 ≤ h then rowWord A ⟨i.1 - 1, by omega⟩
      else wBot)
    (fun i ↦ by split_ifs with h0 hi <;> [exact hTop; exact length_rowWord A _; exact hBot])

lemma borderRows_def (wTop wBot : List α) (hTop : wTop.length = s) (hBot : wBot.length = s)
    (A : Matrix (Fin h) (Fin s) α) :
    borderRows wTop wBot hTop hBot A =
      ofRowWords
        (fun i : Fin (h + 2) ↦
          if h0 : i.1 = 0 then wTop
          else if hi : i.1 ≤ h then rowWord A ⟨i.1 - 1, by omega⟩
          else wBot)
        (fun i ↦ by
          split_ifs with h0 hi <;> [exact hTop; exact length_rowWord A _; exact hBot]) := by rfl

/-- Remove the first and last rows of an `(h + 2) × s` matrix. -/
def stripBorderRows (M : Matrix (Fin (h + 2)) (Fin s) α) : Matrix (Fin h) (Fin s) α :=
  Matrix.of fun i j ↦ M ⟨i.1 + 1, by omega⟩ j

lemma stripBorderRows_def (M : Matrix (Fin (h + 2)) (Fin s) α) :
    stripBorderRows M = Matrix.of fun i j ↦ M ⟨i.1 + 1, by omega⟩ j := by rfl

@[simp, grind =] theorem rowWord_stripBorderRows (M : Matrix (Fin (h + 2)) (Fin s) α)
    (i : Fin h) : rowWord (stripBorderRows M) i = rowWord M ⟨i.1 + 1, by omega⟩ := by
  rw [stripBorderRows_def, rowWord_def, rowWord_def]; rfl

@[simp, grind =] theorem rowWord_borderRows_zero (wTop wBot : List α)
    (hTop : wTop.length = s) (hBot : wBot.length = s) (A : Matrix (Fin h) (Fin s) α) :
    rowWord (borderRows wTop wBot hTop hBot A) 0 = wTop := by
  rw [borderRows_def, rowWord_ofRowWords]; simp

@[simp, grind =] theorem rowWord_borderRows_last (wTop wBot : List α)
    (hTop : wTop.length = s) (hBot : wBot.length = s) (A : Matrix (Fin h) (Fin s) α) :
    rowWord (borderRows wTop wBot hTop hBot A) ⟨h + 1, by omega⟩ = wBot := by
  rw [borderRows_def, rowWord_ofRowWords]
  have hle : ¬ (h + 1 ≤ h) := by omega
  simp [hle]

@[simp, grind =] theorem rowWord_borderRows_inner (wTop wBot : List α)
    (hTop : wTop.length = s) (hBot : wBot.length = s) (A : Matrix (Fin h) (Fin s) α)
    (i : Fin h) :
    rowWord (borderRows wTop wBot hTop hBot A) ⟨i.1 + 1, by omega⟩ = rowWord A i := by
  rw [borderRows_def, rowWord_ofRowWords]
  have hne : i.1 + 1 ≠ 0 := by omega
  have hle : i.1 + 1 ≤ h := by omega
  simp only [hne, hle, ↓reduceDIte]
  exact congrArg (rowWord A) (Fin.ext (Nat.add_sub_cancel i.1 1))

@[simp, grind =] theorem stripBorderRows_borderRows (wTop wBot : List α)
    (hTop : wTop.length = s) (hBot : wBot.length = s) (A : Matrix (Fin h) (Fin s) α) :
    stripBorderRows (borderRows wTop wBot hTop hBot A) = A :=
  eq_of_forall_rowWord_eq fun i ↦ by rw [rowWord_stripBorderRows, rowWord_borderRows_inner]

theorem borderRows_injective (wTop wBot : List α) (hTop : wTop.length = s)
    (hBot : wBot.length = s) :
    Function.Injective (borderRows wTop wBot hTop hBot (h := h) (α := α)) :=
  Function.LeftInverse.injective (stripBorderRows_borderRows wTop wBot hTop hBot)

/-- Adding shared top and bottom rows `wTop` and `wBot` preserves matrix Hamming distance. -/
@[simp, grind =] theorem matrixHammingDist_borderRows [DecidableEq α] (wTop wBot : List α)
    (hTop : wTop.length = s) (hBot : wBot.length = s) (A B : Matrix (Fin h) (Fin s) α) :
    matrixHammingDist (borderRows wTop wBot hTop hBot A) (borderRows wTop wBot hTop hBot B) =
      matrixHammingDist A B := by
  rw [matrixHammingDist_eq_sum_rows, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
    matrixHammingDist_eq_sum_rows]
  have h0 : hammingDist (borderRows wTop wBot hTop hBot A 0)
      (borderRows wTop wBot hTop hBot B 0) = 0 := by
    rw [← wordHammingDist_rowWord, rowWord_borderRows_zero, rowWord_borderRows_zero,
      wordHammingDist_self]
  have hlast : hammingDist (borderRows wTop wBot hTop hBot A (Fin.last h).succ)
      (borderRows wTop wBot hTop hBot B (Fin.last h).succ) = 0 := by
    rw [← wordHammingDist_rowWord]
    change wordHammingDist (rowWord (borderRows wTop wBot hTop hBot A) ⟨h + 1, by omega⟩)
      (rowWord (borderRows wTop wBot hTop hBot B) ⟨h + 1, by omega⟩) = 0
    rw [rowWord_borderRows_last, rowWord_borderRows_last, wordHammingDist_self]
  rw [h0, zero_add, hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← wordHammingDist_rowWord, ← wordHammingDist_rowWord]
  change wordHammingDist (rowWord (borderRows wTop wBot hTop hBot A) ⟨i.1 + 1, by omega⟩)
    (rowWord (borderRows wTop wBot hTop hBot B) ⟨i.1 + 1, by omega⟩) = _
  rw [rowWord_borderRows_inner, rowWord_borderRows_inner]

/-- Framing inner-row matrices with distinct `wTop, wBot ∈ V` maps `innerRowMatrices` onto
`fixedDimMatrices V wTop wBot (h + 2) s`. -/
theorem image_borderRows_innerRowMatrices {V : Set (List α)} {wTop wBot : List α}
    (hTopV : wTop ∈ V) (hBotV : wBot ∈ V) (hNe : wTop ≠ wBot)
    (hTop : wTop.length = s) (hBot : wBot.length = s) :
    borderRows wTop wBot hTop hBot '' innerRowMatrices V wTop wBot h s =
      fixedDimMatrices V wTop wBot (h + 2) s := by
  ext M; rw [Set.mem_image, mem_fixedDimMatrices_iff]; constructor
  · rintro ⟨A, hA, rfl⟩
    rw [mem_innerRowMatrices_iff] at hA
    refine ⟨by omega, hTopV, hBotV, hNe, rowWord_borderRows_zero wTop wBot hTop hBot A,
      rowWord_borderRows_last wTop wBot hTop hBot A, fun j hj0 hjlast ↦ ?_⟩
    have hj_eq : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hj_eq, rowWord_borderRows_inner wTop wBot hTop hBot A ⟨j.1 - 1, by omega⟩]
    exact hA ⟨j.1 - 1, by omega⟩
  · rintro ⟨_, _, _, _, hM0, hMlast, hMinner⟩
    refine ⟨stripBorderRows M, ?_, eq_of_forall_rowWord_eq fun j ↦ ?_⟩
    · rw [mem_innerRowMatrices_iff]; intro i; rw [rowWord_stripBorderRows]
      exact hMinner ⟨i.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    · by_cases hj0 : j.1 = 0
      · have hjeq : j = 0 := Fin.ext hj0
        rw [hjeq, rowWord_borderRows_zero]
        exact (Fin.zero_eta ▸ hM0).symm
      · by_cases hjlast : j.1 = h + 1
        · have hjeq : j = ⟨h + 1, by omega⟩ := Fin.ext hjlast
          rw [hjeq, rowWord_borderRows_last]; exact hMlast.symm
        · have hjeq : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hjeq, rowWord_borderRows_inner wTop wBot hTop hBot _ ⟨j.1 - 1, by omega⟩,
            rowWord_stripBorderRows]

/-- The finite set of framed `(h + 2) × s` matrices has the same cardinality as the finite set of
`h × s` inner-row matrices. -/
theorem card_fixedDimMatricesFinset_eq_card_innerRowMatricesFinset [DecidableEq α]
    (V : Finset (List α)) (wTop wBot : List α) (h s : ℕ)
    (hTopV : wTop ∈ V) (hBotV : wBot ∈ V) (hNe : wTop ≠ wBot)
    (hlen : ∀ w ∈ V, w.length = s) :
    (fixedDimMatricesFinset V wTop wBot (h + 2) s).card =
      (innerRowMatricesFinset V wTop wBot h s).card := by
  have himg := image_borderRows_innerRowMatrices (h := h) hTopV hBotV hNe
    (hlen wTop hTopV) (hlen wBot hBotV)
  symm
  refine Finset.card_bij (fun A _ ↦ borderRows wTop wBot (hlen wTop hTopV) (hlen wBot hBotV) A)
    (fun A hA ↦ mem_fixedDimMatricesFinset_iff.mpr <| himg ▸ ⟨A,
      mem_innerRowMatricesFinset_iff.mp hA, rfl⟩)
    (fun _ _ _ _ heq ↦ borderRows_injective _ _ _ _ heq) fun M hM ↦ ?_
  rcases himg.symm ▸ mem_fixedDimMatricesFinset_iff.mp hM with ⟨A, hA, rfl⟩
  exact ⟨A, mem_innerRowMatricesFinset_iff.mpr hA, rfl⟩

end InnerRowMatricesAndFraming

section ReflectedGrayCode
variable {s : ℕ} {α : Type*}

/-- Single reflected block of `(h + 1) × s` matrices prepending `w` above `prev` (even `r`) or
`prev.reverse` (odd `r`). -/
def grayCodeBlock {h : ℕ} (w : List α) (hw : w.length = s) (r : ℕ)
    (prev : List (Matrix (Fin h) (Fin s) α)) : List (Matrix (Fin (h + 1)) (Fin s) α) :=
  (if Even r then prev else prev.reverse).map (prependRow w hw)

lemma grayCodeBlock_def {h : ℕ} (w : List α) (hw : w.length = s) (r : ℕ)
    (prev : List (Matrix (Fin h) (Fin s) α)) :
    grayCodeBlock w hw r prev =
      (if Even r then prev else prev.reverse).map (prependRow w hw) := by rfl

@[simp, grind =] theorem length_grayCodeBlock {h : ℕ} (w : List α) (hw : w.length = s) (r : ℕ)
    (prev : List (Matrix (Fin h) (Fin s) α)) :
    (grayCodeBlock w hw r prev).length = prev.length := by
  rw [grayCodeBlock_def, List.length_map]; split_ifs <;> simp

@[simp, grind =] theorem mem_grayCodeBlock_iff {h : ℕ} {w : List α} {hw : w.length = s} {r : ℕ}
    {prev : List (Matrix (Fin h) (Fin s) α)} {M : Matrix (Fin (h + 1)) (Fin s) α} :
    M ∈ grayCodeBlock w hw r prev ↔ ∃ A ∈ prev, prependRow w hw A = M := by
  rw [grayCodeBlock_def, List.mem_map]
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦ by split_ifs <;> simp

private lemma getElem_grayCodeBlock_of_even {h : ℕ} (w : List α) (hw : w.length = s) {r : ℕ}
    (hev : Even r) (prev : List (Matrix (Fin h) (Fin s) α)) {j : ℕ} (hj : j < prev.length) :
    (grayCodeBlock w hw r prev)[j]'(by rw [length_grayCodeBlock]; exact hj) =
      prependRow w hw prev[j] := by
  simp [grayCodeBlock_def, hev]

private lemma getElem_grayCodeBlock_of_not_even {h : ℕ} (w : List α) (hw : w.length = s) {r : ℕ}
    (hodd : ¬ Even r) (prev : List (Matrix (Fin h) (Fin s) α)) {j : ℕ} (hj : j < prev.length) :
    (grayCodeBlock w hw r prev)[j]'(by rw [length_grayCodeBlock]; exact hj) =
      prependRow w hw (prev[prev.length - 1 - j]'(by omega)) := by
  simp [grayCodeBlock_def, hodd]

/-- Recursive reflected matrix Gray code `GN_{h, s}` over a uniform-length word list `words`. -/
def grayCodeInner (words : List (List α)) (hlen : ∀ w ∈ words, w.length = s) :
    ∀ h : ℕ, List (Matrix (Fin h) (Fin s) α)
  | 0 => [Matrix.of fun i _ ↦ i.elim0]
  | h + 1 =>
      (List.finRange words.length).flatMap fun r ↦
        grayCodeBlock words[r.1] (hlen _ (List.getElem_mem r.2)) r.1 (grayCodeInner words hlen h)

lemma grayCodeInner_zero (words : List (List α)) (hlen : ∀ w ∈ words, w.length = s) :
    grayCodeInner words hlen 0 = [Matrix.of fun i _ ↦ i.elim0] := by rfl

lemma grayCodeInner_succ (words : List (List α)) (hlen : ∀ w ∈ words, w.length = s) (h : ℕ) :
    grayCodeInner words hlen (h + 1) =
      (List.finRange words.length).flatMap fun r ↦
        grayCodeBlock words[r.1] (hlen _ (List.getElem_mem r.2)) r.1
          (grayCodeInner words hlen h) := by rfl

private lemma flatMap_const_length {β γ : Type*} (xs : List β) (f : β → List γ) (q : ℕ)
    (hf : ∀ x ∈ xs, (f x).length = q) : (xs.flatMap f).length = xs.length * q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        hf x List.mem_cons_self, ih fun y hy ↦ hf y (List.mem_cons_of_mem x hy)]
      ring

private lemma flatMap_getElem_div_mod {β γ : Type*} {xs : List β} {f : β → List γ} {q : ℕ}
    (hq : 0 < q) (hf : ∀ x ∈ xs, (f x).length = q) {idx : ℕ} (hidx : idx < xs.length * q) :
    (xs.flatMap f)[idx]'(by rw [flatMap_const_length xs f q hf]; exact hidx) =
      (f (xs[idx / q]'(Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx))))[idx % q]'(by
        rw [hf _ (List.getElem_mem _)]; exact Nat.mod_lt idx hq) := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      have hxlen : (f x).length = q := hf x List.mem_cons_self
      by_cases hlt : idx < q
      · rw [List.getElem_append_left (by rw [hxlen]; exact hlt)]
        simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      · have hge : q ≤ idx := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right (by rw [hxlen]; exact hge)]
        simp only [hxlen]
        have hsub : idx - q < xs.length * q := by
          rw [List.length_cons, Nat.succ_mul] at hidx; omega
        rw [ih (fun y hy ↦ hf y (List.mem_cons_of_mem x hy)) hsub]
        have hdiv : idx / q = (idx - q) / q + 1 := by
          conv_lhs => rw [show idx = (idx - q) + q by omega]
          exact Nat.add_div_right (idx - q) hq
        have hmod : (idx - q) % q = idx % q := by
          conv_rhs => rw [show idx = (idx - q) + q by omega]
          exact (Nat.add_mod_right (idx - q) q).symm
        simp [hdiv, hmod]

/-- The reflected matrix Gray code `GN_{h, s}` has length `words.length ^ h`. -/
@[simp, grind =] theorem length_grayCodeInner (words : List (List α))
    (hlen : ∀ w ∈ words, w.length = s) (h : ℕ) :
    (grayCodeInner words hlen h).length = words.length ^ h := by
  induction h with
  | zero => simp [grayCodeInner_zero]
  | succ h ih =>
      rw [grayCodeInner_succ, flatMap_const_length _ _ (words.length ^ h)]
      · rw [List.length_finRange, pow_succ']
      · intro r _; rw [length_grayCodeBlock, ih]

/-- Base case `h = 1`: `grayCodeInner words hlen 1` lists the `1 × s` row matrices `[(w_1), ...]`
directly in the order of `words`. -/
theorem grayCodeInner_one (words : List (List α)) (hlen : ∀ w ∈ words, w.length = s) :
    grayCodeInner words hlen 1 =
      words.attach.map fun ⟨w, hw⟩ ↦ singleRowMatrix w (hlen w hw) := by
  have hlen1 : (grayCodeInner words hlen 1).length = words.length := by
    rw [length_grayCodeInner, pow_one]
  refine List.ext_getElem (by simp [hlen1]) fun i hi₁ _ ↦ ?_
  have hiw : i < words.length := by simpa [hlen1] using hi₁
  rw [List.getElem_map, List.getElem_attach]
  have hget := flatMap_getElem_div_mod (xs := List.finRange words.length)
    (f := fun r ↦ grayCodeBlock words[r.1] (hlen _ (List.getElem_mem r.2)) r.1
      (grayCodeInner words hlen 0))
    (q := 1) (by omega) (fun r _ ↦ by simp [grayCodeInner_zero]) (idx := i) (by simp [hiw])
  simp only [grayCodeInner_succ]; rw [hget]
  simp only [Nat.div_one, Nat.mod_one, List.getElem_finRange, Fin.val_cast, grayCodeBlock_def,
    grayCodeInner_zero, List.reverse_singleton, ite_self, List.map_singleton,
    List.getElem_singleton]
  refine eq_of_forall_rowWord_eq fun k ↦ ?_
  rw [Fin.eq_zero k, rowWord_prependRow_zero, rowWord_singleRowMatrix]

private lemma list_getElem_eq_of_idx_eq {β : Type*} (xs : List β) {i j : ℕ}
    (hi : i < xs.length) (hj : j < xs.length) (hij : i = j) : xs[i]'hi = xs[j]'hj := by
  subst hij; rfl

private lemma grayCodeInner_succ_getElem_block (words : List (List α))
    (hlen : ∀ w ∈ words, w.length = s) (h : ℕ) {r j : ℕ} (hr : r < words.length)
    (hj : j < (grayCodeInner words hlen h).length) :
    (grayCodeInner words hlen (h + 1))[r * (grayCodeInner words hlen h).length + j]'(by
      simp only [length_grayCodeInner, pow_succ'] at hj ⊢
      have hmul : r * words.length ^ h + words.length ^ h ≤ words.length * words.length ^ h := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hr)
      omega) =
      (grayCodeBlock words[r] (hlen _ (List.getElem_mem hr)) r
        (grayCodeInner words hlen h))[j]'(by rw [length_grayCodeBlock]; exact hj) := by
  have hq : 0 < (grayCodeInner words hlen h).length := Nat.zero_lt_of_lt hj
  have hbound : r * (grayCodeInner words hlen h).length + j <
      (List.finRange words.length).length * (grayCodeInner words hlen h).length := by
    rw [List.length_finRange]
    have hmul : r * (grayCodeInner words hlen h).length + (grayCodeInner words hlen h).length ≤
        words.length * (grayCodeInner words hlen h).length := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hr)
    omega
  have hget := flatMap_getElem_div_mod (xs := List.finRange words.length)
    (f := fun x ↦ grayCodeBlock words[x.1] (hlen _ (List.getElem_mem x.2)) x.1
      (grayCodeInner words hlen h))
    hq (fun _ _ ↦ length_grayCodeBlock _ _ _ _) hbound
  have hdiv : (r * (grayCodeInner words hlen h).length + j) /
      (grayCodeInner words hlen h).length = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hj, zero_add]
  have hmod : (r * (grayCodeInner words hlen h).length + j) %
      (grayCodeInner words hlen h).length = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  simp only [grayCodeInner_succ]; rw [hget]
  simp only [hdiv, hmod, List.getElem_finRange, Fin.val_cast]

/-- Nonemptiness of `grayCodeInner words hlen h` whenever `0 < words.length`. -/
theorem grayCodeInner_ne_nil {words : List (List α)} (hlen : ∀ w ∈ words, w.length = s)
    (ht : 0 < words.length) (h : ℕ) : grayCodeInner words hlen h ≠ [] :=
  List.ne_nil_of_length_pos (by rw [length_grayCodeInner]; exact pow_pos ht h)

/-- Parity boundary characterization when `t = words.length` is even: in `GN_{h+1, s}`, the final
`w_t`-block starts at `prependRow w_t _ (prev.getLast _)` and ends at
`prependRow w_t _ (prev.head _)`. -/
theorem lastBlock_endpoints_grayCodeInner_of_even (words : List (List α))
    (hlen : ∀ w ∈ words, w.length = s) (ht : 0 < words.length)
    (heven : Even words.length) (h : ℕ) :
    (grayCodeInner words hlen (h + 1))[(words.length - 1) * words.length ^ h]'(by
      rw [length_grayCodeInner, pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos ht h)) =
      prependRow (words[words.length - 1]'(by omega)) (hlen _ (List.getElem_mem _))
        ((grayCodeInner words hlen h).getLast (grayCodeInner_ne_nil hlen ht h)) ∧
    (grayCodeInner words hlen (h + 1)).getLast (grayCodeInner_ne_nil hlen ht (h + 1)) =
      prependRow (words[words.length - 1]'(by omega)) (hlen _ (List.getElem_mem _))
        ((grayCodeInner words hlen h).head (grayCodeInner_ne_nil hlen ht h)) := by
  have hq : 0 < (grayCodeInner words hlen h).length := by
    rw [length_grayCodeInner]; exact pow_pos ht h
  have hodd : ¬ Even (words.length - 1) := fun ⟨k, hk⟩ ↦ by rcases heven with ⟨m, hm⟩; omega
  have h1 := grayCodeInner_succ_getElem_block words hlen h (r := words.length - 1) (j := 0)
    (by omega) hq
  have h2 := grayCodeInner_succ_getElem_block words hlen h (r := words.length - 1)
    (j := (grayCodeInner words hlen h).length - 1) (by omega) (by omega)
  constructor
  · have hidx0 : (words.length - 1) * words.length ^ h =
        (words.length - 1) * (grayCodeInner words hlen h).length + 0 := by
      rw [length_grayCodeInner, Nat.add_zero]
    rw [list_getElem_eq_of_idx_eq _ _ (by
        rw [← hidx0, length_grayCodeInner, pow_succ']
        exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos ht h)) hidx0,
      h1, getElem_grayCodeBlock_of_not_even _ _ hodd _ hq]
    simp only [Nat.sub_zero, List.getLast_eq_getElem]
  · rw [List.getLast_eq_getElem]
    have hidxL : (grayCodeInner words hlen (h + 1)).length - 1 =
        (words.length - 1) * (grayCodeInner words hlen h).length +
          ((grayCodeInner words hlen h).length - 1) := by
      simp only [length_grayCodeInner, pow_succ']
      have hmul : (words.length - 1) * words.length ^ h + words.length ^ h =
          words.length * words.length ^ h := by
        simpa [Nat.succ_mul] using congrArg (· * words.length ^ h) (Nat.sub_add_cancel ht)
      have hp : 0 < words.length ^ h := pow_pos ht h
      omega
    rw [list_getElem_eq_of_idx_eq _ _ (by
        rw [← hidxL]
        exact Nat.sub_lt (by rw [length_grayCodeInner]; exact pow_pos ht _) Nat.zero_lt_one)
        hidxL,
      h2, getElem_grayCodeBlock_of_not_even _ _ hodd _ (by omega)]
    have hsub : (grayCodeInner words hlen h).length - 1 -
        ((grayCodeInner words hlen h).length - 1) = 0 := Nat.sub_self _
    simp only [hsub, List.head_eq_getElem]

/-- Parity boundary characterization when `t = words.length` is odd: in `GN_{h+1, s}`, the final
`w_t`-block starts at `prependRow w_t _ (prev.head _)` and ends at
`prependRow w_t _ (prev.getLast _)`. -/
theorem lastBlock_endpoints_grayCodeInner_of_odd (words : List (List α))
    (hlen : ∀ w ∈ words, w.length = s) (ht : 0 < words.length)
    (hodd : Odd words.length) (h : ℕ) :
    (grayCodeInner words hlen (h + 1))[(words.length - 1) * words.length ^ h]'(by
      rw [length_grayCodeInner, pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos ht h)) =
      prependRow (words[words.length - 1]'(by omega)) (hlen _ (List.getElem_mem _))
        ((grayCodeInner words hlen h).head (grayCodeInner_ne_nil hlen ht h)) ∧
    (grayCodeInner words hlen (h + 1)).getLast (grayCodeInner_ne_nil hlen ht (h + 1)) =
      prependRow (words[words.length - 1]'(by omega)) (hlen _ (List.getElem_mem _))
        ((grayCodeInner words hlen h).getLast (grayCodeInner_ne_nil hlen ht h)) := by
  have hq : 0 < (grayCodeInner words hlen h).length := by
    rw [length_grayCodeInner]; exact pow_pos ht h
  have hev : Even (words.length - 1) := by rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have h1 := grayCodeInner_succ_getElem_block words hlen h (r := words.length - 1) (j := 0)
    (by omega) hq
  have h2 := grayCodeInner_succ_getElem_block words hlen h (r := words.length - 1)
    (j := (grayCodeInner words hlen h).length - 1) (by omega) (by omega)
  constructor
  · have hidx0 : (words.length - 1) * words.length ^ h =
        (words.length - 1) * (grayCodeInner words hlen h).length + 0 := by
      rw [length_grayCodeInner, Nat.add_zero]
    rw [list_getElem_eq_of_idx_eq _ _ (by
        rw [← hidx0, length_grayCodeInner, pow_succ']
        exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos ht h)) hidx0,
      h1, getElem_grayCodeBlock_of_even _ _ hev _ hq]
    simp only [List.head_eq_getElem]
  · rw [List.getLast_eq_getElem]
    have hidxL : (grayCodeInner words hlen (h + 1)).length - 1 =
        (words.length - 1) * (grayCodeInner words hlen h).length +
          ((grayCodeInner words hlen h).length - 1) := by
      simp only [length_grayCodeInner, pow_succ']
      have hmul : (words.length - 1) * words.length ^ h + words.length ^ h =
          words.length * words.length ^ h := by
        simpa [Nat.succ_mul] using congrArg (· * words.length ^ h) (Nat.sub_add_cancel ht)
      have hp : 0 < words.length ^ h := pow_pos ht h
      omega
    rw [list_getElem_eq_of_idx_eq _ _ (by
        rw [← hidxL]
        exact Nat.sub_lt (by rw [length_grayCodeInner]; exact pow_pos ht _) Nat.zero_lt_one)
        hidxL,
      h2, getElem_grayCodeBlock_of_even _ _ hev _ (by omega)]
    simp only [List.getLast_eq_getElem]

/-- Framed matrix Gray code `GM_{h+2, s}` adding `wTop` and `wBot` to every matrix in
`grayCodeInner words hlen h`. -/
def grayCodeFramed (words : List (List α)) (wTop wBot : List α)
    (hlen : ∀ w ∈ words, w.length = s) (hTop : wTop.length = s) (hBot : wBot.length = s)
    (h : ℕ) : List (Matrix (Fin (h + 2)) (Fin s) α) :=
  (grayCodeInner words hlen h).map (borderRows wTop wBot hTop hBot)

lemma grayCodeFramed_def (words : List (List α)) (wTop wBot : List α)
    (hlen : ∀ w ∈ words, w.length = s) (hTop : wTop.length = s) (hBot : wBot.length = s)
    (h : ℕ) :
    grayCodeFramed words wTop wBot hlen hTop hBot h =
      (grayCodeInner words hlen h).map (borderRows wTop wBot hTop hBot) := by rfl

@[simp, grind =] theorem length_grayCodeFramed (words : List (List α)) (wTop wBot : List α)
    (hlen : ∀ w ∈ words, w.length = s) (hTop : wTop.length = s) (hBot : wBot.length = s)
    (h : ℕ) :
    (grayCodeFramed words wTop wBot hlen hTop hBot h).length = words.length ^ h := by
  rw [grayCodeFramed_def, List.length_map, length_grayCodeInner]

private lemma mem_grayCodeInner_iff (words : List (List α)) (hlen : ∀ w ∈ words, w.length = s) :
    ∀ (h : ℕ) (A : Matrix (Fin h) (Fin s) α),
      A ∈ grayCodeInner words hlen h ↔ ∀ i : Fin h, rowWord A i ∈ words
  | 0, A => by
      rw [grayCodeInner_zero, List.mem_singleton]
      exact ⟨fun _ i ↦ i.elim0, fun _ ↦ Matrix.ext fun i _ ↦ i.elim0⟩
  | h + 1, A => by
      rw [grayCodeInner_succ, List.mem_flatMap]; constructor
      · rintro ⟨r, _, hmem⟩ j
        rcases mem_grayCodeBlock_iff.mp hmem with ⟨B, hB, rfl⟩
        refine Fin.cases ?_ ?_ j
        · rw [rowWord_prependRow_zero]; exact List.getElem_mem r.2
        · intro i; rw [rowWord_prependRow_succ]
          exact (mem_grayCodeInner_iff words hlen h B).mp hB i
      · intro hA
        obtain ⟨idx, hidx, hw_eq⟩ := List.mem_iff_getElem.mp (hA 0)
        let B : Matrix (Fin h) (Fin s) α := Matrix.of fun i c ↦ A i.succ c
        have hB : B ∈ grayCodeInner words hlen h :=
          (mem_grayCodeInner_iff words hlen h B).mpr fun i ↦ hA i.succ
        refine ⟨⟨idx, hidx⟩, List.mem_finRange _, mem_grayCodeBlock_iff.mpr ⟨B, hB, ?_⟩⟩
        refine eq_of_forall_rowWord_eq fun j ↦ Fin.cases ?_ ?_ j
        · rw [rowWord_prependRow_zero]; exact hw_eq
        · intro i; rw [rowWord_prependRow_succ]; rfl

private lemma nodup_grayCodeInner {words : List (List α)} (hlen : ∀ w ∈ words, w.length = s)
    (hnodup : words.Nodup) : ∀ h : ℕ, (grayCodeInner words hlen h).Nodup
  | 0 => by rw [grayCodeInner_zero]; exact List.nodup_singleton _
  | h + 1 => by
      rw [grayCodeInner_succ, List.nodup_flatMap]; refine ⟨fun r _ ↦ ?_, ?_⟩
      · rw [grayCodeBlock_def]
        refine List.Nodup.map (fun _ _ heq ↦ ((prependRow_eq_iff _ _).mp heq).2) ?_
        split_ifs <;> [exact nodup_grayCodeInner hlen hnodup h;
          exact List.nodup_reverse.mpr (nodup_grayCodeInner hlen hnodup h)]
      · refine (List.nodup_finRange words.length).pairwise_of_forall_ne fun r₁ _ r₂ _ hrne ↦ ?_
        dsimp only [Function.onFun]; rw [List.disjoint_left]
        intro M hM₁ hM₂
        rcases mem_grayCodeBlock_iff.mp hM₁ with ⟨A₁, _, rfl⟩
        rcases mem_grayCodeBlock_iff.mp hM₂ with ⟨A₂, _, heq⟩
        exact hrne <| Fin.ext <| (List.Nodup.getElem_inj_iff hnodup).mp
          ((prependRow_eq_iff _ _).mp heq).1.symm

section MainGrayCodeTheorems
variable [DecidableEq α]

private lemma mem_words_iff_of_isWordKGrayCode {k : ℕ} {V : Set (List α)} {words : List (List α)}
    {wTop wBot : List α} (hGray : IsWordKGrayCode k V (words ++ [wTop, wBot])) :
    wTop ∈ V ∧ wBot ∈ V ∧ wTop ≠ wBot ∧ words.Nodup ∧
      ∀ w, w ∈ words ↔ w ∈ V ∧ w ≠ wTop ∧ w ≠ wBot := by
  rcases isWordKGrayCode_iff.mp hGray with ⟨hnodup, hset, _⟩
  rcases List.nodup_append.mp hnodup with ⟨hwNodup, htbNodup, hdisj⟩
  refine ⟨by rw [← hset]; simp, by rw [← hset]; simp, by simpa using htbNodup, hwNodup,
    fun w ↦ ⟨fun hw ↦ ⟨by rw [← hset]; exact List.mem_append_left _ hw,
      hdisj w hw wTop (by simp), hdisj w hw wBot (by simp)⟩, ?_⟩⟩
  rintro ⟨hwV, hnotTop, hnotBot⟩
  rw [← hset] at hwV
  rcases List.mem_append.mp hwV with hw | htail
  · exact hw
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
    rcases htail with rfl | rfl <;> [exact absurd rfl hnotTop; exact absurd rfl hnotBot]

/-- If `GV = words ++ [wTop, wBot]` (`0 < words.length`) is a `k`-Gray code for `V`, then
`grayCodeInner words hlen h` is a `k`-Gray code for `innerRowMatrices V wTop wBot h s`. -/
theorem isMatrixKGrayCode_grayCodeInner {V : Set (List α)} {words : List (List α)}
    {wTop wBot : List α} (k : ℕ) (ht : 0 < words.length)
    (hlen : ∀ w ∈ words, w.length = s)
    (hGray : IsWordKGrayCode k V (words ++ [wTop, wBot])) (h : ℕ) :
    IsMatrixKGrayCode k (innerRowMatrices V wTop wBot h s) (grayCodeInner words hlen h) := by
  obtain ⟨_, _, _, hwNodup, hmemWords⟩ := mem_words_iff_of_isWordKGrayCode hGray
  have hset : ∀ m : ℕ,
      {A | A ∈ grayCodeInner words hlen m} = innerRowMatrices V wTop wBot m s := fun m ↦ by
    ext A
    change A ∈ grayCodeInner words hlen m ↔ A ∈ innerRowMatrices V wTop wBot m s
    rw [mem_grayCodeInner_iff, mem_innerRowMatrices_iff]
    exact forall_congr' fun i ↦ hmemWords (rowWord A i)
  induction h with
  | zero =>
      rw [isMatrixKGrayCode_iff]
      refine ⟨nodup_grayCodeInner hlen hwNodup 0, hset 0, fun i hi ↦ ?_⟩
      rw [length_grayCodeInner, pow_zero] at hi; omega
  | succ h ih =>
      rw [isMatrixKGrayCode_iff] at ih ⊢
      refine ⟨nodup_grayCodeInner hlen hwNodup (h + 1), hset (h + 1), fun idx hidx ↦ ?_⟩
      set prev := grayCodeInner words hlen h
      set q := prev.length
      have hq : 0 < q := by
        change 0 < (grayCodeInner words hlen h).length
        rw [length_grayCodeInner]; exact pow_pos ht h
      have htot : idx + 1 < words.length * q := by
        rwa [length_grayCodeInner, pow_succ', ← length_grayCodeInner] at hidx
      set r := idx / q
      set j := idx % q
      have hj_lt : j < q := Nat.mod_lt idx hq
      have hr_lt : r < words.length :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_succ_lt htot)
      have hidx_eq : idx = r * q + j := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod idx q).symm
      have helem1 : (grayCodeInner words hlen (h + 1))[idx] =
          (grayCodeBlock words[r] (hlen _ (List.getElem_mem hr_lt)) r prev)[j]'(by
            rw [length_grayCodeBlock]; exact hj_lt) := by
        rw [list_getElem_eq_of_idx_eq (grayCodeInner words hlen (h + 1))
          (Nat.lt_of_succ_lt hidx) _ hidx_eq]
        exact grayCodeInner_succ_getElem_block words hlen h hr_lt hj_lt
      by_cases hj1 : j + 1 < q
      · have hidx1 : idx + 1 = r * q + (j + 1) := by omega
        have helem2 : (grayCodeInner words hlen (h + 1))[idx + 1] =
            (grayCodeBlock words[r] (hlen _ (List.getElem_mem hr_lt)) r prev)[j + 1]'(by
              rw [length_grayCodeBlock]; exact hj1) := by
          rw [list_getElem_eq_of_idx_eq (grayCodeInner words hlen (h + 1)) hidx _ hidx1]
          exact grayCodeInner_succ_getElem_block words hlen h hr_lt hj1
        rw [helem1, helem2]
        by_cases hev : Even r
        · rw [getElem_grayCodeBlock_of_even _ _ hev _ hj_lt,
            getElem_grayCodeBlock_of_even _ _ hev _ hj1, matrixHammingDist_prependRow_same_top]
          exact ih.2.2 j hj1
        · rw [getElem_grayCodeBlock_of_not_even _ _ hev _ hj_lt,
            getElem_grayCodeBlock_of_not_even _ _ hev _ hj1,
            matrixHammingDist_prependRow_same_top, matrixHammingDist_comm]
          have hsub : prev.length - 1 - j = (prev.length - 1 - (j + 1)) + 1 := by
            dsimp [q] at hj1; omega
          have heq : prev[prev.length - 1 - j]'(by dsimp [q] at hj_lt; omega) =
              prev[(prev.length - 1 - (j + 1)) + 1]'(by dsimp [q] at hj1; omega) :=
            list_getElem_eq_of_idx_eq prev _ _ hsub
          rw [heq]
          exact ih.2.2 (prev.length - 1 - (j + 1)) (by dsimp [q] at hj1; omega)
      · have hj_eq : j = q - 1 := by omega
        have hidx1 : idx + 1 = (r + 1) * q + 0 := by
          rw [hidx_eq, hj_eq, Nat.add_zero, Nat.succ_mul]; omega
        have hr1_lt : r + 1 < words.length :=
          (Nat.mul_lt_mul_right hq).mp (by omega)
        have helem2 : (grayCodeInner words hlen (h + 1))[idx + 1] =
            (grayCodeBlock words[r + 1] (hlen _ (List.getElem_mem hr1_lt)) (r + 1) prev)[0]'(by
              rw [length_grayCodeBlock]; exact hq) := by
          rw [list_getElem_eq_of_idx_eq (grayCodeInner words hlen (h + 1)) hidx _ hidx1]
          exact grayCodeInner_succ_getElem_block words hlen h hr1_lt hq
        have hStep := ((isWordKGrayCode_iff.mp hGray).2.2 r (by rw [List.length_append]; omega)).2
        rw [List.getElem_append_left hr_lt, List.getElem_append_left hr1_lt] at hStep
        rw [helem1, helem2]
        by_cases hev : Even r
        · have hodd1 : ¬ Even (r + 1) := fun ⟨m, hm⟩ ↦ by rcases hev with ⟨n, hn⟩; omega
          rw [getElem_grayCodeBlock_of_even _ _ hev _ hj_lt,
            getElem_grayCodeBlock_of_not_even _ _ hodd1 _ hq]
          simp only [hj_eq, Nat.sub_zero]
          change 0 < matrixHammingDist (prependRow words[r] _ prev[q - 1])
              (prependRow words[r + 1] _ prev[q - 1]) ∧
            matrixHammingDist (prependRow words[r] _ prev[q - 1])
              (prependRow words[r + 1] _ prev[q - 1]) ≤ k
          rwa [matrixHammingDist_prependRow_same_tail]
        · have hev1 : Even (r + 1) := by
            rcases Nat.even_or_odd r with hE | ⟨n, hn⟩
            · exact absurd hE hev
            · exact ⟨n + 1, by omega⟩
          rw [getElem_grayCodeBlock_of_not_even _ _ hev _ hj_lt,
            getElem_grayCodeBlock_of_even _ _ hev1 _ hq]
          have hsub0 : prev.length - 1 - j = 0 := by dsimp [q] at hj_eq; omega
          simp only [hsub0, matrixHammingDist_prependRow_same_tail]
          exact hStep

/-- Strict `1`-Gray code specialization for `grayCodeInner`. -/
theorem isMatrixGrayCode_grayCodeInner {V : Set (List α)} {words : List (List α)}
    {wTop wBot : List α} (ht : 0 < words.length) (hlen : ∀ w ∈ words, w.length = s)
    (hGray : IsWordGrayCode V (words ++ [wTop, wBot])) (h : ℕ) :
    IsMatrixGrayCode (innerRowMatrices V wTop wBot h s) (grayCodeInner words hlen h) :=
  isMatrixKGrayCode_grayCodeInner 1 ht hlen (isWordGrayCode_iff_isWordKGrayCode_one.mp hGray) h

/-- If `GV = words ++ [wTop, wBot]` (`0 < words.length`) is a `k`-Gray code of length-`s` words
for `V`, then `grayCodeFramed` is a `k`-Gray code for `fixedDimMatrices V wTop wBot (h + 2) s`. -/
theorem isMatrixKGrayCode_grayCodeFramed {V : Set (List α)} {words : List (List α)}
    {wTop wBot : List α} (k : ℕ) (ht : 0 < words.length)
    (hlen : ∀ w ∈ words, w.length = s) (hTop : wTop.length = s) (hBot : wBot.length = s)
    (hGray : IsWordKGrayCode k V (words ++ [wTop, wBot])) (h : ℕ) :
    IsMatrixKGrayCode k (fixedDimMatrices V wTop wBot (h + 2) s)
      (grayCodeFramed words wTop wBot hlen hTop hBot h) := by
  obtain ⟨hTopV, hBotV, hNe, _, _⟩ := mem_words_iff_of_isWordKGrayCode hGray
  rcases isMatrixKGrayCode_iff.mp (isMatrixKGrayCode_grayCodeInner k ht hlen hGray h) with
    ⟨hnodup, hset, hstep⟩
  rw [isMatrixKGrayCode_iff, grayCodeFramed_def]
  refine ⟨hnodup.map (borderRows_injective wTop wBot hTop hBot), ?_, fun i hi ↦ ?_⟩
  · rw [← image_borderRows_innerRowMatrices hTopV hBotV hNe hTop hBot, ← hset]
    ext M; simp [List.mem_map]
  · rw [List.length_map] at hi
    simpa only [List.getElem_map, matrixHammingDist_borderRows] using hstep i hi

/-- Strict `1`-Gray code specialization for `grayCodeFramed`. -/
theorem isMatrixGrayCode_grayCodeFramed {V : Set (List α)} {words : List (List α)}
    {wTop wBot : List α} (ht : 0 < words.length)
    (hlen : ∀ w ∈ words, w.length = s) (hTop : wTop.length = s) (hBot : wBot.length = s)
    (hGray : IsWordGrayCode V (words ++ [wTop, wBot])) (h : ℕ) :
    IsMatrixGrayCode (fixedDimMatrices V wTop wBot (h + 2) s)
      (grayCodeFramed words wTop wBot hlen hTop hBot h) :=
  isMatrixKGrayCode_grayCodeFramed 1 ht hlen hTop hBot
    (isWordGrayCode_iff_isWordKGrayCode_one.mp hGray) h

/-- Full synthesis for `k`-Gray codes: given a non-overlapping length-`s` word set `V` and a
`k`-Gray code `words ++ [wTop, wBot]` for `V` (`0 < words.length`), `grayCodeFramed` is a `k`-Gray
code for `fixedDimMatrices V wTop wBot (h + 2) s` and that matrix slice is strong
non-overlapping. -/
theorem isStrongNonOverlappingSet_and_isMatrixKGrayCode_grayCodeFramed {V : Set (List α)}
    {words : List (List α)} {wTop wBot : List α} (k : ℕ) (ht : 0 < words.length)
    (hlen : ∀ w ∈ words ++ [wTop, wBot], w.length = s)
    (hV : List.IsNonOverlappingSet V)
    (hGray : IsWordKGrayCode k V (words ++ [wTop, wBot])) (h : ℕ) :
    IsMatrixKGrayCode k (fixedDimMatrices V wTop wBot (h + 2) s)
      (grayCodeFramed words wTop wBot
        (fun w hw ↦ hlen w (List.mem_append_left _ hw))
        (hlen wTop (by simp)) (hlen wBot (by simp)) h) ∧
    IsStrongNonOverlappingSet
      {x : Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) α |
        ∃ M ∈ fixedDimMatrices V wTop wBot (h + 2) s, x = ⟨(h + 2, s), M⟩} := by
  refine ⟨isMatrixKGrayCode_grayCodeFramed k ht _ _ _ hGray h, ?_⟩
  have hlenV : ∀ w ∈ V, w.length = s := by
    have hset := (isWordKGrayCode_iff.mp hGray).2.1
    intro w hw; rw [← hset] at hw; exact hlen w hw
  have hbig := isStrongNonOverlappingSet_fixedDimMatrices (T := wTop) (B := wBot) (m := h + 2)
    hV hlenV
  rw [isStrongNonOverlappingSet_iff] at hbig ⊢
  exact ⟨fun x ⟨M, hM, hx⟩ ↦ hbig.1 x (hx ▸ ⟨le_rfl, rfl, hM⟩),
    fun x ⟨M₁, hM₁, hx⟩ y ⟨M₂, hM₂, hy⟩ hne ↦
      hbig.2 x (hx ▸ ⟨le_rfl, rfl, hM₁⟩) y (hy ▸ ⟨le_rfl, rfl, hM₂⟩) hne⟩

/-- Full synthesis for strict `1`-Gray codes: given a non-overlapping length-`s` word set `V` and
a strict `1`-Gray code `words ++ [wTop, wBot]` for `V` (`0 < words.length`), `grayCodeFramed`
lists the `(h + 2) × s` strong non-overlapping matrix slice as a strict `1`-Gray code. -/
theorem isStrongNonOverlappingSet_and_isMatrixGrayCode_grayCodeFramed {V : Set (List α)}
    {words : List (List α)} {wTop wBot : List α} (ht : 0 < words.length)
    (hlen : ∀ w ∈ words ++ [wTop, wBot], w.length = s)
    (hV : List.IsNonOverlappingSet V)
    (hGray : IsWordGrayCode V (words ++ [wTop, wBot])) (h : ℕ) :
    IsMatrixGrayCode (fixedDimMatrices V wTop wBot (h + 2) s)
      (grayCodeFramed words wTop wBot
        (fun w hw ↦ hlen w (List.mem_append_left _ hw))
        (hlen wTop (by simp)) (hlen wBot (by simp)) h) ∧
    IsStrongNonOverlappingSet
      {x : Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) α |
        ∃ M ∈ fixedDimMatrices V wTop wBot (h + 2) s, x = ⟨(h + 2, s), M⟩} :=
  isStrongNonOverlappingSet_and_isMatrixKGrayCode_grayCodeFramed 1 ht hlen hV
    (isWordGrayCode_iff_isWordKGrayCode_one.mp hGray) h

end MainGrayCodeTheorems

end ReflectedGrayCode

section IntendedDomainWitness

/-- Quaternary non-overlapping length-`3` word set `{[1, 1, 0], [2, 1, 0], [3, 1, 0], [3, 2, 0]}`
witnessing joint satisfiability of the non-overlapping word Gray code hypotheses. -/
def quaternaryNonOverlappingFinset : Finset (List (Fin 4)) :=
  {[1, 1, 0], [2, 1, 0], [3, 1, 0], [3, 2, 0]}

/-- Strict `1`-Gray code ordering `[[2, 1, 0], [1, 1, 0], [3, 1, 0], [3, 2, 0]]` of
`quaternaryNonOverlappingFinset`. -/
def quaternaryWordGrayCode : List (List (Fin 4)) :=
  [[2, 1, 0], [1, 1, 0], [3, 1, 0], [3, 2, 0]]

private lemma isWordGrayCode_quaternary :
    IsWordGrayCode (quaternaryNonOverlappingFinset : Set (List (Fin 4)))
      quaternaryWordGrayCode := by
  rw [isWordGrayCode_def]
  refine ⟨by decide, ?_⟩
  ext w; simp [quaternaryNonOverlappingFinset, quaternaryWordGrayCode, or_comm, or_left_comm]

/-- Intended-domain joint-satisfiability witness: on `quaternaryNonOverlappingFinset` ordered as
`[[2, 1, 0], [1, 1, 0], [3, 1, 0], [3, 2, 0]]`, for every `h : ℕ` the framed construction
`grayCodeFramed` produces a strict `1`-Gray code of `2 ^ h` strong non-overlapping `(h + 2) × 3`
matrices. -/
theorem quaternary_grayCodeFramed_witness :
    let V : Set (List (Fin 4)) := (quaternaryNonOverlappingFinset : Set (List (Fin 4)))
    let words : List (List (Fin 4)) := [[2, 1, 0], [1, 1, 0]]
    let wTop : List (Fin 4) := [3, 1, 0]
    let wBot : List (Fin 4) := [3, 2, 0]
    List.IsNonOverlappingSet V ∧
    IsWordGrayCode V (words ++ [wTop, wBot]) ∧
    ∀ h : ℕ,
      (grayCodeFramed words wTop wBot (by decide) rfl rfl h).length = 2 ^ h ∧
      IsMatrixGrayCode (fixedDimMatrices V wTop wBot (h + 2) 3)
        (grayCodeFramed words wTop wBot (by decide) rfl rfl h) ∧
      IsStrongNonOverlappingSet
        {x : Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) (Fin 4) |
          ∃ M ∈ fixedDimMatrices V wTop wBot (h + 2) 3, x = ⟨(h + 2, 3), M⟩} := by
  have hnon : List.IsNonOverlappingSet
      (quaternaryNonOverlappingFinset : Set (List (Fin 4))) := by decide
  refine ⟨hnon, isWordGrayCode_quaternary, fun h ↦ ?_⟩
  have hmain := isStrongNonOverlappingSet_and_isMatrixGrayCode_grayCodeFramed
    (V := (quaternaryNonOverlappingFinset : Set (List (Fin 4))))
    (words := [[2, 1, 0], [1, 1, 0]]) (wTop := [3, 1, 0]) (wBot := [3, 2, 0]) (s := 3)
    (by decide) (by decide) hnon isWordGrayCode_quaternary h
  exact ⟨by rw [length_grayCodeFramed]; rfl, hmain.1, hmain.2⟩

/-- Counterexample showing that choosing an arbitrary pair of words from a strict `1`-Gray code
`GV^s` (rather than the trailing pair `w_{t+1}, w_{t+2}` or a prefix-Gray-code-preserving pair)
does not in general preserve the Gray code property: removing `[2, 1, 0]` and `[3, 1, 0]` from
`quaternaryWordGrayCode` leaves `{[1, 1, 0], [3, 2, 0]}` at Hamming distance `2`, so
`fixedDimMatrices` for `h + 2 = 3` admits no strict `1`-Gray code. -/
theorem not_exists_isMatrixGrayCode_quaternary_bad_pair :
    let V : Set (List (Fin 4)) := (quaternaryNonOverlappingFinset : Set (List (Fin 4)))
    let wTop : List (Fin 4) := [2, 1, 0]
    let wBot : List (Fin 4) := [3, 1, 0]
    List.IsNonOverlappingSet V ∧
    IsWordGrayCode V quaternaryWordGrayCode ∧
    wTop ∈ quaternaryWordGrayCode ∧ wBot ∈ quaternaryWordGrayCode ∧ wTop ≠ wBot ∧
    ¬ ∃ L : List (Matrix (Fin 3) (Fin 3) (Fin 4)),
      IsMatrixGrayCode (fixedDimMatrices V wTop wBot 3 3) L := by
  let V : Set (List (Fin 4)) := (quaternaryNonOverlappingFinset : Set (List (Fin 4)))
  let wTop : List (Fin 4) := [2, 1, 0]
  let wBot : List (Fin 4) := [3, 1, 0]
  have hnon : List.IsNonOverlappingSet V := by decide
  refine ⟨hnon, isWordGrayCode_quaternary, by simp [quaternaryWordGrayCode],
    by simp [quaternaryWordGrayCode], by decide, ?_⟩
  rintro ⟨L, hL⟩
  rcases isMatrixGrayCode_iff.mp hL with ⟨hnodup, hset, hstep⟩
  let M₁ : Matrix (Fin 3) (Fin 3) (Fin 4) := Matrix.of ![![2, 1, 0], ![1, 1, 0], ![3, 1, 0]]
  let M₂ : Matrix (Fin 3) (Fin 3) (Fin 4) := Matrix.of ![![2, 1, 0], ![3, 2, 0], ![3, 1, 0]]
  have hfinset : fixedDimMatricesFinset quaternaryNonOverlappingFinset wTop wBot 3 3 =
      {M₁, M₂} := by decide
  have hM₁_L : M₁ ∈ L := by
    have hmem : M₁ ∈ fixedDimMatrices V wTop wBot 3 3 :=
      mem_fixedDimMatricesFinset_iff.mp (by rw [hfinset]; simp)
    rwa [← hset] at hmem
  have hM₂_L : M₂ ∈ L := by
    have hmem : M₂ ∈ fixedDimMatrices V wTop wBot 3 3 :=
      mem_fixedDimMatricesFinset_iff.mp (by rw [hfinset]; simp)
    rwa [← hset] at hmem
  have hM_ne : M₁ ≠ M₂ := by decide
  have hlen : 2 ≤ L.length := by
    have hsub : ({M₁, M₂} : Finset (Matrix (Fin 3) (Fin 3) (Fin 4))) ⊆ L.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
    have hcard := (Finset.card_le_card hsub).trans (List.toFinset_card_le L)
    rwa [Finset.card_pair hM_ne] at hcard
  have hsub_all : ∀ M ∈ L, M = M₁ ∨ M = M₂ := by
    intro M hM
    have hmem : M ∈ fixedDimMatricesFinset quaternaryNonOverlappingFinset wTop wBot 3 3 :=
      mem_fixedDimMatricesFinset_iff.mpr (hset ▸ hM)
    rw [hfinset, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem
  have h01_ne : L[0] ≠ L[1] := hnodup.getElem_inj_iff.not.mpr (by omega)
  have hpair : (L[0] = M₁ ∧ L[1] = M₂) ∨ (L[0] = M₂ ∧ L[1] = M₁) := by
    rcases hsub_all L[0] (List.getElem_mem _) with h0 | h0 <;>
      rcases hsub_all L[1] (List.getElem_mem _) with h1 | h1
    · exact absurd (h0.trans h1.symm) h01_ne
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
    · exact absurd (h0.trans h1.symm) h01_ne
  have hdist1 := hstep 0 (by omega)
  have hdist2 : matrixHammingDist M₁ M₂ ≠ 1 := by decide
  rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1] at hdist1
    exact hdist2 hdist1
  · rw [h0, h1, matrixHammingDist_comm] at hdist1
    exact hdist2 hdist1

end IntendedDomainWitness

end Papers.arxiv_2204_09365
