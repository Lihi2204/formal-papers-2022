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

public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Fin.Basic
import Mathlib.Data.List.Nodup

/-!
# Core Definitions for Parallel Suffix Sort via Polynomial Factorization

Core definitions and abstraction-preserving equation API for Kunal Chowdhury,
*"Designing a parallel suffix sort"* (`arXiv:2210.01475`,
`paper.md`).

## Main definitions

* `Papers.arxiv_2210_01475.sortedAlphabet`, `charRank`, `rankEncode`:
  distinct sorted alphabet extraction and rank encoding `x^0, x^1, ...` (Sections 2 & 5).
* `Papers.arxiv_2210_01475.RleTerm`, `rleEncode`, `rleDecode`, `IsCanonicalRle`,
  `paperPolyLt`, `rleLexLt`: run-length polynomial representation, the source's literal
  comparison rule, and its repaired lexicographic counterpart (Section 2).
* `Papers.arxiv_2210_01475.PolyFactor`, `PolyFactor.IsValid`, `factorize`, `polyDecode`,
  `bucketKey`, `leadingCoeff`, `factorResidue`, `residueString`, `quotientTail`,
  `leadingFactorLen`: factorization into maximal strictly increasing and repeated-character
  factors (Section 2.1).
* `Papers.arxiv_2210_01475.leftDiv`, `bucketEntryLt`, `naiveBucketEntryLt`,
  `distinctBuckets`, `bucketIndices`, `bucketSuffixSort`, `naiveBucketSuffixSort`:
  left-division and bucket-based suffix sorting targeting
  `Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray` (Section 3 & Proposition 3.1).
* `Papers.arxiv_2210_01475.paperStackQueueFactorize`, `stackQueueFactorize`:
  literal and repaired two-stack + queue polynomial generation algorithms (Section 5).
* `Papers.arxiv_2210_01475.encodeKey32`, `encodeFactor32`, `decodeFactor32`, `PolyBuffer`,
  `encodePolyBuffer`, `AllRunsFit6Bit`, `xorDivide`, `IsPerfectXorDivision`, `rightmostSetBit`,
  `firstDiffIdx`, `paperBitCmpLt`, `repairedMaskLt`, `repairedBufferLt`: 32-bit factor
  bitmask/coefficient encoding, XOR division, and bitwise comparison (Section 6).
-/

public section

namespace Papers.arxiv_2210_01475

section AlphabetCompression

variable {α : Type*} [LinearOrder α]

/-- The distinct characters occurring in `s`, sorted in strictly increasing order
(Section 2 and Section 5 Step 1, assigning terms `1, x, x^2, ...`). -/
def sortedAlphabet (s : List α) : List α :=
  s.dedup.mergeSort (fun a b ↦ decide (a ≤ b))

/-- The 0-based degree (exponent of `x`) assigned to character `c` relative to `s`. -/
def charRank (s : List α) (c : α) : ℕ :=
  (sortedAlphabet s).idxOf c

/-- Replace every character of `w` by its 0-based alphabet rank in `sortedAlphabet s`. -/
def rankEncode (s w : List α) : List ℕ :=
  w.map (charRank s)

/-- Membership in `sortedAlphabet s` agrees with membership in `s`. -/
theorem mem_sortedAlphabet (s : List α) {c : α} : c ∈ sortedAlphabet s ↔ c ∈ s := by
  rw [sortedAlphabet, (List.mergeSort_perm _ _).mem_iff, List.mem_dedup]

/-- `sortedAlphabet s` contains no duplicate characters. -/
theorem sortedAlphabet_nodup (s : List α) : (sortedAlphabet s).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup s)

/-- `sortedAlphabet s` is strictly increasing. -/
theorem sortedAlphabet_pairwise_lt (s : List α) : (sortedAlphabet s).Pairwise (· < ·) := by
  have hle : (sortedAlphabet s).Pairwise (fun a b ↦ decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (l := s.dedup) (le := fun a b ↦ decide (a ≤ b))
      (fun _ _ _ hab hbc ↦
        decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b ↦ by simp [le_total a b])
  exact (hle.and (sortedAlphabet_nodup s)).imp fun ⟨hab, hne⟩ ↦
    lt_of_le_of_ne (of_decide_eq_true hab) hne

/-- The rank of any character in `s` is strictly smaller than `(sortedAlphabet s).length`. -/
theorem charRank_lt_length (s : List α) {c : α} (hc : c ∈ s) :
    charRank s c < (sortedAlphabet s).length :=
  List.idxOf_lt_length_of_mem ((mem_sortedAlphabet s).mpr hc)

/-- Indexing `sortedAlphabet s` at `charRank s c` recovers `c`. -/
theorem getElem_sortedAlphabet_charRank (s : List α) {c : α} (hc : c ∈ s) :
    (sortedAlphabet s)[charRank s c]'(charRank_lt_length s hc) = c :=
  List.getElem_idxOf (charRank_lt_length s hc)

/-- `charRank s` strictly preserves order on characters appearing in `s`. -/
theorem charRank_lt_iff (s : List α) {a b : α} (ha : a ∈ s) (hb : b ∈ s) :
    charRank s a < charRank s b ↔ a < b := by
  have hpa := sortedAlphabet_pairwise_lt s
  have ha' := charRank_lt_length s ha
  have hb' := charRank_lt_length s hb
  have hga := getElem_sortedAlphabet_charRank s ha
  have hgb := getElem_sortedAlphabet_charRank s hb
  constructor
  · intro hlt
    have := List.pairwise_iff_getElem.mp hpa (charRank s a) (charRank s b) ha' hb' hlt
    rwa [hga, hgb] at this
  · intro hlt
    by_contra hge
    have hle : charRank s b ≤ charRank s a := Nat.le_of_not_lt hge
    rcases hle.eq_or_lt with heq | hgt
    · have : b = a := by rw [← hgb, ← hga]; congr 1
      exact lt_irrefl a (this ▸ hlt)
    · have hba := List.pairwise_iff_getElem.mp hpa (charRank s b) (charRank s a) hb' ha' hgt
      rw [hga, hgb] at hba
      exact lt_asymm hlt hba

/-- `charRank s` is injective on characters appearing in `s`. -/
theorem charRank_eq_iff (s : List α) {a b : α} (ha : a ∈ s) (hb : b ∈ s) :
    charRank s a = charRank s b ↔ a = b := by
  constructor
  · intro h
    have hga := getElem_sortedAlphabet_charRank s ha
    have hgb := getElem_sortedAlphabet_charRank s hb
    rw [← hga, ← hgb]
    congr 1
  · intro h; subst h; rfl

@[simp]
theorem rankEncode_nil (s : List α) : rankEncode s [] = [] := by
  rw [rankEncode]; rfl

@[simp]
theorem rankEncode_cons (s : List α) (c : α) (w : List α) :
    rankEncode s (c :: w) = charRank s c :: rankEncode s w := by
  rw [rankEncode]; rfl

/-- Rank encoding commutes with taking suffixes via `List.drop`. -/
theorem rankEncode_drop (s w : List α) (i : ℕ) :
    (rankEncode s w).drop i = rankEncode s (w.drop i) := by
  rw [rankEncode, rankEncode, List.map_drop]

/-- Rank encoding preserves string length. -/
theorem length_rankEncode (s w : List α) : (rankEncode s w).length = w.length := by
  rw [rankEncode, List.length_map]

end AlphabetCompression

section RlePolynomial

variable {α : Type*}

/-- A single run-length polynomial term `coeff * x^degree` (Section 2). -/
@[ext]
structure RleTerm (α : Type*) where
  /-- The exponent (character) of the term. -/
  degree : α
  /-- The consecutive multiplicity (coefficient) of the term. -/
  coeff : ℕ
deriving DecidableEq, Repr

/-- Decode a run-length polynomial back into its underlying string by concatenation. -/
def rleDecode : List (RleTerm α) → List α
  | [] => []
  | t :: ts => List.replicate t.coeff t.degree ++ rleDecode ts

@[simp]
theorem rleDecode_nil : rleDecode ([] : List (RleTerm α)) = [] := by
  rw [rleDecode]

@[simp]
theorem rleDecode_cons (t : RleTerm α) (ts : List (RleTerm α)) :
    rleDecode (t :: ts) = List.replicate t.coeff t.degree ++ rleDecode ts := by
  rw [rleDecode]

/-- Decoding a concatenated run-length polynomial equals concatenating decoded strings. -/
theorem rleDecode_append (p q : List (RleTerm α)) :
    rleDecode (p ++ q) = rleDecode p ++ rleDecode q := by
  induction p with
  | nil => simp
  | cons t ts ih => simp [ih, List.append_assoc]

/-- Canonical invariant for a run-length polynomial: all coefficients are positive and
consecutive terms have distinct degrees. -/
def IsCanonicalRle (p : List (RleTerm α)) : Prop :=
  (∀ t ∈ p, 1 ≤ t.coeff) ∧ p.IsChain (fun a b ↦ a.degree ≠ b.degree)

/-- Characterization of `IsCanonicalRle`. -/
theorem isCanonicalRle_iff (p : List (RleTerm α)) :
    IsCanonicalRle p ↔ (∀ t ∈ p, 1 ≤ t.coeff) ∧ p.IsChain (fun a b ↦ a.degree ≠ b.degree) :=
  Iff.rfl

/-- Encode a string into its canonical run-length polynomial (Section 2). -/
def rleEncode [DecidableEq α] : List α → List (RleTerm α)
  | [] => []
  | c :: cs =>
    match rleEncode cs with
    | [] => [⟨c, 1⟩]
    | t :: ts =>
      if c = t.degree then ⟨c, t.coeff + 1⟩ :: ts
      else ⟨c, 1⟩ :: t :: ts

@[simp]
theorem rleEncode_nil [DecidableEq α] : rleEncode ([] : List α) = [] := by
  rw [rleEncode]

/-- Recursive equation for `rleEncode` on a nonempty list. -/
theorem rleEncode_cons [DecidableEq α] (c : α) (cs : List α) :
    rleEncode (c :: cs) =
      match rleEncode cs with
      | [] => [⟨c, 1⟩]
      | t :: ts =>
        if c = t.degree then ⟨c, t.coeff + 1⟩ :: ts
        else ⟨c, 1⟩ :: t :: ts := by
  rw [rleEncode]; cases rleEncode cs <;> rfl

/-- The literal polynomial comparison rule stated in Section 2 (`paper.md:31-41`): at the first
differing term, compare degrees if unequal, else compare coefficients directly (`c_a < c_b`). -/
def paperPolyLt [LinearOrder α] : List (RleTerm α) → List (RleTerm α) → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs =>
    if a.degree ≠ b.degree then a.degree < b.degree
    else if a.coeff ≠ b.coeff then a.coeff < b.coeff
    else paperPolyLt as bs

@[simp]
theorem paperPolyLt_nil_nil [LinearOrder α] :
    paperPolyLt ([] : List (RleTerm α)) [] ↔ False := by
  rw [paperPolyLt]

@[simp]
theorem paperPolyLt_nil_cons [LinearOrder α] (b : RleTerm α) (bs : List (RleTerm α)) :
    paperPolyLt [] (b :: bs) ↔ True := by
  rw [paperPolyLt]

@[simp]
theorem paperPolyLt_cons_nil [LinearOrder α] (a : RleTerm α) (as : List (RleTerm α)) :
    paperPolyLt (a :: as) [] ↔ False := by
  rw [paperPolyLt]

/-- Recursive step of `paperPolyLt`. -/
theorem paperPolyLt_cons_cons [LinearOrder α] (a b : RleTerm α) (as bs : List (RleTerm α)) :
    paperPolyLt (a :: as) (b :: bs) ↔
      if a.degree ≠ b.degree then a.degree < b.degree
      else if a.coeff ≠ b.coeff then a.coeff < b.coeff
      else paperPolyLt as bs := by
  rw [paperPolyLt]

instance instDecidablePaperPolyLt [LinearOrder α] (p q : List (RleTerm α)) :
    Decidable (paperPolyLt p q) := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact decidable_of_iff False paperPolyLt_nil_nil.symm
    | cons b bs => exact decidable_of_iff True (paperPolyLt_nil_cons b bs).symm
  | cons a as ih =>
    cases q with
    | nil => exact decidable_of_iff False (paperPolyLt_cons_nil a as).symm
    | cons b bs =>
      have := ih bs
      exact decidable_of_iff _ (paperPolyLt_cons_cons a b as bs).symm

/-- The exact repaired comparison on canonical run-length polynomials matching lexicographic
string order: when degrees agree and coefficients differ, the shorter run is compared using
its next character against the shared degree. -/
def rleLexLt [LinearOrder α] : List (RleTerm α) → List (RleTerm α) → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs =>
    if a.degree ≠ b.degree then a.degree < b.degree
    else if a.coeff = b.coeff then rleLexLt as bs
    else if a.coeff < b.coeff then
      match as with
      | [] => True
      | a' :: _ => a'.degree < a.degree
    else
      match bs with
      | [] => False
      | b' :: _ => a.degree < b'.degree

@[simp]
theorem rleLexLt_nil_nil [LinearOrder α] :
    rleLexLt ([] : List (RleTerm α)) [] ↔ False := by
  rw [rleLexLt]

@[simp]
theorem rleLexLt_nil_cons [LinearOrder α] (b : RleTerm α) (bs : List (RleTerm α)) :
    rleLexLt [] (b :: bs) ↔ True := by
  rw [rleLexLt]

@[simp]
theorem rleLexLt_cons_nil [LinearOrder α] (a : RleTerm α) (as : List (RleTerm α)) :
    rleLexLt (a :: as) [] ↔ False := by
  rw [rleLexLt]

/-- Recursive step of `rleLexLt`. -/
theorem rleLexLt_cons_cons [LinearOrder α] (a b : RleTerm α) (as bs : List (RleTerm α)) :
    rleLexLt (a :: as) (b :: bs) ↔
      if a.degree ≠ b.degree then a.degree < b.degree
      else if a.coeff = b.coeff then rleLexLt as bs
      else if a.coeff < b.coeff then
        match as with
        | [] => True
        | a' :: _ => a'.degree < a.degree
      else
        match bs with
        | [] => False
        | b' :: _ => a.degree < b'.degree := by
  rw [rleLexLt.eq_def]; rfl

instance instDecidableRleLexLt [LinearOrder α] (p q : List (RleTerm α)) :
    Decidable (rleLexLt p q) := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact decidable_of_iff False rleLexLt_nil_nil.symm
    | cons b bs => exact decidable_of_iff True (rleLexLt_nil_cons b bs).symm
  | cons a as ih =>
    cases q with
    | nil => exact decidable_of_iff False (rleLexLt_cons_nil a as).symm
    | cons b bs =>
      have hih : Decidable (rleLexLt as bs) := ih bs
      refine @decidable_of_iff _ _ (rleLexLt_cons_cons a b as bs).symm ?_
      split_ifs
      · infer_instance
      · exact hih
      · cases as <;> infer_instance
      · cases bs <;> infer_instance

end RlePolynomial

section Factorization

variable {α : Type*}

/-- A polynomial factor in the sense of Section 2.1: either a strictly increasing sequence
`key` with `coeff = 1`, or a singleton `[c]` with multiplicity `coeff ≥ 2`. -/
@[ext]
structure PolyFactor (α : Type*) where
  /-- The strictly increasing character sequence serving as the factor's bucket key. -/
  key : List α
  /-- The multiplicity (1 for strictly increasing factors, `≥ 2` for repeated-char factors). -/
  coeff : ℕ
deriving DecidableEq, Repr

/-- Validity invariant for a Section 2.1 polynomial factor. -/
def PolyFactor.IsValid [LinearOrder α] (f : PolyFactor α) : Prop :=
  f.key ≠ [] ∧ f.key.Pairwise (· < ·) ∧ 1 ≤ f.coeff ∧ (1 < f.coeff → f.key.length = 1)

/-- Characterization of `PolyFactor.IsValid`. -/
theorem PolyFactor.isValid_iff [LinearOrder α] (f : PolyFactor α) :
    f.IsValid ↔
      f.key ≠ [] ∧ f.key.Pairwise (· < ·) ∧ 1 ≤ f.coeff ∧ (1 < f.coeff → f.key.length = 1) :=
  Iff.rfl

/-- Decode a single polynomial factor back to its character list. For a strictly increasing
factor (`coeff = 1`) this is `key`; for a repeated factor (`key = [c]`, `coeff = m`) this is
`List.replicate m c`. -/
def PolyFactor.decode (f : PolyFactor α) : List α :=
  (List.replicate f.coeff f.key).flatten

/-- Decoding a factor with coefficient 1 returns its `key`. -/
theorem PolyFactor.decode_coeff_one (k : List α) :
    (PolyFactor.mk k 1).decode = k := by
  simp [PolyFactor.decode]

/-- Decoding a singleton-key factor returns `List.replicate m c`. -/
theorem PolyFactor.decode_singleton (c : α) (m : ℕ) :
    (PolyFactor.mk [c] m).decode = List.replicate m c := by
  induction m with
  | zero => rw [PolyFactor.decode]; rfl
  | succ m ih =>
    rw [PolyFactor.decode] at ih ⊢
    simp [List.replicate_succ, ih]

/-- Decoded length of a factor equals `coeff * key.length`. -/
theorem PolyFactor.length_decode (f : PolyFactor α) :
    f.decode.length = f.coeff * f.key.length := by
  rw [PolyFactor.decode]
  induction f.coeff with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
    omega

/-- Decode a factorized polynomial by non-commutative concatenation of its factors. -/
def polyDecode (p : List (PolyFactor α)) : List α :=
  (p.map PolyFactor.decode).flatten

@[simp]
theorem polyDecode_nil : polyDecode ([] : List (PolyFactor α)) = [] := by
  rw [polyDecode]; rfl

@[simp]
theorem polyDecode_cons (f : PolyFactor α) (fs : List (PolyFactor α)) :
    polyDecode (f :: fs) = f.decode ++ polyDecode fs := by
  rw [polyDecode, polyDecode]; rfl

/-- Decoding a concatenation of factor lists equals concatenating their decoded strings. -/
theorem polyDecode_append (p q : List (PolyFactor α)) :
    polyDecode (p ++ q) = polyDecode p ++ polyDecode q := by
  rw [polyDecode, polyDecode, polyDecode, List.map_append, List.flatten_append]

section GreedyFactorize

variable [LinearOrder α]

/-- Consume the maximal leading run equal to `c`, returning `(count, rest)`. -/
def takeEqRun (c : α) : List α → ℕ × List α
  | [] => (0, [])
  | x :: xs =>
    if x = c then
      let r := takeEqRun c xs
      (r.1 + 1, r.2)
    else (0, x :: xs)

/-- Consume the maximal strictly increasing continuation after `prev`, returning `(inc, rest)`. -/
def takeIncRun (prev : α) : List α → List α × List α
  | [] => ([], [])
  | x :: xs =>
    if prev < x then
      let r := takeIncRun x xs
      (x :: r.1, r.2)
    else ([], x :: xs)

@[simp]
theorem takeEqRun_nil (c : α) : takeEqRun c [] = (0, []) := by
  rw [takeEqRun]

/-- Step of `takeEqRun` on a matching character. -/
theorem takeEqRun_cons_eq (c : α) (xs : List α) :
    takeEqRun c (c :: xs) = ((takeEqRun c xs).1 + 1, (takeEqRun c xs).2) := by
  rw [takeEqRun]; simp

/-- Step of `takeEqRun` on a non-matching character. -/
theorem takeEqRun_cons_ne {c x : α} (h : x ≠ c) (xs : List α) :
    takeEqRun c (x :: xs) = (0, x :: xs) := by
  rw [takeEqRun]; simp [h]

@[simp]
theorem takeIncRun_nil (prev : α) : takeIncRun prev [] = ([], []) := by
  rw [takeIncRun]

/-- Step of `takeIncRun` on a strictly larger character. -/
theorem takeIncRun_cons_lt {prev x : α} (h : prev < x) (xs : List α) :
    takeIncRun prev (x :: xs) = (x :: (takeIncRun x xs).1, (takeIncRun x xs).2) := by
  rw [takeIncRun]; simp [h]

/-- Step of `takeIncRun` when strict increase stops. -/
theorem takeIncRun_cons_not_lt {prev x : α} (h : ¬ prev < x) (xs : List α) :
    takeIncRun prev (x :: xs) = ([], x :: xs) := by
  rw [takeIncRun]; simp [h]

/-- The remainder of `takeEqRun` is no longer than the input list. -/
theorem takeEqRun_snd_length_le (c : α) (l : List α) :
    (takeEqRun c l).2.length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = c
    · subst hx
      rw [takeEqRun_cons_eq]
      simp only [List.length_cons]
      omega
    · rw [takeEqRun_cons_ne hx]

/-- The remainder of `takeIncRun` is no longer than the input list. -/
theorem takeIncRun_snd_length_le (prev : α) (l : List α) :
    (takeIncRun prev l).2.length ≤ l.length := by
  induction l generalizing prev with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : prev < x
    · rw [takeIncRun_cons_lt hx]
      have := ih x
      simp only [List.length_cons]
      omega
    · rw [takeIncRun_cons_not_lt hx]

/-- Greedy Section 2.1 factorization matching Tables 1.1, 2.1, and 3.1:
a leading run of `≥ 2` identical characters becomes a repeated factor `⟨[c], m⟩`, while a
non-repeating start becomes the maximal strictly increasing factor `⟨c :: inc, 1⟩`. -/
def factorize : List α → List (PolyFactor α)
  | [] => []
  | [c] => [⟨[c], 1⟩]
  | c :: d :: rest =>
    if c = d then
      let r := takeEqRun c rest
      ⟨[c], r.1 + 2⟩ :: factorize r.2
    else if c < d then
      let r := takeIncRun d rest
      ⟨c :: d :: r.1, 1⟩ :: factorize r.2
    else
      ⟨[c], 1⟩ :: factorize (d :: rest)
termination_by l => l.length
decreasing_by
  · have := takeEqRun_snd_length_le c rest
    simp only [List.length_cons]
    omega
  · have := takeIncRun_snd_length_le d rest
    simp only [List.length_cons]
    omega
  · simp only [List.length_cons]
    omega

@[simp]
theorem factorize_nil : factorize ([] : List α) = [] := by
  rw [factorize]

@[simp]
theorem factorize_singleton (c : α) : factorize [c] = [⟨[c], 1⟩] := by
  rw [factorize]

/-- Greedy factorization when the first two characters are equal. -/
theorem factorize_cons_cons_eq (c : α) (rest : List α) :
    factorize (c :: c :: rest) =
      ⟨[c], (takeEqRun c rest).1 + 2⟩ :: factorize (takeEqRun c rest).2 := by
  rw [factorize]; simp

/-- Greedy factorization when the first two characters strictly increase. -/
theorem factorize_cons_cons_lt {c d : α} (h : c < d) (rest : List α) :
    factorize (c :: d :: rest) =
      ⟨c :: d :: (takeIncRun d rest).1, 1⟩ :: factorize (takeIncRun d rest).2 := by
  rw [factorize]; simp [ne_of_lt h, h]

/-- Greedy factorization when the first two characters strictly decrease. -/
theorem factorize_cons_cons_gt {c d : α} (h : d < c) (rest : List α) :
    factorize (c :: d :: rest) = ⟨[c], 1⟩ :: factorize (d :: rest) := by
  rw [factorize]; simp [ne_of_gt h, not_lt_of_gt h]

/-- The leading bucket key of a string (the `key` of its first factor, or `[]` if empty). -/
def bucketKey (s : List α) : List α :=
  match factorize s with
  | [] => []
  | f :: _ => f.key

/-- The leading factor coefficient of a string (`0` if empty). -/
def leadingCoeff (s : List α) : ℕ :=
  match factorize s with
  | [] => 0
  | f :: _ => f.coeff

/-- The residue polynomial obtained after dividing by the leading factor (Section 3). -/
def factorResidue (s : List α) : List (PolyFactor α) :=
  (factorize s).tail

/-- The residue string decoded from `factorResidue s`. -/
def residueString (s : List α) : List α :=
  polyDecode (factorResidue s)

/-- The exact quotient string obtained after left-dividing `s` by its bucket factor `bucketKey s`.
For a repeated leading factor `m * x^c`, this retains the remaining `m - 1` copies of `c`
followed by `residueString s`. -/
def quotientTail (s : List α) : List α :=
  s.drop (bucketKey s).length

/-- The length (in characters) of the leading factor of `s`. -/
def leadingFactorLen (s : List α) : ℕ :=
  match factorize s with
  | [] => 0
  | f :: _ => f.decode.length

@[simp]
theorem bucketKey_nil : bucketKey ([] : List α) = [] := by
  rw [bucketKey, factorize_nil]

/-- Bucket key extracted from the head of `factorize s`. -/
theorem bucketKey_of_factorize_cons {s : List α} {f : PolyFactor α} {fs : List (PolyFactor α)}
    (h : factorize s = f :: fs) : bucketKey s = f.key := by
  rw [bucketKey, h]

@[simp]
theorem leadingCoeff_nil : leadingCoeff ([] : List α) = 0 := by
  rw [leadingCoeff, factorize_nil]

/-- Leading coefficient extracted from the head of `factorize s`. -/
theorem leadingCoeff_of_factorize_cons {s : List α} {f : PolyFactor α} {fs : List (PolyFactor α)}
    (h : factorize s = f :: fs) : leadingCoeff s = f.coeff := by
  rw [leadingCoeff, h]

@[simp]
theorem factorResidue_nil : factorResidue ([] : List α) = [] := by
  rw [factorResidue, factorize_nil]; rfl

/-- Residue polynomial extracted from the tail of `factorize s`. -/
theorem factorResidue_of_factorize_cons {s : List α} {f : PolyFactor α} {fs : List (PolyFactor α)}
    (h : factorize s = f :: fs) : factorResidue s = fs := by
  rw [factorResidue, h]; rfl

/-- `residueString s` decodes `factorResidue s`. -/
theorem residueString_eq_polyDecode_factorResidue (s : List α) :
    residueString s = polyDecode (factorResidue s) := by
  rw [residueString]

/-- `quotientTail s` drops `(bucketKey s).length` characters from `s`. -/
theorem quotientTail_eq_drop (s : List α) :
    quotientTail s = s.drop (bucketKey s).length := by
  rw [quotientTail]

@[simp]
theorem leadingFactorLen_nil : leadingFactorLen ([] : List α) = 0 := by
  rw [leadingFactorLen, factorize_nil]

/-- Leading factor length extracted from the head of `factorize s`. -/
theorem leadingFactorLen_of_factorize_cons {s : List α} {f : PolyFactor α}
    {fs : List (PolyFactor α)} (h : factorize s = f :: fs) :
    leadingFactorLen s = f.decode.length := by
  rw [leadingFactorLen, h]

end GreedyFactorize

end Factorization

section BucketSortDefs

variable {α β : Type*}

/-- Non-commutative left-division on lists: `leftDiv x s = some y` iff `s = x ++ y`
(Section 3, `paper.md:64`). -/
def leftDiv [DecidableEq β] : List β → List β → Option (List β)
  | [], s => some s
  | _ :: _, [] => none
  | x :: xs, c :: cs => if x = c then leftDiv xs cs else none

@[simp]
theorem leftDiv_nil [DecidableEq β] (s : List β) : leftDiv [] s = some s := by
  rw [leftDiv]

@[simp]
theorem leftDiv_cons_nil [DecidableEq β] (x : β) (xs : List β) :
    leftDiv (x :: xs) [] = none := by
  rw [leftDiv]

/-- Step of `leftDiv` on two nonempty lists. -/
theorem leftDiv_cons_cons [DecidableEq β] (x c : β) (xs cs : List β) :
    leftDiv (x :: xs) (c :: cs) = if x = c then leftDiv xs cs else none := by
  rw [leftDiv]

/-- Exact intra-bucket ordering on `(coeff, residueString)` pairs inside bucket `k`
(repaired Proposition 3.1). -/
def bucketEntryLt [LinearOrder α] (k : List α) (e₁ e₂ : ℕ × List α) : Prop :=
  if e₁.1 = e₂.1 then e₁.2 < e₂.2
  else if e₁.1 < e₂.1 then
    match e₁.2 with
    | [] => True
    | d :: _ =>
      match k with
      | [] => False
      | c :: _ => d < c
  else
    match e₂.2 with
    | [] => False
    | d :: _ =>
      match k with
      | [] => False
      | c :: _ => c < d

/-- Characterization of `bucketEntryLt`. -/
theorem bucketEntryLt_iff [LinearOrder α] (k : List α) (e₁ e₂ : ℕ × List α) :
    bucketEntryLt k e₁ e₂ ↔
      if e₁.1 = e₂.1 then e₁.2 < e₂.2
      else if e₁.1 < e₂.1 then
        match e₁.2 with
        | [] => True
        | d :: _ =>
          match k with
          | [] => False
          | c :: _ => d < c
      else
        match e₂.2 with
        | [] => False
        | d :: _ =>
          match k with
          | [] => False
          | c :: _ => c < d :=
  Iff.rfl

instance instDecidableBucketEntryLt [LinearOrder α] (k : List α) (e₁ e₂ : ℕ × List α) :
    Decidable (bucketEntryLt k e₁ e₂) := by
  have hdec : Decidable
      (if e₁.1 = e₂.1 then e₁.2 < e₂.2
      else if e₁.1 < e₂.1 then
        match e₁.2 with
        | [] => True
        | d :: _ =>
          match k with
          | [] => False
          | c :: _ => d < c
      else
        match e₂.2 with
        | [] => False
        | d :: _ =>
          match k with
          | [] => False
          | c :: _ => c < d) := by
    split_ifs
    · infer_instance
    · cases e₁.2 with
      | nil => infer_instance
      | cons _ _ => cases k <;> infer_instance
    · cases e₂.2 with
      | nil => infer_instance
      | cons _ _ => cases k <;> infer_instance
  exact decidable_of_iff _ (bucketEntryLt_iff k e₁ e₂).symm

/-- Naive Section 2 intra-bucket ordering on `(coeff, residueString)`: compare coefficients
ascending first, then residues lexicographically. -/
def naiveBucketEntryLt [LinearOrder α] (e₁ e₂ : ℕ × List α) : Prop :=
  e₁.1 < e₂.1 ∨ (e₁.1 = e₂.1 ∧ e₁.2 < e₂.2)

/-- Characterization of `naiveBucketEntryLt`. -/
theorem naiveBucketEntryLt_iff [LinearOrder α] (e₁ e₂ : ℕ × List α) :
    naiveBucketEntryLt e₁ e₂ ↔ e₁.1 < e₂.1 ∨ (e₁.1 = e₂.1 ∧ e₁.2 < e₂.2) :=
  Iff.rfl

instance instDecidableNaiveBucketEntryLt [LinearOrder α] (e₁ e₂ : ℕ × List α) :
    Decidable (naiveBucketEntryLt e₁ e₂) :=
  decidable_of_iff _ (naiveBucketEntryLt_iff e₁ e₂).symm

/-- The distinct leading bucket keys of all nonempty suffixes of `s`, sorted in strictly
increasing lexicographic order (Section 3, buckets `B_1, ..., B_p`). -/
def distinctBuckets [LinearOrder α] (s : List α) : List (List α) :=
  ((List.range s.length).map (fun i ↦ bucketKey (s.drop i))).dedup.mergeSort
    (fun a b ↦ decide (a ≤ b))

/-- Suffix indices belonging to bucket `b`, sorted internally by `bucketEntryLt b`
on `(leadingCoeff, residueString)`. -/
def bucketIndices [LinearOrder α] (s : List α) (b : List α) : List ℕ :=
  ((List.range s.length).filter (fun i ↦ decide (bucketKey (s.drop i) = b))).insertionSort
    (fun i j ↦
      let ei := (leadingCoeff (s.drop i), residueString (s.drop i))
      let ej := (leadingCoeff (s.drop j), residueString (s.drop j))
      bucketEntryLt b ei ej ∨ ei = ej)

/-- Bucket-based suffix sort (Proposition 3.1): partition suffixes into ordered buckets by
leading factor, sort each bucket by `(coeff, residue)` using `bucketEntryLt`, and concatenate. -/
def bucketSuffixSort [LinearOrder α] (s : List α) : List ℕ :=
  ((distinctBuckets s).map (bucketIndices s)).flatten

/-- Variant of `bucketSuffixSort` using the literal Section 2 ascending-coefficient intra-bucket
order `naiveBucketEntryLt` (for witnessing its failure on strings such as `"aaab"`). -/
def naiveBucketIndices [LinearOrder α] (s : List α) (b : List α) : List ℕ :=
  ((List.range s.length).filter (fun i ↦ decide (bucketKey (s.drop i) = b))).insertionSort
    (fun i j ↦
      let ei := (leadingCoeff (s.drop i), residueString (s.drop i))
      let ej := (leadingCoeff (s.drop j), residueString (s.drop j))
      naiveBucketEntryLt ei ej ∨ ei = ej)

/-- Naive bucket suffix sort using `naiveBucketEntryLt` inside each bucket. -/
def naiveBucketSuffixSort [LinearOrder α] (s : List α) : List ℕ :=
  ((distinctBuckets s).map (naiveBucketIndices s)).flatten

/-- `distinctBuckets s` consists of all bucket keys of nonempty suffixes of `s`. -/
theorem mem_distinctBuckets [LinearOrder α] (s : List α) {b : List α} :
    b ∈ distinctBuckets s ↔ ∃ i < s.length, bucketKey (s.drop i) = b := by
  rw [distinctBuckets, (List.mergeSort_perm _ _).mem_iff, List.mem_dedup, List.mem_map]
  simp only [List.mem_range]

/-- `distinctBuckets s` has no duplicate keys. -/
theorem distinctBuckets_nodup [LinearOrder α] (s : List α) :
    (distinctBuckets s).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)

/-- `distinctBuckets s` is strictly increasing lexicographically. -/
theorem distinctBuckets_pairwise_lt [LinearOrder α] (s : List α) :
    (distinctBuckets s).Pairwise (· < ·) := by
  have hle : (distinctBuckets s).Pairwise (fun a b ↦ decide (a ≤ b) = true) :=
    List.pairwise_mergeSort
      (l := ((List.range s.length).map (fun i ↦ bucketKey (s.drop i))).dedup)
      (le := fun a b ↦ decide (a ≤ b))
      (fun _ _ _ hab hbc ↦
        decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b ↦ by simp [le_total a b])
  exact (hle.and (distinctBuckets_nodup s)).imp fun ⟨hab, hne⟩ ↦
    lt_of_le_of_ne (of_decide_eq_true hab) hne

/-- `distinctBuckets s` agrees with insertion sort on the deduplicated bucket keys. -/
theorem distinctBuckets_eq_insertionSort [LinearOrder α] (s : List α) :
    distinctBuckets s =
      (((List.range s.length).map (fun i ↦ bucketKey (s.drop i))).dedup).insertionSort (· ≤ ·) := by
  rw [distinctBuckets]
  exact List.mergeSort_eq_insertionSort (· ≤ ·) _

/-- `bucketIndices s b` is a permutation of the suffix positions landing in bucket `b`. -/
theorem bucketIndices_perm_filter [LinearOrder α] (s : List α) (b : List α) :
    (bucketIndices s b).Perm
      ((List.range s.length).filter (fun i ↦ decide (bucketKey (s.drop i) = b))) :=
  List.perm_insertionSort _ _

/-- Insertion-sort formula for `bucketIndices`. -/
theorem bucketIndices_eq_insertionSort [LinearOrder α] (s : List α) (b : List α) :
    bucketIndices s b =
      ((List.range s.length).filter (fun i ↦ decide (bucketKey (s.drop i) = b))).insertionSort
        (fun i j ↦
          let ei := (leadingCoeff (s.drop i), residueString (s.drop i))
          let ej := (leadingCoeff (s.drop j), residueString (s.drop j))
          bucketEntryLt b ei ej ∨ ei = ej) := by
  rw [bucketIndices]

/-- Flattened bucket representation of `bucketSuffixSort`. -/
theorem bucketSuffixSort_eq_flatten [LinearOrder α] (s : List α) :
    bucketSuffixSort s = ((distinctBuckets s).map (bucketIndices s)).flatten := by
  rw [bucketSuffixSort]

/-- `naiveBucketIndices s b` is a permutation of the suffix positions landing in bucket `b`. -/
theorem naiveBucketIndices_perm_filter [LinearOrder α] (s : List α) (b : List α) :
    (naiveBucketIndices s b).Perm
      ((List.range s.length).filter (fun i ↦ decide (bucketKey (s.drop i) = b))) :=
  List.perm_insertionSort _ _

/-- Flattened bucket representation of `naiveBucketSuffixSort`. -/
theorem naiveBucketSuffixSort_eq_flatten [LinearOrder α] (s : List α) :
    naiveBucketSuffixSort s = ((distinctBuckets s).map (naiveBucketIndices s)).flatten := by
  rw [naiveBucketSuffixSort]

/-- Insertion-sort formula for `naiveBucketIndices`. -/
theorem naiveBucketIndices_eq_insertionSort [LinearOrder α] (s : List α) (b : List α) :
    naiveBucketIndices s b =
      ((List.range s.length).filter (fun i ↦ decide (bucketKey (s.drop i) = b))).insertionSort
        (fun i j ↦
          let ei := (leadingCoeff (s.drop i), residueString (s.drop i))
          let ej := (leadingCoeff (s.drop j), residueString (s.drop j))
          naiveBucketEntryLt ei ej ∨ ei = ej) := by
  rw [naiveBucketIndices]

end BucketSortDefs

section StackQueueBase

/-- Pop every element from `primary` onto `secondary` (reversing order), then emit the
concatenated factor from `secondary` (Section 5 Step 4b.i). -/
def drainToSecondary {γ : Type*} : List γ → List γ → List γ
  | [], sec => sec
  | x :: xs, sec => drainToSecondary xs (x :: sec)

/-- Draining `prim` onto `sec` reverses `prim` in front of `sec`. -/
theorem drainToSecondary_eq_reverse_append {γ : Type*} (prim sec : List γ) :
    drainToSecondary prim sec = prim.reverse ++ sec := by
  induction prim generalizing sec with
  | nil => rw [drainToSecondary]; simp
  | cons x xs ih =>
    rw [drainToSecondary, ih]
    simp [List.reverse_cons, List.append_assoc]

/-- Convert a flushed single-regime stack into a `PolyFactor`. -/
def flushStackToFactor {α : Type*} (prim : List (RleTerm α)) : Option (PolyFactor α) :=
  match drainToSecondary prim [] with
  | [] => none
  | [t] => some ⟨[t.degree], t.coeff⟩
  | ts => some ⟨ts.map RleTerm.degree, 1⟩

@[simp]
theorem flushStackToFactor_nil {α : Type*} :
    flushStackToFactor ([] : List (RleTerm α)) = none := by
  rw [flushStackToFactor, drainToSecondary_eq_reverse_append]; rfl

@[simp]
theorem flushStackToFactor_singleton {α : Type*} (t : RleTerm α) :
    flushStackToFactor [t] = some ⟨[t.degree], t.coeff⟩ := by
  rw [flushStackToFactor, drainToSecondary_eq_reverse_append]; rfl

/-- Flushing a stack of length `≥ 2` yields a coefficient-1 factor of its reversed degrees. -/
theorem flushStackToFactor_cons_cons {α : Type*} (t₁ t₂ : RleTerm α) (ts : List (RleTerm α)) :
    flushStackToFactor (t₁ :: t₂ :: ts) =
      some ⟨((t₁ :: t₂ :: ts).reverse).map RleTerm.degree, 1⟩ := by
  rw [flushStackToFactor, drainToSecondary_eq_reverse_append, List.append_nil]
  cases hrev : (t₁ :: t₂ :: ts).reverse with
  | nil =>
    have := congrArg List.length hrev
    simp at this
  | cons a l =>
    cases l with
    | nil =>
      have := congrArg List.length hrev
      simp at this
    | cons b bs => rfl

end StackQueueBase

section StackQueueAlgorithm

variable {α : Type*} [LinearOrder α]

/-- Literal Section 5 two-stack + queue loop (`paper.md:256-271`), with final flush so all
characters are emitted. -/
def paperStackQueueAux (prim : List (RleTerm α)) (queue : List (List (RleTerm α))) :
    List α → List (List (RleTerm α))
  | [] =>
    match prim with
    | [] => queue
    | t :: ts => queue ++ [drainToSecondary (t :: ts) []]
  | c :: cs =>
    match prim with
    | [] => paperStackQueueAux [⟨c, 1⟩] queue cs
    | t :: ts =>
      if t.degree = c then
        paperStackQueueAux (⟨t.degree, t.coeff + 1⟩ :: ts) queue cs
      else if t.degree < c then
        paperStackQueueAux (⟨c, 1⟩ :: t :: ts) queue cs
      else
        paperStackQueueAux [⟨c, 1⟩] (queue ++ [drainToSecondary (t :: ts) []]) cs

/-- Literal Section 5 two-stack + queue algorithm (`paper.md:255-272`). -/
def paperStackQueueFactorize (s : List α) : List (List (RleTerm α)) :=
  paperStackQueueAux [] [] s

/-- Entry point equation for `paperStackQueueFactorize`. -/
theorem paperStackQueueFactorize_eq_aux (s : List α) :
    paperStackQueueFactorize s = paperStackQueueAux [] [] s := by
  rw [paperStackQueueFactorize]

@[simp]
theorem paperStackQueueAux_nil_nil (queue : List (List (RleTerm α))) :
    paperStackQueueAux [] queue ([] : List α) = queue := by
  rw [paperStackQueueAux]

@[simp]
theorem paperStackQueueAux_nil_cons (t : RleTerm α) (ts : List (RleTerm α))
    (queue : List (List (RleTerm α))) :
    paperStackQueueAux (t :: ts) queue ([] : List α) =
      queue ++ [drainToSecondary (t :: ts) []] := by
  rw [paperStackQueueAux]

/-- Step of `paperStackQueueAux` on an empty primary stack. -/
theorem paperStackQueueAux_cons_nil (queue : List (List (RleTerm α))) (c : α) (cs : List α) :
    paperStackQueueAux [] queue (c :: cs) = paperStackQueueAux [⟨c, 1⟩] queue cs := by
  rw [paperStackQueueAux]

/-- Step of `paperStackQueueAux` on a nonempty primary stack. -/
theorem paperStackQueueAux_cons_cons (t : RleTerm α) (ts : List (RleTerm α))
    (queue : List (List (RleTerm α))) (c : α) (cs : List α) :
    paperStackQueueAux (t :: ts) queue (c :: cs) =
      if t.degree = c then
        paperStackQueueAux (⟨t.degree, t.coeff + 1⟩ :: ts) queue cs
      else if t.degree < c then
        paperStackQueueAux (⟨c, 1⟩ :: t :: ts) queue cs
      else
        paperStackQueueAux [⟨c, 1⟩] (queue ++ [drainToSecondary (t :: ts) []]) cs := by
  rw [paperStackQueueAux]

/-- Repaired Section 5 two-stack + queue loop that flushes whenever transitioning between a
repeated run (`coeff ≥ 2`) and a strictly increasing sequence, matching Tables 1.1 & 3.1 and
preserving the single-coefficient 32-bit factor invariant of Section 6.1. -/
def stackQueueAux (prim : List (RleTerm α)) (queue : List (PolyFactor α)) :
    List α → List (PolyFactor α)
  | [] =>
    match flushStackToFactor prim with
    | none => queue
    | some f => queue ++ [f]
  | c :: cs =>
    match prim with
    | [] => stackQueueAux [⟨c, 1⟩] queue cs
    | [t] =>
      if t.degree = c then
        stackQueueAux [⟨t.degree, t.coeff + 1⟩] queue cs
      else if t.coeff = 1 ∧ t.degree < c then
        stackQueueAux [⟨c, 1⟩, t] queue cs
      else
        stackQueueAux [⟨c, 1⟩] (queue ++ [⟨[t.degree], t.coeff⟩]) cs
    | t :: t' :: ts =>
      if t.degree < c then
        stackQueueAux (⟨c, 1⟩ :: t :: t' :: ts) queue cs
      else
        let factor : PolyFactor α := ⟨(drainToSecondary (t :: t' :: ts) []).map RleTerm.degree, 1⟩
        stackQueueAux [⟨c, 1⟩] (queue ++ [factor]) cs

/-- Repaired Section 5 two-stack + queue polynomial factorization algorithm. -/
def stackQueueFactorize (s : List α) : List (PolyFactor α) :=
  stackQueueAux [] [] s

/-- Entry point equation for `stackQueueFactorize`. -/
theorem stackQueueFactorize_eq_aux (s : List α) :
    stackQueueFactorize s = stackQueueAux [] [] s := by
  rw [stackQueueFactorize]

/-- Base case of `stackQueueAux` when the input is exhausted. -/
theorem stackQueueAux_nil (prim : List (RleTerm α)) (queue : List (PolyFactor α)) :
    stackQueueAux prim queue ([] : List α) =
      match flushStackToFactor prim with
      | none => queue
      | some f => queue ++ [f] := by
  rw [stackQueueAux.eq_def]; rfl

/-- Step of `stackQueueAux` on an empty primary stack. -/
theorem stackQueueAux_cons_nil (queue : List (PolyFactor α)) (c : α) (cs : List α) :
    stackQueueAux [] queue (c :: cs) = stackQueueAux [⟨c, 1⟩] queue cs := by
  rw [stackQueueAux]

/-- Step of `stackQueueAux` on a singleton primary stack. -/
theorem stackQueueAux_cons_singleton (t : RleTerm α) (queue : List (PolyFactor α))
    (c : α) (cs : List α) :
    stackQueueAux [t] queue (c :: cs) =
      if t.degree = c then
        stackQueueAux [⟨t.degree, t.coeff + 1⟩] queue cs
      else if t.coeff = 1 ∧ t.degree < c then
        stackQueueAux [⟨c, 1⟩, t] queue cs
      else
        stackQueueAux [⟨c, 1⟩] (queue ++ [⟨[t.degree], t.coeff⟩]) cs := by
  rw [stackQueueAux]

/-- Step of `stackQueueAux` on a primary stack of length `≥ 2`. -/
theorem stackQueueAux_cons_cons_cons (t t' : RleTerm α) (ts : List (RleTerm α))
    (queue : List (PolyFactor α)) (c : α) (cs : List α) :
    stackQueueAux (t :: t' :: ts) queue (c :: cs) =
      if t.degree < c then
        stackQueueAux (⟨c, 1⟩ :: t :: t' :: ts) queue cs
      else
        let factor : PolyFactor α := ⟨(drainToSecondary (t :: t' :: ts) []).map RleTerm.degree, 1⟩
        stackQueueAux [⟨c, 1⟩] (queue ++ [factor]) cs := by
  rw [stackQueueAux]

end StackQueueAlgorithm

section BitBufferDefs

/-- Bitmask selecting the lower 26 bits (`0..25`), representing characters `a`..`z`
(Section 6.1, `paper.md:275-280`). -/
def low26Mask : BitVec 32 := (1#32 <<< 26) - 1#32

/-- Explicit formula for `low26Mask`. -/
theorem low26Mask_eq : low26Mask = (1#32 <<< 26) - 1#32 := by
  rw [low26Mask]

/-- Bit `j` of `low26Mask` is set iff `j < 26` (for `j < 32`). -/
theorem low26Mask_getLsbD (j : ℕ) (hj : j < 32) :
    low26Mask.getLsbD j = decide (j < 26) := by
  rw [low26Mask_eq]
  have hval : ((1#32 <<< 26) - 1#32) = BitVec.ofNat 32 (2 ^ 26 - 1) := by decide
  rw [hval, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hj]

/-- Encode a strictly increasing list of characters in `Fin 26` into the lower 26 bits of a
32-bit word: bit `c.val` is set iff `c ∈ k` (Section 6.1). -/
def encodeKey32 : List (Fin 26) → BitVec 32
  | [] => 0#32
  | c :: cs => (1#32 <<< c.val) ||| encodeKey32 cs

@[simp]
theorem encodeKey32_nil : encodeKey32 [] = 0#32 := by
  rw [encodeKey32]

@[simp]
theorem encodeKey32_cons (c : Fin 26) (cs : List (Fin 26)) :
    encodeKey32 (c :: cs) = (1#32 <<< c.val) ||| encodeKey32 cs := by
  rw [encodeKey32]

/-- Encode a `PolyFactor (Fin 26)` into a 32-bit integer: lower 26 bits encode `f.key`,
and the most significant 6 bits encode `f.coeff` (stored as `0` when `f.coeff ≤ 1`,
consistent with Sections 6.1, 6.3, and 6.5). -/
def encodeFactor32 (f : PolyFactor (Fin 26)) : BitVec 32 :=
  encodeKey32 f.key ||| ((if f.coeff ≤ 1 then 0#32 else BitVec.ofNat 32 f.coeff) <<< 26)

/-- Bit-packing equation for `encodeFactor32`. -/
theorem encodeFactor32_eq (f : PolyFactor (Fin 26)) :
    encodeFactor32 f =
      encodeKey32 f.key ||| ((if f.coeff ≤ 1 then 0#32 else BitVec.ofNat 32 f.coeff) <<< 26) := by
  rw [encodeFactor32]

/-- Decode the lower 26 character presence bits of a 32-bit word into a strictly increasing list
over `Fin 26`. -/
def decodeKey32 (w : BitVec 32) : List (Fin 26) :=
  (List.finRange 26).filter (fun c ↦ w.getLsbD c.val)

/-- Filter characterization of `decodeKey32`. -/
theorem decodeKey32_eq (w : BitVec 32) :
    decodeKey32 w = (List.finRange 26).filter (fun c ↦ w.getLsbD c.val) := by
  rw [decodeKey32]

/-- Decode the coefficient stored in the most significant 6 bits of a 32-bit word (`0 ↦ 1`). -/
def decodeCoeff32 (w : BitVec 32) : ℕ :=
  let c := (w >>> 26).toNat
  if c = 0 then 1 else c

/-- Formula for `decodeCoeff32`. -/
theorem decodeCoeff32_eq (w : BitVec 32) :
    decodeCoeff32 w = if (w >>> 26).toNat = 0 then 1 else (w >>> 26).toNat := by
  rw [decodeCoeff32]

/-- Decode a 32-bit encoded factor back to `PolyFactor (Fin 26)`. -/
def decodeFactor32 (w : BitVec 32) : PolyFactor (Fin 26) :=
  ⟨decodeKey32 w, decodeCoeff32 w⟩

/-- Componentwise characterization of `decodeFactor32`. -/
theorem decodeFactor32_eq (w : BitVec 32) :
    decodeFactor32 w = ⟨decodeKey32 w, decodeCoeff32 w⟩ := by
  rw [decodeFactor32]

/-- Section 6.2 polynomial buffer representation: length header `size` followed by the `size`
32-bit encoded factors (`paper.md:281-289`). -/
@[ext]
structure PolyBuffer where
  /-- The `0`-th header entry storing the number of factors. -/
  size : ℕ
  /-- The encoded 32-bit factor words. -/
  words : List (BitVec 32)
  /-- Consistency between header `size` and the factor word list length. -/
  size_eq : size = words.length
deriving DecidableEq, Repr

/-- Encode a factorized polynomial over `Fin 26` into a Section 6.2 `PolyBuffer`. -/
def encodePolyBuffer (p : List (PolyFactor (Fin 26))) : PolyBuffer :=
  ⟨p.length, p.map encodeFactor32, by simp⟩

@[simp]
theorem encodePolyBuffer_size (p : List (PolyFactor (Fin 26))) :
    (encodePolyBuffer p).size = p.length := by
  rw [encodePolyBuffer]

@[simp]
theorem encodePolyBuffer_words (p : List (PolyFactor (Fin 26))) :
    (encodePolyBuffer p).words = p.map encodeFactor32 := by
  rw [encodePolyBuffer]

/-- Predicate stating that every consecutive repeated run in `s` has length `< 64`, so all
factor coefficients fit in the 6-bit coefficient field of Section 6.1. -/
def AllRunsFit6Bit (s : List (Fin 26)) : Prop :=
  ∀ f ∈ factorize s, f.coeff < 64

/-- Characterization of `AllRunsFit6Bit`. -/
theorem allRunsFit6Bit_iff (s : List (Fin 26)) :
    AllRunsFit6Bit s ↔ ∀ f ∈ factorize s, f.coeff < 64 := Iff.rfl

/-- Section 6.3 XOR polynomial division: XOR the leading factor word with the bucket factor
word (`paper.md:290-295`). -/
def xorDivide (firstWord bucketWord : BitVec 32) : BitVec 32 :=
  firstWord ^^^ bucketWord

/-- Formula for `xorDivide`. -/
theorem xorDivide_eq (firstWord bucketWord : BitVec 32) :
    xorDivide firstWord bucketWord = firstWord ^^^ bucketWord := by
  rw [xorDivide]

/-- Section 6.3 perfect-division criterion: result is either `0` or has only the most
significant 6 bits populated (`paper.md:294`). -/
def IsPerfectXorDivision (r : BitVec 32) : Prop :=
  r = 0#32 ∨ (r &&& low26Mask = 0#32)

/-- Characterization of `IsPerfectXorDivision`. -/
theorem isPerfectXorDivision_iff (r : BitVec 32) :
    IsPerfectXorDivision r ↔ r = 0#32 ∨ (r &&& low26Mask = 0#32) := Iff.rfl

instance instDecidableIsPerfectXorDivision (r : BitVec 32) :
    Decidable (IsPerfectXorDivision r) :=
  decidable_of_iff _ (isPerfectXorDivision_iff r).symm

/-- Section 6.4 Step 3 bitwise formula `n & ~(n - 1)` isolating the rightmost set bit
(`paper.md:306`). -/
def rightmostSetBit {w : ℕ} (n : BitVec w) : BitVec w :=
  n &&& ~~~(n - 1)

/-- Formula for `rightmostSetBit`. -/
theorem rightmostSetBit_eq {w : ℕ} (n : BitVec w) :
    rightmostSetBit n = n &&& ~~~(n - 1) := by
  rw [rightmostSetBit]

/-- Section 6.4 Step 1: minimum index where two factor word lists differ (`none` if one is a
prefix of the other). -/
def firstDiffIdx : List (BitVec 32) → List (BitVec 32) → Option ℕ
  | [], _ => none
  | _ :: _, [] => none
  | x :: xs, y :: ys =>
    if x ≠ y then some 0
    else (firstDiffIdx xs ys).map (· + 1)

@[simp]
theorem firstDiffIdx_nil_left (b : List (BitVec 32)) : firstDiffIdx [] b = none := by
  rw [firstDiffIdx]

@[simp]
theorem firstDiffIdx_nil_right (a : List (BitVec 32)) : firstDiffIdx a [] = none := by
  cases a <;> rw [firstDiffIdx]

/-- `firstDiffIdx` returns `some 0` when the head words differ. -/
theorem firstDiffIdx_cons_cons_ne {x y : BitVec 32} (h : x ≠ y) (xs ys : List (BitVec 32)) :
    firstDiffIdx (x :: xs) (y :: ys) = some 0 := by
  rw [firstDiffIdx]; simp [h]

/-- `firstDiffIdx` shifts by 1 when the head words agree. -/
theorem firstDiffIdx_cons_cons_eq (x : BitVec 32) (xs ys : List (BitVec 32)) :
    firstDiffIdx (x :: xs) (x :: ys) = (firstDiffIdx xs ys).map (· + 1) := by
  rw [firstDiffIdx]; simp

/-- Literal Section 6.4 Steps 2–4 bitwise word comparison (`paper.md:304-308`): compute
`n = w₁ ^^^ w₂` and `lsb = n &&& ~~~(n - 1)`; declare `w₁ < w₂` iff `lsb` is set in `w₁`. -/
def paperBitCmpLt (w₁ w₂ : BitVec 32) : Bool :=
  let n := w₁ ^^^ w₂
  let lsb := rightmostSetBit n
  (w₁ &&& lsb) != 0#32

/-- Formula for `paperBitCmpLt`. -/
theorem paperBitCmpLt_eq (w₁ w₂ : BitVec 32) :
    paperBitCmpLt w₁ w₂ = ((w₁ &&& rightmostSetBit (w₁ ^^^ w₂)) != 0#32) := by
  rw [paperBitCmpLt]

/-- Exact 4-operation bitwise repair of Section 6.4 Steps 2–4 for strictly increasing factor
bitmasks (handling prefix pairs in addition to non-prefix pairs). -/
def repairedMaskLt (w₁ w₂ : BitVec 32) : Bool :=
  let n := w₁ ^^^ w₂
  let lsb := rightmostSetBit n
  if (w₁ &&& lsb) != 0#32 then decide (lsb < w₂) else decide (w₁ < lsb)

/-- Formula for `repairedMaskLt`. -/
theorem repairedMaskLt_eq (w₁ w₂ : BitVec 32) :
    repairedMaskLt w₁ w₂ =
      (let lsb := rightmostSetBit (w₁ ^^^ w₂)
       if (w₁ &&& lsb) != 0#32 then decide (lsb < w₂) else decide (w₁ < lsb)) := by
  rw [repairedMaskLt]

/-- Exact repaired Section 6.4 polynomial buffer comparison combining `firstDiffIdx`,
`repairedMaskLt` on lower 26-bit factor masks, top-6-bit coefficient comparison, and
1-word lookahead `rightmostSetBit` when two buffers differ only in a repeat coefficient. -/
def repairedBufferLt (b₁ b₂ : PolyBuffer) : Bool :=
  match firstDiffIdx b₁.words b₂.words with
  | none => decide (b₁.size < b₂.size)
  | some i =>
    let w₁ := b₁.words.getD i 0#32
    let w₂ := b₂.words.getD i 0#32
    let m₁ := w₁ &&& low26Mask
    let m₂ := w₂ &&& low26Mask
    if m₁ ≠ m₂ then
      repairedMaskLt m₁ m₂
    else
      let c₁ := decodeCoeff32 w₁
      let c₂ := decodeCoeff32 w₂
      if c₁ < c₂ then
        if i + 1 < b₁.size then
          let nextMask := (b₁.words.getD (i + 1) 0#32) &&& low26Mask
          decide (rightmostSetBit nextMask < m₁)
        else true
      else
        if i + 1 < b₂.size then
          let nextMask := (b₂.words.getD (i + 1) 0#32) &&& low26Mask
          decide (m₁ < rightmostSetBit nextMask)
        else false

/-- `repairedBufferLt` when one buffer is a prefix of the other. -/
theorem repairedBufferLt_none {b₁ b₂ : PolyBuffer} (h : firstDiffIdx b₁.words b₂.words = none) :
    repairedBufferLt b₁ b₂ = decide (b₁.size < b₂.size) := by
  rw [repairedBufferLt, h]

/-- `repairedBufferLt` at the first differing word index `i`. -/
theorem repairedBufferLt_some {b₁ b₂ : PolyBuffer} {i : ℕ}
    (h : firstDiffIdx b₁.words b₂.words = some i) :
    repairedBufferLt b₁ b₂ =
      (let w₁ := b₁.words.getD i 0#32
       let w₂ := b₂.words.getD i 0#32
       let m₁ := w₁ &&& low26Mask
       let m₂ := w₂ &&& low26Mask
       if m₁ ≠ m₂ then
         repairedMaskLt m₁ m₂
       else
         let c₁ := decodeCoeff32 w₁
         let c₂ := decodeCoeff32 w₂
         if c₁ < c₂ then
           if i + 1 < b₁.size then
             let nextMask := (b₁.words.getD (i + 1) 0#32) &&& low26Mask
             decide (rightmostSetBit nextMask < m₁)
           else true
         else
           if i + 1 < b₂.size then
             let nextMask := (b₂.words.getD (i + 1) 0#32) &&& low26Mask
             decide (m₁ < rightmostSetBit nextMask)
           else false) := by
  rw [repairedBufferLt, h]

end BitBufferDefs

end Papers.arxiv_2210_01475
