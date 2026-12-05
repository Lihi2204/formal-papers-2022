module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Intertwining of
   Complementary Thue-Morse Factors", arXiv:2203.02917 (v1), https://arxiv.org/abs/2203.02917.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02917.DyadicScaling

import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap

/-!
# Counting Thue-Morse Factors by Intertwining Pattern and OEIS Recurrences

Factor-counting functions `f(n)` and `g(n)`, complement bijections, first-occurrence Walnut
bridges, dyadic parity-partition recurrences, explicit values (`1 ≤ n ≤ 15`), and OEIS `A006165`
and `A060973` characterizations from Section 4 of Jeffrey Shallit, *Intertwining of Complementary
Thue-Morse Factors* (`arXiv:2203.02917v1`).

## Main declarations

- `Papers.«arxiv-2203.02917».factorsWithPattern`, `Papers.«arxiv-2203.02917».fCount`,
  `Papers.«arxiv-2203.02917».gCount`, `Papers.«arxiv-2203.02917».factorsWithPatternComplEquiv`,
  `Papers.«arxiv-2203.02917».oneSidedComplexity_thueMorse_eq`: pattern-typed factor sets, `f(n)`
  and `g(n)`, bitwise-complement involutions, and `2 * fCount n + 2 * gCount n` (`2 ≤ n`).
- `Papers.«arxiv-2203.02917».firstocc`, `Papers.«arxiv-2203.02917».mab`,
  `Papers.«arxiv-2203.02917».mabba`, `Papers.«arxiv-2203.02917».firstoccAbpatEquiv`,
  `Papers.«arxiv-2203.02917».firstoccAbbapatEquiv`,
  `Papers.«arxiv-2203.02917».ncard_firstocc_abpat_succ`,
  `Papers.«arxiv-2203.02917».ncard_firstocc_abbapat_succ`: first-occurrence Walnut bridges.
- `Papers.«arxiv-2203.02917».ncard_factorsWithPattern_two_mul`,
  `Papers.«arxiv-2203.02917».ncard_factorsWithPattern_two_mul_add_one`,
  `Papers.«arxiv-2203.02917».fCount_two_mul`, `Papers.«arxiv-2203.02917».fCount_two_mul_add_one`,
  `Papers.«arxiv-2203.02917».gCount_two_mul`, `Papers.«arxiv-2203.02917».gCount_two_mul_add_one`,
  `Papers.«arxiv-2203.02917».fCount_table_values`, `Papers.«arxiv-2203.02917».gCount_table_values`:
  dyadic recurrences (`2 ≤ n`) and explicit values (`1 ≤ n ≤ 15`).
- `Papers.«arxiv-2203.02917».oeisA006165`, `Papers.«arxiv-2203.02917».oeisA060973`,
  `Papers.«arxiv-2203.02917».fCount_succ_eq_two_mul_oeisA006165`,
  `Papers.«arxiv-2203.02917».fCount_succ_sub_two_mul_oeisA006165_int`,
  `Papers.«arxiv-2203.02917».gCount_succ_eq_oeisA060973`: OEIS `A006165` and `A060973` recurrences
  and main counting identities.

## Source correspondence

- `int-arxiv.tex`, lines 405–431: `factorsWithPattern`, `fCount`,
  `gCount`, `factorsWithPatternComplEquiv`, `ncard_factorsWithPattern_swap`,
  `oneSidedComplexity_thueMorse_eq`, `fCount_table_values`, `gCount_table_values`.
- `int-arxiv.tex`, lines 449–452, 524–528: `firstocc`, `mab`,
  `mabba`, `bijOn_infSlice_firstocc_abpat`, `bijOn_infSlice_firstocc_abbapat`,
  `firstoccAbpatEquiv`, `firstoccAbbapatEquiv`, `ncard_firstocc_abpat_succ`,
  `ncard_firstocc_abbapat_succ`.
- `int-arxiv.tex`, lines 436–444, 480–485, 517–523, 564–569,
  599–603: `oeisA006165`, `oeisA060973`, `oeisA006165_two_mul`, `oeisA006165_two_mul_add_one`,
  `oeisA060973_two_mul`, `oeisA060973_two_mul_add_one`, `fCount_succ_eq_two_mul_oeisA006165`,
  `fCount_succ_sub_two_mul_oeisA006165_int`, `gCount_succ_eq_oeisA060973`,
  `gCount_succ_sub_oeisA060973_int`.

## Formalization notes

See `README.md#formalization-notes` for notes on the subsequent closed-form corollary.
-/

public section

namespace Papers.arxiv_2203_02917

open InfiniteWord TauCeti

/-! ### 1. Pattern-Typed Factor Sets, `fCount`, `gCount`, and Complement Bijections -/

/-- Set of length-`n` Thue-Morse factors whose intertwining sequence equals `p.toSeq`. -/
def factorsWithPattern (n : ℕ) (p : RepeatPattern) : Set (List Bool) :=
  {x ∈ oneSidedLanguageOfLength thueMorse n | intertwiningSeq x = p.toSeq}
/-- Definitional unfolding of `factorsWithPattern`. -/
theorem factorsWithPattern_def (n : ℕ) (p : RepeatPattern) :
    factorsWithPattern n p =
      {x ∈ oneSidedLanguageOfLength thueMorse n | intertwiningSeq x = p.toSeq} := by rfl
/-- Membership characterization for `factorsWithPattern n p`. -/
@[simp, grind =] theorem mem_factorsWithPattern_iff {n : ℕ} {p : RepeatPattern} {x : List Bool} :
    x ∈ factorsWithPattern n p ↔
      x ∈ oneSidedLanguageOfLength thueMorse n ∧ intertwiningSeq x = p.toSeq := by rfl
/-- Finiteness of `factorsWithPattern n p` for every length `n` and stem `p`. -/
theorem factorsWithPattern_finite (n : ℕ) (p : RepeatPattern) :
    (factorsWithPattern n p).Finite :=
  (oneSidedLanguageOfLength_finite thueMorse n).subset fun _ hx ↦
    (mem_factorsWithPattern_iff.1 hx).1

/-- Number `f(n)` of length-`n` Thue-Morse factors with intertwining sequence `(AB)^ω`. -/
noncomputable def fCount (n : ℕ) : ℕ := (factorsWithPattern n .AB).ncard
/-- Definitional unfolding of `fCount`. -/
theorem fCount_def (n : ℕ) : fCount n = (factorsWithPattern n .AB).ncard := by rfl
/-- Number `g(n)` of length-`n` Thue-Morse factors with intertwining sequence `(ABBA)^ω`. -/
noncomputable def gCount (n : ℕ) : ℕ := (factorsWithPattern n .ABBA).ncard
/-- Definitional unfolding of `gCount`. -/
theorem gCount_def (n : ℕ) : gCount n = (factorsWithPattern n .ABBA).ncard := by rfl

/-- At length `0`, no factor has a repeating two-letter intertwining pattern `p.toSeq`. -/
@[simp] theorem factorsWithPattern_zero (p : RepeatPattern) : factorsWithPattern 0 p = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  obtain ⟨hx0, hseq⟩ := mem_factorsWithPattern_iff.1 hx
  rw [oneSidedLanguageOfLength_zero] at hx0; subst hx0
  have hconst : ∀ m, intertwiningSeq [] m = .A := fun m ↦ by
    rw [intertwiningSeq_def]; simp [infSlice_zero]
  cases p
  · have := (hconst 1).symm.trans (congrFun hseq 1); simp [patAB_apply] at this
  · have := (hconst 0).symm.trans (congrFun hseq 0); simp [patBA_apply] at this
  · have := (hconst 1).symm.trans (congrFun hseq 1); simp [patABBA_apply] at this
  · have := (hconst 0).symm.trans (congrFun hseq 0); simp [patBAAB_apply] at this

/-- At length `1`, no factor has a periodic stem `p.toSeq` (`I(0)` and `I(1)` are Thue-Morse). -/
@[simp] theorem factorsWithPattern_one (p : RepeatPattern) : factorsWithPattern 1 p = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  obtain ⟨hx1, hseq⟩ := mem_factorsWithPattern_iff.1 hx
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (length_eq_of_mem_oneSidedLanguageOfLength hx1)
  cases b
  · exact thueMorseAB_ne_repeatPattern p (intertwiningSeq_zero_singleton ▸ hseq)
  · exact thueMorseBA_ne_repeatPattern p (intertwiningSeq_one_singleton ▸ hseq)

private lemma bitCompl_mem_factorsWithPattern {n : ℕ} (hn : 1 ≤ n) {p : RepeatPattern}
    {x : List Bool} (hx : x ∈ factorsWithPattern n p) :
    x.bitCompl ∈ factorsWithPattern n p.swap := by
  obtain ⟨hlang, hseq⟩ := mem_factorsWithPattern_iff.1 hx
  have hlen : x.length = n := length_eq_of_mem_oneSidedLanguageOfLength hlang
  obtain ⟨i, hi⟩ := mem_oneSidedLanguageOfLength_iff.1 hlang
  have hwf : x ∈ oneSidedWordFactors thueMorse :=
    mem_oneSidedWordFactors_iff.2 ⟨i, by simpa [hlen] using hi⟩
  refine mem_factorsWithPattern_iff.2 ⟨bitCompl_mem_oneSidedLanguageOfLength_thueMorse.2 hlang, ?_⟩
  funext m
  rw [intertwiningSeq_bitCompl hwf (List.length_pos_iff.1 (by omega)) m, hseq,
    RepeatPattern.swap_toSeq]

/-- Bitwise complementation gives an explicit bijection between `factorsWithPattern n p` and
`factorsWithPattern n p.swap` for every `1 ≤ n`. -/
def factorsWithPatternComplEquiv {n : ℕ} (hn : 1 ≤ n) (p : RepeatPattern) :
    factorsWithPattern n p ≃ factorsWithPattern n p.swap where
  toFun x := ⟨x.1.bitCompl, bitCompl_mem_factorsWithPattern hn x.2⟩
  invFun y := ⟨y.1.bitCompl, by
    simpa only [RepeatPattern.swap_swap] using bitCompl_mem_factorsWithPattern hn y.2⟩
  left_inv x := Subtype.ext (List.bitCompl_bitCompl x.1)
  right_inv y := Subtype.ext (List.bitCompl_bitCompl y.1)
/-- Evaluation of `factorsWithPatternComplEquiv` on the underlying binary word. -/
@[simp] theorem factorsWithPatternComplEquiv_apply {n : ℕ} (hn : 1 ≤ n) (p : RepeatPattern)
    (x : factorsWithPattern n p) :
    ((factorsWithPatternComplEquiv hn p x : factorsWithPattern n p.swap) : List Bool) =
      (x : List Bool).bitCompl := by rfl
/-- Evaluation of `(factorsWithPatternComplEquiv hn p).symm` on the underlying binary word. -/
@[simp] theorem factorsWithPatternComplEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n) (p : RepeatPattern)
    (y : factorsWithPattern n p.swap) :
    (((factorsWithPatternComplEquiv hn p).symm y : factorsWithPattern n p) : List Bool) =
      (y : List Bool).bitCompl := by rfl

/-- Complement-swapped stems `p` and `p.swap` have equal factor counts at every length `n`. -/
theorem ncard_factorsWithPattern_swap (n : ℕ) (p : RepeatPattern) :
    (factorsWithPattern n p.swap).ncard = (factorsWithPattern n p).ncard := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Set.ncard_def, Set.ncard_def]; exact Nat.card_congr (factorsWithPatternComplEquiv hn p).symm
/-- The number of length-`n` Thue-Morse factors with pattern `(BA)^ω` equals `fCount n`. -/
@[simp] theorem ncard_factorsWithPattern_BA (n : ℕ) :
    (factorsWithPattern n .BA).ncard = fCount n := by
  rw [fCount_def, ← RepeatPattern.swap_AB, ncard_factorsWithPattern_swap]
/-- The number of length-`n` Thue-Morse factors with pattern `(BAAB)^ω` equals `gCount n`. -/
@[simp] theorem ncard_factorsWithPattern_BAAB (n : ℕ) :
    (factorsWithPattern n .BAAB).ncard = gCount n := by
  rw [gCount_def, ← RepeatPattern.swap_ABBA, ncard_factorsWithPattern_swap]

/-- Distinct repeating pattern stems cut out disjoint subsets of length-`n` factors. -/
theorem disjoint_factorsWithPattern (n : ℕ) {p q : RepeatPattern} (hpq : p ≠ q) :
    Disjoint (factorsWithPattern n p) (factorsWithPattern n q) :=
  Set.disjoint_left.2 fun _ hxp hxq ↦ hpq (RepeatPattern.toSeq_injective
    ((mem_factorsWithPattern_iff.1 hxp).2.symm.trans (mem_factorsWithPattern_iff.1 hxq).2))

private lemma union_factorsWithPattern_eq {n : ℕ} (hn : 2 ≤ n) :
    factorsWithPattern n .AB ∪ factorsWithPattern n .BA ∪
      factorsWithPattern n .ABBA ∪ factorsWithPattern n .BAAB =
      oneSidedLanguageOfLength thueMorse n := by
  ext x; simp only [Set.mem_union, mem_factorsWithPattern_iff]
  refine ⟨fun h ↦ by rcases h with ((h | h) | h) | h <;> exact h.1, fun hx ↦ ?_⟩
  obtain ⟨i, rfl⟩ := mem_oneSidedLanguageOfLength_iff.1 hx
  rcases exists_repeatPattern_infSlice i hn with ⟨_ | _ | _ | _, hp⟩
  · exact Or.inl (Or.inl (Or.inl ⟨hx, hp⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hx, hp⟩))
  · exact Or.inl (Or.inr ⟨hx, hp⟩)
  · exact Or.inr ⟨hx, hp⟩

/-- Subword complexity of `thueMorse` equals `2 * fCount n + 2 * gCount n` for `2 ≤ n`. -/
theorem oneSidedComplexity_thueMorse_eq {n : ℕ} (hn : 2 ≤ n) :
    oneSidedComplexity thueMorse n = 2 * fCount n + 2 * gCount n := by
  rw [oneSidedComplexity_def, ← union_factorsWithPattern_eq hn]
  have hd1 := disjoint_factorsWithPattern n (p := .AB) (q := .BA) (by decide)
  have hd2 : Disjoint (factorsWithPattern n .AB ∪ factorsWithPattern n .BA)
      (factorsWithPattern n .ABBA) :=
    Set.disjoint_union_left.2 ⟨disjoint_factorsWithPattern n (by decide),
      disjoint_factorsWithPattern n (by decide)⟩
  have hd3 : Disjoint
      (factorsWithPattern n .AB ∪ factorsWithPattern n .BA ∪ factorsWithPattern n .ABBA)
      (factorsWithPattern n .BAAB) :=
    Set.disjoint_union_left.2 ⟨Set.disjoint_union_left.2
      ⟨disjoint_factorsWithPattern n (by decide), disjoint_factorsWithPattern n (by decide)⟩,
      disjoint_factorsWithPattern n (by decide)⟩
  rw [Set.ncard_union_eq hd3 (((factorsWithPattern_finite n .AB).union
      (factorsWithPattern_finite n .BA)).union (factorsWithPattern_finite n .ABBA))
      (factorsWithPattern_finite n .BAAB),
    Set.ncard_union_eq hd2 ((factorsWithPattern_finite n .AB).union
      (factorsWithPattern_finite n .BA)) (factorsWithPattern_finite n .ABBA),
    Set.ncard_union_eq hd1 (factorsWithPattern_finite n .AB) (factorsWithPattern_finite n .BA),
    ncard_factorsWithPattern_BA, ncard_factorsWithPattern_BAAB, ← fCount_def, ← gCount_def]
  omega

/-! ### 2. First-Occurrence Walnut Predicates and Pattern-Counting Bridges -/

/-- First-order predicate `firstocc(i, n)`: no index `j < i` has `t[j..j+n-1] = t[i..i+n-1]`. -/
def firstocc (i n : ℕ) : Prop := ∀ j < i, ¬ feq i j n
/-- Definitional unfolding of `firstocc`. -/
theorem firstocc_def (i n : ℕ) : firstocc i n = ∀ j < i, ¬ feq i j n := by rfl
/-- Equivalence form of `firstocc`. -/
@[simp, grind =] theorem firstocc_iff {i n : ℕ} : firstocc i n ↔ ∀ j < i, ¬ feq i j n := by rfl
/-- Logical characterization of `firstocc i n` via slice inequality at all `j < i`. -/
theorem firstocc_iff_forall_lt_infSlice_ne (i n : ℕ) :
    firstocc i n ↔
      ∀ j < i, InfiniteWord.infSlice thueMorse j n ≠ InfiniteWord.infSlice thueMorse i n := by
  simp only [firstocc_def, feq_iff_infSlice_eq]

private lemma bijOn_infSlice_firstocc_pred {m : ℕ} (hm : 0 < m) (p : RepeatPattern)
    {P : ℕ → ℕ → Prop}
    (hP : ∀ i, P i m ↔ 0 < m ∧ intertwiningSeq (InfiniteWord.infSlice thueMorse i m) = p.toSeq) :
    Set.BijOn (fun i ↦ InfiniteWord.infSlice thueMorse i m)
      {i : ℕ | firstocc i m ∧ P i m} (factorsWithPattern m p) := by
  refine ⟨fun i hi ↦ mem_factorsWithPattern_iff.2 ⟨mem_oneSidedLanguageOfLength_iff.2 ⟨i, rfl⟩,
    ((hP i).1 hi.2).2⟩, fun i hi j hj heq ↦ ?_, fun x hx ↦ ?_⟩
  · have hi' := (firstocc_iff_forall_lt_infSlice_ne i m).1 hi.1
    have hj' := (firstocc_iff_forall_lt_infSlice_ne j m).1 hj.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hj' i hlt heq
    · exact hi' j hgt heq.symm
  · obtain ⟨hlang, hseq⟩ := mem_factorsWithPattern_iff.1 hx
    have hex : ∃ i : ℕ, InfiniteWord.infSlice thueMorse i m = x :=
      mem_oneSidedLanguageOfLength_iff.1 hlang
    classical
    refine ⟨Nat.find hex, ⟨(firstocc_iff_forall_lt_infSlice_ne _ m).2 fun j hj heq ↦
      Nat.find_min hex hj (heq.trans (Nat.find_spec hex)),
      (hP _).2 ⟨hm, by rw [Nat.find_spec hex, hseq]⟩⟩, Nat.find_spec hex⟩

/-- For `0 < m`, `i ↦ infSlice thueMorse i m` maps `{i | firstocc i m ∧ abpat i m}` bijectively
onto `factorsWithPattern m .AB`. -/
theorem bijOn_infSlice_firstocc_abpat {m : ℕ} (hm : 0 < m) :
    Set.BijOn (fun i ↦ InfiniteWord.infSlice thueMorse i m)
      {i : ℕ | firstocc i m ∧ abpat i m} (factorsWithPattern m .AB) :=
  bijOn_infSlice_firstocc_pred hm .AB fun i ↦ by simpa using abpat_iff_intertwiningSeq_eq_patAB i m
/-- For `0 < m`, `i ↦ infSlice thueMorse i m` maps `{i | firstocc i m ∧ abbapat i m}` bijectively
onto `factorsWithPattern m .ABBA`. -/
theorem bijOn_infSlice_firstocc_abbapat {m : ℕ} (hm : 0 < m) :
    Set.BijOn (fun i ↦ InfiniteWord.infSlice thueMorse i m)
      {i : ℕ | firstocc i m ∧ abbapat i m} (factorsWithPattern m .ABBA) :=
  bijOn_infSlice_firstocc_pred hm .ABBA fun i ↦ by
    simpa using abbapat_iff_intertwiningSeq_eq_patABBA i m

/-- Equivalence between `{i | firstocc i m ∧ abpat i m}` and `factorsWithPattern m .AB`
(`0 < m`). -/
noncomputable def firstoccAbpatEquiv {m : ℕ} (hm : 0 < m) :
    {i : ℕ | firstocc i m ∧ abpat i m} ≃ factorsWithPattern m .AB :=
  (bijOn_infSlice_firstocc_abpat hm).equiv
/-- Evaluation of `firstoccAbpatEquiv` on a first-occurrence index. -/
@[simp] theorem firstoccAbpatEquiv_apply {m : ℕ} (hm : 0 < m)
    (i : {i : ℕ | firstocc i m ∧ abpat i m}) :
    ((firstoccAbpatEquiv hm i : factorsWithPattern m .AB) : List Bool) =
      InfiniteWord.infSlice thueMorse i.1 m := by rfl

/-- Equivalence between `{i | firstocc i m ∧ abbapat i m}` and `factorsWithPattern m .ABBA`
(`0 < m`). -/
noncomputable def firstoccAbbapatEquiv {m : ℕ} (hm : 0 < m) :
    {i : ℕ | firstocc i m ∧ abbapat i m} ≃ factorsWithPattern m .ABBA :=
  (bijOn_infSlice_firstocc_abbapat hm).equiv
/-- Evaluation of `firstoccAbbapatEquiv` on a first-occurrence index. -/
@[simp] theorem firstoccAbbapatEquiv_apply {m : ℕ} (hm : 0 < m)
    (i : {i : ℕ | firstocc i m ∧ abbapat i m}) :
    ((firstoccAbbapatEquiv hm i : factorsWithPattern m .ABBA) : List Bool) =
      InfiniteWord.infSlice thueMorse i.1 m := by rfl

/-- Count of first-occurrence indices `i` satisfying `abpat i (n + 1)` equals `fCount (n + 1)`. -/
theorem ncard_firstocc_abpat_succ (n : ℕ) :
    {i : ℕ | firstocc i (n + 1) ∧ abpat i (n + 1)}.ncard = fCount (n + 1) := by
  rw [fCount_def, Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr (firstoccAbpatEquiv (Nat.succ_pos n))
/-- Count of first-occurrence indices `i` satisfying `abbapat i (n + 1)` equals `gCount (n + 1)`. -/
theorem ncard_firstocc_abbapat_succ (n : ℕ) :
    {i : ℕ | firstocc i (n + 1) ∧ abbapat i (n + 1)}.ncard = gCount (n + 1) := by
  rw [gCount_def, Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr (firstoccAbbapatEquiv (Nat.succ_pos n))

/-- Counting sequence `mab(n)` enumerating `i` with `firstocc(i, n + 1) ∧ abpat(i, n + 1)`. -/
noncomputable def mab (n : ℕ) : ℕ := {i : ℕ | firstocc i (n + 1) ∧ abpat i (n + 1)}.ncard
/-- Definitional unfolding of `mab`. -/
theorem mab_def (n : ℕ) : mab n = {i : ℕ | firstocc i (n + 1) ∧ abpat i (n + 1)}.ncard := by rfl
/-- Identity `mab n = fCount (n + 1)` for all `n : ℕ`. -/
@[simp] theorem mab_eq_fCount_succ (n : ℕ) : mab n = fCount (n + 1) := ncard_firstocc_abpat_succ n

/-- Counting sequence `mabba(n)` enumerating `i` with `firstocc(i, n + 1) ∧ abbapat(i, n + 1)`. -/
noncomputable def mabba (n : ℕ) : ℕ := {i : ℕ | firstocc i (n + 1) ∧ abbapat i (n + 1)}.ncard
/-- Definitional unfolding of `mabba`. -/
theorem mabba_def (n : ℕ) :
    mabba n = {i : ℕ | firstocc i (n + 1) ∧ abbapat i (n + 1)}.ncard := by rfl
/-- Identity `mabba n = gCount (n + 1)` for all `n : ℕ`. -/
@[simp] theorem mabba_eq_gCount_succ (n : ℕ) : mabba n = gCount (n + 1) :=
  ncard_firstocc_abbapat_succ n

/-! ### 3. Base Values, Parity-Partition Recurrences (`n ≥ 2`), and Initial Values (`1 ≤ n ≤ 15`) -/

private lemma mem_oneSidedLanguageOfLength_two_iff {x : List Bool} :
    x ∈ oneSidedLanguageOfLength thueMorse 2 ↔
      x = [false, false] ∨ x = [false, true] ∨ x = [true, false] ∨ x = [true, true] := by
  obtain ⟨h0, h1, h2, h3, _, h5, h6, _⟩ := thueMorse_small_vals
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := mem_oneSidedLanguageOfLength_iff.1 hx
    rw [infSlice_two_eq_pair]; cases thueMorse i <;> cases thueMorse (i + 1) <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact mem_oneSidedLanguageOfLength_iff.2 ⟨5, by simp [infSlice_two_eq_pair, h5, h6]⟩
    · exact mem_oneSidedLanguageOfLength_iff.2 ⟨0, by simp [infSlice_two_eq_pair, h0, h1]⟩
    · exact mem_oneSidedLanguageOfLength_iff.2 ⟨2, by simp [infSlice_two_eq_pair, h2, h3]⟩
    · exact mem_oneSidedLanguageOfLength_iff.2 ⟨1, by simp [infSlice_two_eq_pair, h1, h2]⟩

private lemma thueMorse_not_three_consec (j : ℕ) :
    ¬ (thueMorse j = thueMorse (j + 1) ∧ thueMorse (j + 1) = thueMorse (j + 2)) := by
  rintro ⟨h01, h12⟩
  rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
  · rw [thueMorse_two_mul, thueMorse_two_mul_add_one] at h01
    cases thueMorse q <;> simp at h01
  · rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega,
      show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by omega,
      thueMorse_two_mul, thueMorse_two_mul_add_one] at h12
    cases thueMorse (q + 1) <;> simp at h12

private lemma mem_oneSidedLanguageOfLength_three_iff {x : List Bool} :
    x ∈ oneSidedLanguageOfLength thueMorse 3 ↔
      x = [false, false, true] ∨ x = [false, true, false] ∨ x = [false, true, true] ∨
        x = [true, false, false] ∨ x = [true, false, true] ∨ x = [true, true, false] := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := thueMorse_small_vals
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := mem_oneSidedLanguageOfLength_iff.1 hx
    have hnc := thueMorse_not_three_consec i; rw [infSlice_three_eq_triple]
    cases hb0 : thueMorse i <;> cases hb1 : thueMorse (i + 1) <;>
      cases hb2 : thueMorse (i + 2) <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact mem_oneSidedLanguageOfLength_iff.2 ⟨5, by simp [infSlice_three_eq_triple, h5, h6, h7]⟩
    · exact mem_oneSidedLanguageOfLength_iff.2 ⟨3, by simp [infSlice_three_eq_triple, h3, h4, h5]⟩
    · exact mem_oneSidedLanguageOfLength_iff.2 ⟨0, by simp [infSlice_three_eq_triple, h0, h1, h2]⟩
    · exact mem_oneSidedLanguageOfLength_iff.2 ⟨4, by simp [infSlice_three_eq_triple, h4, h5, h6]⟩
    · exact mem_oneSidedLanguageOfLength_iff.2 ⟨2, by simp [infSlice_three_eq_triple, h2, h3, h4]⟩
    · exact mem_oneSidedLanguageOfLength_iff.2 ⟨1, by simp [infSlice_three_eq_triple, h1, h2, h3]⟩

/-- Exact length-`2` Thue-Morse factor set with intertwining sequence `(AB)^ω`. -/
theorem factorsWithPattern_two_AB :
    factorsWithPattern 2 .AB = {[false, true], [true, true]} := by
  ext x; simp only [mem_factorsWithPattern_iff, mem_oneSidedLanguageOfLength_two_iff,
    RepeatPattern.toSeq_AB, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hseq⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hx with rfl | rfl | rfl | rfl
    · have := congrFun (intertwiningSeq_00.symm.trans hseq) 0; simp at this
    · exact Or.inl rfl
    · have := congrFun (intertwiningSeq_10.symm.trans hseq) 0; simp at this
    · exact Or.inr rfl
  · rcases h with rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), intertwiningSeq_01⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), intertwiningSeq_11⟩

/-- At length `2`, no Thue-Morse factor has intertwining sequence `(ABBA)^ω`. -/
@[simp] theorem factorsWithPattern_two_ABBA : factorsWithPattern 2 .ABBA = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  obtain ⟨hlang, hseq⟩ := mem_factorsWithPattern_iff.1 hx
  rcases intertwiningSeq_of_length_two hlang with h | h
  · have := congrFun (h.symm.trans hseq) 2; simp at this
  · have := congrFun (h.symm.trans hseq) 0; simp at this

/-- Exact length-`3` Thue-Morse factor set with intertwining sequence `(AB)^ω`. -/
theorem factorsWithPattern_three_AB :
    factorsWithPattern 3 .AB = {[false, true, true], [true, true, false]} := by
  ext x; simp only [mem_factorsWithPattern_iff, mem_oneSidedLanguageOfLength_three_iff,
    RepeatPattern.toSeq_AB, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hseq⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have := congrFun (intertwiningSeq_001.symm.trans hseq) 0; simp at this
    · have := congrFun (intertwiningSeq_010.symm.trans hseq) 0; simp at this
    · exact Or.inl rfl
    · have := congrFun (intertwiningSeq_100.symm.trans hseq) 0; simp at this
    · have := congrFun (intertwiningSeq_101.symm.trans hseq) 2; simp at this
    · exact Or.inr rfl
  · rcases h with rfl | rfl
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), intertwiningSeq_011⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), intertwiningSeq_110⟩

/-- Exact length-`3` Thue-Morse factor set with intertwining sequence `(ABBA)^ω`. -/
theorem factorsWithPattern_three_ABBA : factorsWithPattern 3 .ABBA = {[true, false, true]} := by
  ext x; simp only [mem_factorsWithPattern_iff, mem_oneSidedLanguageOfLength_three_iff,
    RepeatPattern.toSeq_ABBA, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hseq⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have := congrFun (intertwiningSeq_001.symm.trans hseq) 0; simp at this
    · have := congrFun (intertwiningSeq_010.symm.trans hseq) 0; simp at this
    · have := congrFun (intertwiningSeq_011.symm.trans hseq) 2; simp at this
    · have := congrFun (intertwiningSeq_100.symm.trans hseq) 0; simp at this
    · rfl
    · have := congrFun (intertwiningSeq_110.symm.trans hseq) 2; simp at this
  · subst h; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), intertwiningSeq_101⟩

/-- Base value `fCount 0 = 0`. -/
@[simp] theorem fCount_zero : fCount 0 = 0 := by simp [fCount_def]
/-- Base value `fCount 1 = 0`. -/
@[simp] theorem fCount_one : fCount 1 = 0 := by simp [fCount_def]
/-- Base value `fCount 2 = 2`. -/
@[simp] theorem fCount_two : fCount 2 = 2 := by
  rw [fCount_def, factorsWithPattern_two_AB, Set.ncard_pair (by decide)]
/-- Base value `fCount 3 = 2`. -/
@[simp] theorem fCount_three : fCount 3 = 2 := by
  rw [fCount_def, factorsWithPattern_three_AB, Set.ncard_pair (by decide)]
/-- Base value `gCount 0 = 0`. -/
@[simp] theorem gCount_zero : gCount 0 = 0 := by simp [gCount_def]
/-- Base value `gCount 1 = 0`. -/
@[simp] theorem gCount_one : gCount 1 = 0 := by simp [gCount_def]
/-- Base value `gCount 2 = 0`. -/
@[simp] theorem gCount_two : gCount 2 = 0 := by simp [gCount_def]
/-- Base value `gCount 3 = 1`. -/
@[simp] theorem gCount_three : gCount 3 = 1 := by
  rw [gCount_def, factorsWithPattern_three_ABBA, Set.ncard_singleton]

private def parityFactors (par : ℕ → ℕ) (m : ℕ) (p : RepeatPattern) : Set (List Bool) :=
  {x | ∃ i : ℕ, InfiniteWord.infSlice thueMorse (par i) m = x ∧ intertwiningSeq x = p.toSeq}

private lemma even_union_odd_factorsWithPattern (m : ℕ) (p : RepeatPattern) :
    parityFactors (2 * ·) m p ∪ parityFactors (2 * · + 1) m p = factorsWithPattern m p := by
  ext x; simp only [Set.mem_union, parityFactors, Set.mem_ofPred_eq, mem_factorsWithPattern_iff,
    mem_oneSidedLanguageOfLength_iff]
  refine ⟨fun h ↦ ?_, fun ⟨⟨k, hk⟩, hseq⟩ ↦ ?_⟩
  · rcases h with ⟨i, hi, hseq⟩ | ⟨i, hi, hseq⟩
    · exact ⟨⟨2 * i, hi⟩, hseq⟩
    · exact ⟨⟨2 * i + 1, hi⟩, hseq⟩
  · rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · exact Or.inl ⟨i, hk, hseq⟩
    · exact Or.inr ⟨i, hk, hseq⟩

private lemma disjoint_even_odd_factorsWithPattern {m : ℕ} (hm : 4 ≤ m) (p : RepeatPattern) :
    Disjoint (parityFactors (2 * ·) m p) (parityFactors (2 * · + 1) m p) :=
  Set.disjoint_left.2 fun _ ⟨i, hi, _⟩ ⟨j, hj, _⟩ ↦ not_odd_occ_of_even_slice hm
    (isOccOrCompl_iff.2 (Or.inl (by simpa [length_infSlice] using hj.trans hi.symm)))

private def tmExpand (y : List Bool) : List Bool := y.flatMap fun b ↦ [b, !b]

private lemma infSlice_two_mul_eq_tmExpand (i m : ℕ) :
    InfiniteWord.infSlice thueMorse (2 * i) (2 * m) =
      tmExpand (InfiniteWord.infSlice thueMorse i m) := by
  induction m with
  | zero => simp [tmExpand, infSlice_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, infSlice_add, ih, infSlice_add, infSlice_one,
      infSlice_two_eq_pair, show 2 * i + 2 * m = 2 * (i + m) by omega, thueMorse_two_mul,
      thueMorse_two_mul_add_one]
    simp [tmExpand, List.flatMap_append]

private lemma ncard_parityFactors_eq {m₁ m₂ : ℕ} {par : ℕ → ℕ} {Φ : List Bool → List Bool}
    (p : RepeatPattern)
    (hslice : ∀ i, Φ (InfiniteWord.infSlice thueMorse i m₁) =
      InfiniteWord.infSlice thueMorse (par i) m₂)
    (hscale : ∀ i, intertwiningSeq (InfiniteWord.infSlice thueMorse (par i) m₂) =
      intertwiningSeq (InfiniteWord.infSlice thueMorse i m₁))
    (hinj : ∀ i j,
      InfiniteWord.infSlice thueMorse (par i) m₂ = InfiniteWord.infSlice thueMorse (par j) m₂ →
      InfiniteWord.infSlice thueMorse i m₁ = InfiniteWord.infSlice thueMorse j m₁) :
    (parityFactors par m₂ p).ncard = (factorsWithPattern m₁ p).ncard := by
  have hbij : Set.BijOn Φ (factorsWithPattern m₁ p) (parityFactors par m₂ p) := by
    refine ⟨fun y hy ↦ ?_, fun y₁ hy₁ y₂ hy₂ heq ↦ ?_, fun x ⟨i, hx, hseq⟩ ↦ ?_⟩
    · obtain ⟨hlang, hseq⟩ := mem_factorsWithPattern_iff.1 hy
      obtain ⟨i, rfl⟩ := mem_oneSidedLanguageOfLength_iff.1 hlang
      exact ⟨i, (hslice i).symm, by rw [hslice i, hscale i, hseq]⟩
    · obtain ⟨i, rfl⟩ := mem_oneSidedLanguageOfLength_iff.1 (mem_factorsWithPattern_iff.1 hy₁).1
      obtain ⟨j, rfl⟩ := mem_oneSidedLanguageOfLength_iff.1 (mem_factorsWithPattern_iff.1 hy₂).1
      rw [hslice i, hslice j] at heq; exact hinj i j heq
    · subst hx; exact ⟨InfiniteWord.infSlice thueMorse i m₁, mem_factorsWithPattern_iff.2
        ⟨mem_oneSidedLanguageOfLength_iff.2 ⟨i, rfl⟩, (hscale i).symm.trans hseq⟩, hslice i⟩
  rw [Set.ncard_def, Set.ncard_def]; exact Nat.card_congr hbij.equiv.symm

/-- Even-length dyadic recurrence for `factorsWithPattern`: for `2 ≤ n` and every `p`,
`(factorsWithPattern (2 * n) p).ncard` equals the sum of counts at `n` and `n + 1`. -/
theorem ncard_factorsWithPattern_two_mul {n : ℕ} (hn : 2 ≤ n) (p : RepeatPattern) :
    (factorsWithPattern (2 * n) p).ncard =
      (factorsWithPattern n p).ncard + (factorsWithPattern (n + 1) p).ncard := by
  have hunion := even_union_odd_factorsWithPattern (2 * n) p
  have hfin := factorsWithPattern_finite (2 * n) p
  have hev := ncard_parityFactors_eq (par := (2 * ·)) (Φ := tmExpand) p
    (fun i ↦ (infSlice_two_mul_eq_tmExpand i n).symm)
    (fun i ↦ intertwiningSeq_infSlice_even_even i hn)
    (fun i j h ↦ (infSlice_even_even_eq_iff j i n).1 h)
  have hodd := ncard_parityFactors_eq (par := (2 * · + 1))
    (Φ := fun y ↦ ((tmExpand y).drop 1).take (2 * n)) p
    (fun i ↦ by rw [← infSlice_two_mul_eq_tmExpand, infSlice_drop, infSlice_take,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.min_eq_left (by omega)])
    (fun i ↦ intertwiningSeq_infSlice_odd_even i hn)
    (fun i j h ↦ (infSlice_odd_even_eq_iff j i (by omega)).1 h)
  rw [← hunion, Set.ncard_union_eq (disjoint_even_odd_factorsWithPattern (by omega) p)
    (hfin.subset (hunion ▸ Set.subset_union_left))
    (hfin.subset (hunion ▸ Set.subset_union_right)), hev, hodd]

/-- Odd-length dyadic recurrence for `factorsWithPattern`: for `2 ≤ n` and every `p`,
`(factorsWithPattern (2 * n + 1) p).ncard = 2 * (factorsWithPattern (n + 1) p).ncard`. -/
theorem ncard_factorsWithPattern_two_mul_add_one {n : ℕ} (hn : 2 ≤ n) (p : RepeatPattern) :
    (factorsWithPattern (2 * n + 1) p).ncard = 2 * (factorsWithPattern (n + 1) p).ncard := by
  have hunion := even_union_odd_factorsWithPattern (2 * n + 1) p
  have hfin := factorsWithPattern_finite (2 * n + 1) p
  have hev := ncard_parityFactors_eq (par := (2 * ·))
    (Φ := fun y ↦ (tmExpand y).take (2 * n + 1)) p
    (fun i ↦ by rw [← infSlice_two_mul_eq_tmExpand, infSlice_take, Nat.min_eq_left (by omega)])
    (fun i ↦ intertwiningSeq_infSlice_even_odd i hn)
    (fun i j h ↦ (infSlice_even_odd_eq_iff j i n).1 h)
  have hodd := ncard_parityFactors_eq (par := (2 * · + 1)) (Φ := fun y ↦ (tmExpand y).drop 1) p
    (fun i ↦ by rw [← infSlice_two_mul_eq_tmExpand, infSlice_drop,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega])
    (fun i ↦ intertwiningSeq_infSlice_odd_odd i hn)
    (fun i j h ↦ (infSlice_odd_odd_eq_iff j i n).1 h)
  rw [← hunion, Set.ncard_union_eq (disjoint_even_odd_factorsWithPattern (by omega) p)
    (hfin.subset (hunion ▸ Set.subset_union_left))
    (hfin.subset (hunion ▸ Set.subset_union_right)), hev, hodd]; omega

/-- Even-length dyadic recurrence `fCount (2 * n) = fCount n + fCount (n + 1)` for `2 ≤ n`. -/
theorem fCount_two_mul {n : ℕ} (hn : 2 ≤ n) : fCount (2 * n) = fCount n + fCount (n + 1) := by
  simp only [fCount_def, ncard_factorsWithPattern_two_mul hn .AB]
/-- Odd-length dyadic recurrence `fCount (2 * n + 1) = 2 * fCount (n + 1)` for `2 ≤ n`. -/
theorem fCount_two_mul_add_one {n : ℕ} (hn : 2 ≤ n) :
    fCount (2 * n + 1) = 2 * fCount (n + 1) := by
  simp only [fCount_def, ncard_factorsWithPattern_two_mul_add_one hn .AB]
/-- Even-length dyadic recurrence `gCount (2 * n) = gCount n + gCount (n + 1)` for `2 ≤ n`. -/
theorem gCount_two_mul {n : ℕ} (hn : 2 ≤ n) : gCount (2 * n) = gCount n + gCount (n + 1) := by
  simp only [gCount_def, ncard_factorsWithPattern_two_mul hn .ABBA]
/-- Odd-length dyadic recurrence `gCount (2 * n + 1) = 2 * gCount (n + 1)` for `2 ≤ n`. -/
theorem gCount_two_mul_add_one {n : ℕ} (hn : 2 ≤ n) :
    gCount (2 * n + 1) = 2 * gCount (n + 1) := by
  simp only [gCount_def, ncard_factorsWithPattern_two_mul_add_one hn .ABBA]

/-- Explicit values of `fCount n` for `1 ≤ n ≤ 15`:
`[0, 2, 2, 4, 4, 6, 8, 8, 8, 10, 12, 14, 16, 16, 16]`. -/
theorem fCount_table_values :
    fCount 1 = 0 ∧ fCount 2 = 2 ∧ fCount 3 = 2 ∧ fCount 4 = 4 ∧ fCount 5 = 4 ∧
      fCount 6 = 6 ∧ fCount 7 = 8 ∧ fCount 8 = 8 ∧ fCount 9 = 8 ∧ fCount 10 = 10 ∧
      fCount 11 = 12 ∧ fCount 12 = 14 ∧ fCount 13 = 16 ∧ fCount 14 = 16 ∧ fCount 15 = 16 := by
  have h4 : fCount 4 = 4 := by simpa using fCount_two_mul (n := 2) (by omega)
  have h5 : fCount 5 = 4 := by simpa using fCount_two_mul_add_one (n := 2) (by omega)
  have h6 : fCount 6 = 6 := by simpa [h4] using fCount_two_mul (n := 3) (by omega)
  have h7 : fCount 7 = 8 := by simpa [h4] using fCount_two_mul_add_one (n := 3) (by omega)
  have h8 : fCount 8 = 8 := by simpa [h4, h5] using fCount_two_mul (n := 4) (by omega)
  have h9 : fCount 9 = 8 := by simpa [h5] using fCount_two_mul_add_one (n := 4) (by omega)
  have h10 : fCount 10 = 10 := by simpa [h5, h6] using fCount_two_mul (n := 5) (by omega)
  have h11 : fCount 11 = 12 := by simpa [h6] using fCount_two_mul_add_one (n := 5) (by omega)
  have h12 : fCount 12 = 14 := by simpa [h6, h7] using fCount_two_mul (n := 6) (by omega)
  have h13 : fCount 13 = 16 := by simpa [h7] using fCount_two_mul_add_one (n := 6) (by omega)
  have h14 : fCount 14 = 16 := by simpa [h7, h8] using fCount_two_mul (n := 7) (by omega)
  have h15 : fCount 15 = 16 := by simpa [h8] using fCount_two_mul_add_one (n := 7) (by omega)
  exact ⟨fCount_one, fCount_two, fCount_three, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15⟩

/-- Explicit values of `gCount n` for `1 ≤ n ≤ 15`:
`[0, 0, 1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 4, 5, 6]`. -/
theorem gCount_table_values :
    gCount 1 = 0 ∧ gCount 2 = 0 ∧ gCount 3 = 1 ∧ gCount 4 = 1 ∧ gCount 5 = 2 ∧
      gCount 6 = 2 ∧ gCount 7 = 2 ∧ gCount 8 = 3 ∧ gCount 9 = 4 ∧ gCount 10 = 4 ∧
      gCount 11 = 4 ∧ gCount 12 = 4 ∧ gCount 13 = 4 ∧ gCount 14 = 5 ∧ gCount 15 = 6 := by
  have h4 : gCount 4 = 1 := by simpa using gCount_two_mul (n := 2) (by omega)
  have h5 : gCount 5 = 2 := by simpa using gCount_two_mul_add_one (n := 2) (by omega)
  have h6 : gCount 6 = 2 := by simpa [h4] using gCount_two_mul (n := 3) (by omega)
  have h7 : gCount 7 = 2 := by simpa [h4] using gCount_two_mul_add_one (n := 3) (by omega)
  have h8 : gCount 8 = 3 := by simpa [h4, h5] using gCount_two_mul (n := 4) (by omega)
  have h9 : gCount 9 = 4 := by simpa [h5] using gCount_two_mul_add_one (n := 4) (by omega)
  have h10 : gCount 10 = 4 := by simpa [h5, h6] using gCount_two_mul (n := 5) (by omega)
  have h11 : gCount 11 = 4 := by simpa [h6] using gCount_two_mul_add_one (n := 5) (by omega)
  have h12 : gCount 12 = 4 := by simpa [h6, h7] using gCount_two_mul (n := 6) (by omega)
  have h13 : gCount 13 = 4 := by simpa [h7] using gCount_two_mul_add_one (n := 6) (by omega)
  have h14 : gCount 14 = 5 := by simpa [h7, h8] using gCount_two_mul (n := 7) (by omega)
  have h15 : gCount 15 = 6 := by simpa [h8] using gCount_two_mul_add_one (n := 7) (by omega)
  exact ⟨gCount_one, gCount_two, gCount_three, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15⟩

/-! ### 4. OEIS Sequences `A006165` and `A060973` and Main Counting Identities -/

/-- OEIS sequence `A006165` defined by its binary dyadic recurrence with `oeisA006165 0 = 1` and
`oeisA006165 1 = 1`. -/
def oeisA006165 : ℕ → ℕ
  | 0 => 1 | 1 => 1
  | m + 2 =>
    if (m + 2) % 2 = 0 then
      2 * oeisA006165 ((m + 2) / 2) - (if (m + 2) / 2 = 1 then 1 else 0)
    else oeisA006165 ((m + 2) / 2 + 1) + oeisA006165 ((m + 2) / 2)
/-- Base value `oeisA006165 0 = 1`. -/
@[simp] theorem oeisA006165_zero : oeisA006165 0 = 1 := by rw [oeisA006165]
/-- Base value `oeisA006165 1 = 1`. -/
@[simp] theorem oeisA006165_one : oeisA006165 1 = 1 := by rw [oeisA006165]
/-- Base value `oeisA006165 2 = 1`. -/
@[simp] theorem oeisA006165_two : oeisA006165 2 = 1 := by rw [oeisA006165]; simp
/-- Even-index recurrence for `oeisA006165` with Iverson corrections at `n = 0` and `n = 1`. -/
theorem oeisA006165_two_mul (n : ℕ) :
    oeisA006165 (2 * n) =
      2 * oeisA006165 n - (if n = 0 then 1 else 0) - (if n = 1 then 1 else 0) := by
  rcases n with _ | _ | k
  · simp
  · simp
  · change oeisA006165 (2 * k + 2 + 2) = _; rw [oeisA006165]
    have hev : (2 * k + 2 + 2) % 2 = 0 := by omega
    have hdiv : (2 * k + 2 + 2) / 2 = k + 2 := by omega
    simp [hev, hdiv]
/-- Odd-index recurrence for `oeisA006165` with Iverson correction at `n = 0`. -/
theorem oeisA006165_two_mul_add_one (n : ℕ) :
    oeisA006165 (2 * n + 1) =
      oeisA006165 (n + 1) + oeisA006165 n - (if n = 0 then 1 else 0) := by
  rcases n with _ | k
  · simp
  · change oeisA006165 (2 * k + 1 + 2) = _; rw [oeisA006165]
    have hdiv : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    simp [hdiv]

/-- Strict positivity `1 ≤ oeisA006165 n` for all `n : ℕ`. -/
theorem oeisA006165_pos (n : ℕ) : 1 ≤ oeisA006165 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 3
    · interval_cases n <;> simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [oeisA006165_two_mul]; have := ih k (by omega)
        simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, ↓reduceIte]; omega
      · rw [oeisA006165_two_mul_add_one]; have := ih k (by omega); have := ih (k + 1) (by omega)
        simp only [show k ≠ 0 by omega, ↓reduceIte]; omega

/-- Exact `ℤ`-cast even-index recurrence for `oeisA006165` (free of `ℕ`-subtraction truncation). -/
theorem oeisA006165_two_mul_int (n : ℕ) :
    (oeisA006165 (2 * n) : ℤ) =
      2 * (oeisA006165 n : ℤ) - (if n = 0 then 1 else 0) - (if n = 1 then 1 else 0) := by
  have h := oeisA006165_two_mul n; have hpos := oeisA006165_pos n; split_ifs at h ⊢ <;> omega
/-- Exact `ℤ`-cast odd-index recurrence for `oeisA006165` (free of `ℕ`-subtraction truncation). -/
theorem oeisA006165_two_mul_add_one_int (n : ℕ) :
    (oeisA006165 (2 * n + 1) : ℤ) =
      (oeisA006165 (n + 1) : ℤ) + (oeisA006165 n : ℤ) - (if n = 0 then 1 else 0) := by
  have h := oeisA006165_two_mul_add_one n; have hpos := oeisA006165_pos n
  split_ifs at h ⊢ <;> omega

/-- OEIS sequence `A060973` defined by its binary dyadic recurrence with `oeisA060973 0 = 0` and
`oeisA060973 1 = 0`. -/
def oeisA060973 : ℕ → ℕ
  | 0 => 0 | 1 => 0
  | m + 2 =>
    if (m + 2) % 2 = 0 then
      2 * oeisA060973 ((m + 2) / 2) + (if (m + 2) / 2 = 1 then 1 else 0)
    else oeisA060973 ((m + 2) / 2 + 1) + oeisA060973 ((m + 2) / 2)
/-- Base value `oeisA060973 0 = 0`. -/
@[simp] theorem oeisA060973_zero : oeisA060973 0 = 0 := by rw [oeisA060973]
/-- Base value `oeisA060973 1 = 0`. -/
@[simp] theorem oeisA060973_one : oeisA060973 1 = 0 := by rw [oeisA060973]
/-- Base value `oeisA060973 2 = 1`. -/
@[simp] theorem oeisA060973_two : oeisA060973 2 = 1 := by rw [oeisA060973]; simp
/-- Even-index recurrence for `oeisA060973` with Iverson correction at `n = 1`. -/
theorem oeisA060973_two_mul (n : ℕ) :
    oeisA060973 (2 * n) = 2 * oeisA060973 n + (if n = 1 then 1 else 0) := by
  rcases n with _ | _ | k
  · simp
  · simp
  · change oeisA060973 (2 * k + 2 + 2) = _; rw [oeisA060973]
    have hev : (2 * k + 2 + 2) % 2 = 0 := by omega
    have hdiv : (2 * k + 2 + 2) / 2 = k + 2 := by omega
    simp [hev, hdiv]
/-- Odd-index recurrence for `oeisA060973`. -/
theorem oeisA060973_two_mul_add_one (n : ℕ) :
    oeisA060973 (2 * n + 1) = oeisA060973 (n + 1) + oeisA060973 n := by
  rcases n with _ | k
  · simp
  · change oeisA060973 (2 * k + 1 + 2) = _; rw [oeisA060973]
    have hdiv : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    simp [hdiv]
/-- Exact `ℤ`-cast even-index recurrence for `oeisA060973`. -/
theorem oeisA060973_two_mul_int (n : ℕ) :
    (oeisA060973 (2 * n) : ℤ) = 2 * (oeisA060973 n : ℤ) + (if n = 1 then 1 else 0) := by
  have h := oeisA060973_two_mul n; split_ifs at h ⊢ <;> omega
/-- Exact `ℤ`-cast odd-index recurrence for `oeisA060973`. -/
theorem oeisA060973_two_mul_add_one_int (n : ℕ) :
    (oeisA060973 (2 * n + 1) : ℤ) = (oeisA060973 (n + 1) : ℤ) + (oeisA060973 n : ℤ) := by
  exact_mod_cast oeisA060973_two_mul_add_one n

/-- Main counting identity for `(AB)^ω`: `fCount (n + 1) = 2 * oeisA006165 n` for all `1 ≤ n`. -/
theorem fCount_succ_eq_two_mul_oeisA006165 {n : ℕ} (hn : 1 ≤ n) :
    fCount (n + 1) = 2 * oeisA006165 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn3 : n < 3
    · interval_cases n <;> simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [fCount_two_mul_add_one (by omega), ih k (by omega) (by omega), oeisA006165_two_mul]
        simp [show k ≠ 0 by omega, show k ≠ 1 by omega]
      · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, fCount_two_mul (by omega),
          ih k (by omega) (by omega), ih (k + 1) (by omega) (by omega), oeisA006165_two_mul_add_one]
        simp only [show k ≠ 0 by omega, ↓reduceIte, Nat.sub_zero]; omega

/-- Difference identity `(fCount (n + 1) : ℤ) - 2 * (oeisA006165 n : ℤ) = -2 * [n = 0]` for all
`n : ℕ`. -/
theorem fCount_succ_sub_two_mul_oeisA006165_int (n : ℕ) :
    (fCount (n + 1) : ℤ) - 2 * (oeisA006165 n : ℤ) = if n = 0 then -2 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [Nat.ne_of_gt hn, fCount_succ_eq_two_mul_oeisA006165 hn]

/-- Main counting identity for `(ABBA)^ω`: `gCount (n + 1) = oeisA060973 n` for all `n : ℕ`. -/
theorem gCount_succ_eq_oeisA060973 (n : ℕ) : gCount (n + 1) = oeisA060973 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn3 : n < 3
    · interval_cases n <;> simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [gCount_two_mul_add_one (by omega), ih k (by omega), oeisA060973_two_mul]
        simp [show k ≠ 1 by omega]
      · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, gCount_two_mul (by omega),
          ih k (by omega), ih (k + 1) (by omega), oeisA060973_two_mul_add_one]; omega

/-- Difference identity `(gCount (n + 1) : ℤ) - (oeisA060973 n : ℤ) = 0` for all `n : ℕ`. -/
theorem gCount_succ_sub_oeisA060973_int (n : ℕ) :
    (gCount (n + 1) : ℤ) - (oeisA060973 n : ℤ) = 0 := by
  simp [gCount_succ_eq_oeisA060973 n]

end Papers.arxiv_2203_02917
