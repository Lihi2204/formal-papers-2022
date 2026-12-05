module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Moss, Brynn Harrington, Emily Hoppe,
   "Parsing Expression GLL", arXiv:2205.04600, https://arxiv.org/abs/2205.04600. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Finset.Basic

/-!
# Multi-Token Maximal-Munch Lexing and `testSelect`

Formalization of Section 4.1 (`main.tex:311-330`) and Figure 9 (`test-select`, `main.tex:318-330`)
of Moss, Harrington, and Hoppe, *Parsing Expression GLL* (`arXiv:2205.04600`).

## Main definitions

- `Papers.arxiv_2205_04600.TokenLexer`: regular-expression lexer assigning each token `t : T` a
  `RegularExpression Ch` (reusing `Mathlib.Computability.RegularExpressions`).
- `Papers.arxiv_2205_04600.TokenLexer.maxExtent`: maximal right extent `r ≥ i` matched by a
  single token starting at input index `i`.
- `Papers.arxiv_2205_04600.TokenLexer.tokens`: multi-token map `tokens(i)` returning all
  matching tokens at position `i` paired with their greatest right extent (`main.tex:315`).
- `Papers.arxiv_2205_04600.charLexer`: scannerless single-character specialization.
- `Papers.arxiv_2205_04600.testSelect`: Figure 9 (`main.tex:321-328`) lookahead filter against
  nullability and `FIRST(L)` sets.

## Main results

- `Papers.arxiv_2205_04600.TokenLexer.maxExtent_eq_some_iff`: exact characterization of maximal
  right extent for each token.
- `Papers.arxiv_2205_04600.charLexer_maxExtent_eq_some_iff`: single-character scannerless
  lexing matches `s[i]? = some a` with extent `i + 1`.
- `Papers.arxiv_2205_04600.testSelect_eq_none_iff` and
  `Papers.arxiv_2205_04600.testSelect_eq_some_spec`: exact soundness and maximality of
  `testSelect` (Figure 9, `main.tex:321-328`).
- `Papers.arxiv_2205_04600.testSelect_singleton_terminal`: for a non-nullable singleton terminal
  `FIRST(L) = {a}`, `testSelect` returns the exact maximal extent of `a` iff `a` matches at `cI`.
-/

public section

namespace Papers.arxiv_2205_04600

universe u v

/-- A regular-expression lexer over character alphabet `Σ` and token set `T` (`main.tex:314-315`),
built directly on Mathlib's `RegularExpression`. -/
@[ext]
structure TokenLexer (Ch : Type u) (T : Type v) : Type (max u v) where
  /-- Regular expression defining the lexemes of each token `t : T`. -/
  regex : T → RegularExpression Ch

/-- The slice `s[i..r)` of `s` from index `i` (inclusive) to `r` (exclusive). -/
def listSlice {Ch : Type u} (s : List Ch) (i r : ℕ) : List Ch :=
  (s.drop i).take (r - i)

/-- Self-slice `s[i..i)` is empty. -/
@[simp]
theorem listSlice_self {Ch : Type u} (s : List Ch) (i : ℕ) : listSlice s i i = [] := by
  simp [listSlice]

/-- Full-list slice `s[0..s.length)` equals `s`. -/
@[simp]
theorem listSlice_zero_length {Ch : Type u} (s : List Ch) : listSlice s 0 s.length = s := by
  simp [listSlice]

/-- Length of `listSlice s i k` when `i ≤ k ≤ s.length`. -/
theorem listSlice_length {Ch : Type u} (s : List Ch) {i k : ℕ} (hik : i ≤ k) (hks : k ≤ s.length) :
    (listSlice s i k).length = k - i := by
  unfold listSlice
  rw [List.length_take, List.length_drop]
  omega

/-- Concatenation of adjacent slices `s[a..b) ++ s[b..c) = s[a..c)`. -/
theorem listSlice_append {Ch : Type u} (s : List Ch) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    listSlice s a c = listSlice s a b ++ listSlice s b c := by
  unfold listSlice
  have hsplit : c - a = (b - a) + (c - b) := by omega
  rw [hsplit, List.take_add, List.drop_drop]
  have hab' : a + (b - a) = b := by omega
  rw [hab']

/-- Unit-length slice when `s[j]? = some a`. -/
theorem listSlice_step {Ch : Type u} {s : List Ch} {j : ℕ} {a : Ch} (hget : s[j]? = some a) :
    listSlice s j (j + 1) = [a] := by
  have hj : j < s.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget
  have ha : s[j] = a := by simpa [List.getElem?_eq_getElem hj] using hget
  unfold listSlice
  rw [List.drop_eq_getElem_cons hj, Nat.add_sub_cancel_left]
  simp [ha]

/-- Prefix of a slice `listSlice s i k` of length `m ≤ k - i`. -/
theorem take_listSlice {Ch : Type u} (s : List Ch) {i k m : ℕ} (hm : m ≤ k - i) :
    (listSlice s i k).take m = listSlice s i (i + m) := by
  unfold listSlice
  rw [List.take_take, Nat.min_eq_left hm, Nat.add_sub_cancel_left]

/-- Suffix of a slice `listSlice s i k` after dropping `m` elements. -/
theorem drop_listSlice {Ch : Type u} (s : List Ch) (i k m : ℕ) :
    (listSlice s i k).drop m = listSlice s (i + m) k := by
  unfold listSlice
  rw [List.drop_take, List.drop_drop]
  have hsub : k - i - m = k - (i + m) := by omega
  rw [hsub]

/-- Characterization of singleton slices `listSlice s j k = [a]` when `j ≤ k ≤ s.length`. -/
theorem listSlice_eq_singleton_iff {Ch : Type u} {s : List Ch} {j k : ℕ} {a : Ch}
    (hjk : j ≤ k) (hks : k ≤ s.length) :
    listSlice s j k = [a] ↔ s[j]? = some a ∧ k = j + 1 := by
  constructor
  · intro h
    have hlen : k - j = 1 := by
      have := congrArg List.length h
      rw [listSlice_length s hjk hks, List.length_singleton] at this
      exact this
    have hkj : k = j + 1 := by omega
    subst hkj
    have hj : j < s.length := by omega
    unfold listSlice at h
    rw [List.drop_eq_getElem_cons hj, Nat.add_sub_cancel_left] at h
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at h
    exact ⟨by rw [List.getElem?_eq_getElem hj, h], rfl⟩
  · rintro ⟨hget, rfl⟩
    exact listSlice_step hget

/-- If `listSlice s i k = []` and `i ≤ k ≤ s.length`, then `i = k`. -/
theorem eq_of_listSlice_eq_nil {Ch : Type u} {s : List Ch} {i k : ℕ}
    (hik : i ≤ k) (hks : k ≤ s.length) (h : listSlice s i k = []) : i = k := by
  have hlen := congrArg List.length h
  rw [listSlice_length s hik hks, List.length_nil] at hlen
  omega

/-- The canonical scannerless single-character lexer over alphabet `Σ`: each character `a : Σ`
is matched by `RegularExpression.char a`. -/
def charLexer (Ch : Type u) : TokenLexer Ch Ch where
  regex a := .char a

section LexerAPI

variable {Ch : Type u} {T : Type v} [DecidableEq Ch]

/-- Recursive search for the greatest right extent `r` with `i ≤ r ≤ bound` such that
`listSlice s i r` matches `P`. -/
def maxExtentAux (P : RegularExpression Ch) (s : List Ch) (i : ℕ) : ℕ → Option ℕ
  | 0 =>
    if i = 0 ∧ P.rmatch [] then some 0 else none
  | m + 1 =>
    if i ≤ m + 1 ∧ P.rmatch (listSlice s i (m + 1)) then
      some (m + 1)
    else
      maxExtentAux P s i m

/-- Maximal right extent `r` (`i ≤ r ≤ s.length`) of token `t` matching starting at position `i`
in `s`, or `none` if no slice `s[i..r)` matches `L.regex t` (`main.tex:315`). -/
def TokenLexer.maxExtent (L : TokenLexer Ch T) (s : List Ch) (i : ℕ) (t : T) : Option ℕ :=
  if i ≤ s.length then maxExtentAux (L.regex t) s i s.length else none

/-- Multi-token maximal-munch lexer `tokens(i)` (`main.tex:315`): given an explicit list of
available token types, returns all pairs `(t, r)` where `t` matches at `i` with greatest right
extent `r`. -/
def TokenLexer.tokens (L : TokenLexer Ch T) (allTokens : List T) (s : List Ch) (i : ℕ) :
    List (T × ℕ) :=
  allTokens.filterMap fun t ↦ (L.maxExtent s i t).map fun r ↦ (t, r)

private theorem maxExtentAux_eq_some_iff (P : RegularExpression Ch) (s : List Ch) (i bound r : ℕ) :
    maxExtentAux P s i bound = some r ↔
      i ≤ r ∧ r ≤ bound ∧ listSlice s i r ∈ P.matches' ∧
      ∀ r', i ≤ r' → r' ≤ bound → listSlice s i r' ∈ P.matches' → r' ≤ r := by
  induction bound with
  | zero =>
    simp only [maxExtentAux, Nat.le_zero]
    by_cases h : i = 0 ∧ P.rmatch [] = true
    · rw [ite_eq_left h]
      rcases h with ⟨rfl, hrm⟩
      have hm : listSlice s 0 0 ∈ P.matches' := by
        simpa [listSlice, RegularExpression.rmatch_iff_matches'] using hrm
      constructor
      · intro hr
        cases hr
        refine ⟨Nat.le_refl 0, rfl, hm, fun r' _ hr' _ ↦ Nat.le_of_eq hr'⟩
      · rintro ⟨_, rfl, _, _⟩
        rfl
    · simp only [h, ↓reduceIte]
      constructor
      · intro hc; cases hc
      · rintro ⟨hir, rfl, hm, _⟩
        have hi0 : i = 0 := Nat.le_zero.mp hir
        subst hi0
        have hrm : P.rmatch [] = true := by
          simpa [listSlice, RegularExpression.rmatch_iff_matches'] using hm
        exact absurd ⟨rfl, hrm⟩ h
  | succ m ih =>
    simp only [maxExtentAux]
    by_cases h : i ≤ m + 1 ∧ P.rmatch (listSlice s i (m + 1)) = true
    · rw [ite_eq_left h]
      rcases h with ⟨him, hrm⟩
      have hm : listSlice s i (m + 1) ∈ P.matches' :=
        (RegularExpression.rmatch_iff_matches' P _).mp hrm
      constructor
      · intro hr
        cases hr
        exact ⟨him, Nat.le_refl _, hm, fun _ _ hr' _ ↦ hr'⟩
      · rintro ⟨_, hle, _, hmax⟩
        have hge : m + 1 ≤ r := hmax (m + 1) him (Nat.le_refl _) hm
        exact congrArg some (Nat.le_antisymm hge hle)
    · simp only [h, ↓reduceIte, ih]
      constructor
      · rintro ⟨hir, hrm, hmem, hmax⟩
        refine ⟨hir, Nat.le_succ_of_le hrm, hmem, ?_⟩
        intro r' hir' hr' hmem'
        rcases Nat.eq_or_lt_of_le hr' with rfl | hlt
        · have hrm' : P.rmatch (listSlice s i (m + 1)) = true :=
            (RegularExpression.rmatch_iff_matches' P _).mpr hmem'
          exact absurd ⟨hir', hrm'⟩ h
        · exact hmax r' hir' (Nat.lt_succ_iff.mp hlt) hmem'
      · rintro ⟨hir, hrle, hmem, hmax⟩
        have hne : r ≠ m + 1 := by
          rintro rfl
          have hrm' : P.rmatch (listSlice s i (m + 1)) = true :=
            (RegularExpression.rmatch_iff_matches' P _).mpr hmem
          exact h ⟨hir, hrm'⟩
        have hle' : r ≤ m := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hrle hne)
        exact ⟨hir, hle', hmem, fun r' hir' hr' hmem' ↦
          hmax r' hir' (Nat.le_succ_of_le hr') hmem'⟩

/-- Exact characterization of `TokenLexer.maxExtent`: `L.maxExtent s i t = some r` iff `r` is the
greatest index in `[i, s.length]` such that `s[i..r)` matches `L.regex t` (`main.tex:315`). -/
theorem TokenLexer.maxExtent_eq_some_iff (L : TokenLexer Ch T) (s : List Ch) (i r : ℕ) (t : T) :
    L.maxExtent s i t = some r ↔
      i ≤ r ∧ r ≤ s.length ∧ listSlice s i r ∈ (L.regex t).matches' ∧
      ∀ r', i ≤ r' → r' ≤ s.length → listSlice s i r' ∈ (L.regex t).matches' → r' ≤ r := by
  unfold TokenLexer.maxExtent
  by_cases hi : i ≤ s.length
  · simp only [hi, ↓reduceIte, maxExtentAux_eq_some_iff]
  · simp only [hi, ↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨hir, hrle, _, _⟩
      exact absurd (hir.trans hrle) hi

/-- Exact characterization of `TokenLexer.maxExtent = none`: no slice `s[i..r)` matches
`L.regex t`. -/
theorem TokenLexer.maxExtent_eq_none_iff (L : TokenLexer Ch T) (s : List Ch) (i : ℕ) (t : T) :
    L.maxExtent s i t = none ↔
      ∀ r, i ≤ r → r ≤ s.length → listSlice s i r ∉ (L.regex t).matches' := by
  constructor
  · intro hnone r hir hrle hmem
    have hex : ∃ r', i ≤ r' ∧ r' ≤ s.length ∧ listSlice s i r' ∈ (L.regex t).matches' ∧
        ∀ r'', i ≤ r'' → r'' ≤ s.length → listSlice s i r'' ∈ (L.regex t).matches' → r'' ≤ r' := by
      have hhi : i ≤ s.length := hir.trans hrle
      cases hval : L.maxExtent s i t with
      | none =>
        clear hnone
        have haux : maxExtentAux (L.regex t) s i s.length = none := by
          simpa [TokenLexer.maxExtent, hhi] using hval
        have hno : ∀ b, maxExtentAux (L.regex t) s i b = none →
            ∀ k, i ≤ k → k ≤ b → listSlice s i k ∉ (L.regex t).matches' := by
          intro b
          induction b with
          | zero =>
            intro hz k hik hk0 hm
            have hk : k = 0 := Nat.le_zero.mp hk0
            have hi0 : i = 0 := Nat.le_zero.mp (hik.trans hk0)
            subst hk; subst hi0
            have hrm : (L.regex t).rmatch [] = true := by
              simpa [listSlice, RegularExpression.rmatch_iff_matches'] using hm
            simp [maxExtentAux, hrm] at hz
          | succ m ih =>
            intro hs k hik hkm hm
            simp only [maxExtentAux] at hs
            by_cases htop : i ≤ m + 1 ∧ (L.regex t).rmatch (listSlice s i (m + 1)) = true
            · rw [ite_eq_left htop] at hs; cases hs
            · simp only [htop, ↓reduceIte] at hs
              rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
              · exact htop ⟨hik, (RegularExpression.rmatch_iff_matches' _ _).mpr hm⟩
              · exact ih hs k hik (Nat.lt_succ_iff.mp hlt) hm
        exact absurd hmem (hno s.length haux r hir hrle)
      | some r' =>
        exact ⟨r', (L.maxExtent_eq_some_iff s i r' t).mp hval⟩
    rcases hex with ⟨r', hr'⟩
    have hsome : L.maxExtent s i t = some r' := (L.maxExtent_eq_some_iff s i r' t).mpr hr'
    rw [hnone] at hsome
    cases hsome
  · intro hno
    cases hval : L.maxExtent s i t with
    | none => rfl
    | some r =>
      rcases (L.maxExtent_eq_some_iff s i r t).mp hval with ⟨hir, hrle, hmem, _⟩
      exact absurd hmem (hno r hir hrle)

/-- Membership characterization for `TokenLexer.tokens` (`main.tex:315`). -/
theorem TokenLexer.mem_tokens_iff (L : TokenLexer Ch T) (allTokens : List T) (s : List Ch)
    (i : ℕ) (t : T) (r : ℕ) :
    (t, r) ∈ L.tokens allTokens s i ↔ t ∈ allTokens ∧ L.maxExtent s i t = some r := by
  unfold TokenLexer.tokens
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t', ht', hmap⟩
    cases hme : L.maxExtent s i t' with
    | none => simp [hme] at hmap
    | some r' =>
      simp only [hme, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      rcases hmap with ⟨rfl, rfl⟩
      exact ⟨ht', hme⟩
  · rintro ⟨ht, hme⟩
    exact ⟨t, ht, by simp [hme]⟩

/-- Every pair `(t, r)` returned by `L.tokens` satisfies `i ≤ r ≤ s.length`. -/
theorem TokenLexer.mem_tokens_bounds (L : TokenLexer Ch T) (allTokens : List T) (s : List Ch)
    {i : ℕ} {t : T} {r : ℕ} (h : (t, r) ∈ L.tokens allTokens s i) :
    i ≤ r ∧ r ≤ s.length := by
  have hme := ((L.mem_tokens_iff allTokens s i t r).mp h).2
  rcases (L.maxExtent_eq_some_iff s i r t).mp hme with ⟨hir, hrle, _, _⟩
  exact ⟨hir, hrle⟩

/-- Characterization of `charLexer.maxExtent`: character `a` matches at index `i` with maximal
extent `r` iff `s[i]? = some a` and `r = i + 1`. -/
theorem charLexer_maxExtent_eq_some_iff (s : List Ch) (i r : ℕ) (a : Ch) :
    (charLexer Ch).maxExtent s i a = some r ↔ s[i]? = some a ∧ r = i + 1 := by
  rw [TokenLexer.maxExtent_eq_some_iff]
  simp only [charLexer, RegularExpression.matches'_char]
  constructor
  · rintro ⟨hir, hrle, hslice, _⟩
    have hslice_eq : listSlice s i r = [a] := Set.mem_singleton_iff.mp hslice
    have hlen : (listSlice s i r).length = 1 := by
      rw [hslice_eq]; rfl
    unfold listSlice at hlen hslice_eq
    have hri : r - i = 1 := by
      have hmin : min (r - i) (s.length - i) = 1 := by
        simpa [List.length_take, List.length_drop] using hlen
      have hle' : r - i ≤ s.length - i := Nat.sub_le_sub_right hrle i
      rwa [Nat.min_eq_left hle'] at hmin
    have hr : r = i + 1 := by omega
    subst hr
    have hi : i < s.length := by omega
    have hdrop : s.drop i = s[i] :: s.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [hdrop, Nat.add_sub_cancel_left] at hslice_eq
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hslice_eq
    exact ⟨by simp [hi, hslice_eq], rfl⟩
  · rintro ⟨hget, rfl⟩
    have hi : i < s.length := by
      by_contra hge
      simp [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget
    have ha : s[i] = a := by
      simpa [List.getElem?_eq_getElem hi] using hget
    have hslice : listSlice s i (i + 1) = [a] := by
      unfold listSlice
      rw [List.drop_eq_getElem_cons hi, Nat.add_sub_cancel_left]
      simp [ha]
    refine ⟨Nat.le_succ i, hi, Set.mem_singleton_iff.mpr hslice, ?_⟩
    intro r' hir' hr'le hslice'
    have hslice'_eq : listSlice s i r' = [a] := Set.mem_singleton_iff.mp hslice'
    have hlen' : (listSlice s i r').length = 1 := by rw [hslice'_eq]; rfl
    unfold listSlice at hlen'
    have hmin' : min (r' - i) (s.length - i) = 1 := by
      simpa [List.length_take, List.length_drop] using hlen'
    have hle' : r' - i ≤ s.length - i := Nat.sub_le_sub_right hr'le i
    rw [Nat.min_eq_left hle'] at hmin'
    omega

end LexerAPI

/-! ### Figure 9: `testSelect` (`main.tex:318-330`) -/

section TestSelect

variable {T : Type v}

/-- Internal fold implementing the loop of Figure 9 (`main.tex:324-326`):
updates the best right extent `b` whenever `(t, r) ∈ toks` satisfies `t ∈ FIRST(L)` and `r > b`.
Here `none` represents the sentinel `-1` of `main.tex:322`. -/
def testSelectStep (firstSet : T → Bool) (acc : Option ℕ) (p : T × ℕ) : Option ℕ :=
  if firstSet p.1 then
    match acc with
    | none => some p.2
    | some b => if p.2 > b then some p.2 else some b
  else
    acc

/-- Exact formalization of `testSelect(L, T, c_I)` (Figure 9, `main.tex:318-330`):
returns `none` (corresponding to `-1` in `main.tex:322`) on failure, or `some b` with the
maximum right extent among matching tokens in `FIRST(L)` (initialized to `some cI` when `L` is
nullable, `main.tex:323`). -/
def testSelect (nullable : Bool) (firstSet : T → Bool) (toks : List (T × ℕ)) (cI : ℕ) :
    Option ℕ :=
  let init : Option ℕ := if nullable then some cI else none
  toks.foldl (testSelectStep firstSet) init

private theorem foldl_testSelectStep_eq_none_iff (firstSet : T → Bool) (init : Option ℕ)
    (toks : List (T × ℕ)) :
    toks.foldl (testSelectStep firstSet) init = none ↔
      init = none ∧ ∀ p ∈ toks, firstSet p.1 = false := by
  induction toks generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp]
    unfold testSelectStep
    cases h : firstSet p.1 with
    | false =>
      simp
    | true =>
      cases init with
      | none => simp
      | some b =>
        by_cases hgt : p.2 > b <;> simp [hgt]

/-- `testSelect` fails (`none`, corresponding to `-1` in Figure 9) if and only if the slot is
non-nullable and no token returned by the lexer lies in `FIRST(L)` (`main.tex:321-328`). -/
theorem testSelect_eq_none_iff (nullable : Bool) (firstSet : T → Bool) (toks : List (T × ℕ))
    (cI : ℕ) :
    testSelect nullable firstSet toks cI = none ↔
      nullable = false ∧ ∀ p ∈ toks, firstSet p.1 = false := by
  unfold testSelect
  rw [foldl_testSelectStep_eq_none_iff]
  cases nullable <;> simp

/-- When `L` is nullable, `testSelect` never fails (`main.tex:323`). -/
theorem testSelect_isSome_of_nullable (firstSet : T → Bool) (toks : List (T × ℕ)) (cI : ℕ) :
    (testSelect true firstSet toks cI).isSome = true := by
  cases h : testSelect true firstSet toks cI with
  | some _ => rfl
  | none =>
    have hfalse := ((testSelect_eq_none_iff true firstSet toks cI).mp h).1
    cases hfalse

private theorem foldl_testSelectStep_some_spec (firstSet : T → Bool) (init : Option ℕ)
    (toks : List (T × ℕ)) (b : ℕ) :
    toks.foldl (testSelectStep firstSet) init = some b →
      (∀ b₀, init = some b₀ → b₀ ≤ b) ∧
      (∀ p ∈ toks, firstSet p.1 = true → p.2 ≤ b) ∧
      (init = some b ∨ ∃ p ∈ toks, firstSet p.1 = true ∧ p.2 = b) := by
  induction toks generalizing init with
  | nil =>
    intro h
    simp only [List.foldl_nil] at h
    refine ⟨fun b₀ hb₀ ↦ ?_, fun _ hp ↦ (by cases hp), Or.inl h⟩
    rw [hb₀] at h
    exact Nat.le_of_eq (Option.some.inj h)
  | cons p ps ih =>
    intro h
    simp only [List.foldl_cons] at h
    rcases ih (testSelectStep firstSet init p) h with ⟨hinit, hps, hsrc⟩
    unfold testSelectStep at hinit hsrc
    cases hf : firstSet p.1 with
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hinit hsrc
      refine ⟨hinit, ?_, ?_⟩
      · intro q hq hfq
        rcases List.mem_cons.mp hq with rfl | hq'
        · rw [hf] at hfq; cases hfq
        · exact hps q hq' hfq
      · rcases hsrc with h0 | ⟨q, hq, hfq, hqb⟩
        · exact Or.inl h0
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hfq, hqb⟩
    | true =>
      simp only [hf, ↓reduceIte] at hinit hsrc
      cases init with
      | none =>
        refine ⟨fun _ h0 ↦ (by cases h0), ?_, ?_⟩
        · intro q hq hfq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hinit q.2 rfl
          · exact hps q hq' hfq
        · rcases hsrc with heq | ⟨q, hq, hfq, hqb⟩
          · exact Or.inr ⟨p, List.mem_cons_self, hf, Option.some.inj heq⟩
          · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hfq, hqb⟩
      | some b₀ =>
        dsimp only at hinit hsrc
        by_cases hgt : p.2 > b₀
        · simp only [hgt, ↓reduceIte] at hinit hsrc
          refine ⟨fun b₁ hb₁ ↦ ?_, ?_, ?_⟩
          · cases hb₁
            exact (Nat.le_of_lt hgt).trans (hinit p.2 rfl)
          · intro q hq hfq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hinit q.2 rfl
            · exact hps q hq' hfq
          · rcases hsrc with heq | ⟨q, hq, hfq, hqb⟩
            · exact Or.inr ⟨p, List.mem_cons_self, hf, Option.some.inj heq⟩
            · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hfq, hqb⟩
        · simp only [hgt, ↓reduceIte] at hinit hsrc
          refine ⟨fun b₁ hb₁ ↦ ?_, ?_, ?_⟩
          · cases hb₁
            exact hinit b₀ rfl
          · intro q hq hfq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact (Nat.not_lt.mp hgt).trans (hinit b₀ rfl)
            · exact hps q hq' hfq
          · rcases hsrc with heq | ⟨q, hq, hfq, hqb⟩
            · exact Or.inl heq
            · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hfq, hqb⟩

/-- Exact maximality and provenance specification of `testSelect` (Figure 9, `main.tex:321-328`):
whenever `testSelect nullable firstSet toks cI = some b`, `b` dominates `cI` (if nullable) and
every right extent `r` of a token in `FIRST(L)`, and is attained by either `cI` (when nullable)
or some matching token `(t, b) ∈ toks` with `t ∈ FIRST(L)`. -/
theorem testSelect_eq_some_spec {nullable : Bool} {firstSet : T → Bool} {toks : List (T × ℕ)}
    {cI b : ℕ} (h : testSelect nullable firstSet toks cI = some b) :
    (nullable = true → cI ≤ b) ∧
    (∀ p ∈ toks, firstSet p.1 = true → p.2 ≤ b) ∧
    ((nullable = true ∧ b = cI) ∨ ∃ p ∈ toks, firstSet p.1 = true ∧ p.2 = b) := by
  unfold testSelect at h
  rcases foldl_testSelectStep_some_spec firstSet _ toks b h with ⟨hinit, hall, hsrc⟩
  refine ⟨fun hnull ↦ hinit cI (by simp [hnull]), hall, ?_⟩
  rcases hsrc with h0 | hex
  · cases nullable with
    | false => simp at h0
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at h0
      exact Or.inl ⟨rfl, h0.symm⟩
  · exact Or.inr hex

/-- Specialization of `testSelect` to a non-nullable singleton terminal slot `FIRST(L) = {a}`:
given a token list produced by `L.tokens`, `testSelect` succeeds and returns `r` if and only if
token `a` is in `allTokens` and has maximal right extent `r` at `cI`. -/
theorem testSelect_singleton_terminal {Ch : Type u} [DecidableEq Ch] [DecidableEq T]
    (L : TokenLexer Ch T) (allTokens : List T) (s : List Ch) (cI : ℕ) (a : T) (r : ℕ) :
    testSelect false (fun t ↦ decide (t = a)) (L.tokens allTokens s cI) cI = some r ↔
      a ∈ allTokens ∧ L.maxExtent s cI a = some r := by
  constructor
  · intro h
    rcases testSelect_eq_some_spec h with ⟨_, _, hsrc⟩
    rcases hsrc with ⟨hfalse, _⟩ | ⟨p, hp, hfp, hpr⟩
    · cases hfalse
    · have hpa : p.1 = a := of_decide_eq_true hfp
      rcases p with ⟨t, r'⟩
      dsimp at hpa hpr
      subst hpa; subst hpr
      exact (L.mem_tokens_iff allTokens s cI t r').mp hp
  · rintro ⟨ha, hme⟩
    have hmem : (a, r) ∈ L.tokens allTokens s cI :=
      (L.mem_tokens_iff allTokens s cI a r).mpr ⟨ha, hme⟩
    cases hval : testSelect false (fun t ↦ decide (t = a)) (L.tokens allTokens s cI) cI with
    | none =>
      have hnone := ((testSelect_eq_none_iff false _ _ cI).mp hval).2 (a, r) hmem
      simp at hnone
    | some b =>
      rcases testSelect_eq_some_spec hval with ⟨_, hall, hsrc⟩
      have hle : r ≤ b := hall (a, r) hmem (by simp)
      rcases hsrc with ⟨hfalse, _⟩ | ⟨p, hp, hfp, hpb⟩
      · cases hfalse
      · rcases p with ⟨t, r'⟩
        dsimp at hfp hpb
        have hta : t = a := of_decide_eq_true hfp
        subst hta; subst hpb
        have hme' := ((L.mem_tokens_iff allTokens s cI t r').mp hp).2
        rw [hme] at hme'
        cases hme'
        rfl

/-- Lookahead soundness of `testSelect`: if a slot is either nullable or matched by some token
`(t, r)` in `toks` with `t ∈ FIRST(L)`, then `testSelect` does not fail. -/
theorem testSelect_ne_none_of_nullable_or_first {nullable : Bool} {firstSet : T → Bool}
    {toks : List (T × ℕ)} {cI : ℕ}
    (h : nullable = true ∨ ∃ p ∈ toks, firstSet p.1 = true) :
    testSelect nullable firstSet toks cI ≠ none := by
  intro hnone
  rcases (testSelect_eq_none_iff nullable firstSet toks cI).mp hnone with ⟨hnf, hall⟩
  rcases h with hnt | ⟨p, hp, hfp⟩
  · rw [hnf] at hnt; cases hnt
  · rw [hall p hp] at hfp; cases hfp

end TestSelect

end Papers.arxiv_2205_04600

end
