module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "A note on the Lie complexity and
   beyond", arXiv:2207.05859, https://arxiv.org/abs/2207.05859, DOI:
   https://doi.org/10.1016/j.tcs.2023.114343. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Papers.arxiv_2207_05859.WordConjugacy

import Mathlib.Data.Set.Finite.Powerset

/-!
# Infinite-Word Factors, Alphabets, and Lie-Type Complexities

Complexity and factor definitions on canonical `InfiniteWord` and `List` carriers for Shuo Li,
*A note on the Lie complexity and beyond* (`arXiv:2207.05859`), strictly inside
`namespace Papers.arxiv_2207_05859`:

* Factor closure `isInfix_mem_oneSidedWordFactors`, factor characterization
  `mem_oneSidedLanguageOfLength_iff_factors_and_length`, alphabet `wordAlphabet`, cardinality
  `alphabetCard`, prefix `wordPrefix`, and finite-word factor sets `finiteFactors`.
* Lie complexity `lieClassSet` / `lieComplexity` ($L_w(n)$), primitive Lie complexity
  `primLieClassSet` / `primLieComplexity` ($p(n)$), extended Lie complexity `extLieClassSet` /
  `extLieComplexity` ($eL_w(n)$), prefix Lie complexity `prefixLieClassSetFinite` /
  `prefixLieComplexityFinite` / `prefixLieComplexity` ($pL_w(n)$), and first difference
  `diffPrefixLieComplexity` ($\Delta pL_w(n)$).
* Base evaluations (`lieComplexity_zero`, `lieComplexity_one`, `extLieComplexity_one`), divisor
  decomposition `lieClassSet_eq_biUnion_prim`, and `lieComplexity_le_extLieComplexity`.

## Main declarations

* `Papers.arxiv_2207_05859.wordAlphabet`, `Papers.arxiv_2207_05859.alphabetCard`,
  `Papers.arxiv_2207_05859.wordPrefix`, `Papers.arxiv_2207_05859.finiteFactors`
* `Papers.arxiv_2207_05859.lieClassSet`, `Papers.arxiv_2207_05859.lieComplexity`
* `Papers.arxiv_2207_05859.primLieClassSet`, `Papers.arxiv_2207_05859.primLieComplexity`
* `Papers.arxiv_2207_05859.extLieClassSet`, `Papers.arxiv_2207_05859.extLieComplexity`
* `Papers.arxiv_2207_05859.prefixLieClassSetFinite`,
  `Papers.arxiv_2207_05859.prefixLieComplexityFinite`,
  `Papers.arxiv_2207_05859.prefixLieComplexity`,
  `Papers.arxiv_2207_05859.diffPrefixLieComplexity`
* `Papers.arxiv_2207_05859.lieClassSet_eq_biUnion_prim`,
  `Papers.arxiv_2207_05859.lieComplexity_le_extLieComplexity`

## Source correspondence

* `Preliminaries.tex`: `lieClassSet`,
  `lieComplexity`, factor and prefix conventions.
* `Introduction.tex`: `alphabetCard`, `primLieClassSet`,
  `primLieComplexity`, `diffPrefixLieComplexity`.
* `quasi-small.tex`:
  `extLieClassSet`, `extLieComplexity`, `lieComplexity_le_extLieComplexity`,
  `prefixLieComplexityFinite`, `prefixLieComplexity`, `lieClassSet_eq_biUnion_prim`.

## Formalization Notes

None (see `ExtendedPrefixLie.lean` and `Automaticity.lean` for boundary clarifications on `pL_w` at
length `0` and Section 4–5 statements).
-/

@[expose] public section

namespace Papers.arxiv_2207_05859

open InfiniteWord List

section FactorsAndAlphabet

variable {α : Type*}

/-- Every contiguous factor `v <:+: u` of a factor `u` of `w` is again a factor of `w`. -/
theorem isInfix_mem_oneSidedWordFactors {w : ℕ → α} {u v : List α}
    (hu : u ∈ oneSidedWordFactors w) (hvu : v <:+: u) :
    v ∈ oneSidedWordFactors w := by
  rw [mem_oneSidedWordFactors_iff] at hu ⊢
  obtain ⟨i, hi⟩ := hu; obtain ⟨s, t, rfl⟩ := hvu
  refine ⟨i + s.length, ?_⟩
  have htake : ((s ++ v ++ t).drop s.length).take v.length = v := by
    rw [List.append_assoc, List.drop_left, List.take_left]
  rw [← hi, infSlice_drop, infSlice_take, min_eq_left] at htake
  · exact htake
  · simp only [List.length_append]; omega

/-- A word `u` belongs to `oneSidedLanguageOfLength w n` iff it is a factor of `w` of length `n`. -/
theorem mem_oneSidedLanguageOfLength_iff_factors_and_length {w : ℕ → α} {n : ℕ} {u : List α} :
    u ∈ oneSidedLanguageOfLength w n ↔ u ∈ oneSidedWordFactors w ∧ u.length = n := by
  rw [mem_oneSidedLanguageOfLength_iff, mem_oneSidedWordFactors_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, by rw [length_infSlice]⟩, length_infSlice w i n⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact ⟨i, hi⟩

/-- The set of symbols occurring in an infinite word `w : ℕ → α`, written `\mathrm{Alph}(w)`. -/
def wordAlphabet (w : ℕ → α) : Set α := Set.range w

theorem wordAlphabet_def (w : ℕ → α) : wordAlphabet w = Set.range w := rfl

@[simp, grind =] theorem mem_wordAlphabet_iff {w : ℕ → α} {a : α} :
    a ∈ wordAlphabet w ↔ ∃ i : ℕ, w i = a := Iff.rfl

/-- `wordAlphabet w` is nonempty. -/
theorem wordAlphabet_nonempty (w : ℕ → α) : (wordAlphabet w).Nonempty := ⟨w 0, 0, rfl⟩

/-- `wordAlphabet w` is finite whenever `α` is finite. -/
theorem wordAlphabet_finite [Finite α] (w : ℕ → α) : (wordAlphabet w).Finite :=
  Set.toFinite (wordAlphabet w)

/-- The cardinality `|\mathrm{Alph}(w)|` of the alphabet of symbols occurring in `w`. -/
noncomputable def alphabetCard (w : ℕ → α) : ℕ := (wordAlphabet w).ncard

theorem alphabetCard_def (w : ℕ → α) : alphabetCard w = (wordAlphabet w).ncard := rfl

/-- For any finite alphabet, `|\mathrm{Alph}(w)|` is strictly positive. -/
theorem alphabetCard_pos [Finite α] (w : ℕ → α) : 0 < alphabetCard w :=
  (Set.ncard_pos (wordAlphabet_finite w)).2 (wordAlphabet_nonempty w)

/-- The alphabet cardinality equals the length-`1` factor complexity `C_w(1)`. -/
theorem alphabetCard_eq_oneSidedComplexity_one (w : ℕ → α) :
    alphabetCard w = oneSidedComplexity w 1 := by
  rw [alphabetCard, oneSidedComplexity_def]
  have hset : oneSidedLanguageOfLength w 1 = (fun a : α ↦ [a]) '' wordAlphabet w := by
    ext u
    simp only [mem_oneSidedLanguageOfLength_iff, infSlice_one, Set.mem_image,
      mem_wordAlphabet_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨w i, ⟨i, rfl⟩, hi⟩, fun ⟨a, ⟨i, hi⟩, hua⟩ ↦ ⟨i, hi ▸ hua⟩⟩
  rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ by simpa using h)]

/-- The length-`n` prefix `w_n` of a one-sided infinite word `w : ℕ → α`. -/
def wordPrefix (w : ℕ → α) (n : ℕ) : List α := infSlice w 0 n

theorem wordPrefix_def (w : ℕ → α) (n : ℕ) : wordPrefix w n = infSlice w 0 n := rfl

@[simp, grind =] theorem length_wordPrefix (w : ℕ → α) (n : ℕ) : (wordPrefix w n).length = n :=
  length_infSlice w 0 n

@[simp] theorem wordPrefix_zero (w : ℕ → α) : wordPrefix w 0 = [] := infSlice_zero w 0

theorem wordPrefix_succ (w : ℕ → α) (n : ℕ) :
    wordPrefix w (n + 1) = wordPrefix w n ++ [w n] := by
  rw [wordPrefix, infSlice_add, infSlice_one, Nat.zero_add]; rfl

theorem wordPrefix_mem_oneSidedWordFactors (w : ℕ → α) (n : ℕ) :
    wordPrefix w n ∈ oneSidedWordFactors w :=
  mem_oneSidedWordFactors_iff.2 ⟨0, by rw [length_wordPrefix, wordPrefix]⟩

/-- The set of all contiguous finite factors `\mathrm{Fac}(u)` of a finite word `u : List α`. -/
def finiteFactors (u : List α) : Set (List α) := { v | v <:+: u }

theorem finiteFactors_def (u : List α) : finiteFactors u = { v | v <:+: u } := rfl

@[simp, grind =] theorem mem_finiteFactors_iff {u v : List α} :
    v ∈ finiteFactors u ↔ v <:+: u := Iff.rfl

/-- Every finite word has finitely many factors. -/
theorem finiteFactors_finite (u : List α) : (finiteFactors u).Finite := by
  refine (Set.finite_range
    (fun p : Fin (u.length + 1) × Fin (u.length + 1) ↦ (u.drop p.1).take p.2)).subset ?_
  rintro v ⟨s, t, rfl⟩
  refine ⟨(⟨s.length, by simp⟩, ⟨v.length, by simp; omega⟩), ?_⟩
  simp [List.append_assoc]

theorem length_le_of_mem_finiteFactors {u v : List α} (hv : v ∈ finiteFactors u) :
    v.length ≤ u.length := hv.length_le

theorem finiteFactors_take_subset (u : List α) {m n : ℕ} (hmn : m ≤ n) :
    finiteFactors (u.take m) ⊆ finiteFactors (u.take n) := fun v hv ↦ by
  have htake : u.take m <+: u.take n := by
    rw [← min_eq_left hmn, ← List.take_take]; exact List.take_prefix m (u.take n)
  exact hv.trans htake.isInfix

end FactorsAndAlphabet

/-! ### Lie, Primitive Lie, Extended Lie, and Prefix Lie Complexities -/

section Complexities

variable {α : Type*}

/-- The set `CL_w(n)` of conjugacy classes of length-`n` words wholly contained in
`oneSidedWordFactors w`. -/
def lieClassSet (w : ℕ → α) (n : ℕ) : Set (Set (List α)) :=
  { C | ∃ p : List α, p.length = n ∧ C = conjClass p ∧ C ⊆ oneSidedWordFactors w }

theorem lieClassSet_def (w : ℕ → α) (n : ℕ) : lieClassSet w n =
    { C | ∃ p : List α, p.length = n ∧ C = conjClass p ∧ C ⊆ oneSidedWordFactors w } := rfl

@[simp, grind =] theorem mem_lieClassSet_iff {w : ℕ → α} {n : ℕ} {C : Set (List α)} :
    C ∈ lieClassSet w n ↔
      ∃ p : List α, p.length = n ∧ C = conjClass p ∧ C ⊆ oneSidedWordFactors w := Iff.rfl

/-- The Lie complexity function `L_w(n) = |CL_w(n)|`. -/
noncomputable def lieComplexity (w : ℕ → α) (n : ℕ) : ℕ := (lieClassSet w n).ncard

theorem lieComplexity_def (w : ℕ → α) (n : ℕ) : lieComplexity w n = (lieClassSet w n).ncard := rfl

/-- The set of conjugacy classes `[p]` of primitive length-`n` words wholly contained in
`oneSidedWordFactors w`. -/
def primLieClassSet (w : ℕ → α) (n : ℕ) : Set (Set (List α)) :=
  { C | ∃ p : List α, p.length = n ∧ IsPrimitive p ∧ C = conjClass p ∧
      C ⊆ oneSidedWordFactors w }

theorem primLieClassSet_def (w : ℕ → α) (n : ℕ) : primLieClassSet w n =
    { C | ∃ p : List α, p.length = n ∧ IsPrimitive p ∧ C = conjClass p ∧
        C ⊆ oneSidedWordFactors w } := rfl

@[simp, grind =] theorem mem_primLieClassSet_iff {w : ℕ → α} {n : ℕ} {C : Set (List α)} :
    C ∈ primLieClassSet w n ↔
      ∃ p : List α, p.length = n ∧ IsPrimitive p ∧ C = conjClass p ∧
        C ⊆ oneSidedWordFactors w := Iff.rfl

/-- The primitive Lie complexity function `p(n)` counting primitive conjugacy classes of length `n`
contained in `oneSidedWordFactors w`. -/
noncomputable def primLieComplexity (w : ℕ → α) (n : ℕ) : ℕ := (primLieClassSet w n).ncard

theorem primLieComplexity_def (w : ℕ → α) (n : ℕ) :
    primLieComplexity w n = (primLieClassSet w n).ncard := rfl

/-- The set of fractional-power classes `[p]_n` with `p ∈ oneSidedWordFactors w`,
`List.IsPrimitive p`, `p.length ≤ n`, and `[p]_n ⊆ oneSidedWordFactors w`. -/
def extLieClassSet (w : ℕ → α) (n : ℕ) : Set (Set (List α)) :=
  { S | ∃ p : List α, p ∈ oneSidedWordFactors w ∧ IsPrimitive p ∧ p.length ≤ n ∧
      S = fracPowClass p n ∧ S ⊆ oneSidedWordFactors w }

theorem extLieClassSet_def (w : ℕ → α) (n : ℕ) : extLieClassSet w n =
    { S | ∃ p : List α, p ∈ oneSidedWordFactors w ∧ IsPrimitive p ∧ p.length ≤ n ∧
        S = fracPowClass p n ∧ S ⊆ oneSidedWordFactors w } := rfl

@[simp, grind =] theorem mem_extLieClassSet_iff {w : ℕ → α} {n : ℕ} {S : Set (List α)} :
    S ∈ extLieClassSet w n ↔
      ∃ p : List α, p ∈ oneSidedWordFactors w ∧ IsPrimitive p ∧ p.length ≤ n ∧
        S = fracPowClass p n ∧ S ⊆ oneSidedWordFactors w := Iff.rfl

/-- The extended Lie complexity function `eL_w(n) = |extLieClassSet w n|`. -/
noncomputable def extLieComplexity (w : ℕ → α) (n : ℕ) : ℕ := (extLieClassSet w n).ncard

theorem extLieComplexity_def (w : ℕ → α) (n : ℕ) :
    extLieComplexity w n = (extLieClassSet w n).ncard := rfl

/-- The set of conjugacy classes wholly contained in the factor set `finiteFactors u`. -/
def prefixLieClassSetFinite (u : List α) : Set (Set (List α)) :=
  { C | ∃ p : List α, C = conjClass p ∧ C ⊆ finiteFactors u }

theorem prefixLieClassSetFinite_def (u : List α) : prefixLieClassSetFinite u =
    { C | ∃ p : List α, C = conjClass p ∧ C ⊆ finiteFactors u } := rfl

@[simp, grind =] theorem mem_prefixLieClassSetFinite_iff {u : List α} {C : Set (List α)} :
    C ∈ prefixLieClassSetFinite u ↔
      ∃ p : List α, C = conjClass p ∧ C ⊆ finiteFactors u := Iff.rfl

/-- The prefix Lie complexity `pL_u(i)` of a finite word `u` at prefix length `i`. -/
noncomputable def prefixLieComplexityFinite (u : List α) (i : ℕ) : ℕ :=
  (prefixLieClassSetFinite (u.take i)).ncard

theorem prefixLieComplexityFinite_def (u : List α) (i : ℕ) :
    prefixLieComplexityFinite u i = (prefixLieClassSetFinite (u.take i)).ncard := rfl

/-- The prefix Lie complexity `pL_w(n)` of an infinite word `w` at prefix length `n`. -/
noncomputable def prefixLieComplexity (w : ℕ → α) (n : ℕ) : ℕ :=
  (prefixLieClassSetFinite (wordPrefix w n)).ncard

theorem prefixLieComplexity_def (w : ℕ → α) (n : ℕ) :
    prefixLieComplexity w n = (prefixLieClassSetFinite (wordPrefix w n)).ncard := rfl

/-- First-order difference `ΔpL_w(n) = pL_w(n + 1) - pL_w(n)` of prefix Lie complexity. -/
noncomputable def diffPrefixLieComplexity (w : ℕ → α) (n : ℕ) : ℕ :=
  prefixLieComplexity w (n + 1) - prefixLieComplexity w n

theorem diffPrefixLieComplexity_def (w : ℕ → α) (n : ℕ) :
    diffPrefixLieComplexity w n = prefixLieComplexity w (n + 1) - prefixLieComplexity w n := rfl

/-- Over a finite alphabet, `lieClassSet w n` is finite. -/
theorem lieClassSet_finite [Finite α] (w : ℕ → α) (n : ℕ) : (lieClassSet w n).Finite := by
  refine ((oneSidedLanguageOfLength_finite w n).image conjClass).subset ?_
  rintro C ⟨p, hlen, rfl, hsub⟩
  exact ⟨p, mem_oneSidedLanguageOfLength_iff_factors_and_length.2
    ⟨hsub (self_mem_conjClass p), hlen⟩, rfl⟩

/-- Over a finite alphabet, `primLieClassSet w n` is finite. -/
theorem primLieClassSet_finite [Finite α] (w : ℕ → α) (n : ℕ) :
    (primLieClassSet w n).Finite :=
  (lieClassSet_finite w n).subset fun _ ⟨p, hlen, _, hC, hsub⟩ ↦ ⟨p, hlen, hC, hsub⟩

/-- Over a finite alphabet, `extLieClassSet w n` is finite. -/
theorem extLieClassSet_finite [Finite α] (w : ℕ → α) (n : ℕ) :
    (extLieClassSet w n).Finite := by
  refine (oneSidedLanguageOfLength_finite w n).powerset.subset ?_
  rintro S ⟨p, _, hp_prim, _, rfl, hsub⟩ t ht
  exact mem_oneSidedLanguageOfLength_iff_factors_and_length.2
    ⟨hsub ht, length_eq_of_mem_fracPowClass (isPrimitive_iff.1 hp_prim).1 ht⟩

/-- For every finite word `u`, `prefixLieClassSetFinite u` is finite. -/
theorem prefixLieClassSetFinite_finite (u : List α) : (prefixLieClassSetFinite u).Finite :=
  (finiteFactors_finite u).powerset.subset fun _ ⟨_, _, hsub⟩ ↦ hsub

/-- Base value of Lie complexity at length `0`: `L_w(0) = 1`. -/
@[simp] theorem lieComplexity_zero (w : ℕ → α) : lieComplexity w 0 = 1 := by
  have hset : lieClassSet w 0 = {({[]} : Set (List α))} := by
    ext C; simp only [mem_lieClassSet_iff, List.length_eq_zero_iff, Set.mem_singleton_iff]
    refine ⟨by rintro ⟨p, rfl, rfl, _⟩; simp, ?_⟩
    rintro rfl
    refine ⟨[], rfl, conjClass_nil.symm, fun t ht ↦ ?_⟩
    simp only [Set.mem_singleton_iff] at ht; subst ht
    exact mem_oneSidedWordFactors_iff.2 ⟨0, infSlice_zero w 0⟩
  rw [lieComplexity, hset, Set.ncard_singleton]

private lemma lieClassSet_one_eq_image (w : ℕ → α) :
    lieClassSet w 1 = (fun a : α ↦ ({[a]} : Set (List α))) '' wordAlphabet w := by
  ext C
  simp only [mem_lieClassSet_iff, List.length_eq_one_iff, Set.mem_image, mem_wordAlphabet_iff]
  constructor
  · rintro ⟨p, ⟨a, rfl⟩, rfl, hsub⟩
    obtain ⟨i, hi⟩ := mem_oneSidedWordFactors_iff.1 (hsub (self_mem_conjClass [a]))
    rw [List.length_singleton, infSlice_one, List.cons.injEq] at hi
    exact ⟨a, ⟨i, hi.1⟩, (conjClass_singleton a).symm⟩
  · rintro ⟨a, ⟨i, hi⟩, rfl⟩
    refine ⟨[a], ⟨a, rfl⟩, (conjClass_singleton a).symm, fun t ht ↦ ?_⟩
    simp only [Set.mem_singleton_iff] at ht; subst ht
    exact mem_oneSidedWordFactors_iff.2 ⟨i, by rw [List.length_singleton, infSlice_one, hi]⟩

/-- Base value of Lie complexity at length `1`: `L_w(1) = |\mathrm{Alph}(w)|`. -/
theorem lieComplexity_one (w : ℕ → α) : lieComplexity w 1 = alphabetCard w := by
  rw [lieComplexity, lieClassSet_one_eq_image, alphabetCard]
  exact Set.ncard_image_of_injective _ fun a b hab ↦ by
    have h1 : [a] ∈ ({[b]} : Set (List α)) := by rw [← hab]; rfl
    simpa using h1

/-- Base value of extended Lie complexity at length `1`: `eL_w(1) = |\mathrm{Alph}(w)|`. -/
theorem extLieComplexity_one (w : ℕ → α) : extLieComplexity w 1 = alphabetCard w := by
  have hset : extLieClassSet w 1 = (fun a : α ↦ ({[a]} : Set (List α))) '' wordAlphabet w := by
    ext S
    simp only [mem_extLieClassSet_iff, Set.mem_image, mem_wordAlphabet_iff]
    constructor
    · rintro ⟨p, hp_fac, hp_prim, hp_le, rfl, _⟩
      have hp_pos : 1 ≤ p.length := List.length_pos_of_ne_nil (isPrimitive_iff.1 hp_prim).1
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (by omega : p.length = 1)
      obtain ⟨i, hi⟩ := mem_oneSidedWordFactors_iff.1 hp_fac
      rw [List.length_singleton, infSlice_one, List.cons.injEq] at hi
      refine ⟨a, ⟨i, hi.1⟩, ?_⟩
      rw [show (1 : ℕ) = [a].length from rfl,
        fracPowClass_self_length (List.cons_ne_nil _ _), conjClass_singleton]
    · rintro ⟨a, ⟨i, hi⟩, rfl⟩
      have ha_fac : [a] ∈ oneSidedWordFactors w :=
        mem_oneSidedWordFactors_iff.2 ⟨i, by rw [List.length_singleton, infSlice_one, hi]⟩
      refine ⟨[a], ha_fac, isPrimitive_singleton a, le_rfl, ?_, fun t ht ↦ ?_⟩
      · rw [show (1 : ℕ) = [a].length from rfl,
          fracPowClass_self_length (List.cons_ne_nil _ _), conjClass_singleton]
      · simp only [Set.mem_singleton_iff] at ht; subst ht; exact ha_fac
  rw [extLieComplexity, hset, alphabetCard]
  exact Set.ncard_image_of_injective _ fun a b hab ↦ by
    have h1 : [a] ∈ ({[b]} : Set (List α)) := by rw [← hab]; rfl
    simpa using h1

/-- Divisor decomposition of `CL_w(n)` (`n ≥ 1`): every conjugacy class in `CL_w(n)` is
uniquely of the form `[p]_n` for a primitive factor `p` whose length divides `n`. -/
theorem lieClassSet_eq_biUnion_prim (w : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    lieClassSet w n = ⋃ i ∈ {i : ℕ | i ∣ n ∧ 1 ≤ i},
      {S : Set (List α) | ∃ p : List α, p ∈ oneSidedWordFactors w ∧ IsPrimitive p ∧
        p.length = i ∧ S = fracPowClass p n ∧ S ⊆ oneSidedWordFactors w} := by
  ext C
  simp only [mem_lieClassSet_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨q, hq_len, rfl, hsub⟩
    have hq_ne : q ≠ [] := fun h0 ↦ by rw [h0, List.length_nil] at hq_len; omega
    obtain ⟨p, ⟨hp_prim, k, hk1, hq_eq⟩, _⟩ := exists_unique_primitive_root hq_ne
    have hp_pos : 1 ≤ p.length := List.length_pos_of_ne_nil (isPrimitive_iff.1 hp_prim).1
    have hkn : k * p.length = n := by
      rw [← hq_len, hq_eq, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    have hp_inf : p <:+: q := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
      rw [hq_eq, Nat.add_comm 1 m, List.replicate_succ, List.flatten_cons]
      exact (List.prefix_append p _).isInfix
    have hp_fac : p ∈ oneSidedWordFactors w :=
      isInfix_mem_oneSidedWordFactors (hsub (self_mem_conjClass q)) hp_inf
    have hC_eq : conjClass q = fracPowClass p n := by
      rw [hq_eq, conjClass_replicate_flatten, hkn]
    exact ⟨p.length, ⟨⟨k, by rw [Nat.mul_comm, hkn]⟩, hp_pos⟩,
      p, hp_fac, hp_prim, rfl, hC_eq, hC_eq ▸ hsub⟩
  · rintro ⟨i, ⟨⟨k, hk⟩, _⟩, p, _, _, rfl, rfl, hsub⟩
    have hkn : k * p.length = n := by rw [Nat.mul_comm, hk]
    exact ⟨(List.replicate k p).flatten,
      by rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hkn],
      by rw [conjClass_replicate_flatten, hkn], hsub⟩

/-- For every `n ≥ 1`, Lie complexity is bounded above by extended Lie complexity:
`L_w(n) ≤ eL_w(n)`. -/
theorem lieComplexity_le_extLieComplexity [Finite α] (w : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    lieComplexity w n ≤ extLieComplexity w n := by
  have hsub : lieClassSet w n ⊆ extLieClassSet w n := by
    intro C hC
    rw [lieClassSet_eq_biUnion_prim w hn] at hC
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hC
    obtain ⟨i, ⟨hdvd, _⟩, p, hp_fac, hp_prim, rfl, hS, hS_sub⟩ := hC
    exact ⟨p, hp_fac, hp_prim, Nat.le_of_dvd hn hdvd, hS, hS_sub⟩
  exact Set.ncard_le_ncard hsub (extLieClassSet_finite w n)

end Complexities

end Papers.arxiv_2207_05859
