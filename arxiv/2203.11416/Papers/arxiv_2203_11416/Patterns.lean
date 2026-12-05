module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brody Lynch, Yihan Qin, "Statistics on
   Almost-Fibonacci Pattern-Avoiding Permutations", arXiv:2203.11416 (v1),
   https://arxiv.org/abs/2203.11416. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import PaperLib.Combinatorics.PermutationPattern.SchroderPatterns
public import PaperLib.Combinatorics.PermutationPattern.SchroderOrbit
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fin.Rev

/-!
# Pattern Avoidance Sets, Direct Sums, and Skew Sums (`arXiv:2203.11416`)

Foundational pattern-avoidance sets, index-inequality pattern characterizations, direct sums, and
skew sums for the formalization of Lynch and Qin, *Statistics on Almost-Fibonacci
Pattern-Avoiding Permutations* (`arXiv:2203.11416v1`), proved under standard Lean axioms.

## Main declarations

- **Canonical patterns and index characterizations**: `perm1342`, `perm21543`, `perm21534`,
  `size_perm*`, `val_perm_perm*`, `containsPattern_perm*_iff`, `avoidsPattern_perm*_iff`,
  reusing `PatternPerm.perm4321` and its API from `SchroderOrbit`, plus pattern-poset containment
  relations from length-3 patterns.
- **Pattern sets and avoidance finsets**: `patSetFib`, `patSetA1`, `patSetA2`, `patSetB1`,
  `patSetB2`, `AvoidsSet`, `avoidsSetFinset`, `avFib`, `avA1`, `avA2`, `avB1`, `avB2`,
  `mem_av*_iff`, inclusions `avFib_subset_av*`, and boundary evaluations at `n = 0`.
- **Inversion number, direct sum, and skew sum on `Equiv.Perm (Fin n)`**: `invCount`,
  `invCount_def`, `invCount_zero`, `invCount_fin_one`, `invCount_one`, `invCount_eq_zero_iff`,
  `invCount_revPerm`, `permDirectSum`, `permSkewSum`, block-evaluation and value formulas
  (`permDirectSum_castAdd`, `permDirectSum_natAdd`, `permSkewSum_castAdd`, `permSkewSum_natAdd`,
  `val_permDirectSum_*`, `val_permSkewSum_*`), `permDirectSum_zero_right`,
  `permDirectSum_injective`, concrete examples `132 ⊕ 312 = 132645` and `132 ⊖ 312 = 465312`,
  inversion-count identities (`invCount_permDirectSum`, `invCount_permDirectSum_one_right`,
  `invCount_permSkewSum`, `invCount_permSkewSum_one_right`), and direct-sum avoidance
  characterizations for `231`, `312`, `321`, and `avFib`.

## Source correspondence

Corresponds to Section 1 and Section 2 of `main.tex`:
- Section 1 (Introduction): `patSetFib`, `patSetA1`, `patSetA2`, `patSetB1`, `patSetB2`,
  `AvoidsSet`, `avoidsSetFinset`, `avFib`, `avA1`, `avA2`, `avB1`, `avB2`.
- Section 2 (Enumeration, direct sum and skew sum definition and examples): `permDirectSum`,
  `permSkewSum`, `permDirectSum_perm132_perm312`, `permSkewSum_perm132_perm312`, and supporting
  inversion-count and pattern-avoidance lemmas used in the structural decompositions.
-/

public section

namespace Papers.arxiv_2203_11416

open Equiv (Perm)
open Equiv.Perm PatternPerm

/-! ### 1. Additional canonical patterns and index characterizations -/

section CanonicalPatterns

/-- The permutation `1342` of size `4` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 3, 3 ↦ 1`). -/
@[expose] def perm1342 : PatternPerm :=
  PatternPerm.ofList [1, 3, 4, 2] (by decide) (by decide) (by decide)

/-- The permutation `21543` of size `5` (`0 ↦ 1, 1 ↦ 0, 2 ↦ 4, 3 ↦ 3, 4 ↦ 2`). -/
@[expose] def perm21543 : PatternPerm :=
  PatternPerm.ofList [2, 1, 5, 4, 3] (by decide) (by decide) (by decide)

/-- The permutation `21534` of size `5` (`0 ↦ 1, 1 ↦ 0, 2 ↦ 4, 3 ↦ 2, 4 ↦ 3`). -/
@[expose] def perm21534 : PatternPerm :=
  PatternPerm.ofList [2, 1, 5, 3, 4] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_perm1342 : perm1342.size = 4 := rfl
@[simp, grind =] theorem size_perm21543 : perm21543.size = 5 := rfl
@[simp, grind =] theorem size_perm21534 : perm21534.size = 5 := rfl

/-- Entry values of the pattern `perm1342`. -/
theorem val_perm_perm1342 (i : Fin 4) :
    (perm1342.perm i).val = ([0, 2, 3, 1] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm21543`. -/
theorem val_perm_perm21543 (i : Fin 5) :
    (perm21543.perm i).val = ([1, 0, 4, 3, 2] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm21534`. -/
theorem val_perm_perm21534 (i : Fin 5) :
    (perm21534.perm i).val = ([1, 0, 4, 2, 3] : List ℕ)[i.val] := by fin_cases i <;> rfl

private lemma not_exists_quad {α : Type*} [LT α] {P : α → α → α → α → Prop} :
    (¬ ∃ i j k l : α, i < j ∧ j < k ∧ k < l ∧ P i j k l) ↔
      ∀ i j k l : α, i < j → j < k → k < l → ¬ P i j k l :=
  ⟨fun h i j k l hij hjk hkl hp ↦ h ⟨i, j, k, l, hij, hjk, hkl, hp⟩,
   fun h ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ h i j k l hij hjk hkl hp⟩

private lemma not_exists_quint {α : Type*} [LT α] {P : α → α → α → α → α → Prop} :
    (¬ ∃ i j k l m : α, i < j ∧ j < k ∧ k < l ∧ l < m ∧ P i j k l m) ↔
      ∀ i j k l m : α, i < j → j < k → k < l → l < m → ¬ P i j k l m :=
  ⟨fun h i j k l m hij hjk hkl hlm hp ↦ h ⟨i, j, k, l, m, hij, hjk, hkl, hlm, hp⟩,
   fun h ⟨i, j, k, l, m, hij, hjk, hkl, hlm, hp⟩ ↦ h i j k l m hij hjk hkl hlm hp⟩

private def pos4 {α : Type*} (i j k l : α) : Fin 4 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k | ⟨3, _⟩ => l

private def pos5 {α : Type*} (i j k l m : α) : Fin 5 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k | ⟨3, _⟩ => l | ⟨4, _⟩ => m

private lemma strictMono_fin4_iff {α : Type*} [Preorder α] (f : Fin 4 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma strictMono_fin5_iff {α : Type*} [Preorder α] (f : Fin 5 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 ∧ f 3 < f 4 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma containsPattern_iff_rank {n s : ℕ} (ω : Perm (Fin n)) {π : PatternPerm}
    (hsz : π.size = s) (inv : Fin s → Fin s)
    (hinv : ∀ r : Fin s, (π.perm (inv r |>.cast hsz.symm)).val = r.val) :
    ω.ContainsPattern π ↔
      ∃ e : Fin s → Fin n, StrictMono e ∧ StrictMono (fun r ↦ ω (e (inv r))) := by
  cases π with
  | mk s' hs p =>
    dsimp only at hsz hinv; subst hsz
    have hinv' : ∀ r, p (inv r) = r := fun r ↦ Fin.ext (hinv r)
    rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
    refine ⟨fun ⟨e, hiso⟩ ↦ ⟨e, e.strictMono, fun r₁ r₂ hr ↦ ?_⟩, fun ⟨e, he, hsm⟩ ↦ ?_⟩
    · rw [hiso, hinv', hinv']; exact hr
    · refine ⟨OrderEmbedding.ofStrictMono e he, (isOrderIsomorphic_def _ _).mpr fun u v ↦ ?_⟩
      have hu : inv (p u) = u := p.injective (hinv' (p u))
      have hv : inv (p v) = v := p.injective (hinv' (p v))
      simpa only [OrderEmbedding.coe_ofStrictMono, hu, hv] using
        hsm.lt_iff_lt (a := p u) (b := p v)

private lemma exists_fin4_iff {α : Type*} {P : (Fin 4 → α) → Prop} :
    (∃ e : Fin 4 → α, P e) ↔ ∃ i j k l : α, P (pos4 i j k l) :=
  ⟨fun ⟨e, he⟩ ↦ ⟨e 0, e 1, e 2, e 3, by convert he; ext t; fin_cases t <;> rfl⟩,
   fun ⟨i, j, k, l, h⟩ ↦ ⟨pos4 i j k l, h⟩⟩

private lemma exists_fin5_iff {α : Type*} {P : (Fin 5 → α) → Prop} :
    (∃ e : Fin 5 → α, P e) ↔ ∃ i j k l m : α, P (pos5 i j k l m) :=
  ⟨fun ⟨e, he⟩ ↦ ⟨e 0, e 1, e 2, e 3, e 4, by convert he; ext t; fin_cases t <;> rfl⟩,
   fun ⟨i, j, k, l, m, h⟩ ↦ ⟨pos5 i j k l m, h⟩⟩

/-- `ω : Perm (Fin n)` contains `1342` iff there exist `i < j < k < l` with
`ω i < ω l < ω j < ω k`. -/
theorem containsPattern_perm1342_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm1342 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω i < ω l ∧ ω l < ω j ∧ ω j < ω k := by
  rw [containsPattern_iff_rank ω size_perm1342 (pos4 0 3 1 2) (fun r ↦ by fin_cases r <;> rfl),
    exists_fin4_iff]
  simp only [strictMono_fin4_iff, and_assoc]; rfl

/-- `ω : Perm (Fin n)` avoids `1342` iff no `i < j < k < l` satisfies
`ω i < ω l < ω j < ω k`. -/
theorem avoidsPattern_perm1342_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm1342 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω i < ω l ∧ ω l < ω j ∧ ω j < ω k) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm1342_iff ω).not.trans not_exists_quad)

/-- `ω : Perm (Fin n)` contains `21543` iff there exist `i < j < k < l < m` with
`ω j < ω i < ω m < ω l < ω k`. -/
theorem containsPattern_perm21543_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm21543 ↔
      ∃ i j k l m : Fin n, i < j ∧ j < k ∧ k < l ∧ l < m ∧
        ω j < ω i ∧ ω i < ω m ∧ ω m < ω l ∧ ω l < ω k := by
  rw [containsPattern_iff_rank ω size_perm21543 (pos5 1 0 4 3 2)
      (fun r ↦ by fin_cases r <;> rfl), exists_fin5_iff]
  simp only [strictMono_fin5_iff, and_assoc]; rfl

/-- `ω : Perm (Fin n)` avoids `21543` iff no `i < j < k < l < m` satisfies
`ω j < ω i < ω m < ω l < ω k`. -/
theorem avoidsPattern_perm21543_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm21543 ↔
      ∀ i j k l m : Fin n, i < j → j < k → k < l → l < m →
        ¬ (ω j < ω i ∧ ω i < ω m ∧ ω m < ω l ∧ ω l < ω k) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm21543_iff ω).not.trans not_exists_quint)

/-- `ω : Perm (Fin n)` contains `21534` iff there exist `i < j < k < l < m` with
`ω j < ω i < ω l < ω m < ω k`. -/
theorem containsPattern_perm21534_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm21534 ↔
      ∃ i j k l m : Fin n, i < j ∧ j < k ∧ k < l ∧ l < m ∧
        ω j < ω i ∧ ω i < ω l ∧ ω l < ω m ∧ ω m < ω k := by
  rw [containsPattern_iff_rank ω size_perm21534 (pos5 1 0 3 4 2)
      (fun r ↦ by fin_cases r <;> rfl), exists_fin5_iff]
  simp only [strictMono_fin5_iff, and_assoc]; rfl

/-- `ω : Perm (Fin n)` avoids `21534` iff no `i < j < k < l < m` satisfies
`ω j < ω i < ω l < ω m < ω k`. -/
theorem avoidsPattern_perm21534_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm21534 ↔
      ∀ i j k l m : Fin n, i < j → j < k → k < l → l < m →
        ¬ (ω j < ω i ∧ ω i < ω l ∧ ω l < ω m ∧ ω m < ω k) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm21534_iff ω).not.trans not_exists_quint)

private lemma perm321_le_perm4321 : perm321 ≤ perm4321 := by decide
theorem perm321_le_perm21543 : perm321 ≤ perm21543 := by decide
private lemma perm321_le_perm1432 : perm321 ≤ perm1432 := by decide
private lemma perm312_le_perm4123 : perm312 ≤ perm4123 := by decide
theorem perm312_le_perm21534 : perm312 ≤ perm21534 := by decide
theorem perm231_le_perm1342 : perm231 ≤ perm1342 := by decide

end CanonicalPatterns

/-! ### 2. Pattern sets and avoidance finsets -/

section PatternSets

/-- The Fibonacci pattern set `{231, 312, 321}`. -/
def patSetFib : Finset PatternPerm := {perm231, perm312, perm321}

/-- The pattern set `A₁ = {231, 312, 4321, 21543}`. -/
def patSetA1 : Finset PatternPerm := {perm231, perm312, perm4321, perm21543}

/-- The pattern set `A₂ = {231, 321, 4123, 21534}`. -/
def patSetA2 : Finset PatternPerm := {perm231, perm321, perm4123, perm21534}

/-- The pattern set `B₁ = {231, 312, 1432}`. -/
def patSetB1 : Finset PatternPerm := {perm231, perm312, perm1432}

/-- The pattern set `B₂ = {312, 321, 1342}`. -/
def patSetB2 : Finset PatternPerm := {perm312, perm321, perm1342}

theorem patSetFib_def : patSetFib = {perm231, perm312, perm321} := by rfl
theorem patSetA1_def : patSetA1 = {perm231, perm312, perm4321, perm21543} := by rfl
theorem patSetA2_def : patSetA2 = {perm231, perm321, perm4123, perm21534} := by rfl
theorem patSetB1_def : patSetB1 = {perm231, perm312, perm1432} := by rfl
theorem patSetB2_def : patSetB2 = {perm312, perm321, perm1342} := by rfl

/-- Predicate asserting that `ω : Perm (Fin n)` avoids every pattern in `S`. -/
def AvoidsSet (S : Finset PatternPerm) {n : ℕ} (ω : Perm (Fin n)) : Prop :=
  ∀ π ∈ S, ω.AvoidsPattern π

/-- Computable decidability of `AvoidsSet S` on `Perm (Fin n)`. -/
instance instDecidablePredAvoidsSet (S : Finset PatternPerm) {n : ℕ} :
    DecidablePred (@AvoidsSet S n) :=
  fun ω ↦ inferInstanceAs (Decidable (∀ π ∈ S, ω.AvoidsPattern π))

/-- Definitional unfolding of `AvoidsSet`. -/
theorem avoidsSet_def (S : Finset PatternPerm) {n : ℕ} (ω : Perm (Fin n)) :
    AvoidsSet S ω ↔ ∀ π ∈ S, ω.AvoidsPattern π := by rfl

/-- Characterization of `AvoidsSet S ω`. -/
@[simp, grind =] theorem avoidsSet_iff (S : Finset PatternPerm) {n : ℕ} (ω : Perm (Fin n)) :
    AvoidsSet S ω ↔ ∀ π ∈ S, ω.AvoidsPattern π := by rfl

/-- The finset `Av_n(S)` of permutations in `Perm (Fin n)` avoiding every pattern in `S`. -/
def avoidsSetFinset (n : ℕ) (S : Finset PatternPerm) : Finset (Perm (Fin n)) :=
  Finset.univ.filter (fun ω ↦ AvoidsSet S ω)

/-- Definitional unfolding of `avoidsSetFinset`. -/
theorem avoidsSetFinset_def (n : ℕ) (S : Finset PatternPerm) :
    avoidsSetFinset n S = Finset.univ.filter (fun ω ↦ AvoidsSet S ω) := by rfl

/-- Membership in `avoidsSetFinset n S`. -/
@[simp, grind =] theorem mem_avoidsSetFinset {n : ℕ} {S : Finset PatternPerm}
    {ω : Perm (Fin n)} :
    ω ∈ avoidsSetFinset n S ↔ AvoidsSet S ω := by
  simp [avoidsSetFinset]

/-- The finset `Av_n(231, 312, 321)` of Fibonacci permutations of length `n`. -/
def avFib (n : ℕ) : Finset (Perm (Fin n)) := avoidsSetFinset n patSetFib

/-- The finset `Av_n(A₁) = Av_n(231, 312, 4321, 21543)`. -/
def avA1 (n : ℕ) : Finset (Perm (Fin n)) := avoidsSetFinset n patSetA1

/-- The finset `Av_n(A₂) = Av_n(231, 321, 4123, 21534)`. -/
def avA2 (n : ℕ) : Finset (Perm (Fin n)) := avoidsSetFinset n patSetA2

/-- The finset `Av_n(B₁) = Av_n(231, 312, 1432)`. -/
def avB1 (n : ℕ) : Finset (Perm (Fin n)) := avoidsSetFinset n patSetB1

/-- The finset `Av_n(B₂) = Av_n(312, 321, 1342)`. -/
def avB2 (n : ℕ) : Finset (Perm (Fin n)) := avoidsSetFinset n patSetB2

theorem avFib_def (n : ℕ) : avFib n = avoidsSetFinset n patSetFib := by rfl
theorem avA1_def (n : ℕ) : avA1 n = avoidsSetFinset n patSetA1 := by rfl
theorem avA2_def (n : ℕ) : avA2 n = avoidsSetFinset n patSetA2 := by rfl
theorem avB1_def (n : ℕ) : avB1 n = avoidsSetFinset n patSetB1 := by rfl
theorem avB2_def (n : ℕ) : avB2 n = avoidsSetFinset n patSetB2 := by rfl

/-- Membership in `avFib n` in terms of individual pattern avoidance. -/
@[grind =] theorem mem_avFib_iff {n : ℕ} {ω : Perm (Fin n)} :
    ω ∈ avFib n ↔
      ω.AvoidsPattern perm231 ∧ ω.AvoidsPattern perm312 ∧ ω.AvoidsPattern perm321 := by
  simp [avFib, patSetFib]

/-- Membership in `avA1 n` in terms of individual pattern avoidance. -/
@[grind =] theorem mem_avA1_iff {n : ℕ} {ω : Perm (Fin n)} :
    ω ∈ avA1 n ↔
      ω.AvoidsPattern perm231 ∧ ω.AvoidsPattern perm312 ∧
        ω.AvoidsPattern perm4321 ∧ ω.AvoidsPattern perm21543 := by
  simp [avA1, patSetA1]

/-- Membership in `avA2 n` in terms of individual pattern avoidance. -/
@[grind =] theorem mem_avA2_iff {n : ℕ} {ω : Perm (Fin n)} :
    ω ∈ avA2 n ↔
      ω.AvoidsPattern perm231 ∧ ω.AvoidsPattern perm321 ∧
        ω.AvoidsPattern perm4123 ∧ ω.AvoidsPattern perm21534 := by
  simp [avA2, patSetA2]

/-- Membership in `avB1 n` in terms of individual pattern avoidance. -/
@[grind =] theorem mem_avB1_iff {n : ℕ} {ω : Perm (Fin n)} :
    ω ∈ avB1 n ↔
      ω.AvoidsPattern perm231 ∧ ω.AvoidsPattern perm312 ∧ ω.AvoidsPattern perm1432 := by
  simp [avB1, patSetB1]

/-- Membership in `avB2 n` in terms of individual pattern avoidance. -/
@[grind =] theorem mem_avB2_iff {n : ℕ} {ω : Perm (Fin n)} :
    ω ∈ avB2 n ↔
      ω.AvoidsPattern perm312 ∧ ω.AvoidsPattern perm321 ∧ ω.AvoidsPattern perm1342 := by
  simp [avB2, patSetB2]

/-- Every Fibonacci permutation belongs to `Av_n(A₁)`. -/
theorem avFib_subset_avA1 (n : ℕ) : avFib n ⊆ avA1 n := by
  intro ω hω
  rcases mem_avFib_iff.mp hω with ⟨h231, h312, h321⟩
  exact mem_avA1_iff.mpr
    ⟨h231, h312, h321.mono_right perm321_le_perm4321, h321.mono_right perm321_le_perm21543⟩

/-- Every Fibonacci permutation belongs to `Av_n(A₂)`. -/
theorem avFib_subset_avA2 (n : ℕ) : avFib n ⊆ avA2 n := by
  intro ω hω
  rcases mem_avFib_iff.mp hω with ⟨h231, h312, h321⟩
  exact mem_avA2_iff.mpr
    ⟨h231, h321, h312.mono_right perm312_le_perm4123, h312.mono_right perm312_le_perm21534⟩

/-- Every Fibonacci permutation belongs to `Av_n(B₁)`. -/
theorem avFib_subset_avB1 (n : ℕ) : avFib n ⊆ avB1 n := by
  intro ω hω
  rcases mem_avFib_iff.mp hω with ⟨h231, h312, h321⟩
  exact mem_avB1_iff.mpr ⟨h231, h312, h321.mono_right perm321_le_perm1432⟩

/-- Every Fibonacci permutation belongs to `Av_n(B₂)`. -/
theorem avFib_subset_avB2 (n : ℕ) : avFib n ⊆ avB2 n := by
  intro ω hω
  rcases mem_avFib_iff.mp hω with ⟨h231, h312, h321⟩
  exact mem_avB2_iff.mpr ⟨h312, h321, h231.mono_right perm231_le_perm1342⟩

/-- For `n = 0`, `avFib 0 = {1}`. -/
@[simp] theorem avFib_zero : avFib 0 = {1} := by
  ext ω; simp [avFib, Subsingleton.elim ω 1]

/-- For `n = 0`, `avoidsSetFinset 0 S = {1}`. -/
@[simp] theorem avoidsSetFinset_zero (S : Finset PatternPerm) : avoidsSetFinset 0 S = {1} := by
  ext ω; simp [avoidsSetFinset, Subsingleton.elim ω 1]

@[simp] theorem avA1_zero : avA1 0 = {1} := avoidsSetFinset_zero patSetA1
@[simp] theorem avA2_zero : avA2 0 = {1} := avoidsSetFinset_zero patSetA2
@[simp] theorem avB1_zero : avB1 0 = {1} := avoidsSetFinset_zero patSetB1
@[simp] theorem avB2_zero : avB2 0 = {1} := avoidsSetFinset_zero patSetB2

/-- The identity permutation on `Fin n` is Fibonacci for every `n : ℕ`. -/
@[simp] theorem one_mem_avFib (n : ℕ) : (1 : Perm (Fin n)) ∈ avFib n := by
  rw [mem_avFib_iff, avoidsPattern_perm231_iff, avoidsPattern_perm312_iff,
    avoidsPattern_perm321_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i j k hij hjk ⟨hki, _⟩; exact lt_asymm (hij.trans hjk) hki
  · intro i j k hij hjk ⟨_, hki⟩; exact lt_asymm (hij.trans hjk) hki
  · intro i j k hij hjk ⟨hkj, hji⟩; exact lt_asymm (hij.trans hjk) (hkj.trans hji)

end PatternSets

/-! ### 3. Direct sum and skew sum on `Equiv.Perm (Fin n)` -/

section DirectAndSkewSum

/-- The direct sum `π ⊕ σ` of permutations `π : Perm (Fin m)` and `σ : Perm (Fin k)`, placing
`π` on the lower block and `σ` shifted up by `m` on the upper block. -/
def permDirectSum {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k)) :
    Perm (Fin (m + k)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr π σ).trans finSumFinEquiv)

/-- The skew sum `π ⊖ σ` of permutations `π : Perm (Fin m)` and `σ : Perm (Fin k)`, placing
`π` shifted up by `k` on the first `m` positions and `σ` on the last `k` positions. -/
def permSkewSum {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k)) :
    Perm (Fin (m + k)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr π σ).trans
    ((Equiv.sumComm (Fin m) (Fin k)).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_comm k m)))))

theorem permDirectSum_def {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k)) :
    permDirectSum π σ =
      finSumFinEquiv.symm.trans ((Equiv.sumCongr π σ).trans finSumFinEquiv) := by rfl

theorem permSkewSum_def {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k)) :
    permSkewSum π σ =
      finSumFinEquiv.symm.trans ((Equiv.sumCongr π σ).trans
        ((Equiv.sumComm (Fin m) (Fin k)).trans
          (finSumFinEquiv.trans (finCongr (Nat.add_comm k m))))) := by rfl

/-- Evaluation of `π ⊕ σ` on the left block `Fin.castAdd k i`. -/
@[simp, grind =] theorem permDirectSum_castAdd {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k))
    (i : Fin m) :
    permDirectSum π σ (Fin.castAdd k i) = Fin.castAdd k (π i) := by
  change finSumFinEquiv (Equiv.sumCongr π σ (finSumFinEquiv.symm (Fin.castAdd k i))) =
    Fin.castAdd k (π i)
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]; rfl

/-- Evaluation of `π ⊕ σ` on the right block `Fin.natAdd m j`. -/
@[simp, grind =] theorem permDirectSum_natAdd {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k))
    (j : Fin k) :
    permDirectSum π σ (Fin.natAdd m j) = Fin.natAdd m (σ j) := by
  change finSumFinEquiv (Equiv.sumCongr π σ (finSumFinEquiv.symm (Fin.natAdd m j))) =
    Fin.natAdd m (σ j)
  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]; rfl

/-- Evaluation of `π ⊖ σ` on the left block `Fin.castAdd k i`. -/
@[simp, grind =] theorem permSkewSum_castAdd {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k))
    (i : Fin m) :
    permSkewSum π σ (Fin.castAdd k i) = Fin.addNat (π i) k := by
  ext
  change (finCongr (Nat.add_comm k m) (finSumFinEquiv (Equiv.sumComm _ _
    (Equiv.sumCongr π σ (finSumFinEquiv.symm (Fin.castAdd k i)))))).val = (π i).val + k
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]; simp [Nat.add_comm]

/-- Evaluation of `π ⊖ σ` on the right block `Fin.natAdd m j`. -/
@[simp, grind =] theorem permSkewSum_natAdd {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k))
    (j : Fin k) :
    permSkewSum π σ (Fin.natAdd m j) = Fin.castLE (Nat.le_add_left k m) (σ j) := by
  ext
  change (finCongr (Nat.add_comm k m) (finSumFinEquiv (Equiv.sumComm _ _
    (Equiv.sumCongr π σ (finSumFinEquiv.symm (Fin.natAdd m j)))))).val = (σ j).val
  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]; simp

/-- Value formula for `permDirectSum π σ x` when `x.val < m`. -/
theorem val_permDirectSum_lt {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k))
    {x : Fin (m + k)} (hx : x.val < m) :
    (permDirectSum π σ x).val = (π ⟨x.val, hx⟩).val :=
  (congrArg (fun z ↦ (permDirectSum π σ z).val)
    (Fin.ext rfl : x = Fin.castAdd k ⟨x.val, hx⟩)).trans (by rw [permDirectSum_castAdd]; rfl)

/-- Value formula for `permDirectSum π σ x` when `m ≤ x.val`. -/
theorem val_permDirectSum_ge {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k))
    {x : Fin (m + k)} (hx : m ≤ x.val) :
    (permDirectSum π σ x).val = m + (σ ⟨x.val - m, by have := x.isLt; omega⟩).val :=
  (congrArg (fun z ↦ (permDirectSum π σ z).val)
    (Fin.ext (by simp; omega) : x = Fin.natAdd m ⟨x.val - m, by have := x.isLt; omega⟩)).trans
    (by rw [permDirectSum_natAdd]; rfl)

/-- Value formula for `permSkewSum π σ x` when `x.val < m`. -/
theorem val_permSkewSum_lt {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k))
    {x : Fin (m + k)} (hx : x.val < m) :
    (permSkewSum π σ x).val = (π ⟨x.val, hx⟩).val + k :=
  (congrArg (fun z ↦ (permSkewSum π σ z).val)
    (Fin.ext rfl : x = Fin.castAdd k ⟨x.val, hx⟩)).trans (by rw [permSkewSum_castAdd]; rfl)

/-- Value formula for `permSkewSum π σ x` when `m ≤ x.val`. -/
theorem val_permSkewSum_ge {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k))
    {x : Fin (m + k)} (hx : m ≤ x.val) :
    (permSkewSum π σ x).val = (σ ⟨x.val - m, by have := x.isLt; omega⟩).val :=
  (congrArg (fun z ↦ (permSkewSum π σ z).val)
    (Fin.ext (by simp; omega) : x = Fin.natAdd m ⟨x.val - m, by have := x.isLt; omega⟩)).trans
    (by rw [permSkewSum_natAdd]; rfl)

/-- Unconditional entry-value formula for `permDirectSum π σ x`. -/
theorem val_permDirectSum {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k))
    (x : Fin (m + k)) :
    (permDirectSum π σ x).val =
      if h : x.val < m then (π ⟨x.val, h⟩).val
      else m + (σ ⟨x.val - m, by have := x.isLt; omega⟩).val := by
  split_ifs with h
  · exact val_permDirectSum_lt π σ h
  · exact val_permDirectSum_ge π σ (Nat.not_lt.mp h)

/-- Unconditional entry-value formula for `permSkewSum π σ x`. -/
theorem val_permSkewSum {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k))
    (x : Fin (m + k)) :
    (permSkewSum π σ x).val =
      if h : x.val < m then (π ⟨x.val, h⟩).val + k
      else (σ ⟨x.val - m, by have := x.isLt; omega⟩).val := by
  split_ifs with h
  · exact val_permSkewSum_lt π σ h
  · exact val_permSkewSum_ge π σ (Nat.not_lt.mp h)

/-- Direct sum with the empty permutation on the right leaves `π` unchanged. -/
@[simp, grind =] theorem permDirectSum_zero_right {m : ℕ} (π : Perm (Fin m))
    (σ : Perm (Fin 0) := 1) : permDirectSum π σ = π := by
  ext i
  have hi : i = Fin.castAdd 0 i := Fin.ext rfl
  rw [hi, permDirectSum_castAdd]; rfl

/-- `permDirectSum` is injective on pairs `(π, σ)` of fixed sizes. -/
theorem permDirectSum_injective {m k : ℕ} {π₁ π₂ : Perm (Fin m)} {σ₁ σ₂ : Perm (Fin k)}
    (h : permDirectSum π₁ σ₁ = permDirectSum π₂ σ₂) : π₁ = π₂ ∧ σ₁ = σ₂ := by
  refine ⟨Equiv.ext fun i ↦ Fin.ext ?_, Equiv.ext fun j ↦ Fin.ext ?_⟩
  · have hi := DFunLike.congr_fun h (Fin.castAdd k i)
    rw [permDirectSum_castAdd, permDirectSum_castAdd] at hi
    exact congrArg (Fin.val : Fin (m + k) → ℕ) hi
  · have hj := DFunLike.congr_fun h (Fin.natAdd m j)
    rw [permDirectSum_natAdd, permDirectSum_natAdd] at hj
    have hv := congrArg (Fin.val : Fin (m + k) → ℕ) hj
    simp only [Fin.val_natAdd, Nat.add_left_cancel_iff] at hv
    exact hv

/-- Equality of direct sums of fixed block sizes characterizes componentwise equality. -/
@[simp, grind =] theorem permDirectSum_eq_iff {m k : ℕ} {π₁ π₂ : Perm (Fin m)}
    {σ₁ σ₂ : Perm (Fin k)} :
    permDirectSum π₁ σ₁ = permDirectSum π₂ σ₂ ↔ π₁ = π₂ ∧ σ₁ = σ₂ :=
  ⟨permDirectSum_injective, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

/-- Concrete direct-sum example: `132 ⊕ 312 = 132645`. -/
theorem permDirectSum_perm132_perm312 :
    permDirectSum perm132.perm perm312.perm =
      (ofList [1, 3, 2, 6, 4, 5] (by decide) (by decide) (by decide)).perm := by
  ext i; fin_cases i <;> rfl

/-- Concrete skew-sum example: `132 ⊖ 312 = 465312`. -/
theorem permSkewSum_perm132_perm312 :
    permSkewSum perm132.perm perm312.perm =
      (ofList [4, 6, 5, 3, 1, 2] (by decide) (by decide) (by decide)).perm := by
  ext i; fin_cases i <;> rfl

private lemma card_filter_prod_fin_add {m k : ℕ}
    (P : Fin (m + k) × Fin (m + k) → Prop) [DecidablePred P]
    (P₁ : Fin m × Fin m → Prop) [DecidablePred P₁]
    (P₂ : Fin k × Fin k → Prop) [DecidablePred P₂]
    (P₁₂ : Fin m × Fin k → Prop) [DecidablePred P₁₂]
    (h11 : ∀ i₁ i₂ : Fin m, P (Fin.castAdd k i₁, Fin.castAdd k i₂) ↔ P₁ (i₁, i₂))
    (h22 : ∀ j₁ j₂ : Fin k, P (Fin.natAdd m j₁, Fin.natAdd m j₂) ↔ P₂ (j₁, j₂))
    (h12 : ∀ (i : Fin m) (j : Fin k), P (Fin.castAdd k i, Fin.natAdd m j) ↔ P₁₂ (i, j))
    (h21 : ∀ (j : Fin k) (i : Fin m), ¬ P (Fin.natAdd m j, Fin.castAdd k i)) :
    (Finset.univ.filter P).card =
      (Finset.univ.filter P₁).card + (Finset.univ.filter P₂).card +
        (Finset.univ.filter P₁₂).card := by
  have h21' : ∀ (j : Fin k) (i : Fin m), P (Fin.natAdd m j, Fin.castAdd k i) ↔ False :=
    fun j i ↦ iff_false_intro (h21 j i)
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_add,
    Finset.sum_add_distrib, h11, h22, h12, h21', ite_false, Finset.sum_const_zero]
  omega

/-- Inversion number `inv(ω)` of `ω : Perm (Fin n)`: the number of pairs `i < j` with
`ω j < ω i`. -/
def invCount {n : ℕ} (ω : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ ω p.2 < ω p.1).card

/-- Definitional unfolding of `invCount`. -/
theorem invCount_def {n : ℕ} (ω : Perm (Fin n)) :
    invCount ω =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ ω p.2 < ω p.1).card := by rfl

/-- The unique permutation on `Fin 0` has `0` inversions. -/
@[simp] theorem invCount_zero (ω : Perm (Fin 0)) : invCount ω = 0 := by
  rw [invCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _; exact Fin.elim0 p.1

/-- Every permutation on `Fin 1` has `0` inversions. -/
@[simp] theorem invCount_fin_one (ω : Perm (Fin 1)) : invCount ω = 0 := by
  rw [invCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b⟩ _ ⟨hab, _⟩
  exact ne_of_lt hab (Subsingleton.elim a b)

/-- The identity permutation has `0` inversions. -/
@[simp] theorem invCount_one {n : ℕ} : invCount (1 : Perm (Fin n)) = 0 := by
  rw [invCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b⟩ _ ⟨hab, hba⟩
  exact lt_asymm hab hba

private lemma id_le_of_strictMono_fin {n : ℕ} {π : Perm (Fin n)} (hπ : StrictMono π)
    (i : Fin n) : i ≤ π i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact Fin.le_def.mpr (Nat.zero_le _)
  | succ r ih =>
    have hr := Nat.lt_of_succ_lt hk
    exact Fin.le_def.mpr <| Nat.succ_le_of_lt <| lt_of_le_of_lt (Fin.le_def.mp (ih hr))
      (hπ (Fin.lt_def.mpr (Nat.lt_succ_self r) : (⟨r, hr⟩ : Fin n) < ⟨r + 1, hk⟩))

/-- A permutation has `0` inversions if and only if it is the identity. -/
theorem invCount_eq_zero_iff {n : ℕ} {ω : Perm (Fin n)} : invCount ω = 0 ↔ ω = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ invCount_one⟩
  rw [invCount_def, Finset.card_eq_zero] at h
  have hmono : StrictMono ω := fun a b hab ↦
    (lt_or_gt_of_ne (ω.injective.ne (ne_of_lt hab))).resolve_right fun hba ↦ by
      have hmem : (a, b) ∈ Finset.univ.filter
          (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ ω p.2 < ω p.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hba⟩
      simp [h] at hmem
  have hsymm : StrictMono ω.symm := fun a b hab ↦ lt_of_not_ge fun hge ↦
    not_le_of_gt hab <| by simpa only [Equiv.apply_symm_apply] using hmono.monotone hge
  exact Equiv.ext fun i ↦
    le_antisymm (by simpa using hmono.monotone (id_le_of_strictMono_fin hsymm i))
      (id_le_of_strictMono_fin hmono i)

private lemma card_lt_pairs (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = n.choose 2 := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hlast : ∀ x : Fin (k + 1), ¬ Fin.last k < x := fun x ↦ not_lt.mpr (Fin.le_last x)
    have hsplit : (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2).card =
        (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2).card + k := by
      simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_castSucc,
        Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, hlast,
        ite_true, ite_false, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, add_zero]
    rw [hsplit, ih, Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

/-- The reversal permutation on `Fin n` has `n.choose 2` inversions. -/
@[simp] theorem invCount_revPerm {n : ℕ} :
    invCount (Fin.revPerm : Perm (Fin n)) = n.choose 2 := by
  rw [invCount_def, ← card_lt_pairs n]
  congr 1; ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro hab
  rw [Fin.lt_def, Fin.revPerm_apply, Fin.revPerm_apply, Fin.val_rev, Fin.val_rev]
  have := a.isLt; have := b.isLt; have : a.val < b.val := hab; omega

/-- Inversion count of a direct sum: `inv(π ⊕ σ) = inv(π) + inv(σ)`. -/
theorem invCount_permDirectSum {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k)) :
    invCount (permDirectSum π σ) = invCount π + invCount σ := by
  rw [invCount_def, invCount_def, invCount_def]
  have h := card_filter_prod_fin_add
    (P := fun p : Fin (m + k) × Fin (m + k) ↦
      p.1 < p.2 ∧ permDirectSum π σ p.2 < permDirectSum π σ p.1)
    (P₁ := fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ π p.2 < π p.1)
    (P₂ := fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ σ p.2 < σ p.1)
    (P₁₂ := fun _ : Fin m × Fin k ↦ False)
    (fun i₁ i₂ ↦ by simp only [permDirectSum_castAdd, Fin.lt_def, Fin.val_castAdd])
    (fun j₁ j₂ ↦ by
      simp only [permDirectSum_natAdd, Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left])
    (fun i j ↦ by
      simp only [permDirectSum_castAdd, permDirectSum_natAdd, iff_false, not_and, not_lt]
      intro _; rw [Fin.le_def]; simp; have := (π i).isLt; omega)
    (fun j i ⟨hlt, _⟩ ↦ by rw [Fin.lt_def] at hlt; simp at hlt; have := i.isLt; omega)
  simpa using h

/-- Appending a fixed maximum at the end preserves inversion count. -/
@[simp, grind =] theorem invCount_permDirectSum_one_right {m : ℕ} (π : Perm (Fin m)) :
    invCount (permDirectSum π (1 : Perm (Fin 1))) = invCount π := by
  rw [invCount_permDirectSum, invCount_fin_one, add_zero]

/-- Inversion count of a skew sum: `inv(π ⊖ σ) = inv(π) + inv(σ) + m * k`. -/
theorem invCount_permSkewSum {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k)) :
    invCount (permSkewSum π σ) = invCount π + invCount σ + m * k := by
  rw [invCount_def, invCount_def, invCount_def]
  have h := card_filter_prod_fin_add
    (P := fun p : Fin (m + k) × Fin (m + k) ↦
      p.1 < p.2 ∧ permSkewSum π σ p.2 < permSkewSum π σ p.1)
    (P₁ := fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ π p.2 < π p.1)
    (P₂ := fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ σ p.2 < σ p.1)
    (P₁₂ := fun _ : Fin m × Fin k ↦ True)
    (fun i₁ i₂ ↦ by
      simp only [permSkewSum_castAdd, Fin.lt_def, Fin.val_castAdd,
        Fin.val_addNat, Nat.add_lt_add_iff_right])
    (fun j₁ j₂ ↦ by
      simp only [permSkewSum_natAdd, Fin.lt_def, Fin.val_natAdd,
        Fin.val_castLE, Nat.add_lt_add_iff_left])
    (fun i j ↦ by
      simp only [permSkewSum_castAdd, permSkewSum_natAdd, iff_true, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd, Fin.val_castLE, Fin.val_addNat]
      have := i.isLt; have := (σ j).isLt; omega)
    (fun j i ⟨hlt, _⟩ ↦ by rw [Fin.lt_def] at hlt; simp at hlt; have := i.isLt; omega)
  simpa [Fintype.card_fin] using h

/-- Appending a minimum entry `0` at the end via `π ⊖ 1` adds `m` inversions. -/
@[simp, grind =] theorem invCount_permSkewSum_one_right {m : ℕ} (π : Perm (Fin m)) :
    invCount (permSkewSum π (1 : Perm (Fin 1))) = invCount π + m := by
  rw [invCount_permSkewSum, invCount_fin_one, add_zero, mul_one]

private lemma avoids_val_triple_permDirectSum_iff {R : ℕ → ℕ → ℕ → Prop}
    (hlt : ∀ {a b c : ℕ}, R a b c → c < a)
    (hshift : ∀ (d : ℕ) {a b c : ℕ}, R (d + a) (d + b) (d + c) ↔ R a b c)
    {m k : ℕ} (π : Perm (Fin m)) (σ : Perm (Fin k)) :
    (∀ i j r : Fin (m + k), i < j → j < r →
      ¬ R (permDirectSum π σ i).val (permDirectSum π σ j).val (permDirectSum π σ r).val) ↔
      (∀ i j r : Fin m, i < j → j < r → ¬ R (π i).val (π j).val (π r).val) ∧
        (∀ i j r : Fin k, i < j → j < r → ¬ R (σ i).val (σ j).val (σ r).val) := by
  constructor
  · intro h
    refine ⟨fun i j r hij hjr hp ↦ ?_, fun i j r hij hjr hp ↦ ?_⟩
    · have h' := h (Fin.castAdd k i) (Fin.castAdd k j) (Fin.castAdd k r)
        ((Fin.strictMono_castAdd k).lt_iff_lt.mpr hij)
        ((Fin.strictMono_castAdd k).lt_iff_lt.mpr hjr)
      simp only [permDirectSum_castAdd, Fin.val_castAdd] at h'; exact h' hp
    · have h' := h (Fin.natAdd m i) (Fin.natAdd m j) (Fin.natAdd m r)
        ((Fin.natAdd_lt_natAdd_iff m).mpr hij) ((Fin.natAdd_lt_natAdd_iff m).mpr hjr)
      simp only [permDirectSum_natAdd, Fin.val_natAdd, hshift m] at h'; exact h' hp
  · rintro ⟨hπ, hσ⟩ i j r hij hjr hp
    by_cases hr : r.val < m
    · have hi : i.val < m := Nat.lt_trans (hij.trans hjr) hr
      have hj : j.val < m := Nat.lt_trans hjr hr
      rw [val_permDirectSum_lt π σ hi, val_permDirectSum_lt π σ hj,
        val_permDirectSum_lt π σ hr] at hp
      exact hπ ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨r.val, hr⟩ hij hjr hp
    · have hr' : m ≤ r.val := Nat.not_lt.mp hr
      by_cases hi : i.val < m
      · have hlt' := hlt hp
        rw [val_permDirectSum_lt π σ hi, val_permDirectSum_ge π σ hr'] at hlt'
        have := (π ⟨i.val, hi⟩).isLt; omega
      · have hi' : m ≤ i.val := Nat.not_lt.mp hi
        have hj' : m ≤ j.val := hi'.trans (le_of_lt hij)
        rw [val_permDirectSum_ge π σ hi', val_permDirectSum_ge π σ hj',
          val_permDirectSum_ge π σ hr', hshift m] at hp
        exact hσ ⟨i.val - m, by have := i.isLt; omega⟩ ⟨j.val - m, by have := j.isLt; omega⟩
          ⟨r.val - m, by have := r.isLt; omega⟩
          (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega) hp

/-- `π ⊕ σ` avoids `231` if and only if both `π` and `σ` avoid `231`. -/
theorem avoidsPattern_perm231_permDirectSum_iff {m k : ℕ} (π : Perm (Fin m))
    (σ : Perm (Fin k)) :
    (permDirectSum π σ).AvoidsPattern perm231 ↔
      π.AvoidsPattern perm231 ∧ σ.AvoidsPattern perm231 := by
  rw [avoidsPattern_perm231_iff, avoidsPattern_perm231_iff, avoidsPattern_perm231_iff]
  exact avoids_val_triple_permDirectSum_iff
    (R := fun a b c ↦ c < a ∧ a < b) (fun h ↦ h.1) (fun _ ↦ by omega) π σ

/-- `π ⊕ σ` avoids `312` if and only if both `π` and `σ` avoid `312`. -/
theorem avoidsPattern_perm312_permDirectSum_iff {m k : ℕ} (π : Perm (Fin m))
    (σ : Perm (Fin k)) :
    (permDirectSum π σ).AvoidsPattern perm312 ↔
      π.AvoidsPattern perm312 ∧ σ.AvoidsPattern perm312 := by
  rw [avoidsPattern_perm312_iff, avoidsPattern_perm312_iff, avoidsPattern_perm312_iff]
  exact avoids_val_triple_permDirectSum_iff
    (R := fun a b c ↦ b < c ∧ c < a) (fun h ↦ h.2) (fun _ ↦ by omega) π σ

/-- `π ⊕ σ` avoids `321` if and only if both `π` and `σ` avoid `321`. -/
theorem avoidsPattern_perm321_permDirectSum_iff {m k : ℕ} (π : Perm (Fin m))
    (σ : Perm (Fin k)) :
    (permDirectSum π σ).AvoidsPattern perm321 ↔
      π.AvoidsPattern perm321 ∧ σ.AvoidsPattern perm321 := by
  rw [avoidsPattern_perm321_iff, avoidsPattern_perm321_iff, avoidsPattern_perm321_iff]
  exact avoids_val_triple_permDirectSum_iff
    (R := fun a b c ↦ c < b ∧ b < a) (fun h ↦ h.1.trans h.2) (fun _ ↦ by omega) π σ

/-- `π ⊕ σ` is Fibonacci if and only if both `π` and `σ` are Fibonacci. -/
@[simp, grind =] theorem permDirectSum_mem_avFib_iff {m k : ℕ} (π : Perm (Fin m))
    (σ : Perm (Fin k)) :
    permDirectSum π σ ∈ avFib (m + k) ↔ π ∈ avFib m ∧ σ ∈ avFib k := by
  simp only [mem_avFib_iff, avoidsPattern_perm231_permDirectSum_iff,
    avoidsPattern_perm312_permDirectSum_iff, avoidsPattern_perm321_permDirectSum_iff]
  tauto

end DirectAndSkewSum

end Papers.arxiv_2203_11416
