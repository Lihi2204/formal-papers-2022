module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On
   Permutations Avoiding Partially Ordered Patterns Defined by Bipartite Graphs",
   arXiv:2204.08936, https://arxiv.org/abs/2204.08936, DOI: https://doi.org/10.37236/11199.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.PosetDeletion
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disjoint-Chain Partially Ordered Patterns and Quasi-Avoidance

Foundational definitions, structural characterizations, quasi-avoidance recurrences, and the
quasi-avoidance exponential generating function identity for Section 4 of
Sergey Kitaev and Artem Pyatkin, *On permutations avoiding partially ordered patterns defined by
bipartite graphs* (`arXiv:2204.08936`, `main.tex`,
lines 1121–1210), formalized under standard Lean axioms.

## Main declarations

- `chainOfPerm`, `chainOfPerm_eq_ofPatternPerm`, `avoidCount_chainOfPerm`,
  `avoidCount_chainOfPerm_two`, `avoidEgf_chainOfPerm_two`, `isBipartite_chainOfPerm_iff`:
  the chain partially ordered pattern on `Fin σ.size` labeled from top to bottom by `σ`, its
  identification with `PosetPattern.ofPatternPerm σ.reverse.inv`, classical avoidance count,
  unique avoiding permutation of each length when `σ.size = 2` (so `(chainOfPerm σ).avoidEgf =
  PowerSeries.exp ℚ`), and equivalence of bipartiteness with `σ.size ≤ 2`.
- `disjointUnion`, `disjointUnion_assoc`, `isBipartite_disjointUnion_iff`: label-shifted disjoint
  union of two partially ordered patterns, associativity, and characterization of bipartiteness.
- `dcPattern`, `size_dcPattern`, `isBipartite_dcPattern_iff`,
  `isBipartite_and_size_dcPattern_eq_two_mul_iff`, `isBipartite_dcPattern_of_size_two`:
  disjoint-chains partially ordered patterns `[σ₁, ..., σ_m]`, total size formula, and
  characterizations of bipartiteness (`∀ σ ∈ l, σ.size ≤ 2`) and length-`2m` bipartiteness
  (`∀ σ ∈ l, σ.size = 2`).
- `occurrenceFinset`, `occurrenceCount`, `QuasiAvoidsPosetPattern`, `quasiAvoidFinset`,
  `quasiAvoidCount`, `avoidCount_add_quasiAvoidCount`, `quasiAvoidCount_succ`: exact POP
  occurrence counting, quasi-avoidance (`ω` contains `p` while its length-`(n - 1)` prefix avoids
  `p`), and the counting recurrence `a^★(n + 1) = (n + 1) * a(n) - a(n + 1)`.
- `quasiAvoidEgf`, `quasiAvoidEgf_eq`: exponential generating function `A^★(X)` for permutations
  quasi-avoiding `p` and the identity `A^★(X) = (X - 1) A(X) + 1`, together with the concrete
  witness `witness_quasiAvoids_416532` on `π = 416532` and `p = ({1, 2} / {3, 4})`.

## Source correspondence

Corresponds to Section 4 of `main.tex`
(`arXiv:2204.08936`):
- Disjoint-chains POP definition, bipartiteness remark, and examples (lines 1121–1196):
  `chainOfPerm`, `chainOfPerm_eq_ofPatternPerm`, `avoidCount_chainOfPerm`,
  `avoidCount_chainOfPerm_two`, `avoidEgf_chainOfPerm_two`, `isBipartite_chainOfPerm_iff`,
  `disjointUnion`, `disjointUnion_assoc`, `isBipartite_disjointUnion_iff`, `dcPattern`,
  `size_dcPattern`, `isBipartite_dcPattern_iff`, `isBipartite_and_size_dcPattern_eq_two_mul_iff`,
  `isBipartite_dcPattern_of_size_two`, `witness_dcPattern_bipartite_12_43_65`,
  `witness_chainOfPerm_231_not_isBipartite`.
- Quasi-avoidance definition, `416532` example, Equation (7), and
  Proposition 4.1 (, lines 1197–1210): `occurrenceFinset`, `occurrenceCount`,
  `QuasiAvoidsPosetPattern`, `quasiAvoidFinset`, `quasiAvoidCount`, `quasiAvoidCount_zero`,
  `avoidCount_add_quasiAvoidCount`, `quasiAvoidCount_succ`, `quasiAvoidEgf`, `quasiAvoidEgf_eq`,
  `witness_quasiAvoids_416532`, `witness_not_quasiAvoids_1234`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section ChainPOP

/-- The chain partially ordered pattern of size `σ.size` obtained by labeling a linear poset from
top to bottom by `σ : PatternPerm`, so `a <_P b` in `chainOfPerm σ` iff
`σ.perm.symm b < σ.perm.symm a`. -/
def chainOfPerm (σ : PatternPerm) : PosetPattern :=
  ofStrictRel σ.size_pos (fun a b ↦ σ.perm.symm b < σ.perm.symm a)
    (fun _ ↦ _root_.lt_irrefl _) (fun _ _ _ h1 h2 ↦ _root_.lt_trans h2 h1)

/-- Explicit construction of `chainOfPerm σ` via `PosetPattern.ofStrictRel`. -/
theorem chainOfPerm_def (σ : PatternPerm) :
    chainOfPerm σ =
      ofStrictRel σ.size_pos (fun a b ↦ σ.perm.symm b < σ.perm.symm a)
        (fun _ ↦ _root_.lt_irrefl _) (fun _ _ _ h1 h2 ↦ _root_.lt_trans h2 h1) := by
  rfl

/-- The size of `chainOfPerm σ` equals `σ.size`. -/
@[simp, grind =] theorem size_chainOfPerm (σ : PatternPerm) :
    (chainOfPerm σ).size = σ.size :=
  size_ofStrictRel σ.size_pos _ _ _

/-- Strict order comparison in `chainOfPerm σ`: `a <_P b` holds iff `b` appears above `a` in the
top-to-bottom labeling `σ`. -/
@[simp, grind =] theorem lt_chainOfPerm_iff (σ : PatternPerm)
    (a b : Fin (chainOfPerm σ).size) :
    (chainOfPerm σ).lt a b ↔
      σ.perm.symm (b.cast (size_chainOfPerm σ)) < σ.perm.symm (a.cast (size_chainOfPerm σ)) :=
  lt_ofStrictRel_iff σ.size_pos _ _ _ a b

/-- `chainOfPerm σ` coincides with the linear POP `PosetPattern.ofPatternPerm σ.reverse.inv`. -/
theorem chainOfPerm_eq_ofPatternPerm (σ : PatternPerm) :
    chainOfPerm σ = ofPatternPerm σ.reverse.inv := by
  refine eq_of_size_eq_lt (by simp) fun a b ↦ ?_
  rw [lt_chainOfPerm_iff, lt_ofPatternPerm_iff]
  have hcast : ∀ (x : Fin (chainOfPerm σ).size),
      (σ.reverse.inv.perm ((x.cast (by simp)).cast (size_ofPatternPerm σ.reverse.inv))).val =
        (σ.perm.symm (x.cast (size_chainOfPerm σ))).rev.val := fun _ ↦ rfl
  simp only [Fin.lt_def, hcast]
  exact Fin.rev_lt_rev.symm

private lemma revPerm_mul_revPerm (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
  ext i; simp

/-- The number of `n`-permutations avoiding `chainOfPerm σ` equals the number of `n`-permutations
avoiding the classical permutation pattern `σ`. -/
theorem avoidCount_chainOfPerm (σ : PatternPerm) (n : ℕ) :
    (chainOfPerm σ).avoidCount n =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern σ).card := by
  rw [chainOfPerm_eq_ofPatternPerm, avoidCount_ofPatternPerm]
  refine Finset.card_bij (fun ω _ ↦ ω⁻¹ * Fin.revPerm) ?_ ?_ ?_
  · intro ω hω
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Equiv.Perm.avoidsPattern_mul_revPerm_iff, Equiv.Perm.avoidsPattern_inv_iff]
    exact (Finset.mem_filter.mp hω).2
  · intro ω₁ _ ω₂ _ h
    exact inv_injective (mul_right_cancel h)
  · intro π hπ
    refine ⟨(π * Fin.revPerm)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [Equiv.Perm.avoidsPattern_inv_iff, PatternPerm.inv_inv,
        Equiv.Perm.avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_reverse]
      exact (Finset.mem_filter.mp hπ).2
    · simp only [inv_inv, mul_assoc, revPerm_mul_revPerm, mul_one]

private lemma perm_eq_perm12_or_perm21 {σ : PatternPerm} (hsz : σ.size = 2) :
    σ = PatternPerm.perm12 ∨ σ = PatternPerm.perm21 := by
  cases σ with
  | mk m hm p =>
    dsimp at hsz; subst hsz
    have hp01 : (p ⟨0, by decide⟩).val ≠ (p ⟨1, by decide⟩).val :=
      Fin.val_ne_of_ne (p.injective.ne (by decide))
    have h0 := (p ⟨0, by decide⟩).isLt
    have h1 := (p ⟨1, by decide⟩).isLt
    rcases (show (p ⟨0, by decide⟩).val = 0 ∨ (p ⟨0, by decide⟩).val = 1 by omega) with hp0 | hp0
    · refine Or.inl (PatternPerm.eq_of_size_eq rfl fun i ↦ ?_)
      fin_cases i
      · exact hp0
      · change (p ⟨1, by decide⟩).val = 1; omega
    · refine Or.inr (PatternPerm.eq_of_size_eq rfl fun i ↦ ?_)
      fin_cases i
      · exact hp0
      · change (p ⟨1, by decide⟩).val = 0; omega

private lemma chainOfPerm_perm21_eq_complement :
    chainOfPerm PatternPerm.perm21 = (chainOfPerm PatternPerm.perm12).complement := by
  refine eq_of_size_eq_lt (by simp) fun a b ↦ ?_
  rw [lt_chainOfPerm_iff, lt_complement_iff, lt_chainOfPerm_iff]
  fin_cases a <;> fin_cases b <;> decide

/-- Strict order characterization of `chainOfPerm PatternPerm.perm12` (`2 <_P 1`). -/
theorem lt_chainOfPerm_perm12_iff (a b : Fin (chainOfPerm PatternPerm.perm12).size) :
    (chainOfPerm PatternPerm.perm12).lt a b ↔ a.val = 1 ∧ b.val = 0 := by
  rw [lt_chainOfPerm_iff]
  fin_cases a <;> fin_cases b <;> decide

/-- Strict order characterization of `chainOfPerm PatternPerm.perm21` (`1 <_P 2`). -/
theorem lt_chainOfPerm_perm21_iff (a b : Fin (chainOfPerm PatternPerm.perm21).size) :
    (chainOfPerm PatternPerm.perm21).lt a b ↔ a.val = 0 ∧ b.val = 1 := by
  rw [lt_chainOfPerm_iff]
  fin_cases a <;> fin_cases b <;> decide

private lemma avoidCount_chainOfPerm_perm12 (n : ℕ) :
    (chainOfPerm PatternPerm.perm12).avoidCount n = 1 := by
  let p := chainOfPerm PatternPerm.perm12
  have hp2 : p.size = 2 := by simp [p]
  have huniq : ∀ ω : Equiv.Perm (Fin n), ω.AvoidsPosetPattern p ↔ ω = 1 := fun ω ↦ by
    rw [Equiv.Perm.avoidsPosetPattern_iff, Equiv.Perm.containsPosetPattern_iff]
    constructor
    · intro h
      have hmono : ∀ j k : Fin n, j < k → ω j < ω k := fun j k hjk ↦ by
        by_contra hle
        have hlt : ω k < ω j := lt_of_le_of_ne (not_lt.mp hle) (ω.injective.ne hjk.ne')
        let emb : Fin p.size ↪o Fin n :=
          OrderEmbedding.ofStrictMono (fun a ↦ if a.val = 0 then j else k) fun a b hab ↦ by
            have ha := a.isLt; have hb := b.isLt; have hval : a.val < b.val := hab
            simp [show a.val = 0 by omega, show b.val ≠ 0 by omega, hjk]
        refine h ⟨emb, (isEmbedding_def p ω emb).mpr fun a b hab ↦ ?_⟩
        rw [lt_chainOfPerm_iff] at hab
        have ha : a.val < 2 := hp2 ▸ a.isLt
        have hb : b.val < 2 := hp2 ▸ b.isLt
        have hlt_val : b.val < a.val := hab
        change ω (if a.val = 0 then j else k) < ω (if b.val = 0 then j else k)
        simpa [show a.val = 1 by omega, show b.val = 0 by omega] using hlt
      exact IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun j k ↦ by
        simp only [Equiv.Perm.one_apply]
        refine ⟨fun hjk ↦ ?_, hmono j k⟩
        rcases lt_trichotomy j k with h1 | rfl | h1
        · exact h1
        · exact absurd hjk (_root_.lt_irrefl _)
        · exact absurd (_root_.lt_trans (hmono k j h1) hjk) (_root_.lt_irrefl _)
    · rintro rfl ⟨e, he⟩
      rw [isEmbedding_def] at he
      have hlt := he ⟨1, by simp [p]⟩ ⟨0, by simp [p]⟩ (by rw [lt_chainOfPerm_iff]; decide)
      have he01 : e ⟨0, by simp [p]⟩ < e ⟨1, by simp [p]⟩ := e.strictMono (by decide)
      simp only [Equiv.Perm.one_apply] at hlt
      exact _root_.lt_asymm hlt he01
  rw [avoidCount_eq_card_filter_of_iff p n huniq,
    show (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω = (1 : Equiv.Perm (Fin n))) = {1} from
      by ext; simp, Finset.card_singleton]

/-- A `2`-element chain POP `chainOfPerm σ` (`σ.size = 2`) is avoided by a unique permutation of
each length `n : ℕ`. -/
@[simp, grind =] theorem avoidCount_chainOfPerm_two {σ : PatternPerm} (hsz : σ.size = 2)
    (n : ℕ) :
    (chainOfPerm σ).avoidCount n = 1 := by
  rcases perm_eq_perm12_or_perm21 hsz with rfl | rfl
  · exact avoidCount_chainOfPerm_perm12 n
  · rw [chainOfPerm_perm21_eq_complement, avoidCount_complement, avoidCount_chainOfPerm_perm12]

/-- For any length-`2` permutation `σ`, the avoidance exponential generating function of
`chainOfPerm σ` equals `PowerSeries.exp ℚ`. -/
@[simp, grind =] theorem avoidEgf_chainOfPerm_two {σ : PatternPerm} (hsz : σ.size = 2) :
    (chainOfPerm σ).avoidEgf = PowerSeries.exp ℚ := by
  ext n
  rw [coeff_avoidEgf, avoidCount_chainOfPerm_two hsz, PowerSeries.coeff_exp,
    Algebra.algebraMap_self]
  simp

/-- A chain POP `chainOfPerm σ` is bipartite if and only if `σ.size ≤ 2`. -/
theorem isBipartite_chainOfPerm_iff (σ : PatternPerm) :
    (chainOfPerm σ).IsBipartite ↔ σ.size ≤ 2 := by
  rw [isBipartite_iff_not_exists_chain_three]
  constructor
  · intro hno
    by_contra hgt
    have h3 : 3 ≤ σ.size := by omega
    let a : Fin (chainOfPerm σ).size := (σ.perm ⟨2, by omega⟩).cast (size_chainOfPerm σ).symm
    let b : Fin (chainOfPerm σ).size := (σ.perm ⟨1, by omega⟩).cast (size_chainOfPerm σ).symm
    let c : Fin (chainOfPerm σ).size := (σ.perm ⟨0, by omega⟩).cast (size_chainOfPerm σ).symm
    refine hno ⟨a, b, c, ?_, ?_⟩
    · rw [lt_chainOfPerm_iff]
      simp [a, b]
    · rw [lt_chainOfPerm_iff]
      simp [b, c]
  · rintro hle ⟨a, b, c, hab, hbc⟩
    have hsz : (chainOfPerm σ).size ≤ 2 := by simpa using hle
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
    have hne_ab : a.val ≠ b.val := Fin.val_ne_of_ne ((chainOfPerm σ).ne_of_lt hab)
    have hne_bc : b.val ≠ c.val := Fin.val_ne_of_ne ((chainOfPerm σ).ne_of_lt hbc)
    have hne_ac : a.val ≠ c.val :=
      Fin.val_ne_of_ne ((chainOfPerm σ).ne_of_lt ((chainOfPerm σ).lt_trans hab hbc))
    omega

end ChainPOP

section DisjointUnion

/-- The disjoint union of two POPs `p` and `q`, placing `p` on labels `{0, ..., p.size - 1}` and
`q` shifted by `p.size` on `{p.size, ..., p.size + q.size - 1}`, with no comparabilities between
the two components. -/
def disjointUnion (p q : PosetPattern) : PosetPattern :=
  ofStrictRel (Nat.add_pos_left p.size_pos q.size)
    (fun a b ↦
      (∃ (ha : a.val < p.size) (hb : b.val < p.size), p.lt ⟨a.val, ha⟩ ⟨b.val, hb⟩) ∨
        (∃ (ha : p.size ≤ a.val) (hb : p.size ≤ b.val),
          q.lt ⟨a.val - p.size, by omega⟩ ⟨b.val - p.size, by omega⟩))
    (fun _ h ↦ by
      rcases h with ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩
      · exact p.lt_irrefl _ hlt
      · exact q.lt_irrefl _ hlt)
    (fun _ _ _ h1 h2 ↦ by
      rcases h1 with ⟨ha, hb, hlt1⟩ | ⟨ha, hb, hlt1⟩ <;>
        rcases h2 with ⟨hb', hc, hlt2⟩ | ⟨hb', hc, hlt2⟩
      · exact Or.inl ⟨ha, hc, p.lt_trans hlt1 hlt2⟩
      · exact absurd hb (not_lt_of_ge hb')
      · exact absurd hb' (not_lt_of_ge hb)
      · exact Or.inr ⟨ha, hc, q.lt_trans hlt1 hlt2⟩)

/-- Explicit construction of `disjointUnion p q` via `PosetPattern.ofStrictRel`. -/
theorem disjointUnion_def (p q : PosetPattern) :
    disjointUnion p q =
      ofStrictRel (Nat.add_pos_left p.size_pos q.size)
        (fun a b ↦
          (∃ (ha : a.val < p.size) (hb : b.val < p.size), p.lt ⟨a.val, ha⟩ ⟨b.val, hb⟩) ∨
            (∃ (ha : p.size ≤ a.val) (hb : p.size ≤ b.val),
              q.lt ⟨a.val - p.size, by omega⟩ ⟨b.val - p.size, by omega⟩))
        (fun _ h ↦ by
          rcases h with ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩
          · exact p.lt_irrefl _ hlt
          · exact q.lt_irrefl _ hlt)
        (fun _ _ _ h1 h2 ↦ by
          rcases h1 with ⟨ha, hb, hlt1⟩ | ⟨ha, hb, hlt1⟩ <;>
            rcases h2 with ⟨hb', hc, hlt2⟩ | ⟨hb', hc, hlt2⟩
          · exact Or.inl ⟨ha, hc, p.lt_trans hlt1 hlt2⟩
          · exact absurd hb (not_lt_of_ge hb')
          · exact absurd hb' (not_lt_of_ge hb)
          · exact Or.inr ⟨ha, hc, q.lt_trans hlt1 hlt2⟩) := by
  rfl

/-- The size of `disjointUnion p q` equals `p.size + q.size`. -/
@[simp, grind =] theorem size_disjointUnion (p q : PosetPattern) :
    (disjointUnion p q).size = p.size + q.size :=
  size_ofStrictRel (Nat.add_pos_left p.size_pos q.size) _ _ _

/-- Strict order characterization for `disjointUnion p q`. -/
@[simp, grind =] theorem lt_disjointUnion_iff (p q : PosetPattern)
    (a b : Fin (disjointUnion p q).size) :
    (disjointUnion p q).lt a b ↔
      (∃ (ha : a.val < p.size) (hb : b.val < p.size), p.lt ⟨a.val, ha⟩ ⟨b.val, hb⟩) ∨
        (∃ (ha : p.size ≤ a.val) (hb : p.size ≤ b.val),
          q.lt ⟨a.val - p.size, by
              have : a.val < p.size + q.size :=
                Nat.lt_of_lt_of_eq a.isLt (size_disjointUnion p q)
              omega⟩
            ⟨b.val - p.size, by
              have : b.val < p.size + q.size :=
                Nat.lt_of_lt_of_eq b.isLt (size_disjointUnion p q)
              omega⟩) :=
  lt_ofStrictRel_iff (Nat.add_pos_left p.size_pos q.size) _ _ _ a b

/-- Restriction of `(disjointUnion p q).lt` to the left summand `p`. -/
@[grind =] theorem lt_disjointUnion_castAdd_castAdd (p q : PosetPattern) (a b : Fin p.size) :
    (disjointUnion p q).lt ((Fin.castAdd q.size a).cast (size_disjointUnion p q).symm)
        ((Fin.castAdd q.size b).cast (size_disjointUnion p q).symm) ↔
      p.lt a b := by
  rw [lt_disjointUnion_iff]
  constructor
  · rintro (⟨_, _, hlt⟩ | ⟨ha, _⟩)
    · exact hlt
    · exact absurd a.isLt (not_lt_of_ge ha)
  · intro h
    exact Or.inl ⟨a.isLt, b.isLt, h⟩

/-- Restriction of `(disjointUnion p q).lt` to the shifted right summand `q`. -/
@[grind =] theorem lt_disjointUnion_natAdd_natAdd (p q : PosetPattern) (a b : Fin q.size) :
    (disjointUnion p q).lt ((Fin.natAdd p.size a).cast (size_disjointUnion p q).symm)
        ((Fin.natAdd p.size b).cast (size_disjointUnion p q).symm) ↔
      q.lt a b := by
  rw [lt_disjointUnion_iff]
  constructor
  · rintro (⟨ha, _⟩ | ⟨_, _, hlt⟩)
    · exact absurd ha (by simp)
    · simpa [Nat.add_sub_cancel_left] using hlt
  · intro h
    refine Or.inr ⟨by simp, by simp, ?_⟩
    simpa [Nat.add_sub_cancel_left] using h

/-- Elements of `p` are incomparable with shifted elements of `q` in `disjointUnion p q`. -/
theorem not_lt_disjointUnion_castAdd_natAdd (p q : PosetPattern) (a : Fin p.size)
    (b : Fin q.size) :
    ¬ (disjointUnion p q).lt ((Fin.castAdd q.size a).cast (size_disjointUnion p q).symm)
        ((Fin.natAdd p.size b).cast (size_disjointUnion p q).symm) := by
  rw [lt_disjointUnion_iff]
  rintro (⟨_, hb, _⟩ | ⟨ha, _⟩)
  · exact absurd hb (by simp)
  · exact absurd a.isLt (not_lt_of_ge ha)

/-- Shifted elements of `q` are incomparable with elements of `p` in `disjointUnion p q`. -/
theorem not_lt_disjointUnion_natAdd_castAdd (p q : PosetPattern) (a : Fin q.size)
    (b : Fin p.size) :
    ¬ (disjointUnion p q).lt ((Fin.natAdd p.size a).cast (size_disjointUnion p q).symm)
        ((Fin.castAdd q.size b).cast (size_disjointUnion p q).symm) := by
  rw [lt_disjointUnion_iff]
  rintro (⟨ha, _⟩ | ⟨_, hb, _⟩)
  · exact absurd ha (by simp)
  · exact absurd b.isLt (not_lt_of_ge hb)

private def disjointUnion3Lt (p q r : PosetPattern) (a b : ℕ) : Prop :=
  (∃ (ha : a < p.size) (hb : b < p.size), p.lt ⟨a, ha⟩ ⟨b, hb⟩) ∨
    (∃ (_ : p.size ≤ a ∧ a < p.size + q.size) (_ : p.size ≤ b ∧ b < p.size + q.size),
      q.lt ⟨a - p.size, by omega⟩ ⟨b - p.size, by omega⟩) ∨
    (∃ (_ : p.size + q.size ≤ a ∧ a < p.size + q.size + r.size)
       (_ : p.size + q.size ≤ b ∧ b < p.size + q.size + r.size),
      r.lt ⟨a - (p.size + q.size), by omega⟩ ⟨b - (p.size + q.size), by omega⟩)

private lemma lt_disjointUnion_left_assoc_iff (p q r : PosetPattern)
    (a b : Fin (disjointUnion (disjointUnion p q) r).size) :
    (disjointUnion (disjointUnion p q) r).lt a b ↔ disjointUnion3Lt p q r a.val b.val := by
  have hszpq : (disjointUnion p q).size = p.size + q.size := size_disjointUnion p q
  have hszL : (disjointUnion (disjointUnion p q) r).size = p.size + q.size + r.size := by
    simp [size_disjointUnion]
  have haL : a.val < p.size + q.size + r.size := Nat.lt_of_lt_of_eq a.isLt hszL
  have hbL : b.val < p.size + q.size + r.size := Nat.lt_of_lt_of_eq b.isLt hszL
  rw [lt_disjointUnion_iff]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · rw [lt_disjointUnion_iff] at h
      rcases h with ⟨ha, hb, hp⟩ | ⟨ha, hb, hq⟩
      · exact Or.inl ⟨ha, hb, hp⟩
      · right; left
        exact ⟨⟨ha, by omega⟩, ⟨hb, by omega⟩, hq⟩
    · right; right
      have ha_eq : (⟨a.val - (disjointUnion p q).size, by omega⟩ : Fin r.size) =
          ⟨a.val - (p.size + q.size), by omega⟩ := Fin.ext (by simp [hszpq])
      have hb_eq : (⟨b.val - (disjointUnion p q).size, by omega⟩ : Fin r.size) =
          ⟨b.val - (p.size + q.size), by omega⟩ := Fin.ext (by simp [hszpq])
      exact ⟨⟨by omega, haL⟩, ⟨by omega, hbL⟩, by simpa only [ha_eq, hb_eq] using h⟩
  · rintro (⟨ha, hb, hp⟩ | ⟨⟨ha1, _⟩, ⟨hb1, _⟩, hq⟩ | ⟨⟨_, _⟩, ⟨_, _⟩, hr⟩)
    · exact Or.inl ⟨by omega, by omega, (lt_disjointUnion_iff p q _ _).mpr (Or.inl ⟨ha, hb, hp⟩)⟩
    · exact Or.inl ⟨by omega, by omega,
        (lt_disjointUnion_iff p q _ _).mpr (Or.inr ⟨ha1, hb1, hq⟩)⟩
    · refine Or.inr ⟨by omega, by omega, ?_⟩
      have ha_eq : (⟨a.val - (disjointUnion p q).size, by omega⟩ : Fin r.size) =
          ⟨a.val - (p.size + q.size), by omega⟩ := Fin.ext (by simp [hszpq])
      have hb_eq : (⟨b.val - (disjointUnion p q).size, by omega⟩ : Fin r.size) =
          ⟨b.val - (p.size + q.size), by omega⟩ := Fin.ext (by simp [hszpq])
      simpa only [ha_eq, hb_eq] using hr

private lemma lt_disjointUnion_right_assoc_iff (p q r : PosetPattern)
    (a b : Fin (disjointUnion p (disjointUnion q r)).size) :
    (disjointUnion p (disjointUnion q r)).lt a b ↔ disjointUnion3Lt p q r a.val b.val := by
  have hszR : (disjointUnion p (disjointUnion q r)).size = p.size + q.size + r.size := by
    simp [size_disjointUnion, Nat.add_assoc]
  have haR : a.val < p.size + q.size + r.size := Nat.lt_of_lt_of_eq a.isLt hszR
  have hbR : b.val < p.size + q.size + r.size := Nat.lt_of_lt_of_eq b.isLt hszR
  rw [lt_disjointUnion_iff]
  constructor
  · rintro (⟨ha, hb, hp⟩ | ⟨ha, hb, h⟩)
    · exact Or.inl ⟨ha, hb, hp⟩
    · rw [lt_disjointUnion_iff] at h
      rcases h with ⟨haq, hbq, hq⟩ | ⟨har, hbr, hr⟩
      · right; left
        exact ⟨⟨ha, by dsimp only at haq; omega⟩, ⟨hb, by dsimp only at hbq; omega⟩, hq⟩
      · right; right
        dsimp only at har hbr
        have ha_eq : (⟨a.val - p.size - q.size, by omega⟩ : Fin r.size) =
            ⟨a.val - (p.size + q.size), by omega⟩ := Fin.ext (by dsimp only; omega)
        have hb_eq : (⟨b.val - p.size - q.size, by omega⟩ : Fin r.size) =
            ⟨b.val - (p.size + q.size), by omega⟩ := Fin.ext (by dsimp only; omega)
        exact ⟨⟨by omega, haR⟩, ⟨by omega, hbR⟩, by simpa only [ha_eq, hb_eq] using hr⟩
  · rintro (⟨ha, hb, hp⟩ | ⟨⟨ha1, _⟩, ⟨hb1, _⟩, hq⟩ | ⟨⟨_, _⟩, ⟨_, _⟩, hr⟩)
    · exact Or.inl ⟨ha, hb, hp⟩
    · refine Or.inr ⟨ha1, hb1, (lt_disjointUnion_iff q r _ _).mpr
        (Or.inl ⟨by dsimp only; omega, by dsimp only; omega, hq⟩)⟩
    · refine Or.inr ⟨by omega, by omega, (lt_disjointUnion_iff q r _ _).mpr (Or.inr
        ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩)⟩
      have ha_eq : (⟨a.val - p.size - q.size, by omega⟩ : Fin r.size) =
          ⟨a.val - (p.size + q.size), by omega⟩ := Fin.ext (Nat.sub_sub _ _ _)
      have hb_eq : (⟨b.val - p.size - q.size, by omega⟩ : Fin r.size) =
          ⟨b.val - (p.size + q.size), by omega⟩ := Fin.ext (Nat.sub_sub _ _ _)
      simpa only [ha_eq, hb_eq] using hr

/-- Disjoint union of POPs is associative. -/
theorem disjointUnion_assoc (p q r : PosetPattern) :
    disjointUnion (disjointUnion p q) r = disjointUnion p (disjointUnion q r) := by
  refine eq_of_size_eq_lt (by simp [Nat.add_assoc]) fun a b ↦ ?_
  rw [lt_disjointUnion_left_assoc_iff, lt_disjointUnion_right_assoc_iff]
  rfl

/-- A disjoint union `disjointUnion p q` is bipartite iff both `p` and `q` are bipartite. -/
theorem isBipartite_disjointUnion_iff (p q : PosetPattern) :
    (disjointUnion p q).IsBipartite ↔ p.IsBipartite ∧ q.IsBipartite := by
  simp only [isBipartite_iff_not_exists_chain_three]
  constructor
  · intro hno
    refine ⟨fun ⟨a, b, c, hab, hbc⟩ ↦ hno ⟨_, _, _,
        (lt_disjointUnion_castAdd_castAdd p q a b).mpr hab,
        (lt_disjointUnion_castAdd_castAdd p q b c).mpr hbc⟩,
      fun ⟨a, b, c, hab, hbc⟩ ↦ hno ⟨_, _, _,
        (lt_disjointUnion_natAdd_natAdd p q a b).mpr hab,
        (lt_disjointUnion_natAdd_natAdd p q b c).mpr hbc⟩⟩
  · rintro ⟨hp, hq⟩ ⟨a, b, c, hab, hbc⟩
    have haL := Nat.lt_of_lt_of_eq a.isLt (size_disjointUnion p q)
    have hbL := Nat.lt_of_lt_of_eq b.isLt (size_disjointUnion p q)
    have hcL := Nat.lt_of_lt_of_eq c.isLt (size_disjointUnion p q)
    rw [lt_disjointUnion_iff] at hab hbc
    rcases hab with ⟨ha, hb, hab⟩ | ⟨_, hb, hab⟩ <;>
      rcases hbc with ⟨hb', hc, hbc⟩ | ⟨hb', _, hbc⟩
    · exact hp ⟨⟨a.val, ha⟩, ⟨b.val, hb⟩, ⟨c.val, hc⟩, hab, hbc⟩
    · exact absurd hb (not_lt_of_ge hb')
    · exact absurd hb' (not_lt_of_ge hb)
    · exact hq ⟨⟨a.val - p.size, by omega⟩, ⟨b.val - p.size, by omega⟩,
        ⟨c.val - p.size, by omega⟩, hab, hbc⟩

/-- Disjoint-chains POP (DC POP) `[σ₁, ..., σ_m]` defined from a nonempty list of permutations `l`
as the label-shifted disjoint union of `chainOfPerm σ` across `σ ∈ l`. -/
def dcPattern : (l : List PatternPerm) → l ≠ [] → PosetPattern
  | [σ], _ => chainOfPerm σ
  | σ :: τ :: rest, _ =>
    disjointUnion (chainOfPerm σ) (dcPattern (τ :: rest) (List.cons_ne_nil _ _))

/-- A single-chain DC POP `[σ]` equals `chainOfPerm σ`. -/
@[simp, grind =] theorem dcPattern_singleton (σ : PatternPerm) (hl : [σ] ≠ []) :
    dcPattern [σ] hl = chainOfPerm σ := by
  rfl

/-- Cons unfolding of a multi-chain DC POP `σ :: τ :: rest` into `disjointUnion`. -/
@[simp, grind =] theorem dcPattern_cons_cons (σ τ : PatternPerm) (rest : List PatternPerm)
    (hl : σ :: τ :: rest ≠ []) :
    dcPattern (σ :: τ :: rest) hl =
      disjointUnion (chainOfPerm σ) (dcPattern (τ :: rest) (List.cons_ne_nil _ _)) := by
  rfl

/-- The size of `dcPattern l hl` equals the sum of sizes of the chain permutations in `l`. -/
@[simp, grind =] theorem size_dcPattern (l : List PatternPerm) (hl : l ≠ []) :
    (dcPattern l hl).size = (l.map PatternPerm.size).sum := by
  match l with
  | [] => exact absurd rfl hl
  | [σ] => simp
  | σ :: τ :: rest =>
    have ih := size_dcPattern (τ :: rest) (List.cons_ne_nil _ _)
    simp only [dcPattern_cons_cons, size_disjointUnion, size_chainOfPerm, List.map_cons,
      List.sum_cons, ih]

/-- A DC POP `dcPattern l hl` is bipartite if and only if every chain permutation `σ ∈ l` has
`σ.size ≤ 2`. -/
theorem isBipartite_dcPattern_iff (l : List PatternPerm) (hl : l ≠ []) :
    (dcPattern l hl).IsBipartite ↔ ∀ σ ∈ l, σ.size ≤ 2 := by
  match l with
  | [] => exact absurd rfl hl
  | [σ] => simp [isBipartite_chainOfPerm_iff]
  | σ :: τ :: rest =>
    have ih := isBipartite_dcPattern_iff (τ :: rest) (List.cons_ne_nil _ _)
    rw [dcPattern_cons_cons, isBipartite_disjointUnion_iff, isBipartite_chainOfPerm_iff, ih]
    exact (List.forall_mem_cons (p := fun x : PatternPerm ↦ x.size ≤ 2)).symm

private lemma forall_size_eq_two_iff_le_and_sum_eq (l : List PatternPerm) :
    ((∀ σ ∈ l, σ.size ≤ 2) ∧ (l.map PatternPerm.size).sum = 2 * l.length) ↔
      ∀ σ ∈ l, σ.size = 2 := by
  induction l with
  | nil => simp
  | cons σ rest ih =>
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons, List.length_cons]
    constructor
    · rintro ⟨⟨hσ, hrest⟩, hsum⟩
      have hle_sum : (rest.map PatternPerm.size).sum ≤ 2 * rest.length := by
        clear hsum hσ σ ih
        induction rest with
        | nil => simp
        | cons τ ts ihts =>
          rcases List.forall_mem_cons.mp hrest with ⟨hτ, hts⟩
          have := ihts hts
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
      exact ⟨by omega, ih.mp ⟨hrest, by omega⟩⟩
    · rintro ⟨hσ2, hrest2⟩
      rcases ih.mpr hrest2 with ⟨hrest_le, hsum_rest⟩
      exact ⟨⟨by omega, hrest_le⟩, by omega⟩

/-- A DC POP `dcPattern l hl` is bipartite of total size `2 * l.length` if and only if every chain
permutation `σ ∈ l` has `σ.size = 2`. -/
theorem isBipartite_and_size_dcPattern_eq_two_mul_iff (l : List PatternPerm) (hl : l ≠ []) :
    (dcPattern l hl).IsBipartite ∧ (dcPattern l hl).size = 2 * l.length ↔
      ∀ σ ∈ l, σ.size = 2 := by
  rw [isBipartite_dcPattern_iff, size_dcPattern]
  exact forall_size_eq_two_iff_le_and_sum_eq l

/-- A DC POP `[σ₁, ..., σ_m]` whose chains all have length `2` is bipartite. -/
theorem isBipartite_dcPattern_of_size_two (l : List PatternPerm) (hl : l ≠ [])
    (hsz : ∀ σ ∈ l, σ.size = 2) :
    (dcPattern l hl).IsBipartite :=
  (isBipartite_dcPattern_iff l hl).mpr fun σ hσ ↦ (hsz σ hσ).le

end DisjointUnion

section QuasiAvoidance

/-- The finset of occurrences (`PosetPattern.IsEmbedding` order-embeddings) of POP `p` in `ω`. -/
noncomputable def occurrenceFinset (p : PosetPattern) {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    Finset (Fin p.size ↪o Fin n) := by
  classical
  exact Finset.univ.filter (p.IsEmbedding ω)

/-- Membership in `occurrenceFinset p ω` is equivalent to `p.IsEmbedding ω e`. -/
@[simp, grind =] theorem mem_occurrenceFinset {p : PosetPattern} {n : ℕ}
    {ω : Equiv.Perm (Fin n)} {e : Fin p.size ↪o Fin n} :
    e ∈ occurrenceFinset p ω ↔ p.IsEmbedding ω e := by
  classical
  simp [occurrenceFinset]

/-- The exact number of occurrences of POP `p` in `ω`. -/
noncomputable def occurrenceCount (p : PosetPattern) {n : ℕ} (ω : Equiv.Perm (Fin n)) : ℕ :=
  (occurrenceFinset p ω).card

/-- Definition of `occurrenceCount p ω` as the cardinality of `occurrenceFinset p ω`. -/
theorem occurrenceCount_def (p : PosetPattern) {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    occurrenceCount p ω = (occurrenceFinset p ω).card := by
  rfl

/-- `ω` has zero occurrences of `p` if and only if `ω` avoids `p`. -/
@[simp, grind =] theorem occurrenceCount_eq_zero_iff (p : PosetPattern) {n : ℕ}
    (ω : Equiv.Perm (Fin n)) :
    occurrenceCount p ω = 0 ↔ ω.AvoidsPosetPattern p := by
  rw [occurrenceCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    Equiv.Perm.avoidsPosetPattern_iff_forall]
  exact forall_congr' fun _ ↦ by rw [mem_occurrenceFinset]

/-- `ω` has at least one occurrence of `p` if and only if `ω` contains `p`. -/
theorem occurrenceCount_pos_iff (p : PosetPattern) {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    0 < occurrenceCount p ω ↔ ω.ContainsPosetPattern p := by
  rw [Nat.pos_iff_ne_zero, Ne, occurrenceCount_eq_zero_iff, Equiv.Perm.avoidsPosetPattern_iff,
    not_not]

/-- A permutation `ω : Equiv.Perm (Fin n)` *quasi-avoids* a POP `p` when `ω` contains `p`, while
its length-`(n - 1)` prefix `ω.blockStandardize 0 (n - 1) _` avoids `p`. -/
def QuasiAvoidsPosetPattern {n : ℕ} (ω : Equiv.Perm (Fin n)) (p : PosetPattern) : Prop :=
  ω.ContainsPosetPattern p ∧ (ω.blockStandardize 0 (n - 1) (by omega)).AvoidsPosetPattern p

/-- Unfolding equivalence for `QuasiAvoidsPosetPattern ω p`. -/
theorem quasiAvoidsPosetPattern_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) (p : PosetPattern) :
    QuasiAvoidsPosetPattern ω p ↔
      ω.ContainsPosetPattern p ∧
        (ω.blockStandardize 0 (n - 1) (by omega)).AvoidsPosetPattern p := by
  rfl

/-- No empty permutation quasi-avoids a POP `p`. -/
theorem quasiAvoidsPosetPattern_zero {ω : Equiv.Perm (Fin 0)} {p : PosetPattern} :
    ¬ QuasiAvoidsPosetPattern ω p := fun h ↦
  (ω.avoidsPosetPattern_iff p).mp (ω.avoidsPosetPattern_of_lt p.size_pos) h.1

/-- No permutation of length `n < p.size` quasi-avoids `p`. -/
theorem not_quasiAvoidsPosetPattern_of_lt {n : ℕ} (ω : Equiv.Perm (Fin n)) {p : PosetPattern}
    (hlt : n < p.size) : ¬ QuasiAvoidsPosetPattern ω p := fun h ↦
  (ω.avoidsPosetPattern_iff p).mp (ω.avoidsPosetPattern_of_lt hlt) h.1

/-- The finset of `n`-permutations quasi-avoiding `p`. -/
noncomputable def quasiAvoidFinset (p : PosetPattern) (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ QuasiAvoidsPosetPattern ω p

/-- Membership in `quasiAvoidFinset p n` is equivalent to `QuasiAvoidsPosetPattern ω p`. -/
@[simp, grind =] theorem mem_quasiAvoidFinset {p : PosetPattern} {n : ℕ}
    {ω : Equiv.Perm (Fin n)} :
    ω ∈ quasiAvoidFinset p n ↔ QuasiAvoidsPosetPattern ω p := by
  classical
  simp [quasiAvoidFinset]

/-- The number `a^★(n)` of `n`-permutations quasi-avoiding `p`. -/
noncomputable def quasiAvoidCount (p : PosetPattern) (n : ℕ) : ℕ :=
  (quasiAvoidFinset p n).card

/-- Definition of `quasiAvoidCount p n` as `(quasiAvoidFinset p n).card`. -/
theorem quasiAvoidCount_def (p : PosetPattern) (n : ℕ) :
    quasiAvoidCount p n = (quasiAvoidFinset p n).card := by
  rfl

/-- Zero `0`-permutations quasi-avoid any POP `p`. -/
@[simp, grind =] theorem quasiAvoidCount_zero (p : PosetPattern) :
    quasiAvoidCount p 0 = 0 := by
  rw [quasiAvoidCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ω hω
  exact quasiAvoidsPosetPattern_zero (mem_quasiAvoidFinset.mp hω)

/-- Zero `n`-permutations quasi-avoid `p` whenever `n < p.size`. -/
theorem quasiAvoidCount_of_lt {p : PosetPattern} {n : ℕ} (hlt : n < p.size) :
    quasiAvoidCount p n = 0 := by
  rw [quasiAvoidCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ω hω
  exact not_quasiAvoidsPosetPattern_of_lt ω hlt (mem_quasiAvoidFinset.mp hω)

/-- Partitioning right-extensions of `p`-avoiding `n`-permutations into avoiding and
quasi-avoiding `(n + 1)`-permutations yields `a(n + 1) + a^★(n + 1) = (n + 1) * a(n)`. -/
theorem avoidCount_add_quasiAvoidCount (p : PosetPattern) (n : ℕ) :
    p.avoidCount (n + 1) + quasiAvoidCount p (n + 1) = (n + 1) * p.avoidCount n := by
  classical
  let S : Finset (Equiv.Perm (Fin (n + 1))) :=
    Finset.univ.filter fun ω : Equiv.Perm (Fin (n + 1)) ↦
      (ω.blockStandardize 0 n (by omega)).AvoidsPosetPattern p
  have hpart : S = p.avoidFinset (n + 1) ∪ quasiAvoidFinset p (n + 1) := by
    ext ω
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_avoidFinset,
      mem_quasiAvoidFinset, quasiAvoidsPosetPattern_iff]
    constructor
    · intro h
      by_cases ha : ω.AvoidsPosetPattern p
      · exact Or.inl ha
      · exact Or.inr ⟨not_not.mp ((Equiv.Perm.avoidsPosetPattern_iff _ _).not.mp ha), h⟩
    · rintro (ha | ⟨_, h⟩)
      · exact ha.blockStandardize (by omega)
      · exact h
  have hdisj : Disjoint (p.avoidFinset (n + 1)) (quasiAvoidFinset p (n + 1)) := by
    rw [Finset.disjoint_left]
    intro ω h1 h2
    exact (ω.avoidsPosetPattern_iff p).mp (mem_avoidFinset.mp h1) (mem_quasiAvoidFinset.mp h2).1
  have hS : S.card = (n + 1) * p.avoidCount n := by
    have hbij : S.card = (p.avoidFinset n ×ˢ (Finset.univ : Finset (Fin (n + 1)))).card := by
      refine Finset.card_bij
        (fun ω _ ↦ (ω.deletePos (Fin.last n), ω (Fin.last n))) ?_ ?_ ?_
      · intro ω hω
        rw [Finset.mem_product, mem_avoidFinset,
          Equiv.Perm.deletePos_last_eq_blockStandardize]
        exact ⟨(Finset.mem_filter.mp hω).2, Finset.mem_univ _⟩
      · intro ω₁ _ ω₂ _ heq
        exact (Equiv.Perm.deletePosEquiv n (Fin.last n)).injective
          (by simpa [Equiv.Perm.deletePosEquiv_apply] using heq)
      · rintro ⟨π, v⟩ hp
        rw [Finset.mem_product, mem_avoidFinset] at hp
        refine ⟨Equiv.Perm.insertPosVal (Fin.last n) v π, ?_, Prod.ext
          (Equiv.Perm.deletePos_insertPosVal _ _ _) (Equiv.Perm.insertPosVal_self _ _ _)⟩
        rw [Finset.mem_filter, ← Equiv.Perm.deletePos_last_eq_blockStandardize,
          Equiv.Perm.deletePos_insertPosVal]
        exact ⟨Finset.mem_univ _, hp.1⟩
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← avoidCount_def, mul_comm]
  rw [avoidCount_def, quasiAvoidCount_def, ← Finset.card_union_of_disjoint hdisj, ← hpart, hS]

/-- Upper bound `a(n + 1) ≤ (n + 1) * a(n)` on POP avoidance counts. -/
theorem avoidCount_succ_le (p : PosetPattern) (n : ℕ) :
    p.avoidCount (n + 1) ≤ (n + 1) * p.avoidCount n := by
  rw [← avoidCount_add_quasiAvoidCount p n]
  exact Nat.le_add_right _ _

/-- Quasi-avoidance counting recurrence `a^★(n + 1) = (n + 1) * a(n) - a(n + 1)`. -/
theorem quasiAvoidCount_succ (p : PosetPattern) (n : ℕ) :
    quasiAvoidCount p (n + 1) = (n + 1) * p.avoidCount n - p.avoidCount (n + 1) := by
  have h := avoidCount_add_quasiAvoidCount p n
  omega

/-- The exponential generating function `∑_{n ≥ 0} a^★(n) X^n / n!` in `PowerSeries ℚ` for
permutations quasi-avoiding `p`. -/
noncomputable def quasiAvoidEgf (p : PosetPattern) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (quasiAvoidCount p n : ℚ) / (n.factorial : ℚ)

/-- Definition of `quasiAvoidEgf p` as a formal power series over `ℚ`. -/
theorem quasiAvoidEgf_def (p : PosetPattern) :
    quasiAvoidEgf p = PowerSeries.mk fun n ↦ (quasiAvoidCount p n : ℚ) / (n.factorial : ℚ) := by
  rfl

/-- The `n`-th coefficient of `quasiAvoidEgf p` is `a^★(n) / n!`. -/
@[simp, grind =] theorem coeff_quasiAvoidEgf (p : PosetPattern) (n : ℕ) :
    PowerSeries.coeff n (quasiAvoidEgf p) = (quasiAvoidCount p n : ℚ) / (n.factorial : ℚ) :=
  PowerSeries.coeff_mk n _

/-- The constant term of `quasiAvoidEgf p` is `0`. -/
@[simp, grind =] theorem constantCoeff_quasiAvoidEgf (p : PosetPattern) :
    PowerSeries.constantCoeff (quasiAvoidEgf p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_quasiAvoidEgf, quasiAvoidCount_zero]
  simp

/-- Exponential generating function identity relating quasi-avoidance and avoidance for any POP
`p`: `A^★(X) = (X - 1) A(X) + 1`. -/
theorem quasiAvoidEgf_eq (p : PosetPattern) :
    quasiAvoidEgf p = (PowerSeries.X - 1) * p.avoidEgf + 1 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_quasiAvoidEgf, quasiAvoidCount_zero, Nat.cast_zero, zero_div]
    rw [map_add, sub_mul, one_mul, map_sub]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul PowerSeries.constantCoeff,
      PowerSeries.constantCoeff_X, zero_mul, constantCoeff_avoidEgf, map_one]
    ring
  | succ m =>
    rw [coeff_quasiAvoidEgf, map_add, sub_mul, one_mul, map_sub]
    simp only [PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      add_zero]
    have hxm : PowerSeries.coeff (m + 1) (PowerSeries.X * p.avoidEgf) =
        PowerSeries.coeff m p.avoidEgf := by
      simpa only [pow_one] using PowerSeries.coeff_X_pow_mul p.avoidEgf 1 m
    rw [hxm, coeff_avoidEgf, coeff_avoidEgf]
    have hadd : (p.avoidCount (m + 1) : ℚ) + (quasiAvoidCount p (m + 1) : ℚ) =
        ((m + 1 : ℕ) : ℚ) * (p.avoidCount m : ℚ) := by
      exact_mod_cast avoidCount_add_quasiAvoidCount p m
    have hq : (quasiAvoidCount p (m + 1) : ℚ) =
        ((m + 1 : ℕ) : ℚ) * (p.avoidCount m : ℚ) - (p.avoidCount (m + 1) : ℚ) := by
      linarith
    have hfac : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hs_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [hq, hfac]
    field_simp

end QuasiAvoidance

section Witnesses

private def embFourFin4 (i₀ i₁ i₂ i₃ : Fin 6)
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) : Fin 4 ↪o Fin 6 :=
  OrderEmbedding.ofStrictMono
    (fun a ↦ match a with | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂ | ⟨3, _⟩ => i₃)
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i
      · exact h01
      · exact h12
      · exact h23)

/-- Concrete witness for the quasi-avoidance example `π = 416532` and complete bipartite pattern
`p = ({1, 2} / {3, 4})` (`completeBipartite 4 _ {0, 1}`): `416532` quasi-avoids `p`, contains
exactly `3` occurrences of `p`, and its length-`5` prefix standardizes to `red(41653) = 31542`,
which avoids `p`. -/
theorem witness_quasiAvoids_416532 :
    let p := completeBipartite 4 (by decide) ({0, 1} : Finset (Fin 4))
    let ω : Equiv.Perm (Fin 6) :=
      (PatternPerm.ofList [4, 1, 6, 5, 3, 2] (by decide) (by decide) (by decide)).perm
    let π : Equiv.Perm (Fin 5) :=
      (PatternPerm.ofList [3, 1, 5, 4, 2] (by decide) (by decide) (by decide)).perm
    QuasiAvoidsPosetPattern ω p ∧
      occurrenceCount p ω = 3 ∧
      ω.blockStandardize 0 5 (by decide) = π ∧
      π.AvoidsPosetPattern p := by
  intro p ω π
  let iso : Fin p.size ≃o Fin 4 := Fin.castOrderIso (size_completeBipartite 4 (by decide) {0, 1})
  let d₁ := embFourFin4 0 2 4 5 (by decide) (by decide) (by decide)
  let d₂ := embFourFin4 0 3 4 5 (by decide) (by decide) (by decide)
  let d₃ := embFourFin4 2 3 4 5 (by decide) (by decide) (by decide)
  let e₁ : Fin p.size ↪o Fin 6 := iso.toOrderEmbedding.trans d₁
  let e₂ : Fin p.size ↪o Fin 6 := iso.toOrderEmbedding.trans d₂
  let e₃ : Fin p.size ↪o Fin 6 := iso.toOrderEmbedding.trans d₃
  have hocc : occurrenceFinset p ω = {e₁, e₂, e₃} := by
    ext e
    simp only [mem_occurrenceFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      rw [isEmbedding_def] at he
      let f : Fin 4 ↪o Fin 6 := iso.symm.toOrderEmbedding.trans e
      have hf : ∀ a b : Fin 4, a ∉ ({0, 1} : Finset (Fin 4)) → b ∈ ({0, 1} : Finset (Fin 4)) →
          ω (f a) < ω (f b) := fun a b ha hb ↦ by
        refine he (iso.symm a) (iso.symm b) ?_
        rw [lt_completeBipartite_iff]
        exact ⟨by simpa [iso] using ha, by simpa [iso] using hb⟩
      have h01 : (f 0).val < (f 1).val := f.strictMono (by decide : (0 : Fin 4) < 1)
      have h12 : (f 1).val < (f 2).val := f.strictMono (by decide : (1 : Fin 4) < 2)
      have h23 : (f 2).val < (f 3).val := f.strictMono (by decide : (2 : Fin 4) < 3)
      have h3lt : (f 3).val < 6 := (f 3).isLt
      have h20 : ω (f 2) < ω (f 0) := hf 2 0 (by decide) (by decide)
      have h21 : ω (f 2) < ω (f 1) := hf 2 1 (by decide) (by decide)
      have hf0_ne1 : (f 0).val ≠ 1 := fun h1 ↦ by
        rw [show f 0 = 1 from Fin.ext h1] at h20
        exact absurd h20 (by have := (ω (f 2)).isLt; change ¬ (ω (f 2)).val < 0; omega)
      have hf1_ne1 : (f 1).val ≠ 1 := fun h1 ↦ by
        rw [show f 1 = 1 from Fin.ext h1] at h21
        exact absurd h21 (by have := (ω (f 2)).isLt; change ¬ (ω (f 2)).val < 0; omega)
      have heq_of_vals : ∀ (d : Fin 4 ↪o Fin 6),
          (f 0).val = (d 0).val → (f 1).val = (d 1).val →
          (f 2).val = (d 2).val → (f 3).val = (d 3).val → e = iso.toOrderEmbedding.trans d := by
        intro d h0 h1 h2 h3
        have hfd : f = d := by
          ext x
          fin_cases x
          · exact h0
          · exact h1
          · exact h2
          · exact h3
        ext x
        exact congrArg Fin.val (show f (iso x) = d (iso x) from congrArg (· (iso x)) hfd)
      rcases (show (f 0).val = 0 ∨ 2 ≤ (f 0).val by omega) with hf0 | hf0
      · have hf2_ne3 : (f 2).val ≠ 3 := fun h3 ↦ by
          rw [show f 0 = 0 from Fin.ext hf0, show f 2 = 3 from Fin.ext h3] at h20
          exact absurd h20 (by decide)
        rcases (show (f 1).val = 2 ∨ (f 1).val = 3 by omega) with hf1 | hf1
        · exact Or.inl (heq_of_vals d₁ hf0 hf1 (by change (f 2).val = 4; omega)
            (by change (f 3).val = 5; omega))
        · exact Or.inr (Or.inl (heq_of_vals d₂ hf0 hf1 (by change (f 2).val = 4; omega)
            (by change (f 3).val = 5; omega)))
      · exact Or.inr (Or.inr (heq_of_vals d₃ (by change (f 0).val = 2; omega)
          (by change (f 1).val = 3; omega) (by change (f 2).val = 4; omega)
          (by change (f 3).val = 5; omega)))
    · have hd_emb : ∀ d : Fin 4 ↪o Fin 6,
          (∀ a' b' : Fin 4, a' ∉ ({0, 1} : Finset (Fin 4)) → b' ∈ ({0, 1} : Finset (Fin 4)) →
            ω (d a') < ω (d b')) →
          p.IsEmbedding ω (iso.toOrderEmbedding.trans d) := by
        intro d hd
        rw [isEmbedding_def]
        intro a b hab
        rw [lt_completeBipartite_iff] at hab
        exact hd (iso a) (iso b) hab.1 hab.2
      rintro (rfl | rfl | rfl)
      · exact hd_emb d₁ (by decide)
      · exact hd_emb d₂ (by decide)
      · exact hd_emb d₃ (by decide)
  have hcard : occurrenceCount p ω = 3 := by
    have h12 : e₁ ≠ e₂ := fun h ↦ by
      have := congrArg (fun g : Fin p.size ↪o Fin 6 ↦ (g (iso.symm 1)).val) h
      change (d₁ (iso (iso.symm 1))).val = (d₂ (iso (iso.symm 1))).val at this
      rw [iso.apply_symm_apply] at this
      exact absurd this (by decide)
    have h13 : e₁ ≠ e₃ := fun h ↦ by
      have := congrArg (fun g : Fin p.size ↪o Fin 6 ↦ (g (iso.symm 0)).val) h
      change (d₁ (iso (iso.symm 0))).val = (d₃ (iso (iso.symm 0))).val at this
      rw [iso.apply_symm_apply] at this
      exact absurd this (by decide)
    have h23 : e₂ ≠ e₃ := fun h ↦ by
      have := congrArg (fun g : Fin p.size ↪o Fin 6 ↦ (g (iso.symm 0)).val) h
      change (d₂ (iso (iso.symm 0))).val = (d₃ (iso (iso.symm 0))).val at this
      rw [iso.apply_symm_apply] at this
      exact absurd this (by decide)
    rw [occurrenceCount_def, hocc, Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hred : ω.blockStandardize 0 5 (by decide) = π :=
    IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun i j ↦ by
      rw [Equiv.Perm.blockStandardize_lt_iff]
      fin_cases i <;> fin_cases j <;> decide
  have havoid : π.AvoidsPosetPattern p := by
    rw [Equiv.Perm.avoidsPosetPattern_completeBipartite_iff]
    intro e
    have h01 : (e 0).val < (e 1).val := e.strictMono (by decide : (0 : Fin 4) < 1)
    have h12 : (e 1).val < (e 2).val := e.strictMono (by decide : (1 : Fin 4) < 2)
    have h23 : (e 2).val < (e 3).val := e.strictMono (by decide : (2 : Fin 4) < 3)
    have h3 : (e 3).val < 5 := (e 3).isLt
    by_cases he0 : (e 0).val = 0
    · by_cases he1 : (e 1).val = 1
      · refine ⟨1, by decide, 2, by decide, ?_⟩
        have h1eq : e 1 = 1 := Fin.ext he1
        rcases (show (e 2).val = 2 ∨ (e 2).val = 3 by omega) with h | h
        · rw [h1eq, show e 2 = 2 from Fin.ext h]; decide
        · rw [h1eq, show e 2 = 3 from Fin.ext h]; decide
      · refine ⟨0, by decide, 2, by decide, ?_⟩
        rw [show e 0 = 0 from Fin.ext he0, show e 2 = 3 from Fin.ext (by omega)]
        decide
    · refine ⟨0, by decide, 2, by decide, ?_⟩
      rw [show e 0 = 1 from Fin.ext (by omega), show e 2 = 3 from Fin.ext (by omega)]
      decide
  have hcon : ω.ContainsPosetPattern p :=
    (occurrenceCount_pos_iff p ω).mp (by omega)
  exact ⟨⟨hcon, hred.symm ▸ havoid⟩, hcard, hred, havoid⟩

/-- Negative witness: `1234` does not quasi-avoid `completeBipartite 4 _ {0, 1}` because it
avoids it. -/
theorem witness_not_quasiAvoids_1234 :
    let p := completeBipartite 4 (by decide) ({0, 1} : Finset (Fin 4))
    ¬ QuasiAvoidsPosetPattern (1 : Equiv.Perm (Fin 4)) p := by
  intro p h
  rcases h with ⟨hcon, _⟩
  rw [Equiv.Perm.containsPosetPattern_completeBipartite_iff] at hcon
  rcases hcon with ⟨e, he⟩
  have hlt := he 0 (by decide) 2 (by decide)
  have he02 : e 0 < e 2 := e.strictMono (by decide)
  simp only [Equiv.Perm.one_apply] at hlt
  exact _root_.lt_asymm hlt he02

/-- Positive witness: the `3`-chain DC POP `[12, 43, 65]` is bipartite of size `6`. -/
theorem witness_dcPattern_bipartite_12_43_65 :
    let l := [PatternPerm.perm12, PatternPerm.perm21, PatternPerm.perm21]
    (dcPattern l (List.cons_ne_nil _ _)).size = 6 ∧
      (dcPattern l (List.cons_ne_nil _ _)).IsBipartite := by
  refine ⟨by simp, isBipartite_dcPattern_of_size_two _ _ fun σ hσ ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl <;> rfl

/-- Negative witness: `chainOfPerm perm231` has a `3`-chain and is not bipartite. -/
theorem witness_chainOfPerm_231_not_isBipartite :
    ¬ (chainOfPerm PatternPerm.perm231).IsBipartite := by
  rw [isBipartite_chainOfPerm_iff]
  decide

end Witnesses

end Papers.arxiv_2204_08936
