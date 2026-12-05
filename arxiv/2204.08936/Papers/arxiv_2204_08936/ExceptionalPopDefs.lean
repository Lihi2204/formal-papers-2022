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

import Mathlib.Tactic.FinCases

/-!
# Exceptional Length-5 Complete Bipartite POPs: Definitions and Symmetries

Definitions of the two exceptional complete bipartite partially ordered patterns of length `5` —
`({1, 4}, {2, 3, 5})` and `({2, 5}, {1, 3, 4})` — their complement Wilf-equivalence, the
combinatorial sub-counts `b, b', c, c', d, d', e, e', f, f'`, and the top-two value swap
symmetries from Section 2 of Sergey Kitaev and Artem Pyatkin, *On permutations avoiding partially
ordered patterns defined by bipartite graphs* (`arXiv:2204.08936`,
`main.tex`), formalized under standard Lean axioms.

## Main declarations

- `exceptionalPop14`, `exceptionalPop25`, `exceptionalPop14_complement`,
  `isWilfEquivalent_exceptionalPop14_exceptionalPop25`: exceptional length-`5` POPs and
  complement Wilf-equivalence.
- `exceptionalCombB` .. `exceptionalCombF'`, `avoidsPosetPattern_swap_top_two_iff`,
  `card_filter_swap_top_two`, `exceptionalCombB'_eq` .. `exceptionalCombF'_eq`: combinatorial
  sub-counts and top-two value swap symmetries.

## Source correspondence

Section 2 of `main.tex` (`arXiv:2204.08936`), lines 274–330.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section ExceptionalPatterns

/-- First exceptional complete bipartite POP of length `5`, with maximal positions `{0, 3}`. -/
def exceptionalPop14 : PosetPattern := completeBipartite 5 (by decide) ({0, 3} : Finset (Fin 5))

/-- Unapplied definitional equation for `exceptionalPop14`. -/
theorem exceptionalPop14_def :
    exceptionalPop14 = completeBipartite 5 (by decide) ({0, 3} : Finset (Fin 5)) := by rfl

/-- `exceptionalPop14` has pattern size `5`. -/
@[simp, grind =] theorem size_exceptionalPop14 : exceptionalPop14.size = 5 := by
  rw [exceptionalPop14_def, size_completeBipartite]

/-- `exceptionalPop14` is a bipartite partially ordered pattern. -/
theorem isBipartite_exceptionalPop14 : exceptionalPop14.IsBipartite := by
  rw [exceptionalPop14_def]; exact isBipartite_completeBipartite 5 (by decide) _

/-- Second exceptional complete bipartite POP of length `5`, with maximal positions `{1, 4}`. -/
def exceptionalPop25 : PosetPattern := completeBipartite 5 (by decide) ({1, 4} : Finset (Fin 5))

/-- Unapplied definitional equation for `exceptionalPop25`. -/
theorem exceptionalPop25_def :
    exceptionalPop25 = completeBipartite 5 (by decide) ({1, 4} : Finset (Fin 5)) := by rfl

/-- `exceptionalPop25` has pattern size `5`. -/
@[simp, grind =] theorem size_exceptionalPop25 : exceptionalPop25.size = 5 := by
  rw [exceptionalPop25_def, size_completeBipartite]

/-- `exceptionalPop25` is a bipartite partially ordered pattern. -/
theorem isBipartite_exceptionalPop25 : exceptionalPop25.IsBipartite := by
  rw [exceptionalPop25_def]; exact isBipartite_completeBipartite 5 (by decide) _

/-- Reversing positions sends `exceptionalPop14` to `exceptionalPop25`. -/
@[simp] theorem exceptionalPop14_complement : exceptionalPop14.complement = exceptionalPop25 := by
  rw [exceptionalPop14_def, exceptionalPop25_def, completeBipartite_complement]; congr 1; decide

/-- Reversing positions sends `exceptionalPop25` to `exceptionalPop14`. -/
@[simp] theorem exceptionalPop25_complement : exceptionalPop25.complement = exceptionalPop14 := by
  rw [← exceptionalPop14_complement, complement_complement]

/-- The two exceptional length-`5` complete bipartite POPs are Wilf-equivalent. -/
theorem isWilfEquivalent_exceptionalPop14_exceptionalPop25 :
    exceptionalPop14.IsWilfEquivalent exceptionalPop25 :=
  exceptionalPop14_complement ▸ isWilfEquivalent_complement exceptionalPop14

/-- For every length `n`, `exceptionalPop25` and `exceptionalPop14` have equal avoidance counts. -/
theorem avoidCount_exceptionalPop25_eq (n : ℕ) :
    exceptionalPop25.avoidCount n = exceptionalPop14.avoidCount n := by
  rw [← exceptionalPop14_complement, avoidCount_complement]

/-- Every permutation of length at most `4` avoids `exceptionalPop14`. -/
theorem avoidCount_exceptionalPop14_of_le_four {n : ℕ} (hn : n ≤ 4) :
    exceptionalPop14.avoidCount n = n.factorial :=
  avoidCount_of_lt (by rw [size_exceptionalPop14]; omega)

/-- Every permutation of length at most `4` avoids `exceptionalPop25`. -/
theorem avoidCount_exceptionalPop25_of_le_four {n : ℕ} (hn : n ≤ 4) :
    exceptionalPop25.avoidCount n = n.factorial := by
  rw [avoidCount_exceptionalPop25_eq]; exact avoidCount_exceptionalPop14_of_le_four hn

private def orderEmbFive {n : ℕ} {i₀ i₁ i₂ i₃ i₄ : Fin n}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) (h34 : i₃ < i₄) : Fin 5 ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂ | ⟨3, _⟩ => i₃ | ⟨4, _⟩ => i₄)
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> assumption)

/-- Explicit `5`-position characterization of containment of `exceptionalPop14` in `ω`. -/
theorem containsPosetPattern_exceptionalPop14_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.ContainsPosetPattern exceptionalPop14 ↔
      ∃ i₀ i₁ i₂ i₃ i₄ : Fin n, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧
        ω i₁ < ω i₀ ∧ ω i₂ < ω i₀ ∧ ω i₄ < ω i₀ ∧ ω i₁ < ω i₃ ∧ ω i₂ < ω i₃ ∧ ω i₄ < ω i₃ := by
  rw [exceptionalPop14_def, Equiv.Perm.containsPosetPattern_completeBipartite_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨i₀, i₁, i₂, i₃, i₄, h01, h12, h23, h34,
      h10, h20, h40, h13, h23v, h43⟩ ↦ ⟨orderEmbFive h01 h12 h23 h34, fun a ha b hb ↦ ?_⟩⟩
  · have hlt : ∀ a b : Fin 5, a < b → e a < e b := fun _ _ h ↦ e.lt_iff_lt.mpr h
    exact ⟨e 0, e 1, e 2, e 3, e 4, hlt 0 1 (by decide), hlt 1 2 (by decide),
      hlt 2 3 (by decide), hlt 3 4 (by decide), he 0 (by decide) 1 (by decide),
      he 0 (by decide) 2 (by decide), he 0 (by decide) 4 (by decide),
      he 3 (by decide) 1 (by decide), he 3 (by decide) 2 (by decide),
      he 3 (by decide) 4 (by decide)⟩
  · fin_cases a <;> simp at ha <;> fin_cases b <;> simp at hb
    all_goals first | exact h10 | exact h20 | exact h40 | exact h13 | exact h23v | exact h43

/-- Explicit `5`-position universal characterization of avoidance of `exceptionalPop14`. -/
theorem avoidsPosetPattern_exceptionalPop14_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPosetPattern exceptionalPop14 ↔
      ∀ i₀ i₁ i₂ i₃ i₄ : Fin n, i₀ < i₁ → i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
        ¬ (ω i₁ < ω i₀ ∧ ω i₂ < ω i₀ ∧ ω i₄ < ω i₀ ∧
          ω i₁ < ω i₃ ∧ ω i₂ < ω i₃ ∧ ω i₄ < ω i₃) := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, containsPosetPattern_exceptionalPop14_iff]; push Not; rfl

end ExceptionalPatterns

section CombinatorialSubcountsAndSymmetry

/-- Count `b(n)` of `exceptionalPop14`-avoiding `n`-permutations `ω` with `ω (n - 2) = n - 1`. -/
noncomputable def exceptionalCombB (n : ℕ) : ℕ :=
  if hn : 2 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
    ω ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩).card else 0

/-- Unapplied definitional equation for `exceptionalCombB`. -/
theorem exceptionalCombB_def (n : ℕ) : exceptionalCombB n =
    if hn : 2 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
      ω ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩).card else 0 := by rfl

/-- Count `b'(n)` of `exceptionalPop14`-avoiding `n`-permutations `ω` with `ω (n - 2) = n - 2`. -/
noncomputable def exceptionalCombB' (n : ℕ) : ℕ :=
  if hn : 2 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
    ω ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩).card else 0

/-- Unapplied definitional equation for `exceptionalCombB'`. -/
theorem exceptionalCombB'_def (n : ℕ) : exceptionalCombB' n =
    if hn : 2 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
      ω ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩).card else 0 := by rfl

/-- Count `c(n)` of `exceptionalPop14`-avoiding `n`-permutations `ω` with `ω (i - 1) = n - 2` and
`ω i = n - 1` for some `1 ≤ i < n - 1`. -/
noncomputable def exceptionalCombC (n : ℕ) : ℕ :=
  if hn : 3 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
    ∃ i : Fin n, 1 ≤ i.val ∧ i.val < n - 1 ∧
      ω ⟨i.val - 1, by omega⟩ = ⟨n - 2, by omega⟩ ∧ ω i = ⟨n - 1, by omega⟩).card else 0

/-- Unapplied definitional equation for `exceptionalCombC`. -/
theorem exceptionalCombC_def (n : ℕ) : exceptionalCombC n =
    if hn : 3 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
      ∃ i : Fin n, 1 ≤ i.val ∧ i.val < n - 1 ∧
        ω ⟨i.val - 1, by omega⟩ = ⟨n - 2, by omega⟩ ∧ ω i = ⟨n - 1, by omega⟩).card else 0 := by
  rfl

/-- Count `c'(n)` of `exceptionalPop14`-avoiding `n`-permutations `ω` with `ω (i - 1) = n - 1` and
`ω i = n - 2` for some `1 ≤ i < n - 1`. -/
noncomputable def exceptionalCombC' (n : ℕ) : ℕ :=
  if hn : 3 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
    ∃ i : Fin n, 1 ≤ i.val ∧ i.val < n - 1 ∧
      ω ⟨i.val - 1, by omega⟩ = ⟨n - 1, by omega⟩ ∧ ω i = ⟨n - 2, by omega⟩).card else 0

/-- Unapplied definitional equation for `exceptionalCombC'`. -/
theorem exceptionalCombC'_def (n : ℕ) : exceptionalCombC' n =
    if hn : 3 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
      ∃ i : Fin n, 1 ≤ i.val ∧ i.val < n - 1 ∧
        ω ⟨i.val - 1, by omega⟩ = ⟨n - 1, by omega⟩ ∧ ω i = ⟨n - 2, by omega⟩).card else 0 := by
  rfl

/-- Count `d(n)` of `exceptionalPop14`-avoiding `n`-permutations `ω` with `ω (n - 4) = n - 2` and
`ω (n - 2) = n - 1`. -/
noncomputable def exceptionalCombD (n : ℕ) : ℕ :=
  if hn : 4 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
    ω ⟨n - 4, by omega⟩ = ⟨n - 2, by omega⟩ ∧ ω ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩).card else 0

/-- Unapplied definitional equation for `exceptionalCombD`. -/
theorem exceptionalCombD_def (n : ℕ) : exceptionalCombD n =
    if hn : 4 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
      ω ⟨n - 4, by omega⟩ = ⟨n - 2, by omega⟩ ∧
        ω ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩).card else 0 := by rfl

/-- Count `d'(n)` of `exceptionalPop14`-avoiding `n`-permutations `ω` with `ω (n - 4) = n - 1` and
`ω (n - 2) = n - 2`. -/
noncomputable def exceptionalCombD' (n : ℕ) : ℕ :=
  if hn : 4 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
    ω ⟨n - 4, by omega⟩ = ⟨n - 1, by omega⟩ ∧ ω ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩).card else 0

/-- Unapplied definitional equation for `exceptionalCombD'`. -/
theorem exceptionalCombD'_def (n : ℕ) : exceptionalCombD' n =
    if hn : 4 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
      ω ⟨n - 4, by omega⟩ = ⟨n - 1, by omega⟩ ∧
        ω ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩).card else 0 := by rfl

/-- Count `e(n)` of `exceptionalPop14`-avoiding `n`-permutations `ω` with `ω (i - 2) = n - 2` and
`ω i = n - 1` for some `2 ≤ i < n - 2`. -/
noncomputable def exceptionalCombE (n : ℕ) : ℕ :=
  if hn : 5 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
    ∃ i : Fin n, 2 ≤ i.val ∧ i.val < n - 2 ∧
      ω ⟨i.val - 2, by omega⟩ = ⟨n - 2, by omega⟩ ∧ ω i = ⟨n - 1, by omega⟩).card else 0

/-- Unapplied definitional equation for `exceptionalCombE`. -/
theorem exceptionalCombE_def (n : ℕ) : exceptionalCombE n =
    if hn : 5 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
      ∃ i : Fin n, 2 ≤ i.val ∧ i.val < n - 2 ∧
        ω ⟨i.val - 2, by omega⟩ = ⟨n - 2, by omega⟩ ∧ ω i = ⟨n - 1, by omega⟩).card else 0 := by
  rfl

/-- Count `e'(n)` of `exceptionalPop14`-avoiding `n`-permutations `ω` with `ω (i - 2) = n - 1` and
`ω i = n - 2` for some `2 ≤ i < n - 2`. -/
noncomputable def exceptionalCombE' (n : ℕ) : ℕ :=
  if hn : 5 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
    ∃ i : Fin n, 2 ≤ i.val ∧ i.val < n - 2 ∧
      ω ⟨i.val - 2, by omega⟩ = ⟨n - 1, by omega⟩ ∧ ω i = ⟨n - 2, by omega⟩).card else 0

/-- Unapplied definitional equation for `exceptionalCombE'`. -/
theorem exceptionalCombE'_def (n : ℕ) : exceptionalCombE' n =
    if hn : 5 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
      ∃ i : Fin n, 2 ≤ i.val ∧ i.val < n - 2 ∧
        ω ⟨i.val - 2, by omega⟩ = ⟨n - 1, by omega⟩ ∧ ω i = ⟨n - 2, by omega⟩).card else 0 := by
  rfl

/-- Count `f(n)` of `exceptionalPop14`-avoiding `n`-permutations `ω` with `ω (n - 1) ≠ n - 1`. -/
noncomputable def exceptionalCombF (n : ℕ) : ℕ :=
  if hn : 1 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
    ω ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩).card else 0

/-- Unapplied definitional equation for `exceptionalCombF`. -/
theorem exceptionalCombF_def (n : ℕ) : exceptionalCombF n =
    if hn : 1 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
      ω ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩).card else 0 := by rfl

/-- Count `f'(n)` of `exceptionalPop14`-avoiding `n`-permutations `ω` with `ω (n - 1) ≠ n - 2`. -/
noncomputable def exceptionalCombF' (n : ℕ) : ℕ :=
  if hn : 2 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
    ω ⟨n - 1, by omega⟩ ≠ ⟨n - 2, by omega⟩).card else 0

/-- Unapplied definitional equation for `exceptionalCombF'`. -/
theorem exceptionalCombF'_def (n : ℕ) : exceptionalCombF' n =
    if hn : 2 ≤ n then ((exceptionalPop14.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦
      ω ⟨n - 1, by omega⟩ ≠ ⟨n - 2, by omega⟩).card else 0 := by rfl

/-- `b(0) = 0`. -/
@[simp] theorem exceptionalCombB_zero : exceptionalCombB 0 = 0 := by rfl
/-- `b(1) = 0`. -/
@[simp] theorem exceptionalCombB_one : exceptionalCombB 1 = 0 := by rfl
/-- For `n < 3`, `c(n) = 0`. -/
theorem exceptionalCombC_of_lt_three {n : ℕ} (hn : n < 3) : exceptionalCombC n = 0 := by
  rw [exceptionalCombC_def, dite_eq_right (by omega)]
/-- For `n < 4`, `d(n) = 0`. -/
theorem exceptionalCombD_of_lt_four {n : ℕ} (hn : n < 4) : exceptionalCombD n = 0 := by
  rw [exceptionalCombD_def, dite_eq_right (by omega)]
/-- For `n < 5`, `e(n) = 0`. -/
theorem exceptionalCombE_of_lt_five {n : ℕ} (hn : n < 5) : exceptionalCombE n = 0 := by
  rw [exceptionalCombE_def, dite_eq_right (by omega)]
/-- `f(0) = 0`. -/
@[simp] theorem exceptionalCombF_zero : exceptionalCombF 0 = 0 := by rfl
/-- `f(1) = 0`. -/
@[simp] theorem exceptionalCombF_one : exceptionalCombF 1 = 0 := by
  rw [exceptionalCombF_def, dite_eq_left (by omega), Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  exact fun _ _ h ↦ h (Subsingleton.elim _ _)

private lemma swap_top_two_lt_preserved {n : ℕ} (hn : 2 ≤ n) {x y z : Fin n}
    (hxy : x < y) (hxz : x < z) (hyz : y ≠ z) :
    Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ x <
      Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ y := by
  set v₂ : Fin n := ⟨n - 2, by omega⟩; set v₁ : Fin n := ⟨n - 1, by omega⟩
  have hx : x.val < n - 2 := by
    have := y.isLt; have := z.isLt; have := Fin.val_ne_of_ne hyz; omega
  rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [v₂]; omega))
    (Fin.ne_of_val_ne (by dsimp [v₁]; omega))]
  by_cases hyv₂ : y = v₂
  · rw [hyv₂, Equiv.swap_apply_left]; exact Fin.mk_lt_mk.mpr (by omega)
  · by_cases hyv₁ : y = v₁
    · rw [hyv₁, Equiv.swap_apply_right]; exact Fin.mk_lt_mk.mpr hx
    · rw [Equiv.swap_apply_of_ne_of_ne hyv₂ hyv₁]; exact hxy

/-- Transposing the top two values `n - 2` and `n - 1` preserves containment of
`exceptionalPop14`. -/
theorem containsPosetPattern_swap_top_two_iff {n : ℕ} (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n)) :
    (Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ * ω).ContainsPosetPattern
      exceptionalPop14 ↔ ω.ContainsPosetPattern exceptionalPop14 := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
  have hfwd : ∀ σ : Equiv.Perm (Fin n), σ.ContainsPosetPattern exceptionalPop14 →
      (τ * σ).ContainsPosetPattern exceptionalPop14 := fun σ h ↦ by
    rw [containsPosetPattern_exceptionalPop14_iff] at h ⊢
    rcases h with ⟨i₀, i₁, i₂, i₃, i₄, h01, h12, h23, h34, h10, h20, h40, h13, h23v, h43⟩
    have hne : σ i₀ ≠ σ i₃ := σ.injective.ne (ne_of_lt (lt_trans (lt_trans h01 h12) h23))
    exact ⟨i₀, i₁, i₂, i₃, i₄, h01, h12, h23, h34,
      swap_top_two_lt_preserved hn h10 h13 hne, swap_top_two_lt_preserved hn h20 h23v hne,
      swap_top_two_lt_preserved hn h40 h43 hne, swap_top_two_lt_preserved hn h13 h10 hne.symm,
      swap_top_two_lt_preserved hn h23v h20 hne.symm, swap_top_two_lt_preserved hn h43 h40 hne.symm⟩
  refine ⟨fun h ↦ ?_, hfwd ω⟩
  have hmul : τ * (τ * ω) = ω := by ext x; simp [τ]
  exact hmul ▸ hfwd (τ * ω) h

/-- Transposing the top two values `n - 2` and `n - 1` preserves avoidance of
`exceptionalPop14`. -/
theorem avoidsPosetPattern_swap_top_two_iff {n : ℕ} (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n)) :
    (Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ * ω).AvoidsPosetPattern
      exceptionalPop14 ↔ ω.AvoidsPosetPattern exceptionalPop14 := by
  rw [Equiv.Perm.avoidsPosetPattern_iff, Equiv.Perm.avoidsPosetPattern_iff,
    containsPosetPattern_swap_top_two_iff hn]

/-- Swapping the top two values `n - 2` and `n - 1` yields a cardinality-preserving bijection
between the `P`-filter and the `Q`-filter of `exceptionalPop14.avoidFinset n`. -/
theorem card_filter_swap_top_two {n : ℕ} (hn : 2 ≤ n)
    (P Q : Equiv.Perm (Fin n) → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ ω : Equiv.Perm (Fin n),
      P ω ↔ Q (Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ * ω)) :
    ((exceptionalPop14.avoidFinset n).filter P).card =
      ((exceptionalPop14.avoidFinset n).filter Q).card := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
  have hinv : ∀ ω : Equiv.Perm (Fin n), τ * (τ * ω) = ω := fun ω ↦ by ext x; simp [τ]
  refine Finset.card_bij (fun ω _ ↦ τ * ω) (fun ω hω ↦ ?_)
    (fun _ _ _ _ h ↦ by simpa only [hinv] using congrArg (τ * ·) h)
    (fun ω hω ↦ ⟨τ * ω, ?_, hinv ω⟩)
  · rw [Finset.mem_filter, mem_avoidFinset] at hω ⊢
    exact ⟨(avoidsPosetPattern_swap_top_two_iff hn ω).mpr hω.1, (hPQ ω).mp hω.2⟩
  · rw [Finset.mem_filter, mem_avoidFinset] at hω ⊢
    refine ⟨(avoidsPosetPattern_swap_top_two_iff hn ω).mpr hω.1, (hPQ (τ * ω)).mpr ?_⟩
    change Q (τ * (τ * ω)); rw [hinv]; exact hω.2

private lemma swap_eq_right_iff {α : Type*} [DecidableEq α] {u v x : α} :
    Equiv.swap u v x = v ↔ x = u :=
  ⟨fun h ↦ (Equiv.swap u v).injective (by rwa [Equiv.swap_apply_left]),
    fun h ↦ by rw [h, Equiv.swap_apply_left]⟩

private lemma swap_eq_left_iff {α : Type*} [DecidableEq α] {u v x : α} :
    Equiv.swap u v x = u ↔ x = v :=
  ⟨fun h ↦ (Equiv.swap u v).injective (by rwa [Equiv.swap_apply_right]),
    fun h ↦ by rw [h, Equiv.swap_apply_right]⟩

/-- Symmetry `b'(n) = b(n)` induced by swapping the top two values. -/
theorem exceptionalCombB'_eq (n : ℕ) : exceptionalCombB' n = exceptionalCombB n := by
  rw [exceptionalCombB'_def, exceptionalCombB_def]; split_ifs with hn
  · exact card_filter_swap_top_two hn _ _ fun _ ↦ swap_eq_right_iff.symm
  · rfl

/-- Symmetry `c'(n) = c(n)` induced by swapping the top two values. -/
theorem exceptionalCombC'_eq (n : ℕ) : exceptionalCombC' n = exceptionalCombC n := by
  rw [exceptionalCombC'_def, exceptionalCombC_def]; split_ifs with hn
  · exact card_filter_swap_top_two (by omega) _ _ fun _ ↦ exists_congr fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr swap_eq_left_iff.symm swap_eq_right_iff.symm
  · rfl

/-- Symmetry `d'(n) = d(n)` induced by swapping the top two values. -/
theorem exceptionalCombD'_eq (n : ℕ) : exceptionalCombD' n = exceptionalCombD n := by
  rw [exceptionalCombD'_def, exceptionalCombD_def]; split_ifs with hn
  · exact card_filter_swap_top_two (by omega) _ _ fun _ ↦
      and_congr swap_eq_left_iff.symm swap_eq_right_iff.symm
  · rfl

/-- Symmetry `e'(n) = e(n)` induced by swapping the top two values. -/
theorem exceptionalCombE'_eq (n : ℕ) : exceptionalCombE' n = exceptionalCombE n := by
  rw [exceptionalCombE'_def, exceptionalCombE_def]; split_ifs with hn
  · exact card_filter_swap_top_two (by omega) _ _ fun _ ↦ exists_congr fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr swap_eq_left_iff.symm swap_eq_right_iff.symm
  · rfl

/-- Symmetry `f'(n) = f(n)` induced by swapping the top two values. -/
theorem exceptionalCombF'_eq (n : ℕ) : exceptionalCombF' n = exceptionalCombF n := by
  match n with
  | 0 => rfl
  | 1 => simp [exceptionalCombF'_def]
  | m + 2 =>
    rw [exceptionalCombF'_def, exceptionalCombF_def, dite_eq_left (by omega),
      dite_eq_left (by omega)]
    exact card_filter_swap_top_two (by omega) _ _ fun _ ↦ not_congr swap_eq_right_iff.symm

end CombinatorialSubcountsAndSymmetry

end Papers.arxiv_2204_08936
