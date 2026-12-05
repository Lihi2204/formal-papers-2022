module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumaila Dembele, Gane Samb Lo, "The exact
   probability law for the approximated similarity from the Minhashing method",
   arXiv:2209.10031v2, https://arxiv.org/abs/2209.10031v2, DOI:
   https://doi.org/10.16929/as/2017.1199.100. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Jaccard Similarity, Binary Matrices, and MinHash Signatures

This module formalizes the foundational objects and deterministic identities from Sections 1–2 and
Section 3.IV.A–B of Dembele and Lo (`arXiv:2209.10031`):

1. **Exact and modified similarity (`jaccardSim`, `modifiedSim`, `rumToRu`, `ruToRum`)**:
   Jaccard similarity on finite sets, the modified Dice–Sørensen similarity `modifiedSim` arising
   from multiset concatenation in the RUM algorithm, algebraic conversion identities between `sim`
   and `simM`, and the inverse pair `rumToRu` / `ruToRum`.
2. **Binary representation matrix (`reprMatrix`, `gammaSet`)**:
   Row-permuted binary incidence matrix of a finite family of subsets of `Fin n`, preimage row
   sets `Γ_h(σ)`, disjoint three-way decomposition over `S₁ ∩ S₂`, `S₁ \ S₂`, and `S₂ \ S₁`,
   and the exact representation-matrix formulas for Jaccard similarity.
3. **Modified positive-remainder affine hashes (`posModNat`, `posModInt`, `affineHash`,
   `affineHash1`, `affineHashInt`)**:
   Euclidean remainder mod `n` shifted so that multiples of `n` evaluate to `n`, keeping all hash
   values in `{1, ..., n}` for `0 < n`.
4. **MinHash signatures, Markov algorithm, and Criterion (C) (`minHashVal`, `minHashSignature`,
   `markovStep`, `markovState`, `markovFinal`, `simRU`, `overlineM`, `BSet`)**:
   Iterative Markov column-filling procedure starting from `n + 1`, its equivalence to the
   coordinate-wise minimum Criterion (C), the empirical signature similarity `simRU`, and the
   parameterized affine-minhash functions `overlineM` and match sets `BSet`.

## Main declarations

- `Papers.«arxiv-2209.10031».jaccardSim`, `Papers.«arxiv-2209.10031».modifiedSim`,
  `Papers.«arxiv-2209.10031».rumToRu`, `Papers.«arxiv-2209.10031».ruToRum`,
  `Papers.«arxiv-2209.10031».modifiedSim_eq_two_mul_jaccardSim_div`,
  `Papers.«arxiv-2209.10031».jaccardSim_eq_modifiedSim_div`,
  `Papers.«arxiv-2209.10031».rumToRu_ruToRum`, `Papers.«arxiv-2209.10031».ruToRum_rumToRu`.
- `Papers.«arxiv-2209.10031».reprMatrix`, `Papers.«arxiv-2209.10031».gammaSet`,
  `Papers.«arxiv-2209.10031».card_union_eq_card_add_eq_one_add_card_add_eq_two`,
  `Papers.«arxiv-2209.10031».card_inter_eq_card_filter_reprMatrix`,
  `Papers.«arxiv-2209.10031».jaccardSim_eq_reprMatrix_a`,
  `Papers.«arxiv-2209.10031».jaccardSim_eq_reprMatrix_b`.
- `Papers.«arxiv-2209.10031».posModNat`, `Papers.«arxiv-2209.10031».posModInt`,
  `Papers.«arxiv-2209.10031».affineHash`, `Papers.«arxiv-2209.10031».affineHash1`,
  `Papers.«arxiv-2209.10031».affineHashInt`.
- `Papers.«arxiv-2209.10031».minHashVal`, `Papers.«arxiv-2209.10031».minHashSignature`,
  `Papers.«arxiv-2209.10031».markovStep`, `Papers.«arxiv-2209.10031».markovState`,
  `Papers.«arxiv-2209.10031».markovFinal`, `Papers.«arxiv-2209.10031».markovFinal_eq_minHashVal`,
  `Papers.«arxiv-2209.10031».minHashVal_eq_iff_min_inter_lt_min_symmDiff`,
  `Papers.«arxiv-2209.10031».simRU`, `Papers.«arxiv-2209.10031».simRU_eq_one_div_mul_sum`,
  `Papers.«arxiv-2209.10031».overlineM`, `Papers.«arxiv-2209.10031».BSet`.

## Source correspondence

Source file: `main.tex` (Sections 1, 2, 3.IV.A, 3.IV.B, and 3.IV.C):

- Eq. (`\label{pur1}`): `jaccardSim`, `jaccardSim_def`, `jaccardSim_nonneg`, `jaccardSim_le_one`,
  `jaccardSim_comm`, `jaccardSim_eq_zero_iff`, `jaccardSim_eq_one_iff`,
  `jaccardSim_eq_card_inter_div_add_sub`.
- Table `\label{tab21}`, properties (a)–(b), and Eqs. (`\label{pur1a}`), (`\label{pur1b}`):
  `reprMatrix`, `card_union_eq_card_filter_reprMatrix_or`,
  `card_union_eq_card_filter_one_le_reprMatrix_add`,
  `card_union_eq_card_add_eq_one_add_card_add_eq_two`, `card_inter_eq_card_filter_reprMatrix`,
  `card_inter_eq_card_filter_reprMatrix_add_eq_two`, `jaccardSim_eq_reprMatrix_a`,
  `jaccardSim_eq_reprMatrix_a'`, `jaccardSim_eq_reprMatrix_b`, `jaccardSim_eq_reprMatrix_b'`.
- Eq. (`\label{cong}`): `posModNat`, `posModInt`, `affineHash`, `affineHash1`, `affineHashInt`.
- Eq. (`\label{pur2}`), Eq. (`\label{estimSim}`), Criterion (C), and Markov step (1a)–(1b):
  `minHashVal`, `minHashSignature`, `markovStep`, `markovState`, `markovFinal`,
  `markovFinal_eq_fold`, `markovFinal_eq_minHashVal`,
  `markovFinal_reprMatrix_eq_minHashSignature`, `markovFinal_affineHash1_eq_minHashSignature`,
  `simRU`, `simRU_eq_one_div_mul_sum`.
- Modified similarity and Eqs. (`\label{simModD}`), (`\label{simModI}`), (`\label{simModRUM}`):
  `modifiedSim`, `modifiedSim_eq_two_mul_jaccardSim_div`, `jaccardSim_eq_modifiedSim_div`,
  `rumToRu`, `ruToRum`, `rumToRu_ruToRum`, `ruToRum_rumToRu`, `rumToRu_mem_Icc`,
  `rumToRu_eq_zero_iff`, `rumToRu_eq_one_iff` (the source equations write
  `simM(S_h \cap S_\ell)` as a typographical slip for `simM(S_h, S_\ell)`).
- Section 3.IV.B–C notation: `gammaSet`, `minHashVal_gammaSet_partition_left`,
  `minHashVal_gammaSet_partition_right`, `minHashVal_eq_iff_min_inter_lt_min_symmDiff`,
  `overlineM`, `BSet`.

-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2209_10031

section Similarity

variable {α : Type*} [DecidableEq α]

private lemma inter_eq_empty_of_union_eq_empty {S₁ S₂ : Finset α} (h : S₁ ∪ S₂ = ∅) :
    S₁ ∩ S₂ = ∅ :=
  Finset.eq_empty_of_forall_notMem fun x hx ↦
    Finset.notMem_empty x (h ▸ Finset.mem_union_left S₂ (Finset.mem_of_mem_inter_left hx))

private lemma eq_of_union_subset_inter {S₁ S₂ : Finset α} (hcard : #(S₁ ∪ S₂) ≤ #(S₁ ∩ S₂)) :
    S₁ = S₂ := by
  have hsub : S₁ ∩ S₂ ⊆ S₁ ∪ S₂ := Finset.inter_subset_left.trans Finset.subset_union_left
  have heq : S₁ ∩ S₂ = S₁ ∪ S₂ := Finset.eq_of_subset_of_card_le hsub hcard
  refine Finset.Subset.antisymm ?_ ?_
  · exact Finset.subset_union_left.trans (heq.symm.subset.trans Finset.inter_subset_right)
  · exact Finset.subset_union_right.trans (heq.symm.subset.trans Finset.inter_subset_left)

/-- Jaccard similarity index of two finite sets `S₁` and `S₂`, totalized to `0` when
`S₁ ∪ S₂ = ∅`. -/
noncomputable def jaccardSim (S₁ S₂ : Finset α) : ℝ :=
  (#(S₁ ∩ S₂) : ℝ) / #(S₁ ∪ S₂)

/-- Definitional unfolding lemma for `jaccardSim`. -/
theorem jaccardSim_def (S₁ S₂ : Finset α) :
    jaccardSim S₁ S₂ = (#(S₁ ∩ S₂) : ℝ) / #(S₁ ∪ S₂) := rfl

/-- Jaccard similarity expressed using `#S₁ + #S₂ - #(S₁ ∩ S₂)` in the denominator. -/
theorem jaccardSim_eq_card_inter_div_add_sub (S₁ S₂ : Finset α) :
    jaccardSim S₁ S₂ = (#(S₁ ∩ S₂) : ℝ) / ((#S₁ : ℝ) + #S₂ - #(S₁ ∩ S₂)) := by
  have hcast : (#(S₁ ∪ S₂) : ℝ) + (#(S₁ ∩ S₂) : ℝ) = (#S₁ : ℝ) + (#S₂ : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter S₁ S₂
  rw [jaccardSim_def, show (#(S₁ ∪ S₂) : ℝ) = (#S₁ : ℝ) + #S₂ - #(S₁ ∩ S₂) by linarith]

/-- Jaccard similarity is always nonnegative. -/
theorem jaccardSim_nonneg (S₁ S₂ : Finset α) : 0 ≤ jaccardSim S₁ S₂ := by
  rw [jaccardSim_def]
  positivity

/-- Jaccard similarity is at most `1`. -/
theorem jaccardSim_le_one (S₁ S₂ : Finset α) : jaccardSim S₁ S₂ ≤ 1 := by
  rw [jaccardSim_def]
  by_cases h : (S₁ ∪ S₂).Nonempty
  · have hpos : (0 : ℝ) < #(S₁ ∪ S₂) := by exact_mod_cast h.card_pos
    have hle : #(S₁ ∩ S₂) ≤ #(S₁ ∪ S₂) :=
      Finset.card_le_card (Finset.inter_subset_left.trans Finset.subset_union_left)
    rw [div_le_one hpos]
    exact_mod_cast hle
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h]

/-- Jaccard similarity is symmetric in its two arguments. -/
theorem jaccardSim_comm (S₁ S₂ : Finset α) : jaccardSim S₁ S₂ = jaccardSim S₂ S₁ := by
  simp only [jaccardSim_def, Finset.inter_comm, Finset.union_comm]

@[simp]
theorem jaccardSim_empty_left (S₂ : Finset α) : jaccardSim ∅ S₂ = 0 := by
  simp [jaccardSim_def]

@[simp]
theorem jaccardSim_empty_right (S₁ : Finset α) : jaccardSim S₁ ∅ = 0 := by
  simp [jaccardSim_def]

/-- A nonempty finite set has Jaccard similarity `1` with itself. -/
theorem jaccardSim_self_of_nonempty {S : Finset α} (h : S.Nonempty) : jaccardSim S S = 1 := by
  rw [jaccardSim_def, Finset.inter_self, Finset.union_self]
  exact div_self (by exact_mod_cast h.card_pos.ne')

/-- Jaccard similarity vanishes if and only if `S₁` and `S₂` are disjoint. -/
theorem jaccardSim_eq_zero_iff (S₁ S₂ : Finset α) : jaccardSim S₁ S₂ = 0 ↔ Disjoint S₁ S₂ := by
  rw [jaccardSim_def, div_eq_zero_iff, Finset.disjoint_iff_inter_eq_empty]
  constructor
  · rintro (h | h)
    · exact Finset.card_eq_zero.mp (by exact_mod_cast h)
    · exact inter_eq_empty_of_union_eq_empty (Finset.card_eq_zero.mp (by exact_mod_cast h))
  · intro h
    left
    simp [h]

/-- Jaccard similarity is strictly positive if and only if `S₁ ∩ S₂` is nonempty. -/
theorem jaccardSim_pos_iff (S₁ S₂ : Finset α) :
    0 < jaccardSim S₁ S₂ ↔ (S₁ ∩ S₂).Nonempty := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, jaccardSim_eq_zero_iff,
    Finset.disjoint_iff_inter_eq_empty, Finset.nonempty_iff_ne_empty]
  exact and_iff_right (jaccardSim_nonneg S₁ S₂)

/-- Jaccard similarity equals `1` if and only if `S₁ ∪ S₂` is nonempty and `S₁ = S₂`. -/
theorem jaccardSim_eq_one_iff (S₁ S₂ : Finset α) :
    jaccardSim S₁ S₂ = 1 ↔ (S₁ ∪ S₂).Nonempty ∧ S₁ = S₂ := by
  constructor
  · intro h
    have hu : (S₁ ∪ S₂).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      have : jaccardSim S₁ S₂ = 0 := by simp [jaccardSim_def, he]
      linarith
    have hpos : (#(S₁ ∪ S₂) : ℝ) ≠ 0 := by exact_mod_cast hu.card_pos.ne'
    rw [jaccardSim_def, div_eq_one_iff_eq hpos] at h
    exact ⟨hu, eq_of_union_subset_inter (by exact_mod_cast h.symm.le)⟩
  · rintro ⟨hu, rfl⟩
    rw [Finset.union_self] at hu
    exact jaccardSim_self_of_nonempty hu

/-- Modified similarity (Dice–Sørensen coefficient) targeted by the RUM algorithm, defined by
`2 * #(S₁ ∩ S₂) / (#(S₁ ∪ S₂) + #(S₁ ∩ S₂))` and totalized to `0` when `S₁ ∪ S₂ = ∅`. -/
noncomputable def modifiedSim (S₁ S₂ : Finset α) : ℝ :=
  (2 * (#(S₁ ∩ S₂) : ℝ)) / (#(S₁ ∪ S₂) + #(S₁ ∩ S₂))

/-- Definitional unfolding lemma for `modifiedSim`. -/
theorem modifiedSim_def (S₁ S₂ : Finset α) :
    modifiedSim S₁ S₂ = (2 * (#(S₁ ∩ S₂) : ℝ)) / (#(S₁ ∪ S₂) + #(S₁ ∩ S₂)) := rfl

/-- Dice–Sørensen form of `modifiedSim` with denominator `#S₁ + #S₂`. -/
theorem modifiedSim_eq_two_mul_inter_div_add (S₁ S₂ : Finset α) :
    modifiedSim S₁ S₂ = (2 * (#(S₁ ∩ S₂) : ℝ)) / ((#S₁ : ℝ) + #S₂) := by
  have hcast : (#(S₁ ∪ S₂) : ℝ) + (#(S₁ ∩ S₂) : ℝ) = (#S₁ : ℝ) + (#S₂ : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter S₁ S₂
  rw [modifiedSim_def, hcast]

/-- Modified similarity is nonnegative. -/
theorem modifiedSim_nonneg (S₁ S₂ : Finset α) : 0 ≤ modifiedSim S₁ S₂ := by
  rw [modifiedSim_def]
  positivity

/-- Modified similarity is at most `1`. -/
theorem modifiedSim_le_one (S₁ S₂ : Finset α) : modifiedSim S₁ S₂ ≤ 1 := by
  rw [modifiedSim_def]
  by_cases h : (S₁ ∪ S₂).Nonempty
  · have hpos : (0 : ℝ) < #(S₁ ∪ S₂) + #(S₁ ∩ S₂) := by
      have hu : (0 : ℝ) < #(S₁ ∪ S₂) := by exact_mod_cast h.card_pos
      positivity
    have hle : (#(S₁ ∩ S₂) : ℝ) ≤ #(S₁ ∪ S₂) := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans Finset.subset_union_left)
    exact (div_le_one hpos).mpr (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h, inter_eq_empty_of_union_eq_empty h]

/-- Modified similarity is symmetric in its two arguments. -/
theorem modifiedSim_comm (S₁ S₂ : Finset α) : modifiedSim S₁ S₂ = modifiedSim S₂ S₁ := by
  simp only [modifiedSim_def, Finset.inter_comm, Finset.union_comm]

@[simp]
theorem modifiedSim_empty_left (S₂ : Finset α) : modifiedSim ∅ S₂ = 0 := by
  simp [modifiedSim_def]

@[simp]
theorem modifiedSim_empty_right (S₁ : Finset α) : modifiedSim S₁ ∅ = 0 := by
  simp [modifiedSim_def]

/-- A nonempty finite set has modified similarity `1` with itself. -/
theorem modifiedSim_self_of_nonempty {S : Finset α} (h : S.Nonempty) : modifiedSim S S = 1 := by
  rw [modifiedSim_def, Finset.inter_self, Finset.union_self]
  have hne : (#S : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  field_simp
  norm_num

/-- Modified similarity vanishes if and only if `S₁` and `S₂` are disjoint. -/
theorem modifiedSim_eq_zero_iff (S₁ S₂ : Finset α) : modifiedSim S₁ S₂ = 0 ↔ Disjoint S₁ S₂ := by
  rw [modifiedSim_def, div_eq_zero_iff, Finset.disjoint_iff_inter_eq_empty]
  constructor
  · rintro (h | h)
    · exact Finset.card_eq_zero.mp (by exact_mod_cast (by linarith : (#(S₁ ∩ S₂) : ℝ) = 0))
    · have hc : #(S₁ ∪ S₂) + #(S₁ ∩ S₂) = 0 := by exact_mod_cast h
      exact inter_eq_empty_of_union_eq_empty (Finset.card_eq_zero.mp (by omega))
  · intro h
    left
    simp [h]

/-- Modified similarity equals `1` if and only if `S₁ ∪ S₂` is nonempty and `S₁ = S₂`. -/
theorem modifiedSim_eq_one_iff (S₁ S₂ : Finset α) :
    modifiedSim S₁ S₂ = 1 ↔ (S₁ ∪ S₂).Nonempty ∧ S₁ = S₂ := by
  constructor
  · intro h
    have hu : (S₁ ∪ S₂).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      have : modifiedSim S₁ S₂ = 0 := by
        simp [modifiedSim_def, he, inter_eq_empty_of_union_eq_empty he]
      linarith
    have hpos : (#(S₁ ∪ S₂) : ℝ) + #(S₁ ∩ S₂) ≠ 0 := by
      have hu' : (0 : ℝ) < #(S₁ ∪ S₂) := by exact_mod_cast hu.card_pos
      positivity
    rw [modifiedSim_def, div_eq_one_iff_eq hpos] at h
    have hle : (#(S₁ ∪ S₂) : ℝ) ≤ #(S₁ ∩ S₂) := by linarith
    exact ⟨hu, eq_of_union_subset_inter (by exact_mod_cast hle)⟩
  · rintro ⟨hu, rfl⟩
    rw [Finset.union_self] at hu
    exact modifiedSim_self_of_nonempty hu

/-- Exact conversion from Jaccard similarity `jaccardSim` to `modifiedSim`. -/
theorem modifiedSim_eq_two_mul_jaccardSim_div (S₁ S₂ : Finset α) :
    modifiedSim S₁ S₂ = (2 * jaccardSim S₁ S₂) / (1 + jaccardSim S₁ S₂) := by
  by_cases h : (S₁ ∪ S₂).Nonempty
  · have hu : (#(S₁ ∪ S₂) : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
    have hj_nonneg : 0 ≤ jaccardSim S₁ S₂ := jaccardSim_nonneg S₁ S₂
    have h1j : 1 + jaccardSim S₁ S₂ ≠ 0 := by linarith
    have hden : (#(S₁ ∪ S₂) : ℝ) + #(S₁ ∩ S₂) ≠ 0 := by
      have hu' : (0 : ℝ) < #(S₁ ∪ S₂) := by exact_mod_cast h.card_pos
      positivity
    rw [modifiedSim_def, jaccardSim_def]
    field_simp
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [modifiedSim_def, jaccardSim_def, h, inter_eq_empty_of_union_eq_empty h]

/-- Exact inverse conversion from `modifiedSim` back to `jaccardSim`. -/
theorem jaccardSim_eq_modifiedSim_div (S₁ S₂ : Finset α) :
    jaccardSim S₁ S₂ = modifiedSim S₁ S₂ / (2 - modifiedSim S₁ S₂) := by
  by_cases h : (S₁ ∪ S₂).Nonempty
  · have hu : (#(S₁ ∪ S₂) : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
    have hden : (#(S₁ ∪ S₂) : ℝ) + #(S₁ ∩ S₂) ≠ 0 := by
      have hu' : (0 : ℝ) < #(S₁ ∪ S₂) := by exact_mod_cast h.card_pos
      positivity
    have h2m : 2 - 2 * (#(S₁ ∩ S₂) : ℝ) / ((#(S₁ ∪ S₂) : ℝ) + #(S₁ ∩ S₂)) ≠ 0 := by
      rw [← modifiedSim_def]
      have hm_le : modifiedSim S₁ S₂ ≤ 1 := modifiedSim_le_one S₁ S₂
      linarith
    rw [jaccardSim_def, modifiedSim_def]
    field_simp [hu, hden, h2m]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [modifiedSim_def, jaccardSim_def, h, inter_eq_empty_of_union_eq_empty h]

end Similarity

section AlgebraicTransforms

/-- Algebraic conversion from RUM similarity `q` to RU Jaccard similarity `q / (2 - q)`. -/
noncomputable def rumToRu (q : ℝ) : ℝ := q / (2 - q)

/-- Algebraic conversion from RU Jaccard similarity `p` to RUM similarity `2 * p / (1 + p)`. -/
noncomputable def ruToRum (p : ℝ) : ℝ := (2 * p) / (1 + p)

/-- Definitional unfolding lemma for `rumToRu`. -/
theorem rumToRu_def (q : ℝ) : rumToRu q = q / (2 - q) := rfl

/-- Definitional unfolding lemma for `ruToRum`. -/
theorem ruToRum_def (p : ℝ) : ruToRum p = (2 * p) / (1 + p) := rfl

@[simp]
theorem rumToRu_zero : rumToRu 0 = 0 := by simp [rumToRu_def]

@[simp]
theorem rumToRu_one : rumToRu 1 = 1 := by norm_num [rumToRu_def]

@[simp]
theorem ruToRum_zero : ruToRum 0 = 0 := by simp [ruToRum_def]

@[simp]
theorem ruToRum_one : ruToRum 1 = 1 := by norm_num [ruToRum_def]

/-- `rumToRu` is a left inverse to `ruToRum` for `p ≠ -1`. -/
theorem rumToRu_ruToRum {p : ℝ} (hp : p ≠ -1) : rumToRu (ruToRum p) = p := by
  have hp1 : 1 + p ≠ 0 := fun h ↦ hp (by linarith)
  have hden : 2 - 2 * p / (1 + p) ≠ 0 := by
    intro h
    have h2 := congrArg (· * (1 + p)) h
    field_simp at h2
    linarith
  rw [rumToRu_def, ruToRum_def]
  field_simp
  ring

/-- `ruToRum` is a left inverse to `rumToRu` for `q ≠ 2`. -/
theorem ruToRum_rumToRu {q : ℝ} (hq : q ≠ 2) : ruToRum (rumToRu q) = q := by
  have hq2 : 2 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hden : 1 + q / (2 - q) ≠ 0 := by
    intro h
    have h2 := congrArg (· * (2 - q)) h
    field_simp at h2
    linarith
  rw [ruToRum_def, rumToRu_def]
  field_simp
  ring

/-- `rumToRu q` is nonnegative when `0 ≤ q < 2`. -/
theorem rumToRu_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q < 2) : 0 ≤ rumToRu q := by
  rw [rumToRu_def]
  exact div_nonneg hq0 (by linarith)

/-- `rumToRu q` is at most `1` when `q ≤ 1`. -/
theorem rumToRu_le_one {q : ℝ} (hq1 : q ≤ 1) : rumToRu q ≤ 1 := by
  rw [rumToRu_def]
  exact (div_le_one (by linarith)).mpr (by linarith)

/-- `rumToRu` maps `[0, 1]` into `[0, 1]`. -/
theorem rumToRu_mem_Icc {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ rumToRu q ∧ rumToRu q ≤ 1 :=
  ⟨rumToRu_nonneg hq0 (by linarith), rumToRu_le_one hq1⟩

/-- `ruToRum` maps `[0, 1]` into `[0, 1]`. -/
theorem ruToRum_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ ruToRum p ∧ ruToRum p ≤ 1 := by
  rw [ruToRum_def]
  have hden : 0 < 1 + p := by linarith
  exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- `rumToRu q = 0` if and only if `q = 0` when `q ≠ 2`. -/
theorem rumToRu_eq_zero_iff {q : ℝ} (hq : q ≠ 2) : rumToRu q = 0 ↔ q = 0 := by
  have hq2 : 2 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  simp [rumToRu_def, div_eq_zero_iff, hq2]

/-- `rumToRu q = 1` if and only if `q = 1` when `q ≠ 2`. -/
theorem rumToRu_eq_one_iff {q : ℝ} (hq : q ≠ 2) : rumToRu q = 1 ↔ q = 1 := by
  have hq2 : 2 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [rumToRu_def, div_eq_one_iff_eq hq2]
  constructor <;> intro h <;> linarith

/-- `ruToRum p = 0` if and only if `p = 0` when `p ≠ -1`. -/
theorem ruToRum_eq_zero_iff {p : ℝ} (hp : p ≠ -1) : ruToRum p = 0 ↔ p = 0 := by
  have hp1 : 1 + p ≠ 0 := fun h ↦ hp (by linarith)
  simp [ruToRum_def, div_eq_zero_iff, hp1]

/-- `ruToRum p = 1` if and only if `p = 1` when `p ≠ -1`. -/
theorem ruToRum_eq_one_iff {p : ℝ} (hp : p ≠ -1) : ruToRum p = 1 ↔ p = 1 := by
  have hp1 : 1 + p ≠ 0 := fun h ↦ hp (by linarith)
  rw [ruToRum_def, div_eq_one_iff_eq hp1]
  constructor <;> intro h <;> linarith

/-- `modifiedSim` expressed via `ruToRum`. -/
theorem modifiedSim_eq_ruToRum {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α) :
    modifiedSim S₁ S₂ = ruToRum (jaccardSim S₁ S₂) :=
  modifiedSim_eq_two_mul_jaccardSim_div S₁ S₂

/-- `jaccardSim` expressed via `rumToRu`. -/
theorem jaccardSim_eq_rumToRu {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α) :
    jaccardSim S₁ S₂ = rumToRu (modifiedSim S₁ S₂) :=
  jaccardSim_eq_modifiedSim_div S₁ S₂

/-- `jaccardSim` and `modifiedSim` vanish simultaneously. -/
theorem jaccardSim_eq_zero_iff_modifiedSim_eq_zero {α : Type*} [DecidableEq α]
    (S₁ S₂ : Finset α) : jaccardSim S₁ S₂ = 0 ↔ modifiedSim S₁ S₂ = 0 := by
  rw [jaccardSim_eq_zero_iff, modifiedSim_eq_zero_iff]

/-- `jaccardSim` and `modifiedSim` equal `1` simultaneously. -/
theorem jaccardSim_eq_one_iff_modifiedSim_eq_one {α : Type*} [DecidableEq α]
    (S₁ S₂ : Finset α) : jaccardSim S₁ S₂ = 1 ↔ modifiedSim S₁ S₂ = 1 := by
  rw [jaccardSim_eq_one_iff, modifiedSim_eq_one_iff]

end AlgebraicTransforms

section BinaryMatrix

/-- Binary representation matrix entry at row `i` and column `h` under row permutation `σ`:
takes value `1` if `σ i ∈ S h` and `0` otherwise. -/
def reprMatrix {m n : ℕ} (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (h : Fin m) : ℕ :=
  if σ i ∈ S h then 1 else 0

/-- Definitional unfolding lemma for `reprMatrix`. -/
theorem reprMatrix_def {m n : ℕ} (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (h : Fin m) :
    reprMatrix S σ i h = if σ i ∈ S h then 1 else 0 := rfl

@[simp]
theorem reprMatrix_eq_one_iff {m n : ℕ} (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (h : Fin m) : reprMatrix S σ i h = 1 ↔ σ i ∈ S h := by
  rw [reprMatrix_def]
  split_ifs with hs <;> simp [hs]

@[simp]
theorem reprMatrix_eq_zero_iff {m n : ℕ} (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (h : Fin m) : reprMatrix S σ i h = 0 ↔ σ i ∉ S h := by
  rw [reprMatrix_def]
  split_ifs with hs <;> simp [hs]

/-- Every entry of `reprMatrix` is either `0` or `1`. -/
theorem reprMatrix_eq_zero_or_one {m n : ℕ} (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (h : Fin m) : reprMatrix S σ i h = 0 ∨ reprMatrix S σ i h = 1 := by
  rw [reprMatrix_def]
  split_ifs <;> simp

/-- Every entry of `reprMatrix` is at most `1`. -/
theorem reprMatrix_le_one {m n : ℕ} (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (h : Fin m) : reprMatrix S σ i h ≤ 1 := by
  rcases reprMatrix_eq_zero_or_one S σ i h with h0 | h1 <;> omega

/-- Two-column sum in `reprMatrix` equals `1` iff exactly one column has `1` on row `i`. -/
theorem reprMatrix_add_eq_one_iff {m n : ℕ} (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (h l : Fin m) :
    reprMatrix S σ i h + reprMatrix S σ i l = 1 ↔
      (σ i ∈ S h ∧ σ i ∉ S l) ∨ (σ i ∉ S h ∧ σ i ∈ S l) := by
  simp only [reprMatrix_def]
  split_ifs <;> simp_all

/-- Two-column sum in `reprMatrix` equals `2` iff both columns have `1` on row `i`. -/
theorem reprMatrix_add_eq_two_iff {m n : ℕ} (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (h l : Fin m) :
    reprMatrix S σ i h + reprMatrix S σ i l = 2 ↔ σ i ∈ S h ∧ σ i ∈ S l := by
  simp only [reprMatrix_def]
  split_ifs <;> simp_all

/-- Two-column sum in `reprMatrix` is at least `1` iff at least one column has `1` on row `i`. -/
theorem one_le_reprMatrix_add_iff {m n : ℕ} (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (h l : Fin m) :
    1 ≤ reprMatrix S σ i h + reprMatrix S σ i l ↔ σ i ∈ S h ∨ σ i ∈ S l := by
  simp only [reprMatrix_def]
  split_ifs <;> simp_all

/-- Set of row indices `i : Fin n` corresponding to elements of `S` under permutation `σ`. -/
def gammaSet {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ σ i ∈ S

/-- Definitional unfolding lemma for `gammaSet`. -/
theorem gammaSet_def {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    gammaSet S σ = Finset.univ.filter fun i ↦ σ i ∈ S := rfl

@[simp]
theorem mem_gammaSet {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ gammaSet S σ ↔ σ i ∈ S := by
  simp [gammaSet_def]

/-- `gammaSet S σ` is the image of `S` under `σ.symm`. -/
theorem gammaSet_eq_map_symm {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    gammaSet S σ = S.map σ.symm.toEmbedding := by
  ext i
  simp only [mem_gammaSet, Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨fun hi ↦ ⟨σ i, hi, σ.symm_apply_apply i⟩, fun ⟨x, hx, h⟩ ↦ h ▸ by simpa using hx⟩

@[simp]
theorem card_gammaSet {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    #(gammaSet S σ) = #S := by
  rw [gammaSet_eq_map_symm, Finset.card_map]

@[simp]
theorem gammaSet_empty {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    gammaSet (∅ : Finset (Fin n)) σ = ∅ := by
  ext i; simp

@[simp]
theorem gammaSet_nonempty_iff {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    (gammaSet S σ).Nonempty ↔ S.Nonempty := by
  simp [gammaSet_eq_map_symm]

@[simp]
theorem gammaSet_one {n : ℕ} (S : Finset (Fin n)) :
    gammaSet S (1 : Equiv.Perm (Fin n)) = S := by
  ext i; simp

@[simp]
theorem gammaSet_union {n : ℕ} (S₁ S₂ : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    gammaSet (S₁ ∪ S₂) σ = gammaSet S₁ σ ∪ gammaSet S₂ σ := by
  ext i; simp

@[simp]
theorem gammaSet_inter {n : ℕ} (S₁ S₂ : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    gammaSet (S₁ ∩ S₂) σ = gammaSet S₁ σ ∩ gammaSet S₂ σ := by
  ext i; simp

@[simp]
theorem gammaSet_sdiff {n : ℕ} (S₁ S₂ : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    gammaSet (S₁ \ S₂) σ = gammaSet S₁ σ \ gammaSet S₂ σ := by
  ext i; simp

/-- Composition of row permutations for `gammaSet`. -/
theorem gammaSet_mul {n : ℕ} (S : Finset (Fin n)) (σ τ : Equiv.Perm (Fin n)) :
    gammaSet S (σ * τ) = gammaSet (gammaSet S σ) τ := by
  ext i; simp [Equiv.Perm.mul_apply]

/-- `gammaSet (S h) σ` coincides with the rows having `1` in column `h` of `reprMatrix`. -/
theorem gammaSet_eq_filter_reprMatrix {m n : ℕ} (S : Fin m → Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (h : Fin m) :
    gammaSet (S h) σ = Finset.univ.filter fun i ↦ reprMatrix S σ i h = 1 := by
  ext i; simp

/-- Partition of `gammaSet S₁ σ` into intersection rows and left-difference rows. -/
theorem gammaSet_eq_inter_union_sdiff_left {n : ℕ} (S₁ S₂ : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    gammaSet S₁ σ = gammaSet (S₁ ∩ S₂) σ ∪ gammaSet (S₁ \ S₂) σ := by
  ext i; simp only [mem_gammaSet, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

/-- Disjointness of intersection rows and left-difference rows in `gammaSet`. -/
theorem disjoint_gammaSet_inter_sdiff_left {n : ℕ} (S₁ S₂ : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    Disjoint (gammaSet (S₁ ∩ S₂) σ) (gammaSet (S₁ \ S₂) σ) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  simp only [mem_gammaSet, Finset.mem_inter, Finset.mem_sdiff] at hi1 hi2
  exact hi2.2 hi1.2

/-- Partition of `gammaSet S₂ σ` into intersection rows and right-difference rows. -/
theorem gammaSet_eq_inter_union_sdiff_right {n : ℕ} (S₁ S₂ : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    gammaSet S₂ σ = gammaSet (S₁ ∩ S₂) σ ∪ gammaSet (S₂ \ S₁) σ := by
  ext i; simp only [mem_gammaSet, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

/-- Disjointness of intersection rows and right-difference rows in `gammaSet`. -/
theorem disjoint_gammaSet_inter_sdiff_right {n : ℕ} (S₁ S₂ : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    Disjoint (gammaSet (S₁ ∩ S₂) σ) (gammaSet (S₂ \ S₁) σ) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  simp only [mem_gammaSet, Finset.mem_inter, Finset.mem_sdiff] at hi1 hi2
  exact hi2.2 hi1.1

/-- Disjointness of left-difference and right-difference rows in `gammaSet`. -/
theorem disjoint_gammaSet_sdiff_left_right {n : ℕ} (S₁ S₂ : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    Disjoint (gammaSet (S₁ \ S₂) σ) (gammaSet (S₂ \ S₁) σ) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  simp only [mem_gammaSet, Finset.mem_sdiff] at hi1 hi2
  exact hi2.2 hi1.1

/-- Disjointness of intersection rows and symmetric-difference rows in `gammaSet`. -/
theorem disjoint_gammaSet_inter_symmDiff {n : ℕ} (S₁ S₂ : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    Disjoint (gammaSet (S₁ ∩ S₂) σ) (gammaSet ((S₁ \ S₂) ∪ (S₂ \ S₁)) σ) := by
  rw [gammaSet_union]
  exact Finset.disjoint_union_right.mpr
    ⟨disjoint_gammaSet_inter_sdiff_left S₁ S₂ σ, disjoint_gammaSet_inter_sdiff_right S₁ S₂ σ⟩

/-- Union cardinality expressed as the count of rows in `reprMatrix` with sum at least `1`. -/
theorem card_union_eq_card_filter_one_le_reprMatrix_add {m n : ℕ} (S : Fin m → Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (h l : Fin m) :
    #(S h ∪ S l) =
      #(Finset.univ.filter fun i : Fin n ↦ 1 ≤ reprMatrix S σ i h + reprMatrix S σ i l) := by
  rw [← card_gammaSet (S h ∪ S l) σ]
  congr 1; ext i; simp [one_le_reprMatrix_add_iff]

/-- Union cardinality expressed as the count of rows where sum is `1` or both entries are `1`. -/
theorem card_union_eq_card_filter_reprMatrix_or {m n : ℕ} (S : Fin m → Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (h l : Fin m) :
    #(S h ∪ S l) =
      #(Finset.univ.filter fun i : Fin n ↦
        reprMatrix S σ i h + reprMatrix S σ i l = 1 ∨
          (reprMatrix S σ i h = 1 ∧ reprMatrix S σ i l = 1)) := by
  rw [card_union_eq_card_filter_one_le_reprMatrix_add S σ h l]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_le_reprMatrix_add_iff,
    reprMatrix_add_eq_one_iff, reprMatrix_eq_one_iff]
  tauto

/-- Union cardinality expressed as the sum of counts for row sums `1` and `2`. -/
theorem card_union_eq_card_add_eq_one_add_card_add_eq_two {m n : ℕ} (S : Fin m → Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (h l : Fin m) :
    #(S h ∪ S l) =
      #(Finset.univ.filter fun i : Fin n ↦ reprMatrix S σ i h + reprMatrix S σ i l = 1) +
      #(Finset.univ.filter fun i : Fin n ↦ reprMatrix S σ i h + reprMatrix S σ i l = 2) := by
  rw [card_union_eq_card_filter_one_le_reprMatrix_add S σ h l]
  have hpart :
      (Finset.univ.filter fun i : Fin n ↦ 1 ≤ reprMatrix S σ i h + reprMatrix S σ i l) =
        (Finset.univ.filter fun i : Fin n ↦ reprMatrix S σ i h + reprMatrix S σ i l = 1) ∪
        (Finset.univ.filter fun i : Fin n ↦ reprMatrix S σ i h + reprMatrix S σ i l = 2) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have h1 := reprMatrix_le_one S σ i h
    have h2 := reprMatrix_le_one S σ i l
    omega
  have hdisj :
      Disjoint
        (Finset.univ.filter fun i : Fin n ↦ reprMatrix S σ i h + reprMatrix S σ i l = 1)
        (Finset.univ.filter fun i : Fin n ↦ reprMatrix S σ i h + reprMatrix S σ i l = 2) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]

/-- Intersection cardinality expressed as the count of rows where both columns equal `1`. -/
theorem card_inter_eq_card_filter_reprMatrix {m n : ℕ} (S : Fin m → Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (h l : Fin m) :
    #(S h ∩ S l) =
      #(Finset.univ.filter fun i : Fin n ↦ reprMatrix S σ i h = 1 ∧ reprMatrix S σ i l = 1) := by
  rw [← card_gammaSet (S h ∩ S l) σ]
  congr 1; ext i; simp

/-- Intersection cardinality expressed as the count of rows where the two-column sum equals `2`. -/
theorem card_inter_eq_card_filter_reprMatrix_add_eq_two {m n : ℕ} (S : Fin m → Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (h l : Fin m) :
    #(S h ∩ S l) =
      #(Finset.univ.filter fun i : Fin n ↦ reprMatrix S σ i h + reprMatrix S σ i l = 2) := by
  rw [card_inter_eq_card_filter_reprMatrix S σ h l]
  congr 1; ext i; simp [reprMatrix_add_eq_two_iff]

/-- First representation-matrix expression for `jaccardSim` using disjoint counts for
`sum = 1` and `both = 1`. -/
theorem jaccardSim_eq_reprMatrix_a {m n : ℕ} (S : Fin m → Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (h l : Fin m) :
    jaccardSim (S h) (S l) =
      (#(Finset.univ.filter fun i : Fin n ↦
        reprMatrix S σ i h = 1 ∧ reprMatrix S σ i l = 1) : ℝ) /
      ((#(Finset.univ.filter fun i : Fin n ↦ reprMatrix S σ i h + reprMatrix S σ i l = 1) : ℝ) +
       (#(Finset.univ.filter fun i : Fin n ↦
         reprMatrix S σ i h = 1 ∧ reprMatrix S σ i l = 1) : ℝ)) := by
  rw [jaccardSim_def, card_inter_eq_card_filter_reprMatrix S σ h l,
    card_union_eq_card_add_eq_one_add_card_add_eq_two S σ h l,
    ← card_inter_eq_card_filter_reprMatrix_add_eq_two S σ h l,
    card_inter_eq_card_filter_reprMatrix S σ h l]
  push_cast; rfl

/-- Disjunction form of the first representation-matrix expression for `jaccardSim`. -/
theorem jaccardSim_eq_reprMatrix_a' {m n : ℕ} (S : Fin m → Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (h l : Fin m) :
    jaccardSim (S h) (S l) =
      (#(Finset.univ.filter fun i : Fin n ↦
        reprMatrix S σ i h = 1 ∧ reprMatrix S σ i l = 1) : ℝ) /
      #(Finset.univ.filter fun i : Fin n ↦
        reprMatrix S σ i h + reprMatrix S σ i l = 1 ∨
          (reprMatrix S σ i h = 1 ∧ reprMatrix S σ i l = 1)) := by
  rw [jaccardSim_def, card_inter_eq_card_filter_reprMatrix S σ h l,
    card_union_eq_card_filter_reprMatrix_or S σ h l]

/-- Second representation-matrix expression for `jaccardSim` using counts of rows summing to
`1` and `2`. -/
theorem jaccardSim_eq_reprMatrix_b {m n : ℕ} (S : Fin m → Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (h l : Fin m) :
    jaccardSim (S h) (S l) =
      (#(Finset.univ.filter fun i : Fin n ↦
        reprMatrix S σ i h + reprMatrix S σ i l = 2) : ℝ) /
      ((#(Finset.univ.filter fun i : Fin n ↦ reprMatrix S σ i h + reprMatrix S σ i l = 1) : ℝ) +
       (#(Finset.univ.filter fun i : Fin n ↦
         reprMatrix S σ i h + reprMatrix S σ i l = 2) : ℝ)) := by
  rw [jaccardSim_def, card_inter_eq_card_filter_reprMatrix_add_eq_two S σ h l,
    card_union_eq_card_add_eq_one_add_card_add_eq_two S σ h l]
  push_cast; rfl

/-- Inequality form of the second representation-matrix expression for `jaccardSim`. -/
theorem jaccardSim_eq_reprMatrix_b' {m n : ℕ} (S : Fin m → Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (h l : Fin m) :
    jaccardSim (S h) (S l) =
      (#(Finset.univ.filter fun i : Fin n ↦
        reprMatrix S σ i h + reprMatrix S σ i l = 2) : ℝ) /
      #(Finset.univ.filter fun i : Fin n ↦ 1 ≤ reprMatrix S σ i h + reprMatrix S σ i l) := by
  rw [jaccardSim_def, card_inter_eq_card_filter_reprMatrix_add_eq_two S σ h l,
    card_union_eq_card_filter_one_le_reprMatrix_add S σ h l]

end BinaryMatrix

section AffineHash

/-- Positive-remainder modulo `n` on `ℕ`: returns `a % n` when nonzero, and `n` when `a % n = 0`. -/
def posModNat (n a : ℕ) : ℕ :=
  if a % n = 0 then n else a % n

/-- Definitional unfolding lemma for `posModNat`. -/
theorem posModNat_def (n a : ℕ) :
    posModNat n a = if a % n = 0 then n else a % n := rfl

/-- For `0 < n`, `posModNat n a` is at least `1`. -/
theorem one_le_posModNat {n : ℕ} (hn : 0 < n) (a : ℕ) : 1 ≤ posModNat n a := by
  rw [posModNat_def]
  split_ifs with h
  · exact hn
  · exact Nat.pos_of_ne_zero h

/-- For `0 < n`, `posModNat n a` is at most `n`. -/
theorem posModNat_le {n : ℕ} (hn : 0 < n) (a : ℕ) : posModNat n a ≤ n := by
  rw [posModNat_def]
  split_ifs
  · exact le_rfl
  · exact (Nat.mod_lt a hn).le

/-- For `0 < n`, `posModNat n a` lies in `Finset.Icc 1 n`. -/
theorem posModNat_mem_Icc {n : ℕ} (hn : 0 < n) (a : ℕ) : posModNat n a ∈ Finset.Icc 1 n :=
  Finset.mem_Icc.mpr ⟨one_le_posModNat hn a, posModNat_le hn a⟩

/-- For `0 < n`, `posModNat n a = n` if and only if `n ∣ a`. -/
theorem posModNat_eq_n_iff {n : ℕ} (hn : 0 < n) (a : ℕ) : posModNat n a = n ↔ n ∣ a := by
  rw [posModNat_def, Nat.dvd_iff_mod_eq_zero]
  split_ifs with h
  · simp [h]
  · have hlt : a % n < n := Nat.mod_lt a hn; omega

/-- `posModNat n a` has the same remainder mod `n` as `a`. -/
theorem posModNat_mod (n a : ℕ) : posModNat n a % n = a % n := by
  rw [posModNat_def]
  split_ifs with h
  · simp [h]
  · rw [Nat.mod_mod]

/-- `posModNat n a` is congruent to `a` modulo `n`. -/
theorem posModNat_modEq (n a : ℕ) : posModNat n a ≡ a [MOD n] :=
  posModNat_mod n a

/-- `posModNat n a = posModNat n b` iff `a ≡ b [MOD n]`. -/
theorem posModNat_eq_iff (n a b : ℕ) :
    posModNat n a = posModNat n b ↔ a ≡ b [MOD n] := by
  constructor
  · intro h
    simpa [Nat.ModEq, posModNat_mod] using congrArg (· % n) h
  · intro h
    have hmod : a % n = b % n := h
    rw [posModNat_def, posModNat_def, hmod]

/-- If `1 ≤ a ≤ n`, then `posModNat n a = a`. -/
theorem posModNat_of_mem_Icc {n a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) : posModNat n a = a := by
  rw [posModNat_def]
  rcases eq_or_lt_of_le han with rfl | hlt
  · simp
  · rw [Nat.mod_eq_of_lt hlt]
    split_ifs <;> omega

/-- Positive-remainder modulo `n` on `ℤ`: returns `n` when `n ∣ a`, and `(a % n).toNat`
otherwise. -/
def posModInt (n : ℕ) (a : ℤ) : ℕ :=
  if a % (n : ℤ) = 0 then n else (a % (n : ℤ)).toNat

/-- Definitional unfolding lemma for `posModInt`. -/
theorem posModInt_def (n : ℕ) (a : ℤ) :
    posModInt n a = if a % (n : ℤ) = 0 then n else (a % (n : ℤ)).toNat := rfl

@[simp]
theorem posModInt_natCast (n a : ℕ) : posModInt n (a : ℤ) = posModNat n a := by
  rw [posModInt_def, posModNat_def]
  norm_cast

/-- For `0 < n`, `posModInt n a` is at least `1`. -/
theorem one_le_posModInt {n : ℕ} (hn : 0 < n) (a : ℤ) : 1 ≤ posModInt n a := by
  rw [posModInt_def]
  split_ifs with h
  · exact hn
  · have hnn : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a (by exact_mod_cast hn.ne')
    omega

/-- For `0 < n`, `posModInt n a` is at most `n`. -/
theorem posModInt_le {n : ℕ} (hn : 0 < n) (a : ℤ) : posModInt n a ≤ n := by
  rw [posModInt_def]
  split_ifs
  · exact le_rfl
  · have hlt : a % (n : ℤ) < n := Int.emod_lt_of_pos a (by exact_mod_cast hn)
    omega

/-- For `0 < n`, `posModInt n a` lies in `Finset.Icc 1 n`. -/
theorem posModInt_mem_Icc {n : ℕ} (hn : 0 < n) (a : ℤ) : posModInt n a ∈ Finset.Icc 1 n :=
  Finset.mem_Icc.mpr ⟨one_le_posModInt hn a, posModInt_le hn a⟩

/-- For `0 < n`, `posModInt n a = n` if and only if `(n : ℤ) ∣ a`. -/
theorem posModInt_eq_n_iff {n : ℕ} (hn : 0 < n) (a : ℤ) : posModInt n a = n ↔ (n : ℤ) ∣ a := by
  rw [posModInt_def, Int.dvd_iff_emod_eq_zero]
  split_ifs with h
  · simp [h]
  · have hlt : a % (n : ℤ) < n := Int.emod_lt_of_pos a (by exact_mod_cast hn)
    omega

/-- For `0 < n`, `(posModInt n a : ℤ) % n = a % n`. -/
theorem intCast_posModInt_mod {n : ℕ} (hn : 0 < n) (a : ℤ) : (posModInt n a : ℤ) % n = a % n := by
  rw [posModInt_def]
  split_ifs with h
  · simp [h]
  · have hnn : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a (by exact_mod_cast hn.ne')
    have hlt : a % (n : ℤ) < n := Int.emod_lt_of_pos a (by exact_mod_cast hn)
    rw [Int.toNat_of_nonneg hnn, Int.emod_eq_of_lt hnn hlt]

/-- For `0 < n`, `(posModInt n a : ℤ) ≡ a [ZMOD n]`. -/
theorem posModInt_modEq {n : ℕ} (hn : 0 < n) (a : ℤ) : (posModInt n a : ℤ) ≡ a [ZMOD n] :=
  intCast_posModInt_mod hn a

/-- Affine hash function `x * i + y` under positive-remainder mod `n` on `ℕ`. -/
def affineHash (n x y i : ℕ) : ℕ :=
  posModNat n (x * i + y)

/-- Definitional unfolding lemma for `affineHash`. -/
theorem affineHash_def (n x y i : ℕ) :
    affineHash n x y i = posModNat n (x * i + y) := rfl

/-- One-based affine hash on `i : Fin n`, evaluating `affineHash n x y (i.1 + 1)`. -/
def affineHash1 (n x y : ℕ) (i : Fin n) : ℕ :=
  posModNat n (x * (i.1 + 1) + y)

/-- Definitional unfolding lemma for `affineHash1`. -/
theorem affineHash1_def (n x y : ℕ) (i : Fin n) :
    affineHash1 n x y i = posModNat n (x * (i.1 + 1) + y) := rfl

/-- Relationship between `affineHash1` and `affineHash`. -/
theorem affineHash1_eq_affineHash (n x y : ℕ) (i : Fin n) :
    affineHash1 n x y i = affineHash n x y (i.1 + 1) := rfl

/-- Integer-coefficient affine hash `x * i + y` under positive-remainder mod `n`. -/
def affineHashInt (n : ℕ) (x y : ℤ) (i : ℕ) : ℕ :=
  posModInt n (x * i + y)

/-- Definitional unfolding lemma for `affineHashInt`. -/
theorem affineHashInt_def (n : ℕ) (x y : ℤ) (i : ℕ) :
    affineHashInt n x y i = posModInt n (x * i + y) := rfl

@[simp]
theorem affineHashInt_natCast (n x y i : ℕ) :
    affineHashInt n (x : ℤ) (y : ℤ) i = affineHash n x y i := by
  rw [affineHashInt_def, affineHash_def, ← posModInt_natCast, Nat.cast_add, Nat.cast_mul]

/-- For `0 < n`, `affineHash n x y i ∈ Finset.Icc 1 n`. -/
theorem affineHash_mem_Icc {n : ℕ} (hn : 0 < n) (x y i : ℕ) :
    affineHash n x y i ∈ Finset.Icc 1 n :=
  posModNat_mem_Icc hn (x * i + y)

/-- For `0 < n`, `affineHash1 n x y i ∈ Finset.Icc 1 n`. -/
theorem affineHash1_mem_Icc {n : ℕ} (hn : 0 < n) (x y : ℕ) (i : Fin n) :
    affineHash1 n x y i ∈ Finset.Icc 1 n :=
  posModNat_mem_Icc hn (x * (i.1 + 1) + y)

/-- For `0 < n`, `affineHashInt n x y i ∈ Finset.Icc 1 n`. -/
theorem affineHashInt_mem_Icc {n : ℕ} (hn : 0 < n) (x y : ℤ) (i : ℕ) :
    affineHashInt n x y i ∈ Finset.Icc 1 n :=
  posModInt_mem_Icc hn (x * i + y)

end AffineHash

section MinHashAndMarkov

/-- Minimum of `f` over a finite row set `Γ ⊆ Fin n`, defaulting to `topVal` when `Γ = ∅`. -/
def minHashVal {n : ℕ} (topVal : ℕ) (f : Fin n → ℕ) (Γ : Finset (Fin n)) : ℕ :=
  if h : Γ.Nonempty then Γ.inf' h f else topVal

/-- Definitional unfolding lemma for `minHashVal`. -/
theorem minHashVal_def {n : ℕ} (topVal : ℕ) (f : Fin n → ℕ) (Γ : Finset (Fin n)) :
    minHashVal topVal f Γ = if h : Γ.Nonempty then Γ.inf' h f else topVal := rfl

@[simp]
theorem minHashVal_empty {n : ℕ} (topVal : ℕ) (f : Fin n → ℕ) :
    minHashVal topVal f ∅ = topVal := by simp [minHashVal_def]

/-- When `Γ` is nonempty, `minHashVal topVal f Γ` equals `Γ.inf' h f`. -/
theorem minHashVal_of_nonempty {n : ℕ} (topVal : ℕ) (f : Fin n → ℕ) {Γ : Finset (Fin n)}
    (h : Γ.Nonempty) : minHashVal topVal f Γ = Γ.inf' h f := by simp [minHashVal_def, h]

@[simp]
theorem minHashVal_singleton {n : ℕ} (topVal : ℕ) (f : Fin n → ℕ) (i : Fin n) :
    minHashVal topVal f {i} = f i := by simp [minHashVal_def]

/-- `minHashVal topVal f Γ` is bounded above by `f i` for every `i ∈ Γ`. -/
theorem minHashVal_le_of_mem {n : ℕ} (topVal : ℕ) (f : Fin n → ℕ) {Γ : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ Γ) : minHashVal topVal f Γ ≤ f i := by
  rw [minHashVal_of_nonempty topVal f ⟨i, hi⟩]
  exact Finset.inf'_le f hi

/-- When `Γ` is nonempty, `minHashVal topVal f Γ` is attained at some `i ∈ Γ`. -/
theorem exists_mem_eq_minHashVal {n : ℕ} (topVal : ℕ) (f : Fin n → ℕ) {Γ : Finset (Fin n)}
    (h : Γ.Nonempty) : ∃ i ∈ Γ, f i = minHashVal topVal f Γ := by
  rw [minHashVal_of_nonempty topVal f h]
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' h f
  exact ⟨i, hi, heq.symm⟩

/-- If `∀ i ∈ Γ, f i ≤ topVal`, then `minHashVal topVal f Γ ≤ topVal`. -/
theorem minHashVal_le_topVal {n : ℕ} (topVal : ℕ) (f : Fin n → ℕ) {Γ : Finset (Fin n)}
    (hf : ∀ i ∈ Γ, f i ≤ topVal) : minHashVal topVal f Γ ≤ topVal := by
  by_cases h : Γ.Nonempty
  · obtain ⟨i, hi, heq⟩ := exists_mem_eq_minHashVal topVal f h
    exact heq ▸ hf i hi
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, minHashVal_empty]

/-- If `Γ` is nonempty and `∀ i ∈ Γ, f i < topVal`, then `minHashVal topVal f Γ < topVal`. -/
theorem minHashVal_lt_topVal {n : ℕ} (topVal : ℕ) (f : Fin n → ℕ) {Γ : Finset (Fin n)}
    (h : Γ.Nonempty) (hf : ∀ i ∈ Γ, f i < topVal) : minHashVal topVal f Γ < topVal := by
  obtain ⟨i, hi, heq⟩ := exists_mem_eq_minHashVal topVal f h
  exact heq ▸ hf i hi

/-- `Finset.fold min topVal f Γ` coincides with `minHashVal topVal f Γ` whenever every element
of `Γ` has `f i ≤ topVal`. -/
theorem fold_min_eq_minHashVal {n : ℕ} (topVal : ℕ) (f : Fin n → ℕ) {Γ : Finset (Fin n)}
    (hf : ∀ i ∈ Γ, f i ≤ topVal) :
    Γ.fold min topVal f = minHashVal topVal f Γ := by
  induction Γ using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, f i ≤ topVal := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa : f a ≤ topVal := hf a (Finset.mem_insert_self a s)
    rw [Finset.fold_insert ha, ih hfs]
    by_cases hs : s.Nonempty
    · rw [minHashVal_of_nonempty topVal f (Finset.insert_nonempty a s),
        minHashVal_of_nonempty topVal f hs, Finset.inf'_insert]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, minHashVal_empty, min_eq_left hfa,
        minHashVal_def]
      simp

/-- `minHashVal` distributes over finite unions when all values are at most `topVal`. -/
theorem minHashVal_union {n : ℕ} (topVal : ℕ) (f : Fin n → ℕ) {Γ₁ Γ₂ : Finset (Fin n)}
    (hf : ∀ i ∈ Γ₁ ∪ Γ₂, f i ≤ topVal) :
    minHashVal topVal f (Γ₁ ∪ Γ₂) = min (minHashVal topVal f Γ₁) (minHashVal topVal f Γ₂) := by
  by_cases h1 : Γ₁.Nonempty <;> by_cases h2 : Γ₂.Nonempty
  · rw [minHashVal_of_nonempty topVal f (h1.mono Finset.subset_union_left),
      minHashVal_of_nonempty topVal f h1, minHashVal_of_nonempty topVal f h2, Finset.inf'_union]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h2, Finset.union_empty, minHashVal_empty]
    exact (min_eq_left (minHashVal_le_topVal topVal f fun i hi ↦
      hf i (Finset.mem_union_left _ hi))).symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.empty_union, minHashVal_empty]
    exact (min_eq_right (minHashVal_le_topVal topVal f fun i hi ↦
      hf i (Finset.mem_union_right _ hi))).symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.not_nonempty_iff_eq_empty.mp h2,
      Finset.union_empty, minHashVal_empty, min_self]

/-- Left minimum decomposition `U_ℓ = min (min_{I₂} Z, min_{I₁} Z)` under row permutation `σ`. -/
theorem minHashVal_gammaSet_partition_left {n : ℕ} (topVal : ℕ) (f : Fin n → ℕ)
    (S₁ S₂ : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hf : ∀ i ∈ gammaSet S₁ σ, f i ≤ topVal) :
    minHashVal topVal f (gammaSet S₁ σ) =
      min (minHashVal topVal f (gammaSet (S₁ ∩ S₂) σ))
          (minHashVal topVal f (gammaSet (S₁ \ S₂) σ)) := by
  rw [gammaSet_eq_inter_union_sdiff_left S₁ S₂ σ] at hf ⊢
  exact minHashVal_union topVal f hf

/-- Right minimum decomposition `U_{ℓ'} = min (min_{I₂} Z, min_{I₃} Z)` under row permutation
`σ`. -/
theorem minHashVal_gammaSet_partition_right {n : ℕ} (topVal : ℕ) (f : Fin n → ℕ)
    (S₁ S₂ : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hf : ∀ i ∈ gammaSet S₂ σ, f i ≤ topVal) :
    minHashVal topVal f (gammaSet S₂ σ) =
      min (minHashVal topVal f (gammaSet (S₁ ∩ S₂) σ))
          (minHashVal topVal f (gammaSet (S₂ \ S₁) σ)) := by
  rw [gammaSet_eq_inter_union_sdiff_right S₁ S₂ σ] at hf ⊢
  exact minHashVal_union topVal f hf

private lemma min_eq_min_iff_lt_min {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b = c → a < b) : min a b = min a c ↔ a < min b c := by
  omega

private lemma minHashVal_ne_of_disjoint_inj {n : ℕ} (topVal : ℕ) (f : Fin n → ℕ)
    {A B : Finset (Fin n)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hinj : ∀ i ∈ A, ∀ j ∈ B, f i ≠ f j) :
    minHashVal topVal f A ≠ minHashVal topVal f B := by
  obtain ⟨i, hi, hei⟩ := exists_mem_eq_minHashVal topVal f hA
  obtain ⟨j, hj, hej⟩ := exists_mem_eq_minHashVal topVal f hB
  rw [← hei, ← hej]
  exact hinj i hi j hj

/-- When `f` is injective on `gammaSet (S₁ ∪ S₂) σ` with values strictly below `topVal` and
`(S₁ ∪ S₂).Nonempty`, the two MinHash values agree if and only if the minimum over the
intersection rows is strictly less than the minimum over the symmetric-difference rows. -/
theorem minHashVal_eq_iff_min_inter_lt_min_symmDiff {n : ℕ} (topVal : ℕ) (f : Fin n → ℕ)
    (S₁ S₂ : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hne : (S₁ ∪ S₂).Nonempty)
    (hlt : ∀ i ∈ gammaSet (S₁ ∪ S₂) σ, f i < topVal)
    (hinj : Set.InjOn f (gammaSet (S₁ ∪ S₂) σ)) :
    minHashVal topVal f (gammaSet S₁ σ) = minHashVal topVal f (gammaSet S₂ σ) ↔
      minHashVal topVal f (gammaSet (S₁ ∩ S₂) σ) <
        minHashVal topVal f (gammaSet ((S₁ \ S₂) ∪ (S₂ \ S₁)) σ) := by
  set I₂ := gammaSet (S₁ ∩ S₂) σ
  set I₁ := gammaSet (S₁ \ S₂) σ
  set I₃ := gammaSet (S₂ \ S₁) σ
  have hle_all : ∀ i ∈ gammaSet (S₁ ∪ S₂) σ, f i ≤ topVal := fun i hi ↦ (hlt i hi).le
  have hsubI₂ : I₂ ⊆ gammaSet (S₁ ∪ S₂) σ := fun i hi ↦ by
    simp only [I₂, mem_gammaSet, Finset.mem_inter, Finset.mem_union] at hi ⊢; exact Or.inl hi.1
  have hsubI₁ : I₁ ⊆ gammaSet (S₁ ∪ S₂) σ := fun i hi ↦ by
    simp only [I₁, mem_gammaSet, Finset.mem_sdiff, Finset.mem_union] at hi ⊢; exact Or.inl hi.1
  have hsubI₃ : I₃ ⊆ gammaSet (S₁ ∪ S₂) σ := fun i hi ↦ by
    simp only [I₃, mem_gammaSet, Finset.mem_sdiff, Finset.mem_union] at hi ⊢; exact Or.inr hi.1
  have hL := minHashVal_gammaSet_partition_left topVal f S₁ S₂ σ
    fun i hi ↦ hle_all i (by rw [gammaSet_union]; exact Finset.mem_union_left _ hi)
  have hR := minHashVal_gammaSet_partition_right topVal f S₁ S₂ σ
    fun i hi ↦ hle_all i (by rw [gammaSet_union]; exact Finset.mem_union_right _ hi)
  have hD : minHashVal topVal f (gammaSet ((S₁ \ S₂) ∪ (S₂ \ S₁)) σ) =
      min (minHashVal topVal f I₁) (minHashVal topVal f I₃) := by
    rw [gammaSet_union]
    exact minHashVal_union topVal f fun i hi ↦ by
      rcases Finset.mem_union.mp hi with hi₁ | hi₃
      · exact hle_all i (hsubI₁ hi₁)
      · exact hle_all i (hsubI₃ hi₃)
  rw [hL, hR, hD]
  change min (minHashVal topVal f I₂) (minHashVal topVal f I₁) =
      min (minHashVal topVal f I₂) (minHashVal topVal f I₃) ↔
    minHashVal topVal f I₂ < min (minHashVal topVal f I₁) (minHashVal topVal f I₃)
  have hne_pair : ∀ {A B : Finset (Fin n)}, A ⊆ gammaSet (S₁ ∪ S₂) σ →
      B ⊆ gammaSet (S₁ ∪ S₂) σ → Disjoint A B → A.Nonempty → B.Nonempty →
      minHashVal topVal f A ≠ minHashVal topVal f B := by
    intro A B hA hB hdisj hAne hBne
    exact minHashVal_ne_of_disjoint_inj topVal f hAne hBne fun i hi j hj heq ↦
      Finset.disjoint_left.mp hdisj hi (hinj (hA hi) (hB hj) heq ▸ hj)
  have hne_side : ∀ {A : Finset (Fin n)}, A ⊆ gammaSet (S₁ ∪ S₂) σ → I₂.Nonempty →
      Disjoint I₂ A → minHashVal topVal f I₂ ≠ minHashVal topVal f A := by
    intro A hA hI₂ hdisj
    by_cases hAne : A.Nonempty
    · exact hne_pair hsubI₂ hA hdisj hI₂ hAne
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, minHashVal_empty]
      exact (minHashVal_lt_topVal topVal f hI₂ fun i hi ↦ hlt i (hsubI₂ hi)).ne
  by_cases hI₂ : I₂.Nonempty
  · have hbc : minHashVal topVal f I₁ = minHashVal topVal f I₃ →
        minHashVal topVal f I₂ < minHashVal topVal f I₁ := by
      intro heq
      have hm₂_lt : minHashVal topVal f I₂ < topVal :=
        minHashVal_lt_topVal topVal f hI₂ fun i hi ↦ hlt i (hsubI₂ hi)
      by_cases hI₁ : I₁.Nonempty <;> by_cases hI₃ : I₃.Nonempty
      · exact absurd heq
          (hne_pair hsubI₁ hsubI₃ (disjoint_gammaSet_sdiff_left_right S₁ S₂ σ) hI₁ hI₃)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hI₃, minHashVal_empty] at heq
        rw [heq]; exact hm₂_lt
      · rw [Finset.not_nonempty_iff_eq_empty.mp hI₁, minHashVal_empty]; exact hm₂_lt
      · rw [Finset.not_nonempty_iff_eq_empty.mp hI₁, minHashVal_empty]; exact hm₂_lt
    exact min_eq_min_iff_lt_min
      (hne_side hsubI₁ hI₂ (disjoint_gammaSet_inter_sdiff_left S₁ S₂ σ))
      (hne_side hsubI₃ hI₂ (disjoint_gammaSet_inter_sdiff_right S₁ S₂ σ)) hbc
  · have hI₂_empty : I₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI₂
    rw [hI₂_empty, minHashVal_empty]
    have h13 : I₁.Nonempty ∨ I₃.Nonempty := by
      rcases hne with ⟨x, hx⟩
      have hx' := Finset.mem_union.mp hx
      by_cases hx1 : x ∈ S₁ <;> by_cases hx2 : x ∈ S₂
      · exact absurd ⟨σ.symm x, by simp [I₂, hx1, hx2]⟩ hI₂
      · exact Or.inl ⟨σ.symm x, by simp [I₁, hx1, hx2]⟩
      · exact Or.inr ⟨σ.symm x, by simp [I₃, hx1, hx2]⟩
      · exact absurd hx' (by simp [hx1, hx2])
    have hm₁_le : minHashVal topVal f I₁ ≤ topVal :=
      minHashVal_le_topVal topVal f fun i hi ↦ hle_all i (hsubI₁ hi)
    have hm₃_le : minHashVal topVal f I₃ ≤ topVal :=
      minHashVal_le_topVal topVal f fun i hi ↦ hle_all i (hsubI₃ hi)
    rw [min_eq_right hm₁_le, min_eq_right hm₃_le]
    have hlt_min : min (minHashVal topVal f I₁) (minHashVal topVal f I₃) < topVal := by
      rcases h13 with h1 | h3
      · exact lt_of_le_of_lt (min_le_left _ _)
          (minHashVal_lt_topVal topVal f h1 fun i hi ↦ hlt i (hsubI₁ hi))
      · exact lt_of_le_of_lt (min_le_right _ _)
          (minHashVal_lt_topVal topVal f h3 fun i hi ↦ hlt i (hsubI₃ hi))
    have hne13 : minHashVal topVal f I₁ ≠ minHashVal topVal f I₃ := by
      by_cases h1 : I₁.Nonempty <;> by_cases h3 : I₃.Nonempty
      · exact hne_pair hsubI₁ hsubI₃ (disjoint_gammaSet_sdiff_left_right S₁ S₂ σ) h1 h3
      · rw [Finset.not_nonempty_iff_eq_empty.mp h3, minHashVal_empty]
        exact (minHashVal_lt_topVal topVal f h1 fun i hi ↦ hlt i (hsubI₁ hi)).ne
      · rw [Finset.not_nonempty_iff_eq_empty.mp h1, minHashVal_empty]
        exact (minHashVal_lt_topVal topVal f h3 fun i hi ↦ hlt i (hsubI₃ hi)).ne.symm
      · rcases h13 with h1' | h3' <;> [exact absurd h1' h1; exact absurd h3' h3]
    omega

/-- MinHash signature vector of subset `S` under hash family `Z` and row permutation `σ`. -/
def minHashSignature {k n : ℕ} (Z : Fin k → Fin n → ℕ) (topVal : ℕ)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : Fin k → ℕ :=
  fun α ↦ minHashVal topVal (Z α) (gammaSet S σ)

/-- Definitional unfolding lemma for `minHashSignature`. -/
theorem minHashSignature_def {k n : ℕ} (Z : Fin k → Fin n → ℕ) (topVal : ℕ)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    minHashSignature Z topVal S σ = fun α ↦ minHashVal topVal (Z α) (gammaSet S σ) := rfl

@[simp]
theorem minHashSignature_apply {k n : ℕ} (Z : Fin k → Fin n → ℕ) (topVal : ℕ)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (α : Fin k) :
    minHashSignature Z topVal S σ α = minHashVal topVal (Z α) (gammaSet S σ) := rfl

/-- When `S` is nonempty and `Z α` takes values in `1..n`, every entry of `minHashSignature`
lies in `1..n`. -/
theorem minHashSignature_mem_Icc {k n : ℕ} (Z : Fin k → Fin n → ℕ) (topVal : ℕ)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (hS : S.Nonempty)
    (hZ : ∀ α i, Z α i ∈ Finset.Icc 1 n) (α : Fin k) :
    minHashSignature Z topVal S σ α ∈ Finset.Icc 1 n := by
  have hΓ : (gammaSet S σ).Nonempty := (gammaSet_nonempty_iff S σ).mpr hS
  obtain ⟨i, _, heq⟩ := exists_mem_eq_minHashVal topVal (Z α) hΓ
  simpa [minHashSignature_apply, ← heq] using hZ α i

/-- Single-step Markov update at row index `r` for the column-filling algorithm:
keeps `u` unchanged if `r ≥ n` or `col ⟨r, h⟩ = false`, and updates `α ↦ min (u α) (Z α ⟨r, h⟩)`
when `col ⟨r, h⟩ = true`. -/
def markovStep {k n : ℕ} (Z : Fin k → Fin n → ℕ) (col : Fin n → Bool)
    (r : ℕ) (u : Fin k → ℕ) : Fin k → ℕ :=
  if h : r < n then
    fun α ↦ if col ⟨r, h⟩ then min (u α) (Z α ⟨r, h⟩) else u α
  else u

/-- Definitional unfolding lemma for `markovStep`. -/
theorem markovStep_def {k n : ℕ} (Z : Fin k → Fin n → ℕ) (col : Fin n → Bool)
    (r : ℕ) (u : Fin k → ℕ) :
    markovStep Z col r u =
      (if h : r < n then
        fun α ↦ if col ⟨r, h⟩ then min (u α) (Z α ⟨r, h⟩) else u α
      else u) := rfl

/-- Evaluation of `markovStep` at an in-bounds row index `r < n`. -/
theorem markovStep_lt {k n : ℕ} (Z : Fin k → Fin n → ℕ) (col : Fin n → Bool)
    {r : ℕ} (h : r < n) (u : Fin k → ℕ) (α : Fin k) :
    markovStep Z col r u α = if col ⟨r, h⟩ then min (u α) (Z α ⟨r, h⟩) else u α := by
  simp [markovStep_def, h]

/-- Indicator-sum form of the Markov sub-step. -/
theorem markovStep_eq_indicator_sum {k n : ℕ} (Z : Fin k → Fin n → ℕ) (col : Fin n → Bool)
    {r : ℕ} (h : r < n) (u : Fin k → ℕ) (α : Fin k) :
    markovStep Z col r u α =
      u α * (if col ⟨r, h⟩ = false then 1 else 0) +
        min (u α) (Z α ⟨r, h⟩) * (if col ⟨r, h⟩ = true then 1 else 0) := by
  rw [markovStep_lt Z col h]
  cases hcol : col ⟨r, h⟩ <;> simp

/-- State of the iterative Markov column-filling procedure after `r` steps, starting from
`fun _ ↦ topVal`. -/
def markovState {k n : ℕ} (Z : Fin k → Fin n → ℕ) (col : Fin n → Bool) (topVal : ℕ) :
    ℕ → Fin k → ℕ
  | 0 => fun _ ↦ topVal
  | r + 1 => markovStep Z col r (markovState Z col topVal r)

@[simp]
theorem markovState_zero {k n : ℕ} (Z : Fin k → Fin n → ℕ) (col : Fin n → Bool) (topVal : ℕ)
    (α : Fin k) : markovState Z col topVal 0 α = topVal := rfl

@[simp]
theorem markovState_succ {k n : ℕ} (Z : Fin k → Fin n → ℕ) (col : Fin n → Bool) (topVal r : ℕ) :
    markovState Z col topVal (r + 1) = markovStep Z col r (markovState Z col topVal r) := rfl

/-- Final signature vector produced after scanning all `n` rows in `markovState`. -/
def markovFinal {k n : ℕ} (Z : Fin k → Fin n → ℕ) (col : Fin n → Bool) (topVal : ℕ) :
    Fin k → ℕ :=
  markovState Z col topVal n

/-- Definitional unfolding lemma for `markovFinal`. -/
theorem markovFinal_def {k n : ℕ} (Z : Fin k → Fin n → ℕ) (col : Fin n → Bool) (topVal : ℕ) :
    markovFinal Z col topVal = markovState Z col topVal n := rfl

/-- After `r` steps, `markovState` equals the `min`-fold over active rows with index `< r`. -/
theorem markovState_eq_fold {k n : ℕ} (Z : Fin k → Fin n → ℕ) (col : Fin n → Bool)
    (topVal r : ℕ) (α : Fin k) :
    markovState Z col topVal r α =
      (Finset.univ.filter fun i : Fin n ↦ i.1 < r ∧ col i = true).fold min topVal (Z α) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [markovState_succ]
    by_cases hr : r < n
    · rw [markovStep_lt Z col hr, ih]
      set s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < r ∧ col i = true
      have hs : ∀ i : Fin n, i ∈ s ↔ i.1 < r ∧ col i = true := by simp [s]
      by_cases hcol : col ⟨r, hr⟩ = true
      · have hnot : (⟨r, hr⟩ : Fin n) ∉ s := by simp [hs]
        have hins :
            (Finset.univ.filter fun i : Fin n ↦ i.1 < r + 1 ∧ col i = true) =
              insert ⟨r, hr⟩ s := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hs,
            Fin.ext_iff]
          constructor
          · rintro ⟨hi1, hi2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi1 with hlt | heq
            · exact Or.inr ⟨hlt, hi2⟩
            · exact Or.inl heq
          · rintro (heq | ⟨hi1, hi2⟩)
            · have heqi : i = ⟨r, hr⟩ := Fin.ext heq
              subst heqi
              exact ⟨Nat.lt_succ_self r, hcol⟩
            · exact ⟨Nat.lt_succ_of_lt hi1, hi2⟩
        rw [hins, Finset.fold_insert hnot, min_comm]
        simp [hcol]
      · have hfalse : col ⟨r, hr⟩ = false := Bool.eq_false_iff.mpr hcol
        have heq :
            (Finset.univ.filter fun i : Fin n ↦ i.1 < r + 1 ∧ col i = true) = s := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs]
          constructor
          · rintro ⟨hi1, hi2⟩
            refine ⟨?_, hi2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi1 with hlt | heq_r
            · exact hlt
            · exfalso
              have heqi : i = ⟨r, hr⟩ := Fin.ext heq_r
              rw [heqi, hfalse] at hi2
              cases hi2
          · rintro ⟨hi1, hi2⟩
            exact ⟨Nat.lt_succ_of_lt hi1, hi2⟩
        rw [heq]
        simp [hfalse]
    · rw [markovStep_def]
      split_ifs
      rw [ih]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hin : i.1 < n := i.isLt
      constructor <;> rintro ⟨hi1, hi2⟩ <;> exact ⟨by omega, hi2⟩

/-- `markovFinal` equals the `min`-fold over all active rows `{i | col i = true}`. -/
theorem markovFinal_eq_fold {k n : ℕ} (Z : Fin k → Fin n → ℕ) (col : Fin n → Bool)
    (topVal : ℕ) (α : Fin k) :
    markovFinal Z col topVal α =
      (Finset.univ.filter fun i : Fin n ↦ col i = true).fold min topVal (Z α) := by
  rw [markovFinal_def, markovState_eq_fold]
  congr 1; ext i; simp

/-- Whenever all active entries `Z α i` satisfy `Z α i ≤ topVal`, the final iterative Markov
signature `markovFinal` equals `minHashVal topVal (Z α)` over `{i | col i = true}`. -/
theorem markovFinal_eq_minHashVal {k n : ℕ} (Z : Fin k → Fin n → ℕ) (col : Fin n → Bool)
    (topVal : ℕ) (α : Fin k) (hZ : ∀ i : Fin n, col i = true → Z α i ≤ topVal) :
    markovFinal Z col topVal α =
      minHashVal topVal (Z α) (Finset.univ.filter fun i : Fin n ↦ col i = true) := by
  rw [markovFinal_eq_fold]
  exact fold_min_eq_minHashVal topVal (Z α) fun i hi ↦ hZ i (Finset.mem_filter.mp hi).2

/-- Equivalence between `markovFinal` on column `h` of `reprMatrix S σ` and `minHashSignature`
whenever active hash entries are bounded by `topVal`. -/
theorem markovFinal_reprMatrix_eq_minHashSignature {k m n : ℕ} (Z : Fin k → Fin n → ℕ)
    (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (topVal : ℕ) (h : Fin m) (α : Fin k)
    (hZ : ∀ i ∈ gammaSet (S h) σ, Z α i ≤ topVal) :
    markovFinal Z (fun i ↦ decide (reprMatrix S σ i h = 1)) topVal α =
      minHashSignature Z topVal (S h) σ α := by
  have hfilter :
      (Finset.univ.filter fun i : Fin n ↦ decide (reprMatrix S σ i h = 1) = true) =
        gammaSet (S h) σ := by ext i; simp
  rw [markovFinal_eq_minHashVal Z _ topVal α ?_, hfilter, minHashSignature_apply]
  intro i hi
  exact hZ i (hfilter ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- For `0 < n`, `markovFinal` with initial value `n + 1` and 1-based affine hash functions
agrees with `minHashSignature`. -/
theorem markovFinal_affineHash1_eq_minHashSignature {k m n : ℕ} (hn : 0 < n)
    (x y : Fin k → ℕ) (S : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (h : Fin m)
    (α : Fin k) :
    markovFinal (fun β i ↦ affineHash1 n (x β) (y β) i)
        (fun i ↦ decide (reprMatrix S σ i h = 1)) (n + 1) α =
      minHashSignature (fun β i ↦ affineHash1 n (x β) (y β) i) (n + 1) (S h) σ α :=
  markovFinal_reprMatrix_eq_minHashSignature _ S σ (n + 1) h α fun i _ ↦
    Nat.le_succ_of_le (Finset.mem_Icc.mp (affineHash1_mem_Icc hn (x α) (y α) i)).2

/-- For nonempty `S` and hash entries in `1..n`, `markovFinal` starting at `n + 1` terminates
with entries in `1..n`. -/
theorem markovFinal_mem_Icc {k n : ℕ} (Z : Fin k → Fin n → ℕ) (S : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (hS : S.Nonempty) (hZ : ∀ α i, Z α i ∈ Finset.Icc 1 n)
    (α : Fin k) :
    markovFinal Z (fun i ↦ decide (σ i ∈ S)) (n + 1) α ∈ Finset.Icc 1 n := by
  have hfilter : (Finset.univ.filter fun i : Fin n ↦ decide (σ i ∈ S) = true) = gammaSet S σ := by
    ext i; simp
  have hle : ∀ i : Fin n, decide (σ i ∈ S) = true → Z α i ≤ n + 1 := fun i _ ↦
    Nat.le_succ_of_le (Finset.mem_Icc.mp (hZ α i)).2
  rw [markovFinal_eq_minHashVal Z _ (n + 1) α hle, hfilter]
  exact minHashSignature_mem_Icc Z (n + 1) S σ hS hZ α

/-- Empirical RU/RUM similarity of two `k`-coordinate signatures `U₁` and `U₂`, totalized to `0`
when `k = 0`. -/
noncomputable def simRU {k : ℕ} {β : Type*} [DecidableEq β] (U₁ U₂ : Fin k → β) : ℝ :=
  (#(Finset.univ.filter fun α : Fin k ↦ U₁ α = U₂ α) : ℝ) / k

/-- Definitional unfolding lemma for `simRU`. -/
theorem simRU_def {k : ℕ} {β : Type*} [DecidableEq β] (U₁ U₂ : Fin k → β) :
    simRU U₁ U₂ = (#(Finset.univ.filter fun α : Fin k ↦ U₁ α = U₂ α) : ℝ) / k := rfl

/-- Sum-of-indicators expression `(1 / k) * ∑ α, I(U₁ α = U₂ α)` for `simRU`. -/
theorem simRU_eq_one_div_mul_sum {k : ℕ} {β : Type*} [DecidableEq β] (U₁ U₂ : Fin k → β) :
    simRU U₁ U₂ = (1 / (k : ℝ)) * ∑ α : Fin k, if U₁ α = U₂ α then (1 : ℝ) else 0 := by
  rw [simRU_def, div_eq_mul_inv, one_div, mul_comm, Finset.sum_boole]

/-- `simRU` is nonnegative. -/
theorem simRU_nonneg {k : ℕ} {β : Type*} [DecidableEq β] (U₁ U₂ : Fin k → β) :
    0 ≤ simRU U₁ U₂ := by
  rw [simRU_def]; positivity

/-- `simRU` is at most `1`. -/
theorem simRU_le_one {k : ℕ} {β : Type*} [DecidableEq β] (U₁ U₂ : Fin k → β) :
    simRU U₁ U₂ ≤ 1 := by
  rw [simRU_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hle : #(Finset.univ.filter fun α : Fin k ↦ U₁ α = U₂ α) ≤ k := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin k)) fun α ↦ U₁ α = U₂ α
    rw [div_le_one hpos]
    exact_mod_cast hle

/-- `simRU` is symmetric in its two signature arguments. -/
theorem simRU_comm {k : ℕ} {β : Type*} [DecidableEq β] (U₁ U₂ : Fin k → β) :
    simRU U₁ U₂ = simRU U₂ U₁ := by
  simp only [simRU_def, eq_comm]

/-- For `0 < k`, `simRU U U = 1`. -/
theorem simRU_self {k : ℕ} {β : Type*} [DecidableEq β] (hk : 0 < k) (U : Fin k → β) :
    simRU U U = 1 := by
  have hne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp [simRU_def, hne]

/-- Clearing the denominator `k` in `simRU` for `0 < k`. -/
theorem simRU_mul_nat {k : ℕ} {β : Type*} [DecidableEq β] (hk : 0 < k) (U₁ U₂ : Fin k → β) :
    (k : ℝ) * simRU U₁ U₂ = (#(Finset.univ.filter fun α : Fin k ↦ U₁ α = U₂ α) : ℝ) := by
  have hne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [simRU_def, mul_div_cancel₀ _ hne]

/-- Every value of `simRU` is of the form `t / k` for some integer `t ≤ k`. -/
theorem simRU_mem_grid {k : ℕ} {β : Type*} [DecidableEq β] (U₁ U₂ : Fin k → β) :
    ∃ t : ℕ, t ≤ k ∧ simRU U₁ U₂ = (t : ℝ) / k := by
  refine ⟨#(Finset.univ.filter fun α : Fin k ↦ U₁ α = U₂ α), ?_, simRU_def U₁ U₂⟩
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin k)) fun α ↦ U₁ α = U₂ α

/-- Parameterized affine-minhash value `overlineM n p q σ S`: minimum of
`posModNat n (p + (i.1 + 1) * q)` over `i ∈ gammaSet S σ`, defaulting to `n + 1` when `S = ∅`. -/
def overlineM (n p q : ℕ) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : ℕ :=
  minHashVal (n + 1) (fun i : Fin n ↦ posModNat n (p + (i.1 + 1) * q)) (gammaSet S σ)

/-- Definitional unfolding lemma for `overlineM`. -/
theorem overlineM_def (n p q : ℕ) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    overlineM n p q σ S =
      minHashVal (n + 1) (fun i : Fin n ↦ posModNat n (p + (i.1 + 1) * q)) (gammaSet S σ) := rfl

/-- `overlineM n p q σ S` coincides with `minHashVal (n + 1) (affineHash1 n q p) (gammaSet S σ)`. -/
theorem overlineM_eq_minHashVal_affineHash1 (n p q : ℕ) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) :
    overlineM n p q σ S = minHashVal (n + 1) (affineHash1 n q p) (gammaSet S σ) := by
  rw [overlineM_def]
  congr 1; ext i
  rw [affineHash1_def, add_comm, mul_comm q (i.1 + 1)]

@[simp]
theorem overlineM_empty (n p q : ℕ) (σ : Equiv.Perm (Fin n)) :
    overlineM n p q σ ∅ = n + 1 := by simp [overlineM_def]

/-- For `0 < n` and nonempty `S`, `overlineM n p q σ S ∈ Finset.Icc 1 n`. -/
theorem overlineM_mem_Icc {n : ℕ} (hn : 0 < n) (p q : ℕ) (σ : Equiv.Perm (Fin n))
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    overlineM n p q σ S ∈ Finset.Icc 1 n := by
  rw [overlineM_eq_minHashVal_affineHash1]
  have hΓ : (gammaSet S σ).Nonempty := (gammaSet_nonempty_iff S σ).mpr hS
  obtain ⟨i, _, heq⟩ := exists_mem_eq_minHashVal (n + 1) (affineHash1 n q p) hΓ
  simpa [← heq] using affineHash1_mem_Icc hn q p i

/-- `overlineM n p q σ S` coincides with the `0`-th coordinate of `markovFinal` on
`affineHash1 n q p`. -/
theorem overlineM_eq_markovFinal {n : ℕ} (hn : 0 < n) (p q : ℕ) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) :
    overlineM n p q σ S =
      markovFinal (fun (_ : Fin 1) ↦ affineHash1 n q p) (fun i ↦ decide (σ i ∈ S)) (n + 1) 0 := by
  rw [overlineM_eq_minHashVal_affineHash1]
  have hfilter : (Finset.univ.filter fun i : Fin n ↦ decide (σ i ∈ S) = true) = gammaSet S σ := by
    ext i; simp
  have hle : ∀ i : Fin n, decide (σ i ∈ S) = true → affineHash1 n q p i ≤ n + 1 := fun i _ ↦
    Nat.le_succ_of_le (Finset.mem_Icc.mp (affineHash1_mem_Icc hn q p i)).2
  rw [markovFinal_eq_minHashVal (fun (_ : Fin 1) ↦ affineHash1 n q p) _ (n + 1) 0 hle, hfilter]

/-- Set `B(S₁, S₂, σ)` of pairs `(p, q) ∈ {1, ..., n} × {1, ..., n}` for which
`overlineM n p q σ S₁ = overlineM n p q σ S₂`. -/
def BSet (n : ℕ) (S₁ S₂ : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun pq ↦
    overlineM n pq.1 pq.2 σ S₁ = overlineM n pq.1 pq.2 σ S₂

/-- Definitional unfolding lemma for `BSet`. -/
theorem BSet_def (n : ℕ) (S₁ S₂ : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    BSet n S₁ S₂ σ =
      (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun pq ↦
        overlineM n pq.1 pq.2 σ S₁ = overlineM n pq.1 pq.2 σ S₂ := rfl

@[simp]
theorem mem_BSet (n : ℕ) (S₁ S₂ : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (pq : ℕ × ℕ) :
    pq ∈ BSet n S₁ S₂ σ ↔
      1 ≤ pq.1 ∧ pq.1 ≤ n ∧ 1 ≤ pq.2 ∧ pq.2 ≤ n ∧
        overlineM n pq.1 pq.2 σ S₁ = overlineM n pq.1 pq.2 σ S₂ := by
  simp [BSet_def, and_assoc]

/-- `BSet` is symmetric in `S₁` and `S₂`. -/
theorem BSet_comm (n : ℕ) (S₁ S₂ : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    BSet n S₁ S₂ σ = BSet n S₂ S₁ σ := by
  ext pq; simp [eq_comm]

@[simp]
theorem BSet_self (n : ℕ) (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    BSet n S S σ = Finset.Icc 1 n ×ˢ Finset.Icc 1 n := by
  ext pq; simp; tauto

/-- Every element of `BSet n S₁ S₂ σ` belongs to `Finset.Icc 1 n ×ˢ Finset.Icc 1 n`. -/
theorem BSet_subset_Icc (n : ℕ) (S₁ S₂ : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    BSet n S₁ S₂ σ ⊆ Finset.Icc 1 n ×ˢ Finset.Icc 1 n :=
  Finset.filter_subset _ _

end MinHashAndMarkov

end Papers.arxiv_2209_10031
