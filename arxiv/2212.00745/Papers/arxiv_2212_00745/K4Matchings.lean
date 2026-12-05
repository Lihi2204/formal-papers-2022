module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teeradej Kittipassorn, Thanaporn Sumalroj,
   "Multithreshold multipartite graphs with small parts", arXiv:2212.00745,
   https://arxiv.org/abs/2212.00745, DOI: https://doi.org/10.1016/j.disc.2024.113979. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import PaperLib.Combinatorics.SimpleGraph.Multithreshold

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# K4 and E4 Matching-Sum Assignments and Parity Lemma

Matching-sum vertex rank assignments on `K_4` and `E_4`, orientation symmetries and
non-isomorphism of flipped `K_4` assignments, and the rational linear independence sum-parity
lemma from Kittipassorn and Sumalroj, *Multithreshold multipartite graphs with small parts*
(`arXiv:2212.00745`, `main.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_00745.k4RanksOfMatchings`,
  `Papers.arxiv_2212_00745.k4RanksOfMatchings_pairSum_mem`
* `Papers.arxiv_2212_00745.IsK4EdgeSumAssignment`,
  `Papers.arxiv_2212_00745.IsE4NonedgeSumAssignment`,
  `Papers.arxiv_2212_00745.exists_isK4EdgeSumAssignment_iff`,
  `Papers.arxiv_2212_00745.exists_isE4NonedgeSumAssignment_iff`,
  `Papers.arxiv_2212_00745.assign_tfae`,
  `Papers.arxiv_2212_00745.assign_iff`
* `Papers.arxiv_2212_00745.k4RanksOfMatchings_swap_first_perm`,
  `Papers.arxiv_2212_00745.k4RanksOfMatchings_swap_second_perm`,
  `Papers.arxiv_2212_00745.k4RanksOfMatchings_flip_perm_iff`
* `Papers.arxiv_2212_00745.sum_int_coeff_even_of_linearIndependent_pairSum`

## Source correspondence

* `main.tex` (`arXiv:2212.00745`):
  - Figure `\label{F1}` and orientation isomorphism/non-isomorphism observation (L727–756) —
    `Papers.arxiv_2212_00745.k4RanksOfMatchings`,
    `Papers.arxiv_2212_00745.IsK4EdgeSumAssignment`,
    `Papers.arxiv_2212_00745.IsE4NonedgeSumAssignment`,
    `Papers.arxiv_2212_00745.k4RanksOfMatchings_swap_first_perm`,
    `Papers.arxiv_2212_00745.k4RanksOfMatchings_swap_second_perm`,
    `Papers.arxiv_2212_00745.k4RanksOfMatchings_flip_perm_iff`.
  - Proposition `\label{assign}` `(i)`–`(iii)` (L760–815) —
    `Papers.arxiv_2212_00745.assign_tfae`,
    `Papers.arxiv_2212_00745.assign_iff`,
    `Papers.arxiv_2212_00745.exists_isK4EdgeSumAssignment_iff`,
    `Papers.arxiv_2212_00745.exists_isE4NonedgeSumAssignment_iff`.
  - Lemma `\label{sumeven}` (L945–971) —
    `Papers.arxiv_2212_00745.sum_int_coeff_even_of_linearIndependent_pairSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00745

open SimpleGraph

section K4AndE4Assignments

/-- Canonical `Fin 4 → ℝ` vertex rank assignment realizing edge (or nonedge) rank sums
`(a₁, b₁)`, `(a₂, b₂)`, `(a₃, b₃)` on the three perfect matchings `{(0, 1), (2, 3)}`,
`{(0, 2), (1, 3)}`, `{(0, 3), (1, 2)}` whenever `a₁ + b₁ = a₂ + b₂ = a₃ + b₃`. -/
noncomputable def k4RanksOfMatchings (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Fin 4 → ℝ :=
  let _ := a₃
  ![(a₁ + a₂ - b₃) / 2, (b₂ + b₃ - b₁) / 2, (b₁ + b₃ - b₂) / 2, (b₁ + b₂ - b₃) / 2]

theorem k4RanksOfMatchings_def (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ =
      ![(a₁ + a₂ - b₃) / 2, (b₂ + b₃ - b₁) / 2, (b₁ + b₃ - b₂) / 2, (b₁ + b₂ - b₃) / 2] := by rfl

@[simp]
theorem k4RanksOfMatchings_zero (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 0 = (a₁ + a₂ - b₃) / 2 := by rfl

@[simp]
theorem k4RanksOfMatchings_one (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 1 = (b₂ + b₃ - b₁) / 2 := by rfl

@[simp]
theorem k4RanksOfMatchings_two (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 2 = (b₁ + b₃ - b₂) / 2 := by rfl

@[simp]
theorem k4RanksOfMatchings_three (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 3 = (b₁ + b₂ - b₃) / 2 := by rfl

/-- Sum of vertices `0` and `1` under `k4RanksOfMatchings` when `a₁ + b₁ = a₂ + b₂`. -/
theorem k4RanksOfMatchings_sum_zero_one {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h12 : a₁ + b₁ = a₂ + b₂) :
    k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 0 + k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 1 = a₁ := by
  simp only [k4RanksOfMatchings_zero, k4RanksOfMatchings_one]
  linarith

/-- Sum of vertices `2` and `3` under `k4RanksOfMatchings`. -/
theorem k4RanksOfMatchings_sum_two_three (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 2 + k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 3 = b₁ := by
  simp only [k4RanksOfMatchings_two, k4RanksOfMatchings_three]
  ring

/-- Sum of vertices `0` and `2` under `k4RanksOfMatchings` when `a₁ + b₁ = a₂ + b₂`. -/
theorem k4RanksOfMatchings_sum_zero_two {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h12 : a₁ + b₁ = a₂ + b₂) :
    k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 0 + k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 2 = a₂ := by
  simp only [k4RanksOfMatchings_zero, k4RanksOfMatchings_two]
  linarith

/-- Sum of vertices `1` and `3` under `k4RanksOfMatchings`. -/
theorem k4RanksOfMatchings_sum_one_three (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 1 + k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 3 = b₂ := by
  simp only [k4RanksOfMatchings_one, k4RanksOfMatchings_three]
  ring

/-- Sum of vertices `0` and `3` under `k4RanksOfMatchings` when `a₁ + b₁ = a₂ + b₂` and
`a₂ + b₂ = a₃ + b₃`. -/
theorem k4RanksOfMatchings_sum_zero_three {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h12 : a₁ + b₁ = a₂ + b₂) (h23 : a₂ + b₂ = a₃ + b₃) :
    k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 0 + k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 3 = a₃ := by
  simp only [k4RanksOfMatchings_zero, k4RanksOfMatchings_three]
  linarith

/-- Sum of vertices `1` and `2` under `k4RanksOfMatchings`. -/
theorem k4RanksOfMatchings_sum_one_two (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 1 + k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ 2 = b₃ := by
  simp only [k4RanksOfMatchings_one, k4RanksOfMatchings_two]
  ring

/-- Every distinct-vertex pair sum of `k4RanksOfMatchings` belongs to `{a₁, b₁, a₂, b₂, a₃, b₃}`
when `a₁ + b₁ = a₂ + b₂` and `a₂ + b₂ = a₃ + b₃`. -/
theorem k4RanksOfMatchings_pairSum_mem {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h12 : a₁ + b₁ = a₂ + b₂) (h23 : a₂ + b₂ = a₃ + b₃) {u v : Fin 4} (huv : u ≠ v) :
    k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ u + k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ v ∈
      ({a₁, b₁, a₂, b₂, a₃, b₃} : Set ℝ) := by
  have h01 := k4RanksOfMatchings_sum_zero_one (a₃ := a₃) (b₃ := b₃) h12
  have h23' := k4RanksOfMatchings_sum_two_three a₁ b₁ a₂ b₂ a₃ b₃
  have h02 := k4RanksOfMatchings_sum_zero_two (a₃ := a₃) (b₃ := b₃) h12
  have h13 := k4RanksOfMatchings_sum_one_three a₁ b₁ a₂ b₂ a₃ b₃
  have h03 := k4RanksOfMatchings_sum_zero_three h12 h23
  have h12' := k4RanksOfMatchings_sum_one_two a₁ b₁ a₂ b₂ a₃ b₃
  fin_cases u <;> fin_cases v <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;>
    first
    | exact absurd rfl huv | exact Or.inl h01 | exact Or.inl (by rw [add_comm]; exact h01)
    | exact Or.inr (Or.inl h23') | exact Or.inr (Or.inl (by rw [add_comm]; exact h23'))
    | exact Or.inr (Or.inr (Or.inl h02))
    | exact Or.inr (Or.inr (Or.inl (by rw [add_comm]; exact h02)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl h13)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [add_comm]; exact h13))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h03))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [add_comm]; exact h03)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h12'))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [add_comm]; exact h12')))))

/-- Swapping `(a₁, b₁)` produces a rank assignment isomorphic via a vertex permutation to swapping
`(a₃, b₃)` whenever `a₁ + b₁ = a₂ + b₂ = a₃ + b₃`. -/
theorem k4RanksOfMatchings_swap_first_perm {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h12 : a₁ + b₁ = a₂ + b₂) (h23 : a₂ + b₂ = a₃ + b₃) :
    ∃ σ : Equiv.Perm (Fin 4),
      k4RanksOfMatchings b₁ a₁ a₂ b₂ a₃ b₃ = k4RanksOfMatchings a₁ b₁ a₂ b₂ b₃ a₃ ∘ σ := by
  refine ⟨Equiv.swap 0 2 * Equiv.swap 1 3, funext fun u ↦ ?_⟩
  fin_cases u <;> simp [Equiv.swap_apply_def] <;> linarith

/-- Swapping `(a₂, b₂)` produces a rank assignment isomorphic via a vertex permutation to swapping
`(a₃, b₃)` whenever `a₁ + b₁ = a₂ + b₂ = a₃ + b₃`. -/
theorem k4RanksOfMatchings_swap_second_perm {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h12 : a₁ + b₁ = a₂ + b₂) (h23 : a₂ + b₂ = a₃ + b₃) :
    ∃ σ : Equiv.Perm (Fin 4),
      k4RanksOfMatchings a₁ b₁ b₂ a₂ a₃ b₃ = k4RanksOfMatchings a₁ b₁ a₂ b₂ b₃ a₃ ∘ σ := by
  refine ⟨Equiv.swap 0 1 * Equiv.swap 2 3, funext fun u ↦ ?_⟩
  fin_cases u <;> simp [Equiv.swap_apply_def] <;> linarith

/-- Swapping a single matching pair `(a₃, b₃)` yields a vertex-permuted rank assignment of
`k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃` if and only if at least one matching has equal sums
(`a₁ = b₁ ∨ a₂ = b₂ ∨ a₃ = b₃`). -/
theorem k4RanksOfMatchings_flip_perm_iff {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h12 : a₁ + b₁ = a₂ + b₂) (h23 : a₂ + b₂ = a₃ + b₃) :
    (∃ σ : Equiv.Perm (Fin 4),
      k4RanksOfMatchings a₁ b₁ a₂ b₂ b₃ a₃ = k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ ∘ σ) ↔
      a₁ = b₁ ∨ a₂ = b₂ ∨ a₃ = b₃ := by
  constructor
  · rintro ⟨σ, hσ⟩
    let s : ℝ := (a₁ + b₁) / 4
    have hsum :
        (∑ u : Fin 4, (k4RanksOfMatchings a₁ b₁ a₂ b₂ b₃ a₃ u - s) ^ 3) =
          ∑ u : Fin 4, (k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ u - s) ^ 3 := by
      rw [hσ]
      exact Equiv.sum_comp σ fun u ↦ (k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃ u - s) ^ 3
    have hprod : (a₁ - b₁) * (a₂ - b₂) * (a₃ - b₃) = 0 := by
      have ha2 : a₂ = a₁ + b₁ - b₂ := by linarith
      have ha3 : a₃ = a₁ + b₁ - b₃ := by linarith
      simp only [Fin.sum_univ_four, k4RanksOfMatchings_zero, k4RanksOfMatchings_one,
        k4RanksOfMatchings_two, k4RanksOfMatchings_three, s] at hsum
      have hdiff : (3 / 4 : ℝ) * ((a₁ - b₁) * (a₂ - b₂) * (a₃ - b₃)) = 0 := by
        rw [ha2, ha3] at hsum ⊢
        linarith [show
          ((a₁ + (a₁ + b₁ - b₂) - (a₁ + b₁ - b₃)) / 2 - (a₁ + b₁) / 4) ^ 3 +
          ((b₂ + (a₁ + b₁ - b₃) - b₁) / 2 - (a₁ + b₁) / 4) ^ 3 +
          ((b₁ + (a₁ + b₁ - b₃) - b₂) / 2 - (a₁ + b₁) / 4) ^ 3 +
          ((b₁ + b₂ - (a₁ + b₁ - b₃)) / 2 - (a₁ + b₁) / 4) ^ 3 -
          (((a₁ + (a₁ + b₁ - b₂) - b₃) / 2 - (a₁ + b₁) / 4) ^ 3 +
          ((b₂ + b₃ - b₁) / 2 - (a₁ + b₁) / 4) ^ 3 +
          ((b₁ + b₃ - b₂) / 2 - (a₁ + b₁) / 4) ^ 3 +
          ((b₁ + b₂ - b₃) / 2 - (a₁ + b₁) / 4) ^ 3) =
          -(3 / 4 : ℝ) * ((a₁ - b₁) * (a₁ + b₁ - b₂ - b₂) * (a₁ + b₁ - b₃ - b₃)) by ring]
      rcases mul_eq_zero.mp hdiff with h34 | h0
      · norm_num at h34
      · exact h0
    rcases mul_eq_zero.mp hprod with hab12 | h3
    · rcases mul_eq_zero.mp hab12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  · rintro (rfl | rfl | rfl)
    · obtain ⟨σ, hσ⟩ := k4RanksOfMatchings_swap_first_perm h12 h23
      refine ⟨σ.symm, funext fun u ↦ ?_⟩
      have hu := congrFun hσ (σ.symm u)
      simpa using hu.symm
    · obtain ⟨σ, hσ⟩ := k4RanksOfMatchings_swap_second_perm h12 h23
      refine ⟨σ.symm, funext fun u ↦ ?_⟩
      have hu := congrFun hσ (σ.symm u)
      simpa using hu.symm
    · exact ⟨1, rfl⟩

/-- Predicate expressing that `r : Fin 4 → ℝ` realizes edge rank sums `(a₁, b₁)`, `(a₂, b₂)`,
`(a₃, b₃)` on `(⊤ : SimpleGraph (Fin 4))` along the three perfect matchings up to graph
automorphism. -/
def IsK4EdgeSumAssignment (r : Fin 4 → ℝ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Prop :=
  ∃ e : (⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4)),
    r (e 0) + r (e 1) = a₁ ∧ r (e 2) + r (e 3) = b₁ ∧
    r (e 0) + r (e 2) = a₂ ∧ r (e 1) + r (e 3) = b₂ ∧
    r (e 0) + r (e 3) = a₃ ∧ r (e 1) + r (e 2) = b₃

theorem isK4EdgeSumAssignment_def (r : Fin 4 → ℝ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    IsK4EdgeSumAssignment r a₁ b₁ a₂ b₂ a₃ b₃ =
      ∃ e : (⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4)),
        r (e 0) + r (e 1) = a₁ ∧ r (e 2) + r (e 3) = b₁ ∧
        r (e 0) + r (e 2) = a₂ ∧ r (e 1) + r (e 3) = b₂ ∧
        r (e 0) + r (e 3) = a₃ ∧ r (e 1) + r (e 2) = b₃ := by rfl

theorem isK4EdgeSumAssignment_iff (r : Fin 4 → ℝ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    IsK4EdgeSumAssignment r a₁ b₁ a₂ b₂ a₃ b₃ ↔
      ∃ e : (⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4)),
        r (e 0) + r (e 1) = a₁ ∧ r (e 2) + r (e 3) = b₁ ∧
        r (e 0) + r (e 2) = a₂ ∧ r (e 1) + r (e 3) = b₂ ∧
        r (e 0) + r (e 3) = a₃ ∧ r (e 1) + r (e 2) = b₃ := by rfl

/-- Predicate expressing that `r : Fin 4 → ℝ` realizes nonedge rank sums `(a₁, b₁)`, `(a₂, b₂)`,
`(a₃, b₃)` on `(⊥ : SimpleGraph (Fin 4))` along the three independent nonedge pairs up to graph
automorphism. -/
def IsE4NonedgeSumAssignment (r : Fin 4 → ℝ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Prop :=
  ∃ e : (⊥ : SimpleGraph (Fin 4)) ≃g (⊥ : SimpleGraph (Fin 4)),
    r (e 0) + r (e 1) = a₁ ∧ r (e 2) + r (e 3) = b₁ ∧
    r (e 0) + r (e 2) = a₂ ∧ r (e 1) + r (e 3) = b₂ ∧
    r (e 0) + r (e 3) = a₃ ∧ r (e 1) + r (e 2) = b₃

theorem isE4NonedgeSumAssignment_def (r : Fin 4 → ℝ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    IsE4NonedgeSumAssignment r a₁ b₁ a₂ b₂ a₃ b₃ =
      ∃ e : (⊥ : SimpleGraph (Fin 4)) ≃g (⊥ : SimpleGraph (Fin 4)),
        r (e 0) + r (e 1) = a₁ ∧ r (e 2) + r (e 3) = b₁ ∧
        r (e 0) + r (e 2) = a₂ ∧ r (e 1) + r (e 3) = b₂ ∧
        r (e 0) + r (e 3) = a₃ ∧ r (e 1) + r (e 2) = b₃ := by rfl

theorem isE4NonedgeSumAssignment_iff (r : Fin 4 → ℝ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    IsE4NonedgeSumAssignment r a₁ b₁ a₂ b₂ a₃ b₃ ↔
      ∃ e : (⊥ : SimpleGraph (Fin 4)) ≃g (⊥ : SimpleGraph (Fin 4)),
        r (e 0) + r (e 1) = a₁ ∧ r (e 2) + r (e 3) = b₁ ∧
        r (e 0) + r (e 2) = a₂ ∧ r (e 1) + r (e 3) = b₂ ∧
        r (e 0) + r (e 3) = a₃ ∧ r (e 1) + r (e 2) = b₃ := by rfl

/-- `k4RanksOfMatchings` gives an edge-sum assignment on `K_4` whenever `a₁ + b₁ = a₂ + b₂` and
`a₂ + b₂ = a₃ + b₃`. -/
theorem isK4EdgeSumAssignment_k4RanksOfMatchings {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h12 : a₁ + b₁ = a₂ + b₂) (h23 : a₂ + b₂ = a₃ + b₃) :
    IsK4EdgeSumAssignment (k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃) a₁ b₁ a₂ b₂ a₃ b₃ :=
  ⟨SimpleGraph.Iso.refl, k4RanksOfMatchings_sum_zero_one h12,
    k4RanksOfMatchings_sum_two_three a₁ b₁ a₂ b₂ a₃ b₃, k4RanksOfMatchings_sum_zero_two h12,
    k4RanksOfMatchings_sum_one_three a₁ b₁ a₂ b₂ a₃ b₃,
    k4RanksOfMatchings_sum_zero_three h12 h23, k4RanksOfMatchings_sum_one_two a₁ b₁ a₂ b₂ a₃ b₃⟩

/-- `k4RanksOfMatchings` gives a nonedge-sum assignment on `E_4` whenever `a₁ + b₁ = a₂ + b₂` and
`a₂ + b₂ = a₃ + b₃`. -/
theorem isE4NonedgeSumAssignment_k4RanksOfMatchings {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h12 : a₁ + b₁ = a₂ + b₂) (h23 : a₂ + b₂ = a₃ + b₃) :
    IsE4NonedgeSumAssignment (k4RanksOfMatchings a₁ b₁ a₂ b₂ a₃ b₃) a₁ b₁ a₂ b₂ a₃ b₃ :=
  ⟨SimpleGraph.Iso.refl, k4RanksOfMatchings_sum_zero_one h12,
    k4RanksOfMatchings_sum_two_three a₁ b₁ a₂ b₂ a₃ b₃, k4RanksOfMatchings_sum_zero_two h12,
    k4RanksOfMatchings_sum_one_three a₁ b₁ a₂ b₂ a₃ b₃,
    k4RanksOfMatchings_sum_zero_three h12 h23, k4RanksOfMatchings_sum_one_two a₁ b₁ a₂ b₂ a₃ b₃⟩

/-- Characterization of existence of an edge-sum assignment on `K_4` by
`a₁ + b₁ = a₂ + b₂ ∧ a₂ + b₂ = a₃ + b₃`. -/
theorem exists_isK4EdgeSumAssignment_iff (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    (∃ r : Fin 4 → ℝ, IsK4EdgeSumAssignment r a₁ b₁ a₂ b₂ a₃ b₃) ↔
      a₁ + b₁ = a₂ + b₂ ∧ a₂ + b₂ = a₃ + b₃ := by
  constructor
  · rintro ⟨r, _, h01, h23, h02, h13, h03, h12⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h12, h23⟩
    exact ⟨_, isK4EdgeSumAssignment_k4RanksOfMatchings h12 h23⟩

/-- Characterization of existence of a nonedge-sum assignment on `E_4` by
`a₁ + b₁ = a₂ + b₂ ∧ a₂ + b₂ = a₃ + b₃`. -/
theorem exists_isE4NonedgeSumAssignment_iff (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    (∃ r : Fin 4 → ℝ, IsE4NonedgeSumAssignment r a₁ b₁ a₂ b₂ a₃ b₃) ↔
      a₁ + b₁ = a₂ + b₂ ∧ a₂ + b₂ = a₃ + b₃ := by
  constructor
  · rintro ⟨r, _, h01, h23, h02, h13, h03, h12⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h12, h23⟩
    exact ⟨_, isE4NonedgeSumAssignment_k4RanksOfMatchings h12 h23⟩

/-- Three-way `List.TFAE` equivalence characterizing existence of edge-sum and nonedge-sum
assignments on `K_4` and `E_4` by `a₁ + b₁ = a₂ + b₂ ∧ a₂ + b₂ = a₃ + b₃`. -/
theorem assign_tfae (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    List.TFAE
      [∃ r : Fin 4 → ℝ, IsK4EdgeSumAssignment r a₁ b₁ a₂ b₂ a₃ b₃,
       ∃ r : Fin 4 → ℝ, IsE4NonedgeSumAssignment r a₁ b₁ a₂ b₂ a₃ b₃,
       a₁ + b₁ = a₂ + b₂ ∧ a₂ + b₂ = a₃ + b₃] := by
  tfae_have 1 ↔ 3 := exists_isK4EdgeSumAssignment_iff a₁ b₁ a₂ b₂ a₃ b₃
  tfae_have 2 ↔ 3 := exists_isE4NonedgeSumAssignment_iff a₁ b₁ a₂ b₂ a₃ b₃
  tfae_finish

/-- Equivalence of existence of an edge-sum assignment on `K_4`, existence of a nonedge-sum
assignment on `E_4`, and `a₁ + b₁ = a₂ + b₂ ∧ a₂ + b₂ = a₃ + b₃`. -/
theorem assign_iff (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    ((∃ r : Fin 4 → ℝ, IsK4EdgeSumAssignment r a₁ b₁ a₂ b₂ a₃ b₃) ↔
      (∃ r : Fin 4 → ℝ, IsE4NonedgeSumAssignment r a₁ b₁ a₂ b₂ a₃ b₃)) ∧
    ((∃ r : Fin 4 → ℝ, IsE4NonedgeSumAssignment r a₁ b₁ a₂ b₂ a₃ b₃) ↔
      (a₁ + b₁ = a₂ + b₂ ∧ a₂ + b₂ = a₃ + b₃)) :=
  ⟨(exists_isK4EdgeSumAssignment_iff a₁ b₁ a₂ b₂ a₃ b₃).trans
      (exists_isE4NonedgeSumAssignment_iff a₁ b₁ a₂ b₂ a₃ b₃).symm,
   exists_isE4NonedgeSumAssignment_iff a₁ b₁ a₂ b₂ a₃ b₃⟩

end K4AndE4Assignments

section SumEvenLemma

/-- If `{N, a₀, ..., a_{M-1}}` is linearly independent over `ℚ`, `bᵢ = N - aᵢ` for all `i`, and
`∑ i, αᵢ * xᵢ + β * N = 0` with `αᵢ ∈ ℤ`, `xᵢ ∈ range a ∪ range b`, and `β ∈ ℚ`, then
`∑ i, αᵢ` is even. -/
theorem sum_int_coeff_even_of_linearIndependent_pairSum {M S : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) (α : Fin S → ℤ) (x : Fin S → ℝ)
    (hx : ∀ i, x i ∈ Set.range a ∪ Set.range b) (β : ℚ)
    (heq : (∑ i, (α i : ℝ) * x i) + (β : ℝ) * N = 0) :
    Even (∑ i, α i) := by
  classical
  have hx_decomp : ∀ i : Fin S, ∃ (ji : Fin M) (δi γi : ℤ),
      (δi = 1 ∨ δi = -1) ∧ x i = (δi : ℝ) * a ji + (γi : ℝ) * N := by
    intro i
    rcases hx i with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, 1, 0, Or.inl rfl, by simp [hk]⟩
    · refine ⟨k, -1, 1, Or.inr rfl, ?_⟩
      rw [← hk, hb k]
      push_cast
      ring
  let j : Fin S → Fin M := fun i ↦ (hx_decomp i).choose
  let δ : Fin S → ℤ := fun i ↦ (hx_decomp i).choose_spec.choose
  let γ : Fin S → ℤ := fun i ↦ (hx_decomp i).choose_spec.choose_spec.choose
  have hδ : ∀ i, δ i = 1 ∨ δ i = -1 :=
    fun i ↦ (hx_decomp i).choose_spec.choose_spec.choose_spec.1
  have hx_eq : ∀ i, x i = (δ i : ℝ) * a (j i) + (γ i : ℝ) * N :=
    fun i ↦ (hx_decomp i).choose_spec.choose_spec.choose_spec.2
  let c : Fin (M + 1) → ℚ :=
    Fin.cons (β + ∑ i : Fin S, ((γ i * α i : ℤ) : ℚ))
      fun k : Fin M ↦ ∑ i : Fin S, if j i = k then ((δ i * α i : ℤ) : ℚ) else 0
  let v : Fin (M + 1) → ℝ := Fin.cons N a
  have hsum_zero : ∑ t : Fin (M + 1), c t • v t = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [v, Fin.cons_zero, Fin.cons_succ, Rat.smul_def, c]
    have h1 : (↑(β + ∑ i : Fin S, ((γ i * α i : ℤ) : ℚ)) : ℝ) * N =
        (β : ℝ) * N + ∑ i : Fin S, (α i : ℝ) * ((γ i : ℝ) * N) := by
      push_cast
      rw [add_mul, Finset.sum_mul]
      exact congrArg ((β : ℝ) * N + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    have h2 : ∑ k : Fin M,
        (↑(∑ i : Fin S, if j i = k then ((δ i * α i : ℤ) : ℚ) else 0) : ℝ) * a k =
        ∑ i : Fin S, (α i : ℝ) * ((δ i : ℝ) * a (j i)) := by
      have hcast : ∀ k : Fin M,
          (↑(∑ i : Fin S, if j i = k then ((δ i * α i : ℤ) : ℚ) else 0) : ℝ) * a k =
            ∑ i : Fin S, if j i = k then (α i : ℝ) * ((δ i : ℝ) * a k) else 0 := by
        intro k
        push_cast
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp; ring
      simp_rw [hcast]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [h1, h2, add_assoc, ← Finset.sum_add_distrib]
    calc
      (β : ℝ) * N + ∑ i : Fin S, ((α i : ℝ) * ((γ i : ℝ) * N) +
          (α i : ℝ) * ((δ i : ℝ) * a (j i)))
        = (∑ i : Fin S, (α i : ℝ) * x i) + (β : ℝ) * N := by
          rw [add_comm ((β : ℝ) * N)]
          exact congrArg (· + (β : ℝ) * N) (Finset.sum_congr rfl fun i _ ↦ by rw [hx_eq i]; ring)
      _ = 0 := heq
  have hc0 := Fintype.linearIndependent_iff.mp hli c hsum_zero
  have hk_zero : ∀ k : Fin M, ∑ i : Fin S, (if j i = k then δ i * α i else 0) = 0 := by
    intro k
    have hk := hc0 k.succ
    dsimp [c] at hk
    rw [Fin.cons_succ] at hk
    exact_mod_cast hk
  have hδα_zero : ∑ i : Fin S, δ i * α i = 0 := by
    have hsum_k : ∑ k : Fin M, ∑ i : Fin S, (if j i = k then δ i * α i else 0) = 0 := by
      simp [hk_zero]
    rw [Finset.sum_comm] at hsum_k
    simpa using hsum_k
  have hsplit : ∑ i : Fin S, (α i - δ i * α i) =
      2 * ∑ i : Fin S, (if δ i = -1 then α i else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rcases hδ i with h1 | h1 <;> simp [h1]; ring
  refine ⟨∑ i : Fin S, (if δ i = -1 then α i else 0), ?_⟩
  have hsum_sub : ∑ i : Fin S, (α i - δ i * α i) =
      ∑ i : Fin S, α i - ∑ i : Fin S, δ i * α i := by
    rw [Finset.sum_sub_distrib]
  linarith

end SumEvenLemma

end Papers.arxiv_2212_00745
