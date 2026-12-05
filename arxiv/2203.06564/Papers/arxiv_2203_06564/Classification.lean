module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Pluta, Bernard Russo, "Ternary rings
   of operators arising from inverse semigroups", arXiv:2203.06564,
   https://arxiv.org/abs/2203.06564. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06564.Case113Periodic
public import Papers.arxiv_2203_06564.Case333Classification

/-!
# Section 3 (Part 4): Theorem 3.19 and Complete Explicit Global Classification

Formalizes Theorem 3.19 (`thm:0211221`, `main.tex:2823-2853`) and establishes the complete
explicit global classification of every subsemiheap of the extended bicyclic semigroup $E$ from
Robert Pluta and Bernard Russo, *"Ternary rings of operators arising from inverse semigroups"*
(`arXiv:2203.06564`):

1. **Complete Quadrant (Case 1) Classification**:
   - `IsPaperSixFamily`: the six corner-containing Case (1) families from Theorem 3.19 (with
     Erratum 6 repaired so Case 3.3.3 subcase (12) includes the corner grid $K_{\alpha_0,
     \beta_0}^p$ and $(\alpha_0, \beta_0)$ base shift).
   - `isPaperSixFamily_iff_exists_quadrantWithMin_corner` and `mem_corner_of_isPaperSixFamily`:
     a subsemiheap belongs to `IsPaperSixFamily` if and only if it lies in Case (1) and contains
     its corner $a_{\alpha_0, \beta_0}$.
   - `IsRepairedQuadrantFamily`: `IsPaperSixFamily` together with the seventh diagonal-free
     Case 3.3.1 family `shiftedPeriodicSubsemiheap` (Erratum 5).
   - `thm_quadrant_classification` and `thm_quadrant_classification_exact`: complete biconditional
     characterization of Case (1) subsemiheaps (both bundled and split into all eight explicit
     subcases).
2. **Theorem 3.19 (`thm:0211221`) and Erratum 5 Counterexample**:
   - `thm_inductive_limit_classification`: every nonempty subsemiheap of $E$ is the monotone
     supremum of a sequence of subsemiheaps in `IsRepairedQuadrantFamily`.
   - `thm319_not_directed_union_of_six_families` and `thm319_not_monotone_seq_of_six_families`:
     Erratum 5 counterexample showing that the diagonal-free shifted periodic subsemiheap
     $K_{0, 1}^2 \cup K_{1, 0}^2$ cannot be realized as a directed supremum (in particular, not as
     a monotone inductive limit) of subsemiheaps from `IsPaperSixFamily`.
3. **Complete Explicit Global Classification of All Subsemiheaps of $E$**:
   - `IsPeriodicStrip`, `periodicStripSubsemiheap`, and `diagTailPlusPeriodicSubsemiheap`:
     explicit global periodic-strip and diagonal-tail-plus-periodic subsemiheap families.
   - `thm_global_explicit_classification`: every subsemiheap $K \le E$ is explicitly either
     (1) empty ($\bot$), (2) an arbitrary nonempty diagonal subsemiheap, (3) a diagonal tail
     adjoined to a corner-containing periodic quadrant, or (4) a periodic or shifted-periodic
     strip over a quadrant, right half-plane, lower half-plane, or full plane.

## Main declarations

- `IsPaperSixFamily`, `isPaperSixFamily_iff`, `IsRepairedQuadrantFamily`,
  `isRepairedQuadrantFamily_iff`, `isPaperSixFamily_iff_exists_quadrantWithMin_corner`,
  `mem_corner_of_isPaperSixFamily`, `thm_quadrant_classification`,
  `thm_quadrant_classification_exact`.
- `thm_inductive_limit_classification`, `thm319_not_directed_union_of_six_families`,
  `thm319_not_monotone_seq_of_six_families`.
- `IsPeriodicStrip`, `isPeriodicStrip_iff`, `periodicStripSubsemiheap`,
  `isPeriodicStrip_periodicStripSubsemiheap`, `diagTailPlusPeriodicSubsemiheap`,
  `mem_diagTailPlusPeriodicSubsemiheap_iff`, `thm_global_explicit_classification`.

## Source correspondence

- `main.tex` (`arXiv:2203.06564`, Section 3):
  - Theorem 3.19 (`thm:0211221`, `main.tex:2823-2853`): `IsPaperSixFamily`,
    `IsRepairedQuadrantFamily`, `thm_quadrant_classification`, `thm_quadrant_classification_exact`,
    `thm_inductive_limit_classification`, `thm319_not_directed_union_of_six_families`,
    `thm319_not_monotone_seq_of_six_families`, `thm_global_explicit_classification`.

## Formalization Notes

- Theorem 3.19 (`thm:0211221`, `main.tex:2823-2853`) inherits Erratum 5 (omission of Case 3.3.1
  diagonal-free shifted periodic subsemiheaps) and Erratum 6 (omission of $K_{\alpha_0, \beta_0}^p$
  and the $(\alpha_0, \beta_0)$ shift in Case 3.3.3 subcase (12)): the diagonal-free subsemiheap
  $K_{0, 1}^2 \cup K_{1, 0}^2$ is not a directed union of subsemiheaps from the six original
  corner-containing families (`thm319_not_directed_union_of_six_families`), and adjoining the
  Case 3.3.1 family repairs both the quadrant classification (`thm_quadrant_classification`) and
  the inductive-limit statement (`thm_inductive_limit_classification`).
-/

public section

namespace Papers.arxiv_2203_06564

open Semigroup InverseSemigroup

/-! ### Part 1: Complete Quadrant (Case 1) Classification -/

/-- The six original Case (1) corner-containing families of Theorem 3.19 (`thm:0211221`, with
Erratum 6 repaired so Case 3.3.3 subcase (12) includes the corner grid $K_{\alpha_0, \beta_0}^p$
and the $(\alpha_0, \beta_0)$ shift):
1. singleton $\{a_{\alpha_0, \beta_0}\}$,
2. finite diagonal $D_{\alpha_0, \beta_0}(J)$ ($0 \in J$, $J$ finite, $\exists k \in J, 0 < k$),
3. infinite diagonal $D_{\alpha_0, \beta_0}(J)$ ($0 \in J$, $J$ infinite),
4. diagonal + grid (`diagPlusGridSubsemiheap`),
5. diagonal + proper periodic (`diagPlusPeriodicSubsemiheap` with $\exists r \in A, 0 < r$),
6. grid (`gridSubsemiheap`) or corner-containing periodic (`periodicSubsemiheap` with
   $0 \in A$). -/
def IsPaperSixFamily (K : Subsemiheap E) : Prop :=
  (∃ α₀ β₀ : ℤ, K = diagSubsemiheap α₀ β₀ {0}) ∨
  (∃ (α₀ β₀ : ℤ) (J : Set ℕ),
    0 ∈ J ∧ J.Finite ∧ (∃ k ∈ J, 0 < k) ∧ K = diagSubsemiheap α₀ β₀ (Nat.cast '' J)) ∨
  (∃ (α₀ β₀ : ℤ) (J : Set ℕ),
    0 ∈ J ∧ J.Infinite ∧ K = diagSubsemiheap α₀ β₀ (Nat.cast '' J)) ∨
  (∃ (α₀ β₀ : ℤ) (k₀ : ℕ) (_ : 0 < k₀) (S : Set ℕ) (hS : ∀ s ∈ S, s < k₀)
      (σ : ℕ) (hσ : 0 < σ),
    0 ∈ S ∧ K = diagPlusGridSubsemiheap α₀ β₀ k₀ S hS σ hσ) ∨
  (∃ (α₀ β₀ : ℤ) (k₀ : ℕ) (_ : 0 < k₀) (S : Set ℕ) (hS : ∀ s ∈ S, s < k₀)
      (σ : ℕ) (hσ : 0 < σ) (A : Set ℕ) (hA : ∀ r ∈ A, r < σ),
    0 ∈ S ∧ 0 ∈ A ∧ (∃ r ∈ A, 0 < r) ∧
      K = diagPlusPeriodicSubsemiheap α₀ β₀ k₀ S hS σ hσ A hA) ∨
  ((∃ (α₀ β₀ : ℤ) (p : ℕ) (hp : 0 < p), K = gridSubsemiheap α₀ β₀ p hp) ∨
   (∃ (α₀ β₀ : ℤ) (p : ℕ) (hp : 0 < p) (A : Set ℕ) (hA : ∀ r ∈ A, r < p),
     0 ∈ A ∧ K = periodicSubsemiheap α₀ β₀ p hp A hA))

theorem isPaperSixFamily_iff {K : Subsemiheap E} :
    IsPaperSixFamily K ↔
      (∃ α₀ β₀ : ℤ, K = diagSubsemiheap α₀ β₀ {0}) ∨
      (∃ (α₀ β₀ : ℤ) (J : Set ℕ),
        0 ∈ J ∧ J.Finite ∧ (∃ k ∈ J, 0 < k) ∧ K = diagSubsemiheap α₀ β₀ (Nat.cast '' J)) ∨
      (∃ (α₀ β₀ : ℤ) (J : Set ℕ),
        0 ∈ J ∧ J.Infinite ∧ K = diagSubsemiheap α₀ β₀ (Nat.cast '' J)) ∨
      (∃ (α₀ β₀ : ℤ) (k₀ : ℕ) (_ : 0 < k₀) (S : Set ℕ) (hS : ∀ s ∈ S, s < k₀)
          (σ : ℕ) (hσ : 0 < σ),
        0 ∈ S ∧ K = diagPlusGridSubsemiheap α₀ β₀ k₀ S hS σ hσ) ∨
      (∃ (α₀ β₀ : ℤ) (k₀ : ℕ) (_ : 0 < k₀) (S : Set ℕ) (hS : ∀ s ∈ S, s < k₀)
          (σ : ℕ) (hσ : 0 < σ) (A : Set ℕ) (hA : ∀ r ∈ A, r < σ),
        0 ∈ S ∧ 0 ∈ A ∧ (∃ r ∈ A, 0 < r) ∧
          K = diagPlusPeriodicSubsemiheap α₀ β₀ k₀ S hS σ hσ A hA) ∨
      ((∃ (α₀ β₀ : ℤ) (p : ℕ) (hp : 0 < p), K = gridSubsemiheap α₀ β₀ p hp) ∨
       (∃ (α₀ β₀ : ℤ) (p : ℕ) (hp : 0 < p) (A : Set ℕ) (hA : ∀ r ∈ A, r < p),
         0 ∈ A ∧ K = periodicSubsemiheap α₀ β₀ p hp A hA)) := Iff.rfl

/-- The complete repaired Case (1) classification family: `IsPaperSixFamily` together with the
seventh diagonal-free Case 3.3.1 family `shiftedPeriodicSubsemiheap` (Erratum 5). -/
def IsRepairedQuadrantFamily (K : Subsemiheap E) : Prop :=
  IsPaperSixFamily K ∨
  ∃ (α₀ β₀ : ℤ) (σ : ℕ) (hσ : 0 < σ) (d : ℕ) (_ : d < σ) (A : Set ℕ) (hA : ∀ k ∈ A, k < σ),
    2 ≤ σ ∧ 0 < d ∧ 0 ∈ A ∧ σ - d ∈ A ∧
      K = shiftedPeriodicSubsemiheap α₀ β₀ σ hσ d A hA

theorem isRepairedQuadrantFamily_iff {K : Subsemiheap E} :
    IsRepairedQuadrantFamily K ↔
      IsPaperSixFamily K ∨
      ∃ (α₀ β₀ : ℤ) (σ : ℕ) (hσ : 0 < σ) (d : ℕ) (_ : d < σ) (A : Set ℕ) (hA : ∀ k ∈ A, k < σ),
        2 ≤ σ ∧ 0 < d ∧ 0 ∈ A ∧ σ - d ∈ A ∧
          K = shiftedPeriodicSubsemiheap α₀ β₀ σ hσ d A hA := Iff.rfl

private lemma gridSubsemiheap_eq_periodic_singleton (α₀ β₀ : ℤ) (p : ℕ) (hp : 0 < p) :
    gridSubsemiheap α₀ β₀ p hp =
      periodicSubsemiheap α₀ β₀ p hp {0}
        (fun k hk ↦ by rw [Set.mem_singleton_iff] at hk; omega) :=
  Subsemiheap.ext_mem fun x ↦ by
    simp only [mem_periodicSubsemiheap_iff, Set.mem_singleton_iff, exists_eq_left,
      Nat.cast_zero, add_zero]

private lemma isCase3_3_3_gridSubsemiheap (α₀ β₀ : ℤ) (p : ℕ) (hp : 0 < p) :
    IsCase3_3_3 (gridSubsemiheap α₀ β₀ p hp) α₀ β₀ := by
  rw [gridSubsemiheap_eq_periodic_singleton]
  exact isCase3_3_3_periodicSubsemiheap α₀ β₀ p hp {0}
    (fun k hk ↦ by rw [Set.mem_singleton_iff] at hk; omega) (Set.mem_singleton 0)

/-- Characterization of the six corner-containing families: `IsPaperSixFamily K` holds if and
only if $K$ lies in Case (1) and contains its corner $a_{\alpha_0, \beta_0}$. -/
theorem isPaperSixFamily_iff_exists_quadrantWithMin_corner {K : Subsemiheap E} :
    IsPaperSixFamily K ↔ ∃ α₀ β₀ : ℤ, IsQuadrantWithMin K α₀ β₀ ∧ a α₀ β₀ ∈ K := by
  constructor
  · rintro (⟨α₀, β₀, rfl⟩ | ⟨α₀, β₀, J, h0, hfin, hpos, rfl⟩ |
      ⟨α₀, β₀, J, h0, hinf, rfl⟩ | ⟨α₀, β₀, k₀, hk₀, S, hS, σ, hσ, h0S, rfl⟩ |
      ⟨α₀, β₀, k₀, hk₀, S, hS, σ, hσ, A, hA, h0S, h0A, _, rfl⟩ |
      (⟨α₀, β₀, p, hp, rfl⟩ | ⟨α₀, β₀, p, hp, A, hA, h0A, rfl⟩))
    · obtain ⟨hq, hr0, _⟩ := isCase1_1_iff.mp (isCase1_1_1_iff.mp
        (isCase1_1_1_diagSubsemiheap_singleton α₀ β₀)).1
      exact ⟨α₀, β₀, hq, mem_corner_of_rowSpread_eq_zero hq hr0⟩
    · obtain ⟨hq, hr0, _⟩ := isCase1_1_iff.mp (isCase1_1_2_iff.mp
        (isCase1_1_2_diagSubsemiheap α₀ β₀ h0 hpos hfin)).1
      exact ⟨α₀, β₀, hq, mem_corner_of_rowSpread_eq_zero hq hr0⟩
    · obtain ⟨hq, hr0, _⟩ := isCase1_1_iff.mp (isCase1_1_3_iff.mp
        (isCase1_1_3_diagSubsemiheap α₀ β₀ h0 hinf)).1
      exact ⟨α₀, β₀, hq, mem_corner_of_rowSpread_eq_zero hq hr0⟩
    · obtain ⟨hq, hr0, _⟩ := isCase1_1_iff.mp (isCase1_1_3_iff.mp
        (isCase1_1_3_diagPlusGridSubsemiheap α₀ β₀ hk₀ hS h0S hσ)).1
      exact ⟨α₀, β₀, hq, mem_corner_of_rowSpread_eq_zero hq hr0⟩
    · obtain ⟨hq, hr0, _⟩ := isCase1_1_iff.mp (isCase1_1_3_iff.mp
        (isCase1_1_3_diagPlusPeriodicSubsemiheap α₀ β₀ hk₀ hS h0S hσ hA h0A)).1
      exact ⟨α₀, β₀, hq, mem_corner_of_rowSpread_eq_zero hq hr0⟩
    · have h := isCase3_3_3_gridSubsemiheap α₀ β₀ p hp
      exact ⟨α₀, β₀, (isCase3_3_iff.mp (isCase3_3_3_iff.mp h).1).1, mem_corner_of_isCase3_3_3 h⟩
    · have h := isCase3_3_3_periodicSubsemiheap α₀ β₀ p hp A hA h0A
      exact ⟨α₀, β₀, (isCase3_3_iff.mp (isCase3_3_3_iff.mp h).1).1, mem_corner_of_isCase3_3_3 h⟩
  · rintro ⟨α₀, β₀, hq, h₀⟩
    rcases quadrant_surviving_cases hq with h111 | h112 | h113 | h331 | h333
    · exact Or.inl ⟨α₀, β₀, lem_case1_1_1_eq_diagSubsemiheap h111⟩
    · obtain ⟨hEq, hfin⟩ := case1_1_2_eq_diagSubsemiheap h112
      obtain ⟨γ, hγpos, _, hγmem, _⟩ := gammaBar_pos_and_lt_top_iff.mp (isCase1_1_2_iff.mp h112).2
      have h0mem : 0 ∈ diagShiftSet K α₀ β₀ := by
        rw [mem_diagShiftSet_iff]; simpa only [Nat.cast_zero, add_zero] using h₀
      exact Or.inr (Or.inl ⟨α₀, β₀, diagShiftSet K α₀ β₀, h0mem, hfin,
        ⟨γ, mem_diagShiftSet_iff.mpr hγmem, hγpos⟩, hEq⟩)
    · rcases prop_case1_1_3_three_way h113 with
        ⟨S, h0S, hinf, hEq⟩ |
        ⟨k₀, hk₀, S, hS, σ, hσ, h0S, hEq⟩ |
        ⟨k₀, hk₀, S, hS, σ, hσ, A, hA, h0S, h0A, hpos, hEq⟩
      · exact Or.inr (Or.inr (Or.inl ⟨α₀, β₀, S, h0S, hinf, hEq⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨α₀, β₀, k₀, hk₀, S, hS, σ, hσ, h0S, hEq⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨α₀, β₀, k₀, hk₀, S, hS, σ, hσ, A, hA, h0S, h0A, hpos, hEq⟩))))
    · exact absurd h₀ (not_mem_corner_of_isCase3_3_1 h331)
    · rcases prop_case3_3_3 h333 with ⟨_, hEq⟩ | ⟨_, _, h0A, _, hEq⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨α₀, β₀, minRowShift K α₀ β₀, minRowShift_pos h333, hEq⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨α₀, β₀, minRowShift K α₀ β₀, minRowShift_pos h333,
           {k : ℕ | k < minRowShift K α₀ β₀ ∧ a (α₀ + k) (β₀ + k) ∈ K},
           fun _ hk ↦ hk.1, h0A, hEq⟩)))))

/-- Every subsemiheap in `IsPaperSixFamily` with coordinate minima $(\alpha_0, \beta_0)$ contains
the corner $a_{\alpha_0, \beta_0}$. -/
theorem mem_corner_of_isPaperSixFamily {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h6 : IsPaperSixFamily K) (hq : IsQuadrantWithMin K α₀ β₀) : a α₀ β₀ ∈ K := by
  obtain ⟨α₁, β₁, hq₁, h₀⟩ := isPaperSixFamily_iff_exists_quadrantWithMin_corner.mp h6
  obtain ⟨rfl, rfl⟩ := hq.unique hq₁
  exact h₀

/-- **Complete Quadrant (Case 1) Classification (Theorem 3.19 quadrant part, repaired for
Errata 5 and 6)**: a subsemiheap $K \le E$ lies in Case (1) if and only if it belongs to
`IsRepairedQuadrantFamily`. -/
theorem thm_quadrant_classification {K : Subsemiheap E} :
    IsCase1 K ↔ IsRepairedQuadrantFamily K := by
  constructor
  · intro h1
    obtain ⟨α₀, β₀, hq⟩ := isCase1_iff_exists_isQuadrantWithMin.mp h1
    by_cases h₀ : a α₀ β₀ ∈ K
    · exact Or.inl (isPaperSixFamily_iff_exists_quadrantWithMin_corner.mpr ⟨α₀, β₀, hq, h₀⟩)
    · rcases quadrant_surviving_cases hq with h111 | h112 | h113 | h331 | h333
      · obtain ⟨hq', hr0, _⟩ := isCase1_1_iff.mp (isCase1_1_1_iff.mp h111).1
        exact absurd (mem_corner_of_rowSpread_eq_zero hq' hr0) h₀
      · obtain ⟨hq', hr0, _⟩ := isCase1_1_iff.mp (isCase1_1_2_iff.mp h112).1
        exact absurd (mem_corner_of_rowSpread_eq_zero hq' hr0) h₀
      · obtain ⟨hq', hr0, _⟩ := isCase1_1_iff.mp (isCase1_1_3_iff.mp h113).1
        exact absurd (mem_corner_of_rowSpread_eq_zero hq' hr0) h₀
      · obtain ⟨σ, hσ2, d, hd, A, hA, hd0, h0A, hsubA, hEq⟩ := case3_3_1_classification h331
        exact Or.inr ⟨α₀, β₀, σ, by omega, d, hd, A, hA, hσ2, hd0, h0A, hsubA, hEq⟩
      · exact absurd (mem_corner_of_isCase3_3_3 h333) h₀
  · rintro (h6 | ⟨α₀, β₀, σ, hσ, d, hd, A, hA, hσ2, hd0, h0A, hsubA, rfl⟩)
    · obtain ⟨α₀, β₀, hq, _⟩ := isPaperSixFamily_iff_exists_quadrantWithMin_corner.mp h6
      exact hq.isCase1
    · exact (isCase3_3_iff.mp (isCase3_3_1_iff.mp
        (isCase3_3_1_shiftedPeriodicSubsemiheap α₀ β₀ σ hσ2 d hd0 hd A hA h0A hsubA)).1).1.isCase1

/-- **Exact 8-branch Quadrant (Case 1) Classification**: explicitly enumerates all eight
surviving subcases of Case (1) corresponding to Cases 1.1.1, 1.1.2, 1.1.3a/b/c, 3.3.3 (13),
3.3.3 (12), and 3.3.1. -/
theorem thm_quadrant_classification_exact {K : Subsemiheap E} :
    IsCase1 K ↔
      (∃ α₀ β₀ : ℤ, K = diagSubsemiheap α₀ β₀ {0}) ∨
      (∃ (α₀ β₀ : ℤ) (J : Set ℕ),
        0 ∈ J ∧ J.Finite ∧ (∃ k ∈ J, 0 < k) ∧ K = diagSubsemiheap α₀ β₀ (Nat.cast '' J)) ∨
      (∃ (α₀ β₀ : ℤ) (J : Set ℕ),
        0 ∈ J ∧ J.Infinite ∧ K = diagSubsemiheap α₀ β₀ (Nat.cast '' J)) ∨
      (∃ (α₀ β₀ : ℤ) (k₀ : ℕ) (_ : 0 < k₀) (S : Set ℕ) (hS : ∀ s ∈ S, s < k₀)
          (σ : ℕ) (hσ : 0 < σ),
        0 ∈ S ∧ K = diagPlusGridSubsemiheap α₀ β₀ k₀ S hS σ hσ) ∨
      (∃ (α₀ β₀ : ℤ) (k₀ : ℕ) (_ : 0 < k₀) (S : Set ℕ) (hS : ∀ s ∈ S, s < k₀)
          (σ : ℕ) (hσ : 0 < σ) (A : Set ℕ) (hA : ∀ r ∈ A, r < σ),
        0 ∈ S ∧ 0 ∈ A ∧ (∃ r ∈ A, 0 < r) ∧
          K = diagPlusPeriodicSubsemiheap α₀ β₀ k₀ S hS σ hσ A hA) ∨
      (∃ (α₀ β₀ : ℤ) (p : ℕ) (hp : 0 < p), K = gridSubsemiheap α₀ β₀ p hp) ∨
      (∃ (α₀ β₀ : ℤ) (p : ℕ) (hp : 0 < p) (A : Set ℕ) (hA : ∀ r ∈ A, r < p),
        2 ≤ p ∧ 0 ∈ A ∧ (∃ r ∈ A, 0 < r) ∧ K = periodicSubsemiheap α₀ β₀ p hp A hA) ∨
      (∃ (α₀ β₀ : ℤ) (σ : ℕ) (hσ : 0 < σ) (d : ℕ) (_ : d < σ)
          (A : Set ℕ) (hA : ∀ k ∈ A, k < σ),
        2 ≤ σ ∧ 0 < d ∧ 0 ∈ A ∧ σ - d ∈ A ∧
          K = shiftedPeriodicSubsemiheap α₀ β₀ σ hσ d A hA) := by
  constructor
  · intro h1
    obtain ⟨α₀, β₀, hq⟩ := isCase1_iff_exists_isQuadrantWithMin.mp h1
    rcases quadrant_surviving_cases hq with h111 | h112 | h113 | h331 | h333
    · exact Or.inl ⟨α₀, β₀, lem_case1_1_1_eq_diagSubsemiheap h111⟩
    · obtain ⟨hEq, hfin⟩ := case1_1_2_eq_diagSubsemiheap h112
      obtain ⟨h11, hγ⟩ := isCase1_1_2_iff.mp h112
      obtain ⟨hq', hr0, _⟩ := isCase1_1_iff.mp h11
      obtain ⟨γ, hγpos, _, hγmem, _⟩ := gammaBar_pos_and_lt_top_iff.mp hγ
      have h₀ : a α₀ β₀ ∈ K := mem_corner_of_rowSpread_eq_zero hq' hr0
      have h0mem : 0 ∈ diagShiftSet K α₀ β₀ := by
        rw [mem_diagShiftSet_iff]; simpa only [Nat.cast_zero, add_zero] using h₀
      exact Or.inr (Or.inl ⟨α₀, β₀, diagShiftSet K α₀ β₀, h0mem, hfin,
        ⟨γ, mem_diagShiftSet_iff.mpr hγmem, hγpos⟩, hEq⟩)
    · rcases prop_case1_1_3_three_way h113 with
        ⟨S, h0S, hinf, hEq⟩ |
        ⟨k₀, hk₀, S, hS, σ, hσ, h0S, hEq⟩ |
        ⟨k₀, hk₀, S, hS, σ, hσ, A, hA, h0S, h0A, hpos, hEq⟩
      · exact Or.inr (Or.inr (Or.inl ⟨α₀, β₀, S, h0S, hinf, hEq⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨α₀, β₀, k₀, hk₀, S, hS, σ, hσ, h0S, hEq⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨α₀, β₀, k₀, hk₀, S, hS, σ, hσ, A, hA, h0S, h0A, hpos, hEq⟩))))
    · obtain ⟨σ, hσ2, d, hd, A, hA, hd0, h0A, hsubA, hEq⟩ := case3_3_1_classification h331
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨α₀, β₀, σ, by omega, d, hd, A, hA, hσ2, hd0, h0A, hsubA, hEq⟩))))))
    · rcases prop_case3_3_3 h333 with ⟨_, hEq⟩ | ⟨_, hp2, h0A, hqA, hEq⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨α₀, β₀, minRowShift K α₀ β₀, minRowShift_pos h333, hEq⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨α₀, β₀, minRowShift K α₀ β₀, minRowShift_pos h333,
           {k : ℕ | k < minRowShift K α₀ β₀ ∧ a (α₀ + k) (β₀ + k) ∈ K},
           fun _ hk ↦ hk.1, hp2, h0A, ⟨minDiagShift K α₀ β₀, hqA, minDiagShift_pos h333⟩,
           hEq⟩))))))
  · intro h
    rw [thm_quadrant_classification]
    rcases h with h1 | h2 | h3 | h4 | h5 | h6 | ⟨α₀, β₀, p, hp, A, hA, _, h0A, _, hEq⟩ | h8
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (Or.inl h2))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨α₀, β₀, p, hp, A, hA, h0A, hEq⟩))))))
    · exact Or.inr h8

/-! ### Part 2: Theorem 3.19 (`thm:0211221`) — Inductive-Limit Classification & Erratum 5 -/

/-- **Theorem 3.19 (`thm:0211221`, repaired for Errata 4, 5, and 6)**: every nonempty subsemiheap
$K \le E$ is the monotone supremum (inductive limit along inclusions) of a sequence of Case (1)
subsemiheaps from `IsRepairedQuadrantFamily`. -/
theorem thm_inductive_limit_classification {K : Subsemiheap E} (hne : (K : Set E).Nonempty) :
    ∃ f : ℕ → Subsemiheap E,
      Monotone f ∧ (∀ n : ℕ, IsRepairedQuadrantFamily (f n)) ∧ K = ⨆ n : ℕ, f n := by
  obtain ⟨f, hmono, hcase1, hsup⟩ := exists_monotone_isCase1_iSup_eq hne
  exact ⟨f, hmono, fun n ↦ thm_quadrant_classification.mp (hcase1 n), hsup.symm⟩

/-- **Erratum 5 counterexample to Theorem 3.19 (`thm:0211221`, `main.tex:2823-2853`)**:
the diagonal-free shifted periodic subsemiheap $K = K_{0, 1}^2 \cup K_{1, 0}^2$ lies in Case (1),
yet cannot be expressed as a directed supremum of subsemiheaps from `IsPaperSixFamily` over any
index type $\iota$. -/
theorem thm319_not_directed_union_of_six_families {ι : Type*} :
    let hA : ∀ k ∈ ({0, 1} : Set ℕ), k < 2 := fun k hk ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk; omega
    let K := shiftedPeriodicSubsemiheap 0 0 2 (by decide) 1 {0, 1} hA
    IsCase1 K ∧
      ¬ ∃ g : ι → Subsemiheap E,
        Directed (· ≤ ·) g ∧ (∀ i : ι, IsPaperSixFamily (g i)) ∧ K = ⨆ i : ι, g i := by
  intro hA K
  have h331 := prop312_case331_counterexample
  have hqK : IsQuadrantWithMin K 0 0 := (isCase3_3_iff.mp (isCase3_3_1_iff.mp h331.1).1).1
  refine ⟨hqK.isCase1, ?_⟩
  rintro ⟨g, hdir, h6, hKeq⟩
  have h01 : a 0 1 ∈ K := mem_shiftedPeriodicSubsemiheap_iff.mpr
    ⟨0, Set.mem_insert 0 {1}, mem_gridSubsemiheap_iff.mpr ⟨0, 0, by norm_num⟩⟩
  have h10 : a 1 0 ∈ K := mem_shiftedPeriodicSubsemiheap_iff.mpr
    ⟨1, Set.mem_insert_of_mem 0 (Set.mem_singleton 1),
      mem_gridSubsemiheap_iff.mpr ⟨0, 0, by norm_num⟩⟩
  rw [hKeq, Subsemiheap.mem_iSup_of_directed hdir] at h01 h10
  rcases h01 with ⟨i₁, hi₁⟩
  rcases h10 with ⟨i₂, hi₂⟩
  obtain ⟨i, hle₁, hle₂⟩ := hdir i₁ i₂
  have hg_le : g i ≤ K := hKeq ▸ le_iSup g i
  have hq : IsQuadrantWithMin (g i) 0 0 := isQuadrantWithMin_iff.mpr
    ⟨fun r s hrs ↦ (isQuadrantWithMin_iff.mp hqK).1 r s (hg_le hrs), ⟨1, hle₁ hi₁⟩, ⟨1, hle₂ hi₂⟩⟩
  have h00 : a 0 0 ∈ K := hg_le (mem_corner_of_isPaperSixFamily (h6 i) hq)
  exact h331.2 0 h00

/-- Sequence specialization of `thm319_not_directed_union_of_six_families`: the diagonal-free
subsemiheap $K = K_{0, 1}^2 \cup K_{1, 0}^2$ is not the monotone supremum of any sequence of
subsemiheaps in `IsPaperSixFamily`. -/
theorem thm319_not_monotone_seq_of_six_families :
    let hA : ∀ k ∈ ({0, 1} : Set ℕ), k < 2 := fun k hk ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk; omega
    let K := shiftedPeriodicSubsemiheap 0 0 2 (by decide) 1 {0, 1} hA
    ¬ ∃ f : ℕ → Subsemiheap E,
      Monotone f ∧ (∀ n : ℕ, IsPaperSixFamily (f n)) ∧ K = ⨆ n : ℕ, f n := by
  intro hA K ⟨f, hmono, h6, hKeq⟩
  exact (thm319_not_directed_union_of_six_families (ι := ℕ)).2 ⟨f, hmono.directed_le, h6, hKeq⟩

/-! ### Part 3: Complete Explicit Global Classification of All Subsemiheaps of `E` -/

/-- A subsemiheap $K \le E$ is a **periodic strip** on $I \times J$ with period $\sigma > 0$,
diagonal residue $d \bmod \sigma$, and row-residue set $A \subseteq \{0, \dots, \sigma - 1\}$ if
$a_{i, j} \in K \iff i \in I \land j \in J \land (i \bmod \sigma) \in A \land
(j - i) \equiv d \pmod{\sigma}$. -/
def IsPeriodicStrip (I J : Set ℤ) (σ : ℕ) (d : ℤ) (A : Set ℕ) (K : Subsemiheap E) : Prop :=
  ∀ i j : ℤ, a i j ∈ K ↔
    i ∈ I ∧ j ∈ J ∧ (i % (σ : ℤ)).toNat ∈ A ∧ (j - i) % (σ : ℤ) = d % (σ : ℤ)

@[simp] theorem isPeriodicStrip_iff {I J : Set ℤ} {σ : ℕ} {d : ℤ} {A : Set ℕ}
    {K : Subsemiheap E} :
    IsPeriodicStrip I J σ d A K ↔
      ∀ i j : ℤ, a i j ∈ K ↔
        i ∈ I ∧ j ∈ J ∧ (i % (σ : ℤ)).toNat ∈ A ∧ (j - i) % (σ : ℤ) = d % (σ : ℤ) := Iff.rfl

private lemma upward_closed_of_univ_or_Ici {I : Set ℤ}
    (hI : I = Set.univ ∨ ∃ i₀ : ℤ, I = Set.Ici i₀) {x y : ℤ} (hx : x ∈ I) (hxy : x ≤ y) :
    y ∈ I := by
  rcases hI with rfl | ⟨i₀, rfl⟩
  · exact Set.mem_univ y
  · exact le_trans hx hxy

private lemma emod_eq_of_sub_emod_eq {x y z : ℤ} {σ : ℕ}
    (h : (x - y) % (σ : ℤ) = 0) : (z + x - y) % (σ : ℤ) = z % (σ : ℤ) := by
  have hdvd : (σ : ℤ) ∣ (x - y) := Int.dvd_of_emod_eq_zero h
  rcases hdvd with ⟨c, hc⟩
  rw [show z + x - y = z + c * (σ : ℤ) by linarith, Int.add_mul_emod_self_right]

/-- Every periodic strip over upward-closed intervals $I, J \in \{\mathbb{Z}\} \cup
\{[c, \infty) : c \in \mathbb{Z}\}$ is a genuine `Subsemiheap E`. -/
def periodicStripSubsemiheap (I J : Set ℤ)
    (hI : I = Set.univ ∨ ∃ i₀ : ℤ, I = Set.Ici i₀)
    (hJ : J = Set.univ ∨ ∃ j₀ : ℤ, J = Set.Ici j₀)
    (σ : ℕ) (d : ℤ) (A : Set ℕ) : Subsemiheap E where
  carrier := {x : E | x.left ∈ I ∧ x.right ∈ J ∧
    (x.left % (σ : ℤ)).toNat ∈ A ∧ (x.right - x.left) % (σ : ℤ) = d % (σ : ℤ)}
  triple_mem' := by
    rintro x₁ x₂ x₃ ⟨hi₁, hj₁, hA₁, hd₁⟩ ⟨hi₂, hj₂, hA₂, hd₂⟩ ⟨hi₃, hj₃, hA₃, hd₃⟩
    have hdiff : ((Semiheap.triple x₁ x₂ x₃).right - (Semiheap.triple x₁ x₂ x₃).left) % (σ : ℤ) =
        d % (σ : ℤ) := by
      have hlin : (Semiheap.triple x₁ x₂ x₃).right - (Semiheap.triple x₁ x₂ x₃).left =
          (x₁.right - x₁.left) - (x₂.right - x₂.left) + (x₃.right - x₃.left) := by
        rw [triple_E_eq]
        simp only [ExtendedBicyclic.mul_left, ExtendedBicyclic.mul_right,
          ExtendedBicyclic.star_left, ExtendedBicyclic.star_right]
        omega
      rw [hlin, Int.add_emod, Int.sub_emod, hd₁, hd₂, hd₃, sub_self, Int.zero_emod, zero_add,
        Int.emod_emod]
    have hsub12 : ((x₂.right - x₂.left) - (x₁.right - x₁.left)) % (σ : ℤ) = 0 := by
      rw [Int.sub_emod, hd₂, hd₁, sub_self, Int.zero_emod]
    have h1 : x₁ = a x₁.left x₁.right := (a_eta x₁).symm
    have h2 : x₂ = a x₂.left x₂.right := (a_eta x₂).symm
    have h3 : x₃ = a x₃.left x₃.right := (a_eta x₃).symm
    rw [h1, h2, h3] at hdiff ⊢
    by_cases hqj : x₂.right ≤ x₁.right
    · by_cases hr : x₃.left ≤ x₂.left + x₁.right - x₂.right
      · rw [triple_a_case1 hqj hr] at hdiff ⊢
        refine ⟨hi₁, upward_closed_of_univ_or_Ici hJ hj₃ (by simp only [a_right]; omega), hA₁,
          hdiff⟩
      · rw [triple_a_case2 hqj (by omega)] at hdiff ⊢
        have hmod : (x₁.left + x₃.left - x₂.left - x₁.right + x₂.right) % (σ : ℤ) =
            x₃.left % (σ : ℤ) := by
          have hEq : x₁.left + x₃.left - x₂.left - x₁.right + x₂.right =
              x₃.left + (x₂.right - x₂.left) - (x₁.right - x₁.left) := by omega
          rw [hEq]
          exact emod_eq_of_sub_emod_eq hsub12
        refine ⟨upward_closed_of_univ_or_Ici hI hi₁ (by simp only [a_left]; omega), hj₃, ?_, hdiff⟩
        simpa only [a_left, hmod] using hA₃
    · by_cases hpr : x₂.left ≤ x₃.left
      · rw [triple_a_case3 (by omega) hpr] at hdiff ⊢
        have hmod : (x₁.left + x₂.right - x₁.right + x₃.left - x₂.left) % (σ : ℤ) =
            x₃.left % (σ : ℤ) := by
          have hEq : x₁.left + x₂.right - x₁.right + x₃.left - x₂.left =
              x₃.left + (x₂.right - x₂.left) - (x₁.right - x₁.left) := by omega
          rw [hEq]
          exact emod_eq_of_sub_emod_eq hsub12
        refine ⟨upward_closed_of_univ_or_Ici hI hi₁ (by simp only [a_left]; omega), hj₃, ?_, hdiff⟩
        simpa only [a_left, hmod] using hA₃
      · rw [triple_a_case4 (by omega) (by omega)] at hdiff ⊢
        have hmod : (x₁.left + x₂.right - x₁.right) % (σ : ℤ) = x₂.left % (σ : ℤ) := by
          have hEq : x₁.left + x₂.right - x₁.right =
              x₂.left + (x₂.right - x₂.left) - (x₁.right - x₁.left) := by omega
          rw [hEq]
          exact emod_eq_of_sub_emod_eq hsub12
        refine ⟨upward_closed_of_univ_or_Ici hI hi₁ (by simp only [a_left]; omega),
          upward_closed_of_univ_or_Ici hJ hj₃ (by simp only [a_right]; omega), ?_, hdiff⟩
        simpa only [a_left, hmod] using hA₂

/-- `periodicStripSubsemiheap` satisfies `IsPeriodicStrip`. -/
theorem isPeriodicStrip_periodicStripSubsemiheap (I J : Set ℤ)
    (hI : I = Set.univ ∨ ∃ i₀ : ℤ, I = Set.Ici i₀)
    (hJ : J = Set.univ ∨ ∃ j₀ : ℤ, J = Set.Ici j₀)
    (σ : ℕ) (d : ℤ) (A : Set ℕ) :
    IsPeriodicStrip I J σ d A (periodicStripSubsemiheap I J hI hJ σ d A) :=
  fun _ _ ↦ Iff.rfl

private lemma mem_quadrant_of_mem_periodic {i₀ j₀ : ℤ} {σ : ℕ} {hσ : 0 < σ}
    {A : Set ℕ} {hA : ∀ k ∈ A, k < σ} {x : E}
    (hx : x ∈ periodicSubsemiheap i₀ j₀ σ hσ A hA) : i₀ ≤ x.left ∧ j₀ ≤ x.right := by
  rw [mem_periodicSubsemiheap_iff] at hx
  rcases hx with ⟨k, _, hgrid⟩
  rw [mem_gridSubsemiheap_iff_mod] at hgrid
  omega

/-- Every diagonal tail below $(i_0, j_0)$ adjoined to a corner-containing periodic quadrant
`periodicSubsemiheap i₀ j₀ σ hσ A hA` ($0 \in A$) is a genuine `Subsemiheap E`. -/
def diagTailPlusPeriodicSubsemiheap (i₀ j₀ : ℤ) (S : Set ℤ) (hS : ∀ k ∈ S, k < j₀)
    (σ : ℕ) (hσ : 0 < σ) (A : Set ℕ) (hA : ∀ k ∈ A, k < σ) (h0A : 0 ∈ A) : Subsemiheap E where
  carrier := {x : E | (x.left - x.right = i₀ - j₀ ∧ x.right ∈ S) ∨
    x ∈ periodicSubsemiheap i₀ j₀ σ hσ A hA}
  triple_mem' := by
    let P := periodicSubsemiheap i₀ j₀ σ hσ A hA
    have h0P : a i₀ j₀ ∈ P := mem_periodicSubsemiheap_iff.mpr
      ⟨0, h0A, mem_gridSubsemiheap_iff.mpr ⟨0, 0, by simp⟩⟩
    rintro x y z (⟨hx1, hx2⟩ | hxP) (⟨hy1, hy2⟩ | hyP) (⟨hz1, hz2⟩ | hzP)
    · have hD : ∀ u : E, u.left - u.right = i₀ - j₀ ∧ u.right ∈ S →
          u ∈ diagSubsemiheap (i₀ - j₀) 0 S := fun u ⟨hu1, hu2⟩ ↦
        mem_diagSubsemiheap_iff.mpr ⟨u.right, hu2, by ext <;> simp only [a_left, a_right] <;> omega⟩
      have ht := (diagSubsemiheap (i₀ - j₀) 0 S).triple_mem
        (hD x ⟨hx1, hx2⟩) (hD y ⟨hy1, hy2⟩) (hD z ⟨hz1, hz2⟩)
      rw [mem_diagSubsemiheap_iff] at ht
      rcases ht with ⟨j, hjS, hEq⟩
      exact Or.inl ⟨by rw [hEq]; simp, by rw [hEq]; simpa using hjS⟩
    · have hxb := hS x.right hx2; have hyb := hS y.right hy2
      have hzb := mem_quadrant_of_mem_periodic hzP
      have hEq : Semiheap.triple x y z = Semiheap.triple (a i₀ j₀) (a i₀ j₀) z := by
        rw [triple_E_eq, triple_E_eq]
        ext <;> simp only [a_left, a_right, ExtendedBicyclic.mul_left, ExtendedBicyclic.mul_right,
          ExtendedBicyclic.star_left, ExtendedBicyclic.star_right] <;> omega
      exact Or.inr (hEq ▸ P.triple_mem h0P h0P hzP)
    · have hxb := hS x.right hx2; have hzb := hS z.right hz2
      have hyb := mem_quadrant_of_mem_periodic hyP
      have hEq : Semiheap.triple x y z = Semiheap.triple (a i₀ j₀) y (a i₀ j₀) := by
        rw [triple_E_eq, triple_E_eq]
        ext <;> simp only [a_left, a_right, ExtendedBicyclic.mul_left, ExtendedBicyclic.mul_right,
          ExtendedBicyclic.star_left, ExtendedBicyclic.star_right] <;> omega
      exact Or.inr (hEq ▸ P.triple_mem h0P hyP h0P)
    · have hxb := hS x.right hx2
      have hyb := mem_quadrant_of_mem_periodic hyP
      have hzb := mem_quadrant_of_mem_periodic hzP
      have hEq : Semiheap.triple x y z = Semiheap.triple (a i₀ j₀) y z := by
        rw [triple_E_eq, triple_E_eq]
        ext <;> simp only [a_left, a_right, ExtendedBicyclic.mul_left, ExtendedBicyclic.mul_right,
          ExtendedBicyclic.star_left, ExtendedBicyclic.star_right] <;> omega
      exact Or.inr (hEq ▸ P.triple_mem h0P hyP hzP)
    · have hyb := hS y.right hy2; have hzb := hS z.right hz2
      have hxb := mem_quadrant_of_mem_periodic hxP
      have hEq : Semiheap.triple x y z = Semiheap.triple x (a i₀ j₀) (a i₀ j₀) := by
        rw [triple_E_eq, triple_E_eq]
        ext <;> simp only [a_left, a_right, ExtendedBicyclic.mul_left, ExtendedBicyclic.mul_right,
          ExtendedBicyclic.star_left, ExtendedBicyclic.star_right] <;> omega
      exact Or.inr (hEq ▸ P.triple_mem hxP h0P h0P)
    · have hyb := hS y.right hy2
      have hxb := mem_quadrant_of_mem_periodic hxP
      have hzb := mem_quadrant_of_mem_periodic hzP
      have hEq : Semiheap.triple x y z = Semiheap.triple x (a i₀ j₀) z := by
        rw [triple_E_eq, triple_E_eq]
        ext <;> simp only [a_left, a_right, ExtendedBicyclic.mul_left, ExtendedBicyclic.mul_right,
          ExtendedBicyclic.star_left, ExtendedBicyclic.star_right] <;> omega
      exact Or.inr (hEq ▸ P.triple_mem hxP h0P hzP)
    · have hzb := hS z.right hz2
      have hxb := mem_quadrant_of_mem_periodic hxP
      have hyb := mem_quadrant_of_mem_periodic hyP
      have hEq : Semiheap.triple x y z = Semiheap.triple x y (a i₀ j₀) := by
        rw [triple_E_eq, triple_E_eq]
        ext <;> simp only [a_left, a_right, ExtendedBicyclic.mul_left, ExtendedBicyclic.mul_right,
          ExtendedBicyclic.star_left, ExtendedBicyclic.star_right] <;> omega
      exact Or.inr (hEq ▸ P.triple_mem hxP hyP h0P)
    · exact Or.inr (P.triple_mem hxP hyP hzP)

@[simp] theorem mem_diagTailPlusPeriodicSubsemiheap_iff {i₀ j₀ : ℤ} {S : Set ℤ}
    {hS : ∀ k ∈ S, k < j₀} {σ : ℕ} {hσ : 0 < σ} {A : Set ℕ} {hA : ∀ k ∈ A, k < σ}
    {h0A : 0 ∈ A} {i j : ℤ} :
    a i j ∈ diagTailPlusPeriodicSubsemiheap i₀ j₀ S hS σ hσ A hA h0A ↔
      (i - j = i₀ - j₀ ∧ j ∈ S) ∨ a i j ∈ periodicSubsemiheap i₀ j₀ σ hσ A hA := Iff.rfl

private lemma diagOffset_triple_eq (x y z : E) :
    (Semiheap.triple x y z).right - (Semiheap.triple x y z).left =
      (x.right - x.left) - (y.right - y.left) + (z.right - z.left) := by
  rw [triple_E_eq]
  simp only [ExtendedBicyclic.mul_left, ExtendedBicyclic.mul_right,
    ExtendedBicyclic.star_left, ExtendedBicyclic.star_right]
  omega

private lemma exists_global_period {K : Subsemiheap E} {x₀ y₀ : E} (hx₀ : x₀ ∈ K) (hy₀ : y₀ ∈ K)
    (hne : x₀.left - x₀.right ≠ y₀.left - y₀.right) :
    ∃ (σ : ℕ) (_ : 0 < σ) (x₁ : E),
      x₁ ∈ K ∧
      (x₁.right - x₁.left) - (x₀.right - x₀.left) = (σ : ℤ) ∧
      ∀ x ∈ K, (x.right - x.left) % (σ : ℤ) = (x₀.right - x₀.left) % (σ : ℤ) := by
  have hneg : ∀ s : ℤ, (∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = s) →
      ∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = -s := by
    rintro s ⟨x, hx, rfl⟩
    exact ⟨Semiheap.triple x₀ x x₀, K.triple_mem hx₀ hx hx₀, by rw [diagOffset_triple_eq]; omega⟩
  have hadd : ∀ s₁ s₂ : ℤ,
      (∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = s₁) →
      (∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = s₂) →
      ∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = s₁ + s₂ := by
    rintro s₁ s₂ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
    exact ⟨Semiheap.triple x₁ x₀ x₂, K.triple_mem hx₁ hx₀ hx₂, by rw [diagOffset_triple_eq]; omega⟩
  have hex_pos : ∃ k : ℕ, 0 < k ∧
      ∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = (k : ℤ) := by
    set t := (y₀.right - y₀.left) - (x₀.right - x₀.left)
    have htne : t ≠ 0 := by omega
    rcases lt_or_gt_of_ne htne with hlt | hgt
    · obtain ⟨z, hz, hzt⟩ := hneg t ⟨y₀, hy₀, rfl⟩
      exact ⟨(-t).toNat, by omega, z, hz, by rw [Int.toNat_of_nonneg (by omega)]; exact hzt⟩
    · exact ⟨t.toNat, by omega, y₀, hy₀, by rw [Int.toNat_of_nonneg (by omega)]⟩
  classical
  let σ : ℕ := Nat.find hex_pos
  have hσspec := Nat.find_spec hex_pos
  have hσpos : 0 < σ := hσspec.1
  obtain ⟨x₁, hx₁, hx₁off⟩ := hσspec.2
  have hσmin : ∀ k : ℕ, 0 < k →
      (∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = (k : ℤ)) → σ ≤ k :=
    fun k hk hx ↦ Nat.find_min' hex_pos ⟨hk, hx⟩
  have hzsmul : ∀ c : ℤ, ∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = c * (σ : ℤ) := by
    have hnat : ∀ n : ℕ, ∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = (n : ℤ) * σ := by
      intro n
      induction n with
      | zero => exact ⟨x₀, hx₀, by simp⟩
      | succ n ih =>
        have h' := hadd ((n : ℤ) * σ) σ ih ⟨x₁, hx₁, hx₁off⟩
        simpa only [Nat.cast_succ, add_mul, one_mul] using h'
    intro c
    rcases Int.natAbs_eq c with hc | hc
    · rw [hc]; exact hnat c.natAbs
    · rw [hc, neg_mul]; exact hneg _ (hnat c.natAbs)
  refine ⟨σ, hσpos, x₁, hx₁, hx₁off, fun x hx ↦ ?_⟩
  set t := (x.right - x.left) - (x₀.right - x₀.left)
  set rem := t % (σ : ℤ)
  have hrem0 : 0 ≤ rem := Int.emod_nonneg t (by exact_mod_cast (ne_of_gt hσpos))
  have hremlt : rem < (σ : ℤ) := Int.emod_lt_of_pos t (by exact_mod_cast hσpos)
  obtain ⟨y, hy, hyoff⟩ := hzsmul (-(t / (σ : ℤ)))
  have hcomb : ∃ z ∈ K, (z.right - z.left) - (x₀.right - x₀.left) = rem := by
    refine ⟨Semiheap.triple x x₀ y, K.triple_mem hx hx₀ hy, ?_⟩
    rw [diagOffset_triple_eq]
    have hdiv := Int.emod_add_mul_ediv t (σ : ℤ)
    linarith
  have hrem_zero : rem = 0 := by
    by_contra hne'
    have hle := hσmin rem.toNat (by omega) (by
      rcases hcomb with ⟨z, hz, hzoff⟩
      exact ⟨z, hz, by rw [Int.toNat_of_nonneg hrem0]; exact hzoff⟩)
    omega
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero hrem_zero
  have h1 : x.right - x.left = (x₀.right - x₀.left) + c * (σ : ℤ) := by linarith
  rw [h1, Int.add_mul_emod_self_right]

private lemma period_eq_of_grid_and_mod {K L : Subsemiheap E} {σ σ' : ℕ}
    (hσ' : 0 < σ') {x₀ x₁ : E} {p q d₀ d' : ℤ}
    (hLK : L ≤ K) (hx₀L : x₀ ∈ L) (hx₁L : x₁ ∈ L)
    (hdiff : (x₁.right - x₁.left) - (x₀.right - x₀.left) = (σ : ℤ))
    (hmodK : ∀ x ∈ K, (x.right - x.left) % (σ : ℤ) = d₀ % (σ : ℤ))
    (hgrid : gridSubsemiheap p q σ' hσ' ≤ L)
    (hmodL : ∀ x ∈ L, (x.right - x.left) % (σ' : ℤ) = d' % (σ' : ℤ)) : σ' = σ := by
  have hp0 : a p q ∈ K := hLK (hgrid (mem_gridSubsemiheap_iff.mpr ⟨0, 0, by simp⟩))
  have hp1 : a p (q + σ') ∈ K := hLK (hgrid (mem_gridSubsemiheap_iff.mpr ⟨0, 1, by simp⟩))
  have h1 := hmodK (a p q) hp0
  have h2 := hmodK (a p (q + σ')) hp1
  simp only [a_left, a_right] at h1 h2
  have hσ_dvd : σ ∣ σ' := by
    have hz : ((σ' : ℤ)) % (σ : ℤ) = 0 := by
      have hEq : (σ' : ℤ) = (q + (σ' : ℤ) - p) - (q - p) := by ring
      rw [hEq, Int.sub_emod, h2, h1, sub_self, Int.zero_emod]
    exact Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero hz)
  have h3 := hmodL x₀ hx₀L
  have h4 := hmodL x₁ hx₁L
  have hσ'_dvd : σ' ∣ σ := by
    have hz : (σ : ℤ) % (σ' : ℤ) = 0 := by
      rw [← hdiff, Int.sub_emod, h4, h3, sub_self, Int.zero_emod]
    exact Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero hz)
  exact Nat.dvd_antisymm hσ'_dvd hσ_dvd

private lemma quadrantCut_periodic_core {K : Subsemiheap E} {σ : ℕ} (hσ : 0 < σ)
    {x₀ x₁ : E} (hdiff : (x₁.right - x₁.left) - (x₀.right - x₀.left) = (σ : ℤ))
    (hmodK : ∀ x ∈ K, (x.right - x.left) % (σ : ℤ) = (x₀.right - x₀.left) % (σ : ℤ))
    {n : ℕ} (hx₀n : x₀ ∈ quadrantCut K (-(n : ℤ)) (-(n : ℤ)))
    (hx₁n : x₁ ∈ quadrantCut K (-(n : ℤ)) (-(n : ℤ))) :
    let Kn := quadrantCut K (-(n : ℤ)) (-(n : ℤ))
    let P : Set E := {x : E | x ∈ K ∧ a (x.left + σ) x.right ∈ K ∧ a x.left (x.right + σ) ∈ K}
    ((Kn : Set E) ⊆ P) ∨
    (∃ (i₀ j₀ : ℤ) (A : Set ℕ) (hA : ∀ k ∈ A, k < σ),
      0 ∈ A ∧
      (P ∩ (Kn : Set E) = (periodicSubsemiheap i₀ j₀ σ hσ A hA : Set E)) ∧
      ∀ x ∈ Kn, x ∉ P → x.left - x.right = i₀ - j₀ ∧ x.left < i₀ ∧ x.right < j₀) := by
  intro Kn P
  have hKn_le : Kn ≤ K := fun _ hx ↦ (mem_quadrantCut_iff.mp hx).1
  have hcase1 : IsCase1 Kn := isCase1_iff.mpr
    ⟨⟨x₀, hx₀n⟩,
     hasRowLowerBound_iff.mpr ⟨-(n : ℤ), fun _ hx ↦ (mem_quadrantCut_iff.mp hx).2.1⟩,
     hasColLowerBound_iff.mpr ⟨-(n : ℤ), fun _ hx ↦ (mem_quadrantCut_iff.mp hx).2.2⟩⟩
  obtain ⟨α, β, hq⟩ := isCase1_iff_exists_isQuadrantWithMin.mp hcase1
  have hnot_diag : ∀ J : Set ℤ, Kn ≠ diagSubsemiheap α β J := by
    intro J hEq
    have hx₀' : x₀ ∈ diagSubsemiheap α β J := hEq ▸ (show x₀ ∈ Kn from hx₀n)
    have hx₁' : x₁ ∈ diagSubsemiheap α β J := hEq ▸ (show x₁ ∈ Kn from hx₁n)
    rw [mem_diagSubsemiheap_iff] at hx₀' hx₁'
    rcases hx₀' with ⟨j₀, _, hj₀⟩
    rcases hx₁' with ⟨j₁, _, hj₁⟩
    rw [hj₀, hj₁] at hdiff
    simp only [a_left, a_right] at hdiff
    omega
  rcases quadrant_surviving_cases hq with h111 | h112 | h113 | h331 | h333
  · exact absurd (lem_case1_1_1_eq_diagSubsemiheap h111) (hnot_diag _)
  · exact absurd (case1_1_2_eq_diagSubsemiheap h112).1 (hnot_diag _)
  · rcases prop_case1_1_3 h113 with ⟨S, _, _, hEq⟩ |
        ⟨k₀, hk₀, S, hS, σ', hσ', A, hA, h0S, h0A, hEq⟩
    · exact absurd hEq (hnot_diag _)
    · have hσeq : σ' = σ := period_eq_of_grid_and_mod hσ' hKn_le hx₀n hx₁n hdiff hmodK
        (p := α + k₀) (q := β + k₀) (d' := β - α)
        (fun x hx ↦ hEq ▸ mem_diagPlusPeriodicSubsemiheap_iff.mpr
          (Or.inr (mem_periodicSubsemiheap_iff.mpr
            ⟨0, h0A, by simpa only [Nat.cast_zero, add_zero] using hx⟩)))
        (fun x hx ↦ by
          rw [hEq, mem_diagPlusPeriodicSubsemiheap_iff] at hx
          rcases hx with ⟨s, _, rfl⟩ | hper
          · simp only [a_left, a_right]; congr 1; omega
          · rw [mem_periodicSubsemiheap_iff] at hper
            rcases hper with ⟨r, _, hgrid⟩
            rcases mem_gridSubsemiheap_iff.mp hgrid with ⟨ℓ, m, rfl⟩
            simp only [a_left, a_right]
            rw [show β + (k₀ : ℤ) + (r : ℤ) + (m : ℤ) * (σ' : ℤ) -
                (α + (k₀ : ℤ) + (r : ℤ) + (ℓ : ℤ) * (σ' : ℤ)) =
                (β - α) + ((m : ℤ) - ℓ) * (σ' : ℤ) by ring, Int.add_mul_emod_self_right])
      subst σ'
      refine Or.inr ⟨α + k₀, β + k₀, A, hA, h0A, ?_, ?_⟩
      · ext x
        simp only [Set.mem_inter_iff, SetLike.mem_coe, P, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨_, _, hxs⟩, hxKn⟩
          have hxKn' := hEq ▸ hxKn
          rw [mem_diagPlusPeriodicSubsemiheap_iff] at hxKn'
          rcases hxKn' with ⟨s, hsS, rfl⟩ | hper
          · exfalso
            have hslt : s < k₀ := hS s hsS
            have hyKn : a (α + s) (β + s + σ) ∈ Kn :=
              mem_quadrantCut_iff.mpr ⟨hxs, (mem_quadrantCut_iff.mp hxKn).2.1,
                by have := (mem_quadrantCut_iff.mp hxKn).2.2; simp only [a_right] at this ⊢; omega⟩
            rw [hEq, mem_diagPlusPeriodicSubsemiheap_iff] at hyKn
            rcases hyKn with ⟨s', _, hEq'⟩ | hper'
            · rw [a_inj] at hEq'; omega
            · have hle := mem_quadrant_of_mem_periodic hper'
              simp only [a_left] at hle; omega
          · exact hper
        · intro hxper
          have hxKn : x ∈ Kn := hEq ▸ mem_diagPlusPeriodicSubsemiheap_iff.mpr (Or.inr hxper)
          rw [mem_periodicSubsemiheap_iff] at hxper
          rcases hxper with ⟨r, hrA, hgrid⟩
          rcases mem_gridSubsemiheap_iff.mp hgrid with ⟨ℓ, m, rfl⟩
          have hx1 : a (α + k₀ + r + (ℓ : ℤ) * σ + σ) (β + k₀ + r + (m : ℤ) * σ) ∈ Kn := by
            rw [hEq, mem_diagPlusPeriodicSubsemiheap_iff]
            refine Or.inr (mem_periodicSubsemiheap_iff.mpr
              ⟨r, hrA, mem_gridSubsemiheap_iff.mpr ⟨ℓ + 1, m, ?_⟩⟩)
            push_cast; congr 1; ring
          have hx2 : a (α + k₀ + r + (ℓ : ℤ) * σ) (β + k₀ + r + (m : ℤ) * σ + σ) ∈ Kn := by
            rw [hEq, mem_diagPlusPeriodicSubsemiheap_iff]
            refine Or.inr (mem_periodicSubsemiheap_iff.mpr
              ⟨r, hrA, mem_gridSubsemiheap_iff.mpr ⟨ℓ, m + 1, ?_⟩⟩)
            push_cast; congr 1; ring
          exact ⟨⟨hKn_le hxKn, hKn_le hx1, hKn_le hx2⟩, hxKn⟩
      · intro x hxKn hxnotP
        have hxKn' := hEq ▸ hxKn
        rw [mem_diagPlusPeriodicSubsemiheap_iff] at hxKn'
        rcases hxKn' with ⟨s, hsS, rfl⟩ | hper
        · have hslt : s < k₀ := hS s hsS
          simp only [a_left, a_right]; omega
        · exfalso
          apply hxnotP
          rw [mem_periodicSubsemiheap_iff] at hper
          rcases hper with ⟨r, hrA, hgrid⟩
          rcases mem_gridSubsemiheap_iff.mp hgrid with ⟨ℓ, m, rfl⟩
          have hx1 : a (α + k₀ + r + (ℓ : ℤ) * σ + σ) (β + k₀ + r + (m : ℤ) * σ) ∈ Kn := by
            rw [hEq, mem_diagPlusPeriodicSubsemiheap_iff]
            refine Or.inr (mem_periodicSubsemiheap_iff.mpr
              ⟨r, hrA, mem_gridSubsemiheap_iff.mpr ⟨ℓ + 1, m, ?_⟩⟩)
            push_cast; congr 1; ring
          have hx2 : a (α + k₀ + r + (ℓ : ℤ) * σ) (β + k₀ + r + (m : ℤ) * σ + σ) ∈ Kn := by
            rw [hEq, mem_diagPlusPeriodicSubsemiheap_iff]
            refine Or.inr (mem_periodicSubsemiheap_iff.mpr
              ⟨r, hrA, mem_gridSubsemiheap_iff.mpr ⟨ℓ, m + 1, ?_⟩⟩)
            push_cast; congr 1; ring
          exact ⟨hKn_le hxKn, hKn_le hx1, hKn_le hx2⟩
  · obtain ⟨σ', hσ2, d', hd', A, hA, hd0, h0A, _, hEq⟩ := case3_3_1_classification h331
    have hσ' : 0 < σ' := by omega
    have hσeq : σ' = σ := period_eq_of_grid_and_mod hσ' hKn_le hx₀n hx₁n hdiff hmodK
      (p := α) (q := β + d') (d' := β + d' - α)
      (fun x hx ↦ hEq ▸ mem_shiftedPeriodicSubsemiheap_iff.mpr
        ⟨0, h0A, by rwa [Nat.cast_zero, add_zero, zero_add, Nat.mod_eq_of_lt hd']⟩)
      (fun x hx ↦ by
        rw [hEq, mem_shiftedPeriodicSubsemiheap_iff] at hx
        rcases hx with ⟨k, _, hgrid⟩
        rcases mem_gridSubsemiheap_iff.mp hgrid with ⟨ℓ, m, rfl⟩
        simp only [a_left, a_right]
        have hdm : (((k + d') / σ' : ℕ) : ℤ) * (σ' : ℤ) + (((k + d') % σ' : ℕ) : ℤ) =
            (k : ℤ) + (d' : ℤ) := by
          exact_mod_cast (by simpa [mul_comm] using Nat.div_add_mod (k + d') σ')
        rw [show β + (((k + d') % σ' : ℕ) : ℤ) + (m : ℤ) * (σ' : ℤ) -
            (α + (k : ℤ) + (ℓ : ℤ) * (σ' : ℤ)) =
            (β + (d' : ℤ) - α) + ((m : ℤ) - ℓ - (((k + d') / σ' : ℕ) : ℤ)) * (σ' : ℤ) by
              linarith,
          Int.add_mul_emod_self_right])
    subst σ'
    refine Or.inl fun x hxKn ↦ ?_
    have hx' : x ∈ shiftedPeriodicSubsemiheap α β σ hσ' d' A hA :=
      hEq ▸ SetLike.mem_coe.mp hxKn
    rw [mem_shiftedPeriodicSubsemiheap_iff] at hx'
    rcases hx' with ⟨k, hkA, hgrid⟩
    rcases mem_gridSubsemiheap_iff.mp hgrid with ⟨ℓ, m, rfl⟩
    have hx1 : a (α + k + (ℓ : ℤ) * σ + σ) (β + ((k + d') % σ : ℕ) + (m : ℤ) * σ) ∈ Kn := by
      rw [hEq, mem_shiftedPeriodicSubsemiheap_iff]
      refine ⟨k, hkA, mem_gridSubsemiheap_iff.mpr ⟨ℓ + 1, m, ?_⟩⟩
      push_cast; congr 1; ring
    have hx2 : a (α + k + (ℓ : ℤ) * σ) (β + ((k + d') % σ : ℕ) + (m : ℤ) * σ + σ) ∈ Kn := by
      rw [hEq, mem_shiftedPeriodicSubsemiheap_iff]
      refine ⟨k, hkA, mem_gridSubsemiheap_iff.mpr ⟨ℓ, m + 1, ?_⟩⟩
      push_cast; congr 1; ring
    exact ⟨hKn_le hxKn, hKn_le hx1, hKn_le hx2⟩
  · obtain ⟨σ', hσ', A, hA, h0A, hEq⟩ := isCase3_3_3_iff_periodicSubsemiheap.mp h333
    have hσeq : σ' = σ := period_eq_of_grid_and_mod hσ' hKn_le hx₀n hx₁n hdiff hmodK
      (p := α) (q := β) (d' := β - α)
      (fun x hx ↦ hEq ▸ mem_periodicSubsemiheap_iff.mpr
        ⟨0, h0A, by simpa only [Nat.cast_zero, add_zero] using hx⟩)
      (fun x hx ↦ by
        rw [hEq, mem_periodicSubsemiheap_iff] at hx
        rcases hx with ⟨k, _, hgrid⟩
        rcases mem_gridSubsemiheap_iff.mp hgrid with ⟨ℓ, m, rfl⟩
        simp only [a_left, a_right]
        rw [show β + (k : ℤ) + (m : ℤ) * (σ' : ℤ) - (α + (k : ℤ) + (ℓ : ℤ) * (σ' : ℤ)) =
            (β - α) + ((m : ℤ) - ℓ) * (σ' : ℤ) by ring, Int.add_mul_emod_self_right])
    subst σ'
    refine Or.inl fun x hxKn ↦ ?_
    have hx' : x ∈ periodicSubsemiheap α β σ hσ' A hA :=
      hEq ▸ SetLike.mem_coe.mp hxKn
    rw [mem_periodicSubsemiheap_iff] at hx'
    rcases hx' with ⟨k, hkA, hgrid⟩
    rcases mem_gridSubsemiheap_iff.mp hgrid with ⟨ℓ, m, rfl⟩
    have hx1 : a (α + k + (ℓ : ℤ) * σ + σ) (β + k + (m : ℤ) * σ) ∈ Kn := by
      rw [hEq, mem_periodicSubsemiheap_iff]
      refine ⟨k, hkA, mem_gridSubsemiheap_iff.mpr ⟨ℓ + 1, m, ?_⟩⟩
      push_cast; congr 1; ring
    have hx2 : a (α + k + (ℓ : ℤ) * σ) (β + k + (m : ℤ) * σ + σ) ∈ Kn := by
      rw [hEq, mem_periodicSubsemiheap_iff]
      refine ⟨k, hkA, mem_gridSubsemiheap_iff.mpr ⟨ℓ, m + 1, ?_⟩⟩
      push_cast; congr 1; ring
    exact ⟨hKn_le hxKn, hKn_le hx1, hKn_le hx2⟩

private lemma isPeriodicStrip_of_periodic_core {K : Subsemiheap E} (hne : (K : Set E).Nonempty)
    {σ : ℕ} (hσ : 0 < σ) {d : ℤ}
    (hmodK : ∀ x ∈ K, (x.right - x.left) % (σ : ℤ) = d % (σ : ℤ))
    (hshiftI : ∀ i j : ℤ, a i j ∈ K → a (i + σ) j ∈ K)
    (hshiftJ : ∀ i j : ℤ, a i j ∈ K → a i (j + σ) ∈ K) :
    ∃ (I J : Set ℤ) (A : Set ℕ) (_ : ∀ k ∈ A, k < σ),
      (I = Set.univ ∨ ∃ i₀ : ℤ, I = Set.Ici i₀) ∧
      (J = Set.univ ∨ ∃ j₀ : ℤ, J = Set.Ici j₀) ∧
      A.Nonempty ∧ IsPeriodicStrip I J σ d A K := by
  classical
  let I : Set ℤ := if h : HasRowLowerBound K then Set.Ici (rowMin K hne h) else Set.univ
  let J : Set ℤ := if h : HasColLowerBound K then Set.Ici (colMin K hne h) else Set.univ
  let A : Set ℕ := {k : ℕ | k < σ ∧ ∃ i j : ℤ, a i j ∈ K ∧ (i % (σ : ℤ)).toNat = k}
  have hσz : (0 : ℤ) < σ := Int.natCast_pos.mpr hσ
  have hI_form : I = Set.univ ∨ ∃ i₀ : ℤ, I = Set.Ici i₀ := by
    by_cases h : HasRowLowerBound K
    · exact Or.inr ⟨rowMin K hne h, by simp only [I, h, ↓reduceDIte]⟩
    · exact Or.inl (by simp only [I, h, ↓reduceDIte])
  have hJ_form : J = Set.univ ∨ ∃ j₀ : ℤ, J = Set.Ici j₀ := by
    by_cases h : HasColLowerBound K
    · exact Or.inr ⟨colMin K hne h, by simp only [J, h, ↓reduceDIte]⟩
    · exact Or.inl (by simp only [J, h, ↓reduceDIte])
  have hA_lt : ∀ k ∈ A, k < σ := fun _ hk ↦ hk.1
  have hAne : A.Nonempty := by
    rcases hne with ⟨x, hx⟩
    have h0 : 0 ≤ x.left % (σ : ℤ) := Int.emod_nonneg x.left (ne_of_gt hσz)
    have hlt : x.left % (σ : ℤ) < (σ : ℤ) := Int.emod_lt_of_pos x.left hσz
    exact ⟨(x.left % (σ : ℤ)).toNat, by omega, x.left, x.right, by rwa [a_eta], rfl⟩
  have hshiftI_up : ∀ (m : ℕ) (r s : ℤ), a r s ∈ K → a (r + (m : ℤ) * σ) s ∈ K := by
    intro m r s hrs
    induction m with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using hrs
    | succ m ih =>
      have h' := hshiftI _ _ ih
      rwa [show r + (m : ℤ) * (σ : ℤ) + (σ : ℤ) = r + ((m + 1 : ℕ) : ℤ) * (σ : ℤ) by
        push_cast; ring] at h'
  have hshiftJ_up : ∀ (m : ℕ) (r s : ℤ), a r s ∈ K → a r (s + (m : ℤ) * σ) ∈ K := by
    intro m r s hrs
    induction m with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using hrs
    | succ m ih =>
      have h' := hshiftJ _ _ ih
      rwa [show s + (m : ℤ) * (σ : ℤ) + (σ : ℤ) = s + ((m + 1 : ℕ) : ℤ) * (σ : ℤ) by
        push_cast; ring] at h'
  have hshiftI_down_step : ∀ {i₁ j₁ r s : ℤ},
      a i₁ j₁ ∈ K → a r s ∈ K → i₁ + (σ : ℤ) ≤ r → a (r - σ) s ∈ K := by
    intro i₁ j₁ r s h1 hrs hle
    have h1' : a i₁ (j₁ + σ) ∈ K := hshiftJ i₁ j₁ h1
    have ht := K.triple_mem h1' h1 hrs
    rw [triple_a_case2 (by omega) (by omega)] at ht
    rwa [show i₁ + r - i₁ - (j₁ + (σ : ℤ)) + j₁ = r - σ by omega] at ht
  have hshiftJ_down_step : ∀ {i₁ j₁ r s : ℤ},
      a i₁ j₁ ∈ K → a r s ∈ K → j₁ + (σ : ℤ) ≤ s → a r (s - σ) ∈ K := by
    intro i₁ j₁ r s h1 hrs hle
    have h1' : a (i₁ + σ) j₁ ∈ K := hshiftI i₁ j₁ h1
    have ht := K.triple_mem hrs h1 h1'
    rw [triple_a_case1 (by omega) (by omega)] at ht
    rwa [show j₁ + i₁ + s - j₁ - (i₁ + (σ : ℤ)) = s - σ by omega] at ht
  have hshiftI_down : ∀ (m : ℕ) {i₁ j₁ i s : ℤ},
      a i₁ j₁ ∈ K → i₁ ≤ i → a (i + (m : ℤ) * σ) s ∈ K → a i s ∈ K := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ h; simpa only [Nat.cast_zero, zero_mul, add_zero] using h
    | succ m ih =>
      intro i₁ j₁ i s h1 hle hm
      have hstep := hshiftI_down_step h1 hm (by
        have : (0 : ℤ) ≤ (m : ℤ) * (σ : ℤ) :=
          mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg σ)
        push_cast; linarith)
      rw [show i + ((m + 1 : ℕ) : ℤ) * (σ : ℤ) - (σ : ℤ) = i + (m : ℤ) * (σ : ℤ) by
        push_cast; ring] at hstep
      exact ih h1 hle hstep
  have hshiftJ_down : ∀ (m : ℕ) {i₁ j₁ i j : ℤ},
      a i₁ j₁ ∈ K → j₁ ≤ j → a i (j + (m : ℤ) * σ) ∈ K → a i j ∈ K := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ h; simpa only [Nat.cast_zero, zero_mul, add_zero] using h
    | succ m ih =>
      intro i₁ j₁ i j h1 hle hm
      have hstep := hshiftJ_down_step h1 hm (by
        have : (0 : ℤ) ≤ (m : ℤ) * (σ : ℤ) :=
          mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg σ)
        push_cast; linarith)
      rw [show j + ((m + 1 : ℕ) : ℤ) * (σ : ℤ) - (σ : ℤ) = j + (m : ℤ) * (σ : ℤ) by
        push_cast; ring] at hstep
      exact ih h1 hle hstep
  have hex_row_le : ∀ i ∈ I, ∃ i₁ j₁ : ℤ, a i₁ j₁ ∈ K ∧ i₁ ≤ i := by
    intro i hi
    by_cases h : HasRowLowerBound K
    · simp only [I, h, ↓reduceDIte] at hi
      obtain ⟨j₁, hj₁⟩ := exists_mem_rowMin K hne h
      exact ⟨rowMin K hne h, j₁, hj₁, hi⟩
    · by_contra hno
      push Not at hno
      exact h (hasRowLowerBound_iff.mpr
        ⟨i, fun x hx ↦ le_of_lt (hno x.left x.right (by rwa [a_eta]))⟩)
  have hex_col_le : ∀ j ∈ J, ∃ i₁ j₁ : ℤ, a i₁ j₁ ∈ K ∧ j₁ ≤ j := by
    intro j hj
    by_cases h : HasColLowerBound K
    · simp only [J, h, ↓reduceDIte] at hj
      obtain ⟨i₁, hi₁⟩ := exists_mem_colMin K hne h
      exact ⟨i₁, colMin K hne h, hi₁, hj⟩
    · by_contra hno
      push Not at hno
      exact h (hasColLowerBound_iff.mpr
        ⟨j, fun x hx ↦ le_of_lt (hno x.left x.right (by rwa [a_eta]))⟩)
  refine ⟨I, J, A, hA_lt, hI_form, hJ_form, hAne, fun i j ↦ ⟨fun hij ↦ ?_, fun h ↦ ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases h : HasRowLowerBound K
      · simp only [I, h, ↓reduceDIte]
        exact rowMin_le K hne h hij
      · simp only [I, h, ↓reduceDIte]; trivial
    · by_cases h : HasColLowerBound K
      · simp only [J, h, ↓reduceDIte]
        exact colMin_le K hne h hij
      · simp only [J, h, ↓reduceDIte]; trivial
    · have h0 : 0 ≤ i % (σ : ℤ) := Int.emod_nonneg i (ne_of_gt hσz)
      have hlt : i % (σ : ℤ) < (σ : ℤ) := Int.emod_lt_of_pos i hσz
      exact ⟨by omega, i, j, hij, rfl⟩
    · simpa only [a_left, a_right] using hmodK (a i j) hij
  · rcases h with ⟨hiI, hjJ, ⟨_, r, s, hrs, hmod_rs⟩, hdiff_ij⟩
    have hr0 : 0 ≤ r % (σ : ℤ) := Int.emod_nonneg r (ne_of_gt hσz)
    have hi0 : 0 ≤ i % (σ : ℤ) := Int.emod_nonneg i (ne_of_gt hσz)
    have hrmod : r % (σ : ℤ) = i % (σ : ℤ) := by
      have h1 : ((r % (σ : ℤ)).toNat : ℤ) = r % (σ : ℤ) := Int.toNat_of_nonneg hr0
      have h2 : ((i % (σ : ℤ)).toNat : ℤ) = i % (σ : ℤ) := Int.toNat_of_nonneg hi0
      rw [← h1, hmod_rs, h2]
    have hdiv_ir : (σ : ℤ) ∣ (i - r) :=
      Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hrmod, sub_self, Int.zero_emod])
    have his : a i s ∈ K := by
      rcases hdiv_ir with ⟨c, hc⟩
      rcases le_total 0 c with hc0 | hc0
      · have hEq : i = r + (c.toNat : ℤ) * (σ : ℤ) := by
          rw [Int.toNat_of_nonneg hc0]; linarith
        rw [hEq]
        exact hshiftI_up c.toNat r s hrs
      · obtain ⟨i₁, j₁, h1, hi₁⟩ := hex_row_le i hiI
        have hEq : r = i + ((-c).toNat : ℤ) * (σ : ℤ) := by
          rw [Int.toNat_of_nonneg (by omega)]; linarith
        rw [hEq] at hrs
        exact hshiftI_down (-c).toNat h1 hi₁ hrs
    have hdiff_is : (s - i) % (σ : ℤ) = d % (σ : ℤ) := by
      simpa only [a_left, a_right] using hmodK (a i s) his
    have hdiv_js : (σ : ℤ) ∣ (j - s) := by
      have hz : (j - s) % (σ : ℤ) = 0 := by
        rw [show j - s = (j - i) - (s - i) by ring, Int.sub_emod, hdiff_ij, hdiff_is, sub_self,
          Int.zero_emod]
      exact Int.dvd_of_emod_eq_zero hz
    rcases hdiv_js with ⟨c, hc⟩
    rcases le_total 0 c with hc0 | hc0
    · have hEq : j = s + (c.toNat : ℤ) * (σ : ℤ) := by
        rw [Int.toNat_of_nonneg hc0]; linarith
      rw [hEq]
      exact hshiftJ_up c.toNat i s his
    · obtain ⟨i₁, j₁, h1, hj₁⟩ := hex_col_le j hjJ
      have hEq : s = j + ((-c).toNat : ℤ) * (σ : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega)]; linarith
      rw [hEq] at his
      exact hshiftJ_down (-c).toNat h1 hj₁ his

/-- **Complete Explicit Global Classification of All Subsemiheaps of $E$**:
every subsemiheap $K \le E$ has one of four explicit global forms:
1. Empty ($K = \bot$).
2. Arbitrary nonempty diagonal $\{a_{j + d, j} : j \in S\}$ ($S \subseteq \mathbb{Z}$ nonempty).
3. Diagonal tail plus corner-containing periodic quadrant:
   $\{a_{j + i_0 - j_0, j} : j \in S\} \cup \bigcup_{k \in A} K_{i_0 + k, j_0 + k}^\sigma$
   with $S \subseteq (-\infty, j_0)$ and $0 \in A \subseteq \{0, \dots, \sigma - 1\}$.
4. Periodic or shifted-periodic strip `IsPeriodicStrip I J σ d A K` over a quadrant, right
   half-plane, lower half-plane, or full plane ($I, J \in \{\mathbb{Z}\} \cup \{[c, \infty)\}$). -/
theorem thm_global_explicit_classification (K : Subsemiheap E) :
    (K = ⊥) ∨
    (∃ (d : ℤ) (S : Set ℤ),
      S.Nonempty ∧ ∀ i j : ℤ, a i j ∈ K ↔ i - j = d ∧ j ∈ S) ∨
    (∃ (i₀ j₀ : ℤ) (S : Set ℤ) (σ : ℕ) (hσ : 0 < σ) (A : Set ℕ) (hA : ∀ k ∈ A, k < σ),
      (∀ k ∈ S, k < j₀) ∧ 0 ∈ A ∧
        ∀ i j : ℤ, a i j ∈ K ↔
          (i - j = i₀ - j₀ ∧ j ∈ S) ∨ a i j ∈ periodicSubsemiheap i₀ j₀ σ hσ A hA) ∨
    (∃ (I J : Set ℤ) (σ : ℕ) (d : ℤ) (A : Set ℕ),
      0 < σ ∧ (∀ k ∈ A, k < σ) ∧
      (I = Set.univ ∨ ∃ i₀ : ℤ, I = Set.Ici i₀) ∧
      (J = Set.univ ∨ ∃ j₀ : ℤ, J = Set.Ici j₀) ∧
      A.Nonempty ∧ IsPeriodicStrip I J σ d A K) := by
  by_cases hbot : K = ⊥
  · exact Or.inl hbot
  have hne : (K : Set E).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hbot (Subsemiheap.ext_mem fun x ↦ by
      simp only [Subsemiheap.notMem_bot, iff_false]
      exact fun hx ↦ Set.eq_empty_iff_forall_notMem.mp hempty x hx)
  by_cases hdiag : ∀ x ∈ K, ∀ y ∈ K, x.left - x.right = y.left - y.right
  · rcases hne with ⟨x₀, hx₀⟩
    refine Or.inr (Or.inl ⟨x₀.left - x₀.right, {j : ℤ | a (j + (x₀.left - x₀.right)) j ∈ K},
      ⟨x₀.right, by
        simp only [Set.mem_ofPred_eq]
        rw [show x₀.right + (x₀.left - x₀.right) = x₀.left by omega, a_eta]; exact hx₀⟩,
      fun i j ↦ ⟨fun hij ↦ ?_, fun ⟨heq, hj⟩ ↦ ?_⟩⟩)
    · have hd := hdiag (a i j) hij x₀ hx₀
      simp only [a_left, a_right] at hd
      refine ⟨hd, ?_⟩
      simp only [Set.mem_ofPred_eq]
      rwa [show j + (x₀.left - x₀.right) = i by omega]
    · simp only [Set.mem_ofPred_eq] at hj
      rwa [show j + (x₀.left - x₀.right) = i by omega] at hj
  push Not at hdiag
  rcases hdiag with ⟨x₀, hx₀, y₀, hy₀, hxy_ne⟩
  obtain ⟨σ, hσ, x₁, hx₁, hdiff, hmodK⟩ := exists_global_period hx₀ hy₀ hxy_ne
  let P : Set E := {x : E | x ∈ K ∧ a (x.left + σ) x.right ∈ K ∧ a x.left (x.right + σ) ∈ K}
  by_cases hKP : ∀ x ∈ K, x ∈ P
  · obtain ⟨I, J, A, hA, hI, hJ, hAne, hstrip⟩ := isPeriodicStrip_of_periodic_core hne hσ hmodK
      (fun i j hij ↦ (hKP (a i j) hij).2.1) (fun i j hij ↦ (hKP (a i j) hij).2.2)
    exact Or.inr (Or.inr (Or.inr ⟨I, J, σ, x₀.right - x₀.left, A, hσ, hA, hI, hJ, hAne, hstrip⟩))
  push Not at hKP
  rcases hKP with ⟨z₀, hz₀K, hz₀notP⟩
  have hbound_of_max : ∀ (w : E), w ∈ K →
      ∃ n : ℕ, x₀ ∈ quadrantCut K (-(n : ℤ)) (-(n : ℤ)) ∧
        x₁ ∈ quadrantCut K (-(n : ℤ)) (-(n : ℤ)) ∧
        z₀ ∈ quadrantCut K (-(n : ℤ)) (-(n : ℤ)) ∧
        w ∈ quadrantCut K (-(n : ℤ)) (-(n : ℤ)) := by
    intro w hwK
    let f : E → ℕ := fun u ↦ max (-u.left).toNat (-u.right).toNat
    refine ⟨max (max (f x₀) (f x₁)) (max (f z₀) (f w)), ?_, ?_, ?_, ?_⟩
    · have hle : f x₀ ≤ max (max (f x₀) (f x₁)) (max (f z₀) (f w)) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hl := Int.self_le_toNat (-x₀.left); have hr := Int.self_le_toNat (-x₀.right)
      exact mem_quadrantCut_iff.mpr ⟨hx₀, by have := le_trans (le_max_left _ _) hle; omega,
        by have := le_trans (le_max_right _ _) hle; omega⟩
    · have hle : f x₁ ≤ max (max (f x₀) (f x₁)) (max (f z₀) (f w)) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hl := Int.self_le_toNat (-x₁.left); have hr := Int.self_le_toNat (-x₁.right)
      exact mem_quadrantCut_iff.mpr ⟨hx₁, by have := le_trans (le_max_left _ _) hle; omega,
        by have := le_trans (le_max_right _ _) hle; omega⟩
    · have hle : f z₀ ≤ max (max (f x₀) (f x₁)) (max (f z₀) (f w)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hl := Int.self_le_toNat (-z₀.left); have hr := Int.self_le_toNat (-z₀.right)
      exact mem_quadrantCut_iff.mpr ⟨hz₀K, by have := le_trans (le_max_left _ _) hle; omega,
        by have := le_trans (le_max_right _ _) hle; omega⟩
    · have hle : f w ≤ max (max (f x₀) (f x₁)) (max (f z₀) (f w)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hl := Int.self_le_toNat (-w.left); have hr := Int.self_le_toNat (-w.right)
      exact mem_quadrantCut_iff.mpr ⟨hwK, by have := le_trans (le_max_left _ _) hle; omega,
        by have := le_trans (le_max_right _ _) hle; omega⟩
  have hP_gt_z₀ : ∀ y ∈ P, z₀.left < y.left ∧ z₀.right < y.right := by
    intro y hyP
    obtain ⟨n, hx₀n, hx₁n, hz₀n, hyn⟩ := hbound_of_max y hyP.1
    rcases quadrantCut_periodic_core hσ hdiff hmodK hx₀n hx₁n with hsub |
      ⟨i_n, j_n, A_n, hA_n, _, hPeq, htail⟩
    · exact absurd (hsub hz₀n) hz₀notP
    · have hz_lt := htail z₀ hz₀n hz₀notP
      have hy_per : y ∈ periodicSubsemiheap i_n j_n σ hσ A_n hA_n := by
        rw [← SetLike.mem_coe, ← hPeq]; exact ⟨hyP, hyn⟩
      have hy_ge := mem_quadrant_of_mem_periodic hy_per
      omega
  have hP_sub_of_z₀ : ∀ {n : ℕ}, z₀ ∈ quadrantCut K (-(n : ℤ)) (-(n : ℤ)) →
      P ⊆ (quadrantCut K (-(n : ℤ)) (-(n : ℤ)) : Set E) := fun hz₀n y hyP ↦ by
    have hgt := hP_gt_z₀ y hyP
    have hzb := (mem_quadrantCut_iff.mp hz₀n).2
    exact mem_quadrantCut_iff.mpr ⟨hyP.1, le_trans hzb.1 (le_of_lt hgt.1),
      le_trans hzb.2 (le_of_lt hgt.2)⟩
  obtain ⟨n₀, hx₀n₀, hx₁n₀, hz₀n₀, _⟩ := hbound_of_max z₀ hz₀K
  rcases quadrantCut_periodic_core hσ hdiff hmodK hx₀n₀ hx₁n₀ with hsub |
    ⟨i₀, j₀, A, hA, h0A, hPeq₀, _⟩
  · exact absurd (hsub hz₀n₀) hz₀notP
  have hP_eq : P = (periodicSubsemiheap i₀ j₀ σ hσ A hA : Set E) := by
    rw [← hPeq₀]
    exact (Set.inter_eq_left.mpr (hP_sub_of_z₀ hz₀n₀)).symm
  let S : Set ℤ := {j : ℤ | j < j₀ ∧ a (j + (i₀ - j₀)) j ∈ K}
  refine Or.inr (Or.inr (Or.inl ⟨i₀, j₀, S, σ, hσ, A, hA, fun _ hk ↦ hk.1, h0A, fun i j ↦ ?_⟩))
  constructor
  · intro hij
    by_cases hmemP : a i j ∈ P
    · rw [hP_eq] at hmemP; exact Or.inr hmemP
    · obtain ⟨n, hx₀n, hx₁n, hz₀n, hijn⟩ := hbound_of_max (a i j) hij
      rcases quadrantCut_periodic_core hσ hdiff hmodK hx₀n hx₁n with hsub |
        ⟨i_n, j_n, A_n, hA_n, h0An, hPeqn, htail⟩
      · exact absurd (hsub hz₀n) hz₀notP
      · have hper_eq : periodicSubsemiheap i_n j_n σ hσ A_n hA_n =
            periodicSubsemiheap i₀ j₀ σ hσ A hA := Subsemiheap.ext_mem fun x ↦ by
          change x ∈ (periodicSubsemiheap i_n j_n σ hσ A_n hA_n : Set E) ↔
            x ∈ (periodicSubsemiheap i₀ j₀ σ hσ A hA : Set E)
          rw [← hPeqn, Set.inter_eq_left.mpr (hP_sub_of_z₀ hz₀n), hP_eq]
        have hq_n : IsQuadrantWithMin (periodicSubsemiheap i_n j_n σ hσ A_n hA_n) i_n j_n :=
          (isCase3_3_iff.mp (isCase3_3_3_iff.mp
            (isCase3_3_3_periodicSubsemiheap i_n j_n σ hσ A_n hA_n h0An)).1).1
        have hq_0 : IsQuadrantWithMin (periodicSubsemiheap i₀ j₀ σ hσ A hA) i₀ j₀ :=
          (isCase3_3_iff.mp (isCase3_3_3_iff.mp
            (isCase3_3_3_periodicSubsemiheap i₀ j₀ σ hσ A hA h0A)).1).1
        rw [hper_eq] at hq_n
        obtain ⟨rfl, rfl⟩ := hq_0.unique hq_n
        have ht := htail (a i j) hijn hmemP
        simp only [a_left, a_right] at ht
        exact Or.inl ⟨ht.1, ht.2.2, by rwa [show j + (i₀ - j₀) = i by omega]⟩
  · rintro (⟨heq, _, hjK⟩ | hper)
    · rwa [show j + (i₀ - j₀) = i by omega] at hjK
    · have hmemP : a i j ∈ P := by rw [hP_eq]; exact hper
      exact hmemP.1

end Papers.arxiv_2203_06564

end
