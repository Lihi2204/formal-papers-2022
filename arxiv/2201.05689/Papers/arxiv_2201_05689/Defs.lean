module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, "New
   fixed point theorems for (\phi, F)-contraction on rectangular b-metric spaces",
   arXiv:2201.05689 (v1), https://arxiv.org/abs/2201.05689. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.BMetricSpace.RectangularSequences
public import PaperLib.Topology.FixedPoint.PhiContraction

import Mathlib.Tactic

/-!
# Preliminary Examples and $(\phi, F)$-Contraction Definitions on Rectangular $b$-Metric Spaces

This module formalizes Example 2.2, Definitions 2.8 and 2.10, Example 2.9, and Definition 3.1(1)–(4)
of Mohamed Rossafi and Abdelkarim Kari, *New fixed point theorems for $(\phi, F)$-contraction on
rectangular $b$-metric spaces* (`arXiv:2201.05689v1`), under standard Lean axioms:

1. **Concrete $3$-rectangular metric space (Example 2.2)**: `Example22Fin`, `Example22Set`, and
   `example22Dist` on $\{1/2, \dots, 1/7\} \cup [1, 2]$, a $3$-rectangular metric space failing both
   the $b$-metric triangle inequality for $s = 3$ and the unscaled $1$-rectangular inequality.
2. **$s$-Scaled Wardowski–Cosentino pairs and continuous $(\Im)$ pairs (Definitions 2.8 & 2.10,
   Example 2.9)**: `IsWardowskiBRecPair`, `IsImFunction`, `IsImPhiPair`, and `example29F`
   ($x \mapsto x + \ln x$).
3. **Rectangular $b$-metric $(\phi, F)$-contraction classes (Definition 3.1(1)–(4))**:
   type-$(\mathbb{F})$ contractions (`IsBRecPhiFContractionWith`, `IsBRecPhiFContraction`), the
   four-term contraction maximum `brecImMax`, type-$(\Im)$ contractions (`IsBRecImContractionWith`,
   `IsBRecImContraction`), Kannan-type $(\Im)$ contractions (`IsBRecKannanContractionWith`,
   `IsBRecKannanContraction`), and Reich-type contractions (`IsBRecReichContractionWith`,
   `IsBRecReichContraction`), together with reductions to `IsBRecImContractionWith`.

## Main declarations

- `Papers.arxiv_2201_05689.Example22Fin`, `Papers.arxiv_2201_05689.Example22Set`,
  `Papers.arxiv_2201_05689.example22Dist`,
  `Papers.arxiv_2201_05689.isRectangularBMetric_three_example22Dist`,
  `Papers.arxiv_2201_05689.not_isBMetric_three_example22Dist`,
  `Papers.arxiv_2201_05689.not_isBMetric_one_example22Dist`,
  `Papers.arxiv_2201_05689.not_isRectangularBMetric_one_example22Dist`.
- `Papers.arxiv_2201_05689.IsImFunction`, `Papers.arxiv_2201_05689.IsImPhiPair`,
  `Papers.arxiv_2201_05689.IsWardowskiBRecPair`,
  `Papers.arxiv_2201_05689.isWardowskiBRecPair_of_sub_le`,
  `Papers.arxiv_2201_05689.isWardowskiBRecPair_of_one`,
  `Papers.arxiv_2201_05689.isWardowskiBRecPair_log`,
  `Papers.arxiv_2201_05689.example29F`,
  `Papers.arxiv_2201_05689.isWardowskiFunction_example29F`,
  `Papers.arxiv_2201_05689.isWardowskiBRecPair_example29F`.
- `Papers.arxiv_2201_05689.IsBRecPhiFContractionWith`,
  `Papers.arxiv_2201_05689.IsBRecPhiFContraction`,
  `Papers.arxiv_2201_05689.brecImMax`,
  `Papers.arxiv_2201_05689.IsBRecImContractionWith`,
  `Papers.arxiv_2201_05689.IsBRecImContraction`,
  `Papers.arxiv_2201_05689.IsBRecKannanContractionWith`,
  `Papers.arxiv_2201_05689.IsBRecKannanContraction`,
  `Papers.arxiv_2201_05689.IsBRecReichContractionWith`,
  `Papers.arxiv_2201_05689.IsBRecReichContraction`.

## Source correspondence

- `main.tex` (`arXiv:2201.05689v1`), Sections 2–3:
  - Example 2.2 (`lines 98–122`): `Papers.arxiv_2201_05689.Example22Fin`,
    `Papers.arxiv_2201_05689.Example22Set`, `Papers.arxiv_2201_05689.example22Dist`,
    `Papers.arxiv_2201_05689.isRectangularBMetric_three_example22Dist`,
    `Papers.arxiv_2201_05689.not_isBMetric_three_example22Dist`,
    `Papers.arxiv_2201_05689.not_isBMetric_one_example22Dist`,
    `Papers.arxiv_2201_05689.not_isRectangularBMetric_one_example22Dist`.
  - Definition 2.8 (`lines 195–212`, ):
    `Papers.arxiv_2201_05689.IsWardowskiBRecPair`,
    `Papers.arxiv_2201_05689.isWardowskiBRecPair_of_sub_le`,
    `Papers.arxiv_2201_05689.isWardowskiBRecPair_of_one`,
    `Papers.arxiv_2201_05689.isWardowskiBRecPair_log`.
  - Example 2.9 (`lines 213–227`): `Papers.arxiv_2201_05689.example29F`,
    `Papers.arxiv_2201_05689.isWardowskiFunction_example29F`,
    `Papers.arxiv_2201_05689.isWardowskiBRecPair_example29F`.
  - Definition 2.10 (`lines 229–241`, ):
    `Papers.arxiv_2201_05689.IsImFunction`, `Papers.arxiv_2201_05689.IsImPhiPair`.
  - Definition 3.1(1)–(4) (`lines 253–282`):
    `Papers.arxiv_2201_05689.IsBRecPhiFContractionWith`,
    `Papers.arxiv_2201_05689.IsBRecPhiFContraction`,
    `Papers.arxiv_2201_05689.brecImMax`,
    `Papers.arxiv_2201_05689.IsBRecImContractionWith`,
    `Papers.arxiv_2201_05689.IsBRecImContraction`,
    `Papers.arxiv_2201_05689.IsBRecKannanContractionWith`,
    `Papers.arxiv_2201_05689.IsBRecKannanContraction`,
    `Papers.arxiv_2201_05689.IsBRecReichContractionWith`,
    `Papers.arxiv_2201_05689.IsBRecReichContraction`.

## Formalization Notes

See `README.md#formalization-notes` (Definition 3.1(3) includes the positivity guard
$0 < (d(x, Tx) + d(y, Ty)) / 2$ so $F$ is evaluated strictly inside $(0, \infty)$;
Definition 3.1(4) allows either $F \in \mathcal{F}$ or $F \in \Im$, unifying Definition 3.1(4) and
Theorem 3.8).
-/

@[expose] public section

namespace Papers.arxiv_2201_05689

open BMetric Filter FixedPoint Function RectangularBMetric Set
open scoped Topology

/-! ### Concrete $3$-Rectangular Metric Space on $\{1/2, \dots, 1/7\} \cup [1, 2]$ (Example 2.2) -/

section Example22

/-- Six-element discrete subset $\{1/2, 1/3, 1/4, 1/5, 1/6, 1/7\} \subseteq \mathbb{R}$. -/
noncomputable def Example22Fin : Set ℝ := {1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7}

/-- Definitional unfolding of `Example22Fin`. -/
lemma example22Fin_def : Example22Fin = ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ) := rfl

@[simp, grind =]
lemma mem_example22Fin {x : ℝ} :
    x ∈ Example22Fin ↔ x = 1 / 2 ∨ x = 1 / 3 ∨ x = 1 / 4 ∨ x = 1 / 5 ∨ x = 1 / 6 ∨ x = 1 / 7 := by
  simp [Example22Fin]

/-- Hybrid real subset `Example22Fin ∪ [1, 2]` supporting `example22Dist`. -/
noncomputable def Example22Set : Set ℝ := Example22Fin ∪ Icc (1 : ℝ) 2

/-- Definitional unfolding of `Example22Set`. -/
lemma example22Set_def : Example22Set = Example22Fin ∪ Icc (1 : ℝ) 2 := rfl

@[simp, grind =]
lemma mem_example22Set {x : ℝ} : x ∈ Example22Set ↔ x ∈ Example22Fin ∨ x ∈ Icc (1 : ℝ) 2 := Iff.rfl

/-- `Example22Set` is nonempty (witnessed by $1 \in [1, 2]$). -/
instance instNonemptyExample22Set : Nonempty Example22Set := ⟨⟨1, Or.inr ⟨le_rfl, one_le_two⟩⟩⟩

/-- Symmetric piecewise distance on `Example22Set` assigning `0.05`, `0.08`, `0.4`, `0.24`, and
`0.15` to the fifteen unordered pairs of distinct elements of `Example22Fin` and $|x - y|^2$ to all
other pairs. -/
noncomputable def example22Dist (x y : Example22Set) : ℝ :=
  if (x.1 = 1 / 2 ∧ y.1 = 1 / 3) ∨ (x.1 = 1 / 3 ∧ y.1 = 1 / 2) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 5) ∨
      (x.1 = 1 / 5 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 6 ∧ y.1 = 1 / 7) ∨ (x.1 = 1 / 7 ∧ y.1 = 1 / 6)
    then 0.05
  else if (x.1 = 1 / 2 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 2) ∨ (x.1 = 1 / 3 ∧ y.1 = 1 / 7) ∨
      (x.1 = 1 / 7 ∧ y.1 = 1 / 3) ∨ (x.1 = 1 / 5 ∧ y.1 = 1 / 6) ∨ (x.1 = 1 / 6 ∧ y.1 = 1 / 5)
    then 0.08
  else if (x.1 = 1 / 2 ∧ y.1 = 1 / 6) ∨ (x.1 = 1 / 6 ∧ y.1 = 1 / 2) ∨ (x.1 = 1 / 3 ∧ y.1 = 1 / 4) ∨
      (x.1 = 1 / 4 ∧ y.1 = 1 / 3) ∨ (x.1 = 1 / 5 ∧ y.1 = 1 / 7) ∨ (x.1 = 1 / 7 ∧ y.1 = 1 / 5)
    then 0.4
  else if (x.1 = 1 / 2 ∧ y.1 = 1 / 5) ∨ (x.1 = 1 / 5 ∧ y.1 = 1 / 2) ∨ (x.1 = 1 / 3 ∧ y.1 = 1 / 6) ∨
      (x.1 = 1 / 6 ∧ y.1 = 1 / 3) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 7) ∨ (x.1 = 1 / 7 ∧ y.1 = 1 / 4)
    then 0.24
  else if (x.1 = 1 / 2 ∧ y.1 = 1 / 7) ∨ (x.1 = 1 / 7 ∧ y.1 = 1 / 2) ∨ (x.1 = 1 / 3 ∧ y.1 = 1 / 5) ∨
      (x.1 = 1 / 5 ∧ y.1 = 1 / 3) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 6) ∨ (x.1 = 1 / 6 ∧ y.1 = 1 / 4)
    then 0.15
  else |x.1 - y.1| ^ 2

/-- Definitional unfolding of `example22Dist`. -/
lemma example22Dist_def (x y : Example22Set) :
    example22Dist x y =
      if (x.1 = 1 / 2 ∧ y.1 = 1 / 3) ∨ (x.1 = 1 / 3 ∧ y.1 = 1 / 2) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 5) ∨
          (x.1 = 1 / 5 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 6 ∧ y.1 = 1 / 7) ∨ (x.1 = 1 / 7 ∧ y.1 = 1 / 6)
        then 0.05
      else if (x.1 = 1 / 2 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 2) ∨
          (x.1 = 1 / 3 ∧ y.1 = 1 / 7) ∨ (x.1 = 1 / 7 ∧ y.1 = 1 / 3) ∨
          (x.1 = 1 / 5 ∧ y.1 = 1 / 6) ∨ (x.1 = 1 / 6 ∧ y.1 = 1 / 5) then 0.08
      else if (x.1 = 1 / 2 ∧ y.1 = 1 / 6) ∨ (x.1 = 1 / 6 ∧ y.1 = 1 / 2) ∨
          (x.1 = 1 / 3 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 3) ∨
          (x.1 = 1 / 5 ∧ y.1 = 1 / 7) ∨ (x.1 = 1 / 7 ∧ y.1 = 1 / 5) then 0.4
      else if (x.1 = 1 / 2 ∧ y.1 = 1 / 5) ∨ (x.1 = 1 / 5 ∧ y.1 = 1 / 2) ∨
          (x.1 = 1 / 3 ∧ y.1 = 1 / 6) ∨ (x.1 = 1 / 6 ∧ y.1 = 1 / 3) ∨
          (x.1 = 1 / 4 ∧ y.1 = 1 / 7) ∨ (x.1 = 1 / 7 ∧ y.1 = 1 / 4) then 0.24
      else if (x.1 = 1 / 2 ∧ y.1 = 1 / 7) ∨ (x.1 = 1 / 7 ∧ y.1 = 1 / 2) ∨
          (x.1 = 1 / 3 ∧ y.1 = 1 / 5) ∨ (x.1 = 1 / 5 ∧ y.1 = 1 / 3) ∨
          (x.1 = 1 / 4 ∧ y.1 = 1 / 6) ∨ (x.1 = 1 / 6 ∧ y.1 = 1 / 4) then 0.15
      else |x.1 - y.1| ^ 2 := rfl

@[simp, grind =]
lemma example22Dist_apply (x y : Example22Set) :
    example22Dist x y =
      if (x.1 = 1 / 2 ∧ y.1 = 1 / 3) ∨ (x.1 = 1 / 3 ∧ y.1 = 1 / 2) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 5) ∨
          (x.1 = 1 / 5 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 6 ∧ y.1 = 1 / 7) ∨ (x.1 = 1 / 7 ∧ y.1 = 1 / 6)
        then 0.05
      else if (x.1 = 1 / 2 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 2) ∨
          (x.1 = 1 / 3 ∧ y.1 = 1 / 7) ∨ (x.1 = 1 / 7 ∧ y.1 = 1 / 3) ∨
          (x.1 = 1 / 5 ∧ y.1 = 1 / 6) ∨ (x.1 = 1 / 6 ∧ y.1 = 1 / 5) then 0.08
      else if (x.1 = 1 / 2 ∧ y.1 = 1 / 6) ∨ (x.1 = 1 / 6 ∧ y.1 = 1 / 2) ∨
          (x.1 = 1 / 3 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 3) ∨
          (x.1 = 1 / 5 ∧ y.1 = 1 / 7) ∨ (x.1 = 1 / 7 ∧ y.1 = 1 / 5) then 0.4
      else if (x.1 = 1 / 2 ∧ y.1 = 1 / 5) ∨ (x.1 = 1 / 5 ∧ y.1 = 1 / 2) ∨
          (x.1 = 1 / 3 ∧ y.1 = 1 / 6) ∨ (x.1 = 1 / 6 ∧ y.1 = 1 / 3) ∨
          (x.1 = 1 / 4 ∧ y.1 = 1 / 7) ∨ (x.1 = 1 / 7 ∧ y.1 = 1 / 4) then 0.24
      else if (x.1 = 1 / 2 ∧ y.1 = 1 / 7) ∨ (x.1 = 1 / 7 ∧ y.1 = 1 / 2) ∨
          (x.1 = 1 / 3 ∧ y.1 = 1 / 5) ∨ (x.1 = 1 / 5 ∧ y.1 = 1 / 3) ∨
          (x.1 = 1 / 4 ∧ y.1 = 1 / 6) ∨ (x.1 = 1 / 6 ∧ y.1 = 1 / 4) then 0.15
      else |x.1 - y.1| ^ 2 := rfl

private lemma sq_sub_le_example22Dist (x y : Example22Set) :
    ((x : ℝ) - (y : ℝ)) ^ 2 ≤ example22Dist x y := by
  simp only [example22Dist_apply]
  split_ifs with h1 h2 h3 h4 h5
  · rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> norm_num [a, b]
  · rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> norm_num [a, b]
  · rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> norm_num [a, b]
  · rcases h4 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> norm_num [a, b]
  · rcases h5 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> norm_num [a, b]
  · exact (sq_abs _).ge

private lemma example22Dist_nonneg (x y : Example22Set) : 0 ≤ example22Dist x y :=
  (sq_nonneg _).trans (sq_sub_le_example22Dist x y)

private lemma example22Dist_eq_sq_or_fin_ne (x y : Example22Set) :
    example22Dist x y = ((x : ℝ) - (y : ℝ)) ^ 2 ∨
      ((x : ℝ) ∈ Example22Fin ∧ (y : ℝ) ∈ Example22Fin ∧ (x : ℝ) ≠ (y : ℝ)) := by
  simp only [example22Dist_apply]
  split_ifs with c1 c2 c3 c4 c5
  · right; rcases c1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      exact ⟨by simp [a], by simp [b], by norm_num [a, b]⟩
  · right; rcases c2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      exact ⟨by simp [a], by simp [b], by norm_num [a, b]⟩
  · right; rcases c3 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      exact ⟨by simp [a], by simp [b], by norm_num [a, b]⟩
  · right; rcases c4 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      exact ⟨by simp [a], by simp [b], by norm_num [a, b]⟩
  · right; rcases c5 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      exact ⟨by simp [a], by simp [b], by norm_num [a, b]⟩
  · exact Or.inl (sq_abs _)

private lemma example22Dist_eq_zero_iff {x y : Example22Set} :
    example22Dist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ ?_⟩
  · have hsq : ((x : ℝ) - (y : ℝ)) ^ 2 ≤ 0 := h ▸ sq_sub_le_example22Dist x y
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · subst h
    rcases example22Dist_eq_sq_or_fin_ne x x with heq | ⟨_, _, hne⟩
    · rw [heq]; ring
    · exact absurd rfl hne

private lemma example22Dist_symm (x y : Example22Set) :
    example22Dist x y = example22Dist y x := by
  simp only [example22Dist_apply, abs_sub_comm (x : ℝ) (y : ℝ)]
  refine if_congr (by tauto) rfl (if_congr (by tauto) rfl (if_congr (by tauto) rfl
    (if_congr (by tauto) rfl (if_congr (by tauto) rfl rfl))))

private lemma example22Fin_le_half {a : ℝ} (ha : a ∈ Example22Fin) : a ≤ 1 / 2 := by
  rcases mem_example22Fin.mp ha with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma example22Dist_fin_le {x y : Example22Set}
    (hx : (x : ℝ) ∈ Example22Fin) (hy : (y : ℝ) ∈ Example22Fin) :
    example22Dist x y ≤ 0.4 := by
  rcases mem_example22Fin.mp hx with hxv | hxv | hxv | hxv | hxv | hxv <;>
    rcases mem_example22Fin.mp hy with hyv | hyv | hyv | hyv | hyv | hyv <;>
    · simp only [example22Dist_apply, hxv, hyv]; norm_num

private lemma example22Dist_fin_ge {x y : Example22Set}
    (hx : (x : ℝ) ∈ Example22Fin) (hy : (y : ℝ) ∈ Example22Fin) (hxy : x ≠ y) :
    0.05 ≤ example22Dist x y := by
  rcases mem_example22Fin.mp hx with hxv | hxv | hxv | hxv | hxv | hxv <;>
    rcases mem_example22Fin.mp hy with hyv | hyv | hyv | hyv | hyv | hyv <;>
    first
    | exact absurd (Subtype.ext (hxv.trans hyv.symm)) hxy
    | (simp only [example22Dist_apply, hxv, hyv]; norm_num)

/-- `(Example22Set, example22Dist)` is a $b$-rectangular metric space with constant $s = 3$. -/
theorem isRectangularBMetric_three_example22Dist : IsRectangularBMetric 3 example22Dist := by
  rw [isRectangularBMetric_iff]
  refine ⟨by norm_num, example22Dist_nonneg, fun _ _ ↦ example22Dist_eq_zero_iff,
    example22Dist_symm, fun x y u v hux huy hvx hvy huv ↦ ?_⟩
  by_cases hxy_fin : (x : ℝ) ∈ Example22Fin ∧ (y : ℝ) ∈ Example22Fin
  · obtain ⟨hx_fin, hy_fin⟩ := hxy_fin
    have hxy_le : example22Dist x y ≤ 0.4 := example22Dist_fin_le hx_fin hy_fin
    by_cases huv_fin : (u : ℝ) ∈ Example22Fin ∧ (v : ℝ) ∈ Example22Fin
    · linarith [example22Dist_fin_ge hx_fin huv_fin.1 hux.symm,
        example22Dist_fin_ge huv_fin.1 huv_fin.2 huv, example22Dist_fin_ge huv_fin.2 hy_fin hvy]
    · have hx_half : (x : ℝ) ≤ 1 / 2 := example22Fin_le_half hx_fin
      have hy_half : (y : ℝ) ≤ 1 / 2 := example22Fin_le_half hy_fin
      have hxu_nn : 0 ≤ example22Dist x u := example22Dist_nonneg x u
      have huv_nn : 0 ≤ example22Dist u v := example22Dist_nonneg u v
      have hvy_nn : 0 ≤ example22Dist v y := example22Dist_nonneg v y
      by_cases hu_fin : (u : ℝ) ∈ Example22Fin
      · have hv_not : (v : ℝ) ∉ Example22Fin := fun hv ↦ huv_fin ⟨hu_fin, hv⟩
        have hv_one : 1 ≤ (v : ℝ) := ((mem_example22Set.mp v.2).resolve_left hv_not).1
        have hstep : (1 / 4 : ℝ) ≤ example22Dist v y :=
          le_trans (by nlinarith) (sq_sub_le_example22Dist v y)
        linarith
      · have hu_one : 1 ≤ (u : ℝ) := ((mem_example22Set.mp u.2).resolve_left hu_fin).1
        have hstep : (1 / 4 : ℝ) ≤ example22Dist x u :=
          le_trans (by nlinarith) (sq_sub_le_example22Dist x u)
        linarith
  · rw [(example22Dist_eq_sq_or_fin_ne x y).resolve_right fun hr ↦ hxy_fin ⟨hr.1, hr.2.1⟩]
    have hcs : ((x : ℝ) - (y : ℝ)) ^ 2 ≤
        3 * (((x : ℝ) - (u : ℝ)) ^ 2 + ((u : ℝ) - (v : ℝ)) ^ 2 + ((v : ℝ) - (y : ℝ)) ^ 2) := by
      nlinarith [sq_nonneg (((x : ℝ) - (u : ℝ)) - ((u : ℝ) - (v : ℝ))),
        sq_nonneg (((u : ℝ) - (v : ℝ)) - ((v : ℝ) - (y : ℝ))),
        sq_nonneg (((v : ℝ) - (y : ℝ)) - ((x : ℝ) - (u : ℝ)))]
    linarith [sq_sub_le_example22Dist x u, sq_sub_le_example22Dist u v,
      sq_sub_le_example22Dist v y]

/-- `example22Dist` fails the $b$-metric triangle inequality even with constant $s = 3$
($d(1/3, 1/4) = 0.4 > 0.39 = 3 (d(1/3, 1/2) + d(1/2, 1/4))$). -/
theorem not_isBMetric_three_example22Dist : ¬ BMetric.IsBMetric 3 example22Dist := by
  intro hd
  let p2 : Example22Set := ⟨1 / 2, Or.inl (by simp)⟩
  let p3 : Example22Set := ⟨1 / 3, Or.inl (by simp)⟩
  let p4 : Example22Set := ⟨1 / 4, Or.inl (by simp)⟩
  have htri := hd.triangle p3 p4 p2
  norm_num [p2, p3, p4, example22Dist_apply] at htri

/-- `example22Dist` is not an ordinary metric (`s = 1` $b$-metric) on `Example22Set`. -/
theorem not_isBMetric_one_example22Dist : ¬ BMetric.IsBMetric 1 example22Dist :=
  fun hd ↦ not_isBMetric_three_example22Dist (hd.mono_const (by norm_num))

/-- `example22Dist` fails the unscaled $1$-rectangular inequality on `Example22Set`
($d(1/2, 1/6) = 0.4 > 0.18 = d(1/2, 1/3) + d(1/3, 1/7) + d(1/7, 1/6)$). -/
theorem not_isRectangularBMetric_one_example22Dist : ¬ IsRectangularBMetric 1 example22Dist := by
  intro hd
  let p2 : Example22Set := ⟨1 / 2, Or.inl (by simp)⟩
  let p3 : Example22Set := ⟨1 / 3, Or.inl (by simp)⟩
  let p6 : Example22Set := ⟨1 / 6, Or.inl (by simp)⟩
  let p7 : Example22Set := ⟨1 / 7, Or.inl (by simp)⟩
  have hquad := hd.quadrilateral (x := p2) (y := p6) (u := p3) (v := p7)
    (ne_of_apply_ne Subtype.val (by norm_num [p2, p3]))
    (ne_of_apply_ne Subtype.val (by norm_num [p3, p6]))
    (ne_of_apply_ne Subtype.val (by norm_num [p2, p7]))
    (ne_of_apply_ne Subtype.val (by norm_num [p6, p7]))
    (ne_of_apply_ne Subtype.val (by norm_num [p3, p7]))
  norm_num [p2, p3, p6, p7, example22Dist_apply] at hquad

end Example22

/-! ### Auxiliary Function Pairs (Definitions 2.8 & 2.10, Example 2.9) -/

section Pairs

variable {s : ℝ} {F φ : ℝ → ℝ}

/-- Alias for the Piri–Kumam continuous auxiliary family $\Im$ on $(0, \infty)$. -/
abbrev IsImFunction (F : ℝ → ℝ) : Prop := IsPiriKumamFunction F

/-- Continuous $(\phi, F)$ pair of type $(\Im)$: $F \in \Im$ and $\phi \in \Phi$. -/
def IsImPhiPair (F φ : ℝ → ℝ) : Prop := IsPiriKumamFunction F ∧ IsPhiControl φ

/-- Definitional unfolding of `IsImPhiPair`. -/
lemma isImPhiPair_def (F φ : ℝ → ℝ) :
    IsImPhiPair F φ = (IsPiriKumamFunction F ∧ IsPhiControl φ) := rfl

@[simp, grind =]
lemma isImPhiPair_iff : IsImPhiPair F φ ↔ IsPiriKumamFunction F ∧ IsPhiControl φ := Iff.rfl

/-- Piri–Kumam component of an `IsImPhiPair`. -/
lemma IsImPhiPair.isPiriKumamFunction (h : IsImPhiPair F φ) : IsPiriKumamFunction F := h.1

/-- Control component $\phi \in \Phi$ of an `IsImPhiPair`. -/
lemma IsImPhiPair.isPhiControl (h : IsImPhiPair F φ) : IsPhiControl φ := h.2

/-- $s$-scaled Wardowski–Cosentino pair for rectangular $b$-metric spaces with parameter $s$:
$F \in \mathcal{F}$, $\phi \in \Phi$, and for every positive sequence $(\alpha_n)$,
$\phi(\alpha_n) + F(s \alpha_{n+1}) \le F(\alpha_n)$ for all $n \in \mathbb{N}$ implies
$\phi(\alpha_n) + F(s^{n+1} \alpha_{n+1}) \le F(s^n \alpha_n)$ for all $n \in \mathbb{N}$. -/
def IsWardowskiBRecPair (s : ℝ) (F φ : ℝ → ℝ) : Prop :=
  IsWardowskiFunction F ∧ IsPhiControl φ ∧
    ∀ α : ℕ → ℝ, (∀ n, 0 < α n) → (∀ n, φ (α n) + F (s * α (n + 1)) ≤ F (α n)) →
      ∀ n, φ (α n) + F (s ^ (n + 1) * α (n + 1)) ≤ F (s ^ n * α n)

/-- Definitional unfolding of `IsWardowskiBRecPair`. -/
lemma isWardowskiBRecPair_def (s : ℝ) (F φ : ℝ → ℝ) :
    IsWardowskiBRecPair s F φ = (IsWardowskiFunction F ∧ IsPhiControl φ ∧
      ∀ α : ℕ → ℝ, (∀ n, 0 < α n) → (∀ n, φ (α n) + F (s * α (n + 1)) ≤ F (α n)) →
        ∀ n, φ (α n) + F (s ^ (n + 1) * α (n + 1)) ≤ F (s ^ n * α n)) := rfl

@[grind =]
lemma isWardowskiBRecPair_iff :
    IsWardowskiBRecPair s F φ ↔ IsWardowskiFunction F ∧ IsPhiControl φ ∧
      ∀ α : ℕ → ℝ, (∀ n, 0 < α n) → (∀ n, φ (α n) + F (s * α (n + 1)) ≤ F (α n)) →
        ∀ n, φ (α n) + F (s ^ (n + 1) * α (n + 1)) ≤ F (s ^ n * α n) := Iff.rfl

/-- Wardowski-function component of an `IsWardowskiBRecPair`. -/
lemma IsWardowskiBRecPair.isWardowskiFunction (h : IsWardowskiBRecPair s F φ) :
    IsWardowskiFunction F := h.1

/-- Control component $\phi \in \Phi$ of an `IsWardowskiBRecPair`. -/
lemma IsWardowskiBRecPair.isPhiControl (h : IsWardowskiBRecPair s F φ) : IsPhiControl φ := h.2.1

/-- Underlying unscaled `IsWardowskiPhiPair` of an `IsWardowskiBRecPair`. -/
lemma IsWardowskiBRecPair.isWardowskiPhiPair (h : IsWardowskiBRecPair s F φ) :
    IsWardowskiPhiPair F φ := ⟨h.1, h.2.1⟩

/-- Iterated power-scaling step for an `IsWardowskiBRecPair`. -/
lemma IsWardowskiBRecPair.scale_step (h : IsWardowskiBRecPair s F φ) {α : ℕ → ℝ}
    (hα : ∀ n, 0 < α n) (hstep : ∀ n, φ (α n) + F (s * α (n + 1)) ≤ F (α n)) (n : ℕ) :
    φ (α n) + F (s ^ (n + 1) * α (n + 1)) ≤ F (s ^ n * α n) := h.2.2 α hα hstep n

/-- Sufficient monotonicity criterion for `IsWardowskiBRecPair`: if $s > 0$, $F \in \mathcal{F}$,
$\phi \in \Phi$, and $x \mapsto F(s^n x) - F(x)$ is nondecreasing on $(0, \infty)$ for all
$n \in \mathbb{N}$, then `IsWardowskiBRecPair s F φ` holds. -/
theorem isWardowskiBRecPair_of_sub_le (hs : 0 < s) (hF : IsWardowskiFunction F)
    (hφ : IsPhiControl φ)
    (hsub : ∀ (n : ℕ) {x y : ℝ}, 0 < x → x ≤ y → F (s ^ n * x) - F x ≤ F (s ^ n * y) - F y) :
    IsWardowskiBRecPair s F φ := by
  refine ⟨hF, hφ, fun α hα hstep n ↦ ?_⟩
  have hsα : 0 < s * α (n + 1) := mul_pos hs (hα (n + 1))
  have hlt : s * α (n + 1) < α n := hF.lt_of_add_le (hφ.pos (hα n)) (hstep n) hsα (hα n)
  have hdiff := hsub n hsα hlt.le
  rw [show s ^ (n + 1) * α (n + 1) = s ^ n * (s * α (n + 1)) by ring]
  linarith [hstep n]

/-- At $s = 1$, every `IsWardowskiPhiPair F φ` satisfies `IsWardowskiBRecPair 1 F φ`. -/
theorem isWardowskiBRecPair_of_one (h : IsWardowskiPhiPair F φ) : IsWardowskiBRecPair 1 F φ :=
  ⟨h.1, h.2, fun _ _ hstep n ↦ by simpa using hstep n⟩

/-- For any $s \ge 1$ and $\phi \in \Phi$, `(Real.log, φ)` satisfies `IsWardowskiBRecPair s`. -/
theorem isWardowskiBRecPair_log (hs : 1 ≤ s) (hφ : IsPhiControl φ) :
    IsWardowskiBRecPair s Real.log φ := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  refine isWardowskiBRecPair_of_sub_le hs_pos isWardowskiFunction_real_log hφ
    fun n {x y} hx hxy ↦ ?_
  have hy : 0 < y := hx.trans_le hxy
  have hsn : 0 < s ^ n := pow_pos hs_pos n
  rw [Real.log_mul hsn.ne' hx.ne', Real.log_mul hsn.ne' hy.ne']
  linarith

/-- Auxiliary function $F(x) = x + \ln x$ witnessing a non-purely-logarithmic $s$-scaled
Wardowski–Cosentino function. -/
noncomputable def example29F (x : ℝ) : ℝ := x + Real.log x

/-- Definitional unfolding of `example29F`. -/
lemma example29F_def : example29F = fun x : ℝ ↦ x + Real.log x := rfl

@[simp, grind =]
lemma example29F_apply (x : ℝ) : example29F x = x + Real.log x := rfl

/-- `example29F` ($x \mapsto x + \ln x$) belongs to Wardowski's family $\mathcal{F}$. -/
theorem isWardowskiFunction_example29F : IsWardowskiFunction example29F :=
  isWardowskiFunction_wardowskiF2.congr fun x _ ↦ add_comm (Real.log x) x

/-- For every $s \ge 1$ and $\phi \in \Phi$, `(example29F, φ)` satisfies
`IsWardowskiBRecPair s example29F φ`. -/
theorem isWardowskiBRecPair_example29F (hs : 1 ≤ s) (hφ : IsPhiControl φ) :
    IsWardowskiBRecPair s example29F φ := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  refine isWardowskiBRecPair_of_sub_le hs_pos isWardowskiFunction_example29F hφ
    fun n {x y} hx hxy ↦ ?_
  have hy : 0 < y := hx.trans_le hxy
  have hsn_ge : 1 ≤ s ^ n := one_le_pow₀ hs
  have hsn_pos : 0 < s ^ n := zero_lt_one.trans_le hsn_ge
  simp only [example29F_apply, Real.log_mul hsn_pos.ne' hx.ne', Real.log_mul hsn_pos.ne' hy.ne']
  nlinarith

end Pairs

/-! ### Rectangular $b$-Metric $(\phi, F)$-Contraction Classes (Definition 3.1(1)–(4)) -/

section ContractionClasses

variable {X : Type*} {s : ℝ} {d : X → X → ℝ} {F φ : ℝ → ℝ} {T : X → X}

/-- A self-mapping $T : X \to X$ on a $b$-rectangular metric space $(X, d)$ with parameter $s$ is a
*$(\phi, F)$-contraction of type $(\mathbb{F})$* witnessed by $(F, \phi)$ if $(F, \phi)$ satisfies
`IsWardowskiBRecPair s F φ` and $F(s\,d(Tx, Ty)) + \phi(d(x, y)) \le F(d(x, y))$ holds for all
$x, y \in X$ with $d(Tx, Ty) > 0$. -/
def IsBRecPhiFContractionWith (s : ℝ) (d : X → X → ℝ) (F φ : ℝ → ℝ) (T : X → X) : Prop :=
  IsWardowskiBRecPair s F φ ∧
    ∀ x y : X, 0 < d (T x) (T y) → F (s * d (T x) (T y)) + φ (d x y) ≤ F (d x y)

/-- Definitional unfolding of `IsBRecPhiFContractionWith`. -/
lemma isBRecPhiFContractionWith_def (s : ℝ) (d : X → X → ℝ) (F φ : ℝ → ℝ) (T : X → X) :
    IsBRecPhiFContractionWith s d F φ T = (IsWardowskiBRecPair s F φ ∧
      ∀ x y : X, 0 < d (T x) (T y) → F (s * d (T x) (T y)) + φ (d x y) ≤ F (d x y)) := rfl

@[grind =]
lemma isBRecPhiFContractionWith_iff :
    IsBRecPhiFContractionWith s d F φ T ↔ IsWardowskiBRecPair s F φ ∧
      ∀ x y : X, 0 < d (T x) (T y) → F (s * d (T x) (T y)) + φ (d x y) ≤ F (d x y) := Iff.rfl

/-- Underlying `IsWardowskiBRecPair` of a type-$(\mathbb{F})$ $(\phi, F)$-contraction. -/
lemma IsBRecPhiFContractionWith.isWardowskiBRecPair
    (hT : IsBRecPhiFContractionWith s d F φ T) : IsWardowskiBRecPair s F φ := hT.1

/-- Underlying Wardowski function of a type-$(\mathbb{F})$ $(\phi, F)$-contraction. -/
lemma IsBRecPhiFContractionWith.isWardowskiFunction
    (hT : IsBRecPhiFContractionWith s d F φ T) : IsWardowskiFunction F :=
  hT.1.isWardowskiFunction

/-- Underlying control function $\phi \in \Phi$ of a type-$(\mathbb{F})$ $(\phi, F)$-contraction. -/
lemma IsBRecPhiFContractionWith.isPhiControl
    (hT : IsBRecPhiFContractionWith s d F φ T) : IsPhiControl φ :=
  hT.1.isPhiControl

/-- Contractive inequality of `IsBRecPhiFContractionWith` when $d(Tx, Ty) > 0$. -/
lemma IsBRecPhiFContractionWith.apply_add_phi_le
    (hT : IsBRecPhiFContractionWith s d F φ T) {x y : X} (hpos : 0 < d (T x) (T y)) :
    F (s * d (T x) (T y)) + φ (d x y) ≤ F (d x y) :=
  hT.2 x y hpos

/-- Existential form: $T$ is a $(\phi, F)$-contraction of type $(\mathbb{F})$ if there exist
$F, \phi$ witnessing `IsBRecPhiFContractionWith s d F φ T`. -/
def IsBRecPhiFContraction (s : ℝ) (d : X → X → ℝ) (T : X → X) : Prop :=
  ∃ F φ : ℝ → ℝ, IsBRecPhiFContractionWith s d F φ T

/-- Definitional unfolding of `IsBRecPhiFContraction`. -/
lemma isBRecPhiFContraction_def (s : ℝ) (d : X → X → ℝ) (T : X → X) :
    IsBRecPhiFContraction s d T = ∃ F φ : ℝ → ℝ, IsBRecPhiFContractionWith s d F φ T := rfl

@[grind =]
lemma isBRecPhiFContraction_iff :
    IsBRecPhiFContraction s d T ↔ ∃ F φ : ℝ → ℝ, IsBRecPhiFContractionWith s d F φ T := Iff.rfl

/-- Packaging an explicit type-$(\mathbb{F})$ witness into `IsBRecPhiFContraction`. -/
lemma IsBRecPhiFContractionWith.isBRecPhiFContraction
    (hT : IsBRecPhiFContractionWith s d F φ T) : IsBRecPhiFContraction s d T :=
  ⟨F, φ, hT⟩

/-- Four-term contraction maximum $M(x, y) = \max\{d(x, y), d(x, Tx), d(y, Ty), d(y, Tx)\}$ for
type-$(\Im)$ $(\phi, F)$-contractions. -/
def brecImMax (d : X → X → ℝ) (T : X → X) (x y : X) : ℝ :=
  max (d x y) (max (d x (T x)) (max (d y (T y)) (d y (T x))))

/-- Definitional unfolding of `brecImMax`. -/
lemma brecImMax_def (d : X → X → ℝ) (T : X → X) (x y : X) :
    brecImMax d T x y = max (d x y) (max (d x (T x)) (max (d y (T y)) (d y (T x)))) := rfl

@[simp, grind =]
lemma brecImMax_apply (d : X → X → ℝ) (T : X → X) (x y : X) :
    brecImMax d T x y = max (d x y) (max (d x (T x)) (max (d y (T y)) (d y (T x)))) := rfl

/-- First-argument bound $d(x, y) \le M(x, y)$. -/
lemma le_brecImMax_self (d : X → X → ℝ) (T : X → X) (x y : X) :
    d x y ≤ brecImMax d T x y :=
  le_max_left _ _

/-- Second-argument bound $d(x, Tx) \le M(x, y)$. -/
lemma le_brecImMax_left_apply (d : X → X → ℝ) (T : X → X) (x y : X) :
    d x (T x) ≤ brecImMax d T x y :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- Third-argument bound $d(y, Ty) \le M(x, y)$. -/
lemma le_brecImMax_right_apply (d : X → X → ℝ) (T : X → X) (x y : X) :
    d y (T y) ≤ brecImMax d T x y :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- Fourth-argument bound $d(y, Tx) \le M(x, y)$. -/
lemma le_brecImMax_cross (d : X → X → ℝ) (T : X → X) (x y : X) :
    d y (T x) ≤ brecImMax d T x y :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- Nonnegativity of `brecImMax` on a $b$-rectangular metric space. -/
lemma brecImMax_nonneg (hd : IsRectangularBMetric s d) (T : X → X) (x y : X) :
    0 ≤ brecImMax d T x y :=
  (hd.nonneg x y).trans (le_brecImMax_self d T x y)

/-- Strict positivity of `brecImMax d T x y` whenever $d(Tx, Ty) > 0$. -/
lemma brecImMax_pos_of_apply_pos (hd : IsRectangularBMetric s d) {x y : X}
    (hpos : 0 < d (T x) (T y)) : 0 < brecImMax d T x y := by
  have hxy : x ≠ y := by
    rintro rfl
    rw [hd.self] at hpos
    exact lt_irrefl _ hpos
  exact (hd.pos_of_ne hxy).trans_le (le_brecImMax_self d T x y)

/-- At two fixed points $z, u$ of $T$, `brecImMax d T z u` simplifies to $d(z, u)$. -/
lemma brecImMax_of_isFixedPt (hd : IsRectangularBMetric s d) {z u : X}
    (hz : IsFixedPt T z) (hu : IsFixedPt T u) :
    brecImMax d T z u = d z u := by
  rw [brecImMax_apply, hz.eq, hu.eq, hd.self, hd.self, hd.symm u z]
  have h0 : 0 ≤ d z u := hd.nonneg z u
  simp [max_eq_right h0]

/-- A self-mapping $T : X \to X$ on a $b$-rectangular metric space $(X, d)$ with parameter $s$ is a
*$(\phi, F)$-contraction of type $(\Im)$* witnessed by $(F, \phi)$ if $(F, \phi)$ satisfies
`IsImPhiPair F φ` and $F(s^2 d(Tx, Ty)) + \phi(d(x, y)) \le F(M(x, y))$ holds for all
$x, y \in X$ with $d(Tx, Ty) > 0$. -/
def IsBRecImContractionWith (s : ℝ) (d : X → X → ℝ) (F φ : ℝ → ℝ) (T : X → X) : Prop :=
  IsImPhiPair F φ ∧
    ∀ x y : X, 0 < d (T x) (T y) → F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤ F (brecImMax d T x y)

/-- Definitional unfolding of `IsBRecImContractionWith`. -/
lemma isBRecImContractionWith_def (s : ℝ) (d : X → X → ℝ) (F φ : ℝ → ℝ) (T : X → X) :
    IsBRecImContractionWith s d F φ T = (IsImPhiPair F φ ∧
      ∀ x y : X, 0 < d (T x) (T y) →
        F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤ F (brecImMax d T x y)) := rfl

@[grind =]
lemma isBRecImContractionWith_iff :
    IsBRecImContractionWith s d F φ T ↔ IsImPhiPair F φ ∧
      ∀ x y : X, 0 < d (T x) (T y) →
        F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤ F (brecImMax d T x y) := Iff.rfl

/-- Underlying `IsImPhiPair` of a type-$(\Im)$ $(\phi, F)$-contraction. -/
lemma IsBRecImContractionWith.isImPhiPair (hT : IsBRecImContractionWith s d F φ T) :
    IsImPhiPair F φ := hT.1

/-- Underlying Piri–Kumam function of a type-$(\Im)$ $(\phi, F)$-contraction. -/
lemma IsBRecImContractionWith.isPiriKumamFunction (hT : IsBRecImContractionWith s d F φ T) :
    IsPiriKumamFunction F := hT.1.1

/-- Underlying control function $\phi \in \Phi$ of a type-$(\Im)$ $(\phi, F)$-contraction. -/
lemma IsBRecImContractionWith.isPhiControl (hT : IsBRecImContractionWith s d F φ T) :
    IsPhiControl φ := hT.1.2

/-- Contractive inequality of `IsBRecImContractionWith` when $d(Tx, Ty) > 0$. -/
lemma IsBRecImContractionWith.apply_add_phi_le (hT : IsBRecImContractionWith s d F φ T)
    {x y : X} (hpos : 0 < d (T x) (T y)) :
    F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤ F (brecImMax d T x y) := hT.2 x y hpos

/-- Existential form: $T$ is a $(\phi, F)$-contraction of type $(\Im)$ if there exist $F, \phi$
witnessing `IsBRecImContractionWith s d F φ T`. -/
def IsBRecImContraction (s : ℝ) (d : X → X → ℝ) (T : X → X) : Prop :=
  ∃ F φ : ℝ → ℝ, IsBRecImContractionWith s d F φ T

/-- Definitional unfolding of `IsBRecImContraction`. -/
lemma isBRecImContraction_def (s : ℝ) (d : X → X → ℝ) (T : X → X) :
    IsBRecImContraction s d T = ∃ F φ : ℝ → ℝ, IsBRecImContractionWith s d F φ T := rfl

@[grind =]
lemma isBRecImContraction_iff :
    IsBRecImContraction s d T ↔ ∃ F φ : ℝ → ℝ, IsBRecImContractionWith s d F φ T := Iff.rfl

/-- Packaging an explicit type-$(\Im)$ witness into `IsBRecImContraction`. -/
lemma IsBRecImContractionWith.isBRecImContraction (hT : IsBRecImContractionWith s d F φ T) :
    IsBRecImContraction s d T := ⟨F, φ, hT⟩

/-- A self-mapping $T : X \to X$ on a $b$-rectangular metric space $(X, d)$ with parameter $s$ is a
*$(\phi, F)$-Kannan-type $(\Im)$ contraction* witnessed by $(F, \phi)$ if $(F, \phi)$ satisfies
`IsImPhiPair F φ` and whenever $d(Tx, Ty) > 0$, one has $(d(x, Tx) + d(y, Ty)) / 2 > 0$ (ensuring
evaluation in the domain $(0, \infty)$ of $F$) and
$F(s^2 d(Tx, Ty)) + \phi(d(x, y)) \le F((d(x, Tx) + d(y, Ty)) / 2)$. -/
def IsBRecKannanContractionWith (s : ℝ) (d : X → X → ℝ) (F φ : ℝ → ℝ) (T : X → X) : Prop :=
  IsImPhiPair F φ ∧
    ∀ x y : X, 0 < d (T x) (T y) →
      0 < (d x (T x) + d y (T y)) / 2 ∧
        F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤ F ((d x (T x) + d y (T y)) / 2)

/-- Definitional unfolding of `IsBRecKannanContractionWith`. -/
lemma isBRecKannanContractionWith_def (s : ℝ) (d : X → X → ℝ) (F φ : ℝ → ℝ) (T : X → X) :
    IsBRecKannanContractionWith s d F φ T = (IsImPhiPair F φ ∧
      ∀ x y : X, 0 < d (T x) (T y) →
        0 < (d x (T x) + d y (T y)) / 2 ∧
          F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤ F ((d x (T x) + d y (T y)) / 2)) := rfl

@[grind =]
lemma isBRecKannanContractionWith_iff :
    IsBRecKannanContractionWith s d F φ T ↔ IsImPhiPair F φ ∧
      ∀ x y : X, 0 < d (T x) (T y) →
        0 < (d x (T x) + d y (T y)) / 2 ∧
          F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤ F ((d x (T x) + d y (T y)) / 2) := Iff.rfl

/-- Underlying `IsImPhiPair` of a Kannan-type $(\Im)$ contraction. -/
lemma IsBRecKannanContractionWith.isImPhiPair (hT : IsBRecKannanContractionWith s d F φ T) :
    IsImPhiPair F φ := hT.1

/-- Underlying Piri–Kumam function of a Kannan-type $(\Im)$ contraction. -/
lemma IsBRecKannanContractionWith.isPiriKumamFunction (hT : IsBRecKannanContractionWith s d F φ T) :
    IsPiriKumamFunction F := hT.1.1

/-- Underlying control function $\phi \in \Phi$ of a Kannan-type $(\Im)$ contraction. -/
lemma IsBRecKannanContractionWith.isPhiControl (hT : IsBRecKannanContractionWith s d F φ T) :
    IsPhiControl φ := hT.1.2

/-- Strict positivity of $(d(x, Tx) + d(y, Ty)) / 2$ when $d(Tx, Ty) > 0$. -/
lemma IsBRecKannanContractionWith.mean_pos_of_apply_pos
    (hT : IsBRecKannanContractionWith s d F φ T) {x y : X}
    (hpos : 0 < d (T x) (T y)) : 0 < (d x (T x) + d y (T y)) / 2 := (hT.2 x y hpos).1

/-- Contractive inequality of `IsBRecKannanContractionWith` when $d(Tx, Ty) > 0$. -/
lemma IsBRecKannanContractionWith.apply_add_phi_le
    (hT : IsBRecKannanContractionWith s d F φ T) {x y : X} (hpos : 0 < d (T x) (T y)) :
    F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤ F ((d x (T x) + d y (T y)) / 2) := (hT.2 x y hpos).2

/-- Existential form: $T$ is a $(\phi, F)$-Kannan-type $(\Im)$ contraction. -/
def IsBRecKannanContraction (s : ℝ) (d : X → X → ℝ) (T : X → X) : Prop :=
  ∃ F φ : ℝ → ℝ, IsBRecKannanContractionWith s d F φ T

/-- Definitional unfolding of `IsBRecKannanContraction`. -/
lemma isBRecKannanContraction_def (s : ℝ) (d : X → X → ℝ) (T : X → X) :
    IsBRecKannanContraction s d T = ∃ F φ : ℝ → ℝ, IsBRecKannanContractionWith s d F φ T := rfl

@[grind =]
lemma isBRecKannanContraction_iff :
    IsBRecKannanContraction s d T ↔
      ∃ F φ : ℝ → ℝ, IsBRecKannanContractionWith s d F φ T := Iff.rfl

/-- Packaging an explicit Kannan-type $(\Im)$ witness into `IsBRecKannanContraction`. -/
lemma IsBRecKannanContractionWith.isBRecKannanContraction
    (hT : IsBRecKannanContractionWith s d F φ T) : IsBRecKannanContraction s d T := ⟨F, φ, hT⟩

/-- Every Kannan-type $(\Im)$ contraction is a type-$(\Im)$ $(\phi, F)$-contraction. -/
theorem IsBRecImContractionWith.of_isBRecKannanContractionWith (hd : IsRectangularBMetric s d)
    (hT : IsBRecKannanContractionWith s d F φ T) : IsBRecImContractionWith s d F φ T := by
  refine ⟨hT.isImPhiPair, fun x y hpos ↦ ?_⟩
  have hmean_pos : 0 < (d x (T x) + d y (T y)) / 2 := hT.mean_pos_of_apply_pos hpos
  have hmax_pos : 0 < brecImMax d T x y := brecImMax_pos_of_apply_pos hd hpos
  have hmean_le : (d x (T x) + d y (T y)) / 2 ≤ brecImMax d T x y := by
    have h1 : d x (T x) ≤ brecImMax d T x y := le_brecImMax_left_apply d T x y
    have h2 : d y (T y) ≤ brecImMax d T x y := le_brecImMax_right_apply d T x y
    linarith
  have hF_le : F ((d x (T x) + d y (T y)) / 2) ≤ F (brecImMax d T x y) :=
    (hT.isPiriKumamFunction.le_iff_le hmean_pos hmax_pos).mpr hmean_le
  exact (hT.apply_add_phi_le hpos).trans hF_le

/-- Existential reduction from Kannan-type $(\Im)$ contractions to type-$(\Im)$
$(\phi, F)$-contractions. -/
theorem IsBRecImContraction.of_isBRecKannanContraction (hd : IsRectangularBMetric s d)
    (hT : IsBRecKannanContraction s d T) : IsBRecImContraction s d T :=
  let ⟨F, φ, h⟩ := hT
  ⟨F, φ, IsBRecImContractionWith.of_isBRecKannanContractionWith hd h⟩

/-- A self-mapping $T : X \to X$ on a $b$-rectangular metric space $(X, d)$ with parameter $s$ is a
*$(\phi, F)$-Reich-type contraction* witnessed by $(F, \phi)$ if either `IsWardowskiPhiPair F φ` or
`IsImPhiPair F φ` holds and
$F(s^2 d(Tx, Ty)) + \phi(d(x, y)) \le F((d(x, y) + d(x, Tx) + d(y, Ty)) / 3)$ holds for all
$x, y \in X$ with $d(Tx, Ty) > 0$. -/
def IsBRecReichContractionWith (s : ℝ) (d : X → X → ℝ) (F φ : ℝ → ℝ) (T : X → X) : Prop :=
  (IsWardowskiPhiPair F φ ∨ IsImPhiPair F φ) ∧
    ∀ x y : X, 0 < d (T x) (T y) →
      F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤ F ((d x y + d x (T x) + d y (T y)) / 3)

/-- Definitional unfolding of `IsBRecReichContractionWith`. -/
lemma isBRecReichContractionWith_def (s : ℝ) (d : X → X → ℝ) (F φ : ℝ → ℝ) (T : X → X) :
    IsBRecReichContractionWith s d F φ T = ((IsWardowskiPhiPair F φ ∨ IsImPhiPair F φ) ∧
      ∀ x y : X, 0 < d (T x) (T y) →
        F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤ F ((d x y + d x (T x) + d y (T y)) / 3)) := rfl

@[grind =]
lemma isBRecReichContractionWith_iff :
    IsBRecReichContractionWith s d F φ T ↔ (IsWardowskiPhiPair F φ ∨ IsImPhiPair F φ) ∧
      ∀ x y : X, 0 < d (T x) (T y) →
        F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤ F ((d x y + d x (T x) + d y (T y)) / 3) :=
  Iff.rfl

/-- Strict monotonicity of $F$ on $(0, \infty)$ under `IsBRecReichContractionWith`. -/
lemma IsBRecReichContractionWith.strictMonoOn (hT : IsBRecReichContractionWith s d F φ T) :
    StrictMonoOn F (Ioi 0) :=
  hT.1.elim (fun h ↦ h.isWardowskiFunction.strictMonoOn)
    (fun h ↦ h.isPiriKumamFunction.strictMonoOn)

/-- Control property $\phi \in \Phi$ under `IsBRecReichContractionWith`. -/
lemma IsBRecReichContractionWith.isPhiControl (hT : IsBRecReichContractionWith s d F φ T) :
    IsPhiControl φ :=
  hT.1.elim (fun h ↦ h.isPhiControl) (fun h ↦ h.isPhiControl)

/-- Asymptotic decay $u_n \to 0$ for any positive sequence satisfying
$\phi(u_n) + F(u_{n+1}) \le F(u_n)$ under `IsBRecReichContractionWith`. -/
theorem IsBRecReichContractionWith.tendsto_zero_of_phi_add_le
    (hT : IsBRecReichContractionWith s d F φ T) {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hstep : ∀ n, φ (u n) + F (u (n + 1)) ≤ F (u n)) : Tendsto u atTop (nhds 0) :=
  hT.1.elim (fun h ↦ h.tendsto_zero_of_phi_add_le hu hstep)
    (fun h ↦ h.isPiriKumamFunction.tendsto_zero_of_phi_add_le h.isPhiControl hu hstep)

/-- Contractive inequality of `IsBRecReichContractionWith` when $d(Tx, Ty) > 0$. -/
lemma IsBRecReichContractionWith.apply_add_phi_le (hT : IsBRecReichContractionWith s d F φ T)
    {x y : X} (hpos : 0 < d (T x) (T y)) :
    F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤ F ((d x y + d x (T x) + d y (T y)) / 3) :=
  hT.2 x y hpos

/-- Existential form: $T$ is a $(\phi, F)$-Reich-type contraction. -/
def IsBRecReichContraction (s : ℝ) (d : X → X → ℝ) (T : X → X) : Prop :=
  ∃ F φ : ℝ → ℝ, IsBRecReichContractionWith s d F φ T

/-- Definitional unfolding of `IsBRecReichContraction`. -/
lemma isBRecReichContraction_def (s : ℝ) (d : X → X → ℝ) (T : X → X) :
    IsBRecReichContraction s d T = ∃ F φ : ℝ → ℝ, IsBRecReichContractionWith s d F φ T := rfl

@[grind =]
lemma isBRecReichContraction_iff :
    IsBRecReichContraction s d T ↔
      ∃ F φ : ℝ → ℝ, IsBRecReichContractionWith s d F φ T := Iff.rfl

/-- Packaging an explicit Reich-type witness into `IsBRecReichContraction`. -/
lemma IsBRecReichContractionWith.isBRecReichContraction
    (hT : IsBRecReichContractionWith s d F φ T) : IsBRecReichContraction s d T := ⟨F, φ, hT⟩

/-- Every Reich-type contraction witnessed by $(F, \phi) \in \Im \times \Phi$ is a type-$(\Im)$
$(\phi, F)$-contraction. -/
theorem IsBRecImContractionWith.of_isBRecReichContractionWith_im (hd : IsRectangularBMetric s d)
    (hIm : IsImPhiPair F φ)
    (hT : ∀ x y : X, 0 < d (T x) (T y) →
      F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤ F ((d x y + d x (T x) + d y (T y)) / 3)) :
    IsBRecImContractionWith s d F φ T := by
  refine ⟨hIm, fun x y hpos ↦ (hT x y hpos).trans ((hIm.isPiriKumamFunction.le_iff_le ?_
    (brecImMax_pos_of_apply_pos hd hpos)).mpr ?_)⟩
  · have hxy : x ≠ y := by rintro rfl; rw [hd.self] at hpos; exact lt_irrefl _ hpos
    linarith [hd.pos_of_ne hxy, hd.nonneg x (T x), hd.nonneg y (T y)]
  · linarith [le_brecImMax_self d T x y, le_brecImMax_left_apply d T x y,
      le_brecImMax_right_apply d T x y]

end ContractionClasses

end Papers.arxiv_2201_05689
