module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "An Introduction to Complex
   Game Theory", arXiv:2204.02277 (v1), https://arxiv.org/abs/2204.02277, DOI:
   https://doi.org/10.48550/arXiv.2204.02277. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02277.Defs

/-!
# Domination, Equalizing Systems, Relaxed Conic LCP, and Symmetry Definitions (`arXiv:2204.02277v1`)

This module defines the domination, row/column elimination, equalizing linear systems, Step 4
relaxed conic/block-LCP formulations, and symmetric game predicates studied in Sections 6–9 of Nick
Dimou, *An Introduction to Complex Game Theory* (`arXiv:2204.02277v1`), under standard Lean axioms:

- **Section 6 domination and row/column elimination**: `RowWeaklyDominatedByRow`,
  `ColWeaklyDominatedByCol`, `RowStrictlyDominatedByRow`, `ColStrictlyDominatedByCol`,
  `RowWeaklyDominatedByPair`, `ColWeaklyDominatedByPair`, `RowStrictlyDominatedByPair`,
  `ColStrictlyDominatedByPair`, `RowWeaklyDominatedByMixed`, `ColWeaklyDominatedByMixed`,
  `RowStrictlyDominatedByMixed`, `ColStrictlyDominatedByMixed`, `eliminateRow`, and `eliminateCol`.
- **Section 7 equalizing strategies and complex linear systems**: `IsEqualizingStrategyI`,
  `IsEqualizingStrategyII`, `SolvesComplexSystemI`, `SolvesComplexSystemII`, and
  `IsSmallestEqualizingArgument`.
- **Section 8 unconstrained linear systems, relaxed conic problems, and 4-block complex LCP**:
  `SolvesUnconstrainedSystemI`, `SolvesUnconstrainedSystemII`, `IsRelaxedPrimalFeasible`,
  `IsRelaxedPrimalOptimal`, `IsRelaxedDualFeasible`, `IsRelaxedDualOptimal`, `step4LCPMatrix`,
  `step4LCPVec`, `step4LCPArg`, and `step4LCPSol`.
- **Section 9 fair, square, skew-Hermitian, and symmetric games**: `IsFairComplexGame`,
  `IsSquareComplexGame`, `IsSkewHermitianComplexGame`, and `IsSymmetricComplexGame`.

## Main declarations

- `Papers.arxiv_2204_02277.RowWeaklyDominatedByRow`,
  `Papers.arxiv_2204_02277.ColWeaklyDominatedByCol`,
  `Papers.arxiv_2204_02277.RowWeaklyDominatedByPair`,
  `Papers.arxiv_2204_02277.RowWeaklyDominatedByMixed`,
  `Papers.arxiv_2204_02277.eliminateRow`, `Papers.arxiv_2204_02277.eliminateCol`
- `Papers.arxiv_2204_02277.IsEqualizingStrategyI`,
  `Papers.arxiv_2204_02277.IsEqualizingStrategyII`,
  `Papers.arxiv_2204_02277.SolvesComplexSystemI`,
  `Papers.arxiv_2204_02277.SolvesComplexSystemII`,
  `Papers.arxiv_2204_02277.IsSmallestEqualizingArgument`
- `Papers.arxiv_2204_02277.IsRelaxedPrimalOptimal`,
  `Papers.arxiv_2204_02277.IsRelaxedDualOptimal`,
  `Papers.arxiv_2204_02277.step4LCPMatrix`, `Papers.arxiv_2204_02277.step4LCPSol`
- `Papers.arxiv_2204_02277.IsFairComplexGame`, `Papers.arxiv_2204_02277.IsSquareComplexGame`,
  `Papers.arxiv_2204_02277.IsSkewHermitianComplexGame`,
  `Papers.arxiv_2204_02277.IsSymmetricComplexGame`

## Source correspondence

- `main.tex` lines 714–826: Section 6 domination definitions
  (Definitions 6.1–6.6) and row/column elimination.
- `main.tex` lines 975–1111: Section 7 equalizing strategies
  (Definition 7.1), systems (7.3)–(7.6), and smallest equalizing
  argument.
- `main.tex` lines 1122–1206: Section 8 linear systems
  (8.1)–(8.2), relaxed conic problems $(\tilde{P})$ and $(\tilde{D})$, and
  4-block complex LCP $(M, q, \gamma)$.
- `main.tex` lines 1268–1279: Section 9 fair, square,
  skew-Hermitian, and symmetric (Definition 9.5) complex games.

## Formalization notes

In `main.tex` lines 1168 and 1178, $(\tilde{P})$ and $(\tilde{D})$ write
$A z' - e \in (\tilde{\mathcal{T}})^*$ and $-A^* w' + e \in (\tilde{\mathcal{S}})^*$ where
$z' \in \mathbb{C}^m$, $w' \in \mathbb{C}^n$, and $A \in \mathbb{C}^{m \times n}$ require
$A^* z' - e \in \mathbb{C}^n$ and $-A w' + e \in \mathbb{C}^m$, matching the block matrix $M$ in
lines 1185–1190 (`step4LCPMatrix`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_02277

open scoped ComplexConjugate Matrix

/-! ### Section 6: Strategy domination and row/column elimination -/

/-- Row $i_0$ of $A$ is weakly dominated by row $i_1$ against player $II$'s pure strategies
$T^n_\beta$ (Definition 6.1). -/
def RowWeaklyDominatedByRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (β : ℝ)
    (i₀ i₁ : Fin m) : Prop :=
  (∀ j : Fin (n ^ 2),
      complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j) ≤
        complexPayoff A (Pi.single i₁ 1) (pureStrategyVec β j)) ∧
    ∃ j₀ : Fin (n ^ 2),
      complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j₀) <
        complexPayoff A (Pi.single i₁ 1) (pureStrategyVec β j₀)

@[simp, grind =]
theorem rowWeaklyDominatedByRow_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {β : ℝ}
    {i₀ i₁ : Fin m} :
    RowWeaklyDominatedByRow A β i₀ i₁ ↔
      (∀ j : Fin (n ^ 2),
          complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j) ≤
            complexPayoff A (Pi.single i₁ 1) (pureStrategyVec β j)) ∧
        ∃ j₀ : Fin (n ^ 2),
          complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j₀) <
            complexPayoff A (Pi.single i₁ 1) (pureStrategyVec β j₀) := by
  rfl

/-- Column $j_0$ of $A$ is weakly dominated by column $j_1$ against player $I$'s pure strategies
$T^m_\alpha$ (Definition 6.1). -/
def ColWeaklyDominatedByCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α : ℝ)
    (j₀ j₁ : Fin n) : Prop :=
  (∀ i : Fin (m ^ 2),
      complexPayoff A (pureStrategyVec α i) (Pi.single j₁ 1) ≤
        complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1)) ∧
    ∃ i₀ : Fin (m ^ 2),
      complexPayoff A (pureStrategyVec α i₀) (Pi.single j₁ 1) <
        complexPayoff A (pureStrategyVec α i₀) (Pi.single j₀ 1)

@[simp, grind =]
theorem colWeaklyDominatedByCol_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α : ℝ}
    {j₀ j₁ : Fin n} :
    ColWeaklyDominatedByCol A α j₀ j₁ ↔
      (∀ i : Fin (m ^ 2),
          complexPayoff A (pureStrategyVec α i) (Pi.single j₁ 1) ≤
            complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1)) ∧
        ∃ i₀ : Fin (m ^ 2),
          complexPayoff A (pureStrategyVec α i₀) (Pi.single j₁ 1) <
            complexPayoff A (pureStrategyVec α i₀) (Pi.single j₀ 1) := by
  rfl

/-- Row $i_0$ of $A$ is strictly dominated by row $i_1$ (Definition 6.2). -/
def RowStrictlyDominatedByRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (β : ℝ)
    (i₀ i₁ : Fin m) : Prop :=
  ∀ j : Fin (n ^ 2),
    complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j) <
      complexPayoff A (Pi.single i₁ 1) (pureStrategyVec β j)

@[simp, grind =]
theorem rowStrictlyDominatedByRow_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {β : ℝ}
    {i₀ i₁ : Fin m} :
    RowStrictlyDominatedByRow A β i₀ i₁ ↔
      ∀ j : Fin (n ^ 2),
        complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j) <
          complexPayoff A (Pi.single i₁ 1) (pureStrategyVec β j) := by
  rfl

/-- Column $j_0$ of $A$ is strictly dominated by column $j_1$ (Definition 6.2). -/
def ColStrictlyDominatedByCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α : ℝ)
    (j₀ j₁ : Fin n) : Prop :=
  ∀ i : Fin (m ^ 2),
    complexPayoff A (pureStrategyVec α i) (Pi.single j₁ 1) <
      complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1)

@[simp, grind =]
theorem colStrictlyDominatedByCol_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α : ℝ}
    {j₀ j₁ : Fin n} :
    ColStrictlyDominatedByCol A α j₀ j₁ ↔
      ∀ i : Fin (m ^ 2),
        complexPayoff A (pureStrategyVec α i) (Pi.single j₁ 1) <
          complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1) := by
  rfl

/-- Row $i_0$ of $A$ is weakly dominated by rows $i_1, i_2$ with weight $\lambda \in (0, 1)$
(Definition 6.3). -/
def RowWeaklyDominatedByPair {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (β : ℝ)
    (i₀ i₁ i₂ : Fin m) (t : ℝ) : Prop :=
  0 < t ∧ t < 1 ∧
    (∀ j : Fin (n ^ 2),
        complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j) ≤
          complexPayoff A
            (t • (Pi.single i₁ 1 : Fin m → ℂ) + (1 - t) • (Pi.single i₂ 1 : Fin m → ℂ))
            (pureStrategyVec β j)) ∧
    ∃ j₀ : Fin (n ^ 2),
      complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j₀) <
        complexPayoff A
          (t • (Pi.single i₁ 1 : Fin m → ℂ) + (1 - t) • (Pi.single i₂ 1 : Fin m → ℂ))
          (pureStrategyVec β j₀)

@[simp, grind =]
theorem rowWeaklyDominatedByPair_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {β : ℝ}
    {i₀ i₁ i₂ : Fin m} {t : ℝ} :
    RowWeaklyDominatedByPair A β i₀ i₁ i₂ t ↔
      0 < t ∧ t < 1 ∧
        (∀ j : Fin (n ^ 2),
            complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j) ≤
              complexPayoff A
                (t • (Pi.single i₁ 1 : Fin m → ℂ) + (1 - t) • (Pi.single i₂ 1 : Fin m → ℂ))
                (pureStrategyVec β j)) ∧
        ∃ j₀ : Fin (n ^ 2),
          complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j₀) <
            complexPayoff A
              (t • (Pi.single i₁ 1 : Fin m → ℂ) + (1 - t) • (Pi.single i₂ 1 : Fin m → ℂ))
              (pureStrategyVec β j₀) := by
  rfl

/-- Column $j_0$ of $A$ is weakly dominated by columns $j_1, j_2$ with weight $\lambda \in (0, 1)$
(Definition 6.3). -/
def ColWeaklyDominatedByPair {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α : ℝ)
    (j₀ j₁ j₂ : Fin n) (t : ℝ) : Prop :=
  0 < t ∧ t < 1 ∧
    (∀ i : Fin (m ^ 2),
        complexPayoff A (pureStrategyVec α i)
          (t • (Pi.single j₁ 1 : Fin n → ℂ) + (1 - t) • (Pi.single j₂ 1 : Fin n → ℂ)) ≤
          complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1)) ∧
    ∃ i₀ : Fin (m ^ 2),
      complexPayoff A (pureStrategyVec α i₀)
        (t • (Pi.single j₁ 1 : Fin n → ℂ) + (1 - t) • (Pi.single j₂ 1 : Fin n → ℂ)) <
        complexPayoff A (pureStrategyVec α i₀) (Pi.single j₀ 1)

@[simp, grind =]
theorem colWeaklyDominatedByPair_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α : ℝ}
    {j₀ j₁ j₂ : Fin n} {t : ℝ} :
    ColWeaklyDominatedByPair A α j₀ j₁ j₂ t ↔
      0 < t ∧ t < 1 ∧
        (∀ i : Fin (m ^ 2),
            complexPayoff A (pureStrategyVec α i)
              (t • (Pi.single j₁ 1 : Fin n → ℂ) + (1 - t) • (Pi.single j₂ 1 : Fin n → ℂ)) ≤
              complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1)) ∧
        ∃ i₀ : Fin (m ^ 2),
          complexPayoff A (pureStrategyVec α i₀)
            (t • (Pi.single j₁ 1 : Fin n → ℂ) + (1 - t) • (Pi.single j₂ 1 : Fin n → ℂ)) <
            complexPayoff A (pureStrategyVec α i₀) (Pi.single j₀ 1) := by
  rfl

/-- Row $i_0$ of $A$ is strictly dominated by rows $i_1, i_2$ with weight $\lambda \in (0, 1)$
(Definition 6.4). -/
def RowStrictlyDominatedByPair {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (β : ℝ)
    (i₀ i₁ i₂ : Fin m) (t : ℝ) : Prop :=
  0 < t ∧ t < 1 ∧
    ∀ j : Fin (n ^ 2),
      complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j) <
        complexPayoff A
          (t • (Pi.single i₁ 1 : Fin m → ℂ) + (1 - t) • (Pi.single i₂ 1 : Fin m → ℂ))
          (pureStrategyVec β j)

@[simp, grind =]
theorem rowStrictlyDominatedByPair_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {β : ℝ}
    {i₀ i₁ i₂ : Fin m} {t : ℝ} :
    RowStrictlyDominatedByPair A β i₀ i₁ i₂ t ↔
      0 < t ∧ t < 1 ∧
        ∀ j : Fin (n ^ 2),
          complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j) <
            complexPayoff A
              (t • (Pi.single i₁ 1 : Fin m → ℂ) + (1 - t) • (Pi.single i₂ 1 : Fin m → ℂ))
              (pureStrategyVec β j) := by
  rfl

/-- Column $j_0$ of $A$ is strictly dominated by columns $j_1, j_2$ with weight
$\lambda \in (0, 1)$ (Definition 6.4). -/
def ColStrictlyDominatedByPair {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α : ℝ)
    (j₀ j₁ j₂ : Fin n) (t : ℝ) : Prop :=
  0 < t ∧ t < 1 ∧
    ∀ i : Fin (m ^ 2),
      complexPayoff A (pureStrategyVec α i)
        (t • (Pi.single j₁ 1 : Fin n → ℂ) + (1 - t) • (Pi.single j₂ 1 : Fin n → ℂ)) <
        complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1)

@[simp, grind =]
theorem colStrictlyDominatedByPair_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α : ℝ}
    {j₀ j₁ j₂ : Fin n} {t : ℝ} :
    ColStrictlyDominatedByPair A α j₀ j₁ j₂ t ↔
      0 < t ∧ t < 1 ∧
        ∀ i : Fin (m ^ 2),
          complexPayoff A (pureStrategyVec α i)
            (t • (Pi.single j₁ 1 : Fin n → ℂ) + (1 - t) • (Pi.single j₂ 1 : Fin n → ℂ)) <
            complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1) := by
  rfl

/-- Row $i_0$ of $A$ is weakly dominated by mixed strategy $z \in S^m_\alpha$
(Definition 6.5). -/
def RowWeaklyDominatedByMixed {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (i₀ : Fin m) (z : Fin m → ℂ) : Prop :=
  z ∈ mixedStrategySet m α ∧
    (∀ j : Fin (n ^ 2),
        complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j) ≤
          complexPayoff A z (pureStrategyVec β j)) ∧
    ∃ j₀ : Fin (n ^ 2),
      complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j₀) <
        complexPayoff A z (pureStrategyVec β j₀)

@[simp, grind =]
theorem rowWeaklyDominatedByMixed_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {i₀ : Fin m} {z : Fin m → ℂ} :
    RowWeaklyDominatedByMixed A α β i₀ z ↔
      z ∈ mixedStrategySet m α ∧
        (∀ j : Fin (n ^ 2),
            complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j) ≤
              complexPayoff A z (pureStrategyVec β j)) ∧
        ∃ j₀ : Fin (n ^ 2),
          complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j₀) <
            complexPayoff A z (pureStrategyVec β j₀) := by
  rfl

/-- Column $j_0$ of $A$ is weakly dominated by mixed strategy $w \in S^n_\beta$
(Definition 6.5). -/
def ColWeaklyDominatedByMixed {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (j₀ : Fin n) (w : Fin n → ℂ) : Prop :=
  w ∈ mixedStrategySet n β ∧
    (∀ i : Fin (m ^ 2),
        complexPayoff A (pureStrategyVec α i) w ≤
          complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1)) ∧
    ∃ i₀ : Fin (m ^ 2),
      complexPayoff A (pureStrategyVec α i₀) w <
        complexPayoff A (pureStrategyVec α i₀) (Pi.single j₀ 1)

@[simp, grind =]
theorem colWeaklyDominatedByMixed_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {j₀ : Fin n} {w : Fin n → ℂ} :
    ColWeaklyDominatedByMixed A α β j₀ w ↔
      w ∈ mixedStrategySet n β ∧
        (∀ i : Fin (m ^ 2),
            complexPayoff A (pureStrategyVec α i) w ≤
              complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1)) ∧
        ∃ i₀ : Fin (m ^ 2),
          complexPayoff A (pureStrategyVec α i₀) w <
            complexPayoff A (pureStrategyVec α i₀) (Pi.single j₀ 1) := by
  rfl

/-- Row $i_0$ of $A$ is strictly dominated by mixed strategy $z \in S^m_\alpha$
(Definition 6.6). -/
def RowStrictlyDominatedByMixed {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (i₀ : Fin m) (z : Fin m → ℂ) : Prop :=
  z ∈ mixedStrategySet m α ∧
    ∀ j : Fin (n ^ 2),
      complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j) <
        complexPayoff A z (pureStrategyVec β j)

@[simp, grind =]
theorem rowStrictlyDominatedByMixed_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {i₀ : Fin m} {z : Fin m → ℂ} :
    RowStrictlyDominatedByMixed A α β i₀ z ↔
      z ∈ mixedStrategySet m α ∧
        ∀ j : Fin (n ^ 2),
          complexPayoff A (Pi.single i₀ 1) (pureStrategyVec β j) <
            complexPayoff A z (pureStrategyVec β j) := by
  rfl

/-- Column $j_0$ of $A$ is strictly dominated by mixed strategy $w \in S^n_\beta$
(Definition 6.6). -/
def ColStrictlyDominatedByMixed {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (j₀ : Fin n) (w : Fin n → ℂ) : Prop :=
  w ∈ mixedStrategySet n β ∧
    ∀ i : Fin (m ^ 2),
      complexPayoff A (pureStrategyVec α i) w <
        complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1)

@[simp, grind =]
theorem colStrictlyDominatedByMixed_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {j₀ : Fin n} {w : Fin n → ℂ} :
    ColStrictlyDominatedByMixed A α β j₀ w ↔
      w ∈ mixedStrategySet n β ∧
        ∀ i : Fin (m ^ 2),
          complexPayoff A (pureStrategyVec α i) w <
            complexPayoff A (pureStrategyVec α i) (Pi.single j₀ 1) := by
  rfl

/-- Submatrix $A' \in \mathbb{C}^{m \times n}$ obtained by eliminating row $i_0$ of
$A \in \mathbb{C}^{(m+1) \times n}$. -/
def eliminateRow {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℂ) (i₀ : Fin (m + 1)) :
    Matrix (Fin m) (Fin n) ℂ :=
  A.submatrix i₀.succAbove id

theorem eliminateRow_def {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℂ) (i₀ : Fin (m + 1)) :
    eliminateRow A i₀ = A.submatrix i₀.succAbove id := by
  rfl

@[simp, grind =]
theorem eliminateRow_apply {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℂ) (i₀ : Fin (m + 1))
    (i : Fin m) (j : Fin n) :
    eliminateRow A i₀ i j = A (i₀.succAbove i) j := by
  rfl

/-- Submatrix $A' \in \mathbb{C}^{m \times n}$ obtained by eliminating column $j_0$ of
$A \in \mathbb{C}^{m \times (n+1)}$. -/
def eliminateCol {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℂ) (j₀ : Fin (n + 1)) :
    Matrix (Fin m) (Fin n) ℂ :=
  A.submatrix id j₀.succAbove

theorem eliminateCol_def {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℂ) (j₀ : Fin (n + 1)) :
    eliminateCol A j₀ = A.submatrix id j₀.succAbove := by
  rfl

@[simp, grind =]
theorem eliminateCol_apply {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℂ) (j₀ : Fin (n + 1))
    (i : Fin m) (j : Fin n) :
    eliminateCol A j₀ i j = A i (j₀.succAbove j) := by
  rfl

/-! ### Section 7: Equalizing strategies and complex linear systems -/

/-- Mixed strategy $z \in S^m_\alpha$ of player $I$ is equalizing with real constant $c$ if
$\mathrm{Re}(z^* A d^j) = c$ for every pure strategy $d^j \in T^n_\beta$ (Definition 7.1). -/
def IsEqualizingStrategyI {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (z : Fin m → ℂ) (c : ℝ) : Prop :=
  z ∈ mixedStrategySet m α ∧ ∀ j : Fin (n ^ 2), complexPayoff A z (pureStrategyVec β j) = c

@[simp, grind =]
theorem isEqualizingStrategyI_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {z : Fin m → ℂ} {c : ℝ} :
    IsEqualizingStrategyI A α β z c ↔
      z ∈ mixedStrategySet m α ∧
        ∀ j : Fin (n ^ 2), complexPayoff A z (pureStrategyVec β j) = c := by
  rfl

/-- Mixed strategy $w \in S^n_\beta$ of player $II$ is equalizing with real constant $c$ if
$\mathrm{Re}((d^i)^* A w) = c$ for every pure strategy $d^i \in T^m_\alpha$
(Definition 7.1). -/
def IsEqualizingStrategyII {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (w : Fin n → ℂ) (c : ℝ) : Prop :=
  w ∈ mixedStrategySet n β ∧ ∀ i : Fin (m ^ 2), complexPayoff A (pureStrategyVec α i) w = c

@[simp, grind =]
theorem isEqualizingStrategyII_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {w : Fin n → ℂ} {c : ℝ} :
    IsEqualizingStrategyII A α β w c ↔
      w ∈ mixedStrategySet n β ∧
        ∀ i : Fin (m ^ 2), complexPayoff A (pureStrategyVec α i) w = c := by
  rfl

/-- Complex linear system (7.5) for player $I$:
$\sum_{i} \overline{z_i}\, a_{ij} = \eta$ for all $j$, $\sum_i \overline{z_i} = 1$, and
$|\arg(\overline{z_i})| \le \alpha$ for all $i$. -/
def SolvesComplexSystemI {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α : ℝ)
    (z : Fin m → ℂ) (η : ℂ) : Prop :=
  (∀ j : Fin n, ∑ i : Fin m, conj (z i) * A i j = η) ∧
    (∑ i : Fin m, conj (z i) = 1) ∧
    ∀ i : Fin m, |(conj (z i)).arg| ≤ α

@[simp, grind =]
theorem solvesComplexSystemI_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α : ℝ}
    {z : Fin m → ℂ} {η : ℂ} :
    SolvesComplexSystemI A α z η ↔
      (∀ j : Fin n, ∑ i : Fin m, conj (z i) * A i j = η) ∧
        (∑ i : Fin m, conj (z i) = 1) ∧
        ∀ i : Fin m, |(conj (z i)).arg| ≤ α := by
  rfl

/-- Complex linear system (7.6) for player $II$:
$\sum_{j} a_{ij}\, w_j = \theta$ for all $i$, $\sum_j w_j = 1$, and $|\arg(w_j)| \le \beta$ for
all $j$. -/
def SolvesComplexSystemII {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (β : ℝ)
    (w : Fin n → ℂ) (θ : ℂ) : Prop :=
  (∀ i : Fin m, ∑ j : Fin n, A i j * w j = θ) ∧
    (∑ j : Fin n, w j = 1) ∧
    ∀ j : Fin n, |(w j).arg| ≤ β

@[simp, grind =]
theorem solvesComplexSystemII_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {β : ℝ}
    {w : Fin n → ℂ} {θ : ℂ} :
    SolvesComplexSystemII A β w θ ↔
      (∀ i : Fin m, ∑ j : Fin n, A i j * w j = θ) ∧
        (∑ j : Fin n, w j = 1) ∧
        ∀ j : Fin n, |(w j).arg| ≤ β := by
  rfl

/-- Predicate that $\gamma \in (0, \frac{\pi}{2})$ is the smallest (lowest) equalizing argument of
$G_{\mathcal{C}}(A)$: $\underline{h} < \overline{h}$ and both (7.5) and
(7.6) are feasible at $\alpha = \beta = \gamma$, and $\gamma$ is least among all such
arguments. -/
def IsSmallestEqualizingArgument {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) (γ : ℝ) : Prop :=
  IsLeast
    {γ' : ℝ | 0 < γ' ∧ γ' < Real.pi / 2 ∧
      pureLowerValue A γ' γ' < pureUpperValue A γ' γ' ∧
      (∃ z η, SolvesComplexSystemI A γ' z η) ∧
      ∃ w θ, SolvesComplexSystemII A γ' w θ}
    γ

theorem isSmallestEqualizingArgument_def {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) (γ : ℝ) :
    IsSmallestEqualizingArgument A γ =
      IsLeast
        {γ' : ℝ | 0 < γ' ∧ γ' < Real.pi / 2 ∧
          pureLowerValue A γ' γ' < pureUpperValue A γ' γ' ∧
          (∃ z η, SolvesComplexSystemI A γ' z η) ∧
          ∃ w θ, SolvesComplexSystemII A γ' w θ}
        γ := by
  rfl

/-! ### Section 8: Unconstrained linear systems, relaxed conic programs, and 4-block LCP -/

/-- Unconstrained complex linear system (8.1) for player $I$ prior to argument check:
$\sum_i z_i a_{ij} = \eta$ for all $j$ and $\sum_i z_i = 1$. -/
def SolvesUnconstrainedSystemI {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (z : Fin m → ℂ) (η : ℂ) : Prop :=
  (∀ j : Fin n, ∑ i : Fin m, z i * A i j = η) ∧ ∑ i : Fin m, z i = 1

@[simp, grind =]
theorem solvesUnconstrainedSystemI_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {z : Fin m → ℂ} {η : ℂ} :
    SolvesUnconstrainedSystemI A z η ↔
      (∀ j : Fin n, ∑ i : Fin m, z i * A i j = η) ∧ ∑ i : Fin m, z i = 1 := by
  rfl

/-- Unconstrained complex linear system (8.2) for player $II$ prior to argument check:
$\sum_j a_{ij} w_j = \theta$ for all $i$ and $\sum_j w_j = 1$. -/
def SolvesUnconstrainedSystemII {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (w : Fin n → ℂ) (θ : ℂ) : Prop :=
  (∀ i : Fin m, ∑ j : Fin n, A i j * w j = θ) ∧ ∑ j : Fin n, w j = 1

@[simp, grind =]
theorem solvesUnconstrainedSystemII_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {w : Fin n → ℂ} {θ : ℂ} :
    SolvesUnconstrainedSystemII A w θ ↔
      (∀ i : Fin m, ∑ j : Fin n, A i j * w j = θ) ∧ ∑ j : Fin n, w j = 1 := by
  rfl

/-- Relaxed primal conic feasibility for problem $(\tilde{P})$ (`main.tex` lines 1165–1171):
$z' \in \hat{\mathcal{S}}$ and $A^* z' - e \in (\tilde{\mathcal{T}})^*$. -/
def IsRelaxedPrimalFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (z' : Fin m → ℂ) : Prop :=
  z' ∈ strategyCone m α ∧ (Aᴴ *ᵥ z' - onesVec n) ∈ dualCone (sectorCone n β)

@[simp, grind =]
theorem isRelaxedPrimalFeasible_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {z' : Fin m → ℂ} :
    IsRelaxedPrimalFeasible A α β z' ↔
      z' ∈ strategyCone m α ∧ (Aᴴ *ᵥ z' - onesVec n) ∈ dualCone (sectorCone n β) := by
  rfl

/-- Optimal feasible solution $z'$ of relaxed problem $(\tilde{P})$. -/
def IsRelaxedPrimalOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (z' : Fin m → ℂ) : Prop :=
  IsRelaxedPrimalFeasible A α β z' ∧
    ∀ z'' : Fin m → ℂ, IsRelaxedPrimalFeasible A α β z'' →
      realInner (onesVec m) z' ≤ realInner (onesVec m) z''

@[simp, grind =]
theorem isRelaxedPrimalOptimal_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {z' : Fin m → ℂ} :
    IsRelaxedPrimalOptimal A α β z' ↔
      IsRelaxedPrimalFeasible A α β z' ∧
        ∀ z'' : Fin m → ℂ, IsRelaxedPrimalFeasible A α β z'' →
          realInner (onesVec m) z' ≤ realInner (onesVec m) z'' := by
  rfl

/-- Relaxed dual conic feasibility for problem $(\tilde{D})$ (`main.tex` lines 1175–1181):
$w' \in \hat{\mathcal{T}}$ and $-(A w') + e \in (\tilde{\mathcal{S}})^*$. -/
def IsRelaxedDualFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (w' : Fin n → ℂ) : Prop :=
  w' ∈ strategyCone n β ∧ (-(A *ᵥ w') + onesVec m) ∈ dualCone (sectorCone m α)

@[simp, grind =]
theorem isRelaxedDualFeasible_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {w' : Fin n → ℂ} :
    IsRelaxedDualFeasible A α β w' ↔
      w' ∈ strategyCone n β ∧ (-(A *ᵥ w') + onesVec m) ∈ dualCone (sectorCone m α) := by
  rfl

/-- Optimal feasible solution $w'$ of relaxed problem $(\tilde{D})$. -/
def IsRelaxedDualOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (w' : Fin n → ℂ) : Prop :=
  IsRelaxedDualFeasible A α β w' ∧
    ∀ w'' : Fin n → ℂ, IsRelaxedDualFeasible A α β w'' →
      realInner (onesVec n) w'' ≤ realInner (onesVec n) w'

@[simp, grind =]
theorem isRelaxedDualOptimal_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {w' : Fin n → ℂ} :
    IsRelaxedDualOptimal A α β w' ↔
      IsRelaxedDualFeasible A α β w' ∧
        ∀ w'' : Fin n → ℂ, IsRelaxedDualFeasible A α β w'' →
          realInner (onesVec n) w'' ≤ realInner (onesVec n) w' := by
  rfl

/-- Four-block complex LCP matrix $M$ on `Fin ((m + n) + (n + m))` from Section 8 Step 4
(`main.tex` lines 1185–1190). -/
def step4LCPMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin ((m + n) + (n + m))) (Fin ((m + n) + (n + m))) ℂ :=
  Matrix.of fun r c ↦
    Fin.addCases
      (fun rL ↦
        Fin.addCases
          (fun i ↦
            Fin.addCases
              (fun cL ↦ Fin.addCases (fun _ ↦ 0) (fun j ↦ -A i j) cL)
              (fun cR ↦ Fin.addCases (fun j ↦ -onesMatrix m n i j) (fun _ ↦ 0) cR)
              c)
          (fun j ↦
            Fin.addCases
              (fun cL ↦ Fin.addCases (fun i ↦ Aᴴ j i) (fun _ ↦ 0) cL)
              (fun cR ↦ Fin.addCases (fun _ ↦ 0) (fun i ↦ -(onesMatrix m n)ᴴ j i) cR)
              c)
          rL)
      (fun rR ↦
        Fin.addCases
          (fun j ↦
            Fin.addCases
              (fun cL ↦ Fin.addCases (fun i ↦ (onesMatrix m n)ᴴ j i) (fun _ ↦ 0) cL)
              (fun _ ↦ 0)
              c)
          (fun i ↦
            Fin.addCases
              (fun cL ↦ Fin.addCases (fun _ ↦ 0) (fun j ↦ onesMatrix m n i j) cL)
              (fun _ ↦ 0)
              c)
          rR)
      r

theorem step4LCPMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (r c : Fin ((m + n) + (n + m))) :
    step4LCPMatrix A r c =
      Fin.addCases
        (fun rL ↦
          Fin.addCases
            (fun i ↦
              Fin.addCases
                (fun cL ↦ Fin.addCases (fun _ ↦ 0) (fun j ↦ -A i j) cL)
                (fun cR ↦ Fin.addCases (fun j ↦ -onesMatrix m n i j) (fun _ ↦ 0) cR)
                c)
            (fun j ↦
              Fin.addCases
                (fun cL ↦ Fin.addCases (fun i ↦ Aᴴ j i) (fun _ ↦ 0) cL)
                (fun cR ↦ Fin.addCases (fun _ ↦ 0) (fun i ↦ -(onesMatrix m n)ᴴ j i) cR)
                c)
            rL)
        (fun rR ↦
          Fin.addCases
            (fun j ↦
              Fin.addCases
                (fun cL ↦ Fin.addCases (fun i ↦ (onesMatrix m n)ᴴ j i) (fun _ ↦ 0) cL)
                (fun _ ↦ 0)
                c)
            (fun i ↦
              Fin.addCases
                (fun cL ↦ Fin.addCases (fun _ ↦ 0) (fun j ↦ onesMatrix m n i j) cL)
                (fun _ ↦ 0)
                c)
            rR)
        r := by
  rfl

/-- Four-block complex LCP constant vector $q = (e, -e, 0, 0)^T$ from Section 8 Step 4 (`main.tex`
lines 1195–1200). -/
def step4LCPVec (m n : ℕ) : Fin ((m + n) + (n + m)) → ℂ :=
  Fin.addCases
    (Fin.addCases (onesVec m) (-onesVec n))
    (fun _ ↦ 0)

theorem step4LCPVec_def (m n : ℕ) :
    step4LCPVec m n = Fin.addCases (Fin.addCases (onesVec m) (-onesVec n)) (fun _ ↦ 0) := by
  rfl

/-- Four-block complex LCP argument bound $\gamma = (\alpha e, \beta e, \frac{\pi}{2} e,
\frac{\pi}{2} e)^T$ from Section 8 Step 4 (`main.tex` lines 1200–1205). -/
noncomputable def step4LCPArg (m n : ℕ) (α β : ℝ) : Fin ((m + n) + (n + m)) → ℝ :=
  Fin.addCases
    (Fin.addCases (fun _ ↦ α) (fun _ ↦ β))
    (fun _ ↦ Real.pi / 2)

theorem step4LCPArg_def (m n : ℕ) (α β : ℝ) :
    step4LCPArg m n α β =
      Fin.addCases (Fin.addCases (fun _ ↦ α) (fun _ ↦ β)) (fun _ ↦ Real.pi / 2) := by
  rfl

/-- Four-block complex LCP candidate vector $x = (z', w', 0, 0)^T$ from Section 8 Step 4
(`main.tex` lines 1190–1195). -/
def step4LCPSol {m n : ℕ} (z' : Fin m → ℂ) (w' : Fin n → ℂ) : Fin ((m + n) + (n + m)) → ℂ :=
  Fin.addCases
    (Fin.addCases z' w')
    (fun _ ↦ 0)

theorem step4LCPSol_def {m n : ℕ} (z' : Fin m → ℂ) (w' : Fin n → ℂ) :
    step4LCPSol z' w' = Fin.addCases (Fin.addCases z' w') (fun _ ↦ 0) := by
  rfl

/-! ### Section 9: Fair, square, skew-Hermitian, and symmetric games -/

/-- A two-player zero-sum complex game $G_{\mathcal{C}}(A)$ is fair if its value equals zero. -/
def IsFairComplexGame {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) : Prop :=
  gameValue A α β = 0

@[simp, grind =]
theorem isFairComplexGame_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} :
    IsFairComplexGame A α β ↔ gameValue A α β = 0 := by
  rfl

/-- A two-player zero-sum complex game $G_{\mathcal{C}}(A)$ is square if $m = n \ge 2$. -/
def IsSquareComplexGame {m n : ℕ} (_ : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  m = n ∧ 2 ≤ n

@[simp, grind =]
theorem isSquareComplexGame_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} :
    IsSquareComplexGame A ↔ m = n ∧ 2 ≤ n := by
  rfl

/-- A square two-player zero-sum complex game $G_{\mathcal{C}}(A)$ ($n \ge 2$) is skew-Hermitian
if $A = -A^*$. -/
def IsSkewHermitianComplexGame {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  2 ≤ n ∧ A = -Aᴴ

@[simp, grind =]
theorem isSkewHermitianComplexGame_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    IsSkewHermitianComplexGame A ↔ 2 ≤ n ∧ A = -Aᴴ := by
  rfl

/-- A two-player zero-sum complex game $G_{\mathcal{C}}(A)$ is symmetric (Definition 9.5) if it
is skew-Hermitian ($n \ge 2$, $A = -A^*$) and has common strategy argument
$\alpha = \beta \in (0, \frac{\pi}{2})$. -/
def IsSymmetricComplexGame {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (α β : ℝ) : Prop :=
  IsSkewHermitianComplexGame A ∧ α = β ∧ 0 < α ∧ α < Real.pi / 2

@[simp, grind =]
theorem isSymmetricComplexGame_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {α β : ℝ} :
    IsSymmetricComplexGame A α β ↔
      IsSkewHermitianComplexGame A ∧ α = β ∧ 0 < α ∧ α < Real.pi / 2 := by
  rfl

end Papers.arxiv_2204_02277
