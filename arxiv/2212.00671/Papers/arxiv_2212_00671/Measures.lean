module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Biswas, "Prasatul Matrix: A Direct
   Comparison Approach for Analyzing Evolutionary Optimization Algorithms", arXiv:2212.00671
   (v1), https://arxiv.org/abs/2212.00671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00671.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# D-Scores and K-Scores: Definitions and Structural Identities

Formalization of the five direct comparison performance measures derived from the Prasatul matrix
$\mathcal{L}$ in Section 2.4 of Anupam Biswas (`arXiv:2212.00671v1`):

1. **D-scores**: levelwise optimality `dOptimalityLevel` ($O_1, O_2, O_3$), `directOptimality`
   ($DO = O_1 + 0.5\,O_2 - O_3$), levelwise comparability `dComparabilityLevel`
   ($C_1, C_2, C_3$), and `directComparability` ($DC = C_1 + 0.5\,C_2 - C_3$).
2. **K-scores**: total-count and trace definitions (`matrixTotal`, `matrixTrace`), levelwise
   overall optimality `kOptimalityLevel` ($K_1^o, K_2^o, K_3^o$), `overallOptimality` ($KO$),
   levelwise overall comparability `kComparabilityLevel` ($K_1^c, K_2^c, K_3^c$),
   `overallComparability` ($KC$), and `overallTogether` ($KT$).
3. **Structural identities**: equivalence of the componentwise and expanded single-fraction
   forms of $KO$ and $KC$, vanishing of $C_3$ on every Prasatul matrix, and unit-sum conservation
   of $K^o$ and $K^c$ components.

## Main declarations

- `Papers.arxiv_2212_00671.dOptimalityLevel`,
  `Papers.arxiv_2212_00671.directOptimalityOfMatrix`,
  `Papers.arxiv_2212_00671.directOptimality`.
- `Papers.arxiv_2212_00671.dComparabilityLevel`,
  `Papers.arxiv_2212_00671.directComparabilityOfMatrix`,
  `Papers.arxiv_2212_00671.directComparability`,
  `Papers.arxiv_2212_00671.dComparabilityLevel_lose_prasatulMatrix`.
- `Papers.arxiv_2212_00671.matrixTotal`, `Papers.arxiv_2212_00671.matrixTrace`,
  `Papers.arxiv_2212_00671.kOptimalityLevel`,
  `Papers.arxiv_2212_00671.overallOptimalityOfMatrix`,
  `Papers.arxiv_2212_00671.overallOptimality`.
- `Papers.arxiv_2212_00671.kComparabilityLevel`,
  `Papers.arxiv_2212_00671.overallComparabilityOfMatrix`,
  `Papers.arxiv_2212_00671.overallComparability`,
  `Papers.arxiv_2212_00671.overallTogetherOfMatrix`,
  `Papers.arxiv_2212_00671.overallTogether`.
- `Papers.arxiv_2212_00671.literalKOptimalityLevelTrace`,
  `Papers.arxiv_2212_00671.literalOverallOptimalityTrace`.

## Source correspondence

From `bare_jrnl_main.tex` (`arXiv:2212.00671v1`):
- Section 2.4.1 (lines 269–315): `dOptimalityLevel`, `directOptimality`, `dComparabilityLevel`,
  `directComparability`.
- Section 2.4.2 (lines 317–380): `kOptimalityLevel`, `overallOptimality`, `kComparabilityLevel`,
  `overallComparability`, `overallTogether`, and expanded identities.

## Formalization Notes

See `README.md#formalization-notes` for `arXiv:2212.00671v1` notes on the trace denominator
typo $\sum \mathcal{L}_{ii}$ vs $n$ in the individual $K$-score component equations and on
$C_3 = 0$ forcing $DC \ge 0$.
-/

public section

namespace Papers.arxiv_2212_00671

open scoped BigOperators Matrix

/-! ### D-Scores (Direct Optimality and Direct Comparability) -/

section DScores

/-- Level-$j$ direct optimality component $O_{j+1} = \mathcal{L}_{1,j+1} /
(1 + \sum_{i=1}^3 \mathcal{L}_{i,j+1})$ of a $3 \times 3$ count matrix. -/
noncomputable def dOptimalityLevel (L : Matrix (Fin 3) (Fin 3) ℕ) (j : Fin 3) : ℝ :=
  (L 0 j : ℝ) / (1 + ∑ i : Fin 3, (L i j : ℝ))

/-- Unfolding lemma for `dOptimalityLevel`. -/
lemma dOptimalityLevel_def (L : Matrix (Fin 3) (Fin 3) ℕ) (j : Fin 3) :
    dOptimalityLevel L j = (L 0 j : ℝ) / (1 + ∑ i : Fin 3, (L i j : ℝ)) := by
  rfl

/-- Evaluation lemma for `dOptimalityLevel`. -/
@[simp, grind =]
lemma dOptimalityLevel_apply (L : Matrix (Fin 3) (Fin 3) ℕ) (j : Fin 3) :
    dOptimalityLevel L j = (L 0 j : ℝ) / (1 + ∑ i : Fin 3, (L i j : ℝ)) := by
  rfl

/-- Nonnegativity of each component `dOptimalityLevel L j`. -/
theorem dOptimalityLevel_nonneg (L : Matrix (Fin 3) (Fin 3) ℕ) (j : Fin 3) :
    0 ≤ dOptimalityLevel L j := by
  rw [dOptimalityLevel_apply]
  positivity

/-- Strict upper bound `dOptimalityLevel L j < 1` for every count matrix `L`. -/
theorem dOptimalityLevel_lt_one (L : Matrix (Fin 3) (Fin 3) ℕ) (j : Fin 3) :
    dOptimalityLevel L j < 1 := by
  rw [dOptimalityLevel_apply]
  have hden : (0 : ℝ) < 1 + ∑ i : Fin 3, (L i j : ℝ) := by positivity
  rw [div_lt_one hden]
  have hle : (L 0 j : ℝ) ≤ ∑ i : Fin 3, (L i j : ℝ) :=
    Finset.single_le_sum (fun i _ ↦ (Nat.cast_nonneg (L i j) : (0 : ℝ) ≤ L i j))
      (Finset.mem_univ 0)
  linarith

/-- Direct Optimality ($DO = O_1 + 0.5\,O_2 - O_3$) of a $3 \times 3$ count matrix. -/
noncomputable def directOptimalityOfMatrix (L : Matrix (Fin 3) (Fin 3) ℕ) : ℝ :=
  dOptimalityLevel L 0 + (1 / 2 : ℝ) * dOptimalityLevel L 1 - dOptimalityLevel L 2

/-- Unfolding lemma for `directOptimalityOfMatrix`. -/
lemma directOptimalityOfMatrix_def (L : Matrix (Fin 3) (Fin 3) ℕ) :
    directOptimalityOfMatrix L =
      dOptimalityLevel L 0 + (1 / 2 : ℝ) * dOptimalityLevel L 1 - dOptimalityLevel L 2 := by
  rfl

/-- Evaluation lemma for `directOptimalityOfMatrix`. -/
@[simp, grind =]
lemma directOptimalityOfMatrix_apply (L : Matrix (Fin 3) (Fin 3) ℕ) :
    directOptimalityOfMatrix L =
      dOptimalityLevel L 0 + (1 / 2 : ℝ) * dOptimalityLevel L 1 - dOptimalityLevel L 2 := by
  rfl

/-- Direct Optimality ($DO$) of primary vector `p` vs alternative vector `q` with optima `O`. -/
noncomputable def directOptimality {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) : ℝ :=
  directOptimalityOfMatrix (prasatulMatrix O p q)

/-- Evaluation lemma for `directOptimality`. -/
@[simp, grind =]
lemma directOptimality_apply {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    directOptimality O p q = directOptimalityOfMatrix (prasatulMatrix O p q) := by
  rfl

/-- Level-$i$ direct comparability component $C_{i+1} = \mathcal{L}_{i+1,1} /
(1 + \sum_{j=1}^3 \mathcal{L}_{i+1,j})$ of a $3 \times 3$ count matrix. -/
noncomputable def dComparabilityLevel (L : Matrix (Fin 3) (Fin 3) ℕ) (i : Fin 3) : ℝ :=
  (L i 0 : ℝ) / (1 + ∑ j : Fin 3, (L i j : ℝ))

/-- Evaluation lemma for `dComparabilityLevel`. -/
@[simp, grind =]
lemma dComparabilityLevel_apply (L : Matrix (Fin 3) (Fin 3) ℕ) (i : Fin 3) :
    dComparabilityLevel L i = (L i 0 : ℝ) / (1 + ∑ j : Fin 3, (L i j : ℝ)) := by
  rfl

/-- Nonnegativity of each component `dComparabilityLevel L i`. -/
theorem dComparabilityLevel_nonneg (L : Matrix (Fin 3) (Fin 3) ℕ) (i : Fin 3) :
    0 ≤ dComparabilityLevel L i := by
  rw [dComparabilityLevel_apply]
  positivity

/-- Strict upper bound `dComparabilityLevel L i < 1` for every count matrix `L`. -/
theorem dComparabilityLevel_lt_one (L : Matrix (Fin 3) (Fin 3) ℕ) (i : Fin 3) :
    dComparabilityLevel L i < 1 := by
  rw [dComparabilityLevel_apply]
  have hden : (0 : ℝ) < 1 + ∑ j : Fin 3, (L i j : ℝ) := by positivity
  rw [div_lt_one hden]
  have hle : (L i 0 : ℝ) ≤ ∑ j : Fin 3, (L i j : ℝ) :=
    Finset.single_le_sum (fun j _ ↦ (Nat.cast_nonneg (L i j) : (0 : ℝ) ≤ L i j))
      (Finset.mem_univ 0)
  linarith

/-- On any Prasatul matrix, $C_3 = 0$ because $\mathcal{L}_{31} = 0$. -/
theorem dComparabilityLevel_lose_prasatulMatrix {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    dComparabilityLevel (prasatulMatrix O p q) 2 = 0 := by
  rw [dComparabilityLevel_apply, prasatulMatrix_lose_best_eq_zero]
  simp

/-- Direct Comparability ($DC = C_1 + 0.5\,C_2 - C_3$) of a $3 \times 3$ count matrix. -/
noncomputable def directComparabilityOfMatrix (L : Matrix (Fin 3) (Fin 3) ℕ) : ℝ :=
  dComparabilityLevel L 0 + (1 / 2 : ℝ) * dComparabilityLevel L 1 - dComparabilityLevel L 2

/-- Evaluation lemma for `directComparabilityOfMatrix`. -/
@[simp, grind =]
lemma directComparabilityOfMatrix_apply (L : Matrix (Fin 3) (Fin 3) ℕ) :
    directComparabilityOfMatrix L =
      dComparabilityLevel L 0 + (1 / 2 : ℝ) * dComparabilityLevel L 1 -
        dComparabilityLevel L 2 := by
  rfl

/-- Direct Comparability ($DC$) of primary vector `p` vs alternative vector `q` with optima
`O`. -/
noncomputable def directComparability {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) : ℝ :=
  directComparabilityOfMatrix (prasatulMatrix O p q)

/-- Evaluation lemma for `directComparability`. -/
@[simp, grind =]
lemma directComparability_apply {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    directComparability O p q = directComparabilityOfMatrix (prasatulMatrix O p q) := by
  rfl

/-- On any Prasatul matrix, $DC = C_1 + 0.5\,C_2$ because $C_3 = 0$. -/
theorem directComparability_eq_add {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    directComparability O p q =
      dComparabilityLevel (prasatulMatrix O p q) 0 +
        (1 / 2 : ℝ) * dComparabilityLevel (prasatulMatrix O p q) 1 := by
  rw [directComparability_apply, directComparabilityOfMatrix_apply,
    dComparabilityLevel_lose_prasatulMatrix, sub_zero]

end DScores

/-! ### K-Scores (Overall Optimality, Overall Comparability, and Overall Together) -/

section KScores

/-- Total count $\sum_{i,j} \mathcal{L}_{ij}$ of entries of a $3 \times 3$ matrix. -/
def matrixTotal (L : Matrix (Fin 3) (Fin 3) ℕ) : ℕ :=
  ∑ i : Fin 3, ∑ j : Fin 3, L i j

/-- Evaluation lemma for `matrixTotal`. -/
@[simp, grind =]
lemma matrixTotal_apply (L : Matrix (Fin 3) (Fin 3) ℕ) :
    matrixTotal L = ∑ i : Fin 3, ∑ j : Fin 3, L i j := by
  rfl

/-- Total count of `prasatulMatrix O p q` equals `n` whenever $O \le U_b$. -/
theorem matrixTotal_prasatulMatrix {n : ℕ} [NeZero n] {O : ℝ} {p q : Fin n → ℝ}
    (hO : O ≤ universeBest p q) :
    matrixTotal (prasatulMatrix O p q) = n :=
  sum_prasatulMatrix hO

/-- Matrix trace $\sum_{i=1}^3 \mathcal{L}_{ii}$ of a $3 \times 3$ count matrix. -/
def matrixTrace (L : Matrix (Fin 3) (Fin 3) ℕ) : ℕ :=
  ∑ i : Fin 3, L i i

/-- Evaluation lemma for `matrixTrace`. -/
@[simp, grind =]
lemma matrixTrace_apply (L : Matrix (Fin 3) (Fin 3) ℕ) :
    matrixTrace L = ∑ i : Fin 3, L i i := by
  rfl

/-- Overall optimality component $K_{j+1}^o = (\sum_{i=1}^3 \mathcal{L}_{i,j+1}) / N$
normalized by total count $N = \sum_{i,j} \mathcal{L}_{ij}$. -/
noncomputable def kOptimalityLevel (L : Matrix (Fin 3) (Fin 3) ℕ) (j : Fin 3) : ℝ :=
  (∑ i : Fin 3, (L i j : ℝ)) / (matrixTotal L : ℝ)

/-- Evaluation lemma for `kOptimalityLevel`. -/
@[simp, grind =]
lemma kOptimalityLevel_apply (L : Matrix (Fin 3) (Fin 3) ℕ) (j : Fin 3) :
    kOptimalityLevel L j = (∑ i : Fin 3, (L i j : ℝ)) / (matrixTotal L : ℝ) := by
  rfl

/-- Nonnegativity of `kOptimalityLevel L j`. -/
theorem kOptimalityLevel_nonneg (L : Matrix (Fin 3) (Fin 3) ℕ) (j : Fin 3) :
    0 ≤ kOptimalityLevel L j := by
  rw [kOptimalityLevel_apply]
  positivity

/-- For any nonzero count matrix `L`, the three $K^o$ components sum to $1$. -/
theorem sum_kOptimalityLevel {L : Matrix (Fin 3) (Fin 3) ℕ} (hL : 0 < matrixTotal L) :
    ∑ j : Fin 3, kOptimalityLevel L j = 1 := by
  simp only [kOptimalityLevel_apply, ← Finset.sum_div]
  rw [Finset.sum_comm, div_eq_one_iff_eq]
  · simp [matrixTotal_apply]
  · exact Nat.cast_ne_zero.mpr hL.ne'

/-- Overall Optimality ($KO = K_1^o + 0.5\,K_2^o - K_3^o$) of a $3 \times 3$ count matrix. -/
noncomputable def overallOptimalityOfMatrix (L : Matrix (Fin 3) (Fin 3) ℕ) : ℝ :=
  kOptimalityLevel L 0 + (1 / 2 : ℝ) * kOptimalityLevel L 1 - kOptimalityLevel L 2

/-- Evaluation lemma for `overallOptimalityOfMatrix`. -/
@[simp, grind =]
lemma overallOptimalityOfMatrix_apply (L : Matrix (Fin 3) (Fin 3) ℕ) :
    overallOptimalityOfMatrix L =
      kOptimalityLevel L 0 + (1 / 2 : ℝ) * kOptimalityLevel L 1 - kOptimalityLevel L 2 := by
  rfl

/-- Equivalence between the componentwise definition of `overallOptimalityOfMatrix` and the
single-fraction expansion in the source. -/
theorem overallOptimalityOfMatrix_eq_expanded (L : Matrix (Fin 3) (Fin 3) ℕ) :
    overallOptimalityOfMatrix L =
      ((∑ i : Fin 3, (L i 0 : ℝ)) + (1 / 2 : ℝ) * (∑ i : Fin 3, (L i 1 : ℝ)) -
        (∑ i : Fin 3, (L i 2 : ℝ))) / (matrixTotal L : ℝ) := by
  simp only [overallOptimalityOfMatrix_apply, kOptimalityLevel_apply]
  ring

/-- Overall Optimality ($KO$) of primary vector `p` vs alternative vector `q` with optima `O`. -/
noncomputable def overallOptimality {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) : ℝ :=
  overallOptimalityOfMatrix (prasatulMatrix O p q)

/-- Evaluation lemma for `overallOptimality`. -/
@[simp, grind =]
lemma overallOptimality_apply {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    overallOptimality O p q = overallOptimalityOfMatrix (prasatulMatrix O p q) := by
  rfl

/-- Overall comparability component $K_{i+1}^c = (\sum_{j=1}^3 \mathcal{L}_{i+1,j}) / N$
normalized by total count $N = \sum_{i,j} \mathcal{L}_{ij}$. -/
noncomputable def kComparabilityLevel (L : Matrix (Fin 3) (Fin 3) ℕ) (i : Fin 3) : ℝ :=
  (∑ j : Fin 3, (L i j : ℝ)) / (matrixTotal L : ℝ)

/-- Evaluation lemma for `kComparabilityLevel`. -/
@[simp, grind =]
lemma kComparabilityLevel_apply (L : Matrix (Fin 3) (Fin 3) ℕ) (i : Fin 3) :
    kComparabilityLevel L i = (∑ j : Fin 3, (L i j : ℝ)) / (matrixTotal L : ℝ) := by
  rfl

/-- Nonnegativity of `kComparabilityLevel L i`. -/
theorem kComparabilityLevel_nonneg (L : Matrix (Fin 3) (Fin 3) ℕ) (i : Fin 3) :
    0 ≤ kComparabilityLevel L i := by
  rw [kComparabilityLevel_apply]
  positivity

/-- For any nonzero count matrix `L`, the three $K^c$ components sum to $1$. -/
theorem sum_kComparabilityLevel {L : Matrix (Fin 3) (Fin 3) ℕ} (hL : 0 < matrixTotal L) :
    ∑ i : Fin 3, kComparabilityLevel L i = 1 := by
  simp only [kComparabilityLevel_apply, ← Finset.sum_div]
  rw [div_eq_one_iff_eq]
  · simp [matrixTotal_apply]
  · exact Nat.cast_ne_zero.mpr hL.ne'

/-- Overall Comparability ($KC = K_1^c + 0.5\,K_2^c - K_3^c$) of a $3 \times 3$ count matrix. -/
noncomputable def overallComparabilityOfMatrix (L : Matrix (Fin 3) (Fin 3) ℕ) : ℝ :=
  kComparabilityLevel L 0 + (1 / 2 : ℝ) * kComparabilityLevel L 1 - kComparabilityLevel L 2

/-- Evaluation lemma for `overallComparabilityOfMatrix`. -/
@[simp, grind =]
lemma overallComparabilityOfMatrix_apply (L : Matrix (Fin 3) (Fin 3) ℕ) :
    overallComparabilityOfMatrix L =
      kComparabilityLevel L 0 + (1 / 2 : ℝ) * kComparabilityLevel L 1 -
        kComparabilityLevel L 2 := by
  rfl

/-- Equivalence between the componentwise definition of `overallComparabilityOfMatrix` and the
single-fraction expansion in the source. -/
theorem overallComparabilityOfMatrix_eq_expanded (L : Matrix (Fin 3) (Fin 3) ℕ) :
    overallComparabilityOfMatrix L =
      ((∑ j : Fin 3, (L 0 j : ℝ)) + (1 / 2 : ℝ) * (∑ j : Fin 3, (L 1 j : ℝ)) -
        (∑ j : Fin 3, (L 2 j : ℝ))) / (matrixTotal L : ℝ) := by
  simp only [overallComparabilityOfMatrix_apply, kComparabilityLevel_apply]
  ring

/-- Overall Comparability ($KC$) of primary vector `p` vs alternative vector `q` with optima
`O`. -/
noncomputable def overallComparability {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) : ℝ :=
  overallComparabilityOfMatrix (prasatulMatrix O p q)

/-- Evaluation lemma for `overallComparability`. -/
@[simp, grind =]
lemma overallComparability_apply {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    overallComparability O p q = overallComparabilityOfMatrix (prasatulMatrix O p q) := by
  rfl

/-- Overall Together ($KT = (a + b + d + e) / N$) summing the upper-left $2 \times 2$ block
(Win/Tie combined with Best/Average) over total count $N$. -/
noncomputable def overallTogetherOfMatrix (L : Matrix (Fin 3) (Fin 3) ℕ) : ℝ :=
  ((L 0 0 + L 0 1 + L 1 0 + L 1 1 : ℕ) : ℝ) / (matrixTotal L : ℝ)

/-- Evaluation lemma for `overallTogetherOfMatrix`. -/
@[simp, grind =]
lemma overallTogetherOfMatrix_apply (L : Matrix (Fin 3) (Fin 3) ℕ) :
    overallTogetherOfMatrix L =
      ((L 0 0 + L 0 1 + L 1 0 + L 1 1 : ℕ) : ℝ) / (matrixTotal L : ℝ) := by
  rfl

/-- Overall Together ($KT$) of primary vector `p` vs alternative vector `q` with optima `O`. -/
noncomputable def overallTogether {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) : ℝ :=
  overallTogetherOfMatrix (prasatulMatrix O p q)

/-- Evaluation lemma for `overallTogether`. -/
@[simp, grind =]
lemma overallTogether_apply {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ) :
    overallTogether O p q = overallTogetherOfMatrix (prasatulMatrix O p q) := by
  rfl

/-- Trace-normalized optimality component $(\sum_{i=1}^3 \mathcal{L}_{i,j+1}) /
(\sum_{i=1}^3 \mathcal{L}_{ii})$ normalizing by the matrix diagonal trace rather than total
count. -/
noncomputable def literalKOptimalityLevelTrace (L : Matrix (Fin 3) (Fin 3) ℕ) (j : Fin 3) : ℝ :=
  (∑ i : Fin 3, (L i j : ℝ)) / (matrixTrace L : ℝ)

/-- Evaluation lemma for `literalKOptimalityLevelTrace`. -/
@[simp, grind =]
lemma literalKOptimalityLevelTrace_apply (L : Matrix (Fin 3) (Fin 3) ℕ) (j : Fin 3) :
    literalKOptimalityLevelTrace L j = (∑ i : Fin 3, (L i j : ℝ)) / (matrixTrace L : ℝ) := by
  rfl

/-- Literal trace-normalized Overall Optimality `KO` using `literalKOptimalityLevelTrace`,
defined solely for errata verification. -/
noncomputable def literalOverallOptimalityTrace (L : Matrix (Fin 3) (Fin 3) ℕ) : ℝ :=
  literalKOptimalityLevelTrace L 0 + (1 / 2 : ℝ) * literalKOptimalityLevelTrace L 1 -
    literalKOptimalityLevelTrace L 2

/-- Evaluation lemma for `literalOverallOptimalityTrace`. -/
@[simp, grind =]
lemma literalOverallOptimalityTrace_apply (L : Matrix (Fin 3) (Fin 3) ℕ) :
    literalOverallOptimalityTrace L =
      literalKOptimalityLevelTrace L 0 + (1 / 2 : ℝ) * literalKOptimalityLevelTrace L 1 -
        literalKOptimalityLevelTrace L 2 := by
  rfl

end KScores

end Papers.arxiv_2212_00671
