module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Bao Liu, Lu-Lu Fang, Qian Zheng,
   Xin-Bei Peng, "The Laplacians, Kirchhoff index and complexity of linear M\"obius and cylinder
   octagonal-quadrilateral networks", arXiv:2205.00866 (v1), https://arxiv.org/abs/2205.00866.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2205_00866.Defs
public import Papers.arxiv_2205_00866.Preliminaries
public import Papers.arxiv_2205_00866.TridiagonalRecurrence
public import Papers.arxiv_2205_00866.WienerIndex

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Results: Kirchhoff Index, Spanning-Tree Complexity, and Asymptotic Wiener-to-Kirchhoff Ratio

Closed-form formulas for the Kirchhoff index and spanning-tree complexity, asymptotic Wiener-to-
Kirchhoff index ratios, and concrete benchmark evaluations under standard Lean axioms for the
Möbius octagonal-quadrilateral network $Q_n(8,4)$ (`mobiusOctQuadGraph n`) and cylinder
octagonal-quadrilateral network $Q'_n(8,4)$ (`cylinderOctQuadGraph n`).

## Main declarations

- **Laplacian block bridge, spectral positivity, and reciprocal-eigenvalue traces**:
  - `Papers.arxiv_2205_00866.mobiusLapS_eq_periodicLapS_one`,
    `cylinderLapS_eq_periodicLapS_neg_one`
  - `Papers.arxiv_2205_00866.charpoly_lapMatrix_mobiusOctQuadGraph`,
    `charpoly_lapMatrix_cylinderOctQuadGraph`
  - `Papers.arxiv_2205_00866.posSemidef_mobiusLapS`, `posSemidef_cylinderLapS`,
    `isHermitian_mobiusLapS`, `isHermitian_cylinderLapS`,
    `det_mobiusLapS`, `det_cylinderLapS`,
    `posDef_mobiusLapS`, `posDef_cylinderLapS`,
    `eigenvalues_mobiusLapS_pos`, `eigenvalues_cylinderLapS_pos`
  - `Papers.arxiv_2205_00866.sum_inv_eigenvalues_mobiusLapS_eq_div_det`,
    `sum_inv_eigenvalues_cylinderLapS_eq_div_det`,
    `sum_inv_eigenvalues_mobiusLapS`, `sum_inv_eigenvalues_cylinderLapS`,
    `trace_hermitianPseudoInverse_mobiusLapS`, `trace_hermitianPseudoInverse_cylinderLapS`
  - `Papers.arxiv_2205_00866.kirchhoffIndex_mobiusOctQuadGraph_eq_sum_inv_add_sum_inv`,
    `kirchhoffIndex_mobiusOctQuadGraph_eq_add_sum_inv`,
    `kirchhoffIndex_cylinderOctQuadGraph_eq_add_sum_inv`
- **Closed-form Kirchhoff indices and spanning-tree complexities**:
  - `Papers.arxiv_2205_00866.kirchhoffIndex_mobiusOctQuadGraph`,
    `kirchhoffIndex_cylinderOctQuadGraph`
  - `Papers.arxiv_2205_00866.prod_eigenvalues_mobiusLapS`,
    `prod_eigenvalues_cylinderLapS`,
    `complexity_mobiusOctQuadGraph`, `complexity_cylinderOctQuadGraph`
- **Asymptotic Wiener-to-Kirchhoff ratios**:
  - `Papers.arxiv_2205_00866.tendsto_wienerIndex_div_kirchhoffIndex_mobiusOctQuadGraph`,
    `tendsto_wienerIndex_div_kirchhoffIndex_cylinderOctQuadGraph`
- **Benchmark evaluations and intended-domain witness**:
  - `Papers.arxiv_2205_00866.kirchhoffIndex_mobiusOctQuadGraph_one`,
    `kirchhoffIndex_cylinderOctQuadGraph_one`,
    `kirchhoffIndex_mobiusOctQuadGraph_two`,
    `kirchhoffIndex_cylinderOctQuadGraph_two`,
    `kirchhoffIndex_mobiusOctQuadGraph_three`,
    `kirchhoffIndex_cylinderOctQuadGraph_three`,
    `kirchhoffIndex_mobiusOctQuadGraph_four_to_fifteen`,
    `kirchhoffIndex_cylinderOctQuadGraph_four_to_fifteen`,
    `kirchhoffIndex_mobiusOctQuadGraph_one_to_fifteen_approx`,
    `kirchhoffIndex_cylinderOctQuadGraph_one_to_fifteen_approx`
  - `Papers.arxiv_2205_00866.complexity_mobiusOctQuadGraph_one_two_three`,
    `complexity_cylinderOctQuadGraph_one_two_three`,
    `complexity_mobiusOctQuadGraph_four_to_eight`,
    `complexity_cylinderOctQuadGraph_four_to_eight`,
    `intended_domain_octQuad_three_witness`

## Source correspondence

- `arXiv:2205.00866v1`, Section 3, Equations (3.6)–(3.7) and Lemma 3.1: Laplacian characteristic
  polynomial factorizations, strict positivity of the $4n$ eigenvalues of $L_S$ and $L'_S$,
  reciprocal-eigenvalue Vieta identity on `mobiusLapS n`, and block decompositions of $Kf(Q_n(8,4))$
  and $Kf(Q'_n(8,4))$ (`charpoly_lapMatrix_mobiusOctQuadGraph`,
  `charpoly_lapMatrix_cylinderOctQuadGraph`, `eigenvalues_mobiusLapS_pos`,
  `eigenvalues_cylinderLapS_pos`, `sum_inv_eigenvalues_mobiusLapS_eq_div_det`,
  `kirchhoffIndex_mobiusOctQuadGraph_eq_sum_inv_add_sum_inv`,
  `kirchhoffIndex_mobiusOctQuadGraph_eq_add_sum_inv`).
- `arXiv:2205.00866v1`, Section 3, Theorem 3.2: closed-form Kirchhoff index of $Q_n(8,4)$
  (`kirchhoffIndex_mobiusOctQuadGraph`).
- `arXiv:2205.00866v1`, Section 3, Theorem 3.3: closed-form Kirchhoff index of $Q'_n(8,4)$
  (`kirchhoffIndex_cylinderOctQuadGraph`).
- `arXiv:2205.00866v1`, Section 3, Theorem 3.4: closed-form spanning-tree complexities
  $\mathscr{L}(Q_n(8,4))$ and $\mathscr{L}(Q'_n(8,4))$ (`complexity_mobiusOctQuadGraph`,
  `complexity_cylinderOctQuadGraph`).
- `arXiv:2205.00866v1`, Section 3, Tables 1 ($n = 1, \dots, 15$) and 2 ($n = 1, \dots, 8$), and
  Section 1 ($n = 3$ networks): exact rational Kirchhoff indices and `< 1 / 200` two-decimal
  rounding bounds for all $n = 1, \dots, 15$, exact integer spanning-tree complexities for all
  $n = 1, \dots, 8$, and bundled witness on $Q_3(8,4)$ and $Q'_3(8,4)$
  (`kirchhoffIndex_mobiusOctQuadGraph_one`, `kirchhoffIndex_cylinderOctQuadGraph_one`,
  `kirchhoffIndex_mobiusOctQuadGraph_two`, `kirchhoffIndex_cylinderOctQuadGraph_two`,
  `kirchhoffIndex_mobiusOctQuadGraph_three`, `kirchhoffIndex_cylinderOctQuadGraph_three`,
  `kirchhoffIndex_mobiusOctQuadGraph_four_to_fifteen`,
  `kirchhoffIndex_cylinderOctQuadGraph_four_to_fifteen`,
  `kirchhoffIndex_mobiusOctQuadGraph_one_to_fifteen_approx`,
  `kirchhoffIndex_cylinderOctQuadGraph_one_to_fifteen_approx`,
  `complexity_mobiusOctQuadGraph_one_two_three`, `complexity_cylinderOctQuadGraph_one_two_three`,
  `complexity_mobiusOctQuadGraph_four_to_eight`, `complexity_cylinderOctQuadGraph_four_to_eight`,
  `intended_domain_octQuad_three_witness`).
- `arXiv:2205.00866v1`, Section 4, Corollary 4.3: asymptotic limit `3` for
  $W(Q_n(8,4)) / Kf(Q_n(8,4))$ and $W(Q'_n(8,4)) / Kf(Q'_n(8,4))$ as $n \to \infty$
  (`tendsto_wienerIndex_div_kirchhoffIndex_mobiusOctQuadGraph`,
  `tendsto_wienerIndex_div_kirchhoffIndex_cylinderOctQuadGraph`).

## Formalization Notes

- Equation (3.11)'s `- 2` display typo in the denominator of $\sum_{j=1}^{4n} 1 / \beta_j$ is
  resolved with `+ 2` in `sum_inv_eigenvalues_mobiusLapS` and Theorem 3.2
  (`kirchhoffIndex_mobiusOctQuadGraph`).
- Corollary 4.3's asymptotic limit `3` holds for $Q'_n(8,4)$ with the repaired `+ 8 * n` linear
  term in `wienerIndex_cylinderOctQuadGraph`
  (`tendsto_wienerIndex_div_kirchhoffIndex_cylinderOctQuadGraph`).
-/

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

namespace Papers.arxiv_2205_00866

/-! ### 1. Bridge Between Network Blocks and Periodic Tridiagonal Matrices -/

/-- For `1 ≤ n`, the Möbius skew-symmetric Laplacian block `mobiusLapS n` coincides with the
signed-corner periodic tridiagonal matrix `periodicLapS n 1`. -/
theorem mobiusLapS_eq_periodicLapS_one {n : ℕ} (hn : 1 ≤ n) :
    mobiusLapS n = periodicLapS n 1 := by
  ext i j
  rw [mobiusLapS_apply hn, periodicLapS_apply]
  simp only [isRungIdx_iff, diagS1_def, pathAdj_iff, isWrapPair_iff]

/-- For `1 ≤ n`, the cylinder skew-symmetric Laplacian block `cylinderLapS n` coincides with the
signed-corner periodic tridiagonal matrix `periodicLapS n (-1)`. -/
theorem cylinderLapS_eq_periodicLapS_neg_one {n : ℕ} (hn : 1 ≤ n) :
    cylinderLapS n = periodicLapS n (-1) := by
  ext i j
  rw [cylinderLapS_apply hn, periodicLapS_apply]
  simp only [isRungIdx_iff, diagS1_def, pathAdj_iff, isWrapPair_iff]

/-- Characteristic-polynomial factorization of the Laplacian matrix of `mobiusOctQuadGraph n`
(`1 ≤ n`) into the cycle-graph Laplacian characteristic polynomial on `4 * n` vertices and
`(mobiusLapS n).charpoly`. -/
theorem charpoly_lapMatrix_mobiusOctQuadGraph {n : ℕ} (hn : 1 ≤ n) :
    ((mobiusOctQuadGraph n).lapMatrix ℝ).charpoly =
      ((SimpleGraph.cycleGraph (4 * n)).lapMatrix ℝ).charpoly * (mobiusLapS n).charpoly := by
  rw [lapMatrix_mobiusOctQuadGraph n, charpoly_fromBlocks_symm_pair, ← mobiusLapA_def,
    ← mobiusLapS_def, mobiusLapA_eq_lapMatrix_cycleGraph hn]

/-- Characteristic-polynomial factorization of the Laplacian matrix of `cylinderOctQuadGraph n`
(`1 ≤ n`) into the cycle-graph Laplacian characteristic polynomial on `4 * n` vertices and
`(cylinderLapS n).charpoly`. -/
theorem charpoly_lapMatrix_cylinderOctQuadGraph {n : ℕ} (hn : 1 ≤ n) :
    ((cylinderOctQuadGraph n).lapMatrix ℝ).charpoly =
      ((SimpleGraph.cycleGraph (4 * n)).lapMatrix ℝ).charpoly * (cylinderLapS n).charpoly := by
  rw [lapMatrix_cylinderOctQuadGraph n, charpoly_fromBlocks_symm_pair, ← cylinderLapA_def,
    ← cylinderLapS_def, cylinderLapA_eq_lapMatrix_cycleGraph hn]

/-- The Möbius Laplacian block `mobiusLapS n` is positive semidefinite for all `n`. -/
theorem posSemidef_mobiusLapS (n : ℕ) : (mobiusLapS n).PosSemidef := by
  have h := (mobiusOctQuadGraph n).posSemidef_lapMatrix ℝ
  rw [lapMatrix_mobiusOctQuadGraph n] at h
  exact (posSemidef_of_posSemidef_fromBlocks_symm_pair h).2

/-- The cylinder Laplacian block `cylinderLapS n` is positive semidefinite for all `n`. -/
theorem posSemidef_cylinderLapS (n : ℕ) : (cylinderLapS n).PosSemidef := by
  have h := (cylinderOctQuadGraph n).posSemidef_lapMatrix ℝ
  rw [lapMatrix_cylinderOctQuadGraph n] at h
  exact (posSemidef_of_posSemidef_fromBlocks_symm_pair h).2

/-- The Möbius Laplacian block `mobiusLapS n` is real symmetric (`IsHermitian`) for all `n`. -/
theorem isHermitian_mobiusLapS (n : ℕ) : (mobiusLapS n).IsHermitian :=
  (posSemidef_mobiusLapS n).isHermitian

/-- The cylinder Laplacian block `cylinderLapS n` is real symmetric (`IsHermitian`) for all `n`. -/
theorem isHermitian_cylinderLapS (n : ℕ) : (cylinderLapS n).IsHermitian :=
  (posSemidef_cylinderLapS n).isHermitian

/-- Closed-form determinant of `mobiusLapS n` for `1 ≤ n`: `det L_S = μ^n + ν^n + 2`. -/
theorem det_mobiusLapS {n : ℕ} (hn : 1 ≤ n) :
    (mobiusLapS n).det = muVal ^ n + nuVal ^ n + 2 := by
  rw [mobiusLapS_eq_periodicLapS_one hn, det_periodicLapS_one hn]

/-- Closed-form determinant of `cylinderLapS n` for `1 ≤ n`: `det L'_S = μ^n + ν^n - 2`. -/
theorem det_cylinderLapS {n : ℕ} (hn : 1 ≤ n) :
    (cylinderLapS n).det = muVal ^ n + nuVal ^ n - 2 := by
  rw [cylinderLapS_eq_periodicLapS_neg_one hn, det_periodicLapS_neg_one hn]

/-- For `1 ≤ n`, the Möbius Laplacian block `mobiusLapS n` is strictly positive definite. -/
theorem posDef_mobiusLapS {n : ℕ} (hn : 1 ≤ n) : (mobiusLapS n).PosDef := by
  rw [(posSemidef_mobiusLapS n).posDef_iff_det_ne_zero, det_mobiusLapS hn]
  exact (muVal_pow_add_nuVal_pow_add_two_pos n).ne'

/-- For `1 ≤ n`, the cylinder Laplacian block `cylinderLapS n` is strictly positive definite. -/
theorem posDef_cylinderLapS {n : ℕ} (hn : 1 ≤ n) : (cylinderLapS n).PosDef := by
  rw [(posSemidef_cylinderLapS n).posDef_iff_det_ne_zero, det_cylinderLapS hn]
  exact (muVal_pow_add_nuVal_pow_sub_two_pos hn).ne'

/-- Every eigenvalue of `mobiusLapS n` (`1 ≤ n`) is strictly positive. -/
theorem eigenvalues_mobiusLapS_pos {n : ℕ} (hn : 1 ≤ n) (j : Fin (4 * n)) :
    0 < (isHermitian_mobiusLapS n).eigenvalues j :=
  (posDef_mobiusLapS hn).eigenvalues_pos j

/-- Every eigenvalue of `cylinderLapS n` (`1 ≤ n`) is strictly positive. -/
theorem eigenvalues_cylinderLapS_pos {n : ℕ} (hn : 1 ≤ n) (j : Fin (4 * n)) :
    0 < (isHermitian_cylinderLapS n).eigenvalues j :=
  (posDef_cylinderLapS hn).eigenvalues_pos j

private lemma eigenvalues_congr {K : Type*} [Fintype K] [DecidableEq K]
    {A B : Matrix K K ℝ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues = hB.eigenvalues := by
  subst hAB
  rfl

private lemma trace_hermitianPseudoInverse_fin_eq_sum_inv_eigenvalues {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    M.hermitianPseudoInverse.trace = ∑ j : Fin m, (hM.eigenvalues j)⁻¹ := by
  rw [trace_hermitianPseudoInverse_eq_sum_inv_eigenvalues₀ hM]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  simp [Matrix.IsHermitian.eigenvalues, e]

/-- Vieta reciprocal-eigenvalue sum identity directly on the Möbius block `mobiusLapS n` (`1 ≤ n`):
the sum of reciprocals of its `4 * n` eigenvalues equals
`(-1) ^ (4 * n - 1) * (mobiusLapS n).charpoly.coeff 1 / (mobiusLapS n).det`. -/
theorem sum_inv_eigenvalues_mobiusLapS_eq_div_det {n : ℕ} (hn : 1 ≤ n) :
    (∑ j : Fin (4 * n), ((isHermitian_mobiusLapS n).eigenvalues j)⁻¹) =
      (-1 : ℝ) ^ (4 * n - 1) * (mobiusLapS n).charpoly.coeff 1 / (mobiusLapS n).det := by
  have heig := eigenvalues_congr (mobiusLapS_eq_periodicLapS_one hn)
    (isHermitian_mobiusLapS n) (isHermitian_periodicLapS n 1)
  rw [heig, mobiusLapS_eq_periodicLapS_one hn]
  exact sum_inv_eigenvalues_periodicLapS_eq_div_det hn (Or.inl rfl)

/-- Vieta reciprocal-eigenvalue sum identity directly on the cylinder block `cylinderLapS n`
(`1 ≤ n`). -/
theorem sum_inv_eigenvalues_cylinderLapS_eq_div_det {n : ℕ} (hn : 1 ≤ n) :
    (∑ j : Fin (4 * n), ((isHermitian_cylinderLapS n).eigenvalues j)⁻¹) =
      (-1 : ℝ) ^ (4 * n - 1) * (cylinderLapS n).charpoly.coeff 1 / (cylinderLapS n).det := by
  have heig := eigenvalues_congr (cylinderLapS_eq_periodicLapS_neg_one hn)
    (isHermitian_cylinderLapS n) (isHermitian_periodicLapS n (-1))
  rw [heig, cylinderLapS_eq_periodicLapS_neg_one hn]
  exact sum_inv_eigenvalues_periodicLapS_eq_div_det hn (Or.inr rfl)

/-- Explicit closed form of the reciprocal-eigenvalue sum of `mobiusLapS n` for `1 ≤ n`. -/
theorem sum_inv_eigenvalues_mobiusLapS {n : ℕ} (hn : 1 ≤ n) :
    (∑ j : Fin (4 * n), ((isHermitian_mobiusLapS n).eigenvalues j)⁻¹) =
      9 * (n : ℝ) * Real.sqrt 14 / 14 *
        ((muVal ^ n - nuVal ^ n) / (muVal ^ n + nuVal ^ n + 2)) := by
  have heig := eigenvalues_congr (mobiusLapS_eq_periodicLapS_one hn)
    (isHermitian_mobiusLapS n) (isHermitian_periodicLapS n 1)
  rw [heig, sum_inv_eigenvalues_periodicLapS_one hn]

/-- Explicit closed form of the reciprocal-eigenvalue sum of `cylinderLapS n` for `1 ≤ n`. -/
theorem sum_inv_eigenvalues_cylinderLapS {n : ℕ} (hn : 1 ≤ n) :
    (∑ j : Fin (4 * n), ((isHermitian_cylinderLapS n).eigenvalues j)⁻¹) =
      9 * (n : ℝ) * Real.sqrt 14 / 14 *
        ((muVal ^ n - nuVal ^ n) / (muVal ^ n + nuVal ^ n - 2)) := by
  have heig := eigenvalues_congr (cylinderLapS_eq_periodicLapS_neg_one hn)
    (isHermitian_cylinderLapS n) (isHermitian_periodicLapS n (-1))
  rw [heig, sum_inv_eigenvalues_periodicLapS_neg_one hn]

/-- Closed-form trace of the Hermitian pseudoinverse of `mobiusLapS n` for `1 ≤ n`. -/
theorem trace_hermitianPseudoInverse_mobiusLapS {n : ℕ} (hn : 1 ≤ n) :
    (mobiusLapS n).hermitianPseudoInverse.trace =
      9 * (n : ℝ) * Real.sqrt 14 / 14 *
        ((muVal ^ n - nuVal ^ n) / (muVal ^ n + nuVal ^ n + 2)) := by
  rw [trace_hermitianPseudoInverse_fin_eq_sum_inv_eigenvalues (isHermitian_mobiusLapS n),
    sum_inv_eigenvalues_mobiusLapS hn]

/-- Closed-form trace of the Hermitian pseudoinverse of `cylinderLapS n` for `1 ≤ n`. -/
theorem trace_hermitianPseudoInverse_cylinderLapS {n : ℕ} (hn : 1 ≤ n) :
    (cylinderLapS n).hermitianPseudoInverse.trace =
      9 * (n : ℝ) * Real.sqrt 14 / 14 *
        ((muVal ^ n - nuVal ^ n) / (muVal ^ n + nuVal ^ n - 2)) := by
  rw [trace_hermitianPseudoInverse_fin_eq_sum_inv_eigenvalues (isHermitian_cylinderLapS n),
    sum_inv_eigenvalues_cylinderLapS hn]

private lemma sum_inv_pos_lapEigenvaluesAsc_cycleGraph_four_mul {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin (4 * n))) ↦ 0 < k.val),
        (lapEigenvaluesAsc (SimpleGraph.cycleGraph (4 * n)) k)⁻¹) =
      ((SimpleGraph.cycleGraph (4 * n)).lapMatrix ℝ).hermitianPseudoInverse.trace := by
  have hm : 4 * n - 3 + 3 = 4 * n := by omega
  have hconn : (SimpleGraph.cycleGraph (4 * n)).Connected := by
    rw [← hm]
    exact SimpleGraph.connected_cycleGraph_add_one
  have h1 := kirchhoffIndex_eq_card_mul_sum_inv_lapEigenvaluesAsc hconn
  have h2 := SimpleGraph.kirchhoffIndex_eq_card_mul_trace_hermitianPseudoInverse hconn
  have hne : (Fintype.card (Fin (4 * n)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    positivity
  exact mul_left_cancel₀ hne (h1.symm.trans h2)

/-- Spectral decomposition of the Kirchhoff index of `mobiusOctQuadGraph n` (`1 ≤ n`) into `8 * n`
times the sum of reciprocals of the nonzero cycle-graph Laplacian eigenvalues and the reciprocals
of the eigenvalues of `mobiusLapS n`. -/
theorem kirchhoffIndex_mobiusOctQuadGraph_eq_sum_inv_add_sum_inv {n : ℕ} (hn : 1 ≤ n) :
    (mobiusOctQuadGraph n).kirchhoffIndex =
      8 * (n : ℝ) *
        ((∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin (4 * n))) ↦ 0 < k.val),
            (lapEigenvaluesAsc (SimpleGraph.cycleGraph (4 * n)) k)⁻¹) +
          ∑ j : Fin (4 * n), ((isHermitian_mobiusLapS n).eigenvalues j)⁻¹) := by
  rw [kirchhoffIndex_of_lapMatrix_eq_fromBlocks_symm_pair (connected_mobiusOctQuadGraph hn)
      (lapMatrix_mobiusOctQuadGraph n),
    ← mobiusLapA_def, ← mobiusLapS_def, mobiusLapA_eq_lapMatrix_cycleGraph hn,
    sum_inv_pos_lapEigenvaluesAsc_cycleGraph_four_mul hn,
    trace_hermitianPseudoInverse_fin_eq_sum_inv_eigenvalues (isHermitian_mobiusLapS n)]
  have hcard : (Fintype.card (OctQuadVertex n) : ℝ) = 8 * (n : ℝ) := by
    rw [card_octQuadVertex n]
    push_cast
    ring
  rw [hcard]

/-- Decomposition of the Kirchhoff index of `mobiusOctQuadGraph n` (`1 ≤ n`) combining the explicit
cycle-graph reciprocal-eigenvalue sum `(16 * n ^ 2 - 1) / 12` with the reciprocal-eigenvalue sum of
`mobiusLapS n`. -/
theorem kirchhoffIndex_mobiusOctQuadGraph_eq_add_sum_inv {n : ℕ} (hn : 1 ≤ n) :
    (mobiusOctQuadGraph n).kirchhoffIndex =
      8 * (n : ℝ) *
        ((16 * (n : ℝ) ^ 2 - 1) / 12 +
          ∑ j : Fin (4 * n), ((isHermitian_mobiusLapS n).eigenvalues j)⁻¹) := by
  rw [kirchhoffIndex_mobiusOctQuadGraph_eq_sum_inv_add_sum_inv hn,
    sum_inv_pos_lapEigenvaluesAsc_cycleGraph_four_mul hn,
    trace_hermitianPseudoInverse_lapMatrix_cycleGraph (by omega : 3 ≤ 4 * n)]
  congr 2
  push_cast
  ring

/-- Decomposition of the Kirchhoff index of `cylinderOctQuadGraph n` (`1 ≤ n`) combining the
explicit cycle-graph reciprocal-eigenvalue sum `(16 * n ^ 2 - 1) / 12` with the
reciprocal-eigenvalue sum of `cylinderLapS n`. -/
theorem kirchhoffIndex_cylinderOctQuadGraph_eq_add_sum_inv {n : ℕ} (hn : 1 ≤ n) :
    (cylinderOctQuadGraph n).kirchhoffIndex =
      8 * (n : ℝ) *
        ((16 * (n : ℝ) ^ 2 - 1) / 12 +
          ∑ j : Fin (4 * n), ((isHermitian_cylinderLapS n).eigenvalues j)⁻¹) := by
  rw [kirchhoffIndex_of_lapMatrix_eq_fromBlocks_symm_pair (connected_cylinderOctQuadGraph hn)
      (lapMatrix_cylinderOctQuadGraph n),
    ← cylinderLapA_def, ← cylinderLapS_def, cylinderLapA_eq_lapMatrix_cycleGraph hn,
    trace_hermitianPseudoInverse_lapMatrix_cycleGraph (by omega : 3 ≤ 4 * n),
    trace_hermitianPseudoInverse_fin_eq_sum_inv_eigenvalues (isHermitian_cylinderLapS n)]
  have hcard : (Fintype.card (OctQuadVertex n) : ℝ) = 8 * (n : ℝ) := by
    rw [card_octQuadVertex n]
    push_cast
    ring
  rw [hcard]
  congr 2
  push_cast
  ring

/-! ### 2. Closed-Form Kirchhoff Indices of $Q_n(8,4)$ and $Q'_n(8,4)$ -/

/-- Closed-form Kirchhoff index of the Möbius octagonal-quadrilateral network
`mobiusOctQuadGraph n` ($Q_n(8,4)$) for `1 ≤ n`. -/
theorem kirchhoffIndex_mobiusOctQuadGraph {n : ℕ} (hn : 1 ≤ n) :
    (mobiusOctQuadGraph n).kirchhoffIndex =
      (32 * (n : ℝ) ^ 3 - 2 * (n : ℝ)) / 3 +
        36 * (n : ℝ) ^ 2 * Real.sqrt 14 / 7 *
          ((muVal ^ n - nuVal ^ n) / (muVal ^ n + nuVal ^ n + 2)) := by
  rw [kirchhoffIndex_mobiusOctQuadGraph_eq_add_sum_inv hn, sum_inv_eigenvalues_mobiusLapS hn]
  ring

/-- Closed-form Kirchhoff index of the cylinder octagonal-quadrilateral network
`cylinderOctQuadGraph n` ($Q'_n(8,4)$) for `1 ≤ n`. -/
theorem kirchhoffIndex_cylinderOctQuadGraph {n : ℕ} (hn : 1 ≤ n) :
    (cylinderOctQuadGraph n).kirchhoffIndex =
      (32 * (n : ℝ) ^ 3 - 2 * (n : ℝ)) / 3 +
        36 * (n : ℝ) ^ 2 * Real.sqrt 14 / 7 *
          ((muVal ^ n - nuVal ^ n) / (muVal ^ n + nuVal ^ n - 2)) := by
  rw [kirchhoffIndex_cylinderOctQuadGraph_eq_add_sum_inv hn, sum_inv_eigenvalues_cylinderLapS hn]
  ring

/-! ### 3. Spanning-Tree Complexity of $Q_n(8,4)$ and $Q'_n(8,4)$ -/

/-- Product of all `4 * n` eigenvalues of `mobiusLapS n` for `1 ≤ n`:
`∏ j, β_j = μ^n + ν^n + 2`. -/
theorem prod_eigenvalues_mobiusLapS {n : ℕ} (hn : 1 ≤ n) :
    (∏ j : Fin (4 * n), (isHermitian_mobiusLapS n).eigenvalues j) =
      muVal ^ n + nuVal ^ n + 2 := by
  have h := (isHermitian_mobiusLapS n).det_eq_prod_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  rw [← h, det_mobiusLapS hn]

/-- Product of all `4 * n` eigenvalues of `cylinderLapS n` for `1 ≤ n`:
`∏ j, λ_j = μ^n + ν^n - 2`. -/
theorem prod_eigenvalues_cylinderLapS {n : ℕ} (hn : 1 ≤ n) :
    (∏ j : Fin (4 * n), (isHermitian_cylinderLapS n).eigenvalues j) =
      muVal ^ n + nuVal ^ n - 2 := by
  have h := (isHermitian_cylinderLapS n).det_eq_prod_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  rw [← h, det_cylinderLapS hn]

private lemma charpoly_lapMatrix_eq_X_mul_prod {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).charpoly =
      X * ∏ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 0 < k.val),
        (X - C (lapEigenvaluesAsc G k)) := by
  set N := Fintype.card V
  have hN_pos : 0 < N := Fintype.card_pos
  let hH := G.isHermitian_lapMatrix (R := ℝ)
  let e := Fintype.equivOfCardEq (Fintype.card_fin N)
  have hcharL : (G.lapMatrix ℝ).charpoly = ∏ k : Fin N, (X - C (lapEigenvaluesAsc G k)) := by
    rw [hH.charpoly_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have h1 : (∏ v : V, (X - C (hH.eigenvalues v))) =
        ∏ j : Fin N, (X - C (PaperLib.SimpleGraph.lapMatrixEigenvalues G j)) := by
      refine (Fintype.prod_equiv e _ _ fun j ↦ ?_).symm
      simp [PaperLib.SimpleGraph.lapMatrixEigenvalues_def, Matrix.IsHermitian.eigenvalues, e, N]
    rw [h1]
    refine (Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ ?_).symm
    simp [lapEigenvaluesAsc_def]
  let k0 : Fin N := ⟨0, hN_pos⟩
  have hfilt : Finset.univ.filter (fun k : Fin N ↦ 0 < k.val) = Finset.univ.erase k0 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun hk h ↦ by subst h; simp [k0] at hk,
      fun hk ↦ Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)⟩
  rw [hcharL, hfilt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k0),
    lapEigenvaluesAsc_zero_eq_zero G, map_zero, sub_zero]

private lemma charpoly_lapMatrix_coeff_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).charpoly.coeff 0 = 0 := by
  rw [charpoly_lapMatrix_eq_X_mul_prod G, Polynomial.coeff_X_mul_zero]

private lemma neg_one_pow_mul_charpoly_lapMatrix_coeff_one {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (-1 : ℝ) ^ (Fintype.card V - 1) * (G.lapMatrix ℝ).charpoly.coeff 1 =
      (Fintype.card V : ℝ) * (G.spanningTreeCount : ℝ) := by
  set N := Fintype.card V
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let k0 : Fin N := ⟨0, hN_pos⟩
  let S : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ 0 < k.val)
  have hS_eq : S = Finset.univ.erase k0 := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun hk h ↦ by subst h; simp [k0] at hk,
      fun hk ↦ Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)⟩
  have hS_card : S.card = N - 1 := by
    rw [hS_eq, Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin]
  have hcoeff : (G.lapMatrix ℝ).charpoly.coeff 1 =
      (-1 : ℝ) ^ (N - 1) * ∏ k ∈ S, lapEigenvaluesAsc G k := by
    rw [charpoly_lapMatrix_eq_X_mul_prod G, show (1 : ℕ) = 0 + 1 from rfl,
      Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    have hneg : (∏ k ∈ S, -lapEigenvaluesAsc G k) =
        (-1 : ℝ) ^ S.card * ∏ k ∈ S, lapEigenvaluesAsc G k := by
      conv_lhs =>
        arg 2; ext k
        rw [show -lapEigenvaluesAsc G k = (-1 : ℝ) * lapEigenvaluesAsc G k by ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hneg, hS_card]
  have hcomp := complexity_eq_inv_card_mul_prod_lapEigenvaluesAsc G
  rw [hcoeff, ← mul_assoc, ← mul_pow]
  simp only [neg_mul, one_mul, neg_neg, one_pow, hcomp, S, N]
  field_simp [hN_ne]

private lemma complexity_of_charpoly_lapMatrix_eq_cycleGraph_mul {n : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (OctQuadVertex n)} [DecidableRel G.Adj]
    {B : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ}
    (hchar : (G.lapMatrix ℝ).charpoly =
      ((SimpleGraph.cycleGraph (4 * n)).lapMatrix ℝ).charpoly * B.charpoly) :
    (G.spanningTreeCount : ℝ) = 2 * (n : ℝ) * B.det := by
  have : Nonempty (Fin (4 * n)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (OctQuadVertex n) := ⟨.inl ⟨0, by omega⟩⟩
  set P := ((SimpleGraph.cycleGraph (4 * n)).lapMatrix ℝ).charpoly
  set Q := B.charpoly
  have hP0 : P.coeff 0 = 0 := charpoly_lapMatrix_coeff_zero (SimpleGraph.cycleGraph (4 * n))
  have hmul1 : (G.lapMatrix ℝ).charpoly.coeff 1 = P.coeff 1 * Q.coeff 0 := by
    rw [hchar, Polynomial.mul_coeff_one, hP0, zero_mul, zero_add]
  have hQ0 : Q.coeff 0 = B.det := by
    have heven : (-1 : ℝ) ^ Fintype.card (Fin (4 * n)) = 1 := by
      rw [Fintype.card_fin, show 4 * n = 2 * (2 * n) by omega, pow_mul]
      norm_num
    have hdet := Matrix.det_eq_sign_charpoly_coeff B
    rw [heven, one_mul] at hdet
    exact hdet.symm
  have hodd8 : (-1 : ℝ) ^ (Fintype.card (OctQuadVertex n) - 1) = -1 := by
    rw [card_octQuadVertex n, show 8 * n - 1 = 2 * (4 * n - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hodd4 : (-1 : ℝ) ^ (Fintype.card (Fin (4 * n)) - 1) = -1 := by
    rw [Fintype.card_fin, show 4 * n - 1 = 2 * (2 * n - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hG_coeff := neg_one_pow_mul_charpoly_lapMatrix_coeff_one G
  have hC_coeff := neg_one_pow_mul_charpoly_lapMatrix_coeff_one (SimpleGraph.cycleGraph (4 * n))
  rw [hodd8, card_octQuadVertex n, hmul1, hQ0] at hG_coeff
  rw [hodd4, Fintype.card_fin, complexity_cycleGraph (by omega : 3 ≤ 4 * n)] at hC_coeff
  have h8n_ne : (8 * (n : ℝ)) ≠ 0 := by positivity
  apply mul_left_cancel₀ h8n_ne
  have hcast8 : ((8 * n : ℕ) : ℝ) = 8 * (n : ℝ) := by push_cast; ring
  have hcast4 : ((4 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
  rw [hcast8] at hG_coeff
  rw [hcast4] at hC_coeff
  linear_combination -hG_coeff + B.det * hC_coeff

/-- Closed-form spanning-tree complexity of the Möbius octagonal-quadrilateral network
`mobiusOctQuadGraph n` ($Q_n(8,4)$) for `1 ≤ n`:
`(mobiusOctQuadGraph n).spanningTreeCount = 2 * n * (μ^n + ν^n + 2)`. -/
theorem complexity_mobiusOctQuadGraph {n : ℕ} (hn : 1 ≤ n) :
    ((mobiusOctQuadGraph n).spanningTreeCount : ℝ) =
      2 * (n : ℝ) * (muVal ^ n + nuVal ^ n + 2) := by
  rw [complexity_of_charpoly_lapMatrix_eq_cycleGraph_mul hn
      (charpoly_lapMatrix_mobiusOctQuadGraph hn),
    det_mobiusLapS hn]

/-- Closed-form spanning-tree complexity of the cylinder octagonal-quadrilateral network
`cylinderOctQuadGraph n` ($Q'_n(8,4)$) for `1 ≤ n`:
`(cylinderOctQuadGraph n).spanningTreeCount = 2 * n * (μ^n + ν^n - 2)`. -/
theorem complexity_cylinderOctQuadGraph {n : ℕ} (hn : 1 ≤ n) :
    ((cylinderOctQuadGraph n).spanningTreeCount : ℝ) =
      2 * (n : ℝ) * (muVal ^ n + nuVal ^ n - 2) := by
  rw [complexity_of_charpoly_lapMatrix_eq_cycleGraph_mul hn
      (charpoly_lapMatrix_cylinderOctQuadGraph hn),
    det_cylinderLapS hn]

/-! ### 4. Asymptotic Ratio of Wiener Index to Kirchhoff Index -/

private lemma tendsto_inv_natCast_real :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_bounded_mul_inv_natCast {r : ℕ → ℝ} {M : ℝ}
    (h0 : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ r n)
    (hle : ∀ᶠ n : ℕ in Filter.atTop, r n ≤ M) :
    Filter.Tendsto
      (fun n : ℕ ↦ (36 * Real.sqrt 14 / 7) * r n * ((n : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
  set c : ℝ := 36 * Real.sqrt 14 / 7
  have hc : 0 ≤ c := by positivity
  have hupper : Filter.Tendsto (fun n : ℕ ↦ (c * M) * ((n : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_inv_natCast_real.const_mul (c * M)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [h0] with n hn0
    have hn_inv : 0 ≤ ((n : ℝ))⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg hc hn0) hn_inv
  · filter_upwards [hle] with n hnle
    have hn_inv : 0 ≤ ((n : ℝ))⁻¹ := by positivity
    calc c * r n * ((n : ℝ))⁻¹ ≤ c * M * ((n : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnle hc) hn_inv

/-- As `n → ∞`, the ratio of the Wiener index to the Kirchhoff index of the Möbius
octagonal-quadrilateral network `mobiusOctQuadGraph n` converges to `3`. -/
theorem tendsto_wienerIndex_div_kirchhoffIndex_mobiusOctQuadGraph :
    Filter.Tendsto
      (fun n : ℕ ↦ ((mobiusOctQuadGraph n).wienerIndex : ℝ) /
        (mobiusOctQuadGraph n).kirchhoffIndex)
      Filter.atTop (nhds 3) := by
  let rPlus : ℕ → ℝ := fun n ↦ (muVal ^ n - nuVal ^ n) / (muVal ^ n + nuVal ^ n + 2)
  let num : ℕ → ℝ := fun n ↦ 32 + 16 * ((n : ℝ))⁻¹ + 4 * (((n : ℝ))⁻¹) ^ 2
  let den : ℕ → ℝ := fun n ↦
    32 / 3 - (2 / 3 : ℝ) * (((n : ℝ))⁻¹) ^ 2 +
      (36 * Real.sqrt 14 / 7) * rPlus n * ((n : ℝ))⁻¹
  have hinv := tendsto_inv_natCast_real
  have hsq : Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ))⁻¹) ^ 2) Filter.atTop (nhds 0) := by
    simpa using hinv.pow 2
  have herr : Filter.Tendsto
      (fun n : ℕ ↦ (36 * Real.sqrt 14 / 7) * rPlus n * ((n : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    refine tendsto_bounded_mul_inv_natCast (M := 1) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact div_nonneg (muVal_pow_sub_nuVal_pow_pos hn).le
        (muVal_pow_add_nuVal_pow_add_two_pos n).le
    · filter_upwards [Filter.eventually_ge_atTop 1] with n _
      rw [div_le_one (muVal_pow_add_nuVal_pow_add_two_pos n)]
      linarith [pow_pos nuVal_pos n]
  have hnum : Filter.Tendsto num Filter.atTop (nhds 32) := by
    have h := (tendsto_const_nhds (x := (32 : ℝ))).add (hinv.const_mul 16) |>.add
      (hsq.const_mul 4)
    simpa [num] using h
  have hden : Filter.Tendsto den Filter.atTop (nhds (32 / 3)) := by
    have h := (tendsto_const_nhds (x := (32 / 3 : ℝ))).sub (hsq.const_mul (2 / 3)) |>.add herr
    simpa [den] using h
  have hquot : Filter.Tendsto (fun n : ℕ ↦ num n / den n) Filter.atTop (nhds 3) := by
    have h := hnum.div hden (by norm_num)
    norm_num at h
    exact h
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn3_ne : (n : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hn_ne
  rw [wienerIndex_mobiusOctQuadGraph hn, kirchhoffIndex_mobiusOctQuadGraph hn1]
  have hnum_eq : ((32 * n ^ 3 + 16 * n ^ 2 + 4 * n : ℕ) : ℝ) = num n * (n : ℝ) ^ 3 := by
    dsimp only [num]
    push_cast
    field_simp [hn_ne]
  have hden_eq : (32 * (n : ℝ) ^ 3 - 2 * (n : ℝ)) / 3 +
      36 * (n : ℝ) ^ 2 * Real.sqrt 14 / 7 * rPlus n = den n * (n : ℝ) ^ 3 := by
    dsimp only [den]
    field_simp [hn_ne]
  change num n / den n = ((32 * n ^ 3 + 16 * n ^ 2 + 4 * n : ℕ) : ℝ) /
    ((32 * (n : ℝ) ^ 3 - 2 * (n : ℝ)) / 3 +
      36 * (n : ℝ) ^ 2 * Real.sqrt 14 / 7 * rPlus n)
  rw [hnum_eq, hden_eq, mul_div_mul_right _ _ hn3_ne]

/-- As `n → ∞`, the ratio of the Wiener index to the Kirchhoff index of the cylinder
octagonal-quadrilateral network `cylinderOctQuadGraph n` converges to `3`. -/
theorem tendsto_wienerIndex_div_kirchhoffIndex_cylinderOctQuadGraph :
    Filter.Tendsto
      (fun n : ℕ ↦ ((cylinderOctQuadGraph n).wienerIndex : ℝ) /
        (cylinderOctQuadGraph n).kirchhoffIndex)
      Filter.atTop (nhds 3) := by
  let rMinus : ℕ → ℝ := fun n ↦ (muVal ^ n - nuVal ^ n) / (muVal ^ n + nuVal ^ n - 2)
  let num : ℕ → ℝ := fun n ↦ 32 + 16 * ((n : ℝ))⁻¹ + 8 * (((n : ℝ))⁻¹) ^ 2
  let den : ℕ → ℝ := fun n ↦
    32 / 3 - (2 / 3 : ℝ) * (((n : ℝ))⁻¹) ^ 2 +
      (36 * Real.sqrt 14 / 7) * rMinus n * ((n : ℝ))⁻¹
  have hinv := tendsto_inv_natCast_real
  have hsq : Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ))⁻¹) ^ 2) Filter.atTop (nhds 0) := by
    simpa using hinv.pow 2
  have herr : Filter.Tendsto
      (fun n : ℕ ↦ (36 * Real.sqrt 14 / 7) * rMinus n * ((n : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    refine tendsto_bounded_mul_inv_natCast (M := 2) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact div_nonneg (muVal_pow_sub_nuVal_pow_pos hn).le
        (muVal_pow_add_nuVal_pow_sub_two_pos hn).le
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [div_le_iff₀ (muVal_pow_add_nuVal_pow_sub_two_pos hn)]
      have hmu_ge : muVal ≤ muVal ^ n := le_self_pow₀ one_lt_muVal.le (by omega)
      linarith [twenty_nine_lt_muVal, hmu_ge, pow_pos nuVal_pos n]
  have hnum : Filter.Tendsto num Filter.atTop (nhds 32) := by
    have h := (tendsto_const_nhds (x := (32 : ℝ))).add (hinv.const_mul 16) |>.add
      (hsq.const_mul 8)
    simpa [num] using h
  have hden : Filter.Tendsto den Filter.atTop (nhds (32 / 3)) := by
    have h := (tendsto_const_nhds (x := (32 / 3 : ℝ))).sub (hsq.const_mul (2 / 3)) |>.add herr
    simpa [den] using h
  have hquot : Filter.Tendsto (fun n : ℕ ↦ num n / den n) Filter.atTop (nhds 3) := by
    have h := hnum.div hden (by norm_num)
    norm_num at h
    exact h
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn3_ne : (n : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hn_ne
  rw [wienerIndex_cylinderOctQuadGraph hn, kirchhoffIndex_cylinderOctQuadGraph hn]
  have hnum_eq : ((32 * n ^ 3 + 16 * n ^ 2 + 8 * n : ℕ) : ℝ) = num n * (n : ℝ) ^ 3 := by
    dsimp only [num]
    push_cast
    field_simp [hn_ne]
  have hden_eq : (32 * (n : ℝ) ^ 3 - 2 * (n : ℝ)) / 3 +
      36 * (n : ℝ) ^ 2 * Real.sqrt 14 / 7 * rMinus n = den n * (n : ℝ) ^ 3 := by
    dsimp only [den]
    field_simp [hn_ne]
  change num n / den n = ((32 * n ^ 3 + 16 * n ^ 2 + 8 * n : ℕ) : ℝ) /
    ((32 * (n : ℝ) ^ 3 - 2 * (n : ℝ)) / 3 +
      36 * (n : ℝ) ^ 2 * Real.sqrt 14 / 7 * rMinus n)
  rw [hnum_eq, hden_eq, mul_div_mul_right _ _ hn3_ne]

/-! ### 5. Concrete Benchmark Evaluations ($n = 1, 2, 3$) and Intended-Domain Witness -/

private lemma muVal_sq_add_nuVal_sq : muVal ^ 2 + nuVal ^ 2 = 898 := by
  linear_combination (muVal + nuVal + 30) * muVal_add_nuVal - 2 * muVal_mul_nuVal

private lemma muVal_sq_sub_nuVal_sq : muVal ^ 2 - nuVal ^ 2 = 240 * Real.sqrt 14 := by
  linear_combination (muVal - nuVal) * muVal_add_nuVal + 30 * muVal_sub_nuVal

private lemma muVal_cube_add_nuVal_cube : muVal ^ 3 + nuVal ^ 3 = 26910 := by
  linear_combination (muVal + nuVal) * muVal_sq_add_nuVal_sq + 898 * muVal_add_nuVal -
    (muVal + nuVal) * muVal_mul_nuVal - muVal_add_nuVal

private lemma muVal_cube_sub_nuVal_cube : muVal ^ 3 - nuVal ^ 3 = 7192 * Real.sqrt 14 := by
  linear_combination (muVal - nuVal) * muVal_sq_add_nuVal_sq + 898 * muVal_sub_nuVal +
    (muVal - nuVal) * muVal_mul_nuVal + muVal_sub_nuVal

/-- Exact Kirchhoff index of `mobiusOctQuadGraph 1` ($Q_1(8,4)$): `28`. -/
theorem kirchhoffIndex_mobiusOctQuadGraph_one :
    (mobiusOctQuadGraph 1).kirchhoffIndex = 28 := by
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  rw [kirchhoffIndex_mobiusOctQuadGraph (le_refl 1), pow_one, pow_one, muVal_sub_nuVal,
    muVal_add_nuVal]
  norm_num
  linear_combination 9 / 7 * h14

/-- Exact Kirchhoff index of `cylinderOctQuadGraph 1` ($Q'_1(8,4)$): `214 / 7`. -/
theorem kirchhoffIndex_cylinderOctQuadGraph_one :
    (cylinderOctQuadGraph 1).kirchhoffIndex = 214 / 7 := by
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  rw [kirchhoffIndex_cylinderOctQuadGraph (le_refl 1), pow_one, pow_one, muVal_sub_nuVal,
    muVal_add_nuVal]
  norm_num
  linear_combination 72 / 49 * h14

/-- Exact Kirchhoff index of `mobiusOctQuadGraph 2` ($Q_2(8,4)$): `804 / 5`. -/
theorem kirchhoffIndex_mobiusOctQuadGraph_two :
    (mobiusOctQuadGraph 2).kirchhoffIndex = 804 / 5 := by
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  rw [kirchhoffIndex_mobiusOctQuadGraph (by decide : 1 ≤ 2), muVal_sq_sub_nuVal_sq]
  have hden : muVal ^ 2 + nuVal ^ 2 + 2 = 900 := by linear_combination muVal_sq_add_nuVal_sq
  rw [hden]
  norm_num
  linear_combination 192 / 35 * h14

/-- Exact Kirchhoff index of `cylinderOctQuadGraph 2` ($Q'_2(8,4)$): `1128 / 7`. -/
theorem kirchhoffIndex_cylinderOctQuadGraph_two :
    (cylinderOctQuadGraph 2).kirchhoffIndex = 1128 / 7 := by
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  rw [kirchhoffIndex_cylinderOctQuadGraph (by decide : 1 ≤ 2), muVal_sq_sub_nuVal_sq]
  have hden : muVal ^ 2 + nuVal ^ 2 - 2 = 896 := by linear_combination muVal_sq_add_nuVal_sq
  rw [hden]
  norm_num
  linear_combination 270 / 49 * h14

/-- Exact Kirchhoff index of `mobiusOctQuadGraph 3` ($Q_3(8,4)$): `13316 / 29`. -/
theorem kirchhoffIndex_mobiusOctQuadGraph_three :
    (mobiusOctQuadGraph 3).kirchhoffIndex = 13316 / 29 := by
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  rw [kirchhoffIndex_mobiusOctQuadGraph (by decide : 1 ≤ 3), muVal_cube_sub_nuVal_cube]
  have hden : muVal ^ 3 + nuVal ^ 3 + 2 = 26912 := by linear_combination muVal_cube_add_nuVal_cube
  rw [hden]
  norm_num
  linear_combination 2511 / 203 * h14

/-- Exact Kirchhoff index of `cylinderOctQuadGraph 3` ($Q'_3(8,4)$): `99646 / 217`. -/
theorem kirchhoffIndex_cylinderOctQuadGraph_three :
    (cylinderOctQuadGraph 3).kirchhoffIndex = 99646 / 217 := by
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  rw [kirchhoffIndex_cylinderOctQuadGraph (by decide : 1 ≤ 3), muVal_cube_sub_nuVal_cube]
  have hden : muVal ^ 3 + nuVal ^ 3 - 2 = 26908 := by linear_combination muVal_cube_add_nuVal_cube
  rw [hden]
  norm_num
  linear_combination 18792 / 1519 * h14

/-- Exact spanning-tree complexities of the Möbius octagonal-quadrilateral networks $Q_1(8,4)$,
$Q_2(8,4)$, and $Q_3(8,4)$: `64`, `3600`, and `161472`. -/
theorem complexity_mobiusOctQuadGraph_one_two_three :
    (mobiusOctQuadGraph 1).spanningTreeCount = 64 ∧
      (mobiusOctQuadGraph 2).spanningTreeCount = 3600 ∧
      (mobiusOctQuadGraph 3).spanningTreeCount = 161472 := by
  have h1 : ((mobiusOctQuadGraph 1).spanningTreeCount : ℝ) = 64 := by
    rw [complexity_mobiusOctQuadGraph (le_refl 1), pow_one, pow_one, muVal_add_nuVal]
    norm_num
  have h2 : ((mobiusOctQuadGraph 2).spanningTreeCount : ℝ) = 3600 := by
    rw [complexity_mobiusOctQuadGraph (by decide : 1 ≤ 2)]
    linear_combination 4 * muVal_sq_add_nuVal_sq
  have h3 : ((mobiusOctQuadGraph 3).spanningTreeCount : ℝ) = 161472 := by
    rw [complexity_mobiusOctQuadGraph (by decide : 1 ≤ 3)]
    linear_combination 6 * muVal_cube_add_nuVal_cube
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- Exact spanning-tree complexities of the cylinder octagonal-quadrilateral networks $Q'_1(8,4)$,
$Q'_2(8,4)$, and $Q'_3(8,4)$: `56`, `3584`, and `161448`. -/
theorem complexity_cylinderOctQuadGraph_one_two_three :
    (cylinderOctQuadGraph 1).spanningTreeCount = 56 ∧
      (cylinderOctQuadGraph 2).spanningTreeCount = 3584 ∧
      (cylinderOctQuadGraph 3).spanningTreeCount = 161448 := by
  have h1 : ((cylinderOctQuadGraph 1).spanningTreeCount : ℝ) = 56 := by
    rw [complexity_cylinderOctQuadGraph (le_refl 1), pow_one, pow_one, muVal_add_nuVal]
    norm_num
  have h2 : ((cylinderOctQuadGraph 2).spanningTreeCount : ℝ) = 3584 := by
    rw [complexity_cylinderOctQuadGraph (by decide : 1 ≤ 2)]
    linear_combination 4 * muVal_sq_add_nuVal_sq
  have h3 : ((cylinderOctQuadGraph 3).spanningTreeCount : ℝ) = 161448 := by
    rw [complexity_cylinderOctQuadGraph (by decide : 1 ≤ 3)]
    linear_combination 6 * muVal_cube_add_nuVal_cube
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

private def lucasPellPair : ℕ → ℚ × ℚ
  | 0 => (2, 0)
  | n + 1 =>
    let p := lucasPellPair n
    (15 * p.1 + 56 * p.2, 4 * p.1 + 15 * p.2)

private lemma muVal_nuVal_pow_lucasPellPair :
    ∀ n : ℕ,
      muVal ^ n + nuVal ^ n = ((lucasPellPair n).1 : ℝ) ∧
        muVal ^ n - nuVal ^ n = ((lucasPellPair n).2 : ℝ) * Real.sqrt 14
  | 0 => by norm_num [lucasPellPair]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := muVal_nuVal_pow_lucasPellPair n
    have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
    rw [muVal_def, nuVal_def] at h1 h2
    simp only [lucasPellPair, pow_succ, muVal_def, nuVal_def, Rat.cast_add, Rat.cast_mul,
      Rat.cast_ofNat]
    constructor
    · linear_combination (15 : ℝ) * h1 + 4 * Real.sqrt 14 * h2 +
        4 * ((lucasPellPair n).2 : ℝ) * h14
    · linear_combination 4 * Real.sqrt 14 * h1 + (15 : ℝ) * h2

private lemma eval_complexity_mobius {n m : ℕ} (hn : 1 ≤ n)
    (hm : 2 * (n : ℚ) * ((lucasPellPair n).1 + 2) = (m : ℚ)) :
    (mobiusOctQuadGraph n).spanningTreeCount = m := by
  have hR : ((mobiusOctQuadGraph n).spanningTreeCount : ℝ) = (m : ℝ) := by
    rw [complexity_mobiusOctQuadGraph hn, (muVal_nuVal_pow_lucasPellPair n).1]
    exact_mod_cast hm
  exact_mod_cast hR

private lemma eval_complexity_cylinder {n m : ℕ} (hn : 1 ≤ n)
    (hm : 2 * (n : ℚ) * ((lucasPellPair n).1 - 2) = (m : ℚ)) :
    (cylinderOctQuadGraph n).spanningTreeCount = m := by
  have hR : ((cylinderOctQuadGraph n).spanningTreeCount : ℝ) = (m : ℝ) := by
    rw [complexity_cylinderOctQuadGraph hn, (muVal_nuVal_pow_lucasPellPair n).1]
    exact_mod_cast hm
  exact_mod_cast hR

private lemma eval_kirchhoff_mobius {n : ℕ} {q : ℚ} (hn : 1 ≤ n)
    (hq : (32 * (n : ℚ) ^ 3 - 2 * (n : ℚ)) / 3 +
      72 * (n : ℚ) ^ 2 * (lucasPellPair n).2 / ((lucasPellPair n).1 + 2) = q) :
    (mobiusOctQuadGraph n).kirchhoffIndex = (q : ℝ) := by
  have h14 : Real.sqrt 14 * Real.sqrt 14 = 14 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨hL, hD⟩ := muVal_nuVal_pow_lucasPellPair n
  rw [kirchhoffIndex_mobiusOctQuadGraph hn, hL, hD]
  have hmul : 36 * (n : ℝ) ^ 2 * Real.sqrt 14 / 7 *
      (((lucasPellPair n).2 : ℝ) * Real.sqrt 14 / (((lucasPellPair n).1 : ℝ) + 2)) =
      72 * (n : ℝ) ^ 2 * ((lucasPellPair n).2 : ℝ) / (((lucasPellPair n).1 : ℝ) + 2) := by
    calc 36 * (n : ℝ) ^ 2 * Real.sqrt 14 / 7 *
          (((lucasPellPair n).2 : ℝ) * Real.sqrt 14 / (((lucasPellPair n).1 : ℝ) + 2))
      _ = (36 / 7 * (Real.sqrt 14 * Real.sqrt 14)) * (n : ℝ) ^ 2 *
          ((lucasPellPair n).2 : ℝ) / (((lucasPellPair n).1 : ℝ) + 2) := by ring
      _ = 72 * (n : ℝ) ^ 2 * ((lucasPellPair n).2 : ℝ) / (((lucasPellPair n).1 : ℝ) + 2) := by
          rw [h14]; ring
  rw [hmul]
  exact_mod_cast hq

private lemma eval_kirchhoff_cylinder {n : ℕ} {q : ℚ} (hn : 1 ≤ n)
    (hq : (32 * (n : ℚ) ^ 3 - 2 * (n : ℚ)) / 3 +
      72 * (n : ℚ) ^ 2 * (lucasPellPair n).2 / ((lucasPellPair n).1 - 2) = q) :
    (cylinderOctQuadGraph n).kirchhoffIndex = (q : ℝ) := by
  have h14 : Real.sqrt 14 * Real.sqrt 14 = 14 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨hL, hD⟩ := muVal_nuVal_pow_lucasPellPair n
  rw [kirchhoffIndex_cylinderOctQuadGraph hn, hL, hD]
  have hmul : 36 * (n : ℝ) ^ 2 * Real.sqrt 14 / 7 *
      (((lucasPellPair n).2 : ℝ) * Real.sqrt 14 / (((lucasPellPair n).1 : ℝ) - 2)) =
      72 * (n : ℝ) ^ 2 * ((lucasPellPair n).2 : ℝ) / (((lucasPellPair n).1 : ℝ) - 2) := by
    calc 36 * (n : ℝ) ^ 2 * Real.sqrt 14 / 7 *
          (((lucasPellPair n).2 : ℝ) * Real.sqrt 14 / (((lucasPellPair n).1 : ℝ) - 2))
      _ = (36 / 7 * (Real.sqrt 14 * Real.sqrt 14)) * (n : ℝ) ^ 2 *
          ((lucasPellPair n).2 : ℝ) / (((lucasPellPair n).1 : ℝ) - 2) := by ring
      _ = 72 * (n : ℝ) ^ 2 * ((lucasPellPair n).2 : ℝ) / (((lucasPellPair n).1 : ℝ) - 2) := by
          rw [h14]; ring
  rw [hmul]
  exact_mod_cast hq

/-- Exact spanning-tree complexities of the Möbius octagonal-quadrilateral networks $Q_4(8,4)$
through $Q_8(8,4)$: `6451232`, `241651520`, `8689777200`, `303803889088`, and `10404546969664`. -/
theorem complexity_mobiusOctQuadGraph_four_to_eight :
    (mobiusOctQuadGraph 4).spanningTreeCount = 6451232 ∧
      (mobiusOctQuadGraph 5).spanningTreeCount = 241651520 ∧
      (mobiusOctQuadGraph 6).spanningTreeCount = 8689777200 ∧
      (mobiusOctQuadGraph 7).spanningTreeCount = 303803889088 ∧
      (mobiusOctQuadGraph 8).spanningTreeCount = 10404546969664 :=
  ⟨eval_complexity_mobius (by decide) (by norm_num [lucasPellPair]),
    eval_complexity_mobius (by decide) (by norm_num [lucasPellPair]),
    eval_complexity_mobius (by decide) (by norm_num [lucasPellPair]),
    eval_complexity_mobius (by decide) (by norm_num [lucasPellPair]),
    eval_complexity_mobius (by decide) (by norm_num [lucasPellPair])⟩

/-- Exact spanning-tree complexities of the cylinder octagonal-quadrilateral networks $Q'_4(8,4)$
through $Q'_8(8,4)$: `6451200`, `241651480`, `8689777152`, `303803889032`, and
`10404546969600`. -/
theorem complexity_cylinderOctQuadGraph_four_to_eight :
    (cylinderOctQuadGraph 4).spanningTreeCount = 6451200 ∧
      (cylinderOctQuadGraph 5).spanningTreeCount = 241651480 ∧
      (cylinderOctQuadGraph 6).spanningTreeCount = 8689777152 ∧
      (cylinderOctQuadGraph 7).spanningTreeCount = 303803889032 ∧
      (cylinderOctQuadGraph 8).spanningTreeCount = 10404546969600 :=
  ⟨eval_complexity_cylinder (by decide) (by norm_num [lucasPellPair]),
    eval_complexity_cylinder (by decide) (by norm_num [lucasPellPair]),
    eval_complexity_cylinder (by decide) (by norm_num [lucasPellPair]),
    eval_complexity_cylinder (by decide) (by norm_num [lucasPellPair]),
    eval_complexity_cylinder (by decide) (by norm_num [lucasPellPair])⟩

/-- Exact rational Kirchhoff indices of the Möbius octagonal-quadrilateral networks $Q_4(8,4)$
through $Q_{15}(8,4)$. -/
theorem kirchhoffIndex_mobiusOctQuadGraph_four_to_fifteen :
    (mobiusOctQuadGraph 4).kirchhoffIndex = 443560 / 449 ∧
      (mobiusOctQuadGraph 5).kirchhoffIndex = 1573820 / 869 ∧
      (mobiusOctQuadGraph 6).kirchhoffIndex = 4474148 / 1495 ∧
      (mobiusOctQuadGraph 7).kirchhoffIndex = 119707812 / 26041 ∧
      (mobiusOctQuadGraph 8).kirchhoffIndex = 2696422736 / 403201 ∧
      (mobiusOctQuadGraph 9).kirchhoffIndex = 7279728348 / 780361 ∧
      (mobiusOctQuadGraph 10).kirchhoffIndex = 2027340244 / 161101 ∧
      (mobiusOctQuadGraph 11).kirchhoffIndex = 386278829508 / 23384789 ∧
      (mobiusOctQuadGraph 12).kirchhoffIndex = 7674146635256 / 362074049 ∧
      (mobiusOctQuadGraph 13).kirchhoffIndex = 18694987938172 / 700763309 ∧
      (mobiusOctQuadGraph 14).kirchhoffIndex = 119465782143484 / 3616712965 ∧
      (mobiusOctQuadGraph 15).kirchhoffIndex = 846692698551140 / 20999514481 :=
  ⟨by simpa using eval_kirchhoff_mobius (by decide : 1 ≤ 4)
        (by norm_num [lucasPellPair] : _ = (443560 / 449 : ℚ)),
    by simpa using eval_kirchhoff_mobius (by decide : 1 ≤ 5)
        (by norm_num [lucasPellPair] : _ = (1573820 / 869 : ℚ)),
    by simpa using eval_kirchhoff_mobius (by decide : 1 ≤ 6)
        (by norm_num [lucasPellPair] : _ = (4474148 / 1495 : ℚ)),
    by simpa using eval_kirchhoff_mobius (by decide : 1 ≤ 7)
        (by norm_num [lucasPellPair] : _ = (119707812 / 26041 : ℚ)),
    by simpa using eval_kirchhoff_mobius (by decide : 1 ≤ 8)
        (by norm_num [lucasPellPair] : _ = (2696422736 / 403201 : ℚ)),
    by simpa using eval_kirchhoff_mobius (by decide : 1 ≤ 9)
        (by norm_num [lucasPellPair] : _ = (7279728348 / 780361 : ℚ)),
    by simpa using eval_kirchhoff_mobius (by decide : 1 ≤ 10)
        (by norm_num [lucasPellPair] : _ = (2027340244 / 161101 : ℚ)),
    by simpa using eval_kirchhoff_mobius (by decide : 1 ≤ 11)
        (by norm_num [lucasPellPair] : _ = (386278829508 / 23384789 : ℚ)),
    by simpa using eval_kirchhoff_mobius (by decide : 1 ≤ 12)
        (by norm_num [lucasPellPair] : _ = (7674146635256 / 362074049 : ℚ)),
    by simpa using eval_kirchhoff_mobius (by decide : 1 ≤ 13)
        (by norm_num [lucasPellPair] : _ = (18694987938172 / 700763309 : ℚ)),
    by simpa using eval_kirchhoff_mobius (by decide : 1 ≤ 14)
        (by norm_num [lucasPellPair] : _ = (119465782143484 / 3616712965 : ℚ)),
    by simpa using eval_kirchhoff_mobius (by decide : 1 ≤ 15)
        (by norm_num [lucasPellPair] : _ = (846692698551140 / 20999514481 : ℚ))⟩

/-- Exact rational Kirchhoff indices of the cylinder octagonal-quadrilateral networks $Q'_4(8,4)$
through $Q'_{15}(8,4)$. -/
theorem kirchhoffIndex_cylinderOctQuadGraph_four_to_fifteen :
    (cylinderOctQuadGraph 4).kirchhoffIndex = 34576 / 35 ∧
      (cylinderOctQuadGraph 5).kirchhoffIndex = 11777390 / 6503 ∧
      (cylinderOctQuadGraph 6).kirchhoffIndex = 18833320 / 6293 ∧
      (cylinderOctQuadGraph 7).kirchhoffIndex = 18281862 / 3977 ∧
      (cylinderOctQuadGraph 8).kirchhoffIndex = 105094688 / 15715 ∧
      (cylinderOctQuadGraph 9).kirchhoffIndex = 54476498694 / 5839687 ∧
      (cylinderOctQuadGraph 10).kirchhoffIndex = 71115118120 / 5651107 ∧
      (cylinderOctQuadGraph 11).kirchhoffIndex = 2890646071566 / 174995737 ∧
      (cylinderOctQuadGraph 12).kirchhoffIndex = 199402968368 / 9408035 ∧
      (cylinderOctQuadGraph 13).kirchhoffIndex = 139900479429022 / 5244032423 ∧
      (cylinderOctQuadGraph 14).kirchhoffIndex = 3420918568040 / 103565057 ∧
      (cylinderOctQuadGraph 15).kirchhoffIndex = 6336067979722870 / 157145976953 :=
  ⟨by simpa using eval_kirchhoff_cylinder (by decide : 1 ≤ 4)
        (by norm_num [lucasPellPair] : _ = (34576 / 35 : ℚ)),
    by simpa using eval_kirchhoff_cylinder (by decide : 1 ≤ 5)
        (by norm_num [lucasPellPair] : _ = (11777390 / 6503 : ℚ)),
    by simpa using eval_kirchhoff_cylinder (by decide : 1 ≤ 6)
        (by norm_num [lucasPellPair] : _ = (18833320 / 6293 : ℚ)),
    by simpa using eval_kirchhoff_cylinder (by decide : 1 ≤ 7)
        (by norm_num [lucasPellPair] : _ = (18281862 / 3977 : ℚ)),
    by simpa using eval_kirchhoff_cylinder (by decide : 1 ≤ 8)
        (by norm_num [lucasPellPair] : _ = (105094688 / 15715 : ℚ)),
    by simpa using eval_kirchhoff_cylinder (by decide : 1 ≤ 9)
        (by norm_num [lucasPellPair] : _ = (54476498694 / 5839687 : ℚ)),
    by simpa using eval_kirchhoff_cylinder (by decide : 1 ≤ 10)
        (by norm_num [lucasPellPair] : _ = (71115118120 / 5651107 : ℚ)),
    by simpa using eval_kirchhoff_cylinder (by decide : 1 ≤ 11)
        (by norm_num [lucasPellPair] : _ = (2890646071566 / 174995737 : ℚ)),
    by simpa using eval_kirchhoff_cylinder (by decide : 1 ≤ 12)
        (by norm_num [lucasPellPair] : _ = (199402968368 / 9408035 : ℚ)),
    by simpa using eval_kirchhoff_cylinder (by decide : 1 ≤ 13)
        (by norm_num [lucasPellPair] : _ = (139900479429022 / 5244032423 : ℚ)),
    by simpa using eval_kirchhoff_cylinder (by decide : 1 ≤ 14)
        (by norm_num [lucasPellPair] : _ = (3420918568040 / 103565057 : ℚ)),
    by simpa using eval_kirchhoff_cylinder (by decide : 1 ≤ 15)
        (by norm_num [lucasPellPair] : _ = (6336067979722870 / 157145976953 : ℚ))⟩

/-- Two-decimal-place rounding verification (`< 1 / 200`, i.e., `< 0.005`) for the Kirchhoff
indices of $Q_1(8,4)$ through $Q_{15}(8,4)$. -/
theorem kirchhoffIndex_mobiusOctQuadGraph_one_to_fifteen_approx :
    |(mobiusOctQuadGraph 1).kirchhoffIndex - 28.00| < 1 / 200 ∧
      |(mobiusOctQuadGraph 2).kirchhoffIndex - 160.8| < 1 / 200 ∧
      |(mobiusOctQuadGraph 3).kirchhoffIndex - 459.17| < 1 / 200 ∧
      |(mobiusOctQuadGraph 4).kirchhoffIndex - 987.88| < 1 / 200 ∧
      |(mobiusOctQuadGraph 5).kirchhoffIndex - 1811.07| < 1 / 200 ∧
      |(mobiusOctQuadGraph 6).kirchhoffIndex - 2992.74| < 1 / 200 ∧
      |(mobiusOctQuadGraph 7).kirchhoffIndex - 4596.90| < 1 / 200 ∧
      |(mobiusOctQuadGraph 8).kirchhoffIndex - 6687.54| < 1 / 200 ∧
      |(mobiusOctQuadGraph 9).kirchhoffIndex - 9328.67| < 1 / 200 ∧
      |(mobiusOctQuadGraph 10).kirchhoffIndex - 12584.28| < 1 / 200 ∧
      |(mobiusOctQuadGraph 11).kirchhoffIndex - 16518.38| < 1 / 200 ∧
      |(mobiusOctQuadGraph 12).kirchhoffIndex - 21194.96| < 1 / 200 ∧
      |(mobiusOctQuadGraph 13).kirchhoffIndex - 26678.03| < 1 / 200 ∧
      |(mobiusOctQuadGraph 14).kirchhoffIndex - 33031.59| < 1 / 200 ∧
      |(mobiusOctQuadGraph 15).kirchhoffIndex - 40319.63| < 1 / 200 := by
  obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    kirchhoffIndex_mobiusOctQuadGraph_four_to_fifteen
  rw [kirchhoffIndex_mobiusOctQuadGraph_one, kirchhoffIndex_mobiusOctQuadGraph_two,
    kirchhoffIndex_mobiusOctQuadGraph_three, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  norm_num

/-- Two-decimal-place rounding verification (`< 1 / 200`, i.e., `< 0.005`) for the Kirchhoff
indices of $Q'_1(8,4)$ through $Q'_{15}(8,4)$. -/
theorem kirchhoffIndex_cylinderOctQuadGraph_one_to_fifteen_approx :
    |(cylinderOctQuadGraph 1).kirchhoffIndex - 30.57| < 1 / 200 ∧
      |(cylinderOctQuadGraph 2).kirchhoffIndex - 161.14| < 1 / 200 ∧
      |(cylinderOctQuadGraph 3).kirchhoffIndex - 459.20| < 1 / 200 ∧
      |(cylinderOctQuadGraph 4).kirchhoffIndex - 987.89| < 1 / 200 ∧
      |(cylinderOctQuadGraph 5).kirchhoffIndex - 1811.07| < 1 / 200 ∧
      |(cylinderOctQuadGraph 6).kirchhoffIndex - 2992.74| < 1 / 200 ∧
      |(cylinderOctQuadGraph 7).kirchhoffIndex - 4596.90| < 1 / 200 ∧
      |(cylinderOctQuadGraph 8).kirchhoffIndex - 6687.54| < 1 / 200 ∧
      |(cylinderOctQuadGraph 9).kirchhoffIndex - 9328.67| < 1 / 200 ∧
      |(cylinderOctQuadGraph 10).kirchhoffIndex - 12584.28| < 1 / 200 ∧
      |(cylinderOctQuadGraph 11).kirchhoffIndex - 16518.38| < 1 / 200 ∧
      |(cylinderOctQuadGraph 12).kirchhoffIndex - 21194.96| < 1 / 200 ∧
      |(cylinderOctQuadGraph 13).kirchhoffIndex - 26678.03| < 1 / 200 ∧
      |(cylinderOctQuadGraph 14).kirchhoffIndex - 33031.59| < 1 / 200 ∧
      |(cylinderOctQuadGraph 15).kirchhoffIndex - 40319.63| < 1 / 200 := by
  obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    kirchhoffIndex_cylinderOctQuadGraph_four_to_fifteen
  rw [kirchhoffIndex_cylinderOctQuadGraph_one, kirchhoffIndex_cylinderOctQuadGraph_two,
    kirchhoffIndex_cylinderOctQuadGraph_three, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  norm_num

/-- Joint intended-domain witness on the 3-unit Möbius and cylinder octagonal-quadrilateral
networks $Q_3(8,4)$ (`mobiusOctQuadGraph 3`) and $Q'_3(8,4)$ (`cylinderOctQuadGraph 3`),
verifying connectedness, `24` vertices, `30` edges, exact Kirchhoff indices (`13316 / 29` and
`99646 / 217`), exact spanning-tree complexities (`161472` and `161448`), and exact Wiener
indices (`1020` and `1032`). -/
theorem intended_domain_octQuad_three_witness :
    (mobiusOctQuadGraph 3).Connected ∧
      (cylinderOctQuadGraph 3).Connected ∧
      Fintype.card (OctQuadVertex 3) = 24 ∧
      (mobiusOctQuadGraph 3).edgeFinset.card = 30 ∧
      (cylinderOctQuadGraph 3).edgeFinset.card = 30 ∧
      (mobiusOctQuadGraph 3).kirchhoffIndex = 13316 / 29 ∧
      (cylinderOctQuadGraph 3).kirchhoffIndex = 99646 / 217 ∧
      (mobiusOctQuadGraph 3).spanningTreeCount = 161472 ∧
      (cylinderOctQuadGraph 3).spanningTreeCount = 161448 ∧
      (mobiusOctQuadGraph 3).wienerIndex = 1020 ∧
      (cylinderOctQuadGraph 3).wienerIndex = 1032 := by
  have h13 : 1 ≤ 3 := by decide
  have h23 : 2 ≤ 3 := by decide
  refine ⟨connected_mobiusOctQuadGraph h13,
    connected_cylinderOctQuadGraph h13,
    card_octQuadVertex 3,
    by simpa using card_edgeFinset_mobiusOctQuadGraph h13,
    by simpa using card_edgeFinset_cylinderOctQuadGraph h13,
    kirchhoffIndex_mobiusOctQuadGraph_three,
    kirchhoffIndex_cylinderOctQuadGraph_three,
    complexity_mobiusOctQuadGraph_one_two_three.2.2,
    complexity_cylinderOctQuadGraph_one_two_three.2.2,
    by simpa using wienerIndex_mobiusOctQuadGraph h23,
    by simpa using wienerIndex_cylinderOctQuadGraph h13⟩

end Papers.arxiv_2205_00866

end
