module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, Chenghui Li, Swati
   Padmanabhan, Chaobing Song, "A Fast Scale-Invariant Algorithm for Non-negative Least Squares
   with Non-negative Data", arXiv:2203.03808, https://arxiv.org/abs/2203.03808. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03808.Convergence

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lazy Sparse Implementation of SI-NNLS+ and Expected Arithmetic Complexity

Formalization under standard Lean axioms of the lazy primal-dual update identities, the sparse
implementation of Scale-Invariant Non-negative Least Squares with Non-negative Data (Lazy
SI-NNLS+), its exact pathwise equivalence to the conceptual averaged iterates, expected sparse
arithmetic-operation bounds proportional to $\mathrm{nnz}(\mathbf{A})$, and concrete witnesses for
initialization discrepancies in the compiled pseudocode displays:

1. **Matrix nonzero support and sparsity identities**: column support `colSupport`, column nonzero
   count `colNNZ`, total matrix nonzero count `matrixNNZ` and positive-rescaling invariance
   `matrixNNZ_rescaleCols`, partition identity `sum_colNNZ_eq_matrixNNZ`, non-degeneracy lower
   bounds `IsNNLSPlusMatrix.one_le_colNNZ`, `IsNNLSPlusMatrix.le_matrixNNZ`, and
   `IsNNLSPlusMatrix.matrixNNZ_pos`, uniform coordinate expectation `integral_colNNZ_eval`, sparse
   column inner-product identity `inner_colVec_eq_sum_colSupport`, and sparse single-column linear
   action `toEuclideanLin_single_apply`.
2. **Lazy primal and dual auxiliary representations**: lazy primal auxiliary sequence
   `lazyPrimalAux` with `primalAvg_eq_primalIter_add_lazyPrimalAux` and single-coordinate
   invariance `lazyPrimalAux_primalIter_apply_of_ne`; dual step decomposition `dualIter_one_eq`
   and `dualIter_of_two_le_eq`; lazy dual auxiliary sequence `lazyDualAux` with
   `lazyDualAux_eq_toEuclideanLin_lazyPrimalAux` and `dualIter_eq_toEuclideanLin_add_lazyDualAux`;
   and lazy dual extrapolation representations `dualExtrap_one_eq_lazy` and
   `dualExtrap_of_two_le_lazy`.
3. **Lazy SI-NNLS+ recurrence, pathwise equivalence, and arithmetic complexity**: explicit sparse
   iterate tuple `LazySINNLSIterate`, recurrence `lazySINNLSIterate` updating primal coordinates
   only at $\xi_k$ and dual coordinates only on `colSupport A (ξ k)`, output reconstruction
   `lazySINNLSOutput`, exact pathwise equivalence `lazySINNLSOutput_eq_primalAvg`, arithmetic
   operation counters `lazyInitOps`, `lazyIterOps`, `lazyReconOps`, and `lazyTotalOps`, per-step
   and cumulative expected operation bounds `integral_lazyIterOps_le` and
   `integral_lazyTotalOps_le`, and end-to-end $\varepsilon$-multiplicative primal and gradient-gap
   guarantees with $O(\mathrm{nnz}(\mathbf{A})(\log n + 1 / \sqrt{\varepsilon}))$ expected
   arithmetic operations (`lazySINNLS_expected_primal_and_ops`,
   `lazySINNLS_expected_gradGap_and_ops`, and `lazySINNLS_quadNNLSObj_gradGap_and_ops` for general
   $\mathbf{c} > \mathbf{0}$).
4. **Pseudocode initialization witnesses**: concrete counterexamples
   `not_alg1_line105_at_one_eq_primalAvg` and `not_alg2_literal_init_valid`.

## Main declarations

- Matrix sparsity API: `colSupport`, `colNNZ`, `matrixNNZ`, `matrixNNZ_rescaleCols`,
  `sum_colNNZ_eq_matrixNNZ`, `IsNNLSPlusMatrix.one_le_colNNZ`, `IsNNLSPlusMatrix.le_matrixNNZ`,
  `IsNNLSPlusMatrix.matrixNNZ_pos`, `integral_colNNZ_eval`, `inner_colVec_eq_sum_colSupport`,
  `toEuclideanLin_single_apply`.
- Lazy primal-dual identities: `lazyPrimalAux`, `primalAvg_eq_primalIter_add_lazyPrimalAux`,
  `lazyPrimalAux_primalIter_apply_of_ne`, `dualIter_one_eq`, `dualIter_of_two_le_eq`,
  `lazyDualAux`, `lazyDualAux_eq_toEuclideanLin_lazyPrimalAux`,
  `dualIter_eq_toEuclideanLin_add_lazyDualAux`, `dualExtrap_one_eq_lazy`,
  `dualExtrap_of_two_le_lazy`.
- Lazy SI-NNLS+ recurrence and complexity: `LazySINNLSIterate`, `lazySINNLSIterate`,
  `lazySINNLSOutput`, `lazySINNLSOutput_eq_primalAvg`, `lazyInitOps`, `lazyIterOps`,
  `lazyReconOps`, `lazyTotalOps`, `dependsOnPrefix_lazyTotalOps`, `integral_lazyIterOps_le`,
  `integral_lazyTotalOps_le`, `lazySINNLS_expected_primal_and_ops_of_phiZero_le`,
  `lazySINNLS_expected_primal_and_ops`, `lazySINNLS_expected_gradGap_and_ops`,
  `lazySINNLS_quadNNLSObj_gradGap_and_ops`.
- Source-discrepancy witnesses: `not_alg1_line105_at_one_eq_primalAvg`,
  `not_alg2_literal_init_valid`.

## Source correspondence

- `introduction.tex`:  (sparse expected
  arithmetic-operation bound formalized in `lazySINNLS_expected_gradGap_and_ops` and
  `lazySINNLS_quadNNLSObj_gradGap_and_ops`).
- `analysis.tex`: ,
   (sparse expected arithmetic-operation bound formalized in
  `lazySINNLS_expected_primal_and_ops` and `lazySINNLS_expected_primal_and_ops_of_phiZero_le`).
- `appendices.tex`: ,
  , , , , ,
  , , .

## Formalization Notes

1. In `arXiv:2203.03808v1` (`analysis.tex` line 105, ), the loop
   body writes $\widetilde{\mathbf{x}}_k = \frac{1}{A_k}[A_{k-1}\widetilde{\mathbf{x}}_{k-1} +
   a_k(n\mathbf{x}_k - (n - 1)\mathbf{x}_{k-1})]$ inside `for k = 1, 2, ..., K`. At $k = 1$
   (where $A_0 = 0$ and $A_1 = a_1$), this expression evaluates to
   $n\mathbf{x}_1 - (n - 1)\mathbf{x}_0$, whereas the defining convex combination
    (`analysis.tex` line 137, with $a_1^1 = a_1$) and the proof of
    (`appendices.tex` line 477) use $\widetilde{\mathbf{x}}_1 = \mathbf{x}_1$ and
   apply the two-term recursion for $k \ge 2$ (`primalAvg_one`, `primalAvg_of_two_le`). The theorem
   `not_alg1_line105_at_one_eq_primalAvg` exhibits the discrepancy at $k = 1$ on $m = n = 4$,
   $\mathbf{A} = \mathbf{I}_4$, $\mathbf{x}_0 = \mathbf{0}$.
2. In `arXiv:2203.03808v1` (`appendices.tex` lines 532–550, ), the
   initialization line prints $a_1 = \frac{1}{n - 1}$ and $a_2 = \frac{n}{n - 1}$ instead of the
   schedule $a_1 = \frac{1}{\sqrt{2} n^{1.5}}$ and $a_2 = \frac{a_1}{n - 1}$ from
    (`analysis.tex` line 100), and places $k = 1$ inside the
   single-coordinate update branch rather than performing the full-vector $k = 1$ initialization of
   $\phi_1(\mathbf{x}) = a_1 \langle \mathbf{A}^\top \overline{\mathbf{y}}_0 - \mathbf{1},
   \mathbf{x} \rangle + \phi_0(\mathbf{x})$. As verified in
   `not_alg2_literal_init_valid`, the printed pair $(a_1, a_2)$ gives
   $a_1 - (n - 1) a_2 = \frac{1}{n - 1} - n < 0$ for all $n \ge 4$, violating the nonnegativity
   requirement $a_1^k = a_1 - (n - 1)a_2 \ge 0$. In `lazySINNLSIterate`,
   the repaired schedule `(stepSeq, cumStepSeq)` and full-vector $k = 1$ pass are used, yielding
   exact pathwise agreement `lazySINNLSOutput_eq_primalAvg` with .
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2203_03808

/-! ### Matrix nonzero support and sparsity identities -/

section MatrixSparsity

/-- Row-index support `{i : Fin m | A i j ≠ 0}` of the `j`-th column of `A`. -/
noncomputable def colSupport {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    Finset (Fin m) :=
  @Finset.filter (Fin m) (fun i ↦ A i j ≠ 0) (Classical.decPred _) Finset.univ

lemma colSupport_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colSupport A j =
      @Finset.filter (Fin m) (fun i ↦ A i j ≠ 0) (Classical.decPred _) Finset.univ := by rfl

/-- Membership in `colSupport A j` characterizes nonzero entries in column `j`. -/
@[simp, grind =]
theorem mem_colSupport {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {j : Fin n} {i : Fin m} :
    i ∈ colSupport A j ↔ A i j ≠ 0 := by
  rw [colSupport_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

/-- Non-membership in `colSupport A j` characterizes zero entries in column `j`. -/
theorem notMem_colSupport {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {j : Fin n} {i : Fin m} :
    i ∉ colSupport A j ↔ A i j = 0 := by
  rw [mem_colSupport, not_not]

/-- Number of nonzero entries `|(colSupport A j)|` in the `j`-th column of `A`. -/
noncomputable def colNNZ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℕ :=
  (colSupport A j).card

lemma colNNZ_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colNNZ A j = (colSupport A j).card := by rfl

/-- Total number of nonzero entries $\mathrm{nnz}(A)$ across all $(i, j) \in \mathrm{Fin}\,m \times
\mathrm{Fin}\,n$. -/
noncomputable def matrixNNZ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  (@Finset.filter (Fin m × Fin n) (fun p ↦ A p.1 p.2 ≠ 0) (Classical.decPred _) Finset.univ).card

lemma matrixNNZ_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixNNZ A =
      (@Finset.filter (Fin m × Fin n) (fun p ↦ A p.1 p.2 ≠ 0)
        (Classical.decPred _) Finset.univ).card := by rfl

/-- Summing column nonzero counts across all columns recovers `matrixNNZ A`. -/
theorem sum_colNNZ_eq_matrixNNZ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∑ j : Fin n, colNNZ A j = matrixNNZ A := by
  classical
  have hcol : ∀ j : Fin n, colNNZ A j = ∑ i : Fin m, if A i j ≠ 0 then 1 else 0 := fun j ↦ by
    rw [colNNZ_def, colSupport_def]
    have hf : @Finset.filter (Fin m) (fun i ↦ A i j ≠ 0) (Classical.decPred _) Finset.univ =
        Finset.univ.filter (fun i ↦ A i j ≠ 0) := by
      ext i; simp
    rw [hf, Finset.card_filter]
  have hmat : matrixNNZ A = ∑ p : Fin m × Fin n, if A p.1 p.2 ≠ 0 then 1 else 0 := by
    rw [matrixNNZ_def]
    have hf : @Finset.filter (Fin m × Fin n) (fun p ↦ A p.1 p.2 ≠ 0)
          (Classical.decPred _) Finset.univ =
        Finset.univ.filter (fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ 0) := by
      ext p; simp
    rw [hf, Finset.card_filter]
  simp_rw [hcol, hmat]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- Positive column rescaling preserves `matrixNNZ`: `matrixNNZ (rescaleCols A c) = matrixNNZ A`
whenever `∀ j, 0 < c j`. -/
theorem matrixNNZ_rescaleCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {c : EuclideanSpace ℝ (Fin n)} (hc : ∀ j, 0 < c j) :
    matrixNNZ (rescaleCols A c) = matrixNNZ A := by
  classical
  rw [matrixNNZ_def, matrixNNZ_def]
  congr 1; ext ⟨i, j⟩
  simp [rescaleCols_apply, (hc j).ne']

/-- Every column of an NNLS+ matrix contains at least one nonzero entry (`1 ≤ colNNZ A j`). -/
theorem IsNNLSPlusMatrix.one_le_colNNZ {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) (j : Fin n) : 1 ≤ colNNZ A j := by
  obtain ⟨i, hi⟩ := hA.exists_col_ne_zero j
  exact Finset.card_pos.mpr ⟨i, mem_colSupport.mpr hi⟩

/-- Any `m × n` NNLS+ matrix has at least `n` nonzero entries (`n ≤ matrixNNZ A`). -/
theorem IsNNLSPlusMatrix.le_matrixNNZ {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) : n ≤ matrixNNZ A := by
  rw [← sum_colNNZ_eq_matrixNNZ]
  calc
    n = ∑ _ : Fin n, 1 := by simp
    _ ≤ ∑ j : Fin n, colNNZ A j := Finset.sum_le_sum fun j _ ↦ hA.one_le_colNNZ j

/-- For `n > 0` (`[NeZero n]`), any `m × n` NNLS+ matrix has `0 < matrixNNZ A`. -/
theorem IsNNLSPlusMatrix.matrixNNZ_pos {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) : 0 < matrixNNZ A :=
  lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne n)) hA.le_matrixNNZ

/-- Under uniform coordinate sampling, the expected column nonzero count at step `k` equals
`matrixNNZ A / n`. -/
theorem integral_colNNZ_eval {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ∫ ξ, (colNNZ A (ξ k) : ℝ) ∂(iidCoordMeasure n) = (matrixNNZ A : ℝ) / (n : ℝ) := by
  rw [integral_iidCoordMeasure_eval k (fun j ↦ (colNNZ A j : ℝ)), ← Nat.cast_sum,
    sum_colNNZ_eq_matrixNNZ, inv_mul_eq_div]

/-- Sparse column inner-product formula restricting `⟪colVec A j, y⟫_ℝ` to `colSupport A j`. -/
theorem inner_colVec_eq_sum_colSupport {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n)
    (y : EuclideanSpace ℝ (Fin m)) :
    ⟪colVec A j, y⟫_ℝ = ∑ i ∈ colSupport A j, A i j * y i := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, colVec_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (colSupport A j))]
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · intro i _ hi
    rw [notMem_colSupport.mp hi, mul_zero]

/-- Coordinate evaluation of `Aᵀ y` at `j` expressed as a sparse sum over `colSupport A j`. -/
theorem toEuclideanLin_transpose_apply_eq_sum_colSupport {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    (Aᵀ.toEuclideanLin y) j = ∑ i ∈ colSupport A j, A i j * y i := by
  rw [← inner_colVec_eq_sum_colSupport]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, colVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Sparse coordinate formula for the action of `A` on a single-coordinate vector
`EuclideanSpace.single j c`, vanishing outside `colSupport A j`. -/
theorem toEuclideanLin_single_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (c : ℝ)
    (i : Fin m) :
    (A.toEuclideanLin (EuclideanSpace.single j c)) i =
      if i ∈ colSupport A j then c * A i j else 0 := by
  rw [toEuclideanLin_single, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, colVec_apply]
  split_ifs with hi
  · rfl
  · rw [notMem_colSupport.mp hi, mul_zero]

end MatrixSparsity

/-! ### Lazy primal and dual auxiliary representations -/

section LazyIdentities

/-- Lazy primal auxiliary sequence `r_k ∈ ℝ^n` initialized at `r_0 = 0`, `r_1 = 0` and updated for
`k ≥ 2` by `r_k = r_{k-1} + ((n - 1) a_k - A_{k-1}) • (x_k - x_{k-1})`. -/
noncomputable def lazyPrimalAux (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => 0
  | 1 => 0
  | d + 2 =>
    lazyPrimalAux n x (d + 1) +
      (((n : ℝ) - 1) * stepSeq n (d + 2) - cumStepSeq n (d + 1)) • (x (d + 2) - x (d + 1))

@[simp, grind =]
theorem lazyPrimalAux_zero (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    lazyPrimalAux n x 0 = 0 := by rfl

@[simp, grind =]
theorem lazyPrimalAux_one (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    lazyPrimalAux n x 1 = 0 := by rfl

/-- Recursive update formula for `lazyPrimalAux` for `k ≥ 2`. -/
theorem lazyPrimalAux_of_two_le {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 2 ≤ k) :
    lazyPrimalAux n x k =
      lazyPrimalAux n x (k - 1) +
        (((n : ℝ) - 1) * stepSeq n k - cumStepSeq n (k - 1)) • (x k - x (k - 1)) := by
  rcases k with _ | _ | d
  · omega
  · omega
  · rfl

private lemma cumStepSeq_smul_primalAvg_eq_lazy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ yBar₀ : EuclideanSpace ℝ (Fin m))
    (ξ : ℕ → Fin n) (hn : 2 ≤ n) :
    ∀ {k : ℕ}, 1 ≤ k →
      cumStepSeq n k • primalAvg A x₀ y₀ yBar₀ ξ k =
        cumStepSeq n k • primalIter A x₀ y₀ yBar₀ ξ k +
          lazyPrimalAux n (primalIter A x₀ y₀ yBar₀ ξ) k
  | 0, hk => by omega
  | 1, _ => by rw [primalAvg_one, lazyPrimalAux_one, add_zero]
  | d + 2, _ => by
    have ih := cumStepSeq_smul_primalAvg_eq_lazy A x₀ y₀ yBar₀ ξ hn (k := d + 1) (by omega)
    have hAk : cumStepSeq n (d + 2) ≠ 0 := cumStepSeq_ne_zero hn (by omega)
    have hsub : d + 2 - 1 = d + 1 := rfl
    rw [primalAvg_of_two_le A x₀ y₀ yBar₀ ξ hn (k := d + 2) (by omega),
      smul_smul, mul_inv_cancel₀ hAk, one_smul, hsub, ih,
      lazyPrimalAux_of_two_le _ (k := d + 2) (by omega),
      cumStepSeq_eq_add_stepSeq (n := n) (k := d + 2) (by omega), hsub]
    module

/-- Implicit lazy representation of the averaged primal iterate (`n ≥ 2`, `k ≥ 1`):
`primalAvg ... k = primalIter ... k + (cumStepSeq n k)⁻¹ • lazyPrimalAux n (primalIter ...) k`. -/
theorem primalAvg_eq_primalIter_add_lazyPrimalAux {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ yBar₀ : EuclideanSpace ℝ (Fin m))
    (ξ : ℕ → Fin n) (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    primalAvg A x₀ y₀ yBar₀ ξ k =
      primalIter A x₀ y₀ yBar₀ ξ k +
        (cumStepSeq n k)⁻¹ • lazyPrimalAux n (primalIter A x₀ y₀ yBar₀ ξ) k := by
  have hAk : cumStepSeq n k ≠ 0 := cumStepSeq_ne_zero hn hk
  have hmul := congrArg ((cumStepSeq n k)⁻¹ • ·)
    (cumStepSeq_smul_primalAvg_eq_lazy A x₀ y₀ yBar₀ ξ hn hk)
  simpa [smul_add, smul_smul, inv_mul_cancel₀ hAk] using hmul

/-- Single-coordinate update invariance of `lazyPrimalAux` along `primalIter` (`k ≥ 2`):
for every coordinate `j ≠ ξ k`, `lazyPrimalAux ... k j = lazyPrimalAux ... (k - 1) j`. -/
theorem lazyPrimalAux_primalIter_apply_of_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ yBar₀ : EuclideanSpace ℝ (Fin m))
    (ξ : ℕ → Fin n) {k : ℕ} (hk : 2 ≤ k) {j : Fin n} (hj : j ≠ ξ k) :
    lazyPrimalAux n (primalIter A x₀ y₀ yBar₀ ξ) k j =
      lazyPrimalAux n (primalIter A x₀ y₀ yBar₀ ξ) (k - 1) j := by
  rw [lazyPrimalAux_of_two_le _ hk, primalIter_sub_eq_single A x₀ y₀ yBar₀ ξ hk]
  simp [hj]

/-- Initial dual iterate identity `y_1 = A x_1`. -/
theorem dualIter_one_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ yBar₀ : EuclideanSpace ℝ (Fin m)) (ξ : ℕ → Fin n) :
    dualIter A x₀ y₀ yBar₀ ξ 1 = A.toEuclideanLin (primalIter A x₀ y₀ yBar₀ ξ 1) := by
  rw [dualIter_eq_toEuclideanLin_primalAvg A x₀ y₀ yBar₀ ξ le_rfl, primalAvg_one]

/-- Recursive decomposition of `dualIter` at step `k ≥ 2` (`n ≥ 2`) in terms of `dualIter (k - 1)`,
`A x_k`, and the sparse column increment `A (x_k - x_{k-1})`. -/
theorem dualIter_of_two_le_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ yBar₀ : EuclideanSpace ℝ (Fin m))
    (ξ : ℕ → Fin n) (hn : 2 ≤ n) {k : ℕ} (hk : 2 ≤ k) :
    dualIter A x₀ y₀ yBar₀ ξ k =
      (cumStepSeq n (k - 1) / cumStepSeq n k) • dualIter A x₀ y₀ yBar₀ ξ (k - 1) +
        (stepSeq n k / cumStepSeq n k) • A.toEuclideanLin (primalIter A x₀ y₀ yBar₀ ξ k) +
        (((n : ℝ) - 1) * stepSeq n k / cumStepSeq n k) •
          A.toEuclideanLin (primalIter A x₀ y₀ yBar₀ ξ k - primalIter A x₀ y₀ yBar₀ ξ (k - 1)) := by
  rw [dualIter_eq_toEuclideanLin_primalAvg A x₀ y₀ yBar₀ ξ (by omega),
    dualIter_eq_toEuclideanLin_primalAvg A x₀ y₀ yBar₀ ξ (k := k - 1) (by omega),
    primalAvg_of_two_le A x₀ y₀ yBar₀ ξ hn hk]
  simp only [map_add, map_sub, map_smul, div_eq_mul_inv]
  module

/-- Lazy dual auxiliary sequence `s_k ∈ ℝ^m` initialized at `s_0 = 0`, `s_1 = 0` and updated for
`k ≥ 2` by `s_k = s_{k-1} + ((n - 1) a_k - A_{k-1}) • A (x_k - x_{k-1})`. -/
noncomputable def lazyDualAux {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => 0
  | 1 => 0
  | d + 2 =>
    lazyDualAux A x (d + 1) +
      (((n : ℝ) - 1) * stepSeq n (d + 2) - cumStepSeq n (d + 1)) •
        A.toEuclideanLin (x (d + 2) - x (d + 1))

@[simp, grind =]
theorem lazyDualAux_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : lazyDualAux A x 0 = 0 := by rfl

@[simp, grind =]
theorem lazyDualAux_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : lazyDualAux A x 1 = 0 := by rfl

/-- Recursive update formula for `lazyDualAux` for `k ≥ 2`. -/
theorem lazyDualAux_of_two_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 2 ≤ k) :
    lazyDualAux A x k =
      lazyDualAux A x (k - 1) +
        (((n : ℝ) - 1) * stepSeq n k - cumStepSeq n (k - 1)) •
          A.toEuclideanLin (x k - x (k - 1)) := by
  rcases k with _ | _ | d
  · omega
  · omega
  · rfl

/-- Linear compatibility `lazyDualAux A x k = A.toEuclideanLin (lazyPrimalAux n x k)` for all
`k : ℕ`. -/
theorem lazyDualAux_eq_toEuclideanLin_lazyPrimalAux {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    ∀ k : ℕ, lazyDualAux A x k = A.toEuclideanLin (lazyPrimalAux n x k)
  | 0 => by simp
  | 1 => by simp
  | d + 2 => by
    rw [lazyDualAux_of_two_le A x (k := d + 2) (by omega),
      lazyPrimalAux_of_two_le x (k := d + 2) (by omega), map_add, map_smul]
    exact congrArg (· + _) (lazyDualAux_eq_toEuclideanLin_lazyPrimalAux A x (d + 1))

/-- Implicit lazy representation of the dual iterate (`n ≥ 2`, `k ≥ 1`):
`dualIter ... k = A x_k + (cumStepSeq n k)⁻¹ • lazyDualAux A (primalIter ...) k`. -/
theorem dualIter_eq_toEuclideanLin_add_lazyDualAux {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ yBar₀ : EuclideanSpace ℝ (Fin m))
    (ξ : ℕ → Fin n) (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    dualIter A x₀ y₀ yBar₀ ξ k =
      A.toEuclideanLin (primalIter A x₀ y₀ yBar₀ ξ k) +
        (cumStepSeq n k)⁻¹ • lazyDualAux A (primalIter A x₀ y₀ yBar₀ ξ) k := by
  rw [dualIter_eq_toEuclideanLin_primalAvg A x₀ y₀ yBar₀ ξ hk,
    primalAvg_eq_primalIter_add_lazyPrimalAux A x₀ y₀ yBar₀ ξ hn hk, map_add, map_smul,
    lazyDualAux_eq_toEuclideanLin_lazyPrimalAux]

/-- Lazy dual extrapolation formula at `k = 1` under `y₀ = A x₀`:
`ȳ_1 = A x_1 + (a_1 / a_2) • A (x_1 - x_0)`. -/
theorem dualExtrap_one_eq_lazy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {y₀ : EuclideanSpace ℝ (Fin m)}
    (yBar₀ : EuclideanSpace ℝ (Fin m)) (ξ : ℕ → Fin n) (hy₀ : y₀ = A.toEuclideanLin x₀) :
    dualExtrap A x₀ y₀ yBar₀ ξ 1 =
      A.toEuclideanLin (primalIter A x₀ y₀ yBar₀ ξ 1) +
        (stepSeq n 1 / stepSeq n 2) •
          A.toEuclideanLin (primalIter A x₀ y₀ yBar₀ ξ 1 - x₀) := by
  rw [dualExtrap_of_one_le A x₀ y₀ yBar₀ ξ le_rfl, Nat.sub_self, dualIter_one_eq, dualIter_zero,
    hy₀, ← map_sub]

/-- Lazy dual extrapolation formula for `n ≥ 2` and `k ≥ 2` in terms of `A x_k`, `lazyDualAux`,
and the sparse single-column difference `A (x_k - x_{k-1})`. -/
theorem dualExtrap_of_two_le_lazy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ yBar₀ : EuclideanSpace ℝ (Fin m))
    (ξ : ℕ → Fin n) (hn : 2 ≤ n) {k : ℕ} (hk : 2 ≤ k) :
    dualExtrap A x₀ y₀ yBar₀ ξ k =
      A.toEuclideanLin (primalIter A x₀ y₀ yBar₀ ξ k) +
        ((cumStepSeq n k)⁻¹ *
            (1 - (stepSeq n k) ^ 2 / (stepSeq n (k + 1) * cumStepSeq n (k - 1)))) •
          lazyDualAux A (primalIter A x₀ y₀ yBar₀ ξ) k +
        (((n : ℝ) - 1) * (stepSeq n k) ^ 2 / (stepSeq n (k + 1) * cumStepSeq n (k - 1))) •
          A.toEuclideanLin
            (primalIter A x₀ y₀ yBar₀ ξ k - primalIter A x₀ y₀ yBar₀ ξ (k - 1)) := by
  have ha_next : stepSeq n (k + 1) ≠ 0 := stepSeq_ne_zero hn (by omega)
  have hAk : cumStepSeq n k ≠ 0 := cumStepSeq_ne_zero hn (by omega)
  have hAk1 : cumStepSeq n (k - 1) ≠ 0 := cumStepSeq_ne_zero hn (by omega)
  let yk := dualIter A x₀ y₀ yBar₀ ξ k
  let yk1 := dualIter A x₀ y₀ yBar₀ ξ (k - 1)
  let Axk := A.toEuclideanLin (primalIter A x₀ y₀ yBar₀ ξ k)
  let Adx :=
    A.toEuclideanLin (primalIter A x₀ y₀ yBar₀ ξ k - primalIter A x₀ y₀ yBar₀ ξ (k - 1))
  let sk := lazyDualAux A (primalIter A x₀ y₀ yBar₀ ξ) k
  have hyk_rec : cumStepSeq n k • yk =
      cumStepSeq n (k - 1) • yk1 + stepSeq n k • Axk + (((n : ℝ) - 1) * stepSeq n k) • Adx := by
    have h := congrArg (cumStepSeq n k • ·) (dualIter_of_two_le_eq A x₀ y₀ yBar₀ ξ hn hk)
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_div_cancel₀ _ hAk,
      mul_div_cancel₀ _ hAk, mul_div_cancel₀ _ hAk] at h
    exact h
  have hdiff_Ak1 : cumStepSeq n (k - 1) • (yk - yk1) =
      stepSeq n k • Axk + (((n : ℝ) - 1) * stepSeq n k) • Adx - stepSeq n k • yk := by
    have hsumA := cumStepSeq_eq_add_stepSeq (n := n) (k := k) (by omega)
    have h1 : (cumStepSeq n (k - 1) + stepSeq n k) • yk =
        cumStepSeq n (k - 1) • yk1 + stepSeq n k • Axk + (((n : ℝ) - 1) * stepSeq n k) • Adx := by
      rwa [← hsumA]
    calc
      cumStepSeq n (k - 1) • (yk - yk1)
        = (cumStepSeq n (k - 1) + stepSeq n k) • yk - cumStepSeq n (k - 1) • yk1 -
            stepSeq n k • yk := by module
      _ = stepSeq n k • Axk + (((n : ℝ) - 1) * stepSeq n k) • Adx - stepSeq n k • yk := by
        rw [h1]; abel
  have hc1 : (stepSeq n k / (stepSeq n (k + 1) * cumStepSeq n (k - 1))) * cumStepSeq n (k - 1) =
      stepSeq n k / stepSeq n (k + 1) := by field_simp [ha_next, hAk1]
  have hc2 : (stepSeq n k / (stepSeq n (k + 1) * cumStepSeq n (k - 1))) * stepSeq n k =
      (stepSeq n k) ^ 2 / (stepSeq n (k + 1) * cumStepSeq n (k - 1)) := by ring
  have hc3 : (stepSeq n k / (stepSeq n (k + 1) * cumStepSeq n (k - 1))) *
      (((n : ℝ) - 1) * stepSeq n k) =
      ((n : ℝ) - 1) * (stepSeq n k) ^ 2 / (stepSeq n (k + 1) * cumStepSeq n (k - 1)) := by ring
  have hdiff_scaled :
      (stepSeq n k / stepSeq n (k + 1)) • (yk - yk1) =
        ((stepSeq n k) ^ 2 / (stepSeq n (k + 1) * cumStepSeq n (k - 1))) • Axk +
          (((n : ℝ) - 1) * (stepSeq n k) ^ 2 /
            (stepSeq n (k + 1) * cumStepSeq n (k - 1))) • Adx -
          ((stepSeq n k) ^ 2 / (stepSeq n (k + 1) * cumStepSeq n (k - 1))) • yk := by
    calc
      (stepSeq n k / stepSeq n (k + 1)) • (yk - yk1)
        = (stepSeq n k / (stepSeq n (k + 1) * cumStepSeq n (k - 1))) •
            (cumStepSeq n (k - 1) • (yk - yk1)) := by rw [smul_smul, hc1]
      _ = (stepSeq n k / (stepSeq n (k + 1) * cumStepSeq n (k - 1))) •
            (stepSeq n k • Axk + (((n : ℝ) - 1) * stepSeq n k) • Adx - stepSeq n k • yk) := by
          rw [hdiff_Ak1]
      _ = ((stepSeq n k) ^ 2 / (stepSeq n (k + 1) * cumStepSeq n (k - 1))) • Axk +
            (((n : ℝ) - 1) * (stepSeq n k) ^ 2 /
              (stepSeq n (k + 1) * cumStepSeq n (k - 1))) • Adx -
            ((stepSeq n k) ^ 2 / (stepSeq n (k + 1) * cumStepSeq n (k - 1))) • yk := by
          rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul, hc2, hc3]
  rw [dualExtrap_of_one_le A x₀ y₀ yBar₀ ξ (by omega)]
  change yk + (stepSeq n k / stepSeq n (k + 1)) • (yk - yk1) =
    Axk + ((cumStepSeq n k)⁻¹ *
      (1 - (stepSeq n k) ^ 2 / (stepSeq n (k + 1) * cumStepSeq n (k - 1)))) • sk +
      (((n : ℝ) - 1) * (stepSeq n k) ^ 2 / (stepSeq n (k + 1) * cumStepSeq n (k - 1))) • Adx
  have hyk_lazy : yk = Axk + (cumStepSeq n k)⁻¹ • sk :=
    dualIter_eq_toEuclideanLin_add_lazyDualAux A x₀ y₀ yBar₀ ξ hn (by omega)
  rw [hdiff_scaled, hyk_lazy]
  module

end LazyIdentities

/-! ### Lazy SI-NNLS+ iterate recurrence, pathwise equivalence, and expected arithmetic cost -/

section LazyAlgorithmAndComplexity

/-- Iterate tuple of the lazy sparse SI-NNLS+ implementation after iteration `k`, maintaining primal
vectors `p`, `x`, `r` in `ℝ^n`, dual vectors `q`, `t`, `s` in `ℝ^m`, and the single-column
representation `(prevCoord, prevStepDelta)` of `t_k = prevStepDelta • colVec A prevCoord` for
`k ≥ 2`. -/
@[ext]
structure LazySINNLSIterate (m n : ℕ) where
  /-- Accumulated linear slope vector `p_k ∈ ℝ^n`. -/
  p : EuclideanSpace ℝ (Fin n)
  /-- Primal iterate `x_k ∈ ℝ^n`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Lazy primal auxiliary vector `r_k ∈ ℝ^n`. -/
  r : EuclideanSpace ℝ (Fin n)
  /-- Maintained linear image `q_k = A x_k ∈ ℝ^m`. -/
  q : EuclideanSpace ℝ (Fin m)
  /-- Primal-step image difference `t_k = A (x_k - x_{k-1}) ∈ ℝ^m`. -/
  t : EuclideanSpace ℝ (Fin m)
  /-- Lazy dual auxiliary vector `s_k ∈ ℝ^m`. -/
  s : EuclideanSpace ℝ (Fin m)
  /-- Coordinate index sampled at the latest single-coordinate step (`k ≥ 2`). -/
  prevCoord : Fin n
  /-- Scalar coordinate displacement `x_{k, j_k} - x_{k-1, j_k}` at `prevCoord` (`k ≥ 2`). -/
  prevStepDelta : ℝ

private noncomputable def lazyColInner {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d : ℕ) (jk : Fin n) (prev : LazySINNLSIterate m n) : ℝ :=
  if d = 0 then
    ∑ i ∈ colSupport A jk, A i jk * (prev.q i + (stepSeq n 1 / stepSeq n 2) * prev.t i)
  else
    let cS := (cumStepSeq n (d + 1))⁻¹ *
      (1 - (stepSeq n (d + 1)) ^ 2 / (stepSeq n (d + 2) * cumStepSeq n d))
    let cT := ((n : ℝ) - 1) * (stepSeq n (d + 1)) ^ 2 / (stepSeq n (d + 2) * cumStepSeq n d)
    ∑ i ∈ colSupport A jk,
      A i jk * (prev.q i + cS * prev.s i + cT * (prev.prevStepDelta * A i prev.prevCoord))

private noncomputable def lazyStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (d : ℕ) (jk : Fin n)
    (prev : LazySINNLSIterate m n) : LazySINNLSIterate m n :=
  let k := d + 2
  let colInner := lazyColInner A d jk prev
  let pJk := prev.p jk + (n : ℝ) * stepSeq n k * (colInner - 1)
  let xJk := max 0 (min (x₀ jk - (colNormSq A jk)⁻¹ * pJk) (colNormSq A jk)⁻¹)
  let δ := xJk - prev.x jk
  let cR := ((n : ℝ) - 1) * stepSeq n k - cumStepSeq n (d + 1)
  { p := WithLp.toLp 2 (Function.update prev.p.ofLp jk pJk)
    x := WithLp.toLp 2 (Function.update prev.x.ofLp jk xJk)
    r := WithLp.toLp 2 (Function.update prev.r.ofLp jk (prev.r jk + cR * δ))
    q := WithLp.toLp 2 fun i ↦ if i ∈ colSupport A jk then prev.q i + δ * A i jk else prev.q i
    t := WithLp.toLp 2 fun i ↦ if i ∈ colSupport A jk then δ * A i jk else 0
    s := WithLp.toLp 2 fun i ↦
      if i ∈ colSupport A jk then prev.s i + cR * (δ * A i jk) else prev.s i
    prevCoord := jk
    prevStepDelta := δ }

/-- Trajectory iterate recurrence of Lazy SI-NNLS+ initialized at `x₀` along coordinate sequence
`ξ`. After the full-vector initialization at `k = 1`, each iteration `k ≥ 2` evaluates the column
extrapolation inner product via sums restricted to `colSupport A (ξ k)`, updates `p`, `x`, `r`
solely at coordinate `ξ k`, and updates `t`, `s`, `q` solely on `colSupport A (ξ k)`. -/
noncomputable def lazySINNLSIterate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) : ℕ → LazySINNLSIterate m n
  | 0 =>
    { p := 0
      x := x₀
      r := 0
      q := A.toEuclideanLin x₀
      t := 0
      s := 0
      prevCoord := ξ 0
      prevStepDelta := 0 }
  | 1 =>
    let q₀ := A.toEuclideanLin x₀
    let p₁ := stepSeq n 1 • (Aᵀ.toEuclideanLin q₀ - onesVec n)
    let x₁ : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun j ↦ max 0 (min (x₀ j - (colNormSq A j)⁻¹ * p₁ j) (colNormSq A j)⁻¹)
    let t₁ := A.toEuclideanLin (x₁ - x₀)
    { p := p₁
      x := x₁
      r := 0
      q := q₀ + t₁
      t := t₁
      s := 0
      prevCoord := ξ 1
      prevStepDelta := 0 }
  | d + 2 => lazyStep A x₀ d (ξ (d + 2)) (lazySINNLSIterate A x₀ ξ (d + 1))

/-- Final output vector `x_K + A_K⁻¹ • r_K` reconstructed by Lazy SI-NNLS+ after `K` iterations
(returning `x₀` when `K = 0`). -/
noncomputable def lazySINNLSOutput {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) (K : ℕ) : EuclideanSpace ℝ (Fin n) :=
  if K = 0 then x₀
  else (lazySINNLSIterate A x₀ ξ K).x + (cumStepSeq n K)⁻¹ • (lazySINNLSIterate A x₀ ξ K).r

lemma lazySINNLSOutput_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) (K : ℕ) :
    lazySINNLSOutput A x₀ ξ K =
      if K = 0 then x₀
      else (lazySINNLSIterate A x₀ ξ K).x + (cumStepSeq n K)⁻¹ • (lazySINNLSIterate A x₀ ξ K).r :=
  by rfl

@[simp, grind =]
theorem lazySINNLSOutput_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) :
    lazySINNLSOutput A x₀ ξ 0 = x₀ := by simp [lazySINNLSOutput_def]

private lemma lazySINNLSIterate_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) (hn : 2 ≤ n) :
    ∀ k : ℕ,
      let y₀ := A.toEuclideanLin x₀
      (lazySINNLSIterate A x₀ ξ k).p = primalLinSlope A x₀ y₀ y₀ ξ k ∧
        (lazySINNLSIterate A x₀ ξ k).x = primalIter A x₀ y₀ y₀ ξ k ∧
        (lazySINNLSIterate A x₀ ξ k).r = lazyPrimalAux n (primalIter A x₀ y₀ y₀ ξ) k ∧
        (lazySINNLSIterate A x₀ ξ k).q = A.toEuclideanLin (primalIter A x₀ y₀ y₀ ξ k) ∧
        (lazySINNLSIterate A x₀ ξ k).s = lazyDualAux A (primalIter A x₀ y₀ y₀ ξ) k ∧
        (1 ≤ k → (lazySINNLSIterate A x₀ ξ k).t =
          A.toEuclideanLin (primalIter A x₀ y₀ y₀ ξ k - primalIter A x₀ y₀ y₀ ξ (k - 1))) ∧
        (2 ≤ k → (lazySINNLSIterate A x₀ ξ k).prevCoord = ξ k ∧
          (lazySINNLSIterate A x₀ ξ k).prevStepDelta =
            primalIter A x₀ y₀ y₀ ξ k (ξ k) - primalIter A x₀ y₀ y₀ ξ (k - 1) (ξ k))
  | 0 => by
    simp [lazySINNLSIterate]
  | 1 => by
    dsimp only [lazySINNLSIterate]
    have hp1 : stepSeq n 1 • (Aᵀ.toEuclideanLin (A.toEuclideanLin x₀) - onesVec n) =
        primalLinSlope A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ 1 :=
      (primalLinSlope_one A x₀ _ _ ξ).symm
    have hx1 : (WithLp.toLp 2 fun j ↦ max 0 (min (x₀ j - (colNormSq A j)⁻¹ *
        (stepSeq n 1 • (Aᵀ.toEuclideanLin (A.toEuclideanLin x₀) - onesVec n)) j)
        (colNormSq A j)⁻¹)) =
        primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ 1 := by
      ext j
      rw [hp1, primalIter_apply_of_one_le A x₀ _ _ ξ le_rfl j]
    refine ⟨hp1, hx1, by simp, ?_, by simp, fun _ ↦ ?_, fun h ↦ by omega⟩
    · rw [hx1, ← map_add, add_sub_cancel]
    · rw [hx1, Nat.sub_self, primalIter_zero]
  | d + 2 => by
    obtain ⟨hp, hx, hr, hq, hs, ht, hprev⟩ := lazySINNLSIterate_spec A x₀ ξ hn (d + 1)
    set y₀ := A.toEuclideanLin x₀
    set prev := lazySINNLSIterate A x₀ ξ (d + 1)
    set jk := ξ (d + 2)
    change (lazyStep A x₀ d jk prev).p = primalLinSlope A x₀ y₀ y₀ ξ (d + 2) ∧
      (lazyStep A x₀ d jk prev).x = primalIter A x₀ y₀ y₀ ξ (d + 2) ∧
      (lazyStep A x₀ d jk prev).r = lazyPrimalAux n (primalIter A x₀ y₀ y₀ ξ) (d + 2) ∧
      (lazyStep A x₀ d jk prev).q = A.toEuclideanLin (primalIter A x₀ y₀ y₀ ξ (d + 2)) ∧
      (lazyStep A x₀ d jk prev).s = lazyDualAux A (primalIter A x₀ y₀ y₀ ξ) (d + 2) ∧
      (1 ≤ d + 2 → (lazyStep A x₀ d jk prev).t =
        A.toEuclideanLin (primalIter A x₀ y₀ y₀ ξ (d + 2) - primalIter A x₀ y₀ y₀ ξ (d + 1))) ∧
      (2 ≤ d + 2 → (lazyStep A x₀ d jk prev).prevCoord = jk ∧
        (lazyStep A x₀ d jk prev).prevStepDelta =
          primalIter A x₀ y₀ y₀ ξ (d + 2) jk - primalIter A x₀ y₀ y₀ ξ (d + 1) jk)
    have hcol : lazyColInner A d jk prev = ⟪colVec A jk, dualExtrap A x₀ y₀ y₀ ξ (d + 1)⟫_ℝ := by
      unfold lazyColInner
      split_ifs with hd0
      · subst hd0
        have ht1 : prev.t = A.toEuclideanLin (primalIter A x₀ y₀ y₀ ξ 1 - x₀) := by
          have h := ht le_rfl
          rwa [Nat.sub_self, primalIter_zero] at h
        have hq1 : prev.q = A.toEuclideanLin (primalIter A x₀ y₀ y₀ ξ 1) := hq
        rw [dualExtrap_one_eq_lazy A x₀ y₀ ξ rfl, ← hq1, ← ht1, inner_colVec_eq_sum_colSupport]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      · have hd_sub : d + 1 - 1 = d := by omega
        have hd_add : d + 1 + 1 = d + 2 := rfl
        obtain ⟨hpc, hpd⟩ := hprev (by omega)
        rw [hd_sub] at hpd
        have hAdx : A.toEuclideanLin
            (primalIter A x₀ y₀ y₀ ξ (d + 1) - primalIter A x₀ y₀ y₀ ξ d) =
            prev.prevStepDelta • colVec A prev.prevCoord := by
          have hsub := primalIter_sub_eq_single A x₀ y₀ y₀ ξ (k := d + 1) (by omega)
          rw [hd_sub] at hsub
          rw [hsub, toEuclideanLin_single, hpc, hpd]
        have hyb := dualExtrap_of_two_le_lazy A x₀ y₀ y₀ ξ hn (k := d + 1) (by omega)
        rw [hd_sub, hd_add] at hyb
        rw [hyb, ← hq, ← hs, hAdx, inner_colVec_eq_sum_colSupport]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          colVec_apply]
    have hgrad_jk :
        (Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ y₀ ξ (d + 1)) - onesVec n) jk =
          lazyColInner A d jk prev - 1 := by
      rw [hcol, WithLp.ofLp_sub, Pi.sub_apply, toEuclideanLin_transpose_apply_eq_sum_colSupport,
        inner_colVec_eq_sum_colSupport, onesVec_apply]
    have hpNext : (lazyStep A x₀ d jk prev).p = primalLinSlope A x₀ y₀ y₀ ξ (d + 2) := by
      rw [primalLinSlope_of_two_le A x₀ y₀ y₀ ξ (k := d + 2) (by omega)]
      change WithLp.toLp 2 (Function.update prev.p.ofLp jk
          (prev.p jk + (n : ℝ) * stepSeq n (d + 2) * (lazyColInner A d jk prev - 1))) =
        primalLinSlope A x₀ y₀ y₀ ξ (d + 1) +
          EuclideanSpace.single jk ((n : ℝ) * stepSeq n (d + 2) *
            (Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ y₀ ξ (d + 1)) - onesVec n) jk)
      rw [← hp, hgrad_jk]
      ext j
      simp only [Function.update_apply, WithLp.ofLp_add, Pi.add_apply, PiLp.single_apply]
      split_ifs with hj
      · subst hj; rfl
      · simp
    let pJk := prev.p jk + (n : ℝ) * stepSeq n (d + 2) * (lazyColInner A d jk prev - 1)
    have hp_jk : pJk = primalLinSlope A x₀ y₀ y₀ ξ (d + 2) jk := by
      rw [← hpNext]
      change pJk = Function.update prev.p.ofLp jk pJk jk
      simp
    let xJk := max 0 (min (x₀ jk - (colNormSq A jk)⁻¹ * pJk) (colNormSq A jk)⁻¹)
    have hxNext : (lazyStep A x₀ d jk prev).x = primalIter A x₀ y₀ y₀ ξ (d + 2) := by
      ext j
      change Function.update prev.x.ofLp jk xJk j = primalIter A x₀ y₀ y₀ ξ (d + 2) j
      simp only [Function.update_apply]
      split_ifs with hj
      · subst hj
        dsimp only [xJk]
        rw [hp_jk, primalIter_apply_of_one_le A x₀ y₀ y₀ ξ (k := d + 2) (by omega)]
      · have hxj : prev.x.ofLp j = primalIter A x₀ y₀ y₀ ξ (d + 1) j :=
          congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hx
        rw [hxj, primalIter_apply_of_ne A x₀ y₀ y₀ ξ (k := d + 2) (by omega) hj]
        rfl
    let δ := (lazyStep A x₀ d jk prev).prevStepDelta
    have hδ : δ = primalIter A x₀ y₀ y₀ ξ (d + 2) jk - primalIter A x₀ y₀ y₀ ξ (d + 1) jk := by
      have hxj : (lazyStep A x₀ d jk prev).x jk = primalIter A x₀ y₀ y₀ ξ (d + 2) jk :=
        congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v jk) hxNext
      have hxp : prev.x jk = primalIter A x₀ y₀ y₀ ξ (d + 1) jk :=
        congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v jk) hx
      have hupd : (lazyStep A x₀ d jk prev).x jk = xJk := by
        change Function.update prev.x.ofLp jk xJk jk = xJk
        simp
      change xJk - prev.x jk = _
      rw [← hupd, hxj, hxp]
    have hdx_single : primalIter A x₀ y₀ y₀ ξ (d + 2) - primalIter A x₀ y₀ y₀ ξ (d + 1) =
        EuclideanSpace.single jk δ := by
      rw [hδ]
      exact primalIter_sub_eq_single A x₀ y₀ y₀ ξ (k := d + 2) (by omega)
    let cR := ((n : ℝ) - 1) * stepSeq n (d + 2) - cumStepSeq n (d + 1)
    have hrNext : (lazyStep A x₀ d jk prev).r =
        lazyPrimalAux n (primalIter A x₀ y₀ y₀ ξ) (d + 2) := by
      rw [lazyPrimalAux_of_two_le _ (k := d + 2) (by omega)]
      change WithLp.toLp 2 (Function.update prev.r.ofLp jk (prev.r jk + cR * δ)) =
        lazyPrimalAux n (primalIter A x₀ y₀ y₀ ξ) (d + 1) +
          cR • (primalIter A x₀ y₀ y₀ ξ (d + 2) - primalIter A x₀ y₀ y₀ ξ (d + 1))
      rw [hdx_single, ← hr]
      ext j
      simp only [Function.update_apply, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
        Pi.smul_apply, PiLp.single_apply, smul_eq_mul]
      split_ifs with hj
      · subst hj; rfl
      · simp
    have htNext : (lazyStep A x₀ d jk prev).t =
        A.toEuclideanLin (primalIter A x₀ y₀ y₀ ξ (d + 2) - primalIter A x₀ y₀ y₀ ξ (d + 1)) := by
      rw [hdx_single]
      ext i
      exact (toEuclideanLin_single_apply A jk δ i).symm
    have hqNext : (lazyStep A x₀ d jk prev).q =
        A.toEuclideanLin (primalIter A x₀ y₀ y₀ ξ (d + 2)) := by
      have hsum_q : (lazyStep A x₀ d jk prev).q = prev.q + (lazyStep A x₀ d jk prev).t := by
        ext i
        change (if i ∈ colSupport A jk then prev.q i + δ * A i jk else prev.q i) =
          prev.q i + (if i ∈ colSupport A jk then δ * A i jk else 0)
        split_ifs <;> ring
      rw [hsum_q, hq, htNext, ← map_add, add_sub_cancel]
    have hsNext : (lazyStep A x₀ d jk prev).s =
        lazyDualAux A (primalIter A x₀ y₀ y₀ ξ) (d + 2) := by
      have hsum_s : (lazyStep A x₀ d jk prev).s = prev.s + cR • (lazyStep A x₀ d jk prev).t := by
        ext i
        change (if i ∈ colSupport A jk then prev.s i + cR * (δ * A i jk) else prev.s i) =
          prev.s i + cR * (if i ∈ colSupport A jk then δ * A i jk else 0)
        split_ifs <;> ring
      have hd2 : d + 2 - 1 = d + 1 := rfl
      rw [lazyDualAux_of_two_le A _ (k := d + 2) (by omega), hd2, hsum_s, hs, htNext]
    exact ⟨hpNext, hxNext, hrNext, hqNext, hsNext, fun _ ↦ htNext, fun _ ↦ ⟨rfl, hδ⟩⟩

/-- Component invariant identifying `(lazySINNLSIterate A x₀ ξ k).p` with `primalLinSlope`. -/
theorem lazySINNLSIterate_p_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) (hn : 2 ≤ n) (k : ℕ) :
    (lazySINNLSIterate A x₀ ξ k).p =
      primalLinSlope A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ k :=
  (lazySINNLSIterate_spec A x₀ ξ hn k).1

/-- Component invariant identifying `(lazySINNLSIterate A x₀ ξ k).x` with `primalIter`. -/
theorem lazySINNLSIterate_x_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) (hn : 2 ≤ n) (k : ℕ) :
    (lazySINNLSIterate A x₀ ξ k).x =
      primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ k :=
  (lazySINNLSIterate_spec A x₀ ξ hn k).2.1

/-- Component invariant identifying `(lazySINNLSIterate A x₀ ξ k).r` with `lazyPrimalAux`. -/
theorem lazySINNLSIterate_r_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) (hn : 2 ≤ n) (k : ℕ) :
    (lazySINNLSIterate A x₀ ξ k).r =
      lazyPrimalAux n (primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ) k :=
  (lazySINNLSIterate_spec A x₀ ξ hn k).2.2.1

/-- Component invariant identifying `(lazySINNLSIterate A x₀ ξ k).q` with `A x_k`. -/
theorem lazySINNLSIterate_q_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) (hn : 2 ≤ n) (k : ℕ) :
    (lazySINNLSIterate A x₀ ξ k).q =
      A.toEuclideanLin (primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ k) :=
  (lazySINNLSIterate_spec A x₀ ξ hn k).2.2.2.1

/-- Component invariant identifying `(lazySINNLSIterate A x₀ ξ k).s` with `lazyDualAux`. -/
theorem lazySINNLSIterate_s_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) (hn : 2 ≤ n) (k : ℕ) :
    (lazySINNLSIterate A x₀ ξ k).s =
      lazyDualAux A (primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ) k :=
  (lazySINNLSIterate_spec A x₀ ξ hn k).2.2.2.2.1

/-- Component invariant identifying `(lazySINNLSIterate A x₀ ξ k).t` with `A (x_k - x_{k-1})` for
all `k ≥ 1` (`n ≥ 2`). -/
theorem lazySINNLSIterate_t_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    (lazySINNLSIterate A x₀ ξ k).t =
      A.toEuclideanLin
        (primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ k -
          primalIter A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ (k - 1)) :=
  (lazySINNLSIterate_spec A x₀ ξ hn k).2.2.2.2.2.1 hk

/-- Sparse single-column representation
`(lazySINNLSIterate A x₀ ξ k).t = prevStepDelta • A_{:prevCoord}` for all `k ≥ 2` (`n ≥ 2`). -/
theorem lazySINNLSIterate_t_eq_smul_colVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) (hn : 2 ≤ n) {k : ℕ} (hk : 2 ≤ k) :
    (lazySINNLSIterate A x₀ ξ k).t =
      (lazySINNLSIterate A x₀ ξ k).prevStepDelta •
        colVec A (lazySINNLSIterate A x₀ ξ k).prevCoord := by
  obtain ⟨hpc, hpd⟩ := (lazySINNLSIterate_spec A x₀ ξ hn k).2.2.2.2.2.2 hk
  rw [lazySINNLSIterate_t_eq A x₀ ξ hn (by omega),
    primalIter_sub_eq_single A x₀ _ _ ξ hk, toEuclideanLin_single, hpc, hpd]

/-- Exact pathwise equivalence between Lazy SI-NNLS+ (`lazySINNLSOutput`) and the conceptual
averaged primal iterate (`primalAvg`) for all `n ≥ 2`, initial points `x₀`, horizons `K : ℕ`, and
coordinate trajectories `ξ : ℕ → Fin n`. -/
theorem lazySINNLSOutput_eq_primalAvg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Fin n) (hn : 2 ≤ n) (K : ℕ) :
    lazySINNLSOutput A x₀ ξ K =
      primalAvg A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · rw [lazySINNLSOutput_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hK.ne' h),
      lazySINNLSIterate_x_eq A x₀ ξ hn K, lazySINNLSIterate_r_eq A x₀ ξ hn K,
      primalAvg_eq_primalIter_add_lazyPrimalAux A x₀ _ _ ξ hn hK]

/-- `lazySINNLSOutput` at horizon `K` depends only on coordinates `0, ..., K` (`n ≥ 2`). -/
theorem dependsOnPrefix_lazySINNLSOutput {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n) (K : ℕ) :
    DependsOnPrefix (K + 1) (fun ξ ↦ lazySINNLSOutput A x₀ ξ K) := by
  have heq : (fun ξ ↦ lazySINNLSOutput A x₀ ξ K) =
      fun ξ ↦ primalAvg A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ K :=
    funext fun ξ ↦ lazySINNLSOutput_eq_primalAvg A x₀ ξ hn K
  rw [heq]
  exact dependsOnPrefix_primalAvg A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) K

/-- Arithmetic-operation count for the initialization phase of Lazy SI-NNLS+ (computing squared
column norms, `q_0 = A x_0`, and the full-vector `k = 1` pass `p_1`, `x_1`, `t_1`, `q_1`). -/
noncomputable def lazyInitOps {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  4 * matrixNNZ A + 6 * n

lemma lazyInitOps_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    lazyInitOps A = 4 * matrixNNZ A + 6 * n := by rfl

/-- Per-iteration arithmetic-operation count of Lazy SI-NNLS+ at step `k` along trajectory `ξ`
(zero at `k < 2` since `k = 1` is accounted for in `lazyInitOps`, and `8 * colNNZ A (ξ k) + 16` for
`k ≥ 2`). -/
noncomputable def lazyIterOps {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Fin n)
    (k : ℕ) : ℕ :=
  if 2 ≤ k then 8 * colNNZ A (ξ k) + 16 else 0

lemma lazyIterOps_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Fin n) (k : ℕ) :
    lazyIterOps A ξ k = if 2 ≤ k then 8 * colNNZ A (ξ k) + 16 else 0 := by rfl

/-- Arithmetic-operation count for reconstructing the output vector `x_K + A_K⁻¹ • r_K`. -/
def lazyReconOps (n : ℕ) : ℕ := 2 * n

lemma lazyReconOps_def (n : ℕ) : lazyReconOps n = 2 * n := by rfl

/-- Total arithmetic-operation count of running Lazy SI-NNLS+ for `K` iterations along coordinate
trajectory `ξ`. -/
noncomputable def lazyTotalOps {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Fin n)
    (K : ℕ) : ℕ :=
  if K = 0 then 0 else lazyInitOps A + (∑ k ∈ Finset.Icc 1 K, lazyIterOps A ξ k) + lazyReconOps n

lemma lazyTotalOps_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Fin n) (K : ℕ) :
    lazyTotalOps A ξ K =
      if K = 0 then 0
      else lazyInitOps A + (∑ k ∈ Finset.Icc 1 K, lazyIterOps A ξ k) + lazyReconOps n := by rfl

@[simp, grind =]
theorem lazyTotalOps_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Fin n) :
    lazyTotalOps A ξ 0 = 0 := by simp [lazyTotalOps_def]

/-- `lazyTotalOps A · K` (cast to `ℝ`) depends only on the finite coordinate prefix `0, ..., K`. -/
theorem dependsOnPrefix_lazyTotalOps {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (K : ℕ) :
    DependsOnPrefix (K + 1) (fun ξ ↦ (lazyTotalOps A ξ K : ℝ)) := by
  refine DependsOnPrefix.comp Nat.cast ?_
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [dependsOnPrefix_iff]; intro _ _ _; simp
  · have hK0 : K ≠ 0 := hK.ne'
    have hsum : DependsOnPrefix (K + 1) (fun ξ ↦ ∑ k ∈ Finset.Icc 1 K, lazyIterOps A ξ k) :=
      DependsOnPrefix.finset_sum _ fun k hk ↦ by
        have hk_lt : k < K + 1 := by rw [Finset.mem_Icc] at hk; omega
        exact (dependsOnPrefix_eval hk_lt).comp
          (fun j ↦ if 2 ≤ k then 8 * colNNZ A j + 16 else 0)
    have hall := ((dependsOnPrefix_const (K + 1) (lazyInitOps A)).add hsum).add
      (dependsOnPrefix_const (K + 1) (lazyReconOps n))
    rw [dependsOnPrefix_iff] at hall ⊢
    intro ξ₁ ξ₂ h
    have hs := hall ξ₁ ξ₂ h
    simp only [lazyTotalOps_def, hK0, ↓reduceIte]
    exact hs

private lemma integral_finset_sum_of_dependsOnPrefix {n k : ℕ} [NeZero n] {ι : Type*}
    (s : Finset ι) {f : ι → (ℕ → Fin n) → ℝ}
    (hf : ∀ i ∈ s, DependsOnPrefix k (f i)) :
    ∫ ξ, (∑ i ∈ s, f i ξ) ∂(iidCoordMeasure n) =
      ∑ i ∈ s, ∫ ξ, f i ξ ∂(iidCoordMeasure n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)).integrable
        (DependsOnPrefix.finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).integrable,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Expected single-step arithmetic-operation bound for Lazy SI-NNLS+ at step `k ≥ 2`:
`𝔼[lazyIterOps A ξ k] ≤ 24 * matrixNNZ A / n`. -/
theorem integral_lazyIterOps_le {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {k : ℕ} (hk : 2 ≤ k) :
    ∫ ξ, (lazyIterOps A ξ k : ℝ) ∂(iidCoordMeasure n) ≤
      24 * (matrixNNZ A : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnnz : (n : ℝ) ≤ (matrixNNZ A : ℝ) := Nat.cast_le.mpr hA.le_matrixNNZ
  have hpt : (fun ξ ↦ (lazyIterOps A ξ k : ℝ)) =
      fun ξ ↦ 8 * (colNNZ A (ξ k) : ℝ) + 16 := by
    ext ξ; simp [lazyIterOps_def, hk]
  have hdep_col : DependsOnPrefix (k + 1) (fun ξ ↦ 8 * (colNNZ A (ξ k) : ℝ)) :=
    (dependsOnPrefix_eval (Nat.lt_succ_self k)).comp (fun j ↦ 8 * (colNNZ A j : ℝ))
  rw [hpt, integral_add hdep_col.integrable (dependsOnPrefix_const (k + 1) (16 : ℝ)).integrable,
    integral_const_mul, integral_colNNZ_eval, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have h16 : (16 : ℝ) ≤ 16 * (matrixNNZ A : ℝ) / (n : ℝ) :=
    (le_div_iff₀ hn_pos).mpr (by linarith)
  linarith [show 8 * ((matrixNNZ A : ℝ) / (n : ℝ)) + 16 * (matrixNNZ A : ℝ) / (n : ℝ) =
      24 * (matrixNNZ A : ℝ) / (n : ℝ) by ring]

/-- Expected cumulative arithmetic-operation bound for Lazy SI-NNLS+ over `K ≥ 1` iterations:
`𝔼[lazyTotalOps A ξ K] ≤ 12 * matrixNNZ A + 24 * matrixNNZ A * K / n`. -/
theorem integral_lazyTotalOps_le {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) {K : ℕ} (hK : 1 ≤ K) :
    ∫ ξ, (lazyTotalOps A ξ K : ℝ) ∂(iidCoordMeasure n) ≤
      12 * (matrixNNZ A : ℝ) + 24 * (matrixNNZ A : ℝ) * (K : ℝ) / (n : ℝ) := by
  have hK0 : K ≠ 0 := by omega
  have hnnz : (n : ℝ) ≤ (matrixNNZ A : ℝ) := Nat.cast_le.mpr hA.le_matrixNNZ
  have hpt : (fun ξ ↦ (lazyTotalOps A ξ K : ℝ)) =
      fun ξ ↦ ((lazyInitOps A + lazyReconOps n : ℕ) : ℝ) +
        ∑ k ∈ Finset.Icc 1 K, (lazyIterOps A ξ k : ℝ) := by
    ext ξ
    simp only [lazyTotalOps_def, hK0, ↓reduceIte, Nat.cast_add, Nat.cast_sum]
    ring
  have hdep_k : ∀ k ∈ Finset.Icc 1 K, DependsOnPrefix (K + 1) (fun ξ ↦ (lazyIterOps A ξ k : ℝ)) :=
    fun k hk ↦ (dependsOnPrefix_eval (by rw [Finset.mem_Icc] at hk; omega)).comp
      (fun j ↦ ((if 2 ≤ k then 8 * colNNZ A j + 16 else 0 : ℕ) : ℝ))
  have hdep_sum : DependsOnPrefix (K + 1)
      (fun ξ ↦ ∑ k ∈ Finset.Icc 1 K, (lazyIterOps A ξ k : ℝ)) :=
    DependsOnPrefix.finset_sum _ hdep_k
  rw [hpt, integral_add (dependsOnPrefix_const (K + 1) _).integrable hdep_sum.integrable,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_finset_sum_of_dependsOnPrefix _ hdep_k]
  have hinit_le : ((lazyInitOps A + lazyReconOps n : ℕ) : ℝ) ≤ 12 * (matrixNNZ A : ℝ) := by
    rw [lazyInitOps_def, lazyReconOps_def]
    push_cast
    linarith
  have hsum_le : ∑ k ∈ Finset.Icc 1 K, ∫ ξ, (lazyIterOps A ξ k : ℝ) ∂(iidCoordMeasure n) ≤
      24 * (matrixNNZ A : ℝ) * (K : ℝ) / (n : ℝ) := by
    calc
      ∑ k ∈ Finset.Icc 1 K, ∫ ξ, (lazyIterOps A ξ k : ℝ) ∂(iidCoordMeasure n)
        ≤ ∑ _ ∈ Finset.Icc 1 K, (24 * (matrixNNZ A : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          rcases eq_or_lt_of_le hk.1 with rfl | hk2
          · have hzero : ∀ ξ, (lazyIterOps A ξ 1 : ℝ) = 0 := fun ξ ↦ by
              simp [lazyIterOps_def]
            simp_rw [hzero]
            rw [integral_zero]
            positivity
          · exact integral_lazyIterOps_le hA hk2
      _ = (K : ℝ) * (24 * (matrixNNZ A : ℝ) / (n : ℝ)) := by
          simp [Nat.card_Icc, show K + 1 - 1 = K by omega]
      _ = 24 * (matrixNNZ A : ℝ) * (K : ℝ) / (n : ℝ) := by ring
  linarith

private lemma one_lt_log_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hexp_lt : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hexp_lt

/-- End-to-end warm-started Lazy SI-NNLS+ guarantee under `φ_0(x⋆) ≤ |f(x⋆)|` (`n ≥ 4`, `ε > 0`):
at `K = ⌈(5 / 2) n log n + 6 n / √ε⌉`, `lazySINNLSOutput A x₀ ξ K ∈ nonnegOrthantSet n` for every
trajectory `ξ`, the expected primal optimality gap is at most `ε |f(x⋆)|`, and the expected total
number of arithmetic operations is at most `180 * matrixNNZ A * (log n + 1 / √ε)`. -/
theorem lazySINNLS_expected_primal_and_ops_of_phiZero_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {xStar : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hA : IsNNLSPlusMatrix A) (hxStar : IsScaledNNLSOpt A xStar) (hn : 4 ≤ n) (hε : 0 < ε)
    (hphi : phiZero A x₀ xStar ≤ |scaledObj A xStar|) :
    let K := Nat.ceil ((5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 6 * (n : ℝ) / Real.sqrt ε)
    (∀ ξ, lazySINNLSOutput A x₀ ξ K ∈ nonnegOrthantSet n) ∧
      (∫ ξ, (scaledObj A (lazySINNLSOutput A x₀ ξ K) - scaledObj A xStar)
          ∂(iidCoordMeasure n) ≤ ε * |scaledObj A xStar|) ∧
      (∫ ξ, (lazyTotalOps A ξ K : ℝ) ∂(iidCoordMeasure n) ≤
        180 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + 1 / Real.sqrt ε)) := by
  have : NeZero n := ⟨by omega⟩
  set T := (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 6 * (n : ℝ) / Real.sqrt ε
  set K := Nat.ceil T
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : 1 < Real.log (n : ℝ) := one_lt_log_of_four_le hn
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hT_le : T ≤ (K : ℝ) := Nat.le_ceil T
  have hK2 : 2 ≤ K := two_le_of_iteration_bound hn hε hT_le
  have heq : ∀ ξ, lazySINNLSOutput A x₀ ξ K =
      primalAvg A x₀ (A.toEuclideanLin x₀) (A.toEuclideanLin x₀) ξ K :=
    fun ξ ↦ lazySINNLSOutput_eq_primalAvg A x₀ ξ (by omega) K
  refine ⟨fun ξ ↦ ?_, ?_, ?_⟩
  · rw [heq ξ]
    exact optBox_subset_nonnegOrthantSet A
      (primalAvg_mem_optBox A x₀ _ _ ξ (by omega) (k := K) (by omega))
  · simp_rw [heq]
    exact integral_scaledObj_primalAvg_sub_le_mul_abs_of_phiZero_le x₀ hA hxStar hn hε rfl rfl
      hphi hT_le
  · have hK_lt : (K : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one hT_pos.le).le
    have hops := integral_lazyTotalOps_le hA (K := K) (by omega)
    have hdiv_le : 24 * (matrixNNZ A : ℝ) * (K : ℝ) / (n : ℝ) ≤
        (matrixNNZ A : ℝ) * (60 * Real.log (n : ℝ) + 144 * (1 / Real.sqrt ε) + 24 / (n : ℝ)) := by
      have h1 : 24 * (matrixNNZ A : ℝ) * (K : ℝ) / (n : ℝ) ≤
          24 * (matrixNNZ A : ℝ) * (T + 1) / (n : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK_lt (by positivity)) hn_pos.le
      have h2 : 24 * (matrixNNZ A : ℝ) * (T + 1) / (n : ℝ) =
          (matrixNNZ A : ℝ) *
            (60 * Real.log (n : ℝ) + 144 * (1 / Real.sqrt ε) + 24 / (n : ℝ)) := by
        dsimp only [T]; field_simp [hn_pos.ne']; ring
      exact h1.trans_eq h2
    have hinv_n : 24 / (n : ℝ) ≤ 6 := (div_le_iff₀ hn_pos).mpr (by linarith)
    have hinv_eps_nn : 0 ≤ 1 / Real.sqrt ε := by positivity
    have hnnz_nn : 0 ≤ (matrixNNZ A : ℝ) := Nat.cast_nonneg _
    have hscalar : 12 + (60 * Real.log (n : ℝ) + 144 * (1 / Real.sqrt ε) + 24 / (n : ℝ)) ≤
        180 * (Real.log (n : ℝ) + 1 / Real.sqrt ε) := by linarith
    calc
      ∫ ξ, (lazyTotalOps A ξ K : ℝ) ∂(iidCoordMeasure n)
        ≤ 12 * (matrixNNZ A : ℝ) +
            (matrixNNZ A : ℝ) *
              (60 * Real.log (n : ℝ) + 144 * (1 / Real.sqrt ε) + 24 / (n : ℝ)) := by linarith
      _ = (matrixNNZ A : ℝ) *
            (12 + (60 * Real.log (n : ℝ) + 144 * (1 / Real.sqrt ε) + 24 / (n : ℝ))) := by ring
      _ ≤ (matrixNNZ A : ℝ) * (180 * (Real.log (n : ℝ) + 1 / Real.sqrt ε)) :=
          mul_le_mul_of_nonneg_left hscalar hnnz_nn
      _ = 180 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + 1 / Real.sqrt ε) := by ring

/-- Unconditional Lazy SI-NNLS+ primal error and sparse arithmetic-complexity guarantee initialized
at `x₀ = 0` (`n ≥ 4`, `ε > 0`): at `K = ⌈(5 / 2) n log n + 6 n / √ε⌉`,
1. `lazySINNLSOutput A 0 ξ K ∈ nonnegOrthantSet n` for every trajectory `ξ`,
2. `𝔼[f(x̃_K) - f(x⋆)] ≤ ε |f(x⋆)|`, and
3. `𝔼[lazyTotalOps A ξ K] ≤ 180 * matrixNNZ A * (log n + 1 / √ε)`. -/
theorem lazySINNLS_expected_primal_and_ops {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hA : IsNNLSPlusMatrix A)
    (hxStar : IsScaledNNLSOpt A xStar) (hn : 4 ≤ n) (hε : 0 < ε) :
    let K := Nat.ceil ((5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 6 * (n : ℝ) / Real.sqrt ε)
    (∀ ξ, lazySINNLSOutput A 0 ξ K ∈ nonnegOrthantSet n) ∧
      (∫ ξ, (scaledObj A (lazySINNLSOutput A 0 ξ K) - scaledObj A xStar)
          ∂(iidCoordMeasure n) ≤ ε * |scaledObj A xStar|) ∧
      (∫ ξ, (lazyTotalOps A ξ K : ℝ) ∂(iidCoordMeasure n) ≤
        180 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + 1 / Real.sqrt ε)) :=
  lazySINNLS_expected_primal_and_ops_of_phiZero_le 0 hA hxStar hn hε
    (phiZero_zero_le_abs_scaledObj hA hxStar)

/-- Unconditional Lazy SI-NNLS+ gradient-gap and sparse arithmetic-complexity guarantee initialized
at `x₀ = 0` (`n ≥ 4`, `ε > 0`): at `K = ⌈(5 / 2) n log n + 6 √2 n / √ε⌉`,
1. `lazySINNLSOutput A 0 ξ K ∈ nonnegOrthantSet n` for every trajectory `ξ`,
2. `𝔼[⟪∇f(x̃_K), x̃_K - x⋆⟫_ℝ] ≤ ε |f(x⋆)|`, and
3. `𝔼[lazyTotalOps A ξ K] ≤ 216 * matrixNNZ A * (log n + 1 / √ε)`. -/
theorem lazySINNLS_expected_gradGap_and_ops {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hA : IsNNLSPlusMatrix A)
    (hxStar : IsScaledNNLSOpt A xStar) (hn : 4 ≤ n) (hε : 0 < ε) :
    let K := Nat.ceil
      ((5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) +
        6 * Real.sqrt 2 * (n : ℝ) / Real.sqrt ε)
    (∀ ξ, lazySINNLSOutput A 0 ξ K ∈ nonnegOrthantSet n) ∧
      (∫ ξ, ⟪scaledGrad A (lazySINNLSOutput A 0 ξ K),
          lazySINNLSOutput A 0 ξ K - xStar⟫_ℝ ∂(iidCoordMeasure n) ≤
        ε * |scaledObj A xStar|) ∧
      (∫ ξ, (lazyTotalOps A ξ K : ℝ) ∂(iidCoordMeasure n) ≤
        216 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + 1 / Real.sqrt ε)) := by
  have : NeZero n := ⟨by omega⟩
  set T := (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) +
    6 * Real.sqrt 2 * (n : ℝ) / Real.sqrt ε
  set K := Nat.ceil T
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : 1 < Real.log (n : ℝ) := one_lt_log_of_four_le hn
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hT_le : T ≤ (K : ℝ) := Nat.le_ceil T
  have ⟨hfeas, hgrad⟩ := integral_inner_scaledGrad_primalAvg_zero_sub_le_mul_abs hA hxStar hn hε
    (K := K) hT_le
  have heq : ∀ ξ, lazySINNLSOutput A 0 ξ K = primalAvg A 0 0 0 ξ K := fun ξ ↦ by
    simpa [map_zero] using lazySINNLSOutput_eq_primalAvg A 0 ξ (by omega) K
  refine ⟨fun ξ ↦ by rw [heq ξ]; exact hfeas ξ, by simp_rw [heq]; exact hgrad, ?_⟩
  have hK2 : 2 ≤ K := two_le_of_log_bound hn (by
    have hpos2 : 0 < 6 * Real.sqrt 2 * (n : ℝ) / Real.sqrt ε := by positivity
    dsimp only [T] at hT_le; linarith)
  have hK_lt : (K : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one hT_pos.le).le
  have hops := integral_lazyTotalOps_le hA (K := K) (by omega)
  have hdiv_le : 24 * (matrixNNZ A : ℝ) * (K : ℝ) / (n : ℝ) ≤
      (matrixNNZ A : ℝ) *
        (60 * Real.log (n : ℝ) + 144 * Real.sqrt 2 * (1 / Real.sqrt ε) + 24 / (n : ℝ)) := by
    have h1 : 24 * (matrixNNZ A : ℝ) * (K : ℝ) / (n : ℝ) ≤
        24 * (matrixNNZ A : ℝ) * (T + 1) / (n : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hK_lt (by positivity)) hn_pos.le
    have h2 : 24 * (matrixNNZ A : ℝ) * (T + 1) / (n : ℝ) =
        (matrixNNZ A : ℝ) *
          (60 * Real.log (n : ℝ) + 144 * Real.sqrt 2 * (1 / Real.sqrt ε) + 24 / (n : ℝ)) := by
      dsimp only [T]; field_simp [hn_pos.ne']; ring
    exact h1.trans_eq h2
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinv_n : 24 / (n : ℝ) ≤ 6 := (div_le_iff₀ hn_pos).mpr (by linarith)
  have hinv_eps_nn : 0 ≤ 1 / Real.sqrt ε := by positivity
  have h144 : 144 * Real.sqrt 2 * (1 / Real.sqrt ε) ≤ 216 * (1 / Real.sqrt ε) :=
    mul_le_mul_of_nonneg_right (by linarith) hinv_eps_nn
  have hnnz_nn : 0 ≤ (matrixNNZ A : ℝ) := Nat.cast_nonneg _
  have hscalar : 12 + (60 * Real.log (n : ℝ) + 144 * Real.sqrt 2 * (1 / Real.sqrt ε) +
        24 / (n : ℝ)) ≤
      216 * (Real.log (n : ℝ) + 1 / Real.sqrt ε) := by linarith
  calc
    ∫ ξ, (lazyTotalOps A ξ K : ℝ) ∂(iidCoordMeasure n)
      ≤ 12 * (matrixNNZ A : ℝ) +
          (matrixNNZ A : ℝ) *
            (60 * Real.log (n : ℝ) + 144 * Real.sqrt 2 * (1 / Real.sqrt ε) + 24 / (n : ℝ)) := by
        linarith
    _ = (matrixNNZ A : ℝ) * (12 + (60 * Real.log (n : ℝ) +
          144 * Real.sqrt 2 * (1 / Real.sqrt ε) + 24 / (n : ℝ))) := by ring
    _ ≤ (matrixNNZ A : ℝ) * (216 * (Real.log (n : ℝ) + 1 / Real.sqrt ε)) :=
        mul_le_mul_of_nonneg_left hscalar hnnz_nn
    _ = 216 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + 1 / Real.sqrt ε) := by ring

/-- General positive-`c` Lazy SI-NNLS+ gradient-gap and sparse arithmetic-complexity guarantee for
`quadNNLSObj A c` (`n ≥ 4`, `ε > 0`, `∀ j, 0 < c j`): running Lazy SI-NNLS+ on `rescaleCols A c`
for `K = ⌈(5 / 2) n log n + 6 √2 n / √ε⌉` iterations and applying `unscaleVec c` returns
`x̃_K ∈ nonnegOrthantSet n` satisfying `𝔼[⟪∇f̄(x̃_K), x̃_K - x⋆⟫_ℝ] ≤ ε |f̄(x⋆)|` with expected
sparse operations (including `n` final coordinate divisions) at most
`217 * matrixNNZ A * (log n + 1 / √ε)`. -/
theorem lazySINNLS_quadNNLSObj_gradGap_and_ops {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {c xStar : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hA : IsNNLSPlusMatrix A)
    (hc : ∀ j, 0 < c j) (hxStar_nn : xStar ∈ nonnegOrthantSet n)
    (hxStar_min : ∀ x ∈ nonnegOrthantSet n, quadNNLSObj A c xStar ≤ quadNNLSObj A c x)
    (hn : 4 ≤ n) (hε : 0 < ε) :
    let K := Nat.ceil
      ((5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) +
        6 * Real.sqrt 2 * (n : ℝ) / Real.sqrt ε)
    let out := fun ξ ↦ unscaleVec c (lazySINNLSOutput (rescaleCols A c) 0 ξ K)
    (∀ ξ, out ξ ∈ nonnegOrthantSet n) ∧
      (∫ ξ, ⟪quadNNLSGrad A c (out ξ), out ξ - xStar⟫_ℝ ∂(iidCoordMeasure n) ≤
        ε * |quadNNLSObj A c xStar|) ∧
      (∫ ξ, ((lazyTotalOps (rescaleCols A c) ξ K + n : ℕ) : ℝ) ∂(iidCoordMeasure n) ≤
        217 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + 1 / Real.sqrt ε)) := by
  have : NeZero n := ⟨by omega⟩
  have hAc : IsNNLSPlusMatrix (rescaleCols A c) := hA.rescaleCols hc
  have hxStar_scaled : IsScaledNNLSOpt (rescaleCols A c) (rescaleVec c xStar) :=
    (isScaledNNLSOpt_rescaleCols_iff A hc).mpr ⟨hxStar_nn, hxStar_min⟩
  obtain ⟨hfeas, hgrad, hops⟩ := lazySINNLS_expected_gradGap_and_ops hAc hxStar_scaled hn hε
  set K := Nat.ceil ((5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) +
    6 * Real.sqrt 2 * (n : ℝ) / Real.sqrt ε)
  refine ⟨fun ξ ↦ unscaleVec_mem_nonnegOrthantSet hc (hfeas ξ), ?_, ?_⟩
  · simp_rw [inner_quadNNLSGrad_unscaleVec_sub A hc _ xStar,
      ← scaledObj_rescaleCols_rescaleVec A hc xStar]
    exact hgrad
  · have hint : Integrable (fun ξ ↦ (lazyTotalOps (rescaleCols A c) ξ K : ℝ))
        (iidCoordMeasure n) :=
      (dependsOnPrefix_lazyTotalOps (rescaleCols A c) K).integrable
    simp_rw [Nat.cast_add]
    rw [integral_add hint (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    rw [matrixNNZ_rescaleCols A hc] at hops
    have hnnz : (n : ℝ) ≤ (matrixNNZ A : ℝ) := Nat.cast_le.mpr hA.le_matrixNNZ
    have hlog : 1 < Real.log (n : ℝ) := one_lt_log_of_four_le hn
    have hinv_nn : 0 ≤ 1 / Real.sqrt ε := by positivity
    have hn_le : (n : ℝ) ≤ (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + 1 / Real.sqrt ε) :=
      hnnz.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)))
    linarith

end LazyAlgorithmAndComplexity

/-! ### Source-discrepancy witnesses for pseudocode initializations -/

section InitializationWitnesses

/-- Concrete witness on `m = n = 4`, `A = 1` (`IsNondegenerateNNMatrix A`), and `x₀ = 0 ∈ optBox A`
showing that evaluating the `k ≥ 2` recursive averaging display
`A_k⁻¹ • (A_{k-1} • x̃_{k-1} + a_k • (n • x_k - (n - 1) • x_{k-1}))` at `k = 1` yields `4 • x_1`,
which is strictly unequal to `primalAvg A 0 0 0 ξ 1 = x_1`. -/
theorem not_alg1_line105_at_one_eq_primalAvg (ξ : ℕ → Fin 4) :
    let A : Matrix (Fin 4) (Fin 4) ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 4) := 0
    let y₀ : EuclideanSpace ℝ (Fin 4) := 0
    let yBar₀ : EuclideanSpace ℝ (Fin 4) := 0
    let x₁ := primalIter A x₀ y₀ yBar₀ ξ 1
    let alg1AtOne :=
      (cumStepSeq 4 1)⁻¹ •
        (cumStepSeq 4 0 • primalAvg A x₀ y₀ yBar₀ ξ 0 +
          stepSeq 4 1 • ((4 : ℝ) • x₁ - ((4 : ℝ) - 1) • x₀))
    4 ≤ (4 : ℕ) ∧ IsNondegenerateNNMatrix A ∧ x₀ ∈ optBox A ∧
      y₀ = A.toEuclideanLin x₀ ∧ yBar₀ = y₀ ∧
      alg1AtOne = (4 : ℝ) • x₁ ∧
      primalAvg A x₀ y₀ yBar₀ ξ 1 = x₁ ∧
      alg1AtOne ≠ primalAvg A x₀ y₀ yBar₀ ξ 1 := by
  intro A x₀ y₀ yBar₀ x₁ alg1AtOne
  have hA_nd : IsNondegenerateNNMatrix A := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ⟨i, by simp [A]⟩, fun j ↦ ⟨j, by simp [A]⟩⟩
    by_cases hij : i = j <;> simp [A, hij]
  have hcol0 : colNormSq A 0 = 1 := by
    rw [colNormSq_eq_sum]
    simp [A, Matrix.one_apply]
  have ha1_pos : 0 < stepSeq 4 1 := stepSeq_pos (by decide) le_rfl
  have ha1_le_one : stepSeq 4 1 ≤ 1 := by
    rw [stepSeq_one_eq]
    have hsqrt2_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    push_cast
    rw [hsqrt4]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hx1_zero : x₁ 0 = stepSeq 4 1 := by
    dsimp only [x₁, x₀, y₀, yBar₀]
    rw [primalIter_apply_of_one_le A 0 0 0 ξ le_rfl 0, hcol0, primalLinSlope_one]
    simp only [map_zero, zero_sub, WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_smul,
      Pi.smul_apply, WithLp.ofLp_neg, Pi.neg_apply, onesVec_apply, smul_eq_mul, inv_one, one_mul,
      mul_neg, mul_one, sub_neg_eq_add, zero_add]
    rw [min_eq_left ha1_le_one, max_eq_right ha1_pos.le]
  have halg1 : alg1AtOne = (4 : ℝ) • x₁ := by
    dsimp only [alg1AtOne, x₀]
    have hA1 : cumStepSeq 4 1 = stepSeq 4 1 := by rw [cumStepSeq_one, ← stepSeq_one]
    rw [cumStepSeq_zero, zero_smul, zero_add, smul_zero, sub_zero, hA1, smul_smul,
      inv_mul_cancel₀ ha1_pos.ne', one_smul]
  have havg1 : primalAvg A x₀ y₀ yBar₀ ξ 1 = x₁ := primalAvg_one A x₀ y₀ yBar₀ ξ
  refine ⟨by decide, hA_nd, zero_mem_optBox A, (map_zero _).symm, rfl, halg1, havg1, ?_⟩
  rw [halg1, havg1]
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) heq
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hx1_zero] at h0
  linarith

/-- For every dimension `n ≥ 4`, the literal initialization scalars `a₁_lit = 1 / (n - 1)` and
`a₂_lit = n / (n - 1)` satisfy `a₁_lit - (n - 1) * a₂_lit < 0` (violating `0 ≤ a_1^k` at `i = 1`)
and disagree with `stepSeq n 1` and `stepSeq n 2`. -/
theorem not_alg2_literal_init_valid {n : ℕ} (hn : 4 ≤ n) :
    let a₁_lit : ℝ := 1 / ((n : ℝ) - 1)
    let a₂_lit : ℝ := (n : ℝ) / ((n : ℝ) - 1)
    a₁_lit - ((n : ℝ) - 1) * a₂_lit < 0 ∧
      ¬ (0 ≤ a₁_lit - ((n : ℝ) - 1) * a₂_lit) ∧
      a₁_lit ≠ stepSeq n 1 ∧
      a₂_lit ≠ stepSeq n 2 := by
  intro a₁_lit a₂_lit
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have ha1_le : a₁_lit ≤ 1 / 3 := by
    dsimp only [a₁_lit]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hmul : ((n : ℝ) - 1) * a₂_lit = (n : ℝ) := mul_div_cancel₀ _ hn1_pos.ne'
  have hneg : a₁_lit - ((n : ℝ) - 1) * a₂_lit < 0 := by linarith
  have hsqrt2_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrtn_ge : 2 ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]; nlinarith
  have hdenom_gt : (n : ℝ) - 1 < Real.sqrt 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have ha : (n : ℝ) < Real.sqrt 2 * (n : ℝ) := lt_mul_of_one_lt_left hn_pos hsqrt2_gt
    have hb : (n : ℝ) * 2 ≤ (Real.sqrt 2 * (n : ℝ)) * Real.sqrt (n : ℝ) :=
      mul_le_mul ha.le hsqrtn_ge (by norm_num) (by positivity)
    linarith
  have ha1_gt : stepSeq n 1 < a₁_lit := by
    dsimp only [a₁_lit]
    rw [stepSeq_one_eq]
    exact one_div_lt_one_div_of_lt hn1_pos hdenom_gt
  have ha2_gt : stepSeq n 2 < a₂_lit := by
    have hstep1_lt_n : stepSeq n 1 < (n : ℝ) := by linarith
    dsimp only [a₂_lit]
    rw [stepSeq_two]
    exact div_lt_div_of_pos_right hstep1_lt_n hn1_pos
  exact ⟨hneg, not_le.mpr hneg, ha1_gt.ne', ha2_gt.ne'⟩

end InitializationWitnesses

end Papers.arxiv_2203_03808
