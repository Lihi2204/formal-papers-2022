module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Ashwin Sah, Mehtaab Sawhney,
   "Spencer's theorem in nearly input-sparsity time", arXiv:2206.04549 (v1),
   https://arxiv.org/abs/2206.04549. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.SelfBalancingWalk
public import Papers.arxiv_2206_04549.RandAlg

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Input-Sparsity Sparse Vector Balancing (`thm:sparse-coloring`)

This module formalizes Theorem A.1 (`thm:sparse-coloring`) of `arXiv:2206.04549v1` via the
self-balancing walk in `PaperLib.Combinatorics.Discrepancy.SelfBalancingWalk` under standard Lean
axioms:

1. **Algorithm construction (`sparseColoring`)**: wraps `Discrepancy.selfBalancingWalkPMF` on the
   column-normalized matrix $(A_{i, t} / \|A\|_{1 \to 2})$ (or returns a constant sign vector when
   $\|A\|_{1 \to 2} = 0$) in `RandAlg (Fin n → ℝ)` with operation budget `7 * matrixNnz A + 4 * n`.
2. **Input-sparsity operation budget (`sparseColoring_maxOps_le`)**: proves
   `(sparseColoring A).maxOps ≤ 7 * matrixNnz A + 4 * n`.
3. **High-probability discrepancy guarantee (`sparseColoring_prob_spec`,
   `sparseColoring_prob_log_spec`)**: proves that for all $m, n \in \mathbb{N}$ and any
   $A \in \mathbb{R}^{m \times n}$, with probability at least $99/100$, `sparseColoring A`
   outputs $v \in \{-1, 1\}^n$ satisfying
   $\|Av\|_\infty \le 4 \|A\|_{1\to 2}\sqrt{\log(400m + 4)\log(400n + 4)}$, and hence
   $\|Av\|_\infty \le 400 \|A\|_{1\to 2}\sqrt{(\log m)(\log n)}$ whenever $2 \le m$ and $2 \le n$
   (recording the $m \le 1$ / $n \le 1$ log-vanishing edge case in `Errata.lean` and
   `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2206_04549.sparseColoring`: input-sparsity sparse balancing `RandAlg`.
- `Papers.arxiv_2206_04549.sparseColoring_maxOps_le`: $7\,\mathrm{nnz}(A) + 4n$ budget bound.
- `Papers.arxiv_2206_04549.sparseColoring_prob_spec`: universal $\log(400m + 4)\log(400n + 4)$
  discrepancy bound with probability $\ge 99/100$.
- `Papers.arxiv_2206_04549.sparseColoring_prob_log_spec`: Theorem A.1 (`thm:sparse-coloring`)
  for $2 \le m, n$.
- `Papers.arxiv_2206_04549.sparseColoring_witnessMatrix_spec`: concrete non-vacuity witness on
  `witnessMatrix`.

## Source correspondence

`arXiv:2206.04549v1` (`main.tex`), Appendix A:
Theorem A.1 (`thm:sparse-coloring`, lines 720--723).

## Formalization Notes

Theorem A.1 (`thm:sparse-coloring`, `main.tex:720-723`) states
$\|A v\|_\infty \le C_{\mathrm{A.1}} \|A\|_{1 \to 2} \sqrt{(\log m)(\log n)}$ without restricting
$m, n \ge 2$; at $m = 1$, $\log m \cdot \log n = 0$ even when $n$ is arbitrarily large (as invoked
at `main.tex:727` whenever $m < n / (\log n)^2$), whereas for $A = \mathbf{1}_{1 \times n}$ with
odd $n \ge 3$, every $v \in \{\pm 1\}^n$ has $\|A v\|_\infty \ge 1 > 0$. `sparseColoring_prob_spec`
establishes the unrestricted $\sqrt{\log(400m + 4)\log(400n + 4)}$ bound and
`sparseColoring_prob_log_spec` deduces $400 \|A\|_{1 \to 2} \sqrt{(\log m)(\log n)}$ for
$m, n \ge 2$.
-/

public section

open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2206_04549

/-! ### Section 1: Input-Sparsity Sparse Vector Balancing (`thm:sparse-coloring`) -/

section SparseColoring

/-- **Algorithm for Theorem A.1 (`thm:sparse-coloring`)**: runs the online self-balancing walk on
the normalized columns $w_t(i) = A_{i, t} / \|A\|_{1 \to 2}$ when $0 < \|A\|_{1 \to 2}$ (and
outputs $\mathbf{1} \in \{\pm 1\}^n$ deterministically when $A = 0$), charging at most
`7 * matrixNnz A + 4 * n` arithmetic operations (scanning `A` to compute column norms plus one
self-balancing walk pass). -/
noncomputable def sparseColoring {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : RandAlg (Fin n → ℝ) :=
  let K : ℝ := maxColL2Norm A
  let dist : PMF (Fin n → ℝ) :=
    @ite (PMF (Fin n → ℝ)) (0 < K) (Classical.propDecidable _)
      (Discrepancy.selfBalancingWalkPMF m n (4 * Real.log (400 * n + 4))
        (fun t i ↦ A i t / K))
      (PMF.pure fun _ ↦ 1)
  ⟨dist, 7 * matrixNnz A + 4 * n⟩

/-- Definitional formula for `sparseColoring`. -/
lemma sparseColoring_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    [Decidable (0 < maxColL2Norm A)] :
    sparseColoring A =
      ⟨if 0 < maxColL2Norm A
       then Discrepancy.selfBalancingWalkPMF m n (4 * Real.log (400 * n + 4))
         (fun t i ↦ A i t / maxColL2Norm A)
       else PMF.pure fun _ ↦ 1, 7 * matrixNnz A + 4 * n⟩ := by
  dsimp only [sparseColoring]; congr!

/-- Worst-case operation count bound for `sparseColoring` (`≤ 7 * matrixNnz A + 4 * n`): the
operation budget scales linearly with $\mathrm{nnz}(A) + n$ with zero $m$ dependence. -/
theorem sparseColoring_maxOps_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (sparseColoring A).maxOps ≤ 7 * matrixNnz A + 4 * n :=
  le_rfl

/-- Link between `sparseColoring`'s operation budget and
`Discrepancy.selfBalancingWalkOps`. -/
theorem selfBalancingWalkOps_add_nnz_le_sparseColoring_maxOps {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Discrepancy.selfBalancingWalkOps Aᵀ + matrixNnz A ≤ (sparseColoring A).maxOps := by
  classical
  have h1 := Discrepancy.selfBalancingWalkOps_matrix_le A
  simp_rw [← colNnz_apply] at h1
  rw [← matrixNnz_def A] at h1
  change Discrepancy.selfBalancingWalkOps Aᵀ + matrixNnz A ≤ 7 * matrixNnz A + 4 * n
  omega

/-- Universal high-probability guarantee for `sparseColoring` valid for all dimensions
$m, n \in \mathbb{N}$: with probability at least $99/100$, outputs $v \in \{\pm 1\}^n$ satisfying
$\|A v\|_\infty \le 4 \|A\|_{1 \to 2} \sqrt{\log(400m + 4)\log(400n + 4)}$. -/
theorem sparseColoring_prob_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (99 / 100 : ℝ) ≤ (sparseColoring A).prob fun v ↦
      Discrepancy.IsSignVector v ∧
        vecLinfNorm (matVec A v) ≤
          4 * maxColL2Norm A * √(Real.log (400 * m + 4) * Real.log (400 * n + 4)) := by
  let K : ℝ := maxColL2Norm A
  have hK_nn : 0 ≤ K := maxColL2Norm_nonneg A
  have hlogm : 0 ≤ Real.log (400 * (m : ℝ) + 4) := by
    refine Real.log_nonneg ?_; linarith [show (0 : ℝ) ≤ 400 * (m : ℝ) by positivity]
  have hlogn : 0 ≤ Real.log (400 * (n : ℝ) + 4) := by
    refine Real.log_nonneg ?_; linarith [show (0 : ℝ) ≤ 400 * (n : ℝ) by positivity]
  rcases lt_or_eq_of_le hK_nn with hK_pos | hK_zero
  · have hdist : (sparseColoring A).dist =
        Discrepancy.selfBalancingWalkPMF m n
          (4 * Real.log (400 * n + 4)) (fun t i ↦ A i t / K) := by
      dsimp only [sparseColoring]; exact ite_eq_left_iff.mpr fun h ↦ absurd hK_pos h
    have hA_col : ∀ t : Fin n, ∑ i : Fin m, (A i t) ^ 2 ≤ K ^ 2 := fun t ↦ by
      have hle : colL2Norm A t ≤ K := colL2Norm_le_maxColL2Norm A t
      have hsq := pow_le_pow_left₀ (colL2Norm_nonneg A t) hle 2
      rw [colL2Norm_apply, Real.sq_sqrt (colL2NormSq_nonneg A t)] at hsq
      exact hsq
    have hsbw := Discrepancy.selfBalancingWalk_scaledMatrix_prob_ge A hK_pos hA_col
    have hrad_nn : 0 ≤ 4 * K * √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4)) :=
      by positivity
    have hset :
        {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
          ∀ i : Fin m, |(A *ᵥ v) i| ≤
            4 * K * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))} =
        {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
          vecLinfNorm (matVec A v) ≤
            4 * K * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))} := by
      ext v; refine and_congr_right fun _ ↦ ?_
      rw [vecLinfNorm_le_iff (matVec A v) hrad_nn]
      refine forall_congr' fun i ↦ ?_
      have hmv : (A *ᵥ v) i = matVec A v i := by
        rw [Matrix.mulVec, dotProduct, matVec_apply]
      rw [hmv]
    rw [RandAlg.prob_def, hdist, ← hset]
    exact hsbw
  · have hK0 : K = 0 := hK_zero.symm
    have hdist : (sparseColoring A).dist = PMF.pure fun _ ↦ 1 := by
      dsimp only [sparseColoring]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hK0.le)
    have hA0 : ∀ i : Fin m, ∀ j : Fin n, A i j = 0 := fun i j ↦ by
      have hcol0 : colL2Norm A j = 0 :=
        le_antisymm ((colL2Norm_le_maxColL2Norm A j).trans_eq hK0) (colL2Norm_nonneg A j)
      have hsq0 : ∑ r : Fin m, (A r j) ^ 2 = 0 := by
        have h := congrArg (fun x : ℝ ↦ x ^ 2) hcol0
        rw [colL2Norm_apply, Real.sq_sqrt (colL2NormSq_nonneg A j), zero_pow two_ne_zero] at h
        exact h
      exact sq_eq_zero_iff.mp (le_antisymm
        ((Finset.single_le_sum (f := fun r : Fin m ↦ (A r j) ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)).trans_eq hsq0) (sq_nonneg _))
    have hmv0 : matVec A (fun _ ↦ 1) = 0 := by ext i; simp [matVec_apply, hA0]
    have hgood : Discrepancy.IsSignVector (fun _ : Fin n ↦ (1 : ℝ)) ∧
        vecLinfNorm (matVec A (fun _ ↦ 1)) ≤
          4 * maxColL2Norm A * √(Real.log (400 * m + 4) * Real.log (400 * n + 4)) := by
      refine ⟨Discrepancy.isSignVector_const_one (Fin n), ?_⟩
      rw [hmv0, vecLinfNorm_zero, show maxColL2Norm A = 0 from hK0]
      positivity
    rw [RandAlg.prob_def, hdist, PMF.toOuterMeasure_pure_apply]
    simp [hgood]; norm_num

private lemma log_400_add_4_le_100_mul_log {k : ℕ} (hk : 2 ≤ k) :
    Real.log (400 * (k : ℝ) + 4) ≤ 100 * Real.log (k : ℝ) := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk100_ge : 400 * (k : ℝ) + 4 ≤ (k : ℝ) ^ 100 := by
    have hpow10 : (1024 : ℝ) ≤ (k : ℝ) ^ 10 := by
      calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (k : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hk_r 10
    have hpow89 : (1 : ℝ) ≤ (k : ℝ) ^ 89 := one_le_pow₀ (by linarith)
    have hpow99 : (1024 : ℝ) ≤ (k : ℝ) ^ 99 := by
      have h : (k : ℝ) ^ 99 = (k : ℝ) ^ 10 * (k : ℝ) ^ 89 := by ring
      nlinarith
    have hpow100 : 1024 * (k : ℝ) ≤ (k : ℝ) ^ 100 := by
      have h : (k : ℝ) ^ 100 = (k : ℝ) * (k : ℝ) ^ 99 := by ring
      nlinarith
    linarith
  calc Real.log (400 * (k : ℝ) + 4)
      ≤ Real.log ((k : ℝ) ^ 100) := Real.log_le_log (by positivity) hk100_ge
    _ = 100 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num

/-- **Theorem A.1 (`thm:sparse-coloring`, `main.tex:720-723`)**: for all $m, n \ge 2$ and any
$A \in \mathbb{R}^{m \times n}$, `sparseColoring A` runs in at most $7\,\mathrm{nnz}(A) + 4n$
operations and with probability at least $99/100$ outputs $v \in \{\pm 1\}^n$ such that
$\|Av\|_\infty \le 400\,\|A\|_{1 \to 2} \sqrt{(\log m)(\log n)}$. -/
theorem sparseColoring_prob_log_spec {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (sparseColoring A).maxOps ≤ 7 * matrixNnz A + 4 * n ∧
      (99 / 100 : ℝ) ≤ (sparseColoring A).prob fun v ↦
        Discrepancy.IsSignVector v ∧
          vecLinfNorm (matVec A v) ≤ 400 * maxColL2Norm A * √(Real.log m * Real.log n) := by
  refine ⟨sparseColoring_maxOps_le A, (sparseColoring_prob_spec A).trans (RandAlg.prob_mono _ ?_)⟩
  rintro v ⟨hv, hdisc⟩
  refine ⟨hv, hdisc.trans ?_⟩
  have hm_log : Real.log (400 * (m : ℝ) + 4) ≤ 100 * Real.log (m : ℝ) :=
    log_400_add_4_le_100_mul_log hm
  have hn_log : Real.log (400 * (n : ℝ) + 4) ≤ 100 * Real.log (n : ℝ) :=
    log_400_add_4_le_100_mul_log hn
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have h4m_nn : 0 ≤ Real.log (400 * (m : ℝ) + 4) := by
    refine Real.log_nonneg ?_; linarith [show (0 : ℝ) ≤ 400 * (m : ℝ) by positivity]
  have h4n_nn : 0 ≤ Real.log (400 * (n : ℝ) + 4) := by
    refine Real.log_nonneg ?_; linarith [show (0 : ℝ) ≤ 400 * (n : ℝ) by positivity]
  have hprod : Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4) ≤
      100 ^ 2 * (Real.log (m : ℝ) * Real.log (n : ℝ)) :=
    (mul_le_mul hm_log hn_log h4n_nn (by positivity)).trans_eq (by ring)
  have hsqrt : √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4)) ≤
      100 * √(Real.log (m : ℝ) * Real.log (n : ℝ)) := by
    calc √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4))
        ≤ √(100 ^ 2 * (Real.log (m : ℝ) * Real.log (n : ℝ))) := Real.sqrt_le_sqrt hprod
      _ = √((100 : ℝ) ^ 2) * √(Real.log (m : ℝ) * Real.log (n : ℝ)) :=
          Real.sqrt_mul (by norm_num) _
      _ = 100 * √(Real.log (m : ℝ) * Real.log (n : ℝ)) := by rw [Real.sqrt_sq (by norm_num)]
  calc 4 * maxColL2Norm A * √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4))
      ≤ 4 * maxColL2Norm A * (100 * √(Real.log (m : ℝ) * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt (mul_nonneg (by norm_num) (maxColL2Norm_nonneg A))
    _ = 400 * maxColL2Norm A * √(Real.log (m : ℝ) * Real.log (n : ℝ)) := by ring

/-- Concrete non-vacuity witness instantiating `sparseColoring_prob_log_spec` on `witnessMatrix`.
-/
theorem sparseColoring_witnessMatrix_spec :
    (sparseColoring witnessMatrix).maxOps ≤ 40 ∧
      (99 / 100 : ℝ) ≤ (sparseColoring witnessMatrix).prob fun v ↦
        Discrepancy.IsSignVector v ∧
          vecLinfNorm (matVec witnessMatrix v) ≤ 400 * √2 * √(Real.log 2 * Real.log 3) := by
  have h := sparseColoring_prob_log_spec (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) witnessMatrix
  rw [matrixNnz_witnessMatrix, maxColL2Norm_witnessMatrix] at h
  simpa using h

end SparseColoring

attribute [nolint defsWithUnderscore] sparseColoring

end Papers.arxiv_2206_04549
