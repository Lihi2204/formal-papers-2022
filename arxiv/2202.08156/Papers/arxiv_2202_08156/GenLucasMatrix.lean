module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalika Prasad, Hrishikesh Mahato, Munesh
   Kumari, "A novel public key cryptography based on generalized Lucas matrices",
   arXiv:2202.08156 (v1), https://arxiv.org/abs/2202.08156, DOI:
   https://doi.org/10.22049/CCO.2024.28022.1419. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ZPow
public import Papers.arxiv_2202_08156.GenFibonacciMatrix

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Lucas Sequences and Generalized Lucas Matrices

This module formalizes Section 3.2 of Kalika Prasad, Hrishikesh Mahato, and Munesh Kumari,
*A novel public key cryptography based on generalized Lucas matrices*
(`5thLucasCryptography.tex`, `arXiv:2202.08156v1`), defining the
two-sided generalized Lucas sequence $\{l_{k,n}\}_{n \in \mathbb{Z}}$ of order $k \ge 2$ via
traces of generalized Fibonacci matrices and developing the generalized Lucas matrices
$L_k^{(n)} = \mathrm{GLM}(k, n)$.

## Main declarations

- **Generalized Lucas sequence**: `Papers.arxiv_2202_08156.genLucas`,
  `Papers.arxiv_2202_08156.genLucas_def`, `Papers.arxiv_2202_08156.genLucas_eq_trace`,
  `Papers.arxiv_2202_08156.genLucas_add`,
  `Papers.arxiv_2202_08156.genLucas_eq_double_sum`,
  `Papers.arxiv_2202_08156.genLucas_eq_weighted_sum`,
  `Papers.arxiv_2202_08156.genLucas_zero`,
  `Papers.arxiv_2202_08156.genLucas_pos_lt`,
  `Papers.arxiv_2202_08156.genLucas_neg_of_lt`.
- **Generalized Lucas matrices & initial closed form**:
  `Papers.arxiv_2202_08156.genLucasMatrix`, `Papers.arxiv_2202_08156.genLucasMatrix_def`,
  `Papers.arxiv_2202_08156.genLucasMatrix_apply_zero`,
  `Papers.arxiv_2202_08156.genLucasMatrix_apply_succ`,
  `Papers.arxiv_2202_08156.genLucasMatrix_apply_eq_sum`,
  `Papers.arxiv_2202_08156.genLucasMatrix_zero_apply`,
  `Papers.arxiv_2202_08156.genLucasMatrix_two_zero`,
  `Papers.arxiv_2202_08156.genLucasMatrix_three_zero`,
  `Papers.arxiv_2202_08156.genLucasMatrix_four_zero`,
  `Papers.arxiv_2202_08156.genLucasMatrix_five_zero`,
  `Papers.arxiv_2202_08156.displayedInitLucasMatrixSix`,
  `Papers.arxiv_2202_08156.erratum_initial_lucas_matrix_six`.
- **Structural, power, determinant, product, and inverse identities**:
  `Papers.arxiv_2202_08156.genLucasMatrix_eq_fib_mul`,
  `Papers.arxiv_2202_08156.genLucasMatrix_eq_mul_fib`,
  `Papers.arxiv_2202_08156.genLucasMatrix_one_pow`,
  `Papers.arxiv_2202_08156.genLucasMatrix_one_zpow_of_isUnit`,
  `Papers.arxiv_2202_08156.det_genLucasMatrix`,
  `Papers.arxiv_2202_08156.det_genLucasMatrix_of_odd`,
  `Papers.arxiv_2202_08156.det_genLucasMatrix_of_even`,
  `Papers.arxiv_2202_08156.det_genLucasMatrix_of_even_natCast`,
  `Papers.arxiv_2202_08156.det_genLucasMatrix_of_even_cast`,
  `Papers.arxiv_2202_08156.genLucasMatrix_mul`,
  `Papers.arxiv_2202_08156.commute_genLucasMatrix`,
  `Papers.arxiv_2202_08156.commute_genLucasMatrix_zero`,
  `Papers.arxiv_2202_08156.genLucasMatrix_mul_neg`,
  `Papers.arxiv_2202_08156.genLucasMatrix_neg_mul`,
  `Papers.arxiv_2202_08156.genLucasMatrixR`,
  `Papers.arxiv_2202_08156.genLucasMatrixR_def`,
  `Papers.arxiv_2202_08156.genLucasMatrixR_apply`,
  `Papers.arxiv_2202_08156.genLucasMatrixR_mul_inv`,
  `Papers.arxiv_2202_08156.inv_mul_genLucasMatrixR`,
  `Papers.arxiv_2202_08156.inv_genLucasMatrixR`.
- **Modular determinant reduction**:
  `Papers.arxiv_2202_08156.matMod`, `Papers.arxiv_2202_08156.matIntMod`,
  `Papers.arxiv_2202_08156.matMod_def`, `Papers.arxiv_2202_08156.matIntMod_def`,
  `Papers.arxiv_2202_08156.matMod_apply`, `Papers.arxiv_2202_08156.matIntMod_apply`,
  `Papers.arxiv_2202_08156.det_matMod`, `Papers.arxiv_2202_08156.det_matIntMod`.
- **Benchmark evaluations & non-vacuity checks**:
  `Papers.arxiv_2202_08156.genLucas_two_benchmark`,
  `Papers.arxiv_2202_08156.genLucas_three_benchmark`,
  `Papers.arxiv_2202_08156.det_genLucasMatrix_three_zero`,
  `Papers.arxiv_2202_08156.isUnit_genLucasMatrixR_three_zero_sq_zmod_37`.

## Source correspondence

- `5thLucasCryptography.tex` (`arXiv:2202.08156v1`, Section 3.2):
  - Equations  and : `genLucas`, `genLucas_eq_trace`,
    `genLucas_add`, `genLucas_eq_double_sum`, `genLucas_eq_weighted_sum`, `genLucas_zero`,
    `genLucas_pos_lt`, `genLucas_neg_of_lt`.
  - Equation : `genLucasMatrix`, `genLucasMatrix_apply_zero`,
    `genLucasMatrix_apply_succ`, `genLucasMatrix_apply_eq_sum`.
  - Equation  and Example 1: `genLucasMatrix_zero_apply`,
    `genLucasMatrix_two_zero`, `genLucasMatrix_three_zero`, `genLucasMatrix_four_zero`,
    `genLucasMatrix_five_zero`, `erratum_initial_lucas_matrix_six`.
  - Theorem : `genLucasMatrix_eq_fib_mul`, `genLucasMatrix_eq_mul_fib`.
  - Theorem : `genLucasMatrix_one_pow`, `genLucasMatrix_one_zpow_of_isUnit`.
  - Theorem : `det_genLucasMatrix`, `det_genLucasMatrix_of_odd`,
    `det_genLucasMatrix_of_even`, `det_genLucasMatrix_of_even_natCast`,
    `det_genLucasMatrix_of_even_cast`.
  - Product/commutativity theorem and corollary: `genLucasMatrix_mul`,
    `commute_genLucasMatrix`, `commute_genLucasMatrix_zero`.
  - Theorem : `genLucasMatrix_mul_neg`, `genLucasMatrix_neg_mul`.
  - Theorem : `genLucasMatrixR`, `genLucasMatrixR_mul_inv`,
    `inv_mul_genLucasMatrixR`, `inv_genLucasMatrixR`.
  - Modular reduction lemma and Theorem : `matMod`, `matIntMod`,
    `det_matMod`, `det_matIntMod`.

## Formalization Notes

- **Initial generalized Lucas matrix template (, `arXiv:2202.08156v1`,
  Section 3.2)**: In the general $k \times k$ display of $L_k^{(0)}$, the columns shown as
  $7 \cdot 2^{k-4}, 7 \cdot 2^{k-5}, 7 \cdot 2^{k-6}$ and $3 \cdot 2^{k-3}, 3 \cdot 2^{k-4},
  3 \cdot 2^{k-5}$ omit the additive constants $-3$ and $-2$ respectively (the exact entries in
  row $i$ for $i + 1 < j$ are $2^{k-1-i} - 2^{j-1-i} - (k - j)$, which equal
  $7 \cdot 2^{k-4-i} - 3$ at $j = k - 3$ and $3 \cdot 2^{k-3-i} - 2$ at $j = k - 2$), and in
  row $3$ ($i = 2$) the superdiagonal entry at $j = 3$ is $2^{k-3} + 2$ rather than $2^{k-3} + 1$.
  Note that Example 1 ($k = 2, 3, 4, 5$) in the same section gives the exact uncorrupted
  matrices matching `genLucasMatrix_zero_apply`, whereas for $k = 6$ the literal displayed matrix
  `displayedInitLucasMatrixSix` differs from `genLucasMatrix 6 0` at entries $(0, 3)$ ($28 \ne
  25$), $(0, 4)$ ($24 \ne 22$), and $(2, 3)$ ($7 \ne 10$, and $2^{6-3} + 1 = 9 \ne 10$), and
  fails $Q_6^1 L = L_6^{(1)}$ (`erratum_initial_lucas_matrix_six`).
-/

@[expose] public section

namespace Papers.arxiv_2202_08156

private theorem sum_fin_add_eq {n a b : ℕ} (h : n = a + b) (f : Fin n → ℤ) :
    (∑ i : Fin n, f i) =
      (∑ i : Fin a, f ⟨i.1, by omega⟩) + (∑ i : Fin b, f ⟨a + i.1, by omega⟩) := by
  subst h
  rw [Fin.sum_univ_add]
  rfl

/-! ### 1. Generalized Lucas sequence $\{l_{k,n}\}$ -/

/-- Two-sided generalized Lucas sequence $\{l_{k,n}\}_{n \in \mathbb{Z}}$ of order $k$, defined
as the trace of the generalized Fibonacci matrix $Q_k^n$. -/
def genLucas (k : ℕ) (n : ℤ) : ℤ :=
  (genFibMatrix k n).trace

/-- Definitional unfolding of `genLucas`. -/
theorem genLucas_def (k : ℕ) (n : ℤ) :
    genLucas k n = (genFibMatrix k n).trace :=
  rfl

/-- Trace relation $l_{k,n} = \mathrm{tr}(Q_k^n)$ for all $k \in \mathbb{N}$ and
$n \in \mathbb{Z}$. -/
theorem genLucas_eq_trace (k : ℕ) (n : ℤ) :
    genLucas k n = (genFibMatrix k n).trace :=
  rfl

private theorem genLucas_eq_zero_of_lt_two {k : ℕ} (hk : ¬ 2 ≤ k) (n : ℤ) :
    genLucas k n = 0 := by
  rw [genLucas_def, Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [Matrix.diag_apply]
  rw [genFibMatrix_apply_eq_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [genFib_def]
  simp [hk]

/-- Two-sided $k$-step recurrence $l_{k, k+n} = \sum_{j=0}^{k-1} l_{k, n+j}$ for all
$n \in \mathbb{Z}$ and $k \ge 2$. -/
theorem genLucas_add {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genLucas k (k + n) = ∑ j : Fin k, genLucas k (n + j) := by
  simp only [genLucas_def, Matrix.trace, Matrix.diag_apply, genFibMatrix_apply_eq_sum]
  have hinner : ∀ (i : Fin k) (r : Fin (k - (i : ℕ))),
      genFib k ((k : ℤ) + n - (i : ℤ) + (i : ℤ) - 1 + (r : ℤ)) =
        ∑ j : Fin k, genFib k (n + (j : ℕ) - (i : ℤ) + (i : ℤ) - 1 + (r : ℤ)) := by
    intro i r
    have hidx : (k : ℤ) + n - (i : ℤ) + (i : ℤ) - 1 + (r : ℤ) =
        (k : ℤ) + (n - 1 + (r : ℤ)) := by omega
    rw [hidx, genFib_add hk (n - 1 + (r : ℤ))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    omega
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_comm

/-- Double-sum trace-to-Fibonacci expansion of $l_{k,n}$ for $k \ge 2$ and $n \in \mathbb{Z}$. -/
theorem genLucas_eq_double_sum {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genLucas k n =
      genFib k (k + n - 1) +
        ∑ m : Fin (k - 1), ∑ r : Fin (k - 1 - m), genFib k (n - 1 + r) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  rw [genLucas_def, Matrix.trace, Fin.sum_univ_succ]
  congr 1
  · rw [Matrix.diag_apply, genFibMatrix_apply_zero]
    congr 1
    simp
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.diag_apply, genFibMatrix_apply_succ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    simp only [Fin.val_succ]
    omega

/-- Weighted-sum trace-to-Fibonacci expansion
$l_{k,n} = f_{k, k+n-1} + \sum_{m=0}^{k-2} (m + 1) f_{k, k+n-3-m}$ for $k \ge 2$ and
$n \in \mathbb{Z}$. -/
theorem genLucas_eq_weighted_sum {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genLucas k n =
      genFib k (k + n - 1) +
        ∑ m : Fin (k - 1), ((m : ℤ) + 1) * genFib k (k + n - 3 - m) := by
  rw [genLucas_eq_double_sum hk n]
  congr 1
  let e : (Σ m : Fin (k - 1), Fin (k - 1 - (m : ℕ))) ≃
      (Σ r : Fin (k - 1), Fin (k - 1 - (r : ℕ))) :=
    { toFun := fun p ↦ ⟨⟨p.2, by omega⟩, ⟨p.1, by dsimp; omega⟩⟩
      invFun := fun q ↦ ⟨⟨q.2, by omega⟩, ⟨q.1, by dsimp; omega⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Fintype.sum_sigma (fun p : (Σ m : Fin (k - 1), Fin (k - 1 - (m : ℕ))) ↦
      genFib k (n - 1 + (p.2 : ℕ))),
    ← Equiv.sum_comp e.symm]
  change (∑ q : (Σ r : Fin (k - 1), Fin (k - 1 - (r : ℕ))), genFib k (n - 1 + (q.1 : ℕ))) = _
  rw [Fintype.sum_sigma (fun q : (Σ r : Fin (k - 1), Fin (k - 1 - (r : ℕ))) ↦
      genFib k (n - 1 + (q.1 : ℕ)))]
  have hconst : ∀ r : Fin (k - 1),
      (∑ _m : Fin (k - 1 - (r : ℕ)), genFib k (n - 1 + (r : ℕ))) =
        ((k - 1 - (r : ℕ) : ℕ) : ℤ) * genFib k (n - 1 + (r : ℕ)) := by
    intro r
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hconst]
  rw [← Equiv.sum_comp Fin.revPerm
    (fun m : Fin (k - 1) ↦ ((m : ℤ) + 1) * genFib k ((k : ℤ) + n - 3 - (m : ℤ)))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrlt : (r : ℕ) < k - 1 := r.isLt
  have hrev : (Fin.revPerm r : ℕ) = k - 2 - (r : ℕ) := by
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hcoef : (((Fin.revPerm r : Fin (k - 1)) : ℤ) + 1) = ((k - 1 - (r : ℕ) : ℕ) : ℤ) := by
    omega
  have hidx : (k : ℤ) + n - 3 - ((Fin.revPerm r : Fin (k - 1)) : ℤ) = n - 1 + (r : ℕ) := by
    omega
  rw [hcoef, hidx]

/-- Initial trace value $l_{k,0} = k$ for $k \ge 2$. -/
theorem genLucas_zero {k : ℕ} (hk : 2 ≤ k) : genLucas k 0 = k := by
  rw [genLucas_def, genFibMatrix_zero hk, Matrix.trace_one, Fintype.card_fin]

private theorem genFib_k_add_lt {k : ℕ} (hk : 2 ≤ k) :
    ∀ {t : ℕ}, t < k → genFib k (k + (t : ℤ)) = (2 : ℤ) ^ t
  | 0, _ => by
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
    have hadd0 : (((d + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) = ((d + 1 : ℕ) : ℤ) + 0 := by omega
    rw [hadd0, genFib_add hk 0, Fin.sum_univ_castSucc]
    have hzero : ∑ j : Fin d, genFib (d + 1) (0 + ((j.castSucc : Fin (d + 1)) : ℕ)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [zero_add, Fin.val_castSucc]
      exact genFib_init_lt hk (by omega)
    have hlast : genFib (d + 1) (0 + ((Fin.last d : Fin (d + 1)) : ℕ)) = 1 := by
      simp only [zero_add, Fin.val_last]
      exact genFib_init_pred hk
    rw [hzero, hlast, zero_add, pow_zero]
  | t + 1, ht => by
    have ih := genFib_k_add_lt hk (t := t) (by omega)
    have hd : k = 1 + (k - 1) := by omega
    have h1 : genFib k ((k : ℤ) + ((t + 1 : ℕ) : ℤ)) =
        (∑ j : Fin (k - 1), genFib k ((t : ℤ) + ((1 + j.1 : ℕ) : ℤ))) +
          genFib k ((k : ℤ) + (t : ℤ)) := by
      have hexp : (k : ℤ) + ((t + 1 : ℕ) : ℤ) = (k : ℤ) + ((t : ℤ) + 1) := by omega
      rw [hexp, genFib_add hk ((t : ℤ) + 1)]
      have hd2 : k = (k - 1) + 1 := by omega
      rw [sum_fin_add_eq hd2]
      simp only [Fin.sum_univ_one, Fin.val_zero, add_zero]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        omega
      · congr 1
        omega
    have h0 : genFib k ((k : ℤ) + (t : ℤ)) =
        ∑ j : Fin (k - 1), genFib k ((t : ℤ) + ((1 + j.1 : ℕ) : ℤ)) := by
      rw [genFib_add hk (t : ℤ), sum_fin_add_eq hd, Fin.sum_univ_one]
      have hz : genFib k ((t : ℤ) + ((0 : Fin 1).1 : ℕ)) = 0 := by
        have hidx : (t : ℤ) + ((0 : Fin 1).1 : ℕ) = (t : ℤ) := by simp
        rw [hidx]
        exact genFib_init_lt hk (by omega)
      rw [hz, zero_add]
    have hstep : genFib k ((k : ℤ) + ((t + 1 : ℕ) : ℤ)) =
        2 * genFib k ((k : ℤ) + (t : ℤ)) := by
      rw [h1, h0]
      ring
    rw [hstep, ih, pow_succ']

/-- Positive initial values $l_{k,r} = 2^r - 1$ for $1 \le r < k$ and $k \ge 2$. -/
theorem genLucas_pos_lt {k : ℕ} (hk : 2 ≤ k) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) :
    genLucas k (r : ℤ) = (2 : ℤ) ^ r - 1 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      have hone : ((0 + 1 : ℕ) : ℤ) = 1 := rfl
      rw [hone, genLucas_eq_double_sum hk (1 : ℤ)]
      have hlead : genFib k ((k : ℤ) + (1 : ℤ) - 1) = 1 := by
        have hidx : (k : ℤ) + (1 : ℤ) - 1 = (k : ℤ) + ((0 : ℕ) : ℤ) := by omega
        rw [hidx, genFib_k_add_lt hk (by omega), pow_zero]
      have hrest : ∑ m : Fin (k - 1), ∑ s : Fin (k - 1 - (m : ℕ)),
          genFib k ((1 : ℤ) - 1 + (s : ℕ)) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
        have hidx : (1 : ℤ) - 1 + (s : ℕ) = ((s : ℕ) : ℤ) := by omega
        rw [hidx]
        exact genFib_init_lt hk (by omega)
      rw [hlead, hrest]
      norm_num
    · have hr1' : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have ih' := ih hr1' (by omega)
      have hstep : genLucas k ((r + 1 : ℕ) : ℤ) =
          genFib k ((k : ℤ) + (r : ℤ)) + genLucas k (r : ℤ) := by
        rw [genLucas_eq_double_sum hk ((r + 1 : ℕ) : ℤ), genLucas_eq_double_sum hk (r : ℤ)]
        have hlead1 : (k : ℤ) + ((r + 1 : ℕ) : ℤ) - 1 = (k : ℤ) + (r : ℤ) := by omega
        rw [hlead1]
        have hrow : ∀ m : Fin (k - 1),
            (∑ s : Fin (k - 1 - (m : ℕ)), genFib k (((r + 1 : ℕ) : ℤ) - 1 + (s : ℕ))) =
              (∑ s : Fin (k - 1 - (m : ℕ)), genFib k ((r : ℤ) - 1 + (s : ℕ))) +
                genFib k ((k : ℤ) + (r : ℤ) - 2 - (m : ℕ)) := by
          intro m
          have hq1 : k - 1 - (m : ℕ) = (k - 2 - (m : ℕ)) + 1 := by omega
          have hq2 : k - 1 - (m : ℕ) = 1 + (k - 2 - (m : ℕ)) := by omega
          rw [sum_fin_add_eq hq1 (fun s : Fin (k - 1 - (m : ℕ)) ↦
              genFib k (((r + 1 : ℕ) : ℤ) - 1 + (s : ℕ))),
            sum_fin_add_eq hq2 (fun s : Fin (k - 1 - (m : ℕ)) ↦
              genFib k ((r : ℤ) - 1 + (s : ℕ)))]
          simp only [Fin.sum_univ_one, Fin.val_zero, CharP.cast_eq_zero, add_zero]
          have hmid : (∑ x : Fin (k - 2 - (m : ℕ)), genFib k (((r + 1 : ℕ) : ℤ) - 1 + (x.1 : ℕ))) =
              ∑ x : Fin (k - 2 - (m : ℕ)), genFib k ((r : ℤ) - 1 + ((1 + x.1 : ℕ) : ℤ)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            congr 1
            omega
          have hlast : genFib k (((r + 1 : ℕ) : ℤ) - 1 + ((k - 2 - (m : ℕ) : ℕ) : ℤ)) =
              genFib k ((k : ℤ) + (r : ℤ) - 2 - (m : ℕ)) := by
            congr 1
            have hm_le : (m : ℕ) ≤ k - 2 := by omega
            omega
          have hfirst : genFib k ((r : ℤ) - 1) = 0 := by
            have hidx : (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) := by omega
            rw [hidx]
            exact genFib_init_lt hk (by omega)
          rw [hmid, hlast, hfirst, zero_add]
        simp_rw [hrow, Finset.sum_add_distrib]
        have htail : (∑ m : Fin (k - 1), genFib k ((k : ℤ) + (r : ℤ) - 2 - (m : ℕ))) =
            genFib k ((k : ℤ) + (r : ℤ) - 1) := by
          have hidx : (k : ℤ) + (r : ℤ) - 1 = (k : ℤ) + ((r - 1 : ℕ) : ℤ) := by omega
          rw [hidx, genFib_add hk ((r - 1 : ℕ) : ℤ)]
          have hd : k = 1 + (k - 1) := by omega
          rw [sum_fin_add_eq hd, Fin.sum_univ_one]
          have hzero : genFib k (((r - 1 : ℕ) : ℤ) + ((0 : Fin 1).1 : ℕ)) = 0 := by
            simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero]
            exact genFib_init_lt hk (by omega)
          rw [hzero, zero_add]
          rw [← Equiv.sum_comp Fin.revPerm
            (fun m : Fin (k - 1) ↦ genFib k ((k : ℤ) + (r : ℤ) - 2 - (m : ℕ)))]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 1
          simp only [Fin.revPerm_apply, Fin.val_rev]
          have hxlt : (x : ℕ) < k - 1 := x.isLt
          omega
        rw [htail]
        ring
      rw [hstep, genFib_k_add_lt hk (by omega), ih', pow_succ']
      ring

private theorem sum_two_pow_sub_one :
    ∀ m : ℕ, (∑ r : Fin m, ((2 : ℤ) ^ (r : ℕ) - 1)) = (2 : ℤ) ^ m - 1 - m
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one, pow_succ']
    rw [sum_two_pow_sub_one m]
    ring

/-- Negative initial values $l_{k, -m} = -1$ for $1 \le m < k$ and $k \ge 2$. -/
theorem genLucas_neg_of_lt {k : ℕ} (hk : 2 ≤ k) :
    ∀ {m : ℕ}, 1 ≤ m → m < k → genLucas k (-(m : ℤ)) = -1
  | m, hm1, hmk => by
    have hrec := genLucas_add hk (-(m : ℤ))
    have hlhs : genLucas k ((k : ℤ) + -(m : ℤ)) = (2 : ℤ) ^ (k - m) - 1 := by
      have hexp : (k : ℤ) + -(m : ℤ) = ((k - m : ℕ) : ℤ) := by omega
      rw [hexp]
      exact genLucas_pos_lt hk (by omega) (by omega)
    have hdim1 : k = m + (k - m) := by omega
    have hdim2 : m = 1 + (m - 1) := by omega
    rw [hlhs, sum_fin_add_eq hdim1, sum_fin_add_eq hdim2, Fin.sum_univ_one] at hrec
    simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero] at hrec
    have hneg : (∑ i : Fin (m - 1), genLucas k (-(m : ℤ) + ((1 + i.1 : ℕ) : ℤ))) =
        -((m - 1 : ℕ) : ℤ) := by
      have hterm : ∀ i : Fin (m - 1),
          genLucas k (-(m : ℤ) + ((1 + i.1 : ℕ) : ℤ)) = -1 := by
        intro i
        have hidx : -(m : ℤ) + ((1 + i.1 : ℕ) : ℤ) = -((m - 1 - i.1 : ℕ) : ℤ) := by omega
        rw [hidx]
        exact genLucas_neg_of_lt hk (by omega) (by omega)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
    have hnonneg : (∑ i : Fin (k - m), genLucas k (-(m : ℤ) + ((m + i.1 : ℕ) : ℤ))) =
        (2 : ℤ) ^ (k - m) + (m : ℤ) - 1 := by
      have hkm : k - m = 1 + (k - m - 1) := by omega
      rw [sum_fin_add_eq hkm, Fin.sum_univ_one]
      simp only [Fin.val_zero, add_zero]
      have hz : genLucas k (-(m : ℤ) + (m : ℤ)) = (k : ℤ) := by
        rw [neg_add_cancel, genLucas_zero hk]
      have hpos : (∑ i : Fin (k - m - 1),
          genLucas k (-(m : ℤ) + ((m + (1 + i.1) : ℕ) : ℤ))) =
          (2 : ℤ) ^ ((k - m - 1) + 1) - 2 - ((k - m - 1 : ℕ) : ℤ) := by
        have hterm : ∀ i : Fin (k - m - 1),
            genLucas k (-(m : ℤ) + ((m + (1 + i.1) : ℕ) : ℤ)) = (2 : ℤ) ^ (i.1 + 1) - 1 := by
          intro i
          have hidx : -(m : ℤ) + ((m + (1 + i.1) : ℕ) : ℤ) = ((i.1 + 1 : ℕ) : ℤ) := by omega
          rw [hidx]
          exact genLucas_pos_lt hk (by omega) (by omega)
        simp_rw [hterm]
        have hsum := sum_two_pow_sub_one ((k - m - 1) + 1)
        rw [Fin.sum_univ_succ] at hsum
        simp only [Fin.val_zero, pow_zero, sub_self, Fin.val_succ, zero_add, Nat.cast_add,
          Nat.cast_one] at hsum
        omega
      have hpow : (2 : ℤ) ^ (k - m) = (2 : ℤ) ^ ((k - m - 1) + 1) := by
        congr 1
        omega
      rw [hz, hpos, hpow]
      have hsub1 : ((k - m - 1 : ℕ) : ℤ) = (k : ℤ) - (m : ℤ) - 1 := by omega
      omega
    rw [hneg, hnonneg] at hrec
    have hm1_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    omega

/-! ### 2. Generalized Lucas matrix $L_k^{(n)} = \mathrm{GLM}(k, n)$ -/

/-- Generalized Lucas matrix $L_k^{(n)} = \mathrm{GLM}(k, n)$ of order $k$ and index
$n \in \mathbb{Z}$. -/
def genLucasMatrix (k : ℕ) (n : ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun (i j : Fin k) ↦
    if (j : ℕ) = 0 then genLucas k (k + n - 1 - i)
    else ∑ r : Fin (k - j), genLucas k (n - i + j - 1 + r)

/-- Definitional unfolding of `genLucasMatrix`. -/
theorem genLucasMatrix_def (k : ℕ) (n : ℤ) :
    genLucasMatrix k n =
      Matrix.of fun (i j : Fin k) ↦
        if (j : ℕ) = 0 then genLucas k (k + n - 1 - i)
        else ∑ r : Fin (k - j), genLucas k (n - i + j - 1 + r) :=
  rfl

/-- Column-$0$ entry formula for `genLucasMatrix`. -/
@[simp, grind =]
theorem genLucasMatrix_apply_zero {k : ℕ} [NeZero k] (n : ℤ) (i : Fin k) :
    genLucasMatrix k n i 0 = genLucas k (k + n - 1 - i) := by
  simp [genLucasMatrix]

/-- Positive-column entry formula for `genLucasMatrix`. -/
@[simp, grind =]
theorem genLucasMatrix_apply_succ (k : ℕ) (n : ℤ) (i : Fin (k + 1)) (j : Fin k) :
    genLucasMatrix (k + 1) n i j.succ =
      ∑ r : Fin (k - j), genLucas (k + 1) (n - (i : ℤ) + (j : ℤ) + (r : ℤ)) := by
  simp only [genLucasMatrix, Matrix.of_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have hdim : k + 1 - ((j : ℕ) + 1) = k - (j : ℕ) := by omega
  refine (Equiv.sum_comp (Fin.castOrderIso hdim.symm).toEquiv
    (fun r : Fin (k + 1 - ((j : ℕ) + 1)) ↦
      genLucas (k + 1) (n - (i : ℤ) + ((j : ℤ) + 1) - 1 + (r : ℤ)))).symm.trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast]
  omega

/-- Unified entry formula for `genLucasMatrix k n i j` valid for all columns `j : Fin k`,
including `j = 0`. -/
theorem genLucasMatrix_apply_eq_sum (k : ℕ) (n : ℤ) (i j : Fin k) :
    genLucasMatrix k n i j = ∑ r : Fin (k - j), genLucas k (n - i + j - 1 + r) := by
  rw [genLucasMatrix, Matrix.of_apply]
  split_ifs with hj
  · rw [hj, Nat.sub_zero, Nat.cast_zero, add_zero]
    by_cases hk : 2 ≤ k
    · have hrec := genLucas_add hk (n - (i : ℤ) - 1)
      have hexp : (k : ℤ) + (n - (i : ℤ) - 1) = (k : ℤ) + n - 1 - (i : ℤ) := by omega
      rw [hexp] at hrec
      rw [hrec]
    · simp [genLucas_eq_zero_of_lt_two hk]
  · rfl

/-! ### 3. Closed-form initial matrix $L_k^{(0)}$, Example 1, and source erratum -/

/-- Exact closed-form entry formula for the initial generalized Lucas matrix $L_k^{(0)}$
for all $k \ge 2$ and $i, j \in \mathrm{Fin}\, k$. -/
theorem genLucasMatrix_zero_apply {k : ℕ} (hk : 2 ≤ k) (i j : Fin k) :
    genLucasMatrix k 0 i j =
      if (j : ℕ) = 0 then
        if (i : ℕ) + 1 < k then (2 : ℤ) ^ (k - 1 - (i : ℕ)) - 1 else (k : ℤ)
      else if (i : ℕ) + 1 < (j : ℕ) then
        (2 : ℤ) ^ (k - 1 - (i : ℕ)) - (2 : ℤ) ^ ((j : ℕ) - 1 - (i : ℕ)) -
          ((k : ℤ) - (j : ℤ))
      else if (i : ℕ) + 1 = (j : ℕ) then
        (2 : ℤ) ^ (k - 1 - (i : ℕ)) + (i : ℤ)
      else if (i : ℕ) + 1 < k then
        (2 : ℤ) ^ (k - 1 - (i : ℕ)) + (j : ℤ) - 1
      else
        (j : ℤ) - (k : ℤ) := by
  rw [genLucasMatrix, Matrix.of_apply]
  split_ifs with hj hij1 hij2 hik
  · have hidx : (k : ℤ) + 0 - 1 - (i : ℤ) = ((k - 1 - (i : ℕ) : ℕ) : ℤ) := by omega
    rw [hidx]
    exact genLucas_pos_lt hk (by omega) (by omega)
  · have hidx : (k : ℤ) + 0 - 1 - (i : ℤ) = 0 := by omega
    rw [hidx]
    exact genLucas_zero hk
  · have hsum_all := sum_two_pow_sub_one (k - 1 - (i : ℕ))
    have hdim : k - 1 - (i : ℕ) = ((j : ℕ) - 1 - (i : ℕ)) + (k - (j : ℕ)) := by omega
    rw [sum_fin_add_eq hdim] at hsum_all
    have hleft : (∑ r : Fin ((j : ℕ) - 1 - (i : ℕ)), ((2 : ℤ) ^ (r.1 : ℕ) - 1)) =
        (2 : ℤ) ^ ((j : ℕ) - 1 - (i : ℕ)) - 1 - (((j : ℕ) - 1 - (i : ℕ) : ℕ) : ℤ) :=
      sum_two_pow_sub_one ((j : ℕ) - 1 - (i : ℕ))
    have hright : (∑ r : Fin (k - (j : ℕ)),
        genLucas k (0 - (i : ℤ) + (j : ℤ) - 1 + (r : ℕ))) =
        ∑ r : Fin (k - (j : ℕ)), ((2 : ℤ) ^ (((j : ℕ) - 1 - (i : ℕ) + r.1 : ℕ)) - 1) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hidx : 0 - (i : ℤ) + (j : ℤ) - 1 + (r : ℕ) =
          ((((j : ℕ) - 1 - (i : ℕ) + r.1 : ℕ)) : ℤ) := by omega
      rw [hidx]
      exact genLucas_pos_lt hk (by omega) (by omega)
    rw [hleft, ← hright] at hsum_all
    have hk1 : ((k - 1 - (i : ℕ) : ℕ) : ℤ) = (k : ℤ) - 1 - (i : ℤ) := by omega
    have hj1 : (((j : ℕ) - 1 - (i : ℕ) : ℕ) : ℤ) = (j : ℤ) - 1 - (i : ℤ) := by omega
    omega
  · have hq : k - (j : ℕ) = 1 + (k - 1 - (j : ℕ)) := by omega
    rw [sum_fin_add_eq hq, Fin.sum_univ_one]
    have hz : genLucas k (0 - (i : ℤ) + (j : ℤ) - 1 + ((0 : Fin 1).1 : ℕ)) = (k : ℤ) := by
      have hidx : 0 - (i : ℤ) + (j : ℤ) - 1 + ((0 : Fin 1).1 : ℕ) = 0 := by simp; omega
      rw [hidx, genLucas_zero hk]
    have hpos : (∑ r : Fin (k - 1 - (j : ℕ)),
        genLucas k (0 - (i : ℤ) + (j : ℤ) - 1 + ((1 + r.1 : ℕ) : ℤ))) =
        (2 : ℤ) ^ ((k - 1 - (j : ℕ)) + 1) - 2 - ((k - 1 - (j : ℕ) : ℕ) : ℤ) := by
      have hterm : ∀ r : Fin (k - 1 - (j : ℕ)),
          genLucas k (0 - (i : ℤ) + (j : ℤ) - 1 + ((1 + r.1 : ℕ) : ℤ)) =
            (2 : ℤ) ^ (r.1 + 1) - 1 := by
        intro r
        have hidx : 0 - (i : ℤ) + (j : ℤ) - 1 + ((1 + r.1 : ℕ) : ℤ) =
            ((r.1 + 1 : ℕ) : ℤ) := by omega
        rw [hidx]
        exact genLucas_pos_lt hk (by omega) (by omega)
      simp_rw [hterm]
      have hsum := sum_two_pow_sub_one ((k - 1 - (j : ℕ)) + 1)
      rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.val_zero, pow_zero, sub_self, Fin.val_succ, zero_add, Nat.cast_add,
        Nat.cast_one] at hsum
      omega
    have hqeq : (k - 1 - (j : ℕ)) + 1 = k - 1 - (i : ℕ) := by omega
    rw [hz, hpos, hqeq]
    have hqval : ((k - 1 - (j : ℕ) : ℕ) : ℤ) = (k : ℤ) - 2 - (i : ℤ) := by omega
    omega
  · let d : ℕ := (i : ℕ) + 1 - (j : ℕ)
    have hdim1 : k - (j : ℕ) = d + (k - 1 - (i : ℕ)) := by omega
    have hdim2 : k - 1 - (i : ℕ) = 1 + (k - 2 - (i : ℕ)) := by omega
    rw [sum_fin_add_eq hdim1, sum_fin_add_eq hdim2, Fin.sum_univ_one]
    have hneg : (∑ r : Fin d, genLucas k (0 - (i : ℤ) + (j : ℤ) - 1 + (r.1 : ℕ))) =
        -(d : ℤ) := by
      have hterm : ∀ r : Fin d,
          genLucas k (0 - (i : ℤ) + (j : ℤ) - 1 + (r.1 : ℕ)) = -1 := by
        intro r
        have hidx : 0 - (i : ℤ) + (j : ℤ) - 1 + (r.1 : ℕ) =
            -((d - r.1 : ℕ) : ℤ) := by omega
        rw [hidx]
        exact genLucas_neg_of_lt hk (by omega) (by omega)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
    have hz : genLucas k (0 - (i : ℤ) + (j : ℤ) - 1 + ((d + (0 : Fin 1).1 : ℕ) : ℤ)) =
        (k : ℤ) := by
      have hidx : 0 - (i : ℤ) + (j : ℤ) - 1 + ((d + (0 : Fin 1).1 : ℕ) : ℤ) = 0 := by
        simp; omega
      rw [hidx, genLucas_zero hk]
    have hpos : (∑ r : Fin (k - 2 - (i : ℕ)),
        genLucas k (0 - (i : ℤ) + (j : ℤ) - 1 + ((d + (1 + r.1) : ℕ) : ℤ))) =
        (2 : ℤ) ^ ((k - 2 - (i : ℕ)) + 1) - 2 - ((k - 2 - (i : ℕ) : ℕ) : ℤ) := by
      have hterm : ∀ r : Fin (k - 2 - (i : ℕ)),
          genLucas k (0 - (i : ℤ) + (j : ℤ) - 1 + ((d + (1 + r.1) : ℕ) : ℤ)) =
            (2 : ℤ) ^ (r.1 + 1) - 1 := by
        intro r
        have hidx : 0 - (i : ℤ) + (j : ℤ) - 1 + ((d + (1 + r.1) : ℕ) : ℤ) =
            ((r.1 + 1 : ℕ) : ℤ) := by omega
        rw [hidx]
        exact genLucas_pos_lt hk (by omega) (by omega)
      simp_rw [hterm]
      have hsum := sum_two_pow_sub_one ((k - 2 - (i : ℕ)) + 1)
      rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.val_zero, pow_zero, sub_self, Fin.val_succ, zero_add, Nat.cast_add,
        Nat.cast_one] at hsum
      omega
    have hk2 : (k - 2 - (i : ℕ)) + 1 = k - 1 - (i : ℕ) := by omega
    rw [hneg, hz, hpos, hk2]
    have hdval : (d : ℤ) = (i : ℤ) + 1 - (j : ℤ) := by omega
    have hk2val : ((k - 2 - (i : ℕ) : ℕ) : ℤ) = (k : ℤ) - 2 - (i : ℤ) := by omega
    omega
  · have hterm : ∀ r : Fin (k - (j : ℕ)),
        genLucas k (0 - (i : ℤ) + (j : ℤ) - 1 + (r : ℕ)) = -1 := by
      intro r
      have hidx : 0 - (i : ℤ) + (j : ℤ) - 1 + (r : ℕ) =
          -((k - (j : ℕ) - (r : ℕ) : ℕ) : ℤ) := by
        omega
      rw [hidx]
      exact genLucas_neg_of_lt hk (by omega) (by omega)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul, mul_neg, mul_one]
    have hkj : ((k - (j : ℕ) : ℕ) : ℤ) = (k : ℤ) - (j : ℤ) := by omega
    omega

/-- Explicit initial generalized Lucas matrix $L_2^{(0)}$ of order $2$. -/
theorem genLucasMatrix_two_zero :
    genLucasMatrix 2 0 =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (1 : ℤ)
        | ⟨0, _⟩, ⟨1, _⟩ => 2
        | ⟨1, _⟩, ⟨0, _⟩ => 2
        | ⟨1, _⟩, ⟨1, _⟩ => -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [genLucasMatrix_zero_apply (k := 2) (by omega), Matrix.of_apply] <;> norm_num

/-- Explicit initial generalized Lucas matrix $L_3^{(0)}$ of order $3$. -/
theorem genLucasMatrix_three_zero :
    genLucasMatrix 3 0 =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (3 : ℤ)
        | ⟨0, _⟩, ⟨1, _⟩ => 4
        | ⟨0, _⟩, ⟨2, _⟩ => 1
        | ⟨1, _⟩, ⟨0, _⟩ => 1
        | ⟨1, _⟩, ⟨1, _⟩ => 2
        | ⟨1, _⟩, ⟨2, _⟩ => 3
        | ⟨2, _⟩, ⟨0, _⟩ => 3
        | ⟨2, _⟩, ⟨1, _⟩ => -2
        | ⟨2, _⟩, ⟨2, _⟩ => -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [genLucasMatrix_zero_apply (k := 3) (by omega), Matrix.of_apply] <;> norm_num

/-- Explicit initial generalized Lucas matrix $L_4^{(0)}$ of order $4$. -/
theorem genLucasMatrix_four_zero :
    genLucasMatrix 4 0 =
      Matrix.of fun i j : Fin 4 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (7 : ℤ)
        | ⟨0, _⟩, ⟨1, _⟩ => 8
        | ⟨0, _⟩, ⟨2, _⟩ => 4
        | ⟨0, _⟩, ⟨3, _⟩ => 3
        | ⟨1, _⟩, ⟨0, _⟩ => 3
        | ⟨1, _⟩, ⟨1, _⟩ => 4
        | ⟨1, _⟩, ⟨2, _⟩ => 5
        | ⟨1, _⟩, ⟨3, _⟩ => 1
        | ⟨2, _⟩, ⟨0, _⟩ => 1
        | ⟨2, _⟩, ⟨1, _⟩ => 2
        | ⟨2, _⟩, ⟨2, _⟩ => 3
        | ⟨2, _⟩, ⟨3, _⟩ => 4
        | ⟨3, _⟩, ⟨0, _⟩ => 4
        | ⟨3, _⟩, ⟨1, _⟩ => -3
        | ⟨3, _⟩, ⟨2, _⟩ => -2
        | ⟨3, _⟩, ⟨3, _⟩ => -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [genLucasMatrix_zero_apply (k := 4) (by omega), Matrix.of_apply] <;> norm_num

/-- Explicit initial generalized Lucas matrix $L_5^{(0)}$ of order $5$. -/
theorem genLucasMatrix_five_zero :
    genLucasMatrix 5 0 =
      Matrix.of fun i j : Fin 5 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (15 : ℤ)
        | ⟨0, _⟩, ⟨1, _⟩ => 16
        | ⟨0, _⟩, ⟨2, _⟩ => 11
        | ⟨0, _⟩, ⟨3, _⟩ => 10
        | ⟨0, _⟩, ⟨4, _⟩ => 7
        | ⟨1, _⟩, ⟨0, _⟩ => 7
        | ⟨1, _⟩, ⟨1, _⟩ => 8
        | ⟨1, _⟩, ⟨2, _⟩ => 9
        | ⟨1, _⟩, ⟨3, _⟩ => 4
        | ⟨1, _⟩, ⟨4, _⟩ => 3
        | ⟨2, _⟩, ⟨0, _⟩ => 3
        | ⟨2, _⟩, ⟨1, _⟩ => 4
        | ⟨2, _⟩, ⟨2, _⟩ => 5
        | ⟨2, _⟩, ⟨3, _⟩ => 6
        | ⟨2, _⟩, ⟨4, _⟩ => 1
        | ⟨3, _⟩, ⟨0, _⟩ => 1
        | ⟨3, _⟩, ⟨1, _⟩ => 2
        | ⟨3, _⟩, ⟨2, _⟩ => 3
        | ⟨3, _⟩, ⟨3, _⟩ => 4
        | ⟨3, _⟩, ⟨4, _⟩ => 5
        | ⟨4, _⟩, ⟨0, _⟩ => 5
        | ⟨4, _⟩, ⟨1, _⟩ => -4
        | ⟨4, _⟩, ⟨2, _⟩ => -3
        | ⟨4, _⟩, ⟨3, _⟩ => -2
        | ⟨4, _⟩, ⟨4, _⟩ => -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [genLucasMatrix_zero_apply (k := 5) (by omega), Matrix.of_apply] <;> norm_num

/-- Literal $6 \times 6$ matrix obtained by instantiating the displayed $L_k^{(0)}$ template
from `arXiv:2202.08156v1` at $k = 6$ (writing $7 \cdot 2^{k-4-i}$ and $3 \cdot 2^{k-3-i}$
without the additive terms $-3$ and $-2$). -/
def displayedInitLucasMatrixSix : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j : Fin 6 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (2 : ℤ) ^ 5 - 1
    | ⟨0, _⟩, ⟨1, _⟩ => (2 : ℤ) ^ 5
    | ⟨0, _⟩, ⟨2, _⟩ => (2 : ℤ) ^ 5 - 6
    | ⟨0, _⟩, ⟨3, _⟩ => 7 * (2 : ℤ) ^ 2
    | ⟨0, _⟩, ⟨4, _⟩ => 3 * (2 : ℤ) ^ 3
    | ⟨0, _⟩, ⟨5, _⟩ => (2 : ℤ) ^ 4 - 1
    | ⟨1, _⟩, ⟨0, _⟩ => (2 : ℤ) ^ 4 - 1
    | ⟨1, _⟩, ⟨1, _⟩ => (2 : ℤ) ^ 4
    | ⟨1, _⟩, ⟨2, _⟩ => (2 : ℤ) ^ 4 + 1
    | ⟨1, _⟩, ⟨3, _⟩ => 7 * (2 : ℤ) ^ 1
    | ⟨1, _⟩, ⟨4, _⟩ => 3 * (2 : ℤ) ^ 2
    | ⟨1, _⟩, ⟨5, _⟩ => (2 : ℤ) ^ 3 - 1
    | ⟨2, _⟩, ⟨0, _⟩ => (2 : ℤ) ^ 3 - 1
    | ⟨2, _⟩, ⟨1, _⟩ => (2 : ℤ) ^ 3
    | ⟨2, _⟩, ⟨2, _⟩ => (2 : ℤ) ^ 3 + 1
    | ⟨2, _⟩, ⟨3, _⟩ => 7 * (2 : ℤ) ^ 0
    | ⟨2, _⟩, ⟨4, _⟩ => 3 * (2 : ℤ) ^ 1
    | ⟨2, _⟩, ⟨5, _⟩ => (2 : ℤ) ^ 2 - 1
    | ⟨3, _⟩, ⟨0, _⟩ => 3
    | ⟨3, _⟩, ⟨1, _⟩ => 4
    | ⟨3, _⟩, ⟨2, _⟩ => 5
    | ⟨3, _⟩, ⟨3, _⟩ => 6
    | ⟨3, _⟩, ⟨4, _⟩ => 7
    | ⟨3, _⟩, ⟨5, _⟩ => 1
    | ⟨4, _⟩, ⟨0, _⟩ => 1
    | ⟨4, _⟩, ⟨1, _⟩ => 2
    | ⟨4, _⟩, ⟨2, _⟩ => 3
    | ⟨4, _⟩, ⟨3, _⟩ => 4
    | ⟨4, _⟩, ⟨4, _⟩ => 5
    | ⟨4, _⟩, ⟨5, _⟩ => 6
    | ⟨5, _⟩, ⟨0, _⟩ => 6
    | ⟨5, _⟩, ⟨1, _⟩ => -5
    | ⟨5, _⟩, ⟨2, _⟩ => -4
    | ⟨5, _⟩, ⟨3, _⟩ => -3
    | ⟨5, _⟩, ⟨4, _⟩ => -2
    | ⟨5, _⟩, ⟨5, _⟩ => -1

/-! ### 4. Main structural, power, determinant, and inverse theorems -/

private theorem genFibOne_mul_genLucasMatrix {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genFibOne k * genLucasMatrix k n = genLucasMatrix k (n + 1) := by
  have hk_ne : NeZero k := ⟨by omega⟩
  ext i j
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hipos
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq, genFibOne_mul_apply_zero (genLucasMatrix k n) (by omega) j]
    have h0eq : (⟨0, by omega⟩ : Fin k) = 0 := rfl
    rw [h0eq]
    rcases eq_or_ne (j : ℕ) 0 with hj0 | hjpos
    · have hj_eq : j = 0 := Fin.ext hj0
      rw [hj_eq, genLucasMatrix_apply_zero (n + 1) (0 : Fin k)]
      have hsum : (∑ r : Fin k, genLucasMatrix k n r (0 : Fin k)) =
          ∑ r : Fin k, genLucas k (n + (r : ℕ)) := by
        rw [← Equiv.sum_comp Fin.revPerm
          (fun r : Fin k ↦ genLucasMatrix k n r (0 : Fin k))]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [genLucasMatrix_apply_zero n (Fin.revPerm r)]
        congr 1
        rw [Fin.revPerm_apply, Fin.val_rev]
        have hrlt : (r : ℕ) < k := r.isLt
        omega
      rw [hsum, ← genLucas_add hk n]
      congr 1
      simp only [Fin.val_zero, CharP.cast_eq_zero, sub_zero]
      omega
    · have hsum_eq : ∀ (m : ℤ) (x : Fin k),
          genLucasMatrix k m x j = ∑ r : Fin (k - (j : ℕ)), genLucas k (m - x + j - 1 + r) := by
        intro m x
        rw [genLucasMatrix, Matrix.of_apply]
        split_ifs with h
        · exact absurd h hjpos
        · rfl
      simp_rw [hsum_eq n, hsum_eq (n + 1)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Equiv.sum_comp Fin.revPerm
        (fun x : Fin k ↦ genLucas k (n - (x : ℕ) + (j : ℕ) - 1 + (r : ℕ)))]
      have hadd := genLucas_add hk (n - (k : ℤ) + (j : ℤ) + (r : ℤ))
      have hterm : (∑ x : Fin k,
          genLucas k (n - ((Fin.revPerm x : Fin k) : ℕ) + (j : ℕ) - 1 + (r : ℕ))) =
          ∑ x : Fin k, genLucas k ((n - (k : ℤ) + (j : ℤ) + (r : ℤ)) + (x : ℕ)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1
        rw [Fin.revPerm_apply, Fin.val_rev]
        have hxlt : (x : ℕ) < k := x.isLt
        omega
      rw [hterm, ← hadd]
      congr 1
      simp only [Fin.val_zero, CharP.cast_eq_zero, sub_zero]
      omega
  · obtain ⟨i', hi'⟩ : ∃ i' : ℕ, i' + 1 = (i : ℕ) := ⟨(i : ℕ) - 1, by omega⟩
    have hi_lt : i' + 1 < k := by
      rw [hi']
      exact i.isLt
    have hi_eq : i = ⟨i' + 1, hi_lt⟩ := Fin.ext hi'.symm
    rw [hi_eq, genFibOne_mul_apply_succ (genLucasMatrix k n) hi_lt j]
    rw [genLucasMatrix_apply_eq_sum, genLucasMatrix_apply_eq_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    dsimp
    omega

private theorem genLucasMatrix_mul_genFibOne {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genLucasMatrix k n * genFibOne k = genLucasMatrix k (n + 1) := by
  have hk_ne : NeZero k := ⟨by omega⟩
  ext i j
  rw [Matrix.mul_apply]
  rcases lt_or_ge ((j : ℕ) + 1) k with hjlt | hjge
  · have hsum : (∑ r : Fin k, genLucasMatrix k n i r * genFibOne k r j) =
        genLucasMatrix k n i 0 + genLucasMatrix k n i ⟨(j : ℕ) + 1, hjlt⟩ := by
      have hk_eq : k = 1 + (k - 1) := by omega
      rw [sum_fin_add_eq hk_eq, Fin.sum_univ_one]
      have h0 : genLucasMatrix k n i ⟨(0 : Fin 1).1, by omega⟩ *
          genFibOne k ⟨(0 : Fin 1).1, by omega⟩ j = genLucasMatrix k n i 0 := by
        have hz : (⟨(0 : Fin 1).1, by omega⟩ : Fin k) = 0 := by ext; simp
        rw [hz, genFibOne_apply_zero, mul_one]
      have hrest : (∑ x : Fin (k - 1),
          genLucasMatrix k n i ⟨1 + x.1, by omega⟩ * genFibOne k ⟨1 + x.1, by omega⟩ j) =
          genLucasMatrix k n i ⟨(j : ℕ) + 1, hjlt⟩ := by
        rw [Finset.sum_eq_single ⟨(j : ℕ), by omega⟩]
        · have hx : (⟨1 + (⟨(j : ℕ), by omega⟩ : Fin (k - 1)).1, by omega⟩ : Fin k) =
              ⟨(j : ℕ) + 1, hjlt⟩ := by
            ext
            dsimp
            omega
          rw [hx]
          obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
          have hj1 : (⟨(j : ℕ) + 1, hjlt⟩ : Fin (d + 1)) =
              (⟨(j : ℕ), by omega⟩ : Fin d).succ := by
            ext
            simp
          rw [hj1, genFibOne_apply_succ]
          have hjeq : (⟨(j : ℕ), by omega⟩ : Fin d).castSucc = j := by
            ext
            simp
          simp [hjeq]
        · intro x _ hxne
          obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
          have hx1 : (⟨1 + x.1, by omega⟩ : Fin (d + 1)) =
              (x.cast (by omega) : Fin d).succ := by
            ext
            simp [add_comm]
          rw [hx1, genFibOne_apply_succ]
          have hne : (x.cast (by omega) : Fin d).castSucc ≠ j := by
            intro heq
            apply hxne
            ext
            simpa using congrArg Fin.val heq
          split_ifs with h
          · exact absurd h hne
          · rw [mul_zero]
        · simp
      rw [h0, hrest]
    rw [hsum, genLucasMatrix_apply_zero n i]
    have hsucc_eq : genLucasMatrix k n i ⟨(j : ℕ) + 1, hjlt⟩ =
        ∑ r : Fin (k - 1 - (j : ℕ)), genLucas k (n - (i : ℤ) + (j : ℤ) + (r.1 : ℕ)) := by
      rw [genLucasMatrix, Matrix.of_apply, ite_eq_right (fun h ↦ absurd h (by dsimp; omega))]
      have hdim : k - ((j : ℕ) + 1) = k - 1 - (j : ℕ) := by omega
      refine (Equiv.sum_comp (Fin.castOrderIso hdim.symm).toEquiv _).symm.trans ?_
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast]
      omega
    rw [hsucc_eq, genLucasMatrix_apply_eq_sum]
    have hdim : k - (j : ℕ) = (k - 1 - (j : ℕ)) + 1 := by omega
    rw [sum_fin_add_eq hdim, Fin.sum_univ_one]
    have hleft : (∑ r : Fin (k - 1 - (j : ℕ)),
        genLucas k ((n + 1) - (i : ℤ) + (j : ℤ) - 1 + (r.1 : ℕ))) =
        ∑ r : Fin (k - 1 - (j : ℕ)), genLucas k (n - (i : ℤ) + (j : ℤ) + (r.1 : ℕ)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      omega
    have hright : genLucas k ((n + 1) - (i : ℤ) + (j : ℤ) - 1 +
        ((k - 1 - (j : ℕ) + (0 : Fin 1).1 : ℕ) : ℤ)) =
        genLucas k ((k : ℤ) + n - 1 - (i : ℤ)) := by
      congr 1
      simp only [Fin.val_zero, add_zero]
      omega
    rw [hleft, hright, add_comm]
  · have hj_last : (j : ℕ) = k - 1 := by omega
    have hsum : (∑ r : Fin k, genLucasMatrix k n i r * genFibOne k r j) =
        genLucasMatrix k n i 0 := by
      rw [Finset.sum_eq_single 0]
      · rw [genFibOne_apply_zero, mul_one]
      · intro r _ hrne
        obtain ⟨r', hr'⟩ : ∃ r' : ℕ, r' + 1 = (r : ℕ) := by
          have hrpos : (r : ℕ) ≠ 0 := fun h ↦ hrne (Fin.ext h)
          exact ⟨(r : ℕ) - 1, by omega⟩
        obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
        have hr_eq : r = (⟨r', by omega⟩ : Fin d).succ := by
          ext
          simp [hr']
        rw [hr_eq, genFibOne_apply_succ]
        have hne : (⟨r', by omega⟩ : Fin d).castSucc ≠ j := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp at hv
          omega
        split_ifs with h
        · exact absurd h hne
        · rw [mul_zero]
      · simp
    rw [hsum, genLucasMatrix_apply_zero n i, genLucasMatrix_apply_eq_sum]
    have hdim : k - (j : ℕ) = 0 + 1 := by omega
    rw [sum_fin_add_eq hdim, Fin.sum_univ_one]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.val_zero, CharP.cast_eq_zero,
      add_zero]
    congr 1
    omega

private theorem genFibMatrix_mul_genLucasMatrix {k : ℕ} (hk : 2 ≤ k) (m n : ℤ) :
    genFibMatrix k m * genLucasMatrix k n = genLucasMatrix k (m + n) := by
  induction m using Int.induction_on generalizing n with
  | zero =>
    rw [genFibMatrix_zero hk, Matrix.one_mul, zero_add]
  | succ m ih =>
    rw [← genFibMatrix_mul hk (m : ℤ) 1, genFibMatrix_one hk, Matrix.mul_assoc,
      genFibOne_mul_genLucasMatrix hk n, ih (n + 1)]
    congr 1
    omega
  | pred m ih =>
    have hneg1 : genFibMatrix k (-1) * genLucasMatrix k n = genLucasMatrix k (n - 1) := by
      calc
        genFibMatrix k (-1) * genLucasMatrix k n
            = genFibMatrix k (-1) * (genFibOne k * genLucasMatrix k (n - 1)) := by
              rw [genFibOne_mul_genLucasMatrix hk (n - 1), sub_add_cancel]
        _ = (genFibMatrix k (-1) * genFibMatrix k 1) * genLucasMatrix k (n - 1) := by
              rw [genFibMatrix_one hk, Matrix.mul_assoc]
        _ = genLucasMatrix k (n - 1) := by
              rw [genFibMatrix_neg_mul hk 1, Matrix.one_mul]
    have hsub : -(m : ℤ) - 1 = -(m : ℤ) + -1 := by omega
    rw [hsub, ← genFibMatrix_mul hk (-(m : ℤ)) (-1), Matrix.mul_assoc, hneg1, ih (n - 1)]
    congr 1
    omega

/-- Relation between generalized Lucas matrices and generalized Fibonacci matrices:
$L_k^{(n)} = Q_k^n L_k^{(0)}$ for all $k \ge 2$ and $n \in \mathbb{Z}$. -/
theorem genLucasMatrix_eq_fib_mul {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genLucasMatrix k n = genFibMatrix k n * genLucasMatrix k 0 := by
  simpa using (genFibMatrix_mul_genLucasMatrix hk n 0).symm

private theorem genLucasMatrix_mul_genFibMatrix {k : ℕ} (hk : 2 ≤ k) (m n : ℤ) :
    genLucasMatrix k m * genFibMatrix k n = genLucasMatrix k (m + n) := by
  induction n using Int.induction_on generalizing m with
  | zero =>
    rw [genFibMatrix_zero hk, Matrix.mul_one, add_zero]
  | succ n ih =>
    have hadd : (n : ℤ) + 1 = 1 + (n : ℤ) := by omega
    rw [hadd, ← genFibMatrix_mul hk 1 (n : ℤ), genFibMatrix_one hk, ← Matrix.mul_assoc,
      genLucasMatrix_mul_genFibOne hk m, ih (m + 1)]
    congr 1
    omega
  | pred n ih =>
    have hneg1 : genLucasMatrix k m * genFibMatrix k (-1) = genLucasMatrix k (m - 1) := by
      calc
        genLucasMatrix k m * genFibMatrix k (-1)
            = (genLucasMatrix k (m - 1) * genFibOne k) * genFibMatrix k (-1) := by
              rw [genLucasMatrix_mul_genFibOne hk (m - 1), sub_add_cancel]
        _ = genLucasMatrix k (m - 1) * (genFibMatrix k 1 * genFibMatrix k (-1)) := by
              rw [genFibMatrix_one hk, Matrix.mul_assoc]
        _ = genLucasMatrix k (m - 1) := by
              rw [genFibMatrix_mul_neg hk 1, Matrix.mul_one]
    have hsub : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by omega
    rw [hsub, ← genFibMatrix_mul hk (-1) (-(n : ℤ)), ← Matrix.mul_assoc, hneg1, ih (m - 1)]
    congr 1
    omega

/-- Commuting relation between generalized Lucas matrices and generalized Fibonacci matrices:
$L_k^{(n)} = L_k^{(0)} Q_k^n$ for all $k \ge 2$ and $n \in \mathbb{Z}$. -/
theorem genLucasMatrix_eq_mul_fib {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genLucasMatrix k n = genLucasMatrix k 0 * genFibMatrix k n := by
  simpa using (genLucasMatrix_mul_genFibMatrix hk 0 n).symm

/-- Erratum witness for the displayed $L_k^{(0)}$ template in `arXiv:2202.08156v1` at $k = 6$:
`displayedInitLucasMatrixSix` disagrees with `genLucasMatrix 6 0` at entries $(0, 3)$,
$(0, 4)$, and $(2, 3)$ (as does $2^{6-3} + 1 = 9 \ne 10$), and fails
$Q_6^1 L = L_6^{(1)}$. -/
theorem erratum_initial_lucas_matrix_six :
    displayedInitLucasMatrixSix 0 3 = 28 ∧ genLucasMatrix 6 0 0 3 = 25 ∧
      displayedInitLucasMatrixSix 0 4 = 24 ∧ genLucasMatrix 6 0 0 4 = 22 ∧
      displayedInitLucasMatrixSix 2 3 = 7 ∧ (2 : ℤ) ^ (6 - 3) + 1 = 9 ∧
      genLucasMatrix 6 0 2 3 = 10 ∧
      displayedInitLucasMatrixSix ≠ genLucasMatrix 6 0 ∧
      genFibOne 6 * displayedInitLucasMatrixSix ≠ genLucasMatrix 6 1 := by
  have h03_disp : displayedInitLucasMatrixSix 0 3 = 28 := by
    simp [displayedInitLucasMatrixSix]
  have h03_true : genLucasMatrix 6 0 0 3 = 25 := by
    simp only [genLucasMatrix_zero_apply (k := 6) (by omega)]
    norm_num
  have h04_disp : displayedInitLucasMatrixSix 0 4 = 24 := by
    simp [displayedInitLucasMatrixSix]
  have h04_true : genLucasMatrix 6 0 0 4 = 22 := by
    simp only [genLucasMatrix_zero_apply (k := 6) (by omega)]
    norm_num
  have h23_disp : displayedInitLucasMatrixSix 2 3 = 7 := by
    simp [displayedInitLucasMatrixSix]
  have h23_pat : (2 : ℤ) ^ (6 - 3) + 1 = 9 := by
    norm_num
  have h23_true : genLucasMatrix 6 0 2 3 = 10 := by
    simp only [genLucasMatrix_zero_apply (k := 6) (by omega)]
    norm_num
  have hne0 : displayedInitLucasMatrixSix ≠ genLucasMatrix 6 0 := by
    intro h
    have h03 := congrFun (congrFun h 0) 3
    omega
  have hne1 : genFibOne 6 * displayedInitLucasMatrixSix ≠ genLucasMatrix 6 1 := by
    intro h
    have hL1 : genLucasMatrix 6 1 = genFibOne 6 * genLucasMatrix 6 0 := by
      rw [genLucasMatrix_eq_fib_mul (by omega) 1, genFibMatrix_one (by omega)]
    rw [hL1] at h
    have h13_lhs : (genFibOne 6 * displayedInitLucasMatrixSix) ⟨1, by omega⟩ ⟨3, by omega⟩ =
        displayedInitLucasMatrixSix ⟨0, by omega⟩ ⟨3, by omega⟩ :=
      genFibOne_mul_apply_succ displayedInitLucasMatrixSix (by omega : 0 + 1 < 6) ⟨3, by omega⟩
    have h13_rhs : (genFibOne 6 * genLucasMatrix 6 0) ⟨1, by omega⟩ ⟨3, by omega⟩ =
        genLucasMatrix 6 0 ⟨0, by omega⟩ ⟨3, by omega⟩ :=
      genFibOne_mul_apply_succ (genLucasMatrix 6 0) (by omega : 0 + 1 < 6) ⟨3, by omega⟩
    have h13 := congrFun (congrFun h ⟨1, by omega⟩) ⟨3, by omega⟩
    rw [h13_lhs, h13_rhs] at h13
    change displayedInitLucasMatrixSix 0 3 = genLucasMatrix 6 0 0 3 at h13
    omega
  exact ⟨h03_disp, h03_true, h04_disp, h04_true, h23_disp, h23_pat, h23_true, hne0, hne1⟩

/-- Natural-number power identity $(L_k^{(1)})^n = L_k^{(n)} (L_k^{(0)})^{n-1}$ for $k \ge 2$ and
$n \ge 1$. -/
theorem genLucasMatrix_one_pow {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    genLucasMatrix k 1 ^ n = genLucasMatrix k n * genLucasMatrix k 0 ^ (n - 1) := by
  have hcomm : Commute (genFibMatrix k 1) (genLucasMatrix k 0) := by
    rw [Commute, SemiconjBy, ← genLucasMatrix_eq_fib_mul hk 1, ← genLucasMatrix_eq_mul_fib hk 1]
  rw [genLucasMatrix_eq_fib_mul hk 1, hcomm.mul_pow, genFibMatrix_one hk,
    genFibOne_pow_eq hk n]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ', ← Matrix.mul_assoc,
    ← genLucasMatrix_eq_fib_mul hk ((m + 1 : ℕ) : ℤ)]

/-- Integer power identity $(L_k^{(1)})^n = L_k^{(n)} (L_k^{(0)})^{n-1}$ over any commutative
ring $R$ in which $L_k^{(0)}$ is a unit, valid for all $n \in \mathbb{Z}$. -/
theorem genLucasMatrix_one_zpow_of_isUnit {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (h0 : IsUnit ((genLucasMatrix k 0).map (Int.cast : ℤ → R))) (n : ℤ) :
    ((genLucasMatrix k 1).map (Int.cast : ℤ → R)) ^ n =
      (genLucasMatrix k n).map (Int.cast : ℤ → R) *
        ((genLucasMatrix k 0).map (Int.cast : ℤ → R)) ^ (n - 1) := by
  let f : Matrix (Fin k) (Fin k) ℤ →+* Matrix (Fin k) (Fin k) R :=
    RingHom.mapMatrix (Int.castRingHom R)
  change (f (genLucasMatrix k 1)) ^ n = f (genLucasMatrix k n) * (f (genLucasMatrix k 0)) ^ (n - 1)
  have h0_det : IsUnit (f (genLucasMatrix k 0)).det :=
    (f (genLucasMatrix k 0)).isUnit_iff_isUnit_det.mp h0
  have hcomm : Commute (f (genFibMatrix k 1)) (f (genLucasMatrix k 0)) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← genLucasMatrix_eq_fib_mul hk 1,
      ← genLucasMatrix_eq_mul_fib hk 1]
  have h1 : f (genLucasMatrix k 1) = f (genFibMatrix k 1) * f (genLucasMatrix k 0) := by
    rw [← map_mul, genLucasMatrix_eq_fib_mul hk 1]
  have hq_zpow : ∀ z : ℤ, (f (genFibMatrix k 1)) ^ z = f (genFibMatrix k z) := by
    intro z
    have hq_inv : (f (genFibMatrix k 1))⁻¹ = f (genFibMatrix k (-1)) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [← map_mul, genFibMatrix_mul_neg hk 1, map_one]
    cases z with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, ← map_pow, genFibMatrix_one hk,
        genFibOne_pow_eq hk m]
    | negSucc m =>
      rw [zpow_negSucc, ← Matrix.inv_pow', hq_inv, ← map_pow, genFibMatrix_neg_one hk,
        genFibNegOne_pow_eq hk (m + 1)]
      congr 2
  have hl0_pow : f (genLucasMatrix k 0) ^ n =
      f (genLucasMatrix k 0) * f (genLucasMatrix k 0) ^ (n - 1) := by
    have hn : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn, Matrix.zpow_add_one h0_det (n - 1)]
    exact (Matrix.Commute.zpow_self (f (genLucasMatrix k 0)) (n - 1)).eq
  rw [h1, Matrix.Commute.mul_zpow hcomm n, hq_zpow n, hl0_pow, ← Matrix.mul_assoc, ← map_mul,
    ← genLucasMatrix_eq_fib_mul hk n]

/-- Determinant formula $\det(L_k^{(n)}) = ((-1)^{k-1})^n \det(L_k^{(0)})$ for all $k \ge 2$
and $n \in \mathbb{Z}$. -/
theorem det_genLucasMatrix {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    (genLucasMatrix k n).det =
      ((((-1 : ℤˣ) ^ (k - 1)) ^ n : ℤˣ) : ℤ) * (genLucasMatrix k 0).det := by
  rw [genLucasMatrix_eq_fib_mul hk n, Matrix.det_mul, det_genFibMatrix hk n]

/-- Determinant invariance $\det(L_k^{(n)}) = \det(L_k^{(0)})$ when $k \ge 2$ is odd. -/
theorem det_genLucasMatrix_of_odd {k : ℕ} (hk : 2 ≤ k) (hk_odd : Odd k) (n : ℤ) :
    (genLucasMatrix k n).det = (genLucasMatrix k 0).det := by
  rw [det_genLucasMatrix hk n]
  obtain ⟨m, rfl⟩ := hk_odd
  have h1 : (-1 : ℤˣ) ^ (2 * m + 1 - 1) = 1 := by
    have hev : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hev, pow_mul]
    simp
  rw [h1, one_zpow, Units.val_one, one_mul]

/-- Determinant alternating-sign formula $\det(L_k^{(n)}) = (-1)^n \det(L_k^{(0)})$ when
$k \ge 2$ is even. -/
theorem det_genLucasMatrix_of_even {k : ℕ} (hk : 2 ≤ k) (hk_even : Even k) (n : ℤ) :
    (genLucasMatrix k n).det =
      (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) * (genLucasMatrix k 0).det := by
  rw [det_genLucasMatrix hk n]
  obtain ⟨m, rfl⟩ := hk_even
  obtain ⟨q, hq⟩ : ∃ q, m + m - 1 = 2 * q + 1 := ⟨m - 1, by omega⟩
  rw [hq, pow_add, pow_mul]
  simp

/-- Determinant alternating-sign formula for nonnegative indices when $k \ge 2$ is even:
$\det(L_k^{(n)}) = (-1)^n \det(L_k^{(0)})$. -/
theorem det_genLucasMatrix_of_even_natCast {k : ℕ} (hk : 2 ≤ k) (hk_even : Even k) (n : ℕ) :
    (genLucasMatrix k n).det = (-1 : ℤ) ^ n * (genLucasMatrix k 0).det := by
  rw [det_genLucasMatrix_of_even hk hk_even n]
  simp

/-- Determinant alternating-sign formula cast into any division ring $K$ when $k \ge 2$ is even:
$\det(L_k^{(n)}) = (-1)^n \det(L_k^{(0)})$. -/
theorem det_genLucasMatrix_of_even_cast {K : Type*} [DivisionRing K] {k : ℕ} (hk : 2 ≤ k)
    (hk_even : Even k) (n : ℤ) :
    (((genLucasMatrix k n).det : ℤ) : K) =
      (-1 : K) ^ n * (((genLucasMatrix k 0).det : ℤ) : K) := by
  rw [genLucasMatrix_eq_fib_mul hk n, Matrix.det_mul, Int.cast_mul, det_genFibMatrix_cast hk n]
  obtain ⟨m, rfl⟩ := hk_even
  obtain ⟨q, hq⟩ : ∃ q, m + m - 1 = 2 * q + 1 := ⟨m - 1, by omega⟩
  rw [hq, pow_add, pow_mul]
  simp

/-- Multiplicative law $L_k^{(m)} L_k^{(n)} = L_k^{(m+n)} L_k^{(0)}$ for all $k \ge 2$ and
$m, n \in \mathbb{Z}$. -/
theorem genLucasMatrix_mul {k : ℕ} (hk : 2 ≤ k) (m n : ℤ) :
    genLucasMatrix k m * genLucasMatrix k n = genLucasMatrix k (m + n) * genLucasMatrix k 0 := by
  calc
    genLucasMatrix k m * genLucasMatrix k n
        = (genFibMatrix k m * genLucasMatrix k 0) * (genFibMatrix k n * genLucasMatrix k 0) := by
          rw [genLucasMatrix_eq_fib_mul hk m, genLucasMatrix_eq_fib_mul hk n]
    _ = genFibMatrix k m * (genLucasMatrix k 0 * genFibMatrix k n) * genLucasMatrix k 0 := by
          simp only [Matrix.mul_assoc]
    _ = genFibMatrix k m * (genFibMatrix k n * genLucasMatrix k 0) * genLucasMatrix k 0 := by
          rw [← genLucasMatrix_eq_mul_fib hk n, genLucasMatrix_eq_fib_mul hk n]
    _ = (genFibMatrix k m * genFibMatrix k n) * genLucasMatrix k 0 * genLucasMatrix k 0 := by
          simp only [Matrix.mul_assoc]
    _ = genLucasMatrix k (m + n) * genLucasMatrix k 0 := by
          rw [genFibMatrix_mul hk m n, ← genLucasMatrix_eq_fib_mul hk (m + n)]

/-- Commutativity of generalized Lucas matrices: $L_k^{(m)} L_k^{(n)} = L_k^{(n)} L_k^{(m)}$
for all $k \ge 2$ and $m, n \in \mathbb{Z}$. -/
theorem commute_genLucasMatrix {k : ℕ} (hk : 2 ≤ k) (m n : ℤ) :
    Commute (genLucasMatrix k m) (genLucasMatrix k n) := by
  rw [Commute, SemiconjBy, genLucasMatrix_mul hk m n, genLucasMatrix_mul hk n m, add_comm]

/-- Commutativity with the initial generalized Lucas matrix:
$L_k^{(n)} L_k^{(0)} = L_k^{(0)} L_k^{(n)}$ for all $k \ge 2$ and $n \in \mathbb{Z}$. -/
theorem commute_genLucasMatrix_zero {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    Commute (genLucasMatrix k n) (genLucasMatrix k 0) :=
  commute_genLucasMatrix hk n 0

/-- Opposite-index product relation $L_k^{(n)} L_k^{(-n)} = (L_k^{(0)})^2$ for all $k \ge 2$
and $n \in \mathbb{Z}$. -/
theorem genLucasMatrix_mul_neg {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genLucasMatrix k n * genLucasMatrix k (-n) = genLucasMatrix k 0 ^ 2 := by
  rw [genLucasMatrix_mul hk n (-n), add_neg_cancel, sq]

/-- Opposite-index product relation $L_k^{(-n)} L_k^{(n)} = (L_k^{(0)})^2$ for all $k \ge 2$
and $n \in \mathbb{Z}$. -/
theorem genLucasMatrix_neg_mul {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    genLucasMatrix k (-n) * genLucasMatrix k n = genLucasMatrix k 0 ^ 2 := by
  rw [genLucasMatrix_mul hk (-n) n, neg_add_cancel, sq]

/-- Generalized Lucas matrix $L_k^{(n)}$ with entries cast into a commutative ring $R$. -/
def genLucasMatrixR (R : Type*) [CommRing R] (k : ℕ) (n : ℤ) : Matrix (Fin k) (Fin k) R :=
  (genLucasMatrix k n).map Int.cast

/-- Definitional unfolding of `genLucasMatrixR`. -/
theorem genLucasMatrixR_def (R : Type*) [CommRing R] (k : ℕ) (n : ℤ) :
    genLucasMatrixR R k n = (genLucasMatrix k n).map Int.cast :=
  rfl

/-- Entry evaluation of `genLucasMatrixR`. -/
@[simp, grind =]
theorem genLucasMatrixR_apply (R : Type*) [CommRing R] (k : ℕ) (n : ℤ) (i j : Fin k) :
    genLucasMatrixR R k n i j = (genLucasMatrix k n i j : R) :=
  rfl

/-- Right inverse identity $L_k^{(n)} \bigl(L_k^{(-n)} ((L_k^{(0)})^2)^{-1}\bigr) = I_k$ over any
commutative ring $R$ in which $(L_k^{(0)})^2$ is a unit. -/
theorem genLucasMatrixR_mul_inv {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (hH : IsUnit (genLucasMatrixR R k 0 ^ 2)) (n : ℤ) :
    genLucasMatrixR R k n * (genLucasMatrixR R k (-n) * (genLucasMatrixR R k 0 ^ 2)⁻¹) = 1 := by
  let f : Matrix (Fin k) (Fin k) ℤ →+* Matrix (Fin k) (Fin k) R :=
    RingHom.mapMatrix (Int.castRingHom R)
  have hH_det : IsUnit (genLucasMatrixR R k 0 ^ 2).det :=
    (genLucasMatrixR R k 0 ^ 2).isUnit_iff_isUnit_det.mp hH
  have hprod : genLucasMatrixR R k n * genLucasMatrixR R k (-n) = genLucasMatrixR R k 0 ^ 2 := by
    change f (genLucasMatrix k n) * f (genLucasMatrix k (-n)) = f (genLucasMatrix k 0) ^ 2
    rw [← map_mul, ← map_pow, genLucasMatrix_mul_neg hk n]
  rw [← Matrix.mul_assoc, hprod, Matrix.mul_nonsing_inv _ hH_det]

/-- Left inverse identity $\bigl(L_k^{(-n)} ((L_k^{(0)})^2)^{-1}\bigr) L_k^{(n)} = I_k$ over any
commutative ring $R$ in which $(L_k^{(0)})^2$ is a unit. -/
theorem inv_mul_genLucasMatrixR {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (hH : IsUnit (genLucasMatrixR R k 0 ^ 2)) (n : ℤ) :
    (genLucasMatrixR R k (-n) * (genLucasMatrixR R k 0 ^ 2)⁻¹) * genLucasMatrixR R k n = 1 :=
  mul_eq_one_comm.mp (genLucasMatrixR_mul_inv hk hH n)

/-- Explicit inverse formula $(L_k^{(n)})^{-1} = L_k^{(-n)} ((L_k^{(0)})^2)^{-1}$ over any
commutative ring $R$ in which $(L_k^{(0)})^2$ is a unit. -/
theorem inv_genLucasMatrixR {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (hH : IsUnit (genLucasMatrixR R k 0 ^ 2)) (n : ℤ) :
    (genLucasMatrixR R k n)⁻¹ = genLucasMatrixR R k (-n) * (genLucasMatrixR R k 0 ^ 2)⁻¹ :=
  Matrix.inv_eq_right_inv (genLucasMatrixR_mul_inv hk hH n)

/-! ### 5. Modular reduction of integer matrices -/

/-- Entrywise reduction of an integer matrix modulo $p$ into `ZMod p`. -/
def matMod {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (p : ℕ) : Matrix (Fin m) (Fin n) (ZMod p) :=
  A.map Int.cast

/-- Entrywise integer remainder reduction of an integer matrix modulo $p$. -/
def matIntMod {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (p : ℕ) : Matrix (Fin m) (Fin n) ℤ :=
  A.map (· % (p : ℤ))

/-- Definitional unfolding of `matMod`. -/
theorem matMod_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (p : ℕ) :
    matMod A p = A.map Int.cast :=
  rfl

/-- Definitional unfolding of `matIntMod`. -/
theorem matIntMod_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (p : ℕ) :
    matIntMod A p = A.map (· % (p : ℤ)) :=
  rfl

/-- Entry evaluation of `matMod`. -/
@[simp, grind =]
theorem matMod_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (p : ℕ) (i : Fin m) (j : Fin n) :
    matMod A p i j = (A i j : ZMod p) :=
  rfl

/-- Entry evaluation of `matIntMod`. -/
@[simp, grind =]
theorem matIntMod_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (p : ℕ) (i : Fin m) (j : Fin n) :
    matIntMod A p i j = A i j % (p : ℤ) :=
  rfl

/-- Determinant commutes with entrywise reduction into `ZMod p`. -/
theorem det_matMod {k : ℕ} (L : Matrix (Fin k) (Fin k) ℤ) (p : ℕ) :
    (matMod L p).det = (L.det : ZMod p) :=
  ((Int.castRingHom (ZMod p)).map_det L).symm

/-- Determinant commutes with entrywise integer remainder reduction modulo $p$. -/
theorem det_matIntMod {k : ℕ} (L : Matrix (Fin k) (Fin k) ℤ) (p : ℕ) :
    (matIntMod L p).det % (p : ℤ) = L.det % (p : ℤ) := by
  rw [← ZMod.intCast_eq_intCast_iff']
  rw [← det_matMod (matIntMod L p) p, ← det_matMod L p]
  congr 1
  ext i j
  simp [ZMod.intCast_mod]

/-! ### 6. Benchmark sanity checks and non-vacuity -/

/-- Benchmark values of the $2$-step generalized Lucas sequence:
$l_{2,-1} = -1, l_{2,0} = 2, l_{2,1} = 1, l_{2,2} = 3, l_{2,3} = 4, l_{2,4} = 7$. -/
theorem genLucas_two_benchmark :
    genLucas 2 (-1) = -1 ∧ genLucas 2 0 = 2 ∧ genLucas 2 1 = 1 ∧
      genLucas 2 2 = 3 ∧ genLucas 2 3 = 4 ∧ genLucas 2 4 = 7 := by
  have hm1 : genLucas 2 (-1) = -1 :=
    genLucas_neg_of_lt (k := 2) (by omega) (m := 1) (by omega) (by omega)
  have h0 : genLucas 2 0 = 2 := by
    simpa using genLucas_zero (k := 2) (by omega)
  have h1 : genLucas 2 1 = 1 := by
    simpa using genLucas_pos_lt (k := 2) (by omega) (r := 1) (by omega) (by omega)
  have h2 : genLucas 2 2 = 3 := by
    have hr := genLucas_add (k := 2) (by omega) 0
    rw [Fin.sum_univ_two] at hr
    simpa [h0, h1] using hr
  have h3 : genLucas 2 3 = 4 := by
    have hr := genLucas_add (k := 2) (by omega) 1
    rw [Fin.sum_univ_two] at hr
    simpa [h1, h2] using hr
  have h4 : genLucas 2 4 = 7 := by
    have hr := genLucas_add (k := 2) (by omega) 2
    rw [Fin.sum_univ_two] at hr
    simpa [h2, h3] using hr
  exact ⟨hm1, h0, h1, h2, h3, h4⟩

/-- Benchmark values of the $3$-step generalized Lucas sequence:
$l_{3,-1} = -1, l_{3,0} = 3, l_{3,1} = 1, l_{3,2} = 3, l_{3,3} = 7, l_{3,4} = 11, l_{3,5} = 21$. -/
theorem genLucas_three_benchmark :
    genLucas 3 (-1) = -1 ∧ genLucas 3 0 = 3 ∧ genLucas 3 1 = 1 ∧
      genLucas 3 2 = 3 ∧ genLucas 3 3 = 7 ∧ genLucas 3 4 = 11 ∧ genLucas 3 5 = 21 := by
  have hm1 : genLucas 3 (-1) = -1 :=
    genLucas_neg_of_lt (k := 3) (by omega) (m := 1) (by omega) (by omega)
  have h0 : genLucas 3 0 = 3 := by
    simpa using genLucas_zero (k := 3) (by omega)
  have h1 : genLucas 3 1 = 1 := by
    simpa using genLucas_pos_lt (k := 3) (by omega) (r := 1) (by omega) (by omega)
  have h2 : genLucas 3 2 = 3 := by
    simpa using genLucas_pos_lt (k := 3) (by omega) (r := 2) (by omega) (by omega)
  have h3 : genLucas 3 3 = 7 := by
    have hr := genLucas_add (k := 3) (by omega) 0
    rw [Fin.sum_univ_three] at hr
    simpa [h0, h1, h2] using hr
  have h4 : genLucas 3 4 = 11 := by
    have hr := genLucas_add (k := 3) (by omega) 1
    rw [Fin.sum_univ_three] at hr
    simpa [h1, h2, h3] using hr
  have h5 : genLucas 3 5 = 21 := by
    have hr := genLucas_add (k := 3) (by omega) 2
    rw [Fin.sum_univ_three] at hr
    simpa [h2, h3, h4] using hr
  exact ⟨hm1, h0, h1, h2, h3, h4, h5⟩

/-- Determinant of the initial $3 \times 3$ generalized Lucas matrix: $\det(L_3^{(0)}) = 44$. -/
theorem det_genLucasMatrix_three_zero : (genLucasMatrix 3 0).det = 44 := by
  rw [genLucasMatrix_three_zero, Matrix.det_fin_three]
  norm_num

/-- Non-vacuity benchmark: $(L_3^{(0)})^2$ is a unit over $\mathbb{Z}/37\mathbb{Z}$
(with $\det(L_3^{(0)}) = 44$ and $44^2 \equiv 12 \not\equiv 0 \pmod{37}$), witnessing that the
invertibility hypothesis holds on concrete finite-ring parameters. -/
theorem isUnit_genLucasMatrixR_three_zero_sq_zmod_37 :
    IsUnit (genLucasMatrixR (ZMod 37) 3 0 ^ 2) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (genLucasMatrixR (ZMod 37) 3 0 ^ 2).det = (12 : ZMod 37) := by
    have hmap : genLucasMatrixR (ZMod 37) 3 0 = matMod (genLucasMatrix 3 0) 37 := rfl
    rw [hmap, Matrix.det_pow, det_matMod, det_genLucasMatrix_three_zero]
    decide
  rw [hdet]
  exact IsUnit.of_mul_eq_one (34 : ZMod 37) (by decide)

end Papers.arxiv_2202_08156
