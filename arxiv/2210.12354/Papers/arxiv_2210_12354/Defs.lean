module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Reshma Sanjhira, "On the
   matrix function $_pR_q(A, B; z)$ and its fractional calculus properties", arXiv:2210.12354,
   https://arxiv.org/abs/2210.12354, DOI: https://doi.org/10.46298/cm.10205. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixBeta

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Core Definitions and Power-Series Calculus for ${}_pR_q(A, B; z)$

This module defines the non-commutative ordered matrix product `orderedMatProd`, the denominator
invertibility predicate `IsDenomInvertible`, the series coefficient `pRqCoeff`, the general term
`pRqTerm`, and the matrix function `pRq` (${}_pR_q(A, B; z)$, Eq. (3.1)) of Dwivedi–Sanjhira
(`arXiv:2210.12354`), together with termwise complex and real power-series differentiation lemmas
inside any open disk of absolute convergence.

## Main declarations

* `Papers.arxiv_2210_12354.orderedMatProd`, `orderedPrefix`, `orderedSuffix`: ordered finite
  matrix products $\prod_{i=0}^{k-1} M_i$ and prefix/suffix splitting API.
* `Papers.arxiv_2210_12354.IsDenomInvertible`: invertibility of $D_j + k I$ for all $k \ge 0$.
* `Papers.arxiv_2210_12354.pRqCoeff`, `pRqTerm`, `pRq`: Eq. (3.1) series representation of
  ${}_pR_q(A, B; z)$.
* `Papers.arxiv_2210_12354.iteratedDeriv_tsum_pow_div_factorial`,
  `Papers.arxiv_2210_12354.iteratedDeriv_pRq_of_summable`: termwise $k$-th derivative of
  $\sum_{n \ge 0} \frac{z^n}{n!} M_n$ on open convergence disks.

## Source correspondence

* `CiM-573-Dwivedi_Sanjhira.tex` (Section 3, Eq. (3.1), L125–L132).

## Formalization Notes

None in this definitions module. See `README.md#formalization-notes` for errata and
counterexamples in downstream sections.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2210_12354

/-! ### 1. Ordered Finite Matrix Products -/

section OrderedProd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Non-commutative ordered matrix product `M 0 * M 1 * ... * M (k - 1)` in `Matrix ι ι ℂ`. -/
def orderedMatProd {k : ℕ} (M : Fin k → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (List.ofFn M).prod

/-- Definitional unfolding of `orderedMatProd`. -/
theorem orderedMatProd_def {k : ℕ} (M : Fin k → Matrix ι ι ℂ) :
    orderedMatProd M = (List.ofFn M).prod := by
  rw [orderedMatProd]

/-- Prefix product `M 0 * ... * M (i - 1)` preceding index `i : Fin k`. -/
def orderedPrefix {k : ℕ} (M : Fin k → Matrix ι ι ℂ) (i : Fin k) : Matrix ι ι ℂ :=
  ((List.ofFn M).take i).prod

/-- Definitional unfolding of `orderedPrefix`. -/
theorem orderedPrefix_def {k : ℕ} (M : Fin k → Matrix ι ι ℂ) (i : Fin k) :
    orderedPrefix M i = ((List.ofFn M).take i).prod := by
  rw [orderedPrefix]

/-- Suffix product `M (i + 1) * ... * M (k - 1)` following index `i : Fin k`. -/
def orderedSuffix {k : ℕ} (M : Fin k → Matrix ι ι ℂ) (i : Fin k) : Matrix ι ι ℂ :=
  ((List.ofFn M).drop (i + 1)).prod

/-- Definitional unfolding of `orderedSuffix`. -/
theorem orderedSuffix_def {k : ℕ} (M : Fin k → Matrix ι ι ℂ) (i : Fin k) :
    orderedSuffix M i = ((List.ofFn M).drop (i + 1)).prod := by
  rw [orderedSuffix]

/-- Empty ordered product equals `1`. -/
@[simp]
theorem orderedMatProd_zero (M : Fin 0 → Matrix ι ι ℂ) :
    orderedMatProd M = 1 := by
  simp [orderedMatProd_def]

/-- Singleton ordered product equals `M 0`. -/
@[simp]
theorem orderedMatProd_one (M : Fin 1 → Matrix ι ι ℂ) :
    orderedMatProd M = M 0 := by
  simp [orderedMatProd_def, List.ofFn_succ]

/-- Ordered product of two matrices. -/
theorem orderedMatProd_two (M : Fin 2 → Matrix ι ι ℂ) :
    orderedMatProd M = M 0 * M 1 := by
  simp [orderedMatProd_def, List.ofFn_succ]

/-- Ordered product of constant `1` matrices equals `1`. -/
@[simp]
theorem orderedMatProd_const_one (k : ℕ) :
    orderedMatProd (fun _ : Fin k ↦ (1 : Matrix ι ι ℂ)) = 1 := by
  rw [orderedMatProd_def]
  induction k with
  | zero => simp
  | succ k _ => simp [List.ofFn_succ]

/-- Left peeling of `orderedMatProd`. -/
theorem orderedMatProd_succ_left {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℂ) :
    orderedMatProd M = M 0 * orderedMatProd (fun i : Fin k ↦ M i.succ) := by
  rw [orderedMatProd_def, orderedMatProd_def, List.ofFn_succ, List.prod_cons]

/-- Right peeling of `orderedMatProd`. -/
theorem orderedMatProd_succ_right {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℂ) :
    orderedMatProd M = orderedMatProd (fun i : Fin k ↦ M i.castSucc) * M (Fin.last k) := by
  rw [orderedMatProd_def, orderedMatProd_def, List.ofFn_succ', List.concat_eq_append,
    List.prod_append, List.prod_cons, List.prod_nil, Matrix.mul_one]

/-- Splitting `orderedMatProd M` around index `i : Fin k`. -/
theorem orderedMatProd_eq_prefix_mul_suffix {k : ℕ} (M : Fin k → Matrix ι ι ℂ) (i : Fin k) :
    orderedMatProd M = orderedPrefix M i * M i * orderedSuffix M i := by
  rw [orderedMatProd_def, orderedPrefix_def, orderedSuffix_def]
  have hi : (i : ℕ) < (List.ofFn M).length := by simp
  have h1 : (List.ofFn M).take i ++ [(List.ofFn M)[i.val]] = (List.ofFn M).take (i.val + 1) :=
    List.take_append_getElem hi
  have h2 : (List.ofFn M).take (i.val + 1) ++ (List.ofFn M).drop (i.val + 1) = List.ofFn M :=
    List.take_append_drop (i.val + 1) (List.ofFn M)
  have hsplit : List.ofFn M = (List.ofFn M).take i ++ (M i :: (List.ofFn M).drop (i + 1)) := by
    have h := h2.symm
    rw [← h1, List.append_assoc, List.singleton_append, List.getElem_ofFn] at h
    exact h
  conv_lhs => rw [hsplit]
  rw [List.prod_append, List.prod_cons, Matrix.mul_assoc]

/-- `orderedPrefix` does not depend on the entry at `i`. -/
@[simp]
theorem orderedPrefix_update {k : ℕ} (M : Fin k → Matrix ι ι ℂ) (i : Fin k)
    (X : Matrix ι ι ℂ) :
    orderedPrefix (Function.update M i X) i = orderedPrefix M i := by
  rw [orderedPrefix_def, orderedPrefix_def]
  congr 1
  refine List.ext_getElem (by simp) fun m hm1 _ ↦ ?_
  simp only [List.length_take, List.length_ofFn, lt_min_iff] at hm1
  simp only [List.getElem_take, List.getElem_ofFn]
  exact Function.update_of_ne (f := M) (v := X)
    (Fin.ne_of_lt (show (⟨m, hm1.2⟩ : Fin k) < i from hm1.1))

/-- `orderedSuffix` does not depend on the entry at `i`. -/
@[simp]
theorem orderedSuffix_update {k : ℕ} (M : Fin k → Matrix ι ι ℂ) (i : Fin k)
    (X : Matrix ι ι ℂ) :
    orderedSuffix (Function.update M i X) i = orderedSuffix M i := by
  rw [orderedSuffix_def, orderedSuffix_def]
  congr 1
  refine List.ext_getElem (by simp) fun m hm1 _ ↦ ?_
  simp only [List.length_drop, List.length_ofFn] at hm1
  have hm_k : (i : ℕ) + 1 + m < k := by omega
  simp only [List.getElem_drop, List.getElem_ofFn]
  have hne : (⟨(i : ℕ) + 1 + m, hm_k⟩ : Fin k) ≠ i := by
    intro heq
    have := congrArg Fin.val heq
    simp only at this
    omega
  exact Function.update_of_ne hne X M

/-- Evaluating `orderedMatProd` with entry `i` updated to `X`. -/
theorem orderedMatProd_update {k : ℕ} (M : Fin k → Matrix ι ι ℂ) (i : Fin k)
    (X : Matrix ι ι ℂ) :
    orderedMatProd (Function.update M i X) = orderedPrefix M i * X * orderedSuffix M i := by
  rw [orderedMatProd_eq_prefix_mul_suffix _ i, orderedPrefix_update, orderedSuffix_update,
    Function.update_self]

/-- Congruence of `orderedMatProd`. -/
theorem orderedMatProd_congr {k : ℕ} {M N : Fin k → Matrix ι ι ℂ} (h : ∀ i, M i = N i) :
    orderedMatProd M = orderedMatProd N := by
  congr 1; exact funext h

private lemma commute_list_prod_right {X : Matrix ι ι ℂ} {l : List (Matrix ι ι ℂ)}
    (h : ∀ a ∈ l, Commute X a) : Commute X l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [List.prod_cons]
    exact h.1.mul_right (ih h.2)

/-- If `X` commutes with every `M m` for `m < i`, then `X` commutes with `orderedPrefix M i`. -/
theorem commute_orderedPrefix {k : ℕ} {M : Fin k → Matrix ι ι ℂ} {i : Fin k}
    {X : Matrix ι ι ℂ} (h : ∀ m : Fin k, m < i → Commute X (M m)) :
    Commute X (orderedPrefix M i) := by
  rw [orderedPrefix_def]
  refine commute_list_prod_right fun a ha ↦ ?_
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ha
  simp only [List.length_take, List.length_ofFn, lt_min_iff] at hm
  simp only [List.getElem_take, List.getElem_ofFn]
  exact h ⟨m, hm.2⟩ hm.1

/-- If `X` commutes with every `M m` for `i < m`, then `X` commutes with `orderedSuffix M i`. -/
theorem commute_orderedSuffix {k : ℕ} {M : Fin k → Matrix ι ι ℂ} {i : Fin k}
    {X : Matrix ι ι ℂ} (h : ∀ m : Fin k, i < m → Commute X (M m)) :
    Commute X (orderedSuffix M i) := by
  rw [orderedSuffix_def]
  refine commute_list_prod_right fun a ha ↦ ?_
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ha
  simp only [List.length_drop, List.length_ofFn] at hm
  have hm_k : (i : ℕ) + 1 + m < k := by omega
  simp only [List.getElem_drop, List.getElem_ofFn]
  exact h ⟨(i : ℕ) + 1 + m, hm_k⟩ (by simp [Fin.lt_def]; omega)

/-- If `X` commutes with every `M i`, then `X` commutes with `orderedMatProd M`. -/
theorem commute_orderedMatProd {k : ℕ} {M : Fin k → Matrix ι ι ℂ} {X : Matrix ι ι ℂ}
    (h : ∀ i : Fin k, Commute X (M i)) :
    Commute X (orderedMatProd M) := by
  rw [orderedMatProd_def]
  refine commute_list_prod_right fun a ha ↦ ?_
  rw [List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  exact h i

/-- Pointwise multiplication of commuting ordered products factors as `orderedMatProd M * N`. -/
theorem orderedMatProd_mul {k : ℕ} {M N : Fin k → Matrix ι ι ℂ}
    (hcomm : ∀ i j : Fin k, Commute (M j) (N i)) :
    orderedMatProd (fun i ↦ M i * N i) = orderedMatProd M * orderedMatProd N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [orderedMatProd_succ_left, orderedMatProd_succ_left (M := M),
      orderedMatProd_succ_left (M := N),
      ih (fun i j ↦ hcomm i.succ j.succ)]
    have h1 : Commute (orderedMatProd fun i : Fin k ↦ M i.succ) (N 0) :=
      (commute_orderedMatProd fun i ↦ (hcomm 0 i.succ).symm).symm
    calc M 0 * N 0 * ((orderedMatProd fun i : Fin k ↦ M i.succ) *
            orderedMatProd fun i : Fin k ↦ N i.succ)
        = M 0 * (N 0 * (orderedMatProd fun i : Fin k ↦ M i.succ)) *
            orderedMatProd fun i : Fin k ↦ N i.succ := by
          simp only [Matrix.mul_assoc]
      _ = M 0 * ((orderedMatProd fun i : Fin k ↦ M i.succ) * N 0) *
            orderedMatProd fun i : Fin k ↦ N i.succ := by
          rw [h1.eq]
      _ = M 0 * (orderedMatProd fun i : Fin k ↦ M i.succ) *
            (N 0 * orderedMatProd fun i : Fin k ↦ N i.succ) := by
          simp only [Matrix.mul_assoc]

/-- Euclidean operator norm bound on `orderedMatProd`. -/
theorem l2_opNorm_orderedMatProd_le {k : ℕ} (M : Fin k → Matrix ι ι ℂ) :
    ‖orderedMatProd M‖ ≤ ∏ i : Fin k, ‖M i‖ := by
  induction k with
  | zero =>
    rw [orderedMatProd_zero, Finset.univ_eq_empty, Finset.prod_empty,
      ← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | succ k ih =>
    rw [orderedMatProd_succ_left, Fin.prod_univ_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (ih (fun i ↦ M i.succ)) (norm_nonneg _))

end OrderedProd

/-! ### 2. Definition of ${}_pR_q(A, B; z)$ and Denominator Invertibility -/

section PRqDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Standing denominator invertibility condition from Section 3 of `arXiv:2210.12354`:
$D_j + k I$ is invertible for every $j$ and every integer $k \ge 0$. -/
def IsDenomInvertible {q : ℕ} (D : Fin q → Matrix ι ι ℂ) : Prop :=
  ∀ (j : Fin q) (k : ℕ), IsUnit (D j + (k : ℂ) • (1 : Matrix ι ι ℂ)).det

/-- Definitional unfolding of `IsDenomInvertible`. -/
theorem isDenomInvertible_def {q : ℕ} (D : Fin q → Matrix ι ι ℂ) :
    IsDenomInvertible D = ∀ (j : Fin q) (k : ℕ),
      IsUnit (D j + (k : ℂ) • (1 : Matrix ι ι ℂ)).det := by
  rw [IsDenomInvertible]

/-- Characterization of `IsDenomInvertible`. -/
theorem isDenomInvertible_iff {q : ℕ} {D : Fin q → Matrix ι ι ℂ} :
    IsDenomInvertible D ↔ ∀ (j : Fin q) (k : ℕ),
      IsUnit (D j + (k : ℂ) • (1 : Matrix ι ι ℂ)).det := by
  rw [isDenomInvertible_def]

/-- Positive stability of all denominator matrices implies `IsDenomInvertible`. -/
theorem IsDenomInvertible.of_isPositiveStable {q : ℕ} {D : Fin q → Matrix ι ι ℂ}
    (hD : ∀ j, (D j).IsPositiveStable) : IsDenomInvertible D :=
  fun j k ↦ ((hD j).add_natCast k).isUnit_det

/-- `IsDenomInvertible` guarantees invertibility of `(D j)_n` for all `j` and `n`. -/
theorem IsDenomInvertible.pochhammer_isUnit_det {q : ℕ} {D : Fin q → Matrix ι ι ℂ}
    (hD : IsDenomInvertible D) (j : Fin q) (n : ℕ) :
    IsUnit (Matrix.pochhammer (D j) n).det :=
  Matrix.pochhammer_isUnit_det n fun k _ ↦ hD j k

/-- The `n`-th matrix coefficient
$\Gamma^{-1}(n A + B) (C_1)_n \cdots (C_p)_n (D_1)_n^{-1} \cdots (D_q)_n^{-1}$ in Eq. (3.1). -/
def pRqCoeff {p q : ℕ} (A B : Matrix ι ι ℂ) (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  Matrix.invGamma (n • A + B) *
    orderedMatProd (fun i : Fin p ↦ Matrix.pochhammer (C i) n) *
    orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹)

/-- Definitional unfolding of `pRqCoeff`. -/
theorem pRqCoeff_def {p q : ℕ} (A B : Matrix ι ι ℂ) (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (n : ℕ) :
    pRqCoeff A B C D n =
      Matrix.invGamma (n • A + B) *
        orderedMatProd (fun i : Fin p ↦ Matrix.pochhammer (C i) n) *
        orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹) := by
  rw [pRqCoeff]

/-- At `n = 0`, `pRqCoeff A B C D 0 = Matrix.invGamma B`. -/
@[simp]
theorem pRqCoeff_zero {p q : ℕ} (A B : Matrix ι ι ℂ) (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) :
    pRqCoeff A B C D 0 = Matrix.invGamma B := by
  simp [pRqCoeff_def]

/-- The `n`-th general term of the series Eq. (3.1) for ${}_pR_q(A, B; z)$. -/
def pRqTerm {p q : ℕ} (A B : Matrix ι ι ℂ) (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (z : ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  (z ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D n

/-- Definitional unfolding of `pRqTerm`. -/
theorem pRqTerm_def {p q : ℕ} (A B : Matrix ι ι ℂ) (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (z : ℂ) (n : ℕ) :
    pRqTerm A B C D z n = (z ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D n := by
  rw [pRqTerm]

/-- At `n = 0`, `pRqTerm A B C D z 0 = Matrix.invGamma B`. -/
@[simp]
theorem pRqTerm_zero {p q : ℕ} (A B : Matrix ι ι ℂ) (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (z : ℂ) :
    pRqTerm A B C D z 0 = Matrix.invGamma B := by
  simp [pRqTerm_def]

/-- At `z = 0`, `pRqTerm` vanishes for every `n ≥ 1`. -/
theorem pRqTerm_zero_z_succ {p q : ℕ} (A B : Matrix ι ι ℂ) (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (n : ℕ) :
    pRqTerm A B C D 0 (n + 1) = 0 := by
  simp [pRqTerm_def]

/-- The matrix function ${}_pR_q(A, B; z)$ defined in Eq. (3.1) of `arXiv:2210.12354`. -/
def pRq {p q : ℕ} (A B : Matrix ι ι ℂ) (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  ∑' n : ℕ, pRqTerm A B C D z n

/-- Definitional unfolding of `pRq`. -/
theorem pRq_def {p q : ℕ} (A B : Matrix ι ι ℂ) (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (z : ℂ) :
    pRq A B C D z = ∑' n : ℕ, pRqTerm A B C D z n := by
  rw [pRq]

/-- At `z = 0`, `pRq A B C D 0 = Matrix.invGamma B`. -/
@[simp]
theorem pRq_zero {p q : ℕ} (A B : Matrix ι ι ℂ) (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) :
    pRq A B C D 0 = Matrix.invGamma B := by
  rw [pRq_def, tsum_eq_single 0]
  · simp
  · intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ n => exact pRqTerm_zero_z_succ A B C D n

/-- Scaling `pRqTerm` at `t * z` factors out `t ^ n`. -/
theorem pRqTerm_mul_left {p q : ℕ} (A B : Matrix ι ι ℂ) (C : Fin p → Matrix ι ι ℂ)
    (D : Fin q → Matrix ι ι ℂ) (t z : ℂ) (n : ℕ) :
    pRqTerm A B C D (t * z) n = t ^ n • pRqTerm A B C D z n := by
  rw [pRqTerm_def, pRqTerm_def, smul_smul, mul_pow, mul_div_assoc]

end PRqDef

/-! ### 3. Power-Series Differentiation API -/

section PowerSeriesCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma summable_norm_shift_of_summable_ball {M : ℕ → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖(w ^ n / (n.factorial : ℂ)) • M n‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) :
    Summable fun n : ℕ ↦ (r ^ n / (n.factorial : ℝ)) * ‖M (n + 1)‖ := by
  let r' : ℝ := (r + R) / 2
  have hrr' : r < r' := by dsimp only [r']; linarith
  have hr'R : r' < R := by dsimp only [r']; linarith
  have hr'0 : 0 < r' := hr0.trans_lt hrr'
  have hr'ball : (r' : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr'0.le]
    exact hr'R
  have hbase : Summable fun n : ℕ ↦ ‖((r' : ℂ) ^ n / (n.factorial : ℂ)) • M n‖ :=
    hsum (r' : ℂ) hr'ball
  have hshift := (summable_nat_add_iff 1).mpr hbase
  let q : ℝ := r / r'
  have hq0 : 0 ≤ q := div_nonneg hr0 hr'0.le
  have hq1 : q < 1 := (div_lt_one hr'0).mpr hrr'
  have htend : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * q ^ n) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have h2 := tendsto_self_mul_const_pow_of_lt_one (r := q) hq0 hq1
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) * q ^ n + q ^ n) atTop (𝓝 0) := by
      simpa using h2.add h1
    exact hadd.congr fun n ↦ by ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 htend).2 1 zero_lt_one)
  let C₀ : ℝ := max (∑ m ∈ Finset.range N, (m + 1 : ℝ) * q ^ m) 1
  have hbd : ∀ n : ℕ, (n + 1 : ℝ) * q ^ n ≤ C₀ := fun n ↦ by
    by_cases hn : n < N
    · exact (Finset.single_le_sum (f := fun m : ℕ ↦ (m + 1 : ℝ) * q ^ m)
        (fun m _ ↦ mul_nonneg (add_nonneg (Nat.cast_nonneg m) zero_le_one) (pow_nonneg hq0 m))
        (Finset.mem_range.mpr hn)).trans (le_max_left _ _)
    · exact (hN n (not_lt.mp hn)).le.trans (le_max_right _ _)
  refine (hshift.mul_left (C₀ / r')).of_nonneg_of_le
    (fun n ↦ mul_nonneg (div_nonneg (pow_nonneg hr0 n) (Nat.cast_nonneg _)) (norm_nonneg _))
    fun n ↦ ?_
  have hsimp : ‖((r' : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)) • M (n + 1)‖ =
      r' ^ (n + 1) / ((n + 1).factorial : ℝ) * ‖M (n + 1)‖ := by
    rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr'0.le,
      Complex.norm_natCast]
  rw [hsimp]
  have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  calc (r ^ n / (n.factorial : ℝ)) * ‖M (n + 1)‖
      = ((n + 1 : ℝ) * q ^ n / r') *
          (r' ^ (n + 1) / ((n + 1).factorial : ℝ) * ‖M (n + 1)‖) := by
        dsimp only [q]
        rw [div_pow, pow_succ', hfac]
        field_simp [hr'0.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    _ ≤ (C₀ / r') * (r' ^ (n + 1) / ((n + 1).factorial : ℝ) * ‖M (n + 1)‖) := by
        have h1 : (n + 1 : ℝ) * q ^ n / r' ≤ C₀ / r' := div_le_div_of_nonneg_right (hbd n) hr'0.le
        exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- Summability of shifted series `n ↦ M (n + k)` on `Metric.ball 0 R`. -/
theorem summable_norm_shift_pow_div_factorial {M : ℕ → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖(w ^ n / (n.factorial : ℂ)) • M n‖)
    (k : ℕ) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R) :
    Summable fun n : ℕ ↦ ‖(w ^ n / (n.factorial : ℂ)) • M (n + k)‖ := by
  induction k generalizing w with
  | zero => simpa using hsum w hw
  | succ k ih =>
    have hw_lt : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hsh := summable_norm_shift_of_summable_ball (M := fun n ↦ M (n + k))
      (fun u hu ↦ ih hu) (norm_nonneg w) hw_lt
    refine hsh.congr fun n ↦ ?_
    rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast, add_assoc, Nat.add_comm 1 k]

/-- Termwise first derivative of `z ↦ ∑' n, (z^n / n!) • M n` on `Metric.ball 0 R`. -/
theorem hasDerivAt_tsum_pow_div_factorial {M : ℕ → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖(w ^ n / (n.factorial : ℂ)) • M n‖)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) • M n)
      (∑' n : ℕ, (z ^ n / (n.factorial : ℂ)) • M (n + 1)) z := by
  have hz_lt : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
  let r : ℝ := (‖z‖ + R) / 2
  have hzr : ‖z‖ < r := by dsimp only [r]; linarith
  have hrR : r < R := by dsimp only [r]; linarith
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hz_ball_r : z ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hzr
  let g : ℕ → ℂ → Matrix ι ι ℂ := fun n w ↦ (w ^ n / (n.factorial : ℂ)) • M n
  let g' : ℕ → ℂ → Matrix ι ι ℂ := fun n w ↦
    match n with
    | 0 => 0
    | k + 1 => (w ^ k / (k.factorial : ℂ)) • M (k + 1)
  let u : ℕ → ℝ := fun n ↦
    match n with
    | 0 => 0
    | k + 1 => (r ^ k / (k.factorial : ℝ)) * ‖M (k + 1)‖
  have hu : Summable u :=
    (summable_nat_add_iff 1).mp (summable_norm_shift_of_summable_ball hsum hr0.le hrR)
  have hg : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : ℂ) r, HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero => simpa [g, g'] using hasDerivAt_const y (M 0)
    | succ k =>
      have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (k + 1) / ((k + 1).factorial : ℂ))
          (y ^ k / (k.factorial : ℂ)) y := by
        have hp := (hasDerivAt_pow (k + 1) y).div_const (((k + 1).factorial : ℂ))
        refine hp.congr_deriv ?_
        have hfac : (((k + 1).factorial : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [Nat.add_sub_cancel, hfac]
        have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk1]
      exact hpow.smul_const (M (k + 1))
  have hg' : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : ℂ) r, ‖g' n y‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [g', u]
    | succ k =>
      have hy_lt : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy
      dsimp only [g', u]
      rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
      gcongr
  have hsum0 : Summable fun n : ℕ ↦ g n 0 :=
    (hsum 0 (by simpa [Metric.mem_ball, dist_zero_right] using hr0.trans hrR)).of_norm
  have hres := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    ((convex_ball (0 : ℂ) r).isPreconnected) hg hg'
    (by simpa [Metric.mem_ball, dist_zero_right] using hr0) hsum0 hz_ball_r
  refine hres.congr_deriv ?_
  have hg'sum : Summable fun n : ℕ ↦ g' n z :=
    (hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hg' n z hz_ball_r)).of_norm
  rw [hg'sum.tsum_eq_zero_add]
  simp [g']

/-- Complex differentiability of `z ↦ ∑' n, (z^n / n!) • M n` on `Metric.ball 0 R`. -/
theorem differentiableOn_tsum_pow_div_factorial {M : ℕ → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖(w ^ n / (n.factorial : ℂ)) • M n‖) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) • M n)
      (Metric.ball (0 : ℂ) R) :=
  fun _ hz ↦ (hasDerivAt_tsum_pow_div_factorial hsum hz).differentiableAt.differentiableWithinAt

/-- Termwise `k`-th complex derivative of `z ↦ ∑' n, (z^n / n!) • M n` on `Metric.ball 0 R`. -/
theorem iteratedDeriv_tsum_pow_div_factorial {M : ℕ → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖(w ^ n / (n.factorial : ℂ)) • M n‖)
    (k : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    iteratedDeriv k (fun w : ℂ ↦ ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) • M n) z =
      ∑' n : ℕ, (z ^ n / (n.factorial : ℂ)) • M (n + k) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun w : ℂ ↦ ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) • M n) =ᶠ[𝓝 z]
        fun w : ℂ ↦ ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) • M (n + k) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact ih hw
    rw [hev.deriv_eq]
    have hshift_sum : ∀ w ∈ Metric.ball (0 : ℂ) R,
        Summable fun n : ℕ ↦ ‖(w ^ n / (n.factorial : ℂ)) • M (n + k)‖ :=
      fun _ hw ↦ summable_norm_shift_pow_div_factorial hsum k hw
    have hd := hasDerivAt_tsum_pow_div_factorial hshift_sum hz
    simpa only [add_assoc, Nat.add_comm 1 k] using hd.deriv

/-- Real-variable `HasDerivAt` for `x ↦ ∑' n, ((x : ℂ)^n / n!) • M n` when `|x| < R`. -/
theorem hasDerivAt_tsum_pow_div_factorial_ofReal {M : ℕ → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖(w ^ n / (n.factorial : ℂ)) • M n‖)
    {x : ℝ} (hx : (x : ℂ) ∈ Metric.ball (0 : ℂ) R) :
    HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ, ((t : ℂ) ^ n / (n.factorial : ℂ)) • M n)
      (∑' n : ℕ, ((x : ℂ) ^ n / (n.factorial : ℂ)) • M (n + 1)) x := by
  have hf := ((hasDerivAt_tsum_pow_div_factorial hsum hx).hasFDerivAt.restrictScalars ℝ).comp x
    (Complex.ofRealCLM.hasFDerivAt (x := x))
  refine hf.hasDerivAt.congr_deriv ?_
  simp

/-- Termwise `k`-th real derivative of `x ↦ ∑' n, ((x : ℂ)^n / n!) • M n` when `|x| < R`. -/
theorem iteratedDeriv_tsum_pow_div_factorial_ofReal {M : ℕ → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖(w ^ n / (n.factorial : ℂ)) • M n‖)
    (k : ℕ) {x : ℝ} (hx : (x : ℂ) ∈ Metric.ball (0 : ℂ) R) :
    iteratedDeriv k (fun t : ℝ ↦ ∑' n : ℕ, ((t : ℂ) ^ n / (n.factorial : ℂ)) • M n) x =
      ∑' n : ℕ, ((x : ℂ) ^ n / (n.factorial : ℂ)) • M (n + k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun t : ℝ ↦ ∑' n : ℕ, ((t : ℂ) ^ n / (n.factorial : ℂ)) • M n)
        =ᶠ[𝓝 x] fun t : ℝ ↦ ∑' n : ℕ, ((t : ℂ) ^ n / (n.factorial : ℂ)) • M (n + k) := by
      have hopen : IsOpen {t : ℝ | (t : ℂ) ∈ Metric.ball (0 : ℂ) R} :=
        Metric.isOpen_ball.preimage Complex.continuous_ofReal
      filter_upwards [hopen.mem_nhds hx] with t ht
      exact ih ht
    rw [hev.deriv_eq]
    have hshift_sum : ∀ w ∈ Metric.ball (0 : ℂ) R,
        Summable fun n : ℕ ↦ ‖(w ^ n / (n.factorial : ℂ)) • M (n + k)‖ :=
      fun _ hw ↦ summable_norm_shift_pow_div_factorial hsum k hw
    have hd := hasDerivAt_tsum_pow_div_factorial_ofReal hshift_sum hx
    simpa only [add_assoc, Nat.add_comm 1 k] using hd.deriv

end PowerSeriesCalculus

/-! ### 4. Parameter Shift and ${}_pR_q$ Derivative Specializations -/

section ShiftParam

variable {ι : Type*}

/-- Shifted parameter vector replacing entry `i` by `V i + δ`. -/
def shiftParam {k : ℕ} (V : Fin k → Matrix ι ι ℂ) (i : Fin k) (δ : Matrix ι ι ℂ) :
    Fin k → Matrix ι ι ℂ :=
  Function.update V i (V i + δ)

/-- Definitional unfolding of `shiftParam`. -/
theorem shiftParam_def {k : ℕ} (V : Fin k → Matrix ι ι ℂ) (i : Fin k) (δ : Matrix ι ι ℂ) :
    shiftParam V i δ = Function.update V i (V i + δ) := by
  rw [shiftParam]

/-- Entry evaluation of `shiftParam` at `i`. -/
@[simp]
theorem shiftParam_self {k : ℕ} (V : Fin k → Matrix ι ι ℂ) (i : Fin k) (δ : Matrix ι ι ℂ) :
    shiftParam V i δ i = V i + δ := by
  classical
  simp [shiftParam_def]

/-- Entry evaluation of `shiftParam` off `i`. -/
@[simp]
theorem shiftParam_of_ne {k : ℕ} (V : Fin k → Matrix ι ι ℂ) {i j : Fin k} (hij : j ≠ i)
    (δ : Matrix ι ι ℂ) :
    shiftParam V i δ j = V j := by
  classical
  simp [shiftParam_def, hij]

end ShiftParam

section PRqCalculusAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complex `HasDerivAt` for `pRq A B C D` inside any open convergence disk `Metric.ball 0 R`.
-/
theorem hasDerivAt_pRq_of_summable {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    HasDerivAt (pRq A B C D) (∑' n : ℕ, (z ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D (n + 1))
      z := by
  have hfun : pRq A B C D = fun w ↦ ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D n := by
    ext w; rw [pRq_def]; simp only [pRqTerm_def]
  rw [hfun]
  exact hasDerivAt_tsum_pow_div_factorial (M := pRqCoeff A B C D)
    (fun w hw ↦ by simpa [pRqTerm_def] using hsum w hw) hz

/-- Complex differentiability of `pRq A B C D` on any open convergence disk `Metric.ball 0 R`.
-/
theorem differentiableOn_pRq_of_summable {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖) :
    DifferentiableOn ℂ (pRq A B C D) (Metric.ball (0 : ℂ) R) :=
  fun _ hz ↦ (hasDerivAt_pRq_of_summable hsum hz).differentiableAt.differentiableWithinAt

/-- Complex `k`-th iterated derivative of `pRq A B C D` inside `Metric.ball 0 R`. -/
theorem iteratedDeriv_pRq_of_summable {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    (k : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    iteratedDeriv k (pRq A B C D) z =
      ∑' n : ℕ, (z ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D (n + k) := by
  have hfun : pRq A B C D = fun w ↦ ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D n := by
    ext w; rw [pRq_def]; simp only [pRqTerm_def]
  rw [hfun]
  exact iteratedDeriv_tsum_pow_div_factorial (M := pRqCoeff A B C D)
    (fun w hw ↦ by simpa [pRqTerm_def] using hsum w hw) k hz

/-- Euler operator $\theta({}_pR_q)(z) = z \frac{d}{dz} {}_pR_q(A, B; z)$ as a convergent series
$\sum_{n \ge 0} n \, U_n(z)$ (valid even at $z = 0$ where the $n = 0$ term vanishes). -/
theorem theta_pRq_of_summable {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    z • deriv (pRq A B C D) z = ∑' n : ℕ, (n : ℂ) • pRqTerm A B C D z n := by
  rw [(hasDerivAt_pRq_of_summable hsum hz).deriv]
  have hsh_norm : Summable fun n : ℕ ↦
      ‖(z ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D (n + 1)‖ :=
    summable_norm_shift_pow_div_factorial (M := pRqCoeff A B C D)
      (fun w hw ↦ by simpa only [pRqTerm_def] using hsum w hw) 1 hz
  have hsh : Summable fun n : ℕ ↦ (z ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D (n + 1) :=
    Summable.of_norm hsh_norm
  rw [← hsh.tsum_const_smul z]
  have hterm : ∀ n : ℕ,
      z • ((z ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D (n + 1)) =
        ((n + 1 : ℕ) : ℂ) • pRqTerm A B C D z (n + 1) := fun n ↦ by
    rw [pRqTerm_def, smul_smul, smul_smul]
    refine congrArg (· • pRqCoeff A B C D (n + 1)) ?_
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
    field_simp [hn1]
  simp_rw [hterm]
  have hsum_succ : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) • pRqTerm A B C D z (n + 1) :=
    (hsh.const_smul z).congr hterm
  have hsum_all : Summable fun n : ℕ ↦ (n : ℂ) • pRqTerm A B C D z n :=
    (summable_nat_add_iff 1).mp hsum_succ
  rw [hsum_all.tsum_eq_zero_add]
  simp

/-- Real-variable `k`-th iterated derivative of `t ↦ pRq A B C D (t : ℂ)` when `|x| < R`. -/
theorem iteratedDeriv_pRq_ofReal_of_summable {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖)
    (k : ℕ) {x : ℝ} (hx : (x : ℂ) ∈ Metric.ball (0 : ℂ) R) :
    iteratedDeriv k (fun t : ℝ ↦ pRq A B C D t) x =
      ∑' n : ℕ, ((x : ℂ) ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D (n + k) := by
  have hfun : (fun t : ℝ ↦ pRq A B C D t) =
      fun t : ℝ ↦ ∑' n : ℕ, ((t : ℂ) ^ n / (n.factorial : ℂ)) • pRqCoeff A B C D n := by
    ext t; rw [pRq_def]; simp only [pRqTerm_def]
  rw [hfun]
  exact iteratedDeriv_tsum_pow_div_factorial_ofReal (M := pRqCoeff A B C D)
    (fun w hw ↦ by simpa [pRqTerm_def] using hsum w hw) k hx

end PRqCalculusAPI

end Papers.arxiv_2210_12354

