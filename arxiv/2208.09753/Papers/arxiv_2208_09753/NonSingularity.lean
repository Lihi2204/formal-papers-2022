module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Senbao Jiang, Xiaofan Li, "A Modified Trapezoidal Rule for a Class of Weakly Singular Integrals
in n Dimensions", arXiv:2208.09753 (v1), https://arxiv.org/abs/2208.09753. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2208_09753.Combinatorics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Int.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Singularity of the Coefficient Matrix for the Modified Trapezoidal Rule

This module formalizes the generated matrices, sign orbits, coefficient matrices $\boldsymbol{K}$,
block-triangular decompositions for both $\kappa = 0$ and $\kappa \neq 0$, the exact multivariate
Vandermonde-type determinant formula on the positive simplex $\mathcal{I}^+(n, p)$, and the
unconditional non-singularity of $\boldsymbol{D}_n$ and $\boldsymbol{K}$ in arbitrary dimension.

## Main declarations

- Matrix and grid definitions:
  - `generatedMatrix`
  - `posMatrix`
  - `signOrbit`
  - `oddParitySign`
  - `fullGrid`
  - `coeffMatrix`
  - `evalMatrixE`
- Structure and determinant reduction for $\kappa = 0$:
  - `coeffMatrix_zero_blockTriangular`
  - `generatedMatrix_zeroCount_blockDiagonal`
  - `det_coeffMatrix_zero_blocks`
  - `generatedMatrix_zeroOn_reindex_eq_posMatrix`
  - `det_coeffMatrix_zero_eq_prod_posMatrix`
- Exact determinant formula and non-singularity of $\boldsymbol{D}_n$ and $\boldsymbol{K}$:
  - `det_evalMatrixE`
  - `det_posMatrix_ne_zero`
  - `det_coeffMatrix_zero_ne_zero`
- General $\kappa \le n$ factorization, boundary blocks, and non-singularity:
  - `coeffMatrix_eq_mul_diagonal`
  - `coeffMatrix_factorE_blockTriangular`
  - `nonnegGridZeroCountZeroEquivPosGrid`
  - `generatedMatrix_zeroCount_zero_reindex_eq_posMatrix`
  - `det_generatedMatrix_zeroCount_zero_eq_det_posMatrix`
  - `nonnegGridZeroCount_sub`
  - `nonnegGridZeroCountSubEquivPosGrid`
  - `generatedMatrix_zeroCount_sub_reindex_eq_posMatrix`
  - `det_generatedMatrix_zeroCount_sub_eq_det_posMatrix`
  - `det_coeffMatrix_eq_prod_posMatrix`
  - `det_coeffMatrix_ne_zero`
  - `isUnit_coeffMatrix`

## Source correspondence

Corresponds to Section 2.2 (`\label{eq:G_eta}`, `\label{MatrixK}`) and Section 4
(`\label{section:Non-singularity}`) of Senbao Jiang and Xiaofan Li, *A Modified Trapezoidal Rule
for a Class of Weakly Singular Integrals in $n$ Dimensions* (`arXiv:2208.09753v1`):
- Generated matrices (Section 4.1, Definition 4.3, `\label{definition: generated matrix}`).
- Sign orbits and coefficient matrix (Section 2.2, `\label{eq:G_eta}`, `\label{MatrixK}`).
- Block structure and determinant reduction for $\kappa = 0$ (Section 4.1): Theorem 4.1
  (`\label{theorem:main structure}`), Corollary 4.2 (`\label{corollary:Cor_detK}`), Lemma 4.3
  (`\label{lemma:equivalence of B and D}`), and Corollary 4.4 (`\label{corollary:detK v2}`).
- Determinant of $\boldsymbol{E}$ and non-singularity for $\kappa = 0$ (Section 4.1): Theorem 4.10
  (`\label{theorem: E}`) and Corollaries 4.11–4.12 (`\label{corollary:Dn is nonsingular}`,
  `\label{corollary:K is nonsingular}`).
- General $\kappa \neq 0$ case and boundary diagonal blocks $\boldsymbol{A}_0 = \boldsymbol{D}_n$,
  $\boldsymbol{A}_{n - \kappa} = \boldsymbol{D}_\kappa$ (Section 4.2): Theorem 4.13
  (`\label{theorem:structure off}`), Lemma 4.14 (`\label{lemma: equivalence off}`), and
  Corollary 4.15.

## Formalization notes

- In Section 4.2, Theorem 4.13 (`\label{theorem:structure off}`, line 856) writes
  $\binom{n - 2}{k}$ for the number of sub-blocks of $\boldsymbol{A}_k$; the actual count is
  $\binom{n - \kappa}{k}$, matching Table `\label{tab:notations off}` and the proof on line 870.
- In Section 4.2, Lemma 4.14 (`\label{lemma: equivalence off}`, line 878) writes
  $\boldsymbol{B}_{k, j} = \boldsymbol{D}_{n - \kappa}$; the actual dimension of the reduced
  positive grid $\mathcal{I}_J(n, p; 0, k) \cong \mathcal{I}^+(n - k, p)$ is $n - k$, so
  $\boldsymbol{B}_{k, j} = \boldsymbol{D}_{n - k}$ (while the boundary blocks satisfy
  $\boldsymbol{A}_0 = \boldsymbol{D}_n$ and $\boldsymbol{A}_{n - \kappa} = \boldsymbol{D}_\kappa$,
  established in `generatedMatrix_zeroCount_zero_reindex_eq_posMatrix` and
  `generatedMatrix_zeroCount_sub_reindex_eq_posMatrix`).
- In Section 4.1, Theorem 4.10 (`\label{theorem: E}`), our Chung-Yao Newton-basis induction
  establishes the exact formula directly with leading constant $C = 1$ (for the canonical index set
  `posGrid n p`; any reindexing changes the determinant by $\pm 1$).
-/

public section

namespace Papers.arxiv_2208_09753

open scoped BigOperators
open Matrix Polynomial

/-! ### Generated matrices, sign orbits, and the coefficient matrix -/

/-- The matrix generated by two finite sets of multi-indices $S_1, S_2 \subseteq \mathbb{N}_0^n$,
with $(\xi, \eta)$-entry $\eta^{2\xi} = \prod_{l = 1}^n \eta_l^{2\xi_l}$. -/
def generatedMatrix {n : ℕ} (S₁ S₂ : Finset (Fin n → ℕ)) : Matrix S₁ S₂ ℝ :=
  Matrix.of fun ξ η ↦ ∏ l : Fin n, (η.1 l : ℝ) ^ (2 * ξ.1 l)

lemma generatedMatrix_def {n : ℕ} (S₁ S₂ : Finset (Fin n → ℕ)) :
    generatedMatrix S₁ S₂ = Matrix.of fun ξ η ↦ ∏ l : Fin n, (η.1 l : ℝ) ^ (2 * ξ.1 l) := by
  rfl

@[simp]
lemma generatedMatrix_apply {n : ℕ} (S₁ S₂ : Finset (Fin n → ℕ)) (ξ : S₁) (η : S₂) :
    generatedMatrix S₁ S₂ ξ η = ∏ l : Fin n, (η.1 l : ℝ) ^ (2 * ξ.1 l) := by
  rfl

/-- The square matrix $\boldsymbol{D}_m$ generated by the positive grid $\mathcal{I}^+(m, p)$. -/
def posMatrix (m p : ℕ) : Matrix (posGrid m p) (posGrid m p) ℝ :=
  generatedMatrix (posGrid m p) (posGrid m p)

lemma posMatrix_def (m p : ℕ) :
    posMatrix m p = generatedMatrix (posGrid m p) (posGrid m p) := by
  rfl

@[simp]
lemma posMatrix_apply (m p : ℕ) (ξ η : posGrid m p) :
    posMatrix m p ξ η = ∏ l : Fin m, (η.1 l : ℝ) ^ (2 * ξ.1 l) := by
  rfl

/-- The sign orbit $\mathcal{G}_\eta$ of a natural-number multi-index $\eta \in \mathbb{N}_0^n$:
all integer vectors $\beta \in \mathbb{Z}^n$ with $|\beta_l| = \eta_l$ for every $l$. -/
def signOrbit {n : ℕ} (η : Fin n → ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun l : Fin n ↦ ({(η l : ℤ), -(η l : ℤ)} : Finset ℤ)

lemma signOrbit_def {n : ℕ} (η : Fin n → ℕ) :
    signOrbit η = Fintype.piFinset fun l : Fin n ↦ ({(η l : ℤ), -(η l : ℤ)} : Finset ℤ) := by
  rfl

@[simp]
lemma mem_signOrbit {n : ℕ} {η : Fin n → ℕ} {β : Fin n → ℤ} :
    β ∈ signOrbit η ↔ ∀ l : Fin n, (β l).natAbs = η l := by
  simp only [signOrbit, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
  refine forall_congr' fun l ↦ ?_
  constructor
  · rintro (h | h) <;> simp [h]
  · intro h
    rcases Int.natAbs_eq (β l) with h1 | h1
    · left; rw [h1, h]
    · right; rw [h1, h]

/-- The cardinality of the sign orbit $\mathcal{G}_\eta$ equals $2^{n - \lambda(\eta, 0)}$. -/
theorem card_signOrbit {n : ℕ} (η : Fin n → ℕ) :
    (signOrbit η).card = 2 ^ (n - multCount η 0) := by
  rw [signOrbit, Fintype.card_piFinset]
  have hfactor : ∀ l : Fin n, ({(η l : ℤ), -(η l : ℤ)} : Finset ℤ).card =
      if η l = 0 then 1 else 2 := by
    intro l
    by_cases h0 : η l = 0
    · simp [h0]
    · have hne : (η l : ℤ) ≠ -(η l : ℤ) := by omega
      simp [h0, Finset.card_pair hne]
  rw [Finset.prod_congr rfl (fun l _ ↦ hfactor l)]
  have hprod : (∏ l : Fin n, if η l = 0 then (1 : ℕ) else 2) =
      ∏ _l ∈ Finset.univ.filter (fun l : Fin n ↦ ¬η l = 0), 2 := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  rw [hprod, Finset.prod_const]
  congr 1
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun l : Fin n ↦ η l = 0)
  rw [Finset.card_univ, Fintype.card_fin, ← multCount_def] at hsplit
  omega

/-- The parity sign factor $\mathrm{sgn}(\prod_{j < \kappa} \beta_j)$ as a product of signs
over the first $\kappa$ coordinates. -/
def oddParitySign {n : ℕ} (κ : ℕ) (β : Fin n → ℤ) : ℝ :=
  ∏ j : Fin n, if j.val < κ then (Int.sign (β j) : ℝ) else 1

lemma oddParitySign_def {n : ℕ} (κ : ℕ) (β : Fin n → ℤ) :
    oddParitySign κ β = ∏ j : Fin n, if j.val < κ then (Int.sign (β j) : ℝ) else 1 := by
  rfl

@[simp]
lemma oddParitySign_zero {n : ℕ} (β : Fin n → ℤ) : oddParitySign 0 β = 1 := by
  simp [oddParitySign]

/-- The full integer correction grid $\mathcal{M}_{n, p}$: integer vectors $\beta \in \mathbb{Z}^n$
with $\sum_l |\beta_l| \le p$ and $\beta_j \neq 0$ for all $j < \kappa$. -/
def fullGrid (n κ p : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(p : ℤ)) (p : ℤ)).filter
    fun β ↦ l1Norm (fun l ↦ (β l).natAbs) ≤ p ∧ ∀ i : Fin n, i.val < κ → β i ≠ 0

lemma fullGrid_def (n κ p : ℕ) :
    fullGrid n κ p =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(p : ℤ)) (p : ℤ)).filter
        fun β ↦ l1Norm (fun l ↦ (β l).natAbs) ≤ p ∧ ∀ i : Fin n, i.val < κ → β i ≠ 0 := by
  rfl

@[simp]
lemma mem_fullGrid {n κ p : ℕ} {β : Fin n → ℤ} :
    β ∈ fullGrid n κ p ↔
      l1Norm (fun l ↦ (β l).natAbs) ≤ p ∧ ∀ i : Fin n, i.val < κ → β i ≠ 0 := by
  simp only [fullGrid, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h l
  have hle : (β l).natAbs ≤ p := (le_l1Norm (fun r ↦ (β r).natAbs) l).trans h.1
  omega

/-- The sign orbits $\mathcal{G}_\eta$ for $\eta \in \mathcal{I}(n, p)$ are pairwise disjoint. -/
lemma pairwiseDisjoint_signOrbit (n κ p : ℕ) :
    Set.PairwiseDisjoint (nonnegGrid n κ p : Set (Fin n → ℕ)) signOrbit := by
  intro η₁ _ η₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro β h1 h2
  rw [mem_signOrbit] at h1 h2
  apply hne
  ext l
  rw [← h1 l, h2 l]

/-- The full integer grid $\mathcal{M}_{n, p}$ is the disjoint union of the sign orbits
$\mathcal{G}_\eta$ over $\eta \in \mathcal{I}(n, p)$. -/
theorem fullGrid_eq_biUnion_signOrbit (n κ p : ℕ) :
    fullGrid n κ p = (nonnegGrid n κ p).biUnion signOrbit := by
  ext β
  simp only [mem_fullGrid, Finset.mem_biUnion, mem_nonnegGrid, mem_signOrbit]
  constructor
  · intro ⟨hl, hnz⟩
    refine ⟨fun l ↦ (β l).natAbs, ⟨hl, fun i hi ↦ Int.natAbs_pos.mpr (hnz i hi)⟩, fun _ ↦ rfl⟩
  · rintro ⟨η, ⟨hl, hpos⟩, hβ⟩
    have hfun : (fun l ↦ (β l).natAbs) = η := funext hβ
    rw [hfun]
    exact ⟨hl, fun i hi ↦ Int.natAbs_pos.mp (hβ i ▸ hpos i hi)⟩

/-- The coefficient matrix $\boldsymbol{K}$ of the linear system for the correction weights,
indexed by $\mathcal{I}(n, p)$:
$K_{\xi, \eta} = \sum_{\beta \in \mathcal{G}_\eta} \mathrm{sgn}(\prod_{j < \kappa} \beta_j)
\prod_{l = 1}^n \beta_l^{2\xi_l - \mathbf{1}_{l < \kappa}}$. -/
def coeffMatrix (n κ p : ℕ) : Matrix (nonnegGrid n κ p) (nonnegGrid n κ p) ℝ :=
  Matrix.of fun ξ η ↦
    ∑ β ∈ signOrbit η.1,
      oddParitySign κ β *
        ∏ l : Fin n, (β l : ℝ) ^ (if l.val < κ then 2 * ξ.1 l - 1 else 2 * ξ.1 l)

lemma coeffMatrix_def (n κ p : ℕ) :
    coeffMatrix n κ p =
      Matrix.of fun ξ η ↦
        ∑ β ∈ signOrbit η.1,
          oddParitySign κ β *
            ∏ l : Fin n, (β l : ℝ) ^ (if l.val < κ then 2 * ξ.1 l - 1 else 2 * ξ.1 l) := by
  rfl

@[simp]
lemma coeffMatrix_apply (n κ p : ℕ) (ξ η : nonnegGrid n κ p) :
    coeffMatrix n κ p ξ η =
      ∑ β ∈ signOrbit η.1,
        oddParitySign κ β *
          ∏ l : Fin n, (β l : ℝ) ^ (if l.val < κ then 2 * ξ.1 l - 1 else 2 * ξ.1 l) := by
  rfl

/-- Explicit evaluation of each entry of the coefficient matrix $\boldsymbol{K}$:
$K_{\xi, \eta} = 2^{n - \lambda(\eta, 0)} \left(\prod_{l < \kappa} \eta_l^{-1}\right)
\prod_{l = 1}^n \eta_l^{2\xi_l}$. -/
theorem coeffMatrix_apply_eq (n κ p : ℕ) (ξ η : nonnegGrid n κ p) :
    coeffMatrix n κ p ξ η =
      ((2 : ℝ) ^ (n - multCount η.1 0) * ∏ l : Fin n, (η.1 l : ℝ) ^ (2 * ξ.1 l)) *
        ∏ l : Fin n, if l.val < κ then ((η.1 l : ℝ))⁻¹ else 1 := by
  rw [coeffMatrix_apply]
  have hterm : ∀ β ∈ signOrbit η.1,
      oddParitySign κ β *
        (∏ l : Fin n, (β l : ℝ) ^ (if l.val < κ then 2 * ξ.1 l - 1 else 2 * ξ.1 l)) =
      (∏ l : Fin n, (η.1 l : ℝ) ^ (2 * ξ.1 l)) *
        (∏ l : Fin n, if l.val < κ then ((η.1 l : ℝ))⁻¹ else 1) := by
    intro β hβ
    rw [oddParitySign_def]
    rw [mem_signOrbit] at hβ
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hsq : ((β l : ℝ)) ^ 2 = ((η.1 l : ℝ)) ^ 2 := by
      have h1 : (β l) ^ 2 = ((η.1 l : ℤ)) ^ 2 := by
        rw [← hβ l, Int.natAbs_sq]
      exact_mod_cast h1
    by_cases hl : l.val < κ
    · simp only [hl, ↓reduceIte]
      have hξpos : 1 ≤ ξ.1 l := (mem_nonnegGrid.mp ξ.2).2 l hl
      have hηpos : 1 ≤ η.1 l := (mem_nonnegGrid.mp η.2).2 l hl
      have hηne : (η.1 l : ℝ) ≠ 0 := by positivity
      have hexp : 2 * ξ.1 l - 1 = 2 * (ξ.1 l - 1) + 1 := by omega
      have hpow_even : ((β l : ℝ)) ^ (2 * (ξ.1 l - 1)) = ((η.1 l : ℝ)) ^ (2 * (ξ.1 l - 1)) := by
        rw [pow_mul, pow_mul, hsq]
      have hsign_mul : (Int.sign (β l) : ℝ) * (β l : ℝ) = (η.1 l : ℝ) := by
        have hint : Int.sign (β l) * β l = (η.1 l : ℤ) := by
          rw [← hβ l, Int.sign_mul_self]
        exact_mod_cast hint
      rw [hexp, pow_succ', ← mul_assoc, hsign_mul, hpow_even]
      have h2ξ : 2 * ξ.1 l = 2 * (ξ.1 l - 1) + 2 := by omega
      rw [h2ξ, pow_add, pow_two]
      field_simp [hηne]
    · simp only [hl, ↓reduceIte, one_mul, mul_one]
      rw [pow_mul, pow_mul, hsq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_signOrbit]
  push_cast
  ring

/-- The diagonal right factor $\boldsymbol{H}$ in $\boldsymbol{K} = \boldsymbol{E} \boldsymbol{H}$
with diagonal entry $H_{\eta, \eta} = \prod_{l < \kappa} \eta_l^{-1}$. -/
noncomputable def coeffRightFactor (n κ p : ℕ) : Matrix (nonnegGrid n κ p) (nonnegGrid n κ p) ℝ :=
  Matrix.diagonal fun η ↦ ∏ l : Fin n, if l.val < κ then ((η.1 l : ℝ))⁻¹ else 1

lemma coeffRightFactor_def (n κ p : ℕ) :
    coeffRightFactor n κ p =
      Matrix.diagonal fun η ↦ ∏ l : Fin n, if l.val < κ then ((η.1 l : ℝ))⁻¹ else 1 := by
  rfl

/-- The scaled generated-matrix left factor $\boldsymbol{E}$ in
$\boldsymbol{K} = \boldsymbol{E} \boldsymbol{H}$ with entry
$E_{\xi, \eta} = 2^{n - \lambda(\eta, 0)} \eta^{2\xi}$. -/
def coeffLeftFactor (n κ p : ℕ) : Matrix (nonnegGrid n κ p) (nonnegGrid n κ p) ℝ :=
  Matrix.of fun ξ η ↦ (2 : ℝ) ^ (n - multCount η.1 0) * ∏ l : Fin n, (η.1 l : ℝ) ^ (2 * ξ.1 l)

lemma coeffLeftFactor_def (n κ p : ℕ) :
    coeffLeftFactor n κ p =
      Matrix.of fun ξ η ↦
        (2 : ℝ) ^ (n - multCount η.1 0) * ∏ l : Fin n, (η.1 l : ℝ) ^ (2 * ξ.1 l) := by
  rfl

@[simp]
lemma coeffLeftFactor_apply (n κ p : ℕ) (ξ η : nonnegGrid n κ p) :
    coeffLeftFactor n κ p ξ η =
      (2 : ℝ) ^ (n - multCount η.1 0) * ∏ l : Fin n, (η.1 l : ℝ) ^ (2 * ξ.1 l) := by
  rfl

/-- Factorization $\boldsymbol{K} = \boldsymbol{E} \boldsymbol{H}$ for arbitrary $n, \kappa, p$. -/
theorem coeffMatrix_eq_mul_diagonal (n κ p : ℕ) :
    coeffMatrix n κ p = coeffLeftFactor n κ p * coeffRightFactor n κ p := by
  ext ξ η
  rw [coeffRightFactor_def, Matrix.mul_diagonal, coeffLeftFactor_apply, coeffMatrix_apply_eq]

/-- When $\kappa = 0$, the right diagonal factor is the identity and
$\boldsymbol{K} = \boldsymbol{E}$. -/
lemma coeffMatrix_zero_eq_leftFactor (n p : ℕ) :
    coeffMatrix n 0 p = coeffLeftFactor n 0 p := by
  ext ξ η
  rw [coeffMatrix_apply_eq, coeffLeftFactor_apply]
  simp

/-! ### Block upper-triangular and block-diagonal structure -/

/-- Auxiliary vanishing criterion: if $\lambda(\xi, 0) < \lambda(\eta, 0)$, then
$\eta^{2\xi} = 0$. -/
private lemma prod_pow_eq_zero_of_multCount_lt {n : ℕ} {ξ η : Fin n → ℕ}
    (h : multCount ξ 0 < multCount η 0) :
    ∏ l : Fin n, (η l : ℝ) ^ (2 * ξ l) = 0 := by
  have hex : ∃ l : Fin n, η l = 0 ∧ ξ l ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ.filter fun l : Fin n ↦ η l = 0) ⊆
        Finset.univ.filter fun l : Fin n ↦ ξ l = 0 := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact hall l hl
    have hle := Finset.card_le_card hsub
    rw [← multCount_def, ← multCount_def] at hle
    omega
  obtain ⟨l, hηl, hξl⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
  rw [hηl, Nat.cast_zero, zero_pow (by omega)]

/-- Auxiliary vanishing criterion: if $\xi$ and $\eta$ have the same number of zeros but distinct
zero sets, then $\eta^{2\xi} = 0$. -/
private lemma prod_pow_eq_zero_of_zeroSet_ne {n : ℕ} {ξ η : Fin n → ℕ}
    (hcard : multCount ξ 0 = multCount η 0)
    (hne : (Finset.univ.filter fun l : Fin n ↦ ξ l = 0) ≠
      (Finset.univ.filter fun l : Fin n ↦ η l = 0)) :
    ∏ l : Fin n, (η l : ℝ) ^ (2 * ξ l) = 0 := by
  have hex : ∃ l : Fin n, η l = 0 ∧ ξ l ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ.filter fun l : Fin n ↦ η l = 0) ⊆
        Finset.univ.filter fun l : Fin n ↦ ξ l = 0 := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact hall l hl
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [← multCount_def, ← multCount_def, hcard])
    exact hne heq.symm
  obtain ⟨l, hηl, hξl⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
  rw [hηl, Nat.cast_zero, zero_pow (by omega)]

/-- The factor $\boldsymbol{E}$ (and in particular $\boldsymbol{K}$ when $\kappa = 0$) is block
upper-triangular with respect to the dual of the zero-multiplicity count $\lambda(\xi, 0)$. -/
theorem coeffMatrix_factorE_blockTriangular (n κ p : ℕ) :
    (coeffLeftFactor n κ p).BlockTriangular
      (fun ξ : nonnegGrid n κ p ↦ OrderDual.toDual (multCount ξ.1 0)) := by
  intro ξ η hlt
  have hmlt : multCount ξ.1 0 < multCount η.1 0 := OrderDual.toDual_lt_toDual.mp hlt
  rw [coeffLeftFactor_apply, prod_pow_eq_zero_of_multCount_lt hmlt, mul_zero]

/-- For $\kappa = 0$, the coefficient matrix $\boldsymbol{K}$ is block upper-triangular with
respect to `OrderDual.toDual (multCount ξ.1 0)`. -/
theorem coeffMatrix_zero_blockTriangular (n p : ℕ) :
    (coeffMatrix n 0 p).BlockTriangular
      (fun ξ : nonnegGrid n 0 p ↦ OrderDual.toDual (multCount ξ.1 0)) := by
  rw [coeffMatrix_zero_eq_leftFactor]
  exact coeffMatrix_factorE_blockTriangular n 0 p

/-- Equivalence between the $k$-th diagonal block index type `{ξ : nonnegGrid n κ p // ...}` and
`nonnegGridZeroCount n κ p k`. -/
def zeroCountBlockEquiv (n κ p k : ℕ) :
    {ξ : nonnegGrid n κ p // OrderDual.toDual (multCount ξ.1 0) = OrderDual.toDual k} ≃
      nonnegGridZeroCount n κ p k where
  toFun ξ := ⟨ξ.1.1, mem_nonnegGridZeroCount.mpr ⟨ξ.1.2, OrderDual.toDual.injective ξ.2⟩⟩
  invFun η :=
    ⟨⟨η.1, (mem_nonnegGridZeroCount.mp η.2).1⟩, congrArg OrderDual.toDual
      (mem_nonnegGridZeroCount.mp η.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The $k$-th diagonal block of $\boldsymbol{E}$ reindexed to `nonnegGridZeroCount n κ p k`
equals $2^{n - k} \boldsymbol{A}_k$. -/
lemma coeffLeftFactor_toSquareBlock_reindex (n κ p k : ℕ) :
    ((coeffLeftFactor n κ p).toSquareBlock
      (fun ξ : nonnegGrid n κ p ↦ OrderDual.toDual (multCount ξ.1 0)) (OrderDual.toDual k)).reindex
      (zeroCountBlockEquiv n κ p k) (zeroCountBlockEquiv n κ p k) =
    ((2 : ℝ) ^ (n - k)) •
      generatedMatrix (nonnegGridZeroCount n κ p k) (nonnegGridZeroCount n κ p k) := by
  ext ξ η
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, generatedMatrix_apply]
  have hη : multCount η.1 0 = k := (mem_nonnegGridZeroCount.mp η.2).2
  change (2 : ℝ) ^ (n - multCount η.1 0) * ∏ l : Fin n, (η.1 l : ℝ) ^ (2 * ξ.1 l) =
    (2 : ℝ) ^ (n - k) * ∏ l : Fin n, (η.1 l : ℝ) ^ (2 * ξ.1 l)
  rw [hη]

/-- Each diagonal block $\boldsymbol{A}_k$ generated by $\mathcal{I}(n, p; 0, k)$ is block-diagonal
across zero-index sets $J$ of cardinality $k$: off-diagonal blocks between distinct zero sets
vanish identically. -/
theorem generatedMatrix_zeroCount_blockDiagonal (n κ p k : ℕ)
    (ξ η : nonnegGridZeroCount n κ p k)
    (hne : (Finset.univ.filter fun i : Fin n ↦ ξ.1 i = 0) ≠
      (Finset.univ.filter fun i : Fin n ↦ η.1 i = 0)) :
    generatedMatrix (nonnegGridZeroCount n κ p k) (nonnegGridZeroCount n κ p k) ξ η = 0 := by
  rw [generatedMatrix_apply]
  have hcard : multCount ξ.1 0 = multCount η.1 0 :=
    (mem_nonnegGridZeroCount.mp ξ.2).2.trans (mem_nonnegGridZeroCount.mp η.2).2.symm
  exact prod_pow_eq_zero_of_zeroSet_ne hcard hne

/-- Reindexing $\boldsymbol{B}_{k, J}$ along the canonical projection bijection
$\mathcal{I}_J(n, p; 0, |J|) \simeq \mathcal{I}^+(n - |J|, p)$ yields $\boldsymbol{D}_{n - |J|}$. -/
theorem generatedMatrix_zeroOn_reindex_eq_posMatrix {n κ p : ℕ} (J : Finset (Fin n))
    (hJ : ∀ i ∈ J, κ ≤ i.val) :
    (generatedMatrix (nonnegGridZeroOn n κ p J) (nonnegGridZeroOn n κ p J)).reindex
      (nonnegGridZeroOnEquivPosGrid J hJ) (nonnegGridZeroOnEquivPosGrid J hJ) =
    posMatrix (n - J.card) p := by
  ext ξ η
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, generatedMatrix_apply, posMatrix_apply]
  rw [prod_pow_nonnegGridZeroOnEquivPosGrid J hJ]
  simp

/-- The determinant of $\boldsymbol{B}_{k, J}$ equals the determinant of
$\boldsymbol{D}_{n - |J|}$. -/
lemma det_generatedMatrix_zeroOn_eq_det_posMatrix {n κ p : ℕ} (J : Finset (Fin n))
    (hJ : ∀ i ∈ J, κ ≤ i.val) :
    (generatedMatrix (nonnegGridZeroOn n κ p J) (nonnegGridZeroOn n κ p J)).det =
      (posMatrix (n - J.card) p).det := by
  rw [← generatedMatrix_zeroOn_reindex_eq_posMatrix J hJ, Matrix.det_reindex_self]

/-- Canonical equivalence $\mathcal{I}(n, p; 0, 0) \simeq \mathcal{I}^+(n, p)$ for the $k = 0$
boundary block $\boldsymbol{A}_0$. -/
def nonnegGridZeroCountZeroEquivPosGrid (n κ p : ℕ) :
    nonnegGridZeroCount n κ p 0 ≃ posGrid n p where
  toFun ξ := ⟨ξ.1, nonnegGridZeroCount_zero n κ p ▸ ξ.2⟩
  invFun η := ⟨η.1, (nonnegGridZeroCount_zero n κ p).symm ▸ η.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindexing the $k = 0$ boundary block $\boldsymbol{A}_0$ along
`nonnegGridZeroCountZeroEquivPosGrid` yields $\boldsymbol{D}_n$
(Lemma 4.14, `\label{lemma: equivalence off}`, $\boldsymbol{A}_0 = \boldsymbol{D}_n$). -/
theorem generatedMatrix_zeroCount_zero_reindex_eq_posMatrix (n κ p : ℕ) :
    (generatedMatrix (nonnegGridZeroCount n κ p 0) (nonnegGridZeroCount n κ p 0)).reindex
      (nonnegGridZeroCountZeroEquivPosGrid n κ p)
      (nonnegGridZeroCountZeroEquivPosGrid n κ p) =
    posMatrix n p := by
  ext ξ η
  rfl

/-- The determinant of the $k = 0$ boundary block $\boldsymbol{A}_0$ equals
$\det \boldsymbol{D}_n$. -/
theorem det_generatedMatrix_zeroCount_zero_eq_det_posMatrix (n κ p : ℕ) :
    (generatedMatrix (nonnegGridZeroCount n κ p 0) (nonnegGridZeroCount n κ p 0)).det =
      (posMatrix n p).det := by
  rw [← generatedMatrix_zeroCount_zero_reindex_eq_posMatrix n κ p, Matrix.det_reindex_self]

private lemma card_filter_ge_eq_sub {n κ : ℕ} (hκ : κ ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ κ ≤ i.val).card = n - κ := by
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i : Fin n ↦ i.val < κ)
  have hlt_card : (Finset.univ.filter fun i : Fin n ↦ i.val < κ).card = κ := by
    have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < κ).card = (Finset.range κ).card :=
      Finset.card_bij (fun (i : Fin n) _ ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ hab ↦ Fin.ext hab)
        (fun b hb ↦ ⟨⟨b, lt_of_lt_of_le (Finset.mem_range.mp hb) hκ⟩,
          by simp [Finset.mem_range.mp hb], rfl⟩)
    simpa using hbij
  have hneg : (Finset.univ.filter fun i : Fin n ↦ ¬i.val < κ) =
      Finset.univ.filter fun i : Fin n ↦ κ ≤ i.val := by
    ext i; simp
  rw [hneg, hlt_card, Finset.card_univ, Fintype.card_fin] at hcomp
  omega

/-- For $\kappa \le n$, the maximal zero-count block $\mathcal{I}(n, p; 0, n - \kappa)$ coincides
with $\mathcal{I}_J(n, p; 0, n - \kappa)$ for $J = \{i \in \mathrm{Fin}\, n : \kappa \le i\}$. -/
theorem nonnegGridZeroCount_sub (n κ p : ℕ) (hκ : κ ≤ n) :
    nonnegGridZeroCount n κ p (n - κ) =
      nonnegGridZeroOn n κ p (Finset.univ.filter fun i : Fin n ↦ κ ≤ i.val) := by
  ext ξ
  rw [mem_nonnegGridZeroCount, nonnegGridZeroOn_def, Finset.mem_filter]
  refine and_congr_right fun hξ ↦ ?_
  have hsub : (Finset.univ.filter fun i : Fin n ↦ ξ i = 0) ⊆
      Finset.univ.filter fun i : Fin n ↦ κ ≤ i.val := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hlt
    exact Nat.ne_of_gt ((mem_nonnegGrid.mp hξ).2 i (Nat.lt_of_not_ge hlt)) hi
  have hcard := card_filter_ge_eq_sub hκ
  rw [multCount_def]
  constructor
  · intro hmc
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · intro heq
    rw [heq, hcard]

private def finsetEqEquiv {α : Type*} {S₁ S₂ : Finset α} (h : S₁ = S₂) : S₁ ≃ S₂ where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def posGridCongr {m κ : ℕ} (hm : m = κ) (p : ℕ) : posGrid m p ≃ posGrid κ p :=
  hm ▸ Equiv.refl (posGrid m p)

private lemma posMatrix_reindex_posGridCongr {m κ : ℕ} (hm : m = κ) (p : ℕ) :
    (posMatrix m p).reindex (posGridCongr hm p) (posGridCongr hm p) = posMatrix κ p := by
  subst hm
  simp [posGridCongr]

/-- Canonical equivalence $\mathcal{I}(n, p; 0, n - \kappa) \simeq \mathcal{I}^+(\kappa, p)$ for
the $k = n - \kappa$ boundary block $\boldsymbol{A}_{n - \kappa}$ when $\kappa \le n$. -/
def nonnegGridZeroCountSubEquivPosGrid (n κ p : ℕ) (hκ : κ ≤ n) :
    nonnegGridZeroCount n κ p (n - κ) ≃ posGrid κ p :=
  (finsetEqEquiv (nonnegGridZeroCount_sub n κ p hκ)).trans <|
    (nonnegGridZeroOnEquivPosGrid (Finset.univ.filter fun i : Fin n ↦ κ ≤ i.val)
      (fun _ hi ↦ (Finset.mem_filter.mp hi).2)).trans <|
      posGridCongr (by rw [card_filter_ge_eq_sub hκ, Nat.sub_sub_self hκ]) p

/-- Reindexing the $k = n - \kappa$ boundary block $\boldsymbol{A}_{n - \kappa}$ along
`nonnegGridZeroCountSubEquivPosGrid` yields $\boldsymbol{D}_\kappa$ when $\kappa \le n$
(Lemma 4.14, `\label{lemma: equivalence off}`, $\boldsymbol{A}_{n - \kappa} =
\boldsymbol{D}_\kappa$). -/
theorem generatedMatrix_zeroCount_sub_reindex_eq_posMatrix (n κ p : ℕ) (hκ : κ ≤ n) :
    (generatedMatrix (nonnegGridZeroCount n κ p (n - κ))
        (nonnegGridZeroCount n κ p (n - κ))).reindex
      (nonnegGridZeroCountSubEquivPosGrid n κ p hκ)
      (nonnegGridZeroCountSubEquivPosGrid n κ p hκ) =
    posMatrix κ p := by
  let J : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ κ ≤ i.val
  have hJ : ∀ i ∈ J, κ ≤ i.val := fun _ hi ↦ (Finset.mem_filter.mp hi).2
  have hdim : n - J.card = κ := by rw [card_filter_ge_eq_sub hκ, Nat.sub_sub_self hκ]
  have hstep1 :
      (generatedMatrix (nonnegGridZeroCount n κ p (n - κ))
          (nonnegGridZeroCount n κ p (n - κ))).reindex
        (finsetEqEquiv (nonnegGridZeroCount_sub n κ p hκ))
        (finsetEqEquiv (nonnegGridZeroCount_sub n κ p hκ)) =
      generatedMatrix (nonnegGridZeroOn n κ p J) (nonnegGridZeroOn n κ p J) := by
    ext ξ η
    rfl
  change (((generatedMatrix (nonnegGridZeroCount n κ p (n - κ))
        (nonnegGridZeroCount n κ p (n - κ))).reindex
      (finsetEqEquiv (nonnegGridZeroCount_sub n κ p hκ))
      (finsetEqEquiv (nonnegGridZeroCount_sub n κ p hκ))).reindex
    (nonnegGridZeroOnEquivPosGrid J hJ) (nonnegGridZeroOnEquivPosGrid J hJ)).reindex
    (posGridCongr hdim p) (posGridCongr hdim p) = posMatrix κ p
  rw [hstep1, generatedMatrix_zeroOn_reindex_eq_posMatrix J hJ,
    posMatrix_reindex_posGridCongr hdim p]

/-- The determinant of the $k = n - \kappa$ boundary block $\boldsymbol{A}_{n - \kappa}$ equals
$\det \boldsymbol{D}_\kappa$ when $\kappa \le n$. -/
theorem det_generatedMatrix_zeroCount_sub_eq_det_posMatrix (n κ p : ℕ) (hκ : κ ≤ n) :
    (generatedMatrix (nonnegGridZeroCount n κ p (n - κ))
        (nonnegGridZeroCount n κ p (n - κ))).det =
      (posMatrix κ p).det := by
  rw [← generatedMatrix_zeroCount_sub_reindex_eq_posMatrix n κ p hκ, Matrix.det_reindex_self]

/-- The determinant of $\boldsymbol{A}_k$ (generated by $\mathcal{I}(n, p; 0, k)$) factors as the
product of $\det \boldsymbol{B}_{k, J}$ over all $k$-element subsets $J$ of
$\{i \in \mathrm{Fin}\, n : \kappa \le i\}$. -/
theorem det_generatedMatrix_zeroCount (n κ p k : ℕ) :
    (generatedMatrix (nonnegGridZeroCount n κ p k) (nonnegGridZeroCount n κ p k)).det =
      ∏ J ∈ (Finset.univ.filter fun i : Fin n ↦ κ ≤ i.val).powersetCard k,
        (generatedMatrix (nonnegGridZeroOn n κ p J) (nonnegGridZeroOn n κ p J)).det := by
  classical
  let sValid : Finset (Finset (Fin n)) :=
    (Finset.univ.filter fun i : Fin n ↦ κ ≤ i.val).powersetCard k
  -- Every element of `nonnegGridZeroCount n κ p k` maps to its zero set in `sValid`.
  let zSet : nonnegGridZeroCount n κ p k → Finset (Fin n) :=
    fun ξ ↦ Finset.univ.filter fun i : Fin n ↦ ξ.1 i = 0
  have hzSet_mem : ∀ ξ : nonnegGridZeroCount n κ p k, zSet ξ ∈ sValid := by
    intro ξ
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [zSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hlt
      exact Nat.ne_of_gt ((mem_nonnegGrid.mp (mem_nonnegGridZeroCount.mp ξ.2).1).2 i
        (Nat.lt_of_not_ge hlt)) hi
    · have hmc := (mem_nonnegGridZeroCount.mp ξ.2).2
      rw [multCount_def] at hmc
      exact hmc
  -- Choose an arbitrary linear order on `Finset (Fin n)` via `Fintype.equivFin`.
  let eOrd : Finset (Fin n) ≃ Fin (Fintype.card (Finset (Fin n))) := Fintype.equivFin _
  have hbt : (generatedMatrix (nonnegGridZeroCount n κ p k)
      (nonnegGridZeroCount n κ p k)).BlockTriangular (fun ξ ↦ eOrd (zSet ξ)) := by
    intro ξ η hlt
    exact generatedMatrix_zeroCount_blockDiagonal n κ p k ξ η
      (fun heq ↦ (ne_of_lt hlt) (congrArg eOrd heq.symm))
  rw [hbt.det]
  have himg_sub : Finset.univ.image (fun ξ : nonnegGridZeroCount n κ p k ↦ eOrd (zSet ξ)) ⊆
      sValid.image eOrd := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨ξ, _, rfl⟩
    exact Finset.mem_image_of_mem eOrd (hzSet_mem ξ)
  have hprod_expand :
      ∏ a ∈ Finset.univ.image (fun ξ : nonnegGridZeroCount n κ p k ↦ eOrd (zSet ξ)),
        ((generatedMatrix (nonnegGridZeroCount n κ p k)
          (nonnegGridZeroCount n κ p k)).toSquareBlock (fun ξ ↦ eOrd (zSet ξ)) a).det =
      ∏ a ∈ sValid.image eOrd,
        ((generatedMatrix (nonnegGridZeroCount n κ p k)
          (nonnegGridZeroCount n κ p k)).toSquareBlock (fun ξ ↦ eOrd (zSet ξ)) a).det := by
    refine Finset.prod_subset himg_sub fun a _ ha ↦ ?_
    have : IsEmpty {ξ : nonnegGridZeroCount n κ p k // eOrd (zSet ξ) = a} :=
      ⟨fun ξ ↦ ha (Finset.mem_image.mpr ⟨ξ.1, Finset.mem_univ _, ξ.2⟩)⟩
    exact Matrix.det_isEmpty
  rw [hprod_expand, Finset.prod_image (fun _ _ _ _ h ↦ eOrd.injective h)]
  refine Finset.prod_congr rfl fun J hJ ↦ ?_
  have hJcard : J.card = k := (Finset.mem_powersetCard.mp hJ).2
  let eBlock : {ξ : nonnegGridZeroCount n κ p k // eOrd (zSet ξ) = eOrd J} ≃
      nonnegGridZeroOn n κ p J :=
    { toFun := fun ξ ↦ ⟨ξ.1.1, by
        rw [mem_nonnegGridZeroOn]
        have hEq : zSet ξ.1 = J := eOrd.injective ξ.2
        refine ⟨(mem_nonnegGridZeroCount.mp ξ.1.2).1, fun i ↦ ?_⟩
        have hmem : i ∈ zSet ξ.1 ↔ i ∈ J := by rw [hEq]
        simpa [zSet] using hmem⟩
      invFun := fun η ↦ ⟨⟨η.1, by
        rw [mem_nonnegGridZeroCount]
        have hη := mem_nonnegGridZeroOn.mp η.2
        refine ⟨hη.1, ?_⟩
        have hEq : (Finset.univ.filter fun i : Fin n ↦ η.1 i = 0) = J := by
          ext i; simp [hη.2 i]
        rw [multCount_def, hEq, hJcard]⟩, by
        congr 1
        ext i
        simp [zSet, (mem_nonnegGridZeroOn.mp η.2).2 i]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_reindex_self eBlock]
  rfl

/-- For any $n, \kappa, p$ with $\kappa \le n$, the determinant of $\boldsymbol{E}$ equals a
positive power of $2$ times $\prod_{k = 0}^{n - \kappa} \det \boldsymbol{A}_k$. -/
theorem det_coeffLeftFactor_blocks (n κ p : ℕ) (hκ : κ ≤ n) :
    (coeffLeftFactor n κ p).det =
      (∏ k ∈ Finset.range (n - κ + 1),
        ((2 : ℝ) ^ (n - k)) ^ (nonnegGridZeroCount n κ p k).card) *
      ∏ k ∈ Finset.range (n - κ + 1),
        (generatedMatrix (nonnegGridZeroCount n κ p k) (nonnegGridZeroCount n κ p k)).det := by
  classical
  rw [(coeffMatrix_factorE_blockTriangular n κ p).det]
  have himg_sub :
      Finset.univ.image (fun ξ : nonnegGrid n κ p ↦ OrderDual.toDual (multCount ξ.1 0)) ⊆
        (Finset.range (n - κ + 1)).image OrderDual.toDual := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨ξ, _, rfl⟩
    refine Finset.mem_image_of_mem OrderDual.toDual ?_
    rw [Finset.mem_range]
    by_contra hge
    have hgt : n - κ < multCount ξ.1 0 := by omega
    have hemp := nonnegGridZeroCount_eq_empty_of_gt (p := p) hκ hgt
    have hmem : ξ.1 ∈ nonnegGridZeroCount n κ p (multCount ξ.1 0) :=
      mem_nonnegGridZeroCount.mpr ⟨ξ.2, rfl⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  have hprod_expand :
      ∏ a ∈ Finset.univ.image (fun ξ : nonnegGrid n κ p ↦ OrderDual.toDual (multCount ξ.1 0)),
        ((coeffLeftFactor n κ p).toSquareBlock
          (fun ξ : nonnegGrid n κ p ↦ OrderDual.toDual (multCount ξ.1 0)) a).det =
      ∏ a ∈ (Finset.range (n - κ + 1)).image OrderDual.toDual,
        ((coeffLeftFactor n κ p).toSquareBlock
          (fun ξ : nonnegGrid n κ p ↦ OrderDual.toDual (multCount ξ.1 0)) a).det := by
    refine Finset.prod_subset himg_sub fun a _ ha ↦ ?_
    have : IsEmpty {ξ : nonnegGrid n κ p // OrderDual.toDual (multCount ξ.1 0) = a} :=
      ⟨fun ξ ↦ ha (Finset.mem_image.mpr ⟨ξ.1, Finset.mem_univ _, ξ.2⟩)⟩
    exact Matrix.det_isEmpty
  rw [hprod_expand, Finset.prod_image (fun _ _ _ _ h ↦ OrderDual.toDual.injective h),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Matrix.det_reindex_self (zeroCountBlockEquiv n κ p k),
    coeffLeftFactor_toSquareBlock_reindex, Matrix.det_smul, Fintype.card_coe]

/-- Determinant decomposition of $\boldsymbol{K}$ for $\kappa = 0$ into blocks $\boldsymbol{A}_k$
and sub-blocks $\boldsymbol{B}_{k, J}$. -/
theorem det_coeffMatrix_zero_blocks (n p : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (coeffMatrix n 0 p).det =
        C * ∏ k ∈ Finset.range n,
          (generatedMatrix (nonnegGridZeroCount n 0 p k) (nonnegGridZeroCount n 0 p k)).det ∧
      (coeffMatrix n 0 p).det =
        C * (generatedMatrix (nonnegGridZeroCount n 0 p 0) (nonnegGridZeroCount n 0 p 0)).det *
          ∏ k ∈ Finset.Icc 1 (n - 1),
            ∏ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              (generatedMatrix (nonnegGridZeroOn n 0 p J) (nonnegGridZeroOn n 0 p J)).det := by
  let C : ℝ := ∏ k ∈ Finset.range (n + 1),
    ((2 : ℝ) ^ (n - k)) ^ (nonnegGridZeroCount n 0 p k).card
  have hCpos : 0 < C := Finset.prod_pos fun k _ ↦ by positivity
  have hdetA : (coeffMatrix n 0 p).det =
      C * ∏ k ∈ Finset.range n,
        (generatedMatrix (nonnegGridZeroCount n 0 p k) (nonnegGridZeroCount n 0 p k)).det := by
    rw [coeffMatrix_zero_eq_leftFactor, det_coeffLeftFactor_blocks n 0 p (Nat.zero_le n)]
    simp only [Nat.sub_zero]
    have hAn : (generatedMatrix (nonnegGridZeroCount n 0 p n)
        (nonnegGridZeroCount n 0 p n)).det = 1 := by
      have hsing : nonnegGridZeroCount n 0 p n = {0} := nonnegGridZeroCount_self n p
      let eUnit : nonnegGridZeroCount n 0 p n ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨0, hsing ▸ Finset.mem_singleton_self 0⟩
          left_inv := fun ξ ↦ by
            apply Subtype.ext
            have hmem : ξ.1 ∈ ({0} : Finset (Fin n → ℕ)) := hsing ▸ ξ.2
            exact (Finset.mem_singleton.mp hmem).symm
          right_inv := fun _ ↦ rfl }
      rw [← Matrix.det_reindex_self eUnit, Matrix.det_unique]
      simp [eUnit]
    change C * ∏ k ∈ Finset.range (n + 1),
        (generatedMatrix (nonnegGridZeroCount n 0 p k) (nonnegGridZeroCount n 0 p k)).det =
      C * ∏ k ∈ Finset.range n,
        (generatedMatrix (nonnegGridZeroCount n 0 p k) (nonnegGridZeroCount n 0 p k)).det
    rw [Finset.prod_range_succ, hAn, mul_one]
  refine ⟨C, hCpos, hdetA, ?_⟩
  rw [hdetA]
  cases n with
  | zero =>
    have h0 : nonnegGridZeroCount 0 0 p 0 = {0} := nonnegGridZeroCount_self 0 p
    have hdet0 : (generatedMatrix (nonnegGridZeroCount 0 0 p 0)
        (nonnegGridZeroCount 0 0 p 0)).det = 1 := by
      let eUnit : nonnegGridZeroCount 0 0 p 0 ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨0, h0 ▸ Finset.mem_singleton_self 0⟩
          left_inv := fun ξ ↦ Subtype.ext (Subsingleton.elim _ _)
          right_inv := fun _ ↦ rfl }
      rw [← Matrix.det_reindex_self eUnit, Matrix.det_unique]
      simp [eUnit]
    simp [hdet0]
  | succ m =>
    rw [Finset.prod_range_succ', mul_assoc]
    congr 1
    rw [mul_comm]
    congr 1
    have hIcc : Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩; omega
    rw [Nat.add_sub_cancel, hIcc, Finset.prod_image (fun a _ b _ h ↦ Nat.succ.inj h)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [det_generatedMatrix_zeroCount]
    have hfilt : (Finset.univ.filter fun i : Fin (m + 1) ↦ 0 ≤ i.val) = Finset.univ := by
      ext i; simp
    rw [hfilt]

/-- Reduction of $\det \boldsymbol{K}$ for $\kappa = 0$ to a product of powers of
$\det \boldsymbol{D}_k$:
$\det \boldsymbol{K} = C \prod_{k = 1}^n (\det \boldsymbol{D}_k)^{\binom{n}{k}}$ with $C > 0$. -/
theorem det_coeffMatrix_zero_eq_prod_posMatrix (n p : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (coeffMatrix n 0 p).det =
        C * ∏ k ∈ Finset.Icc 1 n, (posMatrix k p).det ^ (n.choose k) := by
  obtain ⟨C, hCpos, hdetA, _⟩ := det_coeffMatrix_zero_blocks n p
  refine ⟨C, hCpos, ?_⟩
  rw [hdetA]
  congr 1
  have hAk : ∀ k ∈ Finset.range n,
      (generatedMatrix (nonnegGridZeroCount n 0 p k) (nonnegGridZeroCount n 0 p k)).det =
        (posMatrix (n - k) p).det ^ (n.choose k) := by
    intro k _
    rw [det_generatedMatrix_zeroCount]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.val) = Finset.univ := by
      ext i; simp
    rw [hfilt]
    have hcongr : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (generatedMatrix (nonnegGridZeroOn n 0 p J) (nonnegGridZeroOn n 0 p J)).det =
          (posMatrix (n - k) p).det := by
      intro J hJ
      have hcard : J.card = k := (Finset.mem_powersetCard.mp hJ).2
      rw [det_generatedMatrix_zeroOn_eq_det_posMatrix J (fun _ _ ↦ Nat.zero_le _), hcard]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_congr rfl hAk]
  refine Finset.prod_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact ⟨n - m, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    congr 1
    exact (Nat.choose_symm (Nat.le_of_lt hk)).symm

/-- General reduction of $\det \boldsymbol{K}$ for any $0 \le \kappa \le n$ to a nonzero constant
times $\prod_{k = 0}^{n - \kappa} (\det \boldsymbol{D}_{n - k})^{\binom{n - \kappa}{k}}$. -/
theorem det_coeffMatrix_eq_prod_posMatrix (n κ p : ℕ) (hκ : κ ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      (coeffMatrix n κ p).det =
        C * ∏ k ∈ Finset.range (n - κ + 1),
          (posMatrix (n - k) p).det ^ ((n - κ).choose k) := by
  rw [coeffMatrix_eq_mul_diagonal, Matrix.det_mul, coeffRightFactor_def, Matrix.det_diagonal,
    det_coeffLeftFactor_blocks n κ p hκ]
  let C₁ : ℝ := ∏ k ∈ Finset.range (n - κ + 1),
    ((2 : ℝ) ^ (n - k)) ^ (nonnegGridZeroCount n κ p k).card
  let C₂ : ℝ := ∏ η : nonnegGrid n κ p,
    ∏ l : Fin n, if l.val < κ then ((η.1 l : ℝ))⁻¹ else 1
  have hC₁ : 0 < C₁ := Finset.prod_pos fun k _ ↦ by positivity
  have hC₂ : 0 < C₂ := by
    refine Finset.prod_pos fun η _ ↦ Finset.prod_pos fun l _ ↦ ?_
    split_ifs with hl
    · have hpos : 0 < η.1 l := (mem_nonnegGrid.mp η.2).2 l hl
      positivity
    · positivity
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  have hAk : ∀ k ∈ Finset.range (n - κ + 1),
      (generatedMatrix (nonnegGridZeroCount n κ p k) (nonnegGridZeroCount n κ p k)).det =
        (posMatrix (n - k) p).det ^ ((n - κ).choose k) := by
    intro k _
    rw [det_generatedMatrix_zeroCount]
    have hcongr : ∀ J ∈ (Finset.univ.filter fun i : Fin n ↦ κ ≤ i.val).powersetCard k,
        (generatedMatrix (nonnegGridZeroOn n κ p J) (nonnegGridZeroOn n κ p J)).det =
          (posMatrix (n - k) p).det := by
      intro J hJ
      have hsub := (Finset.mem_powersetCard.mp hJ).1
      have hcard : J.card = k := (Finset.mem_powersetCard.mp hJ).2
      have hJge : ∀ i ∈ J, κ ≤ i.val := fun i hi ↦ (Finset.mem_filter.mp (hsub hi)).2
      rw [det_generatedMatrix_zeroOn_eq_det_posMatrix J hJge, hcard]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_powersetCard,
      card_filter_ge_eq_sub hκ]
  rw [Finset.prod_congr rfl hAk]
  ring

/-! ### Exact determinant formula for `evalMatrixE` (Chung-Yao Newton-basis induction) -/

/-- The simplicial Vandermonde matrix indexed by $\mathcal{I}(n, d)$ (with $\kappa = 0$), with
$(\alpha, \beta)$-entry $\prod_{l = 1}^n x(\beta_l)^{\alpha_l}$, over any commutative ring $R$. -/
private def simplicialVandermonde {R : Type*} [CommRing R] (n d : ℕ) (x : ℕ → R) :
    Matrix (nonnegGrid n 0 d) (nonnegGrid n 0 d) R :=
  Matrix.of fun α β ↦ ∏ l : Fin n, x (β.1 l) ^ (α.1 l)

/-- The univariate Newton-basis polynomial $P_k(t) = \prod_{r < k} (t - x_r)$ over $R$. -/
private noncomputable def newtonPoly {R : Type*} [CommRing R] (x : ℕ → R) (k : ℕ) : R[X] :=
  ∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (x r))

private lemma newtonPoly_monic {R : Type*} [CommRing R] (x : ℕ → R) (k : ℕ) :
    (newtonPoly x k).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

private lemma newtonPoly_natDegree {R : Type*} [CommRing R] [Nontrivial R] (x : ℕ → R) (k : ℕ) :
    (newtonPoly x k).natDegree = k := by
  rw [newtonPoly, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
  simp

private lemma newtonPoly_eval {R : Type*} [CommRing R] (x : ℕ → R) (k : ℕ) (t : R) :
    (newtonPoly x k).eval t = ∏ r ∈ Finset.range k, (t - x r) := by
  rw [newtonPoly, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun r _ ↦ by simp

private lemma newtonPoly_eval_eq_zero_of_lt {R : Type*} [CommRing R] (x : ℕ → R) {k j : ℕ}
    (hjk : j < k) :
    (newtonPoly x k).eval (x j) = 0 := by
  rw [newtonPoly_eval]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hjk) (sub_self _)

private lemma newtonPoly_coeff_eq_zero_of_gt {R : Type*} [CommRing R] (x : ℕ → R) {k r : ℕ}
    (hkr : k < r) :
    (newtonPoly x k).coeff r = 0 := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [newtonPoly_natDegree]; exact hkr)

private lemma newtonPoly_coeff_self {R : Type*} [CommRing R] (x : ℕ → R) (k : ℕ) :
    (newtonPoly x k).coeff k = 1 := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · have hdeg : (newtonPoly x k).natDegree = k := newtonPoly_natDegree x k
    have hlc := (newtonPoly_monic x k).coeff_natDegree
    rw [hdeg] at hlc
    exact hlc

/-- Exact closed-form determinant of the simplicial Vandermonde matrix over any commutative ring
$R$:
$\det V_{n, d}(x) = \prod_{j = 0}^d \prod_{i < j} (x_j - x_i)^{\Lambda_{\mathcal{I}(n, d)}(j)}$. -/
private theorem det_simplicialVandermonde {R : Type*} [CommRing R] (n d : ℕ) (x : ℕ → R) :
    (simplicialVandermonde n d x).det =
      ∏ j ∈ Finset.range (d + 1),
        ∏ i ∈ Finset.range j, (x j - x i) ^ setMultCount (nonnegGrid n 0 d) j := by
  induction n generalizing d with
  | zero =>
    have h0 : nonnegGrid 0 0 d = {0} := by
      ext α
      simp [Subsingleton.elim α 0]
    let eUnit : nonnegGrid 0 0 d ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨0, h0 ▸ Finset.mem_singleton_self 0⟩
        left_inv := fun α ↦ Subtype.ext (Subsingleton.elim _ _)
        right_inv := fun _ ↦ rfl }
    rw [← Matrix.det_reindex_self eUnit, Matrix.det_unique]
    have hset0 : ∀ j, setMultCount (nonnegGrid 0 0 d) j = 0 := by
      intro j
      simp [setMultCount_def, multCount_def]
    simp [simplicialVandermonde, hset0]
  | succ n ih =>
    -- Change row basis in the last coordinate from monomials `t^k` to Newton polynomials `P_k(t)`.
    let initPart (α : Fin (n + 1) → ℕ) : Fin n → ℕ := fun i ↦ α i.castSucc
    let lastCoord (α : Fin (n + 1) → ℕ) : ℕ := α (Fin.last n)
    -- Lower-triangular unitriangular change-of-basis matrix `U` acting on the last coordinate.
    let U : Matrix (nonnegGrid (n + 1) 0 d) (nonnegGrid (n + 1) 0 d) R :=
      Matrix.of fun α γ ↦
        if initPart α.1 = initPart γ.1 then (newtonPoly x (lastCoord α.1)).coeff (lastCoord γ.1)
        else 0
    -- `U` is block triangular in `OrderDual.toDual (lastCoord α.1)`
    -- (lower triangular in `lastCoord`).
    have hU_bt : U.BlockTriangular
        (fun α : nonnegGrid (n + 1) 0 d ↦ OrderDual.toDual (lastCoord α.1)) := by
      intro α γ hlt
      have hgt : lastCoord α.1 < lastCoord γ.1 := OrderDual.toDual_lt_toDual.mp hlt
      change (if initPart α.1 = initPart γ.1 then
        (newtonPoly x (lastCoord α.1)).coeff (lastCoord γ.1) else 0) = 0
      split_ifs with heq
      · exact newtonPoly_coeff_eq_zero_of_gt x hgt
      · rfl
    have hU_det : U.det = 1 := by
      classical
      rw [hU_bt.det]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      have hdiag : U.toSquareBlock
          (fun α : nonnegGrid (n + 1) 0 d ↦ OrderDual.toDual (lastCoord α.1)) k = 1 := by
        ext α γ
        simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply]
        change (if initPart α.1.1 = initPart γ.1.1 then
          (newtonPoly x (lastCoord α.1.1)).coeff (lastCoord γ.1.1) else 0) =
          if α = γ then 1 else 0
        have hEq : α = γ ↔ initPart α.1.1 = initPart γ.1.1 := by
          constructor
          · intro h; subst h; rfl
          · intro h
            apply Subtype.ext; apply Subtype.ext
            ext i
            refine Fin.lastCases ?_ ?_ i
            · exact OrderDual.toDual.injective (α.2.trans γ.2.symm)
            · intro j; exact congrFun h j
        by_cases hα : α = γ
        · simp [hα, newtonPoly_coeff_self]
        · have hinit : initPart α.1.1 ≠ initPart γ.1.1 := mt hEq.mpr hα
          simp [hα, hinit]
      rw [hdiag, Matrix.det_one]
    -- Compute the product matrix `M = U * simplicialVandermonde (n + 1) d x`.
    let M : Matrix (nonnegGrid (n + 1) 0 d) (nonnegGrid (n + 1) 0 d) R :=
      U * simplicialVandermonde (n + 1) d x
    have hM_entry : ∀ α β : nonnegGrid (n + 1) 0 d,
        M α β = (∏ i : Fin n, x (β.1 i.castSucc) ^ (α.1 i.castSucc)) *
          (newtonPoly x (lastCoord α.1)).eval (x (lastCoord β.1)) := by
      intro α β
      change (U * simplicialVandermonde (n + 1) d x) α β = _
      rw [Matrix.mul_apply]
      -- Only `γ` with `initPart γ.1 = initPart α.1` and `lastCoord γ.1 ≤ lastCoord α.1` contribute.
      have hα_init_sum : l1Norm (initPart α.1) + lastCoord α.1 ≤ d := by
        have hsum : l1Norm α.1 = l1Norm (initPart α.1) + lastCoord α.1 := by
          rw [l1Norm_def, l1Norm_def, Fin.sum_univ_castSucc]
        rw [← hsum]
        exact (mem_nonnegGrid.mp α.2).1
      -- Reindex the nonzero terms by `r = lastCoord γ.1 ∈ range (lastCoord α.1 + 1)`.
      let mkGamma (r : ℕ) (hr : r ≤ lastCoord α.1) : nonnegGrid (n + 1) 0 d :=
        ⟨Fin.snoc (initPart α.1) r, by
          rw [mem_nonnegGrid]
          refine ⟨?_, fun _ h0 ↦ False.elim (Nat.not_lt_zero _ h0)⟩
          rw [l1Norm_def, Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hinit : ∑ i : Fin n, initPart α.1 i = l1Norm (initPart α.1) := (l1Norm_def _).symm
          omega⟩
      let S : Finset (nonnegGrid (n + 1) 0 d) :=
        Finset.univ.filter fun γ ↦ initPart α.1 = initPart γ.1 ∧ lastCoord γ.1 ≤ lastCoord α.1
      have hsub : ∑ γ : nonnegGrid (n + 1) 0 d, U α γ * simplicialVandermonde (n + 1) d x γ β =
          ∑ γ ∈ S, U α γ * simplicialVandermonde (n + 1) d x γ β := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun γ _ hnot ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hnot
        change (if initPart α.1 = initPart γ.1 then
          (newtonPoly x (lastCoord α.1)).coeff (lastCoord γ.1) else 0) * _ = 0
        split_ifs with hinit
        · rw [newtonPoly_coeff_eq_zero_of_gt x (hnot hinit), zero_mul]
        · rw [zero_mul]
      rw [hsub]
      have hbij : ∑ γ ∈ S, U α γ * simplicialVandermonde (n + 1) d x γ β =
          ∑ r ∈ Finset.range (lastCoord α.1 + 1),
            (newtonPoly x (lastCoord α.1)).coeff r *
              ((∏ i : Fin n, x (β.1 i.castSucc) ^ (α.1 i.castSucc)) *
                x (lastCoord β.1) ^ r) := by
        refine Finset.sum_bij (fun γ _ ↦ lastCoord γ.1) ?_ ?_ ?_ ?_
        · intro γ hγ
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hγ.2)
        · intro γ₁ hγ₁ γ₂ hγ₂ heq
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hγ₁ hγ₂
          apply Subtype.ext
          ext i
          refine Fin.lastCases ?_ ?_ i
          · exact heq
          · intro j
            have h1 := congrFun hγ₁.1 j
            have h2 := congrFun hγ₂.1 j
            exact h1.symm.trans h2
        · intro r hr
          rw [Finset.mem_range] at hr
          refine ⟨mkGamma r (Nat.le_of_lt_succ hr), ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, by simp [mkGamma, lastCoord, Nat.le_of_lt_succ hr]⟩
            ext i; simp [mkGamma, initPart]
          · simp [mkGamma, lastCoord]
        · intro γ hγ
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
          change (if initPart α.1 = initPart γ.1 then
            (newtonPoly x (lastCoord α.1)).coeff (lastCoord γ.1) else 0) *
            (∏ l : Fin (n + 1), x (β.1 l) ^ (γ.1 l)) = _
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hγ.1)), Fin.prod_univ_castSucc]
          congr 1
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hi : α.1 i.castSucc = γ.1 i.castSucc := congrFun hγ.1 i
          rw [hi]
      rw [hbij]
      have heval : (newtonPoly x (lastCoord α.1)).eval (x (lastCoord β.1)) =
          ∑ r ∈ Finset.range (lastCoord α.1 + 1),
            (newtonPoly x (lastCoord α.1)).coeff r * x (lastCoord β.1) ^ r := by
        rcases subsingleton_or_nontrivial R with hsub | hnt
        · exact Subsingleton.elim _ _
        · exact Polynomial.eval_eq_sum_range' (n := lastCoord α.1 + 1)
            (by rw [newtonPoly_natDegree]; omega) _
      rw [heval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    -- `M` is block upper-triangular with respect to `lastCoord`.
    have hM_bt : M.BlockTriangular (fun α : nonnegGrid (n + 1) 0 d ↦ lastCoord α.1) := by
      intro α β hlt
      rw [hM_entry, newtonPoly_eval_eq_zero_of_lt x hlt, mul_zero]
    -- Compute `det (simplicialVandermonde (n + 1) d x) = det M`.
    have hdet_eq : (simplicialVandermonde (n + 1) d x).det = M.det := by
      rw [Matrix.det_mul, hU_det, one_mul]
    rw [hdet_eq]
    classical
    rw [hM_bt.det]
    have himg_eq :
        Finset.univ.image (fun α : nonnegGrid (n + 1) 0 d ↦ lastCoord α.1) =
          Finset.range (d + 1) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨α, rfl⟩
        exact Nat.lt_succ_of_le ((le_l1Norm α.1 (Fin.last n)).trans (mem_nonnegGrid.mp α.2).1)
      · intro hk
        refine ⟨⟨Fin.snoc 0 k, ?_⟩, by simp [lastCoord]⟩
        rw [mem_nonnegGrid]
        refine ⟨?_, fun _ h0 ↦ False.elim (Nat.not_lt_zero _ h0)⟩
        rw [l1Norm_def, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, Finset.sum_const_zero,
          zero_add]
        omega
    rw [himg_eq]
    -- Identify each diagonal block `k ∈ range (d + 1)`
    -- with `c_k • simplicialVandermonde n (d - k) x`.
    have hblock : ∀ k ∈ Finset.range (d + 1),
        (M.toSquareBlock (fun α : nonnegGrid (n + 1) 0 d ↦ lastCoord α.1) k).det =
          (∏ i ∈ Finset.range k, (x k - x i) ^ (nonnegGrid n 0 (d - k)).card) *
          ∏ j ∈ Finset.range (d - k + 1),
            ∏ i ∈ Finset.range j, (x j - x i) ^ setMultCount (nonnegGrid n 0 (d - k)) j := by
      intro k hk
      rw [Finset.mem_range] at hk
      let eSlice : {α : nonnegGrid (n + 1) 0 d // lastCoord α.1 = k} ≃
          nonnegGrid n 0 (d - k) :=
        { toFun := fun α ↦ ⟨initPart α.1.1, by
            rw [mem_nonnegGrid]
            refine ⟨?_, fun _ h0 ↦ False.elim (Nat.not_lt_zero _ h0)⟩
            have hsum : l1Norm α.1.1 = l1Norm (initPart α.1.1) + lastCoord α.1.1 := by
              rw [l1Norm_def, l1Norm_def, Fin.sum_univ_castSucc]
            have hle := (mem_nonnegGrid.mp α.1.2).1
            have hk_eq := α.2
            omega⟩
          invFun := fun β ↦ ⟨⟨Fin.snoc β.1 k, by
            rw [mem_nonnegGrid]
            refine ⟨?_, fun _ h0 ↦ False.elim (Nat.not_lt_zero _ h0)⟩
            rw [l1Norm_def, Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            have hle : l1Norm β.1 ≤ d - k := (mem_nonnegGrid.mp β.2).1
            rw [l1Norm_def] at hle
            omega⟩, by simp [lastCoord]⟩
          left_inv := fun α ↦ by
            apply Subtype.ext; apply Subtype.ext
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [α.2, lastCoord]
            · intro j; simp [initPart]
          right_inv := fun β ↦ by
            apply Subtype.ext
            ext i; simp [initPart] }
      have hreindex :
          (M.toSquareBlock (fun α : nonnegGrid (n + 1) 0 d ↦ lastCoord α.1) k).reindex
            eSlice eSlice =
          ((newtonPoly x k).eval (x k)) • simplicialVandermonde n (d - k) x := by
        ext α β
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
          Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, simplicialVandermonde]
        rw [hM_entry]
        simp only [eSlice, Equiv.coe_fn_symm_mk, lastCoord, Fin.snoc_last, Fin.snoc_castSucc]
        ring
      rw [← Matrix.det_reindex_self eSlice, hreindex, Matrix.det_smul, Fintype.card_coe,
        newtonPoly_eval, Finset.prod_pow, ih (d - k)]
    rw [Finset.prod_congr rfl hblock, Finset.prod_mul_distrib]
    have hextend :
        ∏ k ∈ Finset.range (d + 1),
          ∏ j ∈ Finset.range (d - k + 1),
            ∏ i ∈ Finset.range j, (x j - x i) ^ setMultCount (nonnegGrid n 0 (d - k)) j =
        ∏ k ∈ Finset.range (d + 1),
          ∏ j ∈ Finset.range (d + 1),
            ∏ i ∈ Finset.range j, (x j - x i) ^ setMultCount (nonnegGrid n 0 (d - k)) j := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      refine Finset.prod_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ ?_
      rw [Finset.mem_range] at hj hnot
      have hzero : setMultCount (nonnegGrid n 0 (d - k)) j = 0 := by
        rw [setMultCount_def]
        refine Finset.sum_eq_zero fun α hα ↦ ?_
        rw [multCount_eq_zero_iff]
        intro l hl
        have hle := (le_l1Norm α l).trans (mem_nonnegGrid.mp hα).1
        omega
      simp [hzero]
    rw [hextend, Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add,
      setMultCount_nonnegGrid_succ n d j (Nat.le_of_lt_succ hj)]

/-- The evaluation matrix $\boldsymbol{E}(x_1, \dots, x_{p - n + 1})$ indexed by
$\mathcal{I}^+(n, p)$, with $(\xi, \eta)$-entry $\prod_{l = 1}^n x_{\eta_l}^{\xi_l}$, defined over
any commutative ring $R$. -/
def evalMatrixE {R : Type*} [CommRing R] (n p : ℕ) (x : Fin (p - n + 1) → R) :
    Matrix (posGrid n p) (posGrid n p) R :=
  Matrix.of fun ξ η ↦
    ∏ l : Fin n,
      (if h : η.1 l - 1 < p - n + 1 then x ⟨η.1 l - 1, h⟩ else 0) ^ (ξ.1 l)

lemma evalMatrixE_def {R : Type*} [CommRing R] (n p : ℕ) (x : Fin (p - n + 1) → R) :
    evalMatrixE n p x =
      Matrix.of fun ξ η ↦
        ∏ l : Fin n,
          (if h : η.1 l - 1 < p - n + 1 then x ⟨η.1 l - 1, h⟩ else 0) ^ (ξ.1 l) := by
  rfl

@[simp]
lemma evalMatrixE_apply {R : Type*} [CommRing R] (n p : ℕ) (x : Fin (p - n + 1) → R)
    (ξ η : posGrid n p) :
    evalMatrixE n p x ξ η =
      ∏ l : Fin n,
        (if h : η.1 l - 1 < p - n + 1 then x ⟨η.1 l - 1, h⟩ else 0) ^ (ξ.1 l) := by
  rfl

/-- Exact multivariate Vandermonde determinant formula on $\mathcal{I}^+(n, p)$:
for any commutative ring $R$, $n \le p$, and $x : \mathrm{Fin}(p - n + 1) \to R$,
$\det \boldsymbol{E}(x) = \prod_{j} x_j^{\Lambda_{\mathcal{I}^+(n, p)}(j + 1)}
\prod_{i < j} (x_j - x_i)^{\Lambda_{\mathcal{I}^+(n, p)}(j + 1)}$. -/
theorem det_evalMatrixE {R : Type*} [CommRing R] (n p : ℕ) (hp : n ≤ p)
    (x : Fin (p - n + 1) → R) :
    (evalMatrixE n p x).det =
      (∏ j : Fin (p - n + 1), x j ^ setMultCount (posGrid n p) (j.1 + 1)) *
      ∏ j : Fin (p - n + 1),
        ∏ i ∈ Finset.univ.filter (· < j),
          (x j - x i) ^ setMultCount (posGrid n p) (j.1 + 1) := by
  let xExt : ℕ → R := fun k ↦ if h : k < p - n + 1 then x ⟨k, h⟩ else 0
  -- Reindex `evalMatrixE n p x` along `posGridEquivSimplex n p hp`.
  let e := posGridEquivSimplex n p hp
  have hreindex : (evalMatrixE n p x).reindex e e =
      Matrix.of fun α β : nonnegGrid n 0 (p - n) ↦
        (∏ l : Fin n, xExt (β.1 l)) * simplicialVandermonde n (p - n) xExt α β := by
    ext α β
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, evalMatrixE_apply, Matrix.of_apply,
      simplicialVandermonde, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hα : (e.symm α).1 l = α.1 l + 1 := posGridEquivSimplex_symm_apply n p hp α l
    have hβ : (e.symm β).1 l = β.1 l + 1 := posGridEquivSimplex_symm_apply n p hp β l
    rw [hα, hβ, Nat.add_sub_cancel, pow_succ']
  rw [← Matrix.det_reindex_self e, hreindex, Matrix.det_mul_row,
    det_simplicialVandermonde n (p - n) xExt]
  congr 1
  · -- Match `∏ β : nonnegGrid n 0 (p - n), ∏ l : Fin n, xExt (β.1 l)`
    -- with the multiplicity product.
    have hprod_eq :
        ∏ β : nonnegGrid n 0 (p - n), ∏ l : Fin n, xExt (β.1 l) =
        ∏ j : Fin (p - n + 1), x j ^ setMultCount (nonnegGrid n 0 (p - n)) j.1 := by
      have hcoord : ∀ β : nonnegGrid n 0 (p - n),
          ∏ l : Fin n, xExt (β.1 l) =
          ∏ j : Fin (p - n + 1), x j ^ multCount β.1 j.1 := by
        intro β
        calc ∏ l : Fin n, xExt (β.1 l)
            = ∏ l : Fin n, ∏ j : Fin (p - n + 1), if β.1 l = j.1 then x j else 1 := by
              refine Finset.prod_congr rfl fun l _ ↦ ?_
              have hlt : β.1 l < p - n + 1 :=
                Nat.lt_succ_of_le ((le_l1Norm β.1 l).trans (mem_nonnegGrid.mp β.2).1)
              have hite : (∏ j : Fin (p - n + 1), if β.1 l = j.1 then x j else 1) =
                  x ⟨β.1 l, hlt⟩ := by
                rw [Finset.prod_eq_single ⟨β.1 l, hlt⟩]
                · simp
                · intro b _ hne
                  have hval : β.1 l ≠ b.1 := fun h ↦ hne (Fin.ext h.symm)
                  simp [hval]
                · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
              rw [hite]
              change (if h : β.1 l < p - n + 1 then x ⟨β.1 l, h⟩ else 0) = x ⟨β.1 l, hlt⟩
              split_ifs
              rfl
          _ = ∏ j : Fin (p - n + 1), ∏ l : Fin n, if β.1 l = j.1 then x j else 1 :=
              Finset.prod_comm
          _ = ∏ j : Fin (p - n + 1), x j ^ multCount β.1 j.1 := by
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              rw [multCount_def, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rw [Finset.prod_congr rfl (fun β _ ↦ hcoord β), Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Finset.prod_pow_eq_pow_sum, setMultCount_def]
      congr 1
      exact Finset.sum_coe_sort (nonnegGrid n 0 (p - n)) fun ξ ↦ multCount ξ j.1
    rw [hprod_eq]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [setMultCount_posGrid_eq_simplex n p j.1 hp]
  · -- Match the `range (p - n + 1)` product with the `Fin (p - n + 1)` product.
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [setMultCount_posGrid_eq_simplex n p j.1 hp]
    refine Finset.prod_bij (fun i hi ↦ ⟨i, lt_trans (Finset.mem_range.mp hi) j.2⟩) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.lt_def.mpr (Finset.mem_range.mp hi)
    · intro a _ b _ h
      exact congrArg Fin.val h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨i.1, Finset.mem_range.mpr (Fin.lt_def.mp hi), Fin.ext rfl⟩
    · intro i hi
      have hlt : i < p - n + 1 := lt_trans (Finset.mem_range.mp hi) j.2
      have hx1 : xExt j.1 = x j := by
        change (if h : j.1 < p - n + 1 then x ⟨j.1, h⟩ else 0) = x j
        split_ifs with h
        · rfl
        · exact False.elim (h j.2)
      have hx2 : xExt i = x ⟨i, hlt⟩ := by
        change (if h : i < p - n + 1 then x ⟨i, h⟩ else 0) = x ⟨i, hlt⟩
        split_ifs
        rfl
      rw [hx1, hx2]

/-! ### Non-singularity of $\boldsymbol{D}_n$ and $\boldsymbol{K}$ -/

/-- Non-singularity of $\boldsymbol{D}_n$ for all $n, p \in \mathbb{N}$. -/
theorem det_posMatrix_ne_zero (n p : ℕ) : (posMatrix n p).det ≠ 0 := by
  by_cases hlt : p < n
  · have hemp : posGrid n p = ∅ := posGrid_eq_empty_of_lt hlt
    have : IsEmpty (posGrid n p) := ⟨fun ξ ↦ by rw [hemp] at ξ; exact Finset.notMem_empty _ ξ.2⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  · have hp : n ≤ p := Nat.le_of_not_lt hlt
    let x : Fin (p - n + 1) → ℝ := fun j ↦ ((j.1 + 1 : ℕ) : ℝ) ^ 2
    have hmatch : posMatrix n p = evalMatrixE n p x := by
      ext ξ η
      rw [posMatrix_apply, evalMatrixE_apply]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      have hpos : 1 ≤ η.1 l := (mem_posGrid.mp η.2).1 l
      have hle : η.1 l ≤ p - n + 1 := coord_le_sub_add_one_of_mem_posGrid η.2 l
      have hlt' : η.1 l - 1 < p - n + 1 := by omega
      split_ifs
      simp only [x, Nat.sub_add_cancel hpos, ← pow_mul]
    rw [hmatch, det_evalMatrixE n p hp x]
    refine mul_ne_zero ?_ ?_
    · refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ ?_
      dsimp only [x]
      positivity
    · refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
      refine pow_ne_zero _ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi
      dsimp only [x]
      have hij : ((i.1 + 1 : ℕ) : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hi
      have hsq : ((i.1 + 1 : ℕ) : ℝ) ^ 2 < ((j.1 + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      linarith

/-- Non-singularity of the coefficient matrix $\boldsymbol{K}$ for $\kappa = 0$. -/
theorem det_coeffMatrix_zero_ne_zero (n p : ℕ) : (coeffMatrix n 0 p).det ≠ 0 := by
  obtain ⟨C, hCpos, hdet⟩ := det_coeffMatrix_zero_eq_prod_posMatrix n p
  rw [hdet]
  refine mul_ne_zero (ne_of_gt hCpos) ?_
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (det_posMatrix_ne_zero k p)

/-- Non-singularity of the coefficient matrix $\boldsymbol{K}$ for arbitrary
$0 \le \kappa \le n$. -/
theorem det_coeffMatrix_ne_zero (n κ p : ℕ) (hκ : κ ≤ n) : (coeffMatrix n κ p).det ≠ 0 := by
  obtain ⟨C, hCpos, hdet⟩ := det_coeffMatrix_eq_prod_posMatrix n κ p hκ
  rw [hdet]
  refine mul_ne_zero (ne_of_gt hCpos) ?_
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (det_posMatrix_ne_zero (n - k) p)

/-- Invertibility (`IsUnit`) of the coefficient matrix $\boldsymbol{K}$ for arbitrary
$0 \le \kappa \le n$. -/
theorem isUnit_coeffMatrix (n κ p : ℕ) (hκ : κ ≤ n) : IsUnit (coeffMatrix n κ p) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact (det_coeffMatrix_ne_zero n κ p hκ).isUnit

end Papers.arxiv_2208_09753

end
