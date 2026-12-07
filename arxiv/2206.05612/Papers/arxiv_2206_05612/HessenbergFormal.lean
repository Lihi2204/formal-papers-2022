module

/- Source paper attribution (adapted work):
   Adapted from: Héctor Pijeira-Cabrera, Laura Decalo-Salgado, and Ignacio Pérez-Yzquierdo,
   "Hessenberg-Sobolev matrices and Favard type theorems", arXiv:2206.05612 (v1, 2022-06-11),
   https://arxiv.org/abs/2206.05612. Copyright (c) 2022 Héctor Pijeira-Cabrera,
   Laura Decalo-Salgado, and Ignacio Pérez-Yzquierdo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2206_05612.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Hessenberg-Generated Polynomials, Formal Moment Matrices, and Operator Conjugation

Formal orthogonal polynomial theory associated with a non-degenerate lower Hessenberg infinite
matrix $\mathcal{G}$, adapting Section 1 (recurrence, coefficient matrices, and formal moments) and
Section 3 of Pijeira-Cabrera, Decalo-Salgado, and Pérez-Yzquierdo, *Hessenberg-Sobolev matrices and
Favard type theorems* (arXiv:2206.05612v3):
1. **Generated polynomial sequence $\{Q_n\}_{n=0}^\infty$** (`namespace Polynomial`): the lower
   Hessenberg recurrence `hessenbergPoly`, homogeneity in $t_0$, cleared recurrence and
   multiplication-by-$X$ expansion, exact degree $n$, and explicit leading coefficient
   $t_0 (\prod_{k=0}^{n-1} g_{k, k+1})^{-1}$.
2. **Coefficient matrix $\mathcal{T}$, unique inverse $\mathcal{T}^{-1}$, and formal moment matrix
   $\mathcal{M}_{\mathcal{G}}$** (`namespace Matrix`): `hessenbergCoeffMatrix`,
   `hessenbergCoeffInv`, two-sided invertibility and uniqueness of the right-hand inverse,
   monomial basis expansion in $\{Q_k\}$, `formalMomentMatrix`, scaling in $t_0$, and the
   index predicates `IsHessenbergSobolevOfIndex` and
   `IsHessenbergSobolevInfiniteIndex`.
3. **Symmetry and positive-definiteness of $\mathcal{M}_{\mathcal{G}}$** (`namespace Matrix`):
   leading principal factorizations $[\mathcal{M}_{\mathcal{G}}]_n =
   [\mathcal{T}^{-1}]_n [\mathcal{T}^{-1}]_n^{\mathsf{T}}$, positive-definiteness of every finite
   truncation, and `isPosDefInfiniteOrder_formalMomentMatrix`.
4. **Formal Hessenberg inner product and orthonormality** (`namespace Polynomial`):
   `hessenbergInner`, `hessenbergNorm`, bilinearity, Cauchy–Schwarz and
   triangle inequalities, `InnerProductSpace.Core ℝ ℝ[X]` instantiation, moment recovery
   $\langle X^i, X^j \rangle_{\mathcal{G}} = m_{i, j}$, orthonormality of $\{Q_n\}$, and recovery
   of $g_{j, k} = \langle X Q_j, Q_k \rangle_{\mathcal{G}}$.
5. **Monic orthogonal polynomials $q_n = \tau_{n, n} Q_n$** (`namespace Polynomial`): monicity,
   orthogonality, sharp norm formula $\|q_n\|_{\mathcal{G}} = |\tau_{n, n}|$, equality with
   $\tau_{n, n}$ under positive superdiagonal products, and witness for
   $\mathcal{G} = -\mathcal{U}$.
6. **Similarity and $\Psi$–$\Phi$ operator conjugation** (`namespace Matrix`): identities
   $\mathcal{G} = \mathcal{T} \mathcal{U} \mathcal{M}_{\mathcal{G}} \mathcal{T}^{\mathsf{T}} =
   \mathcal{T} \mathcal{U} \mathcal{T}^{-1}$, power identities for $\mathcal{G}^k$ and
   $(\mathcal{G}^k)^{\mathsf{T}}$, congruence identity $\Psi(\mathcal{G}, \eta) =
   (-1)^\eta \mathcal{T} \Phi(\mathcal{M}_{\mathcal{G}}, \eta) \mathcal{T}^{\mathsf{T}}$, and
   vanishing equivalence
   $\Psi(\mathcal{G}, \eta) = 0 \iff \Phi(\mathcal{M}_{\mathcal{G}}, \eta) = 0$.

## Main declarations

* `hessenbergPoly`, `hessenbergPoly_eq_smul_one`,
  `smul_hessenbergPoly_succ`, `X_mul_hessenbergPoly`,
  `natDegree_hessenbergPoly`, `coeff_hessenbergPoly_self`,
  `leadingCoeff_hessenbergPoly`.
* `hessenbergCoeffMatrix`, `hessenbergCoeffInv`,
  `infMul_hessenbergCoeffMatrix_inv`, `infMul_inv_hessenbergCoeffMatrix`,
  `isInfTwoSidedInverse_hessenbergCoeffMatrix`,
  `eq_hessenbergCoeffInv_of_isInfRightInverse`,
  `prefixSubmatrix_hessenbergCoeffInv`, `formalMomentMatrix`,
  `IsHessenbergSobolevOfIndex`, `isHessenbergSobolevOfIndex_iff_one`.
* `isSymm_formalMomentMatrix`, `prefixSubmatrix_formalMomentMatrix`,
  `det_prefixSubmatrix_formalMomentMatrix`,
  `posDef_prefixSubmatrix_formalMomentMatrix`,
  `isPosDefInfiniteOrder_formalMomentMatrix`.
* `hessenbergInner`, `hessenbergNorm`, `hessenbergInnerBilin`,
  `hessenbergInnerCore`, `hessenbergInner_X_pow_X_pow`,
  `hessenbergInner_hessenbergPoly_X_pow`, `hessenbergInner_hessenbergPoly`,
  `hessenbergNorm_hessenbergPoly`, `hessenbergInner_X_mul_hessenbergPoly`.
* `monicHessenbergPoly`, `monic_monicHessenbergPoly`,
  `hessenbergNorm_monicHessenbergPoly`,
  `hessenbergNorm_monicHessenbergPoly_of_prod_pos`,
  `hessenbergNorm_monicHessenbergPoly_neg_upperShift_ne`.
* `eq_coeffMatrix_infMul_upperShift_formalMomentMatrix`,
  `eq_coeffMatrix_infMul_upperShift_inv`,
  `infPow_eq_coeffMatrix_infMul_infPow_upperShift_inv`,
  `transpose_infPow_eq_inv_transpose_infMul_upperShiftNegPow`,
  `psiOp_eq_neg_one_pow_smul_conj_phiOp`, `psiOp_eq_zero_iff_phiOp_eq_zero`.

## Source correspondence

* `main.tex`: `\label{SobolevRR01}`, `\label{InfiniteMatForm02}`,
  `\label{InfiniteMatForm03}`, `\label{GenMomentMatrix}`, `\label{MatInnerProd}`,
  `\label{Sect-Hessenberg}`, `\label{PropoSimDef+}`, `\label{Th-FormalOP}`,
  `\label{RelatHessHank}`, `\label{RelatHessHank-2}`, `\label{RelaOperadores}`.
-/

@[expose] public section

namespace Papers.arxiv_2206_05612

open Papers.arxiv_2206_05612
open Finset Function Polynomial Matrix MeasureTheory
open scoped BigOperators Matrix

/-! ### 1. Auxiliary Infinite-Matrix Finiteness and Sum Lemmas -/


/-- For a non-degenerate Hessenberg matrix `G`, every entry strictly above the `1`-diagonal
(`i + 1 < j`) vanishes. -/
theorem IsNonDegenerateHessenberg.eq_zero_of_lt {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {i j : ℕ} (hij : i + 1 < j) : G i j = 0 :=
  (isNonDegenerateHessenberg_iff.mp hG).1 i j hij

/-- For a non-degenerate Hessenberg matrix `G`, every `1`-diagonal entry `G i (i + 1)` is nonzero.
-/
theorem IsNonDegenerateHessenberg.superdiag_ne_zero {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) (i : ℕ) : G i (i + 1) ≠ 0 :=
  (isNonDegenerateHessenberg_iff.mp hG).2 i

private lemma isColFinite_transpose_of_isRowFinite {A : Matrix ℕ ℕ ℝ} (hA : A.IsRowFinite) :
    Aᵀ.IsColFinite :=
  isRowFinite_transpose_iff_isColFinite.mp (by simpa using hA)

private lemma infMul_sum_of_isRowFinite {ι : Type*} {A : Matrix ℕ ℕ ℝ} (hA : A.IsRowFinite)
    (s : Finset ι) (f : ι → Matrix ℕ ℕ ℝ) :
    infMul A (∑ x ∈ s, f x) = ∑ x ∈ s, infMul A (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has,
      infMul_add (isInfMulDefined_of_isRowFinite hA) (isInfMulDefined_of_isRowFinite hA), ih,
      Finset.sum_insert has]

private lemma sum_infMul_of_isColFinite {ι : Type*} (s : Finset ι) (f : ι → Matrix ℕ ℕ ℝ)
    {C : Matrix ℕ ℕ ℝ} (hC : C.IsColFinite) :
    infMul (∑ x ∈ s, f x) C = ∑ x ∈ s, infMul (f x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has,
      add_infMul (isInfMulDefined_of_isColFinite hC) (isInfMulDefined_of_isColFinite hC), ih,
      Finset.sum_insert has]


/-! ### 2. Polynomial Sequence $\{Q_n\}_{n=0}^\infty$ Generated by a Hessenberg Matrix -/


/-- The sequence of real polynomials `{Q_n}_{n=0}^∞` generated by an infinite matrix `G` with
initial constant `Q_0 = C t₀` and lower Hessenberg recurrence
`Q_{n + 1}(X) = g_{n, n + 1}⁻¹ (X Q_n(X) - ∑_{k=0}^n g_{n, k} Q_k(X))`. -/
noncomputable def hessenbergPoly (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) : ℕ → ℝ[X]
  | 0 => C t₀
  | n + 1 =>
    C (G n (n + 1))⁻¹ *
      (X * hessenbergPoly G t₀ n -
        ∑ k ∈ (Finset.range (n + 1)).attach, C (G n k.1) * hessenbergPoly G t₀ k.1)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_self n
  · exact Finset.mem_range.mp k.2

@[simp, grind =] theorem hessenbergPoly_zero (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) :
    hessenbergPoly G t₀ 0 = C t₀ := by
  rw [hessenbergPoly]

/-- Step recurrence for `hessenbergPoly G t₀ (n + 1)`. -/
theorem hessenbergPoly_succ (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (n : ℕ) :
    hessenbergPoly G t₀ (n + 1) =
      C (G n (n + 1))⁻¹ *
        (X * hessenbergPoly G t₀ n -
          ∑ k ∈ Finset.range (n + 1), C (G n k) * hessenbergPoly G t₀ k) := by
  rw [hessenbergPoly,
    Finset.sum_attach (Finset.range (n + 1)) fun k ↦ C (G n k) * hessenbergPoly G t₀ k]

lemma hessenbergPoly_def (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (n : ℕ) :
    hessenbergPoly G t₀ n =
      match n with
      | 0 => C t₀
      | m + 1 =>
        C (G m (m + 1))⁻¹ *
          (X * hessenbergPoly G t₀ m -
            ∑ k ∈ Finset.range (m + 1), C (G m k) * hessenbergPoly G t₀ k) := by
  cases n
  · exact hessenbergPoly_zero G t₀
  · exact hessenbergPoly_succ G t₀ _

/-- Homogeneity of `hessenbergPoly` in the initial scalar `t₀`: `Q_n(G, t₀) = t₀ • Q_n(G, 1)`. -/
theorem hessenbergPoly_eq_smul_one (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (n : ℕ) :
    hessenbergPoly G t₀ n = t₀ • hessenbergPoly G 1 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp [smul_eq_C_mul]
    · rw [hessenbergPoly_succ, hessenbergPoly_succ, ih n (Nat.lt_succ_self n)]
      have hsum : ∑ k ∈ Finset.range (n + 1), C (G n k) * hessenbergPoly G t₀ k =
          t₀ • ∑ k ∈ Finset.range (n + 1), C (G n k) * hessenbergPoly G 1 k := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), mul_smul_comm]
      rw [hsum, mul_smul_comm, ← smul_sub, mul_smul_comm]

@[simp] theorem hessenbergPoly_zero_t₀ (G : Matrix ℕ ℕ ℝ) (n : ℕ) :
    hessenbergPoly G 0 n = 0 := by
  rw [hessenbergPoly_eq_smul_one, zero_smul]

/-- Cleared Hessenberg recurrence `g_{n, n+1} Q_{n+1}(X) = X Q_n(X) - ∑_{k=0}^n g_{n, k} Q_k(X)`
for a non-degenerate lower Hessenberg infinite matrix `G`. -/
theorem smul_hessenbergPoly_succ {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    (t₀ : ℝ) (n : ℕ) :
    G n (n + 1) • hessenbergPoly G t₀ (n + 1) =
      X * hessenbergPoly G t₀ n -
        ∑ k ∈ Finset.range (n + 1), G n k • hessenbergPoly G t₀ k := by
  rw [hessenbergPoly_succ, smul_eq_C_mul, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ (hG.superdiag_ne_zero n), C_1, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_C_mul]

/-- Multiplication-by-`X` expansion `X Q_n(X) = ∑_{k=0}^{n+1} g_{n, k} Q_k(X)` for a
non-degenerate lower Hessenberg infinite matrix `G`. -/
theorem X_mul_hessenbergPoly {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    (t₀ : ℝ) (n : ℕ) :
    X * hessenbergPoly G t₀ n = ∑ k ∈ Finset.range (n + 2), G n k • hessenbergPoly G t₀ k := by
  rw [Finset.sum_range_succ, smul_hessenbergPoly_succ hG t₀ n, add_sub_cancel]

/-- Every coefficient of `hessenbergPoly G t₀ n` in degree `m > n` vanishes. -/
theorem coeff_hessenbergPoly_eq_zero_of_lt (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) {n m : ℕ}
    (hnm : n < m) : (hessenbergPoly G t₀ n).coeff m = 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    rcases n with _ | n
    · rw [hessenbergPoly_zero, coeff_C_of_ne_zero hnm.ne']
    · rcases m with _ | m
      · omega
      · rw [hessenbergPoly_succ, coeff_C_mul, coeff_sub, mul_comm X, coeff_mul_X,
          ih n (Nat.lt_succ_self n) (by omega), finsetSum_coeff]
        have hsum : ∑ k ∈ Finset.range (n + 1),
            (C (G n k) * hessenbergPoly G t₀ k).coeff (m + 1) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [coeff_C_mul, ih k (Nat.lt_succ_of_le hkn) (by omega), mul_zero]
        rw [hsum, sub_zero, mul_zero]

/-- Upper degree bound `(hessenbergPoly G t₀ n).natDegree ≤ n` for any matrix `G` and `t₀`. -/
theorem natDegree_hessenbergPoly_le (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (n : ℕ) :
    (hessenbergPoly G t₀ n).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hm ↦ coeff_hessenbergPoly_eq_zero_of_lt G t₀ hm

/-- Explicit `n`-th coefficient formula
`(Q_n).coeff n = t₀ * (∏_{k=0}^{n-1} g_{k, k+1})⁻¹` for a non-degenerate Hessenberg matrix `G`. -/
theorem coeff_hessenbergPoly_self {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    (t₀ : ℝ) (n : ℕ) :
    (hessenbergPoly G t₀ n).coeff n = t₀ * (∏ k ∈ Finset.range n, G k (k + 1))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec := congrArg (fun p : ℝ[X] ↦ p.coeff (n + 1)) (smul_hessenbergPoly_succ hG t₀ n)
    simp only [smul_eq_C_mul, coeff_C_mul, coeff_sub, mul_comm X, coeff_mul_X,
      finsetSum_coeff] at hrec
    have hsum : ∑ k ∈ Finset.range (n + 1), G n k * (hessenbergPoly G t₀ k).coeff (n + 1) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [coeff_hessenbergPoly_eq_zero_of_lt G t₀ (Finset.mem_range.mp hk), mul_zero]
    rw [hsum, sub_zero, ih] at hrec
    rw [Finset.prod_range_succ, mul_inv]
    refine mul_left_cancel₀ (hG.superdiag_ne_zero n) ?_
    rw [hrec]
    calc t₀ * (∏ k ∈ Finset.range n, G k (k + 1))⁻¹
        = t₀ * (∏ k ∈ Finset.range n, G k (k + 1))⁻¹ * (G n (n + 1) * (G n (n + 1))⁻¹) := by
            rw [mul_inv_cancel₀ (hG.superdiag_ne_zero n), mul_one]
      _ = G n (n + 1) * (t₀ * ((∏ k ∈ Finset.range n, G k (k + 1))⁻¹ * (G n (n + 1))⁻¹)) := by
            ring

/-- For a non-degenerate Hessenberg matrix `G` and `t₀ ≠ 0`, every generated polynomial
`hessenbergPoly G t₀ n` is nonzero. -/
theorem hessenbergPoly_ne_zero {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (n : ℕ) : hessenbergPoly G t₀ n ≠ 0 := fun h0 ↦ by
  have hc := coeff_hessenbergPoly_self hG t₀ n
  rw [h0, coeff_zero] at hc
  exact mul_ne_zero ht₀
    (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hG.superdiag_ne_zero k)) hc.symm

/-- Exact degree `(hessenbergPoly G t₀ n).natDegree = n` for a non-degenerate Hessenberg matrix `G`
and `t₀ ≠ 0`. -/
theorem natDegree_hessenbergPoly {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (n : ℕ) : (hessenbergPoly G t₀ n).natDegree = n := by
  refine le_antisymm (natDegree_hessenbergPoly_le G t₀ n) (le_natDegree_of_ne_zero ?_)
  rw [coeff_hessenbergPoly_self hG t₀ n]
  exact mul_ne_zero ht₀ (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hG.superdiag_ne_zero k))

/-- Explicit leading coefficient formula
`leadingCoeff (Q_n) = t₀ * (∏_{k=0}^{n-1} g_{k, k+1})⁻¹` for a non-degenerate Hessenberg matrix `G`
and `t₀ ≠ 0`. -/
theorem leadingCoeff_hessenbergPoly {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (n : ℕ) :
    (hessenbergPoly G t₀ n).leadingCoeff = t₀ * (∏ k ∈ Finset.range n, G k (k + 1))⁻¹ := by
  rw [leadingCoeff, natDegree_hessenbergPoly hG ht₀ n, coeff_hessenbergPoly_self hG t₀ n]

/-- The upper shift matrix `U` with `t₀ = 1` generates the monomial basis `Q_n(X) = X^n`. -/
@[simp] theorem hessenbergPoly_upperShift_one (n : ℕ) :
    hessenbergPoly upperShift 1 n = X ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp
    · rw [hessenbergPoly_succ, ih n (Nat.lt_succ_self n)]
      have hsum : ∑ k ∈ Finset.range (n + 1),
          C (upperShift n k) * hessenbergPoly upperShift 1 k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hnk : n + 1 ≠ k := by have := Finset.mem_range.mp hk; omega
          simp [hnk]
      rw [hsum, sub_zero, upperShift_apply, ite_eq_left rfl, inv_one, C_1, one_mul,
        pow_succ']


/-! ### 3. Coefficient Matrix $\mathcal{T}$, Inverse $\mathcal{T}^{-1}$, and Formal Moments -/


/-- The lower-triangular infinite coefficient matrix `T` whose `(n, j)`-entry is the coefficient of
`X^j` in `hessenbergPoly G t₀ n`. -/
noncomputable def hessenbergCoeffMatrix (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun n j ↦ (hessenbergPoly G t₀ n).coeff j

lemma hessenbergCoeffMatrix_def (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) :
    hessenbergCoeffMatrix G t₀ =
      Matrix.of fun n j ↦ (hessenbergPoly G t₀ n).coeff j := rfl

@[simp, grind =] theorem hessenbergCoeffMatrix_apply (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (n j : ℕ) :
    hessenbergCoeffMatrix G t₀ n j = (hessenbergPoly G t₀ n).coeff j := rfl

/-- The polynomial coefficient matrix `hessenbergCoeffMatrix G t₀` is lower triangular. -/
theorem isLowerTriangular_hessenbergCoeffMatrix (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) :
    (hessenbergCoeffMatrix G t₀).IsLowerTriangular :=
  fun _ _ hij ↦ coeff_hessenbergPoly_eq_zero_of_lt G t₀ hij

/-- The polynomial coefficient matrix `hessenbergCoeffMatrix G t₀` is row-finite. -/
theorem isRowFinite_hessenbergCoeffMatrix (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) :
    (hessenbergCoeffMatrix G t₀).IsRowFinite :=
  isRowFinite_of_isLowerTriangular (isLowerTriangular_hessenbergCoeffMatrix G t₀)

/-- Scaling law `T(G, t₀) = t₀ • T(G, 1)` for `hessenbergCoeffMatrix`. -/
theorem hessenbergCoeffMatrix_eq_smul_one (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) :
    hessenbergCoeffMatrix G t₀ = t₀ • hessenbergCoeffMatrix G 1 := by
  ext n j
  rw [hessenbergCoeffMatrix_apply, hessenbergPoly_eq_smul_one, smul_eq_C_mul, coeff_C_mul,
    Matrix.smul_apply, hessenbergCoeffMatrix_apply, smul_eq_mul]

/-- Diagonal formula `t_{i, i} = t₀ * (∏_{k=0}^{i-1} g_{k, k+1})⁻¹` for `hessenbergCoeffMatrix`
when `G` is non-degenerate Hessenberg. -/
theorem hessenbergCoeffMatrix_diag {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    (t₀ : ℝ) (i : ℕ) :
    hessenbergCoeffMatrix G t₀ i i = t₀ * (∏ k ∈ Finset.range i, G k (k + 1))⁻¹ :=
  coeff_hessenbergPoly_self hG t₀ i

/-- Every main-diagonal entry of `hessenbergCoeffMatrix G t₀` is nonzero when `G` is
non-degenerate Hessenberg and `t₀ ≠ 0`. -/
theorem hessenbergCoeffMatrix_diag_ne_zero {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (i : ℕ) : hessenbergCoeffMatrix G t₀ i i ≠ 0 := by
  rw [hessenbergCoeffMatrix_diag hG t₀ i]
  exact mul_ne_zero ht₀ (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hG.superdiag_ne_zero k))

/-- Determinant of the `n × n` leading principal truncation of `hessenbergCoeffMatrix G t₀` as the
product of its main-diagonal entries. -/
theorem det_prefixSubmatrix_hessenbergCoeffMatrix_eq_prod_diag (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ)
    (n : ℕ) :
    ((prefixSubmatrix (hessenbergCoeffMatrix G t₀)) n).det =
      ∏ i : Fin n, hessenbergCoeffMatrix G t₀ i i := by
  rw [det_of_isLowerTriangular _
    (isLowerTriangular_prefixSubmatrix (isLowerTriangular_hessenbergCoeffMatrix G t₀) n)]
  rfl

/-- Explicit determinant formula for `[T]_n` when `G` is non-degenerate Hessenberg. -/
theorem det_prefixSubmatrix_hessenbergCoeffMatrix {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) (t₀ : ℝ) (n : ℕ) :
    ((prefixSubmatrix (hessenbergCoeffMatrix G t₀)) n).det =
      ∏ i : Fin n, (t₀ * (∏ k ∈ Finset.range (i : ℕ), G k (k + 1))⁻¹) := by
  rw [det_prefixSubmatrix_hessenbergCoeffMatrix_eq_prod_diag]
  exact Finset.prod_congr rfl fun i _ ↦ hessenbergCoeffMatrix_diag hG t₀ i

/-- Every leading principal truncation `[T]_n` of `hessenbergCoeffMatrix G t₀` is invertible when
`G` is non-degenerate Hessenberg and `t₀ ≠ 0`. -/
theorem isUnit_prefixSubmatrix_hessenbergCoeffMatrix {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (n : ℕ) :
    IsUnit ((prefixSubmatrix (hessenbergCoeffMatrix G t₀)) n) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_prefixSubmatrix_hessenbergCoeffMatrix_eq_prod_diag]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hessenbergCoeffMatrix_diag_ne_zero hG ht₀ i



/-- Monomial expansion `Q_n(X) = ∑_{j=0}^n t_{n, j} • X^j` of the generated polynomials in terms of
`hessenbergCoeffMatrix`. -/
theorem hessenbergPoly_eq_sum_coeffMatrix (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (n : ℕ) :
    hessenbergPoly G t₀ n =
      ∑ j ∈ Finset.range (n + 1), hessenbergCoeffMatrix G t₀ n j • X ^ j := by
  conv_lhs =>
    rw [(hessenbergPoly G t₀ n).as_sum_range_C_mul_X_pow'
      (Nat.lt_succ_of_le (natDegree_hessenbergPoly_le G t₀ n))]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hessenbergCoeffMatrix_apply, smul_eq_C_mul]



/-- The lower-triangular infinite inverse matrix `T⁻¹` associated with `hessenbergCoeffMatrix G t₀`,
defined on `j ≤ i` by the `(i, j)`-entry of `([T]_{i+1})⁻¹` and `0` above the main diagonal. -/
noncomputable def hessenbergCoeffInv (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦
    if hj : j ≤ i then
      (((prefixSubmatrix (hessenbergCoeffMatrix G t₀)) (i + 1))⁻¹)
        ⟨i, Nat.lt_succ_self i⟩ ⟨j, Nat.lt_succ_of_le hj⟩
    else 0

lemma hessenbergCoeffInv_def (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) :
    hessenbergCoeffInv G t₀ =
      Matrix.of fun i j ↦
        if hj : j ≤ i then
          (((prefixSubmatrix (hessenbergCoeffMatrix G t₀)) (i + 1))⁻¹)
            ⟨i, Nat.lt_succ_self i⟩ ⟨j, Nat.lt_succ_of_le hj⟩
        else 0 := rfl

/-- `hessenbergCoeffInv G t₀` is lower triangular for all `G` and `t₀`. -/
theorem isLowerTriangular_hessenbergCoeffInv (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) :
    (hessenbergCoeffInv G t₀).IsLowerTriangular := fun i j (hij : i < j) ↦ by
  rw [hessenbergCoeffInv_def, Matrix.of_apply, dite_eq_right (Nat.not_le.mpr hij)]

/-- `hessenbergCoeffInv G t₀` is row-finite for all `G` and `t₀`. -/
theorem isRowFinite_hessenbergCoeffInv (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) :
    (hessenbergCoeffInv G t₀).IsRowFinite :=
  isRowFinite_of_isLowerTriangular (isLowerTriangular_hessenbergCoeffInv G t₀)

private noncomputable def lowerTriInvCol (T : Matrix ℕ ℕ ℝ) (j : ℕ) : ℕ → ℝ
  | i =>
    if i < j then 0
    else if i = j then (T i i)⁻¹
    else -(T i i)⁻¹ * ∑ k ∈ (Finset.range i).attach, T i k.1 * lowerTriInvCol T j k.1
termination_by i => i
decreasing_by exact Finset.mem_range.mp k.2

private lemma lowerTriInvCol_of_lt (T : Matrix ℕ ℕ ℝ) {j i : ℕ} (hij : i < j) :
    lowerTriInvCol T j i = 0 := by rw [lowerTriInvCol, ite_eq_left hij]

private lemma lowerTriInvCol_self (T : Matrix ℕ ℕ ℝ) (i : ℕ) :
    lowerTriInvCol T i i = (T i i)⁻¹ := by
  rw [lowerTriInvCol, ite_eq_right (lt_irrefl i), ite_eq_left rfl]

private lemma lowerTriInvCol_of_gt (T : Matrix ℕ ℕ ℝ) {j i : ℕ} (hji : j < i) :
    lowerTriInvCol T j i = -(T i i)⁻¹ * ∑ k ∈ Finset.range i, T i k * lowerTriInvCol T j k := by
  rw [lowerTriInvCol, ite_eq_right (Nat.not_lt.mpr hji.le), ite_eq_right hji.ne',
    Finset.sum_attach (Finset.range i) fun k ↦ T i k * lowerTriInvCol T j k]

private lemma infMul_lowerTriInvCol_eq_one {T : Matrix ℕ ℕ ℝ} (hL : T.IsLowerTriangular)
    (hd : ∀ i : ℕ, T i i ≠ 0) :
    infMul T (Matrix.of fun i j ↦ lowerTriInvCol T j i) = 1 := by
  ext i j
  rw [infMul_eq_sum_range_of_left_zero (N := i) (fun k hk ↦ hL hk), Finset.sum_range_succ,
    Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [Matrix.one_apply_ne hij.ne, lowerTriInvCol_of_lt T hij, mul_zero, add_zero]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [Matrix.of_apply, lowerTriInvCol_of_lt T (lt_trans (Finset.mem_range.mp hk) hij), mul_zero]
  · rw [Matrix.one_apply_eq, lowerTriInvCol_self, mul_inv_cancel₀ (hd i)]
    have hsum : ∑ k ∈ Finset.range i,
        T i k * (Matrix.of fun r c ↦ lowerTriInvCol T c r) k i = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Matrix.of_apply, lowerTriInvCol_of_lt T (Finset.mem_range.mp hk), mul_zero]
    rw [hsum, zero_add]
  · rw [Matrix.one_apply_ne hji.ne', lowerTriInvCol_of_gt T hji]
    have hsum_eq : ∑ k ∈ Finset.range i,
        T i k * (Matrix.of fun r c ↦ lowerTriInvCol T c r) k j =
          ∑ k ∈ Finset.range i, T i k * lowerTriInvCol T j k :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum_eq, ← mul_assoc, mul_neg, mul_inv_cancel₀ (hd i), neg_one_mul, add_neg_cancel]

private lemma hessenbergCoeffInv_eq_lowerTriInvCol {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    hessenbergCoeffInv G t₀ =
      Matrix.of fun i j ↦ lowerTriInvCol (hessenbergCoeffMatrix G t₀) j i := by
  let T := hessenbergCoeffMatrix G t₀
  let B : Matrix ℕ ℕ ℝ := Matrix.of fun i j ↦ lowerTriInvCol T j i
  have hTB : infMul T B = 1 :=
    infMul_lowerTriInvCol_eq_one (isLowerTriangular_hessenbergCoeffMatrix G t₀)
      (hessenbergCoeffMatrix_diag_ne_zero hG ht₀)
  have hpref : ∀ n : ℕ, ((prefixSubmatrix T) n)⁻¹ = (prefixSubmatrix B) n := fun n ↦
    Matrix.inv_eq_right_inv <| by
      rw [← prefixSubmatrix_infMul_of_isLowerTriangular_left
        (isLowerTriangular_hessenbergCoeffMatrix G t₀) n, hTB, prefixSubmatrix_one_matrix]
  ext i j
  rw [hessenbergCoeffInv_def, Matrix.of_apply]
  by_cases hj : j ≤ i
  · rw [dite_eq_left hj, hpref (i + 1), prefixSubmatrix_apply]
  · rw [dite_eq_right hj, Matrix.of_apply, lowerTriInvCol_of_lt T (Nat.lt_of_not_ge hj)]

/-- Right-inverse identity `T · T⁻¹ = I` in the space of infinite real matrices when `G` is
non-degenerate Hessenberg and `t₀ ≠ 0`. -/
theorem infMul_hessenbergCoeffMatrix_inv {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    infMul (hessenbergCoeffMatrix G t₀) (hessenbergCoeffInv G t₀) = 1 := by
  rw [hessenbergCoeffInv_eq_lowerTriInvCol hG ht₀]
  exact infMul_lowerTriInvCol_eq_one (isLowerTriangular_hessenbergCoeffMatrix G t₀)
    (hessenbergCoeffMatrix_diag_ne_zero hG ht₀)

/-- Leading principal truncation compatibility `[T⁻¹]_n = ([T]_n)⁻¹` for every `n : ℕ` when `G`
is non-degenerate Hessenberg and `t₀ ≠ 0`. -/
theorem prefixSubmatrix_hessenbergCoeffInv {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (n : ℕ) :
    (prefixSubmatrix (hessenbergCoeffInv G t₀)) n =
      ((prefixSubmatrix (hessenbergCoeffMatrix G t₀)) n)⁻¹ := by
  symm
  refine Matrix.inv_eq_right_inv ?_
  rw [← prefixSubmatrix_infMul_of_isLowerTriangular_left
    (isLowerTriangular_hessenbergCoeffMatrix G t₀) n, infMul_hessenbergCoeffMatrix_inv hG ht₀,
    prefixSubmatrix_one_matrix]

/-- Left-inverse identity `T⁻¹ · T = I` in the space of infinite real matrices when `G` is
non-degenerate Hessenberg and `t₀ ≠ 0`. -/
theorem infMul_inv_hessenbergCoeffMatrix {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    infMul (hessenbergCoeffInv G t₀) (hessenbergCoeffMatrix G t₀) = 1 := by
  ext i j
  let n : ℕ := max i j + 1
  have hi : i < n := by omega
  have hj : j < n := by omega
  have hleft : (prefixSubmatrix (hessenbergCoeffInv G t₀)) n *
      (prefixSubmatrix (hessenbergCoeffMatrix G t₀)) n = 1 :=
    mul_eq_one_comm.mp <| by
      rw [← prefixSubmatrix_infMul_of_isLowerTriangular_left
        (isLowerTriangular_hessenbergCoeffMatrix G t₀) n,
        infMul_hessenbergCoeffMatrix_inv hG ht₀, prefixSubmatrix_one_matrix]
  have hentry := congrFun (congrFun hleft ⟨i, hi⟩) ⟨j, hj⟩
  rwa [← prefixSubmatrix_infMul_of_isLowerTriangular_left
    (isLowerTriangular_hessenbergCoeffInv G t₀) n, prefixSubmatrix_apply,
    ← prefixSubmatrix_one_matrix n, prefixSubmatrix_apply] at hentry

/-- `hessenbergCoeffInv G t₀` is a two-sided infinite matrix inverse of
`hessenbergCoeffMatrix G t₀` when `G` is non-degenerate Hessenberg and `t₀ ≠ 0`. -/
theorem isInfTwoSidedInverse_hessenbergCoeffMatrix {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    IsInfTwoSidedInverse (hessenbergCoeffMatrix G t₀) (hessenbergCoeffInv G t₀) :=
  isInfTwoSidedInverse_iff.mpr
    ⟨infMul_hessenbergCoeffMatrix_inv hG ht₀, infMul_inv_hessenbergCoeffMatrix hG ht₀⟩

/-- Uniqueness of the right-hand inverse: every infinite real matrix `B` satisfying `T · B = I`
equals `hessenbergCoeffInv G t₀` when `G` is non-degenerate Hessenberg and `t₀ ≠ 0`. -/
theorem eq_hessenbergCoeffInv_of_isInfRightInverse {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) {B : Matrix ℕ ℕ ℝ}
    (hB : IsInfRightInverse (hessenbergCoeffMatrix G t₀) B) :
    B = hessenbergCoeffInv G t₀ := by
  calc B = infMul 1 B := (one_infMul B).symm
    _ = infMul (infMul (hessenbergCoeffInv G t₀) (hessenbergCoeffMatrix G t₀)) B := by
        rw [infMul_inv_hessenbergCoeffMatrix hG ht₀]
    _ = infMul (hessenbergCoeffInv G t₀) (infMul (hessenbergCoeffMatrix G t₀) B) :=
        infMul_assoc_of_isRowFinite (isRowFinite_hessenbergCoeffInv G t₀)
          (isRowFinite_hessenbergCoeffMatrix G t₀) B
    _ = hessenbergCoeffInv G t₀ := by rw [isInfRightInverse_iff.mp hB, infMul_one]

/-- Uniqueness of the two-sided inverse of `hessenbergCoeffMatrix G t₀` when `G` is non-degenerate
Hessenberg and `t₀ ≠ 0`. -/
theorem eq_hessenbergCoeffInv_of_isInfTwoSidedInverse {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) {B : Matrix ℕ ℕ ℝ}
    (hB : IsInfTwoSidedInverse (hessenbergCoeffMatrix G t₀) B) :
    B = hessenbergCoeffInv G t₀ :=
  eq_hessenbergCoeffInv_of_isInfRightInverse hG ht₀ hB.isInfRightInverse

/-- Diagonal formula `τ_{i, i} = (t_{i, i})⁻¹ = t₀⁻¹ * ∏_{k=0}^{i-1} g_{k, k+1}` for
`hessenbergCoeffInv G t₀` when `G` is non-degenerate Hessenberg and `t₀ ≠ 0`. -/
theorem hessenbergCoeffInv_diag {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (i : ℕ) :
    hessenbergCoeffInv G t₀ i i = t₀⁻¹ * ∏ k ∈ Finset.range i, G k (k + 1) := by
  rw [hessenbergCoeffInv_eq_lowerTriInvCol hG ht₀, Matrix.of_apply, lowerTriInvCol_self,
    hessenbergCoeffMatrix_diag hG t₀ i, mul_inv, inv_inv]

/-- Reciprocal relation `τ_{i, i} = (t_{i, i})⁻¹` between the main diagonals of `T⁻¹` and `T` when
`G` is non-degenerate Hessenberg and `t₀ ≠ 0`. -/
theorem hessenbergCoeffInv_diag_eq_inv_diag {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (i : ℕ) :
    hessenbergCoeffInv G t₀ i i = (hessenbergCoeffMatrix G t₀ i i)⁻¹ := by
  rw [hessenbergCoeffInv_eq_lowerTriInvCol hG ht₀, Matrix.of_apply, lowerTriInvCol_self]

/-- Every main-diagonal entry `τ_{i, i}` of `hessenbergCoeffInv G t₀` is nonzero when `G` is
non-degenerate Hessenberg and `t₀ ≠ 0`. -/
theorem hessenbergCoeffInv_diag_ne_zero {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (i : ℕ) : hessenbergCoeffInv G t₀ i i ≠ 0 := by
  rw [hessenbergCoeffInv_diag_eq_inv_diag hG ht₀ i]
  exact inv_ne_zero (hessenbergCoeffMatrix_diag_ne_zero hG ht₀ i)

private lemma matrix_inv_smul_real {n : ℕ} {c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin n) (Fin n) ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.mul_nonsing_inv M hM]
  · have hcM : ¬ IsUnit (c • M).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero] at *; push Not at hM; simp [hM]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcM, Matrix.nonsing_inv_apply_not_isUnit _ hM,
      smul_zero]

/-- Scaling law `T⁻¹(G, t₀) = t₀⁻¹ • T⁻¹(G, 1)` for `t₀ ≠ 0`. -/
theorem hessenbergCoeffInv_eq_smul_one (G : Matrix ℕ ℕ ℝ) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    hessenbergCoeffInv G t₀ = t₀⁻¹ • hessenbergCoeffInv G 1 := by
  ext i j
  rw [hessenbergCoeffInv_def, hessenbergCoeffInv_def, Matrix.smul_apply, Matrix.of_apply,
    Matrix.of_apply, smul_eq_mul]
  by_cases hj : j ≤ i
  · rw [dite_eq_left hj, dite_eq_left hj, hessenbergCoeffMatrix_eq_smul_one G t₀,
      prefixSubmatrix_smul, matrix_inv_smul_real ht₀, Matrix.smul_apply, smul_eq_mul]
  · rw [dite_eq_right hj, dite_eq_right hj, mul_zero]

/-- The infinite matrix of formal moments `M_G = T⁻¹ · (T⁻¹)ᵀ` associated with `G` and `t₀`. -/
noncomputable def formalMomentMatrix (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) : Matrix ℕ ℕ ℝ :=
  infMul (hessenbergCoeffInv G t₀) (hessenbergCoeffInv G t₀)ᵀ

lemma formalMomentMatrix_def (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) :
    formalMomentMatrix G t₀ = infMul (hessenbergCoeffInv G t₀) (hessenbergCoeffInv G t₀)ᵀ := rfl

/-- Finite-sum entry formula `m_{i, j} = ∑_{k=0}^{min(i, j)} τ_{i, k} τ_{j, k}` for the formal
moment matrix `formalMomentMatrix G t₀`. -/
theorem formalMomentMatrix_apply_eq_sum_range (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (i j : ℕ) :
    formalMomentMatrix G t₀ i j =
      ∑ k ∈ Finset.range (min i j + 1),
        hessenbergCoeffInv G t₀ i k * hessenbergCoeffInv G t₀ j k := by
  rw [formalMomentMatrix_def, infMul_apply]
  have hsub : Function.support
      (fun k : ℕ ↦ hessenbergCoeffInv G t₀ i k * (hessenbergCoeffInv G t₀)ᵀ k j) ⊆
      (Finset.range (min i j + 1) : Set ℕ) := fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hgt
    rcases (show i < k ∨ j < k by omega) with hik | hjk
    · exact hk (by simp [isLowerTriangular_hessenbergCoeffInv G t₀ hik])
    · exact hk (by simp [transpose_apply, isLowerTriangular_hessenbergCoeffInv G t₀ hjk])
  rw [finsum_eq_sum_of_support_subset _ hsub]; rfl

/-- Scaling law `M_G(t₀) = (t₀⁻¹ ^ 2) • M_G(1)` for `formalMomentMatrix` when `t₀ ≠ 0`. -/
theorem formalMomentMatrix_eq_smul_one (G : Matrix ℕ ℕ ℝ) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    formalMomentMatrix G t₀ = (t₀⁻¹ ^ 2) • formalMomentMatrix G 1 := by
  rw [formalMomentMatrix_def, hessenbergCoeffInv_eq_smul_one G ht₀, transpose_smul, smul_infMul,
    infMul_smul, smul_smul, ← sq, ← formalMomentMatrix_def]

/-- A non-degenerate Hessenberg matrix `G` is a *Hessenberg-Sobolev matrix of finite index `d`*
(for initial normalization `t₀`) if its formal moment matrix `formalMomentMatrix G t₀` is a
Hankel-Sobolev matrix of index `d`. -/
def IsHessenbergSobolevOfIndex (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (d : ℕ) : Prop :=
  (IsNonDegenerateHessenberg G) ∧ (IsHankelSobolevOfIndex (formalMomentMatrix G t₀)) d

lemma isHessenbergSobolevOfIndex_def (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (d : ℕ) :
    (IsHessenbergSobolevOfIndex G) t₀ d =
      ((IsNonDegenerateHessenberg G) ∧ (IsHankelSobolevOfIndex (formalMomentMatrix G t₀)) d) := rfl

@[simp, grind =] theorem isHessenbergSobolevOfIndex_iff {G : Matrix ℕ ℕ ℝ} {t₀ : ℝ} {d : ℕ} :
    IsHessenbergSobolevOfIndex G t₀ d ↔
      IsNonDegenerateHessenberg G ∧ IsHankelSobolevOfIndex (formalMomentMatrix G t₀) d := Iff.rfl

/-- A non-degenerate Hessenberg matrix `G` is a *Hessenberg-Sobolev matrix of infinite index* (for
initial normalization `t₀`) if its formal moment matrix `formalMomentMatrix G t₀` is a
Hankel-Sobolev matrix of infinite index. -/
def IsHessenbergSobolevInfiniteIndex (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) : Prop :=
  (IsNonDegenerateHessenberg G) ∧ (IsHankelSobolevInfiniteIndex (formalMomentMatrix G t₀))

lemma isHessenbergSobolevInfiniteIndex_def (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) :
    (IsHessenbergSobolevInfiniteIndex G) t₀ =
      ((IsNonDegenerateHessenberg G) ∧ (IsHankelSobolevInfiniteIndex (formalMomentMatrix G t₀))) :=
  rfl

@[simp, grind =] theorem isHessenbergSobolevInfiniteIndex_iff {G : Matrix ℕ ℕ ℝ} {t₀ : ℝ} :
    (IsHessenbergSobolevInfiniteIndex G) t₀ ↔
      (IsNonDegenerateHessenberg G) ∧ (IsHankelSobolevInfiniteIndex (formalMomentMatrix G t₀)) :=
  Iff.rfl

private lemma hankelSobolevSum_smul (c : ℝ) (H : ℕ → Matrix ℕ ℕ ℝ) :
    hankelSobolevSum (fun k ↦ c • H k) = c • hankelSobolevSum H := by
  ext i j
  rw [hankelSobolevSum_apply_eq_sum_range, Matrix.smul_apply, hankelSobolevSum_apply_eq_sum_range,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [hankelSobolevTerm_smul, Matrix.smul_apply, smul_eq_mul]

private lemma isHankelSobolevOfIndex_smul {M : Matrix ℕ ℕ ℝ} {c : ℝ} (hc : c ≠ 0) {d : ℕ}
    (h : (IsHankelSobolevOfIndex M) d) : (IsHankelSobolevOfIndex (c • M)) d := by
  rcases isHankelSobolevOfIndex_iff.mp h with ⟨H, hH, rfl, hd, hgt⟩
  exact isHankelSobolevOfIndex_iff.mpr ⟨fun k ↦ c • H k, fun k ↦ (hH k).smul c,
    (hankelSobolevSum_smul c H).symm, fun h0 ↦ hd ((smul_eq_zero.mp h0).resolve_left hc),
    fun k hk ↦ by simp [hgt k hk]⟩

private lemma isHankelSobolevInfiniteIndex_smul {M : Matrix ℕ ℕ ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : (IsHankelSobolevInfiniteIndex M)) : (IsHankelSobolevInfiniteIndex (c • M)) := by
  rcases isHankelSobolevInfiniteIndex_iff.mp h with ⟨H, hH, rfl, hinf⟩
  refine isHankelSobolevInfiniteIndex_iff.mpr
    ⟨fun k ↦ c • H k, fun k ↦ (hH k).smul c, (hankelSobolevSum_smul c H).symm, fun d ↦ ?_⟩
  obtain ⟨k, hdk, hk⟩ := hinf d
  exact ⟨k, hdk, fun h0 ↦ hk ((smul_eq_zero.mp h0).resolve_left hc)⟩

/-- Invariance of `IsHessenbergSobolevOfIndex` under any nonzero initial normalization `t₀ ≠ 0`. -/
theorem isHessenbergSobolevOfIndex_iff_one {G : Matrix ℕ ℕ ℝ} {t₀ : ℝ} (ht₀ : t₀ ≠ 0) {d : ℕ} :
    (IsHessenbergSobolevOfIndex G) t₀ d ↔ (IsHessenbergSobolevOfIndex G) 1 d := by
  let c : ℝ := t₀⁻¹ ^ 2
  have hc : c ≠ 0 := pow_ne_zero 2 (inv_ne_zero ht₀)
  rw [isHessenbergSobolevOfIndex_iff, isHessenbergSobolevOfIndex_iff,
    formalMomentMatrix_eq_smul_one G ht₀]
  exact ⟨fun ⟨hG, hM⟩ ↦ ⟨hG, inv_smul_smul₀ hc (formalMomentMatrix G 1) ▸
      isHankelSobolevOfIndex_smul (inv_ne_zero hc) hM⟩,
    fun ⟨hG, hM⟩ ↦ ⟨hG, isHankelSobolevOfIndex_smul hc hM⟩⟩

/-- Invariance of `IsHessenbergSobolevInfiniteIndex` under any nonzero initial normalization
`t₀ ≠ 0`. -/
theorem isHessenbergSobolevInfiniteIndex_iff_one {G : Matrix ℕ ℕ ℝ} {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    (IsHessenbergSobolevInfiniteIndex G) t₀ ↔ (IsHessenbergSobolevInfiniteIndex G) 1 := by
  let c : ℝ := t₀⁻¹ ^ 2
  have hc : c ≠ 0 := pow_ne_zero 2 (inv_ne_zero ht₀)
  rw [isHessenbergSobolevInfiniteIndex_iff, isHessenbergSobolevInfiniteIndex_iff,
    formalMomentMatrix_eq_smul_one G ht₀]
  exact ⟨fun ⟨hG, hM⟩ ↦ ⟨hG, inv_smul_smul₀ hc (formalMomentMatrix G 1) ▸
      isHankelSobolevInfiniteIndex_smul (inv_ne_zero hc) hM⟩,
    fun ⟨hG, hM⟩ ↦ ⟨hG, isHankelSobolevInfiniteIndex_smul hc hM⟩⟩



/-- Monomial inverse expansion `X^i = ∑_{k=0}^i τ_{i, k} • Q_k(X)` in terms of the generated
polynomial sequence `{Q_k}` when `G` is non-degenerate Hessenberg and `t₀ ≠ 0`. -/
theorem X_pow_eq_sum_hessenbergCoeffInv {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (i : ℕ) :
    (X ^ i : ℝ[X]) =
      ∑ k ∈ Finset.range (i + 1),
        hessenbergCoeffInv G t₀ i k • hessenbergPoly G t₀ k := by
  ext j
  rw [coeff_X_pow, finsetSum_coeff]
  simp only [smul_eq_C_mul, coeff_C_mul, ← hessenbergCoeffMatrix_apply]
  have hsum := congrFun (congrFun (infMul_inv_hessenbergCoeffMatrix hG ht₀) i) j
  rw [infMul_eq_sum_range_of_left_zero (N := i)
    (fun k hk ↦ isLowerTriangular_hessenbergCoeffInv G t₀ hk), Matrix.one_apply] at hsum
  rw [hsum]
  by_cases hij : i = j <;> simp [hij, eq_comm]


/-! ### 4. Symmetry and Positive-Definiteness of the Formal Moment Matrix -/


/-- The formal moment matrix `M_G = T⁻¹ · (T⁻¹)ᵀ` is symmetric. -/
theorem isSymm_formalMomentMatrix (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) :
    (formalMomentMatrix G t₀).IsSymm := by
  rw [Matrix.IsSymm, formalMomentMatrix_def, transpose_infMul, transpose_transpose]

/-- Leading principal Cholesky factorization `[M_G]_n = [T⁻¹]_n * ([T⁻¹]_n)ᵀ` for every `n : ℕ`. -/
theorem prefixSubmatrix_formalMomentMatrix (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (n : ℕ) :
    (prefixSubmatrix (formalMomentMatrix G t₀)) n =
      (prefixSubmatrix (hessenbergCoeffInv G t₀)) n *
        ((prefixSubmatrix (hessenbergCoeffInv G t₀)) n)ᵀ := by
  rw [formalMomentMatrix_def,
    prefixSubmatrix_infMul_of_isLowerTriangular_left (isLowerTriangular_hessenbergCoeffInv G t₀),
    prefixSubmatrix_transpose]

/-- Determinant formula `det([M_G]_n) = ∏_{i=0}^{n-1} τ_{i, i}^2` for every leading principal
truncation of `formalMomentMatrix G t₀`. -/
theorem det_prefixSubmatrix_formalMomentMatrix (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (n : ℕ) :
    ((prefixSubmatrix (formalMomentMatrix G t₀)) n).det =
      ∏ i : Fin n, (hessenbergCoeffInv G t₀ i i) ^ 2 := by
  rw [prefixSubmatrix_formalMomentMatrix, Matrix.det_mul, Matrix.det_transpose,
    det_of_isLowerTriangular _
      (isLowerTriangular_prefixSubmatrix (isLowerTriangular_hessenbergCoeffInv G t₀) n),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (sq _).symm

/-- Every leading principal truncation `[M_G]_n` of `formalMomentMatrix G t₀` is positive
semidefinite. -/
theorem posSemidef_prefixSubmatrix_formalMomentMatrix (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (n : ℕ) :
    ((prefixSubmatrix (formalMomentMatrix G t₀)) n).PosSemidef := by
  rw [prefixSubmatrix_formalMomentMatrix, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose _

/-- Every leading principal truncation `[M_G]_n` of `formalMomentMatrix G t₀` is positive definite
(`Matrix.PosDef`) when `G` is non-degenerate Hessenberg and `t₀ ≠ 0`. -/
theorem posDef_prefixSubmatrix_formalMomentMatrix {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (n : ℕ) :
    ((prefixSubmatrix (formalMomentMatrix G t₀)) n).PosDef := by
  rw [(posSemidef_prefixSubmatrix_formalMomentMatrix G t₀ n).posDef_iff_det_ne_zero,
    det_prefixSubmatrix_formalMomentMatrix]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    pow_ne_zero 2 (hessenbergCoeffInv_diag_ne_zero hG ht₀ i)

/-- The formal moment matrix `formalMomentMatrix G t₀` of a non-degenerate Hessenberg matrix `G`
with `t₀ > 0` is positive definite of infinite order (`det([M_G]_n) > 0` for all `n ≥ 1`). -/
theorem isPosDefInfiniteOrder_formalMomentMatrix {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (IsPosDefInfiniteOrder (formalMomentMatrix G t₀)) :=
  isPosDefInfiniteOrder_iff.mpr fun n _ ↦
    (posDef_prefixSubmatrix_formalMomentMatrix hG ht₀.ne' n).det_pos

/-- Product identity `T · M_G = (T⁻¹)ᵀ` when `G` is non-degenerate Hessenberg and `t₀ ≠ 0`. -/
theorem infMul_coeffMatrix_formalMomentMatrix {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    infMul (hessenbergCoeffMatrix G t₀) (formalMomentMatrix G t₀) =
      (hessenbergCoeffInv G t₀)ᵀ := by
  rw [formalMomentMatrix_def, ← infMul_assoc_of_isRowFinite
    (isRowFinite_hessenbergCoeffMatrix G t₀) (isRowFinite_hessenbergCoeffInv G t₀),
    infMul_hessenbergCoeffMatrix_inv hG ht₀, one_infMul]

/-- Product identity `M_G · Tᵀ = T⁻¹` when `G` is non-degenerate Hessenberg and `t₀ ≠ 0`. -/
theorem infMul_formalMomentMatrix_coeffMatrix_transpose {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    infMul (formalMomentMatrix G t₀) (hessenbergCoeffMatrix G t₀)ᵀ =
      hessenbergCoeffInv G t₀ := by
  rw [formalMomentMatrix_def, infMul_assoc_of_isRowFinite_isColFinite
    (isRowFinite_hessenbergCoeffInv G t₀) _
    (isColFinite_transpose_of_isRowFinite (isRowFinite_hessenbergCoeffMatrix G t₀)),
    ← transpose_infMul, infMul_hessenbergCoeffMatrix_inv hG ht₀, transpose_one, infMul_one]


/-! ### 5. Formal Hessenberg Inner Product, Norm, and Orthonormal Polynomial System -/


/-- The symmetric bilinear form `⟨p, q⟩_G = ∑_{i=0}^{deg p} ∑_{j=0}^{deg q} p_i m_{i, j} q_j` on
`ℝ[X]` associated with `formalMomentMatrix G t₀`. -/
noncomputable def hessenbergInner (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (p q : ℝ[X]) : ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    ∑ j ∈ Finset.range (q.natDegree + 1),
      p.coeff i * formalMomentMatrix G t₀ i j * q.coeff j

lemma hessenbergInner_def (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (p q : ℝ[X]) :
    hessenbergInner G t₀ p q =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        ∑ j ∈ Finset.range (q.natDegree + 1),
          p.coeff i * formalMomentMatrix G t₀ i j * q.coeff j := rfl

/-- The norm (seminorm in general) `‖p‖_G = √⟨p, p⟩_G` induced by `hessenbergInner`. -/
noncomputable def hessenbergNorm (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (p : ℝ[X]) : ℝ :=
  Real.sqrt (hessenbergInner G t₀ p p)

lemma hessenbergNorm_def (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (p : ℝ[X]) :
    hessenbergNorm G t₀ p = Real.sqrt (hessenbergInner G t₀ p p) := rfl

/-- Summation-bound invariance: `hessenbergInner G t₀ p q` may be summed up to any upper bounds
`n₁ ≥ p.natDegree` and `n₂ ≥ q.natDegree`. -/
theorem hessenbergInner_eq_sum_range (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) {p q : ℝ[X]} {n₁ n₂ : ℕ}
    (hp : p.natDegree ≤ n₁) (hq : q.natDegree ≤ n₂) :
    hessenbergInner G t₀ p q =
      ∑ i ∈ Finset.range (n₁ + 1),
        ∑ j ∈ Finset.range (n₂ + 1),
          p.coeff i * formalMomentMatrix G t₀ i j * q.coeff j := by
  rw [hessenbergInner_def]
  have hinner : ∀ i : ℕ,
      ∑ j ∈ Finset.range (q.natDegree + 1),
          p.coeff i * formalMomentMatrix G t₀ i j * q.coeff j =
        ∑ j ∈ Finset.range (n₂ + 1),
          p.coeff i * formalMomentMatrix G t₀ i j * q.coeff j := fun i ↦
    Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ by
      have hqj : q.natDegree < j := by rw [Finset.mem_range] at hj; omega
      rw [coeff_eq_zero_of_natDegree_lt hqj, mul_zero]
  simp_rw [hinner]
  exact Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ by
    have hpi : p.natDegree < i := by rw [Finset.mem_range] at hi; omega
    have hp0 : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt hpi
    simp [hp0]

/-- Finite-truncation quadratic/bilinear form representation
`⟨p, q⟩_G = (p_0, …, p_{N-1}) ⬝ᵥ ([M_G]_N *ᵥ (q_0, …, q_{N-1}))` for any `N` strictly exceeding
`p.natDegree` and `q.natDegree`. -/
theorem hessenbergInner_eq_dotProduct_prefixSubmatrix (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) {p q : ℝ[X]}
    {N : ℕ} (hp : p.natDegree < N) (hq : q.natDegree < N) :
    hessenbergInner G t₀ p q =
      dotProduct (fun i : Fin N ↦ p.coeff i)
        (((prefixSubmatrix (formalMomentMatrix G t₀)) N) *ᵥ fun j : Fin N ↦ q.coeff j) := by
  rcases N with _ | m
  · omega
  · rw [hessenbergInner_eq_sum_range G t₀ (Nat.lt_succ_iff.mp hp) (Nat.lt_succ_iff.mp hq),
      dotProduct, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [prefixSubmatrix_apply, mul_assoc]

section HessenbergInnerBilinear

variable (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ)

@[simp, grind =] theorem hessenbergInner_zero_left (q : ℝ[X]) :
    hessenbergInner G t₀ 0 q = 0 := by simp [hessenbergInner_def]

@[simp, grind =] theorem hessenbergInner_zero_right (p : ℝ[X]) :
    hessenbergInner G t₀ p 0 = 0 := by simp [hessenbergInner_def]

/-- Symmetry `⟨p, q⟩_G = ⟨q, p⟩_G` of `hessenbergInner`. -/
theorem hessenbergInner_comm (p q : ℝ[X]) :
    hessenbergInner G t₀ p q = hessenbergInner G t₀ q p := by
  rw [hessenbergInner_def, hessenbergInner_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hsymm := congrFun (congrFun (isSymm_formalMomentMatrix G t₀) j) i
  rw [Matrix.transpose_apply] at hsymm; rw [hsymm]; ring

/-- Left additivity `⟨p₁ + p₂, q⟩_G = ⟨p₁, q⟩_G + ⟨p₂, q⟩_G` of `hessenbergInner`. -/
theorem hessenbergInner_add_left (p₁ p₂ q : ℝ[X]) :
    hessenbergInner G t₀ (p₁ + p₂) q =
      hessenbergInner G t₀ p₁ q + hessenbergInner G t₀ p₂ q := by
  rw [hessenbergInner_eq_sum_range G t₀ (natDegree_add_le p₁ p₂) le_rfl,
    hessenbergInner_eq_sum_range G t₀ (le_max_left _ _) le_rfl,
    hessenbergInner_eq_sum_range G t₀ (le_max_right _ _) le_rfl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_add]; ring

/-- Right additivity `⟨p, q₁ + q₂⟩_G = ⟨p, q₁⟩_G + ⟨p, q₂⟩_G` of `hessenbergInner`. -/
theorem hessenbergInner_add_right (p q₁ q₂ : ℝ[X]) :
    hessenbergInner G t₀ p (q₁ + q₂) =
      hessenbergInner G t₀ p q₁ + hessenbergInner G t₀ p q₂ := by
  rw [hessenbergInner_comm, hessenbergInner_add_left, hessenbergInner_comm G t₀ q₁ p,
    hessenbergInner_comm G t₀ q₂ p]

@[simp, grind =] theorem hessenbergInner_smul_left (c : ℝ) (p q : ℝ[X]) :
    hessenbergInner G t₀ (c • p) q = c * hessenbergInner G t₀ p q := by
  rw [hessenbergInner_eq_sum_range G t₀ (natDegree_smul_le c p) le_rfl, hessenbergInner_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]; ring

@[simp, grind =] theorem hessenbergInner_smul_right (c : ℝ) (p q : ℝ[X]) :
    hessenbergInner G t₀ p (c • q) = c * hessenbergInner G t₀ p q := by
  rw [hessenbergInner_comm, hessenbergInner_smul_left, hessenbergInner_comm]

@[simp, grind =] theorem hessenbergInner_C_mul_left (c : ℝ) (p q : ℝ[X]) :
    hessenbergInner G t₀ (C c * p) q = c * hessenbergInner G t₀ p q := by
  rw [← smul_eq_C_mul, hessenbergInner_smul_left]

@[simp, grind =] theorem hessenbergInner_C_mul_right (c : ℝ) (p q : ℝ[X]) :
    hessenbergInner G t₀ p (C c * q) = c * hessenbergInner G t₀ p q := by
  rw [← smul_eq_C_mul, hessenbergInner_smul_right]

@[simp, grind =] theorem hessenbergInner_neg_left (p q : ℝ[X]) :
    hessenbergInner G t₀ (-p) q = -hessenbergInner G t₀ p q := by
  simpa using hessenbergInner_smul_left G t₀ (-1 : ℝ) p q

@[simp, grind =] theorem hessenbergInner_neg_right (p q : ℝ[X]) :
    hessenbergInner G t₀ p (-q) = -hessenbergInner G t₀ p q := by
  simpa using hessenbergInner_smul_right G t₀ (-1 : ℝ) p q

theorem hessenbergInner_sub_left (p₁ p₂ q : ℝ[X]) :
    hessenbergInner G t₀ (p₁ - p₂) q = hessenbergInner G t₀ p₁ q - hessenbergInner G t₀ p₂ q := by
  rw [sub_eq_add_neg, hessenbergInner_add_left, hessenbergInner_neg_left, sub_eq_add_neg]

theorem hessenbergInner_sub_right (p q₁ q₂ : ℝ[X]) :
    hessenbergInner G t₀ p (q₁ - q₂) = hessenbergInner G t₀ p q₁ - hessenbergInner G t₀ p q₂ := by
  rw [sub_eq_add_neg, hessenbergInner_add_right, hessenbergInner_neg_right, sub_eq_add_neg]

theorem hessenbergInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (q : ℝ[X]) :
    hessenbergInner G t₀ (∑ x ∈ s, f x) q = ∑ x ∈ s, hessenbergInner G t₀ (f x) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, hessenbergInner_add_left, ih, Finset.sum_insert has]

theorem hessenbergInner_sum_right {ι : Type*} (s : Finset ι) (p : ℝ[X]) (g : ι → ℝ[X]) :
    hessenbergInner G t₀ p (∑ x ∈ s, g x) = ∑ x ∈ s, hessenbergInner G t₀ p (g x) := by
  rw [hessenbergInner_comm, hessenbergInner_sum_left]
  exact Finset.sum_congr rfl fun x _ ↦ hessenbergInner_comm G t₀ (g x) p

/-- `hessenbergInner G t₀` bundled as a symmetric `ℝ`-bilinear form `ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ`. -/
noncomputable def hessenbergInnerBilin : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun q ↦ hessenbergInner G t₀ p q
      map_add' := fun q₁ q₂ ↦ hessenbergInner_add_right G t₀ p q₁ q₂
      map_smul' := fun c q ↦ by simp [hessenbergInner_smul_right] }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ hessenbergInner_add_left G t₀ p₁ p₂ q
  map_smul' c p := LinearMap.ext fun q ↦ by simp [hessenbergInner_smul_left]

lemma hessenbergInnerBilin_def (p q : ℝ[X]) :
    hessenbergInnerBilin G t₀ p q = hessenbergInner G t₀ p q := rfl

@[simp, grind =] theorem hessenbergInnerBilin_apply (p q : ℝ[X]) :
    hessenbergInnerBilin G t₀ p q = hessenbergInner G t₀ p q := rfl

/-- Nonnegativity `0 ≤ ⟨p, p⟩_G` of the quadratic form associated with `formalMomentMatrix G t₀`. -/
theorem hessenbergInner_self_nonneg (p : ℝ[X]) : 0 ≤ hessenbergInner G t₀ p p := by
  rw [hessenbergInner_eq_dotProduct_prefixSubmatrix G t₀ (Nat.lt_succ_self _) (Nat.lt_succ_self _)]
  simpa using (posSemidef_prefixSubmatrix_formalMomentMatrix G t₀
    (p.natDegree + 1)).dotProduct_mulVec_nonneg (fun i ↦ p.coeff i)

/-- `PreInnerProductSpace.Core ℝ ℝ[X]` structure induced by `hessenbergInner G t₀`. -/
@[instance_reducible]
noncomputable def hessenbergPreInnerCore : PreInnerProductSpace.Core ℝ ℝ[X] where
  inner := hessenbergInner G t₀
  conj_inner_symm p q := by simpa using hessenbergInner_comm G t₀ q p
  re_inner_nonneg p := hessenbergInner_self_nonneg G t₀ p
  add_left p₁ p₂ q := hessenbergInner_add_left G t₀ p₁ p₂ q
  smul_left p q c := by simp

theorem hessenbergPreInnerCore_inner (p q : ℝ[X]) :
    (hessenbergPreInnerCore G t₀).inner p q = hessenbergInner G t₀ p q := rfl

@[simp] theorem hessenbergNorm_zero : hessenbergNorm G t₀ 0 = 0 := by simp [hessenbergNorm_def]

theorem hessenbergNorm_nonneg (p : ℝ[X]) : 0 ≤ hessenbergNorm G t₀ p := Real.sqrt_nonneg _

theorem sq_hessenbergNorm (p : ℝ[X]) :
    hessenbergNorm G t₀ p ^ 2 = hessenbergInner G t₀ p p :=
  Real.sq_sqrt (hessenbergInner_self_nonneg G t₀ p)

theorem hessenbergNorm_smul (c : ℝ) (p : ℝ[X]) :
    hessenbergNorm G t₀ (c • p) = |c| * hessenbergNorm G t₀ p := by
  rw [hessenbergNorm_def, hessenbergInner_smul_left, hessenbergInner_smul_right, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← hessenbergNorm_def]

@[simp] theorem hessenbergNorm_neg (p : ℝ[X]) :
    hessenbergNorm G t₀ (-p) = hessenbergNorm G t₀ p := by
  simpa using hessenbergNorm_smul G t₀ (-1 : ℝ) p

/-- Squared Cauchy–Schwarz inequality `⟨p, q⟩_G ^ 2 ≤ ⟨p, p⟩_G * ⟨q, q⟩_G`. -/
theorem sq_hessenbergInner_le_mul_self (p q : ℝ[X]) :
    hessenbergInner G t₀ p q ^ 2 ≤ hessenbergInner G t₀ p p * hessenbergInner G t₀ q q := by
  let _ : PreInnerProductSpace.Core ℝ ℝ[X] := hessenbergPreInnerCore G t₀
  have hcs := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℝ) (F := ℝ[X]) p q
  change ‖hessenbergInner G t₀ p q‖ * ‖hessenbergInner G t₀ q p‖ ≤
    hessenbergInner G t₀ p p * hessenbergInner G t₀ q q at hcs
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, hessenbergInner_comm G t₀ q p, ← sq, sq_abs] at hcs

/-- Cauchy–Schwarz inequality `|⟨p, q⟩_G| ≤ ‖p‖_G ‖q‖_G` for `hessenbergInner` and
`hessenbergNorm`. -/
theorem abs_hessenbergInner_le_mul_norm (p q : ℝ[X]) :
    |hessenbergInner G t₀ p q| ≤ hessenbergNorm G t₀ p * hessenbergNorm G t₀ q := by
  refine nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg (hessenbergNorm_nonneg G t₀ p) (hessenbergNorm_nonneg G t₀ q)) ?_
  calc |hessenbergInner G t₀ p q| * |hessenbergInner G t₀ p q|
      = hessenbergInner G t₀ p q ^ 2 := by rw [← sq, sq_abs]
    _ ≤ hessenbergInner G t₀ p p * hessenbergInner G t₀ q q :=
          sq_hessenbergInner_le_mul_self G t₀ p q
    _ = (hessenbergNorm G t₀ p * hessenbergNorm G t₀ q) *
          (hessenbergNorm G t₀ p * hessenbergNorm G t₀ q) := by
          rw [← sq_hessenbergNorm, ← sq_hessenbergNorm]; ring

/-- Triangle inequality `‖p + q‖_G ≤ ‖p‖_G + ‖q‖_G` for `hessenbergNorm`. -/
theorem hessenbergNorm_add_le (p q : ℝ[X]) :
    hessenbergNorm G t₀ (p + q) ≤ hessenbergNorm G t₀ p + hessenbergNorm G t₀ q := by
  refine nonneg_le_nonneg_of_sq_le_sq
    (add_nonneg (hessenbergNorm_nonneg G t₀ p) (hessenbergNorm_nonneg G t₀ q)) ?_
  calc hessenbergNorm G t₀ (p + q) * hessenbergNorm G t₀ (p + q)
      = hessenbergNorm G t₀ p ^ 2 + 2 * hessenbergInner G t₀ p q + hessenbergNorm G t₀ q ^ 2 := by
          rw [← sq, sq_hessenbergNorm, hessenbergInner_add_left, hessenbergInner_add_right,
            hessenbergInner_add_right, hessenbergInner_comm G t₀ q p, sq_hessenbergNorm,
            sq_hessenbergNorm]; ring
    _ ≤ (hessenbergNorm G t₀ p + hessenbergNorm G t₀ q) *
          (hessenbergNorm G t₀ p + hessenbergNorm G t₀ q) := by
          linarith [le_abs_self (hessenbergInner G t₀ p q),
            abs_hessenbergInner_le_mul_norm G t₀ p q]

/-- Monomial moment recovery `⟨X^i, X^j⟩_G = m_{i, j}` for all `i, j : ℕ`. -/
theorem hessenbergInner_X_pow_X_pow (i j : ℕ) :
    hessenbergInner G t₀ (X ^ i) (X ^ j) = formalMomentMatrix G t₀ i j := by
  rw [hessenbergInner_def, natDegree_X_pow, natDegree_X_pow,
    Finset.sum_eq_single i
      (fun a _ hai ↦ Finset.sum_eq_zero fun b _ ↦ by
        rw [coeff_X_pow i a, ite_eq_right hai, zero_mul, zero_mul])
      (fun hi ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hi),
    Finset.sum_eq_single j
      (fun b _ hbj ↦ by rw [coeff_X_pow j b, ite_eq_right hbj, mul_zero])
      (fun hj ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hj)]
  simp

end HessenbergInnerBilinear

section HessenbergInnerPosDef

variable {G : Matrix ℕ ℕ ℝ}

/-- Strict positivity `0 < ⟨p, p⟩_G` for every nonzero polynomial `p ≠ 0` when `G` is
non-degenerate Hessenberg and `t₀ > 0`. -/
theorem hessenbergInner_self_pos (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {p : ℝ[X]} (hp : p ≠ 0) : 0 < hessenbergInner G t₀ p p := by
  let N := p.natDegree + 1
  have hv : (fun i : Fin N ↦ p.coeff i) ≠ 0 := fun hv0 ↦
    leadingCoeff_ne_zero.mpr hp (congrFun hv0 ⟨p.natDegree, Nat.lt_succ_self _⟩)
  rw [hessenbergInner_eq_dotProduct_prefixSubmatrix G t₀ (Nat.lt_succ_self _) (Nat.lt_succ_self _)]
  simpa using (posDef_prefixSubmatrix_formalMomentMatrix hG ht₀.ne' N).dotProduct_mulVec_pos
    hv

/-- Definiteness `⟨p, p⟩_G = 0 ↔ p = 0` when `G` is non-degenerate Hessenberg and `t₀ > 0`. -/
theorem hessenbergInner_self_eq_zero_iff (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ}
    (ht₀ : 0 < t₀) {p : ℝ[X]} : hessenbergInner G t₀ p p = 0 ↔ p = 0 :=
  ⟨fun h0 ↦ by by_contra hp; exact (hessenbergInner_self_pos hG ht₀ hp).ne' h0,
    fun hp ↦ by simp [hp]⟩

/-- Strict positivity `0 < ‖p‖_G` for `p ≠ 0` when `G` is non-degenerate Hessenberg and `t₀ > 0`. -/
theorem hessenbergNorm_pos (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {p : ℝ[X]} (hp : p ≠ 0) : 0 < hessenbergNorm G t₀ p :=
  Real.sqrt_pos.mpr (hessenbergInner_self_pos hG ht₀ hp)

/-- Norm definiteness `‖p‖_G = 0 ↔ p = 0` when `G` is non-degenerate Hessenberg and `t₀ > 0`. -/
theorem hessenbergNorm_eq_zero_iff (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {p : ℝ[X]} : hessenbergNorm G t₀ p = 0 ↔ p = 0 := by
  rw [hessenbergNorm_def, Real.sqrt_eq_zero (hessenbergInner_self_nonneg G t₀ p),
    hessenbergInner_self_eq_zero_iff hG ht₀]

/-- Genuine `InnerProductSpace.Core ℝ ℝ[X]` structure on real polynomials defined by
`hessenbergInner G t₀` when `G` is non-degenerate Hessenberg and `t₀ > 0`. -/
@[instance_reducible]
noncomputable def hessenbergInnerCore (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ}
    (ht₀ : 0 < t₀) : InnerProductSpace.Core ℝ ℝ[X] where
  __ := hessenbergPreInnerCore G t₀
  definite _ hp := (hessenbergInner_self_eq_zero_iff hG ht₀).mp hp

theorem hessenbergInnerCore_inner (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (p q : ℝ[X]) :
    (hessenbergInnerCore hG ht₀).inner p q = hessenbergInner G t₀ p q := rfl

/-- Exact evaluation `⟨Q_n, X^j⟩_G = τ_{j, n}` for all `n, j : ℕ` when `G` is non-degenerate
Hessenberg and `t₀ > 0`. -/
theorem hessenbergInner_hessenbergPoly_X_pow_eq_inv (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (n j : ℕ) :
    hessenbergInner G t₀ (hessenbergPoly G t₀ n) (X ^ j) =
      hessenbergCoeffInv G t₀ j n := by
  rw [hessenbergPoly_eq_sum_coeffMatrix G t₀ n, hessenbergInner_sum_left]
  simp_rw [hessenbergInner_smul_left, hessenbergInner_X_pow_X_pow]
  have hprod := congrFun (congrFun (infMul_coeffMatrix_formalMomentMatrix hG ht₀.ne') n) j
  rw [infMul_eq_sum_range_of_left_zero (N := n)
    (fun k hk ↦ isLowerTriangular_hessenbergCoeffMatrix G t₀ hk),
    Matrix.transpose_apply] at hprod
  exact hprod

/-- Monomial orthogonality `⟨Q_n, X^j⟩_G = τ_{n, n} δ_{n, j}` for `0 ≤ j ≤ n` when `G` is
non-degenerate Hessenberg and `t₀ > 0`. -/
theorem hessenbergInner_hessenbergPoly_X_pow (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ}
    (ht₀ : 0 < t₀) {n j : ℕ} (hj : j ≤ n) :
    hessenbergInner G t₀ (hessenbergPoly G t₀ n) (X ^ j) =
      if n = j then hessenbergCoeffInv G t₀ n n else 0 := by
  rw [hessenbergInner_hessenbergPoly_X_pow_eq_inv hG ht₀ n j]
  rcases eq_or_lt_of_le hj with rfl | hlt
  · simp
  · rw [ite_eq_right hlt.ne', isLowerTriangular_hessenbergCoeffInv G t₀ hlt]

/-- Orthonormality `⟨Q_m, Q_n⟩_G = δ_{m, n}` of the polynomial sequence generated by `G` with
respect to `hessenbergInner G t₀` when `G` is non-degenerate Hessenberg and `t₀ > 0`. -/
theorem hessenbergInner_hessenbergPoly (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (m n : ℕ) :
    hessenbergInner G t₀ (hessenbergPoly G t₀ m) (hessenbergPoly G t₀ n) =
      if m = n then 1 else 0 := by
  conv_lhs => rw [hessenbergPoly_eq_sum_coeffMatrix G t₀ n]
  rw [hessenbergInner_sum_right]
  simp_rw [hessenbergInner_smul_right, hessenbergInner_hessenbergPoly_X_pow_eq_inv hG ht₀ m]
  have hprod := congrFun (congrFun (infMul_hessenbergCoeffMatrix_inv hG ht₀.ne') n) m
  rw [infMul_eq_sum_range_of_left_zero (N := n)
    (fun k hk ↦ isLowerTriangular_hessenbergCoeffMatrix G t₀ hk), Matrix.one_apply] at hprod
  simpa [eq_comm] using hprod

/-- Unit-norm property `‖Q_n‖_G = 1` for every generated polynomial `hessenbergPoly G t₀ n` when
`G` is non-degenerate Hessenberg and `t₀ > 0`. -/
theorem hessenbergNorm_hessenbergPoly (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (n : ℕ) : hessenbergNorm G t₀ (hessenbergPoly G t₀ n) = 1 := by
  rw [hessenbergNorm_def, hessenbergInner_hessenbergPoly hG ht₀ n n, ite_eq_left rfl,
    Real.sqrt_one]

/-- Matrix-entry recovery `⟨X * Q_j, Q_k⟩_G = G j k` for all `j, k : ℕ` when `G` is non-degenerate
Hessenberg and `t₀ > 0`. -/
theorem hessenbergInner_X_mul_hessenbergPoly (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (j k : ℕ) :
    hessenbergInner G t₀ (X * hessenbergPoly G t₀ j) (hessenbergPoly G t₀ k) = G j k := by
  rw [X_mul_hessenbergPoly hG t₀ j, hessenbergInner_sum_left]
  simp_rw [hessenbergInner_smul_left, hessenbergInner_hessenbergPoly hG ht₀ _ k]
  by_cases hkj : k < j + 2
  · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk])
      (fun hk ↦ absurd (Finset.mem_range.mpr hkj) hk), ite_eq_left rfl, mul_one]
  · rw [Finset.sum_eq_zero (fun m hm ↦ by
      have hmk : m ≠ k := by have := Finset.mem_range.mp hm; omega
      simp [hmk]), hG.eq_zero_of_lt (by omega)]

end HessenbergInnerPosDef


/-! ### 6. Monic Orthogonal Polynomials $q_n = \tau_{n, n} Q_n$ and Norm Sign Witness -/


/-- The negated upper shift matrix `-U` is a non-degenerate lower Hessenberg infinite matrix with
constant `1`-diagonal `-1`. -/
theorem isNonDegenerateHessenberg_neg_upperShift : (IsNonDegenerateHessenberg (-upperShift)) :=
  isNonDegenerateHessenberg_iff.mpr
    ⟨fun i j hij ↦ by simp [show i + 1 ≠ j by omega], fun i ↦ by simp⟩



/-- The `n`-th monic polynomial `q_n = τ_{n, n} • Q_n` orthogonal with respect to
`hessenbergInner G t₀`. -/
noncomputable def monicHessenbergPoly (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (n : ℕ) : ℝ[X] :=
  hessenbergCoeffInv G t₀ n n • hessenbergPoly G t₀ n

lemma monicHessenbergPoly_def (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) (n : ℕ) :
    monicHessenbergPoly G t₀ n =
      hessenbergCoeffInv G t₀ n n • hessenbergPoly G t₀ n := rfl

/-- Exact degree `(monicHessenbergPoly G t₀ n).natDegree = n` when `G` is non-degenerate Hessenberg
and `t₀ ≠ 0`. -/
theorem natDegree_monicHessenbergPoly {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (n : ℕ) : (monicHessenbergPoly G t₀ n).natDegree = n := by
  rw [monicHessenbergPoly_def, natDegree_smul _ (hessenbergCoeffInv_diag_ne_zero hG ht₀ n),
    natDegree_hessenbergPoly hG ht₀ n]

/-- Monicity of `monicHessenbergPoly G t₀ n` when `G` is non-degenerate Hessenberg and `t₀ ≠ 0`. -/
theorem monic_monicHessenbergPoly {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (n : ℕ) : (monicHessenbergPoly G t₀ n).Monic := by
  rw [Monic, leadingCoeff, natDegree_monicHessenbergPoly hG ht₀ n, monicHessenbergPoly_def,
    smul_eq_C_mul, coeff_C_mul, ← hessenbergCoeffMatrix_apply,
    hessenbergCoeffInv_diag_eq_inv_diag hG ht₀ n,
    inv_mul_cancel₀ (hessenbergCoeffMatrix_diag_ne_zero hG ht₀ n)]

/-- Inner product formula `⟨q_m, q_n⟩_G = τ_{n, n}^2 δ_{m, n}` for the monic orthogonal polynomials
when `G` is non-degenerate Hessenberg and `t₀ > 0`. -/
theorem hessenbergInner_monicHessenbergPoly {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (m n : ℕ) :
    hessenbergInner G t₀ (monicHessenbergPoly G t₀ m) (monicHessenbergPoly G t₀ n) =
      if m = n then (hessenbergCoeffInv G t₀ n n) ^ 2 else 0 := by
  rw [monicHessenbergPoly_def, monicHessenbergPoly_def, hessenbergInner_smul_left,
    hessenbergInner_smul_right, hessenbergInner_hessenbergPoly hG ht₀ m n]
  by_cases hmn : m = n
  · subst hmn; simp [sq]
  · simp [hmn]

/-- Orthogonality `⟨q_m, q_n⟩_G = 0` for `m ≠ n` when `G` is non-degenerate Hessenberg and
`t₀ > 0`. -/
theorem hessenbergInner_monicHessenbergPoly_of_ne {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : 0 < t₀) {m n : ℕ} (hmn : m ≠ n) :
    hessenbergInner G t₀ (monicHessenbergPoly G t₀ m) (monicHessenbergPoly G t₀ n) = 0 := by
  rw [hessenbergInner_monicHessenbergPoly hG ht₀ m n, ite_eq_right hmn]

/-- Sharp norm formula `‖q_n‖_G = |τ_{n, n}|` for the `n`-th monic orthogonal polynomial when `G`
is non-degenerate Hessenberg and `t₀ > 0`. -/
theorem hessenbergNorm_monicHessenbergPoly {G : Matrix ℕ ℕ ℝ} (hG : (IsNonDegenerateHessenberg G))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (n : ℕ) :
    hessenbergNorm G t₀ (monicHessenbergPoly G t₀ n) = |hessenbergCoeffInv G t₀ n n| := by
  rw [monicHessenbergPoly_def, hessenbergNorm_smul, hessenbergNorm_hessenbergPoly hG ht₀ n, mul_one]

/-- When the superdiagonal product `∏_{k=0}^{n-1} g_{k, k+1}` is strictly positive (in addition to
`t₀ > 0`), `τ_{n, n} > 0` and `‖q_n‖_G = τ_{n, n}`. -/
theorem hessenbergNorm_monicHessenbergPoly_of_prod_pos {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : 0 < t₀) {n : ℕ}
    (hpos : 0 < ∏ k ∈ Finset.range n, G k (k + 1)) :
    hessenbergNorm G t₀ (monicHessenbergPoly G t₀ n) = hessenbergCoeffInv G t₀ n n := by
  rw [hessenbergNorm_monicHessenbergPoly hG ht₀ n, hessenbergCoeffInv_diag hG ht₀.ne' n,
    abs_of_pos (mul_pos (inv_pos.mpr ht₀) hpos)]

/-- Sign-discrepancy witness on genuine carriers: `-upperShift` is non-degenerate Hessenberg
with `t₀ = 1 > 0`, yet for `n = 1` its monic orthogonal polynomial satisfies `‖q_1‖_G = 1` while
`τ_{1, 1} = -1`. -/
theorem hessenbergNorm_monicHessenbergPoly_neg_upperShift_ne :
    hessenbergNorm (-upperShift) 1 (monicHessenbergPoly (-upperShift) 1 1) = 1 ∧
      hessenbergCoeffInv (-upperShift) 1 1 1 = -1 ∧
      hessenbergNorm (-upperShift) 1 (monicHessenbergPoly (-upperShift) 1 1) ≠
        hessenbergCoeffInv (-upperShift) 1 1 1 := by
  have hG := isNonDegenerateHessenberg_neg_upperShift
  have hτ : hessenbergCoeffInv (-upperShift) 1 1 1 = -1 := by
    rw [hessenbergCoeffInv_diag hG one_ne_zero 1]; simp
  have hnorm :
      hessenbergNorm (-upperShift) 1 (monicHessenbergPoly (-upperShift) 1 1) = 1 := by
    rw [hessenbergNorm_monicHessenbergPoly hG zero_lt_one 1, hτ]; norm_num
  exact ⟨hnorm, hτ, by linarith⟩


/-! ### 7. Similarity Identities and Congruence Between $\Psi$ and $\Phi$ -/


/-- Fundamental nexus `G = T · U · M_G · Tᵀ` relating a non-degenerate Hessenberg matrix `G` and
its formal moment matrix `formalMomentMatrix G t₀` (`t₀ > 0`). -/
theorem eq_coeffMatrix_infMul_upperShift_formalMomentMatrix {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    G = infMul (hessenbergCoeffMatrix G t₀)
          (infMul upperShift (infMul (formalMomentMatrix G t₀) (hessenbergCoeffMatrix G t₀)ᵀ)) := by
  let T := hessenbergCoeffMatrix G t₀
  ext k ℓ
  rw [← hessenbergInner_X_mul_hessenbergPoly hG ht₀ k ℓ]
  have hQk : X * hessenbergPoly G t₀ k =
      ∑ i ∈ Finset.range (k + 1), T k i • X ^ (i + 1) := by
    rw [hessenbergPoly_eq_sum_coeffMatrix G t₀ k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, pow_succ']
  rw [hQk, hessenbergPoly_eq_sum_coeffMatrix G t₀ ℓ,
    hessenbergInner_sum_left]
  simp_rw [hessenbergInner_smul_left, hessenbergInner_sum_right,
    hessenbergInner_smul_right, hessenbergInner_X_pow_X_pow]
  rw [infMul_eq_sum_range_of_left_zero (N := k)
    (fun i hi ↦ isLowerTriangular_hessenbergCoeffMatrix G t₀ hi)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [infMul_upperShift_left, infMul_eq_sum_range_of_right_zero (N := ℓ)
    (fun j hj ↦ by rw [transpose_apply]; exact isLowerTriangular_hessenbergCoeffMatrix G t₀ hj)]
  exact congrArg (T k i * ·) (Finset.sum_congr rfl fun j _ ↦ by rw [transpose_apply, mul_comm])

/-- Similarity identity `G = T · U · T⁻¹` expressing a non-degenerate Hessenberg matrix `G` as a
lower-triangular conjugate of the upper shift matrix `U` (`t₀ > 0`). -/
theorem eq_coeffMatrix_infMul_upperShift_inv {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    G = infMul (hessenbergCoeffMatrix G t₀) (infMul upperShift (hessenbergCoeffInv G t₀)) := by
  conv_lhs => rw [eq_coeffMatrix_infMul_upperShift_formalMomentMatrix hG ht₀]
  rw [infMul_formalMomentMatrix_coeffMatrix_transpose hG ht₀.ne']

/-- Power similarity identity `G^k = T · U^k · T⁻¹` for all `k : ℕ` when `G` is non-degenerate
Hessenberg and `t₀ > 0`. -/
theorem infPow_eq_coeffMatrix_infMul_infPow_upperShift_inv {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : 0 < t₀) (k : ℕ) :
    infPow G k =
      infMul (hessenbergCoeffMatrix G t₀)
        (infMul (infPow upperShift k) (hessenbergCoeffInv G t₀)) := by
  have hT : (hessenbergCoeffMatrix G t₀).IsRowFinite := isRowFinite_hessenbergCoeffMatrix G t₀
  have hTinv : (hessenbergCoeffInv G t₀).IsRowFinite := isRowFinite_hessenbergCoeffInv G t₀
  induction k with
  | zero => rw [infPow_zero, infPow_zero, one_infMul, infMul_hessenbergCoeffMatrix_inv hG ht₀.ne']
  | succ k ih =>
    have hU : upperShift.IsRowFinite := isRowFinite_upperShift
    have hUk : (infPow upperShift k).IsRowFinite := isRowFinite_infPow isRowFinite_upperShift k
    rw [infPow_succ, ih]
    nth_rw 1 [eq_coeffMatrix_infMul_upperShift_inv hG ht₀]
    rw [infMul_assoc_of_isRowFinite hT (isRowFinite_infMul hU hTinv),
      infMul_assoc_of_isRowFinite hU hTinv,
      ← infMul_assoc_of_isRowFinite hTinv hT, infMul_inv_hessenbergCoeffMatrix hG ht₀.ne',
      one_infMul, ← infMul_assoc_of_isRowFinite hU hUk, ← infPow_succ]

/-- Transposed power identity `(G^k)ᵀ = (T⁻¹)ᵀ · U^{-k} · Tᵀ` for all `k : ℕ` when `G` is
non-degenerate Hessenberg and `t₀ > 0`. -/
theorem transpose_infPow_eq_inv_transpose_infMul_upperShiftNegPow {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : 0 < t₀) (k : ℕ) :
    (infPow G k)ᵀ =
      infMul (hessenbergCoeffInv G t₀)ᵀ
        (infMul (upperShiftNegPow k) (hessenbergCoeffMatrix G t₀)ᵀ) := by
  have hUn : (upperShiftNegPow k).IsColFinite := isColFinite_infPow isColFinite_lowerShift k
  rw [infPow_eq_coeffMatrix_infMul_infPow_upperShift_inv hG ht₀ k, transpose_infMul,
    transpose_infMul, transpose_infPow_upperShift,
    infMul_assoc_of_isColFinite _ hUn
      (isColFinite_transpose_of_isRowFinite (isRowFinite_hessenbergCoeffMatrix G t₀))]

/-- Operator congruence identity `Ψ(G, η) = (-1)^η • (T · Φ(M_G, η) · Tᵀ)` relating `psiOp` on a
non-degenerate Hessenberg matrix `G` to `phiOp` on its formal moment matrix
`formalMomentMatrix G t₀` (`t₀ > 0`). -/
theorem psiOp_eq_neg_one_pow_smul_conj_phiOp {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : 0 < t₀) (η : ℕ) :
    psiOp G η =
      ((-1 : ℝ) ^ η) • infMul (hessenbergCoeffMatrix G t₀)
        (infMul (phiOp (formalMomentMatrix G t₀) η) (hessenbergCoeffMatrix G t₀)ᵀ) := by
  have hT : (hessenbergCoeffMatrix G t₀).IsRowFinite := isRowFinite_hessenbergCoeffMatrix G t₀
  have hTinv : (hessenbergCoeffInv G t₀).IsRowFinite := isRowFinite_hessenbergCoeffInv G t₀
  have hTt : (hessenbergCoeffMatrix G t₀)ᵀ.IsColFinite := isColFinite_transpose_of_isRowFinite hT
  have hterm : ∀ k : ℕ,
      infMul (infPow G k) (infPow G (η - k))ᵀ =
        infMul (hessenbergCoeffMatrix G t₀) (infMul
          (infMul (infPow upperShift k)
            (infMul (formalMomentMatrix G t₀) (upperShiftNegPow (η - k))))
          (hessenbergCoeffMatrix G t₀)ᵀ) := fun k ↦ by
    have hUk : (infPow upperShift k).IsRowFinite := isRowFinite_infPow isRowFinite_upperShift k
    have hUn : (upperShiftNegPow (η - k)).IsColFinite :=
      isColFinite_infPow isColFinite_lowerShift (η - k)
    rw [infPow_eq_coeffMatrix_infMul_infPow_upperShift_inv hG ht₀ k,
      transpose_infPow_eq_inv_transpose_infMul_upperShiftNegPow hG ht₀ (η - k),
      infMul_assoc_of_isRowFinite hT (isRowFinite_infMul hUk hTinv),
      infMul_assoc_of_isRowFinite hUk hTinv,
      ← infMul_assoc_of_isRowFinite_isColFinite hTinv _ (isColFinite_infMul hUn hTt),
      ← formalMomentMatrix_def, ← infMul_assoc_of_isColFinite _ hUn hTt,
      ← infMul_assoc_of_isRowFinite_isColFinite hUk _ hTt]
  rw [psiOp_def, phiOp_def, sum_infMul_of_isColFinite _ _ hTt, infMul_sum_of_isRowFinite hT,
    Finset.smul_sum]
  simp_rw [hterm]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hle : ℓ ≤ η := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  have hsign : (-1 : ℝ) ^ (η - ℓ) = (-1 : ℝ) ^ η * (-1 : ℝ) ^ ℓ := by
    have hsplit : (-1 : ℝ) ^ η = (-1 : ℝ) ^ (η - ℓ) * (-1 : ℝ) ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit, mul_assoc, ← mul_pow]; norm_num
  rw [show η + 1 - 1 - ℓ = η - ℓ by omega, Nat.sub_sub_self hle, Nat.choose_symm hle, hsign,
    smul_infMul ((-1 : ℝ) ^ ℓ * (η.choose ℓ : ℝ)), infMul_smul, smul_smul]
  congr 1; ring

/-- Inverse congruence identity `Φ(M_G, η) = (-1)^η • (T⁻¹ · Ψ(G, η) · (T⁻¹)ᵀ)` when `G` is
non-degenerate Hessenberg and `t₀ > 0`. -/
theorem phiOp_formalMomentMatrix_eq_conj_psiOp {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : 0 < t₀) (η : ℕ) :
    phiOp (formalMomentMatrix G t₀) η =
      ((-1 : ℝ) ^ η) • infMul (hessenbergCoeffInv G t₀)
        (infMul (psiOp G η) (hessenbergCoeffInv G t₀)ᵀ) := by
  have hT : (hessenbergCoeffMatrix G t₀).IsRowFinite := isRowFinite_hessenbergCoeffMatrix G t₀
  have hTinv : (hessenbergCoeffInv G t₀).IsRowFinite := isRowFinite_hessenbergCoeffInv G t₀
  have hTt : (hessenbergCoeffMatrix G t₀)ᵀ.IsColFinite := isColFinite_transpose_of_isRowFinite hT
  have hTinvt : (hessenbergCoeffInv G t₀)ᵀ.IsColFinite :=
    isColFinite_transpose_of_isRowFinite hTinv
  rw [psiOp_eq_neg_one_pow_smul_conj_phiOp hG ht₀ η, smul_infMul, infMul_smul, smul_smul,
    ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_smul,
    ← infMul_assoc_of_isRowFinite_isColFinite hTinv _ hTinvt,
    ← infMul_assoc_of_isRowFinite hTinv hT, infMul_inv_hessenbergCoeffMatrix hG ht₀.ne',
    one_infMul, infMul_assoc_of_isColFinite _ hTt hTinvt, ← transpose_infMul,
    infMul_inv_hessenbergCoeffMatrix hG ht₀.ne', transpose_one, infMul_one]

/-- Vanishing equivalence `Ψ(G, η) = 0 ↔ Φ(M_G, η) = 0` for any non-degenerate Hessenberg matrix
`G`, `t₀ > 0`, and `η : ℕ`. -/
theorem psiOp_eq_zero_iff_phiOp_eq_zero {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) {t₀ : ℝ} (ht₀ : 0 < t₀) (η : ℕ) :
    psiOp G η = 0 ↔ phiOp (formalMomentMatrix G t₀) η = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [phiOp_formalMomentMatrix_eq_conj_psiOp hG ht₀ η, h0, zero_infMul, infMul_zero, smul_zero]
  · rw [psiOp_eq_neg_one_pow_smul_conj_phiOp hG ht₀ η, h0, zero_infMul, infMul_zero, smul_zero]


end Papers.arxiv_2206_05612
