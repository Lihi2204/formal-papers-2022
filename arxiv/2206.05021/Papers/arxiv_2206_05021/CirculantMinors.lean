module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Liu, "Generalization and Alternative
   Proof of Two Identities Posed by Sun", arXiv:2206.05021 (v3),
   https://arxiv.org/abs/2206.05021v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2206_05021.NormalMinorIdentity
public import Papers.arxiv_2206_05021.RootSums

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Determinants of Principal Minors of Circulant Matrices

This module formalizes the circulant minor determinant formula of Section 2 of Keqin Liu's note
(`arXiv:2206.05021v3`) and its counterexample when the root of unity is not assumed primitive.
The general rational-trigonometric circulant family and its specializations to Sun's two
derangement identities live in `Papers.arxiv_2206_05021.TrigCirculantFamilies`.

## Main declarations

- `Papers.arxiv_2206_05021.IsZPeriodic`: periodicity condition (i) on
  $f : \mathbb{Z} \to \mathbb{C}$.
- `Papers.arxiv_2206_05021.HasCirculantSymmetry`,
  `Papers.arxiv_2206_05021.hasCirculantSymmetry_of_isZPeriodic`,
  `Papers.arxiv_2206_05021.isStarNormal_circulantFromFn_iff`, and
  `Papers.arxiv_2206_05021.hasCirculantSymmetry_of_conj_neg`: normality symmetry condition (iii),
  its equivalence to $M M^* = M^* M$, and sufficient conditions.
- `Papers.arxiv_2206_05021.circulantFromFn`, `Papers.arxiv_2206_05021.circulantFromFn_apply`,
  and `Papers.arxiv_2206_05021.circulantFromFn_eq_circulant`: circulant matrix
  $M = (f(i - j))_{1 \le i,j \le n}$ and its bridge to `Matrix.circulant`.
- `Papers.arxiv_2206_05021.circulantFnEigenvalue`,
  `Papers.arxiv_2206_05021.circulantFnEigenvalue_modEq`, and
  `Papers.arxiv_2206_05021.circulantFromFn_mulVec_normalizedFourierCol`: Fourier
  eigenvalues $\lambda_i(M)$, periodicity modulo $n$, and the eigenvector identity
  (`\eqref{eqn:eigenVector}`).
- `Papers.arxiv_2206_05021.normalizedFourierMatrix`,
  `Papers.arxiv_2206_05021.normalizedFourierMatrix_eq_smul_transpose_vandermonde`,
  `Papers.arxiv_2206_05021.normSq_eq_one_of_isPrimitiveRoot`,
  `Papers.arxiv_2206_05021.conj_pow_eq_zpow_neg`,
  `Papers.arxiv_2206_05021.normalizedFourierUnitary`,
  `Papers.arxiv_2206_05021.normalizedFourierUnitary_val`, and
  `Papers.arxiv_2206_05021.circulantFromFn_eq_unitary_diagonal`: normalized Fourier-Vandermonde
  unitary eigenmatrix and unitary diagonalization of `circulantFromFn n f`.
- `Papers.arxiv_2206_05021.det_principalMinor_circulant`,
  `Papers.arxiv_2206_05021.det_principalMinor_circulant_Icc`, and
  `Papers.arxiv_2206_05021.det_principalMinor_circulant_of_int`: determinant formula
  $\det M_j = \frac{1}{n} \prod_{i \neq s} \lambda_i(M)$ in `Fin`-indexed,
  1-based `Finset.Icc 1 n`, and arbitrary-integer `s : ℤ` forms.
- `Papers.arxiv_2206_05021.det_principalMinor_circulant_witness` and
  `Papers.arxiv_2206_05021.circulant_minor_nonprimitive_counterexample`: non-degenerate witness
  and $n = 4$, $\zeta = -1$ non-primitive counterexample.

## Source correspondence

- `main.tex` Section 2, Theorem `\label{thm:det}`, Equations `\eqref{eqn:minor}`,
  `\eqref{eqn:eigen}`, and `\eqref{eqn:eigenVector}` (`arXiv:2206.05021v3`).

## Formalization notes

- Condition (ii) in `main.tex` line 136 describes $\zeta \in \mathbb{C}$ as an "$n$-th root of
  unity" without explicitly stating primitivity; `det_principalMinor_circulant`,
  `det_principalMinor_circulant_Icc`, and `det_principalMinor_circulant_of_int` explicitly assume
  `IsPrimitiveRoot ζ n`, and `circulant_minor_nonprimitive_counterexample` records the $n = 4$,
  $\zeta = -1$ counterexample when primitivity is omitted.
-/

public section

namespace Papers.arxiv_2206_05021

section CirculantMinors

open scoped Matrix

/-- Condition (i) of Section 2: $f : \mathbb{Z} \to \mathbb{C}$ is periodic with period $n$. -/
@[expose]
def IsZPeriodic (n : ℕ) (f : ℤ → ℂ) : Prop :=
  ∀ i j : ℤ, i ≡ j [ZMOD (n : ℤ)] → f i = f j

/-- Condition (iii) of Section 2: the row-and-column inner-product symmetry of $f$. -/
@[expose]
def HasCirculantSymmetry (n : ℕ) (f : ℤ → ℂ) : Prop :=
  ∀ i j : Fin n,
    ∑ k : Fin n, f ((i : ℤ) - (k : ℤ)) * star (f ((j : ℤ) - (k : ℤ))) =
      ∑ k : Fin n, star (f ((k : ℤ) - (i : ℤ))) * f ((k : ℤ) - (j : ℤ))

/-- The $n \times n$ circulant matrix $M = (f(i - j))_{1 \le i, j \le n}$ induced by
$f : \mathbb{Z} \to \mathbb{C}$. -/
@[expose]
def circulantFromFn (n : ℕ) (f : ℤ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦ f ((i : ℤ) - (j : ℤ))

@[simp]
theorem circulantFromFn_apply (n : ℕ) (f : ℤ → ℂ) (i j : Fin n) :
    circulantFromFn n f i j = f ((i : ℤ) - (j : ℤ)) :=
  rfl

/-- Bridge connecting `circulantFromFn n f` to Mathlib's `Matrix.circulant` when $f$ is
$n$-periodic. -/
theorem circulantFromFn_eq_circulant {n : ℕ} {f : ℤ → ℂ} (hf : IsZPeriodic n f) :
    circulantFromFn n f = Matrix.circulant (fun i : Fin n ↦ f (i : ℤ)) := by
  ext i j
  simp only [circulantFromFn_apply, Matrix.circulant_apply]
  refine hf ((i : ℤ) - (j : ℤ)) (((i - j : Fin n) : ℕ) : ℤ) ?_
  rw [Fin.val_sub]
  have h1 : (((n - (j : ℕ) + (i : ℕ)) % n : ℕ) : ℤ) ≡
      ((n - (j : ℕ) + (i : ℕ) : ℕ) : ℤ) [ZMOD n] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  have hsub : ((n - (j : ℕ) + (i : ℕ) : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) + (i : ℤ) := by omega
  rw [hsub] at h1
  refine (h1.trans ?_).symm
  rw [Int.modEq_iff_dvd]
  exact ⟨-1, by ring⟩

/-- Every $n$-periodic function $f : \mathbb{Z} \to \mathbb{C}$ automatically satisfies Condition
(iii), so its induced circulant matrix is normal. -/
theorem hasCirculantSymmetry_of_isZPeriodic {n : ℕ} (hn : 0 < n) {f : ℤ → ℂ}
    (hf : IsZPeriodic n f) :
    HasCirculantSymmetry n f := by
  intro i j
  refine Finset.sum_bij (fun k _ ↦ ⟨(n + (i : ℕ) + (j : ℕ) - (k : ℕ)) % n,
    Nat.mod_lt _ hn⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k₁ _ k₂ _ heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have h1 : (((n + (i : ℕ) + (j : ℕ) - (k₁ : ℕ)) % n : ℕ) : ℤ) ≡
        ((n + (i : ℕ) + (j : ℕ) - (k₁ : ℕ) : ℕ) : ℤ) [ZMOD n] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
    have h2 : (((n + (i : ℕ) + (j : ℕ) - (k₂ : ℕ)) % n : ℕ) : ℤ) ≡
        ((n + (i : ℕ) + (j : ℕ) - (k₂ : ℕ) : ℕ) : ℤ) [ZMOD n] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
    have h3 : ((n + (i : ℕ) + (j : ℕ) - (k₁ : ℕ) : ℕ) : ℤ) ≡
        ((n + (i : ℕ) + (j : ℕ) - (k₂ : ℕ) : ℕ) : ℤ) [ZMOD n] := by
      refine h1.symm.trans ?_
      rw [hval]
      exact h2
    have h4 : ((k₁ : ℕ) : ℤ) ≡ ((k₂ : ℕ) : ℤ) [ZMOD n] := by
      have hsub1 : ((n + (i : ℕ) + (j : ℕ) - (k₁ : ℕ) : ℕ) : ℤ) =
          (n : ℤ) + (i : ℤ) + (j : ℤ) - (k₁ : ℤ) := by omega
      have hsub2 : ((n + (i : ℕ) + (j : ℕ) - (k₂ : ℕ) : ℕ) : ℤ) =
          (n : ℤ) + (i : ℤ) + (j : ℤ) - (k₂ : ℤ) := by omega
      rw [hsub1, hsub2] at h3
      have hneg := h3.neg
      have hadd := Int.ModEq.add (rfl : (n : ℤ) + (i : ℤ) + (j : ℤ) ≡ _ [ZMOD n]) hneg
      convert hadd using 1 <;> ring
    exact Fin.ext ((Int.natCast_modEq_iff.mp h4).eq_of_lt_of_lt k₁.2 k₂.2)
  · intro r _
    refine ⟨⟨(n + (i : ℕ) + (j : ℕ) - (r : ℕ)) % n, Nat.mod_lt _ hn⟩, Finset.mem_univ _, ?_⟩
    ext
    dsimp only
    have hlt1 : (n + (i : ℕ) + (j : ℕ) - (r : ℕ)) % n < n := Nat.mod_lt _ hn
    have h1 : (((n + (i : ℕ) + (j : ℕ) - (r : ℕ)) % n : ℕ) : ℤ) ≡
        ((n + (i : ℕ) + (j : ℕ) - (r : ℕ) : ℕ) : ℤ) [ZMOD n] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
    have h2 : ((n + (i : ℕ) + (j : ℕ) - (n + (i : ℕ) + (j : ℕ) - (r : ℕ)) % n : ℕ) : ℤ) ≡
        (r : ℤ) [ZMOD n] := by
      have hsub1 : ((n + (i : ℕ) + (j : ℕ) - (n + (i : ℕ) + (j : ℕ) - (r : ℕ)) % n : ℕ) : ℤ) =
          (n : ℤ) + (i : ℤ) + (j : ℤ) -
            (((n + (i : ℕ) + (j : ℕ) - (r : ℕ)) % n : ℕ) : ℤ) := by omega
      have hsub2 : ((n + (i : ℕ) + (j : ℕ) - (r : ℕ) : ℕ) : ℤ) =
          (n : ℤ) + (i : ℤ) + (j : ℤ) - (r : ℤ) := by omega
      rw [hsub1]
      have h3 := Int.ModEq.sub (rfl : (n : ℤ) + (i : ℤ) + (j : ℤ) ≡ _ [ZMOD n]) h1
      rw [hsub2] at h3
      convert h3 using 1
      ring
    have hmod := Int.natCast_modEq_iff.mp h2
    exact Eq.trans hmod (Nat.mod_eq_of_lt r.2)
  · intro k _
    set r := (n + (i : ℕ) + (j : ℕ) - (k : ℕ)) % n
    have hr_mod : (r : ℤ) ≡ (n : ℤ) + (i : ℤ) + (j : ℤ) - (k : ℤ) [ZMOD n] := by
      have h1 : (r : ℤ) ≡ ((n + (i : ℕ) + (j : ℕ) - (k : ℕ) : ℕ) : ℤ) [ZMOD n] :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
      have hsub : ((n + (i : ℕ) + (j : ℕ) - (k : ℕ) : ℕ) : ℤ) =
          (n : ℤ) + (i : ℤ) + (j : ℤ) - (k : ℤ) := by omega
      rwa [hsub] at h1
    have h1 : ((i : ℤ) - (k : ℤ)) ≡ ((r : ℤ) - (j : ℤ)) [ZMOD n] := by
      have hsub := Int.ModEq.sub hr_mod (rfl : (j : ℤ) ≡ (j : ℤ) [ZMOD n])
      refine (hsub.trans ?_).symm
      rw [Int.modEq_iff_dvd]
      exact ⟨-1, by ring⟩
    have h2 : ((j : ℤ) - (k : ℤ)) ≡ ((r : ℤ) - (i : ℤ)) [ZMOD n] := by
      have hsub := Int.ModEq.sub hr_mod (rfl : (i : ℤ) ≡ (i : ℤ) [ZMOD n])
      refine (hsub.trans ?_).symm
      rw [Int.modEq_iff_dvd]
      exact ⟨-1, by ring⟩
    rw [hf _ _ h1, hf _ _ h2, mul_comm]

/-- Condition (iii) is equivalent to normality $M M^* = M^* M$ of `circulantFromFn n f`. -/
theorem isStarNormal_circulantFromFn_iff (n : ℕ) (f : ℤ → ℂ) :
    (circulantFromFn n f) * star (circulantFromFn n f) =
      star (circulantFromFn n f) * (circulantFromFn n f) ↔ HasCirculantSymmetry n f := by
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) j
    simpa [circulantFromFn, Matrix.mul_apply, Matrix.star_apply] using hij
  · intro h
    ext i j
    simpa [circulantFromFn, Matrix.mul_apply, Matrix.star_apply] using h i j

/-- Sufficient condition for Condition (iii) (`main.tex` line 137): if $f(k) = \overline{f(-k)}$
for all $k \in \mathbb{Z}$, then `HasCirculantSymmetry n f` holds. -/
theorem hasCirculantSymmetry_of_conj_neg {n : ℕ} {f : ℤ → ℂ}
    (h : ∀ k : ℤ, f k = star (f (-k))) :
    HasCirculantSymmetry n f := by
  intro i j
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : f ((i : ℤ) - (k : ℤ)) = star (f ((k : ℤ) - (i : ℤ))) := by
    have hneg : -((i : ℤ) - (k : ℤ)) = (k : ℤ) - (i : ℤ) := by ring
    rw [h ((i : ℤ) - (k : ℤ)), hneg]
  have h2 : star (f ((j : ℤ) - (k : ℤ))) = f ((k : ℤ) - (j : ℤ)) := by
    have hneg : -((j : ℤ) - (k : ℤ)) = (k : ℤ) - (j : ℤ) := by ring
    rw [h ((j : ℤ) - (k : ℤ)), hneg, star_star]
  rw [h1, h2]

/-- The $i$-th Fourier eigenvalue $\lambda_i(M) = \sum_{k=0}^{n-1} f(k) \zeta^{-k i}$
(Equation `\eqref{eqn:eigen}`). -/
@[expose]
noncomputable def circulantFnEigenvalue (n : ℕ) (f : ℤ → ℂ) (ζ : ℂ) (i : ℤ) : ℂ :=
  ∑ k : Fin n, f (k : ℤ) * ζ ^ (-((k : ℤ) * i))

/-- Periodicity of the Fourier eigenvalues $\lambda_i(M)$ in the index $i$ modulo $n$. -/
theorem circulantFnEigenvalue_modEq {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (f : ℤ → ℂ) {i j : ℤ} (hij : i ≡ j [ZMOD (n : ℤ)]) :
    circulantFnEigenvalue n f ζ i = circulantFnEigenvalue n f ζ j := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine zpow_eq_zpow_of_modEq hζ hn ?_
  exact (hij.mul_left (k : ℤ)).neg

/-- Normalized Fourier matrix $U_{k, i} = n^{-1/2} \zeta^{k i}$ (0-indexed; orthonormal columns
form the Fourier basis of $\mathbb{C}^n$). -/
@[expose]
noncomputable def normalizedFourierMatrix {n : ℕ} (ζ : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k i : Fin n ↦ (((n : ℝ).sqrt : ℂ)⁻¹) * ζ ^ ((k : ℕ) * (i : ℕ))

/-- `normalizedFourierMatrix ζ` is the $n^{-1/2}$-rescaling of the transposed Vandermonde matrix
`(Matrix.vandermonde (fun j : Fin n ↦ ζ ^ (j : ℕ)))ᵀ`. -/
theorem normalizedFourierMatrix_eq_smul_transpose_vandermonde {n : ℕ} (ζ : ℂ) :
    normalizedFourierMatrix (n := n) ζ =
      (((n : ℝ).sqrt : ℂ)⁻¹) • (Matrix.vandermonde (fun j : Fin n ↦ ζ ^ (j : ℕ)))ᵀ := by
  ext k i
  simp [normalizedFourierMatrix, Matrix.vandermonde_apply, smul_eq_mul, ← pow_mul, mul_comm]

/-- Equation `\eqref{eqn:eigenVector}`: each normalized Fourier column
$v_i = n^{-1/2} (\zeta^{0 \cdot i}, \zeta^{1 \cdot i}, \dots, \zeta^{(n - 1) i})'$ is an
eigenvector of `circulantFromFn n f` with eigenvalue `circulantFnEigenvalue n f ζ i`. -/
theorem circulantFromFn_mulVec_normalizedFourierCol {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {f : ℤ → ℂ} (hf : IsZPeriodic n f) (i : Fin n) :
    circulantFromFn n f *ᵥ (fun j : Fin n ↦ normalizedFourierMatrix ζ j i) =
      circulantFnEigenvalue n f ζ (i : ℤ) • (fun k : Fin n ↦ normalizedFourierMatrix ζ k i) := by
  have : NeZero n := ⟨hn.ne'⟩
  ext k
  simp only [Matrix.mulVec, dotProduct, circulantFromFn_apply, normalizedFourierMatrix,
    Matrix.of_apply, Pi.smul_apply, smul_eq_mul, circulantFnEigenvalue, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subLeft k) _ _ fun j ↦ ?_
  simp only [Equiv.subLeft_apply]
  have hr_mod : (((k - j : Fin n) : ℕ) : ℤ) ≡ (k : ℤ) - (j : ℤ) [ZMOD (n : ℤ)] := by
    rw [Fin.val_sub]
    have h1 : (((n - (j : ℕ) + (k : ℕ)) % n : ℕ) : ℤ) ≡
        ((n - (j : ℕ) + (k : ℕ) : ℕ) : ℤ) [ZMOD (n : ℤ)] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
    have hsub : ((n - (j : ℕ) + (k : ℕ) : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) + (k : ℤ) := by omega
    rw [hsub] at h1
    refine h1.trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  have hf_eq : f ((k : ℤ) - (j : ℤ)) = f (((k - j : Fin n) : ℕ) : ℤ) :=
    hf _ _ hr_mod.symm
  have hj_mod : ((j : ℕ) : ℤ) ≡ (k : ℤ) - (((k - j : Fin n) : ℕ) : ℤ) [ZMOD (n : ℤ)] := by
    have hsub := Int.ModEq.sub (rfl : (k : ℤ) ≡ (k : ℤ) [ZMOD (n : ℤ)]) hr_mod
    have heq : (k : ℤ) - ((k : ℤ) - (j : ℤ)) = (j : ℤ) := by ring
    rw [heq] at hsub
    exact hsub.symm
  have hz_eq : ζ ^ ((j : ℕ) * (i : ℕ)) =
      ζ ^ (-((((k - j : Fin n) : ℕ) : ℤ) * (i : ℤ))) * ζ ^ ((k : ℕ) * (i : ℕ)) := by
    have hz0 : ζ ≠ 0 := hζ.ne_zero hn.ne'
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hz0]
    refine zpow_eq_zpow_of_modEq hζ hn ?_
    have hmul := hj_mod.mul_right (i : ℤ)
    convert hmul using 1 <;> [push_cast; push_cast] <;> ring
  rw [hf_eq, hz_eq]
  ring

/-- Squared modulus of a primitive $n$-th root of unity ($n > 0$) equals $1$. -/
theorem normSq_eq_one_of_isPrimitiveRoot {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    Complex.normSq ζ = 1 := by
  have hpow : Complex.normSq ζ ^ n = 1 := by
    rw [← map_pow, hζ.pow_eq_one, Complex.normSq_one]
  exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg ζ) hn.ne').mp hpow

/-- Complex conjugation on powers of a primitive $n$-th root of unity negates the exponent. -/
theorem conj_pow_eq_zpow_neg {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (m : ℕ) :
    (starRingEnd ℂ) (ζ ^ m) = ζ ^ (-(m : ℤ)) := by
  rw [map_pow, zpow_neg, zpow_natCast, ← inv_pow]
  congr 1
  have hnorm : Complex.normSq ζ = 1 := normSq_eq_one_of_isPrimitiveRoot hn hζ
  have hmul : (starRingEnd ℂ) ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, hnorm, Complex.ofReal_one]
  exact eq_inv_of_mul_eq_one_left hmul

/-- For a primitive $n$-th root of unity $\zeta$, `normalizedFourierMatrix ζ` is unitary. -/
@[expose]
noncomputable def normalizedFourierUnitary {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨normalizedFourierMatrix ζ, by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, normalizedFourierMatrix, Matrix.of_apply,
      Matrix.one_apply]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hsqrt_sq : ((n : ℝ).sqrt : ℂ) * ((n : ℝ).sqrt : ℂ) = (n : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hn_pos.le, Complex.ofReal_natCast]
    have hterm : ∀ k : Fin n,
        star (((n : ℝ).sqrt : ℂ)⁻¹ * ζ ^ ((k : ℕ) * (i : ℕ))) *
          (((n : ℝ).sqrt : ℂ)⁻¹ * ζ ^ ((k : ℕ) * (j : ℕ))) =
        (n : ℂ)⁻¹ * (ζ ^ ((j : ℤ) - (i : ℤ))) ^ (k : ℕ) := by
      intro k
      rw [star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
        conj_pow_eq_zpow_neg (NeZero.pos n) hζ, ← zpow_natCast, ← zpow_natCast, ← zpow_mul]
      have hexp : (-(((k : ℕ) * (i : ℕ) : ℕ) : ℤ)) + (((k : ℕ) * (j : ℕ) : ℕ) : ℤ) =
          ((j : ℤ) - (i : ℤ)) * (k : ℕ) := by
        push_cast; ring
      calc
        (ζ ^ (-(((k : ℕ) * (i : ℕ) : ℕ) : ℤ)) * ((n : ℝ).sqrt : ℂ)⁻¹) *
            (((n : ℝ).sqrt : ℂ)⁻¹ * ζ ^ (((k : ℕ) * (j : ℕ) : ℕ) : ℤ)) =
          (((n : ℝ).sqrt : ℂ) * ((n : ℝ).sqrt : ℂ))⁻¹ *
            (ζ ^ (-(((k : ℕ) * (i : ℕ) : ℕ) : ℤ)) * ζ ^ (((k : ℕ) * (j : ℕ) : ℕ) : ℤ)) := by
          ring
        _ = (n : ℂ)⁻¹ * ζ ^ (((j : ℤ) - (i : ℤ)) * (k : ℕ)) := by
          rw [hsqrt_sq, ← zpow_add₀ (hζ.ne_zero (NeZero.ne n)), hexp]
    rw [Fintype.sum_congr _ _ hterm, ← Finset.mul_sum]
    split_ifs with hij
    · subst hij
      simp only [sub_self, zpow_zero, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))
    · have hne1 : ζ ^ ((j : ℤ) - (i : ℤ)) ≠ 1 := by
        intro h1
        have hdvd := (hζ.zpow_eq_one_iff_dvd _).mp h1
        obtain ⟨q, hq⟩ := hdvd
        rcases q with (_ | _ | q) | q <;> try rw [Int.ofNat_eq_natCast] at hq
        · omega
        · omega
        · push_cast at hq
          have : 2 * (n : ℤ) ≤ (n : ℤ) * ((q : ℤ) + 1 + 1) := by nlinarith [NeZero.pos n]
          omega
        · have hneg : Int.negSucc q = -((q : ℤ) + 1) := Int.negSucc_eq q
          rw [hneg] at hq
          have : (n : ℤ) * -((q : ℤ) + 1) ≤ -(n : ℤ) := by nlinarith [NeZero.pos n]
          omega
      have hgeom : ∑ k : Fin n, (ζ ^ ((j : ℤ) - (i : ℤ))) ^ (k : ℕ) = 0 := by
        rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hne1, ← zpow_natCast, ← zpow_mul,
          mul_comm, zpow_mul, hζ.zpow_eq_one, one_zpow, sub_self, zero_div]
      rw [hgeom, mul_zero]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, normalizedFourierMatrix, Matrix.of_apply,
      Matrix.one_apply]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hsqrt_sq : ((n : ℝ).sqrt : ℂ) * ((n : ℝ).sqrt : ℂ) = (n : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hn_pos.le, Complex.ofReal_natCast]
    have hterm : ∀ k : Fin n,
        (((n : ℝ).sqrt : ℂ)⁻¹ * ζ ^ ((i : ℕ) * (k : ℕ))) *
          star (((n : ℝ).sqrt : ℂ)⁻¹ * ζ ^ ((j : ℕ) * (k : ℕ))) =
        (n : ℂ)⁻¹ * (ζ ^ ((i : ℤ) - (j : ℤ))) ^ (k : ℕ) := by
      intro k
      rw [star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
        conj_pow_eq_zpow_neg (NeZero.pos n) hζ, ← zpow_natCast, ← zpow_natCast, ← zpow_mul]
      have hexp : (((i : ℕ) * (k : ℕ) : ℕ) : ℤ) + (-(((j : ℕ) * (k : ℕ) : ℕ) : ℤ)) =
          ((i : ℤ) - (j : ℤ)) * (k : ℕ) := by
        push_cast; ring
      calc
        (((n : ℝ).sqrt : ℂ)⁻¹ * ζ ^ (((i : ℕ) * (k : ℕ) : ℕ) : ℤ)) *
            (ζ ^ (-(((j : ℕ) * (k : ℕ) : ℕ) : ℤ)) * ((n : ℝ).sqrt : ℂ)⁻¹) =
          (((n : ℝ).sqrt : ℂ) * ((n : ℝ).sqrt : ℂ))⁻¹ *
            (ζ ^ (((i : ℕ) * (k : ℕ) : ℕ) : ℤ) * ζ ^ (-(((j : ℕ) * (k : ℕ) : ℕ) : ℤ))) := by
          ring
        _ = (n : ℂ)⁻¹ * ζ ^ (((i : ℤ) - (j : ℤ)) * (k : ℕ)) := by
          rw [hsqrt_sq, ← zpow_add₀ (hζ.ne_zero (NeZero.ne n)), hexp]
    rw [Fintype.sum_congr _ _ hterm, ← Finset.mul_sum]
    split_ifs with hij
    · subst hij
      simp only [sub_self, zpow_zero, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))
    · have hne1 : ζ ^ ((i : ℤ) - (j : ℤ)) ≠ 1 := by
        intro h1
        have hdvd := (hζ.zpow_eq_one_iff_dvd _).mp h1
        obtain ⟨q, hq⟩ := hdvd
        rcases q with (_ | _ | q) | q <;> try rw [Int.ofNat_eq_natCast] at hq
        · omega
        · omega
        · push_cast at hq
          have : 2 * (n : ℤ) ≤ (n : ℤ) * ((q : ℤ) + 1 + 1) := by nlinarith [NeZero.pos n]
          omega
        · have hneg : Int.negSucc q = -((q : ℤ) + 1) := Int.negSucc_eq q
          rw [hneg] at hq
          have : (n : ℤ) * -((q : ℤ) + 1) ≤ -(n : ℤ) := by nlinarith [NeZero.pos n]
          omega
      have hgeom : ∑ k : Fin n, (ζ ^ ((i : ℤ) - (j : ℤ))) ^ (k : ℕ) = 0 := by
        rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hne1, ← zpow_natCast, ← zpow_mul,
          mul_comm, zpow_mul, hζ.zpow_eq_one, one_zpow, sub_self, zero_div]
      rw [hgeom, mul_zero]⟩

/-- The underlying matrix of `normalizedFourierUnitary hζ` is `normalizedFourierMatrix ζ`. -/
@[simp]
theorem normalizedFourierUnitary_val {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    (normalizedFourierUnitary hζ).val = normalizedFourierMatrix ζ :=
  rfl

/-- Unitary diagonalization of `circulantFromFn n f` by `normalizedFourierUnitary hζ`
(Equation `\eqref{eqn:eigenVector}`). -/
theorem circulantFromFn_eq_unitary_diagonal {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {f : ℤ → ℂ} (hf : IsZPeriodic n f) :
    circulantFromFn n f =
      (normalizedFourierUnitary hζ).val *
        Matrix.diagonal (fun i : Fin n ↦ circulantFnEigenvalue n f ζ (i : ℤ)) *
        star (normalizedFourierUnitary hζ).val := by
  have hmul : circulantFromFn n f * (normalizedFourierUnitary hζ).val =
      (normalizedFourierUnitary hζ).val *
        Matrix.diagonal (fun i : Fin n ↦ circulantFnEigenvalue n f ζ (i : ℤ)) := by
    ext k i
    rw [Matrix.mul_diagonal, normalizedFourierUnitary_val]
    have hmv := congrFun
      (circulantFromFn_mulVec_normalizedFourierCol (NeZero.pos n) hζ hf i) k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, circulantFromFn_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm] using hmv
  have hU1 : (normalizedFourierUnitary hζ).val * star (normalizedFourierUnitary hζ).val = 1 :=
    Unitary.coe_mul_star_self (normalizedFourierUnitary hζ)
  calc
    circulantFromFn n f =
        circulantFromFn n f *
          ((normalizedFourierUnitary hζ).val * star (normalizedFourierUnitary hζ).val) := by
      rw [hU1, Matrix.mul_one]
    _ = (circulantFromFn n f * (normalizedFourierUnitary hζ).val) *
          star (normalizedFourierUnitary hζ).val := by
      rw [Matrix.mul_assoc]
    _ = (normalizedFourierUnitary hζ).val *
          Matrix.diagonal (fun i : Fin n ↦ circulantFnEigenvalue n f ζ (i : ℤ)) *
          star (normalizedFourierUnitary hζ).val := by
      rw [hmul]

/-- Theorem `\label{thm:det}` (`\eqref{eqn:minor}`, Determinants of Minors of Circulant Matrices):
for $n = m + 1 \ge 1$, a primitive $n$-th root of unity $\zeta \in \mathbb{C}$, an $n$-periodic
function $f : \mathbb{Z} \to \mathbb{C}$ with $\lambda_s(M) = 0$ (Condition (iii) holds
automatically for every $n$-periodic function by `hasCirculantSymmetry_of_isZPeriodic`), and any
$j \in \{0, \ldots, m\}$, the $(j, j)$-principal minor $M_j$ of $M = (f(i - j))$ satisfies
$$\det M_j = \frac{1}{n} \prod_{i \neq s} \lambda_i(M),$$
proved by applying the eigenvector-eigenvalue identity (`eigenvector_eigenvalue_identity`). -/
theorem det_principalMinor_circulant {m : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (m + 1)) {f : ℤ → ℂ} (hf_per : IsZPeriodic (m + 1) f)
    {s : Fin (m + 1)}
    (hzero : circulantFnEigenvalue (m + 1) f ζ (s : ℤ) = 0) (j : Fin (m + 1)) :
    (principalMinor (circulantFromFn (m + 1) f) j).det =
      ((m + 1 : ℂ))⁻¹ *
        ∏ i : Fin m, circulantFnEigenvalue (m + 1) f ζ ((s.succAbove i : Fin (m + 1)) : ℤ) := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := circulantFromFn (m + 1) f
  let Mj : Matrix (Fin m) (Fin m) ℂ := principalMinor M j
  have hsplits : Mj.charpoly.Splits := IsAlgClosed.splits Mj.charpoly
  have hcard : Mj.charpoly.roots.toList.length = m := by
    rw [Multiset.length_toList, ← hsplits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  let lamMinor : Fin m → ℂ := fun k ↦ Mj.charpoly.roots.toList[k.1]'(by rw [hcard]; exact k.2)
  have hcharMinor : Mj.charpoly = ∏ k : Fin m, (Polynomial.X - Polynomial.C (lamMinor k)) := by
    rw [hsplits.eq_prod_roots_of_monic (Matrix.charpoly_monic Mj)]
    conv_lhs => rw [← Multiset.coe_toList Mj.charpoly.roots]
    rw [Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
    refine congrArg List.prod (List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_)
    · simp [hcard]
    · simp [lamMinor]
  have heig := eigenvector_eigenvalue_identity M (normalizedFourierUnitary hζ)
    (fun i : Fin (m + 1) ↦ circulantFnEigenvalue (m + 1) f ζ (i : ℤ))
    (circulantFromFn_eq_unitary_diagonal hζ hf_per) j lamMinor hcharMinor s
  have hnorm : (Complex.normSq ((normalizedFourierUnitary hζ).val j s) : ℂ) = ((m + 1 : ℂ))⁻¹ := by
    have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hζ_norm : Complex.normSq ζ = 1 := normSq_eq_one_of_isPrimitiveRoot (by omega) hζ
    have hnorm_entry : Complex.normSq
        ((((m + 1 : ℕ) : ℝ).sqrt : ℂ)⁻¹ * ζ ^ ((j : ℕ) * (s : ℕ))) =
        (((m + 1 : ℕ) : ℝ))⁻¹ := by
      rw [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal,
        Real.mul_self_sqrt hn_pos.le, map_pow, hζ_norm, one_pow, mul_one]
    have hcast : ((Complex.normSq
        ((((m + 1 : ℕ) : ℝ).sqrt : ℂ)⁻¹ * ζ ^ ((j : ℕ) * (s : ℕ)))) : ℂ) = ((m + 1 : ℂ))⁻¹ := by
      rw [hnorm_entry]
      push_cast
      rfl
    simpa [normalizedFourierUnitary, normalizedFourierMatrix] using hcast
  have hLHS_rew : (Complex.normSq ((normalizedFourierUnitary hζ).val j s) : ℂ) *
      ∏ k : Fin m, (circulantFnEigenvalue (m + 1) f ζ (s : ℤ) -
        circulantFnEigenvalue (m + 1) f ζ ((s.succAbove k : Fin (m + 1)) : ℤ)) =
      (-1 : ℂ) ^ m * (((m + 1 : ℂ))⁻¹ *
        ∏ i : Fin m, circulantFnEigenvalue (m + 1) f ζ ((s.succAbove i : Fin (m + 1)) : ℤ)) := by
    rw [hnorm, hzero]
    have hprod_neg : (∏ k : Fin m, (0 -
        circulantFnEigenvalue (m + 1) f ζ ((s.succAbove k : Fin (m + 1)) : ℤ))) =
        (-1 : ℂ) ^ m *
          ∏ i : Fin m, circulantFnEigenvalue (m + 1) f ζ ((s.succAbove i : Fin (m + 1)) : ℤ) := by
      have hterm : ∀ k : Fin m,
          (0 - circulantFnEigenvalue (m + 1) f ζ ((s.succAbove k : Fin (m + 1)) : ℤ)) =
            (-1 : ℂ) * circulantFnEigenvalue (m + 1) f ζ ((s.succAbove k : Fin (m + 1)) : ℤ) := by
        intro k; ring
      rw [Finset.prod_congr rfl fun k _ ↦ hterm k, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [hprod_neg]
    ring
  have hRHS_rew : (∏ k : Fin m, (circulantFnEigenvalue (m + 1) f ζ (s : ℤ) - lamMinor k)) =
      (-1 : ℂ) ^ m * Mj.det := by
    rw [hzero]
    have heval0 : (∏ k : Fin m, ((0 : ℂ) - lamMinor k)) = Mj.charpoly.eval 0 := by
      rw [hcharMinor, Polynomial.eval_prod]
      simp
    have hchar_det : Mj.charpoly.eval 0 = (-1 : ℂ) ^ m * Mj.det := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin,
        ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    exact heval0.trans hchar_det
  rw [hLHS_rew, hRHS_rew] at heig
  exact (mul_left_cancel₀ (pow_ne_zero m (by norm_num : (-1 : ℂ) ≠ 0)) heig).symm

/-- 1-based (`Finset.Icc 1 n`) form of Theorem `\label{thm:det}` (`\eqref{eqn:minor}`):
for $n > 1$, a primitive $n$-th root of unity $\zeta \in \mathbb{C}$, an $n$-periodic function
$f : \mathbb{Z} \to \mathbb{C}$ with $\lambda_s(M) = 0$ for some $s \in \{1, \ldots, n\}$, and any
$j \in \{1, \ldots, n\}$, the $(j, j)$-principal minor $M_j$ satisfies
$$\det M_j = \frac{1}{n} \prod_{i \in \{1, \ldots, n\} \setminus \{s\}} \lambda_i(M).$$ -/
theorem det_principalMinor_circulant_Icc {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {f : ℤ → ℂ} (hf_per : IsZPeriodic n f)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 n)
    (hzero : circulantFnEigenvalue n f ζ (s : ℤ) = 0)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    (Matrix.of fun a b : ((Finset.Icc 1 n).erase j) ↦ f ((a.1 : ℤ) - (b.1 : ℤ))).det =
      (n : ℂ)⁻¹ * ∏ i ∈ (Finset.Icc 1 n).erase s, circulantFnEigenvalue n f ζ (i : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hs_mem : 1 ≤ s ∧ s ≤ m + 1 := Finset.mem_Icc.mp hs
  have hj_mem : 1 ≤ j ∧ j ≤ m + 1 := Finset.mem_Icc.mp hj
  let j₀ : Fin (m + 1) := ⟨j - 1, by omega⟩
  let s₀ : Fin (m + 1) := ⟨s % (m + 1), Nat.mod_lt _ (by omega)⟩
  have hs₀_mod : ((s₀ : Fin (m + 1)) : ℤ) ≡ (s : ℤ) [ZMOD ((m + 1 : ℕ) : ℤ)] := by
    change ((s % (m + 1) : ℕ) : ℤ) ≡ (s : ℤ) [ZMOD ((m + 1 : ℕ) : ℤ)]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  have hzero' : circulantFnEigenvalue (m + 1) f ζ (s₀ : ℤ) = 0 := by
    rw [circulantFnEigenvalue_modEq (by omega) hζ f hs₀_mod, hzero]
  have hdet_fin := det_principalMinor_circulant hζ hf_per hzero' j₀
  let eFun : Fin m → ((Finset.Icc 1 (m + 1)).erase j) := fun k ↦
    ⟨(j₀.succAbove k : ℕ) + 1, Finset.mem_erase.mpr ⟨by
      have hne : j₀.succAbove k ≠ j₀ := Fin.succAbove_ne j₀ k
      intro heq
      apply hne
      ext
      change (j₀.succAbove k : ℕ) = j - 1
      omega,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  have he_inj : Function.Injective eFun := by
    intro a b hab
    have hval : (j₀.succAbove a : ℕ) = (j₀.succAbove b : ℕ) := by
      have := congrArg (fun x : ((Finset.Icc 1 (m + 1)).erase j) ↦ x.1) hab
      dsimp only [eFun] at this
      omega
    exact Fin.succAbove_right_injective (Fin.ext hval)
  have hcard : Fintype.card (Fin m) = Fintype.card ((Finset.Icc 1 (m + 1)).erase j) := by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem hj, Nat.card_Icc]
    omega
  let e : Fin m ≃ ((Finset.Icc 1 (m + 1)).erase j) :=
    Equiv.ofBijective eFun ((Fintype.bijective_iff_injective_and_card eFun).mpr ⟨he_inj, hcard⟩)
  let M₁ : Matrix ((Finset.Icc 1 (m + 1)).erase j) ((Finset.Icc 1 (m + 1)).erase j) ℂ :=
    Matrix.of fun a b ↦ f ((a.1 : ℤ) - (b.1 : ℤ))
  have hsub : M₁.submatrix e e = principalMinor (circulantFromFn (m + 1) f) j₀ := by
    ext a b
    simp only [M₁, Matrix.submatrix_apply, Matrix.of_apply, principalMinor_apply,
      circulantFromFn_apply]
    change f ((((eFun a).1 : ℕ) : ℤ) - (((eFun b).1 : ℕ) : ℤ)) =
      f (((j₀.succAbove a : Fin (m + 1)) : ℤ) - ((j₀.succAbove b : Fin (m + 1)) : ℤ))
    have ha : (((eFun a).1 : ℕ) : ℤ) = ((j₀.succAbove a : Fin (m + 1)) : ℤ) + 1 := by
      simp [eFun]
    have hb : (((eFun b).1 : ℕ) : ℤ) = ((j₀.succAbove b : Fin (m + 1)) : ℤ) + 1 := by
      simp [eFun]
    rw [ha, hb]
    congr 1
    ring
  have hdet_eq : M₁.det = (principalMinor (circulantFromFn (m + 1) f) j₀).det := by
    rw [← Matrix.det_submatrix_equiv_self e M₁, hsub]
  have hprod_eq :
      (∏ i : Fin m, circulantFnEigenvalue (m + 1) f ζ ((s₀.succAbove i : Fin (m + 1)) : ℤ)) =
        ∏ i ∈ (Finset.Icc 1 (m + 1)).erase s,
          circulantFnEigenvalue (m + 1) f ζ (i : ℤ) := by
    refine Finset.prod_bij
      (fun i _ ↦ if (s₀.succAbove i : ℕ) = 0 then m + 1 else (s₀.succAbove i : ℕ))
      ?_ ?_ ?_ ?_
    · intro i _
      have hne : s₀.succAbove i ≠ s₀ := Fin.succAbove_ne s₀ i
      simp only [Finset.mem_erase, Finset.mem_Icc]
      split_ifs with h0
      · refine ⟨?_, by omega, by omega⟩
        intro hs_eq
        apply hne
        have hs0_val : (s₀ : ℕ) = 0 := by
          change s % (m + 1) = 0
          rw [← hs_eq, Nat.mod_self]
        exact Fin.ext (h0.trans hs0_val.symm)
      · refine ⟨?_, by omega, by omega⟩
        intro hs_eq
        apply hne
        have hlt : (s₀.succAbove i : ℕ) < m + 1 := (s₀.succAbove i).2
        have hs0_val : (s₀ : ℕ) = (s₀.succAbove i : ℕ) := by
          change s % (m + 1) = (s₀.succAbove i : ℕ)
          rw [← hs_eq, Nat.mod_eq_of_lt hlt]
        exact Fin.ext hs0_val.symm
    · intro i₁ _ i₂ _ heq
      have hval : (s₀.succAbove i₁ : ℕ) = (s₀.succAbove i₂ : ℕ) := by
        split_ifs at heq with h1 h2 <;> omega
      exact Fin.succAbove_right_injective (Fin.ext hval)
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_Icc] at hi
      let x : Fin (m + 1) := ⟨i % (m + 1), Nat.mod_lt _ (by omega)⟩
      have hx_ne : x ≠ s₀ := by
        intro heq
        have hmod : i % (m + 1) = s % (m + 1) := congrArg Fin.val heq
        by_cases him : i = m + 1 <;> by_cases hsm : s = m + 1
        · exact hi.1 (by omega)
        · rw [him, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        · rw [hsm, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
          exact hi.1 hmod
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hx_ne
      refine ⟨k, Finset.mem_univ k, ?_⟩
      rw [hk]
      by_cases him : i = m + 1
      · simp [x, him]
      · have himod : i % (m + 1) = i := Nat.mod_eq_of_lt (by omega)
        have hpos : i ≠ 0 := by omega
        simp [x, himod, hpos]
    · intro i _
      refine circulantFnEigenvalue_modEq (by omega) hζ f ?_
      split_ifs with h0
      · rw [h0]
        exact Int.modEq_iff_dvd.mpr ⟨1, by push_cast; ring⟩
      · rfl
  rw [hdet_eq, hdet_fin, hprod_eq]
  push_cast
  rfl

/-- Arbitrary-integer (`s : ℤ`) 1-based form of Theorem `\label{thm:det}` (`\eqref{eqn:minor}`):
for $n > 1$, a primitive $n$-th root of unity $\zeta \in \mathbb{C}$, an $n$-periodic function
$f : \mathbb{Z} \to \mathbb{C}$ with $\lambda_s(M) = 0$ for some $s \in \mathbb{Z}$, and any
$j \in \{1, \ldots, n\}$,
$$\det M_j = \frac{1}{n} \prod_{\substack{1 \le i \le n \\ n \nmid (i - s)}} \lambda_i(M).$$ -/
theorem det_principalMinor_circulant_of_int {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {f : ℤ → ℂ} (hf_per : IsZPeriodic n f)
    {s : ℤ} (hzero : circulantFnEigenvalue n f ζ s = 0)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    (Matrix.of fun a b : ((Finset.Icc 1 n).erase j) ↦ f ((a.1 : ℤ) - (b.1 : ℤ))).det =
      (n : ℂ)⁻¹ *
        ∏ i ∈ (Finset.Icc 1 n).filter (fun i : ℕ ↦ ¬ ((n : ℤ) ∣ ((i : ℤ) - s))),
          circulantFnEigenvalue n f ζ (i : ℤ) := by
  let r : ℕ := ((s - 1) % (n : ℤ)).toNat
  have hr_nonneg : 0 ≤ (s - 1) % (n : ℤ) := Int.emod_nonneg _ (by omega)
  have hr_lt : (s - 1) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hr_cast : (r : ℤ) = (s - 1) % (n : ℤ) := Int.toNat_of_nonneg hr_nonneg
  let s₀ : ℕ := r + 1
  have hs₀_mem : s₀ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hs₀_mod : (s₀ : ℤ) ≡ s [ZMOD (n : ℤ)] := by
    have h1 : (r : ℤ) ≡ s - 1 [ZMOD (n : ℤ)] := by
      rw [hr_cast]
      exact Int.mod_modEq _ _
    have h2 := h1.add (rfl : (1 : ℤ) ≡ 1 [ZMOD (n : ℤ)])
    convert h2 using 1 <;> [simp [s₀]; ring]
  have hzero' : circulantFnEigenvalue n f ζ (s₀ : ℤ) = 0 := by
    rw [circulantFnEigenvalue_modEq (by omega) hζ f hs₀_mod, hzero]
  have hfilter :
      (Finset.Icc 1 n).filter (fun i : ℕ ↦ ¬ ((n : ℤ) ∣ ((i : ℤ) - s))) =
        (Finset.Icc 1 n).erase s₀ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]
    constructor
    · rintro ⟨hi, hndvd⟩
      refine ⟨?_, hi⟩
      rintro rfl
      apply hndvd
      exact Int.modEq_iff_dvd.mp hs₀_mod.symm
    · rintro ⟨hne, hi⟩
      refine ⟨hi, ?_⟩
      intro hdvd
      apply hne
      have himod : (i : ℤ) ≡ s₀ [ZMOD (n : ℤ)] :=
        (Int.modEq_iff_dvd.mpr hdvd).symm.trans hs₀_mod.symm
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp himod
      have hlo : (n : ℤ) * q ≤ (n : ℤ) - 1 := by omega
      have hhi : -((n : ℤ) - 1) ≤ (n : ℤ) * q := by omega
      have hq0 : q = 0 := by
        by_cases hq1 : 1 ≤ q
        · nlinarith
        · by_cases hq2 : q ≤ -1
          · nlinarith
          · omega
      rw [hq0, mul_zero] at hq
      omega
  rw [hfilter]
  exact det_principalMinor_circulant_Icc hn hζ hf_per hs₀_mem hzero' hj

private lemma isPrimitiveRoot_I_four : IsPrimitiveRoot Complex.I 4 := by
  rw [IsPrimitiveRoot.iff (by omega)]
  refine ⟨by norm_num [Complex.I_sq], fun l hl0 hl4 ↦ ?_⟩
  interval_cases l
  · intro h
    have h' := congrArg Complex.im h
    norm_num at h'
  · norm_num [Complex.I_sq]
  · rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Complex.I_sq, neg_one_mul]
    intro h
    have h' := congrArg Complex.im h
    norm_num at h'

/-- Unconditional non-degenerate joint-hypothesis witness for `det_principalMinor_circulant`
with $n = 4$, primitive $4$-th root $\zeta = i$, $s = 0$, $j = 0$, and non-zero minor
determinant $\det M_0 = 4$. -/
theorem det_principalMinor_circulant_witness :
    let f : ℤ → ℂ := fun k ↦
      match k % 4 with
      | 0 => 2
      | 1 => -1
      | 2 => 0
      | _ => -1
    IsPrimitiveRoot Complex.I 4 ∧
      IsZPeriodic 4 f ∧
      HasCirculantSymmetry 4 f ∧
      circulantFnEigenvalue 4 f Complex.I 0 = 0 ∧
      (principalMinor (circulantFromFn 4 f) 0).det = 4 ∧
      (principalMinor (circulantFromFn 4 f) 0).det ≠ 0 := by
  intro f
  have hζ : IsPrimitiveRoot Complex.I 4 := isPrimitiveRoot_I_four
  have hf_per : IsZPeriodic 4 f := by
    intro i j hij
    have heq : i % 4 = j % 4 := hij
    simp only [f, heq]
  have hsym : HasCirculantSymmetry 4 f := hasCirculantSymmetry_of_isZPeriodic (by omega) hf_per
  have hzero : circulantFnEigenvalue 4 f Complex.I 0 = 0 := by
    simp [circulantFnEigenvalue, Fin.sum_univ_four, f]
    norm_num
  have hdet : (principalMinor (circulantFromFn 4 f) 0).det = 4 := by
    simp only [principalMinor_apply, circulantFromFn_apply, Matrix.det_fin_three]
    simp [Fin.succAbove, f]
    norm_num
  exact ⟨hζ, hf_per, hsym, hzero, hdet, by rw [hdet]; norm_num⟩

/-- Counterexample showing primitivity of $\zeta$ cannot be omitted from Condition (ii) of
`det_principalMinor_circulant`: for $n = 4$, $\zeta = -1$ (a non-primitive $4$-th root of unity),
$s = 1$, and $4$-periodic $f$ with values $(1, 2, 1, 0)$, Conditions (i)–(iii) hold and
$\lambda_1(M) = 0$, yet $\det M_3 = 4 \neq 0 = \frac{1}{4}\prod_{i \neq 1} \lambda_i(M)$. -/
theorem circulant_minor_nonprimitive_counterexample :
    let f : ℤ → ℂ := fun k ↦
      match k % 4 with
      | 0 => 1
      | 1 => 2
      | 2 => 1
      | _ => 0
    (-1 : ℂ) ^ 4 = 1 ∧
      IsZPeriodic 4 f ∧
      HasCirculantSymmetry 4 f ∧
      circulantFnEigenvalue 4 f (-1) 1 = 0 ∧
      (principalMinor (circulantFromFn 4 f) 3).det ≠
        (4 : ℂ)⁻¹ * ∏ i : Fin 3,
          circulantFnEigenvalue 4 f (-1) (((1 : Fin 4).succAbove i : Fin 4) : ℤ) := by
  intro f
  have hf_per : IsZPeriodic 4 f := by
    intro i j hij
    have heq : i % 4 = j % 4 := hij
    simp only [f, heq]
  refine ⟨by norm_num, hf_per, hasCirculantSymmetry_of_isZPeriodic (by omega) hf_per, ?_, ?_⟩
  · simp [circulantFnEigenvalue, Fin.sum_univ_four, f]
    norm_num
  · have hdet : (principalMinor (circulantFromFn 4 f) 3).det = 4 := by
      simp only [principalMinor_apply, circulantFromFn_apply, Matrix.det_fin_three]
      simp [Fin.succAbove, f]
      norm_num
    have hrhs : (4 : ℂ)⁻¹ * ∏ i : Fin 3,
        circulantFnEigenvalue 4 f (-1) (((1 : Fin 4).succAbove i : Fin 4) : ℤ) = 0 := by
      simp [circulantFnEigenvalue, Fin.prod_univ_three, Fin.sum_univ_four, Fin.succAbove, f]
      norm_num
    rw [hdet, hrhs]
    norm_num

end CirculantMinors

end Papers.arxiv_2206_05021
