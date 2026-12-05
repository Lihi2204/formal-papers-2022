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
public import Mathlib.Combinatorics.Derangements.Basic
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2206_05021.RootSums

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Int.ModEq
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternative Proof of Sun's Derangement Identities via Integer Eigenvalues

This module formalizes Section 3 of Keqin Liu's note
(`arXiv:2206.05021v3`), proving both of Zhi-Wei Sun's root-of-unity derangement identities
without the eigenvector-eigenvalue identity by exhibiting similarity to block-triangular and
lower-triangular matrices with explicit integer eigenvalues in truncated Fourier bases.

## Main declarations

- `Papers.arxiv_2206_05021.sunMatrixA`, `Papers.arxiv_2206_05021.sunMatrixA_apply`,
  `Papers.arxiv_2206_05021.isHermitian_sunMatrixA`, `Papers.arxiv_2206_05021.sunMatrixA'`,
  `Papers.arxiv_2206_05021.sunMatrixA'_apply`, and
  `Papers.arxiv_2206_05021.isHermitian_sunMatrixA'`: the $(n - 1) \times (n - 1)$ Hermitian
  root-of-unity Cauchy-type matrices $A$ and $A'$ with entrywise `@[simp]` lemmas.
- `Papers.arxiv_2206_05021.diagFactorB`, `Papers.arxiv_2206_05021.diagFactorB_apply`,
  `Papers.arxiv_2206_05021.diagFactorB_root_eq_one`, `Papers.arxiv_2206_05021.scaledMatrixC`,
  `Papers.arxiv_2206_05021.scaledMatrixC_def`, `Papers.arxiv_2206_05021.scaledMatrixC'`, and
  `Papers.arxiv_2206_05021.scaledMatrixC'_def`: the diagonal scaling $B_s$, cyclotomic root
  verification `(1 - x)^n = 1` (`\eqref{eqn:simplePoly1}`), and products $C_s = A B_s$ and
  $C'_1 = A' B_1$ with `@[simp]` API lemmas.
- `Papers.arxiv_2206_05021.det_sunMatrixA_eq_sum_derangements`,
  `Papers.arxiv_2206_05021.det_diagFactorB_eq_natCast`, and
  `Papers.arxiv_2206_05021.det_scaledMatrixC_eq_mul_det`: derangement determinant expansion
  and determinant scaling $\det(C_s) = n \det(A)$ (`\eqref{eqn:keyEq}`).
- `Papers.arxiv_2206_05021.fourierTruncVec`, `Papers.arxiv_2206_05021.fourierTruncVec_apply`,
  `Papers.arxiv_2206_05021.fourierTruncVec_ne_zero`,
  `Papers.arxiv_2206_05021.sum_fourierTruncVec_eq_zero`,
  `Papers.arxiv_2206_05021.linearIndependent_fourierTruncVec_erase`, and
  `Papers.arxiv_2206_05021.fourierTruncBasis`: truncated Fourier vectors $u_s$ and the bases
  obtained by deleting any single vector (`\eqref{eqnn:FourierDep}`).
- `Papers.arxiv_2206_05021.scaledMatrixC_mulVec_fourierTruncVec`,
  `Papers.arxiv_2206_05021.hasEigenvalue_scaledMatrixC`,
  `Papers.arxiv_2206_05021.scaledMatrixC_one_mulVec_fourierTruncVec`,
  `Papers.arxiv_2206_05021.basisMatrixC1_block_entries`,
  `Papers.arxiv_2206_05021.charpoly_scaledMatrixC_one`,
  `Papers.arxiv_2206_05021.hasEigenvalue_scaledMatrixC_one`,
  `Papers.arxiv_2206_05021.det_scaledMatrixC_one`,
  `Papers.arxiv_2206_05021.scaledMatrixC'_mulVec_fourierTruncVec`,
  `Papers.arxiv_2206_05021.scaledMatrixC'_mulVec_fourierTruncVec_zero`,
  `Papers.arxiv_2206_05021.scaledMatrixC'_mulVec_fourierTruncVec_zero_ne_source`,
  `Papers.arxiv_2206_05021.scaledMatrixC'_zero_counterexample`,
  `Papers.arxiv_2206_05021.basisMatrixC'1_lowerTriangular_entries`,
  `Papers.arxiv_2206_05021.charpoly_scaledMatrixC'_one`,
  `Papers.arxiv_2206_05021.hasEigenvalue_scaledMatrixC'_one`, and
  `Papers.arxiv_2206_05021.det_scaledMatrixC'_one`: integer-eigenvalue action, explicit block
  and lower-triangular matrix representations in truncated Fourier bases, characteristic
  polynomials, explicit eigenvalue membership, and determinant evaluations of $C_s$, $C_1$, and
  $C'_1$ (`\eqref{eqn:C1}`).
- `Papers.arxiv_2206_05021.sun_identity_one`, `Papers.arxiv_2206_05021.sun_identity_two`, and
  `Papers.arxiv_2206_05021.sun_identities_nonvacuity_witness`: proofs of Sun's first and second
  trigonometric derangement identities (`\label{thm:1}`, `\eqref{eqn:odd1}` and `\label{thm:2}`,
  `\eqref{eqn:odd2}`) and non-vacuity witness.

## Source correspondence

- `main.tex` Section 3 (`\label{sec:integerEigen}`, lines 223–343), Equations `\eqref{eqn:keyEq}`,
  `\eqref{eqn:simplePoly1}`, `\eqref{eqn:keyEq1}`, `\eqref{eqn:C1}`, `\eqref{eqnn:FourierDep}`, and
  Theorems `\label{thm:1}` (`\eqref{eqn:odd1}`) and `\label{thm:2}` (`\eqref{eqn:odd2}`)
  (`arXiv:2206.05021v3`).

## Formalization notes

- In Section 3 (`main.tex:324`, `arXiv:2206.05021v3`), the formula for $C'_1 u_0$ is written as
  $(1 - n) u_1$. Expanding $C'_1 = A' B_1$ directly via Equation `\eqref{eqn:l2}` gives
  $C'_1 u_0 = (2 - n) u_1$ (`scaledMatrixC'_mulVec_fourierTruncVec_zero`), which differs from
  $(1 - n) u_1$ for every $n > 1$ (`scaledMatrixC'_mulVec_fourierTruncVec_zero_ne_source`,
  witnessed at $n = 3$ by `scaledMatrixC'_zero_counterexample`). As noted at `main.tex:327`, the
  $s = 0$ case is omitted when expressing $C'_1$ in the basis $\{u_1, \dots, u_{n - 1}\}$, so all
  downstream determinant and eigenvalue theorems (`det_scaledMatrixC'_one`, `sun_identity_two`)
  hold unconditionally without modification.
-/

public section

namespace Papers.arxiv_2206_05021

open scoped Matrix Nat

section MatricesAndDeterminants

/-- The $(n - 1) \times (n - 1)$ matrix $A$ with zero diagonal and off-diagonal entries
$(1 - \zeta^{(i + 1) - (j + 1)})^{-1}$ for $0 \le i \neq j < n - 1$. -/
noncomputable def sunMatrixA (n : ℕ) (ζ : ℂ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
  Matrix.of fun i j : Fin (n - 1) ↦
    if i = j then 0 else (1 - ζ ^ (((i.1 + 1 : ℤ)) - ((j.1 + 1 : ℤ))))⁻¹

@[simp]
theorem sunMatrixA_apply (n : ℕ) (ζ : ℂ) (i j : Fin (n - 1)) :
    sunMatrixA n ζ i j =
      if i = j then 0 else (1 - ζ ^ (((i.1 + 1 : ℤ)) - ((j.1 + 1 : ℤ))))⁻¹ := by
  simp [sunMatrixA]

private lemma conj_zpow_of_isPrimitiveRoot {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (k : ℤ) :
    (starRingEnd ℂ) (ζ ^ k) = ζ ^ (-k) := by
  rw [map_zpow₀, ← Complex.inv_eq_conj (hζ.norm'_eq_one hn.ne'), inv_zpow, zpow_neg]

/-- The matrix $A$ is Hermitian when $n > 0$ and $\zeta$ is a primitive $n$-th root of unity. -/
theorem isHermitian_sunMatrixA {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    (sunMatrixA n ζ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp only [sunMatrixA, Matrix.of_apply, Complex.star_def]
  by_cases hji : j = i
  · subst hji; simp
  · have hij : i ≠ j := Ne.symm hji
    simp only [hji, hij, ↓reduceIte, map_inv₀, map_sub, map_one,
      conj_zpow_of_isPrimitiveRoot hn hζ, neg_sub]

/-- The $(n - 1) \times (n - 1)$ diagonal matrix $B_s$ with diagonal entries
$1 - \zeta^{(i + 1) s}$ for $0 \le i < n - 1$. -/
noncomputable def diagFactorB (n : ℕ) (ζ : ℂ) (s : ℤ) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
  Matrix.diagonal fun i : Fin (n - 1) ↦ 1 - ζ ^ (((i.1 + 1 : ℤ)) * s)

@[simp]
theorem diagFactorB_apply (n : ℕ) (ζ : ℂ) (s : ℤ) (i j : Fin (n - 1)) :
    diagFactorB n ζ s i j =
      if i = j then 1 - ζ ^ (((i.1 + 1 : ℤ)) * s) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Equation `(eqn:simplePoly1)`: for $n > 1$ and a primitive $n$-th root of unity $\zeta$,
both $1 - \zeta^{(k + 1) s}$ ($0 \le k < n - 1$) and $0$ satisfy $(1 - x)^n = 1$. -/
theorem diagFactorB_root_eq_one {n : ℕ} (hn : 1 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (s : ℤ) (k : Fin (n - 1)) :
    (1 - (1 - ζ ^ (((k.1 + 1 : ℤ)) * s))) ^ n = 1 ∧ (1 - (0 : ℂ)) ^ n = 1 := by
  refine ⟨?_, by simp [one_pow]⟩
  have hmod : (((k.1 + 1 : ℤ)) * s) * (n : ℤ) ≡ 0 [ZMOD n] :=
    Int.modEq_iff_dvd.mpr ⟨-((k.1 + 1 : ℤ) * s), by ring⟩
  rw [sub_sub_cancel, ← zpow_natCast, ← zpow_mul, zpow_eq_zpow_of_modEq hζ (by omega) hmod,
    zpow_zero]

/-- The scaled matrix $C_s = A B_s$. -/
noncomputable def scaledMatrixC (n : ℕ) (ζ : ℂ) (s : ℤ) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
  sunMatrixA n ζ * diagFactorB n ζ s

@[simp]
theorem scaledMatrixC_def (n : ℕ) (ζ : ℂ) (s : ℤ) :
    scaledMatrixC n ζ s = sunMatrixA n ζ * diagFactorB n ζ s := by
  simp [scaledMatrixC]

private noncomputable def vecAt1 {m : ℕ} (v : Fin m → ℂ) (j : ℕ) : ℂ :=
  if hj : j - 1 < m then v ⟨j - 1, hj⟩ else 0

private lemma zero_diag_mul_diag_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (d v : Fin m → ℂ) (hdiag : ∀ i : Fin m, M i i = 0) (i : Fin m) :
    ((M * Matrix.diagonal d) *ᵥ v) i =
      ∑ j ∈ (Finset.Ico 1 (m + 1)).erase (i.1 + 1),
        (if hj : j - 1 < m then M i ⟨j - 1, hj⟩ * d ⟨j - 1, hj⟩ else 0) * vecAt1 v j := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j' : Fin m,
      (M * Matrix.diagonal d) i j' * v j' = if j' ≠ i then M i j' * d j' * v j' else 0 := by
    intro j'; rw [Matrix.mul_diagonal]
    split_ifs with hji
    · rfl
    · rw [not_ne_iff] at hji; subst hji; rw [hdiag, zero_mul, zero_mul]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j' _ ↦ j'.1 + 1) ?_ ?_ ?_ ?_
  · intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_Ico] at *
    exact ⟨fun heq ↦ hj' (Fin.ext (by omega)), by omega, by omega⟩
  · intro _ _ _ _ heq; exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_Ico] at hj
    refine ⟨⟨j - 1, by omega⟩, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  · intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    split_ifs with hlt
    · simp [vecAt1]
    · omega

private lemma scaledMatrixC_mulVec_apply {n : ℕ} (hn : 1 < n) (ζ : ℂ) (s : ℤ)
    (v : Fin (n - 1) → ℂ) (i : Fin (n - 1)) :
    (scaledMatrixC n ζ s *ᵥ v) i =
      ∑ j ∈ (Finset.Ico 1 n).erase (i.1 + 1),
        (1 - ζ ^ ((j : ℤ) * s)) / (1 - ζ ^ (((i.1 + 1 : ℤ)) - (j : ℤ))) * vecAt1 v j := by
  have hsub : n - 1 + 1 = n := by omega
  rw [scaledMatrixC, diagFactorB,
    zero_diag_mul_diag_mulVec (sunMatrixA n ζ) _ v (fun k ↦ by simp [sunMatrixA]) i]
  refine Finset.sum_bij (fun j _ ↦ j) (fun j hj ↦ by rwa [hsub] at hj)
    (fun _ _ _ _ h ↦ h) (fun b hb ↦ ⟨b, by rwa [hsub], rfl⟩) ?_
  intro j hj
  simp only [Finset.mem_erase, Finset.mem_Ico] at hj
  have hlt : j - 1 < n - 1 := by omega
  have hne : i ≠ ⟨j - 1, hlt⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
  simp only [hlt, ↓reduceDIte, sunMatrixA, Matrix.of_apply, hne, ↓reduceIte]
  rw [show ((j - 1 : ℕ) : ℤ) + 1 = (j : ℤ) by omega, div_eq_inv_mul, mul_comm]

private lemma det_offDiag_eq_sum_derangements {m : ℕ} (f : Fin m → Fin m → ℂ) :
    (Matrix.of fun i j : Fin m ↦ if i = j then 0 else f i j).det =
      ∑ τ : derangements (Fin m), (Equiv.Perm.sign τ.1 : ℂ) * ∏ j : Fin m, f j (τ.1 j) := by
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ if i = j then 0 else f i j
  have hinv : M.det = ∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin m, M j (σ j) := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
    congr 1; rw [← Equiv.prod_comp σ⁻¹ (fun j ↦ M j (σ j))]; simp
  rw [hinv]
  have hsupport : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
      σ ∉ Finset.univ.filter (· ∈ derangements (Fin m)) →
        (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin m, M j (σ j) = 0 := by
    intro σ _ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mem_derangements_iff_fixedPoints_eq_empty, Set.eq_empty_iff_forall_notMem] at hσ
    push Not at hσ; obtain ⟨i0, hi0⟩ := hσ
    rw [Function.mem_fixedPoints_iff] at hi0
    rw [Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [M, hi0]), mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ _) hsupport]
  refine Finset.sum_bij
    (fun (σ : Equiv.Perm (Fin m)) (hσ : σ ∈ Finset.univ.filter (· ∈ derangements (Fin m))) ↦
      (⟨σ, (Finset.mem_filter.mp hσ).2⟩ : derangements (Fin m)))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun τ _ ↦ ⟨τ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.2⟩, rfl⟩) ?_
  intro σ hσ
  have hmem := (Finset.mem_filter.mp hσ).2
  rw [mem_derangements_iff_fixedPoints_eq_empty, Set.eq_empty_iff_forall_notMem] at hmem
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hne : j ≠ σ j := fun heq ↦ hmem j (Function.mem_fixedPoints_iff.mpr heq.symm)
  simp [M, hne]

/-- The determinant of $A$ equals the signed sum over derangements of $\{0, \dots, n - 2\}$
of $\prod_{j=0}^{n-2} (1 - \zeta^{(j + 1) - (\tau(j) + 1)})^{-1}$. -/
theorem det_sunMatrixA_eq_sum_derangements (n : ℕ) (ζ : ℂ) :
    (sunMatrixA n ζ).det =
      ∑ τ : derangements (Fin (n - 1)),
        (Equiv.Perm.sign τ.1 : ℂ) *
          ∏ j : Fin (n - 1), (1 - ζ ^ (((j.1 + 1 : ℤ)) - ((τ.1 j).1 + 1 : ℤ)))⁻¹ :=
  det_offDiag_eq_sum_derangements _

private lemma mod_mul_mem_ico {n : ℕ} (hn : 1 < n) (hp : n.Prime) {s : ℤ}
    (hndvd : ¬ ((n : ℤ) ∣ s)) {k : ℕ} (hk : k ∈ Finset.Ico 1 n) :
    (((k : ℤ) * s) % (n : ℤ)).toNat ∈ Finset.Ico 1 n := by
  simp only [Finset.mem_Ico] at hk ⊢
  have hp_int : Prime (n : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hk_ndvd : ¬ ((n : ℤ) ∣ (k : ℤ)) := fun hd ↦ by
    have hle := Int.le_of_dvd (by omega) hd; omega
  have hks_ndvd : ¬ ((n : ℤ) ∣ (k : ℤ) * s) := fun hd ↦
    (hp_int.dvd_or_dvd hd).elim hk_ndvd hndvd
  have hmod_ne : ((k : ℤ) * s) % (n : ℤ) ≠ 0 := fun h0 ↦ hks_ndvd (Int.dvd_of_emod_eq_zero h0)
  have hmod_nonneg : 0 ≤ ((k : ℤ) * s) % (n : ℤ) := Int.emod_nonneg _ (by omega)
  have hmod_lt : ((k : ℤ) * s) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
  omega

private lemma mod_mul_injOn_ico {n : ℕ} (hn : 1 < n) (hp : n.Prime) {s : ℤ}
    (hndvd : ¬ ((n : ℤ) ∣ s)) :
    Set.InjOn (fun k : ℕ ↦ (((k : ℤ) * s) % (n : ℤ)).toNat) (Finset.Ico 1 n : Set ℕ) := by
  intro k₁ hk₁ k₂ hk₂ heq
  simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
  have hp_int : Prime (n : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : 0 ≤ ((k₁ : ℤ) * s) % (n : ℤ) := Int.emod_nonneg _ (by omega)
  have h2 : 0 ≤ ((k₂ : ℤ) * s) % (n : ℤ) := Int.emod_nonneg _ (by omega)
  have hmod_eq : ((k₁ : ℤ) * s) % (n : ℤ) = ((k₂ : ℤ) * s) % (n : ℤ) := by
    simpa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] using congrArg Int.ofNat heq
  have hdvd_diff : (n : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) * s := by
    have hd : (n : ℤ) ∣ (k₁ : ℤ) * s - (k₂ : ℤ) * s := Int.dvd_iff_emod_eq_zero.mpr
      (by rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
    simpa [sub_mul] using hd
  obtain ⟨q, hq⟩ := (hp_int.dvd_or_dvd hdvd_diff).resolve_right hndvd
  rcases le_or_gt q (-1) with hq1 | hq1
  · nlinarith
  · rcases le_or_gt 1 q with hq2 | hq2
    · nlinarith
    · have : q = 0 := by omega
      subst this; omega

private lemma prod_Ico_one_sub_pow {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ∏ r ∈ Finset.Ico 1 n, (1 - ζ ^ r) = (n : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hreidx : ∏ r ∈ Finset.Ico 1 (m + 1), (1 - ζ ^ r) =
      ∏ k ∈ Finset.range m, (1 - ζ ^ (k + 1)) := by
    refine Finset.prod_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega)
      (fun r hr ↦ ⟨r + 1, Finset.mem_Ico.mpr ⟨by omega,
        by have := Finset.mem_range.mp hr; omega⟩, by omega⟩)
      (fun k hk ↦ by have := Finset.mem_Ico.mp hk; rw [Nat.sub_add_cancel this.1])
  rw [hreidx, hζ.prod_one_sub_pow_eq_order, Nat.cast_succ]

/-- For a primitive $n$-th root of unity $\zeta$ ($n > 1$), $\det(B_s) = n$ whenever $s = 1$ or
$n$ is prime with $n \nmid s$. -/
theorem det_diagFactorB_eq_natCast {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {s : ℤ} (hs : s = 1 ∨ (n.Prime ∧ ¬ ((n : ℤ) ∣ s))) :
    (diagFactorB n ζ s).det = (n : ℂ) := by
  rw [diagFactorB, Matrix.det_diagonal]
  have hprod_ico : (∏ i : Fin (n - 1), (1 - ζ ^ (((i.1 + 1 : ℤ)) * s))) =
      ∏ k ∈ Finset.Ico 1 n, (1 - ζ ^ ((k : ℤ) * s)) := by
    refine Finset.prod_bij (fun i _ ↦ i.1 + 1)
      (fun i _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Ico.mp hk; omega⟩, Finset.mem_univ _,
        by dsimp only; have := Finset.mem_Ico.mp hk; omega⟩)
      (fun i _ ↦ by simp [Nat.cast_add])
  rw [hprod_ico]
  rcases hs with rfl | ⟨hp, hndvd⟩
  · rw [Finset.prod_congr rfl fun k _ ↦ by rw [mul_one, zpow_natCast]]
    exact prod_Ico_one_sub_pow (by omega) hζ
  · have hmaps : ∀ k ∈ Finset.Ico 1 n, (((k : ℤ) * s) % (n : ℤ)).toNat ∈ Finset.Ico 1 n :=
      fun k hk ↦ mod_mul_mem_ico hn hp hndvd hk
    have hinj := mod_mul_injOn_ico hn hp hndvd
    have himg : (Finset.Ico 1 n).image (fun k : ℕ ↦ (((k : ℤ) * s) % (n : ℤ)).toNat) =
        Finset.Ico 1 n :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps)
        (by rw [Finset.card_image_of_injOn hinj])
    have hbij : (∏ k ∈ Finset.Ico 1 n, (1 - ζ ^ ((k : ℤ) * s))) =
        ∏ r ∈ Finset.Ico 1 n, (1 - ζ ^ r) := by
      refine Finset.prod_bij (fun k _ ↦ (((k : ℤ) * s) % (n : ℤ)).toNat)
        hmaps (fun k₁ hk₁ k₂ hk₂ heq ↦ hinj hk₁ hk₂ heq)
        (fun r hr ↦ by
          obtain ⟨k, hk, hkr⟩ := Finset.mem_image.mp (himg.symm ▸ hr)
          exact ⟨k, hk, hkr⟩) ?_
      intro k _
      congr 1; rw [← zpow_natCast]
      refine zpow_eq_zpow_of_modEq hζ (by omega) ?_
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
      exact (Int.mod_modEq ((k : ℤ) * s) (n : ℤ)).symm
    rw [hbij]
    exact prod_Ico_one_sub_pow (by omega) hζ

/-- Equation `(eqn:keyEq)`: $\det(C_s) = n \det(A)$ whenever $s = 1$ or $n$ is prime with
$n \nmid s$. -/
theorem det_scaledMatrixC_eq_mul_det {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {s : ℤ} (hs : s = 1 ∨ (n.Prime ∧ ¬ ((n : ℤ) ∣ s))) :
    (scaledMatrixC n ζ s).det = (n : ℂ) * (sunMatrixA n ζ).det := by
  rw [scaledMatrixC, Matrix.det_mul, det_diagFactorB_eq_natCast hn hζ hs, mul_comm]

end MatricesAndDeterminants

section FourierEigenProofOne

/-- Truncated Fourier vector $u_s = (\zeta^{1 \cdot s}, \dots, \zeta^{(n - 1) s}) \in
\mathbb{C}^{n - 1}$. -/
noncomputable def fourierTruncVec (n : ℕ) (ζ : ℂ) (s : ℕ) : Fin (n - 1) → ℂ :=
  fun i ↦ ζ ^ ((i.1 + 1) * s)

@[simp]
theorem fourierTruncVec_apply (n : ℕ) (ζ : ℂ) (s : ℕ) (i : Fin (n - 1)) :
    fourierTruncVec n ζ s i = ζ ^ ((i.1 + 1) * s) := by
  simp [fourierTruncVec]

/-- Every truncated Fourier vector $u_s$ is nonzero when $n > 1$ and $\zeta$ is a primitive
$n$-th root of unity. -/
theorem fourierTruncVec_ne_zero {n : ℕ} (hn : 1 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (s : ℕ) : fourierTruncVec n ζ s ≠ 0 := by
  intro h0
  have hcoord : fourierTruncVec n ζ s ⟨0, by omega⟩ = 0 := congrFun h0 ⟨0, by omega⟩
  simp only [fourierTruncVec, zero_add, one_mul] at hcoord
  exact pow_ne_zero s (hζ.ne_zero (by omega)) hcoord

@[simp]
private lemma vecAt1_fourierTruncVec {n : ℕ} (hn : 1 < n) (ζ : ℂ) (s j : ℕ)
    (hj1 : 1 ≤ j) (hjn : j < n) :
    vecAt1 (fourierTruncVec n ζ s) j = ζ ^ (j * s) := by
  simp [vecAt1, show j - 1 < n - 1 by omega, fourierTruncVec, show j - 1 + 1 = j by omega]

/-- Equation `(eqnn:FourierDep)`: $\sum_{s=0}^{n-1} u_s = 0$ in $\mathbb{C}^{n - 1}$ when
$n > 1$ and $\zeta$ is a primitive $n$-th root of unity. -/
theorem sum_fourierTruncVec_eq_zero {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    ∑ s : Fin n, fourierTruncVec n ζ s.1 = 0 := by
  ext i
  simp only [Finset.sum_apply, Pi.zero_apply, fourierTruncVec]
  have hsum : (∑ s : Fin n, ζ ^ ((i.1 + 1) * s.1)) =
      ∑ s ∈ Finset.range n, (ζ ^ (i.1 + 1)) ^ s := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← pow_mul]
  rw [hsum, geom_sum_eq (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)),
    ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

/-- The $k$-th index in $\{0, \dots, n - 1\}$ obtained after deleting $r \in \{0, \dots, n - 1\}$
when $n > 1$. -/
def fourierEraseIndex {n : ℕ} (hn : 1 < n) (r : Fin n) (k : Fin (n - 1)) : Fin n :=
  ((r.cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm).succAbove k).cast
    (Nat.sub_add_cancel (by omega : 1 ≤ n))

@[simp]
theorem fourierEraseIndex_val {n : ℕ} (hn : 1 < n) (r : Fin n) (k : Fin (n - 1)) :
    (fourierEraseIndex hn r k).1 = if k.1 < r.1 then k.1 else k.1 + 1 := by
  simp only [fourierEraseIndex, Fin.succAbove, Fin.val_cast, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

private lemma fourierEraseIndex_injective {n : ℕ} (hn : 1 < n) (r : Fin n) :
    Function.Injective (fourierEraseIndex hn r) := by
  intro k₁ k₂ h
  have hv := congrArg Fin.val h
  simp only [fourierEraseIndex_val] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

/-- Any $n - 1$ truncated Fourier vectors obtained by deleting index $r \in \{0, \dots, n - 1\}$
are linearly independent over $\mathbb{C}$. -/
theorem linearIndependent_fourierTruncVec_erase {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (r : Fin n) :
    LinearIndependent ℂ
      (fun k : Fin (n - 1) ↦ fourierTruncVec n ζ (fourierEraseIndex hn r k).1) := by
  let v : Fin (n - 1) → ℂ := fun k ↦ ζ ^ (fourierEraseIndex hn r k).1
  let M : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
    Matrix.of fun k i ↦ fourierTruncVec n ζ (fourierEraseIndex hn r k).1 i
  have hM : M = Matrix.diagonal v * Matrix.vandermonde v := by
    ext k i
    simp only [M, v, fourierTruncVec, Matrix.of_apply, Matrix.diagonal_mul,
      Matrix.vandermonde_apply, ← pow_mul, ← pow_add]
    congr 2; ring
  have hdet : M.det ≠ 0 := by
    rw [hM, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero ?_ (Matrix.det_vandermonde_ne_zero_iff.mpr ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hζ.ne_zero (by omega))
    · intro k₁ k₂ hvk
      exact fourierEraseIndex_injective hn r
        (Fin.ext (hζ.injOn_pow
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (fourierEraseIndex hn r k₁).2))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (fourierEraseIndex hn r k₂).2)) hvk))
  exact Matrix.linearIndependent_rows_of_det_ne_zero hdet

/-- The basis of $\mathbb{C}^{n - 1}$ formed by $\{u_0, \dots, u_{n-1}\} \setminus \{u_r\}$. -/
noncomputable def fourierTruncBasis {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (r : Fin n) :
    Module.Basis (Fin (n - 1)) ℂ (Fin (n - 1) → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun k : Fin (n - 1) ↦ fourierTruncVec n ζ (fourierEraseIndex hn r k).1)
    (linearIndependent_fourierTruncVec_erase hn hζ r) (by simp)

@[simp]
theorem fourierTruncBasis_apply {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (r : Fin n) (k : Fin (n - 1)) :
    fourierTruncBasis hn hζ r k = fourierTruncVec n ζ (fourierEraseIndex hn r k).1 := by
  simp [fourierTruncBasis]

/-- For odd $n > 1$ and $0 \le s < n$, $u_s$ is an eigenvector of $C_{(n - 1)/2 - s}$ with
eigenvalue $(n - 1)/2 - s$. -/
theorem scaledMatrixC_mulVec_fourierTruncVec {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {s : ℕ} (hs : s < n) :
    scaledMatrixC n ζ (((n - 1) / 2 : ℤ) - (s : ℤ)) *ᵥ fourierTruncVec n ζ s =
      ((((n - 1) / 2 : ℂ) - (s : ℂ))) • fourierTruncVec n ζ s := by
  obtain ⟨m, rfl⟩ := hodd
  have hz0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hexp_int : ((((2 * m + 1 : ℕ) : ℤ) - 1) / 2) - (s : ℤ) = (m : ℤ) - (s : ℤ) := by
    push_cast; omega
  have hhalf_c : (((2 * m + 1 : ℕ) : ℂ) - 1) / 2 = (m : ℂ) := by push_cast; ring
  ext i
  rw [scaledMatrixC_mulVec_apply (by omega), Pi.smul_apply, smul_eq_mul, hexp_int, hhalf_c]
  have hterm : ∀ j ∈ (Finset.Ico 1 (2 * m + 1)).erase (i.1 + 1),
      (1 - ζ ^ ((j : ℤ) * ((m : ℤ) - (s : ℤ)))) / (1 - ζ ^ (((i.1 + 1 : ℤ)) - (j : ℤ))) *
        vecAt1 (fourierTruncVec (2 * m + 1) ζ s) j =
      ζ ^ (j * s) / (1 - ζ ^ (((i.1 + 1 : ℤ)) - (j : ℤ))) -
        ζ ^ (j * m) / (1 - ζ ^ (((i.1 + 1 : ℤ)) - (j : ℤ))) := by
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_Ico] at hj
    rw [vecAt1_fourierTruncVec (by omega) ζ s j (by omega) (by omega)]
    have hpow_mul : ζ ^ ((j : ℤ) * ((m : ℤ) - (s : ℤ))) * ζ ^ (j * s) = ζ ^ (j * m) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hz0]; congr 1; push_cast; ring
    rw [div_mul_eq_mul_div, sub_mul, one_mul, hpow_mul, sub_div]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have h1 := sum_pow_div_one_sub_pow_sub (by omega : 1 < 2 * m + 1) hζ hs
    (by omega : 0 < i.1 + 1) (by omega : i.1 + 1 < 2 * m + 1)
  have h2 := sum_pow_div_one_sub_pow_sub (by omega : 1 < 2 * m + 1) hζ (by omega : m < 2 * m + 1)
    (by omega : 0 < i.1 + 1) (by omega : i.1 + 1 < 2 * m + 1)
  simp only [Nat.cast_add, Nat.cast_one] at h1 h2
  rw [h1, h2]; simp only [fourierTruncVec]; push_cast; ring

/-- For odd $n > 1$ and each integer $t \in [-\frac{n - 1}{2}, \frac{n - 1}{2}]$, $t$ is an
eigenvalue of $C_t$ (`main.tex` line 267). -/
theorem hasEigenvalue_scaledMatrixC {n : ℕ} (hn : 1 < n) (hodd : Odd n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {t : ℤ}
    (ht_ge : -(((n - 1) / 2 : ℕ) : ℤ) ≤ t) (ht_le : t ≤ (((n - 1) / 2 : ℕ) : ℤ)) :
    Module.End.HasEigenvalue (scaledMatrixC n ζ t).mulVecLin (t : ℂ) := by
  obtain ⟨m, rfl⟩ := hodd
  have hhalf : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hhalf] at ht_ge ht_le
  let s : ℕ := (m - t).toNat
  have hs_lt : s < 2 * m + 1 := by omega
  have ht_eq : ((((2 * m + 1 : ℕ) - 1 : ℤ) / 2) - (s : ℤ)) = t := by
    push_cast; omega
  have hmul := scaledMatrixC_mulVec_fourierTruncVec hn ⟨m, rfl⟩ hζ hs_lt
  rw [ht_eq] at hmul
  have hcast : (((((2 * m + 1 : ℕ) : ℂ) - 1) / 2) - (s : ℂ)) = (t : ℂ) := by
    have h1 : (t : ℂ) = (((m : ℤ) - (s : ℤ) : ℤ) : ℂ) := by congr 1; omega
    rw [h1]; push_cast; ring
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, fourierTruncVec_ne_zero hn hζ s⟩
  rw [Matrix.mulVecLin_apply, hmul, hcast]

/-- Action of $C_1$ on the truncated Fourier vectors $u_s$ for $0 \le s < n - 1$ and
$s = n - 1$. -/
theorem scaledMatrixC_one_mulVec_fourierTruncVec {n : ℕ} (hn : 1 < n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    (∀ {s : ℕ}, s < n - 1 →
      scaledMatrixC n ζ 1 *ᵥ fourierTruncVec n ζ s =
        (((n : ℂ) - 1) / 2 - (s : ℂ)) • fourierTruncVec n ζ s -
          (((n : ℂ) - 1) / 2 - (s : ℂ) - 1) • fourierTruncVec n ζ (s + 1)) ∧
    (scaledMatrixC n ζ 1 *ᵥ fourierTruncVec n ζ (n - 1) =
      -(((n : ℂ) - 1) / 2) • fourierTruncVec n ζ (n - 1) -
        (((n : ℂ) - 1) / 2) • fourierTruncVec n ζ 0) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    ext i
    rw [scaledMatrixC_mulVec_apply hn, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    have hterm : ∀ j ∈ (Finset.Ico 1 n).erase (i.1 + 1),
        (1 - ζ ^ ((j : ℤ) * 1)) / (1 - ζ ^ (((i.1 + 1 : ℤ)) - (j : ℤ))) *
          vecAt1 (fourierTruncVec n ζ s) j =
        ζ ^ (j * s) / (1 - ζ ^ (((i.1 + 1 : ℤ)) - (j : ℤ))) -
          ζ ^ (j * (s + 1)) / (1 - ζ ^ (((i.1 + 1 : ℤ)) - (j : ℤ))) := by
      intro j hj
      simp only [Finset.mem_erase, Finset.mem_Ico] at hj
      rw [vecAt1_fourierTruncVec hn ζ s j (by omega) (by omega)]
      simp only [mul_one, zpow_natCast]
      have hpow : ζ ^ j * ζ ^ (j * s) = ζ ^ (j * (s + 1)) := by rw [← pow_add]; congr 1; ring
      rw [div_mul_eq_mul_div, sub_mul, one_mul, hpow, sub_div]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have h1 := sum_pow_div_one_sub_pow_sub hn hζ (by omega : s < n)
      (by omega : 0 < i.1 + 1) (by omega : i.1 + 1 < n)
    have h2 := sum_pow_div_one_sub_pow_sub hn hζ (by omega : s + 1 < n)
      (by omega : 0 < i.1 + 1) (by omega : i.1 + 1 < n)
    simp only [Nat.cast_add, Nat.cast_one] at h1 h2
    rw [h1, h2]; simp only [fourierTruncVec]; ring
  · ext i
    rw [scaledMatrixC_mulVec_apply hn, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    have hterm : ∀ j ∈ (Finset.Ico 1 n).erase (i.1 + 1),
        (1 - ζ ^ ((j : ℤ) * 1)) / (1 - ζ ^ (((i.1 + 1 : ℤ)) - (j : ℤ))) *
          vecAt1 (fourierTruncVec n ζ (n - 1)) j =
        ζ ^ (j * (n - 1)) / (1 - ζ ^ (((i.1 + 1 : ℤ)) - (j : ℤ))) -
          ζ ^ (j * 0) / (1 - ζ ^ (((i.1 + 1 : ℤ)) - (j : ℤ))) := by
      intro j hj
      simp only [Finset.mem_erase, Finset.mem_Ico] at hj
      rw [vecAt1_fourierTruncVec hn ζ (n - 1) j (by omega) (by omega)]
      simp only [mul_one, zpow_natCast]
      have hpow : ζ ^ j * ζ ^ (j * (n - 1)) = ζ ^ (j * 0) := by
        rw [← pow_add, show j + j * (n - 1) = n * j by
          cases n with | zero => omega | succ n' => simp; ring,
          pow_mul, hζ.pow_eq_one, one_pow, mul_zero, pow_zero]
      rw [div_mul_eq_mul_div, sub_mul, one_mul, hpow, sub_div]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have h1 := sum_pow_div_one_sub_pow_sub hn hζ (by omega : n - 1 < n)
      (by omega : 0 < i.1 + 1) (by omega : i.1 + 1 < n)
    have h2 := sum_pow_div_one_sub_pow_sub hn hζ (by omega : 0 < n)
      (by omega : 0 < i.1 + 1) (by omega : i.1 + 1 < n)
    push_cast at h1 h2
    rw [h1, h2]; simp only [fourierTruncVec, sub_zero]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring

private lemma toMatrix_toLin'_col_one {m : ℕ} (b : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (A : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) (d : ℂ) (hd : A *ᵥ b j = d • b j) (i : Fin m) :
    LinearMap.toMatrix b b (Matrix.toLin' A) i j = if i = j then d else 0 := by
  rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hd, map_smul]
  simp [Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

private lemma toMatrix_toLin'_col_two {m : ℕ} (b : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (A : Matrix (Fin m) (Fin m) ℂ) (j k : Fin m) (d e : ℂ)
    (hde : A *ᵥ b j = d • b j + e • b k) (i : Fin m) :
    LinearMap.toMatrix b b (Matrix.toLin' A) i j =
      (if i = j then d else 0) + (if i = k then e else 0) := by
  rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hde, map_add, map_smul, map_smul]
  simp [Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

private lemma prod_range_rev_eq {α : Type*} [CommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∏ k ∈ Finset.range m, f k = ∏ k ∈ Finset.range m, f (m - 1 - k) := by
  refine Finset.prod_bij (fun k _ ↦ m - 1 - k)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
    (fun r hr ↦ ⟨m - 1 - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
      by have := Finset.mem_range.mp hr; omega⟩)
    (fun k hk ↦ congrArg f (by have := Finset.mem_range.mp hk; omega))

private lemma charpoly_of_isLowerTriangular {n : Type*} [DecidableEq n] [Fintype n]
    [LinearOrder n] (M : Matrix n n ℂ) (h : M.IsLowerTriangular) :
    M.charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (M i i)) := by
  rw [← Matrix.charpoly_transpose]
  exact Matrix.charpoly_of_isUpperTriangular Mᵀ h.transpose

private noncomputable def basisMatrixC1 (m : ℕ) (hm0 : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1)) :
    Matrix (Fin (2 * m + 1 - 1)) (Fin (2 * m + 1 - 1)) ℂ :=
  let b := fourierTruncBasis (by omega : 1 < 2 * m + 1) hζ ⟨m, by omega⟩
  LinearMap.toMatrix b b (Matrix.toLin' (scaledMatrixC (2 * m + 1) ζ 1))

private lemma charpoly_basisMatrixC1 (m : ℕ) (hm0 : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1)) :
    (scaledMatrixC (2 * m + 1) ζ 1).charpoly = (basisMatrixC1 m hm0 hζ).charpoly := by
  dsimp only [basisMatrixC1]
  rw [LinearMap.charpoly_toMatrix, Matrix.charpoly_toLin']

private lemma det_basisMatrixC1 (m : ℕ) (hm0 : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1)) :
    (scaledMatrixC (2 * m + 1) ζ 1).det = (basisMatrixC1 m hm0 hζ).det := by
  dsimp only [basisMatrixC1]
  let b := fourierTruncBasis (by omega : 1 < 2 * m + 1) hζ ⟨m, by omega⟩
  rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix b]

private lemma basisMatrixC1_col_entries {m : ℕ} (hm0 : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1))
    (b : Module.Basis (Fin (2 * m + 1 - 1)) ℂ (Fin (2 * m + 1 - 1) → ℂ))
    (hb_eval : ∀ k : Fin (2 * m + 1 - 1),
      b k = fourierTruncVec (2 * m + 1) ζ (if k.1 < m then k.1 else k.1 + 1)) :
    let M := LinearMap.toMatrix b b (Matrix.toLin' (scaledMatrixC (2 * m + 1) ζ 1))
    (∀ j : Fin (2 * m + 1 - 1), j.1 < m → ∀ i : Fin (2 * m + 1 - 1),
      M i j = (if i = j then (m : ℂ) - (j.1 : ℂ) else 0) +
        (if j.1 + 1 < m ∧ i.1 = j.1 + 1 then -((m : ℂ) - (j.1 : ℂ) - 1) else 0)) ∧
    (∀ j : Fin (2 * m + 1 - 1), m ≤ j.1 → ∀ i : Fin (2 * m + 1 - 1),
      M i j = (if i = j then (m : ℂ) - ((j.1 + 1 : ℕ) : ℂ) else 0) +
        (if j.1 + 1 < 2 * m then
          if i.1 = j.1 + 1 then -((m : ℂ) - ((j.1 + 1 : ℕ) : ℂ) - 1) else 0
        else if i.1 = 0 then -(m : ℂ) else 0)) := by
  intro M
  obtain ⟨hstep, hlast⟩ := scaledMatrixC_one_mulVec_fourierTruncVec (by omega : 1 < 2 * m + 1) hζ
  have hhalf_c : (((2 * m + 1 : ℕ) : ℂ) - 1) / 2 = (m : ℂ) := by push_cast; ring
  refine ⟨?_, ?_⟩
  · intro j hj i
    have hbj : b j = fourierTruncVec (2 * m + 1) ζ j.1 := by rw [hb_eval]; simp [hj]
    dsimp only [M]
    by_cases hj1 : j.1 + 1 < m
    · let j1 : Fin (2 * m + 1 - 1) := ⟨j.1 + 1, by omega⟩
      have hbj1 : b j1 = fourierTruncVec (2 * m + 1) ζ (j.1 + 1) := by rw [hb_eval]; simp [j1, hj1]
      have hmul : scaledMatrixC (2 * m + 1) ζ 1 *ᵥ b j =
          ((m : ℂ) - (j.1 : ℂ)) • b j + (-((m : ℂ) - (j.1 : ℂ) - 1)) • b j1 := by
        rw [hbj, hstep (by omega), hhalf_c, hbj1, sub_eq_add_neg, neg_smul]
      rw [toMatrix_toLin'_col_two b _ j j1 _ _ hmul i]
      have hiff : i = j1 ↔ j.1 + 1 < m ∧ i.1 = j.1 + 1 :=
        ⟨fun h ↦ ⟨hj1, by rw [h]⟩, fun h ↦ Fin.ext h.2⟩
      simp [hiff]
    · have hcoeff0 : ((m : ℂ) - (j.1 : ℂ) - 1) = 0 := by
        rw [show j.1 = m - 1 by omega, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
      have hmul : scaledMatrixC (2 * m + 1) ζ 1 *ᵥ b j = ((m : ℂ) - (j.1 : ℂ)) • b j := by
        rw [hbj, hstep (by omega), hhalf_c, hcoeff0, zero_smul, sub_zero]
      rw [toMatrix_toLin'_col_one b _ j _ hmul i]
      simp [hj1]
  · intro j hj i
    have hbj : b j = fourierTruncVec (2 * m + 1) ζ (j.1 + 1) := by
      rw [hb_eval]; simp [show ¬ j.1 < m by omega]
    dsimp only [M]
    by_cases hj1 : j.1 + 1 < 2 * m
    · let j1 : Fin (2 * m + 1 - 1) := ⟨j.1 + 1, by omega⟩
      have hbj1 : b j1 = fourierTruncVec (2 * m + 1) ζ (j.1 + 2) := by
        rw [hb_eval]; simp [j1, show ¬ j.1 + 1 < m by omega]
      have hmul : scaledMatrixC (2 * m + 1) ζ 1 *ᵥ b j =
          ((m : ℂ) - ((j.1 + 1 : ℕ) : ℂ)) • b j +
            (-((m : ℂ) - ((j.1 + 1 : ℕ) : ℂ) - 1)) • b j1 := by
        rw [hbj, hstep (by omega), hhalf_c, hbj1, sub_eq_add_neg, neg_smul]
      rw [toMatrix_toLin'_col_two b _ j j1 _ _ hmul i]
      have hiff : i = j1 ↔ i.1 = j.1 + 1 := ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext h⟩
      simp [hj1, hiff]
    · let j0 : Fin (2 * m + 1 - 1) := ⟨0, by omega⟩
      have hbj0 : b j0 = fourierTruncVec (2 * m + 1) ζ 0 := by rw [hb_eval]; simp [j0, hm0]
      have hdiag_val : -((((2 * m + 1 : ℕ) : ℂ) - 1) / 2) =
          (m : ℂ) - ((j.1 + 1 : ℕ) : ℂ) := by
        rw [show j.1 = 2 * m - 1 by omega, show 2 * m - 1 + 1 = 2 * m by omega]; push_cast; ring
      have hj_eq : j.1 + 1 = 2 * m + 1 - 1 := by omega
      have hmul : scaledMatrixC (2 * m + 1) ζ 1 *ᵥ b j =
          ((m : ℂ) - ((j.1 + 1 : ℕ) : ℂ)) • b j + (-(m : ℂ)) • b j0 := by
        calc scaledMatrixC (2 * m + 1) ζ 1 *ᵥ b j
            = scaledMatrixC (2 * m + 1) ζ 1 *ᵥ fourierTruncVec (2 * m + 1) ζ (2 * m + 1 - 1) := by
              rw [hbj, hj_eq]
          _ = -((((2 * m + 1 : ℕ) : ℂ) - 1) / 2) • fourierTruncVec (2 * m + 1) ζ (2 * m + 1 - 1) -
                ((((2 * m + 1 : ℕ) : ℂ) - 1) / 2) • fourierTruncVec (2 * m + 1) ζ 0 := hlast
          _ = ((m : ℂ) - ((j.1 + 1 : ℕ) : ℂ)) • b j + (-(m : ℂ)) • b j0 := by
              rw [hdiag_val, hhalf_c, ← hbj0, sub_eq_add_neg, neg_smul]
              congr 2; rw [hbj, hj_eq]
      rw [toMatrix_toLin'_col_two b _ j j0 _ _ hmul i]
      have hiff : i = j0 ↔ i.1 = 0 := ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext h⟩
      simp [hj1, hiff]

private lemma basisMatrixC1_structure (m : ℕ) (hm0 : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1)) :
    let M := basisMatrixC1 m hm0 hζ
    let p : Fin (2 * m + 1 - 1) → Prop := fun i ↦ i.1 < m
    (∀ i, ¬ p i → ∀ j, p j → M i j = 0) ∧
    (Matrix.toSquareBlockProp M p).IsLowerTriangular ∧
    (Matrix.toSquareBlockProp M fun i ↦ ¬ p i).IsLowerTriangular ∧
    (∀ i : {i : Fin (2 * m + 1 - 1) // p i},
      Matrix.toSquareBlockProp M p i i = (m : ℂ) - (i.1.1 : ℂ)) ∧
    (∀ i : {i : Fin (2 * m + 1 - 1) // ¬ p i},
      Matrix.toSquareBlockProp M (fun i ↦ ¬ p i) i i = -((i.1.1 + 1 - m : ℕ) : ℂ)) := by
  intro M p
  have hb_eval : ∀ k : Fin (2 * m + 1 - 1),
      fourierTruncBasis (by omega : 1 < 2 * m + 1) hζ ⟨m, by omega⟩ k =
        fourierTruncVec (2 * m + 1) ζ (if k.1 < m then k.1 else k.1 + 1) := fun k ↦ by
    rw [fourierTruncBasis_apply, fourierEraseIndex_val]
  obtain ⟨hcol_lt, hcol_ge⟩ := basisMatrixC1_col_entries hm0 hζ _ hb_eval
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj; dsimp only [p] at hi hj; dsimp only [M, basisMatrixC1]
    rw [hcol_lt j hj i]; split_ifs <;> first | omega | ring
  · intro i j hij; simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply]
    have hlt : i.1.1 < j.1.1 := hij; dsimp only [M, basisMatrixC1]
    rw [hcol_lt j.1 j.2 i.1]; split_ifs <;> first | omega | ring
  · intro i j hij; simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply]
    have hge : m ≤ j.1.1 := Nat.not_lt.mp j.2; have hge_i : m ≤ i.1.1 := Nat.not_lt.mp i.2
    have hlt : i.1.1 < j.1.1 := hij; dsimp only [M, basisMatrixC1]
    rw [hcol_ge j.1 hge i.1]; split_ifs <;> first | omega | ring
  · intro i; simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply]; dsimp only [M,
    basisMatrixC1]
    rw [hcol_lt i.1 i.2 i.1]; split_ifs <;> first | omega | ring
  · intro i; have hi := Nat.not_lt.mp i.2
    simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply]; dsimp only [M, basisMatrixC1]
    rw [hcol_ge i.1 hi i.1]
    split_ifs <;> first | omega | (
      rw [Nat.cast_sub (by omega : m ≤ i.1.1 + 1)]; push_cast; ring)

/-- Explicit block-triangular matrix entries of $C_1$ in the truncated Fourier basis
$\{u_0, \dots, u_{2m}\} \setminus \{u_m\}$ for $n = 2m + 1$ (`main.tex` lines 284–313).
Note: at `main.tex:310` (`arXiv:2206.05021v3`), the $(m, m - 1)$ subdiagonal entry of $Z$ is
printed as `0`, whereas its actual value is $m = \frac{n - 1}{2}$ (`j = 2m - 2` below). -/
theorem basisMatrixC1_block_entries {m : ℕ} (hm0 : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1)) :
    let b := fourierTruncBasis (by omega : 1 < 2 * m + 1) hζ ⟨m, by omega⟩
    let M := LinearMap.toMatrix b b (Matrix.toLin' (scaledMatrixC (2 * m + 1) ζ 1))
    let p : Fin (2 * m) → Prop := fun i ↦ i.1 < m
    (∀ i, ¬ p i → ∀ j, p j → M i j = 0) ∧
    (Matrix.toSquareBlockProp M p).IsLowerTriangular ∧
    (Matrix.toSquareBlockProp M fun i ↦ ¬ p i).IsLowerTriangular ∧
    (∀ i : {i : Fin (2 * m) // p i},
      Matrix.toSquareBlockProp M p i i = (m : ℂ) - (i.1.1 : ℂ)) ∧
    (∀ (j : Fin (2 * m)) (hj : j.1 + 1 < m),
      M ⟨j.1 + 1, by omega⟩ j = -((m : ℂ) - (j.1 : ℂ) - 1)) ∧
    (∀ i : {i : Fin (2 * m) // ¬ p i},
      Matrix.toSquareBlockProp M (fun i ↦ ¬ p i) i i = -((i.1.1 + 1 - m : ℕ) : ℂ)) ∧
    (∀ (j : Fin (2 * m)), m ≤ j.1 → ∀ (hj : j.1 + 1 < 2 * m),
      M ⟨j.1 + 1, hj⟩ j = ((j.1 + 1 - m + 1 : ℕ) : ℂ)) ∧
    (∀ i j : Fin (2 * m), p i → ¬ p j →
      M i j = if i.1 = 0 ∧ j.1 = 2 * m - 1 then -(m : ℂ) else 0) := by
  intro b M p
  have hb_eval : ∀ k : Fin (2 * m + 1 - 1),
      b k = fourierTruncVec (2 * m + 1) ζ (if k.1 < m then k.1 else k.1 + 1) := fun k ↦ by
    dsimp only [b]; rw [fourierTruncBasis_apply, fourierEraseIndex_val]
  obtain ⟨hcol_lt, hcol_ge⟩ := basisMatrixC1_col_entries hm0 hζ b hb_eval
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj; dsimp only [p] at hi hj; dsimp only [M]
    rw [hcol_lt j hj i]; split_ifs <;> first | omega | ring
  · intro i j hij; simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply]
    have hlt : i.1.1 < j.1.1 := hij; dsimp only [M]
    rw [hcol_lt j.1 j.2 i.1]; split_ifs <;> first | omega | ring
  · intro i j hij; simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply]
    have hge : m ≤ j.1.1 := Nat.not_lt.mp j.2; have hge_i : m ≤ i.1.1 := Nat.not_lt.mp i.2
    have hlt : i.1.1 < j.1.1 := hij; dsimp only [M]
    rw [hcol_ge j.1 hge i.1]; split_ifs <;> first | omega | ring
  · intro i; simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply]; dsimp only [M]
    rw [hcol_lt i.1 i.2 i.1]; split_ifs <;> first | omega | ring
  · intro j hj; dsimp only [M]
    rw [hcol_lt j (by omega) ⟨j.1 + 1, by omega⟩]
    have hne : (⟨j.1 + 1, by omega⟩ : Fin (2 * m + 1 - 1)) ≠ j :=
      Fin.ne_of_val_ne (by dsimp only; omega)
    simp [hne, hj]
  · intro i; have hi := Nat.not_lt.mp i.2
    simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply]; dsimp only [M]
    rw [hcol_ge i.1 hi i.1]
    split_ifs <;> first | omega | (
      rw [Nat.cast_sub (by omega : m ≤ i.1.1 + 1)]; push_cast; ring)
  · intro j hjm hj; dsimp only [M]
    rw [hcol_ge j hjm ⟨j.1 + 1, hj⟩]
    have hne : (⟨j.1 + 1, hj⟩ : Fin (2 * m + 1 - 1)) ≠ j :=
      Fin.ne_of_val_ne (by dsimp only; omega)
    simp only [hne, ↓reduceIte, zero_add, hj]
    rw [Nat.cast_add (j.1 + 1 - m) 1, Nat.cast_sub (by omega : m ≤ j.1 + 1)]
    push_cast; ring
  · intro i j hi hj
    have hi_lt : i.1 < m := hi; have hj_ge : m ≤ j.1 := Nat.not_lt.mp hj
    dsimp only [M]; rw [hcol_ge j hj_ge i]
    have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
    simp only [hne, ↓reduceIte, zero_add]
    by_cases hj1 : j.1 + 1 < 2 * m
    · have hj_last : j.1 ≠ 2 * m - 1 := by omega
      have hij : i.1 ≠ j.1 + 1 := by omega
      simp [hj1, hij, hj_last]
    · have hj_last : j.1 = 2 * m - 1 := by omega
      simp only [hj1, ↓reduceIte]
      simp [hj_last]

/-- For every odd $n = 2m + 1 \ge 5$ ($m > 1$), the $(m, m - 1)$ subdiagonal entry of the
lower-right $m \times m$ block $Z$ of $C_1$ equals $m = \frac{n - 1}{2} \neq 0$, repairing
the literal `0` printed at `main.tex:310` of `arXiv:2206.05021v3`. -/
theorem basisMatrixC1_subdiagonal_ne_zero {m : ℕ} (hm1 : 1 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1)) :
    let b := fourierTruncBasis (by omega : 1 < 2 * m + 1) hζ ⟨m, by omega⟩
    let M := LinearMap.toMatrix b b (Matrix.toLin' (scaledMatrixC (2 * m + 1) ζ 1))
    M ⟨2 * m - 1, by omega⟩ ⟨2 * m - 2, by omega⟩ = (m : ℂ) ∧
      M ⟨2 * m - 1, by omega⟩ ⟨2 * m - 2, by omega⟩ ≠ 0 := by
  intro b M
  have hblk := (basisMatrixC1_block_entries (by omega : 0 < m) hζ).2.2.2.2.2.2.1
    ⟨2 * m - 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have hsub : (⟨(⟨2 * m - 2, by omega⟩ : Fin (2 * m)).1 + 1, by dsimp only; omega⟩ :
      Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hsub] at hblk
  have hval : ((2 * m - 2 + 1 - m + 1 : ℕ) : ℂ) = (m : ℂ) := by
    rw [show 2 * m - 2 + 1 - m + 1 = m by omega]
  rw [hval] at hblk
  exact ⟨hblk, by dsimp only [M, b]; rw [hblk]; exact Nat.cast_ne_zero.mpr (by omega)⟩

/-- Concrete witness at $m = 2$ ($n = 5$, $\zeta = e^{2\pi i / 5}$) showing the $(2, 1)$
subdiagonal entry of $Z$ equals $2 \neq 0$, unlike the `0` displayed at `main.tex:310`. -/
theorem basisMatrixC1_subdiagonal_counterexample :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
    let b := @fourierTruncBasis (2 * 2 + 1) (by decide) ζ
      (by simpa [ζ] using Complex.isPrimitiveRoot_exp 5 (by decide)) ⟨2, by decide⟩
    let M := LinearMap.toMatrix b b (Matrix.toLin' (scaledMatrixC (2 * 2 + 1) ζ 1))
    1 < 2 ∧ Odd 5 ∧ IsPrimitiveRoot ζ 5 ∧
      M ⟨3, by decide⟩ ⟨2, by decide⟩ = (2 : ℂ) ∧
      M ⟨3, by decide⟩ ⟨2, by decide⟩ ≠ 0 := by
  intro ζ b M
  have hζ : IsPrimitiveRoot ζ 5 := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp 5 (by decide)
  have hsub := basisMatrixC1_subdiagonal_ne_zero (by decide : 1 < 2) hζ
  exact ⟨by decide, by decide, hζ, hsub.1, hsub.2⟩

/-- Characteristic polynomial of $C_1$ for odd $n > 1$ and a primitive $n$-th root of unity
$\zeta$: the eigenvalues of $C_1$ are $-\frac{n - 1}{2}, \dots, -1, 1, \dots, \frac{n - 1}{2}$
(`main.tex` line 313 and `\eqref{eqn:C1}` at lines 268–270). -/
theorem charpoly_scaledMatrixC_one {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (scaledMatrixC n ζ 1).charpoly =
      (∏ k ∈ Finset.Icc (1 : ℕ) ((n - 1) / 2), (Polynomial.X - Polynomial.C (k : ℂ))) *
        (∏ k ∈ Finset.Icc (1 : ℕ) ((n - 1) / 2), (Polynomial.X + Polynomial.C (k : ℂ))) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm0 : 0 < m := by omega
  rw [show (2 * m + 1 - 1) / 2 = m by omega, charpoly_basisMatrixC1 m hm0 hζ]
  let M := basisMatrixC1 m hm0 hζ
  let p : Fin (2 * m + 1 - 1) → Prop := fun i ↦ i.1 < m
  obtain ⟨hblock, hX_tri, hZ_tri, hdiagX, hdiagZ⟩ := basisMatrixC1_structure m hm0 hζ
  have hchar_split : M.charpoly =
      (Matrix.toSquareBlockProp M p).charpoly *
        (Matrix.toSquareBlockProp M fun i ↦ ¬ p i).charpoly := by
    rw [Matrix.charpoly, Matrix.twoBlockTriangular_det M.charmatrix p]
    · simp only [Matrix.charpoly]
      congr 1 <;> refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_) <;>
        by_cases hij : i = j
      · subst hij; simp [Matrix.toSquareBlockProp_def]
      · simp [Matrix.toSquareBlockProp_def, hij, Subtype.val_injective.ne hij]
      · subst hij; simp [Matrix.toSquareBlockProp_def]
      · simp [Matrix.toSquareBlockProp_def, hij, Subtype.val_injective.ne hij]
    · intro i hi j hj
      have hne : i ≠ j := fun heq ↦ hi (heq ▸ hj)
      rw [Matrix.charmatrix_apply_ne _ _ _ hne]
      have h0 : M i j = 0 := hblock i hi j hj
      rw [h0, map_zero, neg_zero]
  rw [hchar_split, charpoly_of_isLowerTriangular _ hX_tri, charpoly_of_isLowerTriangular _ hZ_tri]
  have hX_prod : (∏ i : {i : Fin (2 * m + 1 - 1) // p i},
      (Polynomial.X - Polynomial.C (Matrix.toSquareBlockProp M p i i))) =
      ∏ k ∈ Finset.Icc (1 : ℕ) m, (Polynomial.X - Polynomial.C (k : ℂ)) := by
    refine Finset.prod_bij (fun i _ ↦ m - i.1.1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨by have := i.2; omega, by omega⟩)
      (fun i₁ _ i₂ _ heq ↦ by
        have := i₁.2; have := i₂.2; exact Subtype.ext (Fin.ext (by omega)))
      (fun k hk ↦ ⟨⟨⟨m - k, by have := Finset.mem_Icc.mp hk; omega⟩,
        by have := Finset.mem_Icc.mp hk; dsimp only [p]; omega⟩, Finset.mem_univ _,
        by have := Finset.mem_Icc.mp hk; dsimp only; omega⟩) ?_
    intro i _
    rw [hdiagX i]
    have hcast : ((m - i.1.1 : ℕ) : ℂ) = (m : ℂ) - (i.1.1 : ℂ) := by
      rw [Nat.cast_sub (le_of_lt i.2)]
    rw [hcast]
  have hZ_prod : (∏ i : {i : Fin (2 * m + 1 - 1) // ¬ p i},
      (Polynomial.X - Polynomial.C (Matrix.toSquareBlockProp M (fun i ↦ ¬ p i) i i))) =
      ∏ k ∈ Finset.Icc (1 : ℕ) m, (Polynomial.X + Polynomial.C (k : ℂ)) := by
    refine Finset.prod_bij (fun i _ ↦ i.1.1 + 1 - m)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨by have := Nat.not_lt.mp i.2; omega,
        by have := Nat.not_lt.mp i.2; have := i.1.2; omega⟩)
      (fun i₁ _ i₂ _ heq ↦ by
        have := Nat.not_lt.mp i₁.2; have := Nat.not_lt.mp i₂.2
        exact Subtype.ext (Fin.ext (by omega)))
      (fun k hk ↦ ⟨⟨⟨m + k - 1, by have := Finset.mem_Icc.mp hk; omega⟩,
        by have := Finset.mem_Icc.mp hk; dsimp only [p]; omega⟩, Finset.mem_univ _,
        by have := Finset.mem_Icc.mp hk; dsimp only; omega⟩) ?_
    intro i _
    rw [hdiagZ i, map_neg, sub_neg_eq_add]
  rw [hX_prod, hZ_prod]

/-- For odd $n > 1$, a primitive $n$-th root of unity $\zeta$, and each nonzero integer
$t \in [-\frac{n - 1}{2}, \frac{n - 1}{2}]$, $t$ is an eigenvalue of $C_1$. -/
theorem hasEigenvalue_scaledMatrixC_one {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {t : ℤ}
    (ht_ge : -(((n - 1) / 2 : ℕ) : ℤ) ≤ t) (ht_le : t ≤ (((n - 1) / 2 : ℕ) : ℤ))
    (ht0 : t ≠ 0) :
    Module.End.HasEigenvalue (scaledMatrixC n ζ 1).mulVecLin (t : ℂ) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin,
    charpoly_scaledMatrixC_one hn hodd hζ, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero,
    Polynomial.eval_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff]
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · refine Or.inr ⟨(-t).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hcast : (((-t).toNat : ℕ) : ℤ) = -t := by omega
    have hcastC : (((-t).toNat : ℕ) : ℂ) = -(t : ℂ) := by exact_mod_cast hcast
    rw [hcastC, add_neg_cancel]
  · refine Or.inl ⟨t.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    have hcast : ((t.toNat : ℕ) : ℤ) = t := by omega
    exact congrArg Int.cast hcast.symm

/-- Equation `(eqn:C1)`: for odd $n > 1$ and a primitive $n$-th root of unity $\zeta$,
$\det(C_1) = (-1)^{(n - 1)/2} \left(\left(\frac{n - 1}{2}\right)!\right)^2$. -/
theorem det_scaledMatrixC_one {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (scaledMatrixC n ζ 1).det =
      (-1 : ℂ) ^ ((n - 1) / 2) * (((((n - 1) / 2).factorial : ℂ)) ^ 2) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm0 : 0 < m := by omega
  rw [show (2 * m + 1 - 1) / 2 = m by omega, det_basisMatrixC1 m hm0 hζ]
  set M := basisMatrixC1 m hm0 hζ
  let p : Fin (2 * m + 1 - 1) → Prop := fun i ↦ i.1 < m
  obtain ⟨hblock, hX_tri, hZ_tri, hdiagX, hdiagZ⟩ := basisMatrixC1_structure m hm0 hζ
  rw [Matrix.twoBlockTriangular_det M p hblock,
    Matrix.det_of_isLowerTriangular _ hX_tri, Matrix.det_of_isLowerTriangular _ hZ_tri]
  have hdetX : (∏ i : {i : Fin (2 * m + 1 - 1) // p i},
      Matrix.toSquareBlockProp M p i i) = (m.factorial : ℂ) := by
    have hprod : (∏ i : {i : Fin (2 * m + 1 - 1) // p i},
        Matrix.toSquareBlockProp M p i i) = ∏ k ∈ Finset.range m, ((m : ℂ) - (k : ℂ)) := by
      refine Finset.prod_bij (fun i _ ↦ i.1.1) (fun i _ ↦ Finset.mem_range.mpr i.2)
        (fun _ _ _ _ heq ↦ Subtype.ext (Fin.ext heq))
        (fun k hk ↦ ⟨⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ ↦ hdiagX i)
    rw [hprod, prod_range_rev_eq m fun k ↦ ((m : ℂ) - (k : ℂ))]
    have hcast : (∏ k ∈ Finset.range m, ((m : ℂ) - ((m - 1 - k : ℕ) : ℂ))) =
        ∏ k ∈ Finset.range m, ((k + 1 : ℕ) : ℂ) :=
      Finset.prod_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [← Nat.cast_sub (by omega : m - 1 - k ≤ m)]; congr 1; omega
    rw [hcast]; norm_cast; exact Finset.prod_range_add_one_eq_factorial m
  have hdetZ : (∏ i : {i : Fin (2 * m + 1 - 1) // ¬ p i},
      Matrix.toSquareBlockProp M (fun i ↦ ¬ p i) i i) =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) := by
    have hprod : (∏ i : {i : Fin (2 * m + 1 - 1) // ¬ p i},
        Matrix.toSquareBlockProp M (fun i ↦ ¬ p i) i i) =
        ∏ k ∈ Finset.range m, -((k + 1 : ℕ) : ℂ) := by
      refine Finset.prod_bij (fun i _ ↦ i.1.1 - m)
        (fun i _ ↦ Finset.mem_range.mpr (by have := Nat.not_lt.mp i.2; have := i.1.2; omega))
        (fun i₁ _ i₂ _ heq ↦ by
          have := Nat.not_lt.mp i₁.2; have := Nat.not_lt.mp i₂.2
          exact Subtype.ext (Fin.ext (by omega)))
        (fun k hk ↦ ⟨⟨⟨m + k, by have := Finset.mem_range.mp hk; omega⟩,
          by dsimp only [p]; omega⟩, Finset.mem_univ _, by dsimp only; omega⟩) ?_
      intro i _; have hi := Nat.not_lt.mp i.2
      rw [hdiagZ i]; congr 2; omega
    rw [hprod, Finset.prod_neg, Finset.card_range]
    congr 1; norm_cast; exact Finset.prod_range_add_one_eq_factorial m
  rw [hdetX, hdetZ]; ring

/-- Theorem `thm:1`, Equation `(eqn:odd1)`: for odd $n > 1$ and a primitive $n$-th root of
unity $\zeta \in \mathbb{C}$,
$\sum_{\tau \in D(n - 1)} \mathrm{sign}(\tau) \prod_{j=1}^{n-1} \frac{1}{1 - \zeta^{j - \tau(j)}}
= \frac{(-1)^{(n - 1)/2}}{n} \left(\frac{n - 1}{2}!\right)^2$. -/
theorem sun_identity_one {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (∑ τ : derangements (Fin (n - 1)),
      (Equiv.Perm.sign τ.1 : ℂ) *
        ∏ j : Fin (n - 1), (1 - ζ ^ (((j.1 + 1 : ℤ)) - ((τ.1 j).1 + 1 : ℤ)))⁻¹) =
    (-1 : ℂ) ^ ((n - 1) / 2) / (n : ℂ) * (((((n - 1) / 2).factorial : ℂ)) ^ 2) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := det_scaledMatrixC_eq_mul_det hn hζ (Or.inl rfl)
  rw [det_scaledMatrixC_one hn hodd hζ, det_sunMatrixA_eq_sum_derangements] at h1
  rw [← mul_div_cancel_left₀ (∑ τ : derangements (Fin (n - 1)),
      (Equiv.Perm.sign τ.1 : ℂ) *
        ∏ j : Fin (n - 1), (1 - ζ ^ (((j.1 + 1 : ℤ)) - ((τ.1 j).1 + 1 : ℤ)))⁻¹) hn0, ← h1]
  ring

end FourierEigenProofOne

section FourierEigenProofTwo

/-- The $(n - 1) \times (n - 1)$ matrix $A'$ with zero diagonal and off-diagonal entries
$\frac{1 + \zeta^{(i + 1) - (j + 1)}}{1 - \zeta^{(i + 1) - (j + 1)}}$ for
$0 \le i \neq j < n - 1$. -/
noncomputable def sunMatrixA' (n : ℕ) (ζ : ℂ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
  Matrix.of fun i j : Fin (n - 1) ↦
    if i = j then 0
    else (1 + ζ ^ (((i.1 + 1 : ℤ)) - ((j.1 + 1 : ℤ)))) /
           (1 - ζ ^ (((i.1 + 1 : ℤ)) - ((j.1 + 1 : ℤ))))

@[simp]
theorem sunMatrixA'_apply (n : ℕ) (ζ : ℂ) (i j : Fin (n - 1)) :
    sunMatrixA' n ζ i j =
      if i = j then 0
      else (1 + ζ ^ (((i.1 + 1 : ℤ)) - ((j.1 + 1 : ℤ)))) /
             (1 - ζ ^ (((i.1 + 1 : ℤ)) - ((j.1 + 1 : ℤ)))) := by
  simp [sunMatrixA']

/-- The matrix $A'$ is Hermitian when $n > 0$ and $\zeta$ is a primitive $n$-th root of unity. -/
theorem isHermitian_sunMatrixA' {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    (sunMatrixA' n ζ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp only [sunMatrixA', Matrix.of_apply, Complex.star_def]
  by_cases hji : j = i
  · subst hji; simp
  · have hij : i ≠ j := Ne.symm hji
    simp only [hji, hij, ↓reduceIte, map_div₀, map_add, map_sub, map_one,
      conj_zpow_of_isPrimitiveRoot hn hζ, neg_sub]

/-- The scaled matrix $C'_1 = A' B_1$. -/
noncomputable def scaledMatrixC' (n : ℕ) (ζ : ℂ) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
  sunMatrixA' n ζ * diagFactorB n ζ 1

@[simp]
theorem scaledMatrixC'_def (n : ℕ) (ζ : ℂ) :
    scaledMatrixC' n ζ = sunMatrixA' n ζ * diagFactorB n ζ 1 := by
  simp [scaledMatrixC']

/-- The determinant of $A'$ equals the signed sum over derangements of $\{0, \dots, n - 2\}$
of $\prod_{j=0}^{n-2} \frac{1 + \zeta^{(j + 1) - (\tau(j) + 1)}}{1 - \zeta^{(j + 1) -
(\tau(j) + 1)}}$. -/
theorem det_sunMatrixA'_eq_sum_derangements (n : ℕ) (ζ : ℂ) :
    (sunMatrixA' n ζ).det =
      ∑ τ : derangements (Fin (n - 1)),
        (Equiv.Perm.sign τ.1 : ℂ) *
          ∏ j : Fin (n - 1),
            (1 + ζ ^ (((j.1 + 1 : ℤ)) - ((τ.1 j).1 + 1 : ℤ))) /
              (1 - ζ ^ (((j.1 + 1 : ℤ)) - ((τ.1 j).1 + 1 : ℤ))) :=
  det_offDiag_eq_sum_derangements _

/-- Determinant scaling $\det(C'_1) = n \det(A')$ for $n > 1$ and a primitive $n$-th root of
unity $\zeta$. -/
theorem det_scaledMatrixC'_eq_mul_det {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (scaledMatrixC' n ζ).det = (n : ℂ) * (sunMatrixA' n ζ).det := by
  rw [scaledMatrixC', Matrix.det_mul, det_diagFactorB_eq_natCast hn hζ (Or.inl rfl), mul_comm]

private lemma sum_ico_fourier_one_sub {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {s : ℕ} (hs0 : 1 ≤ s) (hsn : s < n) :
    ∑ j ∈ Finset.Ico 1 n, (1 - ζ ^ j) * ζ ^ (j * s) =
      if s + 1 < n then 0 else -(n : ℂ) := by
  have hico_pow : ∀ {r : ℕ}, 1 ≤ r → r < n → ∑ j ∈ Finset.Ico 1 n, ζ ^ (j * r) = -1 := by
    intro r hr0 hrn
    have hgeom : ∑ j ∈ Finset.range n, (ζ ^ r) ^ j = 0 := by
      rw [geom_sum_eq (hζ.pow_ne_one_of_pos_of_lt (by omega) hrn), ← pow_mul, mul_comm, pow_mul,
        hζ.pow_eq_one, one_pow, sub_self, zero_div]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), pow_zero] at hgeom
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm j r, pow_mul]]
    linear_combination hgeom
  have hterm : ∀ j ∈ Finset.Ico 1 n,
      (1 - ζ ^ j) * ζ ^ (j * s) = ζ ^ (j * s) - ζ ^ (j * (s + 1)) := fun j _ ↦ by
    rw [sub_mul, one_mul, ← pow_add]; congr 2; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hico_pow hs0 hsn]
  split_ifs with hlt
  · rw [hico_pow (by omega) hlt, sub_self]
  · have h1 : (∑ j ∈ Finset.Ico 1 n, ζ ^ (j * (s + 1))) = (n : ℂ) - 1 := by
      have hterm1 : ∀ j ∈ Finset.Ico 1 n, ζ ^ (j * (s + 1)) = 1 := fun j _ ↦ by
        rw [show s + 1 = n by omega, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      rw [Finset.sum_congr rfl hterm1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [h1]; ring

private lemma scaledMatrixC'_mulVec_fourierTruncVec_eq {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (s : ℕ) (i : Fin (n - 1)) :
    (scaledMatrixC' n ζ *ᵥ fourierTruncVec n ζ s) i =
      2 * (scaledMatrixC n ζ 1 *ᵥ fourierTruncVec n ζ s) i -
        ∑ j ∈ (Finset.Ico 1 n).erase (i.1 + 1), (1 - ζ ^ j) * ζ ^ (j * s) := by
  have hsub : n - 1 + 1 = n := by omega
  rw [scaledMatrixC', diagFactorB,
    zero_diag_mul_diag_mulVec (sunMatrixA' n ζ) _ _ (fun k ↦ by simp [sunMatrixA']) i,
    scaledMatrixC_mulVec_apply hn, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_bij (fun j _ ↦ j) (fun j hj ↦ by rwa [hsub] at hj)
    (fun _ _ _ _ h ↦ h) (fun b hb ↦ ⟨b, by rwa [hsub], rfl⟩) ?_
  intro j hj
  simp only [Finset.mem_erase, Finset.mem_Ico] at hj
  have hlt : j - 1 < n - 1 := by omega
  have hj_sub1 : ((j - 1 : ℕ) : ℤ) + 1 = (j : ℤ) := by omega
  have hexp_eq : (((i.1 + 1 : ℤ)) - (((⟨j - 1, hlt⟩ : Fin (n - 1)).1 + 1 : ℤ))) =
      ((i.1 + 1 : ℤ)) - (j : ℤ) := by dsimp only; omega
  have hne : i ≠ ⟨j - 1, hlt⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
  have hden : 1 - ζ ^ (((i.1 + 1 : ℤ)) - (j : ℤ)) ≠ 0 := by
    refine one_sub_zpow_ne_zero hζ ?_
    intro hdvd; obtain ⟨q, hq⟩ := hdvd
    have hi_lt : (i.1 : ℤ) < (n : ℤ) := by omega
    have hj_pos : (1 : ℤ) ≤ (j : ℤ) := by omega
    have hn_gt : (1 : ℤ) < (n : ℤ) := by omega
    rcases le_or_gt q (-1) with hq1 | hq1
    · nlinarith
    · rcases le_or_gt 1 q with hq2 | hq2
      · nlinarith
      · have : q = 0 := by omega
        subst this; omega
  simp only [hlt, ↓reduceDIte, sunMatrixA', Matrix.of_apply, hne, ↓reduceIte, hexp_eq,
    mul_one, zpow_natCast, vecAt1_fourierTruncVec hn ζ s j (by omega) (by omega)]
  rw [hj_sub1]; simp only [zpow_natCast]; field_simp [hden]; ring

/-- Action of $C'_1$ on the truncated Fourier vectors $u_s$ for $1 \le s \le n - 2$ and
$s = n - 1$. -/
theorem scaledMatrixC'_mulVec_fourierTruncVec {n : ℕ} (hn : 1 < n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    (∀ {s : ℕ}, 1 ≤ s → s ≤ n - 2 →
      scaledMatrixC' n ζ *ᵥ fourierTruncVec n ζ s =
        ((n : ℂ) - 2 * (s : ℂ)) • fourierTruncVec n ζ s -
          ((n : ℂ) - 2 * (s : ℂ) - 2) • fourierTruncVec n ζ (s + 1)) ∧
    (scaledMatrixC' n ζ *ᵥ fourierTruncVec n ζ (n - 1) =
      -((n : ℂ) - 2) • fourierTruncVec n ζ (n - 1)) := by
  obtain ⟨hc1_step, hc1_last⟩ := scaledMatrixC_one_mulVec_fourierTruncVec hn hζ
  refine ⟨?_, ?_⟩
  · intro s hs1 hs2
    ext i
    rw [scaledMatrixC'_mulVec_fourierTruncVec_eq hn hζ s i, hc1_step (by omega),
      Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hmem_k : i.1 + 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have herase := eq_sub_of_add_eq' (Finset.add_sum_erase (Finset.Ico 1 n)
      (fun j ↦ (1 - ζ ^ j) * ζ ^ (j * s)) hmem_k)
    have hft : ζ ^ ((i.1 + 1) * s) = fourierTruncVec n ζ s i := rfl
    rw [herase, hft, sum_ico_fourier_one_sub hn hζ hs1 (by omega)]
    split_ifs with hlt
    · have hfk : fourierTruncVec n ζ (s + 1) i = ζ ^ (i.1 + 1) * fourierTruncVec n ζ s i := by
        dsimp only [fourierTruncVec]; rw [← pow_add]; congr 1; ring
      rw [hfk]; ring
    · omega
  · ext i
    rw [scaledMatrixC'_mulVec_fourierTruncVec_eq hn hζ (n - 1) i, hc1_last,
      Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Pi.smul_apply, smul_eq_mul]
    have hmem_k : i.1 + 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have herase := eq_sub_of_add_eq' (Finset.add_sum_erase (Finset.Ico 1 n)
      (fun j ↦ (1 - ζ ^ j) * ζ ^ (j * (n - 1))) hmem_k)
    rw [herase, sum_ico_fourier_one_sub hn hζ (by omega : 1 ≤ n - 1) (by omega : n - 1 < n)]
    split_ifs with hlt
    · omega
    · have hfn : ζ ^ (i.1 + 1) * ζ ^ ((i.1 + 1) * (n - 1)) = 1 := by
        rw [← pow_add]
        have hexp : i.1 + 1 + (i.1 + 1) * (n - 1) = n * (i.1 + 1) := by
          cases n with | zero => omega | succ n' => simp; ring
        rw [hexp, pow_mul, hζ.pow_eq_one, one_pow]
      have hf0 : fourierTruncVec n ζ 0 i = 1 := by simp [fourierTruncVec]
      rw [hf0]; simp only [fourierTruncVec]; linear_combination -hfn

/-- Action of $C'_1$ on $u_0$: for $n > 1$ and a primitive $n$-th root of unity $\zeta$,
$C'_1 u_0 = (2 - n) u_1$. -/
theorem scaledMatrixC'_mulVec_fourierTruncVec_zero {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    scaledMatrixC' n ζ *ᵥ fourierTruncVec n ζ 0 = (2 - (n : ℂ)) • fourierTruncVec n ζ 1 := by
  ext i
  obtain ⟨hc1_step, _⟩ := scaledMatrixC_one_mulVec_fourierTruncVec hn hζ
  rw [scaledMatrixC'_mulVec_fourierTruncVec_eq hn hζ 0 i,
    hc1_step (by omega : 0 < n - 1), Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hgeom : ∑ j ∈ Finset.range n, ζ ^ j = 0 := by
    rw [geom_sum_eq (hζ.ne_one (by omega)), hζ.pow_eq_one, sub_self, zero_div]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), pow_zero] at hgeom
  have hsum_ico : ∑ j ∈ Finset.Ico 1 n, (1 - ζ ^ j) = (n : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linear_combination -hgeom
  have hmem : i.1 + 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have herase : ∑ j ∈ (Finset.Ico 1 n).erase (i.1 + 1), (1 - ζ ^ j) * ζ ^ (j * 0) =
      (n : ℂ) - 1 + ζ ^ (i.1 + 1) := by
    have h0 : ∑ j ∈ (Finset.Ico 1 n).erase (i.1 + 1), (1 - ζ ^ j) * ζ ^ (j * 0) =
        ∑ j ∈ (Finset.Ico 1 n).erase (i.1 + 1), (1 - ζ ^ j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp
    rw [h0, eq_sub_of_add_eq' (Finset.add_sum_erase (Finset.Ico 1 n) (fun j ↦ 1 - ζ ^ j) hmem),
      hsum_ico]
    ring
  rw [herase]
  simp only [fourierTruncVec, mul_zero, pow_zero, mul_one, Nat.cast_zero, sub_zero]
  ring

/-- For every $n > 1$ and primitive $n$-th root of unity $\zeta$, $C'_1 u_0 \neq (1 - n) u_1$. -/
theorem scaledMatrixC'_mulVec_fourierTruncVec_zero_ne_source {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    scaledMatrixC' n ζ *ᵥ fourierTruncVec n ζ 0 ≠ (1 - (n : ℂ)) • fourierTruncVec n ζ 1 := by
  intro heq
  rw [scaledMatrixC'_mulVec_fourierTruncVec_zero hn hζ] at heq
  have h0 : fourierTruncVec n ζ 1 ⟨0, by omega⟩ = 0 := by
    have hcoord := congrFun heq ⟨0, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul] at hcoord
    linear_combination hcoord
  have hne : fourierTruncVec n ζ 1 ⟨0, by omega⟩ ≠ 0 := by
    simp only [fourierTruncVec, zero_add, one_mul, pow_one]
    exact hζ.ne_zero (by omega)
  exact hne h0

/-- Concrete witness at $n = 3$ and $\zeta = e^{2\pi i / 3}$ showing
$C'_1 u_0 = -u_1 \neq -2 u_1$. -/
theorem scaledMatrixC'_zero_counterexample :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    1 < 3 ∧ Odd 3 ∧ IsPrimitiveRoot ζ 3 ∧
      scaledMatrixC' 3 ζ *ᵥ fourierTruncVec 3 ζ 0 = (-1 : ℂ) • fourierTruncVec 3 ζ 1 ∧
      scaledMatrixC' 3 ζ *ᵥ fourierTruncVec 3 ζ 0 ≠ (-2 : ℂ) • fourierTruncVec 3 ζ 1 := by
  intro ζ
  have hζ : IsPrimitiveRoot ζ 3 := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have h0 : scaledMatrixC' 3 ζ *ᵥ fourierTruncVec 3 ζ 0 =
      (-1 : ℂ) • fourierTruncVec 3 ζ 1 := by
    rw [scaledMatrixC'_mulVec_fourierTruncVec_zero (by decide : 1 < 3) hζ,
      show (2 - ((3 : ℕ) : ℂ)) = (-1 : ℂ) by norm_num]
  have hne : scaledMatrixC' 3 ζ *ᵥ fourierTruncVec 3 ζ 0 ≠
      (-2 : ℂ) • fourierTruncVec 3 ζ 1 := by
    have h := scaledMatrixC'_mulVec_fourierTruncVec_zero_ne_source (by decide : 1 < 3) hζ
    rwa [show (1 - ((3 : ℕ) : ℂ)) = (-2 : ℂ) by norm_num] at h
  exact ⟨by decide, by decide, hζ, h0, hne⟩

private lemma prod_range_two_mul_add_one (m : ℕ) :
    ∏ j ∈ Finset.range m, (2 * j + 1) = (2 * m - 1)‼ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    rcases m with _ | m
    · simp
    · have h1 : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
      have h2 : (2 * (m + 1) - 1) + 2 = 2 * (m + 1) + 1 := by omega
      rw [h1, Nat.doubleFactorial_add_two, h2, mul_comm]

private noncomputable def basisMatrixC'1 (m : ℕ) (hm0 : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1)) :
    Matrix (Fin (2 * m + 1 - 1)) (Fin (2 * m + 1 - 1)) ℂ :=
  let b₀ := fourierTruncBasis (by omega : 1 < 2 * m + 1) hζ ⟨0, by omega⟩
  LinearMap.toMatrix b₀ b₀ (Matrix.toLin' (scaledMatrixC' (2 * m + 1) ζ))

private lemma charpoly_basisMatrixC'1 (m : ℕ) (hm0 : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1)) :
    (scaledMatrixC' (2 * m + 1) ζ).charpoly = (basisMatrixC'1 m hm0 hζ).charpoly := by
  dsimp only [basisMatrixC'1]
  rw [LinearMap.charpoly_toMatrix, Matrix.charpoly_toLin']

private lemma det_basisMatrixC'1 (m : ℕ) (hm0 : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1)) :
    (scaledMatrixC' (2 * m + 1) ζ).det = (basisMatrixC'1 m hm0 hζ).det := by
  dsimp only [basisMatrixC'1]
  let b₀ := fourierTruncBasis (by omega : 1 < 2 * m + 1) hζ ⟨0, by omega⟩
  rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix b₀]

private lemma basisMatrixC'1_col_entries {m : ℕ} (hm0 : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1))
    (b₀ : Module.Basis (Fin (2 * m + 1 - 1)) ℂ (Fin (2 * m + 1 - 1) → ℂ))
    (hb0_eval : ∀ k : Fin (2 * m + 1 - 1),
      b₀ k = fourierTruncVec (2 * m + 1) ζ (k.1 + 1)) :
    let M' := LinearMap.toMatrix b₀ b₀ (Matrix.toLin' (scaledMatrixC' (2 * m + 1) ζ))
    ∀ j : Fin (2 * m + 1 - 1), ∀ i : Fin (2 * m + 1 - 1),
      M' i j = (if i = j then ((2 * m + 1 : ℂ) - 2 * ((j.1 + 1 : ℕ) : ℂ)) else 0) +
        (if j.1 + 1 < 2 * m ∧ i.1 = j.1 + 1 then
          -((2 * m + 1 : ℂ) - 2 * ((j.1 + 1 : ℕ) : ℂ) - 2) else 0) := by
  intro M' j i
  obtain ⟨hstep, hlast⟩ := scaledMatrixC'_mulVec_fourierTruncVec (by omega : 1 < 2 * m + 1) hζ
  have hbj := hb0_eval j
  dsimp only [M']
  by_cases hj1 : j.1 + 1 < 2 * m
  · let j1 : Fin (2 * m + 1 - 1) := ⟨j.1 + 1, by omega⟩
    have hbj1 : b₀ j1 = fourierTruncVec (2 * m + 1) ζ (j.1 + 2) := hb0_eval j1
    have hmul : scaledMatrixC' (2 * m + 1) ζ *ᵥ b₀ j =
        ((2 * m + 1 : ℂ) - 2 * ((j.1 + 1 : ℕ) : ℂ)) • b₀ j +
          (-((2 * m + 1 : ℂ) - 2 * ((j.1 + 1 : ℕ) : ℂ) - 2)) • b₀ j1 := by
      rw [hbj, hstep (by omega) (by omega), hbj1, sub_eq_add_neg, neg_smul]; push_cast; ring
    rw [toMatrix_toLin'_col_two b₀ _ j j1 _ _ hmul i]
    have hiff : i = j1 ↔ j.1 + 1 < 2 * m ∧ i.1 = j.1 + 1 :=
      ⟨fun h ↦ ⟨hj1, by rw [h]⟩, fun h ↦ Fin.ext h.2⟩
    simp [hiff]
  · have hdiag_val : -(((2 * m + 1 : ℕ) : ℂ) - 2) =
        (((2 * m + 1 : ℕ) : ℂ) - 2 * ((j.1 + 1 : ℕ) : ℂ)) := by
      rw [show j.1 = 2 * m - 1 by omega, show 2 * m - 1 + 1 = 2 * m by omega]; push_cast; ring
    have hj_eq : j.1 + 1 = 2 * m + 1 - 1 := by omega
    have hmul : scaledMatrixC' (2 * m + 1) ζ *ᵥ b₀ j =
        ((2 * m + 1 : ℂ) - 2 * ((j.1 + 1 : ℕ) : ℂ)) • b₀ j := by
      calc scaledMatrixC' (2 * m + 1) ζ *ᵥ b₀ j
          = scaledMatrixC' (2 * m + 1) ζ *ᵥ fourierTruncVec (2 * m + 1) ζ (2 * m + 1 - 1) := by
            rw [hbj, hj_eq]
        _ = -(((2 * m + 1 : ℕ) : ℂ) - 2) • fourierTruncVec (2 * m + 1) ζ (2 * m + 1 - 1) := hlast
        _ = ((2 * m + 1 : ℂ) - 2 * ((j.1 + 1 : ℕ) : ℂ)) • b₀ j := by
            rw [hdiag_val]; push_cast; congr 1; rw [hbj, hj_eq]
            exact congrArg (fourierTruncVec (2 * m + 1) ζ) (by omega)
    rw [toMatrix_toLin'_col_one b₀ _ j _ hmul i]
    simp [hj1]

private lemma basisMatrixC'1_structure (m : ℕ) (hm0 : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1)) :
    let M' := basisMatrixC'1 m hm0 hζ
    M'.IsLowerTriangular ∧
    (∀ i : Fin (2 * m + 1 - 1), M' i i = ((2 * m + 1 : ℂ) - 2 * ((i.1 + 1 : ℕ) : ℂ))) := by
  intro M'
  have hb0_eval : ∀ k : Fin (2 * m + 1 - 1),
      fourierTruncBasis (by omega : 1 < 2 * m + 1) hζ ⟨0, by omega⟩ k =
        fourierTruncVec (2 * m + 1) ζ (k.1 + 1) := fun k ↦ by
    rw [fourierTruncBasis_apply, fourierEraseIndex_val]; simp
  have hcol := basisMatrixC'1_col_entries hm0 hζ _ hb0_eval
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hlt : i.1 < j.1 := hij
    dsimp only [M', basisMatrixC'1]; rw [hcol j i]; split_ifs <;> first | omega | ring
  · dsimp only [M', basisMatrixC'1]; rw [hcol i i]; split_ifs <;> first | omega | ring

/-- Lower-triangular matrix representation of $C'_1$ in the truncated Fourier basis
$\{u_1, \dots, u_{2m}\}$ for $n = 2m + 1$. -/
theorem basisMatrixC'1_lowerTriangular_entries {m : ℕ} (hm0 : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (2 * m + 1)) :
    let b₀ := fourierTruncBasis (by omega : 1 < 2 * m + 1) hζ ⟨0, by omega⟩
    let M' := LinearMap.toMatrix b₀ b₀ (Matrix.toLin' (scaledMatrixC' (2 * m + 1) ζ))
    M'.IsLowerTriangular ∧
    (∀ i : Fin (2 * m), M' i i = (2 * m + 1 : ℂ) - 2 * ((i.1 + 1 : ℕ) : ℂ)) ∧
    (∀ (j : Fin (2 * m)) (hj : j.1 + 1 < 2 * m),
      M' ⟨j.1 + 1, hj⟩ j = -((2 * m + 1 : ℂ) - 2 * ((j.1 + 1 : ℕ) : ℂ) - 2)) := by
  intro b₀ M'
  have hb0_eval : ∀ k : Fin (2 * m + 1 - 1),
      b₀ k = fourierTruncVec (2 * m + 1) ζ (k.1 + 1) := fun k ↦ by
    dsimp only [b₀]; rw [fourierTruncBasis_apply, fourierEraseIndex_val]; simp
  have hcol := basisMatrixC'1_col_entries hm0 hζ b₀ hb0_eval
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun j hj ↦ ?_⟩
  · have hlt : i.1 < j.1 := hij; dsimp only [M']
    rw [hcol j i]; split_ifs <;> first | omega | ring
  · dsimp only [M']; rw [hcol i i]; split_ifs <;> first | omega | ring
  · dsimp only [M']; rw [hcol j ⟨j.1 + 1, hj⟩]
    have hne : (⟨j.1 + 1, hj⟩ : Fin (2 * m + 1 - 1)) ≠ j :=
      Fin.ne_of_val_ne (by dsimp only; omega)
    simp [hne, hj]

/-- Characteristic polynomial of $C'_1$ for odd $n > 1$ and a primitive $n$-th root of unity
$\zeta$: the eigenvalues of $C'_1$ are the odd integers $\pm 1, \pm 3, \dots, \pm(n - 2)$. -/
theorem charpoly_scaledMatrixC'_one {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (scaledMatrixC' n ζ).charpoly =
      (∏ k ∈ Finset.range ((n - 1) / 2), (Polynomial.X - Polynomial.C ((2 * k + 1 : ℕ) : ℂ))) *
        (∏ k ∈ Finset.range ((n - 1) / 2), (Polynomial.X + Polynomial.C ((2 * k +
          1 : ℕ) : ℂ))) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm0 : 0 < m := by omega
  rw [show (2 * m + 1 - 1) / 2 = m by omega, charpoly_basisMatrixC'1 m hm0 hζ]
  set M' := basisMatrixC'1 m hm0 hζ
  obtain ⟨htri, hdiag⟩ := basisMatrixC'1_structure m hm0 hζ
  rw [charpoly_of_isLowerTriangular M' htri]
  have hprod_range : (∏ i : Fin (2 * m + 1 - 1), (Polynomial.X - Polynomial.C (M' i i))) =
      ∏ k ∈ Finset.range (2 * m),
        (Polynomial.X - Polynomial.C ((2 * m + 1 : ℂ) - 2 * ((k + 1 : ℕ) : ℂ))) := by
    refine Finset.prod_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr (by omega))
      (fun _ _ _ _ heq ↦ Fin.ext heq)
      (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ congrArg (fun x ↦ Polynomial.X - Polynomial.C x) (hdiag i))
  rw [hprod_range]
  conv_lhs => rw [show 2 * m = m + m by omega, Finset.prod_range_add]
  have hfirst : (∏ k ∈ Finset.range m,
      (Polynomial.X - Polynomial.C ((2 * m + 1 : ℂ) - 2 * ((k + 1 : ℕ) : ℂ)))) =
      ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C ((2 * k + 1 : ℕ) : ℂ)) := by
    rw [prod_range_rev_eq m fun k ↦
      (Polynomial.X - Polynomial.C ((2 * m + 1 : ℂ) - 2 * ((k + 1 : ℕ) : ℂ)))]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    congr 2
    rw [show m - 1 - k + 1 = m - k by omega, Nat.cast_sub (by omega : k ≤ m)]
    push_cast; ring
  have hsecond : (∏ k ∈ Finset.range m,
      (Polynomial.X - Polynomial.C ((2 * m + 1 : ℂ) - 2 * ((m + k + 1 : ℕ) : ℂ)))) =
      ∏ k ∈ Finset.range m, (Polynomial.X + Polynomial.C ((2 * k + 1 : ℕ) : ℂ)) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hval : (2 * m + 1 : ℂ) - 2 * ((m + k + 1 : ℕ) : ℂ) = -((2 * k + 1 : ℕ) : ℂ) := by
      push_cast; ring
    rw [hval, map_neg, sub_neg_eq_add]
  rw [hfirst, hsecond]

/-- For odd $n > 1$, a primitive $n$-th root of unity $\zeta$, and $0 \le k < \frac{n - 1}{2}$,
both $(2k + 1)$ and $-(2k + 1)$ are eigenvalues of $C'_1$. -/
theorem hasEigenvalue_scaledMatrixC'_one {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {k : ℕ} (hk : k < (n - 1) / 2) :
    Module.End.HasEigenvalue (scaledMatrixC' n ζ).mulVecLin ((2 * k + 1 : ℕ) : ℂ) ∧
      Module.End.HasEigenvalue (scaledMatrixC' n ζ).mulVecLin (-((2 * k + 1 : ℕ) : ℂ)) := by
  refine ⟨?_, ?_⟩
  · rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin,
      charpoly_scaledMatrixC'_one hn hodd hζ, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero,
      Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    refine Or.inl ⟨k, Finset.mem_range.mpr hk, ?_⟩
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  · rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin,
      charpoly_scaledMatrixC'_one hn hodd hζ, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero,
      Polynomial.eval_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff]
    refine Or.inr ⟨k, Finset.mem_range.mpr hk, ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel]

/-- Determinant of $C'_1$ for odd $n > 1$ and a primitive $n$-th root of unity $\zeta$:
$\det(C'_1) = (-1)^{(n - 1)/2} ((n - 2)!!)^2$. -/
theorem det_scaledMatrixC'_one {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (scaledMatrixC' n ζ).det =
      (-1 : ℂ) ^ ((n - 1) / 2) * ((((n - 2)‼ : ℂ)) ^ 2) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm0 : 0 < m := by omega
  rw [show (2 * m + 1 - 1) / 2 = m by omega, show 2 * m + 1 - 2 = 2 * m - 1 by omega,
    det_basisMatrixC'1 m hm0 hζ]
  set M' := basisMatrixC'1 m hm0 hζ
  obtain ⟨htri, hdiag⟩ := basisMatrixC'1_structure m hm0 hζ
  rw [Matrix.det_of_isLowerTriangular M' htri]
  have hdiag_prod : (∏ i : Fin (2 * m + 1 - 1), M' i i) =
      ∏ k ∈ Finset.range (2 * m), ((2 * m + 1 : ℂ) - 2 * ((k + 1 : ℕ) : ℂ)) := by
    refine Finset.prod_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr (by omega))
      (fun _ _ _ _ heq ↦ Fin.ext heq)
      (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ hdiag i)
  rw [hdiag_prod]
  conv_lhs => rw [show 2 * m = m + m by omega, Finset.prod_range_add]
  have hfirst : (∏ k ∈ Finset.range m, ((2 * m + 1 : ℂ) - 2 * ((k + 1 : ℕ) : ℂ))) =
      (((2 * m - 1)‼ : ℂ)) := by
    rw [prod_range_rev_eq m fun k ↦ ((2 * m + 1 : ℂ) - 2 * ((k + 1 : ℕ) : ℂ))]
    have hcast : (∏ k ∈ Finset.range m,
        ((2 * m + 1 : ℂ) - 2 * (((m - 1 - k : ℕ) + 1 : ℕ) : ℂ))) =
        ∏ k ∈ Finset.range m, ((2 * k + 1 : ℕ) : ℂ) :=
      Finset.prod_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [show m - 1 - k + 1 = m - k by omega, Nat.cast_sub (by omega : k ≤ m)]
        push_cast; ring
    rw [hcast]; norm_cast; exact prod_range_two_mul_add_one m
  have hsecond : (∏ k ∈ Finset.range m, ((2 * m + 1 : ℂ) - 2 * ((m + k + 1 : ℕ) : ℂ))) =
      (-1 : ℂ) ^ m * (((2 * m - 1)‼ : ℂ)) := by
    have hneg : (∏ k ∈ Finset.range m, ((2 * m + 1 : ℂ) - 2 * ((m + k + 1 : ℕ) : ℂ))) =
        ∏ k ∈ Finset.range m, -((2 * k + 1 : ℕ) : ℂ) :=
      Finset.prod_congr rfl fun k _ ↦ by push_cast; ring
    rw [hneg, Finset.prod_neg, Finset.card_range]
    congr 1; norm_cast; exact prod_range_two_mul_add_one m
  rw [hfirst, hsecond]
  calc (((2 * m - 1)‼ : ℂ)) * ((-1 : ℂ) ^ m * (((2 * m - 1)‼ : ℂ)))
      = (-1 : ℂ) ^ m * ((((2 * m - 1)‼ : ℂ)) * (((2 * m - 1)‼ : ℂ))) := by ring
    _ = (-1 : ℂ) ^ m * ((((2 * m - 1)‼ : ℂ)) ^ 2) := by rw [sq]

/-- Theorem `thm:2`, Equation `(eqn:odd2)`: for odd $n > 1$ and a primitive $n$-th root of
unity $\zeta \in \mathbb{C}$,
$\sum_{\tau \in D(n - 1)} \mathrm{sign}(\tau) \prod_{j=1}^{n-1}
\frac{1 + \zeta^{j - \tau(j)}}{1 - \zeta^{j - \tau(j)}} =
(-1)^{(n - 1)/2} \frac{((n - 2)!!)^2}{n}$. -/
theorem sun_identity_two {n : ℕ} (hn : 1 < n) (hodd : Odd n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (∑ τ : derangements (Fin (n - 1)),
      (Equiv.Perm.sign τ.1 : ℂ) *
        ∏ j : Fin (n - 1),
          (1 + ζ ^ (((j.1 + 1 : ℤ)) - ((τ.1 j).1 + 1 : ℤ))) /
            (1 - ζ ^ (((j.1 + 1 : ℤ)) - ((τ.1 j).1 + 1 : ℤ)))) =
    (-1 : ℂ) ^ ((n - 1) / 2) * ((((n - 2)‼ : ℂ)) ^ 2 / (n : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := det_scaledMatrixC'_eq_mul_det hn hζ
  rw [det_scaledMatrixC'_one hn hodd hζ, det_sunMatrixA'_eq_sum_derangements] at h1
  rw [← mul_div_cancel_left₀ (∑ τ : derangements (Fin (n - 1)),
      (Equiv.Perm.sign τ.1 : ℂ) *
        ∏ j : Fin (n - 1),
          (1 + ζ ^ (((j.1 + 1 : ℤ)) - ((τ.1 j).1 + 1 : ℤ))) /
            (1 - ζ ^ (((j.1 + 1 : ℤ)) - ((τ.1 j).1 + 1 : ℤ)))) hn0, ← h1]
  ring

/-- Non-vacuity witness for the standing hypotheses $1 < n$, $\mathrm{Odd}(n)$, and
$\mathrm{IsPrimitiveRoot}(\zeta, n)$ via $n = 3$ and $\zeta = e^{2\pi i / 3}$. -/
theorem sun_identities_nonvacuity_witness :
    ∃ (n : ℕ) (ζ : ℂ), 1 < n ∧ Odd n ∧ IsPrimitiveRoot ζ n :=
  ⟨3, Complex.exp (2 * Real.pi * Complex.I / 3), by decide, by decide,
    by simpa using Complex.isPrimitiveRoot_exp 3 (by decide)⟩

end FourierEigenProofTwo

end Papers.arxiv_2206_05021
