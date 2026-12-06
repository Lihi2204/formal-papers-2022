module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakshith B. R., B. J. Manjunatha,
   "Reciprocal distance energy of complete multipartite graphs", arXiv:2204.09872 (v1),
   https://arxiv.org/abs/2204.09872v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.LinearAlgebra.TraceNorm.RegularBlock
public import Papers.arxiv_2204_09872.GraphMatrices
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Special Partitioned Matrices and Energy Cases (i) and (ii)

Formalization under standard Lean axioms of the partitioned matrix spectrum factorization and
Cases (i)–(ii) of Theorem 2.3 from Rakshith B. R. and B. J. Manjunatha, *Reciprocal distance energy
of complete multipartite graphs*, `arXiv:2204.09872v1`.

## Main declarations

- **Special partitioned matrices and spectral decomposition**: `partitionedMatrix`,
  `partitionedQuotientMatrix`, `partitionedSymmQuotient`,
  `charpoly_partitionedQuotientMatrix_eq_symm`, `charpoly_partitionedMatrix`,
  `roots_charpoly_partitionedMatrix`, `traceNorm_partitionedMatrix_eq_sum_sub_two_mul_negSum`.
- **Partitioned matrix energy cases (i) and (ii)**: `traceNorm_partitionedMatrix_eq_sum`,
  `at_most_one_pos_eigenvalue_iff_traceNorm_eq_two_mul`,
  `traceNorm_partitionedMatrix_eq_two_mul_max`.

## Source correspondence

- Eq. (2.2) (line 228) and Eq. (2.3) (lines 230–232): `charpoly_partitionedMatrix`,
  `roots_charpoly_partitionedMatrix`, `traceNorm_partitionedMatrix_eq_sum_sub_two_mul_negSum`.
- Theorem 2.3(i), (ii) (lines 117–120): `traceNorm_partitionedMatrix_eq_sum`,
  `traceNorm_partitionedMatrix_eq_two_mul_max`.
-/

public section

open scoped Matrix Polynomial InnerProductSpace ComplexOrder

namespace Papers.arxiv_2204_09872

/-! ### 4. Special Partitioned Matrices and Their Matrix Energy -/

section PartitionedMatrix

/-- The partitioned real matrix $M$ on $\sum_{i : \iota} \mathrm{Fin}(p_i)$ whose $(i, i)$
diagonal block is $M_i \in M_{p_i}(\mathbb{R})$ and whose $(i, j)$ off-diagonal block ($i \neq j$)
is the constant matrix $a J_{p_i \times p_j}$. -/
@[nolint defsWithUnderscore]
def partitionedMatrix {ι : Type*} [DecidableEq ι] (p : ι → ℕ)
    (M_diag : ∀ i : ι, Matrix (Fin (p i)) (Fin (p i)) ℝ) (a : ℝ) :
    Matrix (Σ i : ι, Fin (p i)) (Σ i : ι, Fin (p i)) ℝ :=
  Matrix.of fun u v ↦
    if h : u.1 = v.1 then M_diag u.1 u.2 (h ▸ v.2) else a

/-- Definitional expansion of `partitionedMatrix`. -/
theorem partitionedMatrix_def {ι : Type*} [DecidableEq ι] (p : ι → ℕ)
    (M_diag : ∀ i : ι, Matrix (Fin (p i)) (Fin (p i)) ℝ) (a : ℝ) :
    partitionedMatrix p M_diag a =
      Matrix.of fun u v ↦
        if h : u.1 = v.1 then M_diag u.1 u.2 (h ▸ v.2) else a :=
  by rfl

@[simp, grind =]
theorem partitionedMatrix_apply {ι : Type*} [DecidableEq ι] (p : ι → ℕ)
    (M_diag : ∀ i : ι, Matrix (Fin (p i)) (Fin (p i)) ℝ) (a : ℝ)
    (u v : Σ i : ι, Fin (p i)) :
    partitionedMatrix p M_diag a u v =
      if h : u.1 = v.1 then M_diag u.1 u.2 (h ▸ v.2) else a :=
  by rfl

theorem partitionedMatrix_apply_same {ι : Type*} [DecidableEq ι] (p : ι → ℕ)
    (M_diag : ∀ i : ι, Matrix (Fin (p i)) (Fin (p i)) ℝ) (a : ℝ)
    (i : ι) (x y : Fin (p i)) :
    partitionedMatrix p M_diag a ⟨i, x⟩ ⟨i, y⟩ = M_diag i x y := by
  simp

theorem partitionedMatrix_apply_of_ne {ι : Type*} [DecidableEq ι] (p : ι → ℕ)
    (M_diag : ∀ i : ι, Matrix (Fin (p i)) (Fin (p i)) ℝ) (a : ℝ)
    {u v : Σ i : ι, Fin (p i)} (h : u.1 ≠ v.1) :
    partitionedMatrix p M_diag a u v = a := by
  simp [h]

/-- If every diagonal block $M_i$ is symmetric, then `partitionedMatrix p M_diag a` is symmetric. -/
theorem isSymm_partitionedMatrix {ι : Type*} [DecidableEq ι] (p : ι → ℕ)
    {M_diag : ∀ i : ι, Matrix (Fin (p i)) (Fin (p i)) ℝ}
    (hSymm : ∀ i, (M_diag i).IsSymm) (a : ℝ) :
    (partitionedMatrix p M_diag a).IsSymm := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [Matrix.transpose_apply, partitionedMatrix_apply]
  by_cases hij : j = i
  · subst hij
    simp only [↓reduceDIte]
    exact ((hSymm j).apply y x).symm
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

/-- If every diagonal block $M_i$ is symmetric, then `partitionedMatrix p M_diag a` is Hermitian. -/
theorem isHermitian_partitionedMatrix {ι : Type*} [DecidableEq ι] (p : ι → ℕ)
    {M_diag : ∀ i : ι, Matrix (Fin (p i)) (Fin (p i)) ℝ}
    (hSymm : ∀ i, (M_diag i).IsSymm) (a : ℝ) :
    (partitionedMatrix p M_diag a).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_partitionedMatrix p hSymm a)

/-- The trace of `partitionedMatrix p M_diag a` equals the sum of the traces of the blocks $M_i$. -/
theorem trace_partitionedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ)
    (M_diag : ∀ i : ι, Matrix (Fin (p i)) (Fin (p i)) ℝ) (a : ℝ) :
    (partitionedMatrix p M_diag a).trace = ∑ i : ι, (M_diag i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sigma, partitionedMatrix_apply_same]

/-- The $k \times k$ quotient matrix $M'$ of `partitionedMatrix p M_diag a`, with diagonal entries
$r_i$ and off-diagonal entries $a p_j$. -/
@[nolint defsWithUnderscore]
def partitionedQuotientMatrix {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (r : ι → ℝ) (a : ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then r i else a * (p j : ℝ)

/-- Definitional expansion of `partitionedQuotientMatrix`. -/
theorem partitionedQuotientMatrix_def {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (r : ι → ℝ)
    (a : ℝ) :
    partitionedQuotientMatrix p r a =
      Matrix.of fun i j ↦ if i = j then r i else a * (p j : ℝ) :=
  by rfl

@[simp, grind =]
theorem partitionedQuotientMatrix_apply {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (r : ι → ℝ)
    (a : ℝ) (i j : ι) :
    partitionedQuotientMatrix p r a i j = if i = j then r i else a * (p j : ℝ) :=
  by rfl

/-- The symmetrized $k \times k$ matrix $M'' = D_p^{1/2} M' D_p^{-1/2}$, with diagonal entries $r_i$
and off-diagonal entries $a \sqrt{p_i p_j}$. -/
@[nolint defsWithUnderscore]
noncomputable def partitionedSymmQuotient {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (r : ι → ℝ)
    (a : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then r i else a * (Real.sqrt (p i : ℝ) * Real.sqrt (p j : ℝ))

@[simp, grind =]
theorem partitionedSymmQuotient_apply {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (r : ι → ℝ)
    (a : ℝ) (i j : ι) :
    partitionedSymmQuotient p r a i j =
      if i = j then r i else a * (Real.sqrt (p i : ℝ) * Real.sqrt (p j : ℝ)) :=
  by rfl

/-- `partitionedSymmQuotient p r a` is symmetric and hence Hermitian. -/
theorem isSymm_partitionedSymmQuotient {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (r : ι → ℝ)
    (a : ℝ) :
    (partitionedSymmQuotient p r a).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, partitionedSymmQuotient_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    ring

theorem isHermitian_partitionedSymmQuotient {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (r : ι → ℝ)
    (a : ℝ) :
    (partitionedSymmQuotient p r a).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_partitionedSymmQuotient p r a)

/-- When all blocks are nonempty (`∀ i, 1 ≤ p i`), `partitionedQuotientMatrix p r a` is conjugate
to the symmetric matrix `partitionedSymmQuotient p r a` via `diagonal (fun i ↦ √(p i))`, so their
characteristic polynomials coincide. -/
theorem charpoly_partitionedQuotientMatrix_eq_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) (r : ι → ℝ) (a : ℝ) :
    (partitionedQuotientMatrix p r a).charpoly =
      (partitionedSymmQuotient p r a).charpoly := by
  let d : ι → ℝ := fun i ↦ Real.sqrt (p i : ℝ)
  let d_inv : ι → ℝ := fun i ↦ (Real.sqrt (p i : ℝ))⁻¹
  have hd_pos : ∀ i, 0 < d i := fun i ↦
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hp i)))
  let uD : (Matrix ι ι ℝ)ˣ :=
    { val := Matrix.diagonal d
      inv := Matrix.diagonal d_inv
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; funext i; exact mul_inv_cancel₀ (hd_pos i).ne'
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; funext i; exact inv_mul_cancel₀ (hd_pos i).ne' }
  have hconj : uD.val * partitionedQuotientMatrix p r a * uD.inv =
      partitionedSymmQuotient p r a := by
    ext i j
    have hmul : (Matrix.diagonal d * partitionedQuotientMatrix p r a * Matrix.diagonal d_inv) i j =
        d i * partitionedQuotientMatrix p r a i j * d_inv j := by
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change (Matrix.diagonal d * partitionedQuotientMatrix p r a * Matrix.diagonal d_inv) i j = _
    rw [hmul, partitionedQuotientMatrix_apply, partitionedSymmQuotient_apply]
    split_ifs with hij
    · subst hij
      dsimp [d, d_inv]
      rw [mul_comm (Real.sqrt (p i : ℝ)), mul_assoc, mul_inv_cancel₀ (hd_pos i).ne', mul_one]
    · dsimp [d, d_inv]
      have hsq : (p j : ℝ) = Real.sqrt (p j : ℝ) * Real.sqrt (p j : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      have hne : Real.sqrt (p j : ℝ) ≠ 0 := (hd_pos j).ne'
      calc Real.sqrt (p i : ℝ) * (a * (p j : ℝ)) * (Real.sqrt (p j : ℝ))⁻¹
          = Real.sqrt (p i : ℝ) * (a * (Real.sqrt (p j : ℝ) * Real.sqrt (p j : ℝ))) *
              (Real.sqrt (p j : ℝ))⁻¹ := by rw [← hsq]
        _ = a * (Real.sqrt (p i : ℝ) * Real.sqrt (p j : ℝ)) *
              (Real.sqrt (p j : ℝ) * (Real.sqrt (p j : ℝ))⁻¹) := by ring
        _ = a * (Real.sqrt (p i : ℝ) * Real.sqrt (p j : ℝ)) := by
            rw [mul_inv_cancel₀ hne, mul_one]
  rw [← hconj, Matrix.charpoly_mul_comm (uD.val * partitionedQuotientMatrix p r a) uD.inv,
    ← Matrix.mul_assoc, uD.inv_val, Matrix.one_mul]

/-- On `blockConstSubspace p`, multiplication by `partitionedMatrix p M_diag a` (when each $M_i$
has constant row sum $r_i$) acts on block values via `partitionedQuotientMatrix p r a`. -/
theorem mulVec_partitionedMatrix_of_mem_blockConstSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    {M_diag : ∀ i : ι, Matrix (Fin (p i)) (Fin (p i)) ℝ} {r : ι → ℝ}
    (hrow : ∀ i, (M_diag i).HasConstRowSum (r i)) (a : ℝ)
    {x : (Σ i : ι, Fin (p i)) → ℝ} (hx : x ∈ Matrix.blockConstSubspace p)
    (i : ι) (u : Fin (p i)) :
    (partitionedMatrix p M_diag a *ᵥ x) ⟨i, u⟩ =
      (partitionedQuotientMatrix p r a *ᵥ fun j ↦ x ⟨j, ⟨0, hp j⟩⟩) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hterm :
        ∑ v : Fin (p i), partitionedMatrix p M_diag a ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, v⟩ =
          (∑ v : Fin (p i), M_diag i u v) * x ⟨i, ⟨0, hp i⟩⟩ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [partitionedMatrix_apply_same, hx i v ⟨0, hp i⟩]
    rw [hterm, hrow i u, partitionedQuotientMatrix_apply]
    simp
  · have hterm :
        ∑ v : Fin (p j), partitionedMatrix p M_diag a ⟨i, u⟩ ⟨j, v⟩ * x ⟨j, v⟩ =
          ∑ _v : Fin (p j), a * x ⟨j, ⟨0, hp j⟩⟩ := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [partitionedMatrix_apply_of_ne p M_diag a hij, hx j v ⟨0, hp j⟩]
    rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      partitionedQuotientMatrix_apply]
    simp only [hij, ↓reduceIte]
    ring

/-- On `blockZeroSumSubspace p`, multiplication by `partitionedMatrix p M_diag a` acts blockwise as
multiplication by `M_diag i` on each block `i`. -/
theorem mulVec_partitionedMatrix_of_mem_blockZeroSumSubspace {ι : Type*} [Fintype ι]
    [DecidableEq ι] (p : ι → ℕ) (M_diag : ∀ i : ι, Matrix (Fin (p i)) (Fin (p i)) ℝ) (a : ℝ)
    {x : (Σ i : ι, Fin (p i)) → ℝ} (hx : x ∈ Matrix.blockZeroSumSubspace p)
    (i : ι) (u : Fin (p i)) :
    (partitionedMatrix p M_diag a *ᵥ x) ⟨i, u⟩ =
      (M_diag i *ᵥ fun v ↦ x ⟨i, v⟩) u := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Matrix.mulVec, dotProduct]
  have hzero : ∀ j : ι, j ≠ i →
      ∑ v : Fin (p j), partitionedMatrix p M_diag a ⟨i, u⟩ ⟨j, v⟩ * x ⟨j, v⟩ = 0 := by
    intro j hj
    have hcongr :
        ∑ v : Fin (p j), partitionedMatrix p M_diag a ⟨i, u⟩ ⟨j, v⟩ * x ⟨j, v⟩ =
          ∑ v : Fin (p j), a * x ⟨j, v⟩ :=
      Finset.sum_congr rfl fun v _ ↦ by
        rw [partitionedMatrix_apply_of_ne p M_diag a (Ne.symm hj)]
    rw [hcongr, ← Finset.mul_sum, hx j, mul_zero]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ hzero j hj) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [partitionedMatrix_apply_same]

/-- Helper: if a real matrix $M$ on a finite nonempty type `ι` has `M *ᵥ v = μ • v` for a nonzero
vector `v : ι → ℝ`, then `μ ∈ M.charpoly.roots`. -/
theorem mem_charpoly_roots_of_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {v : ι → ℝ} {μ : ℝ} (hv : v ≠ 0) (hmul : M *ᵥ v = μ • v) :
    μ ∈ M.charpoly.roots := by
  have hroot : Polynomial.IsRoot M.charpoly μ := by
    rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
    intro hdet
    have hmul0 : (algebraMap ℝ (Matrix ι ι ℝ) μ - M) *ᵥ v = 0 := by
      ext i
      have hi := congrFun hmul i
      simp only [Matrix.algebraMap_eq_diagonal, Matrix.sub_mulVec, Matrix.mulVec_diagonal,
        Pi.sub_apply, Pi.zero_apply]
      simp [hi]
    have hv0 : v = 0 := by
      let u : (Matrix ι ι ℝ)ˣ := Matrix.nonsingInvUnit _ hdet
      have h1 : (u⁻¹ : (Matrix ι ι ℝ)ˣ).val *ᵥ
          ((algebraMap ℝ (Matrix ι ι ℝ) μ - M) *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, show (u⁻¹ : (Matrix ι ι ℝ)ˣ).val *
            (algebraMap ℝ (Matrix ι ι ℝ) μ - M) = 1 from u.inv_val,
          Matrix.one_mulVec]
      rw [← h1, hmul0, Matrix.mulVec_zero]
    exact hv hv0
  exact (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mpr hroot

/-- Helper: for any real symmetric matrix $M$ on a nonempty `Fin n`, `minEigenvalue` is a root of
`M.charpoly` and equals `eigenvalues₀ ⟨n - 1, _⟩`. -/
theorem minEigenvalue_eq_eigenvalues₀_last {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hSymm : M.IsSymm) :
    hSymm.minEigenvalue =
      (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues₀
        ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let hH := Matrix.isHermitian_iff_isSymm.mpr hSymm
  let llast : Fin (Fintype.card (Fin n)) := ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hmem : hH.eigenvalues₀ llast ∈ Set.range hH.eigenvalues :=
    ⟨e llast, by simp [Matrix.IsHermitian.eigenvalues, e]⟩
  rw [Matrix.IsSymm.minEigenvalue_def]
  apply le_antisymm
  · exact csInf_le (Set.finite_range _).bddBelow hmem
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    exact hH.eigenvalues₀_antitone (Fin.le_def.mpr (by
      have _ := (e.symm u).isLt; have hc := Fintype.card_fin n; dsimp [llast]; omega))

/-- Helper: for any real symmetric matrix $M$ on a nonempty `ι`, every `eigenvalues₀ l` is a root
of `M.charpoly`. -/
theorem eigenvalues₀_mem_charpoly_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hH : M.IsHermitian) (l : Fin (Fintype.card ι)) :
    hH.eigenvalues₀ l ∈ M.charpoly.roots := by
  have h1 : M.charpoly.roots = Multiset.map hH.eigenvalues₀ Finset.univ.val := by
    simpa using hH.roots_charpoly_eq_eigenvalues₀
  rw [h1]
  exact Multiset.mem_map_of_mem _ (Finset.mem_univ l)

/-- Characteristic polynomial factorization for `partitionedMatrix`: when all
diagonal blocks $M_i$ ($1 \le p_i$) are real symmetric with constant row sum $r_i$, the
characteristic polynomial of $M = \mathrm{partitionedMatrix}\ p\ M_{\mathrm{diag}}\ a$ satisfies
$$M.\mathrm{charpoly} \cdot \prod_{i=1}^k (X - C r_i) = M'.\mathrm{charpoly} \cdot
\prod_{i=1}^k M_i.\mathrm{charpoly},$$
so the spectrum of $M$ is obtained from the union of the spectra of $M_1, \dots, M_k$ by deleting
$r_1, \dots, r_k$ and inserting the eigenvalues of $M'$. -/
theorem charpoly_partitionedMatrix {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i)
    {M_diag : ∀ i : Fin k, Matrix (Fin (p i)) (Fin (p i)) ℝ} {r : Fin k → ℝ}
    (hSymm : ∀ i, (M_diag i).IsSymm) (hrow : ∀ i, (M_diag i).HasConstRowSum (r i)) (a : ℝ) :
    (partitionedMatrix p M_diag a).charpoly *
        ∏ i : Fin k, (Polynomial.X - Polynomial.C (r i)) =
      (partitionedQuotientMatrix p r a).charpoly *
        ∏ i : Fin k, (M_diag i).charpoly := by
  let M := partitionedMatrix p M_diag a
  let Q := partitionedQuotientMatrix p r a
  have hConstInv : ∀ x ∈ Matrix.blockConstSubspace p,
      M.mulVecLin x ∈ Matrix.blockConstSubspace p := by
    intro x hx i u v
    simp only [M, Matrix.mulVecLin_apply,
      mulVec_partitionedMatrix_of_mem_blockConstSubspace p hp hrow a hx]
  have hZeroInv : ∀ x ∈ Matrix.blockZeroSumSubspace p,
      M.mulVecLin x ∈ Matrix.blockZeroSumSubspace p := by
    intro x hx i
    have hcol : ∀ z : Fin (p i), ∑ w : Fin (p i), M_diag i w z = r i := fun z ↦ by
      calc ∑ w : Fin (p i), M_diag i w z = ∑ w : Fin (p i), M_diag i z w :=
            Finset.sum_congr rfl fun w _ ↦ (hSymm i).apply z w
        _ = r i := hrow i z
    calc ∑ u : Fin (p i), (M.mulVecLin x) ⟨i, u⟩
        = ∑ u : Fin (p i), ∑ v : Fin (p i), M_diag i u v * x ⟨i, v⟩ := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Matrix.mulVecLin_apply,
            mulVec_partitionedMatrix_of_mem_blockZeroSumSubspace p M_diag a hx i u]
          rfl
      _ = ∑ v : Fin (p i), (∑ u : Fin (p i), M_diag i u v) * x ⟨i, v⟩ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ ↦ (Finset.sum_mul ..).symm
      _ = r i * ∑ v : Fin (p i), x ⟨i, v⟩ := by
          simp_rw [hcol]
          exact (Finset.mul_sum ..).symm
      _ = 0 := by rw [hx i, mul_zero]
  have hM_split :
      M.charpoly =
        Q.charpoly * (M.mulVecLin.restrict hZeroInv).charpoly := by
    rw [← Matrix.charpoly_mulVecLin M,
      LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin
        (Matrix.isCompl_blockConstSubspace_blockZeroSumSubspace p hp) hConstInv hZeroInv]
    congr 1
    have hconj : (Matrix.blockConstEquiv p hp).conj Q.mulVecLin =
        M.mulVecLin.restrict hConstInv := by
      apply LinearMap.ext; intro x; apply Subtype.ext; funext ⟨i, u⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Matrix.blockConstEquiv_apply, Matrix.mulVecLin_apply, LinearMap.restrict_apply]
      exact (mulVec_partitionedMatrix_of_mem_blockConstSubspace p hp hrow a x.2 i u).symm
    rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin]
  let M₀ := partitionedMatrix p M_diag 0
  let Q₀ := partitionedQuotientMatrix p r 0
  have hZeroInv₀ : ∀ x ∈ Matrix.blockZeroSumSubspace p,
      M₀.mulVecLin x ∈ Matrix.blockZeroSumSubspace p := by
    intro x hx i
    have heq : ∀ u, (M₀.mulVecLin x) ⟨i, u⟩ = (M.mulVecLin x) ⟨i, u⟩ := fun u ↦ by
      simp only [M₀, M, Matrix.mulVecLin_apply,
        mulVec_partitionedMatrix_of_mem_blockZeroSumSubspace _ M_diag _ hx i u]
    simp_rw [heq]
    exact hZeroInv x hx i
  have hResEq : M.mulVecLin.restrict hZeroInv = M₀.mulVecLin.restrict hZeroInv₀ := by
    ext x ⟨i, u⟩
    simp only [LinearMap.restrict_apply, Matrix.mulVecLin_apply, M, M₀,
      mulVec_partitionedMatrix_of_mem_blockZeroSumSubspace _ M_diag _ x.2 i u]
  have hConstInv₀ : ∀ x ∈ Matrix.blockConstSubspace p,
      M₀.mulVecLin x ∈ Matrix.blockConstSubspace p := by
    intro x hx i u v
    simp only [M₀, Matrix.mulVecLin_apply,
      mulVec_partitionedMatrix_of_mem_blockConstSubspace p hp hrow 0 hx]
  have hM₀_split :
      M₀.charpoly =
        (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))) *
          (M.mulVecLin.restrict hZeroInv).charpoly := by
    rw [hResEq, ← Matrix.charpoly_mulVecLin M₀,
      LinearMap.charpoly_eq_mul_of_isCompl_invariant M₀.mulVecLin
        (Matrix.isCompl_blockConstSubspace_blockZeroSumSubspace p hp) hConstInv₀ hZeroInv₀]
    congr 1
    have hconj₀ : (Matrix.blockConstEquiv p hp).conj Q₀.mulVecLin =
        M₀.mulVecLin.restrict hConstInv₀ := by
      apply LinearMap.ext; intro x; apply Subtype.ext; funext ⟨i, u⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Matrix.blockConstEquiv_apply, Matrix.mulVecLin_apply, LinearMap.restrict_apply]
      exact (mulVec_partitionedMatrix_of_mem_blockConstSubspace p hp hrow 0 x.2 i u).symm
    have hQ₀_diag : Q₀ = Matrix.diagonal r := by
      ext i j
      simp only [Q₀, partitionedQuotientMatrix_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [← hconj₀, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin, hQ₀_diag,
      Matrix.charpoly_diagonal]
  have hM₀_charpoly : M₀.charpoly = ∏ i : Fin k, (M_diag i).charpoly := by
    have hM₀_eq : M₀ = Matrix.blockDiagonal' M_diag := by
      ext ⟨i, u⟩ ⟨j, v⟩
      by_cases hij : i = j
      · subst hij; simp [M₀]
      · simp [M₀, Matrix.blockDiagonal'_apply, hij]
    rw [hM₀_eq, Matrix.charpoly]
    have hcharmat : (Matrix.blockDiagonal' M_diag).charmatrix =
        Matrix.blockDiagonal' fun i ↦ (M_diag i).charmatrix := by
      ext ⟨i, u⟩ ⟨j, v⟩
      by_cases hij : i = j
      · subst hij
        by_cases huv : u = v
        · subst huv; simp [Matrix.charmatrix_apply_eq]
        · have hne : (⟨i, u⟩ : Σ l, Fin (p l)) ≠ ⟨i, v⟩ := fun h ↦
            huv (eq_of_heq (Sigma.mk.inj h).2)
          simp [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.charmatrix_apply_ne _ _ _ huv]
      · have hne : (⟨i, u⟩ : Σ l, Fin (p l)) ≠ ⟨j, v⟩ := fun h ↦ hij (congrArg Sigma.fst h)
        rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal'_apply,
          Matrix.blockDiagonal'_apply]
        simp [hij]
    rw [hcharmat,
      (Matrix.blockTriangular_blockDiagonal' fun i ↦ (M_diag i).charmatrix).det_fintype]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    let ei : {w : Σ l : Fin k, Fin (p l) // w.1 = i} ≃ Fin (p i) :=
      { toFun := fun w ↦ w.2 ▸ w.1.2
        invFun := fun u ↦ ⟨⟨i, u⟩, rfl⟩
        left_inv := fun ⟨⟨l, u⟩, hl⟩ ↦ by subst hl; rfl
        right_inv := fun _ ↦ rfl }
    rw [Matrix.toSquareBlock_def, ← Matrix.det_reindex_self ei]
    congr 1
    ext u v
    simp [ei]
  calc M.charpoly * ∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))
      = Q.charpoly * ((∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))) *
          (M.mulVecLin.restrict hZeroInv).charpoly) := by
        rw [hM_split]
        ring
    _ = Q.charpoly * M₀.charpoly := by rw [← hM₀_split]
    _ = Q.charpoly * ∏ i : Fin k, (M_diag i).charpoly := by rw [hM₀_charpoly]

/-- Root-multiset form of the spectrum of `partitionedMatrix`: the real root
multiset of $M.\mathrm{charpoly}$ together with $\{r_1, \dots, r_k\}$ equals the real root multiset
of $M''.\mathrm{charpoly}$ together with the disjoint union of the real root multisets of
$M_1.\mathrm{charpoly}, \dots, M_k.\mathrm{charpoly}$. -/
theorem roots_charpoly_partitionedMatrix {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i)
    {M_diag : ∀ i : Fin k, Matrix (Fin (p i)) (Fin (p i)) ℝ} {r : Fin k → ℝ}
    (hSymm : ∀ i, (M_diag i).IsSymm) (hrow : ∀ i, (M_diag i).HasConstRowSum (r i)) (a : ℝ) :
    (partitionedMatrix p M_diag a).charpoly.roots + Finset.univ.val.map r =
      (partitionedSymmQuotient p r a).charpoly.roots +
        (Finset.univ.val.map fun i ↦ (M_diag i).charpoly.roots).sum := by
  have hpoly := charpoly_partitionedMatrix p hp hSymm hrow a
  rw [charpoly_partitionedQuotientMatrix_eq_symm p hp r a] at hpoly
  have hlin_roots : ∀ (s : Finset (Fin k)),
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).roots = s.val.map r := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have h1 : (Polynomial.X - Polynomial.C (r j)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have h2 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))) ≠ 0 :=
        (Polynomial.monic_prod_of_monic s _ fun i _ ↦ Polynomial.monic_X_sub_C _).ne_zero
      rw [Finset.prod_insert hj, Polynomial.roots_mul (mul_ne_zero h1 h2),
        Polynomial.roots_X_sub_C, ih, Finset.insert_val_of_notMem hj, Multiset.map_cons,
        Multiset.singleton_add]
  have hprod_roots : ∀ (s : Finset (Fin k)),
      (∏ i ∈ s, (M_diag i).charpoly).roots =
        (s.val.map fun i ↦ (M_diag i).charpoly.roots).sum := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have h1 : (M_diag j).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
      have h2 : (∏ i ∈ s, (M_diag i).charpoly) ≠ 0 :=
        (Polynomial.monic_prod_of_monic s _ fun i _ ↦ Matrix.charpoly_monic _).ne_zero
      rw [Finset.prod_insert hj, Polynomial.roots_mul (mul_ne_zero h1 h2), ih,
        Finset.insert_val_of_notMem hj, Multiset.map_cons, Multiset.sum_cons]
  have hM_ne : (partitionedMatrix p M_diag a).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hL_ne : (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  have hQ_ne : (partitionedSymmQuotient p r a).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hR_ne : (∏ i : Fin k, (M_diag i).charpoly) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Matrix.charpoly_monic _).ne_zero
  have hroots := congrArg Polynomial.roots hpoly
  rwa [Polynomial.roots_mul (mul_ne_zero hM_ne hL_ne),
    Polynomial.roots_mul (mul_ne_zero hQ_ne hR_ne),
    hlin_roots Finset.univ, hprod_roots Finset.univ] at hroots

/-- For a partitioned matrix $M = M[M_1, \dots, M_k, a]$ with symmetric blocks $M_i$ ($1 \le p_i$)
having constant row sums $r_i \ge 0$ and $\mathrm{trace}(M_i) = 0$, the trace norm satisfies
$$\mathcal{E}(M) = \sum_{i=1}^k \mathcal{E}(M_i) - 2 S^-(M'').$$ -/
theorem traceNorm_partitionedMatrix_eq_sum_sub_two_mul_negSum {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i)
    {M_diag : ∀ i : Fin k, Matrix (Fin (p i)) (Fin (p i)) ℝ} {r : Fin k → ℝ}
    (hSymm : ∀ i, (M_diag i).IsSymm) (hrow : ∀ i, (M_diag i).HasConstRowSum (r i))
    (hr_nonneg : ∀ i, 0 ≤ r i) (htr : ∀ i, (M_diag i).trace = 0) (a : ℝ) :
    (partitionedMatrix p M_diag a).traceNorm =
      (∑ i : Fin k, (M_diag i).traceNorm) -
        2 * negEigenvalueSum (isHermitian_partitionedSymmQuotient p r a) := by
  let hM := isHermitian_partitionedMatrix p hSymm a
  let hQ := isHermitian_partitionedSymmQuotient p r a
  have hM_tr : (partitionedMatrix p M_diag a).trace = 0 := by
    rw [trace_partitionedMatrix]
    exact Finset.sum_eq_zero fun i _ ↦ htr i
  have hroots := roots_charpoly_partitionedMatrix p hp hSymm hrow a
  have hmap := congrArg (fun ms : Multiset ℝ ↦ (ms.map fun x ↦ min x 0).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map] at hmap
  have hr_sum_zero : (Multiset.map ((fun x ↦ min x 0) ∘ r) Finset.univ.val).sum = 0 := by
    rw [← Finset.sum_eq_multiset_sum]
    refine Finset.sum_eq_zero fun i _ ↦ min_eq_right (hr_nonneg i)
  have hblocks_sum :
      ((Finset.univ.val.map fun i : Fin k ↦ (M_diag i).charpoly.roots).sum.map
        fun x ↦ min x 0).sum =
        ∑ i : Fin k, negEigenvalueSum (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)) := by
    have haux : ∀ (s : Finset (Fin k)),
        ((s.val.map fun i : Fin k ↦ (M_diag i).charpoly.roots).sum.map
          fun x ↦ min x 0).sum =
          ∑ i ∈ s, negEigenvalueSum (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.insert_val_of_notMem hj, Multiset.map_cons, Multiset.sum_cons,
          Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert hj,
          negEigenvalueSum_eq_multiset_roots]
    exact haux Finset.univ
  rw [← negEigenvalueSum_eq_multiset_roots hM, ← negEigenvalueSum_eq_multiset_roots hQ,
    hr_sum_zero, add_zero, hblocks_sum] at hmap
  have htr_each : ∀ i : Fin k,
      (M_diag i).traceNorm =
        -2 * negEigenvalueSum (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)) :=
    fun i ↦ traceNorm_eq_neg_two_mul_negEigenvalueSum
      (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)) (htr i)
  rw [traceNorm_eq_neg_two_mul_negEigenvalueSum hM hM_tr, hmap]
  simp_rw [htr_each, ← Finset.mul_sum]
  ring

/-- Helper: quadratic form of `partitionedSymmQuotient p r a` on any vector `x : Fin k → ℝ`. -/
theorem quadForm_partitionedSymmQuotient {k : ℕ} (p : Fin k → ℕ) (r : Fin k → ℝ) (a : ℝ)
    (x : Fin k → ℝ) :
    dotProduct x (partitionedSymmQuotient p r a *ᵥ x) =
      (∑ i : Fin k, (r i - a * (p i : ℝ)) * x i ^ 2) +
        a * (∑ i : Fin k, Real.sqrt (p i : ℝ) * x i) ^ 2 := by
  have hsplit : partitionedSymmQuotient p r a =
      Matrix.diagonal (fun i ↦ r i - a * (p i : ℝ)) +
        Matrix.of (fun i j ↦ a * (Real.sqrt (p i : ℝ) * Real.sqrt (p j : ℝ))) := by
    ext i j
    simp only [partitionedSymmQuotient_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.of_apply]
    split_ifs with hij
    · subst hij
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      ring
    · ring
  rw [hsplit, Matrix.add_mulVec, dotProduct_add]
  congr 1
  · simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Partitioned Matrix Energy Theorem, Case (i)**: for any partitioned matrix
$M = M[M_1, \dots, M_k, a]$ whose real symmetric trace-zero blocks $M_i$ ($1 \le p_i$) have
constant row sums $r_i \ge 0$, if $0 \le a$ and $-a + r_i / p_i \ge 0$ for every $i$, then
$\mathcal{E}(M) = \sum_{i=1}^k \mathcal{E}(M_i)$. -/
theorem traceNorm_partitionedMatrix_eq_sum {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i)
    {M_diag : ∀ i : Fin k, Matrix (Fin (p i)) (Fin (p i)) ℝ} {r : Fin k → ℝ}
    (hSymm : ∀ i, (M_diag i).IsSymm) (hrow : ∀ i, (M_diag i).HasConstRowSum (r i))
    (hr_nonneg : ∀ i, 0 ≤ r i) (htr : ∀ i, (M_diag i).trace = 0) {a : ℝ}
    (ha_nonneg : 0 ≤ a) (ha_le : ∀ i : Fin k, 0 ≤ -a + r i / (p i : ℝ)) :
    (partitionedMatrix p M_diag a).traceNorm = ∑ i : Fin k, (M_diag i).traceNorm := by
  have hpsd : (partitionedSymmQuotient p r a).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_partitionedSymmQuotient p r a) fun x ↦ ?_
    rw [star_trivial, quadForm_partitionedSymmQuotient]
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (mul_nonneg ha_nonneg (sq_nonneg _))
    have hp_pos : (0 : ℝ) < (p i : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hp i))
    have hri : a * (p i : ℝ) ≤ r i := (le_div_iff₀ hp_pos).mp (by linarith [ha_le i])
    exact mul_nonneg (sub_nonneg.mpr hri) (sq_nonneg _)
  rw [traceNorm_partitionedMatrix_eq_sum_sub_two_mul_negSum p hp hSymm hrow hr_nonneg htr a,
    negEigenvalueSum_eq_zero_of_posSemidef hpsd, mul_zero, sub_zero]

/-- Helper: when $-a + r_i / p_i \le 0$ for all $i$, every sorted eigenvalue of
`partitionedSymmQuotient p r a` at index $j \ge 1$ is nonpositive. -/
private lemma eigenvalues₀_partitionedSymmQuotient_nonpos_of_pos_idx {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) {r : Fin k → ℝ} {a : ℝ}
    (ha_ge : ∀ i : Fin k, -a + r i / (p i : ℝ) ≤ 0)
    (j : Fin (Fintype.card (Fin k))) (hj : 1 ≤ j.val) :
    (isHermitian_partitionedSymmQuotient p r a).eigenvalues₀ j ≤ 0 := by
  let D_neg : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i ↦ r i - a * (p i : ℝ)
  let R_one : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i l ↦ a * (Real.sqrt (p i : ℝ) * Real.sqrt (p l : ℝ))
  have hD_herm : D_neg.IsHermitian := by
    ext i l; simp [D_neg, Matrix.diagonal_apply]; split_ifs with hil <;> simp_all
  have hR_herm : R_one.IsHermitian := by
    ext i l; simp only [Matrix.conjTranspose_apply, R_one, Matrix.of_apply, star_trivial]; ring
  have hsum_eq : partitionedSymmQuotient p r a = D_neg + R_one := by
    ext i l
    simp only [partitionedSymmQuotient_apply, D_neg, R_one, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.of_apply]
    split_ifs with hil
    · subst hil; rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; ring
    · ring
  have hD_nonpos : ∀ i : Fin k, r i - a * (p i : ℝ) ≤ 0 := fun i ↦ by
    have hp_pos : (0 : ℝ) < (p i : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hp i))
    exact sub_nonpos.mpr ((div_le_iff₀ hp_pos).mp (by linarith [ha_ge i]))
  have hD_eig_nonpos : hD_herm.eigenvalues₀
      ⟨0, lt_of_lt_of_le zero_lt_one (le_trans hj j.isLt.le)⟩ ≤ 0 := by
    have hkn : Nonempty (Fin k) :=
      ⟨⟨0, by have hc := Fintype.card_fin k; have _ := j.isLt; omega⟩⟩
    rw [← hD_herm.isSymm.maxEigenvalue_eq_eigenvalues₀_zero]
    refine hD_herm.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [zero_mul]
    simp only [D_neg, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hsq : c i * ((r i - a * (p i : ℝ)) * c i) = (r i - a * (p i : ℝ)) * c i ^ 2 := by ring
    rw [hsq]
    exact mul_nonpos_of_nonpos_of_nonneg (hD_nonpos i) (sq_nonneg _)
  have hR_rank : R_one.rank ≤ 1 := by
    have hR_eq : R_one = Matrix.vecMulVec (fun i ↦ a * Real.sqrt (p i : ℝ))
        (fun l ↦ Real.sqrt (p l : ℝ)) := by
      ext i l
      simp [R_one, Matrix.vecMulVec_apply, mul_assoc]
    rw [hR_eq]
    exact Matrix.rank_vecMulVec_le _ _
  have hR_eig_nonpos : hR_herm.eigenvalues₀ j ≤ 0 :=
    hR_herm.eigenvalues₀_nonpos_of_rank_le hR_rank j hj
  have hweyl := hD_herm.eigenvalues₀_add_le hR_herm
    (i := ⟨0, lt_of_lt_of_le zero_lt_one (le_trans hj j.isLt.le)⟩) (j := j) (k := j) (by simp)
  have hcongr : (isHermitian_partitionedSymmQuotient p r a).eigenvalues₀ j =
      (hD_herm.add hR_herm).eigenvalues₀ j := by
    have hcongr_fn : ∀ {A B : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian)
        (hB : B.IsHermitian), A = B → hA.eigenvalues₀ j = hB.eigenvalues₀ j := by
      intro A B hA hB h; subst h; rfl
    exact hcongr_fn (isHermitian_partitionedSymmQuotient p r a) (hD_herm.add hR_herm) hsum_eq
  rw [hcongr]
  linarith

/-- Helper: if a real symmetric matrix $B$ of order $m \ge 1$ has constant row sum $r \ge 0$, at
most one positive eigenvalue, and any positive eigenvalue equals $r$, then removing one copy of $r$
from `B.charpoly.roots` leaves a multiset of nonpositive reals. -/
private lemma exists_erase_root_nonpos_of_at_most_one_pos {m : ℕ} (hm : 1 ≤ m)
    {B : Matrix (Fin m) (Fin m) ℝ} {r : ℝ} (hSymm : B.IsSymm) (hrow : B.HasConstRowSum r)
    (hr_nonneg : 0 ≤ r)
    (hone : ∀ l : Fin (Fintype.card (Fin m)), 1 ≤ l.val →
      (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues₀ l ≤ 0)
    (hnamely : 0 < (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hm⟩ →
      (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hm⟩ = r) :
    ∃ R : Multiset ℝ, B.charpoly.roots = r ::ₘ R ∧ ∀ x ∈ R, x ≤ 0 := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hSymm
  let l0 : Fin (Fintype.card (Fin m)) := ⟨0, by rw [Fintype.card_fin]; exact hm⟩
  have hne_one : (fun _ : Fin m ↦ (1 : ℝ)) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrFun h0 ⟨0, hm⟩)
  have hmem_roots : r ∈ B.charpoly.roots :=
    mem_charpoly_roots_of_mulVec_eq hne_one (by simpa [one_smul] using hrow.mulVec_one)
  have hroots_eq : B.charpoly.roots = Multiset.map hH.eigenvalues₀ Finset.univ.val := by
    simpa using hH.roots_charpoly_eq_eigenvalues₀
  rw [hroots_eq] at hmem_roots ⊢
  obtain ⟨_, _, hl_eq⟩ := Multiset.mem_map.mp hmem_roots
  have htop_eq : hH.eigenvalues₀ l0 = r := by
    rcases le_or_gt (hH.eigenvalues₀ l0) 0 with hle | hlt
    · have hle_top : r ≤ hH.eigenvalues₀ l0 := by
        rw [← hl_eq]
        exact hH.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.zero_le _))
      linarith
    · exact hnamely hlt
  refine ⟨(Finset.univ.erase l0).val.map hH.eigenvalues₀, ?_, ?_⟩
  · rw [← htop_eq, ← Multiset.map_cons,
      ← (Finset.cons_val (Finset.notMem_erase l0 Finset.univ) :
        (Finset.cons l0 (Finset.univ.erase l0) (Finset.notMem_erase l0 _)).val = _)]
    congr 1
    ext x
    simp
  · intro x hx
    obtain ⟨l, hl_er, rfl⟩ := Multiset.mem_map.mp hx
    have hl_er' : l ∈ Finset.univ.erase l0 := hl_er
    have hl_ne : l ≠ l0 := (Finset.mem_erase.mp hl_er').1
    have hl_pos : 1 ≤ l.val := by
      by_contra hlt
      have h0 : l.val = 0 := by omega
      exact hl_ne (Fin.ext h0)
    exact hone l hl_pos

/-- Equivalence between the spectral condition "every `Mᵢ` has at most one positive eigenvalue,
namely `rᵢ`" and the energy identity `(Mᵢ).traceNorm = 2 * rᵢ` when `Mᵢ` is symmetric, trace-zero,
and has constant row sum `rᵢ ≥ 0`. -/
theorem at_most_one_pos_eigenvalue_iff_traceNorm_eq_two_mul {m : ℕ} (hm : 1 ≤ m)
    {B : Matrix (Fin m) (Fin m) ℝ} {r : ℝ} (hSymm : B.IsSymm) (hrow : B.HasConstRowSum r)
    (hr_nonneg : 0 ≤ r) (htr : B.trace = 0) :
    ((∀ l : Fin (Fintype.card (Fin m)), 1 ≤ l.val →
        (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues₀ l ≤ 0) ∧
      (0 < (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hm⟩ →
        (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hm⟩ = r)) ↔
      B.traceNorm = 2 * r := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hSymm
  let l0 : Fin (Fintype.card (Fin m)) := ⟨0, by rw [Fintype.card_fin]; exact hm⟩
  have htr_roots : B.charpoly.roots.sum = 0 := by
    have h1 : B.charpoly.roots = Multiset.map hH.eigenvalues Finset.univ.val := by
      simpa using hH.roots_charpoly_eq_eigenvalues
    rw [h1, ← Finset.sum_eq_multiset_sum]
    simpa [htr] using hH.trace_eq_sum_eigenvalues.symm
  have htn_roots : B.traceNorm = (B.charpoly.roots.map abs).sum := by
    rw [hH.traceNorm_eq_sum_abs_eigenvalues, hH.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    simp [Finset.sum_eq_multiset_sum]
  constructor
  · rintro ⟨hone, hnamely⟩
    obtain ⟨R, hR_eq, hR_nonpos⟩ :=
      exists_erase_root_nonpos_of_at_most_one_pos hm hSymm hrow hr_nonneg hone hnamely
    rw [hR_eq, Multiset.sum_cons] at htr_roots
    have hR_sum : R.sum = -r := by linarith
    rw [htn_roots, hR_eq, Multiset.map_cons, Multiset.sum_cons, abs_of_nonneg hr_nonneg]
    have hR_abs : (R.map abs).sum = -(R.sum) := by
      have hcongr : R.map abs = R.map Neg.neg :=
        Multiset.map_congr rfl fun x hx ↦ abs_of_nonpos (hR_nonpos x hx)
      rw [hcongr, Multiset.sum_map_neg]
      simp [Multiset.map_id']
    linarith
  · intro htn_eq
    have hne_one : (fun _ : Fin m ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hm⟩)
    have hmem_roots : r ∈ B.charpoly.roots :=
      mem_charpoly_roots_of_mulVec_eq hne_one (by simpa [one_smul] using hrow.mulVec_one)
    obtain ⟨R, hR_eq⟩ := Multiset.exists_cons_of_mem hmem_roots
    rw [hR_eq, Multiset.sum_cons] at htr_roots
    rw [hR_eq, Multiset.map_cons, Multiset.sum_cons, abs_of_nonneg hr_nonneg] at htn_roots
    have hR_sum_nonneg : (R.map fun x ↦ |x| + x).sum = 0 := by
      have hsplit : (R.map fun x ↦ |x| + x).sum = (R.map abs).sum + R.sum := by
        clear htr_roots htn_roots htn_eq hR_eq
        induction R using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp [ih]; ring
      linarith
    have hR_nonpos : ∀ x ∈ R, x ≤ 0 := by
      intro x hx
      have hge0 : ∀ y ∈ R, 0 ≤ |y| + y := fun y _ ↦ by
        linarith [neg_le_abs y]
      have hmem : |x| + x ∈ R.map fun y ↦ |y| + y := Multiset.mem_map_of_mem _ hx
      have hzero : |x| + x = 0 := by
        by_contra hne
        have hpos : 0 < |x| + x := lt_of_le_of_ne (hge0 x hx) (Ne.symm hne)
        obtain ⟨R', hR'⟩ := Multiset.exists_cons_of_mem hmem
        have hsum_pos : 0 < (R.map fun y ↦ |y| + y).sum := by
          rw [hR', Multiset.sum_cons]
          have : 0 ≤ R'.sum := Multiset.sum_nonneg fun z hz ↦ by
            have : z ∈ R.map fun y ↦ |y| + y := by rw [hR']; exact Multiset.mem_cons_of_mem hz
            obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp this
            exact hge0 y hy
          linarith
        linarith
      linarith [le_abs_self x]
    have hroots₀ : B.charpoly.roots = Multiset.map hH.eigenvalues₀ Finset.univ.val := by
      simpa using hH.roots_charpoly_eq_eigenvalues₀
    have hmem_l0 : hH.eigenvalues₀ l0 ∈ B.charpoly.roots :=
      eigenvalues₀_mem_charpoly_roots hH l0
    have htop_eq : hH.eigenvalues₀ l0 = r := by
      rw [hR_eq, Multiset.mem_cons] at hmem_l0
      rcases hmem_l0 with htop | htop_R
      · exact htop
      · have hle0 := hR_nonpos _ htop_R
        have hge_r : r ≤ hH.eigenvalues₀ l0 := by
          rw [hroots₀] at hmem_roots
          obtain ⟨l, _, rfl⟩ := Multiset.mem_map.mp hmem_roots
          exact hH.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.zero_le _))
        linarith
    refine ⟨fun l hl ↦ ?_, fun _ ↦ htop_eq⟩
    have hl_ne : l ≠ l0 := fun h ↦ by
      have : l.val = 0 := congrArg Fin.val h
      omega
    have hl_mem : hH.eigenvalues₀ l ∈ (Finset.univ.erase l0).val.map hH.eigenvalues₀ :=
      Multiset.mem_map_of_mem _ (Finset.mem_erase.mpr ⟨hl_ne, Finset.mem_univ l⟩)
    have hR_eq_er : R = (Finset.univ.erase l0).val.map hH.eigenvalues₀ := by
      have h1 : r ::ₘ R = r ::ₘ ((Finset.univ.erase l0).val.map hH.eigenvalues₀) := by
        rw [← hR_eq, hroots₀, ← htop_eq, ← Multiset.map_cons,
          ← (Finset.cons_val (Finset.notMem_erase l0 Finset.univ) :
            (Finset.cons l0 (Finset.univ.erase l0) (Finset.notMem_erase l0 _)).val = _)]
        congr 1
        ext x
        simp
      exact (Multiset.cons_inj_right r).mp h1
    rw [← hR_eq_er] at hl_mem
    exact hR_nonpos _ hl_mem

/-- **Partitioned Matrix Energy Theorem, Case (ii)**: for any partitioned
matrix $M = M[M_1, \dots, M_k, a]$ whose real symmetric trace-zero blocks $M_i$ ($1 \le p_i$) have
constant row sums $r_i \ge 0$, if each $M_i$ has at most one positive eigenvalue, namely $r_i$, and
$-a + r_i / p_i \le 0$ for every $i$, then $\mathcal{E}(M) = 2 \lambda_1(M)$. -/
theorem traceNorm_partitionedMatrix_eq_two_mul_max {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i)
    {M_diag : ∀ i : Fin k, Matrix (Fin (p i)) (Fin (p i)) ℝ} {r : Fin k → ℝ}
    (hSymm : ∀ i, (M_diag i).IsSymm) (hrow : ∀ i, (M_diag i).HasConstRowSum (r i))
    (hr_nonneg : ∀ i, 0 ≤ r i) (htr : ∀ i, (M_diag i).trace = 0)
    (hone : ∀ i (l : Fin (Fintype.card (Fin (p i)))), 1 ≤ l.val →
      (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)).eigenvalues₀ l ≤ 0)
    (hnamely : ∀ i,
      0 < (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp i⟩ →
        (Matrix.isHermitian_iff_isSymm.mpr (hSymm i)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp i⟩ = r i)
    {a : ℝ} (ha_ge : ∀ i : Fin k, -a + r i / (p i : ℝ) ≤ 0) :
    (partitionedMatrix p M_diag a).traceNorm =
      2 * (isSymm_partitionedMatrix p hSymm a).maxEigenvalue := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hEmpty : IsEmpty (Σ i : Fin 0, Fin (p i)) := ⟨fun ⟨i, _⟩ ↦ Fin.elim0 i⟩
    have htn : (partitionedMatrix p M_diag a).traceNorm = 0 := by
      rw [(isHermitian_partitionedMatrix p hSymm a).traceNorm_eq_sum_abs_eigenvalues]
      simp
    have hmax : (isSymm_partitionedMatrix p hSymm a).maxEigenvalue = 0 := by
      rw [Matrix.IsSymm.maxEigenvalue_def, Set.range_eq_empty]
      simp
    rw [htn, hmax, mul_zero]
  · let M := partitionedMatrix p M_diag a
    let hM_symm := isSymm_partitionedMatrix p hSymm a
    let hM := Matrix.isHermitian_iff_isSymm.mpr hM_symm
    let Q := partitionedSymmQuotient p r a
    let hQ := isHermitian_partitionedSymmQuotient p r a
    have hR : ∀ i : Fin k, ∃ R : Multiset ℝ,
        (M_diag i).charpoly.roots = r i ::ₘ R ∧ ∀ x ∈ R, x ≤ 0 := fun i ↦
      exists_erase_root_nonpos_of_at_most_one_pos (hp i) (hSymm i) (hrow i) (hr_nonneg i)
        (hone i) (hnamely i)
    choose R hR_eq hR_nonpos using hR
    have hroots := roots_charpoly_partitionedMatrix p hp hSymm hrow a
    have hblocks :
        (Finset.univ.val.map fun i : Fin k ↦ (M_diag i).charpoly.roots).sum =
          Finset.univ.val.map r + (Finset.univ.val.map R).sum := by
      have haux : ∀ s : Finset (Fin k),
          (s.val.map fun i : Fin k ↦ (M_diag i).charpoly.roots).sum =
            s.val.map r + (s.val.map R).sum := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.insert_val_of_notMem hj, Multiset.map_cons, Multiset.sum_cons, ih,
            Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, hR_eq j, Multiset.cons_add,
            Multiset.cons_add]
          abel_nf
      exact haux Finset.univ
    rw [hblocks, ← add_assoc, add_comm Q.charpoly.roots _, add_assoc] at hroots
    rw [add_comm (partitionedMatrix p M_diag a).charpoly.roots (Finset.univ.val.map r)] at hroots
    have hM_roots : M.charpoly.roots = Q.charpoly.roots + (Finset.univ.val.map R).sum :=
      add_left_cancel hroots
    let q0 : Fin (Fintype.card (Fin k)) := ⟨0, by rw [Fintype.card_fin]; exact hk⟩
    have hQ_roots : Q.charpoly.roots = hQ.eigenvalues₀ q0 ::ₘ
        ((Finset.univ.erase q0).val.map hQ.eigenvalues₀) := by
      have h1 : Q.charpoly.roots = Multiset.map hQ.eigenvalues₀ Finset.univ.val := by
        simpa using hQ.roots_charpoly_eq_eigenvalues₀
      rw [h1, ← Multiset.map_cons,
        ← (Finset.cons_val (Finset.notMem_erase q0 Finset.univ) :
          (Finset.cons q0 (Finset.univ.erase q0) (Finset.notMem_erase q0 _)).val = _)]
      congr 1
      ext x
      simp
    have hq0_nonneg : 0 ≤ hQ.eigenvalues₀ q0 := by
      have hQ_tr_nonneg : 0 ≤ Q.trace := by
        rw [Matrix.trace]
        exact Finset.sum_nonneg fun i _ ↦ by simpa [Q] using hr_nonneg i
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
      have hsum : ∑ l : Fin (Fintype.card (Fin k)), hQ.eigenvalues₀ l = Q.trace := by
        have heq : ∑ u : Fin k, hQ.eigenvalues u = Q.trace := by
          simpa using hQ.trace_eq_sum_eigenvalues.symm
        rw [← heq, ← e.sum_comp]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [Matrix.IsHermitian.eigenvalues₀, e]
      have hrest_nonpos : ∑ l ∈ Finset.univ.erase q0, hQ.eigenvalues₀ l ≤ 0 := by
        refine Finset.sum_nonpos fun l hl ↦ ?_
        have hl_ne : l ≠ q0 := (Finset.mem_erase.mp hl).1
        have hl_pos : 1 ≤ l.val := by
          by_contra h
          have hl0 : l.val = 0 := by omega
          exact hl_ne (Fin.ext hl0)
        exact eigenvalues₀_partitionedSymmQuotient_nonpos_of_pos_idx p hp ha_ge l hl_pos
      rw [← Finset.add_sum_erase Finset.univ hQ.eigenvalues₀ (Finset.mem_univ q0)] at hsum
      linarith
    let R_all : Multiset ℝ :=
      ((Finset.univ.erase q0).val.map hQ.eigenvalues₀) + (Finset.univ.val.map R).sum
    have hM_split : M.charpoly.roots = hQ.eigenvalues₀ q0 ::ₘ R_all := by
      rw [hM_roots, hQ_roots, Multiset.cons_add]
    have hR_all_nonpos : ∀ x ∈ R_all, x ≤ 0 := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hxQ | hxR
      · obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.mp hxQ
        have hl' : l ∈ Finset.univ.erase q0 := hl
        have hl_ne : l ≠ q0 := (Finset.mem_erase.mp hl').1
        have hl_pos : 1 ≤ l.val := by
          by_contra h
          have hl0 : l.val = 0 := by omega
          exact hl_ne (Fin.ext hl0)
        exact eigenvalues₀_partitionedSymmQuotient_nonpos_of_pos_idx p hp ha_ge l hl_pos
      · have hsum_eq : (Finset.univ.val.map R).sum = ∑ i : Fin k, R i := by
          rw [← Finset.sum_eq_multiset_sum]
        rw [hsum_eq, Multiset.mem_sum] at hxR
        obtain ⟨i, _, hi⟩ := hxR
        exact hR_nonpos i x hi
    have hM_tr : M.trace = 0 := by
      rw [trace_partitionedMatrix]
      exact Finset.sum_eq_zero fun i _ ↦ htr i
    have hM_tr_roots : M.charpoly.roots.sum = 0 := by
      have h1 : M.charpoly.roots = Multiset.map hM.eigenvalues Finset.univ.val := by
        simpa using hM.roots_charpoly_eq_eigenvalues
      rw [h1, ← Finset.sum_eq_multiset_sum]
      simpa using hM.trace_eq_sum_eigenvalues.symm.trans hM_tr
    have hM_tn : M.traceNorm = (M.charpoly.roots.map abs).sum := by
      rw [hM.traceNorm_eq_sum_abs_eigenvalues, hM.roots_charpoly_eq_eigenvalues, Multiset.map_map]
      simp only [RCLike.ofReal_real_eq_id, Function.id_comp]
      exact (Finset.sum_eq_multiset_sum Finset.univ (fun x ↦ |hM.eigenvalues x|)).symm
    have hR_all_sum : R_all.sum = -(hQ.eigenvalues₀ q0) := by
      rw [hM_split, Multiset.sum_cons] at hM_tr_roots
      linarith
    have hR_all_abs : (R_all.map abs).sum = hQ.eigenvalues₀ q0 := by
      have hcongr : R_all.map abs = R_all.map Neg.neg :=
        Multiset.map_congr rfl fun x hx ↦ abs_of_nonpos (hR_all_nonpos x hx)
      rw [hcongr, Multiset.sum_map_neg]
      simp [Multiset.map_id', hR_all_sum]
    have htn_eq : M.traceNorm = 2 * hQ.eigenvalues₀ q0 := by
      rw [hM_tn, hM_split, Multiset.map_cons, Multiset.sum_cons, abs_of_nonneg hq0_nonneg,
        hR_all_abs]
      ring
    have hneV : Nonempty (Σ i : Fin k, Fin (p i)) := ⟨⟨⟨0, hk⟩, ⟨0, hp ⟨0, hk⟩⟩⟩⟩
    have hmax_eq : hM_symm.maxEigenvalue = hQ.eigenvalues₀ q0 := by
      rw [hM_symm.maxEigenvalue_eq_eigenvalues₀_zero]
      let m0 : Fin (Fintype.card (Σ i : Fin k, Fin (p i))) := ⟨0, Fintype.card_pos⟩
      have hM_roots₀ : M.charpoly.roots = Multiset.map hM.eigenvalues₀ Finset.univ.val := by
        simpa using hM.roots_charpoly_eq_eigenvalues₀
      have hm0_mem : hM.eigenvalues₀ m0 ∈ M.charpoly.roots := eigenvalues₀_mem_charpoly_roots hM m0
      have hq0_mem : hQ.eigenvalues₀ q0 ∈ M.charpoly.roots := by
        rw [hM_split]; exact Multiset.mem_cons_self _ _
      rw [hM_roots₀] at hq0_mem
      obtain ⟨m', _, hm'_eq⟩ := Multiset.mem_map.mp hq0_mem
      have hle_m0 : hQ.eigenvalues₀ q0 ≤ hM.eigenvalues₀ m0 := by
        rw [← hm'_eq]
        exact hM.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.zero_le _))
      rw [hM_split, Multiset.mem_cons] at hm0_mem
      rcases hm0_mem with heq | hm0_R
      · exact heq
      · exact le_antisymm ((hR_all_nonpos _ hm0_R).trans hq0_nonneg) hle_m0
    rw [htn_eq, hmax_eq]


end PartitionedMatrix

end Papers.arxiv_2204_09872
