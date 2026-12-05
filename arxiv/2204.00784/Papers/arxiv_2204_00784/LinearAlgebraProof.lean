module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somenath Biswas, "Various proofs of the
   Fundamental Theorem of Markov Chains", arXiv:2204.00784, https://arxiv.org/abs/2204.00784.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2204_00784.Preliminaries

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Linear Algebra Proof of the Fundamental Theorem of Markov Chains

This module formalizes Section 5 of Somenath Biswas, *"Various proofs of the Fundamental Theorem of
Markov Chains"* (`arXiv:2204.00784v1`), giving a self-contained linear-algebraic proof of the
Fundamental Theorem of Finite Markov Chains via Perron's theorem and the complex Jordan canonical
form, under standard Lean axioms.

## Main declarations (`Papers.«arxiv-2204.00784».*`)

* **Perron's theorem for positive real square matrices**: `IsPositiveMatrix.transpose`,
  `IsPositiveMatrix.isPrimitive`, `IsPositiveMatrix.isIrreducible`,
  `IsPositiveMatrix.perronRoot_pos`, `IsPositiveMatrix.exists_pos_eigenvector`,
  `IsPositiveMatrix.exists_probDist_eigenvector`,
  `IsPositiveMatrix.rootMultiplicity_charpoly_perronRoot`,
  `IsPositiveMatrix.rootMultiplicity_charpoly_map_ofReal_perronRoot`,
  `IsPositiveMatrix.finrank_ker_sub_perronRoot`,
  `IsPositiveMatrix.finrank_ker_map_ofReal_sub_perronRoot`,
  `IsPositiveMatrix.norm_lt_perronRoot_of_mem_spectrum`,
  `IsPositiveMatrix.abs_lt_perronRoot_of_mem_spectrum_real`, `perron_theorem_positive_matrix`.
* **Dominant eigenvalue $1$ of a positive stochastic matrix**: `mulVec_ones_of_isStochasticMatrix`,
  `one_mem_spectrum_of_isStochasticMatrix`, `transpose_charpoly_and_spectrum_eq`,
  `vecMul_dotProduct_ones_of_isStochasticMatrix`, `not_isProbDist_smul_of_ne_one`,
  `eq_one_of_isProbDist_transpose_mulVec_eq_smul`, `perronRoot_eq_one_of_positive_stochastic`,
  `dominant_eigenvalue_one_of_positive_stochastic`.
* **Jordan canonical form and Jordan block power limit**: `upperJordanBlock_pow_binomial_shift`,
  `tendsto_upperJordanBlock_pow_zero_of_norm_lt_one`, `jordanLimitMatrix`,
  `jordanLimitMatrix_rank_eq_one`, `exists_jordan_form_and_tendsto_jordanLimitMatrix`.
* **Rank-one stochastic limit $P^\infty = \Pi$, stationarity, uniqueness, positivity, and the
  Fundamental Theorem**: `isStochasticMatrix_of_tendsto`,
  `exists_tendsto_pow_isStochasticMatrix_and_rank_one`,
  `exists_eq_stationaryMatrix_of_isStochasticMatrix_of_rank_le_one`,
  `exists_eq_stationaryMatrix_of_isStochasticMatrix_of_rank_one`, `mul_self_eq_of_tendsto_pow`,
  `isStationaryMeasure_of_stationaryMatrix_mul_eq`,
  `unique_and_pos_stationary_of_positive_stochastic`, `exists_stationary_limit_linear_algebra`,
  `fundamental_theorem_linear_algebra`, `tendsto_chainDist_linear_algebra`.
* **Non-degenerate multi-state witnesses**: `jordan_limit_witness_flipChainFinTwo`,
  `lazyDirectedThreeCycle`, `fundamental_theorem_witness_lazyDirectedThreeCycle`.

## Source correspondence

* `markov-thm-5.tex`, Section 5 ("Linear algebra proof of the
  Fundamental Theorem", lines 1241–1384):
  * Theorem 14 (`[(Perron)]`, lines 1250–1260): `perron_theorem_positive_matrix`.
  * Dominant eigenvalue $1$, transpose spectral equality, and probability-distribution preservation
    contradiction (lines 1261–1276): `mulVec_ones_of_isStochasticMatrix`,
    `transpose_charpoly_and_spectrum_eq`, `eq_one_of_isProbDist_transpose_mulVec_eq_smul`,
    `perronRoot_eq_one_of_positive_stochastic`, `dominant_eigenvalue_one_of_positive_stochastic`.
  * Complex Jordan canonical decomposition $P = M J M^{-1}$, binomial formula for $J_i^n$, and
    Eq. (17) `\label{j-infinity}` ($J^\infty = \lim_{n \to \infty} J^n$, lines 1311–1352):
    `upperJordanBlock_pow_binomial_shift`, `tendsto_upperJordanBlock_pow_zero_of_norm_lt_one`,
    `jordanLimitMatrix`, `jordanLimitMatrix_rank_eq_one`,
    `exists_jordan_form_and_tendsto_jordanLimitMatrix`.
  * Rank-one stochastic limit $P^\infty = M J^\infty M^{-1}$, Eq. (18) `\label{p-infinity}`
    ($P^\infty = \Pi$), stationarity $\pi P = \pi$ from $P^\infty P = P^\infty$, uniqueness and
    full support via Perron's theorem on $P^T$, and Theorem 1 via linear algebra (lines 1353–1384):
    `exists_tendsto_pow_isStochasticMatrix_and_rank_one`,
    `exists_eq_stationaryMatrix_of_isStochasticMatrix_of_rank_one`,
    `mul_self_eq_of_tendsto_pow`, `unique_and_pos_stationary_of_positive_stochastic`,
    `exists_stationary_limit_linear_algebra`, `fundamental_theorem_linear_algebra`,
    `tendsto_chainDist_linear_algebra`.
-/

@[expose] public section

open scoped BigOperators Matrix NNReal ENNReal Topology Polynomial ProbabilityTheory
open Filter Finset Function MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_00784

/-! ### 1. Perron's theorem for positive real square matrices -/

section PerronTheorem

/-- The transpose of a positive real square matrix is positive. -/
lemma IsPositiveMatrix.transpose {Ω : Type*} {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A) :
    IsPositiveMatrix Aᵀ := fun i j ↦ hA j i

/-- Every positive real square matrix on a finite state space is primitive. -/
lemma IsPositiveMatrix.isPrimitive {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A) : A.IsPrimitive :=
  (isErgodic_iff_isPrimitive A).mp hA.isErgodic

/-- Every positive real square matrix is irreducible. -/
lemma IsPositiveMatrix.isIrreducible {Ω : Type*} {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A) :
    A.IsIrreducible :=
  (isGraphIrreducible_iff_isIrreducible A).mp hA.isErgodic.1

/-- The Perron root (spectral radius) of a positive real square matrix on a nonempty finite state
space is strictly positive. -/
theorem IsPositiveMatrix.perronRoot_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A) : 0 < A.perronRoot :=
  Matrix.perronRoot_pos_of_isIrreducible hA.isIrreducible

/-- Every positive real square matrix on a nonempty finite state space has a strictly positive real
right eigenvector for `A.perronRoot`. -/
theorem IsPositiveMatrix.exists_pos_eigenvector {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A) :
    ∃ v : Ω → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = A.perronRoot • v := by
  obtain ⟨r, _, hr_eq, v, _, hv, _, hAv, _, _⟩ :=
    hA.isIrreducible.exists_normalized_perron_eigenvectors
  exact ⟨v, hv, hr_eq ▸ hAv⟩

/-- Normalizing a strictly positive eigenvector of a positive real square matrix yields a strictly
positive eigenvector for `A.perronRoot` whose coordinates form a probability distribution. -/
theorem IsPositiveMatrix.exists_probDist_eigenvector {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A) :
    ∃ μ : Ω → ℝ, IsProbDist μ ∧ (∀ i, 0 < μ i) ∧ A *ᵥ μ = A.perronRoot • μ := by
  obtain ⟨v, hv, hAv⟩ := hA.exists_pos_eigenvector
  set s : ℝ := ∑ i : Ω, v i
  have hs_pos : 0 < s := Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  refine ⟨s⁻¹ • v, ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hv i).le, ?_⟩,
    fun i ↦ mul_pos (inv_pos.mpr hs_pos) (hv i), ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs_pos.ne'
  · rw [Matrix.mulVec_smul, hAv, smul_comm]

private lemma rootMultiplicity_map_eq_one_of_eq_one {K L : Type*} [Field K] [Field L]
    (f : K →+* L) {p : K[X]} {r : K} (hmult : p.rootMultiplicity r = 1) :
    (p.map f).rootMultiplicity (f r) = 1 := by
  classical
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hmult
  have hroot : p.IsRoot r := (Polynomial.rootMultiplicity_pos hp0).mp (by omega)
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hq0 : q ≠ 0 := fun h0 ↦ hp0 (by rw [hq, h0, mul_zero])
  have hmul : ((Polynomial.X - Polynomial.C r) * q).rootMultiplicity r = 1 := hq ▸ hmult
  rw [Polynomial.rootMultiplicity_mul (hq ▸ hp0), Polynomial.rootMultiplicity_X_sub_C,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hmul
  have hq_mult : q.rootMultiplicity r = 0 := by omega
  have hq_nroot : ¬ q.IsRoot r := fun hr ↦ by
    have hpos := (Polynomial.rootMultiplicity_pos hq0).mpr hr
    omega
  have hmap : p.map f = (Polynomial.X - Polynomial.C (f r)) * q.map f := by
    rw [hq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hqmap0 : q.map f ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr hq0
  have hprod0 : (Polynomial.X - Polynomial.C (f r)) * q.map f ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero (f r)) hqmap0
  have hqmap_nroot : ¬ (q.map f).IsRoot (f r) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      map_eq_zero_iff f f.injective]
    exact hq_nroot
  rw [hmap, Polynomial.rootMultiplicity_mul hprod0, Polynomial.rootMultiplicity_X_sub_C,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    Polynomial.rootMultiplicity_eq_zero hqmap_nroot, add_zero]

/-- For a positive real square matrix $A$ on a nonempty finite state space, `A.perronRoot` has
algebraic multiplicity $1$ in the real characteristic polynomial `A.charpoly`. -/
theorem IsPositiveMatrix.rootMultiplicity_charpoly_perronRoot {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A) :
    A.charpoly.rootMultiplicity A.perronRoot = 1 := by
  obtain ⟨v, hv, hAv⟩ := hA.exists_pos_eigenvector
  exact hA.isIrreducible.rootMultiplicity_charpoly_eq_one hv hAv

/-- For a positive real square matrix $A$ on a nonempty finite state space, `(A.perronRoot : ℂ)`
has algebraic multiplicity $1$ in `(A.map Complex.ofReal).charpoly`. -/
theorem IsPositiveMatrix.rootMultiplicity_charpoly_map_ofReal_perronRoot {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] [DecidableEq Ω] {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A) :
    (A.map Complex.ofReal).charpoly.rootMultiplicity (A.perronRoot : ℂ) = 1 := by
  have hmap : A.map Complex.ofReal = A.map Complex.ofRealHom := by
    ext i j; rfl
  rw [hmap, Matrix.charpoly_map]
  exact rootMultiplicity_map_eq_one_of_eq_one Complex.ofRealHom
    hA.rootMultiplicity_charpoly_perronRoot

/-- For a positive real square matrix $A$ on a nonempty finite state space, the real eigenspace of
`A.perronRoot` has geometric multiplicity $1$. -/
theorem IsPositiveMatrix.finrank_ker_sub_perronRoot {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A) :
    Module.finrank ℝ
      (LinearMap.ker ((A - algebraMap ℝ (Matrix Ω Ω ℝ) A.perronRoot).mulVecLin)) = 1 := by
  obtain ⟨v, hv, hAv⟩ := hA.exists_pos_eigenvector
  obtain ⟨i₀⟩ := ‹Nonempty Ω›
  have hv0 : v ≠ 0 := fun h0 ↦ (hv i₀).ne' (congr_fun h0 i₀)
  have hker : LinearMap.ker ((A - algebraMap ℝ (Matrix Ω Ω ℝ) A.perronRoot).mulVecLin) =
      ℝ ∙ v := by
    refine le_antisymm (fun u hu ↦ ?_) ?_
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu
      obtain ⟨c, rfl⟩ := hA.isIrreducible.exists_eq_smul_of_mulVec_eq_smul hv hAv hu
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
        hAv, sub_self]
  rw [hker, finrank_span_singleton hv0]

/-- For a positive real square matrix $A$ on a nonempty finite state space, the complex eigenspace
of `(A.perronRoot : ℂ)` for `A.map Complex.ofReal` has geometric multiplicity $1$. -/
theorem IsPositiveMatrix.finrank_ker_map_ofReal_sub_perronRoot {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] [DecidableEq Ω] {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A) :
    Module.finrank ℂ
      (LinearMap.ker ((A.map Complex.ofReal -
        algebraMap ℂ (Matrix Ω Ω ℂ) (A.perronRoot : ℂ)).mulVecLin)) = 1 := by
  obtain ⟨v, hv, hAv⟩ := hA.exists_pos_eigenvector
  obtain ⟨i₀⟩ := ‹Nonempty Ω›
  let vC : Ω → ℂ := fun i ↦ (v i : ℂ)
  have hvC0 : vC ≠ 0 := fun h0 ↦
    (hv i₀).ne' (Complex.ofReal_injective (by simpa [vC] using congr_fun h0 i₀))
  have hAvC : A.map Complex.ofReal *ᵥ vC = (A.perronRoot : ℂ) • vC := by
    ext i
    simpa [vC, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congr_fun hAv i)
  have hker : LinearMap.ker ((A.map Complex.ofReal -
        algebraMap ℂ (Matrix Ω Ω ℂ) (A.perronRoot : ℂ)).mulVecLin) = ℂ ∙ vC := by
    refine le_antisymm (fun z hz ↦ ?_) ?_
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz
      obtain ⟨c, rfl⟩ := hA.isIrreducible.exists_eq_smul_of_map_mulVec_eq_smul hv hAv hz
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self vC)
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
        hAvC, sub_self]
  rw [hker, finrank_span_singleton hvC0]

/-- Every complex eigenvalue $\mu \ne r$ in `spectrum ℂ (A.map Complex.ofReal)` of a positive real
square matrix $A$ has modulus strictly smaller than $r = A.\mathrm{perronRoot}$. -/
theorem IsPositiveMatrix.norm_lt_perronRoot_of_mem_spectrum {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hne : μ ≠ (A.perronRoot : ℂ)) :
    ‖μ‖ < A.perronRoot := by
  obtain ⟨v, hv, hAv⟩ := hA.exists_pos_eigenvector
  exact hA.isPrimitive.norm_lt_of_mem_spectrum hv hAv hμ hne

/-- Endomorphism-eigenvalue variant of `IsPositiveMatrix.norm_lt_perronRoot_of_mem_spectrum`. -/
theorem IsPositiveMatrix.norm_lt_perronRoot_of_hasEigenvalue {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (A.map Complex.ofReal).mulVecLin μ)
    (hne : μ ≠ (A.perronRoot : ℂ)) :
    ‖μ‖ < A.perronRoot := by
  classical
  obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
  have hmem : μ ∈ spectrum ℂ (A.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
      ⟨z, hz.2, by simpa using Module.End.mem_eigenspace_iff.mp hz.1⟩
  exact hA.norm_lt_perronRoot_of_mem_spectrum hmem hne

private lemma ofReal_mem_spectrum_map_ofReal {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {A : Matrix Ω Ω ℝ} {μ : ℝ} (hμ : μ ∈ spectrum ℝ A) :
    (μ : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  obtain ⟨w, hw0, hAw⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨fun i ↦ (w i : ℂ), ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
    exact fun h0 ↦ hi (Complex.ofReal_injective (by simpa using congr_fun h0 i))
  · ext i
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congr_fun hAw i)

/-- Every real eigenvalue $\mu \ne r$ in `spectrum ℝ A` of a positive real square matrix $A$
satisfies $|\mu| < r = A.\mathrm{perronRoot}$ (and in particular $\mu < r$). -/
theorem IsPositiveMatrix.abs_lt_perronRoot_of_mem_spectrum_real {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] [DecidableEq Ω] {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ A) (hne : μ ≠ A.perronRoot) :
    |μ| < A.perronRoot := by
  have hC : (μ : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := ofReal_mem_spectrum_map_ofReal hμ
  have hneC : (μ : ℂ) ≠ (A.perronRoot : ℂ) := fun h ↦ hne (Complex.ofReal_injective h)
  simpa [Complex.norm_real] using hA.norm_lt_perronRoot_of_mem_spectrum hC hneC

/-- **Perron's theorem for positive real square matrices**: every positive real square matrix $A$
on a nonempty finite state space $\Omega$ possesses a positive real eigenvalue
$r = A.\mathrm{perronRoot}$ with a strictly positive real eigenvector, algebraic and geometric
multiplicity $1$ over both $\mathbb{R}$ and $\mathbb{C}$, and strict dominance $|\mu| < r$ over all
other real and complex eigenvalues $\mu \ne r$. -/
theorem perron_theorem_positive_matrix {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {A : Matrix Ω Ω ℝ} (hA : IsPositiveMatrix A) :
    ∃ r : ℝ, 0 < r ∧ r = A.perronRoot ∧
      (∃ v : Ω → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = r • v) ∧
      A.charpoly.rootMultiplicity r = 1 ∧
      (A.map Complex.ofReal).charpoly.rootMultiplicity (r : ℂ) = 1 ∧
      Module.finrank ℝ
        (LinearMap.ker ((A - algebraMap ℝ (Matrix Ω Ω ℝ) r).mulVecLin)) = 1 ∧
      Module.finrank ℂ
        (LinearMap.ker
          ((A.map Complex.ofReal - algebraMap ℂ (Matrix Ω Ω ℂ) (r : ℂ)).mulVecLin)) = 1 ∧
      (∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ (r : ℂ) → ‖μ‖ < r) ∧
      (∀ μ ∈ spectrum ℝ A, μ ≠ r → |μ| < r) :=
  ⟨A.perronRoot, hA.perronRoot_pos, rfl,
    hA.exists_pos_eigenvector,
    hA.rootMultiplicity_charpoly_perronRoot,
    hA.rootMultiplicity_charpoly_map_ofReal_perronRoot,
    hA.finrank_ker_sub_perronRoot,
    hA.finrank_ker_map_ofReal_sub_perronRoot,
    fun _ hμ hne ↦ hA.norm_lt_perronRoot_of_mem_spectrum hμ hne,
    fun _ hμ hne ↦ hA.abs_lt_perronRoot_of_mem_spectrum_real hμ hne⟩

end PerronTheorem

/-! ### 2. Dominant eigenvalue $1$ of a positive stochastic matrix -/

section DominantEigenvalueOne

/-- The all-ones vector $\mathbf{1}$ is a right eigenvector of any row-stochastic matrix $P$ with
eigenvalue $1$: $P\mathbf{1} = 1 \cdot \mathbf{1}$. -/
theorem mulVec_ones_of_isStochasticMatrix {Ω : Type*} [Fintype Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) :
    P *ᵥ (fun _ : Ω ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : Ω ↦ (1 : ℝ)) := by
  ext i
  simp [Matrix.mulVec, dotProduct, hP.row_sum i]

/-- On a nonempty finite state space, $1$ belongs to both the real and complex spectra of any
row-stochastic matrix $P$. -/
theorem one_mem_spectrum_of_isStochasticMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) :
    (1 : ℝ) ∈ spectrum ℝ P ∧ (1 : ℂ) ∈ spectrum ℂ (P.map Complex.ofReal) := by
  obtain ⟨i₀⟩ := ‹Nonempty Ω›
  have h1_ne : (fun _ : Ω ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congr_fun h0 i₀)
  have hreal : (1 : ℝ) ∈ spectrum ℝ P :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨fun _ ↦ 1, h1_ne,
      mulVec_ones_of_isStochasticMatrix hP⟩
  exact ⟨hreal, by simpa using ofReal_mem_spectrum_map_ofReal hreal⟩

/-- Transpose spectral invariance: $P^T$ and $P$ have identical characteristic polynomials, real
spectra, complex spectra, and Perron roots. -/
theorem transpose_charpoly_and_spectrum_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) :
    Pᵀ.charpoly = P.charpoly ∧
      spectrum ℝ Pᵀ = spectrum ℝ P ∧
      spectrum ℂ (Pᵀ.map Complex.ofReal) = spectrum ℂ (P.map Complex.ofReal) ∧
      Pᵀ.perronRoot = P.perronRoot := by
  have hmap_tr : Pᵀ.map Complex.ofReal = (P.map Complex.ofReal)ᵀ :=
    (Matrix.transpose_map (M := P) (f := Complex.ofReal)).symm
  have hspecC : spectrum ℂ (Pᵀ.map Complex.ofReal) = spectrum ℂ (P.map Complex.ofReal) := by
    rw [hmap_tr, Matrix.spectrum_transpose]
  refine ⟨Matrix.charpoly_transpose P, Matrix.spectrum_transpose P, hspecC, ?_⟩
  let _ : NormedRing (Matrix Ω Ω ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix Ω Ω ℂ) := Matrix.linftyOpNormedAlgebra
  rw [Matrix.perronRoot_def, Matrix.perronRoot_def, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital, hspecC]

/-- Dot-product mass-preservation identity $(\rho P) \cdot \mathbf{1} = \rho \cdot \mathbf{1}$ for
any row-stochastic matrix $P$ and row vector $\rho$, via $(\rho P)\mathbf{1} = \rho(P\mathbf{1})$.
-/
theorem vecMul_dotProduct_ones_of_isStochasticMatrix {Ω : Type*} [Fintype Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (ρ : Ω → ℝ) :
    (ρ ᵥ* P) ⬝ᵥ (fun _ : Ω ↦ (1 : ℝ)) = ρ ⬝ᵥ (fun _ : Ω ↦ (1 : ℝ)) := by
  rw [← Matrix.dotProduct_mulVec, mulVec_ones_of_isStochasticMatrix hP, one_smul]

/-- Scaling a probability distribution $\mu$ by any scalar $r \ne 1$ produces a vector that is not a
probability distribution. -/
theorem not_isProbDist_smul_of_ne_one {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {r : ℝ}
    (hμ : IsProbDist μ) (hr : r ≠ 1) : ¬ IsProbDist (r • μ) := by
  intro hprob
  have hsum := hprob.sum_eq_one
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hμ.sum_eq_one, mul_one] at hsum
  exact hr hsum

/-- Probability-distribution preservation forces eigenvalue $1$: if $P$ is row-stochastic, $\mu$ is
a probability distribution, and $P^T \mu^T = r \mu^T$ (so $\mu P = r \mu$), then $r = 1$. -/
theorem eq_one_of_isProbDist_transpose_mulVec_eq_smul {Ω : Type*} [Fintype Ω] {P : Matrix Ω Ω ℝ}
    {μ : Ω → ℝ} {r : ℝ} (hP : IsStochasticMatrix P) (hμ : IsProbDist μ)
    (heig : Pᵀ *ᵥ μ = r • μ) : r = 1 := by
  have hleft : μ ᵥ* P = r • μ := by rwa [← Matrix.mulVec_transpose]
  by_contra hr
  exact not_isProbDist_smul_of_ne_one hμ hr (hleft ▸ hP.vecMul_isProbDist hμ)

/-- For any positive row-stochastic matrix $P$ on a nonempty finite state space, $1$ is the largest
real eigenvalue of $P$ and $P.\mathrm{perronRoot} = 1$. -/
theorem perronRoot_eq_one_of_positive_stochastic {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hPpos : IsPositiveMatrix P) :
    P.perronRoot = 1 := by
  classical
  have htr := (transpose_charpoly_and_spectrum_eq P).2.2.2
  obtain ⟨μ, hμ_prob, _, hPTμ⟩ := hPpos.transpose.exists_probDist_eigenvector
  rw [htr] at hPTμ
  exact eq_one_of_isProbDist_transpose_mulVec_eq_smul hP hμ_prob hPTμ

/-- Full spectral characterization of the dominant eigenvalue $1$ of a positive row-stochastic
matrix $P$ on a nonempty finite state space: $P.\mathrm{perronRoot} = 1$, $1$ has algebraic and
geometric multiplicity $1$ over both $\mathbb{R}$ and $\mathbb{C}$, and every other complex or real
eigenvalue has modulus strictly less than $1$. -/
theorem dominant_eigenvalue_one_of_positive_stochastic {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hPpos : IsPositiveMatrix P) :
    P.perronRoot = 1 ∧
      P.charpoly.rootMultiplicity 1 = 1 ∧
      (P.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 ∧
      Module.finrank ℝ (LinearMap.ker ((P - 1).mulVecLin)) = 1 ∧
      Module.finrank ℂ (LinearMap.ker ((P.map Complex.ofReal - 1).mulVecLin)) = 1 ∧
      (∀ μ ∈ spectrum ℂ (P.map Complex.ofReal), μ ≠ 1 → ‖μ‖ < 1) ∧
      (∀ μ ∈ spectrum ℝ P, μ ≠ 1 → |μ| < 1) := by
  have hr : P.perronRoot = 1 := perronRoot_eq_one_of_positive_stochastic hP hPpos
  refine ⟨hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hr] using hPpos.rootMultiplicity_charpoly_perronRoot
  · simpa [hr] using hPpos.rootMultiplicity_charpoly_map_ofReal_perronRoot
  · have h := hPpos.finrank_ker_sub_perronRoot
    rwa [hr, map_one] at h
  · have h := hPpos.finrank_ker_map_ofReal_sub_perronRoot
    rwa [hr, Complex.ofReal_one, map_one] at h
  · intro μ hμ hne
    simpa [hr] using hPpos.norm_lt_perronRoot_of_mem_spectrum hμ (by simpa [hr] using hne)
  · intro μ hμ hne
    simpa [hr] using hPpos.abs_lt_perronRoot_of_mem_spectrum_real hμ (by simpa [hr] using hne)

end DominantEigenvalueOne

/-! ### 3. Jordan canonical form and Jordan block power limit -/

section JordanFormAndBlockLimit

/-- Binomial expansion and row-shift structure of the $n$-th power of a $k \times k$ upper Jordan
block $J(\lambda)$: entries below the diagonal vanish, while for $i \le j$ the $(i, j)$-entry
equals $\binom{n}{j - i} \lambda^{n - (j - i)}$ and agrees with the shifted first-row entry at
$(0, j - i)$. -/
theorem upperJordanBlock_pow_binomial_shift {R : Type*} [Semiring R] (k n : ℕ) (lam : R)
    (i j : Fin k) :
    ((Matrix.upperJordanBlock k lam) ^ n) i j =
      (if (i : ℕ) ≤ j then (n.choose ((j : ℕ) - i) : R) * lam ^ (n - ((j : ℕ) - i)) else 0) ∧
    (∀ (hk : 0 < k) (hij : (i : ℕ) ≤ j),
      ((Matrix.upperJordanBlock k lam) ^ n) i j =
        ((Matrix.upperJordanBlock k lam) ^ n) ⟨0, hk⟩ ⟨(j : ℕ) - i, by omega⟩) := by
  refine ⟨Matrix.upperJordanBlock_pow_apply k n lam i j, fun hk hij ↦ ?_⟩
  rw [Matrix.upperJordanBlock_pow_apply, Matrix.upperJordanBlock_pow_apply]
  simp [hij]

private lemma choose_le_pow (m d : ℕ) : m.choose d ≤ m ^ d := by
  calc m.choose d = 1 * m.choose d := (one_mul _).symm
    _ ≤ d.factorial * m.choose d := Nat.mul_le_mul_right _ (Nat.factorial_pos d)
    _ = m.descFactorial d := by rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
    _ ≤ m ^ d := Nat.descFactorial_le_pow m d

private lemma tendsto_choose_mul_pow_sub_zero (d : ℕ) {lam : ℂ} (hlam : ‖lam‖ < 1) :
    Tendsto (fun n : ℕ ↦ (n.choose d : ℂ) * lam ^ (n - d)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat d]
  simp only [Nat.add_sub_cancel]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  by_cases h0 : lam = 0
  · subst h0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [zero_pow (Nat.ne_zero_of_lt hn)]
  · have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr h0
    have hpow_lim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ d * ‖lam‖ ^ m) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one d hpos.le hlam
    have hshift : Tendsto (fun n : ℕ ↦ ((n + d : ℕ) : ℝ) ^ d * ‖lam‖ ^ (n + d)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat d).mpr hpow_lim
    have hscale : Tendsto (fun n : ℕ ↦ (‖lam‖ ^ d)⁻¹ * (((n + d : ℕ) : ℝ) ^ d * ‖lam‖ ^ (n + d)))
        atTop (𝓝 0) := by
      simpa using hshift.const_mul (‖lam‖ ^ d)⁻¹
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hscale
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    have hrhs : (‖lam‖ ^ d)⁻¹ * (((n + d : ℕ) : ℝ) ^ d * ‖lam‖ ^ (n + d)) =
        ((n + d : ℕ) : ℝ) ^ d * ‖lam‖ ^ n := by
      rw [pow_add]
      have hne : ‖lam‖ ^ d ≠ 0 := pow_ne_zero d hpos.ne'
      field_simp
    rw [hrhs]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast choose_le_pow (n + d) d) (by positivity)

/-- For every block size $k \in \mathbb{N}$ and complex eigenvalue $\lambda \in \mathbb{C}$ with
$\|\lambda\| < 1$, the powers $(J_k(\lambda))^n$ converge to the zero matrix as $n \to \infty$. -/
theorem tendsto_upperJordanBlock_pow_zero_of_norm_lt_one (k : ℕ) {lam : ℂ} (hlam : ‖lam‖ < 1) :
    Tendsto (fun n : ℕ ↦ (Matrix.upperJordanBlock k lam) ^ n) atTop (𝓝 0) := by
  refine (continuous_matrix fun i j ↦ continuous_apply j |>.comp (continuous_apply i)).tendsto 0
    |>.comp (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
  by_cases hij : (i : ℕ) ≤ j
  · have heq : (fun n : ℕ ↦ ((Matrix.upperJordanBlock k lam) ^ n) i j) =
        fun n : ℕ ↦ (n.choose ((j : ℕ) - i) : ℂ) * lam ^ (n - ((j : ℕ) - i)) := by
      ext n
      rw [Matrix.upperJordanBlock_pow_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
    rw [heq]
    exact tendsto_choose_mul_pow_sub_zero ((j : ℕ) - i) hlam
  · have heq : (fun n : ℕ ↦ ((Matrix.upperJordanBlock k lam) ^ n) i j) = fun _ ↦ 0 := by
      ext n
      rw [Matrix.upperJordanBlock_pow_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    rw [heq]
    exact tendsto_const_nhds

/-- The $d \times d$ complex limiting Jordan matrix $J^\infty$ whose $(0, 0)$-entry is $1$ and all
other entries are $0$. -/
def jordanLimitMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun (i j : Fin d) ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 : ℂ) else 0

/-- Definitional unfolding of `jordanLimitMatrix`. -/
lemma jordanLimitMatrix_def (d : ℕ) :
    jordanLimitMatrix d =
      Matrix.of fun (i j : Fin d) ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 : ℂ) else 0 :=
  rfl

/-- Entrywise evaluation of `jordanLimitMatrix`. -/
@[simp, grind =]
lemma jordanLimitMatrix_apply (d : ℕ) (i j : Fin d) :
    jordanLimitMatrix d i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0 :=
  rfl

/-- `jordanLimitMatrix d` coincides with the diagonal matrix having $1$ at index $0$ and $0$
elsewhere. -/
lemma jordanLimitMatrix_eq_diagonal (d : ℕ) :
    jordanLimitMatrix d = Matrix.diagonal (fun i : Fin d ↦ if (i : ℕ) = 0 then (1 : ℂ) else 0) := by
  ext i j
  rw [jordanLimitMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : (i : ℕ) = 0 <;> simp [hi]
  · have hnot : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 0) := fun ⟨hi, hj⟩ ↦ hij (Fin.ext (hi.trans hj.symm))
    simp [hij, hnot]

/-- For every $d \ge 1$, the limiting Jordan matrix `jordanLimitMatrix d` has rank $1$. -/
theorem jordanLimitMatrix_rank_eq_one {d : ℕ} (hd : 1 ≤ d) :
    (jordanLimitMatrix d).rank = 1 := by
  classical
  rw [jordanLimitMatrix_eq_diagonal, Matrix.rank_diagonal]
  refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨0, hd⟩, by simp⟩, fun ⟨i, hi⟩ ↦ Subtype.ext <| Fin.ext ?_⟩
  by_cases h0 : (i : ℕ) = 0
  · exact h0
  · simp [h0] at hi

private lemma charpoly_jordanNormalMatrix {p d : ℕ} {R : Type*} [CommRing R]
    (r : Fin p → ℕ) (μ : Fin p → R) (hsum : ∑ i, r i = d) :
    (Matrix.jordanNormalMatrix r μ hsum).charpoly =
      ∏ i : Fin p, (Polynomial.X - Polynomial.C (μ i)) ^ r i := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum)]
  let σ : (Σ i : Fin p, Fin (r i)) ≃ Fin d := finSigmaFinEquiv.trans (finCongr hsum)
  rw [← σ.prod_comp, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdiag (j : Fin (r i)) :
      Matrix.jordanNormalMatrix r μ hsum (σ ⟨i, j⟩) (σ ⟨i, j⟩) = μ i := by
    change Matrix.jordanNormalMatrix r μ hsum
      (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩))
      (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩)) = μ i
    rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag]
  simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma rootMultiplicity_X_sub_C_pow {K : Type*} [Field K] [DecidableEq K]
    (a ν : K) (m : ℕ) :
    ((Polynomial.X - Polynomial.C a) ^ m).rootMultiplicity ν = if a = ν then m else 0 := by
  induction m with
  | zero =>
    have h1 : ¬ (1 : K[X]).IsRoot ν := by simp
    simp [Polynomial.rootMultiplicity_eq_zero h1]
  | succ m ih =>
    have hne : (Polynomial.X - Polynomial.C a) ^ m * (Polynomial.X - Polynomial.C a) ≠ 0 :=
      mul_ne_zero (pow_ne_zero m (Polynomial.X_sub_C_ne_zero a)) (Polynomial.X_sub_C_ne_zero a)
    rw [pow_succ, Polynomial.rootMultiplicity_mul hne, ih, Polynomial.rootMultiplicity_X_sub_C]
    rcases eq_or_ne a ν with rfl | h
    · simp
    · simp [h, Ne.symm h]

private lemma rootMultiplicity_prod_X_sub_C_pow {ι K : Type*} [Field K] [DecidableEq K]
    (s : Finset ι) (r : ι → ℕ) (μ : ι → K) (ν : K) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (μ i)) ^ r i).rootMultiplicity ν =
      ∑ i ∈ s with μ i = ν, r i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : ¬ (1 : K[X]).IsRoot ν := by simp
    simp [Polynomial.rootMultiplicity_eq_zero h1]
  | @insert a s ha ih =>
    have hmon1 : ((Polynomial.X - Polynomial.C (μ a)) ^ r a).Monic :=
      (Polynomial.monic_X_sub_C (μ a)).pow (r a)
    have hmon2 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (μ i)) ^ r i).Monic :=
      Polynomial.monic_prod_of_monic s _ fun i _ ↦ (Polynomial.monic_X_sub_C (μ i)).pow (r i)
    rw [Finset.prod_insert ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hmon1.ne_zero hmon2.ne_zero),
      rootMultiplicity_X_sub_C_pow, ih, Finset.filter_insert]
    split_ifs with hμ
    · rw [Finset.sum_insert (fun hmem ↦ ha (Finset.mem_filter.mp hmem).1)]
    · exact zero_add _

private lemma sigmaBlockDiag_ite_zero_eq_jordanLimitMatrix {p d : ℕ} (hp : 1 ≤ p)
    (r : Fin p → ℕ) (hsum : ∑ i, r i = d) (hr0 : r ⟨0, hp⟩ = 1) :
    Matrix.sigmaBlockDiag r hsum
      (fun k : Fin p ↦ if k = ⟨0, hp⟩ then (1 : Matrix (Fin (r k)) (Fin (r k)) ℂ) else 0) =
      jordanLimitMatrix d := by
  let σ : (Σ k : Fin p, Fin (r k)) ≃ Fin d := finSigmaFinEquiv.trans (finCongr hsum)
  let z₀ : Fin p := ⟨0, hp⟩
  have hd : 1 ≤ d := by
    have hle : r z₀ ≤ ∑ i, r i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ z₀)
    dsimp only [z₀] at hle
    omega
  let j₀ : Fin (r z₀) := ⟨0, by dsimp only [z₀]; omega⟩
  have hσ0_val : (σ ⟨z₀, j₀⟩ : ℕ) = 0 := by
    change ((finCongr hsum (finSigmaFinEquiv ⟨z₀, j₀⟩) : Fin d) : ℕ) = 0
    simp [z₀, j₀]
  have hσ_eq_zero_iff (k : Fin p) (j : Fin (r k)) :
      (σ ⟨k, j⟩ : ℕ) = 0 ↔ k = z₀ := by
    refine ⟨fun hval ↦ ?_, fun hk ↦ ?_⟩
    · have hfin : σ ⟨k, j⟩ = σ ⟨z₀, j₀⟩ := Fin.ext (hval.trans hσ0_val.symm)
      exact congrArg Sigma.fst (σ.injective hfin)
    · subst hk
      have hj : j = j₀ := Fin.ext (by have := j.isLt; dsimp [z₀, j₀] at *; omega)
      rw [hj, hσ0_val]
  ext a b
  obtain ⟨⟨k₁, j₁⟩, rfl⟩ := σ.surjective a
  obtain ⟨⟨k₂, j₂⟩, rfl⟩ := σ.surjective b
  simp only [jordanLimitMatrix_apply, hσ_eq_zero_iff]
  by_cases hk : k₁ = k₂
  · subst hk
    change Matrix.sigmaBlockDiag r hsum _
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, j₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, j₂⟩)) = _
    rw [Matrix.sigmaBlockDiag_apply_same]
    by_cases hk0 : k₁ = z₀
    · subst hk0
      have hj : j₁ = j₂ := Fin.ext (by
        have := j₁.isLt; have := j₂.isLt; dsimp only [z₀] at *; omega)
      subst hj
      simp [z₀, Matrix.one_apply_eq]
    · simp [z₀, hk0]
  · change Matrix.sigmaBlockDiag r hsum _
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, j₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, j₂⟩)) = _
    rw [Matrix.sigmaBlockDiag_apply_ne r hsum _ hk]
    have hnot : ¬ (k₁ = z₀ ∧ k₂ = z₀) := fun ⟨h1, h2⟩ ↦ hk (h1.trans h2.symm)
    simp [z₀, hnot]

private lemma tendsto_jordanNormalMatrix_pow_jordanLimitMatrix {p d : ℕ} (hp : 1 ≤ p)
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = d)
    (hr0 : r ⟨0, hp⟩ = 1) (hμ0 : μ ⟨0, hp⟩ = 1)
    (hμ_lt : ∀ i : Fin p, i ≠ ⟨0, hp⟩ → ‖μ i‖ < 1) :
    Tendsto (fun n : ℕ ↦ (Matrix.jordanNormalMatrix r μ hsum) ^ n) atTop
      (𝓝 (jordanLimitMatrix d)) := by
  let B_inf : ∀ k : Fin p, Matrix (Fin (r k)) (Fin (r k)) ℂ :=
    fun k ↦ if k = ⟨0, hp⟩ then 1 else 0
  have hcont : Continuous (Matrix.sigmaBlockDiag r hsum :
      (∀ k : Fin p, Matrix (Fin (r k)) (Fin (r k)) ℂ) → Matrix (Fin d) (Fin d) ℂ) := by
    refine continuous_matrix fun a b ↦ ?_
    let σ := finSigmaFinEquiv.trans (finCongr hsum)
    have heq : (fun B : ∀ k : Fin p, Matrix (Fin (r k)) (Fin (r k)) ℂ ↦
        Matrix.sigmaBlockDiag r hsum B a b) =
        if h : (σ.symm a).1 = (σ.symm b).1 then
          fun B ↦ B (σ.symm a).1 (σ.symm a).2 (Fin.cast (congrArg r h.symm) (σ.symm b).2)
        else fun _ ↦ 0 := by
      ext B
      rw [Matrix.sigmaBlockDiag_apply]
      dsimp only
      split_ifs <;> rfl
    rw [heq]
    split_ifs with h
    · exact (continuous_apply _).comp ((continuous_apply _).comp (continuous_apply _))
    · exact continuous_const
  have hblk (k : Fin p) :
      Tendsto (fun n : ℕ ↦ (Matrix.upperJordanBlock (r k) (μ k)) ^ n) atTop (𝓝 (B_inf k)) := by
    by_cases hk0 : k = ⟨0, hp⟩
    · subst hk0
      have h1 : Matrix.upperJordanBlock (r ⟨0, hp⟩) (μ ⟨0, hp⟩) = 1 := by
        ext i j
        have hi : (i : ℕ) = 0 := by have := i.isLt; omega
        have hj : (j : ℕ) = 0 := by have := j.isLt; omega
        have hij : i = j := Fin.ext (hi.trans hj.symm)
        subst hij
        simp [hμ0]
      simp only [B_inf, ↓reduceIte, h1, one_pow]
      exact tendsto_const_nhds
    · simp only [B_inf, hk0, ↓reduceIte]
      exact tendsto_upperJordanBlock_pow_zero_of_norm_lt_one (r k) (hμ_lt k hk0)
  have hcomp := (hcont.tendsto B_inf).comp (tendsto_pi_nhds.mpr hblk)
  rw [sigmaBlockDiag_ite_zero_eq_jordanLimitMatrix hp r hsum hr0] at hcomp
  refine hcomp.congr fun n ↦ ?_
  rw [Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_pow]
  rfl

/-- **Jordan canonical decomposition and limiting Jordan matrix for positive stochastic matrices**:
for any positive row-stochastic matrix $P$ on a nonempty finite state space $\Omega$ and any
equivalence $e : \Omega \simeq \mathrm{Fin}\,d$,
$(P.\mathrm{map}\,\mathrm{ofReal}).\mathrm{reindex}\,e\,e$ admits a complex Jordan canonical
decomposition $M J M^{-1}$ with positive block sizes where the first Jordan block is the
$1 \times 1$ block $[1]$, every remaining Jordan block has eigenvalue modulus strictly less than
$1$, and $J^n \to J^\infty$ as $n \to \infty$. -/
theorem exists_jordan_form_and_tendsto_jordanLimitMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hPpos : IsPositiveMatrix P)
    {d : ℕ} (e : Ω ≃ Fin d) :
    ∃ (p : ℕ) (hp : 1 ≤ p) (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = d)
      (M : (Matrix (Fin d) (Fin d) ℂ)ˣ), (∀ i, 0 < r i) ∧ r ⟨0, hp⟩ = 1 ∧ μ ⟨0, hp⟩ = 1 ∧
      (∀ i : Fin p, i ≠ ⟨0, hp⟩ → ‖μ i‖ < 1) ∧
      (P.map Complex.ofReal).reindex e e = M.val * Matrix.jordanNormalMatrix r μ hsum * M.inv ∧
      Tendsto (fun n : ℕ ↦ (Matrix.jordanNormalMatrix r μ hsum) ^ n) atTop
        (𝓝 (jordanLimitMatrix d)) := by
  classical
  set A : Matrix (Fin d) (Fin d) ℂ := (P.map Complex.ofReal).reindex e e
  obtain ⟨_, _, hmult1, _, _, hdomC, _⟩ := dominant_eigenvalue_one_of_positive_stochastic hP hPpos
  obtain ⟨p, r₀, μ₀, hsum₀, hr₀, hsim₀⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  have hcp_eq : (Matrix.jordanNormalMatrix r₀ μ₀ hsum₀).charpoly =
      (P.map Complex.ofReal).charpoly := by
    rw [← hsim₀.charpoly_eq, Matrix.charpoly_reindex]
  have hsum_one : ∑ i : Fin p with μ₀ i = 1, r₀ i = 1 := by
    rw [← rootMultiplicity_prod_X_sub_C_pow Finset.univ r₀ μ₀ (1 : ℂ),
      ← charpoly_jordanNormalMatrix r₀ μ₀ hsum₀, hcp_eq, hmult1]
  have hne_filt : (Finset.univ.filter fun i : Fin p ↦ μ₀ i = 1).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_one
    omega
  obtain ⟨i₀, hi₀_mem⟩ := hne_filt
  have hi₀_eq : μ₀ i₀ = 1 := (Finset.mem_filter.mp hi₀_mem).2
  have hp : 1 ≤ p := Nat.succ_le_of_lt (Fin.pos i₀)
  have huniq_one : ∀ j : Fin p, μ₀ j = 1 → j = i₀ := by
    intro j hj
    by_contra hj_ne
    have hpair : ({i₀, j} : Finset (Fin p)) ⊆ Finset.univ.filter (fun i : Fin p ↦ μ₀ i = 1) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hi₀_mem
      · exact (Finset.mem_singleton.mp hx') ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hle : ∑ x ∈ ({i₀, j} : Finset (Fin p)), r₀ x ≤
        ∑ x ∈ Finset.univ.filter (fun i : Fin p ↦ μ₀ i = 1), r₀ x :=
      Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_pair (Ne.symm hj_ne), hsum_one] at hle
    have := hr₀ i₀; have := hr₀ j; omega
  have hr_i₀ : r₀ i₀ = 1 := by
    have hsing : Finset.univ.filter (fun i : Fin p ↦ μ₀ i = 1) = {i₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq_one j, fun h ↦ h ▸ hi₀_eq⟩
    simpa [hsing] using hsum_one
  let z₀ : Fin p := ⟨0, hp⟩
  let τ : Fin p ≃ Fin p := Equiv.swap i₀ z₀
  let r : Fin p → ℕ := fun i ↦ r₀ (τ i)
  let μ : Fin p → ℂ := fun i ↦ μ₀ (τ i)
  have hsum : ∑ i : Fin p, r i = d := (τ.sum_comp r₀).trans hsum₀
  have hr : ∀ i : Fin p, 0 < r i := fun i ↦ hr₀ (τ i)
  have hr_z₀ : r z₀ = 1 := by dsimp [r, τ]; rw [Equiv.swap_apply_right]; exact hr_i₀
  have hμ_z₀ : μ z₀ = 1 := by dsimp [μ, τ]; rw [Equiv.swap_apply_right]; exact hi₀_eq
  have hsim : Matrix.IsSimilar A (Matrix.jordanNormalMatrix r μ hsum) :=
    hsim₀.trans <| Matrix.isSimilar_jordanNormalMatrix_equiv hsum₀ hsum τ
      (fun i ↦ by dsimp [r, τ]; rw [Equiv.swap_apply_self])
      (fun i ↦ by dsimp [μ, τ]; rw [Equiv.swap_apply_self])
  obtain ⟨M, hM⟩ := hsim.symm
  have hμ_lt : ∀ i : Fin p, i ≠ z₀ → ‖μ i‖ < 1 := by
    intro i hi_ne
    have hμ_ne : μ i ≠ 1 := fun h1 ↦
      hi_ne (τ.injective (by simpa [τ] using huniq_one (τ i) h1))
    have hroot : (P.map Complex.ofReal).charpoly.IsRoot (μ i) := by
      rw [← Matrix.charpoly_reindex e (P.map Complex.ofReal), hsim.charpoly_eq,
        charpoly_jordanNormalMatrix, Polynomial.IsRoot, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_pow (hr i).ne']
    exact hdomC (μ i) (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot) hμ_ne
  exact ⟨p, hp, r, μ, hsum, M, hr, hr_z₀, hμ_z₀, hμ_lt, hM.symm,
    tendsto_jordanNormalMatrix_pow_jordanLimitMatrix hp r μ hsum hr_z₀ hμ_z₀ hμ_lt⟩

end JordanFormAndBlockLimit

/-! ### 4. Rank-one stochastic limit $P^\infty = \Pi$, stationarity, uniqueness, positivity, and the
Fundamental Theorem -/

section RankOneLimitAndFundamentalTheorem

private lemma rank_map_field {m K L : Type*} [Fintype m] [Field K] [Field L]
    (f : K →+* L) (B : Matrix m m K) :
    (B.map f).rank = B.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, hVBU⟩ := Matrix.exists_rank_normal_form B
  have hVf : IsUnit (V.map f) := (RingHom.mapMatrix f).isUnit_map hV
  have hUf : IsUnit (U.map f) := (RingHom.mapMatrix f).isUnit_map hU
  have hVf_det : IsUnit (V.map f).det := (Matrix.isUnit_iff_isUnit_det _).mp hVf
  have hUf_det : IsUnit (U.map f).det := (Matrix.isUnit_iff_isUnit_det _).mp hUf
  have hmul : V.map f * B.map f * U.map f =
      ((Matrix.fromBlocks (1 : Matrix (Fin B.rank) (Fin B.rank) L) 0 0
        (0 : Matrix (Fin (Fintype.card m - B.rank)) (Fin (Fintype.card m - B.rank)) L))).submatrix
        e e := by
    have hmap := congrArg (Matrix.map · f) hVBU
    rw [← RingHom.mapMatrix_apply, map_mul, map_mul] at hmap
    change V.map f * B.map f * U.map f =
      ((Matrix.fromBlocks (1 : Matrix (Fin B.rank) (Fin B.rank) K) 0 0 0).submatrix e e).map f
        at hmap
    rw [hmap]
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply]
    rcases e i with a | a <;> rcases e j with b | b <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  have hrank_eq : (V.map f * B.map f * U.map f).rank = (B.map f).rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det (U.map f) (V.map f * B.map f) hUf_det,
      Matrix.rank_mul_eq_right_of_isUnit_det (V.map f) (B.map f) hVf_det]
  rw [← hrank_eq, hmul, Matrix.rank_submatrix]
  have hdiag : (Matrix.fromBlocks (1 : Matrix (Fin B.rank) (Fin B.rank) L) 0 0
      (0 : Matrix (Fin (Fintype.card m - B.rank)) (Fin (Fintype.card m - B.rank)) L)) =
      Matrix.diagonal (Sum.elim (fun _ : Fin B.rank ↦ (1 : L)) (fun _ ↦ 0)) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal]
  rw [hdiag, Matrix.rank_diagonal]
  let equivLeft : {x : Fin B.rank ⊕ Fin (Fintype.card m - B.rank) //
      Sum.elim (fun _ : Fin B.rank ↦ (1 : L)) (fun _ ↦ 0) x ≠ 0} ≃ Fin B.rank :=
    { toFun := fun ⟨x, hx⟩ ↦
        match x, hx with
        | Sum.inl a, _ => a
        | Sum.inr _, hx => False.elim (hx rfl)
      invFun := fun a ↦ ⟨Sum.inl a, one_ne_zero⟩
      left_inv := by
        rintro ⟨a | b, hx⟩
        · rfl
        · exact False.elim (hx rfl)
      right_inv := fun _ ↦ rfl }
  exact Fintype.card_congr equivLeft |>.trans (Fintype.card_fin B.rank)

/-- The entrywise limit of any sequence of row-stochastic matrices on a finite state space is
row-stochastic. -/
theorem isStochasticMatrix_of_tendsto {ι Ω : Type*} [Fintype Ω] {l : Filter ι} [l.NeBot]
    {F : ι → Matrix Ω Ω ℝ} {M : Matrix Ω Ω ℝ}
    (hF : ∀ n, IsStochasticMatrix (F n)) (hlim : Tendsto F l (𝓝 M)) :
    IsStochasticMatrix M := by
  have hentry := tendsto_matrix_iff_forall_entry.mp hlim
  refine ⟨fun i j ↦ ge_of_tendsto' (hentry i j) (fun n ↦ (hF n).nonneg i j), fun i ↦ ?_⟩
  have hsum : Tendsto (fun n ↦ ∑ j : Ω, F n i j) l (𝓝 (∑ j : Ω, M i j)) :=
    tendsto_finsetSum Finset.univ fun j _ ↦ hentry i j
  have h1 : (fun n ↦ ∑ j : Ω, F n i j) = fun _ ↦ (1 : ℝ) := funext fun n ↦ (hF n).row_sum i
  rw [h1] at hsum
  exact tendsto_nhds_unique hsum tendsto_const_nhds

/-- For any positive row-stochastic matrix $P$ on a nonempty finite state space $\Omega$, the matrix
powers $P^n$ converge as $n \to \infty$ to a real row-stochastic matrix $P^\infty$ of rank $1$. -/
theorem exists_tendsto_pow_isStochasticMatrix_and_rank_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hPpos : IsPositiveMatrix P) :
    ∃ P_inf : Matrix Ω Ω ℝ,
      Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 P_inf) ∧
      IsStochasticMatrix P_inf ∧
      P_inf.rank = 1 := by
  set d : ℕ := Fintype.card Ω
  have hd : 1 ≤ d := Fintype.card_pos
  let e : Ω ≃ Fin d := Fintype.equivFin Ω
  obtain ⟨p, hp, r, μ, hsum, M, _, _, _, _, hJNF, hJlim⟩ :=
    exists_jordan_form_and_tendsto_jordanLimitMatrix hP hPpos e
  set J := Matrix.jordanNormalMatrix r μ hsum
  have hpow_C (n : ℕ) :
      ((P ^ n).map Complex.ofReal).reindex e e = M.val * J ^ n * M.inv := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.mul_one, M.val_inv]
      ext a b
      rcases eq_or_ne a b with rfl | hab
      · simp
      · simp [hab]
    | succ n ih =>
      have hmul : ((P ^ (n + 1)).map Complex.ofReal).reindex e e =
          ((P ^ n).map Complex.ofReal).reindex e e * (P.map Complex.ofReal).reindex e e := by
        ext a b
        rw [pow_succ, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
          Matrix.mul_apply, Complex.ofReal_sum, Matrix.mul_apply, ← e.sum_comp]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp
      rw [hmul, ih, hJNF, pow_succ]
      simp only [Matrix.mul_assoc]
      congr 2
      rw [← Matrix.mul_assoc M.inv M.val _, M.inv_val, Matrix.one_mul]
  let L_fin : Matrix (Fin d) (Fin d) ℂ := M.val * jordanLimitMatrix d * M.inv
  have hlim_fin : Tendsto (fun n : ℕ ↦ M.val * J ^ n * M.inv) atTop (𝓝 L_fin) := by
    have hm1 : Tendsto (fun n : ℕ ↦ M.val * J ^ n) atTop (𝓝 (M.val * jordanLimitMatrix d)) :=
      (continuous_const.matrix_mul continuous_id).tendsto (jordanLimitMatrix d) |>.comp hJlim
    exact (continuous_id.matrix_mul continuous_const).tendsto (M.val * jordanLimitMatrix d)
      |>.comp hm1
  let L_C : Matrix Ω Ω ℂ := L_fin.reindex e.symm e.symm
  let P_inf : Matrix Ω Ω ℝ := L_C.map Complex.re
  have hentry_C (i j : Ω) :
      Tendsto (fun n : ℕ ↦ (((P ^ n) i j : ℝ) : ℂ)) atTop (𝓝 (L_C i j)) := by
    have hfin_ij : Tendsto (fun n : ℕ ↦ (M.val * J ^ n * M.inv) (e i) (e j)) atTop
        (𝓝 (L_fin (e i) (e j))) :=
      ((continuous_apply_apply (e i) (e j)).tendsto L_fin).comp hlim_fin
    have hLij : L_fin (e i) (e j) = L_C i j := by
      simp [L_C]
    rw [hLij] at hfin_ij
    refine hfin_ij.congr fun n ↦ ?_
    rw [← hpow_C n]
    simp
  have hlim_real : Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 P_inf) := by
    rw [tendsto_matrix_iff_forall_entry]
    intro i j
    have hre := (Complex.continuous_re.tendsto (L_C i j)).comp (hentry_C i j)
    exact hre.congr fun n ↦ Complex.ofReal_re _
  have hmap_eq : P_inf.map Complex.ofReal = L_C := by
    ext i j
    have him := (Complex.continuous_im.tendsto (L_C i j)).comp (hentry_C i j)
    simp only [Function.comp_def, Complex.ofReal_im] at him
    have him0 : (L_C i j).im = 0 := tendsto_nhds_unique him tendsto_const_nhds
    apply Complex.ext
    · simp [P_inf]
    · simp [him0]
  have hstoch : IsStochasticMatrix P_inf :=
    isStochasticMatrix_of_tendsto (fun n ↦ hP.pow n) hlim_real
  have hrank : P_inf.rank = 1 := by
    have hM_det : IsUnit M.val.det := (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit
    have hMinv_det : IsUnit M.inv.det := (Matrix.isUnit_iff_isUnit_det _).mp M⁻¹.isUnit
    calc P_inf.rank
        = (P_inf.map Complex.ofRealHom).rank := (rank_map_field Complex.ofRealHom P_inf).symm
      _ = L_C.rank := by rw [show P_inf.map Complex.ofRealHom = P_inf.map Complex.ofReal from rfl,
          hmap_eq]
      _ = L_fin.rank := Matrix.rank_reindex e.symm e.symm L_fin
      _ = (M.val * jordanLimitMatrix d).rank :=
          Matrix.rank_mul_eq_left_of_isUnit_det M.inv (M.val * jordanLimitMatrix d) hMinv_det
      _ = (jordanLimitMatrix d).rank :=
          Matrix.rank_mul_eq_right_of_isUnit_det M.val (jordanLimitMatrix d) hM_det
      _ = 1 := jordanLimitMatrix_rank_eq_one hd
  exact ⟨P_inf, hlim_real, hstoch, hrank⟩

/-- Every row-stochastic matrix $L$ on a nonempty finite state space has rank at least $1$. -/
theorem rank_pos_of_isStochasticMatrix {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {L : Matrix Ω Ω ℝ} (hL : IsStochasticMatrix L) : 1 ≤ L.rank := by
  obtain ⟨i₀⟩ := ‹Nonempty Ω›
  have hrow_ne : L.row i₀ ≠ 0 := by
    intro h0
    have hsum := hL.row_sum i₀
    have h0' : ∀ j, L i₀ j = 0 := fun j ↦ congr_fun h0 j
    simp [h0'] at hsum
  rw [Matrix.rank_eq_finrank_span_row]
  have hle : (ℝ ∙ L.row i₀) ≤ Submodule.span ℝ (Set.range L.row) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨i₀, rfl⟩)
  have h1 : Module.finrank ℝ (ℝ ∙ L.row i₀) = 1 := finrank_span_singleton hrow_ne
  exact h1 ▸ Submodule.finrank_mono hle

/-- Every row-stochastic matrix $L$ on a nonempty finite state space of rank at most $1$ has all
rows identical, equal to a probability distribution $\pi$, so $L = \Pi$ (`stationaryMatrix π`). -/
theorem exists_eq_stationaryMatrix_of_isStochasticMatrix_of_rank_le_one {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] {L : Matrix Ω Ω ℝ} (hL : IsStochasticMatrix L) (hrank : L.rank ≤ 1) :
    ∃ π : Ω → ℝ, IsProbDist π ∧ L = stationaryMatrix π := by
  obtain ⟨i₀⟩ := ‹Nonempty Ω›
  set π : Ω → ℝ := L.row i₀
  have hπ : IsProbDist π := ⟨fun j ↦ hL.nonneg i₀ j, hL.row_sum i₀⟩
  have hπ_ne : π ≠ 0 := by
    intro h0
    have hsum := hπ.sum_eq_one
    simp [h0] at hsum
  have hsub : (ℝ ∙ π) ≤ Submodule.span ℝ (Set.range L.row) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨i₀, rfl⟩)
  have hdim_span : Module.finrank ℝ (Submodule.span ℝ (Set.range L.row)) ≤ 1 := by
    rwa [← Matrix.rank_eq_finrank_span_row]
  have hdim_one : Module.finrank ℝ (ℝ ∙ π) = 1 := finrank_span_singleton hπ_ne
  have heq_span : (ℝ ∙ π) = Submodule.span ℝ (Set.range L.row) :=
    Submodule.eq_of_le_of_finrank_le hsub (hdim_span.trans_eq hdim_one.symm)
  refine ⟨π, hπ, ?_⟩
  ext i j
  have hmem : L.row i ∈ (ℝ ∙ π) := heq_span.symm ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc_sum : c = 1 := by
    have hsum_i : ∑ k : Ω, L.row i k = 1 := hL.row_sum i
    rw [← hc] at hsum_i
    simpa [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπ.sum_eq_one] using hsum_i
  subst hc_sum
  have hrow_eq : L.row i = π := by simpa using hc.symm
  exact congr_fun hrow_eq j

/-- Every row-stochastic matrix $L$ on a nonempty finite state space of rank $1$ has all rows
identical, so $L = \Pi$ (`stationaryMatrix π`) for a probability distribution $\pi$. -/
theorem exists_eq_stationaryMatrix_of_isStochasticMatrix_of_rank_one {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] {L : Matrix Ω Ω ℝ} (hL : IsStochasticMatrix L) (hrank : L.rank = 1) :
    ∃ π : Ω → ℝ, IsProbDist π ∧ L = stationaryMatrix π :=
  exists_eq_stationaryMatrix_of_isStochasticMatrix_of_rank_le_one hL hrank.le

/-- Right-multiplication invariance of a matrix power limit: if $P^n \to P^\infty$ as
$n \to \infty$, then $P^\infty P = P^\infty$. -/
theorem mul_self_eq_of_tendsto_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P P_inf : Matrix Ω Ω ℝ} (hlim : Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 P_inf)) :
    P_inf * P = P_inf := by
  have hmul : Tendsto (fun n : ℕ ↦ P ^ n * P) atTop (𝓝 (P_inf * P)) :=
    (continuous_id.matrix_mul continuous_const).tendsto P_inf |>.comp hlim
  have hshift : Tendsto (fun n : ℕ ↦ P ^ (n + 1)) atTop (𝓝 P_inf) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hmul' : Tendsto (fun n : ℕ ↦ P ^ (n + 1)) atTop (𝓝 (P_inf * P)) :=
    hmul.congr fun n ↦ (pow_succ P n).symm
  exact tendsto_nhds_unique hmul' hshift

/-- Equating a row of $\Pi P = \Pi$ yields $\pi P = \pi$, i.e., `IsStationaryMeasure P π`. -/
theorem isStationaryMeasure_of_stationaryMatrix_mul_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (h : stationaryMatrix π * P = stationaryMatrix π) :
    IsStationaryMeasure P π := by
  obtain ⟨i₀⟩ := ‹Nonempty Ω›
  rw [isStationaryMeasure_iff]
  ext j
  simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using congr_fun (congr_fun h i₀) j

/-- Applying Perron's theorem to $P^T$ shows that any stationary probability distribution $\pi$ of
a positive row-stochastic matrix $P$ is strictly positive on every state (full support) and is the
unique stationary probability distribution of $P$. -/
theorem unique_and_pos_stationary_of_positive_stochastic {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hPpos : IsPositiveMatrix P) :
    (∀ π : Ω → ℝ, IsProbDist π → IsStationaryMeasure P π →
      (∀ x : Ω, 0 < π x) ∧ Function.support π = Set.univ) ∧
    (∀ π₁ π₂ : Ω → ℝ,
      IsProbDist π₁ → IsStationaryMeasure P π₁ →
      IsProbDist π₂ → IsStationaryMeasure P π₂ → π₁ = π₂) := by
  classical
  have hr_tr : Pᵀ.perronRoot = 1 :=
    (transpose_charpoly_and_spectrum_eq P).2.2.2.trans
      (perronRoot_eq_one_of_positive_stochastic hP hPpos)
  obtain ⟨μ₀, hμ₀_prob, hμ₀_pos, hPTμ₀⟩ := hPpos.transpose.exists_probDist_eigenvector
  rw [hr_tr, one_smul] at hPTμ₀
  have hPTμ₀' : Pᵀ *ᵥ μ₀ = (1 : ℝ) • μ₀ := by simpa using hPTμ₀
  have heq_μ₀ : ∀ π : Ω → ℝ, IsProbDist π → IsStationaryMeasure P π → π = μ₀ := by
    intro π hπ_prob hπ_stat
    have hPTπ : Pᵀ *ᵥ π = (1 : ℝ) • π := by
      rw [Matrix.mulVec_transpose, one_smul]
      exact (isStationaryMeasure_iff P π).mp hπ_stat
    obtain ⟨c, rfl⟩ :=
      hPpos.transpose.isIrreducible.exists_eq_smul_of_mulVec_eq_smul hμ₀_pos hPTμ₀' hPTπ
    have hc : c = 1 := by
      have hsum := hπ_prob.sum_eq_one
      simpa [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hμ₀_prob.sum_eq_one] using hsum
    subst hc
    exact one_smul ℝ μ₀
  refine ⟨fun π hπ_prob hπ_stat ↦ ?_,
    fun π₁ π₂ h1p h1s h2p h2s ↦ (heq_μ₀ π₁ h1p h1s).trans (heq_μ₀ π₂ h2p h2s).symm⟩
  rw [heq_μ₀ π hπ_prob hπ_stat]
  exact ⟨hμ₀_pos, Set.eq_univ_iff_forall.mpr fun x ↦ (hμ₀_pos x).ne'⟩

/-- **Linear-algebra convergence theorem for positive stochastic matrices**: every positive
row-stochastic matrix $P$ on a nonempty finite state space $\Omega$ possesses a unique stationary
probability distribution $\pi$, $\pi$ assigns strictly positive probability to every state,
$P^n \to \Pi$, and $\sigma P^n \to \pi$ (both coordinatewise and in total variation) for every
initial probability distribution $\sigma$. -/
theorem exists_stationary_limit_linear_algebra {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hPpos : IsPositiveMatrix P) :
    ∃ π : Ω → ℝ, IsProbDist π ∧ IsStationaryMeasure P π ∧ (∀ x : Ω, 0 < π x) ∧
      Function.support π = Set.univ ∧
      (∀ π' : Ω → ℝ, IsProbDist π' → IsStationaryMeasure P π' → π' = π) ∧
      Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryMatrix π)) ∧
      (∀ σ : Ω → ℝ, IsProbDist σ →
        Tendsto (fun n : ℕ ↦ σ ᵥ* P ^ n) atTop (𝓝 π) ∧
        Tendsto (fun n : ℕ ↦ tvDistVec (σ ᵥ* P ^ n) π) atTop (𝓝 0)) := by
  obtain ⟨P_inf, hlim, hstoch, hrank⟩ :=
    exists_tendsto_pow_isStochasticMatrix_and_rank_one hP hPpos
  obtain ⟨π, hπ_prob, rfl⟩ :=
    exists_eq_stationaryMatrix_of_isStochasticMatrix_of_rank_one hstoch hrank
  have hπ_stat : IsStationaryMeasure P π :=
    isStationaryMeasure_of_stationaryMatrix_mul_eq (mul_self_eq_of_tendsto_pow hlim)
  obtain ⟨hpos_supp, huniq⟩ := unique_and_pos_stationary_of_positive_stochastic hP hPpos
  obtain ⟨hπ_pos, hπ_supp⟩ := hpos_supp π hπ_prob hπ_stat
  exact ⟨π, hπ_prob, hπ_stat, hπ_pos, hπ_supp, fun π' h1 h2 ↦ huniq π' π h1 h2 hπ_prob hπ_stat,
    hlim, fun σ hσ ↦ tendsto_vecMul_pow_of_tendsto_stationaryMatrix hlim hσ⟩

/-- **Fundamental Theorem of Markov Chains via Linear Algebra (matrix form)**: every finite ergodic
row-stochastic transition matrix $P$ on a nonempty state space $\Omega$ admits a unique stationary
probability distribution $\pi$, $\pi(x) > 0$ for every $x \in \Omega$, $P^n \to \Pi$, and
$\sigma P^n \to \pi$ (both coordinatewise and in total variation) from every initial probability
distribution $\sigma$. -/
theorem fundamental_theorem_linear_algebra {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hErg : IsErgodic P) :
    ∃ π : Ω → ℝ, (∃! π' : Ω → ℝ, IsProbDist π' ∧ IsStationaryMeasure P π') ∧
      IsProbDist π ∧ IsStationaryMeasure P π ∧ (∀ x : Ω, 0 < π x) ∧
      (∀ π' : Ω → ℝ, IsProbDist π' → IsStationaryMeasure P π' → π' = π) ∧
      Tendsto (fun n : ℕ ↦ P ^ n) atTop (𝓝 (stationaryMatrix π)) ∧
      (∀ σ : Ω → ℝ, IsProbDist σ →
        Tendsto (fun n : ℕ ↦ σ ᵥ* P ^ n) atTop (𝓝 π) ∧
        Tendsto (fun n : ℕ ↦ tvDistVec (σ ᵥ* P ^ n) π) atTop (𝓝 0)) := by
  obtain ⟨k, hk, hpos_k⟩ := exists_pos_pow_ge_one_forall_ge_of_isErgodic hErg
  obtain ⟨π, hπ_prob, hπ_stat_k, hπ_pos, _, _, hlim_k, _⟩ :=
    exists_stationary_limit_linear_algebra (hP.pow k) (hpos_k k le_rfl)
  obtain ⟨huniq, hπ_stat, _, hlim_P, _⟩ :=
    fundamental_theorem_of_positive_case hP hk hπ_prob hπ_stat_k hπ_pos hlim_k
  exact ⟨π, huniq, hπ_prob, hπ_stat, hπ_pos, fun _ h1 h2 ↦ huniq.unique ⟨h1, h2⟩ ⟨hπ_prob, hπ_stat⟩,
    hlim_P, fun σ hσ ↦ tendsto_vecMul_pow_of_tendsto_stationaryMatrix hlim_P hσ⟩

/-- **Fundamental Theorem of Markov Chains via Linear Algebra (process form)**: for any finite,
discrete-time, time-homogeneous Markov chain $(X_n)_{n \ge 0}$ on $(\Omega_0, \mu)$ whose transition
matrix $P$ is ergodic, there exists a unique stationary probability distribution $\pi$ of $P$,
$\pi$ assigns strictly positive probability to every state, and the marginal chain distribution
`chainDist μ X n` converges to $\pi$ as $n \to \infty$ (both coordinatewise and in total variation).
-/
theorem tendsto_chainDist_linear_algebra {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {X : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ}
    (hMC : IsTimeHomogeneousMarkovChain μ X P) (hErg : IsErgodic P) :
    ∃ π : Ω → ℝ, (∃! π' : Ω → ℝ, IsProbDist π' ∧ IsStationaryMeasure P π') ∧
      IsProbDist π ∧ IsStationaryMeasure P π ∧ (∀ x : Ω, 0 < π x) ∧
      (∀ π' : Ω → ℝ, IsProbDist π' → IsStationaryMeasure P π' → π' = π) ∧
      Tendsto (fun n : ℕ ↦ chainDist μ X n) atTop (𝓝 π) ∧
      Tendsto (fun n : ℕ ↦ tvDistVec (chainDist μ X n) π) atTop (𝓝 0) := by
  classical
  have hσ0 : IsProbDist (chainDist μ X 0) := isProbDist_chainDist (hMC.measurable_step 0)
  have _ : Nonempty Ω := hσ0.nonempty
  obtain ⟨π, huniq, hπ_prob, hπ_stat, hπ_pos, hπ_eq, _, hconv_all⟩ :=
    fundamental_theorem_linear_algebra hMC.isStochastic hErg
  obtain ⟨hvec, htv⟩ := hconv_all (chainDist μ X 0) hσ0
  exact ⟨π, huniq, hπ_prob, hπ_stat, hπ_pos, hπ_eq,
    hvec.congr fun n ↦ (chainDist_eq_vecMul_pow hMC n).symm,
    htv.congr fun n ↦ by rw [chainDist_eq_vecMul_pow hMC n]⟩

end RankOneLimitAndFundamentalTheorem

/-! ### 5. Non-degenerate multi-state benchmark witnesses -/

section BenchmarkWitnesses

/-- Concrete $2 \times 2$ Jordan canonical limit witness on `Matrix.flipChainFinTwo`: its complex
Jordan form has first block $[1]$ and strict contraction on all remaining blocks, with Jordan powers
converging to the rank-$1$ matrix `jordanLimitMatrix 2`. -/
theorem jordan_limit_witness_flipChainFinTwo :
    (jordanLimitMatrix 2).rank = 1 ∧
    ∃ (p : ℕ) (hp : 1 ≤ p) (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = 2)
      (M : (Matrix (Fin 2) (Fin 2) ℂ)ˣ),
      r ⟨0, hp⟩ = 1 ∧ μ ⟨0, hp⟩ = 1 ∧
      (∀ i : Fin p, i ≠ ⟨0, hp⟩ → ‖μ i‖ < 1) ∧
      Matrix.flipChainFinTwo.map Complex.ofReal =
        M.val * Matrix.jordanNormalMatrix r μ hsum * M.inv ∧
      Tendsto (fun n : ℕ ↦ (Matrix.jordanNormalMatrix r μ hsum) ^ n) atTop
        (𝓝 (jordanLimitMatrix 2)) := by
  refine ⟨jordanLimitMatrix_rank_eq_one (by decide), ?_⟩
  obtain ⟨p, hp, r, μ, hsum, M, _, hr0, hμ0, hlt, hJNF, hlim⟩ :=
    exists_jordan_form_and_tendsto_jordanLimitMatrix Matrix.isStochasticMatrix_flipChainFinTwo
      isPositiveMatrix_flipChainFinTwo (Equiv.refl (Fin 2))
  exact ⟨p, hp, r, μ, hsum, M, hr0, hμ0, hlt, by simpa using hJNF, hlim⟩

/-- The lazy directed $3$-cycle transition matrix on `Fin 3`, which has zero entries (hence is not
positive in one step) yet is row-stochastic and ergodic because its square is strictly positive. -/
noncomputable def lazyDirectedThreeCycle : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 2, 1 / 2, 0], ![0, 1 / 2, 1 / 2], ![1 / 2, 0, 1 / 2]]

/-- Definitional unfolding of `lazyDirectedThreeCycle`. -/
lemma lazyDirectedThreeCycle_def :
    lazyDirectedThreeCycle =
      Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0], ![0, 1 / 2, 1 / 2], ![1 / 2, 0, 1 / 2]] :=
  rfl

/-- Entrywise evaluation of `lazyDirectedThreeCycle`. -/
@[simp, grind =]
lemma lazyDirectedThreeCycle_apply (i j : Fin 3) :
    lazyDirectedThreeCycle i j =
      ![![(1 / 2 : ℝ), 1 / 2, 0], ![0, 1 / 2, 1 / 2], ![1 / 2, 0, 1 / 2]] i j :=
  rfl

/-- Non-vacuity witness on `Fin 3`: `lazyDirectedThreeCycle` is row-stochastic and ergodic without
being positive in one step, and `fundamental_theorem_linear_algebra` establishes convergence of all
initial probability distributions to its unique positive stationary distribution $(1/3, 1/3, 1/3)$.
-/
theorem fundamental_theorem_witness_lazyDirectedThreeCycle :
    IsStochasticMatrix lazyDirectedThreeCycle ∧
    ¬ IsPositiveMatrix lazyDirectedThreeCycle ∧
    IsErgodic lazyDirectedThreeCycle ∧
    Tendsto (fun n : ℕ ↦ lazyDirectedThreeCycle ^ n) atTop
      (𝓝 (stationaryMatrix (fun _ : Fin 3 ↦ (1 / 3 : ℝ)))) ∧
    (∀ σ : Fin 3 → ℝ, IsProbDist σ →
      Tendsto (fun n : ℕ ↦ σ ᵥ* lazyDirectedThreeCycle ^ n) atTop
        (𝓝 (fun _ : Fin 3 ↦ (1 / 3 : ℝ)))) := by
  have hstoch : IsStochasticMatrix lazyDirectedThreeCycle := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> norm_num [Fin.sum_univ_three]
  have hnot_pos : ¬ IsPositiveMatrix lazyDirectedThreeCycle := by
    intro hpos
    have h02 := hpos 0 2
    norm_num at h02
  have herg : IsErgodic lazyDirectedThreeCycle := by
    rw [isErgodic_iff_isPrimitive]
    refine ⟨hstoch.nonneg, 2, by decide, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  have hunif_prob : IsProbDist (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) :=
    ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three]⟩
  have hunif_stat : IsStationaryMeasure lazyDirectedThreeCycle (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := by
    rw [isStationaryMeasure_iff]
    ext j
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  obtain ⟨π, _, _, _, _, huniq, hlim, hconv⟩ := fundamental_theorem_linear_algebra hstoch herg
  have hπ_eq : (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) = π := huniq _ hunif_prob hunif_stat
  subst hπ_eq
  exact ⟨hstoch, hnot_pos, herg, hlim, fun σ hσ ↦ (hconv σ hσ).1⟩

end BenchmarkWitnesses

end Papers.arxiv_2204_00784
