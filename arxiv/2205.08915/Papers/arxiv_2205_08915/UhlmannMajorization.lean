module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Wilming, "Correlations in typicality
   and an affirmative solution to the exact catalytic entropy conjecture", arXiv:2205.08915
   (v1), https://arxiv.org/abs/2205.08915, DOI: https://doi.org/10.22331/q-2022-11-10-858.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Birkhoff
public import Papers.arxiv_2205_08915.QuantumMajorization

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Schur's Diagonal Majorization and Uhlmann's Eigenvalue Majorization Theorem

This module formalizes Schur's diagonal majorization theorem, Uhlmann's theorem characterizing
quantum majorization `QuantumMajorizes ρ σ` via classical majorization of eigenvalue vectors, and
the eigenvalue-permutation characterization of unitary equivalence from Henrik Wilming,
*"Correlations in typicality and an affirmative solution to the exact catalytic entropy
conjecture"*, `arXiv:2205.08915v2`.

## Main declarations

* `Papers.arxiv_2205_08915.unitaryModSqMatrix`,
  `Papers.arxiv_2205_08915.unitaryModSqMatrix_mem_doublyStochastic`,
  `Papers.arxiv_2205_08915.norm_entry_le_one_of_unitary`
* `Papers.arxiv_2205_08915.diag_majorizedBy_eigenvalues`
* `Papers.arxiv_2205_08915.diagConjMap`,
  `Papers.arxiv_2205_08915.quantumMajorizes_iff_eigenvalues_mem_convexHull`,
  `Papers.arxiv_2205_08915.quantumMajorizes_iff_classicalMajorizes_eigenvalues`,
  `Papers.arxiv_2205_08915.quantumMajorizes_iff_exists_doublyStochastic_eigenvalues`,
  `Papers.arxiv_2205_08915.quantumMajorizes_iff_majorizedBy_eigenvalues`
* `Papers.arxiv_2205_08915.unitarilyEquiv_iff_permEquivVec_eigenvalues`,
  `Papers.arxiv_2205_08915.unitarilyEquiv_iff_exists_perm_eigenvalues`,
  `Papers.arxiv_2205_08915.unitarilyEquiv_iff_decSort_eigenvalues_eq`

## Source correspondence

Read against `exact_solution_cec.tex` (`arXiv:2205.08915v2`):

* Line 187 (equivalence of random-unitary majorization $\sigma = \sum_i p_i U_i \rho U_i^\dagger$
  and eigenvalue permutation-convex-hull majorization $\vec\lambda_\sigma = \sum_i q_i \Pi_i
  \vec\lambda_\rho$): `diag_majorizedBy_eigenvalues`,
  `quantumMajorizes_iff_eigenvalues_mem_convexHull`,
  `quantumMajorizes_iff_classicalMajorizes_eigenvalues`,
  `quantumMajorizes_iff_majorizedBy_eigenvalues`,
  `unitarilyEquiv_iff_permEquivVec_eigenvalues`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Function Matrix

namespace Papers.arxiv_2205_08915

section SchurAndUhlmann

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The matrix of squared moduli `(|U_{i,j}|^2)_{i,j}` of a unitary matrix `U`. -/
def unitaryModSqMatrix (U : Matrix.unitaryGroup d ℂ) : Matrix d d ℝ :=
  Matrix.of fun i j ↦ ‖U.1 i j‖ ^ 2

@[simp]
theorem unitaryModSqMatrix_apply (U : Matrix.unitaryGroup d ℂ) (i j : d) :
    unitaryModSqMatrix U i j = ‖U.1 i j‖ ^ 2 := by rfl

private theorem sum_norm_sq_row_unitary (V : Matrix.unitaryGroup d ℂ) (i : d) :
    ∑ j : d, ‖V.1 i j‖ ^ 2 = 1 := by
  have hii : (V.1 * star V.1) i i = 1 := by
    rw [Unitary.mul_star_self_of_mem V.2, Matrix.one_apply_eq]
  have hre := congrArg RCLike.re hii
  rw [RCLike.one_re, Matrix.mul_apply, map_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.star_apply, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Every entry of a unitary matrix has norm at most `1`. -/
theorem norm_entry_le_one_of_unitary (V : Matrix.unitaryGroup d ℂ) (i j : d) :
    ‖V.1 i j‖ ≤ 1 := by
  have hsq : ‖V.1 i j‖ ^ 2 ≤ 1 := by
    rw [← sum_norm_sq_row_unitary V i]
    exact Finset.single_le_sum (f := fun k ↦ ‖V.1 i k‖ ^ 2) (fun k _ ↦ sq_nonneg _)
      (Finset.mem_univ j)
  nlinarith [norm_nonneg (V.1 i j)]

/-- For every unitary matrix `U`, `unitaryModSqMatrix U` is doubly stochastic. -/
theorem unitaryModSqMatrix_mem_doublyStochastic (U : Matrix.unitaryGroup d ℂ) :
    unitaryModSqMatrix U ∈ doublyStochastic ℝ d := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ sq_nonneg _, fun i ↦ sum_norm_sq_row_unitary U i, fun j ↦ ?_⟩
  simp only [unitaryModSqMatrix_apply]
  have hcol : (∑ i : d, ‖U.1 i j‖ ^ 2) =
      ∑ i : d, ‖(star U : Matrix.unitaryGroup d ℂ).1 j i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖U.1 i j‖ ^ 2 = ‖star (U.1 i j)‖ ^ 2
    rw [norm_star]
  rw [hcol]
  exact sum_norm_sq_row_unitary (star U) j

private lemma re_mul_ofReal_mul_star (z : ℂ) (r : ℝ) :
    RCLike.re (z * RCLike.ofReal (K := ℂ) r * star z) = ‖z‖ ^ 2 * r := by
  rw [mul_right_comm, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
    RCLike.ofReal_re]

/-- The real diagonal of `W * diagonal (ofReal ∘ v) * star W` for a unitary `W` equals
`unitaryModSqMatrix W *ᵥ v`. -/
theorem re_diag_unitary_conj_diagonal (W : Matrix.unitaryGroup d ℂ) (v : d → ℝ) :
    (fun i : d ↦
      RCLike.re ((W.1 * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ v) * star W.1) i i)) =
      unitaryModSqMatrix W *ᵥ v := by
  ext i
  have hmul : (W.1 * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ v) * star W.1) i i =
      ∑ j : d, W.1 i j * RCLike.ofReal (K := ℂ) (v j) * star (W.1 i j) := by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply, Matrix.star_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hmul, map_sum, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ re_mul_ofReal_mul_star (W.1 i j) (v j)

/-- Schur's diagonal majorization theorem: for any Hermitian matrix `A : Matrix (Fin k) (Fin k) ℂ`,
the vector of real parts of its diagonal entries is majorized by `hA.eigenvalues`. -/
theorem diag_majorizedBy_eigenvalues {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.IsHermitian) :
    TauCeti.MajorizedBy (fun i : Fin k ↦ RCLike.re (A i i)) hA.eigenvalues := by
  let U := hA.eigenvectorUnitary
  have hdiag : (fun i : Fin k ↦ RCLike.re (A i i)) =
      unitaryModSqMatrix U *ᵥ hA.eigenvalues := by
    rw [← re_diag_unitary_conj_diagonal U hA.eigenvalues]
    ext i
    have hspec := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    exact congrArg (fun M : Matrix (Fin k) (Fin k) ℂ ↦ RCLike.re (M i i)) hspec
  rw [TauCeti.majorizedBy_iff_exists_doublyStochastic]
  exact ⟨unitaryModSqMatrix U, unitaryModSqMatrix_mem_doublyStochastic U, hdiag⟩

/-- Birkhoff–Hardy–Littlewood–Pólya bridge on an arbitrary finite index type `d`: a vector `a`
lies in the convex hull of the permutation orbit of `b` if and only if `a = D *ᵥ b` for some
doubly stochastic matrix `D ∈ doublyStochastic ℝ d`. -/
theorem mem_convexHull_perm_iff_exists_doublyStochastic {a b : d → ℝ} :
    a ∈ convexHull ℝ (Set.range fun π : Equiv.Perm d ↦ b ∘ π) ↔
      ∃ D ∈ doublyStochastic ℝ d, a = D *ᵥ b := by
  have hlin : IsLinearMap ℝ fun D : Matrix d d ℝ ↦ D *ᵥ b :=
    ⟨fun D₁ D₂ ↦ Matrix.add_mulVec D₁ D₂ b, fun c D ↦ Matrix.smul_mulVec c D b⟩
  have himage : (fun D : Matrix d d ℝ ↦ D *ᵥ b) ''
        {π.permMatrix ℝ | π : Equiv.Perm d} =
      Set.range fun π : Equiv.Perm d ↦ b ∘ π := by
    ext x
    simp [Matrix.permMatrix_mulVec, eq_comm]
  rw [← himage, ← hlin.image_convexHull, ← doublyStochastic_eq_convexHull_permMatrix,
    Set.mem_image]
  exact ⟨fun ⟨D, hD, hDa⟩ ↦ ⟨D, hD, hDa.symm⟩, fun ⟨D, hD, hDa⟩ ↦ ⟨D, hD, hDa.symm⟩⟩

/-- Unitary conjugation of a real diagonal matrix: `v ↦ U * diagonal (ofReal ∘ v) * star U`. -/
def diagConjMap (U : Matrix.unitaryGroup d ℂ) (v : d → ℝ) : Matrix d d ℂ :=
  U.1 * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ v) * star U.1

/-- Definitional expansion of `diagConjMap`. -/
theorem diagConjMap_def (U : Matrix.unitaryGroup d ℂ) (v : d → ℝ) :
    diagConjMap U v = U.1 * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ v) * star U.1 := by rfl

/-- `diagConjMap U` is an `ℝ`-linear map. -/
theorem isLinearMap_diagConjMap (U : Matrix.unitaryGroup d ℂ) :
    IsLinearMap ℝ (diagConjMap U) where
  map_add v w := by
    have hd : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ (v + w)) =
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ v) +
          Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ w) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    dsimp only [diagConjMap]
    rw [hd, Matrix.mul_add, Matrix.add_mul]
  map_smul c v := by
    have hd : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ (c • v)) =
        c • Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ v) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, RCLike.real_smul_eq_coe_mul]
    dsimp only [diagConjMap]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]

/-- For any Hermitian matrix `ρ`, unitary `U`, and permutation `π`,
`diagConjMap U (hρ.eigenvalues ∘ π)` is unitarily equivalent to `ρ`. -/
theorem unitarilyEquiv_diagConjMap_eigenvalues_comp {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian)
    (U : Matrix.unitaryGroup d ℂ) (π : Equiv.Perm d) :
    UnitarilyEquiv ρ (diagConjMap U (hρ.eigenvalues ∘ π)) := by
  have h1 : UnitarilyEquiv (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hρ.eigenvalues)) ρ := by
    rw [unitarilyEquiv_def]
    refine ⟨hρ.eigenvectorUnitary, ?_⟩
    have hspec := hρ.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at hspec
  have h2 : UnitarilyEquiv (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hρ.eigenvalues))
      (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ (hρ.eigenvalues ∘ π))) := by
    have hsub : (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hρ.eigenvalues)).submatrix π π =
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ (hρ.eigenvalues ∘ π)) := by
      ext i j
      simp [Matrix.diagonal_apply, π.injective.eq_iff]
    rw [← hsub]
    exact UnitarilyEquiv.submatrix_equiv _ π
  have h3 : UnitarilyEquiv (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ (hρ.eigenvalues ∘ π)))
      (diagConjMap U (hρ.eigenvalues ∘ π)) :=
    (unitarilyEquiv_def _ _).mpr ⟨U, rfl⟩
  exact (h1.symm.trans h2).trans h3

/-- For any Hermitian matrix `ρ`, unitary `U`, and vector `v` in the convex hull of the
permutation orbit of `hρ.eigenvalues`, `ρ` quantum-majorizes `diagConjMap U v`. -/
theorem quantumMajorizes_diagConjMap_of_mem_convexHull {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian)
    (U : Matrix.unitaryGroup d ℂ) {v : d → ℝ}
    (hv : v ∈ convexHull ℝ (Set.range fun π : Equiv.Perm d ↦ hρ.eigenvalues ∘ π)) :
    QuantumMajorizes ρ (diagConjMap U v) := by
  have himg : diagConjMap U v ∈
      convexHull ℝ (diagConjMap U '' Set.range fun π : Equiv.Perm d ↦ hρ.eigenvalues ∘ π) := by
    rw [← (isLinearMap_diagConjMap U).image_convexHull]
    exact Set.mem_image_of_mem (diagConjMap U) hv
  rw [quantumMajorizes_def]
  refine convexHull_mono ?_ himg
  rintro _ ⟨_, ⟨π, rfl⟩, rfl⟩
  exact unitarilyEquiv_diagConjMap_eigenvalues_comp hρ U π

/-- Uhlmann's theorem (general index type `d`): for Hermitian matrices `ρ, σ : Matrix d d ℂ`,
`QuantumMajorizes ρ σ` holds if and only if `hσ.eigenvalues` lies in the convex hull of the
permutation orbit of `hρ.eigenvalues`. -/
theorem quantumMajorizes_iff_eigenvalues_mem_convexHull {ρ σ : Matrix d d ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    QuantumMajorizes ρ σ ↔
      hσ.eigenvalues ∈ convexHull ℝ (Set.range fun π : Equiv.Perm d ↦ hρ.eigenvalues ∘ π) := by
  constructor
  · rw [quantumMajorizes_def]
    intro hmaj
    let U_σ := hσ.eigenvectorUnitary
    let Φ : Matrix d d ℂ → (d → ℝ) := fun X i ↦
      RCLike.re ((star U_σ.1 * X * U_σ.1) i i)
    have hΦ_lin : IsLinearMap ℝ Φ :=
      { map_add := fun X Y ↦ by
          ext i
          simp [Φ, Matrix.mul_add, Matrix.add_mul]
        map_smul := fun c X ↦ by
          ext i
          simp [Φ, RCLike.real_smul_eq_coe_mul] }
    have hΦ_σ : Φ σ = hσ.eigenvalues := by
      have hspec := hσ.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      have hdiag : star U_σ.1 * σ * U_σ.1 =
          Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hσ.eigenvalues) := by
        calc star U_σ.1 * σ * U_σ.1
            = (star U_σ.1 * U_σ.1) *
                Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hσ.eigenvalues) *
                (star U_σ.1 * U_σ.1) := by
              conv_lhs => rw [hspec]
              simp only [U_σ, Matrix.mul_assoc]
          _ = Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hσ.eigenvalues) := by
              rw [Unitary.star_mul_self_of_mem U_σ.2, Matrix.one_mul, Matrix.mul_one]
      ext i
      simp [Φ, hdiag]
    have hΦ_orbit : ∀ τ : Matrix d d ℂ, UnitarilyEquiv ρ τ →
        Φ τ ∈ convexHull ℝ (Set.range fun π : Equiv.Perm d ↦ hρ.eigenvalues ∘ π) := by
      intro τ hτ
      rw [unitarilyEquiv_def] at hτ
      rcases hτ with ⟨V, rfl⟩
      let W : Matrix.unitaryGroup d ℂ := star U_σ * V * hρ.eigenvectorUnitary
      have hW_eq : star U_σ.1 * (V.1 * ρ * star V.1) * U_σ.1 =
          W.1 * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hρ.eigenvalues) * star W.1 := by
        have hρ_spec := hρ.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hρ_spec
        conv_lhs => rw [hρ_spec]
        simp only [W, Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, Matrix.mul_assoc]
      have hΦ_τ : Φ (V.1 * ρ * star V.1) = unitaryModSqMatrix W *ᵥ hρ.eigenvalues := by
        rw [← re_diag_unitary_conj_diagonal W hρ.eigenvalues]
        ext i
        exact congrArg (fun M : Matrix d d ℂ ↦ RCLike.re (M i i)) hW_eq
      rw [mem_convexHull_perm_iff_exists_doublyStochastic]
      exact ⟨unitaryModSqMatrix W, unitaryModSqMatrix_mem_doublyStochastic W, hΦ_τ⟩
    rw [← hΦ_σ]
    have himg : Φ σ ∈ convexHull ℝ (Φ '' {τ : Matrix d d ℂ | UnitarilyEquiv ρ τ}) := by
      rw [← hΦ_lin.image_convexHull]
      exact Set.mem_image_of_mem Φ hmaj
    refine convexHull_min ?_ (convex_convexHull ℝ _) himg
    rintro _ ⟨τ, hτ, rfl⟩
    exact hΦ_orbit τ hτ
  · intro hv
    have hσ_eq : diagConjMap hσ.eigenvectorUnitary hσ.eigenvalues = σ := by
      have hspec := hσ.spectral_theorem.symm
      rwa [Unitary.conjStarAlgAut_apply] at hspec
    rw [← hσ_eq]
    exact quantumMajorizes_diagConjMap_of_mem_convexHull hρ hσ.eigenvectorUnitary hv

/-- Uhlmann's theorem (`ClassicalMajorizes` form on general `d`): for Hermitian matrices `ρ, σ`,
`QuantumMajorizes ρ σ ↔ ClassicalMajorizes hρ.eigenvalues hσ.eigenvalues`. -/
theorem quantumMajorizes_iff_classicalMajorizes_eigenvalues {ρ σ : Matrix d d ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    QuantumMajorizes ρ σ ↔ ClassicalMajorizes hρ.eigenvalues hσ.eigenvalues := by
  rw [quantumMajorizes_iff_eigenvalues_mem_convexHull hρ hσ,
    classicalMajorizes_iff_mem_convexHull_range]

/-- Uhlmann's theorem (doubly stochastic form): for Hermitian matrices `ρ, σ : Matrix d d ℂ`,
`QuantumMajorizes ρ σ` holds if and only if `hσ.eigenvalues = D *ᵥ hρ.eigenvalues` for some
doubly stochastic matrix `D ∈ doublyStochastic ℝ d`. -/
theorem quantumMajorizes_iff_exists_doublyStochastic_eigenvalues {ρ σ : Matrix d d ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    QuantumMajorizes ρ σ ↔
      ∃ D ∈ doublyStochastic ℝ d, hσ.eigenvalues = D *ᵥ hρ.eigenvalues :=
  (quantumMajorizes_iff_eigenvalues_mem_convexHull hρ hσ).trans
    mem_convexHull_perm_iff_exists_doublyStochastic

/-- Uhlmann's theorem (`Fin k` vector majorization form): for Hermitian matrices
`ρ, σ : Matrix (Fin k) (Fin k) ℂ`, `QuantumMajorizes ρ σ` holds if and only if
`TauCeti.MajorizedBy hσ.eigenvalues hρ.eigenvalues`. -/
theorem quantumMajorizes_iff_majorizedBy_eigenvalues {k : ℕ}
    {ρ σ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    QuantumMajorizes ρ σ ↔ TauCeti.MajorizedBy hσ.eigenvalues hρ.eigenvalues := by
  rw [quantumMajorizes_iff_eigenvalues_mem_convexHull hρ hσ,
    ← TauCeti.majorizedBy_iff_mem_convexHull_perm]

/-- Two Hermitian matrices `ρ, σ : Matrix d d ℂ` on any finite index type `d` are unitarily
equivalent if and only if their eigenvalue tuples are permutation-equivalent (`PermEquivVec`). -/
theorem unitarilyEquiv_iff_permEquivVec_eigenvalues {ρ σ : Matrix d d ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    UnitarilyEquiv ρ σ ↔ PermEquivVec hρ.eigenvalues hσ.eigenvalues := by
  constructor
  · intro h
    have h₁ : ClassicalMajorizes hρ.eigenvalues hσ.eigenvalues :=
      (quantumMajorizes_iff_classicalMajorizes_eigenvalues hρ hσ).mp
        (QuantumMajorizes.of_unitarilyEquiv h)
    have h₂ : ClassicalMajorizes hσ.eigenvalues hρ.eigenvalues :=
      (quantumMajorizes_iff_classicalMajorizes_eigenvalues hσ hρ).mp
        (QuantumMajorizes.of_unitarilyEquiv h.symm)
    exact classicalMajorizes_antisymm_iff.mp ⟨h₁, h₂⟩
  · rw [permEquivVec_def]
    rintro ⟨π, hπ⟩
    have hσ_eq : diagConjMap hσ.eigenvectorUnitary (hρ.eigenvalues ∘ π) = σ := by
      rw [← hπ]
      have hspec := hσ.spectral_theorem.symm
      rwa [Unitary.conjStarAlgAut_apply] at hspec
    rw [← hσ_eq]
    exact unitarilyEquiv_diagConjMap_eigenvalues_comp hρ hσ.eigenvectorUnitary π

/-- Two Hermitian matrices `ρ, σ : Matrix (Fin k) (Fin k) ℂ` are unitarily equivalent if and only
if their eigenvalue tuples differ by a permutation. -/
theorem unitarilyEquiv_iff_exists_perm_eigenvalues {k : ℕ}
    {ρ σ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    UnitarilyEquiv ρ σ ↔ ∃ π : Equiv.Perm (Fin k), hσ.eigenvalues = hρ.eigenvalues ∘ π :=
  (unitarilyEquiv_iff_permEquivVec_eigenvalues hρ hσ).trans permEquivVec_def

/-- Two Hermitian matrices `ρ, σ : Matrix (Fin k) (Fin k) ℂ` are unitarily equivalent if and only
if their decreasingly sorted eigenvalue vectors coincide. -/
theorem unitarilyEquiv_iff_decSort_eigenvalues_eq {k : ℕ}
    {ρ σ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    UnitarilyEquiv ρ σ ↔ TauCeti.decSort hσ.eigenvalues = TauCeti.decSort hρ.eigenvalues :=
  (unitarilyEquiv_iff_exists_perm_eigenvalues hρ hσ).trans
    TauCeti.decSort_eq_iff_exists_perm.symm

end SchurAndUhlmann

end Papers.arxiv_2205_08915

end
