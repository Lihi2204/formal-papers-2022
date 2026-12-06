module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Bilbao, Michele Ducceschi, Fabiana
   Zama, "Explicit Exactly Energy-conserving Methods for Hamiltonian Systems", arXiv:2206.12391,
   https://arxiv.org/abs/2206.12391. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12391.VonKarmanPlate
public import Papers.arxiv_2206_12391.SplitAndClassical
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Semi-Discrete Matrices, Time-Stepping Schemes, and CFL Stability for the Föppl–von Kármán Plate

This module completes Section 4.3 of Stefan Bilbao, Michele Ducceschi, and
Fabiana Zama, *Explicit Exactly Energy-conserving Methods for Hamiltonian Systems*
(`arXiv:2206.12391v1`, `bilbao_submission_arxiv.tex`), building on the continuous plate PDE and
6-term discrete bracket `vkBracketVec` established in `VonKarmanPlate.lean`:

1. **2D Dirichlet Laplacian and biharmonic matrices (eqs. (68)–(71))**:
   - `vkDxPlusMatrix`, `vkDxMinusMatrix`, `vkDyPlusMatrix`, `vkDyMinusMatrix`, with transpose skew
     relations `D_{x-} = -D_{x+}ᵀ` and `D_{y-} = -D_{y+}ᵀ`;
   - `vkLaplacianMatrix` `D_Δ = -(L_{m,h} ⊕_K L_{m,h})` via `Matrix.kroneckerSum` and
     `Matrix.dirichletLaplacian1D`, `vkBiharmonicMatrix` `D_{ΔΔ} = D_Δ * D_Δ`, symmetry and
     positive definiteness of `-D_Δ` and `D_{ΔΔ}`, and exact interior stencil agreement
     `(D_Δ *ᵥ u) p = vkDiscreteLaplacian h (vkExtGrid m u) (p.1, p.2)` and
     `(D_{ΔΔ} *ᵥ u) p = vkDiscreteBiharmonic h (vkExtGrid m u) (p.1, p.2)`.
2. **Semi-discrete Hamiltonian, potential splitting, and exact energy conservation
   (eqs. (71)–(73))**:
   - `vkMassMatrix`, `vkAirySolve`, `vkSemiDiscretePotential`, `vkSplitStiffnessMatrix`,
     `vkSplitNonlinearPotential`, exact potential splitting `V = (1 / 2) qᵀ K q + V'(q)`,
     Fréchet gradient `HasGradientAt (vkSplitNonlinearPotential E ξ m h) (-h² ℓ(q, F)) q`, and
     exact conservation of `hamiltonian (vkMassMatrix ρ ξ m h) (vkSemiDiscretePotential Q E ξ m h)`
     along smooth solutions of eq. (71).
3. **Time-stepping schemes and grid-spacing stability bound (eqs. (74)–(76))**:
   - Störmer–Verlet plate step `IsVkStormerVerletStep` (eq. (74));
   - Linearly implicit energy-conserving plate step `IsVkLinearlyImplicitStep` and discrete energy
     `vkLinearlyImplicitEnergy` (eq. (75), Bilbao 2008), proving
     `vkLinearlyImplicit_energy_conserved`;
   - Spectral bounds `u ⬝ᵥ ((-D_Δ) *ᵥ u) ≤ (8 / h²) (u ⬝ᵥ u)`,
     `u ⬝ᵥ (D_{ΔΔ} *ᵥ u) ≤ (64 / h⁴) (u ⬝ᵥ u)`, and `λ_max(K) ≤ 64 Q / h²`, culminating in the
     grid-spacing lower bound `vk_plate_stability_sufficient` (eq. (76) with flexural
     rigidity `Q`): whenever `h ≥ 2 √k (Q / (ρ ξ))^(1/4)`, we have `k² λ_max(K) ≤ 4 ρ ξ h²` and
     `0 ≤ splitDiscreteEnergy (vkMassMatrix ρ ξ m h) (vkSplitStiffnessMatrix Q m h) ...`.

## Main declarations

* `vkDxPlusMatrix`, `vkDxMinusMatrix`, `vkDyPlusMatrix`, `vkDyMinusMatrix`
* `vkLaplacianMatrix`, `vkBiharmonicMatrix`, `vkLaplacianMatrix_mulVec_eq_vkDiscreteLaplacian`
* `vkMassMatrix`, `vkAirySolve`, `vkSemiDiscretePotential`, `vkSplitStiffnessMatrix`,
  `vkSplitNonlinearPotential`, `vkSemiDiscretePotential_eq_splitPotential`
* `hasGradientAt_vkSplitNonlinearPotential`, `vkSemiDiscrete_energy_conserved`
* `IsVkStormerVerletStep`, `IsVkLinearlyImplicitStep`, `vkLinearlyImplicitEnergy`,
  `vkLinearlyImplicit_energy_conserved`
* `vkNegLaplacian_rayleigh_le`, `vkBiharmonicMatrix_rayleigh_le`,
  `vkSplitStiffnessMatrix_maxEigenvalue_le`, `vk_plate_stability_sufficient`

## Source correspondence

All declarations below reside in `namespace Papers.arxiv_2206_12391`:

* Section 4.3 (eqs. (68)–(71)):
  `vkDxPlusMatrix`, `vkDxMinusMatrix`, `vkDyPlusMatrix`, `vkDyMinusMatrix`, `vkLaplacianMatrix`,
  `vkBiharmonicMatrix`, `vkLaplacianMatrix_mulVec_eq_vkDiscreteLaplacian`,
  `vkBiharmonicMatrix_mulVec_eq_vkDiscreteBiharmonic`.
* Section 4.3 (eqs. (72)–(73)):
  `vkMassMatrix`, `vkAirySolve`, `vkSemiDiscretePotential`, `vkSplitStiffnessMatrix`,
  `vkSplitNonlinearPotential`, `vkSemiDiscretePotential_eq_splitPotential`,
  `hasGradientAt_vkSplitNonlinearPotential`, `vkSemiDiscrete_energy_conserved`.
* Section 4.3 (eqs. (74)–(76)):
  `IsVkStormerVerletStep`, `IsVkLinearlyImplicitStep`, `vkLinearlyImplicitEnergy`,
  `vkLinearlyImplicit_energy_conserved`, `vkSplitStiffnessMatrix_maxEigenvalue_le`,
  `vk_plate_stability_sufficient`.
-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2206_12391

/-! ### 1. 2D Difference, Laplacian, and Biharmonic Matrices (eqs. (68)–(69)) -/

section PlateMatrices

/-- Matrix `D_{x+} : Matrix (Fin m × Fin m) (Fin (m + 1) × Fin m) ℝ` mapping `(m + 1) × m`
x-edge values to `m × m` interior nodes (`-(1 / h) (R_m ⊗ₖ I_m)`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def vkDxPlusMatrix (m : ℕ) (h : ℝ) :
    Matrix (Fin m × Fin m) (Fin (m + 1) × Fin m) ℝ :=
  (-(1 / h)) • (Matrix.diffBidiagMatrix m ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))

theorem vkDxPlusMatrix_def (m : ℕ) (h : ℝ) :
    vkDxPlusMatrix m h =
      (-(1 / h)) • (Matrix.diffBidiagMatrix m ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) := rfl

/-- Matrix `D_{x-} = -D_{x+}ᵀ : Matrix (Fin (m + 1) × Fin m) (Fin m × Fin m) ℝ` mapping `m × m`
interior grid values to `(m + 1) × m` backward x-differences under zero boundary conditions. -/
@[expose, nolint defsWithUnderscore]
noncomputable def vkDxMinusMatrix (m : ℕ) (h : ℝ) :
    Matrix (Fin (m + 1) × Fin m) (Fin m × Fin m) ℝ :=
  (1 / h) • ((Matrix.diffBidiagMatrix m)ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))

theorem vkDxMinusMatrix_def (m : ℕ) (h : ℝ) :
    vkDxMinusMatrix m h =
      (1 / h) • ((Matrix.diffBidiagMatrix m)ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) := rfl

/-- Matrix `D_{y+} : Matrix (Fin m × Fin m) (Fin m × Fin (m + 1)) ℝ` mapping `m × (m + 1)`
y-edge values to `m × m` interior nodes (`-(1 / h) (I_m ⊗ₖ R_m)`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def vkDyPlusMatrix (m : ℕ) (h : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin (m + 1)) ℝ :=
  (-(1 / h)) • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.diffBidiagMatrix m)

theorem vkDyPlusMatrix_def (m : ℕ) (h : ℝ) :
    vkDyPlusMatrix m h =
      (-(1 / h)) • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.diffBidiagMatrix m) := rfl

/-- Matrix `D_{y-} = -D_{y+}ᵀ : Matrix (Fin m × Fin (m + 1)) (Fin m × Fin m) ℝ` mapping `m × m`
interior grid values to `m × (m + 1)` backward y-differences under zero boundary conditions. -/
@[expose, nolint defsWithUnderscore]
noncomputable def vkDyMinusMatrix (m : ℕ) (h : ℝ) :
    Matrix (Fin m × Fin (m + 1)) (Fin m × Fin m) ℝ :=
  (1 / h) • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (Matrix.diffBidiagMatrix m)ᵀ)

theorem vkDyMinusMatrix_def (m : ℕ) (h : ℝ) :
    vkDyMinusMatrix m h =
      (1 / h) • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (Matrix.diffBidiagMatrix m)ᵀ) := rfl

/-- Skew-transpose identity `D_{x-} = -D_{x+}ᵀ` (Section 4.3.1, line 707). -/
theorem vkDxMinusMatrix_eq_neg_transpose (m : ℕ) (h : ℝ) :
    vkDxMinusMatrix m h = -(vkDxPlusMatrix m h)ᵀ := by
  rw [vkDxMinusMatrix_def, vkDxPlusMatrix_def, Matrix.transpose_smul, Matrix.transpose_kronecker,
    Matrix.transpose_one, neg_smul, neg_neg]

/-- Skew-transpose identity `D_{y-} = -D_{y+}ᵀ` (Section 4.3.1, line 707). -/
theorem vkDyMinusMatrix_eq_neg_transpose (m : ℕ) (h : ℝ) :
    vkDyMinusMatrix m h = -(vkDyPlusMatrix m h)ᵀ := by
  rw [vkDyMinusMatrix_def, vkDyPlusMatrix_def, Matrix.transpose_smul, Matrix.transpose_kronecker,
    Matrix.transpose_one, neg_smul, neg_neg]

/-- Five-point 2D Dirichlet Laplacian matrix `D_Δ = -(L_{m,h} ⊕_K L_{m,h})` on `Fin m × Fin m`
(eq. (69) and Section 4.3.1, line 707; negative definite for `h ≠ 0` since it approximates `Δ`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def vkLaplacianMatrix (m : ℕ) (h : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  -Matrix.kroneckerSum (Matrix.dirichletLaplacian1D m h) (Matrix.dirichletLaplacian1D m h)

theorem vkLaplacianMatrix_def (m : ℕ) (h : ℝ) :
    vkLaplacianMatrix m h =
      -Matrix.kroneckerSum (Matrix.dirichletLaplacian1D m h)
        (Matrix.dirichletLaplacian1D m h) := rfl

/-- Factorization `D_Δ = D_{x+} D_{x-} + D_{y+} D_{y-}` of `vkLaplacianMatrix` (eq. (69)). -/
theorem vkLaplacianMatrix_eq_dx_add_dy (m : ℕ) (h : ℝ) :
    vkLaplacianMatrix m h =
      vkDxPlusMatrix m h * vkDxMinusMatrix m h + vkDyPlusMatrix m h * vkDyMinusMatrix m h := by
  rw [vkLaplacianMatrix_def, Matrix.kroneckerSum_def, vkDxPlusMatrix_def, vkDxMinusMatrix_def,
    vkDyPlusMatrix_def, vkDyMinusMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.diffBidiagMatrix_mul_transpose, one_mul,
    Matrix.dirichletLaplacian1D_def, Matrix.smul_kronecker, Matrix.kronecker_smul, neg_add]
  have hscalar : (-(1 / h)) * (1 / h) = -(1 / h ^ 2) := by ring
  rw [hscalar, neg_smul, neg_smul]

/-- Centered 2D biharmonic matrix `D_{ΔΔ} = D_Δ * D_Δ` on `Fin m × Fin m` (eq. (69)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def vkBiharmonicMatrix (m : ℕ) (h : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  vkLaplacianMatrix m h * vkLaplacianMatrix m h

theorem vkBiharmonicMatrix_def (m : ℕ) (h : ℝ) :
    vkBiharmonicMatrix m h = vkLaplacianMatrix m h * vkLaplacianMatrix m h := rfl

/-- `D_{ΔΔ}` equals `(L_{m,h} ⊕_K L_{m,h})²`. -/
theorem vkBiharmonicMatrix_eq_kroneckerSum_sq (m : ℕ) (h : ℝ) :
    vkBiharmonicMatrix m h =
      Matrix.kroneckerSum (Matrix.dirichletLaplacian1D m h)
          (Matrix.dirichletLaplacian1D m h) *
        Matrix.kroneckerSum (Matrix.dirichletLaplacian1D m h)
          (Matrix.dirichletLaplacian1D m h) := by
  rw [vkBiharmonicMatrix_def, vkLaplacianMatrix_def, neg_mul_neg]

/-- Symmetry of `-D_Δ = L_{m,h} ⊕_K L_{m,h}`. -/
theorem isSymm_neg_vkLaplacianMatrix (m : ℕ) (h : ℝ) :
    (-vkLaplacianMatrix m h).IsSymm := by
  rw [vkLaplacianMatrix_def, neg_neg]
  exact (Matrix.isSymm_dirichletLaplacian1D m h).kroneckerSum
    (Matrix.isSymm_dirichletLaplacian1D m h)

/-- Symmetry of `vkLaplacianMatrix m h`. -/
theorem isSymm_vkLaplacianMatrix (m : ℕ) (h : ℝ) :
    (vkLaplacianMatrix m h).IsSymm := by
  rw [vkLaplacianMatrix_def]
  exact ((Matrix.isSymm_dirichletLaplacian1D m h).kroneckerSum
    (Matrix.isSymm_dirichletLaplacian1D m h)).neg

/-- Symmetry of `vkBiharmonicMatrix m h`. -/
theorem isSymm_vkBiharmonicMatrix (m : ℕ) (h : ℝ) :
    (vkBiharmonicMatrix m h).IsSymm := by
  rw [Matrix.IsSymm, vkBiharmonicMatrix_def, Matrix.transpose_mul,
    (isSymm_vkLaplacianMatrix m h).eq]

private lemma dotProduct_kronecker_one_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m × Fin m → ℝ) :
    dotProduct u ((A ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ u) =
      ∑ j : Fin m, dotProduct (fun i ↦ u (i, j)) (A *ᵥ fun i ↦ u (i, j)) := by
  let P := Matrix.kroneckerComm ℝ (Fin m) (Fin m)
  have hswap : A ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) =
      P * ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ A) * P := by
    simpa [P] using (Matrix.kroneckerComm_mul_kronecker_mul
      (1 : Matrix (Fin m) (Fin m) ℝ) A).symm
  have hP_symm : Pᵀ = P := Matrix.transpose_kroneckerComm
  calc dotProduct u ((A ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ u)
      = dotProduct u ((P * (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ A) * P)) *ᵥ u) := by
          rw [hswap, Matrix.mul_assoc]
    _ = dotProduct (u ᵥ* P) ((((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ A) * P) *ᵥ u) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    _ = dotProduct (P *ᵥ u) (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ A) *ᵥ (P *ᵥ u)) := by
          rw [← Matrix.mulVec_transpose, hP_symm, ← Matrix.mulVec_mulVec]
    _ = ∑ j : Fin m, dotProduct (fun i ↦ (P *ᵥ u) (j, i))
          (A *ᵥ fun i ↦ (P *ᵥ u) (j, i)) := by
          simpa using Matrix.star_dotProduct_one_kronecker_mulVec A (P *ᵥ u)
    _ = ∑ j : Fin m, dotProduct (fun i ↦ u (i, j)) (A *ᵥ fun i ↦ u (i, j)) := by
          simp [P, Matrix.mulVec_kroneckerComm]

/-- Explicit 2D quadratic form of `-D_Δ` as row-wise plus column-wise 1D Dirichlet Laplacian
energies. -/
theorem dotProduct_neg_vkLaplacianMatrix_mulVec (m : ℕ) (h : ℝ) (u : Fin m × Fin m → ℝ) :
    dotProduct u ((-vkLaplacianMatrix m h) *ᵥ u) =
      (∑ j : Fin m,
        dotProduct (fun i ↦ u (i, j)) (Matrix.dirichletLaplacian1D m h *ᵥ fun i ↦ u (i, j))) +
      (∑ i : Fin m,
        dotProduct (fun j ↦ u (i, j)) (Matrix.dirichletLaplacian1D m h *ᵥ fun j ↦ u (i, j))) := by
  rw [vkLaplacianMatrix_def, neg_neg, Matrix.kroneckerSum_def, Matrix.add_mulVec, dotProduct_add,
    dotProduct_kronecker_one_mulVec]
  congr 1
  simpa using Matrix.star_dotProduct_one_kronecker_mulVec (Matrix.dirichletLaplacian1D m h) u

/-- Positive semidefiniteness of `-D_Δ` for all `m : ℕ` and `h : ℝ`. -/
theorem posSemidef_neg_vkLaplacianMatrix (m : ℕ) (h : ℝ) :
    (-vkLaplacianMatrix m h).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_neg_vkLaplacianMatrix m h)) fun u ↦ ?_
  rw [star_trivial, dotProduct_neg_vkLaplacianMatrix_mulVec]
  have h1d : ∀ v : Fin m → ℝ, 0 ≤ dotProduct v (Matrix.dirichletLaplacian1D m h *ᵥ v) := fun v ↦ by
    rw [Matrix.dirichletLaplacian1D_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hp := (Matrix.posDef_poissonTridiag m).posSemidef.dotProduct_mulVec_nonneg v
    rw [star_trivial] at hp
    exact mul_nonneg (by positivity) hp
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ h1d _) (Finset.sum_nonneg fun i _ ↦ h1d _)

/-- Positive definiteness of `-D_Δ = L_{m,h} ⊕_K L_{m,h}` whenever `h ≠ 0`. -/
theorem posDef_neg_vkLaplacianMatrix (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (-vkLaplacianMatrix m h).PosDef := by
  rw [vkLaplacianMatrix_def, neg_neg, Matrix.kroneckerSum_def]
  have hL := Matrix.posDef_dirichletLaplacian1D m hh
  have h2 : ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.dirichletLaplacian1D m h).PosDef :=
    hL.one_kronecker
  have h1 : (Matrix.dirichletLaplacian1D m h ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr
        ((Matrix.isSymm_dirichletLaplacian1D m h).kronecker Matrix.isSymm_one)) fun u ↦ ?_
    rw [star_trivial, dotProduct_kronecker_one_mulVec]
    exact Finset.sum_nonneg fun j _ ↦ by
      simpa only [star_trivial] using hL.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ u (i, j))
  rw [add_comm]
  exact h2.add_posSemidef h1

/-- Quadratic form identity `u ⬝ᵥ (D_{ΔΔ} *ᵥ v) = (D_Δ *ᵥ u) ⬝ᵥ (D_Δ *ᵥ v)`. -/
theorem dotProduct_vkBiharmonicMatrix_mulVec (m : ℕ) (h : ℝ) (u v : Fin m × Fin m → ℝ) :
    dotProduct u (vkBiharmonicMatrix m h *ᵥ v) =
      dotProduct (vkLaplacianMatrix m h *ᵥ u) (vkLaplacianMatrix m h *ᵥ v) := by
  rw [vkBiharmonicMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, (isSymm_vkLaplacianMatrix m h).eq]

/-- Positive semidefiniteness of `vkBiharmonicMatrix m h` for all `m : ℕ` and `h : ℝ`. -/
theorem posSemidef_vkBiharmonicMatrix (m : ℕ) (h : ℝ) :
    (vkBiharmonicMatrix m h).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_vkBiharmonicMatrix m h)) fun u ↦ ?_
  rw [star_trivial, dotProduct_vkBiharmonicMatrix_mulVec]
  exact dotProduct_self_star_nonneg (vkLaplacianMatrix m h *ᵥ u)

/-- Positive definiteness of `D_{ΔΔ} = D_Δ²` whenever `h ≠ 0`. -/
theorem posDef_vkBiharmonicMatrix (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (vkBiharmonicMatrix m h).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_vkBiharmonicMatrix m h)) fun u hu ↦ ?_
  rw [star_trivial, dotProduct_vkBiharmonicMatrix_mulVec]
  have hneg_pd := posDef_neg_vkLaplacianMatrix m hh
  have hDu_ne : vkLaplacianMatrix m h *ᵥ u ≠ 0 := by
    intro hzero
    have hneg_zero : (-vkLaplacianMatrix m h) *ᵥ u = 0 := by
      rw [Matrix.neg_mulVec, hzero, neg_zero]
    have hpos := hneg_pd.dotProduct_mulVec_pos hu
    rw [star_trivial, hneg_zero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hDu_ne
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg ((vkLaplacianMatrix m h *ᵥ u) i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

/-- `D_{ΔΔ}` is invertible (`IsUnit`) whenever `h ≠ 0`. -/
theorem isUnit_vkBiharmonicMatrix (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    IsUnit (vkBiharmonicMatrix m h) :=
  (posDef_vkBiharmonicMatrix m hh).isUnit

private lemma dirichletLaplacian1D_mulVec_eq_stencil (m : ℕ) (h : ℝ) (v : Fin m → ℝ) (i : Fin m) :
    -(Matrix.dirichletLaplacian1D m h *ᵥ v) i =
      ((if hup : i.1 + 1 < m then v ⟨i.1 + 1, hup⟩ else 0) - 2 * v i +
        (if hdn : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0)) / h ^ 2 := by
  rw [Matrix.dirichletLaplacian1D_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  have hsum :
      (∑ j : Fin m, Matrix.poissonTridiag m i j * v j) =
        2 * v i - (if hup : i.1 + 1 < m then v ⟨i.1 + 1, hup⟩ else 0) -
          (if hdn : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0) := by
    have hsplit : ∀ j : Fin m,
        Matrix.poissonTridiag m i j * v j =
          (if j = i then 2 * v i else 0) +
          (if i.1 + 1 = j.1 then -v j else 0) +
          (if j.1 + 1 = i.1 then -v j else 0) := fun j ↦ by
      rw [Matrix.poissonTridiag_apply]
      by_cases hij : i.1 = j.1
      · have hji : j = i := Fin.ext hij.symm
        subst hji
        have h1 : ¬(j.1 + 1 = j.1) := by omega
        simp
      · have hji : j ≠ i := fun h' ↦ hij (congrArg Fin.val h').symm
        by_cases h1 : i.1 + 1 = j.1
        · have h2 : ¬(j.1 + 1 = i.1) := by omega
          simp [hij, hji, h1, h2]
        · by_cases h2 : j.1 + 1 = i.1
          · simp [hij, hji, h1, h2]
          · simp [hij, hji, h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs0 : (∑ j : Fin m, if j = i then 2 * v i else 0) = 2 * v i := by simp
    have hs1 :
        (∑ j : Fin m, if i.1 + 1 = j.1 then -v j else 0) =
          -(if hup : i.1 + 1 < m then v ⟨i.1 + 1, hup⟩ else 0) := by
      split_ifs with hup
      · have hrew : ∀ j : Fin m,
            (if i.1 + 1 = j.1 then -v j else 0) =
              if j = ⟨i.1 + 1, hup⟩ then -v ⟨i.1 + 1, hup⟩ else 0 := fun j ↦ by
          by_cases hj : j = ⟨i.1 + 1, hup⟩
          · subst hj; simp
          · have hjv : i.1 + 1 ≠ j.1 := fun heq ↦ hj (Fin.ext heq.symm)
            simp [hj, hjv]
        simp_rw [hrew]; simp
      · rw [neg_zero, Finset.sum_eq_zero]
        intro j _
        have hjv : i.1 + 1 ≠ j.1 := by omega
        simp [hjv]
    have hs2 :
        (∑ j : Fin m, if j.1 + 1 = i.1 then -v j else 0) =
          -(if hdn : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0) := by
      split_ifs with hdn
      · have hrew : ∀ j : Fin m,
            (if j.1 + 1 = i.1 then -v j else 0) =
              if j = ⟨i.1 - 1, by omega⟩ then -v ⟨i.1 - 1, by omega⟩ else 0 := fun j ↦ by
          by_cases hj : j = ⟨i.1 - 1, by omega⟩
          · subst hj; dsimp; simp [Nat.sub_add_cancel hdn]
          · have hjv : j.1 + 1 ≠ i.1 := fun heq ↦ hj (Fin.ext (by dsimp; omega))
            simp [hj, hjv]
        simp_rw [hrew]; simp
      · rw [neg_zero, Finset.sum_eq_zero]
        intro j _
        have hjv : j.1 + 1 ≠ i.1 := by omega
        simp [hjv]
    rw [hs0, hs1, hs2]; ring
  rw [hsum]; ring

/-- **Exact interior stencil agreement for `vkLaplacianMatrix`**: for every interior grid function
`u : Fin m × Fin m → ℝ` and interior node `p : Fin m × Fin m`, `(D_Δ *ᵥ u) p` coincides with the
5-point stencil `vkDiscreteLaplacian h (vkExtGrid m u) (p.1, p.2)` under zero boundary extension. -/
theorem vkLaplacianMatrix_mulVec_eq_vkDiscreteLaplacian (m : ℕ) (h : ℝ)
    (u : Fin m × Fin m → ℝ) (p : Fin m × Fin m) :
    (vkLaplacianMatrix m h *ᵥ u) p = vkDiscreteLaplacian h (vkExtGrid m u) (p.1, p.2) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [vkLaplacianMatrix_def, Matrix.dirichletLaplacian1D_def,
      vkDxPlus_def, vkDxMinus_def, vkDyPlus_def, vkDyMinus_def]
  have hmat :
      (vkLaplacianMatrix m h *ᵥ u) p =
        -(Matrix.dirichletLaplacian1D m h *ᵥ fun i ↦ u (i, p.2)) p.1 -
          (Matrix.dirichletLaplacian1D m h *ᵥ fun j ↦ u (p.1, j)) p.2 := by
    rw [vkLaplacianMatrix_def, Matrix.neg_mulVec, Pi.neg_apply, Matrix.kroneckerSum_def,
      Matrix.add_mulVec, Pi.add_apply, neg_add_rev]
    have hx :
        ((Matrix.dirichletLaplacian1D m h ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ u) p =
          (Matrix.dirichletLaplacian1D m h *ᵥ fun i ↦ u (i, p.2)) p.1 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : ∀ j : Fin m,
          Matrix.dirichletLaplacian1D m h p.1 i * (if p.2 = j then (1 : ℝ) else 0) * u (i, j) =
            if j = p.2 then Matrix.dirichletLaplacian1D m h p.1 i * u (i, p.2) else 0 :=
        fun j ↦ by by_cases hj : j = p.2 <;> simp [hj, eq_comm]
      simp_rw [hterm]; simp
    have hy :
        (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.dirichletLaplacian1D m h) *ᵥ u) p =
          (Matrix.dirichletLaplacian1D m h *ᵥ fun j ↦ u (p.1, j)) p.2 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm : ∀ i : Fin m,
          (if p.1 = i then (1 : ℝ) else 0) * Matrix.dirichletLaplacian1D m h p.2 j * u (i, j) =
            if i = p.1 then Matrix.dirichletLaplacian1D m h p.2 j * u (p.1, j) else 0 :=
        fun i ↦ by by_cases hi : i = p.1 <;> simp [hi, eq_comm]
      simp_rw [hterm]; simp
    rw [hx, hy]; ring
  rw [hmat]
  have h1 := dirichletLaplacian1D_mulVec_eq_stencil m h (fun i ↦ u (i, p.2)) p.1
  have h2 := dirichletLaplacian1D_mulVec_eq_stencil m h (fun j ↦ u (p.1, j)) p.2
  have hneg2 :
      -(Matrix.dirichletLaplacian1D m h *ᵥ fun i ↦ u (i, p.2)) p.1 -
        (Matrix.dirichletLaplacian1D m h *ᵥ fun j ↦ u (p.1, j)) p.2 =
      (-(Matrix.dirichletLaplacian1D m h *ᵥ fun i ↦ u (i, p.2)) p.1) +
        (-(Matrix.dirichletLaplacian1D m h *ᵥ fun j ↦ u (p.1, j)) p.2) := by ring
  rw [hneg2, h1, h2, vkDiscreteLaplacian_apply]
  have hdx : vkDxPlus h (vkDxMinus h (vkExtGrid m u)) (p.1, p.2) =
      ((if hup : p.1.1 + 1 < m then u (⟨p.1.1 + 1, hup⟩, p.2) else 0) - 2 * u p +
        (if hdn : 0 < p.1.1 then u (⟨p.1.1 - 1, by omega⟩, p.2) else 0)) / h ^ 2 := by
    simp only [vkDxPlus_def, vkDxMinus_def]
    have hc : vkExtGrid m u (p.1, p.2) = u p := vkExtGrid_coe m u p
    have ha : ((p.1 : ℤ) + 1 - 1, (p.2 : ℤ)) = ((p.1 : ℤ), (p.2 : ℤ)) := by ext <;> omega
    have hup_val : vkExtGrid m u ((p.1 : ℤ) + 1, (p.2 : ℤ)) =
        if hup : p.1.1 + 1 < m then u (⟨p.1.1 + 1, hup⟩, p.2) else 0 := by
      split_ifs with hup
      · have heq : ((p.1 : ℤ) + 1, (p.2 : ℤ)) =
            ((↑(⟨p.1.1 + 1, hup⟩ : Fin m) : ℤ), (p.2 : ℤ)) := by ext <;> simp
        exact heq ▸ vkExtGrid_coe m u (⟨p.1.1 + 1, hup⟩, p.2)
      · exact vkExtGrid_eq_zero_of_not_mem m u (by dsimp; omega)
    have hdn_val : vkExtGrid m u ((p.1 : ℤ) - 1, (p.2 : ℤ)) =
        if hdn : 0 < p.1.1 then u (⟨p.1.1 - 1, by omega⟩, p.2) else 0 := by
      split_ifs with hdn
      · have heq : ((p.1 : ℤ) - 1, (p.2 : ℤ)) =
            ((↑(⟨p.1.1 - 1, by omega⟩ : Fin m) : ℤ), (p.2 : ℤ)) := by
          ext
          · dsimp; omega
          · rfl
        exact heq ▸ vkExtGrid_coe m u (⟨p.1.1 - 1, by omega⟩, p.2)
      · exact vkExtGrid_eq_zero_of_not_mem m u (by dsimp; omega)
    rw [ha, hc, hup_val, hdn_val]
    field_simp [hh]; ring
  have hdy : vkDyPlus h (vkDyMinus h (vkExtGrid m u)) (p.1, p.2) =
      ((if hup : p.2.1 + 1 < m then u (p.1, ⟨p.2.1 + 1, hup⟩) else 0) - 2 * u p +
        (if hdn : 0 < p.2.1 then u (p.1, ⟨p.2.1 - 1, by omega⟩) else 0)) / h ^ 2 := by
    simp only [vkDyPlus_def, vkDyMinus_def]
    have hc : vkExtGrid m u (p.1, p.2) = u p := vkExtGrid_coe m u p
    have ha : ((p.1 : ℤ), (p.2 : ℤ) + 1 - 1) = ((p.1 : ℤ), (p.2 : ℤ)) := by ext <;> omega
    have hup_val : vkExtGrid m u ((p.1 : ℤ), (p.2 : ℤ) + 1) =
        if hup : p.2.1 + 1 < m then u (p.1, ⟨p.2.1 + 1, hup⟩) else 0 := by
      split_ifs with hup
      · have heq : ((p.1 : ℤ), (p.2 : ℤ) + 1) =
            ((p.1 : ℤ), (↑(⟨p.2.1 + 1, hup⟩ : Fin m) : ℤ)) := by ext <;> simp
        exact heq ▸ vkExtGrid_coe m u (p.1, ⟨p.2.1 + 1, hup⟩)
      · exact vkExtGrid_eq_zero_of_not_mem m u (by dsimp; omega)
    have hdn_val : vkExtGrid m u ((p.1 : ℤ), (p.2 : ℤ) - 1) =
        if hdn : 0 < p.2.1 then u (p.1, ⟨p.2.1 - 1, by omega⟩) else 0 := by
      split_ifs with hdn
      · have heq : ((p.1 : ℤ), (p.2 : ℤ) - 1) =
            ((p.1 : ℤ), (↑(⟨p.2.1 - 1, by omega⟩ : Fin m) : ℤ)) := by
          ext
          · rfl
          · dsimp; omega
        exact heq ▸ vkExtGrid_coe m u (p.1, ⟨p.2.1 - 1, by omega⟩)
      · exact vkExtGrid_eq_zero_of_not_mem m u (by dsimp; omega)
    rw [ha, hc, hup_val, hdn_val]
    field_simp [hh]; ring
  rw [hdx, hdy]

/-- Simply-supported discrete biharmonic agreement: `(D_{ΔΔ} *ᵥ u) p` applies `vkDiscreteLaplacian`
twice with zero boundary extension between the two Laplacian passes (`q = Δ q = 0` on `∂𝒟`,
Section 4.3.1, lines 691–694). -/
theorem vkBiharmonicMatrix_mulVec_eq_iterated_vkDiscreteLaplacian (m : ℕ) (h : ℝ)
    (u : Fin m × Fin m → ℝ) (p : Fin m × Fin m) :
    (vkBiharmonicMatrix m h *ᵥ u) p =
      vkDiscreteLaplacian h
        (vkExtGrid m (fun r ↦ vkDiscreteLaplacian h (vkExtGrid m u) (r.1, r.2))) (p.1, p.2) := by
  rw [vkBiharmonicMatrix_def, ← Matrix.mulVec_mulVec,
    vkLaplacianMatrix_mulVec_eq_vkDiscreteLaplacian]
  congr 2
  funext r
  exact vkLaplacianMatrix_mulVec_eq_vkDiscreteLaplacian m h u r

end PlateMatrices

/-! ### 2. Semi-Discrete Hamiltonian, Splitting, and Conservation
(eqs. (72)–(73)) -/

section SemiDiscreteHamiltonian

/-- Semi-discrete plate mass matrix `M = (ρ ξ h²) I_{(M - 1)²}` (eq. (72)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def vkMassMatrix (ρ ξ : ℝ) (m : ℕ) (h : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  (ρ * ξ * h ^ 2) • 1

theorem vkMassMatrix_def (ρ ξ : ℝ) (m : ℕ) (h : ℝ) :
    vkMassMatrix ρ ξ m h = (ρ * ξ * h ^ 2) • 1 := rfl

theorem posDef_vkMassMatrix {ρ ξ h : ℝ} (m : ℕ) (hρ : 0 < ρ) (hξ : 0 < ξ) (hh : h ≠ 0) :
    (vkMassMatrix ρ ξ m h).PosDef := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  exact Matrix.PosDef.one.smul (by positivity)

/-- Discrete Airy stress solution `F(q) = -(E ξ / 2) D_{ΔΔ}⁻¹ ℓ(q, q)` solving the algebraic
constraint `(2 / (E ξ)) D_{ΔΔ} F = -ℓ(q, q)` in eq. (71). -/
@[expose, nolint defsWithUnderscore]
noncomputable def vkAirySolve (E ξ : ℝ) (m : ℕ) (h : ℝ) (q : Fin m × Fin m → ℝ) :
    Fin m × Fin m → ℝ :=
  (-(E * ξ / 2)) • ((vkBiharmonicMatrix m h)⁻¹ *ᵥ vkBracketVec m h q q)

theorem vkAirySolve_def (E ξ : ℝ) (m : ℕ) (h : ℝ) (q : Fin m × Fin m → ℝ) :
    vkAirySolve E ξ m h q =
      (-(E * ξ / 2)) • ((vkBiharmonicMatrix m h)⁻¹ *ᵥ vkBracketVec m h q q) := rfl

/-- When `E ≠ 0`, `ξ ≠ 0`, and `h ≠ 0`, `F = vkAirySolve E ξ m h q` satisfies the discrete Airy
compatibility equation `(2 / (E ξ)) • (D_{ΔΔ} *ᵥ F) = -ℓ(q, q)` (eq. (71)). -/
theorem vkBiharmonicMatrix_mulVec_vkAirySolve {E ξ h : ℝ} (m : ℕ)
    (hE : E ≠ 0) (hξ : ξ ≠ 0) (hh : h ≠ 0) (q : Fin m × Fin m → ℝ) :
    (2 / (E * ξ)) • (vkBiharmonicMatrix m h *ᵥ vkAirySolve E ξ m h q) =
      -vkBracketVec m h q q := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_vkBiharmonicMatrix m hh)
  rw [vkAirySolve_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, smul_smul]
  have hsc : (2 / (E * ξ)) * (-(E * ξ / 2)) = -1 := by field_simp [hE, hξ]
  rw [hsc, neg_one_smul]

/-- Split linear plate stiffness matrix `K = (Q h²) D_{ΔΔ}` (eq. (73)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def vkSplitStiffnessMatrix (Q : ℝ) (m : ℕ) (h : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  (Q * h ^ 2) • vkBiharmonicMatrix m h

theorem vkSplitStiffnessMatrix_def (Q : ℝ) (m : ℕ) (h : ℝ) :
    vkSplitStiffnessMatrix Q m h = (Q * h ^ 2) • vkBiharmonicMatrix m h := rfl

theorem isSymm_vkSplitStiffnessMatrix (Q : ℝ) (m : ℕ) (h : ℝ) :
    (vkSplitStiffnessMatrix Q m h).IsSymm :=
  (isSymm_vkBiharmonicMatrix m h).smul (Q * h ^ 2)

theorem posSemidef_vkSplitStiffnessMatrix {Q : ℝ} (hQ : 0 ≤ Q) (m : ℕ) (h : ℝ) :
    (vkSplitStiffnessMatrix Q m h).PosSemidef :=
  (posSemidef_vkBiharmonicMatrix m h).smul (by positivity)

/-- Nonlinear Airy stress potential `V'(q) = (h² / (2 E ξ)) ‖D_Δ F(q)‖²` (eq. (73)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def vkSplitNonlinearPotential (E ξ : ℝ) (m : ℕ) (h : ℝ)
    (q : EuclideanSpace ℝ (Fin m × Fin m)) : ℝ :=
  let F := vkAirySolve E ξ m h q.ofLp
  (h ^ 2 / (2 * E * ξ)) * dotProduct (vkLaplacianMatrix m h *ᵥ F) (vkLaplacianMatrix m h *ᵥ F)

theorem vkSplitNonlinearPotential_def (E ξ : ℝ) (m : ℕ) (h : ℝ)
    (q : EuclideanSpace ℝ (Fin m × Fin m)) :
    vkSplitNonlinearPotential E ξ m h q =
      (h ^ 2 / (2 * E * ξ)) *
        dotProduct (vkLaplacianMatrix m h *ᵥ vkAirySolve E ξ m h q.ofLp)
          (vkLaplacianMatrix m h *ᵥ vkAirySolve E ξ m h q.ofLp) := rfl

theorem vkSplitNonlinearPotential_nonneg {E ξ : ℝ} (hE : 0 ≤ E) (hξ : 0 ≤ ξ) (m : ℕ) (h : ℝ)
    (q : EuclideanSpace ℝ (Fin m × Fin m)) :
    0 ≤ vkSplitNonlinearPotential E ξ m h q := by
  rw [vkSplitNonlinearPotential_def]
  exact mul_nonneg (by positivity)
    (dotProduct_self_star_nonneg (vkLaplacianMatrix m h *ᵥ vkAirySolve E ξ m h q.ofLp))

/-- Full semi-discrete plate potential
`V(q) = (Q h² / 2) ‖D_Δ q‖² + (h² / (2 E ξ)) ‖D_Δ F(q)‖²` (eq. (72)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def vkSemiDiscretePotential (Q E ξ : ℝ) (m : ℕ) (h : ℝ)
    (q : EuclideanSpace ℝ (Fin m × Fin m)) : ℝ :=
  (Q * h ^ 2 / 2) * dotProduct (vkLaplacianMatrix m h *ᵥ q.ofLp) (vkLaplacianMatrix m h *ᵥ q.ofLp) +
    vkSplitNonlinearPotential E ξ m h q

theorem vkSemiDiscretePotential_def (Q E ξ : ℝ) (m : ℕ) (h : ℝ)
    (q : EuclideanSpace ℝ (Fin m × Fin m)) :
    vkSemiDiscretePotential Q E ξ m h q =
      (Q * h ^ 2 / 2) *
        dotProduct (vkLaplacianMatrix m h *ᵥ q.ofLp) (vkLaplacianMatrix m h *ᵥ q.ofLp) +
        vkSplitNonlinearPotential E ξ m h q := rfl

theorem vkSemiDiscretePotential_nonneg {Q E ξ : ℝ} (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hξ : 0 ≤ ξ)
    (m : ℕ) (h : ℝ) (q : EuclideanSpace ℝ (Fin m × Fin m)) :
    0 ≤ vkSemiDiscretePotential Q E ξ m h q := by
  rw [vkSemiDiscretePotential_def]
  exact add_nonneg
    (mul_nonneg (by positivity) (dotProduct_self_star_nonneg (vkLaplacianMatrix m h *ᵥ q.ofLp)))
    (vkSplitNonlinearPotential_nonneg hE hξ m h q)

/-- Exact potential splitting `V = splitPotential K V'` (eq. (72) = eq. (73)). -/
theorem vkSemiDiscretePotential_eq_splitPotential (Q E ξ : ℝ) (m : ℕ) (h : ℝ) :
    vkSemiDiscretePotential Q E ξ m h =
      splitPotential (vkSplitStiffnessMatrix Q m h) (vkSplitNonlinearPotential E ξ m h) := by
  funext q
  rw [vkSemiDiscretePotential_def, splitPotential_def, stiffnessEnergy_eq_dotProduct,
    vkSplitStiffnessMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_vkBiharmonicMatrix_mulVec]
  ring

/-- Quartic inner-product identity `V'(q) = (E ξ h² / 8) ℓ(q, q)ᵀ D_{ΔΔ}⁻¹ ℓ(q, q)` when `E ≠ 0`,
`ξ ≠ 0`, and `h ≠ 0`. -/
theorem vkSplitNonlinearPotential_eq_quartic {E ξ h : ℝ} (m : ℕ)
    (hE : E ≠ 0) (hξ : ξ ≠ 0) (hh : h ≠ 0) (q : EuclideanSpace ℝ (Fin m × Fin m)) :
    vkSplitNonlinearPotential E ξ m h q =
      (E * ξ * h ^ 2 / 8) *
        dotProduct (vkBracketVec m h q.ofLp q.ofLp)
          ((vkBiharmonicMatrix m h)⁻¹ *ᵥ vkBracketVec m h q.ofLp q.ofLp) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_vkBiharmonicMatrix m hh)
  rw [vkSplitNonlinearPotential_def, ← dotProduct_vkBiharmonicMatrix_mulVec, vkAirySolve_def,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm]
  field_simp [hE, hξ]; ring

/-- Directional time derivative of `V'(q(t))` along a differentiable trajectory `q : ℝ → ...`,
proving `(d/dt) V'(q(t)) = -h² (q'(t) ⬝ᵥ ℓ(q(t), F(q(t))))` via the symmetry of `D_{ΔΔ}⁻¹` and
trilinear summation-by-parts symmetry `dotProduct_vkBracketVec_symm`. -/
theorem hasDerivAt_vkSplitNonlinearPotential_comp {E ξ h : ℝ} (m : ℕ)
    (hE : E ≠ 0) (hξ : ξ ≠ 0) (hh : h ≠ 0)
    {q dq : ℝ → EuclideanSpace ℝ (Fin m × Fin m)} {t : ℝ} (hq : HasDerivAt q (dq t) t) :
    HasDerivAt (fun τ ↦ vkSplitNonlinearPotential E ξ m h (q τ))
      (-h ^ 2 * dotProduct (dq t).ofLp
        (vkBracketVec m h (q t).ofLp (vkAirySolve E ξ m h (q t).ofLp))) t := by
  have hcoord : ∀ p : Fin m × Fin m, HasDerivAt (fun τ ↦ (q τ).ofLp p) ((dq t).ofLp p) t :=
    fun p ↦ HasFDerivAt.comp_hasDerivAt t (EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt hq
  have hext : ∀ r : ℤ × ℤ,
      HasDerivAt (fun τ ↦ vkExtGrid m (q τ).ofLp r) (vkExtGrid m (dq t).ofLp r) t := fun r ↦ by
    by_cases hr : 0 ≤ r.1 ∧ r.1 < m ∧ 0 ≤ r.2 ∧ r.2 < m
    · simp only [vkExtGrid_def, hr, and_self, ↓reduceDIte]
      exact hcoord _
    · simp only [vkExtGrid_def, hr, ↓reduceDIte]
      exact hasDerivAt_const t 0
  have hdxp : ∀ (U : ℝ → ℤ × ℤ → ℝ) (U' : ℤ × ℤ → ℝ),
      (∀ r, HasDerivAt (fun τ ↦ U τ r) (U' r) t) →
      ∀ r, HasDerivAt (fun τ ↦ vkDxPlus h (U τ) r) (vkDxPlus h U' r) t := fun U U' hU r ↦ by
    simp only [vkDxPlus_def]
    exact ((hU (r.1 + 1, r.2)).sub (hU r)).div_const h
  have hdxm : ∀ (U : ℝ → ℤ × ℤ → ℝ) (U' : ℤ × ℤ → ℝ),
      (∀ r, HasDerivAt (fun τ ↦ U τ r) (U' r) t) →
      ∀ r, HasDerivAt (fun τ ↦ vkDxMinus h (U τ) r) (vkDxMinus h U' r) t := fun U U' hU r ↦ by
    simp only [vkDxMinus_def]
    exact ((hU r).sub (hU (r.1 - 1, r.2))).div_const h
  have hdyp : ∀ (U : ℝ → ℤ × ℤ → ℝ) (U' : ℤ × ℤ → ℝ),
      (∀ r, HasDerivAt (fun τ ↦ U τ r) (U' r) t) →
      ∀ r, HasDerivAt (fun τ ↦ vkDyPlus h (U τ) r) (vkDyPlus h U' r) t := fun U U' hU r ↦ by
    simp only [vkDyPlus_def]
    exact ((hU (r.1, r.2 + 1)).sub (hU r)).div_const h
  have hdym : ∀ (U : ℝ → ℤ × ℤ → ℝ) (U' : ℤ × ℤ → ℝ),
      (∀ r, HasDerivAt (fun τ ↦ U τ r) (U' r) t) →
      ∀ r, HasDerivAt (fun τ ↦ vkDyMinus h (U τ) r) (vkDyMinus h U' r) t := fun U U' hU r ↦ by
    simp only [vkDyMinus_def]
    exact ((hU r).sub (hU (r.1, r.2 - 1))).div_const h
  have hbr : ∀ p : Fin m × Fin m,
      HasDerivAt (fun τ ↦ vkBracketVec m h (q τ).ofLp (q τ).ofLp p)
        (2 * vkBracketVec m h (dq t).ofLp (q t).ofLp p) t := fun p ↦ by
    have hd_xx := hdxp _ _ (hdxm _ _ hext) (p.1, p.2)
    have hd_yy := hdyp _ _ (hdym _ _ hext) (p.1, p.2)
    have hd_xp_yp := hdxp _ _ (hdyp _ _ hext) (p.1, p.2)
    have hd_xp_ym := hdxp _ _ (hdym _ _ hext) (p.1, p.2)
    have hd_xm_yp := hdxm _ _ (hdyp _ _ hext) (p.1, p.2)
    have hd_xm_ym := hdxm _ _ (hdym _ _ hext) (p.1, p.2)
    have hraw := (((((hd_xx.mul hd_yy).add (hd_yy.mul hd_xx)).sub
      ((hd_xp_yp.mul hd_xp_yp).const_mul (1 / 2))).sub
      ((hd_xp_ym.mul hd_xp_ym).const_mul (1 / 2))).sub
      ((hd_xm_yp.mul hd_xm_yp).const_mul (1 / 2))).sub
      ((hd_xm_ym.mul hd_xm_ym).const_mul (1 / 2))
    refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · simp only [vkBracketVec_apply, vkDiscreteBracket_def, Pi.add_apply, Pi.sub_apply,
        Pi.mul_apply]
      ring
    · simp only [vkBracketVec_apply, vkDiscreteBracket_def]; ring
  let Binv := (vkBiharmonicMatrix m h)⁻¹
  have hBinv_symm : Binv.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_vkBiharmonicMatrix m h).eq]
  let g : ℝ → Fin m × Fin m → ℝ := fun τ ↦ vkBracketVec m h (q τ).ofLp (q τ).ofLp
  let g' : Fin m × Fin m → ℝ := fun p ↦ 2 * vkBracketVec m h (dq t).ofLp (q t).ofLp p
  have hBil : HasDerivAt (fun τ ↦ dotProduct (g τ) (Binv *ᵥ g τ))
      (2 * dotProduct g' (Binv *ᵥ g t)) t := by
    have hterm : ∀ p r : Fin m × Fin m,
        HasDerivAt (fun τ ↦ g τ p * Binv p r * g τ r)
          (g' p * Binv p r * g t r + g t p * Binv p r * g' r) t := fun p r ↦ by
      have h1 := ((hbr p).mul_const (Binv p r)).mul (hbr r)
      exact h1.congr_deriv (by dsimp [g, g'])
    have hsum : HasDerivAt (fun τ ↦ ∑ p : Fin m × Fin m, ∑ r : Fin m × Fin m,
        g τ p * Binv p r * g τ r)
        (∑ p : Fin m × Fin m, ∑ r : Fin m × Fin m,
          (g' p * Binv p r * g t r + g t p * Binv p r * g' r)) t :=
      HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun r _ ↦ hterm p r
    have hfn : (fun τ ↦ ∑ p : Fin m × Fin m, ∑ r : Fin m × Fin m, g τ p * Binv p r * g τ r) =
        (fun τ ↦ dotProduct (g τ) (Binv *ᵥ g τ)) := by
      funext τ
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [hfn] at hsum
    refine hsum.congr_deriv ?_
    have hlhs :
        (∑ p : Fin m × Fin m, ∑ r : Fin m × Fin m,
          (g' p * Binv p r * g t r + g t p * Binv p r * g' r)) =
        dotProduct g' (Binv *ᵥ g t) + dotProduct (g t) (Binv *ᵥ g') := by
      simp only [Finset.sum_add_distrib, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    have hsym_dot : dotProduct (g t) (Binv *ᵥ g') = dotProduct g' (Binv *ᵥ g t) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBinv_symm.eq, dotProduct_comm]
    rw [hlhs, hsym_dot]; ring
  have hpot_eq : (fun τ ↦ vkSplitNonlinearPotential E ξ m h (q τ)) =
      (fun τ ↦ (E * ξ * h ^ 2 / 8) * dotProduct (g τ) (Binv *ᵥ g τ)) := by
    funext τ; exact vkSplitNonlinearPotential_eq_quartic m hE hξ hh (q τ)
  rw [hpot_eq]
  refine (hBil.const_mul (E * ξ * h ^ 2 / 8)).congr_deriv ?_
  have hg'_eq : g' = (2 : ℝ) • vkBracketVec m h (dq t).ofLp (q t).ofLp := rfl
  rw [hg'_eq, smul_dotProduct, smul_eq_mul]
  have hairy : Binv *ᵥ g t = (-(2 / (E * ξ))) • vkAirySolve E ξ m h (q t).ofLp := by
    rw [vkAirySolve_def, smul_smul]
    have hsc : (-(2 / (E * ξ))) * (-(E * ξ / 2)) = 1 := by field_simp [hE, hξ]
    rw [hsc, one_smul]
  rw [hairy, dotProduct_smul, smul_eq_mul]
  have htrilin :
      dotProduct (vkBracketVec m h (dq t).ofLp (q t).ofLp) (vkAirySolve E ξ m h (q t).ofLp) =
        dotProduct (dq t).ofLp
          (vkBracketVec m h (q t).ofLp (vkAirySolve E ξ m h (q t).ofLp)) := by
    rw [dotProduct_comm, dotProduct_vkBracketVec_symm,
      vkBracketVec_symm m h (vkAirySolve E ξ m h (q t).ofLp) (q t).ofLp]
  rw [htrilin]
  field_simp [hE, hξ]; norm_num

/-- Exact conservation of the semi-discrete Föppl–von Kármán Hamiltonian
`H(p, q) = (1 / 2) pᵀ M⁻¹ p + V(q)` (eq. (72)) along smooth solutions of eq. (71):
`ρ ξ q'' = -Q D_{ΔΔ} q + ℓ(q, F)` with `(2 / (E ξ)) D_{ΔΔ} F = -ℓ(q, q)` and `p = M q'`. -/
theorem vkSemiDiscrete_energy_conserved {ρ Q E ξ h : ℝ} (m : ℕ)
    (hρ : 0 < ρ) (hE : E ≠ 0) (hξ : 0 < ξ) (hh : h ≠ 0)
    {q dq ddq p : ℝ → EuclideanSpace ℝ (Fin m × Fin m)}
    (hq : ∀ t, HasDerivAt q (dq t) t)
    (hdq : ∀ t, HasDerivAt dq (ddq t) t)
    (hp_def : ∀ t, p t = (vkMassMatrix ρ ξ m h).toEuclideanLin (dq t))
    (hpde : ∀ t, (ρ * ξ) • (ddq t).ofLp =
      -(Q • (vkBiharmonicMatrix m h *ᵥ (q t).ofLp)) +
        vkBracketVec m h (q t).ofLp (vkAirySolve E ξ m h (q t).ofLp))
    (t : ℝ) :
    hamiltonian (vkMassMatrix ρ ξ m h) (vkSemiDiscretePotential Q E ξ m h) (p t) (q t) =
      hamiltonian (vkMassMatrix ρ ξ m h) (vkSemiDiscretePotential Q E ξ m h) (p 0) (q 0) := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hmass_ne : ρ * ξ * h ^ 2 ≠ 0 := by positivity
  let E_tot : ℝ → ℝ := fun τ ↦
    hamiltonian (vkMassMatrix ρ ξ m h) (vkSemiDiscretePotential Q E ξ m h) (p τ) (q τ)
  have hE_eq : ∀ τ, E_tot τ =
      (ρ * ξ * h ^ 2 / 2) * dotProduct (dq τ).ofLp (dq τ).ofLp +
        (Q * h ^ 2 / 2) * dotProduct (vkLaplacianMatrix m h *ᵥ (q τ).ofLp)
          (vkLaplacianMatrix m h *ᵥ (q τ).ofLp) +
        vkSplitNonlinearPotential E ξ m h (q τ) := fun τ ↦ by
    dsimp [E_tot]
    rw [hamiltonian_def, kineticEnergy_def, hp_def τ, vkSemiDiscretePotential_def, vkMassMatrix_def]
    have hMinv : ((ρ * ξ * h ^ 2) • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ))⁻¹ =
        (ρ * ξ * h ^ 2)⁻¹ • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hmass_ne, one_smul]
    rw [hMinv]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      WithLp.toLp_smul, WithLp.ofLp_smul, PiLp.inner_apply, RCLike.inner_apply',
      RCLike.conj_to_real, Pi.smul_apply, smul_eq_mul, dotProduct]
    have hkin_eq :
        (1 / 2 : ℝ) * ∑ i : Fin m × Fin m,
            ρ * ξ * h ^ 2 * (dq τ).ofLp i *
              ((ρ * ξ * h ^ 2)⁻¹ * (ρ * ξ * h ^ 2 * (dq τ).ofLp i)) =
          (ρ * ξ * h ^ 2 / 2) * ∑ i : Fin m × Fin m, (dq τ).ofLp i * (dq τ).ofLp i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hmass_ne]
    rw [hkin_eq, add_assoc]
  have hderiv_zero : ∀ t₀ : ℝ, HasDerivAt E_tot 0 t₀ := fun t₀ ↦ by
    have hcoord_q : ∀ r : Fin m × Fin m, HasDerivAt (fun τ ↦ (q τ).ofLp r) ((dq t₀).ofLp r) t₀ :=
      fun r ↦ HasFDerivAt.comp_hasDerivAt t₀ (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt (hq t₀)
    have hcoord_dq : ∀ r : Fin m × Fin m,
        HasDerivAt (fun τ ↦ (dq τ).ofLp r) ((ddq t₀).ofLp r) t₀ :=
      fun r ↦ HasFDerivAt.comp_hasDerivAt t₀ (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt (hdq t₀)
    have hkin : HasDerivAt (fun τ ↦ (ρ * ξ * h ^ 2 / 2) * dotProduct (dq τ).ofLp (dq τ).ofLp)
        (ρ * ξ * h ^ 2 * dotProduct (dq t₀).ofLp (ddq t₀).ofLp) t₀ := by
      have hsum : HasDerivAt (fun τ ↦ ∑ r : Fin m × Fin m, (dq τ).ofLp r * (dq τ).ofLp r)
          (∑ r : Fin m × Fin m, 2 * ((dq t₀).ofLp r * (ddq t₀).ofLp r)) t₀ :=
        HasDerivAt.fun_sum (u := Finset.univ)
          (A := fun r τ ↦ (dq τ).ofLp r * (dq τ).ofLp r) fun r _ ↦
          (((hcoord_dq r).mul (hcoord_dq r)).congr_deriv (by ring))
      simpa only [dotProduct, ← Finset.mul_sum] using
        (hsum.const_mul (ρ * ξ * h ^ 2 / 2)).congr_deriv (by rw [← Finset.mul_sum]; ring)
    have hlin : HasDerivAt
        (fun τ ↦ (Q * h ^ 2 / 2) * dotProduct (vkLaplacianMatrix m h *ᵥ (q τ).ofLp)
          (vkLaplacianMatrix m h *ᵥ (q τ).ofLp))
        (Q * h ^ 2 * dotProduct (dq t₀).ofLp (vkBiharmonicMatrix m h *ᵥ (q t₀).ofLp)) t₀ := by
      let B := vkBiharmonicMatrix m h
      have hB_symm : B.IsSymm := isSymm_vkBiharmonicMatrix m h
      have hterm : ∀ r s : Fin m × Fin m,
          HasDerivAt (fun τ ↦ (q τ).ofLp r * B r s * (q τ).ofLp s)
            ((dq t₀).ofLp r * B r s * (q t₀).ofLp s +
              (q t₀).ofLp r * B r s * (dq t₀).ofLp s) t₀ := fun r s ↦
        (((hcoord_q r).mul_const (B r s)).mul (hcoord_q s)).congr_deriv (by ring)
      have hsum : HasDerivAt
          (fun τ ↦ ∑ r : Fin m × Fin m, ∑ s : Fin m × Fin m, (q τ).ofLp r * B r s * (q τ).ofLp s)
          (∑ r : Fin m × Fin m, ∑ s : Fin m × Fin m,
            ((dq t₀).ofLp r * B r s * (q t₀).ofLp s +
              (q t₀).ofLp r * B r s * (dq t₀).ofLp s)) t₀ :=
        HasDerivAt.fun_sum fun r _ ↦ HasDerivAt.fun_sum fun s _ ↦ hterm r s
      have hfn : (fun τ ↦ ∑ r : Fin m × Fin m, ∑ s : Fin m × Fin m,
            (q τ).ofLp r * B r s * (q τ).ofLp s) =
          (fun τ ↦ dotProduct (vkLaplacianMatrix m h *ᵥ (q τ).ofLp)
            (vkLaplacianMatrix m h *ᵥ (q τ).ofLp)) := by
        funext τ
        rw [← dotProduct_vkBiharmonicMatrix_mulVec]
        simp only [B, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [hfn] at hsum
      refine (hsum.const_mul (Q * h ^ 2 / 2)).congr_deriv ?_
      have hd1 :
          (∑ r : Fin m × Fin m, ∑ s : Fin m × Fin m,
            ((dq t₀).ofLp r * B r s * (q t₀).ofLp s +
              (q t₀).ofLp r * B r s * (dq t₀).ofLp s)) =
          dotProduct (dq t₀).ofLp (B *ᵥ (q t₀).ofLp) +
            dotProduct (q t₀).ofLp (B *ᵥ (dq t₀).ofLp) := by
        simp only [Finset.sum_add_distrib, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      have hd2 : dotProduct (q t₀).ofLp (B *ᵥ (dq t₀).ofLp) =
          dotProduct (dq t₀).ofLp (B *ᵥ (q t₀).ofLp) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB_symm.eq, dotProduct_comm]
      rw [hd1, hd2]; dsimp [B]; ring
    have hnl := hasDerivAt_vkSplitNonlinearPotential_comp m hE hξ.ne' hh (hq t₀)
    have htot := ((hkin.add hlin).add hnl).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ hE_eq τ)
    refine htot.congr_deriv ?_
    have hpde_dot :
        ρ * ξ * dotProduct (dq t₀).ofLp (ddq t₀).ofLp =
          -Q * dotProduct (dq t₀).ofLp (vkBiharmonicMatrix m h *ᵥ (q t₀).ofLp) +
            dotProduct (dq t₀).ofLp
              (vkBracketVec m h (q t₀).ofLp (vkAirySolve E ξ m h (q t₀).ofLp)) := by
      have h := congr_arg (dotProduct (dq t₀).ofLp) (hpde t₀)
      simp only [dotProduct_smul, smul_eq_mul, dotProduct_add, dotProduct_neg] at h
      linarith
    calc ρ * ξ * h ^ 2 * dotProduct (dq t₀).ofLp (ddq t₀).ofLp +
            Q * h ^ 2 * dotProduct (dq t₀).ofLp (vkBiharmonicMatrix m h *ᵥ (q t₀).ofLp) +
          -h ^ 2 * dotProduct (dq t₀).ofLp
            (vkBracketVec m h (q t₀).ofLp (vkAirySolve E ξ m h (q t₀).ofLp))
        = h ^ 2 * (ρ * ξ * dotProduct (dq t₀).ofLp (ddq t₀).ofLp +
            Q * dotProduct (dq t₀).ofLp (vkBiharmonicMatrix m h *ᵥ (q t₀).ofLp) -
            dotProduct (dq t₀).ofLp
              (vkBracketVec m h (q t₀).ofLp (vkAirySolve E ξ m h (q t₀).ofLp))) := by ring
      _ = 0 := by rw [hpde_dot]; ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv_zero s).differentiableAt)
    (fun s ↦ (hderiv_zero s).deriv) t 0

end SemiDiscreteHamiltonian

/-! ### 3. Time-Stepping Schemes and Stability Bound (eqs. (74)–(76)) -/

section PlateSchemesAndStability

/-- One step of the Störmer–Verlet Föppl–von Kármán scheme (eq. (74)). -/
@[expose, nolint defsWithUnderscore]
def IsVkStormerVerletStep (ρ Q E ξ k h : ℝ) (m : ℕ)
    (qPrev qCur qNext FCur : Fin m × Fin m → ℝ) : Prop :=
  qNext = 2 • qCur - (Q * k ^ 2 / (ρ * ξ)) • (vkBiharmonicMatrix m h *ᵥ qCur) - qPrev +
      (k ^ 2 / (ρ * ξ)) • vkBracketVec m h qCur FCur ∧
    (2 / (E * ξ)) • (vkBiharmonicMatrix m h *ᵥ FCur) = -vkBracketVec m h qCur qCur

theorem isVkStormerVerletStep_def (ρ Q E ξ k h : ℝ) (m : ℕ)
    (qPrev qCur qNext FCur : Fin m × Fin m → ℝ) :
    IsVkStormerVerletStep ρ Q E ξ k h m qPrev qCur qNext FCur =
      (qNext = 2 • qCur - (Q * k ^ 2 / (ρ * ξ)) • (vkBiharmonicMatrix m h *ᵥ qCur) - qPrev +
          (k ^ 2 / (ρ * ξ)) • vkBracketVec m h qCur FCur ∧
        (2 / (E * ξ)) • (vkBiharmonicMatrix m h *ᵥ FCur) =
          -vkBracketVec m h qCur qCur) := rfl

theorem isVkStormerVerletStep_iff (ρ Q E ξ k h : ℝ) (m : ℕ)
    (qPrev qCur qNext FCur : Fin m × Fin m → ℝ) :
    IsVkStormerVerletStep ρ Q E ξ k h m qPrev qCur qNext FCur ↔
      qNext = 2 • qCur - (Q * k ^ 2 / (ρ * ξ)) • (vkBiharmonicMatrix m h *ᵥ qCur) - qPrev +
          (k ^ 2 / (ρ * ξ)) • vkBracketVec m h qCur FCur ∧
        (2 / (E * ξ)) • (vkBiharmonicMatrix m h *ᵥ FCur) = -vkBracketVec m h qCur qCur := Iff.rfl

/-- One step of the linearly implicit energy-conserving Föppl–von Kármán scheme (eq. (75))
(Bilbao 2008):
`q^{n+1} = (2 I - (Q k² / (ρ ξ)) D_{ΔΔ}) q^n - q^{n-1} +`
`(k² / (2 ρ ξ)) ℓ(q^n, F^{n+1} + F^{n-1})`
with `(1 / (E ξ)) D_{ΔΔ} (F^{n+1} + F^n) = -ℓ(q^{n+1}, q^n)`. -/
@[expose, nolint defsWithUnderscore]
def IsVkLinearlyImplicitStep (ρ Q E ξ k h : ℝ) (m : ℕ)
    (qPrev qCur qNext FPrev FCur FNext : Fin m × Fin m → ℝ) : Prop :=
  qNext = 2 • qCur - (Q * k ^ 2 / (ρ * ξ)) • (vkBiharmonicMatrix m h *ᵥ qCur) - qPrev +
      (k ^ 2 / (2 * ρ * ξ)) • vkBracketVec m h qCur (FNext + FPrev) ∧
    (1 / (E * ξ)) • (vkBiharmonicMatrix m h *ᵥ (FNext + FCur)) = -vkBracketVec m h qNext qCur

theorem isVkLinearlyImplicitStep_def (ρ Q E ξ k h : ℝ) (m : ℕ)
    (qPrev qCur qNext FPrev FCur FNext : Fin m × Fin m → ℝ) :
    IsVkLinearlyImplicitStep ρ Q E ξ k h m qPrev qCur qNext FPrev FCur FNext =
      (qNext = 2 • qCur - (Q * k ^ 2 / (ρ * ξ)) • (vkBiharmonicMatrix m h *ᵥ qCur) - qPrev +
          (k ^ 2 / (2 * ρ * ξ)) • vkBracketVec m h qCur (FNext + FPrev) ∧
        (1 / (E * ξ)) • (vkBiharmonicMatrix m h *ᵥ (FNext + FCur)) =
          -vkBracketVec m h qNext qCur) := rfl

theorem isVkLinearlyImplicitStep_iff (ρ Q E ξ k h : ℝ) (m : ℕ)
    (qPrev qCur qNext FPrev FCur FNext : Fin m × Fin m → ℝ) :
    IsVkLinearlyImplicitStep ρ Q E ξ k h m qPrev qCur qNext FPrev FCur FNext ↔
      qNext = 2 • qCur - (Q * k ^ 2 / (ρ * ξ)) • (vkBiharmonicMatrix m h *ᵥ qCur) - qPrev +
          (k ^ 2 / (2 * ρ * ξ)) • vkBracketVec m h qCur (FNext + FPrev) ∧
        (1 / (E * ξ)) • (vkBiharmonicMatrix m h *ᵥ (FNext + FCur)) =
          -vkBracketVec m h qNext qCur := Iff.rfl

/-- Discrete two-step energy conserved by the linearly implicit Föppl–von Kármán scheme
(eq. (75), Bilbao 2008):
`H^{n+1/2} = (ρ ξ h² / (2 k²)) ‖q^{n+1} - q^n‖² + (Q h² / 2) (D_Δ q^{n+1})ᵀ (D_Δ q^n) +
(h² / (4 E ξ)) (‖D_Δ F^{n+1}‖² + ‖D_Δ F^n‖²)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def vkLinearlyImplicitEnergy (ρ Q E ξ k h : ℝ) (m : ℕ)
    (qCur qNext FCur FNext : Fin m × Fin m → ℝ) : ℝ :=
  (ρ * ξ * h ^ 2 / (2 * k ^ 2)) * dotProduct (qNext - qCur) (qNext - qCur) +
    (Q * h ^ 2 / 2) *
      dotProduct (vkLaplacianMatrix m h *ᵥ qNext) (vkLaplacianMatrix m h *ᵥ qCur) +
    (h ^ 2 / (4 * E * ξ)) *
      (dotProduct (vkLaplacianMatrix m h *ᵥ FNext) (vkLaplacianMatrix m h *ᵥ FNext) +
        dotProduct (vkLaplacianMatrix m h *ᵥ FCur) (vkLaplacianMatrix m h *ᵥ FCur))

theorem vkLinearlyImplicitEnergy_def (ρ Q E ξ k h : ℝ) (m : ℕ)
    (qCur qNext FCur FNext : Fin m × Fin m → ℝ) :
    vkLinearlyImplicitEnergy ρ Q E ξ k h m qCur qNext FCur FNext =
      (ρ * ξ * h ^ 2 / (2 * k ^ 2)) * dotProduct (qNext - qCur) (qNext - qCur) +
        (Q * h ^ 2 / 2) *
          dotProduct (vkLaplacianMatrix m h *ᵥ qNext) (vkLaplacianMatrix m h *ᵥ qCur) +
        (h ^ 2 / (4 * E * ξ)) *
          (dotProduct (vkLaplacianMatrix m h *ᵥ FNext) (vkLaplacianMatrix m h *ᵥ FNext) +
            dotProduct (vkLaplacianMatrix m h *ᵥ FCur) (vkLaplacianMatrix m h *ᵥ FCur)) := rfl

/-- Exact discrete energy conservation `H^{n+1/2} = H^{n-1/2}` for the linearly implicit
Föppl–von Kármán scheme (eq. (75)): given `IsVkLinearlyImplicitStep` at step `n` and
the Airy compatibility equation `(1 / (E ξ)) D_{ΔΔ} (F^n + F^{n-1}) = -ℓ(q^n, q^{n-1})` from
step `n - 1`, subtracting the two Airy equations cancels `F^n` to yield
`(1 / (E ξ)) D_{ΔΔ} (F^{n+1} - F^{n-1}) = -ℓ(q^{n+1} - q^{n-1}, q^n)`, preserving
`vkLinearlyImplicitEnergy`. -/
theorem vkLinearlyImplicit_energy_conserved {ρ Q E ξ k h : ℝ} (m : ℕ)
    (hρ : ρ ≠ 0) (hE : E ≠ 0) (hξ : ξ ≠ 0) (hk : k ≠ 0)
    {qPrev qCur qNext FPrev FCur FNext : Fin m × Fin m → ℝ}
    (hStep : IsVkLinearlyImplicitStep ρ Q E ξ k h m qPrev qCur qNext FPrev FCur FNext)
    (hAiryPrev :
      (1 / (E * ξ)) • (vkBiharmonicMatrix m h *ᵥ (FCur + FPrev)) =
        -vkBracketVec m h qCur qPrev) :
    vkLinearlyImplicitEnergy ρ Q E ξ k h m qCur qNext FCur FNext =
      vkLinearlyImplicitEnergy ρ Q E ξ k h m qPrev qCur FPrev FCur := by
  rcases hStep with ⟨hq, hF_next⟩
  rw [vkLinearlyImplicitEnergy_def, vkLinearlyImplicitEnergy_def]
  have hkin_diff :
      dotProduct (qNext - qCur) (qNext - qCur) - dotProduct (qCur - qPrev) (qCur - qPrev) =
        dotProduct (qNext - qPrev) (qNext - 2 • qCur + qPrev) := by
    simp only [dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hacc :
      qNext - 2 • qCur + qPrev =
        -(Q * k ^ 2 / (ρ * ξ)) • (vkBiharmonicMatrix m h *ᵥ qCur) +
          (k ^ 2 / (2 * ρ * ξ)) • vkBracketVec m h qCur (FNext + FPrev) := by
    rw [hq]; ext p; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
  have hlin_diff :
      dotProduct (vkLaplacianMatrix m h *ᵥ qNext) (vkLaplacianMatrix m h *ᵥ qCur) -
        dotProduct (vkLaplacianMatrix m h *ᵥ qCur) (vkLaplacianMatrix m h *ᵥ qPrev) =
        dotProduct (qNext - qPrev) (vkBiharmonicMatrix m h *ᵥ qCur) := by
    rw [← dotProduct_vkBiharmonicMatrix_mulVec, ← dotProduct_vkBiharmonicMatrix_mulVec]
    have hsym : dotProduct qCur (vkBiharmonicMatrix m h *ᵥ qPrev) =
        dotProduct qPrev (vkBiharmonicMatrix m h *ᵥ qCur) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (isSymm_vkBiharmonicMatrix m h).eq, dotProduct_comm]
    rw [hsym, ← sub_dotProduct]
  have hnl_diff :
      (dotProduct (vkLaplacianMatrix m h *ᵥ FNext) (vkLaplacianMatrix m h *ᵥ FNext) +
          dotProduct (vkLaplacianMatrix m h *ᵥ FCur) (vkLaplacianMatrix m h *ᵥ FCur)) -
        (dotProduct (vkLaplacianMatrix m h *ᵥ FCur) (vkLaplacianMatrix m h *ᵥ FCur) +
          dotProduct (vkLaplacianMatrix m h *ᵥ FPrev) (vkLaplacianMatrix m h *ᵥ FPrev)) =
        -(E * ξ) * dotProduct (qNext - qPrev) (vkBracketVec m h qCur (FNext + FPrev)) := by
    have hsq_diff :
        (dotProduct (vkLaplacianMatrix m h *ᵥ FNext) (vkLaplacianMatrix m h *ᵥ FNext) +
            dotProduct (vkLaplacianMatrix m h *ᵥ FCur) (vkLaplacianMatrix m h *ᵥ FCur)) -
          (dotProduct (vkLaplacianMatrix m h *ᵥ FCur) (vkLaplacianMatrix m h *ᵥ FCur) +
            dotProduct (vkLaplacianMatrix m h *ᵥ FPrev) (vkLaplacianMatrix m h *ᵥ FPrev)) =
          dotProduct (FNext + FPrev)
            (vkBiharmonicMatrix m h *ᵥ (FNext + FCur) -
              vkBiharmonicMatrix m h *ᵥ (FCur + FPrev)) := by
      have h1 :
          vkBiharmonicMatrix m h *ᵥ (FNext + FCur) - vkBiharmonicMatrix m h *ᵥ (FCur + FPrev) =
            vkBiharmonicMatrix m h *ᵥ FNext - vkBiharmonicMatrix m h *ᵥ FPrev := by
        rw [← Matrix.mulVec_sub]
        have hsub : (FNext + FCur) - (FCur + FPrev) = FNext - FPrev := by ext p; simp; ring
        rw [hsub, Matrix.mulVec_sub]
      rw [h1]
      simp only [← dotProduct_vkBiharmonicMatrix_mulVec, dotProduct_sub, add_dotProduct]
      have hsym : dotProduct FPrev (vkBiharmonicMatrix m h *ᵥ FNext) =
          dotProduct FNext (vkBiharmonicMatrix m h *ᵥ FPrev) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          (isSymm_vkBiharmonicMatrix m h).eq, dotProduct_comm]
      rw [hsym]; ring
    have hB_next : vkBiharmonicMatrix m h *ᵥ (FNext + FCur) =
        (-(E * ξ)) • vkBracketVec m h qNext qCur := by
      have h := congr_arg ((E * ξ) • ·) hF_next
      rw [smul_smul, smul_neg] at h
      have hsc : (E * ξ) * (1 / (E * ξ)) = 1 := by field_simp [hE, hξ]
      rw [hsc, one_smul] at h
      simpa [neg_smul] using h
    have hB_prev : vkBiharmonicMatrix m h *ᵥ (FCur + FPrev) =
        (-(E * ξ)) • vkBracketVec m h qCur qPrev := by
      have h := congr_arg ((E * ξ) • ·) hAiryPrev
      rw [smul_smul, smul_neg] at h
      have hsc : (E * ξ) * (1 / (E * ξ)) = 1 := by field_simp [hE, hξ]
      rw [hsc, one_smul] at h
      simpa [neg_smul] using h
    rw [hsq_diff, hB_next, hB_prev]
    have hbr_diff :
        (-(E * ξ)) • vkBracketVec m h qNext qCur -
          (-(E * ξ)) • vkBracketVec m h qCur qPrev =
          (-(E * ξ)) • vkBracketVec m h (qNext - qPrev) qCur := by
      rw [vkBracketVec_symm m h qCur qPrev]
      have hlin := vkBracketVec_linear_left m h 1 (-1) qNext qPrev qCur
      simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at hlin
      rw [hlin, smul_sub]
    rw [hbr_diff, dotProduct_smul, smul_eq_mul,
      dotProduct_vkBracketVec_symm m h (FNext + FPrev) (qNext - qPrev) qCur,
      vkBracketVec_symm m h (FNext + FPrev) qCur]
  suffices hdiff :
      (ρ * ξ * h ^ 2 / (2 * k ^ 2)) *
        (dotProduct (qNext - qCur) (qNext - qCur) - dotProduct (qCur - qPrev) (qCur - qPrev)) +
      (Q * h ^ 2 / 2) *
        (dotProduct (vkLaplacianMatrix m h *ᵥ qNext) (vkLaplacianMatrix m h *ᵥ qCur) -
          dotProduct (vkLaplacianMatrix m h *ᵥ qCur) (vkLaplacianMatrix m h *ᵥ qPrev)) +
      (h ^ 2 / (4 * E * ξ)) *
        ((dotProduct (vkLaplacianMatrix m h *ᵥ FNext) (vkLaplacianMatrix m h *ᵥ FNext) +
            dotProduct (vkLaplacianMatrix m h *ᵥ FCur) (vkLaplacianMatrix m h *ᵥ FCur)) -
          (dotProduct (vkLaplacianMatrix m h *ᵥ FCur) (vkLaplacianMatrix m h *ᵥ FCur) +
            dotProduct (vkLaplacianMatrix m h *ᵥ FPrev) (vkLaplacianMatrix m h *ᵥ FPrev))) = 0
    by linarith
  rw [hkin_diff, hacc, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hlin_diff, hnl_diff]
  field_simp [hρ, hE, hξ, hk]
  ring

/-- 2D Rayleigh quotient bound `u ⬝ᵥ ((-D_Δ) *ᵥ u) ≤ (8 / h²) * (u ⬝ᵥ u)` on `Fin m × Fin m`. -/
theorem vkNegLaplacian_rayleigh_le (m : ℕ) (h : ℝ) (u : Fin m × Fin m → ℝ) :
    dotProduct u ((-vkLaplacianMatrix m h) *ᵥ u) ≤ (8 / h ^ 2) * dotProduct u u := by
  rw [dotProduct_neg_vkLaplacianMatrix_mulVec]
  have h1d : ∀ v : Fin m → ℝ,
      dotProduct v (Matrix.dirichletLaplacian1D m h *ᵥ v) ≤ (4 / h ^ 2) * dotProduct v v :=
    fun v ↦ by
      rw [Matrix.dirichletLaplacian1D_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      calc (1 / h ^ 2) * dotProduct v (Matrix.poissonTridiag m *ᵥ v)
          ≤ (1 / h ^ 2) * (4 * dotProduct v v) :=
            mul_le_mul_of_nonneg_left (Matrix.dotProduct_poissonTridiag_le_four_mul m v)
              (by positivity)
        _ = (4 / h ^ 2) * dotProduct v v := by ring
  have hs1 :
      (∑ j : Fin m,
        dotProduct (fun i ↦ u (i, j)) (Matrix.dirichletLaplacian1D m h *ᵥ fun i ↦ u (i, j))) ≤
        (4 / h ^ 2) * dotProduct u u := by
    calc (∑ j : Fin m,
            dotProduct (fun i ↦ u (i, j)) (Matrix.dirichletLaplacian1D m h *ᵥ fun i ↦ u (i, j)))
        ≤ ∑ j : Fin m, (4 / h ^ 2) * dotProduct (fun i ↦ u (i, j)) (fun i ↦ u (i, j)) :=
          Finset.sum_le_sum fun j _ ↦ h1d _
      _ = (4 / h ^ 2) * dotProduct u u := by
          rw [← Finset.mul_sum]; congr 1
          simp only [dotProduct, Fintype.sum_prod_type]
          exact Finset.sum_comm
  have hs2 :
      (∑ i : Fin m,
        dotProduct (fun j ↦ u (i, j)) (Matrix.dirichletLaplacian1D m h *ᵥ fun j ↦ u (i, j))) ≤
        (4 / h ^ 2) * dotProduct u u := by
    calc (∑ i : Fin m,
            dotProduct (fun j ↦ u (i, j)) (Matrix.dirichletLaplacian1D m h *ᵥ fun j ↦ u (i, j)))
        ≤ ∑ i : Fin m, (4 / h ^ 2) * dotProduct (fun j ↦ u (i, j)) (fun j ↦ u (i, j)) :=
          Finset.sum_le_sum fun i _ ↦ h1d _
      _ = (4 / h ^ 2) * dotProduct u u := by
          rw [← Finset.mul_sum]; congr 1
          simp only [dotProduct, Fintype.sum_prod_type]
  calc (∑ j : Fin m,
          dotProduct (fun i ↦ u (i, j)) (Matrix.dirichletLaplacian1D m h *ᵥ fun i ↦ u (i, j))) +
        (∑ i : Fin m,
          dotProduct (fun j ↦ u (i, j)) (Matrix.dirichletLaplacian1D m h *ᵥ fun j ↦ u (i, j)))
      ≤ (4 / h ^ 2) * dotProduct u u + (4 / h ^ 2) * dotProduct u u := add_le_add hs1 hs2
    _ = (8 / h ^ 2) * dotProduct u u := by ring

/-- 2D biharmonic Rayleigh quotient bound `u ⬝ᵥ (D_{ΔΔ} *ᵥ u) ≤ (64 / h⁴) * (u ⬝ᵥ u)` on
`Fin m × Fin m`. -/
theorem vkBiharmonicMatrix_rayleigh_le (m : ℕ) (h : ℝ) (u : Fin m × Fin m → ℝ) :
    dotProduct u (vkBiharmonicMatrix m h *ᵥ u) ≤ (64 / h ^ 4) * dotProduct u u := by
  cases m with
  | zero => simp [dotProduct]
  | succ m =>
    have : Nonempty (Fin (m + 1) × Fin (m + 1)) := ⟨(0, 0)⟩
    let L := -vkLaplacianMatrix (m + 1) h
    have hL_symm : L.IsSymm := isSymm_neg_vkLaplacianMatrix (m + 1) h
    have hL_psd : L.PosSemidef := posSemidef_neg_vkLaplacianMatrix (m + 1) h
    have hlam_le : hL_symm.maxEigenvalue ≤ 8 / h ^ 2 :=
      hL_symm.maxEigenvalue_le_of_forall_le_dotProduct (vkNegLaplacian_rayleigh_le (m + 1) h)
    have hlam_nonneg : 0 ≤ hL_symm.maxEigenvalue := by
      let e : Fin (m + 1) × Fin (m + 1) → ℝ := Pi.single (0, 0) 1
      have hray := hL_symm.dotProduct_mulVec_le_maxEigenvalue_mul e
      have hlhs : 0 ≤ dotProduct e (L *ᵥ e) := by
        simpa only [star_trivial] using hL_psd.dotProduct_mulVec_nonneg e
      have hrhs : dotProduct e e = 1 := by simp [e]
      rw [hrhs, mul_one] at hray
      exact hlhs.trans hray
    let R := CFC.sqrt L
    have hR_symm : R.IsSymm := by
      rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg L)).isHermitian.eq]
    have hR_sq : R * R = L := by
      have h := Matrix.PosSemidef.sqrt_mul_transpose_sqrt hL_psd
      rw [hR_symm.eq] at h
      exact h
    have hRR : ∀ w : Fin (m + 1) × Fin (m + 1) → ℝ, R *ᵥ (R *ᵥ w) = L *ᵥ w := fun w ↦ by
      calc R *ᵥ (R *ᵥ w) = (R * R) *ᵥ w := Matrix.mulVec_mulVec w R R
        _ = L *ᵥ w := by rw [hR_sq]
    have hLu_norm :
        dotProduct (L *ᵥ u) (L *ᵥ u) = dotProduct (R *ᵥ u) (L *ᵥ (R *ᵥ u)) := by
      calc dotProduct (L *ᵥ u) (L *ᵥ u)
          = dotProduct (R *ᵥ (R *ᵥ u)) (R *ᵥ (R *ᵥ u)) := by rw [hRR u]
        _ = dotProduct ((R *ᵥ (R *ᵥ u)) ᵥ* R) (R *ᵥ u) :=
            Matrix.dotProduct_mulVec _ R (R *ᵥ u)
        _ = dotProduct (R *ᵥ (R *ᵥ (R *ᵥ u))) (R *ᵥ u) := by
            rw [← Matrix.mulVec_transpose, hR_symm.eq]
        _ = dotProduct (L *ᵥ (R *ᵥ u)) (R *ᵥ u) := by rw [hRR (R *ᵥ u)]
        _ = dotProduct (R *ᵥ u) (L *ᵥ (R *ᵥ u)) := dotProduct_comm _ _
    have hRu_norm : dotProduct (R *ᵥ u) (R *ᵥ u) = dotProduct u (L *ᵥ u) := by
      calc dotProduct (R *ᵥ u) (R *ᵥ u)
          = dotProduct ((R *ᵥ u) ᵥ* R) u := Matrix.dotProduct_mulVec _ R u
        _ = dotProduct (R *ᵥ (R *ᵥ u)) u := by rw [← Matrix.mulVec_transpose, hR_symm.eq]
        _ = dotProduct (L *ᵥ u) u := by rw [hRR u]
        _ = dotProduct u (L *ᵥ u) := dotProduct_comm _ _
    have hbiharm_eq :
        dotProduct u (vkBiharmonicMatrix (m + 1) h *ᵥ u) = dotProduct (L *ᵥ u) (L *ᵥ u) := by
      rw [dotProduct_vkBiharmonicMatrix_mulVec]
      simp [L, Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct]
    rw [hbiharm_eq, hLu_norm]
    calc dotProduct (R *ᵥ u) (L *ᵥ (R *ᵥ u))
        ≤ hL_symm.maxEigenvalue * dotProduct (R *ᵥ u) (R *ᵥ u) :=
          hL_symm.dotProduct_mulVec_le_maxEigenvalue_mul (R *ᵥ u)
      _ = hL_symm.maxEigenvalue * dotProduct u (L *ᵥ u) := by rw [hRu_norm]
      _ ≤ hL_symm.maxEigenvalue * ((8 / h ^ 2) * dotProduct u u) :=
          mul_le_mul_of_nonneg_left (vkNegLaplacian_rayleigh_le (m + 1) h u) hlam_nonneg
      _ ≤ (8 / h ^ 2) * ((8 / h ^ 2) * dotProduct u u) :=
          mul_le_mul_of_nonneg_right hlam_le
            (mul_nonneg (by positivity) (dotProduct_self_star_nonneg u))
      _ = (64 / h ^ 4) * dotProduct u u := by ring

/-- Spectral radius bound `λ_max(K) ≤ 64 Q / h²` for `K = (Q h²) D_{ΔΔ}` (`0 ≤ Q`). -/
theorem vkSplitStiffnessMatrix_maxEigenvalue_le {Q : ℝ} (hQ : 0 ≤ Q) (m : ℕ) (h : ℝ) :
    (isSymm_vkSplitStiffnessMatrix Q m h).maxEigenvalue ≤ 64 * Q / h ^ 2 := by
  cases m with
  | zero =>
    rw [Matrix.IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]
    positivity
  | succ m =>
    have : Nonempty (Fin (m + 1) × Fin (m + 1)) := ⟨(0, 0)⟩
    refine (isSymm_vkSplitStiffnessMatrix Q (m + 1) h).maxEigenvalue_le_of_forall_le_dotProduct
      fun u ↦ ?_
    rw [vkSplitStiffnessMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    · calc (Q * h ^ 2) * dotProduct u (vkBiharmonicMatrix (m + 1) h *ᵥ u)
          ≤ (Q * h ^ 2) * ((64 / h ^ 4) * dotProduct u u) :=
            mul_le_mul_of_nonneg_left (vkBiharmonicMatrix_rayleigh_le (m + 1) h u) (by positivity)
        _ = (64 * Q / h ^ 2) * dotProduct u u := by field_simp [hh]

/-- **Föppl–von Kármán explicit split-scheme stability bound (eq. (76))**:
for `0 < ρ`, `0 < Q`, `0 < ξ`, `0 < k`, and grid spacing satisfying
`2 √k (Q / (ρ ξ))^(1 / 4) ≤ h` (denoted `h ≥ h_min` in eq. (76), with flexural
rigidity `Q`), we have `0 < h`, `k² λ_max(K) ≤ 4 ρ ξ h²`, and hence
`0 ≤ splitDiscreteEnergy (vkMassMatrix ρ ξ m h) (vkSplitStiffnessMatrix Q m h) ...` along every
explicit split step `qNext = qCur + k M⁻¹ pNext`. -/
theorem vk_plate_stability_sufficient {ρ Q ξ k h : ℝ} (m : ℕ)
    (hρ : 0 < ρ) (hQ : 0 < Q) (hξ : 0 < ξ) (hk : 0 < k)
    (hh_ge : 2 * Real.sqrt k * Real.sqrt (Real.sqrt (Q / (ρ * ξ))) ≤ h)
    {qCur qNext pNext : EuclideanSpace ℝ (Fin m × Fin m)} (ψNext : ℝ)
    (hq : qNext = qCur + k • (vkMassMatrix ρ ξ m h)⁻¹.toEuclideanLin pNext) :
    0 < h ∧
      k ^ 2 * (isSymm_vkSplitStiffnessMatrix Q m h).maxEigenvalue ≤ 4 * (ρ * ξ * h ^ 2) ∧
      0 ≤ splitDiscreteEnergy (vkMassMatrix ρ ξ m h) (vkSplitStiffnessMatrix Q m h)
        qCur qNext pNext ψNext := by
  have hrt_k_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hratio_pos : 0 < Q / (ρ * ξ) := by positivity
  have hrt4_pos : 0 < Real.sqrt (Real.sqrt (Q / (ρ * ξ))) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hratio_pos)
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh_ge
  have hh4 : 16 * k ^ 2 * (Q / (ρ * ξ)) ≤ h ^ 4 := by
    have hlhs_nonneg : 0 ≤ 2 * Real.sqrt k * Real.sqrt (Real.sqrt (Q / (ρ * ξ))) := by positivity
    have hsq := pow_le_pow_left₀ hlhs_nonneg hh_ge 4
    have hpow4 :
        (2 * Real.sqrt k * Real.sqrt (Real.sqrt (Q / (ρ * ξ)))) ^ 4 =
          16 * (Real.sqrt k ^ 2) ^ 2 *
            ((Real.sqrt (Real.sqrt (Q / (ρ * ξ))) ^ 2) ^ 2) := by ring
    rw [hpow4, Real.sq_sqrt hk.le, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hratio_pos.le] at hsq
    exact hsq
  have hk2Q : 64 * k ^ 2 * Q ≤ 4 * ρ * ξ * h ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_right hh4 (show 0 ≤ 4 * (ρ * ξ) by positivity)
    have hlhs : 16 * k ^ 2 * (Q / (ρ * ξ)) * (4 * (ρ * ξ)) = 64 * k ^ 2 * Q := by
      field_simp [hρ.ne', hξ.ne']; ring
    rw [hlhs] at hmul
    linarith
  have hspec :
      k ^ 2 * (isSymm_vkSplitStiffnessMatrix Q m h).maxEigenvalue ≤ 4 * (ρ * ξ * h ^ 2) := by
    calc k ^ 2 * (isSymm_vkSplitStiffnessMatrix Q m h).maxEigenvalue
        ≤ k ^ 2 * (64 * Q / h ^ 2) :=
          mul_le_mul_of_nonneg_left (vkSplitStiffnessMatrix_maxEigenvalue_le hQ.le m h)
            (sq_nonneg k)
      _ = (64 * k ^ 2 * Q) / h ^ 2 := by ring
      _ ≤ (4 * ρ * ξ * h ^ 4) / h ^ 2 := by gcongr
      _ = 4 * (ρ * ξ * h ^ 2) := by field_simp [hh_pos.ne']
  have hM : (vkMassMatrix ρ ξ m h).PosDef := posDef_vkMassMatrix m hρ hξ hh_pos.ne'
  refine ⟨hh_pos, hspec, splitDiscreteEnergy_nonneg_of_rayleigh_bound hM
    (posSemidef_vkSplitStiffnessMatrix hQ.le m h) ψNext hq fun y ↦ ?_⟩
  have hray_K :
      dotProduct y (vkSplitStiffnessMatrix Q m h *ᵥ y) ≤ (64 * Q / h ^ 2) * dotProduct y y := by
    rw [vkSplitStiffnessMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    calc (Q * h ^ 2) * dotProduct y (vkBiharmonicMatrix m h *ᵥ y)
        ≤ (Q * h ^ 2) * ((64 / h ^ 4) * dotProduct y y) :=
          mul_le_mul_of_nonneg_left (vkBiharmonicMatrix_rayleigh_le m h y) (by positivity)
      _ = (64 * Q / h ^ 2) * dotProduct y y := by field_simp [hh_pos.ne']
  calc k ^ 2 * dotProduct y (vkSplitStiffnessMatrix Q m h *ᵥ y)
      ≤ k ^ 2 * ((64 * Q / h ^ 2) * dotProduct y y) :=
        mul_le_mul_of_nonneg_left hray_K (sq_nonneg k)
    _ = ((64 * k ^ 2 * Q) / h ^ 2) * dotProduct y y := by ring
    _ ≤ ((4 * ρ * ξ * h ^ 4) / h ^ 2) * dotProduct y y :=
        mul_le_mul_of_nonneg_right (by gcongr) (dotProduct_self_star_nonneg y)
    _ = 4 * dotProduct y (vkMassMatrix ρ ξ m h *ᵥ y) := by
        rw [vkMassMatrix_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        field_simp [hh_pos.ne']

end PlateSchemesAndStability

end Papers.arxiv_2206_12391
