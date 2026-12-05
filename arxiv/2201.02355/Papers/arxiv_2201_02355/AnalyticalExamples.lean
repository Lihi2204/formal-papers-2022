module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Caravelli, Fabio L. Traversa,
   Michele Bonnin, Fabrizio Bonani, "Projective Embedding of Dynamical Systems: uniform mean
   field equations", arXiv:2201.02355 (arXiv:2201.02355v1), https://arxiv.org/abs/2201.02355,
   DOI: https://doi.org/10.1016/j.physd.2023.133747. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2201_02355.MatrixMaps

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# PEDS Analytical Examples: Spectral Diagonalization, Potentials, Hamiltonian and Memristor Systems

Section 4 analytical examples and implementation formulas from Caravelli, Traversa, Bonnin, and
Bonani, *Projective Embedding of Dynamical Systems: uniform mean field equations*
(`arXiv:2201.02355v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_02355.sqrtDiagMat`, `Papers.arxiv_2201_02355.invSqrtDiagMat`,
  `Papers.arxiv_2201_02355.scalarNoncommMatrixMap_eq_similarity`,
  `Papers.arxiv_2201_02355.im_eq_zero_of_mem_spectrum_mul_diagMat`,
  `Papers.arxiv_2201_02355.exists_orthogonal_diag_scalarNoncommMatrixMap`.
- `Papers.arxiv_2201_02355.quarticPotential`,
  `Papers.arxiv_2201_02355.hasDerivAt_quarticPotential`,
  `Papers.arxiv_2201_02355.quarticPotential_scalarPedsNoncommField_eq`.
- `Papers.arxiv_2201_02355.twoDimExpPotential`,
  `Papers.arxiv_2201_02355.hasDerivAt_neg_twoDimExpPotential_fst`,
  `Papers.arxiv_2201_02355.hasDerivAt_neg_twoDimExpPotential_snd`,
  `Papers.arxiv_2201_02355.twoDimExpPotential_critical_iff`,
  `Papers.arxiv_2201_02355.twoDimExpPotential_global_minima`,
  `Papers.arxiv_2201_02355.twoDimPotential_peds_ordering_equiv`.
- `Papers.arxiv_2201_02355.dissipativeHamiltonianPedsField`,
  `Papers.arxiv_2201_02355.dissipativeHamiltonianPedsField_eq_zero_iff`,
  `Papers.arxiv_2201_02355.dissipativeHamiltonianPedsField_scalarNoncomm_eq_zero_iff`.
- `Papers.arxiv_2201_02355.isIdempotentElem_transpose_mul_inv_mul`,
  `Papers.arxiv_2201_02355.isSymm_transpose_mul_inv_mul`,
  `Papers.arxiv_2201_02355.memristorPotential`,
  `Papers.arxiv_2201_02355.hasDerivAt_neg_mul_memristorPotential`,
  `Papers.arxiv_2201_02355.memristor_network_peds_eq`,
  `Papers.arxiv_2201_02355.memristor_network_peds_nonsing_inv_eq`.

## Source correspondence

- `Draft_JNS.tex:1308-1327` (Section 4.1, ): `sqrtDiagMat`, `invSqrtDiagMat`,
  `invSqrtDiagMat_mul_sqrtDiagMat`, `sqrtDiagMat_mul_invSqrtDiagMat`,
  `pow_mul_diagMat_eq_similarity`, `scalarNoncommMatrixMap_eq_similarity`,
  `isSymm_sqrtDiagMat_mul_mul_sqrtDiagMat`, `im_eq_zero_of_hasEigenvalue_mul_diagMat`,
  `im_eq_zero_of_mem_spectrum_mul_diagMat`, `exists_orthogonal_diag_scalarNoncommMatrixMap`.
- `Draft_JNS.tex:1331-1356` (Section 4.2.1, , ):
  `quarticPotential`, `hasDerivAt_quarticPotential`, `hasSum_neg_deriv_quarticPotential`,
  `quarticPotential_scalarPedsNoncommField_eq`.
- `Draft_JNS.tex:1375-1445` (Section 4.2.2, ): `twoDimExpPotential`,
  `hasDerivAt_neg_twoDimExpPotential_fst`, `hasDerivAt_neg_twoDimExpPotential_snd`,
  `neg_deriv_twoDimExpPotential_snd_ne_claimed`, `twoDimExpPotential_critical_iff`,
  `twoDimExpPotential_global_minima`, `exp_mulVec_of_mulVec_eq_smul`,
  `exp_add_mulVec_eq_exp_mul_exp_mulVec`, `exp_add_scalarNoncommMatrixMap_mulVec_ones`,
  `twoDimPotentialMatV1`, `twoDimPotentialMatV2`, `twoDimPotential_peds_ordering_equiv`,
  `not_commute_uniformMeanFieldProj_mul_diagMat_fin_two`.
- `Draft_JNS.tex:1453-1467` (Section 4.2.3): `dissipativeHamiltonianPedsField`,
  `dissipativeHamiltonianPedsField_eq_zero_iff`,
  `dissipativeHamiltonianPedsField_scalarNoncomm_eq_zero_iff`.
- `Draft_JNS.tex:1476-1522` (Section 4.3, , ,
  , ): `isIdempotentElem_transpose_mul_inv_mul`,
  `isSymm_transpose_mul_inv_mul`, `memristorPotential`, `hasDerivAt_memristorPotential`,
  `hasDerivAt_neg_mul_memristorPotential`, `mulVec_resolvent_mulVec_eq_self_of_isIdempotentElem`,
  `memristor_network_peds_eq`, `memristor_network_peds_nonsing_inv_eq`.

## Formalization Notes

In Section 4.2.2 (`Draft_JNS.tex:1391`), for `V(x, y) = exp(x^2 / 2 - y^2 / 2 + y^4 / 4)`
(, `Draft_JNS.tex:1384`), the negative partial derivative `-∂V/∂y` equals
`(y - y^3) V(x, y)` (`hasDerivAt_neg_twoDimExpPotential_snd`) rather than `-(y - y^3) V(x, y)`
(`neg_deriv_twoDimExpPotential_snd_ne_claimed`).
-/

public section

namespace Papers.arxiv_2201_02355

open Matrix
open scoped BigOperators

private lemma hasSum_mulVec {N : ℕ} {f : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hf : HasSum f M) (v : Fin N → ℝ) :
    HasSum (fun k ↦ f k *ᵥ v) (M *ᵥ v) := by
  let L : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun A ↦ A *ᵥ v, map_add' := fun A B ↦ Matrix.add_mulVec A B v
      map_smul' := fun c A ↦ Matrix.smul_mulVec c A v }
  exact L.toContinuousLinearMap.hasSum hf

/-! ### Positive diagonal similarity and real spectrum -/

/-- Entrywise square-root diagonal matrix `diag(√X₁, …, √X_N)` of `X : Fin N → ℝ`. -/
noncomputable def sqrtDiagMat {N : ℕ} (X : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  diagMat (fun j ↦ Real.sqrt (X j))

theorem sqrtDiagMat_def {N : ℕ} (X : Fin N → ℝ) :
    sqrtDiagMat X = diagMat (fun j ↦ Real.sqrt (X j)) := by rfl

/-- Entrywise inverse square-root diagonal matrix `diag((√X₁)⁻¹, …, (√X_N)⁻¹)`. -/
noncomputable def invSqrtDiagMat {N : ℕ} (X : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  diagMat (fun j ↦ (Real.sqrt (X j))⁻¹)

theorem invSqrtDiagMat_def {N : ℕ} (X : Fin N → ℝ) :
    invSqrtDiagMat X = diagMat (fun j ↦ (Real.sqrt (X j))⁻¹) := by rfl

/-- Left inverse identity `X^{-1/2} X^{1/2} = I` for strictly positive `X`. -/
theorem invSqrtDiagMat_mul_sqrtDiagMat {N : ℕ} {X : Fin N → ℝ} (hX : ∀ j : Fin N, 0 < X j) :
    invSqrtDiagMat X * sqrtDiagMat X = 1 := by
  rw [invSqrtDiagMat_def, sqrtDiagMat_def, diagMat_mul, ← diagMat_ones]; congr 1; ext j
  rw [Pi.mul_apply, onesVec_apply, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hX j))]

/-- Right inverse identity `X^{1/2} X^{-1/2} = I` for strictly positive `X`. -/
theorem sqrtDiagMat_mul_invSqrtDiagMat {N : ℕ} {X : Fin N → ℝ} (hX : ∀ j : Fin N, 0 < X j) :
    sqrtDiagMat X * invSqrtDiagMat X = 1 := by
  rw [invSqrtDiagMat_def, sqrtDiagMat_def, diagMat_mul, ← diagMat_ones]; congr 1; ext j
  rw [Pi.mul_apply, onesVec_apply, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hX j))]

/-- Similarity power identity `(Ω X)^s = X^{-1/2} (X^{1/2} Ω X^{1/2})^s X^{1/2}` for `0 < X_j`. -/
theorem pow_mul_diagMat_eq_similarity {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) {X : Fin N → ℝ}
    (hX : ∀ j : Fin N, 0 < X j) (s : ℕ) :
    (Ω * diagMat X) ^ s =
      invSqrtDiagMat X * (sqrtDiagMat X * Ω * sqrtDiagMat X) ^ s * sqrtDiagMat X := by
  have hsq : sqrtDiagMat X * sqrtDiagMat X = diagMat X := by
    rw [sqrtDiagMat_def, diagMat_mul]; congr 1; ext j; exact Real.mul_self_sqrt (hX j).le
  induction s with
  | zero => simp [invSqrtDiagMat_mul_sqrtDiagMat hX]
  | succ s ih =>
    calc (Ω * diagMat X) ^ (s + 1)
        = (Ω * diagMat X) ^ s * (Ω * (sqrtDiagMat X * sqrtDiagMat X)) := by rw [pow_succ, hsq]
      _ = invSqrtDiagMat X * ((sqrtDiagMat X * Ω * sqrtDiagMat X) ^ s *
            (sqrtDiagMat X * Ω * sqrtDiagMat X)) * sqrtDiagMat X := by
          rw [ih]; simp only [Matrix.mul_assoc]
      _ = invSqrtDiagMat X * (sqrtDiagMat X * Ω * sqrtDiagMat X) ^ (s + 1) * sqrtDiagMat X := by
          rw [← pow_succ]

/-- Symmetrized power-series similarity identity for `scalarNoncommMatrixMap` when `0 < X_j`. -/
theorem scalarNoncommMatrixMap_eq_similarity {N : ℕ} (a : ℕ → ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ)
    {X : Fin N → ℝ} (hX : ∀ j : Fin N, 0 < X j)
    (hsum : Summable (fun k : ℕ ↦ a k • (sqrtDiagMat X * Ω * sqrtDiagMat X) ^ k)) :
    scalarNoncommMatrixMap a Ω X = invSqrtDiagMat X *
      (∑' k : ℕ, a k • (sqrtDiagMat X * Ω * sqrtDiagMat X) ^ k) * sqrtDiagMat X := by
  let L : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    { toFun := fun M ↦ invSqrtDiagMat X * M * sqrtDiagMat X
      map_add' := fun A B ↦ by rw [mul_add, add_mul]
      map_smul' := fun c A ↦ by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
  have hL := L.toContinuousLinearMap.hasSum hsum.hasSum
  have hterm : (fun k : ℕ ↦ L (a k • (sqrtDiagMat X * Ω * sqrtDiagMat X) ^ k)) =
      fun k : ℕ ↦ a k • (Ω * diagMat X) ^ k := by
    ext1 k; simp only [L, LinearMap.coe_mk, AddHom.coe_mk, pow_mul_diagMat_eq_similarity Ω hX k,
      mul_smul_comm, smul_mul_assoc]
  rw [scalarNoncommMatrixMap_def, ← hterm]; exact hL.tsum_eq

/-- If `Ω` is symmetric, then `X^{1/2} Ω X^{1/2}` is symmetric. -/
theorem isSymm_sqrtDiagMat_mul_mul_sqrtDiagMat {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : Ω.IsSymm) (X : Fin N → ℝ) : (sqrtDiagMat X * Ω * sqrtDiagMat X).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, sqrtDiagMat_def,
    (isSymm_diagMat _).eq, hΩ.eq, Matrix.mul_assoc]

/-- Every complex eigenvalue `μ` of `(Ω * diagMat X).map Complex.ofReal` has `μ.im = 0`. -/
theorem im_eq_zero_of_hasEigenvalue_mul_diagMat {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : Ω.IsSymm) {X : Fin N → ℝ} (hX : ∀ j : Fin N, 0 < X j) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue ((Ω * diagMat X).map Complex.ofReal).mulVecLin μ) :
    μ.im = 0 := by
  obtain ⟨v, hv_eig⟩ := hμ.exists_hasEigenvector
  have hv : ((Ω * diagMat X).map Complex.ofReal) *ᵥ v = μ • v := hv_eig.apply_eq_smul
  let φ_C : Matrix (Fin N) (Fin N) ℝ →+* Matrix (Fin N) (Fin N) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  let S_C := φ_C (sqrtDiagMat X); let Sinv_C := φ_C (invSqrtDiagMat X)
  let M_C := φ_C (sqrtDiagMat X * Ω * sqrtDiagMat X)
  have hsim : (Ω * diagMat X).map Complex.ofReal = Sinv_C * M_C * S_C := by
    change φ_C (Ω * diagMat X) = Sinv_C * M_C * S_C
    have h1 := pow_mul_diagMat_eq_similarity Ω hX 1; rw [pow_one, pow_one] at h1
    rw [h1, map_mul, map_mul]
  have hleft_inv : S_C * Sinv_C = 1 := by
    rw [← map_mul, sqrtDiagMat_mul_invSqrtDiagMat hX, map_one]
  let w : Fin N → ℂ := S_C *ᵥ v
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv_eig.2 <| by
    have hinv : Sinv_C * S_C = 1 := by rw [← map_mul, invSqrtDiagMat_mul_sqrtDiagMat hX, map_one]
    calc v = (Sinv_C * S_C) *ᵥ v := by rw [hinv, Matrix.one_mulVec]
      _ = Sinv_C *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  have hw_eig : M_C *ᵥ w = μ • w := by
    calc M_C *ᵥ w = (1 * M_C * S_C) *ᵥ v := by rw [one_mul, Matrix.mulVec_mulVec]
      _ = (S_C * (Sinv_C * M_C * S_C)) *ᵥ v := by rw [← hleft_inv]; simp only [Matrix.mul_assoc]
      _ = S_C *ᵥ (((Ω * diagMat X).map Complex.ofReal) *ᵥ v) := by
          rw [← hsim, Matrix.mulVec_mulVec]
      _ = μ • w := by rw [hv, Matrix.mulVec_smul]
  have hM_herm : M_Cᴴ = M_C := by
    ext i j; simp only [M_C, φ_C, RingHom.mapMatrix_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.star_def, Complex.conj_ofReal]
    exact congr_arg Complex.ofReal
      (congr_fun (congr_fun (isSymm_sqrtDiagMat_mul_mul_sqrtDiagMat hΩ X) i) j)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw_ne
  have hdot_pos : 0 < ∑ j : Fin N, Complex.normSq (w j) :=
    Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg (w j))
      ⟨j₀, Finset.mem_univ j₀, Complex.normSq_pos.mpr hj₀⟩
  have hdot_eq : star w ⬝ᵥ w = ((∑ j : Fin N, Complex.normSq (w j) : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
  have hq : star (star w ⬝ᵥ (M_C *ᵥ w)) = star w ⬝ᵥ (M_C *ᵥ w) :=
    (Matrix.star_dotProduct (M_C *ᵥ w) w).symm.trans <| by
      rw [Matrix.star_mulVec, hM_herm, ← Matrix.dotProduct_mulVec (star w) M_C w]
  rw [hw_eig, dotProduct_smul, smul_eq_mul, star_mul', hdot_eq, Complex.star_def,
    Complex.conj_ofReal] at hq
  exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hdot_pos.ne') hq)

/-- Every `μ ∈ spectrum ℂ ((Ω * diagMat X).map Complex.ofReal)` satisfies `μ.im = 0`. -/
theorem im_eq_zero_of_mem_spectrum_mul_diagMat {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : Ω.IsSymm) {X : Fin N → ℝ} (hX : ∀ j : Fin N, 0 < X j) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((Ω * diagMat X).map Complex.ofReal)) : μ.im = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hμ
  obtain ⟨v, hv_ne, hv0⟩ := hμ
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero] at hv0
  exact im_eq_zero_of_hasEigenvalue_mul_diagMat hΩ hX
    (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hv0.symm, hv_ne⟩)

/-- Orthogonal diagonalization of `X^{1/2} Ω X^{1/2}` and spectral evaluation formula
`F(Ω X) = X^{-1/2} P diag(f(σ_1), …, f(σ_N)) Pᵀ X^{1/2}` for symmetric `Ω`, strictly positive `X`,
and scalar power series `f(y) = ∑'_{k=0}^∞ a_k y^k`. -/
theorem exists_orthogonal_diag_scalarNoncommMatrixMap {N : ℕ} {a : ℕ → ℝ} {f : ℝ → ℝ}
    {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : Ω.IsSymm) {X : Fin N → ℝ} (hX : ∀ j : Fin N, 0 < X j)
    (hf : ∀ y : ℝ, HasSum (fun k : ℕ ↦ a k * y ^ k) (f y)) :
    ∃ (P : Matrix (Fin N) (Fin N) ℝ) (σ : Fin N → ℝ),
      (P * Pᵀ = 1 ∧ Pᵀ * P = 1) ∧
        sqrtDiagMat X * Ω * sqrtDiagMat X = P * diagMat σ * Pᵀ ∧
        (∀ j : Fin N, σ j ∈ spectrum ℝ (sqrtDiagMat X * Ω * sqrtDiagMat X)) ∧
        scalarNoncommMatrixMap a Ω X =
          invSqrtDiagMat X * P * diagMat (fun j ↦ f (σ j)) * Pᵀ * sqrtDiagMat X := by
  set M : Matrix (Fin N) (Fin N) ℝ := sqrtDiagMat X * Ω * sqrtDiagMat X
  have hM : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_sqrtDiagMat_mul_mul_sqrtDiagMat hΩ X
  let P : Matrix (Fin N) (Fin N) ℝ := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let σ : Fin N → ℝ := hM.eigenvalues
  have hstar : star P = Pᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hPPt : P * Pᵀ = 1 := hstar ▸ Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hPtP : Pᵀ * P = 1 := hstar ▸ Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hM_diag : M = P * diagMat σ * Pᵀ := by
    have hsp := hM.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hsp
    simpa [P, σ, hstar, diagMat_def] using hsp
  have hpow : ∀ k : ℕ, M ^ k = P * diagMat σ ^ k * Pᵀ := fun k ↦ by
    induction k with
    | zero => simp [hPPt]
    | succ k ih =>
      calc M ^ (k + 1) = (P * diagMat σ ^ k * Pᵀ) * (P * diagMat σ * Pᵀ) := by
            rw [pow_succ, ih, ← hM_diag]
        _ = P * diagMat σ ^ k * (Pᵀ * P) * diagMat σ * Pᵀ := by simp only [Matrix.mul_assoc]
        _ = P * diagMat σ ^ (k + 1) * Pᵀ := by
            rw [hPtP, mul_one, Matrix.mul_assoc P (diagMat σ ^ k) (diagMat σ), ← pow_succ]
  have hdiag_sum : HasSum (fun k : ℕ ↦ a k • diagMat σ ^ k) (diagMat (fun j ↦ f (σ j))) := by
    have hpi := (Pi.hasSum.mpr fun j : Fin N ↦ hf (σ j)).matrix_diagonal
    have hterm : (fun k : ℕ ↦ Matrix.diagonal (fun j : Fin N ↦ a k * σ j ^ k)) =
        fun k : ℕ ↦ a k • diagMat σ ^ k := by
      ext k i j; by_cases hij : i = j <;> simp [diagMat_pow, diagMat_apply, hij]
    simpa [hterm, diagMat_def] using hpi
  let S : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    { toFun := fun D ↦ P * D * Pᵀ, map_add' := fun A B ↦ by rw [mul_add, add_mul]
      map_smul' := fun c A ↦ by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
  have hM_sum : HasSum (fun k : ℕ ↦ a k • M ^ k) (P * diagMat (fun j ↦ f (σ j)) * Pᵀ) := by
    have hS := S.toContinuousLinearMap.hasSum hdiag_sum
    have hterm : (fun k : ℕ ↦ S.toContinuousLinearMap (a k • diagMat σ ^ k)) =
        fun k : ℕ ↦ a k • M ^ k := by
      ext1 k; change P * (a k • diagMat σ ^ k) * Pᵀ = a k • M ^ k
      rw [hpow k, mul_smul_comm, smul_mul_assoc]
    rwa [hterm] at hS
  refine ⟨P, σ, ⟨hPPt, hPtP⟩, hM_diag, hM.eigenvalues_mem_spectrum_real, ?_⟩
  rw [scalarNoncommMatrixMap_eq_similarity a Ω hX hM_sum.summable, hM_sum.tsum_eq]
  simp only [Matrix.mul_assoc]

/-! ### Quartic one-dimensional potential PEDS embedding -/

/-- One-dimensional quartic potential `V(x) = a₀ + a₁ x + (a₂ / 2) x² + (a₃ / 3) x³ + (a₄ / 4) x⁴`.
-/
noncomputable def quarticPotential (a₀ a₁ a₂ a₃ a₄ x : ℝ) : ℝ :=
  a₀ + a₁ * x + (a₂ / 2) * x ^ 2 + (a₃ / 3) * x ^ 3 + (a₄ / 4) * x ^ 4
theorem quarticPotential_def (a₀ a₁ a₂ a₃ a₄ x : ℝ) :
    quarticPotential a₀ a₁ a₂ a₃ a₄ x =
      a₀ + a₁ * x + (a₂ / 2) * x ^ 2 + (a₃ / 3) * x ^ 3 + (a₄ / 4) * x ^ 4 := by rfl

/-- Derivative `V'(x) = a₁ + a₂ x + a₃ x² + a₄ x³` of `quarticPotential`. -/
theorem hasDerivAt_quarticPotential (a₀ a₁ a₂ a₃ a₄ x : ℝ) :
    HasDerivAt (quarticPotential a₀ a₁ a₂ a₃ a₄) (a₁ + a₂ * x + a₃ * x ^ 2 + a₄ * x ^ 3) x :=
  (((by simpa [mul_one] using ((hasDerivAt_id' x).const_mul a₁).const_add a₀ :
        HasDerivAt (fun y : ℝ ↦ a₀ + a₁ * y) a₁ x).add
      (((hasDerivAt_pow 2 x).const_mul (a₂ / 2)).congr_deriv (by ring))).add
      (((hasDerivAt_pow 3 x).const_mul (a₃ / 3)).congr_deriv (by ring))).add
      (((hasDerivAt_pow 4 x).const_mul (a₄ / 4)).congr_deriv (by ring))

/-- Power-series representation of `-V'(x)` for `quarticPotential` with coefficients
`(-a₁, -a₂, -a₃, -a₄, 0, …)`. -/
theorem hasSum_neg_deriv_quarticPotential (a₀ a₁ a₂ a₃ a₄ x : ℝ) :
    HasSum (fun k : ℕ ↦
      (match k with | 0 => -a₁ | 1 => -a₂ | 2 => -a₃ | 3 => -a₄ | _ + 4 => 0) * x ^ k)
      (-deriv (quarticPotential a₀ a₁ a₂ a₃ a₄) x) := by
  rw [(hasDerivAt_quarticPotential a₀ a₁ a₂ a₃ a₄ x).deriv]
  let g : ℕ → ℝ := fun k ↦
    (match k with | 0 => -a₁ | 1 => -a₂ | 2 => -a₃ | 3 => -a₄ | _ + 4 => 0) * x ^ k
  have hg : HasSum g (∑ k ∈ Finset.range 4, g k) := hasSum_sum_of_ne_finset_zero fun k hk ↦ by
    rcases k with _ | _ | _ | _ | k <;> simp_all [g]
  have hsum : ∑ k ∈ Finset.range 4, g k = -(a₁ + a₂ * x + a₃ * x ^ 2 + a₄ * x ^ 3) := by
    simp only [g, Finset.sum_range_succ, Finset.sum_range_zero]; ring
  rwa [hsum] at hg

/-- Explicit uniform mean-field non-commutative PEDS vector field for the quartic potential. -/
theorem quarticPotential_scalarPedsNoncommField_eq {N : ℕ} [NeZero N] (a₁ a₂ a₃ a₄ α : ℝ)
    (X : Fin N → ℝ) :
    scalarPedsNoncommField
        (fun | 0 => -a₁ | 1 => -a₂ | 2 => -a₃ | 3 => -a₄ | _ + 4 => 0)
        (uniformMeanFieldProj N) (standardDecay α (uniformMeanFieldProj N)) (onesVec N) X =
      -((a₁ • 1 + a₂ • (uniformMeanFieldProj N * diagMat X) +
          a₃ • (uniformMeanFieldProj N * diagMat X) ^ 2 +
          a₄ • (uniformMeanFieldProj N * diagMat X) ^ 3) *ᵥ onesVec N) -
        α • ((1 - uniformMeanFieldProj N) *ᵥ X) := by
  set M : Matrix (Fin N) (Fin N) ℝ := uniformMeanFieldProj N * diagMat X
  let c : ℕ → ℝ := fun | 0 => -a₁ | 1 => -a₂ | 2 => -a₃ | 3 => -a₄ | _ + 4 => 0
  have hmap : scalarNoncommMatrixMap c (uniformMeanFieldProj N) X =
      -(a₁ • 1 + a₂ • M + a₃ • M ^ 2 + a₄ • M ^ 3) := by
    rw [scalarNoncommMatrixMap_def, tsum_eq_sum (s := Finset.range 4) fun k hk ↦ by
      rcases k with _ | _ | _ | _ | k <;> simp_all [c]]
    simp only [c, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, M]
    ext i j; simp; ring
  have hproj_pow : ∀ k : ℕ, uniformMeanFieldProj N *ᵥ ((M ^ k) *ᵥ onesVec N) =
      (M ^ k) *ᵥ onesVec N := fun k ↦ by
    rw [pow_uniformMeanFieldProj_mul_diagMat_mulVec_ones, Matrix.mulVec_smul,
      uniformMeanFieldProj_mulVec_ones]
  change scalarPedsNoncommField c (uniformMeanFieldProj N)
    (standardDecay α (uniformMeanFieldProj N)) (onesVec N) X = _
  rw [scalarPedsNoncommField_apply, hmap, Matrix.neg_mulVec, Matrix.mulVec_neg, standardDecay_def,
    neg_smul, ← sub_eq_add_neg]; congr 2
  have h0 := hproj_pow 0; rw [pow_zero] at h0; have h1 := hproj_pow 1; rw [pow_one] at h1
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    h0, h1, hproj_pow 2, hproj_pow 3]

/-! ### Two-dimensional exponential potential and ordering equivalence -/

/-- Two-dimensional exponential potential `V(x, y) = exp(x² / 2 - y² / 2 + y⁴ / 4)`. -/
noncomputable def twoDimExpPotential (x y : ℝ) : ℝ :=
  Real.exp (x ^ 2 / 2 - y ^ 2 / 2 + y ^ 4 / 4)
theorem twoDimExpPotential_def (x y : ℝ) :
    twoDimExpPotential x y = Real.exp (x ^ 2 / 2 - y ^ 2 / 2 + y ^ 4 / 4) := by rfl

/-- Negative `x`-partial derivative `-∂V/∂x = -x V(x, y)` of `twoDimExpPotential`. -/
theorem hasDerivAt_neg_twoDimExpPotential_fst (x y : ℝ) :
    HasDerivAt (fun x' ↦ -twoDimExpPotential x' y) (-x * twoDimExpPotential x y) x :=
  ((((hasDerivAt_pow 2 x).div_const 2).sub_const (y ^ 2 / 2)).add_const
    (y ^ 4 / 4) |>.congr_deriv (by ring)).exp.fun_neg.congr_deriv
      (by rw [twoDimExpPotential_def]; ring)

/-- Negative `y`-partial derivative `-∂V/∂y = (y - y³) V(x, y)` of `twoDimExpPotential`. -/
theorem hasDerivAt_neg_twoDimExpPotential_snd (x y : ℝ) :
    HasDerivAt (fun y' ↦ -twoDimExpPotential x y') ((y - y ^ 3) * twoDimExpPotential x y) y := by
  have hy2 : HasDerivAt (fun y' : ℝ ↦ x ^ 2 / 2 - y' ^ 2 / 2) (-y) y :=
    (((hasDerivAt_pow 2 y).div_const 2).const_sub (x ^ 2 / 2)).congr_deriv (by ring)
  have hy4 : HasDerivAt (fun y' : ℝ ↦ y' ^ 4 / 4) (y ^ 3) y :=
    ((hasDerivAt_pow 4 y).div_const 4).congr_deriv (by ring)
  exact (hy2.add hy4).exp.fun_neg.congr_deriv
    (by simp only [Pi.add_apply, twoDimExpPotential_def]; ring)

/-- Concrete witness at `(x, y) = (0, 1/2)` showing `-∂V/∂y ≠ -(y - y³) V(x, y)`. -/
theorem neg_deriv_twoDimExpPotential_snd_ne_claimed :
    deriv (fun y' ↦ -twoDimExpPotential 0 y') (2⁻¹) ≠
      -(2⁻¹ - (2⁻¹ : ℝ) ^ 3) * twoDimExpPotential 0 (2⁻¹) := by
  rw [(hasDerivAt_neg_twoDimExpPotential_snd 0 (2⁻¹)).deriv]; intro h
  have hc := mul_right_cancel₀ (Real.exp_pos _).ne' h; norm_num at hc

/-- Critical-point characterization of `twoDimExpPotential`: `-∇V(x, y) = 0` iff `x = 0` and
`y ∈ {0, 1, -1}`. -/
theorem twoDimExpPotential_critical_iff (x y : ℝ) :
    (-x * twoDimExpPotential x y = 0 ∧ (y - y ^ 3) * twoDimExpPotential x y = 0) ↔
      (x = 0 ∧ (y = 0 ∨ y = 1 ∨ y = -1)) := by
  have hexp : twoDimExpPotential x y ≠ 0 := (Real.exp_pos _).ne'
  rw [mul_eq_zero, mul_eq_zero, or_iff_left hexp, or_iff_left hexp, neg_eq_zero]
  refine and_congr_right fun _ ↦ ?_
  have hfac : y - y ^ 3 = -y * (y - 1) * (y + 1) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero, neg_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]; tauto

/-- Global minimum value `exp(-1 / 4)` of `twoDimExpPotential`, attained uniquely at `(0, ±1)`. -/
theorem twoDimExpPotential_global_minima :
    twoDimExpPotential 0 1 = Real.exp (-1 / 4) ∧ twoDimExpPotential 0 (-1) = Real.exp (-1 / 4) ∧
      (∀ x y : ℝ, Real.exp (-1 / 4) ≤ twoDimExpPotential x y) ∧
      (∀ x y : ℝ, twoDimExpPotential x y = Real.exp (-1 / 4) ↔ x = 0 ∧ (y = 1 ∨ y = -1)) := by
  refine ⟨by rw [twoDimExpPotential_def]; congr 1; norm_num,
    by rw [twoDimExpPotential_def]; congr 1; norm_num, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [twoDimExpPotential_def, Real.exp_le_exp]
    have hsq : 0 ≤ x ^ 2 / 2 + (y ^ 2 - 1) ^ 2 / 4 := by positivity
    linarith
  · rw [twoDimExpPotential_def, Real.exp_eq_exp]; refine ⟨fun h ↦ ?_, ?_⟩
    · have hx2 := sq_nonneg x; have hy2 := sq_nonneg (y ^ 2 - 1)
      exact ⟨sq_eq_zero_iff.mp (by linarith),
        sq_eq_one_iff.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))⟩
    · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num

/-- If `A *ᵥ v = μ • v`, then `NormedSpace.exp A *ᵥ v = Real.exp μ • v`. -/
theorem exp_mulVec_of_mulVec_eq_smul {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {v : Fin N → ℝ}
    {μ : ℝ} (hA : A *ᵥ v = μ • v) : NormedSpace.exp A *ᵥ v = Real.exp μ • v := by
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = (μ ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  open scoped Norms.Operator in
  have hexpA := hasSum_mulVec (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A) v
  have hterm : (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • A ^ k) *ᵥ v) =
      fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * μ ^ k) • v := by
    ext1 k; rw [Matrix.smul_mulVec, hpow k, smul_smul]
  rw [hterm] at hexpA
  have hexpμ : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * μ ^ k) (Real.exp μ) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) μ
  exact hexpA.unique (hexpμ.smul_const v)

/-- Common-eigenvector matrix exponential identity: `exp(A + B) v = (exp A * exp B) v`. -/
theorem exp_add_mulVec_eq_exp_mul_exp_mulVec {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    {v : Fin N → ℝ} {lam mu : ℝ} (hA : A *ᵥ v = lam • v) (hB : B *ᵥ v = mu • v) :
    NormedSpace.exp (A + B) *ᵥ v = Real.exp (lam + mu) • v ∧
      (NormedSpace.exp A * NormedSpace.exp B) *ᵥ v = Real.exp (lam + mu) • v ∧
      NormedSpace.exp (A + B) *ᵥ v = (NormedSpace.exp A * NormedSpace.exp B) *ᵥ v := by
  have h1 := exp_mulVec_of_mulVec_eq_smul (by rw [Matrix.add_mulVec, hA, hB, add_smul] :
    (A + B) *ᵥ v = (lam + mu) • v)
  have h2 : (NormedSpace.exp A * NormedSpace.exp B) *ᵥ v = Real.exp (lam + mu) • v := by
    rw [← Matrix.mulVec_mulVec, exp_mulVec_of_mulVec_eq_smul hB, Matrix.mulVec_smul,
      exp_mulVec_of_mulVec_eq_smul hA, smul_smul, mul_comm, ← Real.exp_add]
  exact ⟨h1, h2, h1.trans h2.symm⟩

private lemma scalarNoncommMatrixMap_uniformMeanFieldProj_mulVec_ones {N : ℕ}
    (a : ℕ → ℝ) (X : Fin N → ℝ) :
    scalarNoncommMatrixMap a (uniformMeanFieldProj N) X *ᵥ onesVec N =
      (∑' k : ℕ, a k * meanVal X ^ k) • onesVec N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact Subsingleton.elim _ _
  have : NeZero N := ⟨hN_pos.ne'⟩
  set M : Matrix (Fin N) (Fin N) ℝ := uniformMeanFieldProj N * diagMat X
  let g : ℕ → Matrix (Fin N) (Fin N) ℝ := fun k ↦ a k • M ^ k
  have hg_succ : ∀ k, g (k + 1) = (a (k + 1) * meanVal X ^ k) • M := fun k ↦ by
    simp only [g, M, pow_succ_uniformMeanFieldProj_mul_diagMat, smul_smul]
  by_cases hs : Summable (fun k : ℕ ↦ a (k + 1) * meanVal X ^ k)
  · have hg_sum : Summable g := (summable_nat_add_iff 1).mp
      (by simpa only [hg_succ] using hs.smul_const M)
    have hsc_sum : Summable (fun k : ℕ ↦ a k * meanVal X ^ k) := (summable_nat_add_iff 1).mp
      (by simpa only [pow_succ, ← mul_assoc] using hs.mul_right (meanVal X))
    have hm := hasSum_mulVec hg_sum.hasSum (onesVec N); rw [← scalarNoncommMatrixMap_def] at hm
    have hterm : (fun k : ℕ ↦ g k *ᵥ onesVec N) = fun k ↦ (a k * meanVal X ^ k) • onesVec N := by
      ext1 k; simp only [g, M, Matrix.smul_mulVec,
        pow_uniformMeanFieldProj_mul_diagMat_mulVec_ones, smul_smul]
    rw [hterm] at hm; exact hm.unique (hsc_sum.hasSum.smul_const (onesVec N))
  · have hmX : meanVal X ≠ 0 := fun hm0 ↦ hs <|
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        rw [Finset.mem_singleton] at hk; rw [hm0, zero_pow hk, mul_zero]
    have hM_ne : M ≠ 0 := fun hM0 ↦ by
      have h1 := pow_uniformMeanFieldProj_mul_diagMat_mulVec_ones X 1
      rw [pow_one, pow_one, show uniformMeanFieldProj N * diagMat X = M from rfl, hM0,
        Matrix.zero_mulVec] at h1
      exact hmX ((smul_eq_zero.mp h1.symm).resolve_right onesVec_ne_zero)
    have hnot_g : ¬ Summable g := fun hg_sum ↦ hs <| by
      have hg1 : Summable (fun k ↦ g (k + 1)) := (summable_nat_add_iff 1).mpr hg_sum
      simp_rw [hg_succ] at hg1
      obtain ⟨i₀, hrow⟩ := Function.ne_iff.mp hM_ne; obtain ⟨j₀, hij₀⟩ := Function.ne_iff.mp hrow
      let φ_lin : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun A ↦ A i₀ j₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      convert (φ_lin.toContinuousLinearMap.summable hg1).mul_right (M i₀ j₀)⁻¹ using 1
      ext1 k; change _ = (a (k + 1) * meanVal X ^ k) * M i₀ j₀ * _
      rw [mul_inv_cancel_right₀ hij₀]
    have hnot_sc : ¬ Summable (fun k : ℕ ↦ a k * meanVal X ^ k) := fun hsc ↦ hs <| by
      convert ((summable_nat_add_iff 1).mpr hsc).mul_right (meanVal X)⁻¹ using 1
      ext1 k; rw [pow_succ, mul_assoc, mul_inv_cancel_right₀ hmX]
    rw [scalarNoncommMatrixMap_def, tsum_eq_zero_of_not_summable hnot_g, Matrix.zero_mulVec,
      tsum_eq_zero_of_not_summable hnot_sc, zero_smul]

/-- Matrix-exponential factorization on `onesVec N` for two `scalarNoncommMatrixMap` matrices. -/
theorem exp_add_scalarNoncommMatrixMap_mulVec_ones {N : ℕ} (a c : ℕ → ℝ) (X Y : Fin N → ℝ) :
    NormedSpace.exp (scalarNoncommMatrixMap a (uniformMeanFieldProj N) X +
        scalarNoncommMatrixMap c (uniformMeanFieldProj N) Y) *ᵥ onesVec N =
      (NormedSpace.exp (scalarNoncommMatrixMap a (uniformMeanFieldProj N) X) *
        NormedSpace.exp (scalarNoncommMatrixMap c (uniformMeanFieldProj N) Y)) *ᵥ onesVec N :=
  (exp_add_mulVec_eq_exp_mul_exp_mulVec
    (scalarNoncommMatrixMap_uniformMeanFieldProj_mulVec_ones a X)
    (scalarNoncommMatrixMap_uniformMeanFieldProj_mulVec_ones c Y)).2.2

/-- First ordering prescription `V₁(X, Y)` for the two-dimensional exponential potential. -/
noncomputable def twoDimPotentialMatV1 {N : ℕ} (X Y : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  NormedSpace.exp ((2⁻¹ : ℝ) • (uniformMeanFieldProj N * diagMat X) ^ 2 +
    (uniformMeanFieldProj N * diagMat Y) ^ 2 *
      ((2⁻¹ : ℝ) • 1 - (4⁻¹ : ℝ) • (uniformMeanFieldProj N * diagMat Y) ^ 2))

theorem twoDimPotentialMatV1_def {N : ℕ} (X Y : Fin N → ℝ) :
    twoDimPotentialMatV1 X Y = NormedSpace.exp ((2⁻¹ : ℝ) •
      (uniformMeanFieldProj N * diagMat X) ^ 2 + (uniformMeanFieldProj N * diagMat Y) ^ 2 *
        ((2⁻¹ : ℝ) • 1 - (4⁻¹ : ℝ) • (uniformMeanFieldProj N * diagMat Y) ^ 2)) := by rfl

/-- Second ordering prescription `V₂(X, Y)` for the two-dimensional exponential potential. -/
noncomputable def twoDimPotentialMatV2 {N : ℕ} (X Y : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  NormedSpace.exp ((2⁻¹ : ℝ) • (uniformMeanFieldProj N * diagMat X) ^ 2) *
    NormedSpace.exp ((uniformMeanFieldProj N * diagMat Y) ^ 2 *
      ((2⁻¹ : ℝ) • 1 - (4⁻¹ : ℝ) • (uniformMeanFieldProj N * diagMat Y) ^ 2))

theorem twoDimPotentialMatV2_def {N : ℕ} (X Y : Fin N → ℝ) :
    twoDimPotentialMatV2 X Y = NormedSpace.exp ((2⁻¹ : ℝ) •
      (uniformMeanFieldProj N * diagMat X) ^ 2) * NormedSpace.exp
        ((uniformMeanFieldProj N * diagMat Y) ^ 2 *
          ((2⁻¹ : ℝ) • 1 - (4⁻¹ : ℝ) • (uniformMeanFieldProj N * diagMat Y) ^ 2)) := by rfl

/-- Ordering equivalence of `V₁` and `V₂` for the two-dimensional exponential potential PEDS. -/
theorem twoDimPotential_peds_ordering_equiv {N : ℕ} (X Y : Fin N → ℝ) :
    twoDimPotentialMatV1 X Y *ᵥ onesVec N = twoDimPotentialMatV2 X Y *ᵥ onesVec N ∧
    (uniformMeanFieldProj N * (-(uniformMeanFieldProj N * diagMat X) *
        twoDimPotentialMatV1 X Y)) *ᵥ onesVec N =
      (uniformMeanFieldProj N * (-(uniformMeanFieldProj N * diagMat X) *
        twoDimPotentialMatV2 X Y)) *ᵥ onesVec N ∧
    (uniformMeanFieldProj N * (-(uniformMeanFieldProj N * diagMat Y) *
        (1 - (uniformMeanFieldProj N * diagMat Y) ^ 2) * twoDimPotentialMatV1 X Y)) *ᵥ
        onesVec N =
      (uniformMeanFieldProj N * (-(uniformMeanFieldProj N * diagMat Y) *
        (1 - (uniformMeanFieldProj N * diagMat Y) ^ 2) * twoDimPotentialMatV2 X Y)) *ᵥ
        onesVec N := by
  have hA : ((2⁻¹ : ℝ) • (uniformMeanFieldProj N * diagMat X) ^ 2) *ᵥ onesVec N =
      ((2⁻¹ : ℝ) * meanVal X ^ 2) • onesVec N := by
    rw [Matrix.smul_mulVec, pow_uniformMeanFieldProj_mul_diagMat_mulVec_ones, smul_smul]
  have hB : ((uniformMeanFieldProj N * diagMat Y) ^ 2 *
        ((2⁻¹ : ℝ) • 1 - (4⁻¹ : ℝ) • (uniformMeanFieldProj N * diagMat Y) ^ 2)) *ᵥ onesVec N =
      (meanVal Y ^ 2 * ((2⁻¹ : ℝ) - (4⁻¹ : ℝ) * meanVal Y ^ 2)) • onesVec N := by
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, pow_uniformMeanFieldProj_mul_diagMat_mulVec_ones, smul_smul,
      ← sub_smul, Matrix.mulVec_smul, pow_uniformMeanFieldProj_mul_diagMat_mulVec_ones,
      smul_smul, mul_comm]
  have hV : twoDimPotentialMatV1 X Y *ᵥ onesVec N = twoDimPotentialMatV2 X Y *ᵥ onesVec N := by
    rw [twoDimPotentialMatV1_def, twoDimPotentialMatV2_def]
    exact (exp_add_mulVec_eq_exp_mul_exp_mulVec hA hB).2.2
  exact ⟨hV, by simp only [← Matrix.mulVec_mulVec, hV], by simp only [← Matrix.mulVec_mulVec, hV]⟩

/-- Concrete `2 × 2` witness showing `Ω₁ * diagMat X` and `Ω₁ * diagMat Y` need not commute. -/
theorem not_commute_uniformMeanFieldProj_mul_diagMat_fin_two :
    ¬ Commute (uniformMeanFieldProj 2 * diagMat (![1, 0] : Fin 2 → ℝ))
      (uniformMeanFieldProj 2 * diagMat (![0, 1] : Fin 2 → ℝ)) := by
  intro hcomm
  have h1 : (uniformMeanFieldProj 2 * diagMat (![1, 0] : Fin 2 → ℝ)) *
      (uniformMeanFieldProj 2 * diagMat (![0, 1] : Fin 2 → ℝ)) =
      meanVal (![1, 0] : Fin 2 → ℝ) •
        (uniformMeanFieldProj 2 * diagMat (![0, 1] : Fin 2 → ℝ)) := by
    rw [← Matrix.mul_assoc, uniformMeanFieldProj_mul_diagMat_mul_self, smul_mul_assoc]
  have h2 : (uniformMeanFieldProj 2 * diagMat (![0, 1] : Fin 2 → ℝ)) *
      (uniformMeanFieldProj 2 * diagMat (![1, 0] : Fin 2 → ℝ)) =
      meanVal (![0, 1] : Fin 2 → ℝ) •
        (uniformMeanFieldProj 2 * diagMat (![1, 0] : Fin 2 → ℝ)) := by
    rw [← Matrix.mul_assoc, uniformMeanFieldProj_mul_diagMat_mul_self, smul_mul_assoc]
  have heq := congr_fun (congr_fun hcomm.eq 0) 0
  rw [h1, h2, Matrix.smul_apply, Matrix.smul_apply, uniformMeanFieldProj_mul_diagMat_apply,
    uniformMeanFieldProj_mul_diagMat_apply, meanVal_def, meanVal_def, Fin.sum_univ_two] at heq
  norm_num at heq

/-! ### Dissipative single-particle Hamiltonian PEDS -/

/-- Dissipative single-particle Hamiltonian PEDS vector field on `(Fin N → ℝ) × (Fin N → ℝ)`. -/
noncomputable def dissipativeHamiltonianPedsField {N : ℕ} (m_mass χ α_x α_p : ℝ)
    (F : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (XP : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (m_mass⁻¹ • ((uniformMeanFieldProj N * diagMat XP.2) *ᵥ onesVec N) +
      standardDecay α_x (uniformMeanFieldProj N) XP.1,
    uniformMeanFieldProj N *ᵥ ((F XP.1 - (χ / m_mass) • diagMat XP.2) *ᵥ onesVec N) +
      standardDecay α_p (uniformMeanFieldProj N) XP.2)

theorem dissipativeHamiltonianPedsField_def {N : ℕ} (m_mass χ α_x α_p : ℝ)
    (F : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (X P : Fin N → ℝ) :
    dissipativeHamiltonianPedsField m_mass χ α_x α_p F (X, P) =
      (m_mass⁻¹ • ((uniformMeanFieldProj N * diagMat P) *ᵥ onesVec N) +
          standardDecay α_x (uniformMeanFieldProj N) X,
        uniformMeanFieldProj N *ᵥ ((F X - (χ / m_mass) • diagMat P) *ᵥ onesVec N) +
          standardDecay α_p (uniformMeanFieldProj N) P) := by rfl

/-- Equilibrium characterization of `dissipativeHamiltonianPedsField`: `(X, P)` is an equilibrium
iff `P = 0` and `X = xStar • onesVec N` for a force equilibrium `f xStar = 0`. -/
theorem dissipativeHamiltonianPedsField_eq_zero_iff {N : ℕ} [NeZero N] {m_mass χ α_x α_p : ℝ}
    (hm : m_mass ≠ 0) (hαx : α_x ≠ 0) (hαp : α_p ≠ 0)
    {F : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {f : ℝ → ℝ}
    (hF : ∀ x : ℝ, uniformMeanFieldProj N *ᵥ (F (x • onesVec N) *ᵥ onesVec N) = f x • onesVec N)
    (X P : Fin N → ℝ) :
    dissipativeHamiltonianPedsField m_mass χ α_x α_p F (X, P) = 0 ↔
      P = 0 ∧ ∃ xStar : ℝ, X = xStar • onesVec N ∧ f xStar = 0 := by
  simp only [dissipativeHamiltonianPedsField_def, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  have hP_proj : (uniformMeanFieldProj N * diagMat P) *ᵥ onesVec N = meanVal P • onesVec N := by
    rw [← Matrix.mulVec_mulVec, diagMat_mulVec_ones, uniformMeanFieldProj_mulVec]
  have hΩ : IsIdempotentElem (uniformMeanFieldProj N) := isIdempotentElem_uniformMeanFieldProj N
  constructor
  · rintro ⟨h1, h2⟩
    have h1_proj := congr_arg (uniformMeanFieldProj N *ᵥ ·) h1
    rw [Matrix.mulVec_add, hP_proj, Matrix.mulVec_smul, Matrix.mulVec_smul,
      uniformMeanFieldProj_mulVec_ones, mulVec_standardDecay_of_isIdempotentElem α_x hΩ X,
      add_zero, Matrix.mulVec_zero, smul_smul] at h1_proj
    have hmP : meanVal P = 0 :=
      (mul_eq_zero.mp ((smul_eq_zero.mp h1_proj).resolve_right onesVec_ne_zero)).resolve_left
        (inv_ne_zero hm)
    rw [hP_proj, hmP, zero_smul, smul_zero, zero_add, standardDecay_def, smul_eq_zero,
      neg_eq_zero] at h1
    have hX : X = meanVal X • onesVec N :=
      sub_eq_zero.mp (one_sub_uniformMeanFieldProj_mulVec X ▸ h1.resolve_left hαx)
    have h2_proj := congr_arg (uniformMeanFieldProj N *ᵥ ·) h2
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hΩ.eq,
      mulVec_standardDecay_of_isIdempotentElem α_p hΩ P, add_zero, Matrix.mulVec_zero] at h2_proj
    rw [h2_proj, zero_add, standardDecay_def, smul_eq_zero, neg_eq_zero] at h2
    have hP0 : P = 0 := by
      have hp := h2.resolve_left hαp
      rwa [one_sub_uniformMeanFieldProj_mulVec, hmP, zero_smul, sub_zero] at hp
    rw [hP0, diagMat_zero, smul_zero, sub_zero, hX, hF (meanVal X), smul_eq_zero] at h2_proj
    exact ⟨hP0, meanVal X, hX, h2_proj.resolve_right onesVec_ne_zero⟩
  · rintro ⟨rfl, xStar, rfl, hf0⟩
    exact ⟨by rw [diagMat_zero, mul_zero, Matrix.zero_mulVec, smul_zero, zero_add,
      standardDecay_def, Matrix.mulVec_smul, one_sub_uniformMeanFieldProj_mulVec_ones, smul_zero,
      smul_zero], by rw [diagMat_zero, smul_zero, sub_zero, hF xStar, hf0, zero_smul, zero_add,
      standardDecay_def, Matrix.mulVec_zero, smul_zero]⟩

/-- Equilibrium characterization of `dissipativeHamiltonianPedsField` for the standard
non-commutative matrix map `scalarNoncommMatrixMap a (uniformMeanFieldProj N)`. -/
theorem dissipativeHamiltonianPedsField_scalarNoncomm_eq_zero_iff {N : ℕ} [NeZero N]
    {m_mass χ α_x α_p : ℝ} (hm : m_mass ≠ 0) (hαx : α_x ≠ 0) (hαp : α_p ≠ 0)
    {a : ℕ → ℝ} {f : ℝ → ℝ} (hf : ∀ x : ℝ, HasSum (fun k : ℕ ↦ a k * x ^ k) (f x))
    (X P : Fin N → ℝ) :
    dissipativeHamiltonianPedsField m_mass χ α_x α_p
        (scalarNoncommMatrixMap a (uniformMeanFieldProj N)) (X, P) = 0 ↔
      P = 0 ∧ ∃ xStar : ℝ, X = xStar • onesVec N ∧ f xStar = 0 :=
  dissipativeHamiltonianPedsField_eq_zero_iff hm hαx hαp (fun x ↦ by
    rw [scalarNoncommMatrixMap_uniformMeanFieldProj_mulVec_ones, meanVal_smul_ones,
      (hf x).tsum_eq, Matrix.mulVec_smul, uniformMeanFieldProj_mulVec_ones]) X P

/-! ### Least-squares projector, single-memristor potential, and coupled memristor network -/

/-- Idempotency of the least-squares projection matrix `Bᵀ * M_inv * B` when
`(B * Bᵀ) * M_inv = 1`. -/
theorem isIdempotentElem_transpose_mul_inv_mul {K N : ℕ} {B : Matrix (Fin K) (Fin N) ℝ}
    {M_inv : Matrix (Fin K) (Fin K) ℝ} (hinv : (B * Bᵀ) * M_inv = 1) :
    IsIdempotentElem (Bᵀ * M_inv * B) := by
  change (Bᵀ * M_inv * B) * (Bᵀ * M_inv * B) = Bᵀ * M_inv * B
  calc (Bᵀ * M_inv * B) * (Bᵀ * M_inv * B)
      = Bᵀ * M_inv * ((B * Bᵀ) * M_inv) * B := by simp only [Matrix.mul_assoc]
    _ = Bᵀ * M_inv * B := by rw [hinv, Matrix.mul_one]

/-- Symmetry of `Bᵀ * M_inv * B` when `M_inv` is symmetric. -/
theorem isSymm_transpose_mul_inv_mul {K N : ℕ} (B : Matrix (Fin K) (Fin N) ℝ)
    {M_inv : Matrix (Fin K) (Fin K) ℝ} (hSymm : M_inv.IsSymm) :
    (Bᵀ * M_inv * B).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hSymm.eq, Matrix.mul_assoc]

/-- Effective potential `V(x, s) = x² / 2 + (s / χ) log(1 - χ x)` of a single volatile memristor. -/
noncomputable def memristorPotential (s χ x : ℝ) : ℝ :=
  x ^ 2 / 2 + (s / χ) * Real.log (1 - χ * x)

theorem memristorPotential_def (s χ x : ℝ) :
    memristorPotential s χ x = x ^ 2 / 2 + (s / χ) * Real.log (1 - χ * x) := by rfl

/-- Derivative `∂V/∂x = x - s (1 - χ x)⁻¹` of `memristorPotential` on `1 - χ x > 0` (`χ ≠ 0`). -/
theorem hasDerivAt_memristorPotential (s : ℝ) {χ x : ℝ} (hχ : χ ≠ 0) (hdom : 0 < 1 - χ * x) :
    HasDerivAt (memristorPotential s χ) (x - s * (1 - χ * x)⁻¹) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
    ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 - χ * y) (-χ) x :=
    (((hasDerivAt_id' x).const_mul χ).const_sub 1).congr_deriv (by ring)
  have hlog : HasDerivAt (fun y : ℝ ↦ (s / χ) * Real.log (1 - χ * y))
      (-(s * (1 - χ * x)⁻¹)) x :=
    ((hlin.log hdom.ne').const_mul (s / χ)).congr_deriv (by field_simp [hχ])
  exact (hsq.add hlog).congr_deriv (by ring)

/-- Gradient-flow identity `-α ∂V(x, S / (α β))/∂x = (S / β) (1 - χ x)⁻¹ - α x` for a single
memristor (`χ ≠ 0`, `α ≠ 0`, `β ≠ 0`, `0 < 1 - χ x`). -/
theorem hasDerivAt_neg_mul_memristorPotential (S : ℝ) {α β χ x : ℝ} (hχ : χ ≠ 0) (hα : α ≠ 0)
    (hβ : β ≠ 0) (hdom : 0 < 1 - χ * x) :
    HasDerivAt (fun y ↦ -α * memristorPotential (S / (α * β)) χ y)
      ((S / β) * (1 - χ * x)⁻¹ - α * x) x := by
  refine ((hasDerivAt_memristorPotential (S / (α * β)) hχ hdom).const_mul (-α)).congr_deriv ?_
  have hne : 1 - χ * x ≠ 0 := hdom.ne'
  field_simp [hα, hβ, hne]
  ring

/-- For idempotent `Ω` and `(1 - χ • (Ω * diagMat x)) * R_inv = 1`, `Ω *ᵥ (R_inv *ᵥ (Ω *ᵥ S)) =
R_inv *ᵥ (Ω *ᵥ S)`. -/
theorem mulVec_resolvent_mulVec_eq_self_of_isIdempotentElem {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) {χ : ℝ} {x S : Fin N → ℝ} {R_inv : Matrix (Fin N) (Fin N) ℝ}
    (hR : (1 - χ • (Ω * diagMat x)) * R_inv = 1) :
    Ω *ᵥ (R_inv *ᵥ (Ω *ᵥ S)) = R_inv *ᵥ (Ω *ᵥ S) := by
  let u : Fin N → ℝ := R_inv *ᵥ (Ω *ᵥ S)
  have hu : (1 - χ • (Ω * diagMat x)) *ᵥ u = Ω *ᵥ S := by
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_smul, sub_eq_iff_eq_add] at hu
  have hu' : u = Ω *ᵥ (S + χ • (diagMat x *ᵥ u)) := by
    conv_lhs => rw [hu]
    rw [Matrix.mulVec_add, add_comm]
  change Ω *ᵥ u = u; conv_lhs => rw [hu']
  rw [Matrix.mulVec_mulVec, hΩ.eq, ← hu']

/-- Exact PEDS representation of the coupled memristor network ODE. -/
theorem memristor_network_peds_eq {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (α β χ : ℝ) (x S : Fin N → ℝ) {R_inv : Matrix (Fin N) (Fin N) ℝ}
    (hR : (1 - χ • (Ω * diagMat x)) * R_inv = 1) :
    β⁻¹ • (R_inv *ᵥ (Ω *ᵥ S)) - α • x =
      Ω *ᵥ (β⁻¹ • (R_inv *ᵥ (Ω *ᵥ S)) - α • x) + standardDecay α Ω x := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    mulVec_resolvent_mulVec_eq_self_of_isIdempotentElem hΩ hR, standardDecay_def,
    Matrix.sub_mulVec, Matrix.one_mulVec, neg_smul, smul_sub]
  abel

/-- Nonsingular-inverse specialization of `memristor_network_peds_eq`. -/
theorem memristor_network_peds_nonsing_inv_eq {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (α β χ : ℝ) (x S : Fin N → ℝ)
    (hunit : IsUnit (1 - χ • (Ω * diagMat x))) :
    β⁻¹ • ((1 - χ • (Ω * diagMat x))⁻¹ *ᵥ (Ω *ᵥ S)) - α • x =
      Ω *ᵥ (β⁻¹ • ((1 - χ • (Ω * diagMat x))⁻¹ *ᵥ (Ω *ᵥ S)) - α • x) + standardDecay α Ω x :=
  memristor_network_peds_eq hΩ α β χ x S
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit))

end Papers.arxiv_2201_02355
