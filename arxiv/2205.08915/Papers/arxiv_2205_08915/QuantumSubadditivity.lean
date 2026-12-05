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

public import Papers.arxiv_2205_08915.ClassicalCatalysis
public import Papers.arxiv_2205_08915.UhlmannMajorization

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Strict Schur-Concavity, Entropy and Rank Subadditivity, and Unitary Cancellation

This module formalizes quantum strict Schur-concavity, bipartite and multipartite entropy and rank
subadditivity with tensor-product equality characterizations, quantum mutual information, catalyst
and tensor-power unitary cancellation, and the necessary conditions for multi-copy marginal
majorization and exact catalytic state transitions from Henrik Wilming, *"Correlations in
typicality and an affirmative solution to the exact catalytic entropy conjecture"*,
`arXiv:2205.08915v1`.

## Main declarations

* `Papers.arxiv_2205_08915.isProbDist_eigenvalues_of_posSemidef_trace_one`,
  `Papers.arxiv_2205_08915.vonNeumannEntropyTwo_eq_shannonEntropyBase2_eigenvalues`,
  `Papers.arxiv_2205_08915.rank_eq_vecRank_eigenvalues`,
  `Papers.arxiv_2205_08915.QuantumMajorizes.vonNeumannEntropyTwo_eq_iff`,
  `Papers.arxiv_2205_08915.QuantumMajorizes.vonNeumannEntropyTwo_lt_of_not_unitarilyEquiv`,
  `Papers.arxiv_2205_08915.QuantumMajorizes.rank_le`,
  `Papers.arxiv_2205_08915.QuantumMajorizes.hartleyEntropyBase2_le`
* `Papers.arxiv_2205_08915.vonNeumannEntropyTwo_subadditive_marginal`,
  `Papers.arxiv_2205_08915.vonNeumannEntropyTwo_eq_sum_marginal_iff`,
  `Papers.arxiv_2205_08915.vonNeumannEntropyTwo_subadditive_bipartite`,
  `Papers.arxiv_2205_08915.vonNeumannEntropyTwo_eq_add_partialTraces_iff`,
  `Papers.arxiv_2205_08915.quantumMutualInfoTwo_catalyst_unitary`
* `Papers.arxiv_2205_08915.rank_le_prod_marginal_of_posSemidef`,
  `Papers.arxiv_2205_08915.rank_le_mul_partialTraces_of_posSemidef`,
  `Papers.arxiv_2205_08915.UnitarilyEquiv.of_kronecker_right`,
  `Papers.arxiv_2205_08915.UnitarilyEquiv.of_tensorPower`,
  `Papers.arxiv_2205_08915.vonNeumannEntropyTwo_lt_and_rank_le_of_marginal_quantumMajorizes`,
  `Papers.arxiv_2205_08915.vonNeumannEntropyTwo_lt_and_rank_le_of_catalyst_unitary`

## Source correspondence

Read against `exact_solution_cec.tex` (`arXiv:2205.08915v1`):
* Lines 170–188 (Lemma 1 `\label{lemma:main}`, catalytic unitary marginals, eigenvalue
  characterization): `isProbDist_eigenvalues_of_posSemidef_trace_one`,
  `rank_eq_vecRank_eigenvalues`, `vonNeumannEntropyTwo_eq_shannonEntropyBase2_eigenvalues`,
  `vonNeumannEntropyTwo_lt_and_rank_le_of_catalyst_unitary`.
* Line 220 (catalyst-system mutual information, using canonical `Matrix.quantumMutualInfoTwo`):
  `quantumMutualInfoTwo_catalyst_unitary`.
* Lines 311–321 (`\label{eq:mutual_info}`, strict Schur-concavity, subadditivity and product
  equality characterization, unitary cancellation, and Hartley entropy subadditivity):
  `QuantumMajorizes.vonNeumannEntropyTwo_eq_iff`, `QuantumMajorizes.rank_le`,
  `vonNeumannEntropyTwo_subadditive_marginal`, `vonNeumannEntropyTwo_eq_sum_marginal_iff`,
  `vonNeumannEntropyTwo_eq_add_partialTraces_iff`, `rank_le_prod_marginal_of_posSemidef`,
  `hartleyEntropyBase2_le_mul_of_marginal_eq`, `UnitarilyEquiv.of_kronecker_right`,
  `UnitarilyEquiv.of_tensorPower`,
  `vonNeumannEntropyTwo_lt_and_rank_le_of_marginal_quantumMajorizes`.

## Formalization Notes

None.
-/

public section
noncomputable section

universe u₁ u₂

open Finset Function InformationTheory Matrix ProbabilityTheory
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2205_08915

/-! ### 1. Eigenvalue bridges, quantum strict Schur-concavity, and rank monotonicity -/

section EigenvalueBridges
variable {d : Type*} [Fintype d] [DecidableEq d]
/-- The eigenvalues of a density matrix form a probability distribution. -/
theorem isProbDist_eigenvalues_of_posSemidef_trace_one {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) : IsProbDist hρ.isHermitian.eigenvalues := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ hρ.posSemidef.eigenvalues_nonneg i, ?_⟩
  have htr := hρ.re_trace
  rwa [hρ.isHermitian.trace_eq_sum_eigenvalues, map_sum,
    Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _] at htr
/-- The base-2 von Neumann entropy of a Hermitian matrix equals the base-2 Shannon entropy of its
eigenvalue tuple. -/
theorem vonNeumannEntropyTwo_eq_shannonEntropyBase2_eigenvalues {ρ : Matrix d d ℂ}
    (hρ : ρ.IsHermitian) : ρ.vonNeumannEntropyTwo = shannonEntropyBase2 hρ.eigenvalues := by
  rw [Matrix.vonNeumannEntropyTwo_def, shannonEntropyBase2_eq_sum_negMulLog,
    hρ.vonNeumannEntropy_eq_sum_negMulLog, div_eq_inv_mul]
private lemma rank_unitary_mul (U : Matrix.unitaryGroup d ℂ) (X : Matrix d d ℂ) :
    (U.1 * X).rank = X.rank :=
  le_antisymm (Matrix.rank_mul_le_right U.1 X) <| by
    simpa only [← Matrix.mul_assoc, Unitary.star_mul_self_of_mem U.2, Matrix.one_mul] using
      Matrix.rank_mul_le_right (star U.1) (U.1 * X)
private lemma rank_mul_unitary (X : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ) :
    (X * U.1).rank = X.rank :=
  le_antisymm (Matrix.rank_mul_le_left X U.1) <| by
    simpa only [Matrix.mul_assoc, Unitary.mul_star_self_of_mem U.2, Matrix.mul_one] using
      Matrix.rank_mul_le_left (X * U.1) (star U.1)
/-- Unitary equivalence preserves matrix rank. -/
theorem UnitarilyEquiv.rank_eq {ρ σ : Matrix d d ℂ} (h : UnitarilyEquiv ρ σ) :
    σ.rank = ρ.rank := by
  rw [unitarilyEquiv_def] at h
  rcases h with ⟨U, rfl⟩
  change ((U.1 * ρ) * (star U : Matrix.unitaryGroup d ℂ).1).rank = ρ.rank
  rw [rank_mul_unitary (U.1 * ρ) (star U), rank_unitary_mul U ρ]
private theorem unitarilyEquiv_diagonal_eigenvalues {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    UnitarilyEquiv (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hρ.eigenvalues)) ρ := by
  rw [unitarilyEquiv_def]
  refine ⟨hρ.eigenvectorUnitary, ?_⟩
  have hspec := hρ.spectral_theorem
  rwa [Unitary.conjStarAlgAut_apply] at hspec
/-- The rank of a Hermitian matrix equals `vecRank` of its eigenvalue tuple. -/
theorem rank_eq_vecRank_eigenvalues {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    ρ.rank = vecRank hρ.eigenvalues := by
  classical
  rw [(unitarilyEquiv_diagonal_eigenvalues hρ).rank_eq, Matrix.rank_diagonal,
    vecRank_eq_card_filter, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
end EigenvalueBridges

/-- Every density matrix has strictly positive rank. -/
theorem rank_pos_of_isDensityMatrix {d : Type*} [Fintype d] {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) : 0 < ρ.rank := by
  classical
  rw [rank_eq_vecRank_eigenvalues hρ.isHermitian]
  exact vecRank_pos_of_isProbDist (isProbDist_eigenvalues_of_posSemidef_trace_one hρ)

namespace QuantumMajorizes
section SchurConcavityAndRank
variable {d : Type*} [Fintype d] [DecidableEq d] {ρ σ : Matrix d d ℂ}
/-- Under quantum majorization of a density matrix `ρ`, equality of base-2 von Neumann entropies
holds if and only if `UnitarilyEquiv ρ σ`. -/
theorem vonNeumannEntropyTwo_eq_iff (hmaj : QuantumMajorizes ρ σ) (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropyTwo = σ.vonNeumannEntropyTwo ↔ UnitarilyEquiv ρ σ := by
  have hσ : σ.IsDensityMatrix := hmaj.isDensityMatrix hρ
  have hmaj_eig : ClassicalMajorizes hρ.isHermitian.eigenvalues hσ.isHermitian.eigenvalues :=
    (quantumMajorizes_iff_classicalMajorizes_eigenvalues hρ.isHermitian hσ.isHermitian).mp hmaj
  rw [vonNeumannEntropyTwo_eq_shannonEntropyBase2_eigenvalues hρ.isHermitian,
    vonNeumannEntropyTwo_eq_shannonEntropyBase2_eigenvalues hσ.isHermitian,
    hmaj_eig.shannonEntropyBase2_eq_iff (isProbDist_eigenvalues_of_posSemidef_trace_one hρ),
    unitarilyEquiv_iff_permEquivVec_eigenvalues hρ.isHermitian hσ.isHermitian]
/-- Strict Schur-concavity of base-2 von Neumann entropy on non-unitarily-equivalent states. -/
theorem vonNeumannEntropyTwo_lt_of_not_unitarilyEquiv (hmaj : QuantumMajorizes ρ σ)
    (hρ : ρ.IsDensityMatrix) (hnu : ¬ UnitarilyEquiv ρ σ) :
    ρ.vonNeumannEntropyTwo < σ.vonNeumannEntropyTwo :=
  lt_of_le_of_ne (hmaj.vonNeumannEntropyTwo_le hρ.posSemidef) fun heq ↦
    hnu ((hmaj.vonNeumannEntropyTwo_eq_iff hρ).mp heq)
/-- Matrix rank monotonicity under quantum majorization on density matrices. -/
theorem rank_le (hmaj : QuantumMajorizes ρ σ) (hρ : ρ.IsDensityMatrix) : ρ.rank ≤ σ.rank := by
  have hσ : σ.IsDensityMatrix := hmaj.isDensityMatrix hρ
  rw [rank_eq_vecRank_eigenvalues hρ.isHermitian, rank_eq_vecRank_eigenvalues hσ.isHermitian]
  exact ((quantumMajorizes_iff_classicalMajorizes_eigenvalues
    hρ.isHermitian hσ.isHermitian).mp hmaj).vecRank_le
      (isProbDist_eigenvalues_of_posSemidef_trace_one hρ)
/-- Base-2 Hartley entropy monotonicity under quantum majorization on density matrices. -/
theorem hartleyEntropyBase2_le (hmaj : QuantumMajorizes ρ σ) (hρ : ρ.IsDensityMatrix) :
    hartleyEntropyBase2 ρ ≤ hartleyEntropyBase2 σ := by
  rw [hartleyEntropyBase2_def, hartleyEntropyBase2_def]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (Nat.cast_pos.mpr (rank_pos_of_isDensityMatrix hρ))
      (Nat.cast_le.mpr (hmaj.rank_le hρ))) (Real.log_nonneg one_le_two)
end SchurConcavityAndRank
end QuantumMajorizes

/-! ### 2. Multipartite and bipartite quantum entropy subadditivity and mutual information -/

private lemma piKronecker_eq_piIsometry {ι : Type*} [Fintype ι] {β : ι → Type*}
    (A : ∀ i, Matrix (β i) (β i) ℂ) : Matrix.piKronecker A = Matrix.piIsometry A := by
  ext; simp

private theorem vonNeumannEntropy_subadditive_and_eq_iff_general {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {Γ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hΓ : Γ.IsDensityMatrix) :
    (Γ.vonNeumannEntropy ≤ ∑ i : ι, (Matrix.marginal i Γ).vonNeumannEntropy) ∧
      (Γ.vonNeumannEntropy = (∑ i : ι, (Matrix.marginal i Γ).vonNeumannEntropy) ↔
        Γ = Matrix.piKronecker (fun i ↦ Matrix.marginal i Γ)) := by
  let γ : ∀ i, Matrix (α i) (α i) ℂ := fun i ↦ Matrix.marginal i Γ
  have hγ_dens : ∀ i, (γ i).IsDensityMatrix := fun i ↦ Matrix.isDensityMatrix_iff.mpr
    ⟨hΓ.posSemidef.marginal, (Matrix.trace_marginal i Γ).trans hΓ.trace⟩
  have hγ : ∀ i, (γ i).PosSemidef := fun i ↦ (hγ_dens i).posSemidef
  let W : ∀ i, Matrix (α i) (Matrix.SupportIdx (hγ i)) ℂ := fun i ↦ Matrix.supportIsometry (hγ i)
  let G := (Matrix.piIsometry W)ᴴ * Γ * Matrix.piIsometry W
  have hloc := Matrix.support_localization_of_marginals hγ hΓ.posSemidef (fun _ ↦ rfl)
  have hloc_eq : Matrix.piIsometry W * G * (Matrix.piIsometry W)ᴴ = Γ := hloc.1
  have hG_dens : G.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hloc.2.1, hloc.2.2.1.trans hΓ.trace⟩
  have hW_iso : ∀ i, (W i)ᴴ * W i = 1 := fun i ↦ Matrix.conjTranspose_mul_supportIsometry (hγ i)
  have hPi_iso : (Matrix.piIsometry W)ᴴ * Matrix.piIsometry W = 1 :=
    Matrix.conjTranspose_mul_piIsometry_of_isometry W hW_iso
  have hG_ent : G.vonNeumannEntropy = Γ.vonNeumannEntropy := by
    conv_rhs => rw [← hloc_eq]
    exact (Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hPi_iso G).symm
  let S := fun i ↦ Matrix.supportState (hγ i)
  have hS_pd : ∀ i, (S i).PosDef := fun i ↦ Matrix.posDef_supportState (hγ i)
  have hS_ent : ∀ i, (S i).vonNeumannEntropy = (γ i).vonNeumannEntropy := fun i ↦ by
    conv_rhs => rw [← Matrix.supportIsometry_conj_supportState (hγ i)]
    exact (Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self (hW_iso i) (S i)).symm
  let M := Matrix.piKronecker S
  have hM_pd : M.PosDef := Matrix.PosDef.piKronecker hS_pd
  have hM_dens : M.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hM_pd.posSemidef, by
    rw [Matrix.trace_piKronecker]
    exact Finset.prod_eq_one fun i _ ↦ (Matrix.trace_supportState (hγ i)).trans (hγ_dens i).trace⟩
  have hker : LinearMap.ker M.mulVecLin ≤ LinearMap.ker G.mulVecLin :=
    (LinearMap.ker_eq_bot.mpr hM_pd.mulVec_injective).trans_le bot_le
  have htr_log : RCLike.re (G * cfc Real.log M).trace = - ∑ i : ι, (γ i).vonNeumannEntropy := by
    rw [Matrix.PosDef.cfc_log_piKronecker hS_pd,
      Matrix.trace_mul_multiKroneckerSum _ hloc.2.2.2, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hS_ent i, (hS_pd i).isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg]
  have hrel : Matrix.relativeEntropy G M =
      (((∑ i : ι, (γ i).vonNeumannEntropy) - Γ.vonNeumannEntropy : ℝ) : EReal) := by
    rw [hG_dens.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, hG_ent, htr_log]
    congr 1; ring
  have hineq : Γ.vonNeumannEntropy ≤ ∑ i : ι, (γ i).vonNeumannEntropy := by
    have hnn := hG_dens.relativeEntropy_nonneg hM_dens
    rw [hrel, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hnn; linarith
  have hGM_iff : G = M ↔ Γ = Matrix.piKronecker γ := by
    refine ⟨fun hGM ↦ ?_, fun hΓ_eq ↦ ?_⟩
    · rw [← hloc_eq, hGM]
      dsimp only [M]
      rw [piKronecker_eq_piIsometry S, piKronecker_eq_piIsometry γ,
        Matrix.piIsometry_conjTranspose, Matrix.piIsometry_mul, Matrix.piIsometry_mul]
      exact congrArg Matrix.piIsometry (funext fun i ↦ Matrix.supportIsometry_conj_supportState _)
    · dsimp only [G, M]
      rw [hΓ_eq, piKronecker_eq_piIsometry γ, piKronecker_eq_piIsometry S,
        Matrix.piIsometry_conjTranspose, Matrix.piIsometry_mul, Matrix.piIsometry_mul]
      exact congrArg Matrix.piIsometry (funext fun i ↦ (Matrix.supportState_def (hγ i)).symm)
  have hzero := hG_dens.relativeEntropy_eq_zero_iff hM_dens
  rw [hrel, ← EReal.coe_zero, EReal.coe_eq_coe_iff, sub_eq_zero, eq_comm, hGM_iff] at hzero
  exact ⟨hineq, hzero⟩

section MultipartiteEntropy
variable {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
/-- Multipartite subadditivity of base-2 von Neumann entropy under single-site marginals. -/
theorem vonNeumannEntropyTwo_subadditive_marginal
    {Γ : Matrix (Fin n → d) (Fin n → d) ℂ} (hΓ : Γ.IsDensityMatrix) :
    Γ.vonNeumannEntropyTwo ≤ ∑ i : Fin n, (Matrix.marginal i Γ).vonNeumannEntropyTwo := by
  simp only [Matrix.vonNeumannEntropyTwo_def, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (vonNeumannEntropy_subadditive_and_eq_iff_general hΓ).1
    (Real.log_nonneg one_le_two)
/-- Equality characterization for multipartite subadditivity of base-2 von Neumann entropy. -/
theorem vonNeumannEntropyTwo_eq_sum_marginal_iff
    {Γ : Matrix (Fin n → d) (Fin n → d) ℂ} (hΓ : Γ.IsDensityMatrix) :
    Γ.vonNeumannEntropyTwo = (∑ i : Fin n, (Matrix.marginal i Γ).vonNeumannEntropyTwo) ↔
      Γ = Matrix.piKronecker (fun i ↦ Matrix.marginal i Γ) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [Matrix.vonNeumannEntropyTwo_def, ← Finset.sum_div, div_left_inj₀ hlog2]
  exact (vonNeumannEntropy_subadditive_and_eq_iff_general hΓ).2
/-- Upper entropy bound `Γ.vonNeumannEntropyTwo ≤ n * ρ'.vonNeumannEntropyTwo` when all
single-site marginals of `Γ` equal `ρ'`. -/
theorem vonNeumannEntropyTwo_le_mul_of_marginal_eq
    {Γ : Matrix (Fin n → d) (Fin n → d) ℂ} {ρ' : Matrix d d ℂ}
    (hΓ : Γ.IsDensityMatrix) (hmarg : ∀ i : Fin n, Matrix.marginal i Γ = ρ') :
    Γ.vonNeumannEntropyTwo ≤ (n : ℝ) * ρ'.vonNeumannEntropyTwo := by
  simpa only [hmarg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    vonNeumannEntropyTwo_subadditive_marginal hΓ
/-- When every single-site marginal of `Γ` equals `ρ'`,
`Γ.vonNeumannEntropyTwo = n * ρ'.vonNeumannEntropyTwo` iff `Γ = tensorPower n ρ'`. -/
theorem vonNeumannEntropyTwo_eq_mul_iff_eq_tensorPower_of_marginal_eq
    {Γ : Matrix (Fin n → d) (Fin n → d) ℂ} {ρ' : Matrix d d ℂ}
    (hΓ : Γ.IsDensityMatrix) (hmarg : ∀ i : Fin n, Matrix.marginal i Γ = ρ') :
    Γ.vonNeumannEntropyTwo = (n : ℝ) * ρ'.vonNeumannEntropyTwo ↔ Γ = tensorPower n ρ' := by
  have hiff := vonNeumannEntropyTwo_eq_sum_marginal_iff hΓ
  simp only [hmarg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hiff
  rwa [← tensorPower_def] at hiff
/-- Additivity of base-2 von Neumann entropy on `n`-fold tensor powers of a density matrix. -/
theorem vonNeumannEntropyTwo_tensorPower {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    (tensorPower n ρ).vonNeumannEntropyTwo = (n : ℝ) * ρ.vonNeumannEntropyTwo :=
  (vonNeumannEntropyTwo_eq_mul_iff_eq_tensorPower_of_marginal_eq
    (isDensityMatrix_tensorPower hρ) fun _ ↦ by
      rw [tensorPower_def]
      exact Matrix.marginal_piKronecker_of_trace_one (fun _ : Fin n ↦ ρ) fun _ _ ↦ hρ.trace).mpr
    rfl
end MultipartiteEntropy

private abbrev BipartiteSite (d₁ : Type u₁) (d₂ : Type u₂) : Bool → Type (max u₁ u₂) :=
  Bool.rec (ULift.{u₁} d₂) (ULift.{u₂} d₁)
private instance instFintypeBipartiteSite {d₁ : Type u₁} {d₂ : Type u₂}
    [Fintype d₁] [Fintype d₂] (b : Bool) : Fintype (BipartiteSite d₁ d₂ b) := by
  cases b <;> infer_instance
private instance instDecidableEqBipartiteSite {d₁ : Type u₁} {d₂ : Type u₂}
    [DecidableEq d₁] [DecidableEq d₂] (b : Bool) : DecidableEq (BipartiteSite d₁ d₂ b) := by
  cases b <;> infer_instance
private def bipartitePiEquiv (d₁ : Type u₁) (d₂ : Type u₂) :
    (∀ b : Bool, BipartiteSite d₁ d₂ b) ≃ d₁ × d₂ where
  toFun f := ((f true).down, (f false).down)
  invFun p | true => ULift.up p.1 | false => ULift.up p.2
  left_inv f := by ext (_ | _) <;> rfl
  right_inv p := by cases p; rfl

private lemma marginal_true_bipartite {d₁ : Type u₁} {d₂ : Type u₂}
    [Fintype d₁] [Fintype d₂] (τ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) :
    Matrix.marginal true (τ.submatrix (bipartitePiEquiv d₁ d₂) (bipartitePiEquiv d₁ d₂)) =
      τ.partialTraceRight.submatrix Equiv.ulift Equiv.ulift := by
  ext ⟨a₁⟩ ⟨a₂⟩
  simp only [Matrix.marginal_apply, submatrix_apply, Equiv.ulift_apply, partialTraceRight_apply]
  let eEnv : (∀ j : {j : Bool // j ≠ true}, BipartiteSite d₁ d₂ j.1) ≃ d₂ :=
    { toFun := fun g ↦ (g ⟨false, Bool.false_ne_true⟩).down
      invFun := fun b ↦ fun | ⟨false, _⟩ => ULift.up b | ⟨true, hk⟩ => absurd rfl hk
      left_inv := fun g ↦ funext fun | ⟨false, _⟩ => rfl | ⟨true, hk⟩ => absurd rfl hk
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp eEnv]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hpt (a : d₁) : bipartitePiEquiv d₁ d₂
      ((Matrix.piSplitRight true (BipartiteSite d₁ d₂)).symm (g, ULift.up a)) = (a, eEnv g) := by
    dsimp [bipartitePiEquiv, eEnv]
    rw [Matrix.piSplitRight_symm_apply_self, Matrix.piSplitRight_symm_apply_ne Bool.false_ne_true]
  rw [hpt a₁, hpt a₂]

private lemma marginal_false_bipartite {d₁ : Type u₁} {d₂ : Type u₂}
    [Fintype d₁] [Fintype d₂] (τ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) :
    Matrix.marginal false (τ.submatrix (bipartitePiEquiv d₁ d₂) (bipartitePiEquiv d₁ d₂)) =
      τ.partialTraceLeft.submatrix Equiv.ulift Equiv.ulift := by
  ext ⟨b₁⟩ ⟨b₂⟩
  simp only [Matrix.marginal_apply, submatrix_apply, Equiv.ulift_apply, partialTraceLeft_apply]
  let eEnv : (∀ j : {j : Bool // j ≠ false}, BipartiteSite d₁ d₂ j.1) ≃ d₁ :=
    { toFun := fun g ↦ (g ⟨true, Bool.false_ne_true.symm⟩).down
      invFun := fun a ↦ fun | ⟨false, hk⟩ => absurd rfl hk | ⟨true, _⟩ => ULift.up a
      left_inv := fun g ↦ funext fun | ⟨false, hk⟩ => absurd rfl hk | ⟨true, _⟩ => rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp eEnv]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hpt (b : d₂) : bipartitePiEquiv d₁ d₂
      ((Matrix.piSplitRight false (BipartiteSite d₁ d₂)).symm (g, ULift.up b)) = (eEnv g, b) := by
    dsimp [bipartitePiEquiv, eEnv]
    rw [Matrix.piSplitRight_symm_apply_ne Bool.false_ne_true.symm,
      Matrix.piSplitRight_symm_apply_self]
  rw [hpt b₁, hpt b₂]

section BipartiteEntropy
variable {d₁ : Type u₁} {d₂ : Type u₂} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
/-- Bipartite subadditivity of base-2 von Neumann entropy on density matrices. -/
theorem vonNeumannEntropyTwo_subadditive_bipartite
    {τ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ} (hτ : τ.IsDensityMatrix) :
    τ.vonNeumannEntropyTwo ≤
      τ.partialTraceRight.vonNeumannEntropyTwo + τ.partialTraceLeft.vonNeumannEntropyTwo := by
  simp only [Matrix.vonNeumannEntropyTwo_def, ← add_div]
  exact div_le_div_of_nonneg_right
    (hτ.posSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft hτ.trace)
    (Real.log_nonneg one_le_two)
/-- Equality characterization for bipartite subadditivity of base-2 von Neumann entropy:
`H(τ) = H(Tr₂[τ]) + H(Tr₁[τ])` holds if and only if `τ = Tr₂[τ] ⊗ₖ Tr₁[τ]`. -/
theorem vonNeumannEntropyTwo_eq_add_partialTraces_iff
    {τ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ} (hτ : τ.IsDensityMatrix) :
    τ.vonNeumannEntropyTwo =
      τ.partialTraceRight.vonNeumannEntropyTwo + τ.partialTraceLeft.vonNeumannEntropyTwo ↔
      τ = τ.partialTraceRight ⊗ₖ τ.partialTraceLeft := by
  let e := bipartitePiEquiv d₁ d₂
  let Γ := τ.submatrix e e
  have hΓ : Γ.IsDensityMatrix := (Matrix.isDensityMatrix_submatrix_equiv e).mpr hτ
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Matrix.vonNeumannEntropyTwo_def, Matrix.vonNeumannEntropyTwo_def,
    Matrix.vonNeumannEntropyTwo_def, ← add_div, div_left_inj₀ hlog2]
  have hent_Γ : Γ.vonNeumannEntropy = τ.vonNeumannEntropy :=
    Matrix.vonNeumannEntropy_submatrix_equiv e τ
  have hent_sum : (∑ b : Bool, (Matrix.marginal b Γ).vonNeumannEntropy) =
      τ.partialTraceRight.vonNeumannEntropy + τ.partialTraceLeft.vonNeumannEntropy := by
    rw [Fintype.sum_bool, marginal_true_bipartite, marginal_false_bipartite,
      Matrix.vonNeumannEntropy_submatrix_equiv, Matrix.vonNeumannEntropy_submatrix_equiv]
  rw [← hent_Γ, ← hent_sum, (vonNeumannEntropy_subadditive_and_eq_iff_general hΓ).2]
  refine ⟨fun hΓ_prod ↦ ?_, fun hτ_prod ↦ ?_⟩
  · ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have h1 := congr_fun₂ hΓ_prod (e.symm (a₁, b₁)) (e.symm (a₂, b₂))
    simp only [Γ, e, submatrix_apply, Equiv.apply_symm_apply, Matrix.piKronecker_apply,
      Fintype.prod_bool, marginal_true_bipartite, marginal_false_bipartite, Equiv.ulift_apply] at h1
    exact h1
  · ext f₁ f₂
    have h2 := congr_fun₂ hτ_prod (e f₁) (e f₂)
    simp only [Γ, e, submatrix_apply, Matrix.piKronecker_apply, Fintype.prod_bool,
      marginal_true_bipartite, marginal_false_bipartite, Equiv.ulift_apply]
    exact h2
/-- Additivity of base-2 von Neumann entropy on Kronecker products of density matrices. -/
theorem vonNeumannEntropyTwo_kronecker {ρ : Matrix d₁ d₁ ℂ} {σ : Matrix d₂ d₂ ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (ρ ⊗ₖ σ).vonNeumannEntropyTwo = ρ.vonNeumannEntropyTwo + σ.vonNeumannEntropyTwo := by
  have hρσ : (ρ ⊗ₖ σ).IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨hρ.posSemidef.kronecker hσ.posSemidef,
      by rw [Matrix.trace_kronecker, hρ.trace, hσ.trace, mul_one]⟩
  have hright : (ρ ⊗ₖ σ).partialTraceRight = ρ := by
    rw [Matrix.partialTraceRight_kronecker, hσ.trace, one_smul]
  have hleft : (ρ ⊗ₖ σ).partialTraceLeft = σ := by
    rw [Matrix.partialTraceLeft_kronecker, hρ.trace, one_smul]
  simpa only [hright, hleft] using
    (vonNeumannEntropyTwo_eq_add_partialTraces_iff hρσ).mpr (by rw [hright, hleft])
/-- For an exact catalytic unitary transformation `τ = U * (ρ ⊗ₖ σ) * star U` with
`τ.partialTraceLeft = σ` and `τ.partialTraceRight = ρ'`, the final quantum mutual information
equals `ρ'.vonNeumannEntropyTwo - ρ.vonNeumannEntropyTwo`. -/
theorem quantumMutualInfoTwo_catalyst_unitary {ρ ρ' : Matrix d₁ d₁ ℂ} {σ : Matrix d₂ d₂ ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (U : Matrix.unitaryGroup (d₁ × d₂) ℂ)
    (hleft : (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceLeft = σ)
    (hright : (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceRight = ρ') :
    (U.1 * (ρ ⊗ₖ σ) * star U.1).quantumMutualInfoTwo =
      ρ'.vonNeumannEntropyTwo - ρ.vonNeumannEntropyTwo := by
  have h_unit : UnitarilyEquiv (ρ ⊗ₖ σ) (U.1 * (ρ ⊗ₖ σ) * star U.1) :=
    (unitarilyEquiv_def _ _).mpr ⟨U, rfl⟩
  rw [Matrix.quantumMutualInfoTwo_def, hright, hleft, h_unit.vonNeumannEntropyTwo_eq,
    vonNeumannEntropyTwo_kronecker hρ hσ]
  ring
end BipartiteEntropy

/-! ### 3. Quantum rank subadditivity, unitary cancellation, and necessary conditions -/

section RankSubadditivity
private lemma card_supportIdx_eq_rank {m : Type*} [Fintype m] [DecidableEq m]
    {γ : Matrix m m ℂ} (hγ : γ.PosSemidef) :
    Fintype.card (Matrix.SupportIdx hγ) = γ.rank := by
  classical
  rw [rank_eq_vecRank_eigenvalues hγ.isHermitian, vecRank_eq_card_filter, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun k ↦
    ⟨fun hk ↦ hk.ne', fun hk ↦ lt_of_le_of_ne (hγ.eigenvalues_nonneg k) hk.symm⟩)

private theorem rank_piKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (M : ∀ i, Matrix (α i) (α i) ℂ) :
    (Matrix.piKronecker M).rank = ∏ i : ι, (M i).rank := by
  induction hn : Fintype.card ι generalizing ι with
  | zero =>
    classical
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    have hone : Matrix.piKronecker M = 1 := by
      ext σ τ
      simp [show σ = τ from funext fun i ↦ (IsEmpty.false i).elim, Matrix.one_apply]
    rw [hone, Matrix.rank_one, Fintype.card_pi,
      Finset.prod_eq_one fun i _ ↦ (IsEmpty.false i).elim,
      Finset.prod_eq_one fun i _ ↦ (IsEmpty.false i).elim]
  | succ k ih =>
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    have hperm : (Matrix.sitePerm i₀ (Matrix.piKronecker M)).rank =
        (Matrix.piKronecker M).rank := by
      rw [Matrix.sitePerm_def]
      exact Matrix.rank_submatrix (Matrix.piKronecker M) _ _
    have hih := ih (fun j : {j : ι // j ≠ i₀} ↦ M j.1)
      (by rw [Fintype.card_subtype_compl, hn]; simp)
    rw [← hperm, Matrix.sitePerm_piKronecker, Matrix.rank_kronecker, hih,
      Fintype.prod_eq_mul_prod_subtype_ne _ i₀, mul_comm]

private theorem rank_le_prod_marginal_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {Γ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hΓ : Γ.PosSemidef) :
    Γ.rank ≤ ∏ i : ι, (Matrix.marginal i Γ).rank := by
  classical
  let γ : ∀ i, Matrix (α i) (α i) ℂ := fun i ↦ Matrix.marginal i Γ
  have hγ : ∀ i, (γ i).PosSemidef := fun _ ↦ hΓ.marginal
  let W : ∀ i, Matrix (α i) (Matrix.SupportIdx (hγ i)) ℂ := fun i ↦ Matrix.supportIsometry (hγ i)
  let G : Matrix (∀ i, Matrix.SupportIdx (hγ i)) (∀ i, Matrix.SupportIdx (hγ i)) ℂ :=
    (Matrix.piIsometry W)ᴴ * Γ * Matrix.piIsometry W
  have hloc := Matrix.support_localization_of_marginals hγ hΓ (fun _ ↦ rfl)
  calc Γ.rank
      = (Matrix.piIsometry W * G * (Matrix.piIsometry W)ᴴ).rank := by rw [hloc.1]
    _ ≤ (Matrix.piIsometry W * G).rank := Matrix.rank_mul_le_left _ _
    _ ≤ G.rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (∀ i, Matrix.SupportIdx (hγ i)) := Matrix.rank_le_card_width G
    _ = ∏ i : ι, Fintype.card (Matrix.SupportIdx (hγ i)) := Fintype.card_pi
    _ = ∏ i : ι, (γ i).rank := Finset.prod_congr rfl fun i _ ↦ card_supportIdx_eq_rank (hγ i)

section HomogeneousRank
variable {d : Type*} [Fintype d] {n : ℕ}
/-- Matrix rank on `n`-fold tensor powers satisfies `(tensorPower n ρ).rank = ρ.rank ^ n`. -/
@[simp]
theorem rank_tensorPower (n : ℕ) (ρ : Matrix d d ℂ) : (tensorPower n ρ).rank = ρ.rank ^ n := by
  rw [tensorPower_def, rank_piKronecker, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
/-- Additivity of base-2 Hartley entropy on `n`-fold tensor powers of a density matrix. -/
theorem hartleyEntropyBase2_tensorPower {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    hartleyEntropyBase2 (tensorPower n ρ) = (n : ℝ) * hartleyEntropyBase2 ρ := by
  have hpos : 0 < (ρ.rank : ℝ) := Nat.cast_pos.mpr (rank_pos_of_isDensityMatrix hρ)
  rw [hartleyEntropyBase2_def, hartleyEntropyBase2_def, rank_tensorPower, Nat.cast_pow,
    ← Real.rpow_natCast (ρ.rank : ℝ) n, Real.log_rpow hpos (n : ℝ), mul_div_assoc]
/-- Multipartite rank subadditivity under single-site marginals on positive semidefinite states. -/
theorem rank_le_prod_marginal_of_posSemidef {Γ : Matrix (Fin n → d) (Fin n → d) ℂ}
    (hΓ : Γ.PosSemidef) : Γ.rank ≤ ∏ i : Fin n, (Matrix.marginal i Γ).rank :=
  rank_le_prod_marginal_general hΓ
/-- Rank bound `Γ.rank ≤ ρ'.rank ^ n` when all single-site marginals of `Γ` equal `ρ'`. -/
theorem rank_le_pow_of_marginal_eq {Γ : Matrix (Fin n → d) (Fin n → d) ℂ} {ρ' : Matrix d d ℂ}
    (hΓ : Γ.PosSemidef) (hmarg : ∀ i : Fin n, Matrix.marginal i Γ = ρ') :
    Γ.rank ≤ ρ'.rank ^ n := by
  simpa only [hmarg, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    rank_le_prod_marginal_of_posSemidef hΓ
/-- Subadditivity of base-2 Hartley entropy for uniform-marginal `n`-partite density matrices. -/
theorem hartleyEntropyBase2_le_mul_of_marginal_eq {Γ : Matrix (Fin n → d) (Fin n → d) ℂ}
    {ρ' : Matrix d d ℂ} (hΓ : Γ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hmarg : ∀ i : Fin n, Matrix.marginal i Γ = ρ') :
    hartleyEntropyBase2 Γ ≤ (n : ℝ) * hartleyEntropyBase2 ρ' := by
  have hΓ_pos : 0 < (Γ.rank : ℝ) := Nat.cast_pos.mpr (rank_pos_of_isDensityMatrix hΓ)
  have hρ'_pos : 0 < (ρ'.rank : ℝ) := Nat.cast_pos.mpr (rank_pos_of_isDensityMatrix hρ')
  have hle : (Γ.rank : ℝ) ≤ (ρ'.rank : ℝ) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast rank_le_pow_of_marginal_eq hΓ.posSemidef hmarg
  rw [hartleyEntropyBase2_def, hartleyEntropyBase2_def, ← mul_div_assoc, ← Real.log_rpow hρ'_pos]
  exact div_le_div_of_nonneg_right (Real.log_le_log hΓ_pos hle) (Real.log_nonneg one_le_two)
end HomogeneousRank

/-- Bipartite rank subadditivity under partial traces on positive semidefinite matrices. -/
theorem rank_le_mul_partialTraces_of_posSemidef {d₁ : Type u₁} {d₂ : Type u₂}
    [Fintype d₁] [Fintype d₂] {τ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ} (hτ : τ.PosSemidef) :
    τ.rank ≤ τ.partialTraceRight.rank * τ.partialTraceLeft.rank := by
  let e := bipartitePiEquiv d₁ d₂
  have hle := rank_le_prod_marginal_general (hτ.submatrix e)
  rwa [Matrix.rank_submatrix τ e e, Fintype.prod_bool, marginal_true_bipartite,
    marginal_false_bipartite, Matrix.rank_submatrix, Matrix.rank_submatrix] at hle
end RankSubadditivity

section UnitaryCancellationAndOnlyIf
private lemma classicalMajorizes_of_diagonal_eq_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u v : ι → ℝ} (W : Matrix.unitaryGroup ι ℂ)
    (hW : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ v) =
      W.1 * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ u) * star W.1) :
    ClassicalMajorizes u v := by
  rw [classicalMajorizes_iff_mem_convexHull_range, mem_convexHull_perm_iff_exists_doublyStochastic]
  refine ⟨unitaryModSqMatrix W, unitaryModSqMatrix_mem_doublyStochastic W, ?_⟩
  rw [← re_diag_unitary_conj_diagonal W u]
  ext i
  simpa using congrArg (fun M : Matrix ι ι ℂ ↦ RCLike.re (M i i)) hW

private theorem permEquivVec_of_unitarilyEquiv_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {w : ι → ℝ}
    (h : UnitarilyEquiv (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ w)) A) :
    PermEquivVec w hA.eigenvalues := by
  let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ w)
  have hD : D.IsHermitian := by
    ext i j
    by_cases hij : i = j <;> simp [D, hij, eq_comm]
  let U := hD.eigenvectorUnitary
  have h1 : D = U.1 * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hD.eigenvalues) * star U.1 := by
    have hspec := hD.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at hspec
  have h2 : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hD.eigenvalues) =
      (star U).1 * D * star (star U).1 := by
    have hst := hD.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hst; simpa [U] using hst.symm
  have hwD : PermEquivVec w hD.eigenvalues := classicalMajorizes_antisymm_iff.mp
    ⟨classicalMajorizes_of_diagonal_eq_conj (star U) h2,
     classicalMajorizes_of_diagonal_eq_conj U h1⟩
  exact hwD.trans ((unitarilyEquiv_iff_permEquivVec_eigenvalues hD hA).mp h)

section BipartiteCancellation
variable {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
/-- Unitary equivalence is preserved by Kronecker products. -/
theorem UnitarilyEquiv.kronecker {ρ₁ ρ₂ : Matrix d₁ d₁ ℂ} {σ₁ σ₂ : Matrix d₂ d₂ ℂ}
    (hρ : UnitarilyEquiv ρ₁ ρ₂) (hσ : UnitarilyEquiv σ₁ σ₂) :
    UnitarilyEquiv (ρ₁ ⊗ₖ σ₁) (ρ₂ ⊗ₖ σ₂) := by
  rw [unitarilyEquiv_def] at hρ hσ ⊢
  rcases hρ with ⟨U₁, rfl⟩; rcases hσ with ⟨U₂, rfl⟩
  have hmem : U₁.1 ⊗ₖ U₂.1 ∈ Matrix.unitaryGroup (d₁ × d₂) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker,
      ← mul_kronecker_mul, UnitarilyEquiv.unitary_mul_conjTranspose_self U₁,
      UnitarilyEquiv.unitary_mul_conjTranspose_self U₂, one_kronecker_one]
  exact ⟨⟨U₁.1 ⊗ₖ U₂.1, hmem⟩, by
    simp only [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul]⟩
private theorem permEquivVec_tensorVec_eigenvalues {ρ : Matrix d₁ d₁ ℂ} {σ : Matrix d₂ d₂ ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    PermEquivVec (tensorVec hρ.eigenvalues hσ.eigenvalues) (hρ.kronecker hσ).eigenvalues := by
  have hdiag : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ tensorVec hρ.eigenvalues hσ.eigenvalues) =
      Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hρ.eigenvalues) ⊗ₖ
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hσ.eigenvalues) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb, Prod.ext_iff, tensorVec_apply]
  refine permEquivVec_of_unitarilyEquiv_diagonal (hρ.kronecker hσ) ?_
  rw [hdiag]
  exact (unitarilyEquiv_diagonal_eigenvalues hρ).kronecker (unitarilyEquiv_diagonal_eigenvalues hσ)
/-- Quantum catalyst unitary cancellation (`ρ ⊗ₖ σ ~ ρ' ⊗ₖ σ → ρ ~ ρ'`). -/
theorem UnitarilyEquiv.of_kronecker_right {ρ ρ' : Matrix d₁ d₁ ℂ} {σ : Matrix d₂ d₂ ℂ}
    (hρ : ρ.PosSemidef) (hρ' : ρ'.PosSemidef) (hσ : σ.IsDensityMatrix)
    (h : UnitarilyEquiv (ρ ⊗ₖ σ) (ρ' ⊗ₖ σ)) : UnitarilyEquiv ρ ρ' := by
  have hperm_eig := (unitarilyEquiv_iff_permEquivVec_eigenvalues
    (hρ.isHermitian.kronecker hσ.isHermitian) (hρ'.isHermitian.kronecker hσ.isHermitian)).mp h
  have hperm_tv :=
    ((permEquivVec_tensorVec_eigenvalues hρ.isHermitian hσ.isHermitian).trans hperm_eig).trans
      (permEquivVec_tensorVec_eigenvalues hρ'.isHermitian hσ.isHermitian).symm
  exact (unitarilyEquiv_iff_permEquivVec_eigenvalues hρ.isHermitian hρ'.isHermitian).mpr
    (PermEquivVec.of_tensorVec_right hρ.eigenvalues_nonneg hρ'.eigenvalues_nonneg
      (isProbDist_eigenvalues_of_posSemidef_trace_one hσ) hperm_tv)
end BipartiteCancellation

section TensorPowerAndOnlyIf
variable {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
private theorem permEquivVec_piVec_eigenvalues {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    PermEquivVec (piVec (n := n) hρ.eigenvalues)
      (Matrix.IsHermitian.piKronecker fun _ : Fin n ↦ hρ).eigenvalues := by
  let U := hρ.eigenvectorUnitary
  let U_n : Matrix (Fin n → d) (Fin n → d) ℂ := Matrix.piKronecker fun _ : Fin n ↦ U.1
  have hU_n_mem : U_n ∈ Matrix.unitaryGroup (Fin n → d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]; dsimp only [U_n]
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    simp only [UnitarilyEquiv.unitary_mul_conjTranspose_self U, Matrix.piKronecker_one]
  have hdiag : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ piVec (n := n) hρ.eigenvalues) =
      Matrix.piKronecker fun _ : Fin n ↦
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hρ.eigenvalues) := by
    ext ω₁ ω₂
    by_cases h : ω₁ = ω₂
    · subst h; simp [Matrix.piKronecker_apply, piVec_apply]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      simp only [Matrix.diagonal_apply_ne _ h, Matrix.piKronecker_apply]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  refine permEquivVec_of_unitarilyEquiv_diagonal
    (Matrix.IsHermitian.piKronecker fun _ : Fin n ↦ hρ)
    ((unitarilyEquiv_def _ _).mpr ⟨⟨U_n, hU_n_mem⟩, ?_⟩)
  rw [hdiag, star_eq_conjTranspose]; dsimp only [U_n]
  rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  refine congrArg Matrix.piKronecker (funext fun _ ↦ ?_)
  have hspec := hρ.spectral_theorem
  rwa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hspec
/-- Quantum tensor-power unitary cancellation (`ρ^{⊗ n} ~ ρ'^{⊗ n} → ρ ~ ρ'` for `0 < n`). -/
theorem UnitarilyEquiv.of_tensorPower {ρ ρ' : Matrix d d ℂ}
    (hn : 0 < n) (hρ : ρ.PosSemidef) (hρ' : ρ'.PosSemidef)
    (h : UnitarilyEquiv (tensorPower n ρ) (tensorPower n ρ')) : UnitarilyEquiv ρ ρ' := by
  rw [tensorPower_def, tensorPower_def] at h
  have hperm_eig := (unitarilyEquiv_iff_permEquivVec_eigenvalues
    (Matrix.IsHermitian.piKronecker fun _ : Fin n ↦ hρ.isHermitian)
    (Matrix.IsHermitian.piKronecker fun _ : Fin n ↦ hρ'.isHermitian)).mp h
  have hperm_pi :=
    ((permEquivVec_piVec_eigenvalues hρ.isHermitian).trans hperm_eig).trans
      (permEquivVec_piVec_eigenvalues hρ'.isHermitian).symm
  exact (unitarilyEquiv_iff_permEquivVec_eigenvalues hρ.isHermitian hρ'.isHermitian).mpr
    (PermEquivVec.of_piVec hn hρ.eigenvalues_nonneg hρ'.eigenvalues_nonneg hperm_pi)
/-- Necessary conditions for multi-copy marginal quantum majorization: if `0 < n`, `ρ, ρ'` are
non-unitarily-equivalent density matrices, `QuantumMajorizes (tensorPower n ρ) ρ'_n`, and every
single-site marginal of `ρ'_n` equals `ρ'`, then
`ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo ∧ ρ.rank ≤ ρ'.rank`. -/
theorem vonNeumannEntropyTwo_lt_and_rank_le_of_marginal_quantumMajorizes
    {ρ ρ' : Matrix d d ℂ} {ρ'_n : Matrix (Fin n → d) (Fin n → d) ℂ}
    (hn : 0 < n) (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hnu : ¬ UnitarilyEquiv ρ ρ') (hmaj : QuantumMajorizes (tensorPower n ρ) ρ'_n)
    (hmarg : ∀ i : Fin n, Matrix.marginal i ρ'_n = ρ') :
    ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo ∧ ρ.rank ≤ ρ'.rank := by
  have hpow_ρ : (tensorPower n ρ).IsDensityMatrix := isDensityMatrix_tensorPower hρ
  have hρ'_n : ρ'_n.IsDensityMatrix := hmaj.isDensityMatrix hpow_ρ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hent_le1 : (n : ℝ) * ρ.vonNeumannEntropyTwo ≤ ρ'_n.vonNeumannEntropyTwo := by
    rw [← vonNeumannEntropyTwo_tensorPower hρ]
    exact hmaj.vonNeumannEntropyTwo_le hpow_ρ.posSemidef
  have hent_le2 : ρ'_n.vonNeumannEntropyTwo ≤ (n : ℝ) * ρ'.vonNeumannEntropyTwo :=
    vonNeumannEntropyTwo_le_mul_of_marginal_eq hρ'_n hmarg
  have hent_le : ρ.vonNeumannEntropyTwo ≤ ρ'.vonNeumannEntropyTwo :=
    le_of_mul_le_mul_left (hent_le1.trans hent_le2) hn_pos
  have hent_lt : ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo := by
    refine lt_of_le_of_ne hent_le fun heq ↦ hnu ?_
    have h_eq_mul : ρ'_n.vonNeumannEntropyTwo = (n : ℝ) * ρ'.vonNeumannEntropyTwo := by
      rw [heq] at hent_le1; linarith
    have h_prod : ρ'_n = tensorPower n ρ' :=
      (vonNeumannEntropyTwo_eq_mul_iff_eq_tensorPower_of_marginal_eq hρ'_n hmarg).mp h_eq_mul
    have hmaj_prod : QuantumMajorizes (tensorPower n ρ) (tensorPower n ρ') := h_prod ▸ hmaj
    have hent_prod_eq :
        (tensorPower n ρ).vonNeumannEntropyTwo = (tensorPower n ρ').vonNeumannEntropyTwo := by
      rw [vonNeumannEntropyTwo_tensorPower hρ, vonNeumannEntropyTwo_tensorPower hρ', heq]
    exact UnitarilyEquiv.of_tensorPower hn hρ.posSemidef hρ'.posSemidef
      ((hmaj_prod.vonNeumannEntropyTwo_eq_iff hpow_ρ).mp hent_prod_eq)
  have hH0_chain : (n : ℝ) * hartleyEntropyBase2 ρ ≤ (n : ℝ) * hartleyEntropyBase2 ρ' :=
    ((hartleyEntropyBase2_tensorPower hρ).symm.trans_le (hmaj.hartleyEntropyBase2_le hpow_ρ)).trans
      (hartleyEntropyBase2_le_mul_of_marginal_eq hρ'_n hρ' hmarg)
  have hH0_le : hartleyEntropyBase2 ρ ≤ hartleyEntropyBase2 ρ' :=
    le_of_mul_le_mul_left hH0_chain hn_pos
  rw [hartleyEntropyBase2_def, hartleyEntropyBase2_def,
    div_le_div_iff_of_pos_right (Real.log_pos one_lt_two),
    Real.log_le_log_iff (Nat.cast_pos.mpr (rank_pos_of_isDensityMatrix hρ))
      (Nat.cast_pos.mpr (rank_pos_of_isDensityMatrix hρ')), Nat.cast_le] at hH0_le
  exact ⟨hent_lt, hH0_le⟩
/-- Necessary conditions for an exact catalytic unitary transformation: if `ρ, ρ'` are
non-unitarily-equivalent density matrices on `d`, `σ` is a density matrix on `c`, and
`U : Matrix.unitaryGroup (d × c) ℂ` preserves `σ` on the second factor while mapping the first
factor to `ρ'`, then `ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo ∧ ρ.rank ≤ ρ'.rank`. -/
theorem vonNeumannEntropyTwo_lt_and_rank_le_of_catalyst_unitary
    {c : Type*} [Fintype c] [DecidableEq c] {ρ ρ' : Matrix d d ℂ} {σ : Matrix c c ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) (hnu : ¬ UnitarilyEquiv ρ ρ')
    (hσ : σ.IsDensityMatrix) (U : Matrix.unitaryGroup (d × c) ℂ)
    (hleft : (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceLeft = σ)
    (hright : (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceRight = ρ') :
    ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo ∧ ρ.rank ≤ ρ'.rank := by
  set τ := U.1 * (ρ ⊗ₖ σ) * star U.1
  have h_unit : UnitarilyEquiv (ρ ⊗ₖ σ) τ := (unitarilyEquiv_def _ _).mpr ⟨U, rfl⟩
  have hρσ : (ρ ⊗ₖ σ).IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨hρ.posSemidef.kronecker hσ.posSemidef,
      by rw [Matrix.trace_kronecker, hρ.trace, hσ.trace, mul_one]⟩
  have hτ : τ.IsDensityMatrix := h_unit.isDensityMatrix hρσ
  have hmi_nonneg : 0 ≤ τ.quantumMutualInfoTwo := hτ.quantumMutualInfoTwo_nonneg
  rw [quantumMutualInfoTwo_catalyst_unitary hρ hσ U hleft hright] at hmi_nonneg
  have hent_le : ρ.vonNeumannEntropyTwo ≤ ρ'.vonNeumannEntropyTwo := by linarith
  have hent_lt : ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo := by
    refine lt_of_le_of_ne hent_le fun heq ↦ hnu ?_
    have hsub_eq : τ.vonNeumannEntropyTwo =
        τ.partialTraceRight.vonNeumannEntropyTwo + τ.partialTraceLeft.vonNeumannEntropyTwo := by
      rw [hright, hleft, h_unit.vonNeumannEntropyTwo_eq,
        vonNeumannEntropyTwo_kronecker hρ hσ, heq]
    have hτ_prod : τ = ρ' ⊗ₖ σ := by
      have hprod := (vonNeumannEntropyTwo_eq_add_partialTraces_iff hτ).mp hsub_eq
      rwa [hright, hleft] at hprod
    exact UnitarilyEquiv.of_kronecker_right hρ.posSemidef hρ'.posSemidef hσ (hτ_prod ▸ h_unit)
  have hrank_mul : ρ.rank * σ.rank ≤ ρ'.rank * σ.rank := by
    calc ρ.rank * σ.rank
        = τ.rank := (Matrix.rank_kronecker ρ σ).symm.trans h_unit.rank_eq.symm
      _ ≤ τ.partialTraceRight.rank * τ.partialTraceLeft.rank :=
          rank_le_mul_partialTraces_of_posSemidef hτ.posSemidef
      _ = ρ'.rank * σ.rank := by rw [hright, hleft]
  exact ⟨hent_lt, Nat.le_of_mul_le_mul_right hrank_mul (rank_pos_of_isDensityMatrix hσ)⟩
end TensorPowerAndOnlyIf
end UnitaryCancellationAndOnlyIf

end Papers.arxiv_2205_08915
end
