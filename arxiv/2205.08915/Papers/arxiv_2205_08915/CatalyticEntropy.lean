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

public import Papers.arxiv_2205_08915.MultiCopyMajorization
public import Papers.arxiv_2205_08915.QuantumCatalyticShift

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Affirmative Solution to the Classical and Quantum Exact Catalytic Entropy Conjectures

This module completes the formalization of Henrik Wilming, *"Correlations in typicality and an
affirmative solution to the exact catalytic entropy conjecture"*, `arXiv:2205.08915v2`, by
combining the multi-copy marginal majorization characterizations (`MultiCopyMajorization.lean`)
with the classical and quantum catalytic shift constructions (`ClassicalCatalysis.lean`,
`QuantumCatalyticShift.lean`):

1. **Classical Exact Catalytic Entropy Theorem (Theorem 2)**:
   `exists_catalyst_perm_of_entropy_lt_and_vecRank_le`,
   `classical_catalytic_entropy_iff`, and `classical_catalytic_entropy_permMatrix_iff`.
2. **Quantum Exact Catalytic Entropy Conjecture (`Conjecture 1 [CEC]`)**:
   `exists_catalyst_unitary_of_entropy_lt_and_rank_le` (direct quantum proof via
   Lemma 1 `\label{lemma:main}` and `QuantumCatalyticShift`),
   `exists_catalyst_unitary_of_entropy_lt_and_rank_le_via_classical`
   (derivation of the quantum sufficiency direction from Theorem 2 `\label{thm:classical}`), and
   `exact_catalytic_entropy_conjecture`.
3. **Mutual information, non-vacuity, sharpness, and proof-erratum witnesses**:
   `classicalMutualInfo_pos_of_catalyst_perm`, `quantumMutualInfoTwo_pos_of_catalyst_unitary`,
   `witness_joint_exact_catalytic_entropy_fin2`, `witness_sharpness_rank_drop_fin3`,
   `witness_sharpness_unitarily_equiv_fin2`, and `counterexample_proof_lemma1_delta_gap`.

## Main declarations

* `Papers.arxiv_2205_08915.exists_catalyst_perm_of_entropy_lt_and_vecRank_le`,
  `Papers.arxiv_2205_08915.classical_catalytic_entropy_iff`,
  `Papers.arxiv_2205_08915.classical_catalytic_entropy_permMatrix_iff`
* `Papers.arxiv_2205_08915.exists_catalyst_unitary_of_entropy_lt_and_rank_le`,
  `Papers.arxiv_2205_08915.exists_catalyst_unitary_of_entropy_lt_and_rank_le_via_classical`,
  `Papers.arxiv_2205_08915.exact_catalytic_entropy_conjecture`
* `Papers.arxiv_2205_08915.classicalMutualInfo_pos_of_catalyst_perm`,
  `Papers.arxiv_2205_08915.quantumMutualInfoTwo_pos_of_catalyst_unitary`
* `Papers.arxiv_2205_08915.witness_joint_exact_catalytic_entropy_fin2`,
  `Papers.arxiv_2205_08915.witness_sharpness_rank_drop_fin3`,
  `Papers.arxiv_2205_08915.witness_sharpness_unitarily_equiv_fin2`,
  `Papers.arxiv_2205_08915.counterexample_proof_lemma1_delta_gap`

## Source correspondence

Read against `exact_solution_cec.tex` (`arXiv:2205.08915v2`):

* Conjecture 1 (CEC) (lines 168–178, and lines 190–196 / Figure 1):
  `exists_catalyst_unitary_of_entropy_lt_and_rank_le`,
  `exact_catalytic_entropy_conjecture`.
* Theorem 2 (`\label{thm:classical}`, lines 203–210):
  `exists_catalyst_perm_of_entropy_lt_and_vecRank_le`,
  `classical_catalytic_entropy_iff`, `classical_catalytic_entropy_permMatrix_iff`.
* Line 212 (derivation of quantum CEC from classical CEC):
  `exists_catalyst_unitary_of_entropy_lt_and_rank_le_via_classical`.
* Line 220 (positive mutual information between catalyst and output system):
  `classicalMutualInfo_pos_of_catalyst_perm`, `quantumMutualInfoTwo_pos_of_catalyst_unitary`.

## Formalization Notes

* In lines 308–309 of `arXiv:2205.08915v2`, setting `2δ = H(ρ') - H(ρ)` and taking
  `C = {τ ∈ D | H(τ) ≥ H(ρ) + δ}` fails the strict inequality `H(τ) > H(ρ) + 2δ` required by
  Lemma 5 with the same `δ` (even at `τ = ρ'`, as certified by
  `counterexample_proof_lemma1_delta_gap`); passing a smaller gap parameter `δ / 3` repairs the
  argument (`MultiCopyMajorization.lean`).
-/

public section
noncomputable section

open Finset Function InformationTheory Matrix ProbabilityTheory
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2205_08915

/-! ### 1. Classical exact catalytic entropy theorem -/

section ClassicalCatalyticEntropy

/-- Sufficiency direction of classical exact catalytic entropy: if `p, p' : α → ℝ` are
probability distributions satisfying `shannonEntropyBase2 p < shannonEntropyBase2 p'` and
`vecRank p ≤ vecRank p'`, then there exist `m > 0`, a catalyst probability distribution
`q : Fin m → ℝ`, and a permutation `σ : Equiv.Perm (α × Fin m)` such that
`marginalLeft ((tensorVec p q) ∘ σ) = q` and `marginalRight ((tensorVec p q) ∘ σ) = p'`. -/
theorem exists_catalyst_perm_of_entropy_lt_and_vecRank_le
    {α : Type*} [Fintype α] {p p' : α → ℝ}
    (hp : IsProbDist p) (hp' : IsProbDist p')
    (hent : shannonEntropyBase2 p < shannonEntropyBase2 p')
    (hrank : vecRank p ≤ vecRank p') :
    ∃ (m : ℕ) (q : Fin m → ℝ) (σ : Equiv.Perm (α × Fin m)),
      0 < m ∧ IsProbDist q ∧
        marginalLeft ((tensorVec p q) ∘ σ) = q ∧
        marginalRight ((tensorVec p q) ∘ σ) = p' := by
  classical
  obtain ⟨n, P', hn, _, hmaj, hmarg⟩ :=
    exists_piMarginal_classicalMajorizes_of_entropy_lt_and_vecRank_le hp hp' hent hrank
  exact exists_catalyst_perm_of_piMarginal_majorizes hn hp hp' hmaj hmarg

/-- Classical exact catalytic entropy characterization: for
non-permutation-equivalent probability distributions `p, p' : α → ℝ`, there exist a finite
catalyst `(m, q)` (`0 < m`, `IsProbDist q`) and permutation `σ : Equiv.Perm (α × Fin m)`
converting `p ⊗ q` to exact marginals `(p', q)` if and only if
`shannonEntropyBase2 p < shannonEntropyBase2 p' ∧ vecRank p ≤ vecRank p'`. -/
theorem classical_catalytic_entropy_iff
    {α : Type*} [Fintype α] {p p' : α → ℝ}
    (hp : IsProbDist p) (hp' : IsProbDist p') (hnp : ¬ PermEquivVec p p') :
    (∃ (m : ℕ) (q : Fin m → ℝ) (σ : Equiv.Perm (α × Fin m)),
      0 < m ∧ IsProbDist q ∧
        marginalLeft ((tensorVec p q) ∘ σ) = q ∧
        marginalRight ((tensorVec p q) ∘ σ) = p') ↔
      (shannonEntropyBase2 p < shannonEntropyBase2 p' ∧ vecRank p ≤ vecRank p') :=
  ⟨fun ⟨_, _, σ, _, hq, hleft, hright⟩ ↦
    shannonEntropyBase2_lt_and_vecRank_le_of_catalyst_perm hp hp' hnp hq σ hleft hright,
   fun ⟨hent, hrank⟩ ↦ exists_catalyst_perm_of_entropy_lt_and_vecRank_le hp hp' hent hrank⟩

/-- Permutation-matrix formulation of classical exact catalytic entropy on `Fin d → ℝ` with
canonical `TauCeti.probVecSet` probability vectors: using the permutation matrix `σ.permMatrix ℝ`
acting via `σ.permMatrix ℝ *ᵥ tensorVec p q`, exact catalytic conversion holds if and only if
`shannonEntropyBase2 p < shannonEntropyBase2 p' ∧ vecRank p ≤ vecRank p'`. -/
theorem classical_catalytic_entropy_permMatrix_iff
    {d : ℕ} {p p' : Fin d → ℝ}
    (hp : p ∈ TauCeti.probVecSet d) (hp' : p' ∈ TauCeti.probVecSet d)
    (hnp : ¬ PermEquivVec p p') :
    (∃ (m : ℕ) (q : Fin m → ℝ) (σ : Equiv.Perm (Fin d × Fin m)),
      0 < m ∧ q ∈ TauCeti.probVecSet m ∧
        marginalLeft (σ.permMatrix ℝ *ᵥ tensorVec p q) = q ∧
        marginalRight (σ.permMatrix ℝ *ᵥ tensorVec p q) = p') ↔
      (shannonEntropyBase2 p < shannonEntropyBase2 p' ∧ vecRank p ≤ vecRank p') := by
  have hp_dist : IsProbDist p := isProbDist_iff_mem_probVecSet.mpr hp
  have hp'_dist : IsProbDist p' := isProbDist_iff_mem_probVecSet.mpr hp'
  simp_rw [← isProbDist_iff_mem_probVecSet, Matrix.permMatrix_mulVec]
  exact classical_catalytic_entropy_iff hp_dist hp'_dist hnp

/-- Whenever non-permutation-equivalent probability distributions `p, p'` undergo an exact
classical catalytic permutation `σ`, the mutual information between the system and catalyst in the
final joint distribution is strictly positive and equals
`shannonEntropyBase2 p' - shannonEntropyBase2 p`. -/
theorem classicalMutualInfo_pos_of_catalyst_perm
    {α β : Type*} [Fintype α] [Fintype β] {p p' : α → ℝ} {q : β → ℝ}
    (hp : IsProbDist p) (hp' : IsProbDist p') (hnp : ¬ PermEquivVec p p')
    (hq : IsProbDist q) (σ : Equiv.Perm (α × β))
    (hleft : marginalLeft ((tensorVec p q) ∘ σ) = q)
    (hright : marginalRight ((tensorVec p q) ∘ σ) = p') :
    0 < classicalMutualInfo ((tensorVec p q) ∘ σ) := by
  rw [classicalMutualInfo_catalyst_perm hp hq σ hleft hright, sub_pos]
  exact (shannonEntropyBase2_lt_and_vecRank_le_of_catalyst_perm hp hp' hnp hq σ hleft hright).1

end ClassicalCatalyticEntropy

/-! ### 2. Affirmative solution to the quantum exact catalytic entropy conjecture -/

section QuantumCatalyticEntropy

/-- Sufficiency direction of the quantum exact catalytic entropy conjecture via Lemma 1 and the
quantum shift-catalyst construction: if `ρ, ρ' : Matrix d d ℂ` are density matrices with
`ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo` and `ρ.rank ≤ ρ'.rank`, then there exist
`m > 0`, a catalyst density matrix `σ : Matrix (Fin m) (Fin m) ℂ`, and a bipartite unitary
`U : Matrix.unitaryGroup (d × Fin m) ℂ` achieving exact marginals `σ` and `ρ'`. -/
theorem exists_catalyst_unitary_of_entropy_lt_and_rank_le
    {d : Type*} [Fintype d] [DecidableEq d] {ρ ρ' : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hent : ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo)
    (hrank : ρ.rank ≤ ρ'.rank) :
    ∃ (m : ℕ) (σ : Matrix (Fin m) (Fin m) ℂ) (U : Matrix.unitaryGroup (d × Fin m) ℂ),
      0 < m ∧ σ.IsDensityMatrix ∧
        (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceLeft = σ ∧
        (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceRight = ρ' := by
  obtain ⟨n, ρ'_n, hn, _, hmaj, hmarg⟩ :=
    exists_marginal_quantumMajorizes_of_entropy_lt_and_rank_le hρ hρ' hent hrank
  exact exists_catalyst_unitary_of_marginal_quantumMajorizes hn hρ hρ' hmaj hmarg

/-- Alternative proof of the sufficiency direction of the quantum exact catalytic entropy
conjecture via the classical exact catalytic entropy theorem (Theorem 2)
and spectral diagonalization. -/
theorem exists_catalyst_unitary_of_entropy_lt_and_rank_le_via_classical
    {d : Type*} [Fintype d] [DecidableEq d] {ρ ρ' : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hent : ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo)
    (hrank : ρ.rank ≤ ρ'.rank) :
    ∃ (m : ℕ) (σ : Matrix (Fin m) (Fin m) ℂ) (U : Matrix.unitaryGroup (d × Fin m) ℂ),
      0 < m ∧ σ.IsDensityMatrix ∧
        (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceLeft = σ ∧
        (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceRight = ρ' := by
  have hp : IsProbDist hρ.isHermitian.eigenvalues :=
    isProbDist_eigenvalues_of_posSemidef_trace_one hρ
  have hp' : IsProbDist hρ'.isHermitian.eigenvalues :=
    isProbDist_eigenvalues_of_posSemidef_trace_one hρ'
  have hent_c : shannonEntropyBase2 hρ.isHermitian.eigenvalues <
      shannonEntropyBase2 hρ'.isHermitian.eigenvalues := by
    rwa [← vonNeumannEntropyTwo_eq_shannonEntropyBase2_eigenvalues hρ.isHermitian,
      ← vonNeumannEntropyTwo_eq_shannonEntropyBase2_eigenvalues hρ'.isHermitian]
  have hrank_c : vecRank hρ.isHermitian.eigenvalues ≤ vecRank hρ'.isHermitian.eigenvalues := by
    rwa [← rank_eq_vecRank_eigenvalues hρ.isHermitian,
      ← rank_eq_vecRank_eigenvalues hρ'.isHermitian]
  obtain ⟨m, q, π, hm, hq, hleft, hright⟩ :=
    exists_catalyst_perm_of_entropy_lt_and_vecRank_le hp hp' hent_c hrank_c
  obtain ⟨hσ, U, hU_left, hU_right⟩ :=
    exists_catalyst_unitary_of_classical_catalyst_perm
      hρ.isHermitian hρ'.isHermitian hq π hleft hright
  exact ⟨m, Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ q), U, hm, hσ, hU_left, hU_right⟩

/-- Affirmative solution to the exact catalytic entropy conjecture (`Conjecture 1 [CEC]`):
for any two non-unitarily-equivalent density matrices `ρ, ρ' : Matrix d d ℂ`, there exist a
finite-dimensional catalyst density matrix `σ : Matrix (Fin m) (Fin m) ℂ` (`0 < m`) and a
unitary `U : Matrix.unitaryGroup (d × Fin m) ℂ` such that
`(U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceLeft = σ` and
`(U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceRight = ρ'` if and only if
`ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo ∧ ρ.rank ≤ ρ'.rank`. -/
theorem exact_catalytic_entropy_conjecture
    {d : Type*} [Fintype d] [DecidableEq d] {ρ ρ' : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) (hnu : ¬ UnitarilyEquiv ρ ρ') :
    (∃ (m : ℕ) (σ : Matrix (Fin m) (Fin m) ℂ) (U : Matrix.unitaryGroup (d × Fin m) ℂ),
      0 < m ∧ σ.IsDensityMatrix ∧
        (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceLeft = σ ∧
        (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceRight = ρ') ↔
      (ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo ∧ ρ.rank ≤ ρ'.rank) :=
  ⟨fun ⟨_, _, U, _, hσ, hleft, hright⟩ ↦
    vonNeumannEntropyTwo_lt_and_rank_le_of_catalyst_unitary hρ hρ' hnu hσ U hleft hright,
   fun ⟨hent, hrank⟩ ↦ exists_catalyst_unitary_of_entropy_lt_and_rank_le hρ hρ' hent hrank⟩

/-- Whenever non-unitarily-equivalent density matrices `ρ, ρ'` undergo an exact catalytic unitary
transformation `U`, the quantum mutual information between the system and catalyst in the output
state `U * (ρ ⊗ₖ σ) * star U` is strictly positive and equals
`ρ'.vonNeumannEntropyTwo - ρ.vonNeumannEntropyTwo`. -/
theorem quantumMutualInfoTwo_pos_of_catalyst_unitary
    {d c : Type*} [Fintype d] [DecidableEq d] [Fintype c] [DecidableEq c]
    {ρ ρ' : Matrix d d ℂ} {σ : Matrix c c ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix) (hnu : ¬ UnitarilyEquiv ρ ρ')
    (hσ : σ.IsDensityMatrix) (U : Matrix.unitaryGroup (d × c) ℂ)
    (hleft : (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceLeft = σ)
    (hright : (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceRight = ρ') :
    0 < (U.1 * (ρ ⊗ₖ σ) * star U.1).quantumMutualInfoTwo := by
  rw [quantumMutualInfoTwo_catalyst_unitary hρ hσ U hleft hright, sub_pos]
  exact (vonNeumannEntropyTwo_lt_and_rank_le_of_catalyst_unitary
    hρ hρ' hnu hσ U hleft hright).1

end QuantumCatalyticEntropy

/-! ### 3. Non-vacuity, sharpness, and proof-erratum witnesses -/

section Witnesses

private lemma isDensityMatrix_diagonal_of_isProbDist {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} (hp : IsProbDist p) :
    (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ p)).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.PosSemidef.diagonal fun a ↦ by simp [hp.nonneg a], ?_⟩
  rw [Matrix.trace_diagonal]
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  exact_mod_cast hp.sum_eq_one

private lemma rank_diagonal_ofReal {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ) :
    (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ p)).rank = vecRank p := by
  classical
  rw [Matrix.rank_diagonal, vecRank_eq_card_filter, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)

private lemma isHermitian_diagonal_ofReal {α : Type*} [DecidableEq α] (p : α → ℝ) :
    (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ p)).IsHermitian := by
  ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma permEquivVec_eigenvalues_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) :
    PermEquivVec (isHermitian_diagonal_ofReal p).eigenvalues p := by
  set D : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ p)
  have hD : D.IsHermitian := isHermitian_diagonal_ofReal p
  let U := hD.eigenvectorUnitary
  have h1 : ClassicalMajorizes hD.eigenvalues p := by
    rw [classicalMajorizes_iff_mem_convexHull_range,
      mem_convexHull_perm_iff_exists_doublyStochastic]
    refine ⟨unitaryModSqMatrix U, unitaryModSqMatrix_mem_doublyStochastic U, ?_⟩
    rw [← re_diag_unitary_conj_diagonal U hD.eigenvalues]
    ext i
    have hspec := hD.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    simpa [D, U] using
      congrArg (fun M : Matrix α α ℂ ↦ RCLike.re (M i i)) hspec
  have h2 : ClassicalMajorizes p hD.eigenvalues := by
    rw [classicalMajorizes_iff_mem_convexHull_range,
      mem_convexHull_perm_iff_exists_doublyStochastic]
    refine ⟨unitaryModSqMatrix (star U), unitaryModSqMatrix_mem_doublyStochastic (star U), ?_⟩
    rw [← re_diag_unitary_conj_diagonal (star U) p]
    ext i
    have hst := hD.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hst
    simpa [D, U] using
      congrArg (fun M : Matrix α α ℂ ↦ RCLike.re (M i i)) hst.symm
  exact classicalMajorizes_antisymm_iff.mp ⟨h1, h2⟩

private lemma vonNeumannEntropyTwo_diagonal_ofReal {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) :
    (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ p)).vonNeumannEntropyTwo =
      shannonEntropyBase2 p := by
  rw [vonNeumannEntropyTwo_eq_shannonEntropyBase2_eigenvalues (isHermitian_diagonal_ofReal p)]
  exact (permEquivVec_eigenvalues_diagonal p).shannonEntropyBase2_eq

/-- Joint non-vacuity witness on `Fin 2`: the two non-degenerate, non-uniform, full-rank states
`ρ₁ = diag(4/5, 1/5)` and `ρ₂ = diag(3/5, 2/5)` (and their underlying probability distributions
`p₁, p₂`) jointly satisfy all hypotheses and conclusions of `exact_catalytic_entropy_conjecture`,
`multiCopy_catalytic_majorization_iff`, and `classical_catalytic_entropy_iff`. -/
theorem witness_joint_exact_catalytic_entropy_fin2 :
    let p₁ : Fin 2 → ℝ := ![4 / 5, 1 / 5]
    let p₂ : Fin 2 → ℝ := ![3 / 5, 2 / 5]
    let ρ₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ p₁)
    let ρ₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ p₂)
    IsProbDist p₁ ∧ IsProbDist p₂ ∧ ¬ PermEquivVec p₁ p₂ ∧
      shannonEntropyBase2 p₁ < shannonEntropyBase2 p₂ ∧ vecRank p₁ ≤ vecRank p₂ ∧
      ρ₁.IsDensityMatrix ∧ ρ₂.IsDensityMatrix ∧ ¬ UnitarilyEquiv ρ₁ ρ₂ ∧
      ρ₁.vonNeumannEntropyTwo < ρ₂.vonNeumannEntropyTwo ∧ ρ₁.rank ≤ ρ₂.rank ∧
      (∃ (m : ℕ) (σ : Matrix (Fin m) (Fin m) ℂ) (U : Matrix.unitaryGroup (Fin 2 × Fin m) ℂ),
        0 < m ∧ σ.IsDensityMatrix ∧
          (U.1 * (ρ₁ ⊗ₖ σ) * star U.1).partialTraceLeft = σ ∧
          (U.1 * (ρ₁ ⊗ₖ σ) * star U.1).partialTraceRight = ρ₂) ∧
      (∃ (n : ℕ) (ρ'_n : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ),
        0 < n ∧ ρ'_n.IsDensityMatrix ∧
          QuantumMajorizes (tensorPower n ρ₁) ρ'_n ∧
          ∀ i : Fin n, Matrix.marginal i ρ'_n = ρ₂) ∧
      (∃ (m : ℕ) (q : Fin m → ℝ) (σ : Equiv.Perm (Fin 2 × Fin m)),
        0 < m ∧ IsProbDist q ∧
          marginalLeft ((tensorVec p₁ q) ∘ σ) = q ∧
          marginalRight ((tensorVec p₁ q) ∘ σ) = p₂) := by
  intro p₁ p₂ ρ₁ ρ₂
  have hp₁ : IsProbDist p₁ := ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [p₁], by simp [p₁, Fin.sum_univ_two]; norm_num⟩
  have hp₂ : IsProbDist p₂ := ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [p₂], by simp [p₂, Fin.sum_univ_two]; norm_num⟩
  have hnp : ¬ PermEquivVec p₁ p₂ := by
    rw [permEquivVec_def]
    rintro ⟨σ, hσ⟩
    have hmem : ∀ i : Fin 2, p₁ i ≠ 3 / 5 := fun i ↦ by fin_cases i <;> norm_num [p₁]
    exact hmem (σ 0) (by simpa [p₂] using (congr_fun hσ 0).symm)
  have hcmaj : ClassicalMajorizes p₁ p₂ := by
    rw [classicalMajorizes_iff_exists_perm_weights]
    refine ⟨2, ![2 / 3, 1 / 3], ![Equiv.refl (Fin 2), Equiv.swap 0 1], by norm_num, ?_, ?_⟩
    · rw [ProbabilityTheory.isProbDist_iff]
      exact ⟨fun k ↦ by fin_cases k <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
    · ext i; fin_cases i <;> simp [p₁, p₂, Fin.sum_univ_two] <;> norm_num
  have hent_c : shannonEntropyBase2 p₁ < shannonEntropyBase2 p₂ :=
    hcmaj.shannonEntropyBase2_lt_of_not_permEquivVec hp₁ hnp
  have hrank_c : vecRank p₁ ≤ vecRank p₂ := hcmaj.vecRank_le hp₁
  have hρ₁ : ρ₁.IsDensityMatrix := isDensityMatrix_diagonal_of_isProbDist hp₁
  have hρ₂ : ρ₂.IsDensityMatrix := isDensityMatrix_diagonal_of_isProbDist hp₂
  have hnu : ¬ UnitarilyEquiv ρ₁ ρ₂ := by
    intro hueq
    have hperm := (unitarilyEquiv_iff_permEquivVec_eigenvalues
      hρ₁.isHermitian hρ₂.isHermitian).mp hueq
    exact hnp (((permEquivVec_eigenvalues_diagonal p₁).symm.trans hperm).trans
      (permEquivVec_eigenvalues_diagonal p₂))
  have hent_q : ρ₁.vonNeumannEntropyTwo < ρ₂.vonNeumannEntropyTwo := by
    rwa [vonNeumannEntropyTwo_diagonal_ofReal p₁, vonNeumannEntropyTwo_diagonal_ofReal p₂]
  have hrank_q : ρ₁.rank ≤ ρ₂.rank := by
    rwa [rank_diagonal_ofReal p₁, rank_diagonal_ofReal p₂]
  refine ⟨hp₁, hp₂, hnp, hent_c, hrank_c, hρ₁, hρ₂, hnu, hent_q, hrank_q, ?_, ?_, ?_⟩
  · exact (exact_catalytic_entropy_conjecture hρ₁ hρ₂ hnu).mpr ⟨hent_q, hrank_q⟩
  · exact (multiCopy_catalytic_majorization_iff hρ₁ hρ₂ hnu).mpr ⟨hent_q, hrank_q⟩
  · exact (classical_catalytic_entropy_iff hp₁ hp₂ hnp).mpr ⟨hent_c, hrank_c⟩

/-- Sharpness of the rank condition `ρ.rank ≤ ρ'.rank`: on `Fin 3`, the full-rank state
`ρ = diag(9/10, 1/20, 1/20)` and the rank-2 state `ρ' = diag(1/2, 1/2, 0)` satisfy
`ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo` and `¬ UnitarilyEquiv ρ ρ'`, yet
`ρ'.rank < ρ.rank` (`2 < 3`), so no exact catalytic unitary (nor classical catalytic permutation)
exists. -/
theorem witness_sharpness_rank_drop_fin3 :
    let p : Fin 3 → ℝ := ![9 / 10, 1 / 20, 1 / 20]
    let p' : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    let ρ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ p)
    let ρ' : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ p')
    ρ.IsDensityMatrix ∧ ρ'.IsDensityMatrix ∧ ¬ UnitarilyEquiv ρ ρ' ∧
      ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo ∧ ρ'.rank < ρ.rank ∧
      ¬ (∃ (m : ℕ) (σ : Matrix (Fin m) (Fin m) ℂ) (U : Matrix.unitaryGroup (Fin 3 × Fin m) ℂ),
        0 < m ∧ σ.IsDensityMatrix ∧
          (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceLeft = σ ∧
          (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceRight = ρ') ∧
      ¬ (∃ (m : ℕ) (q : Fin m → ℝ) (σ : Equiv.Perm (Fin 3 × Fin m)),
        0 < m ∧ IsProbDist q ∧
          marginalLeft ((tensorVec p q) ∘ σ) = q ∧
          marginalRight ((tensorVec p q) ∘ σ) = p') := by
  intro p p' ρ ρ'
  have hp : IsProbDist p := ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [p, Fin.sum_univ_three]; norm_num⟩
  have hp' : IsProbDist p' := ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [p'], by simp [p', Fin.sum_univ_three]; norm_num⟩
  have hnp : ¬ PermEquivVec p p' := by
    rw [permEquivVec_def]
    rintro ⟨σ, hσ⟩
    have hmem : ∀ i : Fin 3, p i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [p]
    exact hmem (σ 2) (by simpa [p'] using (congr_fun hσ 2).symm)
  have hrank_p : vecRank p = 3 := by
    rw [vecRank_eq_card_filter]
    have hset : univ.filter (fun i : Fin 3 ↦ p i ≠ 0) = univ := by
      ext i; fin_cases i <;> simp [p]
    rw [hset, card_univ, Fintype.card_fin]
  have hrank_p' : vecRank p' = 2 := by
    rw [vecRank_eq_card_filter]
    have hset : univ.filter (fun i : Fin 3 ↦ p' i ≠ 0) = {0, 1} := by
      ext i; fin_cases i <;> simp [p']
    rw [hset]; decide
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≠ 1)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlog_10_9 : Real.log (10 / 9 : ℝ) ≤ 1 / 9 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)]
  have hlog_5_2 : Real.log (5 / 2 : ℝ) ≤ 3 / 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
  have hlog_20 : Real.log (20 : ℝ) ≤ 3 * Real.log 2 + 3 / 2 := by
    have h20 : (20 : ℝ) = (2 : ℝ) ^ 3 * (5 / 2) := by norm_num
    rw [h20, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    linarith
  have hnat_p : finiteShannonEntropy p ≤ 1 / 4 + (3 / 10 : ℝ) * Real.log 2 := by
    have hp0 : p 0 = 9 / 10 := rfl
    have hp1 : p 1 = 1 / 20 := rfl
    have hp2 : p 2 = 1 / 20 := rfl
    rw [finiteShannonEntropy_eq_sum_negMulLog, Fin.sum_univ_three, hp0, hp1, hp2]
    simp only [Real.negMulLog]
    have h9 : -(9 / 10 : ℝ) * Real.log (9 / 10) = (9 / 10 : ℝ) * Real.log (10 / 9) := by
      have hinv : (9 / 10 : ℝ) = (10 / 9 : ℝ)⁻¹ := by norm_num
      rw [hinv, Real.log_inv]; ring
    have h20' : -(1 / 20 : ℝ) * Real.log (1 / 20) = (1 / 20 : ℝ) * Real.log 20 := by
      have hinv : (1 / 20 : ℝ) = (20 : ℝ)⁻¹ := by norm_num
      rw [hinv, Real.log_inv]; ring
    rw [h9, h20']
    nlinarith
  have hnat_p' : finiteShannonEntropy p' = Real.log 2 := by
    have hp'0 : p' 0 = 1 / 2 := rfl
    have hp'1 : p' 1 = 1 / 2 := rfl
    have hp'2 : p' 2 = 0 := rfl
    rw [finiteShannonEntropy_eq_sum_negMulLog, Fin.sum_univ_three, hp'0, hp'1, hp'2]
    simp only [Real.negMulLog, one_div, Real.log_inv]
    ring
  have hent_c : shannonEntropyBase2 p < shannonEntropyBase2 p' := by
    rw [shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy,
      shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (Real.log_pos one_lt_two))
    linarith
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_diagonal_of_isProbDist hp
  have hρ' : ρ'.IsDensityMatrix := isDensityMatrix_diagonal_of_isProbDist hp'
  have hnu : ¬ UnitarilyEquiv ρ ρ' := by
    intro hueq
    have hperm := (unitarilyEquiv_iff_permEquivVec_eigenvalues
      hρ.isHermitian hρ'.isHermitian).mp hueq
    exact hnp (((permEquivVec_eigenvalues_diagonal p).symm.trans hperm).trans
      (permEquivVec_eigenvalues_diagonal p'))
  have hent_q : ρ.vonNeumannEntropyTwo < ρ'.vonNeumannEntropyTwo := by
    rwa [vonNeumannEntropyTwo_diagonal_ofReal p, vonNeumannEntropyTwo_diagonal_ofReal p']
  have hrank_lt_q : ρ'.rank < ρ.rank := by
    rw [rank_diagonal_ofReal p', rank_diagonal_ofReal p, hrank_p', hrank_p]; norm_num
  refine ⟨hρ, hρ', hnu, hent_q, hrank_lt_q, ?_, ?_⟩
  · intro hex
    have hcond := (exact_catalytic_entropy_conjecture hρ hρ' hnu).mp hex
    omega
  · intro hex
    have hcond := (classical_catalytic_entropy_iff hp hp' hnp).mp hex
    omega

/-- Sharpness of the non-equivalence hypothesis `¬ UnitarilyEquiv ρ ρ'`: at
`ρ = diag(4/5, 1/5)`, an exact catalytic unitary trivially exists with a 1-dimensional catalyst,
whereas `ρ.vonNeumannEntropyTwo < ρ.vonNeumannEntropyTwo` is false. -/
theorem witness_sharpness_unitarily_equiv_fin2 :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ (![4 / 5, 1 / 5] : Fin 2 → ℝ))
    ρ.IsDensityMatrix ∧ UnitarilyEquiv ρ ρ ∧
      (∃ (m : ℕ) (σ : Matrix (Fin m) (Fin m) ℂ) (U : Matrix.unitaryGroup (Fin 2 × Fin m) ℂ),
        0 < m ∧ σ.IsDensityMatrix ∧
          (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceLeft = σ ∧
          (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceRight = ρ) ∧
      ¬ (ρ.vonNeumannEntropyTwo < ρ.vonNeumannEntropyTwo) := by
  intro ρ
  have hp : IsProbDist (![4 / 5, 1 / 5] : Fin 2 → ℝ) := ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_diagonal_of_isProbDist hp
  let σ : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hσ : σ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.PosSemidef.one, by simp [σ, Matrix.trace]⟩
  refine ⟨hρ, UnitarilyEquiv.refl ρ, ⟨1, σ, 1, zero_lt_one, hσ, ?_, ?_⟩, lt_irrefl _⟩
  · simp only [OneMemClass.coe_one, Matrix.one_mul, star_one, Matrix.mul_one]
    rw [Matrix.partialTraceLeft_kronecker, hρ.trace, one_smul]
  · simp only [OneMemClass.coe_one, Matrix.one_mul, star_one, Matrix.mul_one]
    rw [Matrix.partialTraceRight_kronecker, hσ.trace, one_smul]

/-- Compiling counterexample for lines 308–309 of `arXiv:2205.08915v2`: for the pure state
`ρ = diag(1, 0)` and maximally mixed state `ρ' = 2⁻¹ • 1` on `Fin 2` with
`δ = (ρ'.vonNeumannEntropyTwo - ρ.vonNeumannEntropyTwo) / 2`, we have `0 < δ` and `ρ'` lies
in the convex superlevel set `C = {τ | τ.IsDensityMatrix ∧ H(ρ) + δ ≤ H(τ)}`, yet
`¬ (H(ρ) + 2 * δ < H(ρ'))`, showing that Lemma 5 cannot be applied directly
to `C` with the same parameter `δ`. -/
theorem counterexample_proof_lemma1_delta_gap :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ (![1, 0] : Fin 2 → ℝ))
    let ρ' : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let δ : ℝ := (ρ'.vonNeumannEntropyTwo - ρ.vonNeumannEntropyTwo) / 2
    ρ.IsDensityMatrix ∧ ρ'.IsDensityMatrix ∧ 0 < δ ∧
      ρ.vonNeumannEntropyTwo + δ ≤ ρ'.vonNeumannEntropyTwo ∧
      ¬ (ρ.vonNeumannEntropyTwo + 2 * δ < ρ'.vonNeumannEntropyTwo) := by
  intro ρ ρ' δ
  have hp : IsProbDist (![1, 0] : Fin 2 → ℝ) := ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
  have hp' : IsProbDist (![1 / 2, 1 / 2] : Fin 2 → ℝ) := ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_diagonal_of_isProbDist hp
  have hρ'_eq : ρ' = Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ (![1 / 2, 1 / 2] : Fin 2 → ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ']
  have hρ' : ρ'.IsDensityMatrix := hρ'_eq ▸ isDensityMatrix_diagonal_of_isProbDist hp'
  have hent_ρ : ρ.vonNeumannEntropyTwo = 0 := by
    rw [vonNeumannEntropyTwo_diagonal_ofReal, shannonEntropyBase2_eq_sum_negMulLog,
      Fin.sum_univ_two]
    simp [Real.negMulLog]
  have hent_ρ' : ρ'.vonNeumannEntropyTwo = 1 := by
    rw [hρ'_eq, vonNeumannEntropyTwo_diagonal_ofReal, shannonEntropyBase2_eq_sum_negMulLog,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.negMulLog, one_div, Real.log_inv]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp
    ring
  refine ⟨hρ, hρ', ?_, ?_, ?_⟩
  · dsimp [δ]; rw [hent_ρ, hent_ρ']; norm_num
  · dsimp [δ]; rw [hent_ρ, hent_ρ']; norm_num
  · dsimp [δ]; linarith

end Witnesses

end Papers.arxiv_2205_08915

end
