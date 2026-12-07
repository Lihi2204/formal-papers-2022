module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rogerson, Frank Pollmann, Ananda Roy,
   "Entanglement entropy and negativity in the Ising model with defects", arXiv:2204.03601 (v3),
   https://arxiv.org/abs/2204.03601, DOI: https://doi.org/10.1007/JHEP06(2022)165. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Papers.arxiv_2204_03601.BipartiteNegativity
public import Papers.arxiv_2204_03601.ChainFactorization
public import Papers.arxiv_2204_03601.ScalingAndCentralCharge
public import Papers.arxiv_2204_03601.SpinChain

import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
import PaperLib.Analysis.SpecialFunctions.HyperbolicIntegrals
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Bipartite Entanglement Symmetries and Conformal Scaling for Ising Defects

This module formalizes bipartite pure-state entanglement symmetries, unitary invariances of
spin-chain bipartitions, and conformal scaling laws for entanglement entropy and logarithmic
negativity in the critical transverse-field Ising chain with energy and duality defects
(`arXiv:2204.03601v3`).

## Main declarations

- **Bipartite pure-state symmetries and spin-chain bipartitioning**:
  `vonNeumannEntropy_partialTraceRight_pureBipartiteState_eq_partialTraceLeft`,
  `logNegativity_pureBipartite_eq_renyiHalfEntropy`,
  `Papers.arxiv_2204_03601.bipartiteAcrossBond`,
  `Papers.arxiv_2204_03601.rightHalfParity`, `bipartiteAcrossBond_halfChainSpinFlip`,
  `energyDefectHamiltonian_neg_mulVec_halfChainSpinFlip`,
  `dualityDefectHamiltonianOA_mulVec_xRotSite`,
  `logNegativity_bipartiteAcrossBond_halfChainSpinFlip_conj`,
  `vonNeumannEntropy_leftHalf_bipartiteAcrossBond_halfChainSpinFlip_conj`,
  `logNegativity_bipartiteAcrossBond_xRotSite_conj`,
  `vonNeumannEntropy_leftHalf_bipartiteAcrossBond_xRotSite_conj`,
  `logNegativity_bipartiteAcrossBond_gibbsDensity_energyDefect_neg`,
  `vonNeumannEntropy_leftHalf_gibbsDensity_energyDefect_neg`,
  `logNegativity_bipartiteAcrossBond_gibbsDensity_energyDefect_zero`,
  `logNegativity_bipartiteAcrossBond_gibbsDensity_dualityDefectOA`, and
  `vonNeumannEntropy_leftHalf_gibbsDensity_dualityDefectOA`.
- **Conformal entanglement entropy and logarithmic negativity scaling**:
  `Papers.arxiv_2204_03601.isingCentralCharge`,
  `Papers.arxiv_2204_03601.infiniteBlockEE`, `Papers.arxiv_2204_03601.finiteBlockEE`,
  `Papers.arxiv_2204_03601.symmetricDualityOffset`,
  `Papers.arxiv_2204_03601.symmetricDualityEE`,
  `Papers.arxiv_2204_03601.interfaceEEInfinite`, `Papers.arxiv_2204_03601.interfaceEEFinite`,
  `Papers.arxiv_2204_03601.noDefectBipartitionEE`, `Papers.arxiv_2204_03601.infiniteLogEN`,
  `Papers.arxiv_2204_03601.finiteLogEN`, `continuous_klichRoyDeltaS`,
  `tendsto_symmetricDualityOffset_atTop`, `tendsto_symmetricDualityOffset_full_chain`,
  `tendsto_finiteBlockEE_atTop`, and `tendsto_finiteLogEN_atTop`.

## Source correspondence

Corresponds to `EE_EN_TFI_defect.tex` (`arXiv:2204.03601v3`):
- Sections 1, 2, 3, and 4: pure-state entanglement symmetry, Rényi-1/2 reduction, and unitary
  symmetries of bipartite states (both general/pure eigenstates and Gibbs states) across bond $j$.
- Sections 3.1, 3.2, and 4.1: conformal scaling formulas for block, symmetric-defect, and
  interface entanglement entropies and logarithmic negativity, Klich–Roy zero-mode continuity and
  thermodynamic limits, and chord-length asymptotics.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ComplexOrder Kronecker Matrix Topology

namespace Papers.arxiv_2204_03601

/-! ### Part 1: Bipartite Pure-State Entanglement Symmetry & Spin-Chain Bipartitions -/

section BipartitePureAndSpinChain

/-- Symmetry of bipartite pure-state entanglement entropy: for any coefficient matrix
`M : Matrix m n 𝕜` over an `RCLike` field, the left and right reduced density matrices of
`pureBipartiteState M` have identical von Neumann entropy. -/
theorem vonNeumannEntropy_partialTraceRight_pureBipartiteState_eq_partialTraceLeft
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n 𝕜) :
    (Matrix.partialTraceRight (pureBipartiteState M)).vonNeumannEntropy =
      (Matrix.partialTraceLeft (pureBipartiteState M)).vonNeumannEntropy := by
  rw [partialTraceRight_pureBipartiteState, partialTraceLeft_pureBipartiteState]
  have hA : (M * Mᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  have hB : (Mᴴ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  have hBT : ((Mᴴ * M)ᵀ).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  have hBT_eq : ((Mᴴ * M)ᵀ).vonNeumannEntropy = (Mᴴ * M).vonNeumannEntropy := by
    rw [hBT.vonNeumannEntropy_eq_sum_negMulLog, hB.vonNeumannEntropy_eq_sum_negMulLog]
    have hchar : ((Mᴴ * M)ᵀ).charpoly = Polynomial.X ^ 0 * (Mᴴ * M).charpoly := by
      rw [pow_zero, one_mul, Matrix.charpoly_transpose]
    simpa using hBT.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hB hchar Real.negMulLog
  rw [hBT_eq, hA.vonNeumannEntropy_eq_sum_negMulLog, hB.vonNeumannEntropy_eq_sum_negMulLog]
  rcases le_total (Fintype.card m) (Fintype.card n) with hle | hle
  · have hsum := hB.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hA
      (Matrix.charpoly_mul_comm_of_le Mᴴ M hle) Real.negMulLog
    simpa [Real.negMulLog_zero] using hsum.symm
  · have hsum := hA.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hB
      (Matrix.charpoly_mul_comm_of_le M Mᴴ hle) Real.negMulLog
    simpa [Real.negMulLog_zero] using hsum

/-- Reduction of pure-state logarithmic negativity to Rényi-1/2 entropy: for any nonzero
coefficient matrix `M : Matrix m n 𝕜`, the logarithmic negativity of `pureBipartiteState M`
equals the Rényi-1/2 entropy of its right partial trace. -/
theorem logNegativity_pureBipartite_eq_renyiHalfEntropy
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m]
    {M : Matrix m n 𝕜} (hM : M ≠ 0) :
    logNegativity (pureBipartiteState M) =
      renyiHalfEntropy (Matrix.partialTraceRight (pureBipartiteState M)) := by
  rw [partialTraceRight_pureBipartiteState]
  exact (logNegativity_pureBipartiteState_eq_renyiHalfEntropy M
    (re_trace_cfc_sqrt_pos_of_ne_zero hM)).1

/-- Bipartition of an $L$-site spin-$1/2$ chain operator across bond `j : Fin (L - 1)` into left
sites `Fin (j.1 + 1)` and right sites `Fin (L - (j.1 + 1))`. -/
def bipartiteAcrossBond (L : ℕ) (j : Fin (L - 1))
    (ρ : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) :
    Matrix ((Fin (j.1 + 1) → Fin 2) × (Fin (L - (j.1 + 1)) → Fin 2))
      ((Fin (j.1 + 1) → Fin 2) × (Fin (L - (j.1 + 1)) → Fin 2)) ℂ :=
  Matrix.reindex (spinSplitEquiv L j) (spinSplitEquiv L j) ρ

theorem bipartiteAcrossBond_def (L : ℕ) (j : Fin (L - 1))
    (ρ : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) :
    bipartiteAcrossBond L j ρ =
      Matrix.reindex (spinSplitEquiv L j) (spinSplitEquiv L j) ρ := by rfl

/-- Global $\mathbb{Z}_2$ spin-flip parity operator on the right subchain of length
$L - (j + 1)$ to the right of bond `j`. -/
def rightHalfParity (L : ℕ) (j : Fin (L - 1)) :
    Matrix (Fin (L - (j.1 + 1)) → Fin 2) (Fin (L - (j.1 + 1)) → Fin 2) ℂ :=
  parityOp (L - (j.1 + 1))

theorem rightHalfParity_def (L : ℕ) (j : Fin (L - 1)) :
    rightHalfParity L j = parityOp (L - (j.1 + 1)) := by rfl

private lemma rightHalfParity_unitary (L : ℕ) (j : Fin (L - 1)) :
    rightHalfParity L j * (rightHalfParity L j)ᴴ = 1 ∧
      (rightHalfParity L j)ᴴ * rightHalfParity L j = 1 := by
  rw [rightHalfParity_def, (parityOp_isHermitian _).eq, parityOp_mul_self]
  exact ⟨rfl, rfl⟩

/-- Reindexed across bond `j`, the half-chain spin-flip operator factors as a local unitary
`1 ⊗ₖ rightHalfParity L j` acting trivially on the left subchain and by spin-flip parity on the
right subchain. -/
theorem bipartiteAcrossBond_halfChainSpinFlip (L : ℕ) (j : Fin (L - 1)) :
    bipartiteAcrossBond L j (halfChainSpinFlip L j) =
      (1 : Matrix (Fin (j.1 + 1) → Fin 2) (Fin (j.1 + 1) → Fin 2) ℂ) ⊗ₖ
        rightHalfParity L j := by
  ext ⟨aL, aR⟩ ⟨bL, bR⟩
  rw [bipartiteAcrossBond_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    halfChainSpinFlip_def, tensorSite_apply,
    ← Fintype.prod_equiv (siteSplitEquiv L j) _ _ fun _x ↦ rfl, Fintype.prod_sum_type,
    Matrix.kroneckerMap_apply]
  congr 1
  · rw [← tensorSite_one, tensorSite_apply]
    refine Finset.prod_congr rfl fun rL _hr ↦ ?_
    have hnot : ¬(j.1 < (siteSplitEquiv L j (Sum.inl rL)).1) := by
      rw [siteSplitEquiv_inl]; dsimp; have := rL.isLt; omega
    rw [ite_eq_right hnot]
    have hl : (spinSplitEquiv L j).symm (aL, aR) (siteSplitEquiv L j (Sum.inl rL)) = aL rL := by
      rw [spinSplitEquiv_symm_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    have hr : (spinSplitEquiv L j).symm (bL, bR) (siteSplitEquiv L j (Sum.inl rL)) = bL rL := by
      rw [spinSplitEquiv_symm_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    rw [hl, hr]
  · rw [rightHalfParity_def, parityOp_def, tensorSite_apply]
    refine Finset.prod_congr rfl fun rR _hr ↦ ?_
    have hlt : j.1 < (siteSplitEquiv L j (Sum.inr rR)).1 := by
      rw [siteSplitEquiv_inr]; dsimp; omega
    rw [ite_eq_left hlt]
    have hl : (spinSplitEquiv L j).symm (aL, aR) (siteSplitEquiv L j (Sum.inr rR)) = aR rR := by
      rw [spinSplitEquiv_symm_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    have hr : (spinSplitEquiv L j).symm (bL, bR) (siteSplitEquiv L j (Sum.inr rR)) = bR rR := by
      rw [spinSplitEquiv_symm_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    rw [hl, hr]

private lemma bipartiteAcrossBond_xRotSite_bondRight (L : ℕ) (j : Fin (L - 1)) :
    bipartiteAcrossBond L j (xRotSite L (bondRight j)) =
      (1 : Matrix (Fin (j.1 + 1) → Fin 2) (Fin (j.1 + 1) → Fin 2) ℂ) ⊗ₖ
        xRotSite (L - (j.1 + 1)) ⟨0, by have hj := j.isLt; omega⟩ := by
  let r0 : Fin (L - (j.1 + 1)) := ⟨0, by have hj := j.isLt; omega⟩
  have hsite : bondRight j = siteSplitEquiv L j (Sum.inr r0) :=
    Fin.ext (by simp [siteSplitEquiv_inr, r0])
  ext ⟨aL, aR⟩ ⟨bL, bR⟩
  rw [bipartiteAcrossBond_def, Matrix.reindex_apply, Matrix.submatrix_apply, xRotSite_def,
    siteOp_apply, ← Fintype.prod_equiv (siteSplitEquiv L j) _ _ fun _x ↦ rfl,
    Fintype.prod_sum_type, Matrix.kroneckerMap_apply]
  congr 1
  · rw [← tensorSite_one, tensorSite_apply]
    refine Finset.prod_congr rfl fun rL _hr ↦ ?_
    have hne : siteSplitEquiv L j (Sum.inl rL) ≠ bondRight j :=
      Fin.ne_of_val_ne (by simp [siteSplitEquiv_inl]; omega)
    simp only [spinSplitEquiv_symm_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      Function.update_of_ne hne]
  · rw [xRotSite_def, siteOp_apply]
    refine Finset.prod_congr rfl fun rR _hr ↦ ?_
    simp only [spinSplitEquiv_symm_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    by_cases hr : rR = r0
    · subst hr; rw [← hsite, Function.update_self]; dsimp only [r0]; rw [Function.update_self]
    · have hne : siteSplitEquiv L j (Sum.inr rR) ≠ bondRight j :=
        Fin.ne_of_val_ne (by simp [siteSplitEquiv_inr, Fin.ext_iff] at hr ⊢; omega)
      rw [Function.update_of_ne hne, Function.update_of_ne hr]

private lemma bipartiteAcrossBond_mul {L : ℕ} (j : Fin (L - 1))
    (A B : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) :
    bipartiteAcrossBond L j (A * B) = bipartiteAcrossBond L j A * bipartiteAcrossBond L j B := by
  ext p q
  simp only [bipartiteAcrossBond_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.mul_apply]
  exact (Fintype.sum_equiv (spinSplitEquiv L j).symm _ _ fun _x ↦ rfl).symm

private lemma bipartiteAcrossBond_conjTranspose {L : ℕ} (j : Fin (L - 1))
    (A : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) :
    bipartiteAcrossBond L j Aᴴ = (bipartiteAcrossBond L j A)ᴴ := by
  ext p q; rfl

private lemma logNegativity_one_kronecker_unitary {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {U : Matrix n n ℂ} (hU1 : U * Uᴴ = 1) (ρ : Matrix (m × n) (m × n) ℂ) :
    logNegativity (((1 : Matrix m m ℂ) ⊗ₖ U) * ρ * ((1 : Matrix m m ℂ) ⊗ₖ U)ᴴ) =
      logNegativity ρ := by
  let V : Matrix (m × n) (m × n) ℂ := (1 : Matrix m m ℂ) ⊗ₖ Uᴴᵀ
  have hV_adj : (1 : Matrix m m ℂ) ⊗ₖ Uᵀ = Vᴴ := by
    ext ⟨i, k⟩ ⟨a, b⟩
    change (1 : Matrix m m ℂ) i a * U b k = star ((1 : Matrix m m ℂ) a i * star (U b k))
    by_cases hia : i = a
    · subst hia; simp
    · simp [hia, eq_comm]
  have hV_mem : V ∈ Matrix.unitaryGroup (m × n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← hV_adj,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.transpose_mul, hU1,
      Matrix.transpose_one, Matrix.one_kronecker_one]
  let W : Matrix.unitaryGroup (m × n) ℂ := ⟨V, hV_mem⟩
  have hW_star : ((star W : Matrix.unitaryGroup (m × n) ℂ) : Matrix (m × n) (m × n) ℂ) =
      (1 : Matrix m m ℂ) ⊗ₖ Uᵀ := by
    simpa [W, Matrix.star_eq_conjTranspose] using hV_adj.symm
  have hpt : partialTransposeRight
        (((1 : Matrix m m ℂ) ⊗ₖ U) * ρ * ((1 : Matrix m m ℂ) ⊗ₖ U)ᴴ) =
      (W : Matrix (m × n) (m × n) ℂ) * partialTransposeRight ρ *
        ((star W : Matrix.unitaryGroup (m × n) ℂ) : Matrix (m × n) (m × n) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      partialTransposeRight_kronecker_mul, hW_star]
  rw [logNegativity_def, logNegativity_def, hpt, Matrix.traceNorm_mul_unitary,
    Matrix.traceNorm_unitary_mul]

private lemma partialTraceRight_one_kronecker_conj {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (ρ : Matrix (m × n) (m × n) ℂ) :
    Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ U) * ρ * ((1 : Matrix m m ℂ) ⊗ₖ U)ᴴ) =
      Matrix.partialTraceRight ρ := by
  ext a b
  rw [Matrix.partialTraceRight_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have h1 : ∀ k : n,
      ((((1 : Matrix m m ℂ) ⊗ₖ U) * ρ * ((1 : Matrix m m ℂ) ⊗ₖ Uᴴ)) (a, k) (b, k)) =
      ∑ y₁ : n, ∑ y : n, U k y₁ * ρ (a, y₁) (b, y) * Uᴴ y k := by
    intro k; rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, one_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _hy ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro x₁ _hx₁ hxa; simp [hxa.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro x _hx hxb; simp [hxb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  simp_rw [h1]; rw [Finset.sum_comm]
  have h2 : (∑ y₁ : n, ∑ k : n, ∑ y : n, U k y₁ * ρ (a, y₁) (b, y) * Uᴴ y k) =
      ∑ y₁ : n, ∑ y : n, ρ (a, y₁) (b, y) * (Uᴴ * U) y y₁ := by
    refine Finset.sum_congr rfl fun y₁ _hy₁ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _hy ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _hk ↦ ?_; ring
  rw [h2, hU]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  exact (Matrix.partialTraceRight_apply ρ a b).symm

private lemma gibbsDensity_energyDefect_neg_bipartite (L : ℕ) (j : Fin (L - 1)) (b : ℂ) (ε : ℝ) :
    bipartiteAcrossBond L j (Matrix.gibbsDensity (energyDefectHamiltonian L j (-b)) ε) =
      (1 ⊗ₖ rightHalfParity L j) *
        bipartiteAcrossBond L j (Matrix.gibbsDensity (energyDefectHamiltonian L j b) ε) *
        (1 ⊗ₖ rightHalfParity L j)ᴴ := by
  have hU : halfChainSpinFlip L j * (halfChainSpinFlip L j)ᴴ = 1 ∧
      (halfChainSpinFlip L j)ᴴ * halfChainSpinFlip L j = 1 := by
    rw [(halfChainSpinFlip_isHermitian L j).eq, halfChainSpinFlip_mul_self]; exact ⟨rfl, rfl⟩
  rw [← halfChainSpinFlip_conj_energyDefectHamiltonian L j b,
    gibbsDensity_conj_of_unitary hU.1 hU.2, bipartiteAcrossBond_mul, bipartiteAcrossBond_mul,
    bipartiteAcrossBond_conjTranspose, bipartiteAcrossBond_halfChainSpinFlip L j]

/-- Invariance of bipartite logarithmic negativity across bond `j` under defect sign reversal
$b \mapsto -b$ for the Gibbs state of `energyDefectHamiltonian L j b`. -/
theorem logNegativity_bipartiteAcrossBond_gibbsDensity_energyDefect_neg
    (L : ℕ) (j : Fin (L - 1)) (b : ℂ) (ε : ℝ) :
    logNegativity
        (bipartiteAcrossBond L j (Matrix.gibbsDensity (energyDefectHamiltonian L j (-b)) ε)) =
      logNegativity
        (bipartiteAcrossBond L j (Matrix.gibbsDensity (energyDefectHamiltonian L j b) ε)) := by
  rw [gibbsDensity_energyDefect_neg_bipartite]
  exact logNegativity_one_kronecker_unitary (rightHalfParity_unitary L j).1 _

/-- At antiferromagnetic defect coupling $b = -1$, the bipartite logarithmic negativity across bond
`j` of the Gibbs state equals that of the homogeneous open chain `tfimOpen L`. -/
theorem logNegativity_bipartiteAcrossBond_gibbsDensity_energyDefect_neg_one
    (L : ℕ) (j : Fin (L - 1)) (ε : ℝ) :
    logNegativity
        (bipartiteAcrossBond L j (Matrix.gibbsDensity (energyDefectHamiltonian L j (-1)) ε)) =
      logNegativity
        (bipartiteAcrossBond L j (Matrix.gibbsDensity (tfimOpen L) ε)) := by
  rw [logNegativity_bipartiteAcrossBond_gibbsDensity_energyDefect_neg L j 1 ε,
    energyDefectHamiltonian_one]

/-- Invariance of the left-half reduced von Neumann entropy across bond `j` under defect sign
reversal $b \mapsto -b$ for the Gibbs state of `energyDefectHamiltonian L j b`. -/
theorem vonNeumannEntropy_leftHalf_gibbsDensity_energyDefect_neg
    (L : ℕ) (j : Fin (L - 1)) (b : ℂ) (ε : ℝ) :
    (Matrix.partialTraceRight (bipartiteAcrossBond L j
        (Matrix.gibbsDensity (energyDefectHamiltonian L j (-b)) ε))).vonNeumannEntropy =
      (Matrix.partialTraceRight (bipartiteAcrossBond L j
        (Matrix.gibbsDensity (energyDefectHamiltonian L j b) ε))).vonNeumannEntropy := by
  rw [gibbsDensity_energyDefect_neg_bipartite,
    partialTraceRight_one_kronecker_conj (rightHalfParity_unitary L j).2]

/-- At antiferromagnetic defect coupling $b = -1$, the left-half reduced von Neumann entropy across
bond `j` of the Gibbs state equals that of the homogeneous open chain `tfimOpen L`. -/
theorem vonNeumannEntropy_leftHalf_gibbsDensity_energyDefect_neg_one
    (L : ℕ) (j : Fin (L - 1)) (ε : ℝ) :
    (Matrix.partialTraceRight (bipartiteAcrossBond L j
        (Matrix.gibbsDensity (energyDefectHamiltonian L j (-1)) ε))).vonNeumannEntropy =
      (Matrix.partialTraceRight
        (bipartiteAcrossBond L j (Matrix.gibbsDensity (tfimOpen L) ε))).vonNeumannEntropy := by
  rw [vonNeumannEntropy_leftHalf_gibbsDensity_energyDefect_neg L j 1 ε,
    energyDefectHamiltonian_one]

/-- At severed defect coupling $b = 0$, the Gibbs thermal state factors across bond `j`, so its
bipartite logarithmic negativity vanishes identically. -/
theorem logNegativity_bipartiteAcrossBond_gibbsDensity_energyDefect_zero
    (L : ℕ) (j : Fin (L - 1)) (ε : ℝ) :
    logNegativity
        (bipartiteAcrossBond L j (Matrix.gibbsDensity (energyDefectHamiltonian L j 0) ε)) =
      0 := by
  have : Nonempty (Fin (j.1 + 1) → Fin 2) := ⟨fun _k ↦ 0⟩
  have : Nonempty (Fin (L - (j.1 + 1)) → Fin 2) := ⟨fun _k ↦ 0⟩
  rw [bipartiteAcrossBond_def, reindex_spinSplitEquiv_gibbsDensity_zero]
  exact logNegativity_kronecker
    ((isHermitian_tfimOpen (j.1 + 1)).isDensityMatrix_gibbsDensity ε)
    ((isHermitian_tfimOpen (L - (j.1 + 1))).isDensityMatrix_gibbsDensity ε)

private lemma xRotSite_unitary' (L : ℕ) (i : Fin L) :
    xRotSite L i * (xRotSite L i)ᴴ = 1 ∧ (xRotSite L i)ᴴ * xRotSite L i = 1 := by
  have hx1 : xRot2 * xRot2ᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using xRot2_mem_unitaryGroup
  have hx2 : xRot2ᴴ * xRot2 = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using xRot2_mem_unitaryGroup
  exact ⟨by rw [xRotSite_def, siteOp_conjTranspose, siteOp_mul, hx1, siteOp_one],
    by rw [xRotSite_def, siteOp_conjTranspose, siteOp_mul, hx2, siteOp_one]⟩

/-- The half-chain spin-flip unitary maps every $E$-eigenstate of `energyDefectHamiltonian L j b`
to an $E$-eigenstate of `energyDefectHamiltonian L j (-b)`. -/
theorem energyDefectHamiltonian_neg_mulVec_halfChainSpinFlip
    (L : ℕ) (j : Fin (L - 1)) (b E : ℂ) {v : (Fin L → Fin 2) → ℂ}
    (hv : energyDefectHamiltonian L j b *ᵥ v = E • v) :
    energyDefectHamiltonian L j (-b) *ᵥ (halfChainSpinFlip L j *ᵥ v) =
      E • (halfChainSpinFlip L j *ᵥ v) := by
  have hU : (halfChainSpinFlip L j)ᴴ * halfChainSpinFlip L j = 1 := by
    rw [(halfChainSpinFlip_isHermitian L j).eq, halfChainSpinFlip_mul_self]
  rw [← halfChainSpinFlip_conj_energyDefectHamiltonian L j b, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, hU, Matrix.mul_one, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]

/-- The local $\pi/2$ $x$-rotation on site `bondRight j` maps every $E$-eigenstate of
`dualityDefectHamiltonian L j b` to an $E$-eigenstate of `dualityDefectHamiltonianOA L j b`. -/
theorem dualityDefectHamiltonianOA_mulVec_xRotSite
    (L : ℕ) (j : Fin (L - 1)) (b E : ℂ) {v : (Fin L → Fin 2) → ℂ}
    (hv : dualityDefectHamiltonian L j b *ᵥ v = E • v) :
    dualityDefectHamiltonianOA L j b *ᵥ (xRotSite L (bondRight j) *ᵥ v) =
      E • (xRotSite L (bondRight j) *ᵥ v) := by
  have hU := (xRotSite_unitary' L (bondRight j)).2
  rw [← xRotSite_conj_dualityDefectHamiltonian L j b, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, hU, Matrix.mul_one, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]

/-- Conjugating any spin-chain operator `ρ` (such as a pure ground-state projector
`|ψ⟩⟨ψ|`) by `halfChainSpinFlip L j` preserves bipartite logarithmic negativity across bond `j`. -/
theorem logNegativity_bipartiteAcrossBond_halfChainSpinFlip_conj
    (L : ℕ) (j : Fin (L - 1)) (ρ : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) :
    logNegativity
        (bipartiteAcrossBond L j (halfChainSpinFlip L j * ρ * (halfChainSpinFlip L j)ᴴ)) =
      logNegativity (bipartiteAcrossBond L j ρ) := by
  rw [bipartiteAcrossBond_mul, bipartiteAcrossBond_mul, bipartiteAcrossBond_conjTranspose,
    bipartiteAcrossBond_halfChainSpinFlip L j]
  exact logNegativity_one_kronecker_unitary (rightHalfParity_unitary L j).1 _

/-- Conjugating any spin-chain operator `ρ` by `halfChainSpinFlip L j` preserves the left-half
reduced von Neumann entropy across bond `j`. -/
theorem vonNeumannEntropy_leftHalf_bipartiteAcrossBond_halfChainSpinFlip_conj
    (L : ℕ) (j : Fin (L - 1)) (ρ : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) :
    (Matrix.partialTraceRight (bipartiteAcrossBond L j
        (halfChainSpinFlip L j * ρ * (halfChainSpinFlip L j)ᴴ))).vonNeumannEntropy =
      (Matrix.partialTraceRight (bipartiteAcrossBond L j ρ)).vonNeumannEntropy := by
  rw [bipartiteAcrossBond_mul, bipartiteAcrossBond_mul, bipartiteAcrossBond_conjTranspose,
    bipartiteAcrossBond_halfChainSpinFlip L j,
    partialTraceRight_one_kronecker_conj (rightHalfParity_unitary L j).2]

/-- Conjugating any spin-chain operator `ρ` by `xRotSite L (bondRight j)` preserves bipartite
logarithmic negativity across bond `j`. -/
theorem logNegativity_bipartiteAcrossBond_xRotSite_conj
    (L : ℕ) (j : Fin (L - 1)) (ρ : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) :
    logNegativity (bipartiteAcrossBond L j
        (xRotSite L (bondRight j) * ρ * (xRotSite L (bondRight j))ᴴ)) =
      logNegativity (bipartiteAcrossBond L j ρ) := by
  rw [bipartiteAcrossBond_mul, bipartiteAcrossBond_mul, bipartiteAcrossBond_conjTranspose,
    bipartiteAcrossBond_xRotSite_bondRight L j]
  exact logNegativity_one_kronecker_unitary
    (xRotSite_unitary' (L - (j.1 + 1)) ⟨0, by have hj := j.isLt; omega⟩).1 _

/-- Conjugating any spin-chain operator `ρ` by `xRotSite L (bondRight j)` preserves the left-half
reduced von Neumann entropy across bond `j`. -/
theorem vonNeumannEntropy_leftHalf_bipartiteAcrossBond_xRotSite_conj
    (L : ℕ) (j : Fin (L - 1)) (ρ : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) :
    (Matrix.partialTraceRight (bipartiteAcrossBond L j
        (xRotSite L (bondRight j) * ρ * (xRotSite L (bondRight j))ᴴ))).vonNeumannEntropy =
      (Matrix.partialTraceRight (bipartiteAcrossBond L j ρ)).vonNeumannEntropy := by
  rw [bipartiteAcrossBond_mul, bipartiteAcrossBond_mul, bipartiteAcrossBond_conjTranspose,
    bipartiteAcrossBond_xRotSite_bondRight L j,
    partialTraceRight_one_kronecker_conj
      (xRotSite_unitary' (L - (j.1 + 1)) ⟨0, by have hj := j.isLt; omega⟩).2]

private lemma gibbsDensity_dualityDefectOA_bipartite (L : ℕ) (j : Fin (L - 1)) (b : ℂ) (ε : ℝ) :
    bipartiteAcrossBond L j (Matrix.gibbsDensity (dualityDefectHamiltonianOA L j b) ε) =
      (1 ⊗ₖ xRotSite (L - (j.1 + 1)) ⟨0, by have hj := j.isLt; omega⟩) *
        bipartiteAcrossBond L j (Matrix.gibbsDensity (dualityDefectHamiltonian L j b) ε) *
        (1 ⊗ₖ xRotSite (L - (j.1 + 1)) ⟨0, by have hj := j.isLt; omega⟩)ᴴ := by
  have hU := xRotSite_unitary' L (bondRight j)
  rw [← xRotSite_conj_dualityDefectHamiltonian L j b,
    gibbsDensity_conj_of_unitary hU.1 hU.2, bipartiteAcrossBond_mul, bipartiteAcrossBond_mul,
    bipartiteAcrossBond_conjTranspose, bipartiteAcrossBond_xRotSite_bondRight L j]

/-- The Oshikawa–Affleck local $\pi/2$ $x$-rotation on site `bondRight j` preserves the bipartite
logarithmic negativity across bond `j` of the duality defect Gibbs state. -/
theorem logNegativity_bipartiteAcrossBond_gibbsDensity_dualityDefectOA
    (L : ℕ) (j : Fin (L - 1)) (b : ℂ) (ε : ℝ) :
    logNegativity
        (bipartiteAcrossBond L j
          (Matrix.gibbsDensity (dualityDefectHamiltonianOA L j b) ε)) =
      logNegativity
        (bipartiteAcrossBond L j (Matrix.gibbsDensity (dualityDefectHamiltonian L j b) ε)) := by
  rw [gibbsDensity_dualityDefectOA_bipartite]
  exact logNegativity_one_kronecker_unitary
    (xRotSite_unitary' (L - (j.1 + 1)) ⟨0, by have hj := j.isLt; omega⟩).1 _

/-- The Oshikawa–Affleck local $\pi/2$ $x$-rotation on site `bondRight j` preserves the left-half
reduced von Neumann entropy across bond `j` of the duality defect Gibbs state. -/
theorem vonNeumannEntropy_leftHalf_gibbsDensity_dualityDefectOA
    (L : ℕ) (j : Fin (L - 1)) (b : ℂ) (ε : ℝ) :
    (Matrix.partialTraceRight (bipartiteAcrossBond L j
        (Matrix.gibbsDensity (dualityDefectHamiltonianOA L j b) ε))).vonNeumannEntropy =
      (Matrix.partialTraceRight (bipartiteAcrossBond L j
        (Matrix.gibbsDensity (dualityDefectHamiltonian L j b) ε))).vonNeumannEntropy := by
  rw [gibbsDensity_dualityDefectOA_bipartite,
    partialTraceRight_one_kronecker_conj
      (xRotSite_unitary' (L - (j.1 + 1)) ⟨0, by have hj := j.isLt; omega⟩).2]

end BipartitePureAndSpinChain

/-! ### Part 2: Conformal Entanglement Entropy & Logarithmic Negativity Scaling Laws -/

section ScalingLaws

/-- Central charge $c = 1/2$ of the critical transverse-field Ising conformal field theory. -/
def isingCentralCharge : ℝ := 1 / 2
theorem isingCentralCharge_def : isingCentralCharge = 1 / 2 := by rfl

/-- Infinite-system entanglement entropy scaling $\mathcal{S}(l) = \frac{c}{3}\ln l + S_0$ for a
contiguous block of length $l$. -/
def infiniteBlockEE (c S₀ l : ℝ) : ℝ := (c / 3) * Real.log l + S₀
theorem infiniteBlockEE_def (c S₀ l : ℝ) :
    infiniteBlockEE c S₀ l = (c / 3) * Real.log l + S₀ := by rfl

/-- Finite-size entanglement entropy scaling $\mathcal{S}(L, l) =
\frac{c}{3}\ln\ell_{\mathrm{chord}}(L, l) + S_0$ for a block of length $l$ in a chain of length
$L$. -/
def finiteBlockEE (c S₀ L l : ℝ) : ℝ := (c / 3) * Real.log (chordLength L l) + S₀
theorem finiteBlockEE_def (c S₀ L l : ℝ) :
    finiteBlockEE c S₀ L l = (c / 3) * Real.log (chordLength L l) + S₀ := by rfl

/-- Nonlocal zero-mode offset $\frac{1}{2}\Delta S(1 - l / L)$ in the finite-size symmetric
entanglement entropy of a duality defect. -/
def symmetricDualityOffset (L l : ℝ) : ℝ := (1 / 2 : ℝ) * klichRoyDeltaS (1 - l / L)
theorem symmetricDualityOffset_def (L l : ℝ) :
    symmetricDualityOffset L l = (1 / 2 : ℝ) * klichRoyDeltaS (1 - l / L) := by rfl

/-- Finite-size symmetric entanglement entropy around a duality defect, combining chord-length
logarithmic scaling with the Klich–Roy zero-mode offset. -/
def symmetricDualityEE (c S₀ L l : ℝ) : ℝ :=
  finiteBlockEE c S₀ L l + symmetricDualityOffset L l
theorem symmetricDualityEE_def (c S₀ L l : ℝ) :
    symmetricDualityEE c S₀ L l = finiteBlockEE c S₀ L l + symmetricDualityOffset L l := by rfl

/-- Infinite-system interface entanglement entropy scaling
$\mathcal{S}_{\mathrm{I}}(l) = \frac{c_{\mathrm{eff}} + c}{6}\ln l + S_0'$ when the defect sits
at one boundary of the subsystem. -/
def interfaceEEInfinite (c ceffVal S₀' l : ℝ) : ℝ :=
  ((ceffVal + c) / 6) * Real.log l + S₀'
theorem interfaceEEInfinite_def (c ceffVal S₀' l : ℝ) :
    interfaceEEInfinite c ceffVal S₀' l = ((ceffVal + c) / 6) * Real.log l + S₀' := by rfl

/-- Finite-size half-chain interface entanglement entropy scaling
$\mathcal{S}_{\mathrm{I}}(L) = \frac{c_{\mathrm{eff}}}{6}\ln L + S_0''$. -/
def interfaceEEFinite (ceffVal S₀'' L : ℝ) : ℝ :=
  (ceffVal / 6) * Real.log L + S₀''
theorem interfaceEEFinite_def (ceffVal S₀'' L : ℝ) :
    interfaceEEFinite ceffVal S₀'' L = (ceffVal / 6) * Real.log L + S₀'' := by rfl

/-- Finite-size open-boundary entanglement entropy scaling
$\mathcal{S}(l) = \frac{c}{6}\ln\!\left(\frac{2L}{\pi}\sin\frac{\pi l}{L}\right) + S_0$ for a
bipartition at position $l$ in the absence of a defect. -/
def noDefectBipartitionEE (c S₀ L l : ℝ) : ℝ :=
  (c / 6) * Real.log ((2 * L / Real.pi) * Real.sin (Real.pi * l / L)) + S₀
theorem noDefectBipartitionEE_def (c S₀ L l : ℝ) :
    noDefectBipartitionEE c S₀ L l =
      (c / 6) * Real.log ((2 * L / Real.pi) * Real.sin (Real.pi * l / L)) + S₀ := by rfl

/-- Infinite-system logarithmic negativity scaling
$\mathcal{E}(l) = -\frac{\tilde{c}_{\mathrm{eff}}}{4}\ln l + \mathcal{E}_0$ between two
semi-infinite blocks separated by an interval of length $l$. -/
def infiniteLogEN (ceffTilde E₀ l : ℝ) : ℝ := -(ceffTilde / 4) * Real.log l + E₀
theorem infiniteLogEN_def (ceffTilde E₀ l : ℝ) :
    infiniteLogEN ceffTilde E₀ l = -(ceffTilde / 4) * Real.log l + E₀ := by rfl

/-- Finite-size logarithmic negativity scaling
$\mathcal{E}(L, l) = -\frac{\tilde{c}_{\mathrm{eff}}}{4}\ln\ell_{\mathrm{chord}}(L, l) +
\mathcal{E}_0$ between two boundary blocks separated by an interval of length $l$ in a chain of
length $L$. -/
def finiteLogEN (ceffTilde E₀ L l : ℝ) : ℝ :=
  -(ceffTilde / 4) * Real.log (chordLength L l) + E₀
theorem finiteLogEN_def (ceffTilde E₀ L l : ℝ) :
    finiteLogEN ceffTilde E₀ L l = -(ceffTilde / 4) * Real.log (chordLength L l) + E₀ := by rfl

/-- Each entanglement cut of an interval contributes $c / 6$ to the logarithmic scaling coefficient,
summing to $(c + c) / 6 = c / 3$. -/
theorem infiniteBlockEE_eq_two_cuts (c S₀ l : ℝ) :
    ((c + c) / 6) * Real.log l + S₀ = infiniteBlockEE c S₀ l := by
  rw [infiniteBlockEE_def]; ring

/-- At the midpoint bipartition $l = L / 2$ ($L > 0$), the open-boundary no-defect entanglement
entropy reduces to `interfaceEEFinite` with shifted constant $S_0 + \frac{c}{6}\ln(2/\pi)$. -/
theorem noDefectBipartitionEE_half (c S₀ : ℝ) {L : ℝ} (hL : 0 < L) :
    noDefectBipartitionEE c S₀ L (L / 2) =
      interfaceEEFinite c (S₀ + (c / 6) * Real.log (2 / Real.pi)) L := by
  rw [noDefectBipartitionEE_def, interfaceEEFinite_def]
  have harg : Real.pi * (L / 2) / L = Real.pi / 2 := by field_simp [hL.ne']
  have hprod : (2 * L / Real.pi) * Real.sin (Real.pi * (L / 2) / L) = (2 / Real.pi) * L := by
    rw [harg, Real.sin_pi_div_two, mul_one]; ring
  rw [hprod, Real.log_mul (by positivity) hL.ne']; ring

/-- Universal half-chain interface entanglement entropy offset difference
$\Delta S_0'' = \frac{1}{2}\Delta S(1/2) = -\frac{1}{4} + \frac{1}{2}\ln 2$ at the topological
duality defect point. -/
theorem interfaceEEFinite_topological_offset_diff (S₀ L : ℝ) :
    interfaceEEFinite isingCentralCharge (S₀ + (1 / 2 : ℝ) * klichRoyDeltaS (1 / 2)) L -
        interfaceEEFinite isingCentralCharge S₀ L =
      -1 / 4 + (1 / 2 : ℝ) * Real.log 2 := by
  rw [interfaceEEFinite_def, interfaceEEFinite_def, half_klichRoyDeltaS_half]; ring

private lemma integrableOn_t_div_exp_two_pi_sub_one' :
    IntegrableOn (fun t : ℝ ↦ t / (Real.exp (2 * Real.pi * t) - 1)) (Set.Ioi 0) := by
  by_contra hnot
  have hval := Real.integral_t_div_exp_two_pi_sub_one
  rw [MeasureTheory.integral_undef hnot] at hval; norm_num at hval

private lemma coth_sub_one_eq_two_div_exp' {u : ℝ} (hu : 0 < u) :
    Real.coth u - 1 = 2 / (Real.exp (2 * u) - 1) := by
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, div_div_div_cancel_right₀ two_ne_zero,
    Real.exp_neg, show Real.exp (2 * u) = Real.exp u ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]
  have hexp_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have h1 : Real.exp u - (Real.exp u)⁻¹ ≠ 0 := by
    have hinv : (Real.exp u)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hexp_gt; linarith
  have h2 : Real.exp u ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [(Real.exp_pos u).ne', h1, h2]; ring

private lemma abs_tanh_le_self' (u : ℝ) : |Real.tanh u| ≤ |u| := by
  have hnn : ∀ v : ℝ, 0 ≤ v → Real.tanh v ≤ v := fun v hv ↦ by
    have hmvt := (convex_Ici (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le
      Real.continuous_tanh.continuousOn
      (fun y _hy ↦ (Real.hasDerivAt_tanh y).differentiableAt.differentiableWithinAt)
      (fun y _hy ↦ by
        rw [Real.deriv_tanh]
        have hcosh : 1 ≤ Real.cosh y := Real.one_le_cosh y
        exact div_le_one_of_le₀ (by nlinarith) (by positivity))
      (0 : ℝ) (by simp) v hv
    simpa using hmvt hv
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg (Real.tanh_nonneg hu), abs_of_nonneg hu]; exact hnn u hu
  · have hneg : 0 ≤ -u := neg_nonneg.mpr hu
    calc |Real.tanh u| = |Real.tanh (-u)| := by rw [Real.tanh_neg, abs_neg]
      _ ≤ |-u| := by
        rw [abs_of_nonneg (Real.tanh_nonneg hneg), abs_of_nonneg hneg]
        exact hnn _ hneg
      _ = |u| := abs_neg u

/-- Global continuity of the Klich–Roy zero-mode entanglement contribution $\Delta S : \mathbb{R}
\to \mathbb{R}$ via Lebesgue dominated convergence. -/
theorem continuous_klichRoyDeltaS : Continuous klichRoyDeltaS := by
  let F : ℝ → ℝ → ℝ := fun x h ↦
    Real.tanh (Real.pi * x * h) * (Real.coth (Real.pi * h) - 1)
  have hint_cont : Continuous fun x : ℝ ↦ ∫ h in Set.Ioi (0 : ℝ), F x h := by
    rw [continuous_iff_continuousAt]; intro x₀
    let bound : ℝ → ℝ := fun h ↦
      (2 * Real.pi * (|x₀| + 1)) * (h / (Real.exp (2 * Real.pi * h) - 1))
    have hF_meas : ∀ᶠ x in 𝓝 x₀,
        AEStronglyMeasurable (F x) (volume.restrict (Set.Ioi 0)) :=
      Eventually.of_forall fun x ↦ (integrableOn_klichRoyIntegrand x).aestronglyMeasurable
    have h_bound : ∀ᶠ x in 𝓝 x₀,
        ∀ᵐ h ∂(volume.restrict (Set.Ioi 0)), ‖F x h‖ ≤ bound h := by
      filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
      have hx_abs : |x| ≤ |x₀| + 1 := by
        have hdist : |x - x₀| < 1 := Real.dist_eq x x₀ ▸ hx
        calc |x| = |(x - x₀) + x₀| := by ring_nf
          _ ≤ |x - x₀| + |x₀| := abs_add_le _ _
          _ ≤ 1 + |x₀| := by linarith
          _ = |x₀| + 1 := by ring
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
      have hh_pos : 0 < h := hh
      have hpih : 0 < Real.pi * h := mul_pos Real.pi_pos hh_pos
      have hcoth_nn : 0 ≤ Real.coth (Real.pi * h) - 1 := by
        linarith [Real.one_lt_coth_of_pos hpih]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoth_nn, coth_sub_one_eq_two_div_exp' hpih]
      have htanh : |Real.tanh (Real.pi * x * h)| ≤ Real.pi * (|x₀| + 1) * h := by
        calc |Real.tanh (Real.pi * x * h)|
            ≤ |Real.pi * x * h| := abs_tanh_le_self' _
          _ = Real.pi * |x| * h := by
              rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hh_pos]
          _ ≤ Real.pi * (|x₀| + 1) * h := by gcongr
      have hexp2 : 1 < Real.exp (2 * (Real.pi * h)) := Real.one_lt_exp_iff.mpr (by positivity)
      calc |Real.tanh (Real.pi * x * h)| * (2 / (Real.exp (2 * (Real.pi * h)) - 1))
          ≤ (Real.pi * (|x₀| + 1) * h) * (2 / (Real.exp (2 * (Real.pi * h)) - 1)) :=
            mul_le_mul_of_nonneg_right htanh (by positivity)
        _ = bound h := by dsimp [bound]; ring_nf
    exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
      (integrableOn_t_div_exp_two_pi_sub_one'.const_mul (2 * Real.pi * (|x₀| + 1)))
      (Eventually.of_forall fun h ↦ ((Real.continuous_tanh.comp
        ((continuous_const.mul continuous_id).mul_const h)).mul_const _).continuousAt)
  rw [show klichRoyDeltaS = fun x : ℝ ↦ Real.pi * x * ∫ h in Set.Ioi (0 : ℝ), F x h from
    funext klichRoyDeltaS_def]
  exact (continuous_const.mul continuous_id).mul hint_cont

/-- In the thermodynamic limit $L \to \infty$ at fixed subsystem size $l$, the finite-size
symmetric duality offset converges to $\frac{1}{2}\ln 2$. -/
theorem tendsto_symmetricDualityOffset_atTop (l : ℝ) :
    Filter.Tendsto (fun L : ℝ ↦ symmetricDualityOffset L l)
      Filter.atTop (nhds ((1 / 2 : ℝ) * Real.log 2)) := by
  have hfrac : Filter.Tendsto (fun L : ℝ ↦ 1 - l / L) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := l)).div_atTop tendsto_id)
  have hdelta : Filter.Tendsto (fun L : ℝ ↦ klichRoyDeltaS (1 - l / L))
      Filter.atTop (nhds (Real.log 2)) := by
    rw [← klichRoyDeltaS_one]
    exact continuous_klichRoyDeltaS.continuousAt.tendsto.comp hfrac
  simpa [symmetricDualityOffset_def] using hdelta.const_mul (1 / 2 : ℝ)

/-- In the full-chain limit $x = 1 - l / L \to 0^+$, the symmetric duality offset vanishes
quadratically as $\frac{\pi^2}{24} x^2$. -/
theorem tendsto_symmetricDualityOffset_full_chain :
    Filter.Tendsto (fun x : ℝ ↦ ((1 / 2 : ℝ) * klichRoyDeltaS x) / x ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 24)) := by
  have hlim : Filter.Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * (klichRoyDeltaS x / x ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2 : ℝ) * (Real.pi ^ 2 / 12))) :=
    tendsto_klichRoyDeltaS_div_sq.const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (Real.pi ^ 2 / 12) = Real.pi ^ 2 / 24 := by ring
  rw [hval] at hlim
  exact hlim.congr fun x ↦ by ring

private lemma tendsto_chordLength_atTop {l : ℝ} (hl : 0 < l) :
    Filter.Tendsto (fun L : ℝ ↦ chordLength L l) Filter.atTop (nhds l) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  refine ⟨max l (Real.sqrt (Real.pi ^ 2 * l ^ 3 / (6 * ε)) + 1), fun L hL ↦ ?_⟩
  have hlL : l ≤ L := (le_max_left _ _).trans hL
  have hL_pos : 0 < L := hl.trans_le hlL
  have hsqrt : Real.sqrt (Real.pi ^ 2 * l ^ 3 / (6 * ε)) < L :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hL)
  have hsq_eq : Real.pi ^ 2 * l ^ 3 / (6 * ε) =
      (Real.sqrt (Real.pi ^ 2 * l ^ 3 / (6 * ε))) ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hsq : Real.pi ^ 2 * l ^ 3 / (6 * ε) < L ^ 2 := by
    rw [hsq_eq]; exact pow_lt_pow_left₀ hsqrt (by positivity) two_ne_zero
  have herr : Real.pi ^ 2 * l ^ 3 / (6 * L ^ 2) < ε := by
    rw [div_lt_iff₀ (by positivity)] at hsq ⊢; linarith
  have hb := sub_chordLength_bounds hL_pos hl.le hlL
  rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]; linarith

/-- In the thermodynamic limit $L \to \infty$ at fixed subsystem size $l > 0$, the finite-size
chord-length block entanglement entropy converges to `infiniteBlockEE c S₀ l`. -/
theorem tendsto_finiteBlockEE_atTop (c S₀ : ℝ) {l : ℝ} (hl : 0 < l) :
    Filter.Tendsto (fun L : ℝ ↦ finiteBlockEE c S₀ L l)
      Filter.atTop (nhds (infiniteBlockEE c S₀ l)) := by
  have hlog := (Real.continuousAt_log hl.ne').tendsto.comp (tendsto_chordLength_atTop hl)
  simpa [finiteBlockEE_def, infiniteBlockEE_def] using (hlog.const_mul (c / 3)).add_const S₀

/-- In the thermodynamic limit $L \to \infty$ at fixed separation $l > 0$, the finite-size
chord-length logarithmic negativity converges to `infiniteLogEN ceffTilde E₀ l`. -/
theorem tendsto_finiteLogEN_atTop (ceffTilde E₀ : ℝ) {l : ℝ} (hl : 0 < l) :
    Filter.Tendsto (fun L : ℝ ↦ finiteLogEN ceffTilde E₀ L l)
      Filter.atTop (nhds (infiniteLogEN ceffTilde E₀ l)) := by
  have hlog := (Real.continuousAt_log hl.ne').tendsto.comp (tendsto_chordLength_atTop hl)
  simpa [finiteLogEN_def, infiniteLogEN_def] using
    (hlog.const_mul (-(ceffTilde / 4))).add_const E₀

end ScalingLaws

end Papers.arxiv_2204_03601

end

end
