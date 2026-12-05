module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Lal Bera, Manabendra Nath Bera,
   "Quantum Bayes' Rule Affirms Consistency in Measurement Inferences in Quantum Mechanics",
   arXiv:2207.08623 (v1), https://arxiv.org/abs/2207.08623. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08623.Channels
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Quantum Bayes' Rule, Petz Recovery, and Isometric Prior Independence (`arXiv:2207.08623v1`)

This module formalizes Quantum Bayes' Rule and Petz recovery in Section 2 (Eqs. (2)–(5),
lines 148–162) of Mohit Lal Bera and Manabendra Nath Bera, *Quantum Bayes' Rule Affirms
Consistency in Measurement Inferences in Quantum Mechanics* (`arXiv:2207.08623v1`), proved under
standard Lean axioms:

1. Quantum Bayes' rule $\mathcal{P}_{S|R}^{\bar{\Lambda}} = \mathcal{P}_{R|S}^\Lambda \star
   (\rho_S \otimes \rho_R^{-1})$ (`bayesCondState`, defined via `Matrix.hermitianPseudoInverse` so
   that singular output states are inverted on their support without junk values) and the Petz
   recovery channel $\bar{\Lambda}$ (`petzRecovery`).
2. Complete positivity and trace preservation of Petz recovery (`isCPTP_petzRecovery`), exact
   equivalence $\mathcal{P}_{S|R}^{\bar{\Lambda}} = \mathrm{condStateBwd}\,\bar{\Lambda}$
   (`condStateBwd_petzRecovery`), and exact prior recovery
   $\mathrm{Tr}_R[\mathcal{P}_{S|R}^{\bar{\Lambda}} \star \rho_R] = \rho_S$ both for positive
   definite $\rho_R$ (`partialTraceRight_starProdRight_bayesCondState_self`) and for arbitrary
   rank-deficient CPTP outputs $\rho_R = \Lambda(\rho_S)$
   (`partialTraceRight_starProdRight_bayesCondState_self_of_isCPTP`).
3. Steady-state priors (`IsSteadyState`, `petzRecovery_steadyState`) and uniform reference priors
   (`uniformPrior`, bridged to canonical `Matrix.posDef_inv_card_smul_one` and
   `Matrix.isDensityMatrix_inv_card_smul_one`, with `petzRecovery_uniformPrior_unital`).
4. Prior independence of the Petz recovery map and quantum Bayes' conditional state for arbitrary
   isometric evolutions $U^\dagger U = I_S$ (`petzRecovery_isoChannel`,
   `bayesCondState_isoChannel`).

## Main declarations

* `Papers.arxiv_2207_08623.bayesCondState`, `Papers.arxiv_2207_08623.petzRecovery`,
  `Papers.arxiv_2207_08623.isCPTP_petzRecovery`,
  `Papers.arxiv_2207_08623.partialTraceRight_starProdRight_bayesCondState_self`,
  `Papers.arxiv_2207_08623.partialTraceRight_starProdRight_bayesCondState_self_of_isCPTP`:
  quantum Bayes' rule, CPTP Petz recovery, and exact prior recovery.
* `Papers.arxiv_2207_08623.IsSteadyState`, `Papers.arxiv_2207_08623.uniformPrior`,
  `Papers.arxiv_2207_08623.posDef_uniformPrior`,
  `Papers.arxiv_2207_08623.isDensityMatrix_uniformPrior`: steady-state and uniform priors.
* `Papers.arxiv_2207_08623.petzRecovery_isoChannel`,
  `Papers.arxiv_2207_08623.bayesCondState_isoChannel`: prior independence for isometric channels.

## Source correspondence

* `QuantumBayesTheorem_arXiv_V24.tex`, Section 2, Eqs. (2)–(3) (lines 148–155): `bayesCondState`,
  `bayesCondState_eq_starProd_hermitianPseudoInverse`, `bayesCondState_eq_starProd`,
  `petzRecovery`, `condStateBwd_petzRecovery`, `isCPTP_petzRecovery`,
  `partialTraceRight_starProdRight_bayesCondState`, `petzRecovery_self_of_isCPTP`,
  `petzRecovery_self`, `partialTraceRight_starProdRight_bayesCondState_self_of_isCPTP`,
  `partialTraceRight_starProdRight_bayesCondState_self`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 2, steady-state & uniform priors (line 156):
  `IsSteadyState`, `petzRecovery_steadyState`, `uniformPrior`, `posDef_uniformPrior`,
  `isDensityMatrix_uniformPrior`, `petzRecovery_uniformPrior_unital`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 2, Eqs. (4)–(5) (lines 156–162):
  `petzRecovery_isoChannel`, `bayesCondState_isoChannel`.

## Formalization Notes

* In Section 2 (line 150 of `arXiv:2207.08623v1`), the prior-recovery identity following Eq. (2) is
  printed with $\mathrm{tr}_S$ instead of $\mathrm{tr}_R$ (whereas Eq. (7) on line 172 writes
  $\mathrm{tr}_R$). Since $\mathcal{P}_{S|R}^{\bar{\Lambda}}$ acts on $S \times R$ with input
  $\rho_R$ on $R$ and output $\rho_S$ on $S$, the partial trace is over $R$
  (`Matrix.partialTraceRight`), proved in `partialTraceRight_starProdRight_bayesCondState_self`
  (see `README.md#formalization-notes` and `Errata.lean` for the Pauli-$X$ counterexample to
  $\mathrm{tr}_S$).
-/

public section

open Matrix
open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2207_08623

/-! ### Quantum Bayes' Rule, Petz Recovery Channel, and Reference Priors -/

private lemma hermitianPseudoInverse_sqrt_eq_inv {R : Type*} [Fintype R] [DecidableEq R]
    {ρR : Matrix R R ℂ} (hρR : ρR.PosDef) :
    (CFC.sqrt ρR).hermitianPseudoInverse = (CFC.sqrt ρR)⁻¹ := by
  have hHerm : (CFC.sqrt ρR).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSelfAdjoint]
    exact (CFC.sqrt_nonneg ρR).isSelfAdjoint
  have hdet_sqrt : IsUnit (CFC.sqrt ρR).det := by
    have hmul : (CFC.sqrt ρR).det * (CFC.sqrt ρR).det = ρR.det := by
      rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self ρR hρR.posSemidef.nonneg]
    have hdet : IsUnit ρR.det := (Matrix.isUnit_iff_isUnit_det _).mp hρR.isUnit
    exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hdet)
  exact Matrix.hermitianPseudoInverse_of_isUnit hHerm
    ((Matrix.isUnit_iff_isUnit_det _).mpr hdet_sqrt)

private lemma cfc_sqrt_hermitianPseudoInverse {R : Type*} [Fintype R] [DecidableEq R]
    {ρR : Matrix R R ℂ} (hρR : ρR.PosSemidef) :
    CFC.sqrt ρR.hermitianPseudoInverse = (CFC.sqrt ρR).hermitianPseudoInverse := by
  set A : Matrix R R ℂ := CFC.sqrt ρR
  set B : Matrix R R ℂ := A.hermitianPseudoInverse
  have hA_psd : A.PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]; exact CFC.sqrt_nonneg ρR
  have hB_psd : B.PosSemidef := Matrix.posSemidef_hermitianPseudoInverse hA_psd
  have hA2 : A * A = ρR := CFC.sqrt_mul_sqrt_self ρR hρR.nonneg
  have hcomm : A * B = B * A := Matrix.commute_hermitianPseudoInverse A
  have hABA : A * B * A = A := Matrix.mul_hermitianPseudoInverse_mul hA_psd.isHermitian
  have hBAB : B * A * B = B := Matrix.hermitianPseudoInverse_mul_self_mul A
  have hAB_herm : (A * B).IsHermitian := Matrix.isHermitian_mul_hermitianPseudoInverse A
  have hBA_herm : (B * A).IsHermitian := Matrix.isHermitian_hermitianPseudoInverse_mul A
  have hpenrose : B * B = ρR.hermitianPseudoInverse := by
    refine Matrix.eq_hermitianPseudoInverse_of_penrose hρR.isHermitian ?_ ?_ ?_ ?_
    · calc
        ρR * (B * B) * ρR = A * (A * B) * (B * A) * A := by
          rw [← hA2]; simp only [Matrix.mul_assoc]
        _ = A * (B * A) * (B * A) * A := by rw [hcomm]
        _ = (A * B * A) * (B * A) * A := by simp only [Matrix.mul_assoc]
        _ = A * (B * A) * A := by rw [hABA]
        _ = (A * B * A) * A := by simp only [Matrix.mul_assoc]
        _ = ρR := by rw [hABA, hA2]
    · calc
        (B * B) * ρR * (B * B) = B * (B * A) * (A * B) * B := by
          rw [← hA2]; simp only [Matrix.mul_assoc]
        _ = B * (A * B) * (A * B) * B := by rw [← hcomm]
        _ = (B * A * B) * (A * B) * B := by simp only [Matrix.mul_assoc]
        _ = B * (A * B) * B := by rw [hBAB]
        _ = (B * A * B) * B := by simp only [Matrix.mul_assoc]
        _ = B * B := by rw [hBAB]
    · have hprod : ρR * (B * B) = (A * B) * (A * B) := by
        calc
          ρR * (B * B) = A * (A * B) * B := by rw [← hA2]; simp only [Matrix.mul_assoc]
          _ = A * (B * A) * B := by rw [hcomm]
          _ = (A * B) * (A * B) := by simp only [Matrix.mul_assoc]
      rw [hprod, Matrix.IsHermitian, conjTranspose_mul, hAB_herm.eq]
    · have hprod : (B * B) * ρR = (B * A) * (B * A) := by
        calc
          (B * B) * ρR = B * (B * A) * A := by rw [← hA2]; simp only [Matrix.mul_assoc]
          _ = B * (A * B) * A := by rw [← hcomm]
          _ = (B * A) * (B * A) := by simp only [Matrix.mul_assoc]
      rw [hprod, Matrix.IsHermitian, conjTranspose_mul, hBA_herm.eq]
  exact (CFC.sqrt_eq_iff ρR.hermitianPseudoInverse B
    (Matrix.posSemidef_hermitianPseudoInverse hρR).nonneg hB_psd.nonneg).mpr
    (by rw [← sq, sq, hpenrose])

/-- The quantum Bayes' rule causal conditional state
$\mathcal{P}_{S|R}^{\bar{\Lambda}} = \mathcal{P}_{R|S}^\Lambda \star (\rho_S \otimes \rho_R^{+}) =
(\rho_S^{1/2} \otimes (\rho_R^{1/2})^{+})\,\mathcal{P}_{R|S}^\Lambda\,
(\rho_S^{1/2} \otimes (\rho_R^{1/2})^{+})$ associated with a forward evolution $\Lambda$, a
reference prior $\rho_S$, and the evolved state $\rho_R$, using the Moore–Penrose pseudoinverse
`Matrix.hermitianPseudoInverse` on $\rho_R^{1/2}$. -/
noncomputable def bayesCondState {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (ρS : Matrix S S ℂ) (ρR : Matrix R R ℂ) :
    Matrix (S × R) (S × R) ℂ :=
  (CFC.sqrt ρS ⊗ₖ (CFC.sqrt ρR).hermitianPseudoInverse) * condStateFwd Λ *
    (CFC.sqrt ρS ⊗ₖ (CFC.sqrt ρR).hermitianPseudoInverse)

lemma bayesCondState_def {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (ρS : Matrix S S ℂ) (ρR : Matrix R R ℂ) :
    bayesCondState Λ ρS ρR =
      (CFC.sqrt ρS ⊗ₖ (CFC.sqrt ρR).hermitianPseudoInverse) * condStateFwd Λ *
        (CFC.sqrt ρS ⊗ₖ (CFC.sqrt ρR).hermitianPseudoInverse) := by rfl

/-- Exact $\star$-product identity for arbitrary positive-semidefinite states $\rho_S$ and
$\rho_R$ (including rank-deficient outputs):
`bayesCondState Λ ρS ρR = starProd (condStateFwd Λ) (ρS ⊗ₖ ρR.hermitianPseudoInverse)`. -/
theorem bayesCondState_eq_starProd_hermitianPseudoInverse {S R : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) {ρS : Matrix S S ℂ} (hρS : ρS.PosSemidef)
    {ρR : Matrix R R ℂ} (hρR : ρR.PosSemidef) :
    bayesCondState Λ ρS ρR = starProd (condStateFwd Λ) (ρS ⊗ₖ ρR.hermitianPseudoInverse) := by
  have hposA : (CFC.sqrt ρS).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]; exact CFC.sqrt_nonneg ρS
  have hposInv : ρR.hermitianPseudoInverse.PosSemidef :=
    Matrix.posSemidef_hermitianPseudoInverse hρR
  have hposB : (CFC.sqrt ρR.hermitianPseudoInverse).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]; exact CFC.sqrt_nonneg ρR.hermitianPseudoInverse
  have hsqrtKron :
      CFC.sqrt (ρS ⊗ₖ ρR.hermitianPseudoInverse) =
        CFC.sqrt ρS ⊗ₖ (CFC.sqrt ρR).hermitianPseudoInverse := by
    rw [← cfc_sqrt_hermitianPseudoInverse hρR]
    refine (CFC.sqrt_eq_iff (ρS ⊗ₖ ρR.hermitianPseudoInverse)
      (CFC.sqrt ρS ⊗ₖ CFC.sqrt ρR.hermitianPseudoInverse)
      (hρS.kronecker hposInv).nonneg (hposA.kronecker hposB).nonneg).mpr ?_
    rw [← sq, sq, ← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self ρS hρS.nonneg,
      CFC.sqrt_mul_sqrt_self _ hposInv.nonneg]
  rw [starProd_def, hsqrtKron, bayesCondState_def]

/-- Exact $\star$-product identity when $\rho_S$ is positive semidefinite and $\rho_R$ is positive
definite: `bayesCondState Λ ρS ρR = starProd (condStateFwd Λ) (ρS ⊗ₖ ρR⁻¹)`. -/
theorem bayesCondState_eq_starProd {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) {ρS : Matrix S S ℂ} (hρS : ρS.PosSemidef)
    {ρR : Matrix R R ℂ} (hρR : ρR.PosDef) :
    bayesCondState Λ ρS ρR = starProd (condStateFwd Λ) (ρS ⊗ₖ ρR⁻¹) := by
  rw [bayesCondState_eq_starProd_hermitianPseudoInverse Λ hρS hρR.posSemidef,
    Matrix.hermitianPseudoInverse_of_posDef hρR]

/-- The Petz recovery channel (Bayesian inverse map)
$\bar{\Lambda}(Y) = \rho_S^{1/2}\,\Lambda^\dagger((\rho_R^{1/2})^{+}\,Y\,(\rho_R^{1/2})^{+})\,
\rho_S^{1/2}$ associated with a forward channel $\Lambda$, prior state $\rho_S$, and output state
$\rho_R$. -/
noncomputable def petzRecovery {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (ρS : Matrix S S ℂ) (ρR : Matrix R R ℂ) :
    Matrix R R ℂ →ₗ[ℂ] Matrix S S ℂ where
  toFun Y :=
    CFC.sqrt ρS *
      traceDual Λ ((CFC.sqrt ρR).hermitianPseudoInverse * Y *
        (CFC.sqrt ρR).hermitianPseudoInverse) *
      CFC.sqrt ρS
  map_add' Y₁ Y₂ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Y := by simp

lemma petzRecovery_def {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (ρS : Matrix S S ℂ) (ρR : Matrix R R ℂ)
    (Y : Matrix R R ℂ) :
    petzRecovery Λ ρS ρR Y =
      CFC.sqrt ρS *
        traceDual Λ ((CFC.sqrt ρR).hermitianPseudoInverse * Y *
          (CFC.sqrt ρR).hermitianPseudoInverse) *
        CFC.sqrt ρS := by rfl

@[simp, grind =]
lemma petzRecovery_apply {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (ρS : Matrix S S ℂ) (ρR : Matrix R R ℂ)
    (Y : Matrix R R ℂ) :
    petzRecovery Λ ρS ρR Y =
      CFC.sqrt ρS *
        traceDual Λ ((CFC.sqrt ρR).hermitianPseudoInverse * Y *
          (CFC.sqrt ρR).hermitianPseudoInverse) *
        CFC.sqrt ρS := by rfl

/-- Whenever $\Lambda$ is completely positive, the Petz recovery map $\bar{\Lambda}$ is completely
positive for all operators $\rho_S$ and $\rho_R$. -/
theorem isCompletelyPositive_petzRecovery {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] {Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ}
    (hΛ : IsCompletelyPositive Λ) (ρS : Matrix S S ℂ) (ρR : Matrix R R ℂ) :
    IsCompletelyPositive (petzRecovery Λ ρS ρR) := by
  obtain ⟨L, hL⟩ := (isCompletelyPositive_iff_exists_kraus (traceDual Λ)).mp hΛ.traceDual
  rw [isCompletelyPositive_iff_exists_kraus]
  have hHermS : (CFC.sqrt ρS).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSelfAdjoint]
    exact (CFC.sqrt_nonneg ρS).isSelfAdjoint
  have hHermR : (CFC.sqrt ρR).hermitianPseudoInverse.IsHermitian :=
    Matrix.isHermitian_hermitianPseudoInverse _
  refine ⟨fun k ↦ CFC.sqrt ρS * L k * (CFC.sqrt ρR).hermitianPseudoInverse, fun Y ↦ ?_⟩
  rw [petzRecovery_apply, hL, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [conjTranspose_mul, hHermS.eq, hHermR.eq, Matrix.mul_assoc]

/-- When $\Lambda(\rho_S) = \rho_R$ with $\rho_S$ positive semidefinite and $\rho_R$ positive
definite, the Petz recovery map $\bar{\Lambda}$ is trace-preserving. -/
theorem isTracePreserving_petzRecovery {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] {Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ}
    {ρS : Matrix S S ℂ} (hρS : ρS.PosSemidef) {ρR : Matrix R R ℂ} (hρR : ρR.PosDef)
    (hΛρ : Λ ρS = ρR) :
    IsTracePreserving (petzRecovery Λ ρS ρR) := by
  rw [isTracePreserving_iff]
  intro Y
  rw [petzRecovery_apply, hermitianPseudoInverse_sqrt_eq_inv hρR,
    Matrix.trace_mul_cycle (CFC.sqrt ρS),
    CFC.sqrt_mul_sqrt_self ρS hρS.nonneg, Matrix.trace_mul_comm ρS,
    ← trace_mul_apply_eq_trace_traceDual_mul, hΛρ,
    Matrix.trace_mul_comm ((CFC.sqrt ρR)⁻¹ * Y * (CFC.sqrt ρR)⁻¹) ρR]
  have hsp : IsStrictlyPositive ρR := hρR.isStrictlyPositive
  have hroot : (CFC.sqrt ρR)⁻¹ = CFC.sqrt (Ring.inverse ρR) := by
    rw [hρR.posSemidef.inv_sqrt, Matrix.nonsing_inv_eq_ringInverse]
  have hundo : (CFC.sqrt ρR)⁻¹ * ρR * (CFC.sqrt ρR)⁻¹ = 1 := by
    have h1 := CFC.conjSqrt_ringInverse_conjSqrt ρR (1 : Matrix R R ℂ) hsp
    simpa [CFC.conjSqrt_apply, hroot, CFC.sqrt_mul_sqrt_self ρR hρR.posSemidef.nonneg] using h1
  rw [← Matrix.mul_assoc ρR ((CFC.sqrt ρR)⁻¹ * Y) (CFC.sqrt ρR)⁻¹,
    Matrix.trace_mul_cycle ρR ((CFC.sqrt ρR)⁻¹ * Y) (CFC.sqrt ρR)⁻¹,
    ← Matrix.mul_assoc ((CFC.sqrt ρR)⁻¹ * ρR) (CFC.sqrt ρR)⁻¹ Y, hundo, Matrix.one_mul]

/-- The Petz recovery channel $\bar{\Lambda}$ of a CPTP evolution $\Lambda$ with $\rho_R =
\Lambda(\rho_S) > 0$ is itself CPTP, hence maps canonical density matrices on $R$ to density
matrices on $S$. -/
theorem isCPTP_petzRecovery {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] {Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ}
    (hΛ : IsCPTP Λ) {ρS : Matrix S S ℂ} (hρS : ρS.PosSemidef)
    {ρR : Matrix R R ℂ} (hρR : ρR.PosDef) (hΛρ : Λ ρS = ρR) :
    IsCPTP (petzRecovery Λ ρS ρR) :=
  (isCPTP_iff _).mpr
    ⟨isCompletelyPositive_petzRecovery ((isCPTP_iff Λ).mp hΛ).1 ρS ρR,
      isTracePreserving_petzRecovery hρS hρR hΛρ⟩

/-- The quantum Bayes' rule conditional state $\mathcal{P}_{S|R}^{\bar{\Lambda}}$ coincides with the
backward causal conditional state of the Petz recovery map $\bar{\Lambda}$. -/
theorem condStateBwd_petzRecovery {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (ρS : Matrix S S ℂ) (ρR : Matrix R R ℂ) :
    condStateBwd (petzRecovery Λ ρS ρR) = bayesCondState Λ ρS ρR := by
  ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
  rw [condStateBwd_apply, petzRecovery_apply, bayesCondState_def]
  set M : Matrix R R ℂ := (CFC.sqrt ρR).hermitianPseudoInverse
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, condStateFwd_apply,
    traceDual_apply]
  have hsingle (a b : R) :
      (M * Matrix.single r₂ r₁ (1 : ℂ) * M) a b = M a r₂ * M r₁ b := by
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  have hlin (A : Matrix R R ℂ) :
      (M * Matrix.single r₂ r₁ (1 : ℂ) * M * A).trace =
        ∑ a : R, ∑ b : R, M a r₂ * M r₁ b * A b a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hsingle]
  simp only [hlin, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun n _ ↦
    Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Fundamental bridge between the quantum Bayes' rule conditional state
$\mathcal{P}_{S|R}^{\bar{\Lambda}}$ and the Petz recovery map $\bar{\Lambda}$: for any
positive-semidefinite state $\sigma_R$,
$\mathrm{Tr}_R[\mathcal{P}_{S|R}^{\bar{\Lambda}} \star \sigma_R] = \bar{\Lambda}(\sigma_R)$. -/
theorem partialTraceRight_starProdRight_bayesCondState {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ)
    (ρS : Matrix S S ℂ) (ρR : Matrix R R ℂ) {σR : Matrix R R ℂ} (hσR : σR.PosSemidef) :
    Matrix.partialTraceRight (starProdRight (bayesCondState Λ ρS ρR) σR) =
      petzRecovery Λ ρS ρR σR := by
  rw [← condStateBwd_petzRecovery, partialTraceRight_starProdRight_condStateBwd _ hσR]

/-- Exact prior recovery for the Petz recovery map: when $\Lambda$ is CPTP and $\rho_S$ is positive
semidefinite with $\rho_R = \Lambda(\rho_S)$, $\bar{\Lambda}(\rho_R) = \rho_S$ (including when
$\rho_R$ is singular). -/
theorem petzRecovery_self_of_isCPTP {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] {Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ} (hΛ : IsCPTP Λ)
    {ρS : Matrix S S ℂ} (hρS : ρS.PosSemidef) {ρR : Matrix R R ℂ} (hΛρ : Λ ρS = ρR) :
    petzRecovery Λ ρS ρR ρR = ρS := by
  obtain ⟨hcp, htp⟩ := (isCPTP_iff Λ).mp hΛ
  have hρR_psd : ρR.PosSemidef := hΛρ ▸ hcp.posSemidef hρS
  set B : Matrix R R ℂ := (CFC.sqrt ρR).hermitianPseudoInverse
  have hproj : B * ρR * B = ρR.hermitianRangeProj := by
    have hsqrt2 : ρR = CFC.sqrt ρR * CFC.sqrt ρR := (CFC.sqrt_mul_sqrt_self ρR hρR_psd.nonneg).symm
    have hcomm : CFC.sqrt ρR * B = B * CFC.sqrt ρR :=
      Matrix.commute_hermitianPseudoInverse (CFC.sqrt ρR)
    calc
      B * ρR * B = B * (CFC.sqrt ρR * CFC.sqrt ρR) * B := by
        congr 1; congr 1
      _ = (B * CFC.sqrt ρR) * (CFC.sqrt ρR * B) := by simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt ρR * B) * (CFC.sqrt ρR * B) := by rw [← hcomm]
      _ = (CFC.sqrt ρR).hermitianRangeProj * (CFC.sqrt ρR).hermitianRangeProj := by
        rw [Matrix.hermitianRangeProj_def]
      _ = ρR.hermitianRangeProj := by
        rw [Matrix.hermitianRangeProj_mul_self, Matrix.hermitianRangeProj_cfc_sqrt hρR_psd]
  obtain ⟨L, hL⟩ := (isCompletelyPositive_iff_exists_kraus Λ).mp hcp
  set Q : Matrix R R ℂ := 1 - ρR.hermitianRangeProj
  have hQ_herm : Q.IsHermitian := by
    simp only [Q, Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one,
      (Matrix.isHermitian_hermitianRangeProj ρR).eq]
  have hQ_idem : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.hermitianRangeProj_mul_self, sub_self, sub_zero]
  have hHermS : (CFC.sqrt ρS).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSelfAdjoint]; exact (CFC.sqrt_nonneg ρS).isSelfAdjoint
  have hkill : ∀ k : S × R, Q * L k * CFC.sqrt ρS = 0 := by
    let M : (S × R) → Matrix R S ℂ := fun k ↦ Q * L k * CFC.sqrt ρS
    have hsum0 : ∑ k : S × R, (M k * (M k)ᴴ).trace = 0 := by
      have htr0 : (Q * Λ ρS * Q).trace = 0 := by
        rw [hΛρ]
        have hQρ : Q * ρR = 0 := by
          simp only [Q, Matrix.sub_mul, Matrix.one_mul,
            Matrix.hermitianRangeProj_mul_eq hρR_psd.isHermitian, sub_self]
        rw [hQρ, Matrix.zero_mul, trace_zero]
      rw [← htr0, hL ρS]
      have hρS2 : ρS = CFC.sqrt ρS * CFC.sqrt ρS := (CFC.sqrt_mul_sqrt_self ρS hρS.nonneg).symm
      conv_rhs => rw [hρS2]
      simp only [Matrix.mul_sum, Matrix.sum_mul, trace_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [M, conjTranspose_mul, hHermS.eq, hQ_herm.eq, Matrix.mul_assoc]
    have hre0 : ∑ k : S × R, ∑ r : R, ∑ s : S, Complex.normSq (M k r s) = 0 := by
      have hre := congrArg Complex.re hsum0
      simp only [Complex.re_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        conjTranspose_apply, Complex.zero_re] at hre
      refine (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun s _ ↦ ?_).trans hre
      have hz := Complex.mul_conj (M k r s)
      simpa [Complex.star_def] using (congrArg Complex.re hz).symm
    intro k
    have hk0 : ∑ r : R, ∑ s : S, Complex.normSq (M k r s) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ Complex.normSq_nonneg _).mp
        hre0 k (Finset.mem_univ k)
    ext r s
    have hr0 : ∑ s' : S, Complex.normSq (M k r s') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦
        Finset.sum_nonneg fun s' _ ↦ Complex.normSq_nonneg _).mp hk0 r (Finset.mem_univ r)
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ Complex.normSq_nonneg _).mp
        hr0 s (Finset.mem_univ s))
  have hQ_dual : CFC.sqrt ρS * traceDual Λ Q * CFC.sqrt ρS = 0 := by
    have htd : traceDual Λ Q = ∑ k : S × R, (L k)ᴴ * Q * L k := by
      symm
      refine eq_traceDual_of_trace_eq Λ Q _ fun X ↦ ?_
      rw [hL X, Matrix.mul_sum, Matrix.sum_mul, trace_sum, trace_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Matrix.mul_assoc Q (L k * X) (L k)ᴴ, Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    rw [htd, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk1 : Q * L k * CFC.sqrt ρS = 0 := hkill k
    have hk2 : CFC.sqrt ρS * (L k)ᴴ * Q = 0 := by
      have hct := congrArg Matrix.conjTranspose hk1
      simpa [conjTranspose_mul, hHermS.eq, hQ_herm.eq, Matrix.mul_assoc] using hct
    calc
      CFC.sqrt ρS * ((L k)ᴴ * Q * L k) * CFC.sqrt ρS
        = CFC.sqrt ρS * ((L k)ᴴ * (Q * Q) * L k) * CFC.sqrt ρS := by rw [hQ_idem]
      _ = (CFC.sqrt ρS * (L k)ᴴ * Q) * (Q * L k * CFC.sqrt ρS) := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hk2, Matrix.zero_mul]
  rw [petzRecovery_apply, hproj]
  have hsplit : ρR.hermitianRangeProj = 1 - Q := by simp [Q]
  rw [hsplit, map_sub, Matrix.mul_sub, Matrix.sub_mul, hQ_dual, sub_zero,
    (isTracePreserving_iff_traceDual_one Λ).mp htp, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self ρS hρS.nonneg]

/-- Exact prior recovery for the Petz recovery map when $\Lambda$ is trace-preserving, $\rho_S$ is
positive semidefinite, and $\rho_R$ is positive definite: $\bar{\Lambda}(\rho_R) = \rho_S$. -/
theorem petzRecovery_self {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    {Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ} (hΛ : IsTracePreserving Λ)
    {ρS : Matrix S S ℂ} (hρS : ρS.PosSemidef) {ρR : Matrix R R ℂ} (hρR : ρR.PosDef) :
    petzRecovery Λ ρS ρR ρR = ρS := by
  rw [petzRecovery_apply, hermitianPseudoInverse_sqrt_eq_inv hρR]
  have hsp : IsStrictlyPositive ρR := hρR.isStrictlyPositive
  have hroot : (CFC.sqrt ρR)⁻¹ = CFC.sqrt (Ring.inverse ρR) := by
    rw [hρR.posSemidef.inv_sqrt, Matrix.nonsing_inv_eq_ringInverse]
  have hundo : (CFC.sqrt ρR)⁻¹ * ρR * (CFC.sqrt ρR)⁻¹ = 1 := by
    have h1 := CFC.conjSqrt_ringInverse_conjSqrt ρR (1 : Matrix R R ℂ) hsp
    simpa [CFC.conjSqrt_apply, hroot, CFC.sqrt_mul_sqrt_self ρR hρR.posSemidef.nonneg] using h1
  rw [hundo, (isTracePreserving_iff_traceDual_one Λ).mp hΛ, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self ρS hρS.nonneg]

/-- Exact prior recovery via the quantum Bayes' rule conditional state for any CPTP evolution
$\Lambda$ and positive-semidefinite prior $\rho_S$ with $\rho_R = \Lambda(\rho_S)$:
$\mathrm{Tr}_R[\mathcal{P}_{S|R}^{\bar{\Lambda}} \star \rho_R] = \rho_S$. -/
theorem partialTraceRight_starProdRight_bayesCondState_self_of_isCPTP {S R : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    {Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ} (hΛ : IsCPTP Λ)
    {ρS : Matrix S S ℂ} (hρS : ρS.PosSemidef) {ρR : Matrix R R ℂ} (hΛρ : Λ ρS = ρR) :
    Matrix.partialTraceRight (starProdRight (bayesCondState Λ ρS ρR) ρR) = ρS := by
  obtain ⟨hcp, _⟩ := (isCPTP_iff Λ).mp hΛ
  have hρR_psd : ρR.PosSemidef := hΛρ ▸ hcp.posSemidef hρS
  rw [partialTraceRight_starProdRight_bayesCondState Λ ρS ρR hρR_psd,
    petzRecovery_self_of_isCPTP hΛ hρS hΛρ]

/-- Exact prior recovery via the quantum Bayes' rule conditional state when $\Lambda$ is
trace-preserving, $\rho_S$ is positive semidefinite, and $\rho_R$ is positive definite:
$\mathrm{Tr}_R[\mathcal{P}_{S|R}^{\bar{\Lambda}} \star \rho_R] = \rho_S$. -/
theorem partialTraceRight_starProdRight_bayesCondState_self {S R : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    {Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ} (hΛ : IsTracePreserving Λ)
    {ρS : Matrix S S ℂ} (hρS : ρS.PosSemidef) {ρR : Matrix R R ℂ} (hρR : ρR.PosDef) :
    Matrix.partialTraceRight (starProdRight (bayesCondState Λ ρS ρR) ρR) = ρS := by
  rw [partialTraceRight_starProdRight_bayesCondState Λ ρS ρR hρR.posSemidef,
    petzRecovery_self hΛ hρS hρR]

/-- A state $\gamma_S$ is a steady state (fixed point) of a quantum evolution $\Lambda$ when
$\Lambda(\gamma_S) = \gamma_S$. -/
def IsSteadyState {S : Type*} (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ) (γS : Matrix S S ℂ) : Prop :=
  Λ γS = γS

lemma isSteadyState_def {S : Type*} (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ) (γS : Matrix S S ℂ) :
    IsSteadyState Λ γS ↔ Λ γS = γS := by rfl

@[simp, grind =]
lemma isSteadyState_iff {S : Type*} (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ) (γS : Matrix S S ℂ) :
    IsSteadyState Λ γS ↔ Λ γS = γS := by rfl

/-- For a trace-preserving evolution $\Lambda$ with a positive-definite steady state $\gamma_S$
($\Lambda(\gamma_S) = \gamma_S$), the Petz recovery map for prior $\gamma_S$ and evolved state
$\Lambda(\gamma_S)$ simplifies to `petzRecovery Λ γS γS` and has $\gamma_S$ as a steady state. -/
theorem petzRecovery_steadyState {S : Type*} [Fintype S] [DecidableEq S]
    {Λ : Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ} (hΛ : IsTracePreserving Λ)
    {γS : Matrix S S ℂ} (hγ : IsSteadyState Λ γS) (hpos : γS.PosDef) :
    petzRecovery Λ γS (Λ γS) = petzRecovery Λ γS γS ∧
      IsSteadyState (petzRecovery Λ γS (Λ γS)) γS := by
  rw [(isSteadyState_iff Λ γS).mp hγ]
  exact ⟨rfl, petzRecovery_self hΛ hpos.posSemidef hpos⟩

/-- The maximally mixed uniform reference prior $\rho_S = I_S / d$ on a finite system $S$ of
dimension $d = |S|$, matching canonical `(Fintype.card S : ℝ)⁻¹ • 1`. -/
noncomputable def uniformPrior (S : Type*) [Fintype S] [DecidableEq S] : Matrix S S ℂ :=
  (Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ)

lemma uniformPrior_def (S : Type*) [Fintype S] [DecidableEq S] :
    uniformPrior S = (Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ) := by rfl

@[simp, grind =]
lemma uniformPrior_apply (S : Type*) [Fintype S] [DecidableEq S] (i j : S) :
    uniformPrior S i j = if i = j then (Fintype.card S : ℂ)⁻¹ else 0 := by
  simp [uniformPrior, Matrix.one_apply, Complex.real_smul]

/-- On a nonempty finite system $S$, `uniformPrior S` is positive definite (via canonical
`Matrix.posDef_inv_card_smul_one`). -/
theorem posDef_uniformPrior (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S] :
    (uniformPrior S).PosDef :=
  Matrix.posDef_inv_card_smul_one

/-- On a nonempty finite system $S$, `uniformPrior S` is a canonical `Matrix.IsDensityMatrix` (via
`Matrix.isDensityMatrix_inv_card_smul_one`). -/
theorem isDensityMatrix_uniformPrior (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S] :
    (uniformPrior S).IsDensityMatrix :=
  Matrix.isDensityMatrix_inv_card_smul_one

@[simp, grind =]
lemma trace_uniformPrior (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S] :
    (uniformPrior S).trace = 1 :=
  (isDensityMatrix_uniformPrior S).trace

/-- For a unital evolution $\Lambda(I_S) = I_S$ on a nonempty system $S$, `uniformPrior S` is a
steady state and the Petz recovery map for prior `uniformPrior S` and evolved state
`Λ (uniformPrior S)` reduces to the trace dual $\Lambda^\dagger$. -/
theorem petzRecovery_uniformPrior_unital {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Λ : Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ} (h1 : Λ 1 = 1) :
    IsSteadyState Λ (uniformPrior S) ∧
      petzRecovery Λ (uniformPrior S) (Λ (uniformPrior S)) = traceDual Λ := by
  set c : ℝ := (Fintype.card S : ℝ)⁻¹
  have hcsmul : c • (1 : Matrix S S ℂ) = (c : ℂ) • (1 : Matrix S S ℂ) := by
    ext a b; simp [Complex.real_smul]
  have hsteady : Λ (uniformPrior S) = uniformPrior S := by
    rw [uniformPrior_def, hcsmul, LinearMap.map_smul, h1]
  refine ⟨(isSteadyState_iff Λ (uniformPrior S)).mpr hsteady, ?_⟩
  rw [hsteady]
  ext Y i j
  rw [petzRecovery_apply, hermitianPseudoInverse_sqrt_eq_inv (posDef_uniformPrior S)]
  have hcpos : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hsqrt : CFC.sqrt (uniformPrior S) = (√c : ℂ) • (1 : Matrix S S ℂ) := by
    have hnonneg1 : 0 ≤ (√c : ℝ) • (1 : Matrix S S ℂ) :=
      (PosDef.one.smul (Real.sqrt_pos.mpr hcpos)).posSemidef.nonneg
    have hsmul : ((√c : ℂ) • (1 : Matrix S S ℂ)) = (√c : ℝ) • (1 : Matrix S S ℂ) := by
      ext a b; simp [Complex.real_smul]
    rw [hsmul]
    refine (CFC.sqrt_eq_iff (uniformPrior S) ((√c : ℝ) • (1 : Matrix S S ℂ))
      (posDef_uniformPrior S).posSemidef.nonneg hnonneg1).mpr ?_
    rw [← sq, sq, smul_mul_smul, Matrix.mul_one, Real.mul_self_sqrt hcpos.le, uniformPrior_def]
  have hsc : (√c : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hcpos).ne'
  have hinv : (CFC.sqrt (uniformPrior S))⁻¹ = ((√c)⁻¹ : ℂ) • (1 : Matrix S S ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [hsqrt, smul_mul_smul, Matrix.mul_one, mul_inv_cancel₀ hsc, one_smul]
  rw [hinv, hsqrt]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, LinearMap.map_smul,
    Matrix.smul_apply, smul_eq_mul]
  field_simp [hsc]

/-! ### Prior Independence of Petz Recovery for Isometric Evolutions -/

/-- Prior independence of the Petz recovery map for isometric evolutions: for any isometry
$U : M_{R \times S}(\mathbb{C})$ satisfying $U^\dagger U = I_S$ and any positive-definite reference
prior $\rho_S$, with $\rho_R = U \rho_S U^\dagger$, the Petz recovery map $\bar{\Lambda}_U$ equals
$\Lambda_{U^\dagger}$ identically, independent of $\rho_S$. -/
theorem petzRecovery_isoChannel {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] {U : Matrix R S ℂ} (hU : Uᴴ * U = 1)
    {ρS : Matrix S S ℂ} (hρS : ρS.PosDef) :
    petzRecovery (isoChannel U) ρS (isoChannel U ρS) = isoChannel Uᴴ := by
  ext Y : 1
  rw [petzRecovery_apply, traceDual_isoChannel, isoChannel_apply, isoChannel_apply]
  have hpos_sqrt : (CFC.sqrt ρS).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]; exact CFC.sqrt_nonneg ρS
  have hsqrt_conj : CFC.sqrt (U * ρS * Uᴴ) = U * CFC.sqrt ρS * Uᴴ := by
    refine (CFC.sqrt_eq_iff (U * ρS * Uᴴ) (U * CFC.sqrt ρS * Uᴴ)
      (hρS.posSemidef.mul_mul_conjTranspose_same U).nonneg
      (hpos_sqrt.mul_mul_conjTranspose_same U).nonneg).mpr ?_
    calc
      (U * CFC.sqrt ρS * Uᴴ) * (U * CFC.sqrt ρS * Uᴴ)
        = U * CFC.sqrt ρS * (Uᴴ * U) * CFC.sqrt ρS * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (CFC.sqrt ρS * CFC.sqrt ρS) * Uᴴ := by
          rw [hU, Matrix.mul_one, Matrix.mul_assoc U (CFC.sqrt ρS) (CFC.sqrt ρS)]
      _ = U * ρS * Uᴴ := by rw [CFC.sqrt_mul_sqrt_self ρS hρS.posSemidef.nonneg]
  have hdet_sqrt : IsUnit (CFC.sqrt ρS).det := by
    have hmul : (CFC.sqrt ρS).det * (CFC.sqrt ρS).det = ρS.det := by
      rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self ρS hρS.posSemidef.nonneg]
    have hdet : IsUnit ρS.det := (Matrix.isUnit_iff_isUnit_det _).mp hρS.isUnit
    exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hdet)
  have hmulS : CFC.sqrt ρS * (CFC.sqrt ρS)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet_sqrt
  have hmulS' : (CFC.sqrt ρS)⁻¹ * CFC.sqrt ρS = 1 := Matrix.nonsing_inv_mul _ hdet_sqrt
  have hHermA : (U * CFC.sqrt ρS * Uᴴ).IsHermitian :=
    (hpos_sqrt.mul_mul_conjTranspose_same U).isHermitian
  have hAD : (U * CFC.sqrt ρS * Uᴴ) * (U * (CFC.sqrt ρS)⁻¹ * Uᴴ) = U * Uᴴ := by
    calc
      (U * CFC.sqrt ρS * Uᴴ) * (U * (CFC.sqrt ρS)⁻¹ * Uᴴ)
        = U * CFC.sqrt ρS * (Uᴴ * U) * (CFC.sqrt ρS)⁻¹ * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (CFC.sqrt ρS * (CFC.sqrt ρS)⁻¹) * Uᴴ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U (CFC.sqrt ρS) (CFC.sqrt ρS)⁻¹]
      _ = U * Uᴴ := by rw [hmulS, Matrix.mul_one]
  have hDA : (U * (CFC.sqrt ρS)⁻¹ * Uᴴ) * (U * CFC.sqrt ρS * Uᴴ) = U * Uᴴ := by
    calc
      (U * (CFC.sqrt ρS)⁻¹ * Uᴴ) * (U * CFC.sqrt ρS * Uᴴ)
        = U * (CFC.sqrt ρS)⁻¹ * (Uᴴ * U) * CFC.sqrt ρS * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * ((CFC.sqrt ρS)⁻¹ * CFC.sqrt ρS) * Uᴴ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U (CFC.sqrt ρS)⁻¹ (CFC.sqrt ρS)]
      _ = U * Uᴴ := by rw [hmulS', Matrix.mul_one]
  have hUU_herm : (U * Uᴴ).IsHermitian := by
    simp [Matrix.IsHermitian, conjTranspose_mul]
  have hpinv_conj :
      (CFC.sqrt (U * ρS * Uᴴ)).hermitianPseudoInverse = U * (CFC.sqrt ρS)⁻¹ * Uᴴ := by
    rw [hsqrt_conj]
    symm
    refine Matrix.eq_hermitianPseudoInverse_of_penrose hHermA ?_ ?_
      (hAD.symm ▸ hUU_herm) (hDA.symm ▸ hUU_herm)
    · rw [hAD]
      calc
        (U * Uᴴ) * (U * CFC.sqrt ρS * Uᴴ)
          = U * (Uᴴ * U) * CFC.sqrt ρS * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * CFC.sqrt ρS * Uᴴ := by rw [hU, Matrix.mul_one]
    · rw [hDA]
      calc
        (U * Uᴴ) * (U * (CFC.sqrt ρS)⁻¹ * Uᴴ)
          = U * (Uᴴ * U) * (CFC.sqrt ρS)⁻¹ * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (CFC.sqrt ρS)⁻¹ * Uᴴ := by rw [hU, Matrix.mul_one]
  rw [isoChannel_apply, hpinv_conj, conjTranspose_conjTranspose]
  have hmid :
      Uᴴ * ((U * (CFC.sqrt ρS)⁻¹ * Uᴴ) * Y * (U * (CFC.sqrt ρS)⁻¹ * Uᴴ)) * U =
        (CFC.sqrt ρS)⁻¹ * (Uᴴ * Y * U) * (CFC.sqrt ρS)⁻¹ := by
    calc
      Uᴴ * ((U * (CFC.sqrt ρS)⁻¹ * Uᴴ) * Y * (U * (CFC.sqrt ρS)⁻¹ * Uᴴ)) * U
        = (Uᴴ * U) * (CFC.sqrt ρS)⁻¹ * (Uᴴ * Y * U) * (CFC.sqrt ρS)⁻¹ * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt ρS)⁻¹ * (Uᴴ * Y * U) * (CFC.sqrt ρS)⁻¹ := by
          rw [hU, Matrix.one_mul, Matrix.mul_one]
  have houter :
      CFC.sqrt ρS * ((CFC.sqrt ρS)⁻¹ * (Uᴴ * Y * U) * (CFC.sqrt ρS)⁻¹) * CFC.sqrt ρS =
        Uᴴ * Y * U := by
    calc
      CFC.sqrt ρS * ((CFC.sqrt ρS)⁻¹ * (Uᴴ * Y * U) * (CFC.sqrt ρS)⁻¹) * CFC.sqrt ρS
        = (CFC.sqrt ρS * (CFC.sqrt ρS)⁻¹) * (Uᴴ * Y * U) * ((CFC.sqrt ρS)⁻¹ * CFC.sqrt ρS) := by
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * Y * U := by rw [hmulS, hmulS', Matrix.one_mul, Matrix.mul_one]
  rw [hmid, houter]

/-- Prior independence of the quantum Bayes' conditional state for isometric evolutions: for any
isometry $U$ ($U^\dagger U = I_S$) and any positive-definite prior $\rho_S$,
$\mathcal{P}_{S|R}^{\bar{\Lambda}_U} = \mathcal{P}_{S|R}^{U^\dagger}$. -/
theorem bayesCondState_isoChannel {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] {U : Matrix R S ℂ} (hU : Uᴴ * U = 1)
    {ρS : Matrix S S ℂ} (hρS : ρS.PosDef) :
    bayesCondState (isoChannel U) ρS (isoChannel U ρS) = condStateBwd (isoChannel Uᴴ) := by
  rw [← condStateBwd_petzRecovery, petzRecovery_isoChannel hU hρS]

end Papers.arxiv_2207_08623
