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

public import Papers.arxiv_2207_08623.QuantumBayes

/-!
# Deterministic Quantum Causal Relations and Ideal Measurement (`arXiv:2207.08623v1`)

This module formalizes Section 2, Definitions 1 and 2, Eqs. (6)–(14), and the ideal measurement
unitary $U_{\mathrm{mes}}$ (lines 163–207) of Mohit Lal Bera and Manabendra Nath Bera, *Quantum
Bayes' Rule Affirms Consistency in Measurement Inferences in Quantum Mechanics*
(`arXiv:2207.08623v1`), proved under standard Lean axioms:

1. **Definition 1 (`PredictsDeterministically`, `InfersDeterministically`, `InfersViaBayes`,
   `HasDeterministicQuantumCausalRelation`)**: deterministic prediction $\tau_R =
   \mathrm{Tr}_S[\mathcal{P}_{R|S}^\Lambda \star \tau_S]$ and deterministic inference $\sigma_S =
   \mathrm{Tr}_R[\mathcal{P}_{S|R}^{\bar{\Lambda}} \star \sigma_R]$ (both for an arbitrary reverse
   channel $\Phi$ and specialized to $\mathcal{P}_{S|R}^{\bar{\Lambda}}$ for a reference prior,
   with prior-independence for arbitrary isometries `infersViaBayes_isoChannel_iff`).
2. **Pure-state isometric criteria (Eqs. (8)–(9), lines 175–181)**: forward and backward
   equivalence of Definition 1 on normalized pure-state projectors with $|\phi_R\rangle =
   U|\phi_S\rangle$ and $|\phi_S\rangle = U^\dagger|\phi_R\rangle$ (up to global phase), plus the
   basis-coefficient equality $a_m = b_m$ for all $m$ under any basis-mapping isometry
   $U|b_m\rangle = |c_m\rangle$ (`hasDeterministicQCR_basis_coeff_iff`).
3. **Definition 2 (`PredictsCrossSystem`, `InfersCrossSystem`, `InfersCrossSystemViaBayes`)**:
   cross-system deterministic causal relations between system $S$ and apparatus $B$ under a global
   system-apparatus channel $\Lambda_M$ and initial apparatus state $|0_A\rangle$.
4. **Ideal measurement unitary $U_{\mathrm{mes}}$ (Eqs. (12)–(14), lines 196–206)**: generalized
   CNOT coherent copying, normalized remote collapse $|\phi_{RB}'\rangle = \frac{1}{N} \sum_i c_i
   k_i^* |i_R\rangle|\phi_B\rangle$ (`idealMeasU_normalized_collapse`), entanglement obstruction for
   superpositions, and exact characterizations showing that normalized pure states establish
   one-to-one cross-system causal correspondence under $U_{\mathrm{mes}}$ if and only if
   $|\phi_S\rangle$ and $|\phi_B\rangle$ are supported on a single matching basis state $|i\rangle$
   (`idealMeasU_causal_correspondence_iff_basis`, `idealMeasU_crossSystem_iff_exists_basis`).

## Main declarations

* `Papers.arxiv_2207_08623.PredictsDeterministically`,
  `Papers.arxiv_2207_08623.InfersDeterministically`, `Papers.arxiv_2207_08623.InfersViaBayes`,
  `Papers.arxiv_2207_08623.HasDeterministicQuantumCausalRelation`: Definition 1.
* `Papers.arxiv_2207_08623.predictsDeterministically_pureProj_iff`,
  `Papers.arxiv_2207_08623.infersDeterministically_pureProj_iff`,
  `Papers.arxiv_2207_08623.hasDeterministicQCR_basis_coeff_iff`: Eqs. (8)–(9) and coefficient
  characterization.
* `Papers.arxiv_2207_08623.PredictsCrossSystem`, `Papers.arxiv_2207_08623.InfersCrossSystem`,
  `Papers.arxiv_2207_08623.InfersCrossSystemViaBayes`: Definition 2.
* `Papers.arxiv_2207_08623.idealMeasU`,
  `Papers.arxiv_2207_08623.idealMeasU_normalized_collapse`,
  `Papers.arxiv_2207_08623.idealMeasU_causal_correspondence_iff_basis`,
  `Papers.arxiv_2207_08623.idealMeasU_crossSystem_iff_exists_basis`: Eqs. (12)–(14), normalized
  remote collapse, and basis-state uniqueness.

## Source correspondence

* `QuantumBayesTheorem_arXiv_V24.tex`, Section 2, Definition 1 (,
  , , Eqs. (6)–(7), lines 165–174):
  `PredictsDeterministically`, `InfersDeterministically`, `InfersViaBayes`,
  `infersViaBayes_isoChannel_iff`, `HasDeterministicQuantumCausalRelation`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 2, Eqs. (8)–(9) (,
  , lines 175–181): `predictsDeterministically_pureProj_of_mulVec_eq`,
  `infersDeterministically_pureProj_of_mulVec_eq`, `predictsDeterministically_pureProj_iff`,
  `infersDeterministically_pureProj_iff`, `hasDeterministicQCR_basis_coeff_iff`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 2, Definition 2 (,
  , , Eqs. (10)–(11), lines 184–194): `PredictsCrossSystem`,
  `InfersCrossSystem`, `InfersCrossSystemViaBayes`.
* `QuantumBayesTheorem_arXiv_V24.tex`, Section 2, Eqs. (12)–(14) (,
  , , lines 196–206): `idealMeasU`,
  `idealMeasU_mulVec_vecTensor_zero_eq_sum`, `idealMeasU_normalized_collapse`,
  `predictsCrossSystem_of_mulVec_eq`, `infersCrossSystem_of_mulVec_eq`,
  `idealMeasU_not_exists_vecTensor_of_ne`, `idealMeasU_causal_correspondence_iff_basis`,
  `idealMeasU_crossSystem_iff_exists_basis`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2207_08623

/-! ### Definition 1: Deterministic Quantum Causal Relation for Direct Evolution -/

/-- A cause $\tau_S$ deterministically predicts the effect $\tau_R$ under the evolution $\Lambda$
when $\tau_R = \mathrm{Tr}_S[\mathcal{P}_{R|S}^\Lambda \star \tau_S]$. -/
def PredictsDeterministically {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (τS : Matrix S S ℂ) (τR : Matrix R R ℂ) : Prop :=
  τR = Matrix.partialTraceLeft (starProdLeft (condStateFwd Λ) τS)

lemma predictsDeterministically_def {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (τS : Matrix S S ℂ) (τR : Matrix R R ℂ) :
    PredictsDeterministically Λ τS τR ↔
      τR = Matrix.partialTraceLeft (starProdLeft (condStateFwd Λ) τS) := by rfl

@[simp, grind =]
lemma predictsDeterministically_iff {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (τS : Matrix S S ℂ) (τR : Matrix R R ℂ) :
    PredictsDeterministically Λ τS τR ↔
      τR = Matrix.partialTraceLeft (starProdLeft (condStateFwd Λ) τS) := by rfl

/-- An observed effect $\sigma_R$ deterministically infers the cause $\sigma_S$ under a reverse
evolution $\Phi$ when $\sigma_S = \mathrm{Tr}_R[\mathcal{P}_{S|R}^\Phi \star \sigma_R]$. -/
def InfersDeterministically {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R]
    (Φ : Matrix R R ℂ →ₗ[ℂ] Matrix S S ℂ) (σR : Matrix R R ℂ) (σS : Matrix S S ℂ) : Prop :=
  σS = Matrix.partialTraceRight (starProdRight (condStateBwd Φ) σR)

lemma infersDeterministically_def {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R]
    (Φ : Matrix R R ℂ →ₗ[ℂ] Matrix S S ℂ) (σR : Matrix R R ℂ) (σS : Matrix S S ℂ) :
    InfersDeterministically Φ σR σS ↔
      σS = Matrix.partialTraceRight (starProdRight (condStateBwd Φ) σR) := by rfl

@[simp, grind =]
lemma infersDeterministically_iff {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R]
    (Φ : Matrix R R ℂ →ₗ[ℂ] Matrix S S ℂ) (σR : Matrix R R ℂ) (σS : Matrix S S ℂ) :
    InfersDeterministically Φ σR σS ↔
      σS = Matrix.partialTraceRight (starProdRight (condStateBwd Φ) σR) := by rfl

/-- Direct quantum Bayes' rule formulation of deterministic inference:
$\sigma_S = \mathrm{Tr}_R[\mathcal{P}_{S|R}^{\bar{\Lambda}} \star \sigma_R]$ for forward channel
$\Lambda$, prior $\rho_S$, and output $\rho_R$. -/
def InfersViaBayes {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (ρS : Matrix S S ℂ) (ρR : Matrix R R ℂ)
    (σR : Matrix R R ℂ) (σS : Matrix S S ℂ) : Prop :=
  σS = Matrix.partialTraceRight (starProdRight (bayesCondState Λ ρS ρR) σR)

lemma infersViaBayes_def {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (ρS : Matrix S S ℂ) (ρR : Matrix R R ℂ)
    (σR : Matrix R R ℂ) (σS : Matrix S S ℂ) :
    InfersViaBayes Λ ρS ρR σR σS ↔
      σS = Matrix.partialTraceRight (starProdRight (bayesCondState Λ ρS ρR) σR) := by rfl

/-- `InfersViaBayes` coincides identically with `InfersDeterministically` for `petzRecovery`. -/
@[simp, grind =]
theorem infersViaBayes_iff_infersDeterministically {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ)
    (ρS : Matrix S S ℂ) (ρR : Matrix R R ℂ) (σR : Matrix R R ℂ) (σS : Matrix S S ℂ) :
    InfersViaBayes Λ ρS ρR σR σS ↔
      InfersDeterministically (petzRecovery Λ ρS ρR) σR σS := by
  rw [infersViaBayes_def, infersDeterministically_iff, condStateBwd_petzRecovery]

/-- For any isometry $U$ ($U^\dagger U = I_S$) and any positive-definite reference prior $\rho_S$,
quantum-Bayes deterministic inference `InfersViaBayes (isoChannel U) ρS (isoChannel U ρS)` reduces
independently of $\rho_S$ to `InfersDeterministically (isoChannel Uᴴ)`. -/
theorem infersViaBayes_isoChannel_iff {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] {U : Matrix R S ℂ} (hU : Uᴴ * U = 1)
    {ρS : Matrix S S ℂ} (hρS : ρS.PosDef) (σR : Matrix R R ℂ) (σS : Matrix S S ℂ) :
    InfersViaBayes (isoChannel U) ρS (isoChannel U ρS) σR σS ↔
      InfersDeterministically (isoChannel Uᴴ) σR σS := by
  rw [infersViaBayes_iff_infersDeterministically, petzRecovery_isoChannel hU hρS]

/-- Two-way deterministic quantum causal relation with respect to forward evolution $\Lambda$ and
reverse evolution $\Phi$. -/
def HasDeterministicQuantumCausalRelation {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (Φ : Matrix R R ℂ →ₗ[ℂ] Matrix S S ℂ)
    (τS : Matrix S S ℂ) (τR : Matrix R R ℂ) : Prop :=
  PredictsDeterministically Λ τS τR ∧ InfersDeterministically Φ τR τS

lemma hasDeterministicQuantumCausalRelation_def {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (Φ : Matrix R R ℂ →ₗ[ℂ] Matrix S S ℂ)
    (τS : Matrix S S ℂ) (τR : Matrix R R ℂ) :
    HasDeterministicQuantumCausalRelation Λ Φ τS τR ↔
      PredictsDeterministically Λ τS τR ∧ InfersDeterministically Φ τR τS := by rfl

@[simp, grind =]
lemma hasDeterministicQuantumCausalRelation_iff {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R]
    (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ) (Φ : Matrix R R ℂ →ₗ[ℂ] Matrix S S ℂ)
    (τS : Matrix S S ℂ) (τR : Matrix R R ℂ) :
    HasDeterministicQuantumCausalRelation Λ Φ τS τR ↔
      PredictsDeterministically Λ τS τR ∧ InfersDeterministically Φ τR τS := by rfl

lemma predictsDeterministically_iff_apply {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (Λ : Matrix S S ℂ →ₗ[ℂ] Matrix R R ℂ)
    {τS : Matrix S S ℂ} (hτS : τS.PosSemidef) (τR : Matrix R R ℂ) :
    PredictsDeterministically Λ τS τR ↔ τR = Λ τS := by
  rw [predictsDeterministically_iff, partialTraceLeft_starProdLeft_condStateFwd Λ hτS]

lemma infersDeterministically_iff_apply {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (Φ : Matrix R R ℂ →ₗ[ℂ] Matrix S S ℂ)
    {σR : Matrix R R ℂ} (hσR : σR.PosSemidef) (σS : Matrix S S ℂ) :
    InfersDeterministically Φ σR σS ↔ σS = Φ σR := by
  rw [infersDeterministically_iff, partialTraceRight_starProdRight_condStateBwd Φ hσR]

/-- Pure-state isometric criterion for deterministic prediction: if
$|\phi_R\rangle = U|\phi_S\rangle$, then $|\phi_S\rangle\langle\phi_S|$ deterministically predicts
$|\phi_R\rangle\langle\phi_R|$ under $\Lambda_U$. -/
theorem predictsDeterministically_pureProj_of_mulVec_eq {S R : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (U : Matrix R S ℂ) {ϕS : S → ℂ} {ϕR : R → ℂ} (h : ϕR = U *ᵥ ϕS) :
    PredictsDeterministically (isoChannel U) (pureProj ϕS) (pureProj ϕR) := by
  rw [predictsDeterministically_iff, partialTraceLeft_starProdLeft_condStateFwd_pureProj, h]

/-- Pure-state isometric criterion for deterministic inference: if
$|\phi_S\rangle = U^\dagger|\phi_R\rangle$, then $|\phi_R\rangle\langle\phi_R|$ deterministically
infers $|\phi_S\rangle\langle\phi_S|$ under $\Lambda_{U^\dagger}$. -/
theorem infersDeterministically_pureProj_of_mulVec_eq {S R : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (U : Matrix R S ℂ) {ϕS : S → ℂ} {ϕR : R → ℂ} (h : ϕS = Uᴴ *ᵥ ϕR) :
    InfersDeterministically (isoChannel Uᴴ) (pureProj ϕR) (pureProj ϕS) := by
  rw [infersDeterministically_iff, partialTraceRight_starProdRight_condStateBwd_pureProj, h]

/-- Exact equivalence between pure-state deterministic prediction and isometric state evolution up
to global phase: for a unit vector $|\phi_R\rangle$, `PredictsDeterministically` holds if and only
if $|\phi_R\rangle = c\,U|\phi_S\rangle$ for a unit-modulus phase $c$. -/
theorem predictsDeterministically_pureProj_iff {S R : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (U : Matrix R S ℂ) (ϕS : S → ℂ) {ϕR : R → ℂ}
    (hϕR : star ϕR ⬝ᵥ ϕR = 1) :
    PredictsDeterministically (isoChannel U) (pureProj ϕS) (pureProj ϕR) ↔
      ∃ c : ℂ, star c * c = 1 ∧ ϕR = c • (U *ᵥ ϕS) := by
  rw [predictsDeterministically_iff, partialTraceLeft_starProdLeft_condStateFwd_pureProj]
  exact pureProj_eq_pureProj_iff (U *ᵥ ϕS) hϕR

/-- Exact equivalence between pure-state deterministic inference and reverse isometric state
evolution up to global phase: for a unit vector $|\phi_S\rangle$, `InfersDeterministically` holds
if and only if $|\phi_S\rangle = c\,U^\dagger|\phi_R\rangle$ for a unit-modulus phase $c$. -/
theorem infersDeterministically_pureProj_iff {S R : Type*}
    [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
    (U : Matrix R S ℂ) {ϕS : S → ℂ} (ϕR : R → ℂ)
    (hϕS : star ϕS ⬝ᵥ ϕS = 1) :
    InfersDeterministically (isoChannel Uᴴ) (pureProj ϕR) (pureProj ϕS) ↔
      ∃ c : ℂ, star c * c = 1 ∧ ϕS = c • (Uᴴ *ᵥ ϕR) := by
  rw [infersDeterministically_iff, partialTraceRight_starProdRight_condStateBwd_pureProj]
  exact pureProj_eq_pureProj_iff (Uᴴ *ᵥ ϕR) hϕS

/-- General basis-coefficient characterization of pure-state isometric causal correspondence: for
any isometry $U : M_{R \times S}(\mathbb{C})$ ($U^\dagger U = I_S$) mapping a complete orthonormal
basis $\{|m_S\rangle\}_{m \in \iota}$ of $S$ to vectors $|m_R\rangle = U|m_S\rangle$ in $R$, an
effect $|\phi_R\rangle = \sum_m a_m |m_R\rangle$ and cause $|\phi_S\rangle = \sum_m b_m |m_S\rangle$
satisfy $|\phi_R\rangle = U|\phi_S\rangle$ and $|\phi_S\rangle = U^\dagger|\phi_R\rangle$ if and
only if $a_m = b_m$ for all $m \in \iota$. -/
theorem hasDeterministicQCR_basis_coeff_iff {ι S R : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype R]
    {U : Matrix R S ℂ} (hU : Uᴴ * U = 1) {bS : ι → S → ℂ} (hbS : IsOrthonormalBasis bS)
    {bR : ι → R → ℂ} (hbR : ∀ m, bR m = U *ᵥ bS m) (a b : ι → ℂ) :
    ((∑ m : ι, a m • bR m) = U *ᵥ (∑ m : ι, b m • bS m) ∧
      (∑ m : ι, b m • bS m) = Uᴴ *ᵥ (∑ m : ι, a m • bR m)) ↔ ∀ m, a m = b m := by
  have hlin : U *ᵥ (∑ m : ι, b m • bS m) = ∑ m : ι, b m • bR m := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mulVec_smul, ← hbR m]
  have hbwd : Uᴴ *ᵥ (∑ m : ι, a m • bR m) = ∑ m : ι, a m • bS m := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mulVec_smul, hbR m, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [hlin, hbwd]
  have hbS₁ := ((isOrthonormalBasis_iff bS).mp hbS).1
  refine ⟨fun ⟨_, h2⟩ m ↦ ?_, fun h ↦ ?_⟩
  · have hdot := congrArg (fun v ↦ star (bS m) ⬝ᵥ v) h2
    simp only [dotProduct_sum, dotProduct_smul, hbS₁ m, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hdot
    exact hdot.symm
  · simp [h]

/-! ### Definition 2: Cross-System Deterministic Causal Relation and Ideal Measurement Unitary -/

/-- A cause $\tau_S$ in system $S$ deterministically predicts an effect $\tau_B =
\mathrm{Tr}_R[\tau_{RB}]$ in apparatus $B$ via a global evolution $\Lambda_M$ and initial apparatus
state $|0_A\rangle$, where $\tau_S \equiv \mathrm{Tr}_B[\tau_{RB}]$ under $e_{SR} : S \simeq R$. -/
def PredictsCrossSystem {S A R B : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (eSR : S ≃ R) (ΛM : Matrix (S × A) (S × A) ℂ →ₗ[ℂ] Matrix (R × B) (R × B) ℂ) (ψA0 : A → ℂ)
    (τS : Matrix S S ℂ) (τRB : Matrix (R × B) (R × B) ℂ) (τB : Matrix B B ℂ) : Prop :=
  τRB = Matrix.partialTraceLeft (starProdLeft (condStateFwd ΛM) (τS ⊗ₖ pureProj ψA0)) ∧
    τB = Matrix.partialTraceLeft τRB ∧
    τS = (Matrix.partialTraceRight τRB).submatrix eSR eSR

lemma predictsCrossSystem_def {S A R B : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (eSR : S ≃ R) (ΛM : Matrix (S × A) (S × A) ℂ →ₗ[ℂ] Matrix (R × B) (R × B) ℂ) (ψA0 : A → ℂ)
    (τS : Matrix S S ℂ) (τRB : Matrix (R × B) (R × B) ℂ) (τB : Matrix B B ℂ) :
    PredictsCrossSystem eSR ΛM ψA0 τS τRB τB ↔
      τRB = Matrix.partialTraceLeft (starProdLeft (condStateFwd ΛM) (τS ⊗ₖ pureProj ψA0)) ∧
        τB = Matrix.partialTraceLeft τRB ∧
        τS = (Matrix.partialTraceRight τRB).submatrix eSR eSR := by rfl

@[simp, grind =]
lemma predictsCrossSystem_iff {S A R B : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (eSR : S ≃ R) (ΛM : Matrix (S × A) (S × A) ℂ →ₗ[ℂ] Matrix (R × B) (R × B) ℂ) (ψA0 : A → ℂ)
    (τS : Matrix S S ℂ) (τRB : Matrix (R × B) (R × B) ℂ) (τB : Matrix B B ℂ) :
    PredictsCrossSystem eSR ΛM ψA0 τS τRB τB ↔
      τRB = Matrix.partialTraceLeft (starProdLeft (condStateFwd ΛM) (τS ⊗ₖ pureProj ψA0)) ∧
        τB = Matrix.partialTraceLeft τRB ∧
        τS = (Matrix.partialTraceRight τRB).submatrix eSR eSR := by rfl

/-- An observed effect $\sigma_B = \mathrm{Tr}_R[\sigma_{RB}]$ in apparatus $B$ deterministically
infers a cause $\sigma_S$ in system $S$ via a reverse global evolution $\Phi_M$ and initial
apparatus state $|0_A\rangle$, where $\sigma_S \equiv \mathrm{Tr}_B[\sigma_{RB}]$ under
$e_{SR} : S \simeq R$. -/
def InfersCrossSystem {S A R B : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (eSR : S ≃ R) (ΦM : Matrix (R × B) (R × B) ℂ →ₗ[ℂ] Matrix (S × A) (S × A) ℂ) (ψA0 : A → ℂ)
    (σRB : Matrix (R × B) (R × B) ℂ) (σB : Matrix B B ℂ) (σS : Matrix S S ℂ) : Prop :=
  σS ⊗ₖ pureProj ψA0 = Matrix.partialTraceRight (starProdRight (condStateBwd ΦM) σRB) ∧
    σB = Matrix.partialTraceLeft σRB ∧
    σS = (Matrix.partialTraceRight σRB).submatrix eSR eSR

lemma infersCrossSystem_def {S A R B : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (eSR : S ≃ R) (ΦM : Matrix (R × B) (R × B) ℂ →ₗ[ℂ] Matrix (S × A) (S × A) ℂ) (ψA0 : A → ℂ)
    (σRB : Matrix (R × B) (R × B) ℂ) (σB : Matrix B B ℂ) (σS : Matrix S S ℂ) :
    InfersCrossSystem eSR ΦM ψA0 σRB σB σS ↔
      σS ⊗ₖ pureProj ψA0 = Matrix.partialTraceRight (starProdRight (condStateBwd ΦM) σRB) ∧
        σB = Matrix.partialTraceLeft σRB ∧
        σS = (Matrix.partialTraceRight σRB).submatrix eSR eSR := by rfl

@[simp, grind =]
lemma infersCrossSystem_iff {S A R B : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (eSR : S ≃ R) (ΦM : Matrix (R × B) (R × B) ℂ →ₗ[ℂ] Matrix (S × A) (S × A) ℂ) (ψA0 : A → ℂ)
    (σRB : Matrix (R × B) (R × B) ℂ) (σB : Matrix B B ℂ) (σS : Matrix S S ℂ) :
    InfersCrossSystem eSR ΦM ψA0 σRB σB σS ↔
      σS ⊗ₖ pureProj ψA0 = Matrix.partialTraceRight (starProdRight (condStateBwd ΦM) σRB) ∧
        σB = Matrix.partialTraceLeft σRB ∧
        σS = (Matrix.partialTraceRight σRB).submatrix eSR eSR := by rfl

/-- Direct quantum Bayes' rule formulation of cross-system deterministic inference via
`bayesCondState ΛM ρSA ρRB`. -/
def InfersCrossSystemViaBayes {S A R B : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (eSR : S ≃ R) (ΛM : Matrix (S × A) (S × A) ℂ →ₗ[ℂ] Matrix (R × B) (R × B) ℂ)
    (ρSA : Matrix (S × A) (S × A) ℂ) (ρRB : Matrix (R × B) (R × B) ℂ) (ψA0 : A → ℂ)
    (σRB : Matrix (R × B) (R × B) ℂ) (σB : Matrix B B ℂ) (σS : Matrix S S ℂ) : Prop :=
  σS ⊗ₖ pureProj ψA0 =
      Matrix.partialTraceRight (starProdRight (bayesCondState ΛM ρSA ρRB) σRB) ∧
    σB = Matrix.partialTraceLeft σRB ∧
    σS = (Matrix.partialTraceRight σRB).submatrix eSR eSR

@[simp, grind =]
theorem infersCrossSystemViaBayes_iff_infersCrossSystem {S A R B : Type*}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    (eSR : S ≃ R) (ΛM : Matrix (S × A) (S × A) ℂ →ₗ[ℂ] Matrix (R × B) (R × B) ℂ)
    (ρSA : Matrix (S × A) (S × A) ℂ) (ρRB : Matrix (R × B) (R × B) ℂ) (ψA0 : A → ℂ)
    (σRB : Matrix (R × B) (R × B) ℂ) (σB : Matrix B B ℂ) (σS : Matrix S S ℂ) :
    InfersCrossSystemViaBayes eSR ΛM ρSA ρRB ψA0 σRB σB σS ↔
      InfersCrossSystem eSR (petzRecovery ΛM ρSA ρRB) ψA0 σRB σB σS := by
  simp [InfersCrossSystemViaBayes, condStateBwd_petzRecovery]

/-- Pure-state unitary criterion for cross-system deterministic prediction when $\mathcal{H}_R,
\mathcal{H}_B$ are copies of $\mathcal{H}_S, \mathcal{H}_A$. -/
theorem predictsCrossSystem_of_mulVec_eq {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (Umes : Matrix (S × A) (S × A) ℂ) (ψA0 : A → ℂ) {ϕS ϕR : S → ℂ} {ϕB : A → ℂ}
    (hU : Umes *ᵥ vecTensor ϕS ψA0 = vecTensor ϕR ϕB) (hSR : ϕS = ϕR)
    (hϕR : star ϕR ⬝ᵥ ϕR = 1) (hϕB : star ϕB ⬝ᵥ ϕB = 1) :
    PredictsCrossSystem (Equiv.refl S) (isoChannel Umes) ψA0
      (pureProj ϕS) (pureProj (vecTensor ϕR ϕB)) (pureProj ϕB) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← pureProj_vecTensor, partialTraceLeft_starProdLeft_condStateFwd_pureProj, hU]
  · exact (partialTraceLeft_pureProj_vecTensor hϕR).symm
  · rw [hSR, Equiv.coe_refl, submatrix_id_id]
    exact (partialTraceRight_pureProj_vecTensor hϕB).symm

/-- Pure-state unitary criterion for cross-system deterministic inference when $\mathcal{H}_R,
\mathcal{H}_B$ are copies of $\mathcal{H}_S, \mathcal{H}_A$. -/
theorem infersCrossSystem_of_mulVec_eq {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A]
    (Umes : Matrix (S × A) (S × A) ℂ) (ψA0 : A → ℂ) {ϕS ϕR : S → ℂ} {ϕB : A → ℂ}
    (hU : Umesᴴ *ᵥ vecTensor ϕR ϕB = vecTensor ϕS ψA0) (hSR : ϕS = ϕR)
    (hϕR : star ϕR ⬝ᵥ ϕR = 1) (hϕB : star ϕB ⬝ᵥ ϕB = 1) :
    InfersCrossSystem (Equiv.refl S) (isoChannel Umesᴴ) ψA0
      (pureProj (vecTensor ϕR ϕB)) (pureProj ϕB) (pureProj ϕS) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← pureProj_vecTensor, partialTraceRight_starProdRight_condStateBwd_pureProj, hU]
  · exact (partialTraceLeft_pureProj_vecTensor hϕR).symm
  · rw [hSR, Equiv.coe_refl, submatrix_id_id]
    exact (partialTraceRight_pureProj_vecTensor hϕB).symm

/-- The ideal quantum measurement (coherent copying / generalized CNOT) unitary matrix
$U_{\mathrm{mes}}$ on $S \times S$ for an additive group index type $S$, sending
$|i_S\rangle|j_A\rangle \mapsto |i_R\rangle|(i + j)_B\rangle$. -/
def idealMeasU (S : Type*) [DecidableEq S] [AddGroup S] : Matrix (S × S) (S × S) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2 = q.1 + q.2 then 1 else 0

lemma idealMeasU_def (S : Type*) [DecidableEq S] [AddGroup S] :
    idealMeasU S = Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2 = q.1 + q.2 then 1 else 0 := by rfl

@[simp, grind =]
lemma idealMeasU_apply (S : Type*) [DecidableEq S] [AddGroup S] (p q : S × S) :
    idealMeasU S p q = if p.1 = q.1 ∧ p.2 = q.1 + q.2 then 1 else 0 := by rfl

lemma idealMeasU_conjTranspose_mul (S : Type*) [Fintype S] [DecidableEq S] [AddGroup S] :
    (idealMeasU S)ᴴ * idealMeasU S = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, idealMeasU_apply, Fintype.sum_prod_type,
    apply_ite star, star_one, star_zero, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single i₁]
  · rw [Finset.sum_eq_single (i₁ + j₁)]
    · by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · simp

lemma idealMeasU_mul_conjTranspose (S : Type*) [Fintype S] [DecidableEq S] [AddGroup S] :
    idealMeasU S * (idealMeasU S)ᴴ = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, idealMeasU_apply, Fintype.sum_prod_type,
    apply_ite star, star_one, star_zero, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single i₁]
  · rw [Finset.sum_eq_single (-i₁ + j₁)]
    · by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj, eq_comm]
    · intro b _ hb
      have hne : j₁ ≠ i₁ + b := fun h ↦ hb (by rw [h, neg_add_cancel_left])
      simp [hne]
    · simp
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
  · simp

/-- Unitarity of $U_{\mathrm{mes}}$ in canonical `Matrix.unitaryGroup (S × S) ℂ`. -/
theorem idealMeasU_mem_unitaryGroup (S : Type*) [Fintype S] [DecidableEq S] [AddGroup S] :
    idealMeasU S ∈ Matrix.unitaryGroup (S × S) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (idealMeasU_conjTranspose_mul S)

/-- Coherent copying action of $U_{\mathrm{mes}}$ on $|\psi_S\rangle|0_A\rangle$. -/
theorem idealMeasU_mulVec_vecTensor_zero {S : Type*} [Fintype S] [DecidableEq S] [AddGroup S]
    (ψS : S → ℂ) :
    idealMeasU S *ᵥ vecTensor ψS (Pi.single 0 1) = fun p ↦ if p.1 = p.2 then ψS p.1 else 0 := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, idealMeasU_apply, vecTensor_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single 0]
    · by_cases hij : i = j <;> simp [hij, eq_comm]
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
  · simp

/-- Basis expansion
$U_{\mathrm{mes}}(|\psi_S\rangle|0_A\rangle) = \sum_i c_i |i_R\rangle|i_B\rangle$. -/
theorem idealMeasU_mulVec_vecTensor_zero_eq_sum {S : Type*}
    [Fintype S] [DecidableEq S] [AddGroup S] (ψS : S → ℂ) :
    idealMeasU S *ᵥ vecTensor ψS (Pi.single 0 1) =
      ∑ i : S, ψS i • vecTensor (Pi.single i 1) (Pi.single i 1) := by
  ext ⟨a, b⟩
  rw [idealMeasU_mulVec_vecTensor_zero]
  simp only [Finset.sum_apply, Pi.smul_apply, vecTensor_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b <;> simp [hab]
  · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
  · simp

/-- Unnormalized remote collapse induced in $R$ by local rank-1 projector
$|\phi_B\rangle\langle\phi_B|$ on $B$ after $U_{\mathrm{mes}}$. -/
theorem one_kronecker_pureProj_mulVec_idealMeasU {S : Type*}
    [Fintype S] [DecidableEq S] [AddGroup S] (ψS ϕB : S → ℂ) :
    ((1 : Matrix S S ℂ) ⊗ₖ pureProj ϕB) *ᵥ (idealMeasU S *ᵥ vecTensor ψS (Pi.single 0 1)) =
      vecTensor (fun i ↦ ψS i * star (ϕB i)) ϕB := by
  ext ⟨i, j⟩
  rw [idealMeasU_mulVec_vecTensor_zero]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, pureProj_apply, vecTensor_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp [mul_comm, mul_left_comm]
    · intro b _ hb; simp [hb.symm]
    · simp
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
  · simp

/-- Normalized post-measurement remote collapse state: for normalized $|\phi_B\rangle$ and
nonvanishing normalization factor $N = (\sum_i |c_i k_i^*|^2)^{1/2} > 0$,
$|\phi_{RB}'\rangle = \frac{1}{N}(I_R \otimes |\phi_B\rangle\langle\phi_B|)
U_{\mathrm{mes}}(|\psi_S\rangle|0_A\rangle) = |\phi_R\rangle|\phi_B\rangle$ is a unit vector with
normalized collapsed factor $|\phi_R\rangle = \frac{1}{N} \sum_i c_i k_i^* |i_R\rangle$. -/
theorem idealMeasU_normalized_collapse {S : Type*} [Fintype S] [DecidableEq S] [AddGroup S]
    (ψS ϕB : S → ℂ) (hϕB : star ϕB ⬝ᵥ ϕB = 1)
    (hN : 0 < ∑ i : S, Complex.normSq (ψS i * star (ϕB i))) :
    let N : ℝ := √(∑ i : S, Complex.normSq (ψS i * star (ϕB i)))
    let ϕR : S → ℂ := ((N⁻¹ : ℝ) : ℂ) • fun i ↦ ψS i * star (ϕB i)
    0 < N ∧
      ((N⁻¹ : ℝ) : ℂ) •
          (((1 : Matrix S S ℂ) ⊗ₖ pureProj ϕB) *ᵥ
            (idealMeasU S *ᵥ vecTensor ψS (Pi.single 0 1))) =
        vecTensor ϕR ϕB ∧
      star ϕR ⬝ᵥ ϕR = 1 ∧
      star (vecTensor ϕR ϕB) ⬝ᵥ vecTensor ϕR ϕB = 1 := by
  intro N ϕR
  have hNpos : 0 < N := Real.sqrt_pos.mpr hN
  have hvec :
      ((N⁻¹ : ℝ) : ℂ) •
          (((1 : Matrix S S ℂ) ⊗ₖ pureProj ϕB) *ᵥ
            (idealMeasU S *ᵥ vecTensor ψS (Pi.single 0 1))) =
        vecTensor ϕR ϕB := by
    rw [one_kronecker_pureProj_mulVec_idealMeasU, vecTensor_smul_left]
  have hϕR_norm : star ϕR ⬝ᵥ ϕR = 1 := by
    let w : S → ℂ := fun i ↦ ψS i * star (ϕB i)
    change star (((N⁻¹ : ℝ) : ℂ) • w) ⬝ᵥ (((N⁻¹ : ℝ) : ℂ) • w) = 1
    have hsum :
        star (((N⁻¹ : ℝ) : ℂ) • w) ⬝ᵥ (((N⁻¹ : ℝ) : ℂ) • w) =
          ((N⁻¹ * N⁻¹ * ∑ i : S, Complex.normSq (w i) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnsq : (starRingEnd ℂ) (w i) * w i = (Complex.normSq (w i) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      calc
        ((N⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (w i) * (((N⁻¹ : ℝ) : ℂ) * w i)
          = ((N⁻¹ : ℝ) : ℂ) * ((N⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (w i) * w i) := by ring
        _ = ((N⁻¹ : ℝ) : ℂ) * ((N⁻¹ : ℝ) : ℂ) * (Complex.normSq (w i) : ℂ) := by rw [hnsq]
    rw [hsum]
    norm_cast
    have hN2 : N * N = ∑ i : S, Complex.normSq (w i) := Real.mul_self_sqrt hN.le
    rw [← hN2]
    field_simp [hNpos.ne']
  have hprod_norm : star (vecTensor ϕR ϕB) ⬝ᵥ vecTensor ϕR ϕB = 1 := by
    rw [← innerAmp_def, innerAmp_vecTensor, innerAmp_def, innerAmp_def, hϕR_norm, hϕB, mul_one]
  exact ⟨hNpos, hvec, hϕR_norm, hprod_norm⟩

/-- Forward causal correspondence for basis states under $U_{\mathrm{mes}}$:
$U_{\mathrm{mes}}(|i_S\rangle|0_A\rangle) = |i_R\rangle|i_B\rangle$. -/
theorem idealMeasU_mulVec_basis {S : Type*} [Fintype S] [DecidableEq S] [AddGroup S] (i : S) :
    idealMeasU S *ᵥ vecTensor (Pi.single i 1) (Pi.single 0 1) =
      vecTensor (Pi.single i 1) (Pi.single i 1) := by
  ext ⟨a, b⟩
  rw [idealMeasU_mulVec_vecTensor_zero]
  simp only [vecTensor_apply, Pi.single_apply]
  by_cases ha : a = i
  · subst ha
    by_cases hb : a = b
    · subst hb; simp
    · simp [hb, Ne.symm hb]
  · simp [ha]

/-- Backward causal correspondence for basis states under $U_{\mathrm{mes}}^\dagger$:
$U_{\mathrm{mes}}^\dagger(|i_R\rangle|i_B\rangle) = |i_S\rangle|0_A\rangle$. -/
theorem idealMeasU_conjTranspose_mulVec_basis {S : Type*}
    [Fintype S] [DecidableEq S] [AddGroup S] (i : S) :
    (idealMeasU S)ᴴ *ᵥ vecTensor (Pi.single i 1) (Pi.single i 1) =
      vecTensor (Pi.single i 1) (Pi.single 0 1) := by
  rw [← idealMeasU_mulVec_basis i, Matrix.mulVec_mulVec, idealMeasU_conjTranspose_mul,
    Matrix.one_mulVec]

/-- Entanglement obstruction to cross-system pure-state causal correspondence for superpositions:
if $|\psi_S\rangle$ has nonvanishing amplitudes at two distinct basis states $i \neq j$, then
$U_{\mathrm{mes}}(|\psi_S\rangle|0_A\rangle)$ cannot factor as a product state. -/
theorem idealMeasU_not_exists_vecTensor_of_ne {S : Type*}
    [Fintype S] [DecidableEq S] [AddGroup S] {ψS : S → ℂ} {i j : S}
    (hij : i ≠ j) (hi : ψS i ≠ 0) (hj : ψS j ≠ 0) :
    ¬ ∃ (ϕR ϕB : S → ℂ), idealMeasU S *ᵥ vecTensor ψS (Pi.single 0 1) = vecTensor ϕR ϕB := by
  rintro ⟨ϕR, ϕB, h⟩
  have hfun (a b : S) : (if a = b then ψS a else 0) = ϕR a * ϕB b := by
    have hab := congrFun h (a, b)
    rwa [idealMeasU_mulVec_vecTensor_zero, vecTensor_apply] at hab
  have hii : ψS i = ϕR i * ϕB i := by simpa using hfun i i
  have hjj : ψS j = ϕR j * ϕB j := by simpa using hfun j j
  have hij0 : 0 = ϕR i * ϕB j := by simpa [hij] using hfun i j
  have hϕRi : ϕR i ≠ 0 := left_ne_zero_of_mul (hii ▸ hi)
  have hϕBj : ϕB j ≠ 0 := right_ne_zero_of_mul (hjj ▸ hj)
  exact mul_ne_zero hϕRi hϕBj hij0.symm

/-- Exact state-vector basis characterization for $U_{\mathrm{mes}}$: for any unit vector
$|\phi_S\rangle$ and state vector $|\phi_B\rangle$, the cross-system causal correspondence
$U_{\mathrm{mes}}(|\phi_S\rangle|0_A\rangle) = |\phi_S\rangle|\phi_B\rangle$ and
$U_{\mathrm{mes}}^\dagger(|\phi_S\rangle|\phi_B\rangle) = |\phi_S\rangle|0_A\rangle$ holds if and
only if $|\phi_S\rangle = c|i_S\rangle$ and $|\phi_B\rangle = |i_B\rangle$ for a single basis
element $i \in S$ and unit-modulus phase $c$. -/
theorem idealMeasU_causal_correspondence_iff_basis {S : Type*}
    [Fintype S] [DecidableEq S] [AddGroup S] {ϕS ϕB : S → ℂ}
    (hϕS : star ϕS ⬝ᵥ ϕS = 1) :
    (idealMeasU S *ᵥ vecTensor ϕS (Pi.single 0 1) = vecTensor ϕS ϕB ∧
      (idealMeasU S)ᴴ *ᵥ vecTensor ϕS ϕB = vecTensor ϕS (Pi.single 0 1)) ↔
      ∃ (i : S) (c : ℂ), star c * c = 1 ∧ ϕS = c • Pi.single i 1 ∧ ϕB = Pi.single i 1 := by
  refine ⟨fun ⟨hfwd, _⟩ ↦ ?_, fun ⟨i, c, _, hS, hB⟩ ↦ ?_⟩
  · have hne0 : ∃ i : S, ϕS i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ϕS = 0 := funext hall
      rw [h0, star_zero, zero_dotProduct] at hϕS
      exact zero_ne_one hϕS
    obtain ⟨i, hi⟩ := hne0
    have hvanish : ∀ j : S, j ≠ i → ϕS j = 0 := by
      intro j hj
      by_contra hnj
      exact idealMeasU_not_exists_vecTensor_of_ne hj.symm hi hnj ⟨ϕS, ϕB, hfwd⟩
    have hSi : ϕS = ϕS i • Pi.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hvanish j hj]
    have hc : star (ϕS i) * ϕS i = 1 := by
      have hn := hϕS
      rw [hSi] at hn
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul'] at hn
      rw [Finset.sum_eq_single i] at hn
      · simpa using hn
      · intro j _ hj; simp [hj]
      · simp
    have hBi : ϕB i = 1 := by
      have hii := congrFun hfwd (i, i)
      rw [idealMeasU_mulVec_vecTensor_zero, vecTensor_apply] at hii
      simp only [↓reduceIte] at hii
      exact mul_left_cancel₀ hi (by simpa using hii.symm)
    have hBj : ∀ j : S, j ≠ i → ϕB j = 0 := by
      intro j hj
      have hij := congrFun hfwd (i, j)
      rw [idealMeasU_mulVec_vecTensor_zero, vecTensor_apply] at hij
      simp only [hj.symm, ↓reduceIte] at hij
      exact (mul_eq_zero.mp hij.symm).resolve_left hi
    have hB : ϕB = Pi.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [hBi]
      · simp [hj, hBj j hj]
    exact ⟨i, ϕS i, hc, hSi, hB⟩
  · subst hS hB
    refine ⟨?_, ?_⟩
    · rw [vecTensor_smul_left, Matrix.mulVec_smul, idealMeasU_mulVec_basis, vecTensor_smul_left]
    · rw [vecTensor_smul_left, Matrix.mulVec_smul, idealMeasU_conjTranspose_mulVec_basis,
        vecTensor_smul_left]

/-- Phase-free projector characterization of cross-system causal correspondence under
$U_{\mathrm{mes}}$: for unit vectors $|\phi_S\rangle$ and $|\phi_B\rangle$, there exists a
post-measurement state $|\phi_R\rangle$ such that $|\phi_S\rangle\langle\phi_S|$ and
$|\phi_B\rangle\langle\phi_B|$ satisfy both `PredictsCrossSystem` and `InfersCrossSystem` via
$|\phi_R\rangle|\phi_B\rangle$ if and only if $|\phi_S\rangle\langle\phi_S| =
|i_S\rangle\langle i_S|$ and $|\phi_B\rangle\langle\phi_B| = |i_B\rangle\langle i_B|$ for a single
basis element $i \in S$. -/
theorem idealMeasU_crossSystem_iff_exists_basis {S : Type*}
    [Fintype S] [DecidableEq S] [AddGroup S] {ϕS ϕB : S → ℂ}
    (hϕS : star ϕS ⬝ᵥ ϕS = 1) (hϕB : star ϕB ⬝ᵥ ϕB = 1) :
    (∃ ϕR : S → ℂ,
      PredictsCrossSystem (Equiv.refl S) (isoChannel (idealMeasU S)) (Pi.single 0 1)
        (pureProj ϕS) (pureProj (vecTensor ϕR ϕB)) (pureProj ϕB) ∧
      InfersCrossSystem (Equiv.refl S) (isoChannel (idealMeasU S)ᴴ) (Pi.single 0 1)
        (pureProj (vecTensor ϕR ϕB)) (pureProj ϕB) (pureProj ϕS)) ↔
      ∃ i : S,
        pureProj ϕS = pureProj (Pi.single i 1) ∧ pureProj ϕB = pureProj (Pi.single i 1) := by
  refine ⟨fun ⟨ϕR, hpred, _⟩ ↦ ?_, fun ⟨i, hS, hB⟩ ↦ ?_⟩
  · rw [predictsCrossSystem_iff, ← pureProj_vecTensor,
      partialTraceLeft_starProdLeft_condStateFwd_pureProj] at hpred
    have hnorm0 : star (Pi.single (0 : S) (1 : ℂ)) ⬝ᵥ Pi.single (0 : S) (1 : ℂ) = 1 := by simp
    have hnormU :
        star (idealMeasU S *ᵥ vecTensor ϕS (Pi.single (0 : S) 1)) ⬝ᵥ
          (idealMeasU S *ᵥ vecTensor ϕS (Pi.single (0 : S) 1)) = 1 := by
      have hvec :
          star (vecTensor ϕS (Pi.single (0 : S) (1 : ℂ))) ⬝ᵥ
            vecTensor ϕS (Pi.single (0 : S) (1 : ℂ)) = 1 := by
        rw [← innerAmp_def, innerAmp_vecTensor, innerAmp_def, innerAmp_def, hϕS, hnorm0, mul_one]
      rw [Matrix.star_mulVec, dotProduct_mulVec, Matrix.vecMul_vecMul,
        idealMeasU_conjTranspose_mul, Matrix.vecMul_one, hvec]
    obtain ⟨c, _, hvec⟩ :=
      (pureProj_eq_pureProj_iff (vecTensor ϕR ϕB) hnormU).mp hpred.1.symm
    have hne0 : ∃ i : S, ϕS i ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ϕS = 0 := funext hall
      rw [h0, star_zero, zero_dotProduct] at hϕS
      exact zero_ne_one hϕS
    obtain ⟨i, hi⟩ := hne0
    have hvanish : ∀ j : S, j ≠ i → ϕS j = 0 := by
      intro j hj
      by_contra hnj
      exact idealMeasU_not_exists_vecTensor_of_ne hj.symm hi hnj
        ⟨c • ϕR, ϕB, by rw [vecTensor_smul_left, ← hvec]⟩
    have hSi : ϕS = ϕS i • Pi.single i 1 := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hvanish j hj]
    have hcS : star (ϕS i) * ϕS i = 1 := by
      have hn := hϕS; rw [hSi] at hn
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul'] at hn
      rw [Finset.sum_eq_single i] at hn
      · simpa using hn
      · intro j _ hj; simp [hj]
      · simp
    have hii := congrFun hvec (i, i)
    rw [idealMeasU_mulVec_vecTensor_zero] at hii
    simp only [↓reduceIte, Pi.smul_apply, vecTensor_apply, smul_eq_mul] at hii
    have hprod : (c * ϕR i) * ϕB i = ϕS i := by linear_combination -hii
    have hcR : c * ϕR i ≠ 0 := left_ne_zero_of_mul (by rwa [hprod])
    have hBj : ∀ j : S, j ≠ i → ϕB j = 0 := by
      intro j hj
      have hij := congrFun hvec (i, j)
      rw [idealMeasU_mulVec_vecTensor_zero] at hij
      simp only [hj.symm, ↓reduceIte, Pi.smul_apply, vecTensor_apply, smul_eq_mul] at hij
      exact (mul_eq_zero.mp (by linear_combination -hij : (c * ϕR i) * ϕB j = 0)).resolve_left hcR
    have hBi : ϕB = ϕB i • Pi.single i 1 := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hBj j hj]
    have hcB : star (ϕB i) * ϕB i = 1 := by
      have hn := hϕB; rw [hBi] at hn
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul'] at hn
      rw [Finset.sum_eq_single i] at hn
      · simpa using hn
      · intro j _ hj; simp [hj]
      · simp
    exact ⟨i, (pureProj_eq_pureProj_iff _ hϕS).mpr ⟨ϕS i, hcS, hSi⟩,
      (pureProj_eq_pureProj_iff _ hϕB).mpr ⟨ϕB i, hcB, hBi⟩⟩
  · refine ⟨Pi.single i 1, ?_⟩
    have hnormi : star (Pi.single i (1 : ℂ)) ⬝ᵥ Pi.single i (1 : ℂ) = 1 := by simp
    have hrew : pureProj (vecTensor (Pi.single i 1) ϕB) =
        pureProj (vecTensor (Pi.single i 1) (Pi.single i 1)) := by
      rw [pureProj_vecTensor, pureProj_vecTensor, hB]
    rw [hS, hB, hrew]
    exact ⟨predictsCrossSystem_of_mulVec_eq (idealMeasU S) (Pi.single 0 1)
        (idealMeasU_mulVec_basis i) rfl hnormi hnormi,
      infersCrossSystem_of_mulVec_eq (idealMeasU S) (Pi.single 0 1)
        (idealMeasU_conjTranspose_mulVec_basis i) rfl hnormi hnormi⟩

end Papers.arxiv_2207_08623
