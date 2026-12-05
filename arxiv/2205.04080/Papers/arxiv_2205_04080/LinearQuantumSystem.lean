module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2205_04080.QuantumIto
public import TauCeti.Analysis.Matrix.Exponential.Block

/-!
# Bosonic and Quadrature SLH Linear Quantum Systems, Physical Realizability, and Transfer Matrices

This module formalizes the SLH system matrices, physical realizability conditions, equal-time and
causal output commutation preservation, impulse response, transfer function para-unitarity, passive
quantum linear systems, and real quadrature operator representation in Section 2 of Guofeng Zhang
and Zhiyuan Dong, *"Linear quantum systems: a tutorial"*, `arXiv:2205.04080v1`, under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2205.04080».BosonicSLH`, `Papers.«arxiv-2205.04080».QuadratureSLH`,
  `Papers.«arxiv-2205.04080».IsPhysicallyRealizable`:
  bosonic and real-quadrature SLH parameter structures, Quantum Langevin system matrices
  $(\mathcal{A}, \mathcal{B}, \mathcal{C}, \mathcal{D}, \mathcal{E})$ and
  $(\mathbb{A}, \mathbb{B}, \mathbb{C}, \mathbb{D}, \mathbb{E})$, and physical realizability.
- `Papers.«arxiv-2205.04080».exp_sysA_jDiag_add_integral_eq`,
  `Papers.«arxiv-2205.04080».jDiag_mul_conjTranspose_sysC_add_sysB_jDiag_conjTranspose_sysD`:
  preservation of equal-time and causal output canonical commutation relations (`eq:phys_realiz`).
- `Papers.«arxiv-2205.04080».impulseResponseReg`, `Papers.«arxiv-2205.04080».transferMatrix`,
  `Papers.«arxiv-2205.04080».flatAdjoint_transferMatrix_neg_star_mul_transferMatrix`,
  `Papers.«arxiv-2205.04080».transferMatrix_imagAxis_flat_unitary`,
  `Papers.«arxiv-2205.04080».transferMatrix_passive_eq_fromBlocks`,
  `Papers.«arxiv-2205.04080».passiveTransferMatrix_imagAxis_unitary`:
  doubled-up impulse response structure, transfer matrix $\flat$-para-unitarity, and passive
  system reduction.

## Source correspondence

- Section 2, Eqs. `eq:sys`–`eq:real_sys_2` (lines 783–1128): `BosonicSLH`, `QuadratureSLH`,
  `BosonicSLH.isPhysicallyRealizable`, `exp_sysA_jDiag_add_integral_eq`,
  `jDiag_mul_conjTranspose_sysC_add_sysB_jDiag_conjTranspose_sysD`,
  `impulseResponseMinus_eq_blockFormula`, `impulseResponsePlus_eq_blockFormula`,
  `impulseResponseReg_eq_doubledUp_gen`, `impulseResponseReg_eq_doubledUp`,
  `flatAdjoint_transferMatrix_neg_star_mul_transferMatrix`,
  `transferMatrix_imagAxis_flat_unitary`, `passive_impulseResponsePlus_eq_zero`,
  `transferMatrix_passive_eq_fromBlocks`, `passiveTransferMatrix_imagAxis_unitary`,
  `quadLambda`, `quadD_eq_fromBlocks`, `quadC_eq_fromBlocks`, `quadB_eq`, `quadA_eq`, `quadE_eq`,
  `realSysA_add_realSharpAdjoint_add_realSysB_mul_realSharpAdjoint`.
-/

@[expose] public section

namespace Papers.arxiv_2205_04080

open Matrix
open scoped Matrix ComplexOrder

variable {ι κ μ : Type*}

/-! ### Section 2: Bosonic SLH System, Physical Realizability, and CCR Preservation -/

/-- Bosonic SLH parameters $(\Omega_-, \Omega_+, C_-, C_+, S, K)$ of a linear quantum system with
mode index `ι`, bosonic field channel index `κ`, and classical control index `μ`. -/
structure BosonicSLH (ι κ μ : Type*)
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] where
  /-- Diagonal block $\Omega_-$ of the quadratic system Hamiltonian matrix $\Omega$. -/
  Ωminus : Matrix ι ι ℂ
  /-- Off-diagonal squeezing block $\Omega_+$ of the quadratic system Hamiltonian matrix. -/
  Ωplus : Matrix ι ι ℂ
  /-- Annihilation coupling matrix $C_-$. -/
  Cminus : Matrix κ ι ℂ
  /-- Creation coupling matrix $C_+$. -/
  Cplus : Matrix κ ι ℂ
  /-- Unitary field scattering matrix $S$. -/
  S : Matrix κ κ ℂ
  /-- Classical control modulation matrix $K$. -/
  K : Matrix (ι ⊕ ι) (μ ⊕ μ) ℂ
  /-- Hermitian symmetry $\Omega_-^\dagger = \Omega_-$. -/
  hΩminus : Ωminus.IsHermitian
  /-- Complex symmetric squeezing condition $\Omega_+^\top = \Omega_+$. -/
  hΩplus : Ωplusᵀ = Ωplus
  /-- Right unitarity $S S^\dagger = I_\kappa$. -/
  hS_mul : S * Sᴴ = 1
  /-- Left unitarity $S^\dagger S = I_\kappa$. -/
  hS_conj_mul : Sᴴ * S = 1

theorem neg_I_smul_jDiag_mul_doubledUp [Fintype ι] [DecidableEq ι] (U V : Matrix ι κ ℂ) :
    -Complex.I • (jDiag ι * doubledUp U V) = doubledUp (-Complex.I • U) (-Complex.I • V) := by
  simp [jDiag_def, doubledUp_def, fromBlocks_multiply, fromBlocks_smul, fromBlocks_neg]

theorem real_smul_doubledUp (r : ℝ) (U V : Matrix ι κ ℂ) :
    (r : ℂ) • doubledUp U V = doubledUp ((r : ℂ) • U) ((r : ℂ) • V) := by
  ext (i | i) (j | j) <;> simp [doubledUp_def]

/-- Physical realizability conditions $\mathcal{A} + \mathcal{A}^\flat +
\mathcal{B}\mathcal{B}^\flat = 0$ and $\mathcal{B} = -\mathcal{C}^\flat \mathcal{D}$ (`eq:PR_a_b`).
-/
def IsPhysicallyRealizable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ)
    (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℂ) (D : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ) : Prop :=
  A + flatAdjoint A + B * flatAdjoint B = 0 ∧ B = -flatAdjoint C * D

theorem isPhysicallyRealizable_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ)
    (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℂ) (D : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ) :
    IsPhysicallyRealizable A B C D ↔
      A + flatAdjoint A + B * flatAdjoint B = 0 ∧ B = -flatAdjoint C * D := Iff.rfl

/-- Equivalence of $\mathcal{A} J_\iota + J_\iota \mathcal{A}^\dagger + \mathcal{B} J_\kappa
\mathcal{B}^\dagger = 0$ and $\mathcal{A} + \mathcal{A}^\flat + \mathcal{B}\mathcal{B}^\flat = 0$.
-/
theorem ccr_drift_eq_zero_iff_physicallyRealizable [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) :
    A * jDiag ι + jDiag ι * Aᴴ + B * jDiag κ * Bᴴ = 0 ↔
      A + flatAdjoint A + B * flatAdjoint B = 0 := by
  have hfactor : (A + flatAdjoint A + B * flatAdjoint B) * jDiag ι =
      A * jDiag ι + jDiag ι * Aᴴ + B * jDiag κ * Bᴴ := by
    simp only [flatAdjoint, Matrix.add_mul, Matrix.mul_assoc, jDiag_mul_self, Matrix.mul_one]
  rw [← hfactor]
  refine ⟨fun h ↦ by simpa [Matrix.mul_assoc] using congrArg (· * jDiag ι) h,
    fun h ↦ by rw [h, Matrix.zero_mul]⟩

section SystemMatrices
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- Doubled-up Hamiltonian coefficient matrix $\Omega = \Delta(\Omega_-, \Omega_+)$. -/
def omegaMat (P : BosonicSLH ι κ μ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := doubledUp P.Ωminus P.Ωplus

theorem omegaMat_def (P : BosonicSLH ι κ μ) : omegaMat P = doubledUp P.Ωminus P.Ωplus := rfl

theorem isDoubledUp_omegaMat (P : BosonicSLH ι κ μ) : IsDoubledUp (omegaMat P) :=
  isDoubledUp_doubledUp P.Ωminus P.Ωplus

/-- The doubled-up Hamiltonian matrix $\Omega = \Delta(\Omega_-, \Omega_+)$ is Hermitian. -/
theorem omegaMat_isHermitian (P : BosonicSLH ι κ μ) : (omegaMat P).IsHermitian := by
  change (omegaMat P)ᴴ = omegaMat P
  have h1 : (P.Ωminus)ᴴ = P.Ωminus := P.hΩminus.eq
  have h2 : (conjMat P.Ωplus)ᴴ = P.Ωplus := by rw [conjTranspose_conjMat, P.hΩplus]
  have h3 : (P.Ωplus)ᴴ = conjMat P.Ωplus := by rw [← transpose_conjMat_eq_conjTranspose, P.hΩplus]
  have h4 : (conjMat P.Ωminus)ᴴ = conjMat P.Ωminus := by
    rw [conjTranspose_conjMat, ← conjMat_conjTranspose, h1]
  simp [omegaMat, doubledUp_def, fromBlocks_conjTranspose, h1, h2, h3, h4]

/-- Feedthrough system matrix $\mathcal{D} = \Delta(S, 0)$. -/
def sysD (P : BosonicSLH ι κ μ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := doubledUp P.S 0

theorem sysD_def (P : BosonicSLH ι κ μ) : sysD P = doubledUp P.S 0 := rfl

/-- Output coupling matrix $\mathcal{C} = \Delta(C_-, C_+)$. -/
def sysC (P : BosonicSLH ι κ μ) : Matrix (κ ⊕ κ) (ι ⊕ ι) ℂ := doubledUp P.Cminus P.Cplus

theorem sysC_def (P : BosonicSLH ι κ μ) : sysC P = doubledUp P.Cminus P.Cplus := rfl

/-- Input coupling matrix $\mathcal{B} = -\mathcal{C}^\flat \mathcal{D}$. -/
def sysB (P : BosonicSLH ι κ μ) : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ := -flatAdjoint (sysC P) * sysD P

theorem sysB_def (P : BosonicSLH ι κ μ) : sysB P = -flatAdjoint (sysC P) * sysD P := rfl

/-- Drift matrix $\mathcal{A} = -\imath J_\iota \Omega - \frac{1}{2} \mathcal{C}^\flat \mathcal{C}$.
-/
noncomputable def sysA (P : BosonicSLH ι κ μ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  -Complex.I • (jDiag ι * omegaMat P) - (1 / 2 : ℂ) • (flatAdjoint (sysC P) * sysC P)

theorem sysA_def (P : BosonicSLH ι κ μ) :
    sysA P = -Complex.I • (jDiag ι * omegaMat P) - (1 / 2 : ℂ) • (flatAdjoint (sysC P) * sysC P) :=
  rfl

/-- Classical drive matrix $\mathcal{E} = -\imath (J_\iota K + \mathbb{J}_\iota K^\# \Sigma_\mu)$.
-/
def sysE (P : BosonicSLH ι κ μ) : Matrix (ι ⊕ ι) (μ ⊕ μ) ℂ :=
  -Complex.I • (jDiag ι * P.K + jSymp ι * conjMat P.K * swapDiag μ)

theorem sysE_def (P : BosonicSLH ι κ μ) :
    sysE P = -Complex.I • (jDiag ι * P.K + jSymp ι * conjMat P.K * swapDiag μ) := rfl

theorem isDoubledUp_sysD (P : BosonicSLH ι κ μ) : IsDoubledUp (sysD P) :=
  isDoubledUp_doubledUp P.S 0

theorem isDoubledUp_sysC (P : BosonicSLH ι κ μ) : IsDoubledUp (sysC P) :=
  isDoubledUp_doubledUp P.Cminus P.Cplus

theorem isDoubledUp_sysB (P : BosonicSLH ι κ μ) : IsDoubledUp (sysB P) :=
  ((isDoubledUp_sysC P).flatAdjoint.neg).mul (isDoubledUp_sysD P)

/-- The feedthrough matrix $\mathcal{D} = \Delta(S, 0)$ is Bogoliubov. -/
theorem isBogoliubov_sysD (P : BosonicSLH ι κ μ) : IsBogoliubov (sysD P) := by
  refine ⟨isDoubledUp_sysD P, ?_, ?_⟩ <;> simp [sysD, P.hS_mul, P.hS_conj_mul]

@[simp, grind =] theorem sysD_mul_flatAdjoint (P : BosonicSLH ι κ μ) :
    sysD P * flatAdjoint (sysD P) = 1 := (isBogoliubov_sysD P).2.1

@[simp, grind =] theorem flatAdjoint_mul_sysD (P : BosonicSLH ι κ μ) :
    flatAdjoint (sysD P) * sysD P = 1 := (isBogoliubov_sysD P).2.2

theorem isDoubledUp_sysA (P : BosonicSLH ι κ μ) : IsDoubledUp (sysA P) := by
  rw [sysA_def]
  refine IsDoubledUp.sub ?_ ?_
  · rw [omegaMat_def, neg_I_smul_jDiag_mul_doubledUp]; exact isDoubledUp_doubledUp _ _
  · rcases ((isDoubledUp_sysC P).flatAdjoint.mul (isDoubledUp_sysC P)) with ⟨U, V, hUV⟩
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hUV, hhalf, real_smul_doubledUp]; exact isDoubledUp_doubledUp _ _

theorem isDoubledUp_sysE (P : BosonicSLH ι κ μ) : IsDoubledUp (sysE P) := by
  rw [isDoubledUp_iff_swapDiag_conjMat, sysE_def]
  rw [conjMat_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, conjMat_add, conjMat_mul,
    conjMat_mul, conjMat_mul, conjMat_jDiag, conjMat_jSymp, conjMat_conjMat, conjMat_swapDiag,
    Matrix.mul_smul, Matrix.smul_mul]
  have hsj : swapDiag ι * jSymp ι = -jDiag ι := by
    simp [swapDiag_def, jSymp_def, jDiag_def, fromBlocks_multiply, fromBlocks_neg]
  have h1 : swapDiag ι * (jDiag ι * conjMat P.K + jSymp ι * P.K * swapDiag μ) * swapDiag μ =
      -(jDiag ι * P.K + jSymp ι * conjMat P.K * swapDiag μ) := by
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc (swapDiag ι) (jDiag ι),
      swapDiag_mul_jDiag]
    have hb : swapDiag ι * (jSymp ι * P.K * swapDiag μ) * swapDiag μ = -jDiag ι * P.K := by
      calc swapDiag ι * (jSymp ι * P.K * swapDiag μ) * swapDiag μ
        _ = (swapDiag ι * jSymp ι) * P.K * (swapDiag μ * swapDiag μ) := by simp [Matrix.mul_assoc]
        _ = -jDiag ι * P.K := by rw [hsj, swapDiag_mul_self, Matrix.mul_one]
    rw [hb]; simp only [Matrix.neg_mul]; abel
  rw [h1, smul_neg, neg_smul]

/-- Every system generated by `BosonicSLH` satisfies the physical realizability conditions
(`eq:PR_a_b`). -/
theorem BosonicSLH.isPhysicallyRealizable (P : BosonicSLH ι κ μ) :
    IsPhysicallyRealizable (sysA P) (sysB P) (sysC P) (sysD P) := by
  refine ⟨?_, rfl⟩
  have hΩ : flatAdjoint (jDiag ι * omegaMat P) = jDiag ι * omegaMat P := by
    simp [flatAdjoint, Matrix.mul_assoc, (omegaMat_isHermitian P).eq]
  have hB : sysB P * flatAdjoint (sysB P) = flatAdjoint (sysC P) * sysC P := by
    simp only [sysB, flatAdjoint_mul, flatAdjoint_neg, flatAdjoint_flatAdjoint, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc, Matrix.mul_assoc (flatAdjoint (sysC P)),
      sysD_mul_flatAdjoint, Matrix.mul_one]
  rw [hB, sysA_def, flatAdjoint_sub, flatAdjoint_smul, flatAdjoint_smul,
    hΩ, flatAdjoint_mul, flatAdjoint_flatAdjoint]
  ext i j; simp; ring

/-- Causal output commutation identity
$J_\iota \mathcal{C}^\dagger + \mathcal{B} J_\kappa \mathcal{D}^\dagger = 0$, ensuring
$[\breve{\mathbf{a}}(t), \breve{\mathbf{b}}_{\mathrm{out}}^\dagger(r)] = 0$ for $r < t$
(`eq:phys_realiz`, line 852). -/
theorem jDiag_mul_conjTranspose_sysC_add_sysB_jDiag_conjTranspose_sysD (P : BosonicSLH ι κ μ) :
    jDiag ι * (sysC P)ᴴ + sysB P * jDiag κ * (sysD P)ᴴ = 0 := by
  have hDJ : sysD P * jDiag κ * (sysD P)ᴴ = jDiag κ := by
    have h := congrArg (· * jDiag κ) (sysD_mul_flatAdjoint P)
    simpa [flatAdjoint, Matrix.mul_assoc] using h
  calc jDiag ι * (sysC P)ᴴ + sysB P * jDiag κ * (sysD P)ᴴ
    _ = jDiag ι * (sysC P)ᴴ - (jDiag ι * (sysC P)ᴴ * jDiag κ) * (sysD P * jDiag κ * (sysD P)ᴴ) := by
      simp [sysB, flatAdjoint, Matrix.mul_assoc, sub_eq_add_neg]
    _ = 0 := by rw [hDJ]; simp [Matrix.mul_assoc]

section CCRPreservation
open scoped Matrix.Norms.L2Operator

/-- Preservation of the equal-time bosonic commutation relation (`eq:phys_realiz`, line 849):
$e^{\mathcal{A}t} J_\iota e^{\mathcal{A}^\dagger t} + \int_0^t e^{\mathcal{A}v}
(\mathcal{B} J_\kappa \mathcal{B}^\dagger) e^{\mathcal{A}^\dagger v}\,dv = J_\iota$ for all
$t \in \mathbb{R}$. -/
theorem exp_sysA_jDiag_add_integral_eq (P : BosonicSLH ι κ μ) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • sysA P) * jDiag ι * (NormedSpace.exp ((t : ℂ) • sysA P))ᴴ +
      (∫ v in (0 : ℝ)..t,
        NormedSpace.exp ((v : ℂ) • sysA P) * (sysB P * jDiag κ * (sysB P)ᴴ) *
          (NormedSpace.exp ((v : ℂ) • sysA P))ᴴ) = jDiag ι := by
  let A := sysA P
  let Q := sysB P * jDiag κ * (sysB P)ᴴ
  have hdrift : A * jDiag ι + jDiag ι * Aᴴ + Q = 0 :=
    (ccr_drift_eq_zero_iff_physicallyRealizable A (sysB P)).mpr P.isPhysicallyRealizable.1
  have hAQ : A * jDiag ι + jDiag ι * Aᴴ = -Q := eq_neg_of_add_eq_zero_left hdrift
  have hexp_conj : ∀ s : ℝ,
      (NormedSpace.exp (s • sysA P))ᴴ = NormedSpace.exp (s • (sysA P)ᴴ) := fun s ↦ by
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, star_trivial]
  let : NormedAlgebra ℚ (Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) := .restrictScalars ℚ ℝ _
  let g : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    fun s ↦ NormedSpace.exp (s • A) * jDiag ι * NormedSpace.exp (s • Aᴴ)
  let dg : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    fun s ↦ NormedSpace.exp (s • A) * Q * NormedSpace.exp (s • Aᴴ)
  have hderiv : ∀ s : ℝ, HasDerivAt g (-dg s) s := fun s ↦ by
    have h1 := hasDerivAt_exp_smul_const A s
    have h2 := hasDerivAt_exp_smul_const' Aᴴ s
    have h := (h1.mul_const (jDiag ι)).mul h2
    refine h.congr_deriv ?_
    calc (NormedSpace.exp (s • A) * A * jDiag ι) * NormedSpace.exp (s • Aᴴ) +
          NormedSpace.exp (s • A) * jDiag ι * (Aᴴ * NormedSpace.exp (s • Aᴴ))
      _ = NormedSpace.exp (s • A) * (A * jDiag ι + jDiag ι * Aᴴ) * NormedSpace.exp (s • Aᴴ) := by
        simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = -dg s := by rw [hAQ]; simp [dg]
  have hcont : Continuous dg :=
    ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
      continuous_const).mul
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hderiv s) (hcont.neg.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg] at hint
  have hg0 : g 0 = jDiag ι := by simp [g]
  rw [hg0] at hint
  have hgt : NormedSpace.exp ((t : ℂ) • sysA P) * jDiag ι *
      (NormedSpace.exp ((t : ℂ) • sysA P))ᴴ = g t := by
    simp [g, A, hexp_conj]
  have hdg_eq : (fun v : ℝ ↦ NormedSpace.exp ((v : ℂ) • sysA P) *
      (sysB P * jDiag κ * (sysB P)ᴴ) * (NormedSpace.exp ((v : ℂ) • sysA P))ᴴ) = dg := by
    funext v
    simp [dg, A, Q, hexp_conj]
  rw [hgt, hdg_eq, neg_eq_iff_eq_neg.mp hint]
  abel

end CCRPreservation

/-! ### Section 2: Impulse Response and Transfer Matrix Para-Unitarity -/

/-- Regular impulse response matrix $-\mathcal{C} e^{\mathcal{A} t} \mathcal{C}^\flat \mathcal{D}$
(`eq:gg`). -/
noncomputable def impulseResponseReg (P : BosonicSLH ι κ μ) (t : ℝ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
  -sysC P * NormedSpace.exp ((t : ℂ) • sysA P) * flatAdjoint (sysC P) * sysD P

theorem impulseResponseReg_def (P : BosonicSLH ι κ μ) (t : ℝ) :
    impulseResponseReg P t =
      -sysC P * NormedSpace.exp ((t : ℂ) • sysA P) * flatAdjoint (sysC P) * sysD P := rfl

/-- Diagonal impulse response block $g_{G^-}(t)$ (`eq:io`). -/
noncomputable def impulseResponseMinus (P : BosonicSLH ι κ μ) (t : ℝ) : Matrix κ κ ℂ :=
  (-sysC P * NormedSpace.exp ((t : ℂ) • sysA P) * flatAdjoint (sysC P)).toBlocks₁₁ * P.S

/-- Off-diagonal impulse response block $g_{G^+}(t)$ for $S = I_\kappa$ (`eq:io`). -/
noncomputable def impulseResponsePlus (P : BosonicSLH ι κ μ) (t : ℝ) : Matrix κ κ ℂ :=
  (-sysC P * NormedSpace.exp ((t : ℂ) • sysA P) * flatAdjoint (sysC P)).toBlocks₁₂

/-- Off-diagonal impulse response block $g_{G^+,S}(t) = g_{G^+}(t) S^\#$ for general $S$. -/
noncomputable def impulseResponsePlusGen (P : BosonicSLH ι κ μ) (t : ℝ) : Matrix κ κ ℂ :=
  impulseResponsePlus P t * conjMat P.S

/-- The regular impulse response matrix $g_G(t)$ is doubled-up for all $t \in \mathbb{R}$. -/
theorem isDoubledUp_impulseResponseReg (P : BosonicSLH ι κ μ) (t : ℝ) :
    IsDoubledUp (impulseResponseReg P t) := by
  have htA : IsDoubledUp ((t : ℂ) • sysA P) := by
    rcases isDoubledUp_sysA P with ⟨U, V, hUV⟩
    rw [hUV, real_smul_doubledUp]; exact isDoubledUp_doubledUp _ _
  exact (((isDoubledUp_sysC P).neg.mul htA.exp).mul
    (isDoubledUp_sysC P).flatAdjoint).mul (isDoubledUp_sysD P)

/-- Doubled-up decomposition $g_G(t) = \Delta(g_{G^-}(t), g_{G^+,S}(t))$ for general $S$. -/
theorem impulseResponseReg_eq_doubledUp_gen (P : BosonicSLH ι κ μ) (t : ℝ) :
    impulseResponseReg P t = doubledUp (impulseResponseMinus P t) (impulseResponsePlusGen P t) := by
  have hD := (isDoubledUp_impulseResponseReg P t).eq_doubledUp_toBlocks
  have htA : IsDoubledUp ((t : ℂ) • sysA P) := by
    rcases isDoubledUp_sysA P with ⟨U, V, hUV⟩
    rw [hUV, real_smul_doubledUp]; exact isDoubledUp_doubledUp _ _
  have hM := (((isDoubledUp_sysC P).neg.mul htA.exp).mul
    (isDoubledUp_sysC P).flatAdjoint).eq_doubledUp_toBlocks
  have h11 : (impulseResponseReg P t).toBlocks₁₁ = impulseResponseMinus P t := by
    rw [impulseResponseReg_def, hM, sysD_def, doubledUp_mul]
    simp [impulseResponseMinus, doubledUp_def]
  have h12 : (impulseResponseReg P t).toBlocks₁₂ = impulseResponsePlusGen P t := by
    rw [impulseResponseReg_def, hM, sysD_def, doubledUp_mul]
    simp [impulseResponsePlusGen, impulseResponsePlus, doubledUp_def]
  rw [← h11, ← h12, ← hD]

/-- Doubled-up block decomposition $g_G(t) = \Delta(g_{G^-}(t), g_{G^+}(t))$ when $S = I_\kappa$
(`eq:impulse`). -/
theorem impulseResponseReg_eq_doubledUp (P : BosonicSLH ι κ μ) (hS : P.S = 1) (t : ℝ) :
    impulseResponseReg P t = doubledUp (impulseResponseMinus P t) (impulseResponsePlus P t) := by
  rw [impulseResponseReg_eq_doubledUp_gen, impulseResponsePlusGen, hS, conjMat_one, Matrix.mul_one]

/-- Explicit block formula `eq:io` (line 882) for the regular part of $g_{G^-}(t)$:
$g_{G^-}(t) = -[C_-\; C_+] e^{\mathcal{A} t} [C_-^\dagger;\; -C_+^\dagger] S$. -/
theorem impulseResponseMinus_eq_blockFormula (P : BosonicSLH ι κ μ) (t : ℝ) :
    impulseResponseMinus P t =
      -(fromCols P.Cminus P.Cplus * NormedSpace.exp ((t : ℂ) • sysA P) *
        fromRows P.Cminusᴴ (-P.Cplusᴴ)) * P.S := by
  rw [impulseResponseMinus, sysC_def, flatAdjoint_doubledUp, Matrix.neg_mul, Matrix.neg_mul]
  congr 2
  ext i j
  simp [doubledUp_def, toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Explicit block formula `eq:io` (line 890) for $g_{G^+}(t)$:
$g_{G^+}(t) = -[C_-\; C_+] e^{\mathcal{A} t} [-C_+^\top;\; C_-^\top]$. -/
theorem impulseResponsePlus_eq_blockFormula (P : BosonicSLH ι κ μ) (t : ℝ) :
    impulseResponsePlus P t =
      -(fromCols P.Cminus P.Cplus * NormedSpace.exp ((t : ℂ) • sysA P) *
        fromRows (-P.Cplusᵀ) P.Cminusᵀ) := by
  rw [impulseResponsePlus, sysC_def, flatAdjoint_doubledUp, Matrix.neg_mul, Matrix.neg_mul]
  ext i j
  simp [doubledUp_def, toBlocks₁₂, Matrix.mul_apply, Fintype.sum_sum_type]

end SystemMatrices

/-- Counterexample to `eq:impulse` (line 902) when $S \neq I_\kappa$: a Hurwitz-stable 1-mode,
2-channel `BosonicSLH` system with $S = -I_2$ where at $t = 1 > 0$ we have
$g_G(1) \neq \Delta(g_{G^-}(1), g_{G^+}(1))$ because the $(1,2)$ block is multiplied by
$S^\# = -I_2$. -/
theorem exists_impulseResponseReg_ne_doubledUp_impulseResponsePlus :
    ∃ (P : BosonicSLH (Fin 1) (Fin 2) (Fin 0)) (t : ℝ),
      0 < t ∧ (∀ lam : ℂ, ∀ v : Fin 1 ⊕ Fin 1 → ℂ, v ≠ 0 → sysA P *ᵥ v = lam • v → lam.re < 0) ∧
      impulseResponseReg P t ≠ doubledUp (impulseResponseMinus P t) (impulseResponsePlus P t) := by
  let Cm : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 2 else 0
  let Cp : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let P : BosonicSLH (Fin 1) (Fin 2) (Fin 0) :=
    ⟨0, 0, Cm, Cp, -1, 0, isHermitian_zero, transpose_zero, by simp, by simp⟩
  have hA : sysA P = -(3 / 2 : ℂ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) := by
    rw [sysA_def, omegaMat_def, sysC_def, flatAdjoint_doubledUp]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [P, Cm, Cp, jDiag_def, doubledUp_def, Matrix.mul_apply, Fintype.sum_sum_type,
        map_ofNat, Function.swap] <;> norm_num
  have hHurwitz : ∀ lam : ℂ, ∀ v : Fin 1 ⊕ Fin 1 → ℂ, v ≠ 0 →
      sysA P *ᵥ v = lam • v → lam.re < 0 := by
    intro lam v hv heig
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hv
    rw [hA, smul_mulVec, one_mulVec] at heig
    have hp_eq := congrFun heig p
    simp only [Pi.smul_apply, smul_eq_mul] at hp_eq
    have hlam : lam = -(3 / 2 : ℂ) := mul_right_cancel₀ hp hp_eq.symm
    rw [hlam]; norm_num
  have hexp : NormedSpace.exp (((1 : ℝ) : ℂ) • sysA P) =
      Complex.exp (-(3 / 2 : ℂ)) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) := by
    have hdiag : ((1 : ℝ) : ℂ) • sysA P = diagonal (fun _ ↦ -(3 / 2 : ℂ)) := by
      rw [Complex.ofReal_one, one_smul, hA]; ext p q; by_cases hpq : p = q <;> simp [hpq]
    rw [hdiag, Matrix.exp_diagonal]
    ext p q; by_cases hpq : p = q <;> simp [hpq, ← Complex.exp_eq_exp_ℂ]
  refine ⟨P, 1, zero_lt_one, hHurwitz, fun heq ↦ ?_⟩
  rw [impulseResponseReg_eq_doubledUp_gen] at heq
  have hentry := congr_fun (congr_fun heq (.inl 0)) (.inr 1)
  simp only [doubledUp_def, fromBlocks_apply₁₂, impulseResponsePlusGen] at hentry
  have hplus01 : impulseResponsePlus P 1 0 1 = 2 * Complex.exp (-(3 / 2 : ℂ)) := by
    rw [impulseResponsePlus_eq_blockFormula, hexp]
    simp [P, Cm, Cp, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]
    ring
  have hrhs : (impulseResponsePlus P 1 * conjMat P.S) 0 1 = -impulseResponsePlus P 1 0 1 := by
    simp [P, conjMat_neg, conjMat_one]
  rw [hrhs, hplus01] at hentry
  have hzero : (4 : ℂ) * Complex.exp (-(3 / 2 : ℂ)) = 0 := by linear_combination -hentry
  exact Complex.exp_ne_zero (-(3 / 2 : ℂ)) (mul_eq_zero.mp hzero |>.resolve_left (by norm_num))

/-- Transfer function matrix $\Xi_G[s] = \mathcal{C}(s I - \mathcal{A})^{-1}\mathcal{B} +
\mathcal{D}$ (`eq:tf_G`). -/
noncomputable def transferMatrix [Fintype ι] [DecidableEq ι] (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℂ) (D : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ)
    (s : ℂ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := C * (s • 1 - A)⁻¹ * B + D

theorem transferMatrix_def [Fintype ι] [DecidableEq ι] (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ) (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℂ) (D : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ)
    (s : ℂ) : transferMatrix A B C D s = C * (s • 1 - A)⁻¹ * B + D := rfl

/-- Para-unitarity $\Xi_G[-s^\ast]^\flat \Xi_G[s] = I_{2\kappa}$ of a physically realizable
transfer matrix (`eq:G_flat`). -/
theorem flatAdjoint_transferMatrix_neg_star_mul_transferMatrix [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ)
    (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℂ) (D : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ)
    (hPR : A + flatAdjoint A + B * flatAdjoint B = 0) (hB : B = -flatAdjoint C * D)
    (hD : flatAdjoint D * D = 1) (s : ℂ)
    (hs : IsUnit (s • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - A))
    (hs' : IsUnit ((-star s) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - A)) :
    flatAdjoint (transferMatrix A B C D (-star s)) * transferMatrix A B C D s = 1 := by
  have hDR : D * flatAdjoint D = 1 := mul_eq_one_comm.mp hD
  have hBB : B * flatAdjoint B = flatAdjoint C * C := by
    rw [hB]; simp only [flatAdjoint_mul, flatAdjoint_neg, flatAdjoint_flatAdjoint, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc, Matrix.mul_assoc (flatAdjoint C), hDR,
      Matrix.mul_one]
  let M₁ := s • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - A
  let M₂ := s • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) + flatAdjoint A
  have hM₁ : M₁ * M₁⁻¹ = 1 := mul_nonsing_inv M₁ ((isUnit_iff_isUnit_det M₁).mp hs)
  have hN : ((-star s) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - A) *
      ((-star s) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - A)⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hs')
  have hM₂_left : (-flatAdjoint (((-star s) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - A)⁻¹)) * M₂ = 1 := by
    have h := congrArg flatAdjoint hN
    have hM₂_eq : flatAdjoint ((-star s) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - A) = -M₂ := by
      simp [M₂, sub_eq_add_neg, add_comm]
    rw [flatAdjoint_mul, flatAdjoint_one, hM₂_eq, Matrix.mul_neg, ← Matrix.neg_mul] at h; exact h
  have hinv₂ : flatAdjoint (((-star s) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - A)⁻¹) = -M₂⁻¹ := by
    rw [inv_eq_left_inv hM₂_left, neg_neg]
  have hM₂ : M₂⁻¹ * M₂ = 1 := by rwa [inv_eq_left_inv hM₂_left]
  have hTF : ∀ z : ℂ, transferMatrix A B C D z =
      (1 - C * (z • 1 - A)⁻¹ * flatAdjoint C) * D := fun z ↦ by
    rw [transferMatrix_def, hB]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hTF₁ : transferMatrix A B C D s = (1 - C * M₁⁻¹ * flatAdjoint C) * D := hTF s
  have hTF₂ : flatAdjoint (transferMatrix A B C D (-star s)) =
      flatAdjoint D * (1 + C * M₂⁻¹ * flatAdjoint C) := by
    rw [hTF (-star s), flatAdjoint_mul, flatAdjoint_sub, flatAdjoint_one,
      flatAdjoint_mul, flatAdjoint_mul, flatAdjoint_flatAdjoint, hinv₂]
    simp [Matrix.mul_assoc, sub_eq_add_neg]
  have hCC : flatAdjoint C * C = M₁ - M₂ := by
    have h0 : A + flatAdjoint A + flatAdjoint C * C = 0 := by rwa [← hBB]
    ext i j; have hij := congr_fun (congr_fun h0 i) j
    dsimp [M₁, M₂] at hij ⊢; linear_combination hij
  have hres : M₂⁻¹ * (flatAdjoint C * C) * M₁⁻¹ = M₂⁻¹ - M₁⁻¹ := by
    rw [hCC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hM₁, hM₂, Matrix.mul_one,
      Matrix.one_mul]
  have hmid : (1 + C * M₂⁻¹ * flatAdjoint C) * (1 - C * M₁⁻¹ * flatAdjoint C) = 1 := by
    calc (1 + C * M₂⁻¹ * flatAdjoint C) * (1 - C * M₁⁻¹ * flatAdjoint C)
      _ = 1 + C * M₂⁻¹ * flatAdjoint C - C * M₁⁻¹ * flatAdjoint C -
          C * (M₂⁻¹ * (flatAdjoint C * C) * M₁⁻¹) * flatAdjoint C := by
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
      _ = 1 := by rw [hres]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [hTF₁, hTF₂, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + _), hmid, Matrix.one_mul, hD]

/-- Imaginary-axis $\flat$-unitarity $\Xi_G[\imath\omega]^\flat \Xi_G[\imath\omega] =
\Xi_G[\imath\omega] \Xi_G[\imath\omega]^\flat = I_{2\kappa}$ (`eq:unitary`). -/
theorem transferMatrix_imagAxis_flat_unitary [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ)
    (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℂ) (D : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ)
    (hPR : A + flatAdjoint A + B * flatAdjoint B = 0) (hB : B = -flatAdjoint C * D)
    (hD : flatAdjoint D * D = 1) (ω : ℝ)
    (hω : IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - A)) :
    flatAdjoint (transferMatrix A B C D (Complex.I * (ω : ℂ))) *
      transferMatrix A B C D (Complex.I * (ω : ℂ)) = 1 ∧
    transferMatrix A B C D (Complex.I * (ω : ℂ)) *
      flatAdjoint (transferMatrix A B C D (Complex.I * (ω : ℂ))) = 1 := by
  have hstar : -star (Complex.I * (ω : ℂ)) = Complex.I * (ω : ℂ) := by simp [mul_comm]
  have hL : flatAdjoint (transferMatrix A B C D (Complex.I * (ω : ℂ))) *
      transferMatrix A B C D (Complex.I * (ω : ℂ)) = 1 := by
    have h := flatAdjoint_transferMatrix_neg_star_mul_transferMatrix A B C D hPR hB hD
      (Complex.I * (ω : ℂ)) hω (by rwa [hstar])
    rwa [hstar] at h
  exact ⟨hL, mul_eq_one_comm.mp hL⟩

/-! ### Section 2: Passive Quantum Linear Systems -/

/-- A quantum linear system is passive if $C_+ = 0$ and $\Omega_+ = 0$ (lines 957–959). -/
def BosonicSLH.IsPassive [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (P : BosonicSLH ι κ μ) : Prop :=
  P.Cplus = 0 ∧ P.Ωplus = 0

theorem BosonicSLH.isPassive_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (P : BosonicSLH ι κ μ) :
    P.IsPassive ↔ P.Cplus = 0 ∧ P.Ωplus = 0 := Iff.rfl

/-- Passive annihilation-mode drift matrix $A = -\imath \Omega_- - \frac{1}{2} C_-^\dagger C_-$. -/
noncomputable def passiveA [Fintype κ] (Ωminus : Matrix ι ι ℂ) (Cminus : Matrix κ ι ℂ) :
    Matrix ι ι ℂ := -Complex.I • Ωminus - (1 / 2 : ℂ) • (Cminusᴴ * Cminus)

/-- Annihilation-mode input matrix $B = -C_-^\dagger S$ of a passive linear quantum system. -/
def passiveB [Fintype κ] (Cminus : Matrix κ ι ℂ) (S : Matrix κ κ ℂ) : Matrix ι κ ℂ :=
  -Cminusᴴ * S

/-- Annihilation-mode output matrix $C = C_-$ of a passive linear quantum system. -/
def passiveC (Cminus : Matrix κ ι ℂ) : Matrix κ ι ℂ := Cminus

/-- Annihilation-mode feedthrough matrix $D = S$ of a passive linear quantum system. -/
def passiveD (S : Matrix κ κ ℂ) : Matrix κ κ ℂ := S

/-- Annihilation-mode classical drive matrix $E = -\imath(K_1 + K_4^\#)$ of a passive system
(`eq:passive_sys_ABCD`, line 975). -/
def passiveE (K : Matrix (ι ⊕ ι) (μ ⊕ μ) ℂ) : Matrix ι μ ℂ :=
  -Complex.I • (K.toBlocks₁₁ + conjMat K.toBlocks₂₂)

/-- When $K_2 = 0$ and $K_3 = 0$, the doubled-up classical drive matrix decomposes as
$\mathcal{E} = \Delta(E, 0)$ with $E = -\imath(K_1 + K_4^\#)$. -/
theorem sysE_eq_doubledUp_passiveE [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (P : BosonicSLH ι κ μ)
    (hK₁₂ : P.K.toBlocks₁₂ = 0) (hK₂₁ : P.K.toBlocks₂₁ = 0) :
    sysE P = doubledUp (passiveE P.K) 0 := by
  have hK : P.K = fromBlocks P.K.toBlocks₁₁ 0 0 P.K.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks P.K]
    rw [hK₁₂, hK₂₁]
  rw [sysE_def, passiveE]
  conv_lhs => rw [hK]
  simp only [jDiag_def, jSymp_def, swapDiag_def, doubledUp_def, fromBlocks_multiply, fromBlocks_add,
    fromBlocks_smul, fromBlocks_neg, conjMat_fromBlocks, conjMat_zero, conjMat_add, conjMat_neg,
    conjMat_smul, conjMat_conjMat, Complex.star_def, Complex.conj_I, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, add_zero, zero_add, smul_zero,
    neg_zero, smul_neg, neg_smul, neg_neg, smul_add]
  refine congr_arg₂ (fun X Y ↦ fromBlocks X 0 0 Y) ?_ ?_ <;> abel

/-- Passive physical realizability conditions $A + A^\dagger + B B^\dagger = 0$ and
$B = -C^\dagger D$ (`eq:passive_PR`). -/
theorem passive_physicallyRealizable [Fintype κ] [DecidableEq κ] (Ωminus : Matrix ι ι ℂ)
    (Cminus : Matrix κ ι ℂ) (S : Matrix κ κ ℂ) (hΩ : Ωminus.IsHermitian) (hS : S * Sᴴ = 1) :
    passiveA Ωminus Cminus + (passiveA Ωminus Cminus)ᴴ +
        passiveB Cminus S * (passiveB Cminus S)ᴴ = 0 ∧
      passiveB Cminus S = -(passiveC Cminus)ᴴ * passiveD S := by
  refine ⟨?_, rfl⟩
  have hBB : passiveB Cminus S * (passiveB Cminus S)ᴴ = Cminusᴴ * Cminus := by
    simp only [passiveB, conjTranspose_mul, conjTranspose_neg, conjTranspose_conjTranspose,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc, Matrix.mul_assoc Cminusᴴ, hS,
      Matrix.mul_one]
  rw [hBB, passiveA]; simp only [conjTranspose_sub, conjTranspose_smul,
    conjTranspose_mul, conjTranspose_conjTranspose, hΩ.eq]
  ext i j; simp; ring

/-- Passive annihilation-mode transfer matrix $\Xi_{G^-}[s]$ (line 984). -/
noncomputable def passiveTransferMatrix [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Ωminus : Matrix ι ι ℂ) (Cminus : Matrix κ ι ℂ) (S : Matrix κ κ ℂ) (s : ℂ) : Matrix κ κ ℂ :=
  S - Cminus * (s • 1 + Complex.I • Ωminus + (1 / 2 : ℂ) • (Cminusᴴ * Cminus))⁻¹ * Cminusᴴ * S

theorem passiveTransferMatrix_eq_transfer [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Ωminus : Matrix ι ι ℂ) (Cminus : Matrix κ ι ℂ) (S : Matrix κ κ ℂ) (s : ℂ) :
    passiveTransferMatrix Ωminus Cminus S s =
      passiveC Cminus * (s • 1 - passiveA Ωminus Cminus)⁻¹ * passiveB Cminus S + passiveD S := by
  rw [passiveTransferMatrix, passiveA, passiveB, passiveC, passiveD]
  have hsub : s • (1 : Matrix ι ι ℂ) - (-Complex.I • Ωminus - (1 / 2 : ℂ) • (Cminusᴴ * Cminus)) =
      s • 1 + Complex.I • Ωminus + (1 / 2 : ℂ) • (Cminusᴴ * Cminus) := by ext i j; simp; ring
  rw [hsub]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel

theorem sysA_eq_doubledUp_passiveA [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (P : BosonicSLH ι κ μ) (hP : P.IsPassive) :
    sysA P = doubledUp (passiveA P.Ωminus P.Cminus) 0 := by
  rcases hP with ⟨hC, hΩ⟩
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [sysA_def, omegaMat_def, sysC_def, hC, hΩ, neg_I_smul_jDiag_mul_doubledUp,
    flatAdjoint_doubledUp, transpose_zero, neg_zero, doubledUp_mul,
    conjMat_zero, Matrix.mul_zero, add_zero, hhalf, real_smul_doubledUp, doubledUp_sub, passiveA]
  simp

theorem sysB_eq_doubledUp_passiveB [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (P : BosonicSLH ι κ μ) (hP : P.IsPassive) :
    sysB P = doubledUp (passiveB P.Cminus P.S) 0 := by
  rcases hP with ⟨hC, _⟩; simp [sysB, sysC, sysD, hC, passiveB]

/-- For a passive quantum linear system, the off-diagonal impulse response block $g_{G^+}(t)$
vanishes identically. -/
theorem passive_impulseResponsePlus_eq_zero [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (P : BosonicSLH ι κ μ) (hP : P.IsPassive) (t : ℝ) :
    impulseResponsePlus P t = 0 := by
  have hC : sysC P = doubledUp P.Cminus 0 := by rw [sysC_def, hP.1]
  have hexp : NormedSpace.exp ((t : ℂ) • sysA P) =
      doubledUp (NormedSpace.exp ((t : ℂ) • passiveA P.Ωminus P.Cminus)) 0 := by
    rw [sysA_eq_doubledUp_passiveA P hP, real_smul_doubledUp, smul_zero, doubledUp_def,
      conjMat_zero, Matrix.exp_fromBlocks_diagonal, ← conjMat_exp]
    simp [doubledUp_def]
  rw [impulseResponsePlus, hC, hexp, Matrix.neg_mul, Matrix.neg_mul, flatAdjoint_doubledUp,
    transpose_zero, neg_zero, doubledUp_mul, doubledUp_mul]
  simp [doubledUp_def, fromBlocks_neg]

theorem doubledUp_zero_inv [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (doubledUp M 0)⁻¹ = doubledUp M⁻¹ 0 := by
  by_cases h : IsUnit M.det
  · have hM : M * M⁻¹ = 1 := mul_nonsing_inv M h
    exact inv_eq_right_inv (by simp [doubledUp_mul, hM])
  · have hMinv : M⁻¹ = 0 := nonsing_inv_apply_not_isUnit M h
    have hdet : ¬IsUnit (doubledUp M 0).det := by
      rw [doubledUp_def, conjMat_zero, det_fromBlocks_zero₂₁]
      exact fun hmul ↦ h (isUnit_of_mul_isUnit_left hmul)
    rw [nonsing_inv_apply_not_isUnit _ hdet, hMinv, doubledUp_zero]

theorem conjMat_nonsing_inv [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    conjMat M⁻¹ = (conjMat M)⁻¹ := by
  have hdet : (conjMat M).det = star M.det := by
    simpa [conjMat_def] using ((starRingEnd ℂ).map_det M).symm
  by_cases h : IsUnit M.det
  · refine (inv_eq_right_inv ?_).symm
    rw [← conjMat_mul, mul_nonsing_inv M h, conjMat_one]
  · have hconj : ¬IsUnit (conjMat M).det := by
      rwa [hdet, isUnit_iff_ne_zero, star_ne_zero, ← isUnit_iff_ne_zero]
    rw [nonsing_inv_apply_not_isUnit M h, conjMat_zero, nonsing_inv_apply_not_isUnit _ hconj]

/-- Block decomposition of the transfer matrix $\Xi_G[s]$ of a passive bosonic SLH system for
arbitrary $s \in \mathbb{C}$ (including $s = \imath \omega$): on the mutual resolvent locus,
$\Xi_G[s] = \mathrm{diag}(\Xi_{G^-}[s], \Xi_{G^-}[s^\ast]^\#)$ (`eq:tf_G`, line 982–985). -/
theorem transferMatrix_passive_eq_fromBlocks [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (P : BosonicSLH ι κ μ)
    (hP : P.IsPassive) (s : ℂ)
    (hs : IsUnit (s • (1 : Matrix ι ι ℂ) - passiveA P.Ωminus P.Cminus))
    (hs_conj : IsUnit (star s • (1 : Matrix ι ι ℂ) - passiveA P.Ωminus P.Cminus)) :
    transferMatrix (sysA P) (sysB P) (sysC P) (sysD P) s =
      fromBlocks (passiveTransferMatrix P.Ωminus P.Cminus P.S s) 0 0
        (conjMat (passiveTransferMatrix P.Ωminus P.Cminus P.S (star s))) := by
  let A := passiveA P.Ωminus P.Cminus
  let M : Matrix ι ι ℂ := s • 1 - A
  let N : Matrix ι ι ℂ := star s • 1 - A
  have hC : sysC P = fromBlocks P.Cminus 0 0 (conjMat P.Cminus) := by
    rw [sysC_def, hP.1, doubledUp_def, conjMat_zero]
  have hB : sysB P = fromBlocks (passiveB P.Cminus P.S) 0 0
      (conjMat (passiveB P.Cminus P.S)) := by
    rw [sysB_eq_doubledUp_passiveB P hP, doubledUp_def, conjMat_zero]
  have hD : sysD P = fromBlocks P.S 0 0 (conjMat P.S) := by
    rw [sysD_def, doubledUp_def, conjMat_zero]
  have hsA : s • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - sysA P = fromBlocks M 0 0 (conjMat N) := by
    rw [← fromBlocks_one, fromBlocks_smul, sysA_eq_doubledUp_passiveA P hP, doubledUp_def,
      conjMat_zero, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, smul_zero, neg_zero, add_zero]
    refine congr_arg₂ (fun (X Y : Matrix ι ι ℂ) ↦ fromBlocks X 0 0 Y)
      (sub_eq_add_neg _ _).symm ?_
    dsimp only [N]
    rw [sub_eq_add_neg, conjMat_add, conjMat_neg, conjMat_smul, star_star, conjMat_one]
  have hM : M * M⁻¹ = 1 := mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hs)
  have hN : N * N⁻¹ = 1 := mul_nonsing_inv N ((isUnit_iff_isUnit_det N).mp hs_conj)
  have hinv_block : (fromBlocks M 0 0 (conjMat N))⁻¹ = fromBlocks M⁻¹ 0 0 (conjMat N⁻¹) := by
    refine inv_eq_right_inv ?_
    have hconjN : conjMat N * conjMat N⁻¹ = 1 := by
      rw [← conjMat_mul, hN, conjMat_one]
    simp [fromBlocks_multiply, hM, hconjN, ← fromBlocks_one]
  rw [transferMatrix_def, hC, hsA, hinv_block, hB, hD]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    fromBlocks_add]
  refine congr_arg₂ (fun (X Y : Matrix κ κ ℂ) ↦ fromBlocks X 0 0 Y) ?_ ?_
  · rw [passiveTransferMatrix_eq_transfer]; rfl
  · rw [passiveTransferMatrix_eq_transfer, conjMat_add, conjMat_mul, conjMat_mul]
    rfl

/-- For any passive bosonic SLH system and any $s \in \mathbb{C}$ on the mutual resolvent locus,
the top-left block of $\Xi_G[s]$ equals $\Xi_{G^-}[s]$ (lines 982–985). -/
theorem transferMatrix_passive_toBlocks₁₁ [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (P : BosonicSLH ι κ μ)
    (hP : P.IsPassive) (s : ℂ)
    (hs : IsUnit (s • (1 : Matrix ι ι ℂ) - passiveA P.Ωminus P.Cminus))
    (hs_conj : IsUnit (star s • (1 : Matrix ι ι ℂ) - passiveA P.Ωminus P.Cminus)) :
    (transferMatrix (sysA P) (sysB P) (sysC P) (sysD P) s).toBlocks₁₁ =
      passiveTransferMatrix P.Ωminus P.Cminus P.S s := by
  rw [transferMatrix_passive_eq_fromBlocks P hP s hs hs_conj]; rfl

/-- For any passive bosonic SLH system and any $s \in \mathbb{C}$, the off-diagonal block
$\Xi_{G^+}[s]$ of $\Xi_G[s]$ vanishes identically (line 982). -/
theorem transferMatrix_passive_toBlocks₁₂ [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (P : BosonicSLH ι κ μ)
    (hP : P.IsPassive) (s : ℂ) :
    (transferMatrix (sysA P) (sysB P) (sysC P) (sysD P) s).toBlocks₁₂ = 0 := by
  let A := passiveA P.Ωminus P.Cminus
  let M : Matrix ι ι ℂ := s • 1 - A
  let N : Matrix ι ι ℂ := star s • 1 - A
  have hC : sysC P = fromBlocks P.Cminus 0 0 (conjMat P.Cminus) := by
    rw [sysC_def, hP.1, doubledUp_def, conjMat_zero]
  have hB : sysB P = fromBlocks (passiveB P.Cminus P.S) 0 0
      (conjMat (passiveB P.Cminus P.S)) := by
    rw [sysB_eq_doubledUp_passiveB P hP, doubledUp_def, conjMat_zero]
  have hD : sysD P = fromBlocks P.S 0 0 (conjMat P.S) := by
    rw [sysD_def, doubledUp_def, conjMat_zero]
  have hsA : s • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - sysA P = fromBlocks M 0 0 (conjMat N) := by
    rw [← fromBlocks_one, fromBlocks_smul, sysA_eq_doubledUp_passiveA P hP, doubledUp_def,
      conjMat_zero, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, smul_zero, neg_zero, add_zero]
    refine congr_arg₂ (fun (X Y : Matrix ι ι ℂ) ↦ fromBlocks X 0 0 Y)
      (sub_eq_add_neg _ _).symm ?_
    dsimp only [N]
    rw [sub_eq_add_neg, conjMat_add, conjMat_neg, conjMat_smul, star_star, conjMat_one]
  have hinv_diag : ∃ U V : Matrix ι ι ℂ,
      (fromBlocks M 0 0 (conjMat N))⁻¹ = fromBlocks U 0 0 V := by
    by_cases h : IsUnit M.det ∧ IsUnit (conjMat N).det
    · refine ⟨M⁻¹, (conjMat N)⁻¹, inv_eq_right_inv ?_⟩
      simp [fromBlocks_multiply, mul_nonsing_inv M h.1, mul_nonsing_inv (conjMat N) h.2,
        ← fromBlocks_one]
    · have hdet : ¬IsUnit (fromBlocks M 0 0 (conjMat N)).det := by
        rw [det_fromBlocks_zero₂₁]
        exact fun hmul ↦ h ⟨isUnit_of_mul_isUnit_left hmul, isUnit_of_mul_isUnit_right hmul⟩
      refine ⟨0, 0, ?_⟩
      rw [nonsing_inv_apply_not_isUnit _ hdet, fromBlocks_zero]
  rcases hinv_diag with ⟨U, V, hinv⟩
  rw [transferMatrix_def, hC, hsA, hinv, hB, hD]
  simp [fromBlocks_multiply, fromBlocks_add]

/-- Passive transfer matrix block decomposition for arbitrary $s \in \mathbb{C}$ (including
$s = \imath \omega$) on the mutual resolvent locus: using the frequency-conjugation convention
$F^\#[s] \equiv F[s^\ast]^\#$ (`eq:notation_s`, line 915),
$\Xi_G[s] = \mathrm{diag}(\Xi_{G^-}[s], \Xi_{G^-}^\#[s])$ (`eq:tf_G`, lines 982–985). -/
theorem transferMatrix_eq_doubledUp_passiveTransferMatrix [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (P : BosonicSLH ι κ μ)
    (hP : P.IsPassive) (s : ℂ)
    (hs : IsUnit (s • (1 : Matrix ι ι ℂ) - passiveA P.Ωminus P.Cminus))
    (hs_conj : IsUnit (star s • (1 : Matrix ι ι ℂ) - passiveA P.Ωminus P.Cminus)) :
    transferMatrix (sysA P) (sysB P) (sysC P) (sysD P) s =
      fromBlocks (passiveTransferMatrix P.Ωminus P.Cminus P.S s) 0 0
        (conjMat (passiveTransferMatrix P.Ωminus P.Cminus P.S (star s))) :=
  transferMatrix_passive_eq_fromBlocks P hP s hs hs_conj

/-- Specialization of the passive transfer matrix decomposition along the real axis $s = s^\ast$,
where $\Xi_G[s] = \Delta(\Xi_{G^-}[s], 0)$ unconditionally. -/
theorem transferMatrix_eq_doubledUp_passiveTransferMatrix_of_selfAdj [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (P : BosonicSLH ι κ μ)
    (hP : P.IsPassive) (s : ℂ) (hs : star s = s) :
    transferMatrix (sysA P) (sysB P) (sysC P) (sysD P) s =
      doubledUp (passiveTransferMatrix P.Ωminus P.Cminus P.S s) 0 := by
  have hC : sysC P = doubledUp P.Cminus 0 := by rw [sysC_def, hP.1]
  have hs1 : s • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) = doubledUp (s • 1) 0 := by
    rw [← fromBlocks_one, fromBlocks_smul, doubledUp_def,
      conjMat_smul, hs, conjMat_one, conjMat_zero, smul_zero]
  have hsA : s • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - sysA P =
      doubledUp (s • 1 - passiveA P.Ωminus P.Cminus) 0 := by
    rw [hs1, sysA_eq_doubledUp_passiveA P hP, doubledUp_sub, sub_zero]
  rw [transferMatrix_def, hC, hsA, doubledUp_zero_inv,
    sysB_eq_doubledUp_passiveB P hP, sysD_def, doubledUp_mul, doubledUp_mul, doubledUp_add,
    passiveTransferMatrix_eq_transfer]
  simp [passiveC, passiveD]

/-- Imaginary-axis unitarity $\Xi_{G^-}[\imath\omega]^\dagger \Xi_{G^-}[\imath\omega] = I_\kappa$
for passive systems (line 988). -/
theorem passiveTransferMatrix_imagAxis_unitary [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Ωminus : Matrix ι ι ℂ) (Cminus : Matrix κ ι ℂ)
    (S : Matrix κ κ ℂ) (hΩ : Ωminus.IsHermitian) (hS : S * Sᴴ = 1) (ω : ℝ)
    (hω : IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - passiveA Ωminus Cminus)) :
    (passiveTransferMatrix Ωminus Cminus S (Complex.I * (ω : ℂ)))ᴴ *
      passiveTransferMatrix Ωminus Cminus S (Complex.I * (ω : ℂ)) = 1 := by
  let A := passiveA Ωminus Cminus
  let M := (Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A
  have hM : M * M⁻¹ = 1 := mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hω)
  have hMh : (M⁻¹)ᴴ * Mᴴ = 1 := by simpa [conjTranspose_mul] using congrArg conjTranspose hM
  have hA : A + Aᴴ + Cminusᴴ * Cminus = 0 := by
    have hPR := (passive_physicallyRealizable Ωminus Cminus S hΩ hS).1
    have hBB : passiveB Cminus S * (passiveB Cminus S)ᴴ = Cminusᴴ * Cminus := by
      simp only [passiveB, conjTranspose_mul, conjTranspose_neg, conjTranspose_conjTranspose,
        Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc, Matrix.mul_assoc Cminusᴴ, hS,
        Matrix.mul_one]
    rwa [hBB] at hPR
  have hCC : Cminusᴴ * Cminus = M + Mᴴ := by
    have hM_conj : Mᴴ = -((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ)) - Aᴴ := by
      simp [M, conjTranspose_sub, conjTranspose_smul, mul_comm, neg_smul]
    have hMM : M + Mᴴ = -(A + Aᴴ) := by rw [hM_conj]; dsimp [M]; abel
    rw [hMM, eq_neg_of_add_eq_zero_right hA]
  have hres : (M⁻¹)ᴴ * (Cminusᴴ * Cminus) * M⁻¹ = (M⁻¹)ᴴ + M⁻¹ := by
    rw [hCC, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hM, hMh, Matrix.mul_one,
      Matrix.one_mul]
  have hTF : passiveTransferMatrix Ωminus Cminus S (Complex.I * (ω : ℂ)) =
      (1 - Cminus * M⁻¹ * Cminusᴴ) * S := by
    rw [passiveTransferMatrix_eq_transfer]
    simp only [M, A, passiveC, passiveB, passiveD, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel
  have hmid : (1 - Cminus * (M⁻¹)ᴴ * Cminusᴴ) * (1 - Cminus * M⁻¹ * Cminusᴴ) = 1 := by
    calc (1 - Cminus * (M⁻¹)ᴴ * Cminusᴴ) * (1 - Cminus * M⁻¹ * Cminusᴴ)
      _ = 1 - Cminus * (M⁻¹)ᴴ * Cminusᴴ - Cminus * M⁻¹ * Cminusᴴ +
          Cminus * ((M⁻¹)ᴴ * (Cminusᴴ * Cminus) * M⁻¹) * Cminusᴴ := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
      _ = 1 := by rw [hres]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
  calc (passiveTransferMatrix Ωminus Cminus S (Complex.I * (ω : ℂ)))ᴴ *
        passiveTransferMatrix Ωminus Cminus S (Complex.I * (ω : ℂ))
    _ = Sᴴ * ((1 - Cminus * (M⁻¹)ᴴ * Cminusᴴ) * (1 - Cminus * M⁻¹ * Cminusᴴ)) * S := by
      rw [hTF]; simp [conjTranspose_mul, conjTranspose_sub, Matrix.mul_assoc]
    _ = 1 := by rw [hmid, Matrix.mul_one, mul_eq_one_comm.mp hS]

/-! ### Section 2: Real Quadrature Operator Representation -/

section QuadratureRepresentation
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- Quadrature coupling matrix $\Lambda = [C_-, C_+] V_\iota^\dagger \in \mathbb{C}^{\kappa \times
2\iota}$ (`dec19-2`). -/
noncomputable def quadLambda (P : BosonicSLH ι κ μ) : Matrix κ (ι ⊕ ι) ℂ :=
  fromCols P.Cminus P.Cplus * (quadratureUnitary ι)ᴴ

theorem quadLambda_def (P : BosonicSLH ι κ μ) :
    quadLambda P = fromCols P.Cminus P.Cplus * (quadratureUnitary ι)ᴴ := rfl

/-- Coupling intertwining $\Lambda V_\iota = [C_-, C_+]$ (`apr31`). -/
@[simp, grind =] theorem quadLambda_mul_quadratureUnitary (P : BosonicSLH ι κ μ) :
    quadLambda P * quadratureUnitary ι = fromCols P.Cminus P.Cplus := by
  simp [quadLambda, Matrix.mul_assoc]

/-- Quadrature Hamiltonian matrix $\mathbb{H} = V_\iota \Omega V_\iota^\dagger$ (`dec19-2`). -/
noncomputable def quadH (P : BosonicSLH ι κ μ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  quadratureUnitary ι * omegaMat P * (quadratureUnitary ι)ᴴ

/-- Quadrature control modulation matrix $\mathbb{K} = V_\iota K V_\mu^\dagger$ (`dec19-2`). -/
noncomputable def quadK (P : BosonicSLH ι κ μ) : Matrix (ι ⊕ ι) (μ ⊕ μ) ℂ :=
  quadratureUnitary ι * P.K * (quadratureUnitary μ)ᴴ

/-- Quadrature feedthrough matrix $\mathbb{D} = V_\kappa \mathcal{D} V_\kappa^\dagger$. -/
noncomputable def quadD (P : BosonicSLH ι κ μ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
  quadratureUnitary κ * sysD P * (quadratureUnitary κ)ᴴ

/-- Quadrature output coupling matrix $\mathbb{C} = V_\kappa \mathcal{C} V_\iota^\dagger$. -/
noncomputable def quadC (P : BosonicSLH ι κ μ) : Matrix (κ ⊕ κ) (ι ⊕ ι) ℂ :=
  quadratureUnitary κ * sysC P * (quadratureUnitary ι)ᴴ

/-- Quadrature input coupling matrix $\mathbb{B} = V_\iota \mathcal{B} V_\kappa^\dagger$. -/
noncomputable def quadB (P : BosonicSLH ι κ μ) : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ :=
  quadratureUnitary ι * sysB P * (quadratureUnitary κ)ᴴ

/-- Quadrature drift matrix $\mathbb{A} = V_\iota \mathcal{A} V_\iota^\dagger$. -/
noncomputable def quadA (P : BosonicSLH ι κ μ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  quadratureUnitary ι * sysA P * (quadratureUnitary ι)ᴴ

/-- Quadrature classical drive matrix $\mathbb{E} = V_\iota \mathcal{E} V_\mu^\dagger$. -/
noncomputable def quadE (P : BosonicSLH ι κ μ) : Matrix (ι ⊕ ι) (μ ⊕ μ) ℂ :=
  quadratureUnitary ι * sysE P * (quadratureUnitary μ)ᴴ

/-- Relation $\mathbb{C} = V_\kappa \begin{bmatrix} \Lambda \\ \Lambda^\# \end{bmatrix}$ between
`quadC` and `quadLambda`. -/
theorem quadC_eq_quadratureUnitary_mul_fromRows_quadLambda (P : BosonicSLH ι κ μ) :
    quadC P = quadratureUnitary κ * fromRows (quadLambda P) (conjMat (quadLambda P)) := by
  have hrows : fromRows (quadLambda P) (conjMat (quadLambda P)) =
      sysC P * (quadratureUnitary ι)ᴴ := by
    rw [quadLambda, conjMat_mul, ← swapDiag_mul_conjTranspose_quadratureUnitary, ← Matrix.mul_assoc]
    have hmul : fromRows (fromCols P.Cminus P.Cplus * (quadratureUnitary ι)ᴴ)
        ((conjMat (fromCols P.Cminus P.Cplus) * swapDiag ι) * (quadratureUnitary ι)ᴴ) =
        fromRows (fromCols P.Cminus P.Cplus)
          (conjMat (fromCols P.Cminus P.Cplus) * swapDiag ι) * (quadratureUnitary ι)ᴴ := by
      ext (i | i) j <;> rfl
    have hsc : fromRows (fromCols P.Cminus P.Cplus)
        (conjMat (fromCols P.Cminus P.Cplus) * swapDiag ι) = sysC P := by
      ext (i | i) (j | j) <;>
        simp [sysC, doubledUp_def, swapDiag_def, Matrix.mul_apply, Matrix.one_apply]
    rw [hmul, hsc]
  rw [quadC, Matrix.mul_assoc, hrows]

/-- Explicit $2 \times 2$ block formula for the quadrature feedthrough matrix $\mathbb{D}$
(`eq:real_sys_ABCD`). -/
theorem quadD_eq_fromBlocks (P : BosonicSLH ι κ μ) :
    quadD P = fromBlocks (P.S.map fun z ↦ (z.re : ℂ)) (-(P.S.map fun z ↦ (z.im : ℂ)))
      (P.S.map fun z ↦ (z.im : ℂ)) (P.S.map fun z ↦ (z.re : ℂ)) := by
  rw [quadD, sysD_def, quadratureUnitary_doubledUp_conjTranspose]
  congr 1 <;> · ext i j; simp

/-- Explicit $2 \times 2$ block formula for the quadrature output matrix $\mathbb{C}$
(`eq:real_sys_ABCD`). -/
theorem quadC_eq_fromBlocks (P : BosonicSLH ι κ μ) :
    quadC P = fromBlocks ((P.Cminus + P.Cplus).map fun z ↦ (z.re : ℂ))
      ((-P.Cminus + P.Cplus).map fun z ↦ (z.im : ℂ))
      ((P.Cminus + P.Cplus).map fun z ↦ (z.im : ℂ))
      ((P.Cminus - P.Cplus).map fun z ↦ (z.re : ℂ)) := by
  rw [quadC, sysC_def, quadratureUnitary_doubledUp_conjTranspose]

/-- Quadrature input matrix identity $\mathbb{B} = -\mathbb{C}^\sharp \mathbb{D}$
(`eq:real_sys_ABCD`). -/
theorem quadB_eq (P : BosonicSLH ι κ μ) : quadB P = -sharpAdjoint (quadC P) * quadD P := by
  rw [quadC, ← quadratureUnitary_flatAdjoint_conjTranspose, quadB, sysB, quadD]
  simp [Matrix.mul_assoc]

/-- Quadrature drift matrix identity $\mathbb{A} = \mathbb{J}_\iota \mathbb{H} -
\frac{1}{2}\mathbb{C}^\sharp \mathbb{C}$ (`eq:real_sys_ABCD`). -/
theorem quadA_eq (P : BosonicSLH ι κ μ) :
    quadA P = jSymp ι * quadH P - (1 / 2 : ℂ) • (sharpAdjoint (quadC P) * quadC P) := by
  have h1 : quadratureUnitary ι * (jDiag ι * omegaMat P) * (quadratureUnitary ι)ᴴ =
      (Complex.I • jSymp ι) * quadH P := by
    rw [← quadratureUnitary_jDiag_conjTranspose]; simp [quadH, Matrix.mul_assoc]
  have h2 : quadratureUnitary ι * (flatAdjoint (sysC P) * sysC P) * (quadratureUnitary ι)ᴴ =
      sharpAdjoint (quadC P) * quadC P := by
    rw [quadC, ← quadratureUnitary_flatAdjoint_conjTranspose]; simp [Matrix.mul_assoc]
  simp [quadA, sysA, Matrix.mul_sub, Matrix.sub_mul, h1, h2, smul_smul]

/-- Quadrature drive matrix identity $\mathbb{E} = \mathbb{J}_\iota (\mathbb{K} + \mathbb{K}^\#)$
(`eq:real_sys_ABCD`). -/
theorem quadE_eq (P : BosonicSLH ι κ μ) : quadE P = jSymp ι * (quadK P + conjMat (quadK P)) := by
  have h1 : quadratureUnitary ι * (jDiag ι * P.K) * (quadratureUnitary μ)ᴴ =
      (Complex.I • jSymp ι) * quadK P := by
    rw [← quadratureUnitary_jDiag_conjTranspose]; simp [quadK, Matrix.mul_assoc]
  have h2 : quadratureUnitary ι * (jSymp ι * conjMat P.K * swapDiag μ) * (quadratureUnitary μ)ᴴ =
      (Complex.I • jSymp ι) * conjMat (quadK P) := by
    rw [← quadratureUnitary_jDiag_conjTranspose, ← jDiag_mul_swapDiag, quadK, conjMat_mul,
      conjMat_mul, ← quadratureUnitary_mul_swapDiag, ← swapDiag_mul_conjTranspose_quadratureUnitary]
    simp [Matrix.mul_assoc]
  calc quadE P
    _ = -Complex.I • (quadratureUnitary ι * (jDiag ι * P.K) * (quadratureUnitary μ)ᴴ +
        quadratureUnitary ι * (jSymp ι * conjMat P.K * swapDiag μ) * (quadratureUnitary μ)ᴴ) := by
      simp [quadE, sysE, Matrix.mul_add, Matrix.add_mul]
    _ = jSymp ι * (quadK P + conjMat (quadK P)) := by
      rw [h1, h2]; simp [Matrix.smul_mul, ← Matrix.mul_add, smul_smul]

/-- Symplectic unitarity $\mathbb{D} \mathbb{D}^\sharp = I_{2\kappa}$ of the quadrature feedthrough
matrix (line 1096). -/
@[simp, grind =] theorem quadD_mul_sharpAdjoint (P : BosonicSLH ι κ μ) :
    quadD P * sharpAdjoint (quadD P) = 1 :=
  (((isBogoliubov_iff_isSymplecticMat_and_real (sysD P)).mp (isBogoliubov_sysD P)).2).1

/-- Symplectic physical realizability $\mathbb{A} + \mathbb{A}^\sharp + \mathbb{B}\mathbb{B}^\sharp
= 0$. -/
theorem quadA_add_sharpAdjoint_add_quadB_mul_sharpAdjoint (P : BosonicSLH ι κ μ) :
    quadA P + sharpAdjoint (quadA P) + quadB P * sharpAdjoint (quadB P) = 0 := by
  have hA := (quadratureUnitary_flatAdjoint_conjTranspose (sysA P)).symm
  have hB : quadB P * sharpAdjoint (quadB P) =
      quadratureUnitary ι * (sysB P * flatAdjoint (sysB P)) * (quadratureUnitary ι)ᴴ := by
    rw [quadB, ← quadratureUnitary_flatAdjoint_conjTranspose]; simp [Matrix.mul_assoc]
  have h0 := congrArg (quadratureUnitary ι * · * (quadratureUnitary ι)ᴴ) P.isPhysicallyRealizable.1
  rw [quadA, hA, hB]; simpa [Matrix.mul_add, Matrix.add_mul] using h0

end QuadratureRepresentation

/-- Real quadrature SLH system $(\mathbb{H}, \mathbb{C}, \mathbb{D})$ over $\mathbb{R}$. -/
structure QuadratureSLH (ι κ : Type*)
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] where
  /-- Real symmetric quadrature Hamiltonian matrix $\mathbb{H}$. -/
  H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
  /-- Real quadrature output coupling matrix $\mathbb{C}$. -/
  C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℝ
  /-- Real symplectic feedthrough matrix $\mathbb{D}$. -/
  D : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ
  /-- Symmetry $\mathbb{H}^\top = \mathbb{H}$. -/
  hH : Hᵀ = H
  /-- Real symplecticity $\mathbb{D}\mathbb{D}^\sharp = \mathbb{D}^\sharp\mathbb{D} = I$. -/
  hD : IsRealSymplecticMat D

/-- Real quadrature input matrix $\mathbb{B} = -\mathbb{C}^\sharp \mathbb{D}$. -/
def realSysB [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (P : QuadratureSLH ι κ) :
    Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ := -realSharpAdjoint P.C * P.D

theorem realSysB_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : QuadratureSLH ι κ) : realSysB P = -realSharpAdjoint P.C * P.D := rfl

/-- Real quadrature drift matrix $\mathbb{A} = \mathbb{J}_\iota \mathbb{H} -
\frac{1}{2}\mathbb{C}^\sharp \mathbb{C}$. -/
noncomputable def realSysA [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : QuadratureSLH ι κ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  realJSymp ι * P.H - (1 / 2 : ℝ) • (realSharpAdjoint P.C * P.C)

theorem realSysA_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : QuadratureSLH ι κ) :
    realSysA P = realJSymp ι * P.H - (1 / 2 : ℝ) • (realSharpAdjoint P.C * P.C) := rfl

/-- Real symplectic physical realizability $\mathbb{A} + \mathbb{A}^\sharp +
\mathbb{B}\mathbb{B}^\sharp = 0$. -/
theorem realSysA_add_realSharpAdjoint_add_realSysB_mul_realSharpAdjoint
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (P : QuadratureSLH ι κ) :
    realSysA P + realSharpAdjoint (realSysA P) +
      realSysB P * realSharpAdjoint (realSysB P) = 0 := by
  have hJH : realSharpAdjoint (realJSymp ι * P.H) = -(realJSymp ι * P.H) := by
    simp [realSharpAdjoint, transpose_mul, P.hH, Matrix.mul_assoc]
  have hB : realSysB P * realSharpAdjoint (realSysB P) = realSharpAdjoint P.C * P.C := by
    simp only [realSysB, realSharpAdjoint_mul, realSharpAdjoint_neg,
      realSharpAdjoint_realSharpAdjoint, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      ← Matrix.mul_assoc, Matrix.mul_assoc (realSharpAdjoint P.C), P.hD.1, Matrix.mul_one]
  rw [hB, realSysA, realSharpAdjoint_sub, realSharpAdjoint_smul,
    hJH, realSharpAdjoint_mul, realSharpAdjoint_realSharpAdjoint]
  ext i j; simp; ring

/-- Equivalent Lyapunov-form symplectic drift identity
$\mathbb{A} \mathbb{J}_\iota + \mathbb{J}_\iota \mathbb{A}^\top + \mathbb{B} \mathbb{J}_\kappa
\mathbb{B}^\top = 0$ for any `QuadratureSLH` system. -/
theorem realSysA_mul_realJSymp_add_mul_transpose [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : QuadratureSLH ι κ) :
    realSysA P * realJSymp ι + realJSymp ι * (realSysA P)ᵀ +
      realSysB P * realJSymp κ * (realSysB P)ᵀ = 0 := by
  have h := congrArg (· * realJSymp ι)
    (realSysA_add_realSharpAdjoint_add_realSysB_mul_realSharpAdjoint P)
  simpa [realSharpAdjoint, Matrix.add_mul, Matrix.mul_assoc] using h

end Papers.arxiv_2205_04080
