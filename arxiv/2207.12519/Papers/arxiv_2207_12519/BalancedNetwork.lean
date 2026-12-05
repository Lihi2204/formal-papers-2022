module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven H. Low,
   "A Three-phase Power Flow Model and Balanced Network Analysis",
   arXiv:2207.12519 (v1), https://arxiv.org/abs/2207.12519.
   Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2207_12519.ThreePhaseAnalysis

/-!
# Balanced Three-Phase Networks and Devices (`arXiv:2207.12519v1`, Section 4.1)

This module formalizes the balanced three-phase device, line, and network models of Steven H.
Low's *A Three-phase Power Flow Model and Balanced Network Analysis* (`arXiv:2207.12519v1`,
Section 4.1):

- **Kronecker vector lifting and balanced $\Delta$-impedance**: `kronVec x u (j, p) := x j * u p`,
  action `(A ⊗ₖ 1) *ᵥ (x ⊗ u) = (A *ᵥ x) ⊗ u`, zero-sequence extraction, Kronecker invertibility,
  `deltaAdmittance_scalar` ($Y_j^\Delta = \epsilon_j(3\mathbb{I} - \mathbf{1}\mathbf{1}^{\sf T})$),
  and `deltaAdmittance_scalar_mulVec` ($-Y_j^\Delta V_j = -3\epsilon_j(V_j - \gamma_j \mathbf{1})$).
- **Balanced devices (Table V)**: `BalancedDeviceSpec` (six device kinds parameterized by
  $\lambda_j, \mu_j, \epsilon_j, \gamma_j, \beta_j \in \mathbb{C}$), scaling factor
  `BusKind.alphaHat` ($\hat\alpha_j$), conversion to `ThreePhaseDeviceSpec`, equivalence
  `BalancedDeviceSpec.externalVI_iff_balanced`, and scalar per-phase parameters.
- **Balanced lines and Kronecker factorization (`eq:defYjk1phi`, `eq:defY1phi`, `eq:I=Y1phiV.1`)**:
  `BalancedNetwork N`, scalar `perPhaseAdmittanceMatrix` $Y^{1\phi}$, symmetry of $Y^{1\phi}$,
  and exact Kronecker identity `admittanceMatrix = perPhaseAdmittanceMatrix ⊗ₖ 1`.
- **Balanced analysis problem (`eq:3pspec.1`, `cond:0gammaY`, `cond:0gammaD`)**:
  `BalancedAnalysisProblem N`, bus-partition predicates, assumptions C1 (`AssumesC1`) and
  C2 (`AssumesC2`), `IsBalancedThreePhaseSolution`, and equivalence with `IsThreePhaseSolution`.

## Main declarations

- `kronVec`, `kronecker_one_mulVec_kronVec`, `zeroSeq_kronecker_one_mulVec`,
  `kronecker_one_isUnit`, `kronecker_one_solve_kronVec`: Kronecker vector algebra.
- `deltaAdmittance_scalar`, `deltaAdmittance_scalar_mulVec`,
  `balancedImpedanceY_external_of_internal`, `balancedImpedanceDelta_external_of_internal`:
  balanced impedance reductions.
- `BalancedDeviceSpec`, `BusKind.alphaHat`, `BalancedDeviceSpec.alphaHat`,
  `BalancedDeviceSpec.toThreePhaseSpec`, `BalancedDeviceSpec.BalancedExternalVI`,
  `BalancedDeviceSpec.externalVI_iff_balanced`: Table V balanced devices.
- `BalancedNetwork`, `BalancedNetwork.toThreePhaseNetwork`, `perPhaseAdmittanceMatrix`,
  `perPhaseAdmittanceMatrix_isSymm`, `admittanceMatrix_balanced_eq_kronecker`,
  `balancedNodalCurrent_eq`: Kronecker factorization $Y = Y^{1\phi} \otimes \mathbb{I}$.
- `BalancedAnalysisProblem`, `BalancedAnalysisProblem.AssumesC1`,
  `BalancedAnalysisProblem.AssumesC2`, `IsBalancedThreePhaseSolution`,
  `isBalancedThreePhaseSolution_iff_general`: balanced three-phase problem and C1–C2.

## Source correspondence

- `BalancedNk.tex`:
  - Section 4.1 (`\label{...subsec:3pAnalysis}`, lines 45–240, Table V `table:buses`,
    `eq:1`, `eq:defYjk1phi`, `eq:defY1phi`, `eq:I=Y1phiV.1`, `eq:3pspec.1`):
    `BalancedDeviceSpec`, `deltaAdmittance_scalar`, `BalancedNetwork`,
    `perPhaseAdmittanceMatrix`, `admittanceMatrix_balanced_eq_kronecker`,
    `BalancedAnalysisProblem`, `isBalancedThreePhaseSolution_iff_general`.
  - Section 4.2 (`cond:0gammaY`, `cond:0gammaD`, lines 251–260): `AssumesC1`, `AssumesC2`.

## Formalization Notes

None for Section 4.1.
-/

@[expose] public section

namespace Papers.arxiv_2207_12519

open Complex Matrix
open scoped BigOperators Kronecker

/-! ### 1. Kronecker vector lifting and balanced $\Delta$-impedance identity -/

/-- Kronecker product `x ⊗ u` of a bus vector `x : N → ℂ` and a three-phase vector
`u : Fin 3 → ℂ`, represented as `(j, p) ↦ x j * u p`. -/
def kronVec {N : Type*} (x : N → ℂ) (u : Fin 3 → ℂ) : N × Fin 3 → ℂ :=
  fun jp ↦ x jp.1 * u jp.2

@[simp, grind =]
theorem kronVec_apply {N : Type*} (x : N → ℂ) (u : Fin 3 → ℂ) (j : N) (p : Fin 3) :
    kronVec x u (j, p) = x j * u p := rfl

/-- The `j`-th three-phase slice of `kronVec x u` is `x j • u`. -/
@[simp, grind =]
theorem busSlice_kronVec {N : Type*} (x : N → ℂ) (u : Fin 3 → ℂ) (j : N) :
    busSlice (kronVec x u) j = x j • u := by
  ext p
  simp [busSlice_apply, kronVec]

/-- Kronecker action of `M ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)` on an arbitrary three-phase vector:
at each bus `j` and phase `p`, `((M ⊗ₖ 1) *ᵥ V) (j, p) = ∑ k, M j k * V (k, p)`. -/
theorem kronecker_one_mulVec_apply {M N : Type*} [Fintype N] (A : Matrix M N ℂ)
    (V : N × Fin 3 → ℂ) (j : M) (p : Fin 3) :
    ((A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ V) (j, p) = ∑ k : N, A j k * V (k, p) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    simp [hqp.symm]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-- Action of `A ⊗ₖ 1` on a rank-one Kronecker vector `kronVec x u`:
`(A ⊗ₖ 1) *ᵥ (x ⊗ u) = (A *ᵥ x) ⊗ u`. -/
theorem kronecker_one_mulVec_kronVec {M N : Type*} [Fintype N] (A : Matrix M N ℂ)
    (x : N → ℂ) (u : Fin 3 → ℂ) :
    (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ kronVec x u = kronVec (A *ᵥ x) u := by
  ext ⟨j, p⟩
  rw [kronecker_one_mulVec_apply]
  simp only [kronVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- Bilinearity of `kronVec` in the first argument:
`kronVec (x + y) u = kronVec x u + kronVec y u`. -/
theorem kronVec_add_left {N : Type*} (x y : N → ℂ) (u : Fin 3 → ℂ) :
    kronVec (x + y) u = kronVec x u + kronVec y u := by
  ext ⟨j, p⟩
  simp [kronVec, add_mul]

/-- Zero-sequence average of `((A ⊗ₖ 1) *ᵥ V)` at bus `j` equals `(A *ᵥ γ̂) j`, where
`γ̂ k := (1 / 3) * (1 ⬝ᵥ V_k)`. -/
theorem zeroSeq_kronecker_one_mulVec {M N : Type*} [Fintype N] (A : Matrix M N ℂ)
    (V : N × Fin 3 → ℂ) (j : M) :
    (1 / 3 : ℂ) * (onesThree ⬝ᵥ busSlice ((A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ V) j) =
      (A *ᵥ fun k ↦ (1 / 3 : ℂ) * (onesThree ⬝ᵥ busSlice V k)) j := by
  have h1 : onesThree ⬝ᵥ busSlice ((A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ V) j =
      ∑ p : Fin 3, ∑ k : N, A j k * V (k, p) := by
    simp only [dotProduct, busSlice_apply, onesThree_apply, one_mul]
    refine Finset.sum_congr rfl fun p _ ↦ kronecker_one_mulVec_apply A V j p
  rw [h1, Finset.sum_comm, Finset.mul_sum]
  simp only [mulVec, dotProduct, busSlice_apply, onesThree_apply, one_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  ring

/-- Linear independence of `α₊` and `1`: `(v • α₊ + γ • 1) = 0` only when `v = 0` and `γ = 0`. -/
theorem smul_alphaPos_add_smul_onesThree_eq_zero_iff (v γ : ℂ) :
    v • alphaPos + γ • onesThree = 0 ↔ v = 0 ∧ γ = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hdot : onesThree ⬝ᵥ (v • alphaPos + γ • onesThree) = 0 := by rw [h, dotProduct_zero]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, onesThree_dotProduct_alphaPos,
      onesThree_dotProduct_onesThree, smul_zero, zero_add, smul_eq_mul] at hdot
    have hγ : γ = 0 := by linear_combination (1 / 3 : ℂ) * hdot
    have h0 := congr_fun h 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, alphaPos_zero, onesThree_apply, mul_one,
      Pi.zero_apply, hγ, add_zero] at h0
    exact ⟨h0, hγ⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- If `A` is invertible, then `A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)` is invertible with inverse
`A⁻¹ ⊗ₖ 1`. -/
theorem kronecker_one_isUnit {M : Type*} [Fintype M] [DecidableEq M] {A : Matrix M M ℂ}
    (hA : IsUnit A) : IsUnit (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine Matrix.isUnit_iff_isUnit_det _ |>.mpr ?_
  rw [Matrix.isUnit_iff_isUnit_det] at hA
  rw [← Matrix.isUnit_iff_isUnit_det]
  refine ⟨⟨A ⊗ₖ 1, A⁻¹ ⊗ₖ 1, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one,
      Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one,
      Matrix.one_kronecker_one]

/-- Unique solution of `(A ⊗ₖ 1) *ᵥ V = b ⊗ u` when `IsUnit A`: `V = (A⁻¹ *ᵥ b) ⊗ u`. -/
theorem kronecker_one_solve_kronVec {M : Type*} [Fintype M] [DecidableEq M] {A : Matrix M M ℂ}
    (hA : IsUnit A) (V : M × Fin 3 → ℂ) (b : M → ℂ) (u : Fin 3 → ℂ)
    (hV : (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ V = kronVec b u) :
    V = kronVec (A⁻¹ *ᵥ b) u := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  calc
    V = (((A⁻¹ * A) ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) * 1))) *ᵥ V := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.one_kronecker_one,
            Matrix.one_mulVec]
    _ = ((A⁻¹ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
          (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))) *ᵥ V := by rw [Matrix.mul_kronecker_mul]
    _ = (A⁻¹ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ
          ((A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ V) := by rw [← mulVec_mulVec]
    _ = (A⁻¹ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ kronVec b u := by rw [hV]
    _ = kronVec (A⁻¹ *ᵥ b) u := kronecker_one_mulVec_kronVec A⁻¹ b u

/-- For a balanced $\Delta$-configured admittance `y^Δ = ε • 1`, the effective admittance matrix is
`Y^Δ = ε • (3 • 1 - 1 1ᵀ)`. -/
theorem deltaAdmittance_scalar (eps : ℂ) :
    deltaAdmittance (eps • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
      eps • ((3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Matrix.vecMulVec onesThree onesThree) := by
  have hGT : gammaMatT * gammaMat =
      (3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Matrix.vecMulVec onesThree onesThree := by
    have h := congrArg ((3 : ℂ) • ·) third_mul_gammaMatT_mul_gammaMat
    rw [smul_smul, show (3 : ℂ) * (1 / 3 : ℂ) = 1 by norm_num, one_smul, smul_sub, smul_smul,
      show (3 : ℂ) * (1 / 3 : ℂ) = 1 by norm_num, one_smul] at h
    exact h
  rw [deltaAdmittance_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hGT]

/-- Balanced $\Delta$-impedance external model:
`-(Y^Δ *ᵥ V) = -(3 * ε) • (V - ((1 / 3) * (1 ⬝ᵥ V)) • 1)`. -/
theorem deltaAdmittance_scalar_mulVec (eps : ℂ) (V : Fin 3 → ℂ) :
    -(deltaAdmittance (eps • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ V) =
      -((3 * eps) • (V - ((1 / 3 : ℂ) * (onesThree ⬝ᵥ V)) • onesThree)) := by
  rw [deltaAdmittance_scalar, smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul]
  ext p
  simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, onesThree_apply, mul_one]
  ring

/-! ### 2. Balanced devices (Table V) -/

/-- Specification of a balanced positive-sequence three-phase device at a bus.
For impedances, `eps` denotes the scalar internal admittance $\epsilon_j = (z_j)^{-1}$ so that
$y_j^{Y/\Delta} = \epsilon_j \mathbb{I}$. -/
inductive BalancedDeviceSpec : Type where
  /-- Balanced $Y$-configured voltage source: $V_j^Y = \lambda_j \alpha_+$, neutral $\gamma_j$. -/
  | voltageY (lam γ : ℂ)
  /-- Balanced $\Delta$-configured voltage source: $V_j^\Delta = \lambda_j \alpha_+$,
  zero-sequence $(\gamma_j, \beta_j)$. -/
  | voltageDelta (lam γ β : ℂ)
  /-- Balanced $Y$-configured current source: $I_j^Y = \mu_j \alpha_+$, neutral $\gamma_j$. -/
  | currentY (mu γ : ℂ)
  /-- Balanced $\Delta$-configured current source: $I_j^\Delta = \mu_j \alpha_+$. -/
  | currentDelta (mu : ℂ)
  /-- Balanced $Y$-configured impedance: $y_j^Y = \epsilon_j \mathbb{I}$, neutral $\gamma_j$. -/
  | impedanceY (eps γ : ℂ)
  /-- Balanced $\Delta$-configured impedance: $y_j^\Delta = \epsilon_j \mathbb{I}$,
  loop current $\beta_j$. -/
  | impedanceDelta (eps β : ℂ)

/-- Underlying six-way bus kind of a `BalancedDeviceSpec`. -/
def BalancedDeviceSpec.kind : BalancedDeviceSpec → BusKind
  | .voltageY .. => .voltageY
  | .voltageDelta .. => .voltageDelta
  | .currentY .. => .currentY
  | .currentDelta .. => .currentDelta
  | .impedanceY .. => .impedanceY
  | .impedanceDelta .. => .impedanceDelta

@[simp, grind =]
theorem BalancedDeviceSpec.kind_voltageY (lam γ : ℂ) :
    (BalancedDeviceSpec.voltageY lam γ).kind = .voltageY := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.kind_voltageDelta (lam γ β : ℂ) :
    (BalancedDeviceSpec.voltageDelta lam γ β).kind = .voltageDelta := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.kind_currentY (mu γ : ℂ) :
    (BalancedDeviceSpec.currentY mu γ).kind = .currentY := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.kind_currentDelta (mu : ℂ) :
    (BalancedDeviceSpec.currentDelta mu).kind = .currentDelta := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.kind_impedanceY (eps γ : ℂ) :
    (BalancedDeviceSpec.impedanceY eps γ).kind = .impedanceY := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.kind_impedanceDelta (eps β : ℂ) :
    (BalancedDeviceSpec.impedanceDelta eps β).kind = .impedanceDelta := rfl

/-- Conversion scaling factor $\hat\alpha_j$ depending on the bus kind:
`1` for $Y$-devices, `(1 - α²) / 3` for $N_v^\Delta$, `1 - α²` for $N_c^\Delta$, and `3` for
$N_i^\Delta$. -/
noncomputable def BusKind.alphaHat : BusKind → ℂ
  | .voltageY | .currentY | .impedanceY => 1
  | .voltageDelta => (1 - alpha ^ 2) / 3
  | .currentDelta => 1 - alpha ^ 2
  | .impedanceDelta => 3

@[simp, grind =]
theorem BusKind.alphaHat_voltageY : BusKind.voltageY.alphaHat = 1 := rfl
@[simp, grind =]
theorem BusKind.alphaHat_voltageDelta : BusKind.voltageDelta.alphaHat = (1 - alpha ^ 2) / 3 := rfl
@[simp, grind =]
theorem BusKind.alphaHat_currentY : BusKind.currentY.alphaHat = 1 := rfl
@[simp, grind =]
theorem BusKind.alphaHat_currentDelta : BusKind.currentDelta.alphaHat = 1 - alpha ^ 2 := rfl
@[simp, grind =]
theorem BusKind.alphaHat_impedanceY : BusKind.impedanceY.alphaHat = 1 := rfl
@[simp, grind =]
theorem BusKind.alphaHat_impedanceDelta : BusKind.impedanceDelta.alphaHat = 3 := rfl

/-- Conversion scaling factor $\hat\alpha_j$ for a `BalancedDeviceSpec`. -/
noncomputable def BalancedDeviceSpec.alphaHat (d : BalancedDeviceSpec) : ℂ := d.kind.alphaHat

@[simp, grind =]
theorem BalancedDeviceSpec.alphaHat_def (d : BalancedDeviceSpec) :
    d.alphaHat = d.kind.alphaHat := rfl

/-- Specified $\gamma_j$ parameter on buses where $\gamma_j$ is given as part of the device
specification ($N_v^Y \cup N_v^\Delta \cup N_c^Y \cup N_i^Y$), returning `0` on
$N_c^\Delta \cup N_i^\Delta$ where $\gamma_j$ is an unknown determined by the network equation. -/
def BalancedDeviceSpec.specGamma : BalancedDeviceSpec → ℂ
  | .voltageY _ γ => γ
  | .voltageDelta _ γ _ => γ
  | .currentY _ γ => γ
  | .currentDelta _ => 0
  | .impedanceY _ γ => γ
  | .impedanceDelta _ _ => 0

@[simp, grind =]
theorem BalancedDeviceSpec.specGamma_voltageY (lam γ : ℂ) :
    (BalancedDeviceSpec.voltageY lam γ).specGamma = γ := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.specGamma_voltageDelta (lam γ β : ℂ) :
    (BalancedDeviceSpec.voltageDelta lam γ β).specGamma = γ := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.specGamma_currentY (mu γ : ℂ) :
    (BalancedDeviceSpec.currentY mu γ).specGamma = γ := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.specGamma_currentDelta (mu : ℂ) :
    (BalancedDeviceSpec.currentDelta mu).specGamma = 0 := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.specGamma_impedanceY (eps γ : ℂ) :
    (BalancedDeviceSpec.impedanceY eps γ).specGamma = γ := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.specGamma_impedanceDelta (eps β : ℂ) :
    (BalancedDeviceSpec.impedanceDelta eps β).specGamma = 0 := rfl

/-- Scalar voltage-source specification `v_j = α̂_j λ_j` on `N_v` (0 elsewhere). -/
noncomputable def BalancedDeviceSpec.perPhaseVoltage : BalancedDeviceSpec → ℂ
  | .voltageY lam _ => lam
  | .voltageDelta lam _ _ => ((1 - alpha ^ 2) / 3) * lam
  | _ => 0

@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseVoltage_voltageY (lam γ : ℂ) :
    (BalancedDeviceSpec.voltageY lam γ).perPhaseVoltage = lam := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseVoltage_voltageDelta (lam γ β : ℂ) :
    (BalancedDeviceSpec.voltageDelta lam γ β).perPhaseVoltage = ((1 - alpha ^ 2) / 3) * lam := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseVoltage_currentY (mu γ : ℂ) :
    (BalancedDeviceSpec.currentY mu γ).perPhaseVoltage = 0 := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseVoltage_currentDelta (mu : ℂ) :
    (BalancedDeviceSpec.currentDelta mu).perPhaseVoltage = 0 := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseVoltage_impedanceY (eps γ : ℂ) :
    (BalancedDeviceSpec.impedanceY eps γ).perPhaseVoltage = 0 := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseVoltage_impedanceDelta (eps β : ℂ) :
    (BalancedDeviceSpec.impedanceDelta eps β).perPhaseVoltage = 0 := rfl

/-- Scalar current-source injection specification `i_j = -α̂_j μ_j` on `N_c` (0 elsewhere). -/
noncomputable def BalancedDeviceSpec.perPhaseCurrent : BalancedDeviceSpec → ℂ
  | .currentY mu _ => -mu
  | .currentDelta mu => -((1 - alpha ^ 2) * mu)
  | _ => 0

@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseCurrent_voltageY (lam γ : ℂ) :
    (BalancedDeviceSpec.voltageY lam γ).perPhaseCurrent = 0 := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseCurrent_voltageDelta (lam γ β : ℂ) :
    (BalancedDeviceSpec.voltageDelta lam γ β).perPhaseCurrent = 0 := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseCurrent_currentY (mu γ : ℂ) :
    (BalancedDeviceSpec.currentY mu γ).perPhaseCurrent = -mu := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseCurrent_currentDelta (mu : ℂ) :
    (BalancedDeviceSpec.currentDelta mu).perPhaseCurrent = -((1 - alpha ^ 2) * mu) := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseCurrent_impedanceY (eps γ : ℂ) :
    (BalancedDeviceSpec.impedanceY eps γ).perPhaseCurrent = 0 := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseCurrent_impedanceDelta (eps β : ℂ) :
    (BalancedDeviceSpec.impedanceDelta eps β).perPhaseCurrent = 0 := rfl

/-- Per-phase positive-sequence effective shunt admittance `α̂_j ε_j` on `N_i` (0 elsewhere):
`ε_j` on $N_i^Y$, `3 ε_j` on $N_i^\Delta$. -/
def BalancedDeviceSpec.perPhaseAdmittance : BalancedDeviceSpec → ℂ
  | .impedanceY eps _ => eps
  | .impedanceDelta eps _ => 3 * eps
  | _ => 0

@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseAdmittance_voltageY (lam γ : ℂ) :
    (BalancedDeviceSpec.voltageY lam γ).perPhaseAdmittance = 0 := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseAdmittance_voltageDelta (lam γ β : ℂ) :
    (BalancedDeviceSpec.voltageDelta lam γ β).perPhaseAdmittance = 0 := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseAdmittance_currentY (mu γ : ℂ) :
    (BalancedDeviceSpec.currentY mu γ).perPhaseAdmittance = 0 := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseAdmittance_currentDelta (mu : ℂ) :
    (BalancedDeviceSpec.currentDelta mu).perPhaseAdmittance = 0 := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseAdmittance_impedanceY (eps γ : ℂ) :
    (BalancedDeviceSpec.impedanceY eps γ).perPhaseAdmittance = eps := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.perPhaseAdmittance_impedanceDelta (eps β : ℂ) :
    (BalancedDeviceSpec.impedanceDelta eps β).perPhaseAdmittance = 3 * eps := rfl

/-- Per-phase zero-sequence effective shunt admittance on $N_i^Y$: `ε_j` on $N_i^Y$ and `0` on
all other bus types (including $N_i^\Delta$, since $\Delta$-impedances carry zero zero-sequence
current). -/
def BalancedDeviceSpec.zeroSeqAdmittance : BalancedDeviceSpec → ℂ
  | .impedanceY eps _ => eps
  | _ => 0

@[simp, grind =]
theorem BalancedDeviceSpec.zeroSeqAdmittance_voltageY (lam γ : ℂ) :
    (BalancedDeviceSpec.voltageY lam γ).zeroSeqAdmittance = 0 := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.zeroSeqAdmittance_voltageDelta (lam γ β : ℂ) :
    (BalancedDeviceSpec.voltageDelta lam γ β).zeroSeqAdmittance = 0 := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.zeroSeqAdmittance_currentY (mu γ : ℂ) :
    (BalancedDeviceSpec.currentY mu γ).zeroSeqAdmittance = 0 := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.zeroSeqAdmittance_currentDelta (mu : ℂ) :
    (BalancedDeviceSpec.currentDelta mu).zeroSeqAdmittance = 0 := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.zeroSeqAdmittance_impedanceY (eps γ : ℂ) :
    (BalancedDeviceSpec.impedanceY eps γ).zeroSeqAdmittance = eps := rfl
@[simp, grind =]
theorem BalancedDeviceSpec.zeroSeqAdmittance_impedanceDelta (eps β : ℂ) :
    (BalancedDeviceSpec.impedanceDelta eps β).zeroSeqAdmittance = 0 := rfl

/-- Embed a balanced positive-sequence device specification into the general
`ThreePhaseDeviceSpec`. -/
noncomputable def BalancedDeviceSpec.toThreePhaseSpec : BalancedDeviceSpec → ThreePhaseDeviceSpec
  | .voltageY lam γ => .voltageY (lam • alphaPos) γ
  | .voltageDelta lam γ β =>
      .voltageDelta (lam • alphaPos) γ β (by rw [dotProduct_smul, onesThree_dotProduct_alphaPos,
        smul_zero])
  | .currentY mu γ => .currentY (mu • alphaPos) γ
  | .currentDelta mu => .currentDelta (mu • alphaPos)
  | .impedanceY eps γ => .impedanceY (eps • (1 : Matrix (Fin 3) (Fin 3) ℂ)) γ
  | .impedanceDelta eps β => .impedanceDelta (eps • (1 : Matrix (Fin 3) (Fin 3) ℂ)) β

@[simp, grind =]
theorem BalancedDeviceSpec.toThreePhaseSpec_kind (d : BalancedDeviceSpec) :
    d.toThreePhaseSpec.kind = d.kind := by
  cases d <;> rfl

/-- Balanced external voltage-current relation:
- $N_v$: `V_j = (α̂_j * λ_j) • α₊ + γ_j • 1`,
- $N_c$: `I_j = -(α̂_j * μ_j) • α₊`,
- $N_i^Y$: `I_j = -(α̂_j * ε_j) • (V_j - γ_j • 1)`,
- $N_i^\Delta$: `I_j = -(α̂_j * ε_j) • (V_j - ((1 / 3) * (1 ⬝ᵥ V_j)) • 1)`. -/
def BalancedDeviceSpec.BalancedExternalVI (d : BalancedDeviceSpec) (V I : Fin 3 → ℂ) : Prop :=
  match d with
  | .voltageY lam γ => V = (d.alphaHat * lam) • alphaPos + γ • onesThree
  | .voltageDelta lam γ _ => V = (d.alphaHat * lam) • alphaPos + γ • onesThree
  | .currentY mu _ => I = -((d.alphaHat * mu) • alphaPos)
  | .currentDelta mu => I = -((d.alphaHat * mu) • alphaPos)
  | .impedanceY eps γ => I = -((d.alphaHat * eps) • (V - γ • onesThree))
  | .impedanceDelta eps _ =>
      I = -((d.alphaHat * eps) • (V - ((1 / 3 : ℂ) * (onesThree ⬝ᵥ V)) • onesThree))

@[simp, grind =]
theorem BalancedDeviceSpec.balancedExternalVI_voltageY (lam γ : ℂ) (V I : Fin 3 → ℂ) :
    (BalancedDeviceSpec.voltageY lam γ).BalancedExternalVI V I ↔
      V = (1 * lam) • alphaPos + γ • onesThree := Iff.rfl

@[simp, grind =]
theorem BalancedDeviceSpec.balancedExternalVI_voltageDelta (lam γ β : ℂ) (V I : Fin 3 → ℂ) :
    (BalancedDeviceSpec.voltageDelta lam γ β).BalancedExternalVI V I ↔
      V = (((1 - alpha ^ 2) / 3) * lam) • alphaPos + γ • onesThree := Iff.rfl

@[simp, grind =]
theorem BalancedDeviceSpec.balancedExternalVI_currentY (mu γ : ℂ) (V I : Fin 3 → ℂ) :
    (BalancedDeviceSpec.currentY mu γ).BalancedExternalVI V I ↔
      I = -((1 * mu) • alphaPos) := Iff.rfl

@[simp, grind =]
theorem BalancedDeviceSpec.balancedExternalVI_currentDelta (mu : ℂ) (V I : Fin 3 → ℂ) :
    (BalancedDeviceSpec.currentDelta mu).BalancedExternalVI V I ↔
      I = -(((1 - alpha ^ 2) * mu) • alphaPos) := Iff.rfl

@[simp, grind =]
theorem BalancedDeviceSpec.balancedExternalVI_impedanceY (eps γ : ℂ) (V I : Fin 3 → ℂ) :
    (BalancedDeviceSpec.impedanceY eps γ).BalancedExternalVI V I ↔
      I = -((1 * eps) • (V - γ • onesThree)) := Iff.rfl

@[simp, grind =]
theorem BalancedDeviceSpec.balancedExternalVI_impedanceDelta (eps β : ℂ) (V I : Fin 3 → ℂ) :
    (BalancedDeviceSpec.impedanceDelta eps β).BalancedExternalVI V I ↔
      I = -((3 * eps) • (V - ((1 / 3 : ℂ) * (onesThree ⬝ᵥ V)) • onesThree)) := Iff.rfl

/-- Equivalence of the general external model `d.toThreePhaseSpec.ExternalVI` with the reduced
balanced external model `d.BalancedExternalVI`. -/
theorem BalancedDeviceSpec.externalVI_iff_balanced (d : BalancedDeviceSpec) (V I : Fin 3 → ℂ) :
    d.toThreePhaseSpec.ExternalVI V I ↔ d.BalancedExternalVI V I := by
  cases d with
  | voltageY lam γ =>
    simp [BalancedDeviceSpec.toThreePhaseSpec]
  | voltageDelta lam γ β =>
    have hG : gammaPinv *ᵥ (lam • alphaPos) = (((1 - alpha ^ 2) / 3) * lam) • alphaPos := by
      rw [gammaPinv_eq_third_mul_transpose, smul_mulVec, mulVec_smul, gammaMatT_mulVec_alphaPos,
        smul_smul, smul_smul]
      congr 1
      ring
    simp only [BalancedDeviceSpec.toThreePhaseSpec, ThreePhaseDeviceSpec.externalVI_voltageDelta,
      BalancedDeviceSpec.balancedExternalVI_voltageDelta, hG]
  | currentY mu γ =>
    simp [BalancedDeviceSpec.toThreePhaseSpec]
  | currentDelta mu =>
    have hG : gammaMatT *ᵥ (mu • alphaPos) = ((1 - alpha ^ 2) * mu) • alphaPos := by
      rw [mulVec_smul, gammaMatT_mulVec_alphaPos, smul_smul]
      congr 1
      ring
    simp only [BalancedDeviceSpec.toThreePhaseSpec, ThreePhaseDeviceSpec.externalVI_currentDelta,
      BalancedDeviceSpec.balancedExternalVI_currentDelta, hG]
  | impedanceY eps γ =>
    have hM : (eps • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ (V - γ • onesThree) =
        eps • (V - γ • onesThree) := by
      rw [smul_mulVec, one_mulVec]
    simp only [BalancedDeviceSpec.toThreePhaseSpec, ThreePhaseDeviceSpec.externalVI_impedanceY,
      BalancedDeviceSpec.balancedExternalVI_impedanceY, one_mul, hM]
  | impedanceDelta eps β =>
    simp only [BalancedDeviceSpec.toThreePhaseSpec, ThreePhaseDeviceSpec.externalVI_impedanceDelta,
      BalancedDeviceSpec.balancedExternalVI_impedanceDelta, deltaAdmittance_scalar_mulVec]

/-- Derivation of the balanced $Y$-impedance external model from the internal impedance model
`z^Y = ε⁻¹ I` (`heps : ε ≠ 0`) and `YConversionHolds`. -/
theorem balancedImpedanceY_external_of_internal {eps : ℂ} (heps : eps ≠ 0) (γ : ℂ)
    {internal terminal : ThreePhaseTriple}
    (hint : IsImpedanceInternal (eps⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) internal)
    (hconv : YConversionHolds γ internal terminal) :
    (BalancedDeviceSpec.impedanceY eps γ).BalancedExternalVI terminal.voltage terminal.current := by
  have hz : IsUnit (eps⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      isUnit_iff_ne_zero]
    exact pow_ne_zero 3 (inv_ne_zero heps)
  have hmul : (eps⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
      (eps • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ heps,
      one_smul]
  have hinv : (eps⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ))⁻¹ =
      eps • (1 : Matrix (Fin 3) (Fin 3) ℂ) := Matrix.inv_eq_right_inv hmul
  have hext := yImpedance_internal_to_external hz γ hint hconv
  rw [hinv] at hext
  simp only [BalancedDeviceSpec.balancedExternalVI_impedanceY, one_mul, hext.1, smul_mulVec,
    one_mulVec]

/-- Derivation of the balanced $\Delta$-impedance external model
(`I = -(3 * ε) • (V - (1/3 * (1 ⬝ᵥ V)) • 1)`) from `z^Δ = ε⁻¹ I` (`heps : ε ≠ 0`) and
`DeltaConversionHolds`. -/
theorem balancedImpedanceDelta_external_of_internal {eps : ℂ} (heps : eps ≠ 0) (β : ℂ)
    {internal terminal : ThreePhaseTriple}
    (hint : IsImpedanceInternal (eps⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) internal)
    (hconv : DeltaConversionHolds internal terminal) :
    (BalancedDeviceSpec.impedanceDelta eps β).BalancedExternalVI
        terminal.voltage terminal.current ∧
      onesThree ⬝ᵥ terminal.current = 0 := by
  have hz : IsUnit (eps⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      isUnit_iff_ne_zero]
    exact pow_ne_zero 3 (inv_ne_zero heps)
  have hmul : (eps⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
      (eps • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ heps,
      one_smul]
  have hinv : (eps⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ))⁻¹ =
      eps • (1 : Matrix (Fin 3) (Fin 3) ℂ) := Matrix.inv_eq_right_inv hmul
  have hext := deltaImpedance_internal_to_external hz hint hconv
  rw [hinv] at hext
  refine ⟨?_, hext.2.1⟩
  simp only [BalancedDeviceSpec.balancedExternalVI_impedanceDelta, hext.1,
    deltaAdmittance_scalar_mulVec]

/-! ### 3. Balanced three-phase network and Kronecker factorization (`eq:defY1phi`) -/

/-- A balanced three-phase network on bus set `N`: each line `(j, k)` has scalar series and shunt
admittances `(\eta^s_{jk}, \eta^m_{jk})` representing $y^s_{jk} = \eta^s_{jk} \mathbb{I}$ and
$y^m_{jk} = \eta^m_{jk} \mathbb{I}$. -/
@[ext]
structure BalancedNetwork (N : Type*) where
  /-- Underlying undirected network graph of buses and lines. -/
  graph : SimpleGraph N
  /-- Scalar series admittance `\eta^s_{jk} ∈ ℂ` on line `(j, k)`. -/
  seriesScalar : N → N → ℂ
  /-- Scalar sending-end shunt admittance `\eta^m_{jk} ∈ ℂ` on line `(j, k)`. -/
  shuntScalar : N → N → ℂ
  /-- Symmetry of scalar series admittance along an undirected line:
  `\eta^s_{jk} = \eta^s_{kj}`. -/
  seriesScalar_symm : ∀ j k, graph.Adj j k → seriesScalar j k = seriesScalar k j

/-- Lift a `BalancedNetwork N` to the corresponding `ThreePhaseNetwork N` with
$y^s_{jk} = \eta^s_{jk} \mathbb{I}$ and $y^m_{jk} = \eta^m_{jk} \mathbb{I}$. -/
def BalancedNetwork.toThreePhaseNetwork {N : Type*} (net : BalancedNetwork N) :
    ThreePhaseNetwork N where
  graph := net.graph
  seriesAdm j k := net.seriesScalar j k • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  shuntAdm j k := net.shuntScalar j k • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  seriesAdm_symm j k hadj := by rw [net.seriesScalar_symm j k hadj]

/-- Decidability of adjacency for the lifted `ThreePhaseNetwork` of a `BalancedNetwork`. -/
instance instDecidableRelBalancedToThreePhase {N : Type*} (net : BalancedNetwork N)
    [DecidableRel net.graph.Adj] :
    DecidableRel net.toThreePhaseNetwork.graph.Adj :=
  inferInstanceAs (DecidableRel net.graph.Adj)

/-- Per-phase scalar admittance matrix $Y^{1\phi} \in \mathbb{C}^{|N| \times |N|}$:
diagonal entry $\sum_{l \sim j} (\eta^s_{jl} + \eta^m_{jl})$, off-diagonal adjacent entry
$-\eta^s_{jk}$, and $0$ otherwise. -/
def perPhaseAdmittanceMatrix {N : Type*} [Fintype N] [DecidableEq N]
    (net : BalancedNetwork N) [DecidableRel net.graph.Adj] : Matrix N N ℂ :=
  Matrix.of fun j k ↦
    if j = k then
      ∑ l : N, if net.graph.Adj j l then net.seriesScalar j l + net.shuntScalar j l else 0
    else if net.graph.Adj j k then
      -net.seriesScalar j k
    else 0

theorem perPhaseAdmittanceMatrix_apply {N : Type*} [Fintype N] [DecidableEq N]
    (net : BalancedNetwork N) [DecidableRel net.graph.Adj] (j k : N) :
    perPhaseAdmittanceMatrix net j k =
      if j = k then
        ∑ l : N, if net.graph.Adj j l then net.seriesScalar j l + net.shuntScalar j l else 0
      else if net.graph.Adj j k then
        -net.seriesScalar j k
      else 0 := rfl

/-- The per-phase admittance matrix $Y^{1\phi}$ is always complex symmetric
(`(Y^{1\phi})ᵀ = Y^{1\phi}`). -/
theorem perPhaseAdmittanceMatrix_isSymm {N : Type*} [Fintype N] [DecidableEq N]
    (net : BalancedNetwork N) [DecidableRel net.graph.Adj] :
    (perPhaseAdmittanceMatrix net).IsSymm := by
  ext j k
  simp only [transpose_apply, perPhaseAdmittanceMatrix_apply]
  by_cases hjk : j = k
  · subst hjk; rfl
  · have hkj : k ≠ j := Ne.symm hjk
    rw [ite_eq_right hjk, ite_eq_right hkj]
    have hadj_iff : net.graph.Adj j k ↔ net.graph.Adj k j := net.graph.adj_comm j k
    by_cases hadj : net.graph.Adj j k
    · have hadj' : net.graph.Adj k j := hadj_iff.mp hadj
      rw [ite_eq_left hadj, ite_eq_left hadj', net.seriesScalar_symm j k hadj]
    · have hadj' : ¬net.graph.Adj k j := fun h ↦ hadj (hadj_iff.mpr h)
      rw [ite_eq_right hadj, ite_eq_right hadj']

/-- Kronecker factorization of the balanced three-phase nodal admittance matrix:
`admittanceMatrix net.toThreePhaseNetwork = perPhaseAdmittanceMatrix net ⊗ₖ 1`. -/
theorem admittanceMatrix_balanced_eq_kronecker {N : Type*} [Fintype N] [DecidableEq N]
    (net : BalancedNetwork N) [DecidableRel net.graph.Adj] :
    admittanceMatrix net.toThreePhaseNetwork =
      perPhaseAdmittanceMatrix net ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext ⟨j, p⟩ ⟨k, q⟩
  rw [admittanceMatrix_apply, admittanceBlock_def, kroneckerMap_apply,
    perPhaseAdmittanceMatrix_apply]
  change (if j = k then
      ∑ l : N, if net.graph.Adj j l then
        net.seriesScalar j l • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
          net.shuntScalar j l • (1 : Matrix (Fin 3) (Fin 3) ℂ)
      else 0
    else if net.graph.Adj j k then
      -(net.seriesScalar j k • (1 : Matrix (Fin 3) (Fin 3) ℂ))
    else 0) p q = _
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hadj
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul]
    · simp
  · rw [ite_eq_right hjk, ite_eq_right hjk]
    split_ifs with hadj
    · simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, neg_mul]
    · simp

/-- Balanced nodal current equation in Kronecker form:
`I = (Y^{1\phi} ⊗ₖ 1) *ᵥ V` holds if and only if `I_j = ∑_{k ∼ j} (η^s_{jk} + η^m_{jk}) V_j -
∑_{k ∼ j} η^s_{jk} V_k` at every bus `j`. -/
theorem balancedNodalCurrent_eq {N : Type*} [Fintype N] [DecidableEq N]
    (net : BalancedNetwork N) [DecidableRel net.graph.Adj] (V : N × Fin 3 → ℂ) (j : N) :
    busSlice ((perPhaseAdmittanceMatrix net ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ V) j =
      (∑ k : N, if net.graph.Adj j k then net.seriesScalar j k + net.shuntScalar j k else 0) •
          busSlice V j -
        ∑ k : N, if net.graph.Adj j k then net.seriesScalar j k • busSlice V k else 0 := by
  ext p
  rw [busSlice_apply, kronecker_one_mulVec_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  have hdiag : ∑ k : N, perPhaseAdmittanceMatrix net j k * V (k, p) =
      perPhaseAdmittanceMatrix net j j * V (j, p) +
        ∑ k ∈ Finset.univ.erase j, perPhaseAdmittanceMatrix net j k * V (k, p) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hdiag, perPhaseAdmittanceMatrix_apply, ite_eq_left rfl, Finset.sum_mul]
  have hoff : ∑ k ∈ Finset.univ.erase j, perPhaseAdmittanceMatrix net j k * V (k, p) =
      ∑ k : N, -(if net.graph.Adj j k then net.seriesScalar j k • busSlice V k else 0) p := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hirr : ¬net.graph.Adj j j := net.graph.loopless.irrefl j
    rw [ite_eq_right hirr, Pi.zero_apply, neg_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [perPhaseAdmittanceMatrix_apply, ite_eq_right hjk]
    by_cases hadj : net.graph.Adj j k
    · rw [ite_eq_left hadj, ite_eq_left hadj]
      simp [busSlice_apply]
    · rw [ite_eq_right hadj, ite_eq_right hadj]
      simp
  rw [hoff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hadj : net.graph.Adj j k
  · rw [ite_eq_left hadj, ite_eq_left hadj]
    simp [busSlice_apply]
    ring
  · rw [ite_eq_right hadj, ite_eq_right hadj]
    simp

/-! ### 4. Balanced analysis problem and assumptions C1–C2 (`eq:3pspec.1`) -/

/-- A balanced three-phase network analysis problem on bus set `N`. -/
structure BalancedAnalysisProblem (N : Type*) where
  /-- Underlying balanced three-phase network. -/
  network : BalancedNetwork N
  /-- Balanced positive-sequence device specification at each bus `j ∈ N`. -/
  device : N → BalancedDeviceSpec

/-- Embed a `BalancedAnalysisProblem N` into a general `ThreePhaseAnalysisProblem N`. -/
noncomputable def BalancedAnalysisProblem.toThreePhase {N : Type*}
    (prob : BalancedAnalysisProblem N) : ThreePhaseAnalysisProblem N where
  network := prob.network.toThreePhaseNetwork
  device j := (prob.device j).toThreePhaseSpec

/-- Decidability of adjacency for the lifted `ThreePhaseAnalysisProblem`. -/
instance instDecidableRelBalancedProblemToThreePhase {N : Type*}
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj] :
    DecidableRel prob.toThreePhase.network.graph.Adj :=
  inferInstanceAs (DecidableRel prob.network.graph.Adj)

/-- Bus predicates partitioning `N` into voltage sources ($N_v$), current sources ($N_c$),
impedances ($N_i$), non-voltage buses ($N_{-v} = N_c \cup N_i$), and non-current buses
($N_{-c} = N_v \cup N_i$). -/
def BalancedAnalysisProblem.IsVoltageBus {N : Type*} (prob : BalancedAnalysisProblem N)
    (j : N) : Prop := (prob.device j).kind.isVoltage = true

/-- Predicate for current-source buses ($N_c$). -/
def BalancedAnalysisProblem.IsCurrentBus {N : Type*} (prob : BalancedAnalysisProblem N)
    (j : N) : Prop := (prob.device j).kind.isCurrent = true

/-- Predicate for impedance buses ($N_i$). -/
def BalancedAnalysisProblem.IsImpedanceBus {N : Type*} (prob : BalancedAnalysisProblem N)
    (j : N) : Prop := (prob.device j).kind.isImpedance = true

/-- Predicate for non-voltage buses ($N_{-v} = N_c \cup N_i$). -/
def BalancedAnalysisProblem.IsNonVoltageBus {N : Type*} (prob : BalancedAnalysisProblem N)
    (j : N) : Prop := (prob.device j).kind.isVoltage = false

/-- Predicate for non-current buses ($N_{-c} = N_v \cup N_i$). -/
def BalancedAnalysisProblem.IsNonCurrentBus {N : Type*} (prob : BalancedAnalysisProblem N)
    (j : N) : Prop := (prob.device j).kind.isCurrent = false

/-- Decidability of `BalancedAnalysisProblem.IsVoltageBus`. -/
instance instDecidablePredIsVoltageBus {N : Type*} (prob : BalancedAnalysisProblem N) :
    DecidablePred prob.IsVoltageBus :=
  fun _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidability of `BalancedAnalysisProblem.IsCurrentBus`. -/
instance instDecidablePredIsCurrentBus {N : Type*} (prob : BalancedAnalysisProblem N) :
    DecidablePred prob.IsCurrentBus :=
  fun _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidability of `BalancedAnalysisProblem.IsImpedanceBus`. -/
instance instDecidablePredIsImpedanceBus {N : Type*} (prob : BalancedAnalysisProblem N) :
    DecidablePred prob.IsImpedanceBus :=
  fun _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidability of `BalancedAnalysisProblem.IsNonVoltageBus`. -/
instance instDecidablePredIsNonVoltageBus {N : Type*} (prob : BalancedAnalysisProblem N) :
    DecidablePred prob.IsNonVoltageBus :=
  fun _ ↦ inferInstanceAs (Decidable (_ = false))

/-- Decidability of `BalancedAnalysisProblem.IsNonCurrentBus`. -/
instance instDecidablePredIsNonCurrentBus {N : Type*} (prob : BalancedAnalysisProblem N) :
    DecidablePred prob.IsNonCurrentBus :=
  fun _ ↦ inferInstanceAs (Decidable (_ = false))

@[simp, grind =]
theorem BalancedAnalysisProblem.isVoltageBus_iff {N : Type*} (prob : BalancedAnalysisProblem N)
    (j : N) : prob.IsVoltageBus j ↔ (prob.device j).kind.isVoltage = true := Iff.rfl

@[simp, grind =]
theorem BalancedAnalysisProblem.isCurrentBus_iff {N : Type*} (prob : BalancedAnalysisProblem N)
    (j : N) : prob.IsCurrentBus j ↔ (prob.device j).kind.isCurrent = true := Iff.rfl

@[simp, grind =]
theorem BalancedAnalysisProblem.isImpedanceBus_iff {N : Type*} (prob : BalancedAnalysisProblem N)
    (j : N) : prob.IsImpedanceBus j ↔ (prob.device j).kind.isImpedance = true := Iff.rfl

@[simp, grind =]
theorem BalancedAnalysisProblem.isNonVoltageBus_iff {N : Type*} (prob : BalancedAnalysisProblem N)
    (j : N) : prob.IsNonVoltageBus j ↔ (prob.device j).kind.isVoltage = false := Iff.rfl

@[simp, grind =]
theorem BalancedAnalysisProblem.isNonCurrentBus_iff {N : Type*} (prob : BalancedAnalysisProblem N)
    (j : N) : prob.IsNonCurrentBus j ↔ (prob.device j).kind.isCurrent = false := Iff.rfl

/-- Zero-neutral-voltage condition on $Y$-configured devices: the neutral voltages
$\gamma_j = V_j^n$ are zero for all $Y$-configured devices $j \in N_v^Y \cup N_c^Y \cup N_i^Y$. -/
def BalancedAnalysisProblem.AssumesC1 {N : Type*} (prob : BalancedAnalysisProblem N) : Prop :=
  ∀ j : N, (prob.device j).kind.isY = true → (prob.device j).specGamma = 0

/-- Zero-sequence-voltage condition on $\Delta$-configured voltage sources: the zero-sequence
voltages $\gamma_j$ are zero for all $\Delta$-configured voltage sources $j \in N_v^\Delta$. -/
def BalancedAnalysisProblem.AssumesC2 {N : Type*} (prob : BalancedAnalysisProblem N) : Prop :=
  ∀ j : N, (prob.device j).kind = .voltageDelta → (prob.device j).specGamma = 0

/-- Three-phase solution predicate for a `BalancedAnalysisProblem`:
`I = (Y^{1\phi} ⊗ₖ 1) *ᵥ V` and every bus satisfies its balanced external model. -/
def IsBalancedThreePhaseSolution {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (V I : N × Fin 3 → ℂ) : Prop :=
  I = (perPhaseAdmittanceMatrix prob.network ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ V ∧
    ∀ j : N, (prob.device j).BalancedExternalVI (busSlice V j) (busSlice I j)

@[simp, grind =]
theorem isBalancedThreePhaseSolution_iff {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (V I : N × Fin 3 → ℂ) :
    IsBalancedThreePhaseSolution prob V I ↔
      I = (perPhaseAdmittanceMatrix prob.network ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ V ∧
        ∀ j : N, (prob.device j).BalancedExternalVI (busSlice V j) (busSlice I j) := Iff.rfl

/-- Equivalence between `IsBalancedThreePhaseSolution` and the general `IsThreePhaseSolution`
on `prob.toThreePhase`. -/
theorem isBalancedThreePhaseSolution_iff_general {N : Type*} [Fintype N] [DecidableEq N]
    (prob : BalancedAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (V I : N × Fin 3 → ℂ) :
    IsBalancedThreePhaseSolution prob V I ↔ IsThreePhaseSolution prob.toThreePhase V I := by
  rw [isBalancedThreePhaseSolution_iff, isThreePhaseSolution_iff]
  change (I = (perPhaseAdmittanceMatrix prob.network ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ V ∧ _) ↔
    (I = admittanceMatrix prob.network.toThreePhaseNetwork *ᵥ V ∧
      ∀ j : N, (prob.device j).toThreePhaseSpec.ExternalVI (busSlice V j) (busSlice I j))
  rw [admittanceMatrix_balanced_eq_kronecker]
  exact and_congr_right fun _ ↦
    forall_congr' fun j ↦ ((prob.device j).externalVI_iff_balanced _ _).symm

end Papers.arxiv_2207_12519
