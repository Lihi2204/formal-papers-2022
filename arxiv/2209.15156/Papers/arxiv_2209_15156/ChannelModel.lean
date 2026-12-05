module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Yuguang Fang, Haixia Zhang,
   Shuaishuai Guo, Dongfeng Yuan, "Cooperative Beamforming Design for Multiple RIS-Assisted
   Communication Systems", arXiv:2209.15156 (v1), https://arxiv.org/abs/2209.15156. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Multi-RIS-Assisted Multi-User Communication System and Channel Model

Formalizes the cooperative multi-reconfigurable-intelligent-surface (RIS) downlink
multi-user communication model, ULA/UPA Rician fading channel models, recursive multi-hop
equivalent channels, per-user SINR bounds, sum-rate objective `(P1)`, and Lagrangian dual
transform objective `(P2)` from Section II and Section III of `arXiv:2209.15156v1`.

## Main declarations

- `MultiRISSystem`: Parameter structure for an `L`-RIS, `M`-antenna BS, `K`-user downlink
  system with BS-to-RIS-1 channel `G₁`, inter-RIS channels `H_{l-1,l}`, RIS-to-user
  channels `g_{l,k}`, maximum transmit power `P_T`, and AWGN noise variance `σ₀²`.
- `ulaSteeringVec`, `upaSteeringVec`, `losChannelMatrix`, `ricianChannelMatrix`: ULA and
  UPA steering array responses and Rician fading channel constructors.
- `reflectionMatrix`, `hopChainMatrix`, `equivChannelRow`, `equivChannelVec`: Passive
  reflection matrices `Φ_l = diag(φ_l)` and multi-hop equivalent channels `h_k^H`.
- `userSinr`, `maxUserSinr`, `sumRateObj`, `lagrangianDualObj`: Per-user SINR, upper bound
  `γ_k^{max}`, sum-rate objective `f(W, φ)`, and Lagrangian dual objective `f₂(α, W, φ)`.

## Source correspondence

- `arXiv:2209.15156v1`, Section II.A–B (Rician fading channels, multi-hop equivalent channel,
  per-user SINR, and problem `(P1)`) and Section III (Lagrangian dual problem `(P2)` and `f₂`).
-/

public section

namespace Papers.arxiv_2209_15156

open scoped BigOperators Matrix

/-- Parameters and channel matrices of an `L`-RIS-assisted `M`-antenna downlink communication
system serving `K` single-antenna users. -/
@[ext]
structure MultiRISSystem where
  /-- Number of distributed RISs (`L ≥ 1`). -/
  numRIS : ℕ
  /-- Positivity of the number of RISs so that RIS 1 exists. -/
  hRIS : 0 < numRIS
  /-- Number of transmit antennas `M` at the base station. -/
  numAntennas : ℕ
  /-- Number of single-antenna users `K`. -/
  numUsers : ℕ
  /-- Number of reflecting elements `N_l` on the `l`-th RIS. -/
  numElements : Fin numRIS → ℕ
  /-- Channel matrix `G₁ ∈ ℂ^{N₁ × M}` from the base station to RIS 1. -/
  bsToFirstRIS : Matrix (Fin (numElements ⟨0, hRIS⟩)) (Fin numAntennas) ℂ
  /-- Inter-RIS channel matrices `H_{l,l+1} ∈ ℂ^{N_{l+1} × N_l}` for consecutive RISs. -/
  interRIS : ∀ (l : ℕ) (hl : l + 1 < numRIS),
    Matrix (Fin (numElements ⟨l + 1, hl⟩)) (Fin (numElements ⟨l, Nat.lt_of_succ_lt hl⟩)) ℂ
  /-- Direct RIS-to-user channel row vectors `g_{l,k} ∈ ℂ^{1 × N_l}`. -/
  risToUser : ∀ (l : Fin numRIS) (_ : Fin numUsers), Fin (numElements l) → ℂ
  /-- Maximum total transmit power `P_T ≥ 0` at the base station. -/
  maxPower : ℝ
  /-- Nonnegativity of the transmit power budget `P_T`. -/
  maxPower_nonneg : 0 ≤ maxPower
  /-- Additive white Gaussian noise variance `σ₀² > 0` at each user. -/
  noisePower : ℝ
  /-- Strict positivity of the receiver noise variance `σ₀²`. -/
  noisePower_pos : 0 < noisePower

/-- Half-wavelength uniform linear array (ULA) transmit steering vector
`[1, e^{j π sin ϑ}, ..., e^{j π (M - 1) sin ϑ}]^T`. -/
noncomputable def ulaSteeringVec (M : ℕ) (ϑ : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (Complex.I * Real.pi * (m : ℕ) * Real.sin ϑ)

theorem ulaSteeringVec_def (M : ℕ) (ϑ : ℝ) :
    ulaSteeringVec M ϑ =
      fun m : Fin M ↦ Complex.exp (Complex.I * Real.pi * (m : ℕ) * Real.sin ϑ) := by
  unfold ulaSteeringVec
  rfl

@[simp]
theorem ulaSteeringVec_apply (M : ℕ) (ϑ : ℝ) (m : Fin M) :
    ulaSteeringVec M ϑ m = Complex.exp (Complex.I * Real.pi * (m : ℕ) * Real.sin ϑ) := by
  unfold ulaSteeringVec
  rfl

theorem norm_ulaSteeringVec_apply (M : ℕ) (ϑ : ℝ) (m : Fin M) :
    ‖ulaSteeringVec M ϑ m‖ = 1 := by
  have harg :
      Complex.I * Real.pi * (m : ℕ) * Real.sin ϑ =
        (((Real.pi * (m : ℕ) * Real.sin ϑ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [ulaSteeringVec_apply, harg, Complex.norm_exp_ofReal_mul_I]

/-- Uniform planar array (UPA) response vector on an `N_x × N_y` grid with normalized element
spacings `d̄_x = d_x / λ`, `d̄_y = d_y / λ`, azimuth angle `η`, and zenith angle `ϑ`. -/
noncomputable def upaSteeringVec (Nx Ny : ℕ) (dxBar dyBar η ϑ : ℝ) : Fin Nx × Fin Ny → ℂ :=
  fun p ↦
    Complex.exp (Complex.I * 2 * Real.pi * (p.1 : ℕ) * dxBar * (Real.sin ϑ * Real.cos η)) *
      Complex.exp (Complex.I * 2 * Real.pi * (p.2 : ℕ) * dyBar * (Real.sin ϑ * Real.sin η))

theorem upaSteeringVec_def (Nx Ny : ℕ) (dxBar dyBar η ϑ : ℝ) :
    upaSteeringVec Nx Ny dxBar dyBar η ϑ = fun p : Fin Nx × Fin Ny ↦
      Complex.exp (Complex.I * 2 * Real.pi * (p.1 : ℕ) * dxBar * (Real.sin ϑ * Real.cos η)) *
        Complex.exp (Complex.I * 2 * Real.pi * (p.2 : ℕ) * dyBar * (Real.sin ϑ * Real.sin η)) := by
  unfold upaSteeringVec
  rfl

@[simp]
theorem upaSteeringVec_apply (Nx Ny : ℕ) (dxBar dyBar η ϑ : ℝ) (p : Fin Nx × Fin Ny) :
    upaSteeringVec Nx Ny dxBar dyBar η ϑ p =
      Complex.exp (Complex.I * 2 * Real.pi * (p.1 : ℕ) * dxBar * (Real.sin ϑ * Real.cos η)) *
        Complex.exp (Complex.I * 2 * Real.pi * (p.2 : ℕ) * dyBar * (Real.sin ϑ * Real.sin η)) := by
  unfold upaSteeringVec
  rfl

theorem norm_upaSteeringVec_apply (Nx Ny : ℕ) (dxBar dyBar η ϑ : ℝ) (p : Fin Nx × Fin Ny) :
    ‖upaSteeringVec Nx Ny dxBar dyBar η ϑ p‖ = 1 := by
  have hx :
      Complex.I * 2 * Real.pi * (p.1 : ℕ) * dxBar * (Real.sin ϑ * Real.cos η) =
        (((2 * Real.pi * (p.1 : ℕ) * dxBar * (Real.sin ϑ * Real.cos η) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  have hy :
      Complex.I * 2 * Real.pi * (p.2 : ℕ) * dyBar * (Real.sin ϑ * Real.sin η) =
        (((2 * Real.pi * (p.2 : ℕ) * dyBar * (Real.sin ϑ * Real.sin η) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [upaSteeringVec_apply, norm_mul, hx, hy, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Line-of-sight (LoS) rank-one outer-product channel `a_R(η_R, ϑ_R) a_T^H(ϑ_R)` from an
`M`-antenna ULA transmitter to an `N_x × N_y` UPA receiver. -/
noncomputable def losChannelMatrix (Nx Ny M : ℕ) (dxBar dyBar ηR ϑR : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin M) ℂ :=
  Matrix.of fun p m ↦
    upaSteeringVec Nx Ny dxBar dyBar ηR ϑR p * star (ulaSteeringVec M ϑR m)

theorem losChannelMatrix_def (Nx Ny M : ℕ) (dxBar dyBar ηR ϑR : ℝ) :
    losChannelMatrix Nx Ny M dxBar dyBar ηR ϑR =
      Matrix.of fun p m ↦
        upaSteeringVec Nx Ny dxBar dyBar ηR ϑR p * star (ulaSteeringVec M ϑR m) := by
  unfold losChannelMatrix
  rfl

@[simp]
theorem losChannelMatrix_apply (Nx Ny M : ℕ) (dxBar dyBar ηR ϑR : ℝ)
    (p : Fin Nx × Fin Ny) (m : Fin M) :
    losChannelMatrix Nx Ny M dxBar dyBar ηR ϑR p m =
      upaSteeringVec Nx Ny dxBar dyBar ηR ϑR p * star (ulaSteeringVec M ϑR m) := by
  unfold losChannelMatrix
  rfl

/-- Rician fading channel matrix `√β (√(F/(F+1)) H_LoS + √(1/(F+1)) H_NLoS)` with path loss `β`
and Rician factor `F`. -/
noncomputable def ricianChannelMatrix {m n : Type*} (β ricianFactor : ℝ)
    (hLoS hNLoS : Matrix m n ℂ) : Matrix m n ℂ :=
  (Real.sqrt β : ℂ) •
    ((Real.sqrt (ricianFactor / (ricianFactor + 1)) : ℂ) • hLoS +
      (Real.sqrt (1 / (ricianFactor + 1)) : ℂ) • hNLoS)

theorem ricianChannelMatrix_def {m n : Type*} (β ricianFactor : ℝ)
    (hLoS hNLoS : Matrix m n ℂ) :
    ricianChannelMatrix β ricianFactor hLoS hNLoS =
      (Real.sqrt β : ℂ) •
        ((Real.sqrt (ricianFactor / (ricianFactor + 1)) : ℂ) • hLoS +
          (Real.sqrt (1 / (ricianFactor + 1)) : ℂ) • hNLoS) := by
  unfold ricianChannelMatrix
  rfl

/-- Passive reflection vector family `φ_l ∈ ℂ^{N_l}` for `l = 0, ..., L - 1`. -/
abbrev PhaseConfig (sys : MultiRISSystem) : Type :=
  ∀ l : Fin sys.numRIS, Fin (sys.numElements l) → ℂ

/-- Active transmit beamforming vector family `w_k ∈ ℂ^M` for `k = 0, ..., K - 1`. -/
abbrev BeamformingConfig (sys : MultiRISSystem) : Type :=
  Fin sys.numUsers → EuclideanSpace ℂ (Fin sys.numAntennas)

/-- Unit-modulus constraint `|φ_{l,n}| = 1` for all RISs `l` and elements `n`. -/
def IsUnitModulusPhase (sys : MultiRISSystem) (φ : PhaseConfig sys) : Prop :=
  ∀ (l : Fin sys.numRIS) (n : Fin (sys.numElements l)), ‖φ l n‖ = 1

theorem isUnitModulusPhase_def (sys : MultiRISSystem) (φ : PhaseConfig sys) :
    IsUnitModulusPhase sys φ =
      ∀ (l : Fin sys.numRIS) (n : Fin (sys.numElements l)), ‖φ l n‖ = 1 := by
  unfold IsUnitModulusPhase
  rfl

/-- Base-station transmit power constraint `∑_{k=1}^K ‖w_k‖² ≤ P_T`. -/
def IsPowerFeasible (sys : MultiRISSystem) (W : BeamformingConfig sys) : Prop :=
  ∑ k : Fin sys.numUsers, ‖W k‖ ^ 2 ≤ sys.maxPower

theorem isPowerFeasible_def (sys : MultiRISSystem) (W : BeamformingConfig sys) :
    IsPowerFeasible sys W = (∑ k : Fin sys.numUsers, ‖W k‖ ^ 2 ≤ sys.maxPower) := by
  unfold IsPowerFeasible
  rfl

/-- Diagonal reflection coefficient matrix `Φ_l = diag(φ_l) ∈ ℂ^{N_l × N_l}`. -/
def reflectionMatrix (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (l : Fin sys.numRIS) : Matrix (Fin (sys.numElements l)) (Fin (sys.numElements l)) ℂ :=
  Matrix.diagonal (φ l)

theorem reflectionMatrix_def (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (l : Fin sys.numRIS) :
    reflectionMatrix sys φ l = Matrix.diagonal (φ l) := by
  unfold reflectionMatrix
  rfl

@[simp]
theorem reflectionMatrix_apply (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (l : Fin sys.numRIS) (i j : Fin (sys.numElements l)) :
    reflectionMatrix sys φ l i j = if i = j then φ l i else 0 := by
  simp [reflectionMatrix, Matrix.diagonal_apply]

/-- Recursive multi-hop prefix matrix from the BS through RISs `0, ..., l`:
`P_0(φ) = Φ_0 G₁` and `P_{l+1}(φ) = Φ_{l+1} H_{l,l+1} P_l(φ)`. -/
def hopChainMatrix (sys : MultiRISSystem) (φ : PhaseConfig sys) :
    ∀ (l : ℕ) (hl : l < sys.numRIS),
      Matrix (Fin (sys.numElements ⟨l, hl⟩)) (Fin sys.numAntennas) ℂ
  | 0, hl => reflectionMatrix sys φ ⟨0, hl⟩ * sys.bsToFirstRIS
  | l + 1, hl =>
      reflectionMatrix sys φ ⟨l + 1, hl⟩ *
        (sys.interRIS l hl * hopChainMatrix sys φ l (Nat.lt_of_succ_lt hl))

@[simp]
theorem hopChainMatrix_zero (sys : MultiRISSystem) (φ : PhaseConfig sys) (hl : 0 < sys.numRIS) :
    hopChainMatrix sys φ 0 hl = reflectionMatrix sys φ ⟨0, hl⟩ * sys.bsToFirstRIS := by
  unfold hopChainMatrix
  rfl

@[simp]
theorem hopChainMatrix_succ (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (l : ℕ) (hl : l + 1 < sys.numRIS) :
    hopChainMatrix sys φ (l + 1) hl =
      reflectionMatrix sys φ ⟨l + 1, hl⟩ *
        (sys.interRIS l hl * hopChainMatrix sys φ l (Nat.lt_of_succ_lt hl)) := by
  conv_lhs => unfold hopChainMatrix

/-- Equivalent downlink channel row vector `h_k^H ∈ ℂ^{1 × M}` from the BS to user `k` across all
single- and multi-hop reflection paths:
`h_k^H = ∑_{l=0}^{L-1} g_{l,k} P_l(φ)`. -/
def equivChannelRow (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) : Fin sys.numAntennas → ℂ :=
  ∑ l : Fin sys.numRIS, Matrix.vecMul (sys.risToUser l k) (hopChainMatrix sys φ l.1 l.2)

theorem equivChannelRow_def (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) :
    equivChannelRow sys φ k =
      ∑ l : Fin sys.numRIS, Matrix.vecMul (sys.risToUser l k) (hopChainMatrix sys φ l.1 l.2) := by
  unfold equivChannelRow
  rfl

/-- Equivalent downlink channel column vector `h_k = (h_k^H)^H ∈ ℂ^{M × 1}`. -/
def equivChannelVec (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) : Fin sys.numAntennas → ℂ :=
  star (equivChannelRow sys φ k)

theorem equivChannelVec_def (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) :
    equivChannelVec sys φ k = star (equivChannelRow sys φ k) := by
  unfold equivChannelVec
  rfl

@[simp]
theorem equivChannelVec_apply (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) (m : Fin sys.numAntennas) :
    equivChannelVec sys φ k m = star (equivChannelRow sys φ k m) := by
  unfold equivChannelVec
  rfl

/-- Explicit split of `h_k^H` into the single-reflection term `g_{1,k} Φ₁ G₁` plus the sum of
multi-hop terms for `l ≥ 2`. -/
theorem equivChannelRow_eq_single_add_multi (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) :
    equivChannelRow sys φ k =
      Matrix.vecMul (sys.risToUser ⟨0, sys.hRIS⟩ k)
        (reflectionMatrix sys φ ⟨0, sys.hRIS⟩ * sys.bsToFirstRIS) +
      ∑ l ∈ Finset.univ.erase ⟨0, sys.hRIS⟩,
        Matrix.vecMul (sys.risToUser l k) (hopChainMatrix sys φ l.1 l.2) := by
  rw [equivChannelRow_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, sys.hRIS⟩),
    hopChainMatrix_zero]

private lemma norm_reflectionMatrix_mul_apply_le (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (hφ : IsUnitModulusPhase sys φ) (l : Fin sys.numRIS) {n : ℕ}
    (A : Matrix (Fin (sys.numElements l)) (Fin n) ℂ)
    (i : Fin (sys.numElements l)) (j : Fin n) :
    ‖(reflectionMatrix sys φ l * A) i j‖ ≤ ‖A i j‖ := by
  have hmul : (reflectionMatrix sys φ l * A) i j = φ l i * A i j := by
    simp [Matrix.mul_apply, reflectionMatrix_apply]
  rw [hmul, norm_mul, hφ l i, one_mul]

private lemma exists_hopChainMatrix_entry_bound (sys : MultiRISSystem) :
    ∀ (l : ℕ) (hl : l < sys.numRIS), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (φ : PhaseConfig sys), IsUnitModulusPhase sys φ →
        ∀ (i : Fin (sys.numElements ⟨l, hl⟩)) (j : Fin sys.numAntennas),
          ‖hopChainMatrix sys φ l hl i j‖ ≤ C
  | 0, hl => by
      let C₀ : ℝ :=
        ∑ p : Fin (sys.numElements ⟨0, hl⟩) × Fin sys.numAntennas, ‖sys.bsToFirstRIS p.1 p.2‖
      refine ⟨C₀, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun φ hφ i j ↦ ?_⟩
      rw [hopChainMatrix_zero]
      refine le_trans (norm_reflectionMatrix_mul_apply_le sys φ hφ ⟨0, hl⟩ sys.bsToFirstRIS i j) ?_
      exact Finset.single_le_sum (f := fun p : Fin (sys.numElements ⟨0, hl⟩) × Fin sys.numAntennas ↦
        ‖sys.bsToFirstRIS p.1 p.2‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (i, j))
  | l + 1, hl => by
      obtain ⟨Cₗ, hCₗ_nonneg, hCₗ⟩ := exists_hopChainMatrix_entry_bound sys l (Nat.lt_of_succ_lt hl)
      let H := sys.interRIS l hl
      let CH : ℝ :=
        ∑ p : Fin (sys.numElements ⟨l + 1, hl⟩) × Fin (sys.numElements ⟨l, Nat.lt_of_succ_lt hl⟩),
          ‖H p.1 p.2‖
      refine ⟨CH * Cₗ, mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hCₗ_nonneg,
        fun φ hφ i j ↦ ?_⟩
      rw [hopChainMatrix_succ]
      refine le_trans (norm_reflectionMatrix_mul_apply_le sys φ hφ ⟨l + 1, hl⟩
        (H * hopChainMatrix sys φ l (Nat.lt_of_succ_lt hl)) i j) ?_
      rw [Matrix.mul_apply]
      calc
        ‖∑ r, H i r * hopChainMatrix sys φ l (Nat.lt_of_succ_lt hl) r j‖
          ≤ ∑ r, ‖H i r * hopChainMatrix sys φ l (Nat.lt_of_succ_lt hl) r j‖ := norm_sum_le _ _
        _ ≤ ∑ r, ‖H i r‖ * Cₗ := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hCₗ φ hφ r j) (norm_nonneg _)
        _ = (∑ r, ‖H i r‖) * Cₗ := (Finset.sum_mul _ _ _).symm
        _ ≤ CH * Cₗ := by
            refine mul_le_mul_of_nonneg_right ?_ hCₗ_nonneg
            have hprod : CH = ∑ r₁, ∑ r₂, ‖H r₁ r₂‖ := by
              dsimp [CH]
              exact Fintype.sum_prod_type fun p ↦ ‖H p.1 p.2‖
            rw [hprod]
            exact Finset.single_le_sum (f := fun r₁ ↦ ∑ r₂, ‖H r₁ r₂‖)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)

/-- Uniform squared-norm bound for `h_k^H(φ)` across all unit-modulus phase configurations `φ`. -/
theorem exists_equivChannelRow_norm_bound (sys : MultiRISSystem) :
    ∃ B : Fin sys.numUsers → ℝ, (∀ k, 0 ≤ B k) ∧
      ∀ (φ : PhaseConfig sys), IsUnitModulusPhase sys φ →
        ∀ k : Fin sys.numUsers,
          ∑ m : Fin sys.numAntennas, ‖equivChannelRow sys φ k m‖ ^ 2 ≤ B k := by
  choose C hC_nonneg hC using fun l : Fin sys.numRIS ↦ exists_hopChainMatrix_entry_bound sys l.1 l.2
  let A : Fin sys.numUsers → ℝ := fun k ↦
    ∑ l : Fin sys.numRIS, (∑ i : Fin (sys.numElements l), ‖sys.risToUser l k i‖) * C l
  refine ⟨fun k ↦ (sys.numAntennas : ℝ) * (A k) ^ 2,
    fun k ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _), fun φ hφ k ↦ ?_⟩
  have hA_nonneg : 0 ≤ A k := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (hC_nonneg l)
  have hentry : ∀ m : Fin sys.numAntennas, ‖equivChannelRow sys φ k m‖ ≤ A k := by
    intro m
    rw [equivChannelRow_def, Finset.sum_apply]
    calc
      ‖∑ l : Fin sys.numRIS, Matrix.vecMul (sys.risToUser l k) (hopChainMatrix sys φ l.1 l.2) m‖
        ≤ ∑ l : Fin sys.numRIS,
            ‖Matrix.vecMul (sys.risToUser l k) (hopChainMatrix sys φ l.1 l.2) m‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin sys.numRIS, (∑ i, ‖sys.risToUser l k i‖) * C l := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          simp only [Matrix.vecMul, dotProduct]
          calc
            ‖∑ i, sys.risToUser l k i * hopChainMatrix sys φ l.1 l.2 i m‖
              ≤ ∑ i, ‖sys.risToUser l k i * hopChainMatrix sys φ l.1 l.2 i m‖ := norm_sum_le _ _
            _ ≤ ∑ i, ‖sys.risToUser l k i‖ * C l := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (hC l φ hφ i m) (norm_nonneg _)
            _ = (∑ i, ‖sys.risToUser l k i‖) * C l := (Finset.sum_mul _ _ _).symm
  calc
    ∑ m : Fin sys.numAntennas, ‖equivChannelRow sys φ k m‖ ^ 2
      ≤ ∑ _m : Fin sys.numAntennas, (A k) ^ 2 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hm := hentry m
        nlinarith [norm_nonneg (equivChannelRow sys φ k m)]
    _ = (sys.numAntennas : ℝ) * (A k) ^ 2 := by simp

/-- Received signal power `|h_k^H w_i|²` of user `i`'s stream at user `k`. -/
noncomputable def signalPower (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k i : Fin sys.numUsers) : ℝ :=
  ‖∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W i m‖ ^ 2

theorem signalPower_def (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k i : Fin sys.numUsers) :
    signalPower sys φ W k i =
      ‖∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W i m‖ ^ 2 := by
  unfold signalPower
  rfl

theorem signalPower_nonneg (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k i : Fin sys.numUsers) :
    0 ≤ signalPower sys φ W k i :=
  sq_nonneg _

/-- Interference-plus-noise power `∑_{i ≠ k} |h_k^H w_i|² + σ₀²` at user `k`. -/
noncomputable def interferencePlusNoise (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k : Fin sys.numUsers) : ℝ :=
  (∑ i ∈ Finset.univ.erase k, signalPower sys φ W k i) + sys.noisePower

theorem interferencePlusNoise_def (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k : Fin sys.numUsers) :
    interferencePlusNoise sys φ W k =
      (∑ i ∈ Finset.univ.erase k, signalPower sys φ W k i) + sys.noisePower := by
  unfold interferencePlusNoise
  rfl

theorem interferencePlusNoise_pos (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k : Fin sys.numUsers) :
    0 < interferencePlusNoise sys φ W k := by
  rw [interferencePlusNoise_def]
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase k, signalPower sys φ W k i :=
    Finset.sum_nonneg fun i _ ↦ signalPower_nonneg sys φ W k i
  linarith [sys.noisePower_pos]

/-- Total received signal-plus-noise power `∑_{i=1}^K |h_k^H w_i|² + σ₀²` at user `k`. -/
noncomputable def totalReceivedPowerPlusNoise (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k : Fin sys.numUsers) : ℝ :=
  (∑ i : Fin sys.numUsers, signalPower sys φ W k i) + sys.noisePower

theorem totalReceivedPowerPlusNoise_def (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k : Fin sys.numUsers) :
    totalReceivedPowerPlusNoise sys φ W k =
      (∑ i : Fin sys.numUsers, signalPower sys φ W k i) + sys.noisePower := by
  unfold totalReceivedPowerPlusNoise
  rfl

theorem totalReceivedPowerPlusNoise_eq_signal_add_interference (sys : MultiRISSystem)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) (k : Fin sys.numUsers) :
    totalReceivedPowerPlusNoise sys φ W k =
      signalPower sys φ W k k + interferencePlusNoise sys φ W k := by
  rw [totalReceivedPowerPlusNoise_def, interferencePlusNoise_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_assoc]

theorem totalReceivedPowerPlusNoise_pos (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k : Fin sys.numUsers) :
    0 < totalReceivedPowerPlusNoise sys φ W k := by
  rw [totalReceivedPowerPlusNoise_eq_signal_add_interference]
  linarith [signalPower_nonneg sys φ W k k, interferencePlusNoise_pos sys φ W k]

/-- Signal-to-interference-plus-noise ratio
`γ_k = |h_k^H w_k|² / (∑_{i ≠ k} |h_k^H w_i|² + σ₀²)`. -/
noncomputable def userSinr (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k : Fin sys.numUsers) : ℝ :=
  signalPower sys φ W k k / interferencePlusNoise sys φ W k

theorem userSinr_def (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k : Fin sys.numUsers) :
    userSinr sys φ W k = signalPower sys φ W k k / interferencePlusNoise sys φ W k := by
  unfold userSinr
  rfl

theorem userSinr_nonneg (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k : Fin sys.numUsers) :
    0 ≤ userSinr sys φ W k := by
  rw [userSinr_def]
  exact div_nonneg (signalPower_nonneg sys φ W k k) (le_of_lt (interferencePlusNoise_pos sys φ W k))

/-- Single-user interference-free SINR upper bound `γ_k^{max} = P_T ‖h_k^H‖² / σ₀²`. -/
noncomputable def maxUserSinr (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) : ℝ :=
  sys.maxPower * (∑ m : Fin sys.numAntennas, ‖equivChannelRow sys φ k m‖ ^ 2) / sys.noisePower

theorem maxUserSinr_def (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (k : Fin sys.numUsers) :
    maxUserSinr sys φ k =
      sys.maxPower * (∑ m : Fin sys.numAntennas, ‖equivChannelRow sys φ k m‖ ^ 2) /
        sys.noisePower := by
  unfold maxUserSinr
  rfl

/-- Per-user SINR satisfies `0 ≤ γ_k ≤ γ_k^{max}` whenever `∑_{k=1}^K ‖w_k‖² ≤ P_T`. -/
theorem userSinr_le_maxUserSinr (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (hW : IsPowerFeasible sys W) (k : Fin sys.numUsers) :
    userSinr sys φ W k ≤ maxUserSinr sys φ k := by
  rw [isPowerFeasible_def] at hW
  have hint_ge : sys.noisePower ≤ interferencePlusNoise sys φ W k := by
    rw [interferencePlusNoise_def]
    linarith [Finset.sum_nonneg (s := Finset.univ.erase k)
      fun i _ ↦ signalPower_nonneg sys φ W k i]
  have hcs :
      signalPower sys φ W k k ≤
        (∑ m : Fin sys.numAntennas, ‖equivChannelRow sys φ k m‖ ^ 2) *
          (∑ m : Fin sys.numAntennas, ‖W k m‖ ^ 2) := by
    rw [signalPower_def]
    calc
      ‖∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m‖ ^ 2
        ≤ (∑ m : Fin sys.numAntennas, ‖equivChannelRow sys φ k m‖ * ‖W k m‖) ^ 2 := by
          have htri :
              ‖∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m‖ ≤
                ∑ m : Fin sys.numAntennas, ‖equivChannelRow sys φ k m‖ * ‖W k m‖ := by
            calc
              ‖∑ m, equivChannelRow sys φ k m * W k m‖
                ≤ ∑ m, ‖equivChannelRow sys φ k m * W k m‖ := norm_sum_le _ _
              _ = ∑ m, ‖equivChannelRow sys φ k m‖ * ‖W k m‖ := by
                  simp only [norm_mul]
          nlinarith [norm_nonneg (∑ m, equivChannelRow sys φ k m * W k m)]
      _ ≤ (∑ m, ‖equivChannelRow sys φ k m‖ ^ 2) * (∑ m, ‖W k m‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hwk_le : ∑ m : Fin sys.numAntennas, ‖W k m‖ ^ 2 ≤ sys.maxPower := by
    have hnorm : ‖W k‖ ^ 2 = ∑ m : Fin sys.numAntennas, ‖W k m‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [← hnorm]
    exact le_trans (Finset.single_le_sum (f := fun i : Fin sys.numUsers ↦ ‖W i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)) hW
  have hsig_le :
      signalPower sys φ W k k ≤
        sys.maxPower * (∑ m : Fin sys.numAntennas, ‖equivChannelRow sys φ k m‖ ^ 2) := by
    calc
      signalPower sys φ W k k
        ≤ (∑ m, ‖equivChannelRow sys φ k m‖ ^ 2) * (∑ m, ‖W k m‖ ^ 2) := hcs
      _ ≤ (∑ m, ‖equivChannelRow sys φ k m‖ ^ 2) * sys.maxPower :=
          mul_le_mul_of_nonneg_left hwk_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = sys.maxPower * (∑ m, ‖equivChannelRow sys φ k m‖ ^ 2) := mul_comm _ _
  calc
    userSinr sys φ W k = signalPower sys φ W k k / interferencePlusNoise sys φ W k :=
      userSinr_def sys φ W k
    _ ≤ signalPower sys φ W k k / sys.noisePower :=
        div_le_div_of_nonneg_left (signalPower_nonneg sys φ W k k) sys.noisePower_pos hint_ge
    _ ≤ maxUserSinr sys φ k := by
        rw [maxUserSinr_def]
        exact div_le_div_of_nonneg_right hsig_le (le_of_lt sys.noisePower_pos)

theorem one_add_userSinr_eq (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k : Fin sys.numUsers) :
    1 + userSinr sys φ W k =
      totalReceivedPowerPlusNoise sys φ W k / interferencePlusNoise sys φ W k := by
  have hpos := ne_of_gt (interferencePlusNoise_pos sys φ W k)
  rw [userSinr_def, totalReceivedPowerPlusNoise_eq_signal_add_interference]
  field_simp [hpos]
  ring

theorem userSinr_div_one_add_userSinr_eq (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) (k : Fin sys.numUsers) :
    userSinr sys φ W k / (1 + userSinr sys φ W k) =
      signalPower sys φ W k k / totalReceivedPowerPlusNoise sys φ W k := by
  have hint := ne_of_gt (interferencePlusNoise_pos sys φ W k)
  have htot := ne_of_gt (totalReceivedPowerPlusNoise_pos sys φ W k)
  rw [one_add_userSinr_eq, userSinr_def]
  field_simp [hint, htot]

/-- Downlink sum-rate objective `f(W, φ) = ∑_{k=1}^K log(1 + γ_k)` of problem `(P1)`. -/
noncomputable def sumRateObj (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) : ℝ :=
  ∑ k : Fin sys.numUsers, Real.log (1 + userSinr sys φ W k)

theorem sumRateObj_def (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (W : BeamformingConfig sys) :
    sumRateObj sys φ W = ∑ k : Fin sys.numUsers, Real.log (1 + userSinr sys φ W k) := by
  unfold sumRateObj
  rfl

/-- Lagrangian dual transform objective
`f₂(α, W, φ) = ∑_{k=1}^K log(1 + α_k) - ∑_{k=1}^K α_k + ∑_{k=1}^K ((1 + α_k) γ_k) / (1 + γ_k)`
of problem `(P2)`. -/
noncomputable def lagrangianDualObj (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) : ℝ :=
  ∑ k : Fin sys.numUsers,
    (Real.log (1 + α k) - α k + (1 + α k) * userSinr sys φ W k / (1 + userSinr sys φ W k))

theorem lagrangianDualObj_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) :
    lagrangianDualObj sys α φ W =
      ∑ k : Fin sys.numUsers,
        (Real.log (1 + α k) - α k +
          (1 + α k) * userSinr sys φ W k / (1 + userSinr sys φ W k)) := by
  unfold lagrangianDualObj
  rfl

/-- Non-vacuity witness: a non-degenerate `L = 2`-RIS, `M = 2`-antenna, `K = 2`-user system with
strictly positive transmit power, positive noise variance, and feasible `(φ, W)` achieving strictly
positive user SINRs and sum rate. -/
theorem exists_nondegenerate_multiRISSystem :
    ∃ (sys : MultiRISSystem) (φ : PhaseConfig sys) (W : BeamformingConfig sys),
      sys.numRIS = 2 ∧ sys.numAntennas = 2 ∧ sys.numUsers = 2 ∧
      IsUnitModulusPhase sys φ ∧ IsPowerFeasible sys W ∧
      (∀ k : Fin sys.numUsers, 0 < userSinr sys φ W k) ∧ 0 < sumRateObj sys φ W := by
  let sys : MultiRISSystem := {
    numRIS := 2
    hRIS := by decide
    numAntennas := 2
    numUsers := 2
    numElements := fun _ ↦ 2
    bsToFirstRIS := 1
    interRIS := fun _ _ ↦ 1
    risToUser := fun l k i ↦ if l.1 = 0 ∧ k = i then 1 else 0
    maxPower := 2
    maxPower_nonneg := by norm_num
    noisePower := 1
    noisePower_pos := by norm_num
  }
  let φ : PhaseConfig sys := fun _ _ ↦ 1
  let W : BeamformingConfig sys := fun k ↦ WithLp.toLp 2 fun m : Fin 2 ↦ if k = m then 1 else 0
  have hch_eq : ∀ k : Fin 2,
      equivChannelRow sys φ k = fun m : Fin 2 ↦ if k = m then 1 else 0 := by
    intro k
    ext m
    fin_cases k <;> fin_cases m <;>
      simp [equivChannelRow_def, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
        Matrix.mul_apply, sys, φ]
  have hsinr_eq : ∀ k : Fin 2, userSinr sys φ W k = 1 := by
    intro k
    fin_cases k
    · simp only [userSinr_def, signalPower_def, interferencePlusNoise_def, hch_eq]
      simp [Fin.sum_univ_two, W, sys]
    · simp only [userSinr_def, signalPower_def, interferencePlusNoise_def, hch_eq]
      simp [Fin.sum_univ_two, W, sys]
  refine ⟨sys, φ, W, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [isUnitModulusPhase_def]
    intro l n
    simp [φ]
  · rw [isPowerFeasible_def]
    dsimp only [sys]
    rw [Fin.sum_univ_two]
    have h0 : ‖W 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      dsimp only [sys]
      rw [Fin.sum_univ_two]
      simp [W]
    have h1 : ‖W 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      dsimp only [sys]
      rw [Fin.sum_univ_two]
      simp [W]
    linarith
  · intro k
    have hk := hsinr_eq k
    linarith
  · rw [sumRateObj_def]
    dsimp only [sys]
    rw [Fin.sum_univ_two, hsinr_eq 0, hsinr_eq 1]
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    norm_num
    linarith

end Papers.arxiv_2209_15156
