module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiao Wu, Seungnyun Kim, Byonghyo Shim,
   "Energy-Efficient Power Control and Beamforming for Reconfigurable Intelligent Surface-Aided
   Uplink IoT Networks", arXiv:2203.09090 (v1), https://arxiv.org/abs/2203.09090. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Optimization.MatrixCompletion.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# RIS-Aided Uplink IoT System Model, Channel Reconstruction SDP, and Optimization Problems

Formalizes Section II and Section III-B–C of Wu–Kim–Shim (`arXiv:2203.09090v1`), covering:

1. **System model and effective uplink channels**: array steering vectors `bsSteeringVec`,
   `risSteeringVecX`, `risSteeringVecY`, `risSteeringVec`, Rician LoS/NLoS channel decomposition
   (`ricianMatrix`, `ricianVector`, Eq. (2)–(3)), and effective uplink channel
   `effectiveChannel` (Eq. (1)) together with `diag(θ) *ᵥ u = diag(u) *ᵥ θ`.
2. **Sampled channel estimation and low-rank matrix completion SDP**: sampling mask projector
   `samplingMaskProj`, pilot observation equations (Eq. (4)–(5)), rank minimization `P_rank` (6),
   convex nuclear-norm minimization `P_nuc` (7) using `Matrix.matrixNuclearNorm`, and exact SDP
   reformulation `P_sdp` (8) over Hermitian PSD block matrices `[[Z₁, X], [Xᴴ, Z₂]] ≽ 0`,
   proving `matrixNuclearNorm X ≤ (Z₁.trace + Z₂.trace).re / 2` and sharp attainment with
   factor-of-2 correspondence between `(7)` and `(8)`.
3. **Uplink achievable rate and optimization problem hierarchy**: achievable rate `uplinkRate`
   (Eq. (11)), channel gain quadratic form `channelGain` ($A_{j,k}$), uplink power minimization
   $\mathcal{P}_1$ (Eq. (12)), fixed-power feasibility $\mathcal{P}_2$ (Eq. (18)) and its exact
   equivalence with rate constraints (Eq. (12b) ↔ (18b)), Lagrangian `risLagrangian` (Eq. (19)),
   relaxed problem $\mathcal{P}_3$ (Eq. (20)), dual function & subgradient (Eq. (37)–(38.1)),
   fixed-beamforming LP subproblem $\mathcal{P}_4$ (Eq. (39)), and Algorithm 1 step semantics.

## Main declarations

- `bsSteeringVec`, `risSteeringVecX`, `risSteeringVecY`, `risSteeringVec`, `ricianMatrix`,
  `ricianVector`, `effectiveChannel`, `effectiveChannel_eq_diag_theta_mulVec`.
- `samplingMaskProj`, `bsPilotSignal`, `devicePilotSignal`, `samplingMatrix`,
  `matrixNuclearNorm_le_half_re_trace_of_posSemidef_fromBlocks`,
  `exists_posSemidef_fromBlocks_half_re_trace_eq_matrixNuclearNorm`,
  `matrixNuclearNorm_eq_sInf_half_re_trace_sdp`.
- `channelGain`, `uplinkSINR`, `uplinkRate`, `uplinkRate_ge_iff_channelGain`,
  `IsP1Feasible`, `IsP2Feasible`, `isP1Feasible_iff`, `risLagrangian`, `risLagrangian_apply`,
  `risLagrangian_bddBelow`, `dualFunction`, `dualSubgradient`, `IsP4Feasible`,
  `alg1_outer_monotone_of_optimal`.

## Source correspondence

- `bare_jrnl.tex`: Section II (Eqs. (1)–(12)), Section III (Algorithm 1), Section III-B
  (Eqs. (18)–(20), (37)–(39)), Section III-C (Eq. (39)).

## Formalization Notes

None for Section II; see `README.md#formalization-notes` for Section III–IV items.
-/

@[expose] public section

namespace Papers.arxiv_2203_09090

open Complex Filter Finset Matrix
open scoped ComplexConjugate Kronecker Matrix RealInnerProductSpace

noncomputable section

/-! ### 1. Planar RIS Network Model and Effective Uplink Channels (Section II-A, Eqs. (1)–(3)) -/

section SystemChannels

/-- Uniform linear array steering vector at the BS with `M` antennas and angle of arrival `ϑ`
(text following Eq. (2)): `[1, exp(-i π sin ϑ), ..., exp(-i π (M - 1) sin ϑ)]ᵀ`. -/
def bsSteeringVec (M : ℕ) (ϑ : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (-(Complex.I * (Real.pi * (m.1 : ℝ) * Real.sin ϑ)))

/-- Definition of `bsSteeringVec`. -/
theorem bsSteeringVec_def (M : ℕ) (ϑ : ℝ) :
    bsSteeringVec M ϑ =
      fun m ↦ Complex.exp (-(Complex.I * (Real.pi * (m.1 : ℝ) * Real.sin ϑ))) := rfl

@[simp]
theorem bsSteeringVec_apply (M : ℕ) (ϑ : ℝ) (m : Fin M) :
    bsSteeringVec M ϑ m =
      Complex.exp (-(Complex.I * (Real.pi * (m.1 : ℝ) * Real.sin ϑ))) := rfl

/-- Horizontal UPA steering vector at the RIS with `Nx` columns, azimuth `ψ`, elevation `φ`. -/
def risSteeringVecX (Nx : ℕ) (ψ φ : ℝ) : Fin Nx → ℂ :=
  fun nx ↦
    Complex.exp (-(Complex.I * (Real.pi * (nx.1 : ℝ) * Real.cos ψ * Real.sin φ)))

/-- Definition of `risSteeringVecX`. -/
theorem risSteeringVecX_def (Nx : ℕ) (ψ φ : ℝ) :
    risSteeringVecX Nx ψ φ = fun nx ↦
      Complex.exp (-(Complex.I * (Real.pi * (nx.1 : ℝ) * Real.cos ψ * Real.sin φ))) := rfl

@[simp]
theorem risSteeringVecX_apply (Nx : ℕ) (ψ φ : ℝ) (nx : Fin Nx) :
    risSteeringVecX Nx ψ φ nx =
      Complex.exp (-(Complex.I * (Real.pi * (nx.1 : ℝ) * Real.cos ψ * Real.sin φ))) := rfl

/-- Vertical UPA steering vector at the RIS with `Ny` rows, azimuth `ψ`, elevation `φ`. -/
def risSteeringVecY (Ny : ℕ) (ψ φ : ℝ) : Fin Ny → ℂ :=
  fun ny ↦
    Complex.exp (-(Complex.I * (Real.pi * (ny.1 : ℝ) * Real.sin ψ * Real.sin φ)))

/-- Definition of `risSteeringVecY`. -/
theorem risSteeringVecY_def (Ny : ℕ) (ψ φ : ℝ) :
    risSteeringVecY Ny ψ φ = fun ny ↦
      Complex.exp (-(Complex.I * (Real.pi * (ny.1 : ℝ) * Real.sin ψ * Real.sin φ))) := rfl

@[simp]
theorem risSteeringVecY_apply (Ny : ℕ) (ψ φ : ℝ) (ny : Fin Ny) :
    risSteeringVecY Ny ψ φ ny =
      Complex.exp (-(Complex.I * (Real.pi * (ny.1 : ℝ) * Real.sin ψ * Real.sin φ))) := rfl

/-- Planar RIS array steering vector `a_RIS(ψ, φ) = a_{RIS,x}(ψ, φ) ⊗ a_{RIS,y}(ψ, φ)`
on `Fin Nx × Fin Ny`. -/
def risSteeringVec (Nx Ny : ℕ) (ψ φ : ℝ) : Fin Nx × Fin Ny → ℂ :=
  fun p ↦ risSteeringVecX Nx ψ φ p.1 * risSteeringVecY Ny ψ φ p.2

/-- Definition of `risSteeringVec`. -/
theorem risSteeringVec_def (Nx Ny : ℕ) (ψ φ : ℝ) :
    risSteeringVec Nx Ny ψ φ =
      fun p ↦ risSteeringVecX Nx ψ φ p.1 * risSteeringVecY Ny ψ φ p.2 := rfl

@[simp]
theorem risSteeringVec_apply (Nx Ny : ℕ) (ψ φ : ℝ) (p : Fin Nx × Fin Ny) :
    risSteeringVec Nx Ny ψ φ p =
      risSteeringVecX Nx ψ φ p.1 * risSteeringVecY Ny ψ φ p.2 := rfl

/-- Each entry of `bsSteeringVec` has unit modulus (`‖·‖ = 1`). -/
theorem norm_bsSteeringVec_apply (M : ℕ) (ϑ : ℝ) (m : Fin M) :
    ‖bsSteeringVec M ϑ m‖ = 1 := by
  rw [bsSteeringVec_apply]
  have heq : -(Complex.I * (Real.pi * (m.1 : ℝ) * Real.sin ϑ)) =
      ((-(Real.pi * (m.1 : ℝ) * Real.sin ϑ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-- Each entry of `risSteeringVec` has unit modulus (`‖·‖ = 1`). -/
theorem norm_risSteeringVec_apply (Nx Ny : ℕ) (ψ φ : ℝ) (p : Fin Nx × Fin Ny) :
    ‖risSteeringVec Nx Ny ψ φ p‖ = 1 := by
  rw [risSteeringVec_apply, norm_mul, risSteeringVecX_apply, risSteeringVecY_apply]
  have hx : -(Complex.I * (Real.pi * (p.1.1 : ℝ) * Real.cos ψ * Real.sin φ)) =
      ((-(Real.pi * (p.1.1 : ℝ) * Real.cos ψ * Real.sin φ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hy : -(Complex.I * (Real.pi * (p.2.1 : ℝ) * Real.sin ψ * Real.sin φ)) =
      ((-(Real.pi * (p.2.1 : ℝ) * Real.sin ψ * Real.sin φ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hx, hy, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The LoS RIS-to-BS matrix `a_BS(ϑ) * a_RIS(ψ, φ)ᴴ` (text after Eq. (2)). -/
def losChannelMatrix (M Nx Ny : ℕ) (ϑ ψ φ : ℝ) :
    Matrix (Fin M) (Fin Nx × Fin Ny) ℂ :=
  Matrix.vecMulVec (bsSteeringVec M ϑ) (star (risSteeringVec Nx Ny ψ φ))

/-- Definition of `losChannelMatrix`. -/
theorem losChannelMatrix_def (M Nx Ny : ℕ) (ϑ ψ φ : ℝ) :
    losChannelMatrix M Nx Ny ϑ ψ φ =
      Matrix.vecMulVec (bsSteeringVec M ϑ) (star (risSteeringVec Nx Ny ψ φ)) := rfl

@[simp]
theorem losChannelMatrix_apply (M Nx Ny : ℕ) (ϑ ψ φ : ℝ)
    (m : Fin M) (p : Fin Nx × Fin Ny) :
    losChannelMatrix M Nx Ny ϑ ψ φ m p =
      bsSteeringVec M ϑ m * starRingEnd ℂ (risSteeringVec Nx Ny ψ φ p) := rfl

/-- Rician fading matrix model for `G` (Eq. (2)):
`√β * (√(κ/(κ+1)) • G_LoS + √(1/(κ+1)) • G_NLoS)`. -/
def ricianMatrix {m n : Type*} (β κ : ℝ) (gLoS gNLoS : Matrix m n ℂ) : Matrix m n ℂ :=
  (Real.sqrt β : ℂ) •
    ((Real.sqrt (κ / (κ + 1)) : ℂ) • gLoS + (Real.sqrt (1 / (κ + 1)) : ℂ) • gNLoS)

/-- Definition of `ricianMatrix`. -/
theorem ricianMatrix_def {m n : Type*} (β κ : ℝ) (gLoS gNLoS : Matrix m n ℂ) :
    ricianMatrix β κ gLoS gNLoS =
      (Real.sqrt β : ℂ) •
        ((Real.sqrt (κ / (κ + 1)) : ℂ) • gLoS + (Real.sqrt (1 / (κ + 1)) : ℂ) • gNLoS) := rfl

@[simp]
theorem ricianMatrix_apply {m n : Type*} (β κ : ℝ) (gLoS gNLoS : Matrix m n ℂ)
    (i : m) (j : n) :
    ricianMatrix β κ gLoS gNLoS i j =
      (Real.sqrt β : ℂ) *
        ((Real.sqrt (κ / (κ + 1)) : ℂ) * gLoS i j +
          (Real.sqrt (1 / (κ + 1)) : ℂ) * gNLoS i j) := rfl

/-- Rician fading vector model for `u_k` and `d_k` (Eq. (3)). -/
def ricianVector {n : Type*} (β κ : ℝ) (uLoS uNLoS : n → ℂ) : n → ℂ :=
  fun i ↦
    (Real.sqrt β : ℂ) *
      ((Real.sqrt (κ / (κ + 1)) : ℂ) * uLoS i + (Real.sqrt (1 / (κ + 1)) : ℂ) * uNLoS i)

/-- Definition of `ricianVector`. -/
theorem ricianVector_def {n : Type*} (β κ : ℝ) (uLoS uNLoS : n → ℂ) :
    ricianVector β κ uLoS uNLoS = fun i ↦
      (Real.sqrt β : ℂ) *
        ((Real.sqrt (κ / (κ + 1)) : ℂ) * uLoS i + (Real.sqrt (1 / (κ + 1)) : ℂ) * uNLoS i) :=
  rfl

@[simp]
theorem ricianVector_apply {n : Type*} (β κ : ℝ) (uLoS uNLoS : n → ℂ) (i : n) :
    ricianVector β κ uLoS uNLoS i =
      (Real.sqrt β : ℂ) *
        ((Real.sqrt (κ / (κ + 1)) : ℂ) * uLoS i + (Real.sqrt (1 / (κ + 1)) : ℂ) * uNLoS i) :=
  rfl

/-- Effective cascaded uplink channel `h_k = d_k + G *ᵥ (diagonal u_k *ᵥ θ)` (Eq. (1)).
We write `H_k := Matrix.diagonal u_k` directly. -/
def effectiveChannel {M N : Type*} [Fintype N] [DecidableEq N]
    (d : M → ℂ) (G : Matrix M N ℂ) (u θ : N → ℂ) : M → ℂ :=
  d + G *ᵥ (Matrix.diagonal u *ᵥ θ)

/-- Definition of `effectiveChannel`. -/
theorem effectiveChannel_def {M N : Type*} [Fintype N] [DecidableEq N]
    (d : M → ℂ) (G : Matrix M N ℂ) (u θ : N → ℂ) :
    effectiveChannel d G u θ = d + G *ᵥ (Matrix.diagonal u *ᵥ θ) := rfl

@[simp]
theorem effectiveChannel_apply {M N : Type*} [Fintype N] [DecidableEq N]
    (d : M → ℂ) (G : Matrix M N ℂ) (u θ : N → ℂ) (m : M) :
    effectiveChannel d G u θ m = d m + ∑ n : N, G m n * (u n * θ n) := by
  simp only [effectiveChannel, Pi.add_apply, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change G m n * (Matrix.diagonal u *ᵥ θ) n = G m n * (u n * θ n)
  rw [Matrix.mulVec_diagonal]

/-- Algebraic identity in Eq. (1): `d + G *ᵥ (diag(θ) *ᵥ u) = d + G *ᵥ (diag(u) *ᵥ θ)`. -/
theorem effectiveChannel_eq_diag_theta_mulVec {M N : Type*} [Fintype N] [DecidableEq N]
    (d : M → ℂ) (G : Matrix M N ℂ) (u θ : N → ℂ) :
    d + G *ᵥ (Matrix.diagonal θ *ᵥ u) = effectiveChannel d G u θ := by
  ext m
  simp only [Pi.add_apply, effectiveChannel_apply, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change G m n * (Matrix.diagonal θ *ᵥ u) n = G m n * (u n * θ n)
  rw [Matrix.mulVec_diagonal]
  ring

/-- The RIS phase-shift vector `θ = [μ₁ θ₁, ..., μ_N θ_N]` parameterized by reflection amplitudes
`μ` and phases `φ` (text after Eq. (1)). -/
def phaseShiftVec {N : Type*} (μ : N → ℝ) (φ : N → ℝ) : N → ℂ :=
  fun n ↦ (μ n : ℂ) * Complex.exp (Complex.I * (φ n : ℂ))

/-- Definition of `phaseShiftVec`. -/
theorem phaseShiftVec_def {N : Type*} (μ : N → ℝ) (φ : N → ℝ) :
    phaseShiftVec μ φ = fun n ↦ (μ n : ℂ) * Complex.exp (Complex.I * (φ n : ℂ)) := rfl

@[simp]
theorem phaseShiftVec_apply {N : Type*} (μ : N → ℝ) (φ : N → ℝ) (n : N) :
    phaseShiftVec μ φ n = (μ n : ℂ) * Complex.exp (Complex.I * (φ n : ℂ)) := rfl

/-- When an RIS element operates in reflecting mode (`μ n = 1`), `‖phaseShiftVec μ φ n‖ = 1`. -/
theorem norm_phaseShiftVec_of_eq_one {N : Type*} {μ : N → ℝ} {φ : N → ℝ} {n : N}
    (hμ : μ n = 1) : ‖phaseShiftVec μ φ n‖ = 1 := by
  rw [phaseShiftVec_apply, hμ, Complex.ofReal_one, one_mul, mul_comm,
    Complex.norm_exp_ofReal_mul_I]

end SystemChannels

/-! ### 2. Sampled Channel Estimation and Complex Nuclear-Norm SDP (Section II-B, Eqs. (4)–(8)) -/

section ChannelEstimationSDP

open scoped ComplexOrder Matrix.Norms.L2Operator

/-- Sampling projection `P_Ω(A)` setting entries outside `Ω` to `0` (footnote after Eq. (5)). -/
def samplingMaskProj {I J α : Type*} [Zero α] (Ω : Set (I × J)) [DecidablePred (· ∈ Ω)]
    (A : Matrix I J α) : Matrix I J α :=
  Matrix.of fun i j ↦ if (i, j) ∈ Ω then A i j else 0

/-- Definition of `samplingMaskProj`. -/
theorem samplingMaskProj_def {I J α : Type*} [Zero α] (Ω : Set (I × J))
    [DecidablePred (· ∈ Ω)] (A : Matrix I J α) :
    samplingMaskProj Ω A = Matrix.of fun i j ↦ if (i, j) ∈ Ω then A i j else 0 := rfl

@[simp]
theorem samplingMaskProj_apply {I J α : Type*} [Zero α] (Ω : Set (I × J))
    [DecidablePred (· ∈ Ω)] (A : Matrix I J α) (i : I) (j : J) :
    samplingMaskProj Ω A i j = if (i, j) ∈ Ω then A i j else 0 := rfl

/-- Two matrices have the same projection under `P_Ω` iff they agree on `Ω`. -/
theorem samplingMaskProj_eq_iff_agreesOnMask {I J α : Type*} [Zero α] (Ω : Set (I × J))
    [DecidablePred (· ∈ Ω)] (X A : Matrix I J α) :
    samplingMaskProj Ω X = samplingMaskProj Ω A ↔ Matrix.AgreesOnMask Ω X A := by
  constructor
  · intro h i j hij
    have he := congrFun (congrFun h i) j
    simpa [hij] using he
  · intro h
    ext i j
    by_cases hij : (i, j) ∈ Ω
    · simp [hij, h i j hij]
    · simp [hij]

/-- Sampled pilot observation from the `m`-th BS antenna (Eq. (4)). -/
def bsPilotSignal {I J : Type*} (Ω : Set (I × J)) [DecidablePred (· ∈ Ω)]
    (xBS : ℂ) (G_m N_m : Matrix I J ℂ) : Matrix I J ℂ :=
  starRingEnd ℂ xBS • samplingMaskProj Ω G_m + N_m

/-- Definition of `bsPilotSignal`. -/
theorem bsPilotSignal_def {I J : Type*} (Ω : Set (I × J)) [DecidablePred (· ∈ Ω)]
    (xBS : ℂ) (G_m N_m : Matrix I J ℂ) :
    bsPilotSignal Ω xBS G_m N_m = starRingEnd ℂ xBS • samplingMaskProj Ω G_m + N_m := rfl

/-- Sampled pilot observation from the `k`-th IoT device (Eq. (5)). -/
def devicePilotSignal {I J : Type*} (Ω : Set (I × J)) [DecidablePred (· ∈ Ω)]
    (xD : ℂ) (U_k N_k : Matrix I J ℂ) : Matrix I J ℂ :=
  xD • samplingMaskProj Ω U_k + N_k

/-- Definition of `devicePilotSignal`. -/
theorem devicePilotSignal_def {I J : Type*} (Ω : Set (I × J)) [DecidablePred (· ∈ Ω)]
    (xD : ℂ) (U_k N_k : Matrix I J ℂ) :
    devicePilotSignal Ω xD U_k N_k = xD • samplingMaskProj Ω U_k + N_k := rfl

/-- Linear sampling matrix `A_{x,y} = e_x e_{y + Nx}ᵀ` in the block index space `I ⊕ J`
(text following Eq. (8)). -/
def samplingMatrix {I J : Type*} [DecidableEq I] [DecidableEq J] (x : I) (y : J) :
    Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  Matrix.single (Sum.inl x) (Sum.inr y) (1 : ℂ)

/-- Definition of `samplingMatrix`. -/
theorem samplingMatrix_def {I J : Type*} [DecidableEq I] [DecidableEq J] (x : I) (y : J) :
    samplingMatrix x y = Matrix.single (Sum.inl x) (Sum.inr y) (1 : ℂ) := rfl

/-- Trace pairing `tr(A_{x,y}ᴴ * Z)` extracts the `(x, y)` entry `X x y` of the off-diagonal
block of `Z = fromBlocks Z₁ X Xᴴ Z₂` (Eq. (8b)). -/
theorem trace_conjTranspose_samplingMatrix_mul_fromBlocks
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (Z₁ : Matrix I I ℂ) (X : Matrix I J ℂ) (Y : Matrix J I ℂ) (Z₂ : Matrix J J ℂ)
    (x : I) (y : J) :
    ((samplingMatrix x y)ᴴ * Matrix.fromBlocks Z₁ X Y Z₂).trace = X x y := by
  classical
  have hsingle : (samplingMatrix x y)ᴴ = Matrix.single (Sum.inr y) (Sum.inl x) (1 : ℂ) := by
    ext a b
    simp [samplingMatrix, Matrix.single_apply, eq_comm, and_comm]
  rw [hsingle, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single (Sum.inr y)]
  · rw [Finset.sum_eq_single (Sum.inl x)]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [ha.symm]
  · simp

private lemma dotProduct_star_self_nonneg {κ : Type*} [Fintype κ] (z : κ → ℂ) :
    0 ≤ (star z ⬝ᵥ z).re := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma dotProduct_star_self_im {κ : Type*} [Fintype κ] (z : κ → ℂ) :
    (star z ⬝ᵥ z).im = 0 := by
  simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_im, Finset.sum_const_zero]

private lemma complex_block_psd_nonneg_of_norm_le_one
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {G : Matrix I J ℂ} (hG : ‖G‖ ≤ 1) :
    (Matrix.fromBlocks (1 : Matrix I I ℂ) (-G) (-G)ᴴ (1 : Matrix J J ℂ)).PosSemidef := by
  have hquad (x : I → ℂ) (y : J → ℂ) :
      star (Sum.elim x y) ⬝ᵥ
        Matrix.fromBlocks (1 : Matrix I I ℂ) (-G) (-G)ᴴ (1 : Matrix J J ℂ) *ᵥ Sum.elim x y =
      ((star (x - G *ᵥ y) ⬝ᵥ (x - G *ᵥ y)) +
        (star y ⬝ᵥ y - star (G *ᵥ y) ⬝ᵥ (G *ᵥ y))) := by
    rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.star_apply,
      Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, Matrix.neg_mulVec, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcross : ∑ j : J, star (y j) * ((-G)ᴴ *ᵥ x) j =
        -(∑ i : I, star ((G *ᵥ y) i) * x i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.neg_apply,
        neg_mul, Finset.sum_neg_distrib, star_neg, mul_neg, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [Complex.star_def, map_sum, map_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hcross]
    have hL1 : ∑ i : I, star (x i) * (-(G *ᵥ y)) i = -(∑ i : I, star (x i) * (G *ᵥ y) i) := by
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    have hR1 : ∑ i : I, star (x i - (G *ᵥ y) i) * x i =
        ∑ i : I, star (x i) * x i - ∑ i : I, star ((G *ᵥ y) i) * x i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_sub, sub_mul]
    have hR2 : ∑ i : I, star (x i - (G *ᵥ y) i) * (G *ᵥ y) i =
        ∑ i : I, star (x i) * (G *ᵥ y) i - ∑ i : I, star ((G *ᵥ y) i) * (G *ᵥ y) i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_sub, sub_mul]
    rw [hL1, hR1, hR2]
    ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext (i | i) (j | j) <;> simp [Matrix.one_apply, eq_comm], fun w ↦ ?_⟩
  rw [← Sum.elim_comp_inl_inr w, hquad]
  have h1 : 0 ≤ (star (w ∘ Sum.inl - G *ᵥ (w ∘ Sum.inr)) ⬝ᵥ
      (w ∘ Sum.inl - G *ᵥ (w ∘ Sum.inr))).re := dotProduct_star_self_nonneg _
  have h2 : 0 ≤ (star (w ∘ Sum.inr) ⬝ᵥ (w ∘ Sum.inr) -
      star (G *ᵥ (w ∘ Sum.inr)) ⬝ᵥ (G *ᵥ (w ∘ Sum.inr))).re := by
    set y := w ∘ Sum.inr
    have hvy : ‖G.toEuclideanLin (WithLp.toLp 2 y)‖ ≤ ‖WithLp.toLp 2 y‖ := by
      rw [Matrix.toLpLin_apply]
      simpa [Matrix.toLpLin_apply] using
        (G.l2_opNorm_mulVec (WithLp.toLp 2 y)).trans
          (mul_le_of_le_one_left (norm_nonneg _) hG)
    have hsq : ‖G.toEuclideanLin (WithLp.toLp 2 y)‖ ^ 2 ≤ ‖WithLp.toLp 2 y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hvy 2
    have hnormI : ‖G.toEuclideanLin (WithLp.toLp 2 y)‖ ^ 2 =
        (star (G *ᵥ y) ⬝ᵥ (G *ᵥ y)).re := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Matrix.toLpLin_apply, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hnormJ : ‖WithLp.toLp 2 y‖ ^ 2 = (star y ⬝ᵥ y).re := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.sub_re, sub_nonneg, ← hnormI, ← hnormJ]
    exact hsq
  rw [Complex.nonneg_iff]
  refine ⟨by rw [Complex.add_re]; exact add_nonneg h1 h2, ?_⟩
  rw [Complex.add_im, Complex.sub_im, dotProduct_star_self_im, dotProduct_star_self_im,
    dotProduct_star_self_im, sub_zero, add_zero]

private lemma exists_complex_polar_factor_trace_eq
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (X : Matrix I J ℂ) :
    ∃ G : Matrix I J ℂ, ‖G‖ ≤ 1 ∧ (Gᴴ * X).trace = (Matrix.matrixNuclearNorm X : ℂ) := by
  classical
  let d := Module.finrank ℂ (EuclideanSpace ℂ J)
  let T := X.toEuclideanLin
  let v := T.rightSingularBasis
  let u := T.leftSingularVector
  let Glin : EuclideanSpace ℂ J →ₗ[ℂ] EuclideanSpace ℂ I :=
    ∑ i : Fin d, (LinearMap.toSpanSingleton ℂ (EuclideanSpace ℂ I) (u i)).comp
      (innerSL ℂ (v i)).toLinearMap
  have hGlin_apply (x : EuclideanSpace ℂ J) :
      Glin x = ∑ i : Fin d, inner ℂ (v i) x • u i := by
    simp [Glin, LinearMap.sum_apply]
  let G : Matrix I J ℂ := (Matrix.toLin (EuclideanSpace.basisFun J ℂ).toBasis
    (EuclideanSpace.basisFun I ℂ).toBasis).symm Glin
  have hGeuc : G.toEuclideanLin = Glin := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact LinearEquiv.apply_symm_apply _ Glin
  have hnorm_G : ‖G‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    change ‖G.toEuclideanLin x‖ ≤ ‖x‖
    rw [hGeuc, hGlin_apply]
    have him_eq : ∀ i j : Fin d, i ≠ j →
        inner ℂ (inner ℂ (v i) x • u i) (inner ℂ (v j) x • u j) = 0 := by
      intro i j hij
      rw [inner_smul_left, inner_smul_right, T.inner_leftSingularVector i j]
      simp [hij]
    have hsq_u : ‖∑ i : Fin d, inner ℂ (v i) x • u i‖ ^ 2 =
        ∑ i : Fin d, ‖inner ℂ (v i) x • u i‖ ^ 2 := by
      rw [← Complex.ofReal_inj]
      have hLHS : ((‖∑ i : Fin d, inner ℂ (v i) x • u i‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (∑ i : Fin d, inner ℂ (v i) x • u i)
            (∑ j : Fin d, inner ℂ (v j) x • u j) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      have hRHS (i : Fin d) : ((‖inner ℂ (v i) x • u i‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (inner ℂ (v i) x • u i) (inner ℂ (v i) x • u i) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [hLHS, Complex.ofReal_sum]
      simp_rw [hRHS]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      exact Finset.sum_eq_single i (fun j _ hj ↦ him_eq i j hj.symm) (by simp)
    have hparseval : ∑ i : Fin d, ‖inner ℂ (v i) x‖ ^ 2 = ‖x‖ ^ 2 := by
      simpa only [← inner_self_eq_norm_sq_to_K] using
        OrthonormalBasis.sum_sq_norm_inner_right v x
    have hle_sum : ∑ i : Fin d, ‖inner ℂ (v i) x • u i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← hparseval]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, mul_pow]
      refine mul_le_of_le_one_right (sq_nonneg _) ?_
      by_cases hσ0 : T.singularValues i = 0
      · have hu0 : u i = 0 := T.leftSingularVector_eq_zero_iff.mpr hσ0
        simp [hu0]
      · have hnorm_one : ‖u i‖ ^ 2 = 1 := by
          rw [← Complex.ofReal_inj]
          have h1 : ((‖u i‖ ^ 2 : ℝ) : ℂ) = inner ℂ (u i) (u i) := by
            rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
          rw [h1]
          have hii := T.inner_leftSingularVector i i
          simp only [hσ0, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hii
          simpa [u] using hii
        exact hnorm_one.le
    exact le_of_sq_le_sq (by linarith [hsq_u]) (norm_nonneg x)
  refine ⟨G, hnorm_G, ?_⟩
  have htr : (Gᴴ * X).trace = LinearMap.trace ℂ (EuclideanSpace ℂ J)
      (LinearMap.adjoint G.toEuclideanLin ∘ₗ T) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      show Matrix.toEuclideanLin Gᴴ ∘ₗ T = Matrix.toEuclideanLin (Gᴴ * X) from
        (Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) Gᴴ X).symm,
      Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.trace_toLin_eq (Gᴴ * X) (EuclideanSpace.basisFun J ℂ).toBasis).symm
  rw [htr, LinearMap.trace_eq_sum_inner _ v]
  have hterm (i : Fin d) :
      inner ℂ (v i) ((LinearMap.adjoint G.toEuclideanLin ∘ₗ T) (v i)) =
        (T.singularValues i : ℂ) := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, hGeuc, hGlin_apply,
      T.apply_rightSingularBasis, inner_smul_right]
    have hv_ite := orthonormal_iff_ite.mp v.orthonormal
    have hsum : ∑ j : Fin d, inner ℂ (v j) (v i) • u j = u i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hv_ite j i, hj]
      · simp
    rw [hsum]
    by_cases hσ0 : T.singularValues i = 0
    · simp [hσ0]
    · have hu_sq : inner ℂ (u i) (u i) = 1 := by
        simpa [u, hσ0] using T.inner_leftSingularVector i i
      change (T.singularValues i : ℂ) * inner ℂ (u i) (u i) = (T.singularValues i : ℂ)
      rw [hu_sq, mul_one]
  simp_rw [hterm]
  rw [Matrix.matrixNuclearNorm_def]
  push_cast
  exact Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun i ↦ rfl

/-- **Complex nuclear-norm SDP lower bound**: if `[[Z₁, X], [Xᴴ, Z₂]]` is positive semidefinite
over `ℂ`, then `matrixNuclearNorm X ≤ (Z₁.trace + Z₂.trace).re / 2` (Eq. (7)–(8)). -/
theorem matrixNuclearNorm_le_half_re_trace_of_posSemidef_fromBlocks
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {Z₁ : Matrix I I ℂ} {X : Matrix I J ℂ} {Z₂ : Matrix J J ℂ}
    (h : (Matrix.fromBlocks Z₁ X Xᴴ Z₂).PosSemidef) :
    Matrix.matrixNuclearNorm X ≤ (Z₁.trace + Z₂.trace).re / 2 := by
  classical
  open scoped MatrixOrder in
  obtain ⟨G, hG_norm, hG_tr⟩ := exists_complex_polar_factor_trace_eq X
  have hdual : (Matrix.fromBlocks (1 : Matrix I I ℂ) (-G) (-G)ᴴ (1 : Matrix J J ℂ)).PosSemidef :=
    complex_block_psd_nonneg_of_norm_le_one hG_norm
  have hre : 0 ≤ ((Matrix.fromBlocks (1 : Matrix I I ℂ) (-G) (-G)ᴴ (1 : Matrix J J ℂ) *
      Matrix.fromBlocks Z₁ X Xᴴ Z₂).trace).re := by
    let B := Matrix.fromBlocks (1 : Matrix I I ℂ) (-G) (-G)ᴴ (1 : Matrix J J ℂ)
    let D := CFC.sqrt B
    have hD_herm : D.IsHermitian :=
      (CFC.sqrt_nonneg B).posSemidef.isHermitian
    have hsq : Dᴴ * D = B := by
      have hDD := CFC.sqrt_mul_sqrt_self B hdual.nonneg
      simpa only [D, hD_herm.eq] using hDD
    have htr_eq : (B * Matrix.fromBlocks Z₁ X Xᴴ Z₂).trace =
        (D * Matrix.fromBlocks Z₁ X Xᴴ Z₂ * Dᴴ).trace := by
      rw [← hsq, Matrix.mul_assoc, Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    have hpsd_prod : (D * Matrix.fromBlocks Z₁ X Xᴴ Z₂ * Dᴴ).PosSemidef :=
      h.mul_mul_conjTranspose_same D
    rw [htr_eq]
    exact (Complex.nonneg_iff.mp hpsd_prod.trace_nonneg).1
  rw [Matrix.fromBlocks_multiply] at hre
  have htr_blk : ∀ (A : Matrix I I ℂ) B C (D : Matrix J J ℂ),
      (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := fun _ _ _ _ ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂]
  rw [htr_blk] at hre
  simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.conjTranspose_neg, Matrix.trace_add,
    Matrix.trace_neg] at hre
  have hGX : (G * Xᴴ).trace = starRingEnd ℂ (Gᴴ * X).trace := by
    calc (G * Xᴴ).trace
        = (Xᴴ * G).trace := Matrix.trace_mul_comm G Xᴴ
      _ = ((Gᴴ * X)ᴴ).trace := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = starRingEnd ℂ (Gᴴ * X).trace := Matrix.trace_conjTranspose (Gᴴ * X)
  rw [hGX, hG_tr, Complex.conj_ofReal] at hre
  have hG_re : ((Gᴴ * X).trace).re = Matrix.matrixNuclearNorm X := by
    rw [hG_tr, Complex.ofReal_re]
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre
  rw [Complex.add_re]
  linarith [hG_re]

/-- **Complex SDP attainment**: every `X : Matrix I J ℂ` admits Hermitian PSD diagonal blocks
`Z₁, Z₂` with `[[Z₁, X], [Xᴴ, Z₂]] ≽ 0` and `(Z₁.trace + Z₂.trace).re / 2 = matrixNuclearNorm X`.
In particular, `(Z₁.trace + Z₂.trace).re = 2 * matrixNuclearNorm X`, relating Eq. (7) and Eq. (8).
-/
theorem exists_posSemidef_fromBlocks_half_re_trace_eq_matrixNuclearNorm
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (X : Matrix I J ℂ) :
    ∃ (Z₁ : Matrix I I ℂ) (Z₂ : Matrix J J ℂ),
      (Matrix.fromBlocks Z₁ X Xᴴ Z₂).PosSemidef ∧
        (Z₁.trace + Z₂.trace).re / 2 = Matrix.matrixNuclearNorm X := by
  classical
  let d := Module.finrank ℂ (EuclideanSpace ℂ J)
  let T := X.toEuclideanLin
  let v := T.rightSingularBasis
  let u := T.leftSingularVector
  let σ := T.singularValues
  let Llin : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ I :=
    ∑ k : Fin d, (LinearMap.toSpanSingleton ℂ (EuclideanSpace ℂ I)
      ((Real.sqrt (σ k) : ℂ) • u k)).comp (EuclideanSpace.projₗ k)
  let Rlin : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ J :=
    ∑ k : Fin d, (LinearMap.toSpanSingleton ℂ (EuclideanSpace ℂ J)
      ((Real.sqrt (σ k) : ℂ) • v k)).comp (EuclideanSpace.projₗ k)
  let eJ := (EuclideanSpace.basisFun J ℂ).toBasis
  let eI := (EuclideanSpace.basisFun I ℂ).toBasis
  let ed := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
  let L : Matrix I (Fin d) ℂ := (Matrix.toLin ed eI).symm Llin
  let R : Matrix J (Fin d) ℂ := (Matrix.toLin ed eJ).symm Rlin
  have hLeuc : L.toEuclideanLin = Llin := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact LinearEquiv.apply_symm_apply _ Llin
  have hReuc : R.toEuclideanLin = Rlin := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact LinearEquiv.apply_symm_apply _ Rlin
  have hLR : L * Rᴴ = X := by
    apply Matrix.toEuclideanLin.injective
    have hmul : Matrix.toEuclideanLin (L * Rᴴ) =
        L.toEuclideanLin ∘ₗ Rᴴ.toEuclideanLin :=
      Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) L Rᴴ
    rw [hmul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hLeuc, hReuc]
    apply v.toBasis.ext
    intro k
    have hRv : Rlin.adjoint (v k) = (Real.sqrt (σ k) : ℂ) • EuclideanSpace.single k 1 := by
      apply ext_inner_right ℂ
      intro y
      rw [LinearMap.adjoint_inner_left]
      have hR_y : Rlin y = ∑ j : Fin d, y j • ((Real.sqrt (σ j) : ℂ) • v j) := by
        simp [Rlin, LinearMap.sum_apply, EuclideanSpace.projₗ]
      rw [hR_y, inner_sum]
      have hterm (j : Fin d) :
          inner ℂ (v k) (y j • ((Real.sqrt (σ j) : ℂ) • v j)) =
            if j = k then y k * (Real.sqrt (σ k) : ℂ) else 0 := by
        rw [inner_smul_right, inner_smul_right,
          orthonormal_iff_ite.mp v.orthonormal k j]
        by_cases hjk : j = k
        · subst hjk; simp [mul_comm]
        · simp [hjk, Ne.symm hjk]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [inner_smul_left, Complex.conj_ofReal]
      have hy_sing : inner ℂ (EuclideanSpace.single k (1 : ℂ)) y = y k := by
        rw [PiLp.inner_apply, Finset.sum_eq_single k]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      rw [hy_sing, mul_comm]
    change (Llin ∘ₗ Rlin.adjoint) (v.toBasis k) = T (v.toBasis k)
    have hvk : v.toBasis k = v k := rfl
    rw [hvk, LinearMap.comp_apply, hRv, map_smul]
    have hLsing : Llin (EuclideanSpace.single k 1) = (Real.sqrt (σ k) : ℂ) • u k := by
      simp only [Llin, LinearMap.sum_apply, LinearMap.comp_apply,
        EuclideanSpace.projₗ, LinearMap.toSpanSingleton_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [hLsing, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (T.singularValues_nonneg k)]
    exact (T.apply_rightSingularBasis k).symm
  let Z₁ : Matrix I I ℂ := L * Lᴴ
  let Z₂ : Matrix J J ℂ := R * Rᴴ
  refine ⟨Z₁, Z₂, ?_, ?_⟩
  · have hblk_mul :
        Matrix.fromBlocks L (0 : Matrix I (Fin d) ℂ) R (0 : Matrix J (Fin d) ℂ) *
          (Matrix.fromBlocks L (0 : Matrix I (Fin d) ℂ) R (0 : Matrix J (Fin d) ℂ))ᴴ =
        Matrix.fromBlocks Z₁ X Xᴴ Z₂ := by
      rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      simp only [Z₁, Z₂, Matrix.zero_mul, add_zero, hLR]
      have hRL : R * Lᴴ = Xᴴ := by
        rw [← hLR, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [hRL]
    rw [← hblk_mul]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  · have htr_L : (Z₁.trace).re = ∑ k : Fin d, σ k := by
      have hLL : Z₁.trace = (Lᴴ * L).trace := Matrix.trace_mul_comm L Lᴴ
      have htr2 : (Lᴴ * L).trace = LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d))
          (Llin.adjoint ∘ₗ Llin) := by
        rw [← hLeuc, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          show Matrix.toEuclideanLin Lᴴ ∘ₗ Matrix.toEuclideanLin L =
              Matrix.toEuclideanLin (Lᴴ * L) from
            (Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) Lᴴ L).symm,
          Matrix.toEuclideanLin_eq_toLin_orthonormal]
        exact (Matrix.trace_toLin_eq (Lᴴ * L) ed).symm
      rw [hLL, htr2, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℂ)]
      have hterm (k : Fin d) :
          inner ℂ (EuclideanSpace.basisFun (Fin d) ℂ k) ((Llin.adjoint ∘ₗ Llin)
            (EuclideanSpace.basisFun (Fin d) ℂ k)) = (σ k : ℂ) := by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
        have hLk : Llin (EuclideanSpace.basisFun (Fin d) ℂ k) =
            (Real.sqrt (σ k) : ℂ) • u k := by
          simp only [Llin, LinearMap.sum_apply, LinearMap.comp_apply,
            EuclideanSpace.projₗ, LinearMap.toSpanSingleton_apply]
          rw [Finset.sum_eq_single k]
          · simp [EuclideanSpace.basisFun_apply]
          · intro j _ hj; simp [EuclideanSpace.basisFun_apply, hj]
          · simp
        rw [hLk, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (T.singularValues_nonneg k)]
        by_cases hσ0 : σ k = 0
        · rw [hσ0, Complex.ofReal_zero, zero_mul]
        · have hσ0' : T.singularValues k ≠ 0 := hσ0
          have hu1 : inner ℂ (u k) (u k) = 1 := by
            have h := T.inner_leftSingularVector k k
            simpa [hσ0'] using h
          rw [hu1, mul_one]
      simp_rw [hterm]
      simp
    have htr_R : (Z₂.trace).re = ∑ k : Fin d, σ k := by
      have hRR : Z₂.trace = (Rᴴ * R).trace := Matrix.trace_mul_comm R Rᴴ
      have htr2 : (Rᴴ * R).trace = LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d))
          (Rlin.adjoint ∘ₗ Rlin) := by
        rw [← hReuc, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          show Matrix.toEuclideanLin Rᴴ ∘ₗ Matrix.toEuclideanLin R =
              Matrix.toEuclideanLin (Rᴴ * R) from
            (Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) Rᴴ R).symm,
          Matrix.toEuclideanLin_eq_toLin_orthonormal]
        exact (Matrix.trace_toLin_eq (Rᴴ * R) ed).symm
      rw [hRR, htr2, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℂ)]
      have hterm (k : Fin d) :
          inner ℂ (EuclideanSpace.basisFun (Fin d) ℂ k) ((Rlin.adjoint ∘ₗ Rlin)
            (EuclideanSpace.basisFun (Fin d) ℂ k)) = (σ k : ℂ) := by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
        have hRk : Rlin (EuclideanSpace.basisFun (Fin d) ℂ k) =
            (Real.sqrt (σ k) : ℂ) • v k := by
          simp only [Rlin, LinearMap.sum_apply, LinearMap.comp_apply,
            EuclideanSpace.projₗ, LinearMap.toSpanSingleton_apply]
          rw [Finset.sum_eq_single k]
          · simp [EuclideanSpace.basisFun_apply]
          · intro j _ hj; simp [EuclideanSpace.basisFun_apply, hj]
          · simp
        rw [hRk, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (T.singularValues_nonneg k)]
        have hv1 : inner ℂ (v k) (v k) = 1 := by
          have h := orthonormal_iff_ite.mp v.orthonormal k k
          simp only [↓reduceIte] at h
          exact h
        rw [hv1, mul_one]
      simp_rw [hterm]
      simp
    rw [Complex.add_re, htr_L, htr_R, Matrix.matrixNuclearNorm_def]
    have hsum_eq : ∑ k : Fin d, σ k = ∑ i : Fin (Fintype.card J), T.singularValues i :=
      Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun i ↦ rfl
    rw [hsum_eq]
    ring

/-- Exact equivalence between complex nuclear-norm completion (Eq. (7)) and the trace-minimization
SDP over Hermitian PSD block matrices `[[Z₁, X], [Xᴴ, Z₂]] ≽ 0` (Eq. (8)). Note Eq. (8a)
minimizes `tr(Z) = tr(Z₁) + tr(Z₂) = 2‖X‖_*`. -/
theorem matrixNuclearNorm_eq_sInf_half_re_trace_sdp
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (X : Matrix I J ℂ) :
    Matrix.matrixNuclearNorm X =
      sInf {t : ℝ | ∃ (Z₁ : Matrix I I ℂ) (Z₂ : Matrix J J ℂ),
        (Matrix.fromBlocks Z₁ X Xᴴ Z₂).PosSemidef ∧ t = (Z₁.trace + Z₂.trace).re / 2} := by
  symm
  refine IsLeast.csInf_eq ⟨?_, fun _ ⟨_, _, hpsd, ht⟩ ↦
    ht ▸ matrixNuclearNorm_le_half_re_trace_of_posSemidef_fromBlocks hpsd⟩
  classical
  obtain ⟨Z₁, Z₂, hpsd, htr⟩ :=
    exists_posSemidef_fromBlocks_half_re_trace_eq_matrixNuclearNorm X
  exact ⟨Z₁, Z₂, hpsd, htr.symm⟩

/-- Equivalence of optimal solutions between nuclear-norm matrix completion Eq. (7) and the
block-SDP Eq. (8): an SDP-feasible block `(Z₁, X, Z₂)` minimizes `(tr Z₁ + tr Z₂).re` iff `X`
minimizes `‖X‖_*` over `{A | P_Ω(A) = P_Ω(G_m)}` AND `Z₁, Z₂` achieve `(tr Z₁ + tr Z₂).re / 2 =
‖X‖_*`. -/
theorem isSDPOptimum_iff_isNuclearCompletionMinimizer
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (Ω : Set (I × J)) [DecidablePred (· ∈ Ω)] (G_m : Matrix I J ℂ)
    {Z₁ : Matrix I I ℂ} {X : Matrix I J ℂ} {Z₂ : Matrix J J ℂ}
    (hobs : ∀ (x : I) (y : J), (x, y) ∈ Ω →
      ((samplingMatrix x y)ᴴ * Matrix.fromBlocks Z₁ X Xᴴ Z₂).trace = G_m x y)
    (hpsd : (Matrix.fromBlocks Z₁ X Xᴴ Z₂).PosSemidef) :
    (∀ (Z₁' : Matrix I I ℂ) (X' : Matrix I J ℂ) (Z₂' : Matrix J J ℂ),
        (∀ x y, (x, y) ∈ Ω →
          ((samplingMatrix x y)ᴴ * Matrix.fromBlocks Z₁' X' X'ᴴ Z₂').trace = G_m x y) →
        (Matrix.fromBlocks Z₁' X' X'ᴴ Z₂').PosSemidef →
        (Z₁.trace + Z₂.trace).re ≤ (Z₁'.trace + Z₂'.trace).re) ↔
      (samplingMaskProj Ω X = samplingMaskProj Ω G_m ∧
        (∀ A : Matrix I J ℂ, samplingMaskProj Ω A = samplingMaskProj Ω G_m →
          Matrix.matrixNuclearNorm X ≤ Matrix.matrixNuclearNorm A) ∧
        (Z₁.trace + Z₂.trace).re / 2 = Matrix.matrixNuclearNorm X) := by
  have hmask : samplingMaskProj Ω X = samplingMaskProj Ω G_m := by
    rw [samplingMaskProj_eq_iff_agreesOnMask]
    intro x y hxy
    simpa [trace_conjTranspose_samplingMatrix_mul_fromBlocks] using hobs x y hxy
  have hlow := matrixNuclearNorm_le_half_re_trace_of_posSemidef_fromBlocks hpsd
  constructor
  · intro hopt
    refine ⟨hmask, fun A hA ↦ ?_, ?_⟩
    · obtain ⟨Z₁', Z₂', hpsd', htr'⟩ :=
        exists_posSemidef_fromBlocks_half_re_trace_eq_matrixNuclearNorm A
      have hobs' : ∀ x y, (x, y) ∈ Ω →
          ((samplingMatrix x y)ᴴ * Matrix.fromBlocks Z₁' A Aᴴ Z₂').trace = G_m x y := by
        intro x y hxy
        rw [trace_conjTranspose_samplingMatrix_mul_fromBlocks]
        exact (samplingMaskProj_eq_iff_agreesOnMask Ω A G_m).mp hA x y hxy
      linarith [hopt Z₁' A Z₂' hobs' hpsd']
    · obtain ⟨Z₁', Z₂', hpsd', htr'⟩ :=
        exists_posSemidef_fromBlocks_half_re_trace_eq_matrixNuclearNorm X
      have hoptX := hopt Z₁' X Z₂' (fun x y hxy ↦ by
        rw [trace_conjTranspose_samplingMatrix_mul_fromBlocks]
        exact (samplingMaskProj_eq_iff_agreesOnMask Ω X G_m).mp hmask x y hxy) hpsd'
      linarith
  · rintro ⟨_, hmin, heq⟩ Z₁' X' Z₂' hobs' hpsd'
    have hmask' : samplingMaskProj Ω X' = samplingMaskProj Ω G_m := by
      rw [samplingMaskProj_eq_iff_agreesOnMask]
      intro x y hxy
      simpa [trace_conjTranspose_samplingMatrix_mul_fromBlocks] using hobs' x y hxy
    have hlow' := matrixNuclearNorm_le_half_re_trace_of_posSemidef_fromBlocks hpsd'
    linarith [hmin X' hmask']

/-- Rank-minimization problem `P_rank` (Eq. (6)): `X` agrees with `G_m` on `Ω` and minimizes
`Matrix.rank`. -/
def IsRankCompletionMinimizer {I J : Type*} [Fintype J]
    (Ω : Set (I × J)) [DecidablePred (· ∈ Ω)] (G_m X : Matrix I J ℂ) : Prop :=
  samplingMaskProj Ω X = samplingMaskProj Ω G_m ∧
    ∀ A : Matrix I J ℂ, samplingMaskProj Ω A = samplingMaskProj Ω G_m → X.rank ≤ A.rank

/-- Definition of `IsRankCompletionMinimizer`. -/
theorem isRankCompletionMinimizer_def {I J : Type*} [Fintype J]
    (Ω : Set (I × J)) [DecidablePred (· ∈ Ω)] (G_m X : Matrix I J ℂ) :
    IsRankCompletionMinimizer Ω G_m X ↔
      samplingMaskProj Ω X = samplingMaskProj Ω G_m ∧
        ∀ A : Matrix I J ℂ, samplingMaskProj Ω A = samplingMaskProj Ω G_m → X.rank ≤ A.rank :=
  Iff.rfl

/-- Convex surrogate bound (Eq. (7) footnote, `bare_jrnl.tex:261`): on `{X | ‖X‖ ≤ 1}` in
the L2 operator norm, `matrixNuclearNorm X ≤ X.rank`. -/
theorem matrixNuclearNorm_le_rank_of_opNorm_le_one {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (X : Matrix I J ℂ) (hX : ‖X‖ ≤ 1) :
    Matrix.matrixNuclearNorm X ≤ (X.rank : ℝ) := by
  have h1 := Matrix.matrixNuclearNorm_le_sqrt_rank_mul_matrixFrobNorm X
  have h2 := Matrix.matrixFrobNorm_le_sqrt_rank_mul_l2_opNorm X
  have h3 : Matrix.matrixFrobNorm X ≤ Real.sqrt (X.rank : ℝ) := by
    calc Matrix.matrixFrobNorm X ≤ Real.sqrt (X.rank : ℝ) * ‖X‖ := h2
      _ ≤ Real.sqrt (X.rank : ℝ) * 1 := mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg _)
      _ = Real.sqrt (X.rank : ℝ) := mul_one _
  calc Matrix.matrixNuclearNorm X
      ≤ Real.sqrt (X.rank : ℝ) * Matrix.matrixFrobNorm X := h1
    _ ≤ Real.sqrt (X.rank : ℝ) * Real.sqrt (X.rank : ℝ) :=
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = (X.rank : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)

end ChannelEstimationSDP

/-! ### 3. Uplink Achievable Rate and Problem Formulations ($\mathcal{P}_1$–$\mathcal{P}_4$) -/

section ProblemHierarchy

/-- Quadratic channel-gain term `A_{j,k}(θ, w_k) = ‖w_kᴴ (d_j + G H_j θ)‖²` (text after Eq. (18)).
Written in standard `EuclideanSpace ℂ (Fin M)` inner-product notation. -/
def channelGain {M N : ℕ} (d : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u θ : Fin N → ℂ) (w : Fin M → ℂ) : ℝ :=
  Complex.normSq (∑ m : Fin M, starRingEnd ℂ (w m) * effectiveChannel d G u θ m)

/-- Definition of `channelGain`. -/
theorem channelGain_def {M N : ℕ} (d : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u θ : Fin N → ℂ) (w : Fin M → ℂ) :
    channelGain d G u θ w =
      Complex.normSq (∑ m : Fin M, starRingEnd ℂ (w m) * effectiveChannel d G u θ m) := rfl

/-- `channelGain` is unconditionally nonnegative. -/
theorem channelGain_nonneg {M N : ℕ} (d : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u θ : Fin N → ℂ) (w : Fin M → ℂ) :
    0 ≤ channelGain d G u θ w :=
  Complex.normSq_nonneg _

/-- `channelGain` expressed via the `ℂ`-inner product on `EuclideanSpace ℂ (Fin M)`:
`‖⟪toLp 2 w, toLp 2 (effectiveChannel d G u θ)⟫_ℂ‖ ^ 2`. -/
theorem channelGain_eq_norm_sq_inner {M N : ℕ} (d : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u θ : Fin N → ℂ) (w : Fin M → ℂ) :
    channelGain d G u θ w =
      ‖inner ℂ (WithLp.toLp 2 w) (WithLp.toLp 2 (effectiveChannel d G u θ))‖ ^ 2 := by
  rw [channelGain_def, Complex.normSq_eq_norm_sq, PiLp.inner_apply]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [RCLike.inner_apply']

/-- Received post-beamforming uplink signal `y_k` at the BS (Eq. (9)):
`w_kᴴ (h_k x_k + ∑_{j ≠ k} h_j x_j + n_k)` with `x_j = √(p_j) s_j`. -/
def receivedSignal {K M : ℕ} (h : Fin K → Fin M → ℂ) (w n : Fin M → ℂ)
    (p : Fin K → ℝ) (s : Fin K → ℂ) (k : Fin K) : ℂ :=
  ∑ m : Fin M, starRingEnd ℂ (w m) *
    (h k m * ((Real.sqrt (p k) : ℂ) * s k) +
      (∑ j ∈ Finset.univ.erase k, h j m * ((Real.sqrt (p j) : ℂ) * s j)) + n m)

/-- Definition of `receivedSignal`. -/
theorem receivedSignal_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (w n : Fin M → ℂ)
    (p : Fin K → ℝ) (s : Fin K → ℂ) (k : Fin K) :
    receivedSignal h w n p s k = ∑ m : Fin M, starRingEnd ℂ (w m) *
      (h k m * ((Real.sqrt (p k) : ℂ) * s k) +
        (∑ j ∈ Finset.univ.erase k, h j m * ((Real.sqrt (p j) : ℂ) * s j)) + n m) := rfl

/-- Expanded effective-channel identity Eq. (9) = Eq. (10). -/
theorem receivedSignal_eq_expanded {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (θ : Fin N → ℂ)
    (w n : Fin M → ℂ) (p : Fin K → ℝ) (s : Fin K → ℂ) (k : Fin K) :
    receivedSignal (fun j ↦ effectiveChannel (d j) G (u j) θ) w n p s k =
      (Real.sqrt (p k) : ℂ) *
          (∑ m : Fin M, starRingEnd ℂ (w m) * effectiveChannel (d k) G (u k) θ m) * s k +
        (∑ j ∈ Finset.univ.erase k, (Real.sqrt (p j) : ℂ) *
          (∑ m : Fin M, starRingEnd ℂ (w m) * effectiveChannel (d j) G (u j) θ m) * s j) +
        ∑ m : Fin M, starRingEnd ℂ (w m) * n m := by
  simp only [receivedSignal_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      ring

/-- Uplink SINR of device `k` (interior fraction of Eq. (11)). -/
def uplinkSINR {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  (p k * channelGain (d k) G (u k) θ (W k)) /
    ((∑ j ∈ Finset.univ.erase k, p j * channelGain (d j) G (u j) θ (W k)) + σSq k)

/-- Definition of `uplinkSINR`. -/
theorem uplinkSINR_def {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) (p : Fin K → ℝ) (k : Fin K) :
    uplinkSINR d G u σSq θ W p k =
      (p k * channelGain (d k) G (u k) θ (W k)) /
        ((∑ j ∈ Finset.univ.erase k, p j * channelGain (d j) G (u j) θ (W k)) + σSq k) := rfl

/-- Uplink achievable rate `R_k = log₂(1 + SINR_k)` of device `k` (Eq. (11)). -/
def uplinkRate {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + uplinkSINR d G u σSq θ W p k)

/-- Definition of `uplinkRate`. -/
theorem uplinkRate_def {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) (p : Fin K → ℝ) (k : Fin K) :
    uplinkRate d G u σSq θ W p k = Real.logb 2 (1 + uplinkSINR d G u σSq θ W p k) := rfl

/-- Unit-modulus phase-shift constraint Eq. (12c): `∀ n, ‖θ n‖ = 1`. -/
def IsUnitModulusPhase {N : ℕ} (θ : Fin N → ℂ) : Prop :=
  ∀ n : Fin N, ‖θ n‖ = 1

/-- Iff characterization of `IsUnitModulusPhase`. -/
theorem isUnitModulusPhase_iff {N : ℕ} (θ : Fin N → ℂ) :
    IsUnitModulusPhase θ ↔ ∀ n : Fin N, ‖θ n‖ = 1 := Iff.rfl

/-- Unit-norm BS beamforming constraint Eq. (12d): `∀ k, ‖toLp 2 (W k)‖ = 1`. -/
def IsUnitNormBeamformer {K M : ℕ} (W : Fin K → Fin M → ℂ) : Prop :=
  ∀ k : Fin K, ‖WithLp.toLp 2 (W k)‖ = 1

/-- Iff characterization of `IsUnitNormBeamformer`. -/
theorem isUnitNormBeamformer_iff {K M : ℕ} (W : Fin K → Fin M → ℂ) :
    IsUnitNormBeamformer W ↔ ∀ k : Fin K, ‖WithLp.toLp 2 (W k)‖ = 1 := Iff.rfl

/-- Power budget constraint Eq. (12e): `∀ k, 0 ≤ p k ≤ pMax k`. -/
def IsValidPower {K : ℕ} (pMax p : Fin K → ℝ) : Prop :=
  ∀ k : Fin K, 0 ≤ p k ∧ p k ≤ pMax k

/-- Iff characterization of `IsValidPower`. -/
theorem isValidPower_iff {K : ℕ} (pMax p : Fin K → ℝ) :
    IsValidPower pMax p ↔ ∀ k : Fin K, 0 ≤ p k ∧ p k ≤ pMax k := Iff.rfl

/-- Feasible set for the uplink power minimization problem `P₁` (Eq. (12)). -/
def IsP1Feasible {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin pMax : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) (p : Fin K → ℝ) : Prop :=
  (∀ k, rMin k ≤ uplinkRate d G u σSq θ W p k) ∧
    IsUnitModulusPhase θ ∧ IsUnitNormBeamformer W ∧ IsValidPower pMax p

/-- Definition of `IsP1Feasible`. -/
theorem isP1Feasible_def {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin pMax : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) (p : Fin K → ℝ) :
    IsP1Feasible d G u σSq rMin pMax θ W p ↔
      (∀ k, rMin k ≤ uplinkRate d G u σSq θ W p k) ∧
        IsUnitModulusPhase θ ∧ IsUnitNormBeamformer W ∧ IsValidPower pMax p := Iff.rfl

/-- Rate-constraint linearization equivalence between Eq. (12b) and Eq. (18b):
when `0 < rMin k`, `0 < σSq k`, and `∀ j, 0 ≤ p j`, we have
`rMin k ≤ R_k ↔ σSq k ≤ p k / (2 ^ rMin k - 1) * A_{k,k} - ∑_{j ≠ k} p_j A_{j,k}`. -/
theorem uplinkRate_ge_iff_channelGain {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) (p : Fin K → ℝ) (k : Fin K)
    (hr : 0 < rMin k) (hσ : 0 < σSq k) (hp : ∀ j, 0 ≤ p j) :
    rMin k ≤ uplinkRate d G u σSq θ W p k ↔
      σSq k ≤ (p k / ((2 : ℝ) ^ rMin k - 1)) * channelGain (d k) G (u k) θ (W k) -
        ∑ j ∈ Finset.univ.erase k, p j * channelGain (d j) G (u j) θ (W k) := by
  set I_k : ℝ := ∑ j ∈ Finset.univ.erase k, p j * channelGain (d j) G (u j) θ (W k)
  set denom : ℝ := I_k + σSq k
  have hI_nonneg : 0 ≤ I_k :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (channelGain_nonneg _ _ _ _ _)
  have hdenom_pos : 0 < denom := by linarith
  have hnum_nonneg : 0 ≤ p k * channelGain (d k) G (u k) θ (W k) :=
    mul_nonneg (hp k) (channelGain_nonneg _ _ _ _ _)
  have hsinr_nonneg : 0 ≤ uplinkSINR d G u σSq θ W p k :=
    div_nonneg hnum_nonneg hdenom_pos.le
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ rMin k := by
    have : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ rMin k := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hr
    simpa using this
  have hpow_sub_pos : 0 < (2 : ℝ) ^ rMin k - 1 := sub_pos.mpr hpow_gt
  rw [uplinkRate, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  have h1 : (2 : ℝ) ^ rMin k ≤ 1 + uplinkSINR d G u σSq θ W p k ↔
      (2 : ℝ) ^ rMin k - 1 ≤ uplinkSINR d G u σSq θ W p k := by
    constructor <;> intro h <;> linarith
  rw [h1, uplinkSINR]
  change (2 : ℝ) ^ rMin k - 1 ≤
      (p k * channelGain (d k) G (u k) θ (W k)) / denom ↔
    σSq k ≤ (p k / ((2 : ℝ) ^ rMin k - 1)) * channelGain (d k) G (u k) θ (W k) - I_k
  rw [le_div_iff₀ hdenom_pos]
  constructor
  · intro h
    have hmul : denom ≤ (p k * channelGain (d k) G (u k) θ (W k)) / ((2 : ℝ) ^ rMin k - 1) :=
      (le_div_iff₀ hpow_sub_pos).mpr (by linarith)
    linarith [show (p k * channelGain (d k) G (u k) θ (W k)) / ((2 : ℝ) ^ rMin k - 1) =
        (p k / ((2 : ℝ) ^ rMin k - 1)) * channelGain (d k) G (u k) θ (W k) by ring]
  · intro h
    have hdiv : denom ≤ (p k * channelGain (d k) G (u k) θ (W k)) / ((2 : ℝ) ^ rMin k - 1) := by
      linarith [show (p k * channelGain (d k) G (u k) θ (W k)) / ((2 : ℝ) ^ rMin k - 1) =
          (p k / ((2 : ℝ) ^ rMin k - 1)) * channelGain (d k) G (u k) θ (W k) by ring]
    have hmul := (le_div_iff₀ hpow_sub_pos).mp hdiv
    linarith

/-- Feasible set for `P₂` with fixed power `p` (Eq. (18)). -/
def IsP2Feasible {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin : Fin K → ℝ)
    (p : Fin K → ℝ) (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) : Prop :=
  (∀ k, σSq k ≤ (p k / ((2 : ℝ) ^ rMin k - 1)) * channelGain (d k) G (u k) θ (W k) -
      ∑ j ∈ Finset.univ.erase k, p j * channelGain (d j) G (u j) θ (W k)) ∧
    IsUnitModulusPhase θ ∧ IsUnitNormBeamformer W

/-- Definition of `IsP2Feasible`. -/
theorem isP2Feasible_def {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin : Fin K → ℝ)
    (p : Fin K → ℝ) (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) :
    IsP2Feasible d G u σSq rMin p θ W ↔
      (∀ k, σSq k ≤ (p k / ((2 : ℝ) ^ rMin k - 1)) * channelGain (d k) G (u k) θ (W k) -
          ∑ j ∈ Finset.univ.erase k, p j * channelGain (d j) G (u j) θ (W k)) ∧
        IsUnitModulusPhase θ ∧ IsUnitNormBeamformer W := Iff.rfl

/-- Exact feasibility equivalence `IsP1Feasible ↔ IsP2Feasible ∧ IsValidPower`. -/
theorem isP1Feasible_iff {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin pMax : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) (p : Fin K → ℝ)
    (hr : ∀ k, 0 < rMin k) (hσ : ∀ k, 0 < σSq k) :
    IsP1Feasible d G u σSq rMin pMax θ W p ↔
      IsP2Feasible d G u σSq rMin p θ W ∧ IsValidPower pMax p := by
  constructor
  · rintro ⟨hrate, hθ, hW, hp⟩
    refine ⟨⟨fun k ↦ (uplinkRate_ge_iff_channelGain d G u σSq rMin θ W p k (hr k) (hσ k)
      (fun j ↦ (hp j).1)).mp (hrate k), hθ, hW⟩, hp⟩
  · rintro ⟨⟨hgain, hθ, hW⟩, hp⟩
    refine ⟨fun k ↦ (uplinkRate_ge_iff_channelGain d G u σSq rMin θ W p k (hr k) (hσ k)
      (fun j ↦ (hp j).1)).mpr (hgain k), hθ, hW, hp⟩

/-- Lagrangian relaxation objective `L(θ, W, λ)` (Eq. (19)). -/
def risLagrangian {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) : ℝ :=
  ∑ k : Fin K, lmbd k *
    (-(p k / ((2 : ℝ) ^ rMin k - 1)) * channelGain (d k) G (u k) θ (W k) +
      (∑ j ∈ Finset.univ.erase k, p j * channelGain (d j) G (u j) θ (W k)) + σSq k)

/-- Unfolding of `risLagrangian`. -/
theorem risLagrangian_apply {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) :
    risLagrangian d G u σSq rMin p lmbd θ W =
      ∑ k : Fin K, lmbd k *
        (-(p k / ((2 : ℝ) ^ rMin k - 1)) * channelGain (d k) G (u k) θ (W k) +
          (∑ j ∈ Finset.univ.erase k, p j * channelGain (d j) G (u j) θ (W k)) + σSq k) :=
  rfl

/-- Dual function `D(λ) = inf_{(θ,W) ∈ M_θ × M_W} L(θ, W, λ)` (Eq. (37)). -/
def dualFunction {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ) : ℝ :=
  sInf {risLagrangian d G u σSq rMin p lmbd θ W |
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) (_ : IsUnitModulusPhase θ)
    (_ : IsUnitNormBeamformer W)}

/-- Definition of `dualFunction`. -/
theorem dualFunction_def {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ) :
    dualFunction d G u σSq rMin p lmbd =
      sInf {risLagrangian d G u σSq rMin p lmbd θ W |
        (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) (_ : IsUnitModulusPhase θ)
        (_ : IsUnitNormBeamformer W)} := rfl

/-- Dual subgradient `g_k(θ, W)` (Eq. (38)). -/
def dualSubgradient {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin p : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  -(p k / ((2 : ℝ) ^ rMin k - 1)) * channelGain (d k) G (u k) θ (W k) +
    (∑ j ∈ Finset.univ.erase k, p j * channelGain (d j) G (u j) θ (W k)) + σSq k

/-- Definition of `dualSubgradient`. -/
theorem dualSubgradient_def {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin p : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) (k : Fin K) :
    dualSubgradient d G u σSq rMin p θ W k =
      -(p k / ((2 : ℝ) ^ rMin k - 1)) * channelGain (d k) G (u k) θ (W k) +
        (∑ j ∈ Finset.univ.erase k, p j * channelGain (d j) G (u j) θ (W k)) + σSq k := rfl

/-- Projected dual subgradient step `λ_{i+1} = max(λ_i + η_i g_i, 0)` (Eq. (38.1)). -/
def dualMultiplierStep {K : ℕ} (lmbd g : Fin K → ℝ) (η : ℝ) : Fin K → ℝ :=
  fun k ↦ max (lmbd k + η * g k) 0

/-- Definition of `dualMultiplierStep`. -/
theorem dualMultiplierStep_def {K : ℕ} (lmbd g : Fin K → ℝ) (η : ℝ) :
    dualMultiplierStep lmbd g η = fun k ↦ max (lmbd k + η * g k) 0 := rfl

@[simp]
theorem dualMultiplierStep_apply {K : ℕ} (lmbd g : Fin K → ℝ) (η : ℝ) (k : Fin K) :
    dualMultiplierStep lmbd g η k = max (lmbd k + η * g k) 0 := rfl

/-- Lower boundedness of `risLagrangian` over the compact constraint set
`IsUnitModulusPhase θ × IsUnitNormBeamformer W`. -/
theorem risLagrangian_bddBelow {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ) :
    BddBelow {risLagrangian d G u σSq rMin p lmbd θ W |
      (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) (_ : IsUnitModulusPhase θ)
      (_ : IsUnitNormBeamformer W)} := by
  let B (j : Fin K) : ℝ := ∑ m : Fin M, (‖d j m‖ + ∑ n : Fin N, ‖G m n‖ * ‖u j n‖) ^ 2
  refine ⟨∑ k : Fin K, (-|lmbd k * (p k / ((2 : ℝ) ^ rMin k - 1))| * B k -
    (∑ j ∈ Finset.univ.erase k, |lmbd k * p j| * B j) + lmbd k * σSq k), ?_⟩
  rintro _ ⟨θ, W, hθ, hW, rfl⟩
  have hgain (j k : Fin K) : channelGain (d j) G (u j) θ (W k) ≤ B j := by
    rw [channelGain_eq_norm_sq_inner]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 (W k))
      (WithLp.toLp 2 (effectiveChannel (d j) G (u j) θ))
    rw [hW k, one_mul] at hcs
    refine (pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    change ‖effectiveChannel (d j) G (u j) θ m‖ ≤ _
    rw [effectiveChannel_apply]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun n _ ↦ by rw [norm_mul, norm_mul, hθ n, mul_one])))
  have hterm (a g C : ℝ) (hg : 0 ≤ g) (hgC : g ≤ C) : -|a| * C ≤ a * g := by
    linarith [mul_le_mul_of_nonneg_left hgC (abs_nonneg a),
      mul_le_mul_of_nonneg_right (neg_abs_le a) hg]
  rw [risLagrangian_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h1 := hterm (-(lmbd k * (p k / ((2 : ℝ) ^ rMin k - 1))))
    (channelGain (d k) G (u k) θ (W k)) (B k) (channelGain_nonneg _ _ _ _ _) (hgain k k)
  rw [abs_neg] at h1
  have h2 : -(∑ j ∈ Finset.univ.erase k, |lmbd k * p j| * B j) ≤
      ∑ j ∈ Finset.univ.erase k, lmbd k * (p j * channelGain (d j) G (u j) θ (W k)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    linarith [hterm (lmbd k * p j) (channelGain (d j) G (u j) θ (W k)) (B j)
      (channelGain_nonneg _ _ _ _ _) (hgain j k)]
  have h3 : lmbd k * (-(p k / ((2 : ℝ) ^ rMin k - 1)) * channelGain (d k) G (u k) θ (W k) +
      (∑ j ∈ Finset.univ.erase k, p j * channelGain (d j) G (u j) θ (W k)) + σSq k) =
      (-(lmbd k * (p k / ((2 : ℝ) ^ rMin k - 1)))) * channelGain (d k) G (u k) θ (W k) +
      (∑ j ∈ Finset.univ.erase k, lmbd k * (p j * channelGain (d j) G (u j) θ (W k))) +
      lmbd k * σSq k := by
    rw [mul_add, mul_add, Finset.mul_sum]; ring
  linarith

/-- Weak duality inequality: for any feasible `(θ, W) ∈ M_θ × M_W`, `D(λ) ≤ L(θ, W, λ)`. -/
theorem dualFunction_le_risLagrangian {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ)
    (hθ : IsUnitModulusPhase θ) (hW : IsUnitNormBeamformer W) :
    dualFunction d G u σSq rMin p lmbd ≤ risLagrangian d G u σSq rMin p lmbd θ W :=
  csInf_le (risLagrangian_bddBelow d G u σSq rMin p lmbd) ⟨θ, W, hθ, hW, rfl⟩

/-- Subgradient inequality for the dual function `D`: if `(θ, W)` minimizes `L(·, ·, λ)`, then
`D(λ') ≤ D(λ) + ∑_k (λ'_k - λ_k) g_k(θ, W)` for all `λ'`. -/
theorem dualFunction_subgradient_ineq {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd lmbd' : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ)
    (hθ : IsUnitModulusPhase θ) (hW : IsUnitNormBeamformer W)
    (hmin : dualFunction d G u σSq rMin p lmbd = risLagrangian d G u σSq rMin p lmbd θ W) :
    dualFunction d G u σSq rMin p lmbd' ≤
      dualFunction d G u σSq rMin p lmbd +
        ∑ k : Fin K, (lmbd' k - lmbd k) * dualSubgradient d G u σSq rMin p θ W k := by
  have hle := dualFunction_le_risLagrangian d G u σSq rMin p lmbd' θ W hθ hW
  have hid : risLagrangian d G u σSq rMin p lmbd' θ W =
      risLagrangian d G u σSq rMin p lmbd θ W +
        ∑ k : Fin K, (lmbd' k - lmbd k) * dualSubgradient d G u σSq rMin p θ W k := by
    simp only [risLagrangian, dualSubgradient, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

/-- Feasible set of the fixed-beamforming power-control LP `P₄` (Eq. (39)). -/
def IsP4Feasible {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin pMax : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) (p : Fin K → ℝ) : Prop :=
  (∀ k, σSq k ≤ (p k / ((2 : ℝ) ^ rMin k - 1)) * channelGain (d k) G (u k) θ (W k) -
      ∑ j ∈ Finset.univ.erase k, p j * channelGain (d j) G (u j) θ (W k)) ∧
    IsValidPower pMax p

/-- Definition of `IsP4Feasible`. -/
theorem isP4Feasible_def {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin pMax : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Fin K → Fin M → ℂ) (p : Fin K → ℝ) :
    IsP4Feasible d G u σSq rMin pMax θ W p ↔
      (∀ k, σSq k ≤ (p k / ((2 : ℝ) ^ rMin k - 1)) * channelGain (d k) G (u k) θ (W k) -
          ∑ j ∈ Finset.univ.erase k, p j * channelGain (d j) G (u j) θ (W k)) ∧
        IsValidPower pMax p := Iff.rfl

/-- Total uplink transmit power objective `∑ k, p k` (Eq. (12a), (39a)). -/
def totalTransmitPower {K : ℕ} (p : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, p k

/-- Definition of `totalTransmitPower`. -/
theorem totalTransmitPower_def {K : ℕ} (p : Fin K → ℝ) :
    totalTransmitPower p = ∑ k : Fin K, p k := rfl

/-- One outer iteration of Algorithm 1 (Section III-A): given fixed `(θ_{t+1}, W_{t+1})` and a
solver or minimizer `p_{t+1}` of `P₄`, if the previous `p_t` was already `P₄`-feasible at the
updated `(θ_{t+1}, W_{t+1})`, then total transmit power does not increase. -/
theorem alg1_outer_monotone_of_optimal {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin pMax : Fin K → ℝ)
    (θNew : Fin N → ℂ) (WNew : Fin K → Fin M → ℂ) (pPrev pNew : Fin K → ℝ)
    (hprev : IsP4Feasible d G u σSq rMin pMax θNew WNew pPrev)
    (hopt : ∀ p, IsP4Feasible d G u σSq rMin pMax θNew WNew p →
      totalTransmitPower pNew ≤ totalTransmitPower p) :
    totalTransmitPower pNew ≤ totalTransmitPower pPrev :=
  hopt pPrev hprev

end ProblemHierarchy

end

end Papers.arxiv_2203_09090
