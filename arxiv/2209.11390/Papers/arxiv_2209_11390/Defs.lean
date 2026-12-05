module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Hong Wang, Yaru Fu, Guanghua
   Yang, Shaodan Ma, Xinrong Ye, "Outage Performance and Optimal Design of MIMO-NOMA Enhanced
   Small Cell Networks With Imperfect Channel-State Information", arXiv:2209.11390 (v1),
   https://arxiv.org/abs/2209.11390. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxH
public import PaperLib.Probability.Distributions.Rayleigh
public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Core Definitions for MIMO-NOMA Enhanced Small Cell Networks With Imperfect CSI

This module defines the system-model objects, SINR expressions, projected Gaussian error
covariances, Laplace-domain integrands, distance-expectation transforms, and conditional
outage/goodput quantities for Zheng Shi, Hong Wang, Yaru Fu, Guanghua Yang, Shaodan Ma, and
Xinrong Ye, *Outage Performance and Optimal Design of MIMO-NOMA Enhanced Small Cell Networks With
Imperfect Channel-State Information* (`arXiv:2209.11390v1`), on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11390

open MeasureTheory ProbabilityTheory Real
open scoped Matrix MatrixOrder Kronecker ENNReal

/-! ### 1. Path Loss and Voronoi Rayleigh Distance Model (Section II) -/

/-- The Voronoi-cell Rayleigh distance calibration constant `c = 5/4` (eq. (1)). -/
def voronoiRayleighConst : ℝ := 5 / 4

/-- Unfolding lemma for `voronoiRayleighConst`. -/
@[simp]
theorem voronoiRayleighConst_def : voronoiRayleighConst = 5 / 4 := by rfl

/-- Path loss function `ℓ(d) = d ^ (-α)` (Section II.A). -/
def pathLoss (α d : ℝ) : ℝ := d ^ (-α)

/-- Unfolding lemma for `pathLoss`. -/
@[simp]
theorem pathLoss_apply (α d : ℝ) : pathLoss α d = d ^ (-α) := by rfl

/-- Scale parameter `σ = (2 c λ_b π) ^ (-1/2)` matching `ProbabilityTheory.rayleighMeasure σ`
to the Voronoi-cell Rayleigh density `f_d(x) = 2 c λ_b π x exp(-c λ_b π x ^ 2)` (eq. (1)). -/
def rayleighScale (c lamB : ℝ) : ℝ := Real.sqrt (2 * c * lamB * Real.pi)⁻¹

/-- Unfolding lemma for `rayleighScale`. -/
theorem rayleighScale_def (c lamB : ℝ) :
    rayleighScale c lamB = Real.sqrt (2 * c * lamB * Real.pi)⁻¹ := by rfl

/-- Positivity of `rayleighScale` for positive `c` and `λ_b`. -/
theorem rayleighScale_pos {c lamB : ℝ} (hc : 0 < c) (hlam : 0 < lamB) :
    0 < rayleighScale c lamB := by
  rw [rayleighScale_def]
  exact Real.sqrt_pos.mpr (inv_pos.mpr (by positivity))

/-- Squared scale parameter identity `2 * (rayleighScale c lamB) ^ 2 = (c * lamB * π)⁻¹`. -/
theorem two_mul_rayleighScale_sq {c lamB : ℝ} (hc : 0 < c) (hlam : 0 < lamB) :
    2 * (rayleighScale c lamB) ^ 2 = (c * lamB * Real.pi)⁻¹ := by
  rw [rayleighScale_def, Real.sq_sqrt (by positivity)]
  field_simp

/-- The Voronoi-cell user distance measure `ProbabilityTheory.rayleighMeasure (rayleighScale c λ_b)`
with density `2 c λ_b π x exp(-c λ_b π x^2)` on `(0, ∞)` (eq. (1)). -/
def voronoiDistanceMeasure (c lamB : ℝ) : Measure ℝ :=
  ProbabilityTheory.rayleighMeasure (rayleighScale c lamB)

/-- Unfolding lemma for `voronoiDistanceMeasure`. -/
theorem voronoiDistanceMeasure_def (c lamB : ℝ) :
    voronoiDistanceMeasure c lamB =
      ProbabilityTheory.rayleighMeasure (rayleighScale c lamB) := by rfl

/-! ### 2. Kronecker Imperfect CSI Model and Channel K-Factor (Section II.B) -/

/-- Column-major vectorization `vec(X) : Fin M × Fin N → ℂ` of an `N × M` matrix `X`, sending
`(c, r) ↦ X r c`, matching `vec(A X B) = (Bᵀ ⊗ A) vec(X)` (eq. (5)). -/
def matVec {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℂ) : Fin M × Fin N → ℂ :=
  fun p ↦ X p.2 p.1

/-- Evaluation lemma for `matVec`. -/
@[simp]
theorem matVec_apply {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℂ) (p : Fin M × Fin N) :
    matVec X p = X p.2 p.1 := by rfl

/-- Inverse of `matVec`, assembling an `N × M` matrix from its column-major vectorization. -/
def unvec {N M : ℕ} (v : Fin M × Fin N → ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun r c ↦ v (c, r)

/-- Evaluation lemma for `unvec`. -/
@[simp]
theorem unvec_apply {N M : ℕ} (v : Fin M × Fin N → ℂ) (r : Fin N) (c : Fin M) :
    unvec v r c = v (c, r) := by rfl

/-- Left inverse property `unvec (matVec X) = X`. -/
@[simp]
theorem unvec_matVec {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℂ) : unvec (matVec X) = X := by
  ext r c; rfl

/-- Right inverse property `matVec (unvec v) = v`. -/
@[simp]
theorem matVec_unvec {N M : ℕ} (v : Fin M × Fin N → ℂ) : matVec (unvec v) = v := by
  ext ⟨c, r⟩; rfl

/-- Squared Frobenius norm `‖X‖_F^2 = ∑ r, ∑ c, ‖X r c‖^2` of a complex matrix. -/
def frobeniusNormSq {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℂ) : ℝ :=
  ∑ r : Fin N, ∑ c : Fin M, ‖X r c‖ ^ 2

/-- Unfolding lemma for `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℂ) :
    frobeniusNormSq X = ∑ r : Fin N, ∑ c : Fin M, ‖X r c‖ ^ 2 := by rfl

/-- Kronecker-correlated channel estimation error `E = R_r^(1/2) * E_w * R_t^(1/2)` (eq. (5)). -/
def kroneckerErrorMatrix {N M : ℕ} (R_r : Matrix (Fin N) (Fin N) ℂ)
    (R_t : Matrix (Fin M) (Fin M) ℂ) (E_w : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin N) (Fin M) ℂ :=
  CFC.sqrt R_r * E_w * CFC.sqrt R_t

/-- Unfolding lemma for `kroneckerErrorMatrix`. -/
theorem kroneckerErrorMatrix_def {N M : ℕ} (R_r : Matrix (Fin N) (Fin N) ℂ)
    (R_t : Matrix (Fin M) (Fin M) ℂ) (E_w : Matrix (Fin N) (Fin M) ℂ) :
    kroneckerErrorMatrix R_r R_t E_w = CFC.sqrt R_r * E_w * CFC.sqrt R_t := by rfl

/-- Kronecker covariance matrix `σ_h^2 (R_tᵀ ⊗ R_r)` of `vec(E_{zk})` (Section II.B). -/
def kroneckerCov {N M : ℕ} (σhSq : ℝ) (R_r : Matrix (Fin N) (Fin N) ℂ)
    (R_t : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ :=
  (σhSq : ℂ) • (R_tᵀ ⊗ₖ R_r)

/-- Unfolding lemma for `kroneckerCov`. -/
theorem kroneckerCov_def {N M : ℕ} (σhSq : ℝ) (R_r : Matrix (Fin N) (Fin N) ℂ)
    (R_t : Matrix (Fin M) (Fin M) ℂ) :
    kroneckerCov σhSq R_r R_t = (σhSq : ℂ) • (R_tᵀ ⊗ₖ R_r) := by rfl

/-- Channel K-factor `K_{zk} = ‖Ĥ_{zk}‖_F^2 / (σ_h^2 Tr(R_{tk}) Tr(R_{rk}))` (eq. (6)). -/
def channelKFactor {N M : ℕ} (Hhat : Matrix (Fin N) (Fin M) ℂ) (σhSq : ℝ)
    (R_t : Matrix (Fin M) (Fin M) ℂ) (R_r : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  frobeniusNormSq Hhat / (σhSq * (R_t.trace).re * (R_r.trace).re)

/-- Unfolding lemma for `channelKFactor`. -/
theorem channelKFactor_def {N M : ℕ} (Hhat : Matrix (Fin N) (Fin M) ℂ) (σhSq : ℝ)
    (R_t : Matrix (Fin M) (Fin M) ℂ) (R_r : Matrix (Fin N) (Fin N) ℂ) :
    channelKFactor Hhat σhSq R_t R_r =
      frobeniusNormSq Hhat / (σhSq * (R_t.trace).re * (R_r.trace).re) := by rfl

/-! ### 3. Inter-Cell Interference, Effective Noise, and Received SINRs (Section II.C) -/

/-- Effective post-filter noise variance `σ_k^2 = σ^2 ‖u_k‖^2` (Section II.C). -/
def effNoiseVar {N : ℕ} (σSq : ℝ) (u : Fin N → ℂ) : ℝ :=
  σSq * ∑ j : Fin N, ‖u j‖ ^ 2

/-- Unfolding lemma for `effNoiseVar`. -/
@[simp]
theorem effNoiseVar_apply {N : ℕ} (σSq : ℝ) (u : Fin N → ℂ) :
    effNoiseVar σSq u = σSq * ∑ j : Fin N, ‖u j‖ ^ 2 := by rfl

/-- All-ones vector `1_N : Fin N → ℂ`. -/
def onesVec (N : ℕ) : Fin N → ℂ := fun _ ↦ 1

/-- Evaluation lemma for `onesVec`. -/
@[simp]
theorem onesVec_apply (N : ℕ) (j : Fin N) : onesVec N j = 1 := by rfl

/-- Co-channel interference power coupling coefficient `ρ_I |uᴴ 1_N|^2` (eqs. (9), (12)). -/
def interferenceCoupling {N : ℕ} (ρI : ℝ) (u : Fin N → ℂ) : ℝ :=
  ρI * ‖star u ⬝ᵥ onesVec N‖ ^ 2

/-- Unfolding lemma for `interferenceCoupling`. -/
@[simp]
theorem interferenceCoupling_apply {N : ℕ} (ρI : ℝ) (u : Fin N → ℂ) :
    interferenceCoupling ρI u = ρI * ‖star u ⬝ᵥ onesVec N‖ ^ 2 := by rfl

/-- Nonnegative shot-noise kernel `x ↦ ENNReal.ofReal (ρ_I |uᴴ 1_N|^2 ‖x - o‖^(-α))` on the
Euclidean plane `ℂ` for inter-cell interference (eqs. (9), (12)). -/
def interferenceKernel {N : ℕ} (ρI α : ℝ) (u : Fin N → ℂ) (x o : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (interferenceCoupling ρI u * pathLoss α ‖x - o‖)

/-- Unfolding lemma for `interferenceKernel`. -/
@[simp]
theorem interferenceKernel_apply {N : ℕ} (ρI α : ℝ) (u : Fin N → ℂ) (x o : ℂ) :
    interferenceKernel ρI α u x o =
      ENNReal.ofReal (interferenceCoupling ρI u * pathLoss α ‖x - o‖) := by rfl

/-- Aggregated inter-cell interference `I_k` as an `ℝ≥0∞`-valued Poisson shot noise
`∫⁻ x, interferenceKernel ρI α u x o ∂(Φ ω)` (eqs. (9), (12)). -/
def interCellInterferenceENNReal {Ω : Type*} {N : ℕ} (Φ : Ω → Measure ℂ) (ρI α : ℝ)
    (u : Fin N → ℂ) (ω : Ω) (o : ℂ) : ℝ≥0∞ :=
  ProbabilityTheory.ennrealShotNoise Φ (interferenceKernel ρI α u) ω o

/-- Unfolding lemma for `interCellInterferenceENNReal`. -/
theorem interCellInterferenceENNReal_def {Ω : Type*} {N : ℕ} (Φ : Ω → Measure ℂ) (ρI α : ℝ)
    (u : Fin N → ℂ) (ω : Ω) (o : ℂ) :
    interCellInterferenceENNReal Φ ρI α u ω o =
      ProbabilityTheory.ennrealShotNoise Φ (interferenceKernel ρI α u) ω o := by rfl

/-- Real-valued inter-cell interference `I_k = (interCellInterferenceENNReal ...).toReal`. -/
def interCellInterference {Ω : Type*} {N : ℕ} (Φ : Ω → Measure ℂ) (ρI α : ℝ)
    (u : Fin N → ℂ) (ω : Ω) (o : ℂ) : ℝ :=
  (interCellInterferenceENNReal Φ ρI α u ω o).toReal

/-- Unfolding lemma for `interCellInterference`. -/
theorem interCellInterference_def {Ω : Type*} {N : ℕ} (Φ : Ω → Measure ℂ) (ρI α : ℝ)
    (u : Fin N → ℂ) (ω : Ω) (o : ℂ) :
    interCellInterference Φ ρI α u ω o =
      (interCellInterferenceENNReal Φ ρI α u ω o).toReal := by rfl

/-- Projected known channel component `μ_i = uᴴ Ĥ v_i` (Section III.A.1 & III.B.1). -/
def projMean {N M K : ℕ} (u : Fin N → ℂ) (Hhat : Matrix (Fin N) (Fin M) ℂ)
    (V : Matrix (Fin M) (Fin K) ℂ) (i : Fin K) : ℂ :=
  star u ⬝ᵥ Hhat *ᵥ fun m ↦ V m i

/-- Evaluation lemma for `projMean`. -/
@[simp]
theorem projMean_apply {N M K : ℕ} (u : Fin N → ℂ) (Hhat : Matrix (Fin N) (Fin M) ℂ)
    (V : Matrix (Fin M) (Fin K) ℂ) (i : Fin K) :
    projMean u Hhat V i = star u ⬝ᵥ Hhat *ᵥ fun m ↦ V m i := by rfl

/-- Projected channel estimation error `χ_i = uᴴ E v_i` (Section III.A.1 & III.B.1). -/
def projError {N M K : ℕ} (u : Fin N → ℂ) (E : Matrix (Fin N) (Fin M) ℂ)
    (V : Matrix (Fin M) (Fin K) ℂ) (i : Fin K) : ℂ :=
  star u ⬝ᵥ E *ᵥ fun m ↦ V m i

/-- Evaluation lemma for `projError`. -/
@[simp]
theorem projError_apply {N M K : ℕ} (u : Fin N → ℂ) (E : Matrix (Fin N) (Fin M) ℂ)
    (V : Matrix (Fin M) (Fin K) ℂ) (i : Fin K) :
    projError u E V i = star u ⬝ᵥ E *ᵥ fun m ↦ V m i := by rfl

/-- Normalized base covariance matrix `Σ₀ = (uᴴ R_r u) (Vᴴ R_t V)ᵀ` of `χ` before scaling by
`σ_h^2` (Sections III & IV). -/
def projCovBase {N M K : ℕ} (u : Fin N → ℂ) (R_r : Matrix (Fin N) (Fin N) ℂ)
    (R_t : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M) (Fin K) ℂ) :
    Matrix (Fin K) (Fin K) ℂ :=
  (star u ⬝ᵥ R_r *ᵥ u) • (Vᴴ * R_t * V)ᵀ

/-- Unfolding lemma for `projCovBase`. -/
theorem projCovBase_def {N M K : ℕ} (u : Fin N → ℂ) (R_r : Matrix (Fin N) (Fin N) ℂ)
    (R_t : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M) (Fin K) ℂ) :
    projCovBase u R_r R_t V = (star u ⬝ᵥ R_r *ᵥ u) • (Vᴴ * R_t * V)ᵀ := by rfl

/-- Covariance matrix `Σ = σ_h^2 (uᴴ R_r u) (Vᴴ R_t V)ᵀ` of `χ` (Sections III.A.1 & III.B.1). -/
def projCov {N M K : ℕ} (σhSq : ℝ) (u : Fin N → ℂ) (R_r : Matrix (Fin N) (Fin N) ℂ)
    (R_t : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M) (Fin K) ℂ) :
    Matrix (Fin K) (Fin K) ℂ :=
  (σhSq : ℂ) • projCovBase u R_r R_t V

/-- Unfolding lemma for `projCov`. -/
theorem projCov_def {N M K : ℕ} (σhSq : ℝ) (u : Fin N → ℂ) (R_r : Matrix (Fin N) (Fin N) ℂ)
    (R_t : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M) (Fin K) ℂ) :
    projCov σhSq u R_r R_t V = (σhSq : ℂ) • projCovBase u R_r R_t V := by rfl

/-- Received SINR `SINR_{k → k̃}` at near user `k` when decoding the far user's message `s_{k̃}`
via SIC (eq. (8)). The far user's own `SINR_{k̃}` (eq. (11)) has the identical algebraic form
evaluated at `(u_{k̃}, Ĥ_{zk̃}, E_{zk̃}, d_{k̃}, I_{k̃})`. -/
def sinrFarMessage {N M K : ℕ} (P α d βk βtk Ival σSq : ℝ) (k : Fin K)
    (u : Fin N → ℂ) (Hhat E : Matrix (Fin N) (Fin M) ℂ) (V : Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  let pl := P * pathLoss α d
  let num := pl * ‖projMean u Hhat V k‖ ^ 2 * βtk ^ 2
  let intra := ‖projError u E V k‖ ^ 2 * βtk ^ 2 +
      ‖projMean u (Hhat + E) V k‖ ^ 2 * βk ^ 2 +
      ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E) V i‖ ^ 2
  num / (pl * intra + Ival + effNoiseVar σSq u)

/-- Unfolding lemma for `sinrFarMessage`. -/
theorem sinrFarMessage_def {N M K : ℕ} (P α d βk βtk Ival σSq : ℝ) (k : Fin K)
    (u : Fin N → ℂ) (Hhat E : Matrix (Fin N) (Fin M) ℂ) (V : Matrix (Fin M) (Fin K) ℂ) :
    sinrFarMessage P α d βk βtk Ival σSq k u Hhat E V =
      (P * pathLoss α d * ‖projMean u Hhat V k‖ ^ 2 * βtk ^ 2) /
        (P * pathLoss α d *
          (‖projError u E V k‖ ^ 2 * βtk ^ 2 +
            ‖projMean u (Hhat + E) V k‖ ^ 2 * βk ^ 2 +
            ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E) V i‖ ^ 2) +
          Ival + effNoiseVar σSq u) := by rfl

/-- Received SINR `SINR_k` at near user `k` when decoding its own message `s_k` after SIC
(eq. (10)). -/
def sinrNearOwn {N M K : ℕ} (P α d βk Ival σSq : ℝ) (k : Fin K)
    (u : Fin N → ℂ) (Hhat E : Matrix (Fin N) (Fin M) ℂ) (V : Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  let pl := P * pathLoss α d
  let num := pl * ‖projMean u Hhat V k‖ ^ 2 * βk ^ 2
  let intra := ‖projError u E V k‖ ^ 2 +
      ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E) V i‖ ^ 2
  num / (pl * intra + Ival + effNoiseVar σSq u)

/-- Unfolding lemma for `sinrNearOwn`. -/
theorem sinrNearOwn_def {N M K : ℕ} (P α d βk Ival σSq : ℝ) (k : Fin K)
    (u : Fin N → ℂ) (Hhat E : Matrix (Fin N) (Fin M) ℂ) (V : Matrix (Fin M) (Fin K) ℂ) :
    sinrNearOwn P α d βk Ival σSq k u Hhat E V =
      (P * pathLoss α d * ‖projMean u Hhat V k‖ ^ 2 * βk ^ 2) /
        (P * pathLoss α d *
          (‖projError u E V k‖ ^ 2 +
            ∑ i ∈ Finset.univ.erase k, ‖projMean u (Hhat + E) V i‖ ^ 2) +
          Ival + effNoiseVar σSq u) := by rfl

/-! ### 4. Outage Thresholds, Auxiliary Vectors, and Laplace Transforms (Section III) -/

/-- Distance-independent threshold `τ̄_{k̃} = (1 / (2 ^ R_{k̃} - 1) - β_k^2) β_{k̃}^2 |μ_{k̃}|^2`
(Section III.A.2). -/
def tauBarFar (Rtk βk βtk : ℝ) (μtk : ℂ) : ℝ :=
  (1 / ((2 : ℝ) ^ Rtk - 1) - βk ^ 2) * βtk ^ 2 * ‖μtk‖ ^ 2

/-- Unfolding lemma for `tauBarFar`. -/
@[simp]
theorem tauBarFar_apply (Rtk βk βtk : ℝ) (μtk : ℂ) :
    tauBarFar Rtk βk βtk μtk =
      (1 / ((2 : ℝ) ^ Rtk - 1) - βk ^ 2) * βtk ^ 2 * ‖μtk‖ ^ 2 := by rfl

/-- Conditional far-user threshold `τ_{k̃} = τ̄_{k̃} - σ_{k̃}^2 / (P ℓ(d_{k̃}))`
(Section III.A.1). -/
def tauFar (Rtk βk βtk P α d σEffSq : ℝ) (μtk : ℂ) : ℝ :=
  tauBarFar Rtk βk βtk μtk - σEffSq / (P * pathLoss α d)

/-- Unfolding lemma for `tauFar`. -/
@[simp]
theorem tauFar_apply (Rtk βk βtk P α d σEffSq : ℝ) (μtk : ℂ) :
    tauFar Rtk βk βtk P α d σEffSq μtk =
      tauBarFar Rtk βk βtk μtk - σEffSq / (P * pathLoss α d) := by rfl

/-- Distance-independent near-user threshold `θ̄ = |μ_k|^2 β^2 / (2 ^ R - 1)` (Section III.B.3). -/
def thetaBar (R β : ℝ) (μk : ℂ) : ℝ :=
  ‖μk‖ ^ 2 * β ^ 2 / ((2 : ℝ) ^ R - 1)

/-- Unfolding lemma for `thetaBar`. -/
@[simp]
theorem thetaBar_apply (R β : ℝ) (μk : ℂ) :
    thetaBar R β μk = ‖μk‖ ^ 2 * β ^ 2 / ((2 : ℝ) ^ R - 1) := by rfl

/-- Conditional near-user threshold `θ = θ̄ - σ_k^2 / (P ℓ(d_k))` (Section III.B.1). -/
def thetaCond (R β P α d σEffSq : ℝ) (μk : ℂ) : ℝ :=
  thetaBar R β μk - σEffSq / (P * pathLoss α d)

/-- Unfolding lemma for `thetaCond`. -/
@[simp]
theorem thetaCond_apply (R β P α d σEffSq : ℝ) (μk : ℂ) :
    thetaCond R β P α d σEffSq μk = thetaBar R β μk - σEffSq / (P * pathLoss α d) := by rfl

/-- Auxiliary shift vector `ν̃` (or `ν₁`): equals `β_k^2 μ_k` at coordinate `k` and `μ_i`
elsewhere (Sections III.A.1, III.B.2, IV.B). -/
def nuShift1 {K : ℕ} (k : Fin K) (βk : ℝ) (μ : Fin K → ℂ) : Fin K → ℂ :=
  fun i ↦ if i = k then ((βk ^ 2 : ℝ) : ℂ) * μ k else μ i

/-- Evaluation lemma for `nuShift1`. -/
@[simp]
theorem nuShift1_apply {K : ℕ} (k : Fin K) (βk : ℝ) (μ : Fin K → ℂ) (i : Fin K) :
    nuShift1 k βk μ i = if i = k then ((βk ^ 2 : ℝ) : ℂ) * μ k else μ i := by rfl

/-- Auxiliary shift vector `ν₂`: equals `0` at coordinate `k` and `μ_i` elsewhere
(Sections III.B.2, IV.B). -/
def nuShift2 {K : ℕ} (k : Fin K) (μ : Fin K → ℂ) : Fin K → ℂ :=
  fun i ↦ if i = k then 0 else μ i

/-- Evaluation lemma for `nuShift2`. -/
@[simp]
theorem nuShift2_apply {K : ℕ} (k : Fin K) (μ : Fin K → ℂ) (i : Fin K) :
    nuShift2 k μ i = if i = k then 0 else μ i := by rfl

/-- Shot-noise Laplace scale coefficient `ω = Γ(1 - 2/α) ((ρ_I / P) |uᴴ 1_N|^2)^(2/α)`
(eqs. (19), (38)). -/
def omegaCoeff {N : ℕ} (α ρI P : ℝ) (u : Fin N → ℂ) : ℝ :=
  Real.Gamma (1 - 2 / α) * (interferenceCoupling ρI u / P) ^ (2 / α)

/-- Unfolding lemma for `omegaCoeff`. -/
theorem omegaCoeff_def {N : ℕ} (α ρI P : ℝ) (u : Fin N → ℂ) :
    omegaCoeff α ρI P u =
      Real.Gamma (1 - 2 / α) * (interferenceCoupling ρI u / P) ^ (2 / α) := by rfl

/-- Diagonal matrix `A(s, t)` with `s β_k^2` at `(k, k)` and `s + t` elsewhere (eq. (39)). -/
def diagA {K : ℕ} (k : Fin K) (βk : ℝ) (s t : ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun i ↦ if i = k then s * ((βk ^ 2 : ℝ) : ℂ) else s + t

/-- Unfolding lemma for `diagA`. -/
theorem diagA_def {K : ℕ} (k : Fin K) (βk : ℝ) (s t : ℂ) :
    diagA k βk s t =
      Matrix.diagonal fun i ↦ if i = k then s * ((βk ^ 2 : ℝ) : ℂ) else s + t := by rfl

/-- Diagonal matrix `B(s, t)` with `s β_{k̃}^2 + t` at `(k, k)` and `0` elsewhere (eq. (40)). -/
def diagB {K : ℕ} (k : Fin K) (βtk : ℝ) (s t : ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun i ↦ if i = k then s * ((βtk ^ 2 : ℝ) : ℂ) + t else 0

/-- Unfolding lemma for `diagB`. -/
theorem diagB_def {K : ℕ} (k : Fin K) (βtk : ℝ) (s t : ℂ) :
    diagB k βtk s t =
      Matrix.diagonal fun i ↦ if i = k then s * ((βtk ^ 2 : ℝ) : ℂ) + t else 0 := by rfl

/-- Quadratic-form exponent `φ(s, t) = μᴴ A Ξ⁻¹ (B + Σ⁻¹) μ` with `Ξ = (s + t) I + Σ⁻¹`
(Section III.B.1). -/
def phiQuad {K : ℕ} (k : Fin K) (βk βtk : ℝ) (μ : Fin K → ℂ)
    (covMat : Matrix (Fin K) (Fin K) ℂ) (s t : ℂ) : ℂ :=
  let A := diagA k βk s t
  let B := diagB k βtk s t
  let Ξ := (s + t) • (1 : Matrix (Fin K) (Fin K) ℂ) + covMat⁻¹
  star μ ⬝ᵥ (A * Ξ⁻¹ * (B + covMat⁻¹)) *ᵥ μ

/-- Unfolding lemma for `phiQuad`. -/
theorem phiQuad_def {K : ℕ} (k : Fin K) (βk βtk : ℝ) (μ : Fin K → ℂ)
    (covMat : Matrix (Fin K) (Fin K) ℂ) (s t : ℂ) :
    phiQuad k βk βtk μ covMat s t =
      star μ ⬝ᵥ (diagA k βk s t *
        (((s + t) • (1 : Matrix (Fin K) (Fin K) ℂ) + covMat⁻¹)⁻¹) *
        (diagB k βtk s t + covMat⁻¹)) *ᵥ μ := by rfl

/-- Spectral far-user Laplace integrand `F_{k̃}(s)` (eq. (21)). -/
def laplaceFar {K : ℕ} (δ : Fin K → ℝ) (ζ : Fin K → ℂ) (lamB ω d α : ℝ) (s : ℂ) : ℂ :=
  ((∏ i : Fin K, Complex.exp (-(s * (‖ζ i‖ ^ 2 : ℝ)) / (1 + s * (δ i : ℂ)))) *
      Complex.exp (-((Real.pi * lamB * ω * d ^ 2 : ℝ) : ℂ) * s ^ ((2 / α : ℝ) : ℂ))) /
    (s * ∏ i : Fin K, (1 + s * (δ i : ℂ)))

/-- Unfolding lemma for `laplaceFar`. -/
theorem laplaceFar_def {K : ℕ} (δ : Fin K → ℝ) (ζ : Fin K → ℂ) (lamB ω d α : ℝ) (s : ℂ) :
    laplaceFar δ ζ lamB ω d α s =
      ((∏ i : Fin K, Complex.exp (-(s * (‖ζ i‖ ^ 2 : ℝ)) / (1 + s * (δ i : ℂ)))) *
          Complex.exp (-((Real.pi * lamB * ω * d ^ 2 : ℝ) : ℂ) * s ^ ((2 / α : ℝ) : ℂ))) /
        (s * ∏ i : Fin K, (1 + s * (δ i : ℂ))) := by rfl

/-- Spectral near-user bivariate Laplace integrand `F_k(s, t)` (eq. (47)). -/
def laplaceNear {K : ℕ} (k : Fin K) (βk βtk : ℝ) (μ : Fin K → ℂ)
    (Ψ : Matrix (Fin K) (Fin K) ℂ) (δ : Fin K → ℝ) (lamB ω d α : ℝ) (s t : ℂ) : ℂ :=
  let A := diagA k βk s t
  let B := diagB k βtk s t
  let φ := ∑ i : Fin K,
    let ψi : Fin K → ℂ := fun r ↦ Ψ r i
    ((star μ ⬝ᵥ A *ᵥ ψi) * ((δ i : ℂ) * (star ψi ⬝ᵥ B *ᵥ μ) + (star ψi ⬝ᵥ μ))) /
      (1 + (s + t) * (δ i : ℂ))
  Complex.exp (-((Real.pi * lamB * ω * d ^ 2 : ℝ) : ℂ) * (s + t) ^ ((2 / α : ℝ) : ℂ) - φ) /
    (s * t * ∏ i : Fin K, (1 + (s + t) * (δ i : ℂ)))

/-- Unfolding lemma for `laplaceNear`. -/
theorem laplaceNear_def {K : ℕ} (k : Fin K) (βk βtk : ℝ) (μ : Fin K → ℂ)
    (Ψ : Matrix (Fin K) (Fin K) ℂ) (δ : Fin K → ℝ) (lamB ω d α : ℝ) (s t : ℂ) :
    laplaceNear k βk βtk μ Ψ δ lamB ω d α s t =
      Complex.exp (-((Real.pi * lamB * ω * d ^ 2 : ℝ) : ℂ) * (s + t) ^ ((2 / α : ℝ) : ℂ) -
        ∑ i : Fin K,
          ((star μ ⬝ᵥ diagA k βk s t *ᵥ fun r ↦ Ψ r i) *
            ((δ i : ℂ) * (star (fun r ↦ Ψ r i) ⬝ᵥ diagB k βtk s t *ᵥ μ) +
              (star (fun r ↦ Ψ r i) ⬝ᵥ μ))) /
          (1 + (s + t) * (δ i : ℂ))) /
      (s * t * ∏ i : Fin K, (1 + (s + t) * (δ i : ℂ))) := by rfl

/-- Distance-averaged Laplace factor
`φ(s) = E_d[exp(-(σ_eff^2 / (P ℓ(d))) s - π λ_b ω d^2 s^(2/α))]` (eqs. (24), (55)). -/
def varphiDist (μd : Measure ℝ) (σEffSq P lamB ω α : ℝ) (s : ℂ) : ℂ :=
  ∫ d : ℝ,
    Complex.exp (-((σEffSq / P : ℝ) : ℂ) * ((d ^ α : ℝ) : ℂ) * s -
      ((Real.pi * lamB * ω * d ^ 2 : ℝ) : ℂ) * s ^ ((2 / α : ℝ) : ℂ)) ∂μd

/-- Unfolding lemma for `varphiDist`. -/
theorem varphiDist_def (μd : Measure ℝ) (σEffSq P lamB ω α : ℝ) (s : ℂ) :
    varphiDist μd σEffSq P lamB ω α s =
      ∫ d : ℝ,
        Complex.exp (-((σEffSq / P : ℝ) : ℂ) * ((d ^ α : ℝ) : ℂ) * s -
          ((Real.pi * lamB * ω * d ^ 2 : ℝ) : ℂ) * s ^ ((2 / α : ℝ) : ℂ)) ∂μd := by rfl

/-- Fox's H-function kernel factor `H_{1,1}^{1,1}(z | (0, α/2); (0, 1))` appearing in
Theorems 1–4 (eqs. (26), (30), (57), (60)), evaluated along vertical contour `c₀ ∈ (0, 2/α)`. -/
def nomaFoxH (α c₀ : ℝ) (z : ℂ) : ℂ :=
  Hypergeometric.foxH 1 1 ![0] ![α / 2] ![0] ![1] c₀ z

/-- Unfolding lemma for `nomaFoxH`. -/
theorem nomaFoxH_def (α c₀ : ℝ) (z : ℂ) :
    nomaFoxH α c₀ z = Hypergeometric.foxH 1 1 ![0] ![α / 2] ![0] ![1] c₀ z := by rfl

/-! ### 5. Conditional Outage Probabilities and Goodput (Sections III & V) -/

/-- Conditional successful decoding probability `q_{k̃|H} = Pr(log₂(1 + SINR_{k̃}) ≥ R_{k̃})`
of the far user (eq. (13)). -/
def farSuccessProb {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    (sinr : Ω → ℝ) (Rtk : ℝ) : ℝ :=
  Pmeas.real {ω | Rtk ≤ Real.logb 2 (1 + sinr ω)}

/-- Conditional outage probability `p_{k̃|H} = Pr(log₂(1 + SINR_{k̃}) < R_{k̃})` of the far
user (eq. (13)). -/
def farOutageProb {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    (sinr : Ω → ℝ) (Rtk : ℝ) : ℝ :=
  Pmeas.real {ω | Real.logb 2 (1 + sinr ω) < Rtk}

/-- Conditional successful decoding probability
`q_{k|H} = Pr(log₂(1 + SINR_{k→k̃}) ≥ R_{k̃} ∧ log₂(1 + SINR_k) ≥ R_k)` of the near user
(eq. (33)). -/
def nearSuccessProb {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    (sinrNearToFar sinrOwn : Ω → ℝ) (Rtk Rk : ℝ) : ℝ :=
  Pmeas.real {ω | Rtk ≤ Real.logb 2 (1 + sinrNearToFar ω) ∧ Rk ≤ Real.logb 2 (1 + sinrOwn ω)}

/-- Conditional outage probability
`p_{k|H} = Pr(log₂(1 + SINR_{k→k̃}) < R_{k̃} ∨ log₂(1 + SINR_k) < R_k)` of the near user
(eq. (33)). -/
def nearOutageProb {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    (sinrNearToFar sinrOwn : Ω → ℝ) (Rtk Rk : ℝ) : ℝ :=
  Pmeas.real {ω | Real.logb 2 (1 + sinrNearToFar ω) < Rtk ∨ Real.logb 2 (1 + sinrOwn ω) < Rk}

/-- Unfolding lemma for `farSuccessProb`. -/
theorem farSuccessProb_def {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    (sinr : Ω → ℝ) (Rtk : ℝ) :
    farSuccessProb Pmeas sinr Rtk = Pmeas.real {ω | Rtk ≤ Real.logb 2 (1 + sinr ω)} := by rfl

/-- Unfolding lemma for `farOutageProb`. -/
theorem farOutageProb_def {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    (sinr : Ω → ℝ) (Rtk : ℝ) :
    farOutageProb Pmeas sinr Rtk = Pmeas.real {ω | Real.logb 2 (1 + sinr ω) < Rtk} := by rfl

/-- Unfolding lemma for `nearSuccessProb`. -/
theorem nearSuccessProb_def {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    (sinrNearToFar sinrOwn : Ω → ℝ) (Rtk Rk : ℝ) :
    nearSuccessProb Pmeas sinrNearToFar sinrOwn Rtk Rk =
      Pmeas.real {ω | Rtk ≤ Real.logb 2 (1 + sinrNearToFar ω) ∧
        Rk ≤ Real.logb 2 (1 + sinrOwn ω)} := by rfl

/-- Unfolding lemma for `nearOutageProb`. -/
theorem nearOutageProb_def {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    (sinrNearToFar sinrOwn : Ω → ℝ) (Rtk Rk : ℝ) :
    nearOutageProb Pmeas sinrNearToFar sinrOwn Rtk Rk =
      Pmeas.real {ω | Real.logb 2 (1 + sinrNearToFar ω) < Rtk ∨
        Real.logb 2 (1 + sinrOwn ω) < Rk} := by rfl

/-- Complement identity `p_{k̃|H} = 1 - q_{k̃|H}` (eq. (13)). -/
theorem farOutageProb_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    [IsProbabilityMeasure Pmeas] {sinr : Ω → ℝ} (hmeas : Measurable sinr) (Rtk : ℝ) :
    farOutageProb Pmeas sinr Rtk = 1 - farSuccessProb Pmeas sinr Rtk := by
  have hlog : Measurable (fun ω ↦ Real.logb 2 (1 + sinr ω)) := by
    simpa [Real.logb] using (Real.measurable_log.comp (measurable_const.add hmeas)).div_const _
  have hs : MeasurableSet {ω | Rtk ≤ Real.logb 2 (1 + sinr ω)} :=
    measurableSet_le measurable_const hlog
  have hcompl : {ω | Real.logb 2 (1 + sinr ω) < Rtk} =
      {ω | Rtk ≤ Real.logb 2 (1 + sinr ω)}ᶜ := by
    ext ω; simp [not_le]
  rw [farOutageProb, farSuccessProb, hcompl, probReal_compl_eq_one_sub hs]

/-- Complement identity `p_{k|H} = 1 - q_{k|H}` (eq. (33)). -/
theorem nearOutageProb_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    [IsProbabilityMeasure Pmeas] {sinrNearToFar sinrOwn : Ω → ℝ}
    (h1 : Measurable sinrNearToFar) (h2 : Measurable sinrOwn) (Rtk Rk : ℝ) :
    nearOutageProb Pmeas sinrNearToFar sinrOwn Rtk Rk =
      1 - nearSuccessProb Pmeas sinrNearToFar sinrOwn Rtk Rk := by
  have hlog1 : Measurable (fun ω ↦ Real.logb 2 (1 + sinrNearToFar ω)) := by
    simpa [Real.logb] using (Real.measurable_log.comp (measurable_const.add h1)).div_const _
  have hlog2 : Measurable (fun ω ↦ Real.logb 2 (1 + sinrOwn ω)) := by
    simpa [Real.logb] using (Real.measurable_log.comp (measurable_const.add h2)).div_const _
  have hs1 : MeasurableSet {ω | Rtk ≤ Real.logb 2 (1 + sinrNearToFar ω)} :=
    measurableSet_le measurable_const hlog1
  have hs2 : MeasurableSet {ω | Rk ≤ Real.logb 2 (1 + sinrOwn ω)} :=
    measurableSet_le measurable_const hlog2
  have hcompl : {ω | Real.logb 2 (1 + sinrNearToFar ω) < Rtk ∨
        Real.logb 2 (1 + sinrOwn ω) < Rk} =
      ({ω | Rtk ≤ Real.logb 2 (1 + sinrNearToFar ω)} ∩
        {ω | Rk ≤ Real.logb 2 (1 + sinrOwn ω)})ᶜ := by
    ext ω; simp [not_le]
  rw [nearOutageProb, nearSuccessProb]
  change Pmeas.real {ω | Real.logb 2 (1 + sinrNearToFar ω) < Rtk ∨
      Real.logb 2 (1 + sinrOwn ω) < Rk} =
    1 - Pmeas.real ({ω | Rtk ≤ Real.logb 2 (1 + sinrNearToFar ω)} ∩
      {ω | Rk ≤ Real.logb 2 (1 + sinrOwn ω)})
  rw [hcompl, probReal_compl_eq_one_sub (hs1.inter hs2)]

/-- Conditional system goodput `T_{g|H} = ∑_k (R_k (1 - p_{k|H}) + R_{k̃} (1 - p_{k̃|H}))`
(eq. (72)). -/
def condGoodput {K : ℕ} (Rnear Rfar pNear pFar : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (Rnear k * (1 - pNear k) + Rfar k * (1 - pFar k))

/-- Unfolding lemma for `condGoodput`. -/
theorem condGoodput_def {K : ℕ} (Rnear Rfar pNear pFar : Fin K → ℝ) :
    condGoodput Rnear Rfar pNear pFar =
      ∑ k : Fin K, (Rnear k * (1 - pNear k) + Rfar k * (1 - pFar k)) := by rfl

end Papers.arxiv_2209_11390
