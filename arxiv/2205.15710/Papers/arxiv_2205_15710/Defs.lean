module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Zaid Abdullah,
   Pandelis Kourtessis, Steven Kisseleff, and Ioannis Krikidis, "Coverage Probability of STAR-RIS
   assisted Massive MIMO systems with Correlation and Phase Errors", arXiv:2205.15710 (v1),
   https://arxiv.org/abs/2205.15710v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Distributions.VonMises.Angle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Signal and System Models for STAR-RIS Assisted Massive MIMO

This module formalizes the signal model, passive beamforming protocols, channel models,
uniform planar array (UPA) spatial correlation matrix, phase-shift error distributions, and
cascaded channel covariance matrices from Section II and Section III.B of Anastasios
Papazafeiropoulos, Zaid Abdullah, Pandelis Kourtessis, Steven Kisseleff, and Ioannis Krikidis,
*"Coverage Probability of STAR-RIS assisted Massive MIMO systems with Correlation and Phase
Errors"* (`arXiv:2205.15710v1`):

1. **STAR-RIS modes, protocols, and passive beamforming matrices**:
   `Papers.arxiv_2205_15710.UserRegion`
   (`t` transmission vs. `r` reflection), `Papers.arxiv_2205_15710.Protocol` (energy splitting vs.
   mode
   switching), `Papers.arxiv_2205_15710.pbmMatrix`, `Papers.arxiv_2205_15710.StarRISConfig`
   enforcing energy conservation
   `β_n^t + β_n^r = 1` and phase bounds `φ_n^k ∈ [0, 2π)`,
   `Papers.arxiv_2205_15710.StarRISConfig.IsModeSwitching`
   (`β_n^k ∈ {0, 1}`), and `Papers.arxiv_2205_15710.StarRISConfig.IsConventionalRIS` (even `N`
   with `N / 2`
   transmitting-only and `N / 2` reflecting-only elements).
2. **LoS BS--RIS channel and UPA spatial correlation**: `Papers.arxiv_2205_15710.losChannelMatrix`
   (`G ∈ ℂ^{M×N}`),
   `Papers.arxiv_2205_15710.upaElementPos`, `Papers.arxiv_2205_15710.sincDistMatrix`,
   `Papers.arxiv_2205_15710.upaCorrelationMatrix`,
   `Papers.arxiv_2205_15710.normUpaCorrelationMatrix`, and the positive-semidefiniteness theorem
   `Papers.arxiv_2205_15710.posSemidef_sincDistMatrix` proved via spherical averaging over `S² ⊂
   ℝ³`.
3. **Phase-shift error laws and characteristic functions**:
   `Papers.arxiv_2205_15710.phaseErrorMatrix`,
   `Papers.arxiv_2205_15710.IsSymmetricPhaseErrorLaw`, `Papers.arxiv_2205_15710.phaseErrorCF`,
   and concrete instantiations for
   uniform phase noise (`m = 0`), zero-mean von Mises phase noise (`m = I₁(κ) / I₀(κ)`), and
   ideal phase configuration (`m = 1`).
4. **Effective correlation and cascaded covariance**:
   `Papers.arxiv_2205_15710.effectiveCorrelation`
   (`R̃_RIS = m² R_RIS + (1 - m²) I_N`) and `Papers.arxiv_2205_15710.cascadedCovariance`
   (`R̄_k = β_k G Φ_k R̃_RIS Φ_kᴴ Gᴴ`), positive semidefiniteness, and phase-shift invariance
   under uniform phase errors (`m = 0`) or uncorrelated Rayleigh fading (`R_RIS = I_N`).

## Main declarations

* `Papers.arxiv_2205_15710.UserRegion`, `Papers.arxiv_2205_15710.Protocol`,
  `Papers.arxiv_2205_15710.pbmDiag`, `Papers.arxiv_2205_15710.pbmMatrix`
* `Papers.arxiv_2205_15710.StarRISConfig`,
  `Papers.arxiv_2205_15710.StarRISConfig.IsModeSwitching`,
  `Papers.arxiv_2205_15710.StarRISConfig.IsConventionalRIS`
* `Papers.arxiv_2205_15710.losChannelMatrix`, `Papers.arxiv_2205_15710.upaElementPos`,
  `Papers.arxiv_2205_15710.sincDistMatrix`,
  `Papers.arxiv_2205_15710.upaCorrelationMatrix`,
  `Papers.arxiv_2205_15710.normUpaCorrelationMatrix`,
  `Papers.arxiv_2205_15710.posSemidef_sincDistMatrix`,
  `Papers.arxiv_2205_15710.posSemidef_upaCorrelationMatrix`
* `Papers.arxiv_2205_15710.phaseErrorMatrix`,
  `Papers.arxiv_2205_15710.IsSymmetricPhaseErrorLaw`, `Papers.arxiv_2205_15710.phaseErrorCF`,
  `Papers.arxiv_2205_15710.uniformPhaseErrorMeasure`,
  `Papers.arxiv_2205_15710.vonMisesPhaseErrorMeasure`,
  `Papers.arxiv_2205_15710.zeroPhaseErrorMeasure`
* `Papers.arxiv_2205_15710.effectiveCorrelation`, `Papers.arxiv_2205_15710.cascadedCovariance`,
  `Papers.arxiv_2205_15710.posSemidef_effectiveCorrelation`,
  `Papers.arxiv_2205_15710.posSemidef_cascadedCovariance`

## Source correspondence

* Section II.A (`\eqref{eq:1}` / Eq. (1), ES and MS protocols): `UserRegion`, `Protocol`,
  `pbmMatrix`, `StarRISConfig`, `StarRISConfig.IsModeSwitching`.
* Section III.B (Conventional RIS baseline): `StarRISConfig.IsConventionalRIS`.
* Section II.B (Eq. (2), Eq. (4) `\label{eq:Element}`, phase errors, cascaded covariance):
  `losChannelMatrix`, `upaElementPos`, `upaCorrelationMatrix`, `normUpaCorrelationMatrix`,
  `phaseErrorMatrix`, `uniformPhaseErrorMeasure`, `vonMisesPhaseErrorMeasure`,
  `effectiveCorrelation`, `cascadedCovariance`.

## Formalization Notes

* Minor typographical misprints in Eq. (2) (`\mu` printed in place of the wavelength `\lambda`,
  and missing grouping parentheses around `(m - 1)... + (n - 1)...`) and in the inline MS matrix
  expression (`\sqrt{\beta_N^t}` printed in place of `\sqrt{\beta_N^k}`) are corrected directly
  in `losChannelMatrix` and `StarRISConfig.pbm`.
* See `Papers/arxiv_2205_15710/README.md` (`## Formalization Notes`) for mathematical discrepancies
  in the cascaded channel distribution, coverage binomial expansion, and gradient formulas.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal InnerProductSpace

namespace Papers.arxiv_2205_15710

/-! ### Section 1: User Regions, Operating Protocols, and Passive Beamforming Matrices -/

/-- The spatial region served by a STAR-RIS element: transmission (`t`, behind the RIS) or
reflection (`r`, in front of the RIS). -/
inductive UserRegion : Type where
  | transmit : UserRegion
  | reflect : UserRegion
  deriving DecidableEq, Inhabited

instance : Fintype UserRegion where
  elems := {.transmit, .reflect}
  complete x := by cases x <;> simp

/-- The opposite spatial region (`transmit ↔ reflect`). -/
def UserRegion.other : UserRegion → UserRegion
  | .transmit => .reflect
  | .reflect => .transmit

@[simp, grind =]
lemma UserRegion.other_transmit : UserRegion.transmit.other = .reflect := rfl

@[simp, grind =]
lemma UserRegion.other_reflect : UserRegion.reflect.other = .transmit := rfl

@[simp, grind =]
lemma UserRegion.other_other (k : UserRegion) : k.other.other = k := by
  cases k <;> rfl

/-- Operating protocol for a STAR-RIS: Energy Splitting (`ES`) or Mode Switching (`MS`). -/
inductive Protocol : Type where
  | energySplitting : Protocol
  | modeSwitching : Protocol
  deriving DecidableEq, Inhabited

instance : Fintype Protocol where
  elems := {.energySplitting, .modeSwitching}
  complete x := by cases x <;> simp

/-- Diagonal vector `[√(β₁) e^{j φ₁}, …, √(β_N) e^{j φ_N}]` of a passive beamforming matrix. -/
def pbmDiag {N : ℕ} (β φ : Fin N → ℝ) : Fin N → ℂ :=
  fun n ↦ (Real.sqrt (β n) : ℂ) * Complex.exp (Complex.I * (φ n : ℂ))

lemma pbmDiag_def {N : ℕ} (β φ : Fin N → ℝ) :
    pbmDiag β φ = fun n ↦ (Real.sqrt (β n) : ℂ) * Complex.exp (Complex.I * (φ n : ℂ)) := rfl

@[simp, grind =]
lemma pbmDiag_apply {N : ℕ} (β φ : Fin N → ℝ) (n : Fin N) :
    pbmDiag β φ n = (Real.sqrt (β n) : ℂ) * Complex.exp (Complex.I * (φ n : ℂ)) := rfl

/-- Passive beamforming matrix `Φ_k = diag(√(β₁^k) e^{j φ₁^k}, …, √(β_N^k) e^{j φ_N^k})`. -/
def pbmMatrix {N : ℕ} (β φ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (pbmDiag β φ)

lemma pbmMatrix_def {N : ℕ} (β φ : Fin N → ℝ) :
    pbmMatrix β φ = Matrix.diagonal (pbmDiag β φ) := rfl

@[simp, grind =]
lemma pbmMatrix_apply {N : ℕ} (β φ : Fin N → ℝ) (i j : Fin N) :
    pbmMatrix β φ i j = if i = j then pbmDiag β φ i else 0 := by
  simp [pbmMatrix, Matrix.diagonal]

/-- For nonnegative amplitudes `β`, `Φ * Φᴴ = diag(β)`. -/
theorem pbmMatrix_mul_conjTranspose {N : ℕ} {β : Fin N → ℝ} (hβ : ∀ n, 0 ≤ β n)
    (φ : Fin N → ℝ) :
    pbmMatrix β φ * (pbmMatrix β φ)ᴴ = Matrix.diagonal (fun n ↦ (β n : ℂ)) := by
  rw [pbmMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext n
  simp only [Pi.star_apply, pbmDiag_apply]
  have hexp : Complex.exp (Complex.I * (φ n : ℂ)) *
      star (Complex.exp (Complex.I * (φ n : ℂ))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc
    (Real.sqrt (β n) : ℂ) * Complex.exp (Complex.I * (φ n : ℂ)) *
        star ((Real.sqrt (β n) : ℂ) * Complex.exp (Complex.I * (φ n : ℂ)))
      = ((Real.sqrt (β n) : ℂ) * star (Real.sqrt (β n) : ℂ)) *
          (Complex.exp (Complex.I * (φ n : ℂ)) *
            star (Complex.exp (Complex.I * (φ n : ℂ)))) := by
        rw [star_mul]; ring
    _ = ((Real.sqrt (β n) ^ 2 : ℝ) : ℂ) * 1 := by
        rw [hexp, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
    _ = (β n : ℂ) := by
        rw [mul_one, Real.sq_sqrt (hβ n)]

/-- Trace of `Φ * Φᴴ` equals `∑ n, β n` when all `β n ≥ 0`. -/
theorem trace_pbmMatrix_mul_conjTranspose {N : ℕ} {β : Fin N → ℝ} (hβ : ∀ n, 0 ≤ β n)
    (φ : Fin N → ℝ) :
    (pbmMatrix β φ * (pbmMatrix β φ)ᴴ).trace = ∑ n : Fin N, (β n : ℂ) := by
  rw [pbmMatrix_mul_conjTranspose hβ φ, Matrix.trace_diagonal]

/-- Feasible passive beamforming configuration of an `N`-element STAR-RIS under the Energy
Splitting (ES) constraints `β_n^t, β_n^r ∈ [0, 1]`, `β_n^t + β_n^r = 1`, and
`φ_n^t, φ_n^r ∈ [0, 2π)`. -/
@[ext]
structure StarRISConfig (N : ℕ) where
  /-- Transmission and reflection amplitude coefficients `β_n^k ∈ [0, 1]`. -/
  amp : UserRegion → Fin N → ℝ
  /-- Transmission and reflection phase shifts `φ_n^k ∈ [0, 2π)`. -/
  phase : UserRegion → Fin N → ℝ
  /-- Nonnegativity of amplitude coefficients. -/
  amp_nonneg : ∀ k n, 0 ≤ amp k n
  /-- Unit upper bound on amplitude coefficients. -/
  amp_le_one : ∀ k n, amp k n ≤ 1
  /-- Law of energy conservation `β_n^t + β_n^r = 1` at each RIS element. -/
  energy_conservation : ∀ n, amp .transmit n + amp .reflect n = 1
  /-- Phase shifts lie in `[0, 2π)`. -/
  phase_mem_Ico : ∀ k n, phase k n ∈ Set.Ico 0 (2 * Real.pi)

namespace StarRISConfig

/-- Passive beamforming matrix `Φ_k` associated with region `k`. -/
def pbm {N : ℕ} (cfg : StarRISConfig N) (k : UserRegion) : Matrix (Fin N) (Fin N) ℂ :=
  pbmMatrix (cfg.amp k) (cfg.phase k)

lemma pbm_def {N : ℕ} (cfg : StarRISConfig N) (k : UserRegion) :
    cfg.pbm k = pbmMatrix (cfg.amp k) (cfg.phase k) := rfl

/-- `Φ_k * Φ_kᴴ = diag(β^k)` for any feasible STAR-RIS configuration. -/
theorem pbm_mul_conjTranspose {N : ℕ} (cfg : StarRISConfig N) (k : UserRegion) :
    cfg.pbm k * (cfg.pbm k)ᴴ = Matrix.diagonal (fun n ↦ (cfg.amp k n : ℂ)) :=
  pbmMatrix_mul_conjTranspose (cfg.amp_nonneg k) (cfg.phase k)

/-- Matrix energy conservation `Φ_t Φ_tᴴ + Φ_r Φ_rᴴ = I_N`. -/
theorem pbm_energy_sum {N : ℕ} (cfg : StarRISConfig N) :
    cfg.pbm .transmit * (cfg.pbm .transmit)ᴴ + cfg.pbm .reflect * (cfg.pbm .reflect)ᴴ = 1 := by
  rw [cfg.pbm_mul_conjTranspose .transmit, cfg.pbm_mul_conjTranspose .reflect]
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    exact_mod_cast cfg.energy_conservation i
  · simp

/-- Mode Switching (MS) predicate: binary amplitude coefficients `β_n^k ∈ {0, 1}`. -/
def IsModeSwitching {N : ℕ} (cfg : StarRISConfig N) : Prop :=
  ∀ k n, cfg.amp k n = 0 ∨ cfg.amp k n = 1

lemma isModeSwitching_def {N : ℕ} (cfg : StarRISConfig N) :
    cfg.IsModeSwitching ↔ ∀ k n, cfg.amp k n = 0 ∨ cfg.amp k n = 1 := Iff.rfl

/-- Under Mode Switching, `Φ_k * Φ_kᴴ` is an orthogonal projector (`(Φ_k Φ_kᴴ)² = Φ_k Φ_kᴴ`). -/
theorem IsModeSwitching.pbm_proj {N : ℕ} {cfg : StarRISConfig N}
    (hms : cfg.IsModeSwitching) (k : UserRegion) :
    (cfg.pbm k * (cfg.pbm k)ᴴ) * (cfg.pbm k * (cfg.pbm k)ᴴ) = cfg.pbm k * (cfg.pbm k)ᴴ := by
  rw [cfg.pbm_mul_conjTranspose k, Matrix.diagonal_mul_diagonal]
  congr 1
  funext n
  rcases hms k n with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Conventional RIS baseline (Section III.B): `N` is even and partitioned into `N / 2`
transmitting-only elements (`S`) and `N / 2` reflecting-only elements (`Sᶜ`). -/
def IsConventionalRIS {N : ℕ} (cfg : StarRISConfig N) (S : Finset (Fin N)) : Prop :=
  2 * S.card = N ∧
    ∀ n, cfg.amp .transmit n = (if n ∈ S then 1 else 0) ∧
         cfg.amp .reflect n = (if n ∈ S then 0 else 1)

lemma isConventionalRIS_def {N : ℕ} (cfg : StarRISConfig N) (S : Finset (Fin N)) :
    cfg.IsConventionalRIS S ↔
      2 * S.card = N ∧
        ∀ n, cfg.amp .transmit n = (if n ∈ S then 1 else 0) ∧
             cfg.amp .reflect n = (if n ∈ S then 0 else 1) := Iff.rfl

/-- Every conventional RIS configuration is a special case of Mode Switching. -/
theorem IsConventionalRIS.isModeSwitching {N : ℕ} {cfg : StarRISConfig N}
    {S : Finset (Fin N)} (hconv : cfg.IsConventionalRIS S) :
    cfg.IsModeSwitching := by
  intro k n
  obtain ⟨ht, hr⟩ := hconv.2 n
  cases k
  · by_cases hn : n ∈ S <;> simp [ht, hn]
  · by_cases hn : n ∈ S <;> simp [hr, hn]

/-- Feasibility predicate of `cfg` for protocol `proto`. -/
def IsFeasibleFor {N : ℕ} (cfg : StarRISConfig N) (proto : Protocol) : Prop :=
  match proto with
  | .energySplitting => True
  | .modeSwitching => cfg.IsModeSwitching

@[simp, grind =]
lemma isFeasibleFor_energySplitting {N : ℕ} (cfg : StarRISConfig N) :
    cfg.IsFeasibleFor .energySplitting ↔ True := Iff.rfl

@[simp, grind =]
lemma isFeasibleFor_modeSwitching {N : ℕ} (cfg : StarRISConfig N) :
    cfg.IsFeasibleFor .modeSwitching ↔ cfg.IsModeSwitching := Iff.rfl

end StarRISConfig

/-! ### Section 2: LoS BS--RIS Channel and UPA Spatial Correlation Matrix -/

/-- Line-of-sight (LoS) BS--RIS channel matrix `G ∈ ℂ^{M × N}` from Eq. (2):
`[G]_{m, n} = √(β_g) exp(j (2π / λ) (m d_BS sin θ_{1,n} sin ψ_{1,n}`
`+ n d_RIS sin θ_{2,m} sin ψ_{2,m}))`,
using 0-based indices `m : Fin M`, `n : Fin N`. -/
def losChannelMatrix (M N : ℕ) (β_g lam d_BS d_RIS : ℝ)
    (θ₁ ψ₁ : Fin N → ℝ) (θ₂ ψ₂ : Fin M → ℝ) : Matrix (Fin M) (Fin N) ℂ :=
  fun m n ↦
    (Real.sqrt β_g : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi / lam *
        (((m : ℕ) : ℝ) * d_BS * Real.sin (θ₁ n) * Real.sin (ψ₁ n) +
         ((n : ℕ) : ℝ) * d_RIS * Real.sin (θ₂ m) * Real.sin (ψ₂ m)) : ℝ) : ℂ))

lemma losChannelMatrix_def (M N : ℕ) (β_g lam d_BS d_RIS : ℝ)
    (θ₁ ψ₁ : Fin N → ℝ) (θ₂ ψ₂ : Fin M → ℝ) :
    losChannelMatrix M N β_g lam d_BS d_RIS θ₁ ψ₁ θ₂ ψ₂ =
      fun (m : Fin M) (n : Fin N) ↦
        (Real.sqrt β_g : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi / lam *
            (((m : ℕ) : ℝ) * d_BS * Real.sin (θ₁ n) * Real.sin (ψ₁ n) +
             ((n : ℕ) : ℝ) * d_RIS * Real.sin (θ₂ m) * Real.sin (ψ₂ m)) : ℝ) : ℂ)) := rfl

@[simp, grind =]
lemma losChannelMatrix_apply (M N : ℕ) (β_g lam d_BS d_RIS : ℝ)
    (θ₁ ψ₁ : Fin N → ℝ) (θ₂ ψ₂ : Fin M → ℝ) (m : Fin M) (n : Fin N) :
    losChannelMatrix M N β_g lam d_BS d_RIS θ₁ ψ₁ θ₂ ψ₂ m n =
      (Real.sqrt β_g : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi / lam *
          (((m : ℕ) : ℝ) * d_BS * Real.sin (θ₁ n) * Real.sin (ψ₁ n) +
           ((n : ℕ) : ℝ) * d_RIS * Real.sin (θ₂ m) * Real.sin (ψ₂ m)) : ℝ) : ℂ)) := rfl

/-- Every entry of the LoS BS--RIS matrix `G` has modulus `√(β_g)` for `β_g ≥ 0`. -/
theorem norm_losChannelMatrix_apply {M N : ℕ} (β_g : ℝ)
    (lam d_BS d_RIS : ℝ) (θ₁ ψ₁ : Fin N → ℝ) (θ₂ ψ₂ : Fin M → ℝ)
    (m : Fin M) (n : Fin N) :
    ‖losChannelMatrix M N β_g lam d_BS d_RIS θ₁ ψ₁ θ₂ ψ₂ m n‖ = Real.sqrt β_g := by
  rw [losChannelMatrix_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg β_g), Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Trace of `G * Gᴴ` equals `M * N * β_g` for `β_g ≥ 0`. -/
theorem trace_losChannelMatrix_mul_conjTranspose {M N : ℕ} {β_g : ℝ} (hβ : 0 ≤ β_g)
    (lam d_BS d_RIS : ℝ) (θ₁ ψ₁ : Fin N → ℝ) (θ₂ ψ₂ : Fin M → ℝ) :
    (losChannelMatrix M N β_g lam d_BS d_RIS θ₁ ψ₁ θ₂ ψ₂ *
      (losChannelMatrix M N β_g lam d_BS d_RIS θ₁ ψ₁ θ₂ ψ₂)ᴴ).trace =
        ((M * N : ℕ) : ℂ) * (β_g : ℂ) := by
  have htrace :
      (losChannelMatrix M N β_g lam d_BS d_RIS θ₁ ψ₁ θ₂ ψ₂ *
        (losChannelMatrix M N β_g lam d_BS d_RIS θ₁ ψ₁ θ₂ ψ₂)ᴴ).trace =
        ∑ m : Fin M, ∑ n : Fin N,
          (‖losChannelMatrix M N β_g lam d_BS d_RIS θ₁ ψ₁ θ₂ ψ₂ m n‖ ^ 2 : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hentry (m : Fin M) (n : Fin N) :
      (‖losChannelMatrix M N β_g lam d_BS d_RIS θ₁ ψ₁ θ₂ ψ₂ m n‖ ^ 2 : ℂ) = (β_g : ℂ) := by
    rw [norm_losChannelMatrix_apply, ← Complex.ofReal_pow, Real.sq_sqrt hβ]
  rw [htrace]
  simp only [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  ring

/-- 3D UPA element position vector `u_n = [0, (n mod N_H) d_H, ⌊n / N_H⌋ d_V]ᵀ ∈ ℝ³`
for 0-based element index `n : ℕ`. -/
def upaElementPos (N_H : ℕ) (d_H d_V : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, ((n % N_H : ℕ) : ℝ) * d_H, ((n / N_H : ℕ) : ℝ) * d_V]

lemma upaElementPos_def (N_H : ℕ) (d_H d_V : ℝ) (n : ℕ) :
    upaElementPos N_H d_H d_V n =
      WithLp.toLp 2 ![0, ((n % N_H : ℕ) : ℝ) * d_H, ((n / N_H : ℕ) : ℝ) * d_V] := rfl

@[simp, grind =]
lemma upaElementPos_apply_zero (N_H : ℕ) (d_H d_V : ℝ) (n : ℕ) :
    upaElementPos N_H d_H d_V n 0 = 0 := rfl

@[simp, grind =]
lemma upaElementPos_apply_one (N_H : ℕ) (d_H d_V : ℝ) (n : ℕ) :
    upaElementPos N_H d_H d_V n 1 = ((n % N_H : ℕ) : ℝ) * d_H := rfl

@[simp, grind =]
lemma upaElementPos_apply_two (N_H : ℕ) (d_H d_V : ℝ) (n : ℕ) :
    upaElementPos N_H d_H d_V n 2 = ((n / N_H : ℕ) : ℝ) * d_V := rfl

/-- Isotropic 3D sinc kernel matrix `M_{i,j} = sinc(c ‖u_i - u_j‖)` for points `u_i ∈ ℝ³`. -/
def sincDistMatrix {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun i j ↦ (Real.sinc (c * ‖u i - u j‖) : ℂ)

lemma sincDistMatrix_def {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    sincDistMatrix u c = fun i j ↦ (Real.sinc (c * ‖u i - u j‖) : ℂ) := rfl

@[simp, grind =]
lemma sincDistMatrix_apply {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (i j : Fin N) :
    sincDistMatrix u c i j = (Real.sinc (c * ‖u i - u j‖) : ℂ) := rfl

private lemma integral_exp_I_mul_inner_sphere (v : EuclideanSpace ℝ (Fin 3)) :
    (∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Complex.exp (Complex.I * (inner ℝ v (ω : EuclideanSpace ℝ (Fin 3)) : ℂ))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      (Real.sinc ‖v‖ : ℂ) := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure hd v
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hmap
  norm_num only [show ((3 : ℝ) - 1) / 2 = 1 by norm_num] at hmap
  have h1 : (∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Complex.exp (Complex.I * (inner ℝ v (ω : EuclideanSpace ℝ (Fin 3)) : ℂ))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      ∫ y : ℝ, Complex.exp (Complex.I * (y : ℂ))
        ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
          (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            inner ℝ v (ω : EuclideanSpace ℝ (Fin 3)))) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [h1, hmap, integral_map (by fun_prop) (by fun_prop)]
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul zero_lt_one zero_lt_one]
  have hbeta : ProbabilityTheory.beta 1 1 = 1 := by
    rw [ProbabilityTheory.beta]
    norm_num [Real.Gamma_one]
  simp only [hbeta, one_div_one, sub_self, Real.rpow_zero, mul_one, one_smul]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hv : ‖v‖ = 0
  · simp [hv, Real.sinc_zero]
  · have harg (x : ℝ) : Complex.I * ((‖v‖ * (-1 + 2 * x) : ℝ) : ℂ) =
        (2 * (‖v‖ : ℂ) * Complex.I) * (x : ℂ) + (-(‖v‖ : ℂ) * Complex.I) := by
      push_cast; ring
    have hc : (2 * (‖v‖ : ℂ) * Complex.I) ≠ 0 := by
      simp [hv, Complex.I_ne_zero]
    have hint : (∫ x in (0 : ℝ)..1,
        Complex.exp ((2 * (‖v‖ : ℂ) * Complex.I) * (x : ℂ) + (-(‖v‖ : ℂ) * Complex.I))) =
        (Complex.exp ((2 * (‖v‖ : ℂ) * Complex.I) * (1 : ℝ) + (-(‖v‖ : ℂ) * Complex.I)) -
         Complex.exp ((2 * (‖v‖ : ℂ) * Complex.I) * (0 : ℝ) + (-(‖v‖ : ℂ) * Complex.I))) /
          (2 * (‖v‖ : ℂ) * Complex.I) := by
      have hderiv (x : ℝ) : HasDerivAt
          (fun t : ℝ ↦ Complex.exp ((2 * (‖v‖ : ℂ) * Complex.I) * (t : ℂ) +
            (-(‖v‖ : ℂ) * Complex.I)) / (2 * (‖v‖ : ℂ) * Complex.I))
          (Complex.exp ((2 * (‖v‖ : ℂ) * Complex.I) * (x : ℂ) + (-(‖v‖ : ℂ) * Complex.I))) x := by
        have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x :=
          Complex.ofRealCLM.hasDerivAt
        have hd2 := (hd1.const_mul (2 * (‖v‖ : ℂ) * Complex.I)).add_const (-(‖v‖ : ℂ) * Complex.I)
        convert (hd2.cexp).div_const (2 * (‖v‖ : ℂ) * Complex.I) using 1
        field_simp [hc]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
        (Continuous.intervalIntegrable (by fun_prop) 0 1), sub_div]
    have hcongr : (∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((‖v‖ * (-1 + 2 * x) : ℝ) : ℂ))) =
        ∫ x in (0 : ℝ)..1,
          Complex.exp ((2 * (‖v‖ : ℂ) * Complex.I) * (x : ℂ) + (-(‖v‖ : ℂ) * Complex.I)) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [harg x]
    have he1 : (2 * (‖v‖ : ℂ) * Complex.I) * (1 : ℝ) + (-(‖v‖ : ℂ) * Complex.I) =
        (‖v‖ : ℂ) * Complex.I := by push_cast; ring
    have he0 : (2 * (‖v‖ : ℂ) * Complex.I) * (0 : ℝ) + (-(‖v‖ : ℂ) * Complex.I) =
        -((‖v‖ : ℂ) * Complex.I) := by push_cast; ring
    have he_pos := Complex.exp_mul_I (‖v‖ : ℂ)
    have he_neg : Complex.exp (-((‖v‖ : ℂ) * Complex.I)) =
        Complex.cos (‖v‖ : ℂ) - Complex.sin (‖v‖ : ℂ) * Complex.I := by
      rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hcongr, hint, he1, he0, he_pos, he_neg, Real.sinc_of_ne_zero hv, Complex.ofReal_div,
      Complex.ofReal_sin]
    have hdiff :
        (Complex.cos ↑‖v‖ + Complex.sin ↑‖v‖ * Complex.I) -
          (Complex.cos ↑‖v‖ - Complex.sin ↑‖v‖ * Complex.I) =
          2 * Complex.sin ↑‖v‖ * Complex.I := by ring
    rw [hdiff]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    calc
      2 * Complex.sin ↑‖v‖ * Complex.I / (2 * ↑‖v‖ * Complex.I)
        = (Complex.sin ↑‖v‖ / ↑‖v‖) * ((2 * Complex.I) / (2 * Complex.I)) := by ring
      _ = Complex.sin ↑‖v‖ / ↑‖v‖ := by rw [div_self (by simp [hI]), mul_one]

/-- Any 3D isotropic sinc distance matrix `M_{i,j} = sinc(c ‖u_i - u_j‖)` is Hermitian positive
semidefinite. -/
theorem posSemidef_sincDistMatrix {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (sincDistMatrix u c).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [sincDistMatrix, norm_sub_rev]
  · intro x
    let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
    let f : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ := fun i ω ↦
      x i * Complex.exp (Complex.I * ((c * inner ℝ (u i) (ω : EuclideanSpace ℝ (Fin 3)) : ℝ) : ℂ))
    have hpair_int (i j : Fin N) : Integrable (fun ω ↦ star (f i ω) * f j ω) μ := by
      have hcont : Continuous (fun ω ↦ star (f i ω) * f j ω) := by
        unfold f
        fun_prop
      exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hquad : star x ⬝ᵥ (sincDistMatrix u c *ᵥ x) =
        ((∫ ω, ‖∑ i : Fin N, f i ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      have hexpand (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          ((‖∑ i : Fin N, f i ω‖ ^ 2 : ℝ) : ℂ) =
            ∑ i : Fin N, ∑ j : Fin N, star (f i ω) * f j ω := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def,
          star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
      have hterm (i j : Fin N) :
          ∫ ω, star (f i ω) * f j ω ∂μ = star (x i) * sincDistMatrix u c i j * x j := by
        have hfn : (fun ω ↦ star (f i ω) * f j ω) =
            fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              (star (x i) * x j) *
                Complex.exp (Complex.I *
                  ((inner ℝ (c • (u j - u i)) (ω : EuclideanSpace ℝ (Fin 3)) : ℝ) : ℂ)) := by
          funext ω
          simp only [f, star_mul, Complex.star_def, ← Complex.exp_conj, map_mul,
            Complex.conj_I, Complex.conj_ofReal, neg_mul]
          have hinner : inner ℝ (c • (u j - u i)) (ω : EuclideanSpace ℝ (Fin 3)) =
              -(c * inner ℝ (u i) (ω : EuclideanSpace ℝ (Fin 3))) +
                c * inner ℝ (u j) (ω : EuclideanSpace ℝ (Fin 3)) := by
            rw [inner_smul_left, inner_sub_left]
            simp only [RCLike.conj_to_real]
            ring
          calc
            Complex.exp (-(Complex.I * ((c * inner ℝ (u i) ↑ω : ℝ) : ℂ))) * star (x i) *
                (x j * Complex.exp (Complex.I * ((c * inner ℝ (u j) ↑ω : ℝ) : ℂ)))
              = (star (x i) * x j) *
                  (Complex.exp (-(Complex.I * ((c * inner ℝ (u i) ↑ω : ℝ) : ℂ))) *
                    Complex.exp (Complex.I * ((c * inner ℝ (u j) ↑ω : ℝ) : ℂ))) := by ring
            _ = (star (x i) * x j) *
                  Complex.exp (Complex.I * ((inner ℝ (c • (u j - u i)) ↑ω : ℝ) : ℂ)) := by
                rw [← Complex.exp_add, hinner]
                congr 2
                push_cast
                ring
        rw [hfn, integral_const_mul, integral_exp_I_mul_inner_sphere, norm_smul, Real.norm_eq_abs,
          norm_sub_rev]
        have heven : Real.sinc (|c| * ‖u i - u j‖) = Real.sinc (c * ‖u i - u j‖) := by
          rcases le_or_gt 0 c with hc | hc
          · rw [abs_of_nonneg hc]
          · rw [abs_of_neg hc, neg_mul, Real.sinc_neg]
        rw [heven, sincDistMatrix_apply]
        ring
      have hcast_int :
          ((∫ ω, ‖∑ i : Fin N, f i ω‖ ^ 2 ∂μ : ℝ) : ℂ) =
            ∫ ω, ((‖∑ i : Fin N, f i ω‖ ^ 2 : ℝ) : ℂ) ∂μ :=
        (_root_.integral_ofReal (μ := μ) (f := fun ω ↦ ‖∑ i : Fin N, f i ω‖ ^ 2)).symm
      rw [hcast_int]
      simp_rw [hexpand]
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hpair_int i j]
      simp_rw [fun i ↦ integral_finsetSum Finset.univ fun j _ ↦ hpair_int i j, hterm]
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [hquad]
    exact Complex.zero_le_real.mpr (integral_nonneg fun ω ↦ sq_nonneg _)

/-- Signal-processing normalized sinc function `sinc(x) = sin(π x) / (π x)` (with `sinc(0) = 1`),
as used in `[Bjoernson2020]` and Eq. (4). -/
def normalizedSinc (x : ℝ) : ℝ :=
  Real.sinc (Real.pi * x)

lemma normalizedSinc_def (x : ℝ) : normalizedSinc x = Real.sinc (Real.pi * x) := rfl

@[simp, grind =]
lemma normalizedSinc_zero : normalizedSinc 0 = 1 := by
  simp [normalizedSinc]

/-- UPA spatial correlation matrix `R_RIS` from Eq. (4):
`r_{ij} = d_H d_V sinc(2 ‖u_i - u_j‖ / λ)` with normalized `sinc(x) = sin(π x) / (π x)`
(`2π ‖u_i - u_j‖ / λ`, matching `[Bjoernson2020]`). -/
def upaCorrelationMatrix (N N_H : ℕ) (d_H d_V lam : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((d_H * d_V : ℝ) : ℂ) •
    sincDistMatrix (fun n : Fin N ↦ upaElementPos N_H d_H d_V n) (2 * Real.pi / lam)

lemma upaCorrelationMatrix_def (N N_H : ℕ) (d_H d_V lam : ℝ) :
    upaCorrelationMatrix N N_H d_H d_V lam =
      ((d_H * d_V : ℝ) : ℂ) •
        sincDistMatrix (fun n : Fin N ↦ upaElementPos N_H d_H d_V n) (2 * Real.pi / lam) := rfl

@[simp, grind =]
lemma upaCorrelationMatrix_apply (N N_H : ℕ) (d_H d_V lam : ℝ) (i j : Fin N) :
    upaCorrelationMatrix N N_H d_H d_V lam i j =
      ((d_H * d_V *
        normalizedSinc (2 * ‖upaElementPos N_H d_H d_V i - upaElementPos N_H d_H d_V j‖ / lam) :
          ℝ) : ℂ) := by
  simp only [upaCorrelationMatrix, Matrix.smul_apply, sincDistMatrix_apply, normalizedSinc_def,
    smul_eq_mul, ← Complex.ofReal_mul]
  congr 3
  ring

/-- Unit-diagonal normalized UPA spatial correlation matrix `r_{ij} = sinc(2 ‖u_i - u_j‖ / λ)`
(with normalized `sinc(x) = sin(π x) / (π x)`) satisfying `r_{ii} = 1` and `tr(R_RIS) = N`. -/
def normUpaCorrelationMatrix (N N_H : ℕ) (d_H d_V lam : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  sincDistMatrix (fun n : Fin N ↦ upaElementPos N_H d_H d_V n) (2 * Real.pi / lam)

lemma normUpaCorrelationMatrix_def (N N_H : ℕ) (d_H d_V lam : ℝ) :
    normUpaCorrelationMatrix N N_H d_H d_V lam =
      sincDistMatrix (fun n : Fin N ↦ upaElementPos N_H d_H d_V n) (2 * Real.pi / lam) := rfl

@[simp, grind =]
lemma normUpaCorrelationMatrix_diag (N N_H : ℕ) (d_H d_V lam : ℝ) (i : Fin N) :
    normUpaCorrelationMatrix N N_H d_H d_V lam i i = 1 := by
  simp [normUpaCorrelationMatrix, Real.sinc_zero]

/-- Trace of `normUpaCorrelationMatrix` equals `N`. -/
theorem trace_normUpaCorrelationMatrix (N N_H : ℕ) (d_H d_V lam : ℝ) :
    (normUpaCorrelationMatrix N N_H d_H d_V lam).trace = (N : ℂ) := by
  simp [Matrix.trace]

/-- Trace of `upaCorrelationMatrix` equals `N * d_H * d_V`. -/
theorem trace_upaCorrelationMatrix (N N_H : ℕ) (d_H d_V lam : ℝ) :
    (upaCorrelationMatrix N N_H d_H d_V lam).trace = (N : ℂ) * ((d_H * d_V : ℝ) : ℂ) := by
  rw [upaCorrelationMatrix, Matrix.trace_smul]
  change ((d_H * d_V : ℝ) : ℂ) • (normUpaCorrelationMatrix N N_H d_H d_V lam).trace = _
  rw [trace_normUpaCorrelationMatrix, smul_eq_mul, mul_comm]

/-- `normUpaCorrelationMatrix` is Hermitian positive semidefinite for all parameters. -/
theorem posSemidef_normUpaCorrelationMatrix (N N_H : ℕ) (d_H d_V lam : ℝ) :
    (normUpaCorrelationMatrix N N_H d_H d_V lam).PosSemidef :=
  posSemidef_sincDistMatrix _ _

/-- `upaCorrelationMatrix` is Hermitian positive semidefinite whenever `d_H ≥ 0` and `d_V ≥ 0`. -/
theorem posSemidef_upaCorrelationMatrix (N N_H : ℕ) {d_H d_V : ℝ}
    (hdH : 0 ≤ d_H) (hdV : 0 ≤ d_V) (lam : ℝ) :
    (upaCorrelationMatrix N N_H d_H d_V lam).PosSemidef :=
  (posSemidef_normUpaCorrelationMatrix N N_H d_H d_V lam).smul
    (Complex.zero_le_real.mpr (mul_nonneg hdH hdV))

/-! ### Section 3: Phase-Shift Errors and Characteristic Functions -/

/-- Diagonal phase-shift error matrix `Φ̃_k = diag(e^{j φ̃₁^k}, …, e^{j φ̃_N^k})`. -/
def phaseErrorMatrix {N : ℕ} (φ_err : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * (φ_err n : ℂ)))

lemma phaseErrorMatrix_def {N : ℕ} (φ_err : Fin N → ℝ) :
    phaseErrorMatrix φ_err =
      Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * (φ_err n : ℂ))) := rfl

@[simp, grind =]
lemma phaseErrorMatrix_apply {N : ℕ} (φ_err : Fin N → ℝ) (i j : Fin N) :
    phaseErrorMatrix φ_err i j =
      if i = j then Complex.exp (Complex.I * (φ_err i : ℂ)) else 0 := by
  simp [phaseErrorMatrix, Matrix.diagonal]

/-- `Φ̃_k` is unitary: `Φ̃_k * Φ̃_kᴴ = I_N`. -/
theorem phaseErrorMatrix_mul_conjTranspose {N : ℕ} (φ_err : Fin N → ℝ) :
    phaseErrorMatrix φ_err * (phaseErrorMatrix φ_err)ᴴ = 1 := by
  rw [phaseErrorMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext n
  simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, neg_mul]
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- Symmetric phase-shift error probability distribution supported on `[-π, π)`. -/
def IsSymmetricPhaseErrorLaw (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ν (Set.Ico (-Real.pi) Real.pi)ᶜ = 0 ∧ ν.map Neg.neg = ν

/-- Real characteristic function value `m = Re(𝔼[e^{j φ̃}])` of a phase-error law `ν`. -/
def phaseErrorCF (ν : Measure ℝ) : ℝ :=
  (∫ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) ∂ν).re

lemma phaseErrorCF_def (ν : Measure ℝ) :
    phaseErrorCF ν = (∫ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) ∂ν).re := rfl

/-- For any symmetric phase-error probability law, `𝔼[e^{j φ̃}] = m` is purely real. -/
theorem IsSymmetricPhaseErrorLaw.integral_exp_eq_ofReal_cf {ν : Measure ℝ}
    (hν : IsSymmetricPhaseErrorLaw ν) :
    (∫ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) ∂ν) = (phaseErrorCF ν : ℂ) := by
  have hint : Integrable (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) ν := by
    have : IsProbabilityMeasure ν := hν.1
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun θ ↦ ?_)
    rw [Complex.norm_exp_I_mul_ofReal]
  have hneg : (∫ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) ∂ν) =
      ∫ θ : ℝ, Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) ∂ν := by
    conv_lhs => rw [← hν.2.2]
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
  have him : (∫ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) ∂ν).im = 0 := by
    have hint_neg : Integrable (fun θ : ℝ ↦ Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) ν := by
      have : IsProbabilityMeasure ν := hν.1
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun θ ↦ ?_)
      rw [Complex.norm_exp_I_mul_ofReal]
    have h1 := congrArg Complex.im hneg
    simp only [← RCLike.im_eq_complex_im] at h1
    rw [← integral_im hint, ← integral_im hint_neg] at h1
    simp only [RCLike.im_eq_complex_im] at h1
    have h2 : (∫ θ : ℝ, (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))).im ∂ν) =
        -(∫ θ : ℝ, (Complex.exp (Complex.I * (θ : ℂ))).im ∂ν) := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      simp [Complex.exp_im]
    rw [← RCLike.im_eq_complex_im, ← integral_im hint, RCLike.im_eq_complex_im]
    linarith
  exact Complex.ext rfl him

/-- Characteristic function `m` of a symmetric phase-error law satisfies `|m| ≤ 1` and `m² ≤ 1`. -/
theorem IsSymmetricPhaseErrorLaw.abs_phaseErrorCF_le_one {ν : Measure ℝ}
    (hν : IsSymmetricPhaseErrorLaw ν) :
    |phaseErrorCF ν| ≤ 1 := by
  have : IsProbabilityMeasure ν := hν.1
  calc
    |phaseErrorCF ν| = ‖(phaseErrorCF ν : ℂ)‖ := (Complex.norm_real _).symm
    _ = ‖∫ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) ∂ν‖ := by
        rw [hν.integral_exp_eq_ofReal_cf]
    _ ≤ ∫ θ : ℝ, ‖Complex.exp (Complex.I * (θ : ℂ))‖ ∂ν := norm_integral_le_integral_norm _
    _ = 1 := by simp [Complex.norm_exp_I_mul_ofReal]

theorem IsSymmetricPhaseErrorLaw.sq_phaseErrorCF_le_one {ν : Measure ℝ}
    (hν : IsSymmetricPhaseErrorLaw ν) :
    phaseErrorCF ν ^ 2 ≤ 1 := by
  have h := hν.abs_phaseErrorCF_le_one
  nlinarith [sq_abs (phaseErrorCF ν), abs_nonneg (phaseErrorCF ν)]

/-- Zero-mean von Mises phase-error distribution on `[-π, π)` with concentration `κ ≥ 0`. -/
def vonMisesPhaseErrorMeasure (κ : ℝ) : Measure ℝ :=
  TauCeti.Probability.vonMisesAngleMeasure 0 κ

lemma vonMisesPhaseErrorMeasure_def (κ : ℝ) :
    vonMisesPhaseErrorMeasure κ = TauCeti.Probability.vonMisesAngleMeasure 0 κ := rfl

/-- Uniform phase-error distribution on `[-π, π)` (`κ = 0` specialization of von Mises). -/
def uniformPhaseErrorMeasure : Measure ℝ :=
  vonMisesPhaseErrorMeasure 0

lemma uniformPhaseErrorMeasure_def :
    uniformPhaseErrorMeasure = vonMisesPhaseErrorMeasure 0 := rfl

/-- Ideal zero phase-error point mass at `0`. -/
def zeroPhaseErrorMeasure : Measure ℝ :=
  Measure.dirac 0

lemma zeroPhaseErrorMeasure_def :
    zeroPhaseErrorMeasure = Measure.dirac 0 := rfl

/-- Zero-mean von Mises phase noise is a symmetric phase-error probability law for `κ ≥ 0`. -/
theorem isSymmetricPhaseErrorLaw_vonMises {κ : ℝ} (hκ : 0 ≤ κ) :
    IsSymmetricPhaseErrorLaw (vonMisesPhaseErrorMeasure κ) := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.vonMisesAngleMeasure 0 κ) :=
    TauCeti.Probability.isProbabilityMeasure_vonMisesAngleMeasure 0 hκ
  refine ⟨hprob, ?_, ?_⟩
  · rw [vonMisesPhaseErrorMeasure]
    have hfin : TauCeti.Probability.vonMisesAngleMeasure 0 κ (Set.Ico (-Real.pi) Real.pi) ≠ ⊤ :=
      measure_ne_top (TauCeti.Probability.vonMisesAngleMeasure 0 κ) (Set.Ico (-Real.pi) Real.pi)
    rw [measure_compl measurableSet_Ico hfin,
      measure_univ (μ := TauCeti.Probability.vonMisesAngleMeasure 0 κ)]
    have hfull : TauCeti.Probability.vonMisesAngleMeasure 0 κ (Set.Ico (-Real.pi) Real.pi) = 1 := by
      rw [← measure_univ (μ := TauCeti.Probability.vonMisesAngleMeasure 0 κ)]
      exact measure_congr (Filter.eventuallyEqSet_univ.2
        (TauCeti.Probability.ae_mem_Ico_vonMisesAngleMeasure 0 κ))
    rw [hfull, tsub_self]
  · have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    have : NullSingletonClass (TauCeti.Probability.vonMisesAngleMeasure 0 κ) :=
      TauCeti.Probability.nullSingletonClass_vonMisesAngleMeasure 0 κ
    rw [vonMisesPhaseErrorMeasure, TauCeti.Probability.vonMisesAngleMeasure_eq_withDensity hκ]
    have hae : Set.Ico (-Real.pi) Real.pi =ᵐ[volume] Set.Ioo (-Real.pi) Real.pi :=
      Ioo_ae_eq_Ico.symm
    rw [Measure.restrict_congr_set hae]
    let f : ℝ → ℝ≥0∞ := fun t ↦
      ENNReal.ofReal (TauCeti.Probability.vonMisesPDFReal 0 κ (t : AddCircle (2 * Real.pi)) /
        (2 * Real.pi))
    have hneg_pres : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg volume
    have hpre : Neg.neg ⁻¹' Set.Ioo (-Real.pi) Real.pi = Set.Ioo (-Real.pi) Real.pi := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor
      · intro h
        exact ⟨by linarith, by linarith⟩
      · intro h
        exact ⟨by linarith, by linarith⟩
    have hsymm : ∀ x : ℝ, f (-x) = f x := by
      intro x
      simp only [f]
      congr 2
      have h0 : (0 : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) := rfl
      rw [h0, TauCeti.Probability.vonMisesPDFReal_coe_coe 0 κ (-x),
        TauCeti.Probability.vonMisesPDFReal_coe_coe 0 κ x]
      simp [Real.cos_neg]
    calc
      ((volume.restrict (Set.Ioo (-Real.pi) Real.pi)).withDensity f).map Neg.neg
        = ((volume.restrict (Set.Ioo (-Real.pi) Real.pi)).map Neg.neg).withDensity
            (fun y ↦ f (-y)) := by
          have h := (MeasurableEquiv.neg ℝ).map_withDensity
            (μ := volume.restrict (Set.Ioo (-Real.pi) Real.pi)) f
          simpa using h
      _ = (volume.restrict (Set.Ioo (-Real.pi) Real.pi)).withDensity f := by
          have hrest : (volume.restrict (Set.Ioo (-Real.pi) Real.pi)).map Neg.neg =
              volume.restrict (Set.Ioo (-Real.pi) Real.pi) := by
            have hmp := hneg_pres.restrict_preimage_emb
              (MeasurableEquiv.neg ℝ).measurableEmbedding (Set.Ioo (-Real.pi) Real.pi)
            rw [hpre] at hmp
            exact hmp.map_eq
          rw [hrest]
          simp_rw [hsymm]

/-- Characteristic function of zero-mean von Mises phase noise is `m = I₁(κ) / I₀(κ)` (line 121). -/
theorem phaseErrorCF_vonMises {κ : ℝ} (hκ : 0 ≤ κ) :
    phaseErrorCF (vonMisesPhaseErrorMeasure κ) = Real.besselI 1 κ / Real.besselI 0 κ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hsymm := isSymmetricPhaseErrorLaw_vonMises hκ
  have hexp := hsymm.integral_exp_eq_ofReal_cf
  conv_lhs at hexp =>
    rw [vonMisesPhaseErrorMeasure, TauCeti.Probability.vonMisesAngleMeasure_eq_withDensity hκ]
  let pdf : ℝ → ℝ := fun t ↦
    TauCeti.Probability.vonMisesPDFReal 0 κ (t : AddCircle (2 * Real.pi)) / (2 * Real.pi)
  have hpdf_nonneg (t : ℝ) : 0 ≤ pdf t :=
    div_nonneg (TauCeti.Probability.vonMisesPDFReal_pos _ _ _).le Real.two_pi_pos.le
  have hmeas_pdf : Measurable pdf := by
    have hcont : Continuous pdf :=
      ((TauCeti.Probability.continuous_vonMisesPDFReal 0 κ).comp
        (AddCircle.continuous_mk' _)).div_const _
    exact hcont.measurable
  change (∫ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ))
      ∂(volume.restrict (Set.Ico (-Real.pi) Real.pi)).withDensity
        (fun t ↦ ENNReal.ofReal (pdf t))) =
    (phaseErrorCF (vonMisesPhaseErrorMeasure κ) : ℂ) at hexp
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_pdf.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hexp
  have htoReal : (∫ x : ℝ, (ENNReal.ofReal (pdf x)).toReal •
      Complex.exp (Complex.I * (x : ℂ)) ∂volume.restrict (Set.Ico (-Real.pi) Real.pi)) =
      ∫ x : ℝ, pdf x • Complex.exp (Complex.I * (x : ℂ))
        ∂volume.restrict (Set.Ico (-Real.pi) Real.pi) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hpdf_nonneg x)]
  rw [htoReal, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at hexp
  have hbessel := Real.integral_exp_mul_cos_mul_cexp κ 1
  simp only [Int.natAbs_one, Int.cast_one, one_mul] at hbessel
  have hcongr : (∫ t in (-Real.pi)..Real.pi, pdf t • Complex.exp (Complex.I * (t : ℂ))) =
      ((2 * Real.pi * Real.besselI 0 κ : ℝ) : ℂ)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi,
          (Real.exp (κ * Real.cos t) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h0 : (0 : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) := rfl
    simp only [pdf, h0, TauCeti.Probability.vonMisesPDFReal_coe_coe, sub_zero, Complex.real_smul]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_inv]
    rw [mul_comm Complex.I (t : ℂ)]
    ring
  rw [hcongr, hbessel] at hexp
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.two_pi_pos.ne'
  have hI0 : (Real.besselI 0 κ : ℂ) ≠ 0 := by
    exact_mod_cast (Real.besselI_zero_left_pos κ).ne'
  have hval : (phaseErrorCF (vonMisesPhaseErrorMeasure κ) : ℂ) =
      ((Real.besselI 1 κ / Real.besselI 0 κ : ℝ) : ℂ) := by
    rw [← hexp]
    push_cast
    field_simp [hpi, hI0]
  exact Complex.ofReal_injective hval

/-- Uniform phase noise on `[-π, π)` is a symmetric phase-error probability law with `m = 0`
(line 120). -/
theorem isSymmetricPhaseErrorLaw_uniform :
    IsSymmetricPhaseErrorLaw uniformPhaseErrorMeasure :=
  isSymmetricPhaseErrorLaw_vonMises le_rfl

@[simp]
theorem phaseErrorCF_uniform :
    phaseErrorCF uniformPhaseErrorMeasure = 0 := by
  rw [uniformPhaseErrorMeasure, phaseErrorCF_vonMises le_rfl]
  simp

/-- Ideal zero phase noise (`δ_0`) is a symmetric phase-error probability law with `m = 1`. -/
theorem isSymmetricPhaseErrorLaw_zero :
    IsSymmetricPhaseErrorLaw zeroPhaseErrorMeasure := by
  refine ⟨Measure.dirac.isProbabilityMeasure, ?_, ?_⟩
  · rw [zeroPhaseErrorMeasure, Measure.dirac_apply' _ measurableSet_Ico.compl]
    simp [Real.pi_pos, Real.pi_nonneg]
  · rw [zeroPhaseErrorMeasure, Measure.map_dirac' measurable_neg, neg_zero]

@[simp]
theorem phaseErrorCF_zero :
    phaseErrorCF zeroPhaseErrorMeasure = 1 := by
  simp [phaseErrorCF, zeroPhaseErrorMeasure]

/-! ### Section 4: Effective Correlation and Cascaded Channel Covariance -/

/-- Effective RIS spatial correlation matrix accounting for phase-shift errors (line 144):
`R̃_RIS = m² R_RIS + (1 - m²) I_N`. -/
def effectiveCorrelation {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((m ^ 2 : ℝ) : ℂ) • R + ((1 - m ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)

lemma effectiveCorrelation_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) :
    effectiveCorrelation R m =
      ((m ^ 2 : ℝ) : ℂ) • R + ((1 - m ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := rfl

@[simp, grind =]
lemma effectiveCorrelation_of_cf_zero {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) :
    effectiveCorrelation R 0 = 1 := by
  simp [effectiveCorrelation]

@[simp, grind =]
lemma effectiveCorrelation_of_cf_one {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) :
    effectiveCorrelation R 1 = R := by
  simp [effectiveCorrelation]

@[simp, grind =]
lemma effectiveCorrelation_of_eye {N : ℕ} (m : ℝ) :
    effectiveCorrelation (1 : Matrix (Fin N) (Fin N) ℂ) m = 1 := by
  ext i j
  simp only [effectiveCorrelation, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> norm_cast <;> ring

/-- `effectiveCorrelation R m` is Hermitian positive semidefinite whenever `R.PosSemidef` and
`m² ≤ 1`. -/
theorem posSemidef_effectiveCorrelation {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosSemidef) {m : ℝ} (hm : m ^ 2 ≤ 1) :
    (effectiveCorrelation R m).PosSemidef := by
  refine (hR.smul (Complex.zero_le_real.mpr (sq_nonneg m))).add ?_
  exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hm))

/-- Cascaded BS--RIS--UE channel covariance matrix (line 144):
`R̄_k = β_k G Φ_k R̃_RIS Φ_kᴴ Gᴴ`. -/
def cascadedCovariance {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ_k : Matrix (Fin N) (Fin N) ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  (β_k : ℂ) • (G * Φ_k * effectiveCorrelation R m * Φ_kᴴ * Gᴴ)

lemma cascadedCovariance_def {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ_k : Matrix (Fin N) (Fin N) ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) :
    cascadedCovariance β_k G Φ_k R m =
      (β_k : ℂ) • (G * Φ_k * effectiveCorrelation R m * Φ_kᴴ * Gᴴ) := rfl

/-- `cascadedCovariance` is Hermitian positive semidefinite when `β_k ≥ 0`, `R.PosSemidef`, and
`m² ≤ 1`. -/
theorem posSemidef_cascadedCovariance {M N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) {m : ℝ} (hm : m ^ 2 ≤ 1) :
    (cascadedCovariance β_k G Φ_k R m).PosSemidef := by
  have heff := posSemidef_effectiveCorrelation hR hm
  have hconj : G * Φ_k * effectiveCorrelation R m * Φ_kᴴ * Gᴴ =
      (G * Φ_k) * effectiveCorrelation R m * (G * Φ_k)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [cascadedCovariance, hconj]
  exact (heff.mul_mul_conjTranspose_same (G * Φ_k)).smul (Complex.zero_le_real.mpr hβ)

/-- When `effectiveCorrelation R m = 1` (in particular for uniform phase errors `m = 0` or
independent Rayleigh fading `R = I_N`), `cascadedCovariance` is completely independent of the
RIS phase shifts `φ`. -/
theorem cascadedCovariance_eq_of_effectiveCorrelation_one {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) {β : Fin N → ℝ} (hβ : ∀ n, 0 ≤ β n) (φ : Fin N → ℝ)
    {R : Matrix (Fin N) (Fin N) ℂ} {m : ℝ} (heff : effectiveCorrelation R m = 1) :
    cascadedCovariance β_k G (pbmMatrix β φ) R m =
      (β_k : ℂ) • (G * Matrix.diagonal (fun n ↦ (β n : ℂ)) * Gᴴ) := by
  rw [cascadedCovariance, heff, Matrix.mul_one]
  have hassoc : G * pbmMatrix β φ * (pbmMatrix β φ)ᴴ * Gᴴ =
      G * (pbmMatrix β φ * (pbmMatrix β φ)ᴴ) * Gᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, pbmMatrix_mul_conjTranspose hβ φ]

end Papers.arxiv_2205_15710
