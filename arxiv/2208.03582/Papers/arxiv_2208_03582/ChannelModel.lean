module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Arslan, Fatih Kilinc, Sultangali
   Arzykulov, Ali Tugberk Dogukan, Abdulkadir Celik, Ertugrul Basar, Ahmad M. Eltawil,
   "Reconfigurable Intelligent Surface Enabled Over-the-Air Uplink Non-orthogonal Multiple
   Access", arXiv:2208.03582 (v1), https://arxiv.org/abs/2208.03582. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03582.SystemModel
public import Papers.arxiv_2208_03582.ComplexGaussianRayleigh
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Probabilistic Channel Space and Composite Cascade Variables

This module defines the canonical product probability space `channelMeasure M N v` on
`ChannelOmega M N` for the two-user hybrid reconfigurable intelligent surface (RIS) over-the-air
uplink NOMA fading model of Arslan et al. (`arXiv:2208.03582v1`) under standard Lean axioms,
defines the composite cascade random variables `rvA`, `rvB`, `rvC`, `rvD`, `rvE`, and `rvF`,
connects them to the instantaneous SINR formulas of `SystemModel`, and proves support-disjointness
independence and moment combinators.

## Main declarations

* `ChannelVariances`, `defaultChannelVariances`, `ChannelIndex`, `ChannelOmega`,
  `channelMeasure`, `toChannelRealization`: non-negative fading/noise variance bundle, canonical
  finite-coordinate product probability measure `Measure.pi`, and realization map.
* `iIndepFun_channelMeasure`, `hasLaw_coord_channelMeasure`, `indepFun_coord_channelMeasure`,
  `indepFun_of_support`, `iIndepFun_of_support`: coordinate and disjoint-support block
  independence on `channelMeasure M N v`.
* `rvA`, `rvB`, `rvC`, `rvD`, `rvE`, `rvF`, `sinrOne_eq_rv`, `sinrTwo_eq_rv`,
  `sinrTwoImperfectSIC_eq_rv`: composite cascade random variables and exact SINR identities.
* `rayleighPair_moments`, `re_im_moments_of_complex_moments`, `cascadeTriple_moments`: reusable
  moment and variance combinators for coherent Rayleigh-product sums and non-aligned phase-rotated
  cascades.

## Source correspondence

Corresponds to `main.tex`, Section II (channel distributions
$\mathcal{CN}(0, \sigma^2)$) and Section III Eqs..

## Formalization Notes

* In `arXiv:2208.03582v1`, Section III (`main.tex:210`), `F` is written as `F = W_0` after
  Eqs., whereas Lemma 3, Table I, and Appendix C treat
  `F ~ CN(0, W_0)`. Here `rvF ch := ch.w0` models the `CN(0, W_0)` noise sample while `sys.W0`
  gives the noise variance in `sinrOne_eq_rv`, `sinrTwo_eq_rv`, and `sinrTwoImperfectSIC_eq_rv`.
-/

namespace Papers.arxiv_2208_03582

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexOrder

/-! ### Canonical Channel Variances and Product Probability Space -/

/-- Non-negative second-moment parameters for small-scale Rayleigh fading and thermal noise. -/
@[ext]
structure ChannelVariances where
  /-- Variance of user-1 to active-RIS channel `h1`. -/
  sigmaSqH1 : ℝ
  /-- Variance of user-2 to active-RIS channel `h2`. -/
  sigmaSqH2 : ℝ
  /-- Variance of active-RIS to BS channel `hBS`. -/
  sigmaSqHBS : ℝ
  /-- Variance of user-1 to passive-RIS channel `g1`. -/
  sigmaSqG1 : ℝ
  /-- Variance of user-2 to passive-RIS channel `g2`. -/
  sigmaSqG2 : ℝ
  /-- Variance of passive-RIS to BS channel `gBS`. -/
  sigmaSqGBS : ℝ
  /-- Variance of active-RIS amplifier noise `z`. -/
  sigmaSqZ : ℝ
  /-- Variance of BS AWGN `w0`. -/
  W0 : ℝ
  /-- Non-negativity of `sigmaSqH1`. -/
  hH1 : 0 ≤ sigmaSqH1
  /-- Non-negativity of `sigmaSqH2`. -/
  hH2 : 0 ≤ sigmaSqH2
  /-- Non-negativity of `sigmaSqHBS`. -/
  hHBS : 0 ≤ sigmaSqHBS
  /-- Non-negativity of `sigmaSqG1`. -/
  hG1 : 0 ≤ sigmaSqG1
  /-- Non-negativity of `sigmaSqG2`. -/
  hG2 : 0 ≤ sigmaSqG2
  /-- Non-negativity of `sigmaSqGBS`. -/
  hGBS : 0 ≤ sigmaSqGBS
  /-- Non-negativity of `sigmaSqZ`. -/
  hZ : 0 ≤ sigmaSqZ
  /-- Non-negativity of `W0`. -/
  hW0 : 0 ≤ W0

/-- Unit-variance inhabited instance for `ChannelVariances`. -/
instance instInhabitedChannelVariances : Inhabited ChannelVariances where
  default :=
    { sigmaSqH1 := 1, sigmaSqH2 := 1, sigmaSqHBS := 1, sigmaSqG1 := 1,
      sigmaSqG2 := 1, sigmaSqGBS := 1, sigmaSqZ := 1, W0 := 1,
      hH1 := zero_le_one, hH2 := zero_le_one, hHBS := zero_le_one, hG1 := zero_le_one,
      hG2 := zero_le_one, hGBS := zero_le_one, hZ := zero_le_one, hW0 := zero_le_one }

/-- Construct a `HybridRISSystem` from `ChannelVariances`, `(M, N)`, `alpha ≥ 0`, and `Pt ≥ 0`. -/
def ChannelVariances.toHybridRISSystem (v : ChannelVariances)
    (M N : ℕ) (alpha Pt : ℝ) (hAlpha : 0 ≤ alpha) (hPt : 0 ≤ Pt) : HybridRISSystem where
  M := M; N := N; alpha := alpha; Pt := Pt; sigmaZSq := v.sigmaSqZ; W0 := v.W0
  hAlpha := hAlpha; hPt := hPt; hSigmaZSq := v.hZ; hW0 := v.hW0

@[simp]
theorem ChannelVariances.toHybridRISSystem_M (v : ChannelVariances)
    (M N : ℕ) (alpha Pt : ℝ) (hAlpha : 0 ≤ alpha) (hPt : 0 ≤ Pt) :
    (v.toHybridRISSystem M N alpha Pt hAlpha hPt).M = M := rfl

@[simp]
theorem ChannelVariances.toHybridRISSystem_N (v : ChannelVariances)
    (M N : ℕ) (alpha Pt : ℝ) (hAlpha : 0 ≤ alpha) (hPt : 0 ≤ Pt) :
    (v.toHybridRISSystem M N alpha Pt hAlpha hPt).N = N := rfl

@[simp]
theorem ChannelVariances.toHybridRISSystem_alpha (v : ChannelVariances)
    (M N : ℕ) (alpha Pt : ℝ) (hAlpha : 0 ≤ alpha) (hPt : 0 ≤ Pt) :
    (v.toHybridRISSystem M N alpha Pt hAlpha hPt).alpha = alpha := rfl

@[simp]
theorem ChannelVariances.toHybridRISSystem_Pt (v : ChannelVariances)
    (M N : ℕ) (alpha Pt : ℝ) (hAlpha : 0 ≤ alpha) (hPt : 0 ≤ Pt) :
    (v.toHybridRISSystem M N alpha Pt hAlpha hPt).Pt = Pt := rfl

@[simp]
theorem ChannelVariances.toHybridRISSystem_sigmaZSq (v : ChannelVariances)
    (M N : ℕ) (alpha Pt : ℝ) (hAlpha : 0 ≤ alpha) (hPt : 0 ≤ Pt) :
    (v.toHybridRISSystem M N alpha Pt hAlpha hPt).sigmaZSq = v.sigmaSqZ := rfl

@[simp]
theorem ChannelVariances.toHybridRISSystem_W0 (v : ChannelVariances)
    (M N : ℕ) (alpha Pt : ℝ) (hAlpha : 0 ≤ alpha) (hPt : 0 ≤ Pt) :
    (v.toHybridRISSystem M N alpha Pt hAlpha hPt).W0 = v.W0 := rfl

/-- Default 3GPP UMi NLOS channel and thermal-noise variance configuration. -/
def defaultChannelVariances : ChannelVariances where
  sigmaSqH1 := channelVarianceFromPathLoss
    (pathLossLinear (pathLossUMiNLOSdB defaultDistUserRIS defaultCarrierFreqGHz))
  sigmaSqH2 := channelVarianceFromPathLoss
    (pathLossLinear (pathLossUMiNLOSdB defaultDistUserRIS defaultCarrierFreqGHz))
  sigmaSqHBS := channelVarianceFromPathLoss
    (pathLossLinear (pathLossUMiNLOSdB defaultDistRISBS defaultCarrierFreqGHz))
  sigmaSqG1 := channelVarianceFromPathLoss
    (pathLossLinear (pathLossUMiNLOSdB defaultDistUserRIS defaultCarrierFreqGHz))
  sigmaSqG2 := channelVarianceFromPathLoss
    (pathLossLinear (pathLossUMiNLOSdB defaultDistUserRIS defaultCarrierFreqGHz))
  sigmaSqGBS := channelVarianceFromPathLoss
    (pathLossLinear (pathLossUMiNLOSdB defaultDistRISBS defaultCarrierFreqGHz))
  sigmaSqZ := defaultHybridRISSystem.sigmaZSq; W0 := defaultHybridRISSystem.W0
  hH1 := defaultChannelVariances_pos.1.le; hH2 := defaultChannelVariances_pos.1.le
  hHBS := defaultChannelVariances_pos.2.le; hG1 := defaultChannelVariances_pos.1.le
  hG2 := defaultChannelVariances_pos.1.le; hGBS := defaultChannelVariances_pos.2.le
  hZ := defaultHybridRISSystem.hSigmaZSq; hW0 := defaultHybridRISSystem.hW0

/-- Equal user-to-active-RIS variances in `defaultChannelVariances`. -/
theorem defaultChannelVariances_sigmaSqH1_eq_sigmaSqH2 :
    defaultChannelVariances.sigmaSqH1 = defaultChannelVariances.sigmaSqH2 := rfl

/-- Equal user-to-passive-RIS variances in `defaultChannelVariances`. -/
theorem defaultChannelVariances_sigmaSqG1_eq_sigmaSqG2 :
    defaultChannelVariances.sigmaSqG1 = defaultChannelVariances.sigmaSqG2 := rfl

/-- Positivity of `defaultChannelVariances.sigmaSqH1`. -/
theorem defaultChannelVariances_sigmaSqH1_pos : 0 < defaultChannelVariances.sigmaSqH1 :=
  defaultChannelVariances_pos.1

/-- Positivity of `defaultChannelVariances.sigmaSqH2`. -/
theorem defaultChannelVariances_sigmaSqH2_pos : 0 < defaultChannelVariances.sigmaSqH2 :=
  defaultChannelVariances_pos.1

/-- Positivity of `defaultChannelVariances.sigmaSqHBS`. -/
theorem defaultChannelVariances_sigmaSqHBS_pos : 0 < defaultChannelVariances.sigmaSqHBS :=
  defaultChannelVariances_pos.2

/-- Positivity of `defaultChannelVariances.sigmaSqG1`. -/
theorem defaultChannelVariances_sigmaSqG1_pos : 0 < defaultChannelVariances.sigmaSqG1 :=
  defaultChannelVariances_pos.1

/-- Positivity of `defaultChannelVariances.sigmaSqG2`. -/
theorem defaultChannelVariances_sigmaSqG2_pos : 0 < defaultChannelVariances.sigmaSqG2 :=
  defaultChannelVariances_pos.1

/-- Positivity of `defaultChannelVariances.sigmaSqGBS`. -/
theorem defaultChannelVariances_sigmaSqGBS_pos : 0 < defaultChannelVariances.sigmaSqGBS :=
  defaultChannelVariances_pos.2

/-- Positivity of `defaultChannelVariances.sigmaSqZ`. -/
theorem defaultChannelVariances_sigmaSqZ_pos : 0 < defaultChannelVariances.sigmaSqZ :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Positivity of `defaultChannelVariances.W0`. -/
theorem defaultChannelVariances_W0_pos : 0 < defaultChannelVariances.W0 :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Finite index type for all scalar complex Gaussian fading and thermal noise coordinates. -/
inductive ChannelIndex (M N : ℕ) where
  /-- User-1 to active-RIS element `m` channel coordinate. -/
  | h1 (m : Fin M)
  /-- User-2 to active-RIS element `m` channel coordinate. -/
  | h2 (m : Fin M)
  /-- Active-RIS element `m` to BS channel coordinate. -/
  | hBS (m : Fin M)
  /-- User-1 to passive-RIS element `n` channel coordinate. -/
  | g1 (n : Fin N)
  /-- User-2 to passive-RIS element `n` channel coordinate. -/
  | g2 (n : Fin N)
  /-- Passive-RIS element `n` to BS channel coordinate. -/
  | gBS (n : Fin N)
  /-- Active-RIS element `m` amplifier noise coordinate. -/
  | z (m : Fin M)
  /-- Base-station AWGN coordinate. -/
  | w0
  deriving DecidableEq, Fintype

/-- Canonical product sample space `ChannelIndex M N → ℂ`. -/
abbrev ChannelOmega (M N : ℕ) := ChannelIndex M N → ℂ

/-- Variance assigned by `v : ChannelVariances` to coordinate `idx : ChannelIndex M N`. -/
def ChannelVariances.coordVariance {M N : ℕ} (v : ChannelVariances) : ChannelIndex M N → ℝ
  | .h1 _ => v.sigmaSqH1 | .h2 _ => v.sigmaSqH2 | .hBS _ => v.sigmaSqHBS
  | .g1 _ => v.sigmaSqG1 | .g2 _ => v.sigmaSqG2 | .gBS _ => v.sigmaSqGBS
  | .z _ => v.sigmaSqZ | .w0 => v.W0

@[simp] theorem ChannelVariances.coordVariance_h1 {M N : ℕ} (v : ChannelVariances) (m : Fin M) :
    v.coordVariance (ChannelIndex.h1 (N := N) m) = v.sigmaSqH1 := rfl
@[simp] theorem ChannelVariances.coordVariance_h2 {M N : ℕ} (v : ChannelVariances) (m : Fin M) :
    v.coordVariance (ChannelIndex.h2 (N := N) m) = v.sigmaSqH2 := rfl
@[simp] theorem ChannelVariances.coordVariance_hBS {M N : ℕ} (v : ChannelVariances) (m : Fin M) :
    v.coordVariance (ChannelIndex.hBS (N := N) m) = v.sigmaSqHBS := rfl
@[simp] theorem ChannelVariances.coordVariance_g1 {M N : ℕ} (v : ChannelVariances) (n : Fin N) :
    v.coordVariance (ChannelIndex.g1 (M := M) n) = v.sigmaSqG1 := rfl
@[simp] theorem ChannelVariances.coordVariance_g2 {M N : ℕ} (v : ChannelVariances) (n : Fin N) :
    v.coordVariance (ChannelIndex.g2 (M := M) n) = v.sigmaSqG2 := rfl
@[simp] theorem ChannelVariances.coordVariance_gBS {M N : ℕ} (v : ChannelVariances) (n : Fin N) :
    v.coordVariance (ChannelIndex.gBS (M := M) n) = v.sigmaSqGBS := rfl
@[simp] theorem ChannelVariances.coordVariance_z {M N : ℕ} (v : ChannelVariances) (m : Fin M) :
    v.coordVariance (ChannelIndex.z (N := N) m) = v.sigmaSqZ := rfl
@[simp] theorem ChannelVariances.coordVariance_w0 {M N : ℕ} (v : ChannelVariances) :
    v.coordVariance (ChannelIndex.w0 (M := M) (N := N)) = v.W0 := rfl

/-- Non-negativity of `v.coordVariance idx`. -/
theorem ChannelVariances.coordVariance_nonneg {M N : ℕ} (v : ChannelVariances)
    (idx : ChannelIndex M N) : 0 ≤ v.coordVariance idx := by
  cases idx <;> simp [v.hH1, v.hH2, v.hHBS, v.hG1, v.hG2, v.hGBS, v.hZ, v.hW0]

/-- Product probability measure on `ChannelOmega M N` with independent `CN(0, v.coordVariance idx)`
coordinates. -/
def channelMeasure (M N : ℕ) (v : ChannelVariances) : Measure (ChannelOmega M N) :=
  Measure.pi fun idx ↦ complexGaussianLaw (v.coordVariance idx)

/-- Definitional unfolding lemma for `channelMeasure`. -/
theorem channelMeasure_def (M N : ℕ) (v : ChannelVariances) :
    channelMeasure M N v = Measure.pi fun idx ↦ complexGaussianLaw (v.coordVariance idx) := rfl

/-- `channelMeasure M N v` is a probability measure. -/
instance isProbabilityMeasure_channelMeasure (M N : ℕ) (v : ChannelVariances) :
    IsProbabilityMeasure (channelMeasure M N v) := by
  rw [channelMeasure_def]; infer_instance

/-- Extract a `ChannelRealization M N` from a sample `ω : ChannelOmega M N`. -/
def toChannelRealization {M N : ℕ} (ω : ChannelOmega M N) : ChannelRealization M N where
  h1 m := ω (.h1 m); h2 m := ω (.h2 m); hBS m := ω (.hBS m)
  g1 n := ω (.g1 n); g2 n := ω (.g2 n); gBS n := ω (.gBS n)
  z m := ω (.z m); w0 := ω .w0

@[simp] theorem toChannelRealization_h1 {M N : ℕ} (ω : ChannelOmega M N) (m : Fin M) :
    (toChannelRealization ω).h1 m = ω (.h1 m) := rfl
@[simp] theorem toChannelRealization_h2 {M N : ℕ} (ω : ChannelOmega M N) (m : Fin M) :
    (toChannelRealization ω).h2 m = ω (.h2 m) := rfl
@[simp] theorem toChannelRealization_hBS {M N : ℕ} (ω : ChannelOmega M N) (m : Fin M) :
    (toChannelRealization ω).hBS m = ω (.hBS m) := rfl
@[simp] theorem toChannelRealization_g1 {M N : ℕ} (ω : ChannelOmega M N) (n : Fin N) :
    (toChannelRealization ω).g1 n = ω (.g1 n) := rfl
@[simp] theorem toChannelRealization_g2 {M N : ℕ} (ω : ChannelOmega M N) (n : Fin N) :
    (toChannelRealization ω).g2 n = ω (.g2 n) := rfl
@[simp] theorem toChannelRealization_gBS {M N : ℕ} (ω : ChannelOmega M N) (n : Fin N) :
    (toChannelRealization ω).gBS n = ω (.gBS n) := rfl
@[simp] theorem toChannelRealization_z {M N : ℕ} (ω : ChannelOmega M N) (m : Fin M) :
    (toChannelRealization ω).z m = ω (.z m) := rfl
@[simp] theorem toChannelRealization_w0 {M N : ℕ} (ω : ChannelOmega M N) :
    (toChannelRealization ω).w0 = ω .w0 := rfl

/-- Mutual independence of all coordinate projections under `channelMeasure M N v`. -/
theorem iIndepFun_channelMeasure (M N : ℕ) (v : ChannelVariances) :
    iIndepFun (fun (idx : ChannelIndex M N) (ω : ChannelOmega M N) ↦ ω idx)
      (channelMeasure M N v) :=
  iIndepFun_pi (X := fun _ : ChannelIndex M N ↦ (id : ℂ → ℂ)) fun _ ↦ aemeasurable_id

/-- Marginal law `CN(0, v.coordVariance idx)` for each coordinate under `channelMeasure M N v`. -/
theorem hasLaw_coord_channelMeasure (M N : ℕ) (v : ChannelVariances) (idx : ChannelIndex M N) :
    HasLaw (fun ω : ChannelOmega M N ↦ ω idx) (complexGaussianLaw (v.coordVariance idx))
      (channelMeasure M N v) :=
  ⟨(measurable_pi_apply idx).aemeasurable, (measurePreserving_eval _ idx).map_eq⟩

/-- Pairwise independence of distinct coordinates under `channelMeasure M N v`. -/
theorem indepFun_coord_channelMeasure (M N : ℕ) (v : ChannelVariances)
    {idx₁ idx₂ : ChannelIndex M N} (h : idx₁ ≠ idx₂) :
    IndepFun (fun ω : ChannelOmega M N ↦ ω idx₁) (fun ω : ChannelOmega M N ↦ ω idx₂)
      (channelMeasure M N v) :=
  (iIndepFun_channelMeasure M N v).indepFun h

/-- Disjoint-set coordinate block independence under `channelMeasure M N v`. -/
theorem indepFun_channelMeasure_set (M N : ℕ) (v : ChannelVariances)
    (S T : Set (ChannelIndex M N)) (hST : Disjoint S T) :
    IndepFun (fun (ω : ChannelOmega M N) (i : S) ↦ ω i)
      (fun (ω : ChannelOmega M N) (i : T) ↦ ω i) (channelMeasure M N v) :=
  (iIndepFun_channelMeasure M N v).indepFun_set S T hST measurable_pi_apply

/-- Independence of measurable functions of disjoint coordinate blocks under
`channelMeasure M N v`. -/
theorem indepFun_channelMeasure_comp_set (M N : ℕ) (v : ChannelVariances)
    {S T : Set (ChannelIndex M N)} (hST : Disjoint S T)
    {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    {φ : (S → ℂ) → γ} {ψ : (T → ℂ) → δ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    IndepFun (fun ω ↦ φ (fun i : S ↦ ω i)) (fun ω ↦ ψ (fun i : T ↦ ω i))
      (channelMeasure M N v) :=
  (indepFun_channelMeasure_set M N v S T hST).comp hφ hψ

/-! ### Composite Channel Random Variables A, B, C, D, E, F and SINR Identities -/

/-- Coherent active-RIS cascaded signal amplitude `A` for user 1. -/
def rvA {M N : ℕ} (alpha : ℝ) (ch : ChannelRealization M N) : ℝ :=
  Real.sqrt alpha * ∑ m : Fin M, ‖ch.h1 m‖ * ‖ch.hBS m‖

/-- Definitional unfolding lemma for `rvA`. -/
theorem rvA_def {M N : ℕ} (alpha : ℝ) (ch : ChannelRealization M N) :
    rvA alpha ch = Real.sqrt alpha * ∑ m : Fin M, ‖ch.h1 m‖ * ‖ch.hBS m‖ := rfl

/-- Non-aligned passive-RIS cascaded complex interference channel `B` for user 1. -/
def rvB {M N : ℕ} (ch : ChannelRealization M N) : ℂ :=
  passiveCascadeSum ch.g1 (coherentPassiveBeta ch) ch.gBS

/-- Definitional unfolding lemma for `rvB`. -/
theorem rvB_def {M N : ℕ} (ch : ChannelRealization M N) :
    rvB ch = passiveCascadeSum ch.g1 (coherentPassiveBeta ch) ch.gBS := rfl

/-- Non-aligned active-RIS cascaded complex interference channel `C` for user 2. -/
def rvC {M N : ℕ} (alpha : ℝ) (ch : ChannelRealization M N) : ℂ :=
  (Real.sqrt alpha : ℂ) * activeCascadeSum ch.h2 (coherentActiveTheta ch) ch.hBS

/-- Definitional unfolding lemma for `rvC`. -/
theorem rvC_def {M N : ℕ} (alpha : ℝ) (ch : ChannelRealization M N) :
    rvC alpha ch = (Real.sqrt alpha : ℂ) * activeCascadeSum ch.h2 (coherentActiveTheta ch) ch.hBS :=
  rfl

/-- Coherent passive-RIS cascaded signal amplitude `D` for user 2. -/
def rvD {M N : ℕ} (ch : ChannelRealization M N) : ℝ :=
  ∑ n : Fin N, ‖ch.g2 n‖ * ‖ch.gBS n‖

/-- Definitional unfolding lemma for `rvD`. -/
theorem rvD_def {M N : ℕ} (ch : ChannelRealization M N) :
    rvD ch = ∑ n : Fin N, ‖ch.g2 n‖ * ‖ch.gBS n‖ := rfl

/-- Phase-rotated active-RIS-to-BS channel coefficient `E_m` at element `m`. -/
def rvE {M N : ℕ} (ch : ChannelRealization M N) (m : Fin M) : ℂ :=
  coherentActiveTheta ch m * ch.hBS m

/-- Definitional unfolding lemma for `rvE`. -/
theorem rvE_def {M N : ℕ} (ch : ChannelRealization M N) (m : Fin M) :
    rvE ch m = coherentActiveTheta ch m * ch.hBS m := rfl

/-- Base-station AWGN sample `F = w0`. -/
def rvF {M N : ℕ} (ch : ChannelRealization M N) : ℂ := ch.w0

/-- Definitional unfolding lemma for `rvF`. -/
theorem rvF_def {M N : ℕ} (ch : ChannelRealization M N) : rvF ch = ch.w0 := rfl

/-- Unit-modulus phase alignment preserves the norm of `E_m`. -/
@[simp]
theorem norm_rvE_eq_norm_hBS {M N : ℕ} (ch : ChannelRealization M N) (m : Fin M) :
    ‖rvE ch m‖ = ‖ch.hBS m‖ := by
  rw [rvE_def, norm_mul, coherentActiveTheta_def, norm_coherentPhase, one_mul]

/-- User 1's coherent effective channel equals `(rvA sys.alpha ch : ℂ) + rvB ch`. -/
theorem coherentUserOneChannel_eq_rvA_add_rvB (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) :
    coherentUserOneChannel sys ch = (rvA sys.alpha ch : ℂ) + rvB ch := by
  rw [coherentUserOneChannel_def, rvA_def, rvB_def]

/-- User 2's coherent effective channel equals `rvC sys.alpha ch + (rvD ch : ℂ)`. -/
theorem coherentUserTwoChannel_eq_rvC_add_rvD (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) :
    coherentUserTwoChannel sys ch = rvC sys.alpha ch + (rvD ch : ℂ) := by
  rw [coherentUserTwoChannel_def, rvC_def, rvD_def]

/-- Total effective noise power expressed in terms of `rvE`. -/
theorem totalEffectiveNoisePower_eq_rvE (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) :
    totalEffectiveNoisePower sys ch =
      sys.sigmaZSq * sys.alpha * ∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2 + sys.W0 := by
  rw [totalEffectiveNoisePower_def]; simp only [rvE_def]

/-- User 1's instantaneous SINR expressed in terms of `rvA`, `rvB`, `rvC`, `rvD`, `rvE`. -/
theorem sinrOne_eq_rv (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N) :
    sinrOne sys ch =
      sys.Pt * ‖(rvA sys.alpha ch : ℂ) + rvB ch‖ ^ 2 /
        (sys.Pt * ‖rvC sys.alpha ch + (rvD ch : ℂ)‖ ^ 2 +
          sys.sigmaZSq * sys.alpha * ∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2 + sys.W0) := by
  rw [sinrOne_def, coherentUserOneChannel_eq_rvA_add_rvB, coherentUserTwoChannel_eq_rvC_add_rvD,
    totalEffectiveNoisePower_eq_rvE]; ring

/-- User 2's instantaneous SINR under perfect SIC expressed in terms of `rvC`, `rvD`, `rvE`. -/
theorem sinrTwo_eq_rv (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N) :
    sinrTwo sys ch =
      sys.Pt * ‖rvC sys.alpha ch + (rvD ch : ℂ)‖ ^ 2 /
        (sys.sigmaZSq * sys.alpha * ∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2 + sys.W0) := by
  rw [sinrTwo_def, coherentUserTwoChannel_eq_rvC_add_rvD, totalEffectiveNoisePower_eq_rvE]

/-- User 2's instantaneous SINR under imperfect SIC expressed in terms of `rvA`–`rvE`. -/
theorem sinrTwoImperfectSIC_eq_rv (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) (eps : ℝ) :
    sinrTwoImperfectSIC sys ch eps =
      sys.Pt * ‖rvC sys.alpha ch + (rvD ch : ℂ)‖ ^ 2 /
        (eps * sys.Pt * ‖(rvA sys.alpha ch : ℂ) + rvB ch‖ ^ 2 +
          sys.sigmaZSq * sys.alpha * ∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2 + sys.W0) := by
  rw [sinrTwoImperfectSIC_def, coherentUserOneChannel_eq_rvA_add_rvB,
    coherentUserTwoChannel_eq_rvC_add_rvD, totalEffectiveNoisePower_eq_rvE]; ring

/-! ### Support-Based Independence, `L^p`, and Moment Combinators -/

/-- Borel measurability of `coherentPhase`. -/
@[fun_prop]
theorem measurable_coherentPhase : Measurable coherentPhase := by
  rw [show coherentPhase = fun c : ℂ ↦
      if c = 0 then 1 else Complex.exp (-Complex.I * (Complex.arg c : ℂ)) from
    funext coherentPhase_def]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Complex.measurable_arg)))

/-- Measurability of `rvA alpha (toChannelRealization ·)` on `ChannelOmega M N`. -/
@[fun_prop]
theorem measurable_rvA_omega {M N : ℕ} (alpha : ℝ) :
    Measurable (fun ω : ChannelOmega M N ↦ rvA alpha (toChannelRealization ω)) := by
  simp only [rvA_def, toChannelRealization_h1, toChannelRealization_hBS]; fun_prop

/-- Measurability of `rvB (toChannelRealization ·)` on `ChannelOmega M N`. -/
@[fun_prop]
theorem measurable_rvB_omega {M N : ℕ} :
    Measurable (fun ω : ChannelOmega M N ↦ rvB (toChannelRealization ω)) := by
  simp only [rvB_def, passiveCascadeSum_def, coherentPassiveBeta_def,
    toChannelRealization_g1, toChannelRealization_g2, toChannelRealization_gBS]; fun_prop

/-- Measurability of `rvC alpha (toChannelRealization ·)` on `ChannelOmega M N`. -/
@[fun_prop]
theorem measurable_rvC_omega {M N : ℕ} (alpha : ℝ) :
    Measurable (fun ω : ChannelOmega M N ↦ rvC alpha (toChannelRealization ω)) := by
  simp only [rvC_def, activeCascadeSum_def, coherentActiveTheta_def,
    toChannelRealization_h1, toChannelRealization_h2, toChannelRealization_hBS]; fun_prop

/-- Measurability of `rvD (toChannelRealization ·)` on `ChannelOmega M N`. -/
@[fun_prop]
theorem measurable_rvD_omega {M N : ℕ} :
    Measurable (fun ω : ChannelOmega M N ↦ rvD (toChannelRealization ω)) := by
  simp only [rvD_def, toChannelRealization_g2, toChannelRealization_gBS]; fun_prop

/-- Measurability of `rvE (toChannelRealization ·) m` on `ChannelOmega M N`. -/
@[fun_prop]
theorem measurable_rvE_omega {M N : ℕ} (m : Fin M) :
    Measurable (fun ω : ChannelOmega M N ↦ rvE (toChannelRealization ω) m) := by
  simp only [rvE_def, coherentActiveTheta_def, toChannelRealization_h1,
    toChannelRealization_hBS]; fun_prop

/-- Measurability of `rvF (toChannelRealization ·)` on `ChannelOmega M N`. -/
@[fun_prop]
theorem measurable_rvF_omega {M N : ℕ} :
    Measurable (fun ω : ChannelOmega M N ↦ rvF (toChannelRealization ω)) := by
  simp only [rvF_def, toChannelRealization_w0]; fun_prop

private def restrictExtend {ι : Type*} (S : Set ι) [DecidablePred (· ∈ S)]
    (x : S → ℂ) (i : ι) : ℂ :=
  if h : i ∈ S then x ⟨i, h⟩ else 0

@[fun_prop]
private lemma measurable_restrictExtend {ι : Type*} (S : Set ι) [DecidablePred (· ∈ S)] :
    Measurable (restrictExtend S) := by
  rw [measurable_pi_iff]; intro i; dsimp only [restrictExtend]
  split_ifs with hi
  · exact measurable_pi_apply (⟨i, hi⟩ : S)
  · exact measurable_const

/-- Two measurable functions on `ChannelOmega M N` determined by disjoint coordinate subsets `S`
and `T` are independent under `channelMeasure M N v`. -/
theorem indepFun_of_support {M N : ℕ} (v : ChannelVariances)
    (S T : Set (ChannelIndex M N)) (hST : Disjoint S T)
    {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    {U : ChannelOmega M N → γ} {V : ChannelOmega M N → δ}
    (hUm : Measurable U) (hVm : Measurable V)
    (hUS : ∀ ω₁ ω₂, (∀ i ∈ S, ω₁ i = ω₂ i) → U ω₁ = U ω₂)
    (hVT : ∀ ω₁ ω₂, (∀ i ∈ T, ω₁ i = ω₂ i) → V ω₁ = V ω₂) :
    IndepFun U V (channelMeasure M N v) := by
  classical
  have hUeq : U = (U ∘ restrictExtend S) ∘ fun (ω : ChannelOmega M N) (i : S) ↦ ω i := by
    ext ω; exact hUS _ _ fun i hi ↦ by dsimp only [restrictExtend]; split_ifs; rfl
  have hVeq : V = (V ∘ restrictExtend T) ∘ fun (ω : ChannelOmega M N) (i : T) ↦ ω i := by
    ext ω; exact hVT _ _ fun i hi ↦ by dsimp only [restrictExtend]; split_ifs; rfl
  rw [hUeq, hVeq]
  exact indepFun_channelMeasure_comp_set M N v hST
    (hUm.comp (measurable_restrictExtend S)) (hVm.comp (measurable_restrictExtend T))

/-- A family of measurable functions of an `iIndepFun` coordinate process `Z` supported on
pairwise disjoint index blocks `B i` is mutually independent (`iIndepFun`). -/
theorem iIndepFun_of_support {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Z : κ → Ω → ℂ) (hZ_indep : iIndepFun Z μ) (hZ : ∀ k, Measurable (Z k))
    (B : ι → Set κ) (hB : Pairwise fun i j ↦ Disjoint (B i) (B j))
    {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)] (Y : ∀ i, (κ → ℂ) → γ i)
    (hYm : ∀ i, Measurable (Y i))
    (hYS : ∀ i x₁ x₂, (∀ k ∈ B i, x₁ k = x₂ k) → Y i x₁ = Y i x₂) :
    iIndepFun (fun i ω ↦ Y i (fun k ↦ Z k ω)) μ := by
  classical
  let _ : IsProbabilityMeasure μ := hZ_indep.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hi,
      ← ih fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj)]
    let T : Set κ := ⋃ j ∈ S, B j
    have hDisj : Disjoint (B i) T := by
      rw [Set.disjoint_left]
      intro x hx hT
      simp only [T, Set.mem_iUnion, exists_prop] at hT
      obtain ⟨j, hjS, hj⟩ := hT
      exact Set.disjoint_left.mp (hB (ne_of_mem_of_not_mem hjS hi).symm) hx hj
    have hInd : IndepFun (fun ω ↦ Y i (fun k ↦ Z k ω))
        (fun ω (j : S) ↦ Y j (fun k ↦ Z k ω)) μ := by
      have hcomp := (hZ_indep.indepFun_set (B i) T hDisj hZ).comp
        ((hYm i).comp (measurable_restrictExtend (B i)))
        (measurable_pi_iff.mpr fun (j : S) ↦ (hYm j.1).comp (measurable_restrictExtend T))
      have h1 : ((Y i ∘ restrictExtend (B i)) ∘ fun ω (k : B i) ↦ Z k ω) =
          fun ω ↦ Y i (fun k ↦ Z k ω) := by
        ext ω; exact hYS i _ _ fun k hk ↦ by dsimp only [restrictExtend]; split_ifs; rfl
      have h2 : ((fun (x : T → ℂ) (j : S) ↦ (Y j.1 ∘ restrictExtend T) x) ∘
          fun ω (k : T) ↦ Z k ω) = fun ω (j : S) ↦ Y j (fun k ↦ Z k ω) := by
        ext ω j; exact hYS j.1 _ _ fun k hk ↦ by
          dsimp only [restrictExtend]; split_ifs with h
          · rfl
          · exact absurd (Set.subset_biUnion_of_mem j.2 hk) h
      rwa [h1, h2] at hcomp
    have hpre : (⋂ j ∈ S, (fun ω ↦ Y j (fun k ↦ Z k ω)) ⁻¹' sets j) =
        (fun ω (j : S) ↦ Y j (fun k ↦ Z k ω)) ⁻¹' (Set.univ.pi fun j : S ↦ sets j) := by
      ext ω; simp
    rw [hpre]
    exact hInd.measure_inter_preimage_eq_mul (sets i) (Set.univ.pi fun j : S ↦ sets j)
      (hsets i (Finset.mem_insert_self i S))
      (.univ_pi fun j ↦ hsets j (Finset.mem_insert_of_mem j.2))

private lemma holderTriple_two_mul (p : ℝ≥0∞) : ENNReal.HolderTriple (2 * p) (2 * p) p :=
  ⟨by rw [← two_mul, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

/-- Product of two random variables having all finite `L^p` moments has all finite `L^p` moments. -/
theorem memLp_fun_mul_of_forall {Ω 𝕜 : Type*} [MeasurableSpace Ω] [NormedRing 𝕜]
    {μ : Measure Ω} {f g : Ω → 𝕜}
    (hf : ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp f p μ) (hg : ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp g p μ)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp (fun ω ↦ f ω * g ω) p μ := by
  have _ := holderTriple_two_mul p
  exact (hf (2 * p) (ENNReal.mul_ne_top (by simp) hp)).fun_mul
    (hg (2 * p) (ENNReal.mul_ne_top (by simp) hp))

/-- Natural power of a random variable having all finite `L^p` moments has all finite `L^p`
moments. -/
theorem memLp_pow_of_forall {Ω 𝕜 : Type*} [MeasurableSpace Ω] [NormedRing 𝕜]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → 𝕜}
    (hf : ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp f p μ)
    (k : ℕ) (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp (fun ω ↦ f ω ^ k) p μ := by
  induction k generalizing p with
  | zero => simpa using memLp_const (1 : 𝕜)
  | succ k ih => simp only [pow_succ]; exact memLp_fun_mul_of_forall ih hf p hp

/-- Complex conjugation preserves `MemLp`. -/
theorem memLp_conj {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    {p : ℝ≥0∞} (hf : MemLp f p μ) : MemLp (fun ω ↦ starRingEnd ℂ (f ω)) p μ :=
  hf.continuousLinearMap_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- Real-to-complex coercion preserves `MemLp`. -/
theorem memLp_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    {p : ℝ≥0∞} (hf : MemLp f p μ) : MemLp (fun ω ↦ (f ω : ℂ)) p μ :=
  hf.continuousLinearMap_comp (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)

/-- Every coordinate projection on `channelMeasure M N v` belongs to `L^p` for `p ≠ ∞`. -/
theorem memLp_coord {M N : ℕ} (v : ChannelVariances) (idx : ChannelIndex M N)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω : ChannelOmega M N ↦ ω idx) p (channelMeasure M N v) :=
  memLp_of_hasLaw_complexGaussianLaw (hasLaw_coord_channelMeasure M N v idx) p hp

/-- Pairwise disjointness of `{f i, g i}` for injective maps `f, g` with disjoint images. -/
theorem pairwise_disjoint_pair {α ι : Type*} {f g : ι → α}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ i j, f i ≠ g j) :
    Pairwise fun i j ↦ Disjoint ({f i, g i} : Set α) {f j, g j} := by
  intro i j hij; rw [Set.disjoint_left]; rintro x (rfl | rfl) (h | h)
  · exact hij (hf h)
  · exact hfg i j h
  · exact hfg j i h.symm
  · exact hij (hg h)

/-- Pairwise disjointness of `{f i, g i, h i}` for injective maps `f, g, h` with pairwise disjoint
images. -/
theorem pairwise_disjoint_triple {α ι : Type*} {f g h : ι → α}
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    (hfg : ∀ i j, f i ≠ g j) (hfh : ∀ i j, f i ≠ h j) (hgh : ∀ i j, g i ≠ h j) :
    Pairwise fun i j ↦ Disjoint ({f i, g i, h i} : Set α) {f j, g j, h j} := by
  intro i j hij; rw [Set.disjoint_left]; rintro x (rfl | rfl | rfl) (e | e | e)
  · exact hij (hf e)
  · exact hfg i j e
  · exact hfh i j e
  · exact hfg j i e.symm
  · exact hij (hg e)
  · exact hgh i j e
  · exact hfh j i e.symm
  · exact hgh j i e.symm
  · exact hij (hh e)

/-- `L^p` integrability, mean, and variance for a scaled sum of `K` independent Rayleigh-product
pairs `c * ∑ k, ‖ω (idxU k)‖ * ‖ω (idxV k)‖` on `channelMeasure M N v`. -/
theorem rayleighPair_moments {M N K : ℕ} (v : ChannelVariances) (c sU sV : ℝ)
    (hsU : 0 ≤ sU) (hsV : 0 ≤ sV) (idxU idxV : Fin K → ChannelIndex M N)
    (hLawU : ∀ k, v.coordVariance (idxU k) = sU) (hLawV : ∀ k, v.coordVariance (idxV k) = sV)
    (hUV : ∀ k, idxU k ≠ idxV k)
    (hDisj : Pairwise fun k₁ k₂ ↦
      Disjoint ({idxU k₁, idxV k₁} : Set (ChannelIndex M N)) {idxU k₂, idxV k₂}) :
    (∀ p : ℝ≥0∞, p ≠ ⊤ →
      MemLp (fun ω : ChannelOmega M N ↦ c * ∑ k : Fin K, ‖ω (idxU k)‖ * ‖ω (idxV k)‖)
        p (channelMeasure M N v)) ∧
    (∫ ω : ChannelOmega M N, c * ∑ k : Fin K, ‖ω (idxU k)‖ * ‖ω (idxV k)‖
      ∂channelMeasure M N v = c * K * Real.pi * Real.sqrt sU * Real.sqrt sV / 4) ∧
    (variance (fun ω : ChannelOmega M N ↦ c * ∑ k : Fin K, ‖ω (idxU k)‖ * ‖ω (idxV k)‖)
      (channelMeasure M N v) = c ^ 2 * K * sU * sV * (1 - Real.pi ^ 2 / 16)) := by
  let P := channelMeasure M N v
  have hU : ∀ k, HasLaw (fun ω : ChannelOmega M N ↦ ω (idxU k)) (complexGaussianLaw sU) P :=
    fun k ↦ hLawU k ▸ hasLaw_coord_channelMeasure M N v (idxU k)
  have hV : ∀ k, HasLaw (fun ω : ChannelOmega M N ↦ ω (idxV k)) (complexGaussianLaw sV) P :=
    fun k ↦ hLawV k ▸ hasLaw_coord_channelMeasure M N v (idxV k)
  have hInd : ∀ k, IndepFun (fun ω : ChannelOmega M N ↦ ω (idxU k))
      (fun ω : ChannelOmega M N ↦ ω (idxV k)) P :=
    fun k ↦ indepFun_coord_channelMeasure M N v (hUV k)
  have hLpTerm : ∀ k : Fin K, ∀ p : ℝ≥0∞, p ≠ ⊤ →
      MemLp (fun ω : ChannelOmega M N ↦ ‖ω (idxU k)‖ * ‖ω (idxV k)‖) p P := fun k p hp ↦
    memLp_fun_mul_of_forall (fun q hq ↦ memLp_norm_of_hasLaw_complexGaussianLaw (hU k) q hq)
      (fun q hq ↦ memLp_norm_of_hasLaw_complexGaussianLaw (hV k) q hq) p hp
  have hTermMean : ∀ k : Fin K,
      ∫ ω : ChannelOmega M N, ‖ω (idxU k)‖ * ‖ω (idxV k)‖ ∂P =
        Real.pi * Real.sqrt sU * Real.sqrt sV / 4 := by
    intro k
    have hInd1 : IndepFun (fun ω : ChannelOmega M N ↦ ‖ω (idxU k)‖)
        (fun ω : ChannelOmega M N ↦ ‖ω (idxV k)‖) P :=
      (hInd k).comp continuous_norm.measurable continuous_norm.measurable
    rw [hInd1.integral_fun_mul_eq_mul_integral
      (hU k).aemeasurable.norm.aestronglyMeasurable (hV k).aemeasurable.norm.aestronglyMeasurable,
      integral_norm_of_hasLaw_complexGaussianLaw (hU k) hsU,
      integral_norm_of_hasLaw_complexGaussianLaw (hV k) hsV]
    have hpi : Real.sqrt (Real.pi / 4) ^ 2 = Real.pi / 4 := Real.sq_sqrt (by positivity)
    calc (Real.sqrt sU * Real.sqrt (Real.pi / 4)) * (Real.sqrt sV * Real.sqrt (Real.pi / 4))
      _ = Real.sqrt sU * Real.sqrt sV * Real.sqrt (Real.pi / 4) ^ 2 := by ring
      _ = Real.pi * Real.sqrt sU * Real.sqrt sV / 4 := by rw [hpi]; ring
  refine ⟨fun p hp ↦ by simpa only [Finset.sum_fn] using
      (memLp_finsetSum' Finset.univ fun k _ ↦ hLpTerm k p hp).const_mul c, ?_, ?_⟩
  · rw [integral_const_mul,
      integral_finsetSum _ fun k _ ↦ (hLpTerm k 1 (by simp)).integrable le_rfl]
    simp only [hTermMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · have hsum : (fun ω : ChannelOmega M N ↦ c * ∑ k : Fin K, ‖ω (idxU k)‖ * ‖ω (idxV k)‖) =
        ∑ k : Fin K, fun ω : ChannelOmega M N ↦ c * (‖ω (idxU k)‖ * ‖ω (idxV k)‖) := by
      ext ω; simp [Finset.mul_sum]
    have hindep : iIndepFun
        (fun k (ω : ChannelOmega M N) ↦ c * (‖ω (idxU k)‖ * ‖ω (idxV k)‖)) P :=
      iIndepFun_of_support (fun (idx : ChannelIndex M N) (ω : ChannelOmega M N) ↦ ω idx)
        (iIndepFun_channelMeasure M N v)
        measurable_pi_apply (fun k ↦ {idxU k, idxV k}) hDisj
        (fun k x ↦ c * (‖x (idxU k)‖ * ‖x (idxV k)‖)) (by fun_prop)
        (fun k x₁ x₂ hx ↦ by rw [hx _ (by simp), hx _ (by simp)])
    rw [hsum, IndepFun.variance_sum (fun k _ ↦ (hLpTerm k 2 (by simp)).const_mul c)
      (fun k₁ _ k₂ _ hk ↦ hindep.indepFun hk)]
    have hvar1 : ∀ k : Fin K,
        variance (fun ω : ChannelOmega M N ↦ c * (‖ω (idxU k)‖ * ‖ω (idxV k)‖)) P =
          c ^ 2 * (sU * sV * (1 - Real.pi ^ 2 / 16)) := by
      intro k
      rw [variance_const_mul, variance_eq_sub (hLpTerm k 2 (by simp))]
      have hsq : ∫ ω : ChannelOmega M N, (‖ω (idxU k)‖ * ‖ω (idxV k)‖) ^ 2 ∂P = sU * sV := by
        have heq : (fun ω : ChannelOmega M N ↦ (‖ω (idxU k)‖ * ‖ω (idxV k)‖) ^ 2) =
            fun ω ↦ ‖ω (idxU k)‖ ^ 2 * ‖ω (idxV k)‖ ^ 2 := by ext ω; ring
        have hInd2 : IndepFun (fun ω : ChannelOmega M N ↦ ‖ω (idxU k)‖ ^ 2)
            (fun ω : ChannelOmega M N ↦ ‖ω (idxV k)‖ ^ 2) P :=
          (hInd k).comp (continuous_norm.measurable.pow_const 2)
            (continuous_norm.measurable.pow_const 2)
        rw [heq, hInd2.integral_fun_mul_eq_mul_integral
          ((hU k).aemeasurable.norm.pow_const 2).aestronglyMeasurable
          ((hV k).aemeasurable.norm.pow_const 2).aestronglyMeasurable,
          integral_norm_sq_of_hasLaw_complexGaussianLaw (hU k) hsU,
          integral_norm_sq_of_hasLaw_complexGaussianLaw (hV k) hsV]
      simp only [Pi.pow_apply, hsq, hTermMean k]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hsU, Real.sq_sqrt hsV]; ring
    simp only [hvar1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Deduce real/imaginary coordinate variances `V / 2` and zero covariance from `E[S] = 0`,
`E[S^2] = 0`, and `E[‖S‖^2] = V`. -/
theorem re_im_moments_of_complex_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℂ} (hS : MemLp S 2 P)
    (hMean : ∫ ω, S ω ∂P = 0) (hSq : ∫ ω, S ω ^ 2 ∂P = 0)
    {V : ℝ} (hNormSq : ∫ ω, ‖S ω‖ ^ 2 ∂P = V) :
    variance (fun ω ↦ (S ω).re) P = V / 2 ∧
      variance (fun ω ↦ (S ω).im) P = V / 2 ∧
      cov[fun ω ↦ (S ω).re, fun ω ↦ (S ω).im; P] = 0 := by
  have hre : MemLp (fun ω ↦ (S ω).re) 2 P := hS.continuousLinearMap_comp Complex.reCLM
  have him : MemLp (fun ω ↦ (S ω).im) 2 P := hS.continuousLinearMap_comp Complex.imCLM
  have hIntRe : ∫ ω, (S ω).re ∂P = 0 := by
    simpa [hMean] using Complex.reCLM.integral_comp_comm (hS.integrable (by simp))
  have hIntIm : ∫ ω, (S ω).im ∂P = 0 := by
    simpa [hMean] using Complex.imCLM.integral_comp_comm (hS.integrable (by simp))
  have hS2_int : Integrable (fun ω ↦ S ω ^ 2) P :=
    ⟨hS.aestronglyMeasurable.pow 2,
      by simpa [HasFiniteIntegral, norm_pow] using hS.norm.integrable_sq.2⟩
  have hSubSq : ∫ ω, (S ω).re ^ 2 ∂P - ∫ ω, (S ω).im ^ 2 ∂P = 0 := by
    have hpt : (fun ω ↦ Complex.reCLM (S ω ^ 2)) = fun ω ↦ (S ω).re ^ 2 - (S ω).im ^ 2 := by
      ext ω; simp [pow_two]
    rw [← integral_sub hre.integrable_sq him.integrable_sq, ← hpt]
    simpa [hSq] using Complex.reCLM.integral_comp_comm hS2_int
  have hProdZero : ∫ ω, (S ω).re * (S ω).im ∂P = 0 := by
    have h := Complex.imCLM.integral_comp_comm hS2_int
    have hpt : (fun ω ↦ Complex.imCLM (S ω ^ 2)) = fun ω ↦ 2 * ((S ω).re * (S ω).im) := by
      ext ω; simp [pow_two]; ring
    rw [hpt, integral_const_mul] at h
    linarith [show 2 * ∫ ω, (S ω).re * (S ω).im ∂P = 0 by simpa [hSq] using h]
  have hAddSq : ∫ ω, (S ω).re ^ 2 ∂P + ∫ ω, (S ω).im ^ 2 ∂P = V := by
    have hpt : (fun ω ↦ ‖S ω‖ ^ 2) = fun ω ↦ (S ω).re ^ 2 + (S ω).im ^ 2 := by
      ext ω; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [← integral_add hre.integrable_sq him.integrable_sq, ← hpt, hNormSq]
  have hReSq : ∫ ω, (S ω).re ^ 2 ∂P = V / 2 := by linarith
  have hImSq : ∫ ω, (S ω).im ^ 2 ∂P = V / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [variance_eq_sub hre]; simp [Pi.pow_apply, hReSq, hIntRe]
  · rw [variance_eq_sub him]; simp [Pi.pow_apply, hImSq, hIntIm]
  · rw [covariance_eq_sub hre him]; simp [hProdZero, hIntRe, hIntIm]

/-- `L^p` integrability, complex mean, second modulus moment, and real/imaginary variances and
covariance for a non-aligned phase-rotated cascade sum on `channelMeasure M N v`. -/
theorem cascadeTriple_moments {M N K : ℕ} (v : ChannelVariances) (c : ℂ)
    (sU sP sV : ℝ) (hsU : 0 ≤ sU) (hsP : 0 ≤ sP) (hsV : 0 ≤ sV)
    (idxU idxP idxV : Fin K → ChannelIndex M N)
    (hLawU : ∀ k, v.coordVariance (idxU k) = sU) (hLawP : ∀ k, v.coordVariance (idxP k) = sP)
    (hLawV : ∀ k, v.coordVariance (idxV k) = sV)
    (hUP : ∀ k, idxU k ≠ idxP k) (hUV : ∀ k, idxU k ≠ idxV k) (hPV : ∀ k, idxP k ≠ idxV k)
    (hDisj : Pairwise fun k₁ k₂ ↦
      Disjoint ({idxU k₁, idxP k₁, idxV k₁} : Set (ChannelIndex M N))
        {idxU k₂, idxP k₂, idxV k₂}) :
    let S : ChannelOmega M N → ℂ :=
      fun ω ↦ ∑ k : Fin K,
        c * (ω (idxU k) * (coherentPhase (ω (idxP k) * ω (idxV k)) * ω (idxV k)))
    (∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp S p (channelMeasure M N v)) ∧
      (∫ ω, S ω ∂channelMeasure M N v = 0) ∧
      (∫ ω, ‖S ω‖ ^ 2 ∂channelMeasure M N v = ‖c‖ ^ 2 * K * sU * sV) ∧
      (variance (fun ω ↦ (S ω).re) (channelMeasure M N v) = ‖c‖ ^ 2 * K * sU * sV / 2) ∧
      (variance (fun ω ↦ (S ω).im) (channelMeasure M N v) = ‖c‖ ^ 2 * K * sU * sV / 2) ∧
      (cov[fun ω ↦ (S ω).re, fun ω ↦ (S ω).im; channelMeasure M N v] = 0) := by
  intro S
  let P := channelMeasure M N v
  let U : Fin K → ChannelOmega M N → ℂ := fun k ω ↦ ω (idxU k)
  let V : Fin K → ChannelOmega M N → ℂ :=
    fun k ω ↦ coherentPhase (ω (idxP k) * ω (idxV k)) * ω (idxV k)
  let W : Fin K → ChannelOmega M N → ℂ := fun k ω ↦ c * (U k ω * V k ω)
  have hU : ∀ k, HasLaw (U k) (complexGaussianLaw sU) P :=
    fun k ↦ hLawU k ▸ hasLaw_coord_channelMeasure M N v (idxU k)
  have hV : ∀ k, HasLaw (V k) (complexGaussianLaw sV) P := fun k ↦ by
    simpa only [V, coherentPhase_def] using
      hasLaw_phaseCancel_mul_right (hLawP k ▸ hasLaw_coord_channelMeasure M N v (idxP k)) hsP
        (hLawV k ▸ hasLaw_coord_channelMeasure M N v (idxV k)) hsV
        (indepFun_coord_channelMeasure M N v (hPV k))
  have hIndUV : ∀ k, IndepFun (U k) (V k) P := fun k ↦
    indepFun_of_support v {idxU k} {idxP k, idxV k}
      (by
        rw [Set.disjoint_left]
        rintro x hx (hp | hv)
        · exact hUP k (hx.symm.trans hp)
        · exact hUV k (hx.symm.trans hv))
      (by fun_prop) (by fun_prop) (fun _ _ h ↦ h _ (by simp))
      (fun _ _ h ↦ by simp only [V]; rw [h _ (by simp), h _ (by simp)])
  have hindep : iIndepFun W P :=
    iIndepFun_of_support (fun (idx : ChannelIndex M N) (ω : ChannelOmega M N) ↦ ω idx)
      (iIndepFun_channelMeasure M N v)
      measurable_pi_apply (fun k ↦ {idxU k, idxP k, idxV k}) hDisj
      (fun k x ↦ c * (x (idxU k) * (coherentPhase (x (idxP k) * x (idxV k)) * x (idxV k))))
      (by fun_prop) (fun k x₁ x₂ hx ↦ by
        rw [hx _ (by simp), hx _ (by simp), hx _ (by simp)])
  have hW_Lp : ∀ k p, p ≠ ⊤ → MemLp (W k) p P := fun k p hp ↦
    (memLp_fun_mul_of_forall (fun q hq ↦ memLp_of_hasLaw_complexGaussianLaw (hU k) q hq)
      (fun q hq ↦ memLp_of_hasLaw_complexGaussianLaw (hV k) q hq) p hp).const_mul c
  have hS_Lp : ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp S p P := fun p hp ↦ by
    simpa only [S, W, U, V, Finset.sum_fn] using
      memLp_finsetSum' Finset.univ fun k _ ↦ hW_Lp k p hp
  have hW_mean : ∀ k : Fin K, ∫ ω, W k ω ∂P = 0 := fun k ↦ by
    dsimp only [W]
    rw [integral_const_mul, (hIndUV k).integral_fun_mul_eq_mul_integral
      (hU k).aemeasurable.aestronglyMeasurable (hV k).aemeasurable.aestronglyMeasurable,
      integral_of_hasLaw_complexGaussianLaw (hU k),
      integral_of_hasLaw_complexGaussianLaw (hV k), mul_zero, mul_zero]
  have hS_mean : ∫ ω, S ω ∂P = 0 := by
    change ∫ ω, ∑ k : Fin K, W k ω ∂P = 0
    rw [integral_finsetSum _ fun k _ ↦ (hW_Lp k 1 (by simp)).integrable le_rfl]; simp [hW_mean]
  have hS_sq : ∫ ω, S ω ^ 2 ∂P = 0 := by
    have hexp : (fun ω ↦ S ω ^ 2) = fun ω ↦ ∑ k₁ : Fin K, ∑ k₂ : Fin K, W k₁ ω * W k₂ ω := by
      ext ω; change (∑ k : Fin K, W k ω) ^ 2 = _; rw [pow_two, Finset.sum_mul_sum]
    rw [hexp, integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦
      (memLp_fun_mul_of_forall (hW_Lp k₁) (hW_Lp k₂) 1 (by simp)).integrable le_rfl]
    simp_rw [integral_finsetSum _ fun k₂ _ ↦
      (memLp_fun_mul_of_forall (hW_Lp _) (hW_Lp k₂) 1 (by simp)).integrable le_rfl]
    refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ ?_
    rcases eq_or_ne k₁ k₂ with rfl | hne
    · have hpt : (fun ω ↦ W k₁ ω * W k₁ ω) = fun ω ↦ c ^ 2 * (U k₁ ω ^ 2 * V k₁ ω ^ 2) := by
        ext ω; dsimp only [W]; ring
      have hIndSq : IndepFun (fun ω ↦ U k₁ ω ^ 2) (fun ω ↦ V k₁ ω ^ 2) P :=
        (hIndUV k₁).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
      rw [hpt, integral_const_mul, hIndSq.integral_fun_mul_eq_mul_integral
        ((hU k₁).aemeasurable.pow_const 2).aestronglyMeasurable
        ((hV k₁).aemeasurable.pow_const 2).aestronglyMeasurable,
        integral_sq_of_hasLaw_complexGaussianLaw (hU k₁),
        integral_sq_of_hasLaw_complexGaussianLaw (hV k₁), mul_zero, mul_zero]
    · rw [(hindep.indepFun hne).integral_fun_mul_eq_mul_integral
        (hW_Lp k₁ 1 (by simp)).aestronglyMeasurable
        (hW_Lp k₂ 1 (by simp)).aestronglyMeasurable, hW_mean k₁, hW_mean k₂, mul_zero]
  have hS_normSq : ∫ ω, ‖S ω‖ ^ 2 ∂P = ‖c‖ ^ 2 * K * sU * sV := by
    have hpt : (fun ω ↦ ((‖S ω‖ ^ 2 : ℝ) : ℂ)) =
        fun ω ↦ ∑ k₁ : Fin K, ∑ k₂ : Fin K, W k₁ ω * starRingEnd ℂ (W k₂ ω) := by
      ext ω; rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      change (∑ k : Fin K, W k ω) * starRingEnd ℂ (∑ k : Fin K, W k ω) = _
      rw [map_sum, Finset.sum_mul_sum]
    have hcomplex : ∫ ω, ((‖S ω‖ ^ 2 : ℝ) : ℂ) ∂P = ((‖c‖ ^ 2 * K * sU * sV : ℝ) : ℂ) := by
      rw [hpt, integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦
        (memLp_fun_mul_of_forall (hW_Lp k₁)
          (fun q hq ↦ memLp_conj (hW_Lp k₂ q hq)) 1 (by simp)).integrable le_rfl]
      have hdiag : ∀ k₁ : Fin K,
          (∑ k₂ : Fin K, ∫ ω, W k₁ ω * starRingEnd ℂ (W k₂ ω) ∂P) =
            ((‖c‖ ^ 2 * sU * sV : ℝ) : ℂ) := by
        intro k₁; rw [Finset.sum_eq_single k₁]
        · have hpt1 : (fun ω ↦ W k₁ ω * starRingEnd ℂ (W k₁ ω)) =
              fun ω ↦ ((‖c‖ ^ 2 * (‖U k₁ ω‖ ^ 2 * ‖V k₁ ω‖ ^ 2) : ℝ) : ℂ) := by
            ext ω; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; dsimp only [W]
            rw [norm_mul, norm_mul]; push_cast; ring
          have hIndNormSq : IndepFun (fun ω ↦ ‖U k₁ ω‖ ^ 2) (fun ω ↦ ‖V k₁ ω‖ ^ 2) P :=
            (hIndUV k₁).comp (continuous_norm.measurable.pow_const 2)
              (continuous_norm.measurable.pow_const 2)
          rw [hpt1, integral_complex_ofReal, integral_const_mul,
            hIndNormSq.integral_fun_mul_eq_mul_integral
              ((hU k₁).aemeasurable.norm.pow_const 2).aestronglyMeasurable
              ((hV k₁).aemeasurable.norm.pow_const 2).aestronglyMeasurable,
            integral_norm_sq_of_hasLaw_complexGaussianLaw (hU k₁) hsU,
            integral_norm_sq_of_hasLaw_complexGaussianLaw (hV k₁) hsV]
          push_cast; ring
        · intro k₂ _ hne
          have hIndConj : IndepFun (W k₁) (fun ω ↦ starRingEnd ℂ (W k₂ ω)) P :=
            (hindep.indepFun hne.symm).comp measurable_id Complex.continuous_conj.measurable
          rw [hIndConj.integral_fun_mul_eq_mul_integral
            (hW_Lp k₁ 1 (by simp)).aestronglyMeasurable
            (memLp_conj (hW_Lp k₂ 1 (by simp))).aestronglyMeasurable,
            integral_conj, hW_mean k₂, map_zero, mul_zero]
        · simp
      simp_rw [integral_finsetSum _ fun k₂ _ ↦
        (memLp_fun_mul_of_forall (hW_Lp _)
          (fun q hq ↦ memLp_conj (hW_Lp k₂ q hq)) 1 (by simp)).integrable le_rfl]
      simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hre := congrArg Complex.re hcomplex
    rw [integral_complex_ofReal, Complex.ofReal_re] at hre; exact hre
  obtain ⟨hVarRe, hVarIm, hCov⟩ :=
    re_im_moments_of_complex_moments (hS_Lp 2 (by simp)) hS_mean hS_sq hS_normSq
  exact ⟨hS_Lp, hS_mean, hS_normSq, hVarRe, hVarIm, hCov⟩

end

end

end Papers.arxiv_2208_03582
