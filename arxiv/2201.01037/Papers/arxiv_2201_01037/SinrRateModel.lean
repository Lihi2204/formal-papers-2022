module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenwu Zhang, Hancheng Lu, Zhuojia Gu,
   "Analysis and Optimization of Cache-Enabled mmWave HetNets with Integrated Access and
   Backhaul", arXiv:2201.01037 (v1), https://arxiv.org/abs/2201.01037. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Kernel.Composition.Prod
public import Papers.arxiv_2201_01037.ChannelModel
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Marked Tier Point Process, Shot-Noise SINR, and Spectrum Partition Rates

This module formalizes the marked base-station Poisson point process, shot-noise downlink access
and backhaul SINRs (Section II-D), and Fixed/Dynamic Spectrum Allocation Shannon rates (Section
II-E) of Chenwu Zhang, Hancheng Lu, and Zhuojia Gu, *Analysis and Optimization of Cache-Enabled
mmWave HetNets with Integrated Access and Backhaul* (`arXiv:2201.01037v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2201.01037».MarkedBsPoint`, `Papers.«arxiv-2201.01037».tierMarkKernel`,
  `Papers.«arxiv-2201.01037».tierMarkedIntensity`,
  `Papers.«arxiv-2201.01037».isPoissonRandomMeasure_tierMarkedLaw`: canonical marked-PPP intensity
  measure on `EuclideanSpace ℝ (Fin 2) × (LinkState × BeamGainPair × ℝ)` with Rayleigh fading
  `expMeasure 1`.
* `Papers.«arxiv-2201.01037».interferingSignalPower`,
  `Papers.«arxiv-2201.01037».tierShotNoiseInterference`,
  `Papers.«arxiv-2201.01037».tierEnnrealShotNoise`: single-interferer received power and aggregate
  tier shot-noise interference functionals.
* `Papers.«arxiv-2201.01037».sbsAccessSinr`, `Papers.«arxiv-2201.01037».mbsAccessSinr`,
  `Papers.«arxiv-2201.01037».backhaulSinr`, `Papers.«arxiv-2201.01037».sbsAccessSinrPointProcess`,
  `Papers.«arxiv-2201.01037».mbsAccessSinrPointProcess`,
  `Papers.«arxiv-2201.01037».backhaulSinrPointProcess`: scalar and marked-PPP realizations of
  downlink SBS access, MBS access, and wireless backhaul SINR.
* `Papers.«arxiv-2201.01037».fsaLinkRate`, `Papers.«arxiv-2201.01037».dsaBackhaulRate`,
  `Papers.«arxiv-2201.01037».dsaAccessRate`, `Papers.«arxiv-2201.01037».dsaLinkRate`,
  `Papers.«arxiv-2201.01037».dsaLinkRate_half_eq_fsaLinkRate`: Fixed and Dynamic Spectrum
  Allocation Shannon transmission rates.

## Source correspondence

* Section II-D (`Alter_APT1211revise.tex:497-538`, `\label{SBSUSERSINR}`, `\label{MBSUSERSINR}`,
  `\label{M-SBSSINR}`): marked PPP shot-noise interference and access/backhaul SINRs.
* Section II-E (`Alter_APT1211revise.tex:547-580`): Fixed Spectrum Allocation (FSA) and Dynamic
  Spectrum Allocation (DSA) link data rates.

-/

public section

namespace Papers.arxiv_2201_01037

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### Canonical Marked Tier PPP Intensity and Shot-Noise Interference -/

/-- Type abbreviation for a marked base-station atom `(x, k, g, h)` consisting of spatial position
`x ∈ ℝ²`, link state `k ∈ {LOS, NLOS}`, interfering beam-gain pair `g ∈ {MM, Mm, mm}`, and
Rayleigh small-scale fading power `h ∈ ℝ`. -/
abbrev MarkedBsPoint : Type :=
  EuclideanSpace ℝ (Fin 2) × (LinkState × (BeamGainPair × ℝ))

/-- `IsProbabilityMeasure` instance for unit-rate exponential Rayleigh fading `expMeasure 1`. -/
local instance instIsProbabilityMeasureExpOne : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

/-- Independent mark kernel on `EuclideanSpace ℝ (Fin 2)` coupling distance-dependent link state
`linkStateKernel β` with independent beam-gain alignment `beamGainMeasure θ` and unit-mean
exponential Rayleigh fading `expMeasure 1`. -/
noncomputable def tierMarkKernel (β θ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin 2)) (LinkState × (BeamGainPair × ℝ)) :=
  linkStateKernel β ×ₖ
    Kernel.const (EuclideanSpace ℝ (Fin 2)) ((beamGainMeasure θ).prod (expMeasure 1))

theorem tierMarkKernel_def (β θ : ℝ) :
    tierMarkKernel β θ =
      linkStateKernel β ×ₖ
        Kernel.const (EuclideanSpace ℝ (Fin 2)) ((beamGainMeasure θ).prod (expMeasure 1)) := by rfl

/-- `IsSFiniteKernel` instance for `tierMarkKernel`. -/
instance instIsSFiniteKernelTierMark (β θ : ℝ) : IsSFiniteKernel (tierMarkKernel β θ) := by
  unfold tierMarkKernel
  infer_instance

@[simp]
theorem tierMarkKernel_apply (β θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tierMarkKernel β θ x =
      (linkStateMeasure β ‖x‖).prod ((beamGainMeasure θ).prod (expMeasure 1)) := by
  rw [tierMarkKernel_def, Kernel.prod_apply, linkStateKernel_apply, Kernel.const_apply]

/-- When `0 ≤ β` and `θ ∈ [0, 2π]`, `tierMarkKernel β θ` is a Markov kernel. -/
theorem isMarkovKernel_tierMarkKernel {β θ : ℝ}
    (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π) :
    IsMarkovKernel (tierMarkKernel β θ) := by
  have : IsMarkovKernel (linkStateKernel β) := isMarkovKernel_linkStateKernel hβ
  have : IsProbabilityMeasure (beamGainMeasure θ) := isProbabilityMeasure_beamGainMeasure hθ0 hθ2π
  unfold tierMarkKernel
  infer_instance

/-- Integration against `tierMarkKernel β θ x` factors over `LinkState`, `BeamGainPair`, and
`expMeasure 1`. -/
theorem lintegral_tierMarkKernel (β θ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    {f : LinkState × (BeamGainPair × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ m, f m ∂tierMarkKernel β θ x) =
      ∑ k : LinkState, ENNReal.ofReal (linkStateProb β k ‖x‖) *
        ∑ g : BeamGainPair, ENNReal.ofReal (beamGainProb θ g) *
          ∫⁻ h, f (k, g, h) ∂expMeasure 1 := by
  have hsumL : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
  have : SFinite (linkStateMeasure β ‖x‖) := by
    rw [← linkStateKernel_apply]
    infer_instance
  rw [tierMarkKernel_apply, lintegral_prod _ hf.aemeasurable, lintegral_linkStateMeasure, hsumL]
  simp only [Finset.mem_singleton, reduceCtorEq, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, linkStateProb_los, linkStateProb_nlos, losProb_apply, nlosProb_apply]
  congr 2 <;>
  · rw [lintegral_prod _ (by fun_prop), lintegral_beamGainMeasure]

/-- Canonical marked Poisson point process intensity measure
`planarPppIntensity lam ⊗ₘ tierMarkKernel β θ` for a base-station tier with spatial density `lam`,
blockage parameter `β`, and mainlobe beamwidth `θ`. -/
noncomputable def tierMarkedIntensity (lam β θ : ℝ) : Measure MarkedBsPoint :=
  planarPppIntensity lam ⊗ₘ tierMarkKernel β θ

theorem tierMarkedIntensity_def (lam β θ : ℝ) :
    tierMarkedIntensity lam β θ = planarPppIntensity lam ⊗ₘ tierMarkKernel β θ := by rfl

/-- `SigmaFinite` instance for `tierMarkedIntensity` via concentric closed-ball cylinders. -/
instance instSigmaFiniteTierMarkedIntensity (lam β θ : ℝ) :
    SigmaFinite (tierMarkedIntensity lam β θ) := by
  refine ⟨⟨{
    set := fun n : ℕ ↦
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (n + 1 : ℝ) ×ˢ
        (univ : Set (LinkState × (BeamGainPair × ℝ)))
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (n + 1 : ℝ)
      let U : Set (LinkState × (BeamGainPair × ℝ)) := univ
      rw [tierMarkedIntensity_def,
        Measure.compProd_apply (Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ)]
      have hbd : ∀ x : EuclideanSpace ℝ (Fin 2),
          tierMarkKernel β θ x (Prod.mk x ⁻¹' (B ×ˢ U)) ≤
            B.indicator (fun _ ↦
              ENNReal.ofReal (Real.exp (|β| * (n + 1 : ℝ)) + 1) * beamGainMeasure θ univ) x := by
        intro x
        by_cases hx : x ∈ B
        · have hxnorm : ‖x‖ ≤ (n + 1 : ℝ) := by simpa [B, Metric.mem_closedBall] using hx
          have hpre : Prod.mk x ⁻¹' (B ×ˢ U) =
              (univ : Set LinkState) ×ˢ ((univ : Set BeamGainPair) ×ˢ (univ : Set ℝ)) := by
            ext m; simp [B, U, hx]
          have : SFinite (linkStateMeasure β ‖x‖) := by
            rw [← linkStateKernel_apply]; infer_instance
          rw [indicator_of_mem hx, hpre, tierMarkKernel_apply, Measure.prod_prod, Measure.prod_prod,
            measure_univ (μ := expMeasure 1), mul_one]
          gcongr
          have h1 : linkStateMeasure β ‖x‖ univ = ∫⁻ _k, 1 ∂linkStateMeasure β ‖x‖ := by simp
          rw [h1, lintegral_linkStateMeasure, mul_one, mul_one]
          have hlos : losProb β ‖x‖ ≤ Real.exp (|β| * (n + 1 : ℝ)) := by
            simp only [losProb_apply, Real.exp_le_exp]
            exact (mul_le_mul_of_nonneg_right (neg_le_abs β) (norm_nonneg x)).trans
              (mul_le_mul_of_nonneg_left hxnorm (abs_nonneg β))
          have hnlos : nlosProb β ‖x‖ ≤ 1 := by
            simp only [nlosProb_apply]
            linarith [Real.exp_pos (-β * ‖x‖)]
          calc
            ENNReal.ofReal (losProb β ‖x‖) + ENNReal.ofReal (nlosProb β ‖x‖)
                ≤ ENNReal.ofReal (Real.exp (|β| * (n + 1 : ℝ))) + ENNReal.ofReal 1 :=
                  add_le_add (ENNReal.ofReal_le_ofReal hlos) (ENNReal.ofReal_le_ofReal hnlos)
            _ = ENNReal.ofReal (Real.exp (|β| * (n + 1 : ℝ)) + 1) := by
                  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) zero_le_one]
        · have hpre : Prod.mk x ⁻¹' (B ×ˢ U) = ∅ := by ext m; simp [B, U, hx]
          simp [hx, hpre]
      refine lt_of_le_of_lt (lintegral_mono hbd) ?_
      rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
      refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)) ?_
      rw [planarPppIntensity_apply, EuclideanSpace.volume_closedBall_fin_two]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
    spanning := by
      ext ⟨x, m⟩
      simp only [mem_iUnion, mem_prod, Metric.mem_closedBall, dist_zero_right, mem_univ,
        and_true, iff_true]
      exact ⟨⌊‖x‖⌋₊, le_of_lt (Nat.lt_floor_add_one ‖x‖)⟩ }⟩⟩

/-- Canonical existence of a marked planar tier Poisson point process via `Measure.poissonLaw`. -/
theorem isPoissonRandomMeasure_tierMarkedLaw (lam β θ : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure
      (tierMarkedIntensity lam β θ).poissonLaw id (tierMarkedIntensity lam β θ) :=
  TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (tierMarkedIntensity lam β θ)

/-! ### Downlink SINR and Shot-Noise Interference -/

/-- Biased received interference power `P_tr * B * G * h * L_k(‖x‖)` from a single interfering
marked base station `p = (x, k, g, h)` relative to a receiver at the origin. -/
noncomputable def interferingSignalPower
    (P_tr B M m A_L α_L A_NL α_NL : ℝ) (p : MarkedBsPoint) : ℝ :=
  P_tr * B * beamGainValue M m p.2.2.1 * p.2.2.2 *
    pathLossGain A_L α_L A_NL α_NL p.2.1 ‖p.1‖

theorem interferingSignalPower_def
    (P_tr B M m A_L α_L A_NL α_NL : ℝ) (p : MarkedBsPoint) :
    interferingSignalPower P_tr B M m A_L α_L A_NL α_NL p =
      P_tr * B * beamGainValue M m p.2.2.1 * p.2.2.2 *
        pathLossGain A_L α_L A_NL α_NL p.2.1 ‖p.1‖ := by rfl

theorem measurable_interferingSignalPower (P_tr B M m A_L α_L A_NL α_NL : ℝ) :
    Measurable (interferingSignalPower P_tr B M m A_L α_L A_NL α_NL) := by
  have hgain : Measurable fun p : MarkedBsPoint ↦ beamGainValue M m p.2.2.1 :=
    Measurable.of_discrete.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hfading : Measurable fun p : MarkedBsPoint ↦ p.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hpl : Measurable fun p : MarkedBsPoint ↦ pathLossGain A_L α_L A_NL α_NL p.2.1 ‖p.1‖ := by
    have hpair : Measurable fun p : MarkedBsPoint ↦ (p.2.1, ‖p.1‖) :=
      (measurable_fst.comp measurable_snd).prodMk (measurable_norm.comp measurable_fst)
    have hfun : Measurable fun q : LinkState × ℝ ↦ pathLossGain A_L α_L A_NL α_NL q.1 q.2 := by
      refine measurable_from_prod_countable_right (fun k ↦ ?_)
      cases k <;> simp only [pathLossGain_los, pathLossGain_nlos] <;>
        exact measurable_const.mul (measurable_id.pow_const _)
    exact hfun.comp hpair
  exact ((measurable_const.mul hgain).mul hfading).mul hpl

/-- Real-valued aggregate interference shot noise `∫ p, interferingSignalPower ... p ∂(N ω)` at the
origin from a random marked base-station configuration `N`. -/
noncomputable def tierShotNoiseInterference {Ω : Type*}
    (N : Ω → Measure MarkedBsPoint)
    (P_tr B M m A_L α_L A_NL α_NL : ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.shotNoise N
    (fun p (_ : Unit) ↦ interferingSignalPower P_tr B M m A_L α_L A_NL α_NL p) ω ()

theorem tierShotNoiseInterference_def {Ω : Type*}
    (N : Ω → Measure MarkedBsPoint)
    (P_tr B M m A_L α_L A_NL α_NL : ℝ) (ω : Ω) :
    tierShotNoiseInterference N P_tr B M m A_L α_L A_NL α_NL ω =
      ProbabilityTheory.shotNoise N
        (fun p (_ : Unit) ↦ interferingSignalPower P_tr B M m A_L α_L A_NL α_NL p) ω () := by rfl

/-- `ℝ≥0∞`-valued aggregate interference shot noise `∫⁻ p, ENNReal.ofReal (...) ∂(N ω)` used in
Poisson Laplace-functional (`lintegral_expNeg_ennrealShotNoise`) calculations. -/
noncomputable def tierEnnrealShotNoise {Ω : Type*}
    (N : Ω → Measure MarkedBsPoint)
    (P_tr B M m A_L α_L A_NL α_NL : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ProbabilityTheory.ennrealShotNoise N
    (fun p (_ : Unit) ↦ ENNReal.ofReal (interferingSignalPower P_tr B M m A_L α_L A_NL α_NL p))
    ω ()

theorem tierEnnrealShotNoise_def {Ω : Type*}
    (N : Ω → Measure MarkedBsPoint)
    (P_tr B M m A_L α_L A_NL α_NL : ℝ) (ω : Ω) :
    tierEnnrealShotNoise N P_tr B M m A_L α_L A_NL α_NL ω =
      ProbabilityTheory.ennrealShotNoise N
        (fun p (_ : Unit) ↦
          ENNReal.ofReal (interferingSignalPower P_tr B M m A_L α_L A_NL α_NL p))
        ω () := by rfl

/-- Downlink SINR for a typical user served by an SBS at distance `r_s` with SBS transmit power
`(P'_s - ω'^s_ca * C)`, bias `B_s`, serving antenna gain `G_s`, small-scale fading `h_s`, path-loss
gain `L_s`, SBS-tier interference `I_s`, MBS-tier interference `I_m`, and thermal noise `N_0`. -/
noncomputable def sbsAccessSinr
    (P'_s ω'_ca_s : ℝ) (C : ℕ) (B_s G_s h_s L_s I_s I_m N_0 : ℝ) : ℝ :=
  ((P'_s - ω'_ca_s * (C : ℝ)) * B_s * G_s * h_s * L_s) / (I_s + I_m + N_0)

theorem sbsAccessSinr_def
    (P'_s ω'_ca_s : ℝ) (C : ℕ) (B_s G_s h_s L_s I_s I_m N_0 : ℝ) :
    sbsAccessSinr P'_s ω'_ca_s C B_s G_s h_s L_s I_s I_m N_0 =
      ((P'_s - ω'_ca_s * (C : ℝ)) * B_s * G_s * h_s * L_s) / (I_s + I_m + N_0) := by rfl

@[simp]
theorem sbsAccessSinr_apply
    (P'_s ω'_ca_s : ℝ) (C : ℕ) (B_s G_s h_s L_s I_s I_m N_0 : ℝ) :
    sbsAccessSinr P'_s ω'_ca_s C B_s G_s h_s L_s I_s I_m N_0 =
      ((P'_s - ω'_ca_s * (C : ℝ)) * B_s * G_s * h_s * L_s) / (I_s + I_m + N_0) := by rfl

/-- Point-process realization of `SINR_s` at the typical user served by marked SBS atom `b_s0`
under perfect serving mainlobe alignment `G_s = M * M`, excluding `b_s0` from the SBS-tier shot
noise `M_s ω - Measure.dirac b_s0`. -/
noncomputable def sbsAccessSinrPointProcess {Ω : Type*}
    (M_s M_m : Ω → Measure MarkedBsPoint)
    (P'_s ω'_ca_s : ℝ) (C : ℕ) (P_m_tr B_s B_m M m A_L α_L A_NL α_NL N_0 : ℝ)
    (b_s0 : MarkedBsPoint) (ω : Ω) : ℝ :=
  sbsAccessSinr P'_s ω'_ca_s C B_s (beamGainValue M m .mainMain) b_s0.2.2.2
    (pathLossGain A_L α_L A_NL α_NL b_s0.2.1 ‖b_s0.1‖)
    (tierShotNoiseInterference (fun ω' ↦ M_s ω' - Measure.dirac b_s0)
      (P'_s - ω'_ca_s * (C : ℝ)) B_s M m A_L α_L A_NL α_NL ω)
    (tierShotNoiseInterference M_m P_m_tr B_m M m A_L α_L A_NL α_NL ω)
    N_0

theorem sbsAccessSinrPointProcess_def {Ω : Type*}
    (M_s M_m : Ω → Measure MarkedBsPoint)
    (P'_s ω'_ca_s : ℝ) (C : ℕ) (P_m_tr B_s B_m M m A_L α_L A_NL α_NL N_0 : ℝ)
    (b_s0 : MarkedBsPoint) (ω : Ω) :
    sbsAccessSinrPointProcess M_s M_m P'_s ω'_ca_s C P_m_tr B_s B_m M m A_L α_L A_NL α_NL N_0
        b_s0 ω =
      sbsAccessSinr P'_s ω'_ca_s C B_s (beamGainValue M m .mainMain) b_s0.2.2.2
        (pathLossGain A_L α_L A_NL α_NL b_s0.2.1 ‖b_s0.1‖)
        (tierShotNoiseInterference (fun ω' ↦ M_s ω' - Measure.dirac b_s0)
          (P'_s - ω'_ca_s * (C : ℝ)) B_s M m A_L α_L A_NL α_NL ω)
        (tierShotNoiseInterference M_m P_m_tr B_m M m A_L α_L A_NL α_NL ω)
        N_0 := by rfl

/-- Downlink SINR for a typical user served by an MBS at distance `r_m` with MBS transmit power
`(P'_m - ω'^m_ca * F)`, bias `B_m`, serving antenna gain `G_m`, small-scale fading `h_m`, path-loss
gain `L_m`, SBS-tier interference `I'_s`, MBS-tier interference `I'_m`, and thermal noise `N_0`. -/
noncomputable def mbsAccessSinr
    (P'_m ω'_ca_m : ℝ) (F : ℕ) (B_m G_m h_m L_m I'_s I'_m N_0 : ℝ) : ℝ :=
  ((P'_m - ω'_ca_m * (F : ℝ)) * B_m * G_m * h_m * L_m) / (I'_s + I'_m + N_0)

theorem mbsAccessSinr_def
    (P'_m ω'_ca_m : ℝ) (F : ℕ) (B_m G_m h_m L_m I'_s I'_m N_0 : ℝ) :
    mbsAccessSinr P'_m ω'_ca_m F B_m G_m h_m L_m I'_s I'_m N_0 =
      ((P'_m - ω'_ca_m * (F : ℝ)) * B_m * G_m * h_m * L_m) / (I'_s + I'_m + N_0) := by rfl

@[simp]
theorem mbsAccessSinr_apply
    (P'_m ω'_ca_m : ℝ) (F : ℕ) (B_m G_m h_m L_m I'_s I'_m N_0 : ℝ) :
    mbsAccessSinr P'_m ω'_ca_m F B_m G_m h_m L_m I'_s I'_m N_0 =
      ((P'_m - ω'_ca_m * (F : ℝ)) * B_m * G_m * h_m * L_m) / (I'_s + I'_m + N_0) := by rfl

/-- Point-process realization of `SINR_m` at the typical user served by marked MBS atom `b_m0`
under perfect serving mainlobe alignment `G_m = M * M`, excluding `b_m0` from the MBS-tier shot
noise `M_m ω - Measure.dirac b_m0`. -/
noncomputable def mbsAccessSinrPointProcess {Ω : Type*}
    (M_s M_m : Ω → Measure MarkedBsPoint)
    (P'_m ω'_ca_m : ℝ) (F : ℕ) (P_s_tr B_s B_m M m A_L α_L A_NL α_NL N_0 : ℝ)
    (b_m0 : MarkedBsPoint) (ω : Ω) : ℝ :=
  mbsAccessSinr P'_m ω'_ca_m F B_m (beamGainValue M m .mainMain) b_m0.2.2.2
    (pathLossGain A_L α_L A_NL α_NL b_m0.2.1 ‖b_m0.1‖)
    (tierShotNoiseInterference M_s P_s_tr B_s M m A_L α_L A_NL α_NL ω)
    (tierShotNoiseInterference (fun ω' ↦ M_m ω' - Measure.dirac b_m0)
      (P'_m - ω'_ca_m * (F : ℝ)) B_m M m A_L α_L A_NL α_NL ω)
    N_0

theorem mbsAccessSinrPointProcess_def {Ω : Type*}
    (M_s M_m : Ω → Measure MarkedBsPoint)
    (P'_m ω'_ca_m : ℝ) (F : ℕ) (P_s_tr B_s B_m M m A_L α_L A_NL α_NL N_0 : ℝ)
    (b_m0 : MarkedBsPoint) (ω : Ω) :
    mbsAccessSinrPointProcess M_s M_m P'_m ω'_ca_m F P_s_tr B_s B_m M m A_L α_L A_NL α_NL N_0
        b_m0 ω =
      mbsAccessSinr P'_m ω'_ca_m F B_m (beamGainValue M m .mainMain) b_m0.2.2.2
        (pathLossGain A_L α_L A_NL α_NL b_m0.2.1 ‖b_m0.1‖)
        (tierShotNoiseInterference M_s P_s_tr B_s M m A_L α_L A_NL α_NL ω)
        (tierShotNoiseInterference (fun ω' ↦ M_m ω' - Measure.dirac b_m0)
          (P'_m - ω'_ca_m * (F : ℝ)) B_m M m A_L α_L A_NL α_NL ω)
        N_0 := by rfl

/-- Wireless backhaul SINR for a typical SBS served by an MBS at distance `r_bh` with MBS transmit
power `(P'_m - ω'^m_ca * F)`, bias `B_m`, serving antenna gain `G_m`, fading `h_m`, path-loss gain
`L_bh`, inter-MBS backhaul interference `I_bh`, and thermal noise `N_0`. -/
noncomputable def backhaulSinr
    (P'_m ω'_ca_m : ℝ) (F : ℕ) (B_m G_m h_m L_bh I_bh N_0 : ℝ) : ℝ :=
  ((P'_m - ω'_ca_m * (F : ℝ)) * B_m * G_m * h_m * L_bh) / (I_bh + N_0)

theorem backhaulSinr_def
    (P'_m ω'_ca_m : ℝ) (F : ℕ) (B_m G_m h_m L_bh I_bh N_0 : ℝ) :
    backhaulSinr P'_m ω'_ca_m F B_m G_m h_m L_bh I_bh N_0 =
      ((P'_m - ω'_ca_m * (F : ℝ)) * B_m * G_m * h_m * L_bh) / (I_bh + N_0) := by rfl

@[simp]
theorem backhaulSinr_apply
    (P'_m ω'_ca_m : ℝ) (F : ℕ) (B_m G_m h_m L_bh I_bh N_0 : ℝ) :
    backhaulSinr P'_m ω'_ca_m F B_m G_m h_m L_bh I_bh N_0 =
      ((P'_m - ω'_ca_m * (F : ℝ)) * B_m * G_m * h_m * L_bh) / (I_bh + N_0) := by rfl

/-- Point-process realization of wireless backhaul `SINR_bh` at a typical SBS at the origin served
by marked MBS atom `b_m0` under perfect serving mainlobe alignment `G_m = M * M`, excluding `b_m0`
from the MBS-tier shot noise `M_m ω - Measure.dirac b_m0`. -/
noncomputable def backhaulSinrPointProcess {Ω : Type*}
    (M_m : Ω → Measure MarkedBsPoint)
    (P'_m ω'_ca_m : ℝ) (F : ℕ) (B_m M m A_L α_L A_NL α_NL N_0 : ℝ)
    (b_m0 : MarkedBsPoint) (ω : Ω) : ℝ :=
  backhaulSinr P'_m ω'_ca_m F B_m (beamGainValue M m .mainMain) b_m0.2.2.2
    (pathLossGain A_L α_L A_NL α_NL b_m0.2.1 ‖b_m0.1‖)
    (tierShotNoiseInterference (fun ω' ↦ M_m ω' - Measure.dirac b_m0)
      (P'_m - ω'_ca_m * (F : ℝ)) B_m M m A_L α_L A_NL α_NL ω)
    N_0

theorem backhaulSinrPointProcess_def {Ω : Type*}
    (M_m : Ω → Measure MarkedBsPoint)
    (P'_m ω'_ca_m : ℝ) (F : ℕ) (B_m M m A_L α_L A_NL α_NL N_0 : ℝ)
    (b_m0 : MarkedBsPoint) (ω : Ω) :
    backhaulSinrPointProcess M_m P'_m ω'_ca_m F B_m M m A_L α_L A_NL α_NL N_0 b_m0 ω =
      backhaulSinr P'_m ω'_ca_m F B_m (beamGainValue M m .mainMain) b_m0.2.2.2
        (pathLossGain A_L α_L A_NL α_NL b_m0.2.1 ‖b_m0.1‖)
        (tierShotNoiseInterference (fun ω' ↦ M_m ω' - Measure.dirac b_m0)
          (P'_m - ω'_ca_m * (F : ℝ)) B_m M m A_L α_L A_NL α_NL ω)
        N_0 := by rfl

/-! ### Section II-E: Spectrum Partition Strategies (FSA & DSA) -/

/-- Fixed Spectrum Allocation (FSA) Shannon transmission rate `(1 / 2) * W * log_2(1 + sinr)` for
any link role `bh`, `m`, or `s` under equal `0.5 W` access/backhaul bandwidth split. -/
noncomputable def fsaLinkRate (W : ℝ) (_role : LinkRole) (sinr : ℝ) : ℝ :=
  (1 / 2) * W * Real.logb 2 (1 + sinr)

theorem fsaLinkRate_def (W : ℝ) (role : LinkRole) (sinr : ℝ) :
    fsaLinkRate W role sinr = (1 / 2) * W * Real.logb 2 (1 + sinr) := by rfl

@[simp]
theorem fsaLinkRate_apply (W : ℝ) (role : LinkRole) (sinr : ℝ) :
    fsaLinkRate W role sinr = (1 / 2) * W * Real.logb 2 (1 + sinr) := by rfl

/-- Dynamic Spectrum Allocation (DSA) wireless backhaul transmission rate
`(1 - η) * W * log_2(1 + sinr_bh)` for access spectrum partition ratio `η ∈ [0, 1]`. -/
noncomputable def dsaBackhaulRate (η W sinr_bh : ℝ) : ℝ :=
  (1 - η) * W * Real.logb 2 (1 + sinr_bh)

theorem dsaBackhaulRate_def (η W sinr_bh : ℝ) :
    dsaBackhaulRate η W sinr_bh = (1 - η) * W * Real.logb 2 (1 + sinr_bh) := by rfl

@[simp]
theorem dsaBackhaulRate_apply (η W sinr_bh : ℝ) :
    dsaBackhaulRate η W sinr_bh = (1 - η) * W * Real.logb 2 (1 + sinr_bh) := by rfl

/-- Dynamic Spectrum Allocation (DSA) wireless access transmission rate `η * W * log_2(1 + sinr_ac)`
for either SBS or MBS access links under access spectrum partition ratio `η ∈ [0, 1]`. -/
noncomputable def dsaAccessRate (η W sinr_ac : ℝ) : ℝ :=
  η * W * Real.logb 2 (1 + sinr_ac)

theorem dsaAccessRate_def (η W sinr_ac : ℝ) :
    dsaAccessRate η W sinr_ac = η * W * Real.logb 2 (1 + sinr_ac) := by rfl

@[simp]
theorem dsaAccessRate_apply (η W sinr_ac : ℝ) :
    dsaAccessRate η W sinr_ac = η * W * Real.logb 2 (1 + sinr_ac) := by rfl

/-- Unified Dynamic Spectrum Allocation Shannon rate across all three `LinkRole`s (`backhaul`,
`mbsAccess`, `sbsAccess`). -/
noncomputable def dsaLinkRate (η W : ℝ) (role : LinkRole) (sinr : ℝ) : ℝ :=
  match role with
  | .backhaul => dsaBackhaulRate η W sinr
  | .mbsAccess => dsaAccessRate η W sinr
  | .sbsAccess => dsaAccessRate η W sinr

theorem dsaLinkRate_def (η W : ℝ) (role : LinkRole) (sinr : ℝ) :
    dsaLinkRate η W role sinr =
      match role with
      | .backhaul => dsaBackhaulRate η W sinr
      | .mbsAccess => dsaAccessRate η W sinr
      | .sbsAccess => dsaAccessRate η W sinr := by rfl

/-- Fixed Spectrum Allocation coincides with Dynamic Spectrum Allocation at `η = 1 / 2` across all
link roles. -/
theorem dsaLinkRate_half_eq_fsaLinkRate (W : ℝ) (role : LinkRole) (sinr : ℝ) :
    dsaLinkRate (1 / 2) W role sinr = fsaLinkRate W role sinr := by
  cases role
  · simp only [dsaLinkRate_def, dsaBackhaulRate_apply, fsaLinkRate_apply]
    ring
  · simp only [dsaLinkRate_def, dsaAccessRate_apply, fsaLinkRate_apply]
  · simp only [dsaLinkRate_def, dsaAccessRate_apply, fsaLinkRate_apply]

end Papers.arxiv_2201_01037
