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

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.PalmCalculus
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Probability.Distributions.Zipf.Finite
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Spatial Network, Caching, and Power Consumption Model

This module formalizes Sections II-A, II-B, and II-C of Chenwu Zhang, Hancheng Lu, and Zhuojia Gu,
*Analysis and Optimization of Cache-Enabled mmWave HetNets with Integrated Access and Backhaul*
(`arXiv:2201.01037v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.01037».NetworkTier`, `Papers.«arxiv-2201.01037».LinkState`,
  `Papers.«arxiv-2201.01037».AntennaEnd`, `Papers.«arxiv-2201.01037».BeamGainPair`,
  `Papers.«arxiv-2201.01037».LinkRole`: discrete carrier types for the two-tier MBS/SBS
  architecture, LOS/NLOS propagation states, transceiver ends, sectorial antenna lobe-alignment
  outcomes, and access/backhaul links.
* `Papers.«arxiv-2201.01037».planarPppIntensity`,
  `Papers.«arxiv-2201.01037».lintegral_radial_euclideanFinTwo`,
  `Papers.«arxiv-2201.01037».setLIntegral_radial_ball_euclideanFinTwo`,
  `Papers.«arxiv-2201.01037».setLIntegral_radial_compl_closedBall_euclideanFinTwo`,
  `Papers.«arxiv-2201.01037».planarPpp_voidProb_ball`,
  `Papers.«arxiv-2201.01037».slivnyak_origin_reducedPalm`: planar homogeneous Poisson point process
  intensity measure on `EuclideanSpace ℝ (Fin 2)`, polar-coordinate radial integration on the plane,
  disks, and exteriors, void probabilities, and Slivnyak's reduced-Palm invariance at the origin.
* `Papers.«arxiv-2201.01037».zipfPopularity`, `Papers.«arxiv-2201.01037».cacheHitRatio`,
  `Papers.«arxiv-2201.01037».uniformCacheHitRatio`: Zipf file popularity and SBS cache hit ratios
  on `TauCeti.Probability.finiteZipfMeasure` (plus the uniform-caching benchmark hit ratio).
* `Papers.«arxiv-2201.01037».cachingPower`, `Papers.«arxiv-2201.01037».bsTotalPower`,
  `Papers.«arxiv-2201.01037».effectiveMaxTransmitPower`,
  `Papers.«arxiv-2201.01037».effectiveCachePowerSlope`,
  `Papers.«arxiv-2201.01037».fullBudgetTransmitPower`: energy-proportional caching and base-station
  power consumption model.

## Source correspondence

* Section II-A (`Alter_APT1211revise.tex:355-367`): planar PPP network model and Slivnyak's theorem
  at the origin (`planarPppIntensity`, `planarPpp_voidProb_ball`, `slivnyak_origin_reducedPalm`).
* Section II-B (`Alter_APT1211revise.tex:390-399`, `\label{HitRatio}`): Zipf file popularity and
  SBS cache hit ratio (`zipfPopularity`, `cacheHitRatio`, `cacheHitRatio_eq_sum_div`).
* Section II-C (`Alter_APT1211revise.tex:400-406`): MBS/SBS power consumption and transmit power
  budget (`bsTotalPower`, `fullBudgetTransmitPower`, `fullBudgetTransmitPower_eq_sub`).

-/

public section

namespace Papers.arxiv_2201_01037

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### Discrete Carrier Indices -/

/-- Base-station tier in the two-tier millimeter-wave heterogeneous network: small base station
(`sbs`) or macro base station (`mbs`). -/
inductive NetworkTier : Type
  | /-- Small base station tier (`s`). -/ sbs
  | /-- Macro base station tier (`m`). -/ mbs
  deriving DecidableEq, Repr

/-- Finite enumeration of `NetworkTier`. -/
instance instFintypeNetworkTier : Fintype NetworkTier where
  elems := {.sbs, .mbs}
  complete x := by cases x <;> simp

/-- Millimeter-wave propagation link state: line-of-sight (`los`) or non-line-of-sight (`nlos`). -/
inductive LinkState : Type
  | /-- Line-of-sight propagation path (`L`). -/ los
  | /-- Non-line-of-sight propagation path (`NL`). -/ nlos
  deriving DecidableEq, Repr

/-- Finite enumeration of `LinkState`. -/
instance instFintypeLinkState : Fintype LinkState where
  elems := {.los, .nlos}
  complete x := by cases x <;> simp

/-- Discrete measurable space on `LinkState`. -/
instance instMeasurableSpaceLinkState : MeasurableSpace LinkState := ⊤

/-- Discrete measurability on `LinkState`. -/
instance instDiscreteMeasurableSpaceLinkState : DiscreteMeasurableSpace LinkState :=
  ⟨fun _ ↦ trivial⟩

/-- Transceiver end index (`T` for transmitter, `R` for receiver) in the sectorial antenna model. -/
inductive AntennaEnd : Type
  | /-- Transmit antenna end (`T`). -/ tx
  | /-- Receive antenna end (`R`). -/ rx
  deriving DecidableEq, Repr

/-- Finite enumeration of `AntennaEnd`. -/
instance instFintypeAntennaEnd : Fintype AntennaEnd where
  elems := {.tx, .rx}
  complete x := by cases x <;> simp

/-- Directional beamforming lobe-alignment outcome across transmitter and receiver:
mainlobe-mainlobe (`mainMain`), mainlobe-sidelobe (`mainSide`), or sidelobe-sidelobe
(`sideSide`). -/
inductive BeamGainPair : Type
  | /-- Both transceiver ends aligned in their mainlobes (`MM`). -/ mainMain
  | /-- Exactly one transceiver end in its mainlobe and one in its sidelobe (`Mm`). -/ mainSide
  | /-- Both transceiver ends in their sidelobes (`mm`). -/ sideSide
  deriving DecidableEq, Repr

/-- Finite enumeration of `BeamGainPair`. -/
instance instFintypeBeamGainPair : Fintype BeamGainPair where
  elems := {.mainMain, .mainSide, .sideSide}
  complete x := by cases x <;> simp

/-- Discrete measurable space on `BeamGainPair`. -/
instance instMeasurableSpaceBeamGainPair : MeasurableSpace BeamGainPair := ⊤

/-- Discrete measurability on `BeamGainPair`. -/
instance instDiscreteMeasurableSpaceBeamGainPair : DiscreteMeasurableSpace BeamGainPair :=
  ⟨fun _ ↦ trivial⟩

/-- Transmission link role in the integrated access and backhaul network: wireless backhaul link
(`backhaul`), MBS access link (`mbsAccess`), or SBS access link (`sbsAccess`). -/
inductive LinkRole : Type
  | /-- Wireless backhaul link from MBS to SBS (`bh`). -/ backhaul
  | /-- Direct wireless access link from MBS to user (`m`). -/ mbsAccess
  | /-- Wireless access link from SBS to user (`s`). -/ sbsAccess
  deriving DecidableEq, Repr

/-- Finite enumeration of `LinkRole`. -/
instance instFintypeLinkRole : Fintype LinkRole where
  elems := {.backhaul, .mbsAccess, .sbsAccess}
  complete x := by cases x <;> simp

/-! ### Section II-A: Planar Homogeneous Poisson Point Process & Radial Integration -/

/-- Homogeneous intensity measure `lam • volume` on the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarPppIntensity (lam : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))

theorem planarPppIntensity_def (lam : ℝ) :
    planarPppIntensity lam =
      ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by rfl

@[simp]
theorem planarPppIntensity_apply (lam : ℝ) (s : Set (EuclideanSpace ℝ (Fin 2))) :
    planarPppIntensity lam s =
      ENNReal.ofReal lam * (volume : Measure (EuclideanSpace ℝ (Fin 2))) s := by
  simp [planarPppIntensity]

/-- `SigmaFinite` instance for `planarPppIntensity`. -/
instance instSigmaFinitePlanarPppIntensity (lam : ℝ) :
    SigmaFinite (planarPppIntensity lam) :=
  ⟨⟨{ set := spanningSets (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ by
        rw [planarPppIntensity_apply]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top volume n)
      spanning := iUnion_spanningSets volume }⟩⟩

/-- Measure-preserving equivalence between `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)` used for planar
polar-coordinate integration. -/
private noncomputable def realProdEquivEuclideanFinTwo :
    (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem measurePreserving_realProdEquivEuclideanFinTwo :
    MeasurePreserving realProdEquivEuclideanFinTwo volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.trans
    (PiLp.volume_preserving_toLp (ι := Fin 2))

private theorem norm_realProdEquivEuclideanFinTwo (p : ℝ × ℝ) :
    ‖realProdEquivEuclideanFinTwo p‖ = √(p.1 ^ 2 + p.2 ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [realProdEquivEuclideanFinTwo, Fin.sum_univ_two]

private theorem norm_realProdEquiv_polarCoord_symm {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    ‖realProdEquivEuclideanFinTwo (polarCoord.symm p)‖ = p.1 := by
  have hr : 0 < p.1 := by
    rw [polarCoord_target] at hp
    exact hp.1
  rw [norm_realProdEquivEuclideanFinTwo]
  have hsq : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
    simp only [polarCoord_symm_apply]
    calc
      (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2
          = p.1 ^ 2 * (cos p.2 ^ 2 + sin p.2 ^ 2) := by ring
      _ = p.1 ^ 2 := by rw [cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_sq hr.le]

/-- Polar-coordinate identity for radially symmetric nonnegative functions on
`EuclideanSpace ℝ (Fin 2)`: integrating `g ‖x‖` against planar Lebesgue measure yields `2π` times
the one-dimensional radial integral of `r * g r` over `(0, ∞)`. -/
theorem lintegral_radial_euclideanFinTwo {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x : EuclideanSpace ℝ (Fin 2), g ‖x‖) =
      ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g r := by
  have hmp := measurePreserving_realProdEquivEuclideanFinTwo
  have hcomp :
      (∫⁻ x : EuclideanSpace ℝ (Fin 2), g ‖x‖) =
        ∫⁻ p : ℝ × ℝ, g ‖realProdEquivEuclideanFinTwo p‖ := by
    simpa [Function.comp_def] using (hmp.lintegral_comp (hg.comp measurable_norm)).symm
  rw [hcomp, ← lintegral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦ g ‖realProdEquivEuclideanFinTwo p‖)]
  have hcongr :
      ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • g ‖realProdEquivEuclideanFinTwo (polarCoord.symm p)‖ =
        ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (ENNReal.ofReal p.1 * g p.1) * 1 := by
    rw [polarCoord_target]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp ↦ ?_)
    have hp' : p ∈ polarCoord.target := by rwa [polarCoord_target]
    rw [norm_realProdEquiv_polarCoord_symm hp', smul_eq_mul, mul_one]
  rw [hcongr, Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply, MeasurableSet.univ, univ_inter,
    Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_one]
  rw [lintegral_mul_const _ (by fun_prop), mul_comm]

/-- Polar-coordinate integration of `g ‖x‖` over the open ball `Metric.ball 0 R` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem setLIntegral_radial_ball_euclideanFinTwo {g : ℝ → ℝ≥0∞} (hg : Measurable g) (R : ℝ) :
    (∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, g ‖x‖) =
      ENNReal.ofReal (2 * π) * ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal r * g r := by
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
  have hind :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator (fun y ↦ g ‖y‖) x) =
        fun x ↦ (Iio R).indicator g ‖x‖ := by
    ext x
    by_cases hx : ‖x‖ < R
    · simp [Metric.mem_ball, dist_zero_right, hx]
    · simp [Metric.mem_ball, dist_zero_right, hx]
  rw [hind, lintegral_radial_euclideanFinTwo (hg.indicator measurableSet_Iio)]
  congr 1
  have hIoo : Ioo (0 : ℝ) R = Iio R ∩ Ioi (0 : ℝ) := inter_comm (Ioi 0) (Iio R)
  rw [hIoo, ← setLIntegral_indicator measurableSet_Iio]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun r _ ↦ ?_)
  by_cases hr : r < R <;> simp [hr]

/-- Polar-coordinate integration of `g ‖x‖` over the exterior `(Metric.closedBall 0 R)ᶜ` on
`EuclideanSpace ℝ (Fin 2)` for `0 ≤ R`. -/
theorem setLIntegral_radial_compl_closedBall_euclideanFinTwo {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ, g ‖x‖) =
      ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi R, ENNReal.ofReal r * g r := by
  rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet.compl]
  have hind :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ.indicator (fun y ↦ g ‖y‖) x) =
        fun x ↦ (Ioi R).indicator g ‖x‖ := by
    ext x
    by_cases hx : R < ‖x‖
    · simp [Metric.mem_closedBall, dist_zero_right, not_le.mpr hx, hx]
    · simp [Metric.mem_closedBall, dist_zero_right, not_lt.mp hx, hx]
  rw [hind, lintegral_radial_euclideanFinTwo (hg.indicator (measurableSet_Ioi (a := R)))]
  congr 1
  have hsub : Ioi R = Ioi R ∩ Ioi (0 : ℝ) := by
    ext r
    simp only [mem_Ioi, mem_inter_iff]
    exact ⟨fun hr ↦ ⟨hr, lt_of_le_of_lt hR hr⟩, fun h ↦ h.1⟩
  conv_rhs => rw [hsub, ← setLIntegral_indicator (measurableSet_Ioi (a := R))]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun r _ ↦ ?_)
  by_cases hr : R < r <;> simp [hr]

/-- Evaluation of `(ENNReal.ofReal x).expNeg` in `ℝ` for nonnegative `x`. -/
theorem toReal_expNeg_ofReal {x : ℝ} (hx : 0 ≤ x) :
    ((ENNReal.ofReal x).expNeg : ℝ≥0∞).toReal = Real.exp (-x) := by
  rw [ENNReal.ofReal, ENNReal.expNeg_coe, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (Real.exp_nonneg _), Real.coe_toNNReal x hx]

/-- Canonical existence of a planar homogeneous Poisson point process with intensity `lam` via
`Measure.poissonLaw`. -/
theorem isPoissonRandomMeasure_planarPppLaw (lam : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure
      (planarPppIntensity lam).poissonLaw id (planarPppIntensity lam) :=
  TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (planarPppIntensity lam)

/-- Void probability of an open ball `Metric.ball x r` for a planar homogeneous Poisson point
process with nonnegative intensity `lam` and radius `0 ≤ r`. -/
theorem planarPpp_voidProb_ball {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (planarPppIntensity lam))
    (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    (P.voidProb N (Metric.ball x r)).toReal = Real.exp (-π * r ^ 2 * lam) := by
  rw [hN.voidProb_eq Metric.isOpen_ball.measurableSet]
  simp only [planarPppIntensity_apply, EuclideanSpace.volume_ball_fin_two]
  have hprod :
      ENNReal.ofReal lam * (ENNReal.ofReal r ^ 2 * ENNReal.ofReal π) =
        ENNReal.ofReal (π * r ^ 2 * lam) := by
    rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r),
      ← ENNReal.ofReal_mul hlam]
    congr 1
    ring
  rw [hprod, toReal_expNeg_ofReal (by positivity)]
  congr 1
  ring

/-- Void probability of a closed ball `Metric.closedBall x r` for a planar homogeneous Poisson point
process with nonnegative intensity `lam` and radius `0 ≤ r`. -/
theorem planarPpp_voidProb_closedBall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (planarPppIntensity lam))
    (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    (P.voidProb N (Metric.closedBall x r)).toReal = Real.exp (-π * r ^ 2 * lam) := by
  rw [hN.voidProb_eq Metric.isClosed_closedBall.measurableSet]
  simp only [planarPppIntensity_apply, EuclideanSpace.volume_closedBall_fin_two]
  have hprod :
      ENNReal.ofReal lam * (ENNReal.ofReal r ^ 2 * ENNReal.ofReal π) =
        ENNReal.ofReal (π * r ^ 2 * lam) := by
    rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r),
      ← ENNReal.ofReal_mul hlam]
    congr 1
    ring
  rw [hprod, toReal_expNeg_ofReal (by positivity)]
  congr 1
  ring

/-- Slivnyak's theorem for the planar homogeneous Poisson point process: conditioning on a point at
the origin (and across all spatial locations) yields a constant reduced Palm kernel equal to the
unconditional law `P.map N`, while the unreduced Palm kernel adds `Measure.dirac 0` at `0`. -/
theorem slivnyak_origin_reducedPalm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (planarPppIntensity lam)) :
    IsReducedPalmKernel P N (planarPppIntensity lam)
        (Kernel.const (EuclideanSpace ℝ (Fin 2)) (P.map N)) ∧
      (Kernel.const (EuclideanSpace ℝ (Fin 2)) (P.map N)).addDirac 0 =
        (P.map N).map (· + Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff hN.measurable.aemeasurable).mpr inferInstance
  refine ⟨hN.isReducedPalmKernel_const_map, ?_⟩
  rw [Kernel.addDirac_apply, Kernel.const_apply]

/-! ### Section II-B: Zipf File Popularity and SBS Cache Hit Ratio -/

/-- Zipf popularity `p_f` of file `f` in a library of `F` files with skewness parameter `γ_p`,
defined via the canonical finite Zipf probability measure
`TauCeti.Probability.finiteZipfMeasure`. -/
noncomputable def zipfPopularity (F : ℕ) (γ_p : ℝ) (f : ℕ) : ℝ :=
  (TauCeti.Probability.finiteZipfMeasure F γ_p).real {f}

theorem zipfPopularity_def (F : ℕ) (γ_p : ℝ) (f : ℕ) :
    zipfPopularity F γ_p f = (TauCeti.Probability.finiteZipfMeasure F γ_p).real {f} := by rfl

/-- Explicit Zipf ratio formula `f ^ (-γ_p) / ∑_{g=1}^F g ^ (-γ_p)` for `f ∈ {1, ..., F}`. -/
theorem zipfPopularity_eq_div {F f : ℕ} (γ_p : ℝ) (hf : f ∈ Finset.Icc 1 F) :
    zipfPopularity F γ_p f =
      (f : ℝ) ^ (-γ_p) / ∑ g ∈ Finset.Icc 1 F, (g : ℝ) ^ (-γ_p) := by
  rw [zipfPopularity_def, TauCeti.Probability.finiteZipfMeasure_real_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd hf h), TauCeti.Probability.finiteZipfNormalizer_def]

/-- Under highest-popularity-first caching of the `C` most popular files out of `F`, the SBS cache
hit ratio `p_h(C)` is the finite Zipf measure of `{0, ..., C}`. -/
noncomputable def cacheHitRatio (F : ℕ) (γ_p : ℝ) (C : ℕ) : ℝ :=
  (TauCeti.Probability.finiteZipfMeasure F γ_p).real (Iic C)

theorem cacheHitRatio_def (F : ℕ) (γ_p : ℝ) (C : ℕ) :
    cacheHitRatio F γ_p C = (TauCeti.Probability.finiteZipfMeasure F γ_p).real (Iic C) := by rfl

/-- Explicit Zipf partial-sum ratio `(∑_{f=1}^C f ^ (-γ_p)) / (∑_{g=1}^F g ^ (-γ_p))` for the SBS
cache hit ratio when `C ≤ F`. -/
theorem cacheHitRatio_eq_sum_div {F C : ℕ} (γ_p : ℝ) (hCF : C ≤ F) :
    cacheHitRatio F γ_p C =
      (∑ f ∈ Finset.Icc 1 C, (f : ℝ) ^ (-γ_p)) /
        (∑ g ∈ Finset.Icc 1 F, (g : ℝ) ^ (-γ_p)) := by
  rw [cacheHitRatio_def, TauCeti.Probability.finiteZipfMeasure_real_Iic, min_eq_right hCF,
    TauCeti.Probability.finiteZipfNormalizer_def, TauCeti.Probability.finiteZipfNormalizer_def]

@[simp]
theorem cacheHitRatio_zero (F : ℕ) (γ_p : ℝ) : cacheHitRatio F γ_p 0 = 0 := by
  rw [cacheHitRatio_def, TauCeti.Probability.finiteZipfMeasure_real_Iic, min_zero,
    TauCeti.Probability.finiteZipfNormalizer_zero_left, zero_div]

@[simp]
theorem cacheHitRatio_self {F : ℕ} (hF : 0 < F) (γ_p : ℝ) : cacheHitRatio F γ_p F = 1 := by
  rw [cacheHitRatio_def, TauCeti.Probability.finiteZipfMeasure_real_Iic_self hF]

theorem cacheHitRatio_nonneg (F : ℕ) (γ_p : ℝ) (C : ℕ) : 0 ≤ cacheHitRatio F γ_p C := by
  rw [cacheHitRatio_def]
  exact measureReal_nonneg

theorem cacheHitRatio_le_one {F : ℕ} (hF : 0 < F) (γ_p : ℝ) (C : ℕ) :
    cacheHitRatio F γ_p C ≤ 1 := by
  rw [cacheHitRatio_def]
  have : IsProbabilityMeasure (TauCeti.Probability.finiteZipfMeasure F γ_p) :=
    TauCeti.Probability.isProbabilityMeasure_finiteZipfMeasure hF γ_p
  exact measureReal_le_one

/-- Increasing the SBS cache capacity `C` monotonically increases the cache hit ratio `p_h(C)`. -/
theorem cacheHitRatio_mono (F : ℕ) (γ_p : ℝ) {C₁ C₂ : ℕ} (hC : C₁ ≤ C₂) :
    cacheHitRatio F γ_p C₁ ≤ cacheHitRatio F γ_p C₂ := by
  rw [cacheHitRatio_def, cacheHitRatio_def]
  exact measureReal_mono (Iic_subset_Iic.mpr hC)

/-- Adding at least one cached file within the library size strictly increases the SBS cache hit
ratio. -/
theorem cacheHitRatio_strictMonoOn {F : ℕ} (γ_p : ℝ) {C₁ C₂ : ℕ}
    (hC : C₁ < C₂) (hC₂ : C₂ ≤ F) :
    cacheHitRatio F γ_p C₁ < cacheHitRatio F γ_p C₂ := by
  have hF : 0 < F := lt_of_lt_of_le (Nat.zero_le C₁ |>.trans_lt hC) hC₂
  rw [cacheHitRatio_eq_sum_div γ_p (hC.le.trans hC₂), cacheHitRatio_eq_sum_div γ_p hC₂]
  have hden : 0 < ∑ g ∈ Finset.Icc 1 F, (g : ℝ) ^ (-γ_p) := by
    rw [← TauCeti.Probability.finiteZipfNormalizer_def]
    exact TauCeti.Probability.finiteZipfNormalizer_pos hF γ_p
  refine div_lt_div_of_pos_right ?_ hden
  refine Finset.sum_lt_sum_of_subset (Finset.Icc_subset_Icc_right hC.le)
    (Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.zero_le C₁ |>.trans_lt hC), le_rfl⟩) ?_ ?_ ?_
  · simp [hC.not_ge]
  · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.zero_le C₁ |>.trans_lt hC)) _
  · intro x _ _
    exact Real.rpow_nonneg (Nat.cast_nonneg x) _

/-- Cache hit ratio `C / F` when caching `C` files uniformly at random from a library of `F` files
(the uniform-cache baseline of Section V-D); equals `cacheHitRatio F 0 C` for `0 < F` and
`C ≤ F`. -/
noncomputable def uniformCacheHitRatio (F C : ℕ) : ℝ :=
  (min F C : ℕ) / (F : ℝ)

theorem uniformCacheHitRatio_def (F C : ℕ) :
    uniformCacheHitRatio F C = (min F C : ℕ) / (F : ℝ) := by rfl

/-- Under zero Zipf skewness (`γ_p = 0`), popularity-first caching coincides with uniform caching
hit ratio `min F C / F`. -/
theorem cacheHitRatio_zero_skew_eq_uniform (F C : ℕ) :
    cacheHitRatio F 0 C = uniformCacheHitRatio F C := by
  rw [cacheHitRatio_def, TauCeti.Probability.finiteZipfMeasure_real_Iic,
    TauCeti.Probability.finiteZipfNormalizer_zero_right,
    TauCeti.Probability.finiteZipfNormalizer_zero_right, uniformCacheHitRatio_def]

/-- For nonnegative Zipf skewness `0 ≤ γ_p` and `C ≤ F`, highest-popularity-first caching achieves
at least the uniform-cache hit ratio `C / F` (Chebyshev's sum inequality on nonincreasing weights
`f ^ (-γ_p)`). -/
theorem uniformCacheHitRatio_le_cacheHitRatio {F C : ℕ} {γ_p : ℝ}
    (hγ : 0 ≤ γ_p) (hCF : C ≤ F) :
    uniformCacheHitRatio F C ≤ cacheHitRatio F γ_p C := by
  rcases eq_or_lt_of_le (Nat.zero_le F) with rfl | hF
  · have hC0 : C = 0 := Nat.eq_zero_of_le_zero hCF
    subst hC0
    simp [uniformCacheHitRatio_def]
  rw [uniformCacheHitRatio_def, min_eq_right hCF, cacheHitRatio_eq_sum_div γ_p hCF]
  rcases eq_or_lt_of_le (Nat.zero_le C) with rfl | hC
  · simp
  have hden : 0 < ∑ g ∈ Finset.Icc 1 F, (g : ℝ) ^ (-γ_p) := by
    rw [← TauCeti.Probability.finiteZipfNormalizer_def]
    exact TauCeti.Probability.finiteZipfNormalizer_pos hF γ_p
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hF) hden]
  have hsplit :
      Finset.Icc 1 F = Finset.Icc 1 C ∪ Finset.Icc (C + 1) F := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 C) (Finset.Icc (C + 1) F) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_Icc] at hx₁ hx₂
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hlow : ∀ f ∈ Finset.Icc 1 C, (C : ℝ) ^ (-γ_p) ≤ (f : ℝ) ^ (-γ_p) := by
    intro f hf
    simp only [Finset.mem_Icc] at hf
    have hfpos : (0 : ℝ) < f := Nat.cast_pos.mpr hf.1
    rw [Real.rpow_neg (Nat.cast_nonneg C), Real.rpow_neg (Nat.cast_nonneg f)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hfpos γ_p)
      (Real.rpow_le_rpow hfpos.le (Nat.cast_le.mpr hf.2) hγ)
  have hhigh : ∀ g ∈ Finset.Icc (C + 1) F, (g : ℝ) ^ (-γ_p) ≤ (C : ℝ) ^ (-γ_p) := by
    intro g hg
    simp only [Finset.mem_Icc] at hg
    have hCpos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
    rw [Real.rpow_neg (Nat.cast_nonneg g), Real.rpow_neg (Nat.cast_nonneg C)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hCpos γ_p)
      (Real.rpow_le_rpow hCpos.le (Nat.cast_le.mpr (by omega)) hγ)
  have hsum1 : (C : ℝ) * (C : ℝ) ^ (-γ_p) ≤ ∑ f ∈ Finset.Icc 1 C, (f : ℝ) ^ (-γ_p) := by
    calc
      (C : ℝ) * (C : ℝ) ^ (-γ_p)
          = ∑ _f ∈ Finset.Icc 1 C, (C : ℝ) ^ (-γ_p) := by simp [Nat.card_Icc]
      _ ≤ ∑ f ∈ Finset.Icc 1 C, (f : ℝ) ^ (-γ_p) := Finset.sum_le_sum hlow
  have hsum2 :
      ∑ g ∈ Finset.Icc (C + 1) F, (g : ℝ) ^ (-γ_p) ≤ ((F - C : ℕ) : ℝ) * (C : ℝ) ^ (-γ_p) := by
    calc
      ∑ g ∈ Finset.Icc (C + 1) F, (g : ℝ) ^ (-γ_p)
          ≤ ∑ _g ∈ Finset.Icc (C + 1) F, (C : ℝ) ^ (-γ_p) := Finset.sum_le_sum hhigh
      _ = ((F - C : ℕ) : ℝ) * (C : ℝ) ^ (-γ_p) := by simp [Nat.card_Icc]
  have hsub : ((F - C : ℕ) : ℝ) = (F : ℝ) - (C : ℝ) := Nat.cast_sub hCF
  rw [hsub] at hsum2
  nlinarith [Finset.sum_nonneg (fun f (_ : f ∈ Finset.Icc 1 C) ↦
    Real.rpow_nonneg (Nat.cast_nonneg f) (-γ_p))]

/-! ### Section II-C: Base-Station Power Consumption Model -/

/-- Energy-proportional caching power consumption `ω_ca * s * numFiles` for storing `numFiles`
equal-size files of size `s` bits with caching power coefficient `ω_ca`. -/
def cachingPower (ω_ca s : ℝ) (numFiles : ℕ) : ℝ :=
  ω_ca * s * (numFiles : ℝ)

theorem cachingPower_def (ω_ca s : ℝ) (numFiles : ℕ) :
    cachingPower ω_ca s numFiles = ω_ca * s * (numFiles : ℝ) := by rfl

@[simp]
theorem cachingPower_zero (ω_ca s : ℝ) : cachingPower ω_ca s 0 = 0 := by
  simp [cachingPower]

/-- Total base-station power consumption `ρ * P_tr + P_fc + ω_ca * s * numFiles`, summing amplified
transmit power, fixed circuit power `P_fc`, and energy-proportional caching power. -/
def bsTotalPower (ρ P_tr P_fc ω_ca s : ℝ) (numFiles : ℕ) : ℝ :=
  ρ * P_tr + P_fc + cachingPower ω_ca s numFiles

theorem bsTotalPower_def (ρ P_tr P_fc ω_ca s : ℝ) (numFiles : ℕ) :
    bsTotalPower ρ P_tr P_fc ω_ca s numFiles =
      ρ * P_tr + P_fc + cachingPower ω_ca s numFiles := by rfl

@[simp]
theorem bsTotalPower_apply (ρ P_tr P_fc ω_ca s : ℝ) (numFiles : ℕ) :
    bsTotalPower ρ P_tr P_fc ω_ca s numFiles =
      ρ * P_tr + P_fc + ω_ca * s * (numFiles : ℝ) := by rfl

/-- Effective maximum uncached transmit power `P' = (P_max - P_fc) / ρ`. -/
noncomputable def effectiveMaxTransmitPower (P_max P_fc ρ : ℝ) : ℝ :=
  (P_max - P_fc) / ρ

theorem effectiveMaxTransmitPower_def (P_max P_fc ρ : ℝ) :
    effectiveMaxTransmitPower P_max P_fc ρ = (P_max - P_fc) / ρ := by rfl

@[simp]
theorem effectiveMaxTransmitPower_apply (P_max P_fc ρ : ℝ) :
    effectiveMaxTransmitPower P_max P_fc ρ = (P_max - P_fc) / ρ := by rfl

/-- Effective per-file caching power slope `ω'_ca = (ω_ca * s) / ρ`. -/
noncomputable def effectiveCachePowerSlope (ω_ca s ρ : ℝ) : ℝ :=
  (ω_ca * s) / ρ

theorem effectiveCachePowerSlope_def (ω_ca s ρ : ℝ) :
    effectiveCachePowerSlope ω_ca s ρ = (ω_ca * s) / ρ := by rfl

@[simp]
theorem effectiveCachePowerSlope_apply (ω_ca s ρ : ℝ) :
    effectiveCachePowerSlope ω_ca s ρ = (ω_ca * s) / ρ := by rfl

/-- Actual base-station transmit power `(P_max - P_fc - ω_ca * s * numFiles) / ρ` when saturating
the preset total power budget `P_max`. -/
noncomputable def fullBudgetTransmitPower (P_max P_fc ω_ca s ρ : ℝ) (numFiles : ℕ) : ℝ :=
  (P_max - P_fc - ω_ca * s * (numFiles : ℝ)) / ρ

theorem fullBudgetTransmitPower_def (P_max P_fc ω_ca s ρ : ℝ) (numFiles : ℕ) :
    fullBudgetTransmitPower P_max P_fc ω_ca s ρ numFiles =
      (P_max - P_fc - ω_ca * s * (numFiles : ℝ)) / ρ := by rfl

/-- Equivalence `(P_max - P_fc - ω_ca * s * K) / ρ = P' - ω'_ca * K` for `P_s^{tr}` and
`P_m^{tr}`. -/
theorem fullBudgetTransmitPower_eq_sub (P_max P_fc ω_ca s ρ : ℝ) (numFiles : ℕ) :
    fullBudgetTransmitPower P_max P_fc ω_ca s ρ numFiles =
      effectiveMaxTransmitPower P_max P_fc ρ -
        effectiveCachePowerSlope ω_ca s ρ * (numFiles : ℝ) := by
  simp only [fullBudgetTransmitPower_def, effectiveMaxTransmitPower_apply,
    effectiveCachePowerSlope_apply]
  ring

/-- Saturating transmit power `fullBudgetTransmitPower` achieves exact total power `P_max` whenever
`ρ ≠ 0`. -/
theorem bsTotalPower_fullBudgetTransmitPower {ρ : ℝ} (hρ : ρ ≠ 0)
    (P_max P_fc ω_ca s : ℝ) (numFiles : ℕ) :
    bsTotalPower ρ (fullBudgetTransmitPower P_max P_fc ω_ca s ρ numFiles)
        P_fc ω_ca s numFiles = P_max := by
  simp only [bsTotalPower_apply, fullBudgetTransmitPower_def]
  field_simp [hρ]
  ring

end Papers.arxiv_2201_01037
