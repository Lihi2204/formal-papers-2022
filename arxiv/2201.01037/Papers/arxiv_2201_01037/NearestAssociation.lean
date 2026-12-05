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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2201_01037.SinrRateModel
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Sub

/-!
# Nearest-Base-Station Distance Distributions and Biased-Power Tier Association

Formalizes Sections III-A–B and Appendices A–B of Chenwu Zhang, Hancheng Lu, and Zhuojia Gu,
*Analysis and Optimization of Cache-Enabled mmWave HetNets with Integrated Access and Backhaul*
(`arXiv:2201.01037v1`), under standard Lean axioms.

## Source correspondence & errata

* Section III-A & Appendix A (`Alter_APT1211revise.tex:586-610, 1287-1300`,
  `\label{LemmaUserClosestSBSProbabilty}`): `nearestBsSubDensity`,
  `integral_nearestBsSubDensity_sum_eq_one`, `markedPpp_nearestBs_event_eq`.
* Section III-B & Appendix B (`Alter_APT1211revise.tex:611-652, 1303-1386`,
  `\label{LemmaUserAssociatedSBS}`, `\label{SBSAssociatedMBS}`): `associationExclusionRadius`,
  `backhaulAssocSubDensity`, `tierAssocSubDensity`, `integral_backhaulAssocSubDensity_sum_eq_one`,
  `integral_tierAssocSubDensity_sum_eq_one`, `markedPpp_backhaulAssoc_event_eq`,
  `markedPpp_tierAssoc_event_eq`.
* Section III-B errata (`Alter_APT1211revise.tex:620-652, 1304-1386`): printed eqs. (10)–(15)
  multiply `nearestBsSubDensity` by unthinned `exp(-λ π R²)` factors instead of thinned void
  probabilities; `printedBackhaulAssocSubDensity_integral_lt_one` and
  `printedTierAssocSubDensity_integral_lt_one` prove both integrate strictly below `1`.
-/

public section

namespace Papers.arxiv_2201_01037

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### Tier and Link-State Parameter Selectors -/

/-- Opposite propagation state (`los ↔ nlos`). -/
def otherLinkState : LinkState → LinkState | .los => .nlos | .nlos => .los
@[simp] theorem otherLinkState_los : otherLinkState .los = .nlos := by rfl
@[simp] theorem otherLinkState_nlos : otherLinkState .nlos = .los := by rfl

/-- Opposite base-station tier (`sbs ↔ mbs`). -/
def otherNetworkTier : NetworkTier → NetworkTier | .sbs => .mbs | .mbs => .sbs
@[simp] theorem otherNetworkTier_sbs : otherNetworkTier .sbs = .mbs := by rfl
@[simp] theorem otherNetworkTier_mbs : otherNetworkTier .mbs = .sbs := by rfl

/-- Path-loss intercept and exponent pair `(A_k, α_k)` indexed by `k : LinkState`. -/
def tierPathParams (A_L α_L A_NL α_NL : ℝ) : LinkState → ℝ × ℝ
  | .los => (A_L, α_L) | .nlos => (A_NL, α_NL)
@[simp] theorem tierPathParams_los (A_L α_L A_NL α_NL : ℝ) :
    tierPathParams A_L α_L A_NL α_NL .los = (A_L, α_L) := by rfl
@[simp] theorem tierPathParams_nlos (A_L α_L A_NL α_NL : ℝ) :
    tierPathParams A_L α_L A_NL α_NL .nlos = (A_NL, α_NL) := by rfl

/-- Spatial base-station density `lam_s` or `lam_m` indexed by `NetworkTier`. -/
def tierDensity (lam_s lam_m : ℝ) : NetworkTier → ℝ | .sbs => lam_s | .mbs => lam_m
@[simp] theorem tierDensity_sbs (lam_s lam_m : ℝ) : tierDensity lam_s lam_m .sbs = lam_s := by rfl
@[simp] theorem tierDensity_mbs (lam_s lam_m : ℝ) : tierDensity lam_s lam_m .mbs = lam_m := by rfl

/-- Biased effective transmit weight `w_s` or `w_m` indexed by `NetworkTier`. -/
def tierWeight (w_s w_m : ℝ) : NetworkTier → ℝ | .sbs => w_s | .mbs => w_m
@[simp] theorem tierWeight_sbs (w_s w_m : ℝ) : tierWeight w_s w_m .sbs = w_s := by rfl
@[simp] theorem tierWeight_mbs (w_s w_m : ℝ) : tierWeight w_s w_m .mbs = w_m := by rfl

/-! ### 1. Thinned LOS/NLOS Void Probabilities -/

private theorem continuous_linkStateProb (β : ℝ) (k : LinkState) :
    Continuous (linkStateProb β k) := by
  cases k
  · have h : linkStateProb β .los = fun u : ℝ ↦ Real.exp (-β * u) :=
      funext (linkStateProb_los β)
    rw [h]; fun_prop
  · have h : linkStateProb β .nlos = fun u : ℝ ↦ 1 - Real.exp (-β * u) :=
      funext (linkStateProb_nlos β)
    rw [h]; fun_prop

private theorem continuous_mul_linkStateProb (β : ℝ) (k : LinkState) :
    Continuous fun u : ℝ ↦ u * linkStateProb β k u :=
  continuous_id.mul (continuous_linkStateProb β k)

/-- Radial intensity integral `∫_{0}^{R} u * P_k(u) du` for the state-`k` void probability. -/
noncomputable def thinnedStateVoidIntegral (β : ℝ) (k : LinkState) (R : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..R, u * linkStateProb β k u

theorem thinnedStateVoidIntegral_def (β : ℝ) (k : LinkState) (R : ℝ) :
    thinnedStateVoidIntegral β k R = ∫ u in (0 : ℝ)..R, u * linkStateProb β k u := by rfl

@[simp] theorem thinnedStateVoidIntegral_zero (β : ℝ) (k : LinkState) :
    thinnedStateVoidIntegral β k 0 = 0 := by simp [thinnedStateVoidIntegral_def]

private theorem hasDerivAt_thinnedStateVoidIntegral (β : ℝ) (k : LinkState) (R : ℝ) :
    HasDerivAt (thinnedStateVoidIntegral β k) (R * linkStateProb β k R) R :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_mul_linkStateProb β k).intervalIntegrable 0 R)
    ((continuous_mul_linkStateProb β k).stronglyMeasurableAtFilter _ _)
    (continuous_mul_linkStateProb β k).continuousAt

/-- Summing the LOS and NLOS radial void integrals over `[0, R]` recovers `R ^ 2 / 2`. -/
theorem thinnedStateVoidIntegral_los_add_nlos (β R : ℝ) :
    thinnedStateVoidIntegral β .los R + thinnedStateVoidIntegral β .nlos R = R ^ 2 / 2 := by
  rw [thinnedStateVoidIntegral_def, thinnedStateVoidIntegral_def, ← intervalIntegral.integral_add
    ((continuous_mul_linkStateProb β .los).intervalIntegrable 0 R)
    ((continuous_mul_linkStateProb β .nlos).intervalIntegrable 0 R)]
  rw [show (fun u : ℝ ↦ u * linkStateProb β .los u + u * linkStateProb β .nlos u) = fun u ↦ u
    from funext fun u ↦ by rw [← mul_add, linkStateProb_los_add_nlos, mul_one], integral_id]; ring

/-- Nonnegativity of `thinnedStateVoidIntegral β k R` for `0 ≤ β` and `0 ≤ R`. -/
theorem thinnedStateVoidIntegral_nonneg {β R : ℝ} (hβ : 0 ≤ β) (hR : 0 ≤ R) (k : LinkState) :
    0 ≤ thinnedStateVoidIntegral β k R :=
  intervalIntegral.integral_nonneg hR
    fun _ hu ↦ mul_nonneg hu.1 (linkStateProb_nonneg hβ hu.1 k)

private theorem thinnedStateVoidIntegral_mono {β R₁ R₂ : ℝ}
    (hβ : 0 ≤ β) (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) (k : LinkState) :
    thinnedStateVoidIntegral β k R₁ ≤ thinnedStateVoidIntegral β k R₂ :=
  intervalIntegral.integral_mono_interval le_rfl hR₁ hR (ae_restrict_of_forall_mem measurableSet_Ioc
      fun _ hu ↦ mul_nonneg hu.1.le (linkStateProb_nonneg hβ hu.1.le k))
    ((continuous_mul_linkStateProb β k).intervalIntegrable 0 R₂)

/-- Strict positivity of `thinnedStateVoidIntegral β k R` for `0 < β` and `0 < R`. -/
theorem thinnedStateVoidIntegral_pos {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) (k : LinkState) :
    0 < thinnedStateVoidIntegral β k R := by
  have hpos : 0 < (R / 2) * linkStateProb β k (R / 2) := by
    refine mul_pos (by linarith) ?_; cases k with
    | los => simp only [linkStateProb_los]; exact Real.exp_pos _
    | nlos => simp only [linkStateProb_nlos, sub_pos]; exact Real.exp_lt_one_iff.mpr (by nlinarith)
  simpa [thinnedStateVoidIntegral_def] using
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hR continuousOn_const
      (continuous_mul_linkStateProb β k).continuousOn
      (fun _ hu ↦ mul_nonneg hu.1.le (linkStateProb_nonneg hβ.le hu.1.le k))
      ⟨R / 2, ⟨by linarith, by linarith⟩, hpos⟩

/-- Void probability `exp(-2 * π * lam * ∫_{0}^{R} u * P_k(u) du)` of a disk of radius `R` in the
state-`k` thinned planar PPP of parent density `lam`. -/
noncomputable def thinnedStateVoidProb (lam β : ℝ) (k : LinkState) (R : ℝ) : ℝ :=
  Real.exp (-2 * π * lam * thinnedStateVoidIntegral β k R)

theorem thinnedStateVoidProb_def (lam β : ℝ) (k : LinkState) (R : ℝ) :
    thinnedStateVoidProb lam β k R =
      Real.exp (-2 * π * lam * thinnedStateVoidIntegral β k R) := by rfl

@[simp] theorem thinnedStateVoidProb_zero_right (lam β : ℝ) (k : LinkState) :
    thinnedStateVoidProb lam β k 0 = 1 := by simp [thinnedStateVoidProb_def]

@[simp] theorem thinnedStateVoidProb_zero_left (β : ℝ) (k : LinkState) (R : ℝ) :
    thinnedStateVoidProb 0 β k R = 1 := by simp [thinnedStateVoidProb_def]

private theorem continuous_thinnedStateVoidProb (lam β : ℝ) (k : LinkState) :
    Continuous (thinnedStateVoidProb lam β k) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_iff_continuousAt.mpr
    fun R ↦ (hasDerivAt_thinnedStateVoidIntegral β k R).continuousAt))

/-- Multiplying the LOS and NLOS thinned void probabilities recovers `exp(-π * R ^ 2 * lam)`. -/
theorem thinnedStateVoidProb_los_mul_nlos (lam β R : ℝ) :
    thinnedStateVoidProb lam β .los R * thinnedStateVoidProb lam β .nlos R =
      Real.exp (-π * R ^ 2 * lam) := by
  rw [thinnedStateVoidProb_def, thinnedStateVoidProb_def, ← Real.exp_add]; congr 1
  linarith [congrArg (fun x ↦ -2 * π * lam * x) (thinnedStateVoidIntegral_los_add_nlos β R)]

/-- Strict positivity of `thinnedStateVoidProb`. -/
theorem thinnedStateVoidProb_pos (lam β : ℝ) (k : LinkState) (R : ℝ) :
    0 < thinnedStateVoidProb lam β k R := Real.exp_pos _

/-- Upper bound `thinnedStateVoidProb lam β k R ≤ 1` for `0 ≤ lam`, `0 ≤ β`, and `0 ≤ R`. -/
theorem thinnedStateVoidProb_le_one {lam β R : ℝ}
    (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hR : 0 ≤ R) (k : LinkState) :
    thinnedStateVoidProb lam β k R ≤ 1 := by
  rw [thinnedStateVoidProb_def, Real.exp_le_one_iff]
  nlinarith [thinnedStateVoidIntegral_nonneg hβ hR k, show 0 ≤ 2 * π * lam by positivity]

/-- Strict inequality `thinnedStateVoidProb lam β k R < 1` when `0 < lam`, `0 < β`, `0 < R`. -/
theorem thinnedStateVoidProb_lt_one {lam β R : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hR : 0 < R) (k : LinkState) :
    thinnedStateVoidProb lam β k R < 1 := by
  rw [thinnedStateVoidProb_def, Real.exp_lt_one_iff]
  nlinarith [thinnedStateVoidIntegral_pos hβ hR k, show 0 < 2 * π * lam by positivity]

private noncomputable abbrev stateBallCyl (R : ℝ) (k : LinkState) : Set MarkedBsPoint :=
  Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ ({k} ×ˢ (univ : Set (BeamGainPair × ℝ)))

private theorem measurableSet_stateBallCyl (R : ℝ) (k : LinkState) :
    MeasurableSet (stateBallCyl R k) :=
  Metric.isOpen_ball.measurableSet.prod ((measurableSet_singleton k).prod MeasurableSet.univ)

private theorem tierMarkedIntensity_ball_state {lam β θ R : ℝ}
    (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π) (hR : 0 ≤ R) (k : LinkState) :
    tierMarkedIntensity lam β θ (stateBallCyl R k) =
      ENNReal.ofReal (2 * π * lam * thinnedStateVoidIntegral β k R) := by
  have : IsProbabilityMeasure (beamGainMeasure θ) := isProbabilityMeasure_beamGainMeasure hθ0 hθ2π
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [tierMarkedIntensity_def, Measure.compProd_apply (measurableSet_stateBallCyl R k)]
  have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      tierMarkKernel β θ x (Prod.mk x ⁻¹' stateBallCyl R k)) =
      (Metric.ball 0 R).indicator (fun x ↦ ENNReal.ofReal (linkStateProb β k ‖x‖)) := by
    ext x; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
    · have hp : Prod.mk x ⁻¹' stateBallCyl R k =
          ({k} : Set LinkState) ×ˢ ((univ : Set BeamGainPair) ×ˢ (univ : Set ℝ)) := by
        ext ⟨_, _, _⟩; simp [hx]
      have : SFinite (linkStateMeasure β ‖x‖) := by rw [← linkStateKernel_apply]; infer_instance
      rw [indicator_of_mem hx, hp, tierMarkKernel_apply, Measure.prod_prod, Measure.prod_prod,
        linkStateMeasure_singleton, measure_univ, measure_univ, mul_one, mul_one]
    · have hp : Prod.mk x ⁻¹' stateBallCyl R k = ∅ := by ext m; simp [hx]
      simp [hx, hp]
  rw [hcongr, lintegral_indicator Metric.isOpen_ball.measurableSet, planarPppIntensity_def,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    setLIntegral_radial_ball_euclideanFinTwo (measurable_linkStateProb β k).ennreal_ofReal R,
    show ∫⁻ u in Ioo (0 : ℝ) R, ENNReal.ofReal u * ENNReal.ofReal (linkStateProb β k u) =
      ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (u * linkStateProb β k u) from by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact setLIntegral_congr_fun measurableSet_Ioc fun _ hu ↦ (ENNReal.ofReal_mul hu.1.le).symm,
    ← ofReal_integral_eq_lintegral_ofReal
      ((continuous_mul_linkStateProb β k).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc
        fun _ hu ↦ mul_nonneg hu.1.le (linkStateProb_nonneg hβ hu.1.le k)),
    ← intervalIntegral.integral_of_le hR, ← thinnedStateVoidIntegral_def,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hlam]
  congr 1; ring

/-- Void probability of the open state-`k` cylinder `Metric.ball 0 R ×ˢ ({k} ×ˢ univ)`. -/
theorem markedPpp_stateVoidProb_ball {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure MarkedBsPoint} {lam β θ R : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (tierMarkedIntensity lam β θ))
    (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π) (hR : 0 ≤ R) (k : LinkState) :
    (P.voidProb M
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ ({k} ×ˢ univ))).toReal =
      thinnedStateVoidProb lam β k R := by
  rw [hM.voidProb_eq (measurableSet_stateBallCyl R k),
    tierMarkedIntensity_ball_state hlam hβ hθ0 hθ2π hR k,
    toReal_expNeg_ofReal (mul_nonneg (by positivity) (thinnedStateVoidIntegral_nonneg hβ hR k)),
    thinnedStateVoidProb_def]
  congr 1; ring

/-- Void probability of the closed state-`k` cylinder `Metric.closedBall 0 R ×ˢ ({k} ×ˢ univ)`. -/
theorem markedPpp_stateVoidProb_closedBall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure MarkedBsPoint} {lam β θ R : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (tierMarkedIntensity lam β θ))
    (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π) (hR : 0 ≤ R) (k : LinkState) :
    (P.voidProb M
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ ({k} ×ˢ univ))).toReal =
      thinnedStateVoidProb lam β k R := by
  have : IsMarkovKernel (tierMarkKernel β θ) := isMarkovKernel_tierMarkKernel hβ hθ0 hθ2π
  let Sdiff := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.ball 0 R
  have hSdiff : MeasurableSet Sdiff :=
    Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hdiff0 : (volume : Measure (EuclideanSpace ℝ (Fin 2))) Sdiff = 0 := by
    rw [measure_sdiff Metric.ball_subset_closedBall Metric.isOpen_ball.nullMeasurableSet (by
      rw [EuclideanSpace.volume_ball_fin_two]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top),
      EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_ball_fin_two, tsub_self]
  have hzero : tierMarkedIntensity lam β θ (Sdiff ×ˢ ({k} ×ˢ univ)) = 0 := by
    refine le_antisymm ?_ bot_le
    have hpre :
        (Prod.fst ⁻¹' Sdiff : Set MarkedBsPoint) =
          Sdiff ×ˢ (univ : Set (LinkState × (BeamGainPair × ℝ))) := by
      ext ⟨x, m⟩; simp
    calc tierMarkedIntensity lam β θ (Sdiff ×ˢ ({k} ×ˢ univ))
        ≤ tierMarkedIntensity lam β θ (Sdiff ×ˢ univ) :=
          measure_mono (prod_mono_right (subset_univ _))
      _ = ((planarPppIntensity lam ⊗ₘ tierMarkKernel β θ).map Prod.fst) Sdiff := by
          rw [tierMarkedIntensity_def, Measure.map_apply measurable_fst hSdiff, hpre]
      _ = planarPppIntensity lam Sdiff := by rw [Measure.map_fst_compProd]
      _ = 0 := by rw [planarPppIntensity_apply, hdiff0, mul_zero]
  have hIntEq : tierMarkedIntensity lam β θ (Metric.closedBall 0 R ×ˢ ({k} ×ˢ univ)) =
      tierMarkedIntensity lam β θ (stateBallCyl R k) := by
    refine le_antisymm ?_ (measure_mono (prod_mono_left Metric.ball_subset_closedBall))
    refine (measure_mono (show Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ
        ({k} ×ˢ (univ : Set (BeamGainPair × ℝ))) ⊆ stateBallCyl R k ∪ (Sdiff ×ˢ ({k} ×ˢ univ))
      from fun ⟨x, m⟩ ⟨hx, hm⟩ ↦ (em (x ∈ Metric.ball 0 R)).imp
        (fun hxb ↦ ⟨hxb, hm⟩) (fun hxb ↦ ⟨⟨hx, hxb⟩, hm⟩))).trans ?_
    have hu := measure_union_le (μ := tierMarkedIntensity lam β θ)
      (stateBallCyl R k) (Sdiff ×ˢ ({k} ×ˢ univ))
    rwa [hzero, add_zero] at hu
  rw [hM.voidProb_eq (Metric.isClosed_closedBall.measurableSet.prod
      ((measurableSet_singleton k).prod MeasurableSet.univ)), hIntEq,
    ← hM.voidProb_eq (measurableSet_stateBallCyl R k),
    markedPpp_stateVoidProb_ball hM hlam hβ hθ0 hθ2π hR k]

/-! ### 2. Nearest-Base-Station Distance Sub-Density and Reduced-Mecke Derivation -/

/-- Distance sub-density `P_k(r) * exp(-π * r ^ 2 * lam) * (2 * π * r * lam)` in state `k`. -/
noncomputable def nearestBsSubDensity (lam β : ℝ) (k : LinkState) (r : ℝ) : ℝ :=
  linkStateProb β k r * Real.exp (-π * r ^ 2 * lam) * (2 * π * r * lam)

theorem nearestBsSubDensity_def (lam β : ℝ) (k : LinkState) (r : ℝ) :
    nearestBsSubDensity lam β k r =
      linkStateProb β k r * Real.exp (-π * r ^ 2 * lam) * (2 * π * r * lam) := by rfl

theorem nearestBsSubDensity_nonneg {lam β r : ℝ}
    (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hr : 0 ≤ r) (k : LinkState) :
    0 ≤ nearestBsSubDensity lam β k r := by
  have := linkStateProb_nonneg hβ hr k; rw [nearestBsSubDensity_def]; positivity

/-- Summing the LOS and NLOS nearest-BS sub-densities recovers
`exp(-π * r ^ 2 * lam) * (2πrλ)`. -/
theorem nearestBsSubDensity_los_add_nlos (lam β r : ℝ) :
    nearestBsSubDensity lam β .los r + nearestBsSubDensity lam β .nlos r =
      Real.exp (-π * r ^ 2 * lam) * (2 * π * r * lam) := by
  rw [nearestBsSubDensity_def, nearestBsSubDensity_def, ← add_mul, ← add_mul,
    linkStateProb_los_add_nlos, one_mul]

/-- Total probability normalization: for `0 < lam`, the nearest-BS sub-densities integrate to
`1`. -/
theorem integral_nearestBsSubDensity_sum_eq_one {lam : ℝ} (hlam : 0 < lam) (β : ℝ) :
    (∫ r in Ioi (0 : ℝ),
        (nearestBsSubDensity lam β .los r + nearestBsSubDensity lam β .nlos r)) = 1 := by
  simp_rw [nearestBsSubDensity_los_add_nlos]
  let g : ℝ → ℝ := fun r ↦ -Real.exp (-π * r ^ 2 * lam)
  have hderiv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt g (Real.exp (-π * r ^ 2 * lam) * (2 * π * r * lam)) r := fun r _ ↦
    (((hasDerivAt_pow 2 r).const_mul (-π)).mul_const lam).exp.neg.congr_deriv (by ring)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have htop : Tendsto (fun r : ℝ ↦ π * lam * r ^ 2) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop (by norm_num))
    simpa [g] using (Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp htop).congr fun r ↦ by dsimp; ring)).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (by fun_prop : Continuous g).continuousWithinAt
    hderiv (fun _ hr ↦ by have := hr.out.le; positivity) hlim]; simp [g]

private theorem measurableSet_ball_prod_measure_eq_zero (k' : LinkState) :
    MeasurableSet {q : ℝ × Measure MarkedBsPoint | q.2 (stateBallCyl q.1 k') = 0} := by
  have heq : {q : ℝ × Measure MarkedBsPoint | q.2 (stateBallCyl q.1 k') = 0} =
      ⋂ a : ℚ, ({q | ¬ ((a : ℝ) < q.1)} ∪ {q | q.2 (stateBallCyl (a : ℝ) k') = 0}) := by
    ext ⟨r, ν⟩; simp only [Set.mem_ofPred_eq, mem_iInter, mem_union, not_lt]
    refine ⟨fun h a ↦ (le_or_gt r (a : ℝ)).imp id fun hlt ↦ measure_mono_null
      (prod_mono_left (Metric.ball_subset_ball hlt.le)) h, fun h ↦ ?_⟩
    refine measure_mono_null (show stateBallCyl r k' ⊆
        ⋃ a : ℚ, if (a : ℝ) < r then stateBallCyl (a : ℝ) k' else ∅ from fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
      obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (by simpa [Metric.mem_ball] using hx : ‖x‖ < r)
      exact mem_iUnion.mpr ⟨a, by simp [ha₂, ha₁, hy]⟩) (measure_iUnion_null fun a ↦ ?_)
    split_ifs with ha; exacts [(h a).resolve_left (not_le_of_gt ha), by simp]
  rw [heq]
  exact MeasurableSet.iInter fun a : ℚ ↦ (measurableSet_lt measurable_const measurable_fst).compl
    |>.union (measurableSet_eq_fun
      ((Measure.measurable_coe (measurableSet_stateBallCyl (a : ℝ) k')).comp measurable_snd)
      measurable_const)

private theorem lintegral_void_ball_states {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure MarkedBsPoint} {lam β θ : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (tierMarkedIntensity lam β θ))
    (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    {R : LinkState → ℝ} (hR : ∀ k', 0 ≤ R k') :
    (∫⁻ ω, {ω | ∀ k' : LinkState, M ω (stateBallCyl (R k') k') = 0}.indicator 1 ω ∂P) =
      ENNReal.ofReal (∏ k' : LinkState, thinnedStateVoidProb lam β k' (R k')) := by
  let C (k' : LinkState) := stateBallCyl (R k') k'
  have hbm (k' : LinkState) : MeasurableSet (C k') := measurableSet_stateBallCyl (R k') k'
  have heq : {ω | ∀ k' : LinkState, M ω (C k') = 0} = {ω | M ω (C .los ∪ C .nlos) = 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, measure_union_null_iff]
    exact ⟨fun h ↦ ⟨h .los, h .nlos⟩, fun h k' ↦ by cases k'; exacts [h.1, h.2]⟩
  have hmeas : MeasurableSet {ω | M ω (C .los ∪ C .nlos) = 0} := measurableSet_eq_fun
    ((Measure.measurable_coe ((hbm .los).union (hbm .nlos))).comp hM.measurable) measurable_const
  rw [heq, lintegral_indicator_one hmeas, ← Measure.voidProb_def,
    hM.voidProb_eq ((hbm .los).union (hbm .nlos)),
    measure_union (Set.disjoint_left.mpr fun ⟨_, _, _⟩ h₁ h₂ ↦
      absurd (h₁.2.1.symm.trans h₂.2.1) (by decide)) (hbm .nlos),
    tierMarkedIntensity_ball_state hlam hβ hθ0 hθ2π (hR .los) .los,
    tierMarkedIntensity_ball_state hlam hβ hθ0 hθ2π (hR .nlos) .nlos]
  have haL : 0 ≤ 2 * π * lam * thinnedStateVoidIntegral β .los (R .los) :=
    mul_nonneg (by positivity) (thinnedStateVoidIntegral_nonneg hβ (hR .los) .los)
  have haN : 0 ≤ 2 * π * lam * thinnedStateVoidIntegral β .nlos (R .nlos) :=
    mul_nonneg (by positivity) (thinnedStateVoidIntegral_nonneg hβ (hR .nlos) .nlos)
  rw [← ENNReal.ofReal_add haL haN, ← ENNReal.ofReal_toReal ENNReal.coe_ne_top,
    toReal_expNeg_ofReal (add_nonneg haL haN)]
  congr 1; have hlist : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
  simp only [hlist, Finset.mem_singleton, reduceCtorEq, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton, thinnedStateVoidProb_def, ← Real.exp_add]; congr 1; ring

private theorem markedPpp_twoTier_radius_event_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₁ M₂ : Ω → Measure MarkedBsPoint} {lam₁ lam₂ β θ₁ θ₂ : ℝ}
    (hM₁ : TauCeti.Probability.IsPoissonRandomMeasure P M₁ (tierMarkedIntensity lam₁ β θ₁))
    (hM₂ : TauCeti.Probability.IsPoissonRandomMeasure P M₂ (tierMarkedIntensity lam₂ β θ₂))
    (hIndep : IndepFun M₁ M₂ P) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hβ : 0 ≤ β)
    (hθ₁0 : 0 ≤ θ₁) (hθ₁2π : θ₁ ≤ 2 * π) (hθ₂0 : 0 ≤ θ₂) (hθ₂2π : θ₂ ≤ 2 * π)
    (k : LinkState) {R₁ R₂ : LinkState → ℝ → ℝ}
    (hR₁m : ∀ k', Measurable (R₁ k')) (hR₂m : ∀ k', Measurable (R₂ k'))
    (hR₁0 : ∀ k' {r : ℝ}, 0 < r → 0 ≤ R₁ k' r) (hR₂0 : ∀ k' {r : ℝ}, 0 < r → 0 ≤ R₂ k' r)
    (hR₁self : ∀ {r : ℝ}, 0 < r → R₁ k r ≤ r) {B : Set ℝ} (hB : MeasurableSet B)
    (hBpos : B ⊆ Ioi 0) :
    (∫⁻ ω, (M₁ ω) {p : MarkedBsPoint | p.2.1 = k ∧ ‖p.1‖ ∈ B ∧
          (∀ k' : LinkState, (M₁ ω - Measure.dirac p) (stateBallCyl (R₁ k' ‖p.1‖) k') = 0) ∧
          (∀ k' : LinkState, M₂ ω (stateBallCyl (R₂ k' ‖p.1‖) k') = 0)} ∂P) =
      ∫⁻ r in B, ENNReal.ofReal (2 * π * lam₁ * r * linkStateProb β k r *
        (∏ k' : LinkState, thinnedStateVoidProb lam₁ β k' (R₁ k' r)) *
        (∏ k' : LinkState, thinnedStateVoidProb lam₂ β k' (R₂ k' r))) := by
  classical
  have : IsProbabilityMeasure P := hM₁.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map M₁) :=
    (Measure.isProbabilityMeasure_map_iff hM₁.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map M₂) :=
    (Measure.isProbabilityMeasure_map_iff hM₂.measurable.aemeasurable).mpr inferInstance
  let E₁ (p : MarkedBsPoint) (μ₁ : Measure MarkedBsPoint) : Prop :=
    p.2.1 = k ∧ ‖p.1‖ ∈ B ∧ ∀ k', μ₁ (stateBallCyl (R₁ k' ‖p.1‖) k') = 0
  let E₂ (p : MarkedBsPoint) (μ₂ : Measure MarkedBsPoint) : Prop :=
    ∀ k', μ₂ (stateBallCyl (R₂ k' ‖p.1‖) k') = 0
  have hE₁_sub (μ₁ : Measure MarkedBsPoint) (p : MarkedBsPoint) :
      E₁ p (μ₁ - Measure.dirac p) ↔ E₁ p μ₁ := by
    by_cases hp : p.2.1 = k ∧ ‖p.1‖ ∈ B
    · simp only [E₁, hp, true_and]; refine forall_congr' fun k' ↦ ?_
      rw [Measure.sub_dirac_apply_of_notMem _ (measurableSet_stateBallCyl _ k') fun hm ↦ by
        rcases eq_or_ne k' k with rfl | hne
        · exact lt_irrefl _ ((by simpa [Metric.mem_ball] using hm.1 : ‖p.1‖ < _).trans_le
            (hR₁self (hBpos hp.2)))
        · exact hne (by simpa [hp.1] using hm.2.1.symm)]
    · by_cases h1 : p.2.1 = k
      · have h2 : ‖p.1‖ ∉ B := fun h2 ↦ hp ⟨h1, h2⟩; simp [E₁, h1, h2]
      · simp [E₁, h1]
  have hcylMeas (R : LinkState → ℝ → ℝ) (hRm : ∀ k', Measurable (R k')) :
      MeasurableSet {q : MarkedBsPoint × Measure MarkedBsPoint |
        ∀ k', q.2 (stateBallCyl (R k' ‖q.1.1‖) k') = 0} :=
    (show {q : MarkedBsPoint × Measure MarkedBsPoint |
        ∀ k', q.2 (stateBallCyl (R k' ‖q.1.1‖) k') = 0} =
      ⋂ k', {q | q.2 (stateBallCyl (R k' ‖q.1.1‖) k') = 0} from by ext q; simp) ▸
      MeasurableSet.iInter fun k' ↦ (measurableSet_ball_prod_measure_eq_zero k').preimage
        (((hRm k').comp (measurable_norm.comp (measurable_fst.comp measurable_fst))).prodMk
          measurable_snd)
  have hE₁m : MeasurableSet {q : MarkedBsPoint × Measure MarkedBsPoint | E₁ q.1 q.2} :=
    (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_fst))
      measurable_const).inter
      (((measurable_norm.comp (measurable_fst.comp measurable_fst)) hB).inter (hcylMeas R₁ hR₁m))
  have hE₂m : MeasurableSet {q : MarkedBsPoint × Measure MarkedBsPoint | E₂ q.1 q.2} :=
    hcylMeas R₂ hR₂m
  let f₁ : MarkedBsPoint × Measure MarkedBsPoint → ℝ≥0∞ := ({q | E₁ q.1 q.2}).indicator 1
  let f₂ : MarkedBsPoint × Measure MarkedBsPoint → ℝ≥0∞ := ({q | E₂ q.1 q.2}).indicator 1
  have hf₁ : Measurable f₁ := measurable_const.indicator hE₁m
  have hf₂ : Measurable f₂ := measurable_const.indicator hE₂m
  let Λ₁ := tierMarkedIntensity lam₁ β θ₁
  let S := spanningSets Λ₁
  have hSfin : ∀ᵐ ω ∂P, ∀ n, M₁ ω (S n) < ∞ := ae_all_iff.mpr fun n ↦
    hM₁.ae_lt_top (measurableSet_spanningSets Λ₁ n) (measure_spanningSets_lt_top Λ₁ n)
  let Gₙ (n : ℕ) (μ : Measure MarkedBsPoint × Measure MarkedBsPoint) : ℝ≥0∞ :=
    {p : Measure MarkedBsPoint × Measure MarkedBsPoint | p.2 (S n) < ∞}.indicator
      (fun p ↦ ∫⁻ x in S n, f₁ (x, p.2) * f₂ (x, p.1) ∂p.2) (μ.2, μ.1)
  have hG_iSup (μ₁ μ₂ : Measure MarkedBsPoint) (hfin : ∀ n, μ₁ (S n) < ∞) :
      (⨆ n, Gₙ n (μ₁, μ₂)) = ∫⁻ p, f₁ (p, μ₁) * f₂ (p, μ₂) ∂μ₁ := by
    simp_rw [show ∀ n, Gₙ n (μ₁, μ₂) = ∫⁻ p, (S n).indicator
      (fun x ↦ f₁ (x, μ₁) * f₂ (x, μ₂)) p ∂μ₁ from fun n ↦ by
      dsimp only [Gₙ]
      rw [indicator_of_mem (hfin n), lintegral_indicator (measurableSet_spanningSets Λ₁ n)]]
    have hm (n : ℕ) : Measurable ((S n).indicator fun x ↦ f₁ (x, μ₁) * f₂ (x, μ₂)) :=
      ((hf₁.comp (measurable_id.prodMk measurable_const)).mul
        (hf₂.comp (measurable_id.prodMk measurable_const))).indicator
          (measurableSet_spanningSets Λ₁ n)
    have hmono : Monotone fun n x ↦ (S n).indicator (fun x ↦ f₁ (x, μ₁) * f₂ (x, μ₂)) x :=
      fun m n hmn x ↦ by
        by_cases hxm : x ∈ S m
        · dsimp only; rw [indicator_of_mem hxm, indicator_of_mem (monotone_spanningSets Λ₁ hmn hxm)]
        · dsimp only; rw [indicator_of_notMem hxm]; exact bot_le
    rw [← lintegral_iSup hm hmono]; refine lintegral_congr fun x ↦ ?_
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets Λ₁]; trivial : x ∈ _)
    exact le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ x)
      (le_iSup_of_le n₀ (by rw [indicator_of_mem hn₀]))
  let G (μ : Measure MarkedBsPoint × Measure MarkedBsPoint) : ℝ≥0∞ := ⨆ n, Gₙ n μ
  have hG_meas : Measurable G := Measurable.iSup fun n ↦
    (Measure.measurable_indicator_lt_top_setLIntegral_param (measurableSet_spanningSets Λ₁ n)
      ((hf₁.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_snd))).mul
        (hf₂.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)))).comp
      measurable_swap
  have hInd (μ₁ μ₂ : Measure MarkedBsPoint) : (fun p : MarkedBsPoint ↦ f₁ (p, μ₁) * f₂ (p, μ₂)) =
      {p | E₁ p μ₁ ∧ E₂ p μ₂}.indicator 1 := by
    ext p; by_cases hA : E₁ p μ₁ <;> by_cases hC : E₂ p μ₂ <;> simp [f₁, f₂, hA, hC]
  have hLhsEq : (∫⁻ ω, (M₁ ω) {p : MarkedBsPoint | p.2.1 = k ∧ ‖p.1‖ ∈ B ∧
        (∀ k', (M₁ ω - Measure.dirac p) (stateBallCyl (R₁ k' ‖p.1‖) k') = 0) ∧
        (∀ k', M₂ ω (stateBallCyl (R₂ k' ‖p.1‖) k') = 0)} ∂P) = ∫⁻ ω, G (M₁ ω, M₂ ω) ∂P := by
    refine lintegral_congr_ae (hSfin.mono fun ω hfinω ↦ ?_); dsimp only [G]
    rw [hG_iSup _ _ hfinω, show (fun p ↦ f₁ (p, M₁ ω) * f₂ (p, M₂ ω)) =
        {p | E₁ p (M₁ ω) ∧ E₂ p (M₂ ω)}.indicator 1 from hInd _ _]
    have hsetm : MeasurableSet {p : MarkedBsPoint | E₁ p (M₁ ω) ∧ E₂ p (M₂ ω)} :=
      (hE₁m.preimage (measurable_id.prodMk measurable_const)).inter
        (hE₂m.preimage (measurable_id.prodMk measurable_const))
    rw [lintegral_indicator_one hsetm]
    refine congrArg (M₁ ω) (Set.ext fun p ↦ ?_)
    simp only [Set.mem_ofPred_eq]
    rw [← hE₁_sub (M₁ ω) p]
    simp only [E₁, E₂, and_assoc]
  have hSwap : (∫⁻ ω, G (M₁ ω, M₂ ω) ∂P) = ∫⁻ μ₂, (∫⁻ ω, ∫⁻ p,
      f₁ (p, M₁ ω - Measure.dirac p) * f₂ (p, μ₂) ∂(M₁ ω) ∂P) ∂(P.map M₂) := by
    rw [← lintegral_map hG_meas (hM₁.measurable.prodMk hM₂.measurable),
      (indepFun_iff_map_prod_eq_prod_map_map hM₁.measurable.aemeasurable
        hM₂.measurable.aemeasurable).mp hIndep, lintegral_prod_symm' G hG_meas]
    refine lintegral_congr fun μ₂ ↦ ?_
    rw [lintegral_map (f := fun y ↦ G (y, μ₂))
      (hG_meas.comp (measurable_id.prodMk measurable_const)) hM₁.measurable]
    refine lintegral_congr_ae (hSfin.mono fun ω hfinω ↦ ?_)
    dsimp only [G]; rw [hG_iSup _ _ hfinω]; refine lintegral_congr fun p ↦ ?_
    congr 1; simp only [f₁, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hE₁_sub]
  have hMecke (μ₂ : Measure MarkedBsPoint) :
      (∫⁻ ω, ∫⁻ p, f₁ (p, M₁ ω - Measure.dirac p) * f₂ (p, μ₂) ∂(M₁ ω) ∂P) =
        ∫⁻ p, (∫⁻ ω, f₁ (p, M₁ ω) ∂P) * f₂ (p, μ₂) ∂Λ₁ := by
    let g : MarkedBsPoint × Measure MarkedBsPoint → ℝ≥0∞ := fun q ↦ f₁ q * f₂ (q.1, μ₂)
    have hg : Measurable g := hf₁.mul (hf₂.comp (measurable_fst.prodMk measurable_const))
    rw [show (∫⁻ ω, ∫⁻ p, f₁ (p, M₁ ω - Measure.dirac p) * f₂ (p, μ₂) ∂(M₁ ω) ∂P) =
        ∫⁻ ω, ∫⁻ p, g (p, M₁ ω - Measure.dirac p) ∂(M₁ ω) ∂P from rfl,
      hM₁.lintegral_reduced_mecke hg]
    exact lintegral_congr fun p ↦
      lintegral_mul_const (f₂ (p, μ₂)) (hf₁.comp (measurable_const.prodMk hM₁.measurable))
  let V₁ (r : ℝ) : ℝ := ∏ k' : LinkState, thinnedStateVoidProb lam₁ β k' (R₁ k' r)
  let V₂ (r : ℝ) : ℝ := ∏ k' : LinkState, thinnedStateVoidProb lam₂ β k' (R₂ k' r)
  have hV₁m : Measurable V₁ := Finset.measurable_prod _ fun k' _ ↦
    (continuous_thinnedStateVoidProb lam₁ β k').measurable.comp (hR₁m k')
  have hV₂m : Measurable V₂ := Finset.measurable_prod _ fun k' _ ↦
    (continuous_thinnedStateVoidProb lam₂ β k').measurable.comp (hR₂m k')
  let g₁ (p : MarkedBsPoint) : ℝ≥0∞ :=
    if p.2.1 = k ∧ ‖p.1‖ ∈ B then ENNReal.ofReal (V₁ ‖p.1‖) else 0
  have hg₁ : Measurable g₁ := Measurable.ite
    ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
      ((measurable_norm.comp measurable_fst) hB))
    ((hV₁m.comp (measurable_norm.comp measurable_fst)).ennreal_ofReal) measurable_const
  have hInner (p : MarkedBsPoint) : (∫⁻ ω, f₁ (p, M₁ ω) ∂P) = g₁ p := by
    by_cases hp : p.2.1 = k ∧ ‖p.1‖ ∈ B
    · simp only [g₁, hp, and_self, ↓reduceIte, f₁]
      rw [show (fun ω ↦ ({q : MarkedBsPoint × Measure MarkedBsPoint | E₁ q.1 q.2}.indicator 1)
          (p, M₁ ω)) =
          {ω | ∀ k', M₁ ω (stateBallCyl (R₁ k' ‖p.1‖) k') = 0}.indicator 1 from by
        ext ω
        simp only [E₁, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hp.1, hp.2,
          true_and]]
      exact lintegral_void_ball_states hM₁ hlam₁ hβ hθ₁0 hθ₁2π (fun k' ↦ hR₁0 k' (hBpos hp.2))
    · have h0 : ∀ ω, f₁ (p, M₁ ω) = 0 := fun ω ↦ by
        simp only [f₁, E₁, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, ite_eq_right_iff,
          one_ne_zero, imp_false, not_and]; exact fun h1 h2 _ ↦ hp ⟨h1, h2⟩
      simp [g₁, hp, h0]
  have hSwap2 : (∫⁻ μ₂, (∫⁻ p, (∫⁻ ω, f₁ (p, M₁ ω) ∂P) * f₂ (p, μ₂) ∂Λ₁) ∂(P.map M₂)) =
      ∫⁻ p, g₁ p * (∫⁻ ω, f₂ (p, M₂ ω) ∂P) ∂Λ₁ := by
    simp_rw [hInner]
    rw [lintegral_lintegral_swap (((hg₁.comp measurable_snd).mul
      (hf₂.comp (measurable_snd.prodMk measurable_fst))).aemeasurable)]
    refine lintegral_congr fun p ↦ ?_
    have hconst : (∫⁻ x, g₁ p * f₂ (p, x) ∂P.map M₂) = g₁ p * ∫⁻ x, f₂ (p, x) ∂P.map M₂ :=
      lintegral_const_mul _ (hf₂.comp (measurable_const.prodMk measurable_id))
    have hmap₂ : (∫⁻ x, f₂ (p, x) ∂P.map M₂) = ∫⁻ ω, f₂ (p, M₂ ω) ∂P :=
      lintegral_map (hf₂.comp (measurable_const.prodMk measurable_id)) hM₂.measurable
    rw [hconst, hmap₂]
  have hProd (p : MarkedBsPoint) : g₁ p * (∫⁻ ω, f₂ (p, M₂ ω) ∂P) =
      if p.2.1 = k ∧ ‖p.1‖ ∈ B then ENNReal.ofReal (V₁ ‖p.1‖ * V₂ ‖p.1‖) else 0 := by
    by_cases hp : p.2.1 = k ∧ ‖p.1‖ ∈ B
    · have h2 : (∫⁻ ω, f₂ (p, M₂ ω) ∂P) = ENNReal.ofReal (V₂ ‖p.1‖) :=
        lintegral_void_ball_states hM₂ hlam₂ hβ hθ₂0 hθ₂2π (fun k' ↦ hR₂0 k' (hBpos hp.2))
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
        show g₁ p = ENNReal.ofReal (V₁ ‖p.1‖) from ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
        h2, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ (thinnedStateVoidProb_pos _ _ _ _).le)]
    · simp [g₁, hp]
  rw [hLhsEq, hSwap, lintegral_congr hMecke, hSwap2, lintegral_congr hProd]
  have hFmeas : Measurable fun p : MarkedBsPoint ↦
      if p.2.1 = k ∧ ‖p.1‖ ∈ B then ENNReal.ofReal (V₁ ‖p.1‖ * V₂ ‖p.1‖) else 0 :=
    Measurable.ite
      ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
        ((measurable_norm.comp measurable_fst) hB))
      (((hV₁m.mul hV₂m).comp (measurable_norm.comp measurable_fst)).ennreal_ofReal) measurable_const
  change (∫⁻ p, _ ∂tierMarkedIntensity lam₁ β θ₁) = _
  rw [tierMarkedIntensity_def, Measure.lintegral_compProd (κ := tierMarkKernel β θ₁) hFmeas]
  have hMarkEval (x : EuclideanSpace ℝ (Fin 2)) :
      (∫⁻ m, (if m.1 = k ∧ ‖x‖ ∈ B then ENNReal.ofReal (V₁ ‖x‖ * V₂ ‖x‖) else 0)
          ∂tierMarkKernel β θ₁ x) =
        B.indicator (fun r ↦ ENNReal.ofReal (linkStateProb β k r * (V₁ r * V₂ r))) ‖x‖ := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    have hmf : Measurable fun m : LinkState × (BeamGainPair × ℝ) ↦
        if m.1 = k ∧ ‖x‖ ∈ B then ENNReal.ofReal (V₁ ‖x‖ * V₂ ‖x‖) else 0 :=
      (measurable_const : Measurable fun _ ↦ ENNReal.ofReal (V₁ ‖x‖ * V₂ ‖x‖)).ite
        ((measurableSet_eq_fun measurable_fst measurable_const).inter
          (MeasurableSet.const (‖x‖ ∈ B))) measurable_const
    change (∫⁻ m, _ ∂tierMarkKernel β θ₁ x) = _
    rw [lintegral_tierMarkKernel β θ₁ x hmf]
    by_cases hxB : ‖x‖ ∈ B
    · rw [indicator_of_mem hxB, Finset.sum_eq_single k (fun k' _ hne ↦ by simp [hne]) (by simp)]
      simp only [hxB, and_self, ↓reduceIte, lintegral_const, measure_univ, mul_one,
        ← Finset.sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg (fun g' _ ↦ beamGainProb_nonneg hθ₁0 hθ₁2π g'),
        sum_beamGainProb, ENNReal.ofReal_one, one_mul,
        ← ENNReal.ofReal_mul (linkStateProb_nonneg hβ (hBpos hxB).out.le k)]
    · simp [hxB]
  simp_rw [hMarkEval]
  rw [planarPppIntensity_def, lintegral_smul_measure, smul_eq_mul,
    lintegral_radial_euclideanFinTwo (g := B.indicator fun r ↦
      ENNReal.ofReal (linkStateProb β k r * (V₁ r * V₂ r)))
      ((((measurable_linkStateProb β k).mul (hV₁m.mul hV₂m)).ennreal_ofReal).indicator hB),
    show (fun r : ℝ ↦ ENNReal.ofReal r *
        B.indicator (fun u ↦ ENNReal.ofReal (linkStateProb β k u * (V₁ u * V₂ u))) r) =
      B.indicator
        (fun r ↦ ENNReal.ofReal r * ENNReal.ofReal (linkStateProb β k r * (V₁ r * V₂ r))) from by
      ext r; by_cases hr : r ∈ B <;> simp [hr],
    setLIntegral_indicator hB, inter_eq_left.mpr hBpos, mul_assoc]
  have hmRad : Measurable fun r : ℝ ↦
      ENNReal.ofReal r * ENNReal.ofReal (linkStateProb β k r * (V₁ r * V₂ r)) :=
    measurable_id.ennreal_ofReal.mul
      (((measurable_linkStateProb β k).mul (hV₁m.mul hV₂m)).ennreal_ofReal)
  rw [← lintegral_const_mul (ENNReal.ofReal (2 * π)) hmRad,
    ← lintegral_const_mul (ENNReal.ofReal lam₁) (hmRad.const_mul _)]
  refine setLIntegral_congr_fun hB fun r hr ↦ ?_
  rw [← ENNReal.ofReal_mul (hBpos hr).out.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hlam₁]
  congr 1; dsimp only [V₁, V₂]; ring

private theorem isPoissonRandomMeasure_zero_tierMarked {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β θ : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun _ ↦ (0 : Measure MarkedBsPoint)) (tierMarkedIntensity 0 β θ) := by
  rw [show tierMarkedIntensity 0 β θ = 0 by simp [tierMarkedIntensity_def, planarPppIntensity_def],
    TauCeti.Probability.isPoissonRandomMeasure_iff]
  refine ⟨measurable_const, ⟨fun n A _ _ ↦ ⟨?_, fun i ↦ ⟨aemeasurable_const, ?_⟩⟩,
    fun A _ hinf ↦ by simp at hinf⟩⟩
  · simp only [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _; classical
    by_cases hall : ∀ i ∈ S, (0 : ℝ≥0∞) ∈ sets i
    · have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ (0 : Measure MarkedBsPoint) (A i)) ⁻¹' sets i) =
          univ := by ext ω; simp only [mem_iInter, mem_preimage, mem_univ, iff_true]; exact hall
      rw [Finset.prod_eq_one fun i hi ↦ by
        rw [show ((fun _ : Ω ↦ (0 : Measure MarkedBsPoint) (A i)) ⁻¹' sets i) = univ by
          ext ω; simp [hall i hi], measure_univ], hinter, measure_univ]
    · push Not at hall; obtain ⟨i₀, hi₀, hnot⟩ := hall
      rw [show (⋂ i ∈ S, (fun _ : Ω ↦ (0 : Measure MarkedBsPoint) (A i)) ⁻¹' sets i) = ∅ by
        ext ω; simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false]
        exact fun h ↦ hnot (by simpa using h i₀ hi₀), measure_empty, eq_comm]
      exact Finset.prod_eq_zero hi₀ (by
        rw [show ((fun _ : Ω ↦ (0 : Measure MarkedBsPoint) (A i₀)) ⁻¹' sets i₀) = ∅ by
          ext ω; simp [hnot], measure_empty])
  · have hmap : P.map (fun _ : Ω ↦ (0 : Measure MarkedBsPoint) (A i)) = Measure.dirac 0 := by
      ext s hs; by_cases h0s : (0 : ℝ≥0∞) ∈ s <;> simp [h0s]
    rw [hmap]; simp [TauCeti.Probability.poissonMeasure_zero]

/-- Canonical marked-PPP derivation of `nearestBsSubDensity` via `lintegral_reduced_mecke`. -/
theorem markedPpp_nearestBs_event_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure MarkedBsPoint} {lam β θ : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (tierMarkedIntensity lam β θ))
    (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (k : LinkState) {B : Set ℝ} (hB : MeasurableSet B) (hBpos : B ⊆ Ioi 0) :
    (∫⁻ ω, (M ω) {p : MarkedBsPoint | p.2.1 = k ∧ ‖p.1‖ ∈ B ∧
          (M ω - Measure.dirac p)
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ‖p.1‖ ×ˢ univ) = 0} ∂P) =
      ∫⁻ r in B, ENNReal.ofReal (nearestBsSubDensity lam β k r) := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have hMaster := markedPpp_twoTier_radius_event_eq hM
    (isPoissonRandomMeasure_zero_tierMarked P β θ) (indepFun_const_right M _)
    hlam le_rfl hβ hθ0 hθ2π hθ0 hθ2π k (R₁ := fun _ r ↦ r) (R₂ := fun _ r ↦ r)
    (fun _ ↦ measurable_id) (fun _ ↦ measurable_id)
    (fun _ _ hr ↦ hr.le) (fun _ _ hr ↦ hr.le) (fun _ ↦ le_rfl) hB hBpos
  have hlhs : (∫⁻ ω, (M ω) {p : MarkedBsPoint | p.2.1 = k ∧ ‖p.1‖ ∈ B ∧
          (M ω - Measure.dirac p) (Metric.ball 0 ‖p.1‖ ×ˢ univ) = 0} ∂P) =
        ∫⁻ ω, (M ω) {p : MarkedBsPoint | p.2.1 = k ∧ ‖p.1‖ ∈ B ∧
          (∀ k' : LinkState, (M ω - Measure.dirac p) (stateBallCyl ‖p.1‖ k') = 0) ∧
          (∀ k' : LinkState, (0 : Measure MarkedBsPoint) (stateBallCyl ‖p.1‖ k') = 0)} ∂P := by
    refine lintegral_congr fun ω ↦ congrArg (M ω) (Set.ext fun p ↦ ?_)
    have huniv : (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ‖p.1‖ ×ˢ
          (univ : Set (LinkState × (BeamGainPair × ℝ)))) =
        stateBallCyl ‖p.1‖ .los ∪ stateBallCyl ‖p.1‖ .nlos := by
      ext ⟨x, k', g, h⟩; cases k' <;> simp
    have hsplit : (M ω - Measure.dirac p) (Metric.ball 0 ‖p.1‖ ×ˢ univ) = 0 ↔
        ∀ k' : LinkState, (M ω - Measure.dirac p) (stateBallCyl ‖p.1‖ k') = 0 := by
      rw [huniv, measure_union_null_iff]
      exact ⟨fun h k' ↦ by cases k'; exacts [h.1, h.2], fun h ↦ ⟨h .los, h .nlos⟩⟩
    simp [hsplit]
  rw [hlhs, hMaster]; refine setLIntegral_congr_fun hB fun r _ ↦ congrArg ENNReal.ofReal ?_
  have hlist : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
  simp only [hlist, Finset.mem_singleton, reduceCtorEq, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton, thinnedStateVoidProb_zero_left, mul_one,
    thinnedStateVoidProb_los_mul_nlos, nearestBsSubDensity_def]; ring

/-! ### 3. Repaired Biased-Power Tier and Backhaul Association Sub-Densities -/

/-- Exclusion radius `((w_int * A_int) / (w_serv * A_serv)) ^ (1 / α_int) * r ^ (α_serv / α_int)`
for biased maximum-received-power association. -/
noncomputable def associationExclusionRadius
    (w_serv A_serv α_serv w_int A_int α_int r : ℝ) : ℝ :=
  ((w_int * A_int) / (w_serv * A_serv)) ^ (1 / α_int) * r ^ (α_serv / α_int)

theorem associationExclusionRadius_def (w_serv A_serv α_serv w_int A_int α_int r : ℝ) :
    associationExclusionRadius w_serv A_serv α_serv w_int A_int α_int r =
      ((w_int * A_int) / (w_serv * A_serv)) ^ (1 / α_int) * r ^ (α_serv / α_int) := by rfl

theorem associationExclusionRadius_nonneg {w_serv A_serv α_serv w_int A_int α_int r : ℝ}
    (hws : 0 ≤ w_serv) (hAs : 0 ≤ A_serv) (hwi : 0 ≤ w_int) (hAi : 0 ≤ A_int) (hr : 0 ≤ r) :
    0 ≤ associationExclusionRadius w_serv A_serv α_serv w_int A_int α_int r :=
  mul_nonneg (Real.rpow_nonneg (div_nonneg (mul_nonneg hwi hAi) (mul_nonneg hws hAs)) _)
    (Real.rpow_nonneg hr _)

theorem associationExclusionRadius_pos {w_serv A_serv α_serv w_int A_int α_int r : ℝ}
    (hws : 0 < w_serv) (hAs : 0 < A_serv) (hwi : 0 < w_int) (hAi : 0 < A_int) (hr : 0 < r) :
    0 < associationExclusionRadius w_serv A_serv α_serv w_int A_int α_int r :=
  mul_pos (Real.rpow_pos_of_pos (div_pos (mul_pos hwi hAi) (mul_pos hws hAs)) _)
    (Real.rpow_pos_of_pos hr _)

@[simp] theorem associationExclusionRadius_self {w A α : ℝ}
    (hw : 0 < w) (hA : 0 < A) (hα : α ≠ 0) (r : ℝ) :
    associationExclusionRadius w A α w A α r = r := by
  rw [associationExclusionRadius_def, div_self (mul_pos hw hA).ne', Real.one_rpow, one_mul,
    div_self hα, Real.rpow_one]

/-- Exclusion radius threshold iff
`w_serv * A_serv * r ^ (-α_serv) < w_int * A_int * u ^ (-α_int)`. -/
theorem norm_lt_associationExclusionRadius_iff {w_serv A_serv α_serv w_int A_int α_int u r : ℝ}
    (hws : 0 < w_serv) (hAs : 0 < A_serv) (_hαs : 0 < α_serv)
    (hwi : 0 < w_int) (hAi : 0 < A_int) (hαi : 0 < α_int) (hu : 0 < u) (hr : 0 < r) :
    u < associationExclusionRadius w_serv A_serv α_serv w_int A_int α_int r ↔
      w_serv * (A_serv * r ^ (-α_serv)) < w_int * (A_int * u ^ (-α_int)) := by
  rw [associationExclusionRadius_def,
    ← Real.rpow_lt_rpow_iff hu.le (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg hr.le _)) hαi,
    Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hr.le _),
    show 1 / α_int = α_int⁻¹ from one_div α_int,
    Real.rpow_inv_rpow (by positivity) hαi.ne', ← Real.rpow_mul hr.le,
    div_mul_cancel₀ _ hαi.ne', Real.rpow_neg hu.le, Real.rpow_neg hr.le]
  have h1 : 0 < w_serv * A_serv := mul_pos hws hAs
  have h2 : 0 < r ^ α_serv := Real.rpow_pos_of_pos hr _
  have h3 : 0 < u ^ α_int := Real.rpow_pos_of_pos hu _
  rw [div_mul_eq_mul_div, lt_div_iff₀ h1, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    show w_serv * A_serv * (r ^ α_serv)⁻¹ < w_int * A_int * (u ^ α_int)⁻¹ ↔
      (w_serv * A_serv) / r ^ α_serv < (w_int * A_int) / u ^ α_int by simp only [div_eq_mul_inv],
    div_lt_div_iff₀ h2 h3]; constructor <;> intro h <;> nlinarith

/-- Repaired wireless backhaul association sub-density `F_{bh}^k(r)` (Section III-B, Remark 2). -/
noncomputable def backhaulAssocSubDensity
    (lam_m β A_L α_L A_NL α_NL : ℝ) (k : LinkState) (r : ℝ) : ℝ :=
  2 * π * lam_m * r * linkStateProb β k r * ∏ k' : LinkState,
    thinnedStateVoidProb lam_m β k'
      (associationExclusionRadius 1 (tierPathParams A_L α_L A_NL α_NL k).1
        (tierPathParams A_L α_L A_NL α_NL k).2 1
        (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r)

theorem backhaulAssocSubDensity_def (lam_m β A_L α_L A_NL α_NL : ℝ) (k : LinkState) (r : ℝ) :
    backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r =
      2 * π * lam_m * r * linkStateProb β k r * ∏ k' : LinkState,
        thinnedStateVoidProb lam_m β k'
          (associationExclusionRadius 1 (tierPathParams A_L α_L A_NL α_NL k).1
            (tierPathParams A_L α_L A_NL α_NL k).2 1
            (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r) := by
  rfl

/-- Repaired two-tier user association sub-density `F_t^k(r)` (Section III-B, Lemma 2). -/
noncomputable def tierAssocSubDensity
    (lam_s lam_m β w_s w_m A_L α_L A_NL α_NL : ℝ)
    (t : NetworkTier) (k : LinkState) (r : ℝ) : ℝ :=
  2 * π * tierDensity lam_s lam_m t * r * linkStateProb β k r *
    ∏ t' : NetworkTier, ∏ k' : LinkState,
      thinnedStateVoidProb (tierDensity lam_s lam_m t') β k'
        (associationExclusionRadius (tierWeight w_s w_m t)
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
          (tierWeight w_s w_m t')
          (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r)

theorem tierAssocSubDensity_def
    (lam_s lam_m β w_s w_m A_L α_L A_NL α_NL : ℝ)
    (t : NetworkTier) (k : LinkState) (r : ℝ) :
    tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r =
      2 * π * tierDensity lam_s lam_m t * r * linkStateProb β k r *
        ∏ t' : NetworkTier, ∏ k' : LinkState,
          thinnedStateVoidProb (tierDensity lam_s lam_m t') β k'
            (associationExclusionRadius (tierWeight w_s w_m t)
              (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
              (tierWeight w_s w_m t')
              (tierPathParams A_L α_L A_NL α_NL k').1
              (tierPathParams A_L α_L A_NL α_NL k').2 r) := by rfl

theorem tierAssocSubDensity_nonneg
    {lam_s lam_m β w_s w_m A_L α_L A_NL α_NL r : ℝ} (t : NetworkTier) (k : LinkState)
    (hlam : 0 ≤ tierDensity lam_s lam_m t) (hβ : 0 ≤ β) (hr : 0 ≤ r) :
    0 ≤ tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r := by
  rw [tierAssocSubDensity_def]
  exact mul_nonneg (mul_nonneg (by positivity) (linkStateProb_nonneg hβ hr k))
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      (thinnedStateVoidProb_pos _ _ _ _).le)

/-- `backhaulAssocSubDensity` equals `tierAssocSubDensity` at
`lam_s = 0, w_s = w_m = 1, t = .mbs`. -/
theorem backhaulAssocSubDensity_eq_tierAssocSubDensity
    (lam_m β A_L α_L A_NL α_NL : ℝ) (k : LinkState) (r : ℝ) :
    backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r =
      tierAssocSubDensity 0 lam_m β 1 1 A_L α_L A_NL α_NL .mbs k r := by
  rw [backhaulAssocSubDensity_def, tierAssocSubDensity_def, tierDensity_mbs, tierWeight_mbs]
  have htier : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
  rw [htier, Finset.prod_insert (by decide), Finset.prod_singleton, tierDensity_sbs,
    tierDensity_mbs, tierWeight_mbs,
    Finset.prod_eq_one (fun _ _ ↦ thinnedStateVoidProb_zero_left _ _ _), one_mul]

private noncomputable def assocScaleRadius (w A α τ : ℝ) : ℝ := (w * A * τ) ^ (1 / α)

private theorem assocScaleRadius_composition {w A α w' A' α' τ : ℝ}
    (hw : 0 < w) (hA : 0 < A) (hα : 0 < α) (hw' : 0 < w') (hA' : 0 < A') (hα' : 0 < α')
    (hτ : 0 < τ) :
    associationExclusionRadius w A α w' A' α' (assocScaleRadius w A α τ) =
      assocScaleRadius w' A' α' τ := by
  rw [associationExclusionRadius_def, assocScaleRadius, assocScaleRadius]
  have hwa : 0 < w * A := mul_pos hw hA
  have hwa' : 0 < w' * A' := mul_pos hw' hA'
  rw [Real.mul_rpow hwa.le hτ.le, Real.mul_rpow hwa'.le hτ.le,
    Real.mul_rpow (Real.rpow_nonneg hwa.le _) (Real.rpow_nonneg hτ.le _),
    ← Real.rpow_mul hwa.le, ← Real.rpow_mul hτ.le,
    show 1 / α * (α / α') = 1 / α' by field_simp [hα.ne', hα'.ne'], Real.div_rpow hwa'.le hwa.le]
  field_simp [(Real.rpow_pos_of_pos hwa _).ne']

private theorem hasDerivAt_assocScaleRadius {w A α τ : ℝ}
    (hw : 0 < w) (hA : 0 < A) (hα : 0 < α) (hτ : 0 < τ) :
    HasDerivAt (assocScaleRadius w A α) ((w * A) ^ (1 / α) * (1 / α) * τ ^ (1 / α - 1)) τ := by
  have hwa : 0 < w * A := mul_pos hw hA
  refine (((hasDerivAt_id τ).const_mul (w * A)).rpow_const (Or.inl (mul_pos hwa hτ).ne')
    (p := 1 / α)).congr_deriv ?_
  rw [id, mul_one, Real.mul_rpow hwa.le hτ.le, Real.rpow_sub hwa, Real.rpow_one]
  field_simp [hwa.ne', hα.ne']

private theorem continuousOn_tierAssocSubDensity
    (lam_s lam_m β w_s w_m A_L α_L A_NL α_NL : ℝ) (t : NetworkTier) (k : LinkState) :
    ContinuousOn (tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k) (Ioi 0) :=
  ((continuousOn_const.mul continuousOn_id).mul (continuous_linkStateProb β k).continuousOn).mul
    (continuousOn_finsetProd _ fun _ _ ↦ continuousOn_finsetProd _ fun k' _ ↦
      (continuous_thinnedStateVoidProb _ β k').continuousOn.comp
        (ContinuousOn.mul continuousOn_const
          (ContinuousOn.rpow_const continuousOn_id fun _ hr ↦ Or.inl hr.out.ne'))
        fun _ _ ↦ mem_univ _)

private theorem tierAssoc_sum_and_integrableOn
    {lam_s lam_m β w_s w_m A_L α_L A_NL α_NL : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hlam_pos : 0 < lam_s + lam_m) (hβ : 0 ≤ β)
    (hws : 0 < w_s) (hwm : 0 < w_m) (hAL : 0 < A_L) (hαL : 0 < α_L)
    (hANL : 0 < A_NL) (hαNL : 0 < α_NL) :
    (∀ t k, IntegrableOn (tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k)
        (Ioi 0)) ∧
      ∑ t : NetworkTier, ∑ k : LinkState, ∫ r in Ioi (0 : ℝ),
        tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r = 1 := by
  let wt := tierWeight w_s w_m
  let lam := tierDensity lam_s lam_m
  let pp := tierPathParams A_L α_L A_NL α_NL
  let F := tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL
  have hwt (t : NetworkTier) : 0 < wt t := by cases t <;> simpa [wt]
  have hlam0 (t : NetworkTier) : 0 ≤ lam t := by cases t <;> simpa [lam]
  have hA (k : LinkState) : 0 < (pp k).1 := by cases k <;> simpa [pp]
  have hα (k : LinkState) : 0 < (pp k).2 := by cases k <;> simpa [pp]
  let rTk (t : NetworkTier) (k : LinkState) (τ : ℝ) : ℝ :=
    assocScaleRadius (wt t) (pp k).1 (pp k).2 τ
  let J (p : NetworkTier × LinkState) (τ : ℝ) : ℝ :=
    (wt p.1 * (pp p.2).1) ^ (1 / (pp p.2).2) * (1 / (pp p.2).2) * τ ^ (1 / (pp p.2).2 - 1)
  let VTk (t : NetworkTier) (k : LinkState) (τ : ℝ) : ℝ :=
    thinnedStateVoidProb (lam t) β k (rTk t k τ)
  let H (τ : ℝ) : ℝ := ∏ p : NetworkTier × LinkState, VTk p.1 p.2 τ
  have hJnonneg (p : NetworkTier × LinkState) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ J p τ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_pos (hwt _) (hA _)).le _)
      (one_div_nonneg.mpr (hα _).le)) (Real.rpow_nonneg hτ _)
  have hVderiv (t : NetworkTier) (k : LinkState) {τ : ℝ} (hτ : 0 < τ) :
      HasDerivAt (VTk t k)
        (-((2 * π * lam t * rTk t k τ * linkStateProb β k (rTk t k τ)) * J (t, k) τ) *
          VTk t k τ) τ := by
    have hI := (hasDerivAt_thinnedStateVoidIntegral β k (rTk t k τ)).comp τ
      (hasDerivAt_assocScaleRadius (hwt t) (hA k) (hα k) hτ)
    refine ((hI.const_mul (-2 * π * lam t)).exp).congr_deriv ?_
    dsimp only [Function.comp_def, thinnedStateVoidProb_def]; rw [← thinnedStateVoidProb_def]; ring
  have hHderiv {τ : ℝ} (hτ : 0 < τ) :
      HasDerivAt (fun x ↦ -H x) (∑ p : NetworkTier × LinkState, J p τ * F p.1 p.2 (rTk p.1 p.2 τ))
        τ := by
    have hprod := (HasDerivAt.finsetProd (u := (Finset.univ : Finset (NetworkTier × LinkState)))
      fun p _ ↦ hVderiv p.1 p.2 hτ).neg
    refine hprod.congr_deriv ?_; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hErase : (∏ q ∈ Finset.univ.erase p, VTk q.1 q.2 τ) * VTk p.1 p.2 τ = H τ := by
      rw [mul_comm]
      exact Finset.mul_prod_erase Finset.univ (fun q ↦ VTk q.1 q.2 τ) (Finset.mem_univ p)
    have hComp : ∏ t' : NetworkTier, ∏ k' : LinkState, thinnedStateVoidProb (lam t') β k'
        (associationExclusionRadius (wt p.1) (pp p.2).1 (pp p.2).2 (wt t') (pp k').1 (pp k').2
          (rTk p.1 p.2 τ)) = H τ := by
      rw [← Fintype.prod_prod_type' (fun t' k' ↦ thinnedStateVoidProb (lam t') β k' _)]
      exact Finset.prod_congr rfl fun q _ ↦ congrArg (thinnedStateVoidProb (lam q.1) β q.2)
        (assocScaleRadius_composition (hwt p.1) (hA p.2) (hα p.2) (hwt q.1) (hA q.2) (hα q.2) hτ)
    simp only [smul_eq_mul]
    rw [show -((∏ j ∈ Finset.univ.erase p, VTk j.1 j.2 τ) *
        (-(2 * π * lam p.1 * rTk p.1 p.2 τ * linkStateProb β p.2 (rTk p.1 p.2 τ) *
            J (p.1, p.2) τ) * VTk p.1 p.2 τ)) =
        J p τ * (2 * π * lam p.1 * rTk p.1 p.2 τ * linkStateProb β p.2 (rTk p.1 p.2 τ) *
          ((∏ q ∈ Finset.univ.erase p, VTk q.1 q.2 τ) * VTk p.1 p.2 τ)) by ring, hErase]
    dsimp only [F]; rw [tierAssocSubDensity_def, hComp]
  have hCont0 : ContinuousWithinAt (fun x ↦ -H x) (Ici 0) 0 := by
    have hOn : Continuous (fun τ : ℝ ↦ -∏ p : NetworkTier × LinkState, VTk p.1 p.2 τ) := by
      refine Continuous.neg (continuous_finsetProd _ fun p _ ↦
        (continuous_thinnedStateVoidProb (lam p.1) β p.2).comp ?_)
      exact (continuous_const.mul continuous_id).rpow_const fun _ ↦
        Or.inr (one_div_nonneg.mpr (hα p.2).le)
    exact hOn.continuousWithinAt
  have hH0 : -H 0 = -1 := by
    have hz (p : NetworkTier × LinkState) : rTk p.1 p.2 0 = 0 := by
      dsimp only [rTk, assocScaleRadius]
      rw [mul_zero, Real.zero_rpow (one_div_ne_zero (hα p.2).ne')]
    simp [H, VTk, hz]
  have hLim : Tendsto (fun x ↦ -H x) atTop (𝓝 0) := by
    suffices hHlim : Tendsto H atTop (𝓝 0) by simpa using hHlim.neg
    have hposOr : 0 < lam_s ∨ 0 < lam_m := by by_contra h; push Not at h; linarith
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : NetworkTier, 0 < lam t₀ :=
      hposOr.elim (fun h ↦ ⟨.sbs, h⟩) (fun h ↦ ⟨.mbs, h⟩)
    let Rmin (τ : ℝ) : ℝ := min (rTk t₀ .los τ) (rTk t₀ .nlos τ)
    have hRminTop : Tendsto Rmin atTop atTop := by
      refine Filter.tendsto_atTop.mpr fun b ↦ ?_
      have h1 : ∀ᶠ τ in atTop, b ≤ rTk t₀ .los τ :=
        (tendsto_rpow_atTop (one_div_pos.mpr (hα .los)) |>.comp
          (Filter.Tendsto.const_mul_atTop (mul_pos (hwt t₀) (hA .los)) tendsto_id)).eventually
          (Filter.eventually_ge_atTop b)
      have h2 : ∀ᶠ τ in atTop, b ≤ rTk t₀ .nlos τ :=
        (tendsto_rpow_atTop (one_div_pos.mpr (hα .nlos)) |>.comp
          (Filter.Tendsto.const_mul_atTop (mul_pos (hwt t₀) (hA .nlos)) tendsto_id)).eventually
          (Filter.eventually_ge_atTop b)
      filter_upwards [h1, h2] with τ hb1 hb2
      exact le_min hb1 hb2
    have hBound (τ : ℝ) (hτ : 0 ≤ τ) : 0 ≤ H τ ∧ H τ ≤ Real.exp (-π * Rmin τ ^ 2 * lam t₀) := by
      refine ⟨Finset.prod_nonneg fun p _ ↦ (thinnedStateVoidProb_pos _ _ _ _).le, ?_⟩
      have hR0 : 0 ≤ Rmin τ := le_min
        (Real.rpow_nonneg (mul_nonneg (mul_pos (hwt _) (hA _)).le hτ) _)
        (Real.rpow_nonneg (mul_nonneg (mul_pos (hwt _) (hA _)).le hτ) _)
      have hle : H τ ≤ VTk t₀ .los τ * VTk t₀ .nlos τ := by
        have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
        have hL : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
        have h1 : ∏ k : LinkState, VTk (otherNetworkTier t₀) k τ ≤ 1 := Finset.prod_le_one₀
          (fun _ _ ↦ (thinnedStateVoidProb_pos _ _ _ _).le)
          (fun k _ ↦ thinnedStateVoidProb_le_one (hlam0 _) hβ
            (Real.rpow_nonneg (mul_nonneg (mul_pos (hwt _) (hA k)).le hτ) _) k)
        have hsplit : H τ = (∏ k : LinkState, VTk t₀ k τ) *
            (∏ k : LinkState, VTk (otherNetworkTier t₀) k τ) := by
          rw [show H τ = ∏ t : NetworkTier, ∏ k : LinkState, VTk t k τ from
              Fintype.prod_prod_type' (fun t k ↦ VTk t k τ),
            hT, Finset.prod_insert (by decide), Finset.prod_singleton]
          cases t₀ <;> simp [otherNetworkTier, mul_comm]
        rw [hsplit, hL, Finset.prod_insert (by decide), Finset.prod_singleton]
        exact mul_le_of_le_one_right (mul_nonneg (thinnedStateVoidProb_pos _ _ _ _).le
          (thinnedStateVoidProb_pos _ _ _ _).le) h1
      refine hle.trans ?_; rw [← thinnedStateVoidProb_los_mul_nlos (lam t₀) β (Rmin τ)]
      refine mul_le_mul ?_ ?_ (thinnedStateVoidProb_pos _ _ _ _).le
          (thinnedStateVoidProb_pos _ _ _ _).le
      · simp only [VTk, thinnedStateVoidProb_def, Real.exp_le_exp]
        refine mul_le_mul_of_nonpos_left (thinnedStateVoidIntegral_mono hβ hR0 ?_ .los)
          (by nlinarith [hlam0 t₀, Real.pi_pos])
        exact min_le_left _ _
      · simp only [VTk, thinnedStateVoidProb_def, Real.exp_le_exp]
        refine mul_le_mul_of_nonpos_left (thinnedStateVoidIntegral_mono hβ hR0 ?_ .nlos)
          (by nlinarith [hlam0 t₀, Real.pi_pos])
        exact min_le_right _ _
    have hExpLim : Tendsto (fun τ : ℝ ↦ Real.exp (-π * Rmin τ ^ 2 * lam t₀)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (mul_pos Real.pi_pos ht₀)
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hRminTop)))).congr
        fun τ ↦ by dsimp only [Function.comp_def]; congr 1; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExpLim
      (eventually_atTop.mpr ⟨0, fun τ hτ ↦ (hBound τ hτ).1⟩)
      (eventually_atTop.mpr ⟨0, fun τ hτ ↦ (hBound τ hτ).2⟩)
  have hPosIntegrand (p : NetworkTier × LinkState) {τ : ℝ} (hτ : 0 < τ) :
      0 ≤ J p τ * F p.1 p.2 (rTk p.1 p.2 τ) :=
    mul_nonneg (hJnonneg p hτ.le) (tierAssocSubDensity_nonneg p.1 p.2 (hlam0 p.1) hβ
      (Real.rpow_nonneg (mul_nonneg (mul_pos (hwt _) (hA _)).le hτ.le) _))
  have hSumIntEq :
      (∫ τ in Ioi (0 : ℝ), ∑ p : NetworkTier × LinkState, J p τ * F p.1 p.2 (rTk p.1 p.2 τ)) =
        1 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hCont0 (fun τ hτ ↦ hHderiv hτ.out)
      (fun τ hτ ↦ Finset.sum_nonneg fun p _ ↦ hPosIntegrand p hτ.out) hLim, hH0]; ring
  have hSumIntble : IntegrableOn
      (fun τ : ℝ ↦ ∑ p : NetworkTier × LinkState, J p τ * F p.1 p.2 (rTk p.1 p.2 τ)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hCont0 (fun τ hτ ↦ hHderiv hτ.out)
      (fun τ hτ ↦ Finset.sum_nonneg fun p _ ↦ hPosIntegrand p hτ.out) hLim
  have hTermIntble (p : NetworkTier × LinkState) :
      IntegrableOn (fun τ : ℝ ↦ J p τ * F p.1 p.2 (rTk p.1 p.2 τ)) (Ioi 0) := by
    refine hSumIntble.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_)
    · have hrc : ContinuousOn (rTk p.1 p.2) (Ioi 0) :=
        ((continuous_const.mul continuous_id).rpow_const fun _ ↦
          Or.inr (one_div_pos.mpr (hα p.2)).le).continuousOn
      have hFc : ContinuousOn (fun τ ↦ F p.1 p.2 (rTk p.1 p.2 τ)) (Ioi 0) :=
        (continuousOn_tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL p.1 p.2).comp
          hrc fun τ hτ ↦ Real.rpow_pos_of_pos (mul_pos (mul_pos (hwt p.1) (hA p.2)) hτ.out) _
      exact ((ContinuousOn.mul continuousOn_const
          (ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl hx.out.ne')).mul
        hFc).aestronglyMeasurable measurableSet_Ioi
    · rw [Real.norm_of_nonneg (hPosIntegrand p hτ.out)]
      exact Finset.single_le_sum (fun q _ ↦ hPosIntegrand q hτ.out) (Finset.mem_univ p)
  have hMap (p : NetworkTier × LinkState) :
      rTk p.1 p.2 '' Ioi (0 : ℝ) = Ioi 0 ∧ InjOn (rTk p.1 p.2) (Ioi 0) := by
    refine ⟨?_, fun τ₁ h₁ τ₂ h₂ heq ↦ ?_⟩
    · ext r; simp only [mem_image, mem_Ioi]; constructor
      · rintro ⟨τ, hτ, rfl⟩; exact Real.rpow_pos_of_pos (mul_pos (mul_pos (hwt p.1) (hA p.2)) hτ) _
      · intro hr; refine ⟨r ^ (pp p.2).2 / (wt p.1 * (pp p.2).1),
          div_pos (Real.rpow_pos_of_pos hr _) (mul_pos (hwt p.1) (hA p.2)), ?_⟩
        simp only [rTk, assocScaleRadius, mul_div_cancel₀ _ (mul_pos (hwt p.1) (hA p.2)).ne',
          show 1 / (pp p.2).2 = (pp p.2).2⁻¹ from one_div _, Real.rpow_rpow_inv hr.le (hα p.2).ne']
    · have hpow (τ : ℝ) (hτ : 0 < τ) : (rTk p.1 p.2 τ) ^ (pp p.2).2 = wt p.1 * (pp p.2).1 * τ := by
        dsimp only [rTk, assocScaleRadius]
        rw [one_div, Real.rpow_inv_rpow (mul_pos (mul_pos (hwt p.1) (hA p.2)) hτ).le (hα p.2).ne']
      exact mul_left_cancel₀ (mul_pos (hwt p.1) (hA p.2)).ne'
        (by rw [← hpow τ₁ h₁.out, ← hpow τ₂ h₂.out, heq])
  have hIntR (t : NetworkTier) (k : LinkState) : IntegrableOn (F t k) (Ioi 0) := by
    rw [← (hMap (t, k)).1, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun τ hτ ↦ (hasDerivAt_assocScaleRadius (hwt t) (hA k) (hα k) hτ.out).hasDerivWithinAt)
      (hMap (t, k)).2]
    exact (hTermIntble (t, k)).congr_fun (fun τ hτ ↦ by
      rw [smul_eq_mul, abs_of_nonneg (hJnonneg (t, k) hτ.out.le)]) measurableSet_Ioi
  refine ⟨hIntR, ?_⟩
  have hPullback (p : NetworkTier × LinkState) :
      (∫ r in Ioi (0 : ℝ), F p.1 p.2 r) =
        ∫ τ in Ioi (0 : ℝ), J p τ * F p.1 p.2 (rTk p.1 p.2 τ) := by
    conv_lhs =>
      rw [← (hMap p).1, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun τ hτ ↦
          (hasDerivAt_assocScaleRadius (hwt p.1) (hA p.2) (hα p.2) hτ.out).hasDerivWithinAt)
        (hMap p).2]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    dsimp only [J, rTk]; rw [smul_eq_mul, abs_of_nonneg (hJnonneg p hτ.out.le)]
  rw [← Fintype.sum_prod_type' (fun t k ↦ ∫ r in Ioi (0 : ℝ), F t k r)]
  simp_rw [hPullback, ← integral_finsetSum Finset.univ (fun p _ ↦ hTermIntble p)]
  exact hSumIntEq

/-- Integrability on `(0, ∞)` of `tierAssocSubDensity`. -/
theorem integrableOn_tierAssocSubDensity
    {lam_s lam_m β w_s w_m A_L α_L A_NL α_NL : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β)
    (hws : 0 < w_s) (hwm : 0 < w_m) (hAL : 0 < A_L) (hαL : 0 < α_L)
    (hANL : 0 < A_NL) (hαNL : 0 < α_NL) (t : NetworkTier) (k : LinkState) :
    IntegrableOn (tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k) (Ioi 0) := by
  rcases eq_or_lt_of_le (add_nonneg hlams hlamm) with h0 | hpos
  · have hzero : tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k = 0 := by
      ext r; cases t <;> simp [tierAssocSubDensity_def, show lam_s = 0 by linarith,
        show lam_m = 0 by linarith]
    rw [hzero]; exact integrableOn_zero
  · exact (tierAssoc_sum_and_integrableOn hlams hlamm hpos hβ hws hwm hAL hαL hANL hαNL).1 t k

/-- Integrability on `(0, ∞)` of `backhaulAssocSubDensity`. -/
theorem integrableOn_backhaulAssocSubDensity
    {lam_m β A_L α_L A_NL α_NL : ℝ} (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL) (k : LinkState) :
    IntegrableOn (backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k) (Ioi 0) :=
  (integrableOn_tierAssocSubDensity le_rfl hlamm hβ one_pos one_pos
      hAL hαL hANL hαNL .mbs k).congr_fun
    (fun r _ ↦
      (backhaulAssocSubDensity_eq_tierAssocSubDensity lam_m β A_L α_L A_NL α_NL k r).symm)
    measurableSet_Ioi

/-- Total probability normalization for `tierAssocSubDensity`. -/
theorem integral_tierAssocSubDensity_sum_eq_one
    {lam_s lam_m β w_s w_m A_L α_L A_NL α_NL : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hlam_pos : 0 < lam_s + lam_m) (hβ : 0 ≤ β)
    (hws : 0 < w_s) (hwm : 0 < w_m) (hAL : 0 < A_L) (hαL : 0 < α_L)
    (hANL : 0 < A_NL) (hαNL : 0 < α_NL) :
    ∑ t : NetworkTier, ∑ k : LinkState, ∫ r in Ioi (0 : ℝ),
      tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r = 1 :=
  (tierAssoc_sum_and_integrableOn hlams hlamm hlam_pos hβ hws hwm hAL hαL hANL hαNL).2

/-- Total probability normalization for `backhaulAssocSubDensity`. -/
theorem integral_backhaulAssocSubDensity_sum_eq_one
    {lam_m β A_L α_L A_NL α_NL : ℝ} (hlamm : 0 < lam_m) (hβ : 0 ≤ β)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL) :
    (∫ r in Ioi (0 : ℝ),
      (backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL .los r +
        backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL .nlos r)) = 1 := by
  obtain ⟨hInt, hSum⟩ := tierAssoc_sum_and_integrableOn le_rfl hlamm.le (by linarith) hβ
    one_pos one_pos hAL hαL hANL hαNL
  have hSbs (k : LinkState) :
      (∫ r in Ioi (0 : ℝ), tierAssocSubDensity 0 lam_m β 1 1 A_L α_L A_NL α_NL .sbs k r) = 0 := by
    simp [tierAssocSubDensity_def]
  have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
  have hL : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
  rw [hT, Finset.sum_insert (by decide), Finset.sum_singleton, hL, Finset.sum_insert (by decide),
    Finset.sum_singleton, hSbs, hSbs, add_zero, zero_add, Finset.sum_insert (by decide),
    Finset.sum_singleton] at hSum
  simp_rw [backhaulAssocSubDensity_eq_tierAssocSubDensity]
  rw [integral_add (hInt .mbs .los) (hInt .mbs .nlos)]; exact hSum

/-- Canonical marked-PPP derivation of `backhaulAssocSubDensity` via `lintegral_reduced_mecke`. -/
theorem markedPpp_backhaulAssoc_event_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M_m : Ω → Measure MarkedBsPoint} {lam_m β θ A_L α_L A_NL α_NL : ℝ}
    (hMm : TauCeti.Probability.IsPoissonRandomMeasure P M_m (tierMarkedIntensity lam_m β θ))
    (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (k : LinkState) {B : Set ℝ} (hB : MeasurableSet B) (hBpos : B ⊆ Ioi 0) :
    (∫⁻ ω, (M_m ω) {p : MarkedBsPoint | p.2.1 = k ∧ ‖p.1‖ ∈ B ∧ ∀ k' : LinkState,
        (M_m ω - Measure.dirac p) (Metric.ball 0 (associationExclusionRadius 1
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 1
          (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 ‖p.1‖) ×ˢ
            ({k'} ×ˢ univ)) = 0} ∂P) =
      ∫⁻ r in B, ENNReal.ofReal (backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r) := by
  have : IsProbabilityMeasure P := hMm.isProbabilityMeasure
  have hAk (l : LinkState) : 0 < (tierPathParams A_L α_L A_NL α_NL l).1 := by
    cases l <;> simpa using ‹_›
  have hαk (l : LinkState) : 0 < (tierPathParams A_L α_L A_NL α_NL l).2 := by
    cases l <;> simpa using ‹_›
  let R (k' : LinkState) (r : ℝ) : ℝ := associationExclusionRadius 1
    (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 1
    (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r
  have hMaster := markedPpp_twoTier_radius_event_eq hMm
    (isPoissonRandomMeasure_zero_tierMarked P β θ) (indepFun_const_right M_m _)
    hlamm le_rfl hβ hθ0 hθ2π hθ0 hθ2π k (R₁ := R) (R₂ := R)
    (fun _ ↦ measurable_const.mul (measurable_id.pow_const _))
    (fun _ ↦ measurable_const.mul (measurable_id.pow_const _))
    (fun k' _ hr ↦ associationExclusionRadius_nonneg zero_le_one (hAk k).le
      zero_le_one (hAk k').le hr.le)
    (fun k' _ hr ↦ associationExclusionRadius_nonneg zero_le_one (hAk k).le
      zero_le_one (hAk k').le hr.le)
    (fun {r} _ ↦ (associationExclusionRadius_self one_pos (hAk k) (hαk k).ne' r).le) hB hBpos
  have hlhs : (∫⁻ ω, (M_m ω) {p : MarkedBsPoint | p.2.1 = k ∧ ‖p.1‖ ∈ B ∧ ∀ k' : LinkState,
      (M_m ω - Measure.dirac p) (stateBallCyl (R k' ‖p.1‖) k') = 0} ∂P) =
      ∫⁻ ω, (M_m ω) {p : MarkedBsPoint | p.2.1 = k ∧ ‖p.1‖ ∈ B ∧
        (∀ k' : LinkState, (M_m ω - Measure.dirac p) (stateBallCyl (R k' ‖p.1‖) k') = 0) ∧
        (∀ k' : LinkState, (0 : Measure MarkedBsPoint) (stateBallCyl (R k' ‖p.1‖) k') = 0)} ∂P :=
    lintegral_congr fun ω ↦ congrArg (M_m ω) (Set.ext fun p ↦ by simp)
  rw [hlhs, hMaster]; refine setLIntegral_congr_fun hB fun r _ ↦ congrArg ENNReal.ofReal ?_
  simp [backhaulAssocSubDensity_def, R, thinnedStateVoidProb_zero_left]

/-- Canonical marked-PPP derivation of `tierAssocSubDensity` via `lintegral_reduced_mecke`. -/
theorem markedPpp_tierAssoc_event_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M_s M_m : Ω → Measure MarkedBsPoint} {lam_s lam_m β θ w_s w_m A_L α_L A_NL α_NL : ℝ}
    (hMs : TauCeti.Probability.IsPoissonRandomMeasure P M_s (tierMarkedIntensity lam_s β θ))
    (hMm : TauCeti.Probability.IsPoissonRandomMeasure P M_m (tierMarkedIntensity lam_m β θ))
    (hIndep : IndepFun M_s M_m P) (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β)
    (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π) (hws : 0 < w_s) (hwm : 0 < w_m)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (t : NetworkTier) (k : LinkState) {B : Set ℝ} (hB : MeasurableSet B) (hBpos : B ⊆ Ioi 0) :
    (∫⁻ ω, (match t with | .sbs => M_s ω | .mbs => M_m ω)
        {p : MarkedBsPoint | p.2.1 = k ∧ ‖p.1‖ ∈ B ∧
          (∀ k' : LinkState,
            ((match t with | .sbs => M_s ω | .mbs => M_m ω) - Measure.dirac p)
              (Metric.ball 0 (associationExclusionRadius (tierWeight w_s w_m t)
                (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
                (tierWeight w_s w_m t)
                (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2
                ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
          (∀ k' : LinkState,
            (match otherNetworkTier t with | .sbs => M_s ω | .mbs => M_m ω)
              (Metric.ball 0 (associationExclusionRadius (tierWeight w_s w_m t)
                (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
                (tierWeight w_s w_m (otherNetworkTier t))
                (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2
                ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0)} ∂P) =
      ∫⁻ r in B,
        ENNReal.ofReal (tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r) := by
  have hwt (s : NetworkTier) : 0 < tierWeight w_s w_m s := by cases s <;> simpa using ‹_›
  have hAk (l : LinkState) : 0 < (tierPathParams A_L α_L A_NL α_NL l).1 := by
    cases l <;> simpa using ‹_›
  have hαk (l : LinkState) : 0 < (tierPathParams A_L α_L A_NL α_NL l).2 := by
    cases l <;> simpa using ‹_›
  let R (t' : NetworkTier) (k' : LinkState) (r : ℝ) : ℝ := associationExclusionRadius
    (tierWeight w_s w_m t) (tierPathParams A_L α_L A_NL α_NL k).1
    (tierPathParams A_L α_L A_NL α_NL k).2 (tierWeight w_s w_m t')
    (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r
  have hRm (t' : NetworkTier) (k' : LinkState) : Measurable (R t' k') :=
    measurable_const.mul (measurable_id.pow_const _)
  have hR0 (t' : NetworkTier) (k' : LinkState) {r : ℝ} (hr : 0 < r) : 0 ≤ R t' k' r :=
    associationExclusionRadius_nonneg (hwt t).le (hAk k).le (hwt t').le (hAk k').le hr.le
  have hRself {r : ℝ} (_hr : 0 < r) : R t k r ≤ r :=
    (associationExclusionRadius_self (hwt t) (hAk k) (hαk k).ne' r).le
  have hTier : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
  cases t with
  | sbs =>
    change (∫⁻ ω, M_s ω {p : MarkedBsPoint | p.2.1 = k ∧ ‖p.1‖ ∈ B ∧
          (∀ k' : LinkState, (M_s ω - Measure.dirac p) (stateBallCyl (R .sbs k' ‖p.1‖) k') = 0) ∧
          (∀ k' : LinkState, M_m ω (stateBallCyl (R .mbs k' ‖p.1‖) k') = 0)} ∂P) = _
    rw [markedPpp_twoTier_radius_event_eq hMs hMm hIndep hlams hlamm hβ hθ0 hθ2π hθ0 hθ2π k
      (R₁ := R .sbs) (R₂ := R .mbs) (hRm .sbs) (hRm .mbs) (hR0 .sbs) (hR0 .mbs) hRself hB hBpos]
    refine setLIntegral_congr_fun hB fun r _ ↦ congrArg ENNReal.ofReal ?_
    rw [tierAssocSubDensity_def, hTier, Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [R, tierDensity_sbs, tierDensity_mbs]; ring
  | mbs =>
    change (∫⁻ ω, M_m ω {p : MarkedBsPoint | p.2.1 = k ∧ ‖p.1‖ ∈ B ∧
          (∀ k' : LinkState, (M_m ω - Measure.dirac p) (stateBallCyl (R .mbs k' ‖p.1‖) k') = 0) ∧
          (∀ k' : LinkState, M_s ω (stateBallCyl (R .sbs k' ‖p.1‖) k') = 0)} ∂P) = _
    rw [markedPpp_twoTier_radius_event_eq hMm hMs hIndep.symm hlamm hlams hβ hθ0 hθ2π hθ0 hθ2π k
      (R₁ := R .mbs) (R₂ := R .sbs) (hRm .mbs) (hRm .sbs) (hR0 .mbs) (hR0 .sbs) hRself hB hBpos]
    refine setLIntegral_congr_fun hB fun r _ ↦ congrArg ENNReal.ofReal ?_
    rw [tierAssocSubDensity_def, hTier, Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [R, tierDensity_sbs, tierDensity_mbs]; ring

/-! ### 4. Errata Counterexamples for Printed Remark 2 and Printed Lemma 2 -/

/-- Verbatim printed wireless backhaul association sub-density (Section III-B, eqs. (14)–(15)). -/
noncomputable def printedBackhaulAssocSubDensity
    (lam_m β A_L α_L A_NL α_NL : ℝ) (k : LinkState) (r : ℝ) : ℝ :=
  Real.exp (-lam_m * π * (associationExclusionRadius 1 (tierPathParams A_L α_L A_NL α_NL k).1
    (tierPathParams A_L α_L A_NL α_NL k).2 1
    (tierPathParams A_L α_L A_NL α_NL (otherLinkState k)).1
    (tierPathParams A_L α_L A_NL α_NL (otherLinkState k)).2 r) ^ 2) *
    nearestBsSubDensity lam_m β k r

theorem printedBackhaulAssocSubDensity_def
    (lam_m β A_L α_L A_NL α_NL : ℝ) (k : LinkState) (r : ℝ) :
    printedBackhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r =
      Real.exp (-lam_m * π * (associationExclusionRadius 1
        (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 1
        (tierPathParams A_L α_L A_NL α_NL (otherLinkState k)).1
        (tierPathParams A_L α_L A_NL α_NL (otherLinkState k)).2 r) ^ 2) *
        nearestBsSubDensity lam_m β k r := by rfl

/-- Verbatim printed two-tier user association sub-density from Section III-B, eqs. (10)–(13). -/
noncomputable def printedTierAssocSubDensity
    (lam_s lam_m β w_s w_m A_L α_L A_NL α_NL : ℝ)
    (t : NetworkTier) (k : LinkState) (r : ℝ) : ℝ :=
  let t' := otherNetworkTier t
  let k' := otherLinkState k
  let wt := tierWeight w_s w_m
  let lam := tierDensity lam_s lam_m
  let pp := tierPathParams A_L α_L A_NL α_NL
  Real.exp (-lam t * π * (associationExclusionRadius (wt t) (pp k).1 (pp k).2
      (wt t) (pp k').1 (pp k').2 r) ^ 2) *
    Real.exp (-lam t' * π * (associationExclusionRadius (wt t) (pp k).1 (pp k).2
      (wt t') (pp .los).1 (pp .los).2 r) ^ 2) *
    Real.exp (-lam t' * π * (associationExclusionRadius (wt t) (pp k).1 (pp k).2
      (wt t') (pp .nlos).1 (pp .nlos).2 r) ^ 2) *
    nearestBsSubDensity (lam t) β k r

theorem printedTierAssocSubDensity_def
    (lam_s lam_m β w_s w_m A_L α_L A_NL α_NL : ℝ)
    (t : NetworkTier) (k : LinkState) (r : ℝ) :
    printedTierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r =
      Real.exp (-tierDensity lam_s lam_m t * π * (associationExclusionRadius (tierWeight w_s w_m t)
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
          (tierWeight w_s w_m t) (tierPathParams A_L α_L A_NL α_NL (otherLinkState k)).1
          (tierPathParams A_L α_L A_NL α_NL (otherLinkState k)).2 r) ^ 2) *
        Real.exp (-tierDensity lam_s lam_m (otherNetworkTier t) * π * (associationExclusionRadius
            (tierWeight w_s w_m t) (tierPathParams A_L α_L A_NL α_NL k).1
            (tierPathParams A_L α_L A_NL α_NL k).2 (tierWeight w_s w_m (otherNetworkTier t))
            (tierPathParams A_L α_L A_NL α_NL .los).1
            (tierPathParams A_L α_L A_NL α_NL .los).2 r) ^ 2) *
        Real.exp (-tierDensity lam_s lam_m (otherNetworkTier t) * π * (associationExclusionRadius
            (tierWeight w_s w_m t) (tierPathParams A_L α_L A_NL α_NL k).1
            (tierPathParams A_L α_L A_NL α_NL k).2 (tierWeight w_s w_m (otherNetworkTier t))
            (tierPathParams A_L α_L A_NL α_NL .nlos).1
            (tierPathParams A_L α_L A_NL α_NL .nlos).2 r) ^ 2) *
        nearestBsSubDensity (tierDensity lam_s lam_m t) β k r := by rfl

private theorem continuousOn_printedRadiusExp (lam wt_s A_s α_s wt_i A_i α_i : ℝ) :
    ContinuousOn (fun r : ℝ ↦ Real.exp (-lam * π *
      (associationExclusionRadius wt_s A_s α_s wt_i A_i α_i r) ^ 2)) (Ioi 0) :=
  Real.continuous_exp.continuousOn.comp
    (continuousOn_const.mul ((continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun _ hr ↦ Or.inl hr.out.ne')).pow 2))
    (fun _ _ ↦ mem_univ _)

private theorem continuousOn_nearestBsSubDensity (lam β : ℝ) (k : LinkState) :
    ContinuousOn (nearestBsSubDensity lam β k) (Ioi 0) :=
  ((continuous_linkStateProb β k).continuousOn.mul (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_pow 2)).mul_const lam)).continuousOn).mul
    ((continuousOn_const.mul continuousOn_id).mul_const lam)

private theorem expNeg_sq_lt_thinnedStateVoidProb {lam β R : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hR : 0 < R) (k : LinkState) :
    0 < Real.exp (-lam * π * R ^ 2) ∧
      Real.exp (-lam * π * R ^ 2) < thinnedStateVoidProb lam β k R := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [show -lam * π * R ^ 2 = -π * R ^ 2 * lam by ring,
    ← thinnedStateVoidProb_los_mul_nlos lam β R]
  cases k with
  | los =>
    exact mul_lt_of_lt_one_right (thinnedStateVoidProb_pos _ _ _ _)
      (thinnedStateVoidProb_lt_one hlam hβ hR .nlos)
  | nlos =>
    exact mul_lt_of_lt_one_left (thinnedStateVoidProb_pos _ _ _ _)
      (thinnedStateVoidProb_lt_one hlam hβ hR .los)

private theorem integral_lt_of_dom {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_int : IntegrableOn g (Ioi 0))
    (h0 : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ f r) (hlt : ∀ r ∈ Ioi (0 : ℝ), f r < g r) :
    (∫ r in Ioi (0 : ℝ), f r) < ∫ r in Ioi (0 : ℝ), g r := by
  have hf_int : IntegrableOn f (Ioi 0) := by
    refine hg_int.mono' (hf_cont.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
    rw [Real.norm_of_nonneg (h0 r hr)]; exact (hlt r hr).le
  have hdiff : 0 < ∫ r in Ioi (0 : ℝ), (g r - f r) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ sub_nonneg.mpr (hlt r hr).le)
      (hg_int.sub hf_int)]
    rw [inter_eq_right.mpr fun r hr ↦ ne_of_gt (sub_pos.mpr (hlt r hr)), Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [integral_sub hg_int hf_int] at hdiff; linarith

private theorem printedTier_lt_tierAssoc {lam_s lam_m β w_s w_m A_L α_L A_NL α_NL r : ℝ}
    (hlams : 0 < lam_s) (hlamm : 0 < lam_m) (hβ : 0 < β) (hws : 0 < w_s) (hwm : 0 < w_m)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hr : 0 < r) (t : NetworkTier) (k : LinkState) :
    0 ≤ printedTierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r ∧
      printedTierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r <
        tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r := by
  let lam := tierDensity lam_s lam_m
  let wt := tierWeight w_s w_m
  let pp := tierPathParams A_L α_L A_NL α_NL
  let R (s : NetworkTier) (l : LinkState) :=
    associationExclusionRadius (wt t) (pp k).1 (pp k).2 (wt s) (pp l).1 (pp l).2 r
  let E (s : NetworkTier) (l : LinkState) := Real.exp (-lam s * π * (R s l) ^ 2)
  let V (s : NetworkTier) (l : LinkState) := thinnedStateVoidProb (lam s) β l (R s l)
  have hlamPos (s : NetworkTier) : 0 < lam s := by cases s <;> simpa [lam]
  have hwtPos (s : NetworkTier) : 0 < wt s := by cases s <;> simpa [wt]
  have hAPos (l : LinkState) : 0 < (pp l).1 := by cases l <;> simpa [pp]
  have hαPos (l : LinkState) : 0 < (pp l).2 := by cases l <;> simpa [pp]
  have hRpos (s : NetworkTier) (l : LinkState) : 0 < R s l :=
    associationExclusionRadius_pos (hwtPos t) (hAPos k) (hwtPos s) (hAPos l) hr
  have hself : R t k = r := associationExclusionRadius_self (hwtPos t) (hAPos k) (hαPos k).ne' r
  have hE (s : NetworkTier) (l : LinkState) : 0 < E s l ∧ E s l < V s l :=
    expNeg_sq_lt_thinnedStateVoidProb (hlamPos s) hβ (hRpos s l) l
  have hPrefPos : 0 < 2 * π * lam t * r * linkStateProb β k r := by
    refine mul_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) (hlamPos t)) hr) ?_
    cases k with
    | los => simp [Real.exp_pos]
    | nlos => simp [sub_pos, Real.exp_lt_one_iff]; nlinarith
  have hProdEq : tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r =
      (2 * π * lam t * r * linkStateProb β k r) * (V t k * (V t (otherLinkState k) *
        (V (otherNetworkTier t) .los * V (otherNetworkTier t) .nlos))) := by
    rw [tierAssocSubDensity_def]; congr 1
    have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
    have hL : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
    rw [hT, Finset.prod_insert (by decide), Finset.prod_singleton, hL,
      Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_singleton]
    cases t <;> cases k <;> simp only [V, R, otherNetworkTier, otherLinkState, lam, wt, pp] <;> ring
  have hPrintEq : printedTierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r =
      (2 * π * lam t * r * linkStateProb β k r) * (E t k * (E t (otherLinkState k) *
        (E (otherNetworkTier t) .los * E (otherNetworkTier t) .nlos))) := by
    rw [printedTierAssocSubDensity_def, nearestBsSubDensity_def,
      show Real.exp (-π * r ^ 2 * lam t) = E t k by simp only [E, hself]; congr 1; ring]
    simp only [E, R, lam, wt, pp]; ring
  refine ⟨by rw [hPrintEq]; exact mul_nonneg hPrefPos.le (by positivity), ?_⟩
  rw [hPrintEq, hProdEq]
  have h34 := mul_lt_mul (hE (otherNetworkTier t) .los).2 (hE (otherNetworkTier t) .nlos).2.le
    (hE (otherNetworkTier t) .nlos).1 (thinnedStateVoidProb_pos _ _ _ _).le
  have h234 := mul_lt_mul (hE t (otherLinkState k)).2 h34.le
    (mul_pos (hE (otherNetworkTier t) .los).1 (hE (otherNetworkTier t) .nlos).1)
    (thinnedStateVoidProb_pos _ _ _ _).le
  have h1234 := mul_lt_mul (hE t k).2 h234.le
    (mul_pos (hE t (otherLinkState k)).1
      (mul_pos (hE (otherNetworkTier t) .los).1 (hE (otherNetworkTier t) .nlos).1))
    (thinnedStateVoidProb_pos _ _ _ _).le
  exact mul_lt_mul_of_pos_left h1234 hPrefPos

/-- Erratum Item 1 (Lemma 2): printed eqs. (10)–(13) integrate strictly below `1`. -/
theorem printedTierAssocSubDensity_integral_lt_one
    {lam_s lam_m β w_s w_m A_L α_L A_NL α_NL : ℝ}
    (hlams : 0 < lam_s) (hlamm : 0 < lam_m) (hβ : 0 < β) (hws : 0 < w_s) (hwm : 0 < w_m)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL) :
    ∑ t : NetworkTier, ∑ k : LinkState, ∫ r in Ioi (0 : ℝ),
      printedTierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r < 1 := by
  obtain ⟨hInt, hSum⟩ := tierAssoc_sum_and_integrableOn hlams.le hlamm.le (add_pos hlams hlamm)
    hβ.le hws hwm hAL hαL hANL hαNL
  have hlt (t : NetworkTier) (k : LinkState) : (∫ r in Ioi (0 : ℝ),
        printedTierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r) <
        ∫ r in Ioi (0 : ℝ), tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r :=
    integral_lt_of_dom
      (((continuousOn_printedRadiusExp _ _ _ _ _ _ _).mul
          (continuousOn_printedRadiusExp _ _ _ _ _ _ _)).mul
        (continuousOn_printedRadiusExp _ _ _ _ _ _ _) |>.mul
        (continuousOn_nearestBsSubDensity _ β k))
      (hInt t k)
      (fun r hr ↦ (printedTier_lt_tierAssoc hlams hlamm hβ hws hwm hAL hαL hANL hαNL hr.out t k).1)
      (fun r hr ↦ (printedTier_lt_tierAssoc hlams hlamm hβ hws hwm hAL hαL hANL hαNL hr.out t k).2)
  calc ∑ t : NetworkTier, ∑ k : LinkState, ∫ r in Ioi (0 : ℝ),
        printedTierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r
      < ∑ t : NetworkTier, ∑ k : LinkState, ∫ r in Ioi (0 : ℝ),
        tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL t k r := by
        have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
        have hL : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
        simp only [hT, hL, Finset.mem_singleton, reduceCtorEq, not_false_eq_true, Finset.sum_insert,
          Finset.sum_singleton]
        linarith [hlt .sbs .los, hlt .sbs .nlos, hlt .mbs .los, hlt .mbs .nlos]
    _ = 1 := hSum

private theorem printedBackhaul_lt_backhaulAssoc {lam_m β A_L α_L A_NL α_NL r : ℝ}
    (hlamm : 0 < lam_m) (hβ : 0 < β) (hAL : 0 < A_L) (hαL : 0 < α_L)
    (hANL : 0 < A_NL) (hαNL : 0 < α_NL) (hr : 0 < r) (k : LinkState) :
    0 ≤ printedBackhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r ∧
      printedBackhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r <
        backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r := by
  let pp := tierPathParams A_L α_L A_NL α_NL
  have hAPos (l : LinkState) : 0 < (pp l).1 := by cases l <;> simpa [pp]
  have hαPos (l : LinkState) : 0 < (pp l).2 := by cases l <;> simpa [pp]
  let R (l : LinkState) := associationExclusionRadius 1 (pp k).1 (pp k).2 1 (pp l).1 (pp l).2 r
  let E (l : LinkState) := Real.exp (-lam_m * π * (R l) ^ 2)
  let V (l : LinkState) := thinnedStateVoidProb lam_m β l (R l)
  have hRpos (l : LinkState) : 0 < R l :=
    associationExclusionRadius_pos one_pos (hAPos k) one_pos (hAPos l) hr
  have hself : R k = r := associationExclusionRadius_self one_pos (hAPos k) (hαPos k).ne' r
  have hE (l : LinkState) : 0 < E l ∧ E l < V l :=
    expNeg_sq_lt_thinnedStateVoidProb hlamm hβ (hRpos l) l
  have hPrefPos : 0 < 2 * π * lam_m * r * linkStateProb β k r := by
    refine mul_pos (by positivity) ?_; cases k with
    | los => simp [Real.exp_pos]
    | nlos => simp [sub_pos, Real.exp_lt_one_iff]; nlinarith
  have hProdEq : backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r =
      (2 * π * lam_m * r * linkStateProb β k r) * (V (otherLinkState k) * V k) := by
    rw [backhaulAssocSubDensity_def]; congr 1
    have hL : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
    rw [hL, Finset.prod_insert (by decide), Finset.prod_singleton]
    cases k <;> simp only [V, R, otherLinkState, pp]; ring
  have hPrintEq : printedBackhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r =
      (2 * π * lam_m * r * linkStateProb β k r) * (E (otherLinkState k) * E k) := by
    rw [printedBackhaulAssocSubDensity_def, nearestBsSubDensity_def,
      show Real.exp (-π * r ^ 2 * lam_m) = E k by simp only [E, hself]; congr 1; ring]
    simp only [E, R, pp]; ring
  refine ⟨by rw [hPrintEq]; exact mul_nonneg hPrefPos.le (by positivity), ?_⟩
  rw [hPrintEq, hProdEq]
  exact mul_lt_mul_of_pos_left (mul_lt_mul (hE (otherLinkState k)).2 (hE k).2.le
    (hE k).1 (thinnedStateVoidProb_pos _ _ _ _).le) hPrefPos

/-- Erratum Item 1 (Remark 2): printed eqs. (14)–(15) integrate strictly below `1`. -/
theorem printedBackhaulAssocSubDensity_integral_lt_one
    {lam_m β A_L α_L A_NL α_NL : ℝ} (hlamm : 0 < lam_m) (hβ : 0 < β)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL) :
    (∫ r in Ioi (0 : ℝ),
      (printedBackhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL .los r +
        printedBackhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL .nlos r)) < 1 := by
  obtain ⟨hInt, _⟩ := tierAssoc_sum_and_integrableOn le_rfl hlamm.le (by linarith) hβ.le
    one_pos one_pos hAL hαL hANL hαNL
  have hBackInt (k : LinkState) :
      IntegrableOn (backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k) (Ioi 0) :=
    (hInt .mbs k).congr_fun
      (fun r _ ↦
        (backhaulAssocSubDensity_eq_tierAssocSubDensity lam_m β A_L α_L A_NL α_NL k r).symm)
      measurableSet_Ioi
  rw [← integral_backhaulAssocSubDensity_sum_eq_one hlamm hβ.le hAL hαL hANL hαNL]
  exact integral_lt_of_dom
    (((continuousOn_printedRadiusExp _ _ _ _ _ _ _).mul
        (continuousOn_nearestBsSubDensity _ β .los)).add
      ((continuousOn_printedRadiusExp _ _ _ _ _ _ _).mul
        (continuousOn_nearestBsSubDensity _ β .nlos)))
    ((hBackInt .los).add (hBackInt .nlos))
    (fun r hr ↦ add_nonneg
      (printedBackhaul_lt_backhaulAssoc hlamm hβ hAL hαL hANL hαNL hr.out .los).1
      (printedBackhaul_lt_backhaulAssoc hlamm hβ hAL hαL hANL hαNL hr.out .nlos).1)
    (fun r hr ↦ add_lt_add
      (printedBackhaul_lt_backhaulAssoc hlamm hβ hAL hαL hANL hαNL hr.out .los).2
      (printedBackhaul_lt_backhaulAssoc hlamm hβ hAL hαL hANL hαNL hr.out .nlos).2)

/-- Table II counterexample (`lam_m = 4e-5, β = 2e-3, A_L = 1e-10, α_L = 2, A_NL = 1e-14,
α_NL = 4`) showing printed Remark 2 integrates strictly below `1`. -/
theorem printedBackhaulAssocSubDensity_tableII_integral_lt_one :
    (∫ r in Ioi (0 : ℝ),
      (printedBackhaulAssocSubDensity (4e-5) (2e-3) (1e-10) 2 (1e-14) 4 .los r +
        printedBackhaulAssocSubDensity (4e-5) (2e-3) (1e-10) 2 (1e-14) 4 .nlos r)) < 1 :=
  printedBackhaulAssocSubDensity_integral_lt_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Table II counterexample (`lam_s = 1e-4, lam_m = 4e-5, β = 2e-3, A_L = 1e-10, α_L = 2,
A_NL = 1e-14, α_NL = 4`) showing printed Lemma 2 integrates strictly below `1`. -/
theorem printedTierAssocSubDensity_tableII_integral_lt_one
    {w_s w_m : ℝ} (hws : 0 < w_s) (hwm : 0 < w_m) :
    ∑ t : NetworkTier, ∑ k : LinkState, ∫ r in Ioi (0 : ℝ),
      printedTierAssocSubDensity (1e-4) (4e-5) (2e-3) w_s w_m (1e-10) 2 (1e-14) 4 t k r < 1 :=
  printedTierAssocSubDensity_integral_lt_one (by norm_num) (by norm_num) (by norm_num) hws hwm
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2201_01037
