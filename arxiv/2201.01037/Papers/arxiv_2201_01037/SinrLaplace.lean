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

public import Papers.arxiv_2201_01037.NearestAssociation
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exterior Shot-Noise Interference Laplace Transform

Formalizes the single-tier exterior Poisson shot-noise Laplace transform, exclusion cylinders,
integrability, and strict monotonicity needed for Proposition 1, Remark 3, and Appendix C of Chenwu
Zhang, Hancheng Lu, and Zhuojia Gu, *Analysis and Optimization of Cache-Enabled mmWave HetNets
with Integrated Access and Backhaul* (`arXiv:2201.01037v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.01037».exteriorLaplaceIntegrand`,
  `Papers.«arxiv-2201.01037».exteriorLaplaceIntegrand_eq_paper_ratio`,
  `Papers.«arxiv-2201.01037».tierExteriorShotNoiseLaplace`: radial Laplace integrand, paper ratio
  equivalence, single-tier exterior interference Laplace transform, and strict antitonicity wrt `s`
  (`tierExteriorShotNoiseLaplace_strictAntiOn_s`).
* `Papers.«arxiv-2201.01037».exteriorExclusionSet`,
  `Papers.«arxiv-2201.01037».integrableOn_exterior_interferingSignalPower`: state-dependent exterior
  interference region and `IntegrableOn` bound guaranteeing finite shot noise.
* `Papers.«arxiv-2201.01037».measurableShotNoise`,
  `Papers.«arxiv-2201.01037».measurable_measurableShotNoise`,
  `Papers.«arxiv-2201.01037».measurableShotNoise_eq_shotNoise_restrict`: measurable realization of
  restricted tier shot-noise interference across random point configurations.
* `Papers.«arxiv-2201.01037».markedPpp_tierExteriorShotNoise_laplace_eq`: exact PGFL derivation from
  `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_expNeg_ennrealShotNoise`.

## Source correspondence

* Section III-C & Appendix C (`Alter_APT1211revise.tex:662-690, 1388-1427`,
  `\label{ProUserSINRCoverageProbability}`, `\label{LoSInterferenceFromtheSBS}`): PGFL Laplace
  transform of single-tier exterior shot-noise interference.
-/

public section

namespace Papers.arxiv_2201_01037

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Exterior Shot-Noise Laplace Transform and PGFL Derivation -/

/-- Guarded radial Laplace integrand
`(s w_int G A_j u^{-α_j}) / (1 + s w_int G A_j u^{-α_j}) * P_j(u) * u` for exterior
Poisson interference, avoiding `1 / 0 = 0` totalization when `s`, `w_int`, or `G` vanishes. -/
noncomputable def exteriorLaplaceIntegrand
    (s w_int G A_j α_j β : ℝ) (j : LinkState) (u : ℝ) : ℝ :=
  let x := s * w_int * G * A_j * u ^ (-α_j)
  (x / (1 + x)) * linkStateProb β j u * u

theorem exteriorLaplaceIntegrand_def
    (s w_int G A_j α_j β : ℝ) (j : LinkState) (u : ℝ) :
    exteriorLaplaceIntegrand s w_int G A_j α_j β j u =
      ((s * w_int * G * A_j * u ^ (-α_j)) / (1 + s * w_int * G * A_j * u ^ (-α_j))) *
        linkStateProb β j u * u := by rfl

/-- Exact algebraic equivalence with the paper's `P_j(u) * u / (1 + 1 / (s w_int G A_j u^{-α_j}))`
expression whenever all factors are strictly positive. -/
theorem exteriorLaplaceIntegrand_eq_paper_ratio {s w_int G A_j α_j β u : ℝ}
    (hs : 0 < s) (hw : 0 < w_int) (hG : 0 < G) (hA : 0 < A_j) (hu : 0 < u) (j : LinkState) :
    exteriorLaplaceIntegrand s w_int G A_j α_j β j u =
      linkStateProb β j u * u / (1 + 1 / (s * w_int * G * A_j * u ^ (-α_j))) := by
  have hx : 0 < s * w_int * G * A_j * u ^ (-α_j) :=
    mul_pos (mul_pos (mul_pos (mul_pos hs hw) hG) hA) (Real.rpow_pos_of_pos hu _)
  rw [exteriorLaplaceIntegrand_def]
  field_simp [hx.ne', (by linarith : 1 + s * w_int * G * A_j * u ^ (-α_j) ≠ 0)]
  ring

theorem exteriorLaplaceIntegrand_nonneg {s w_int G A_j α_j β u : ℝ}
    (hs : 0 ≤ s) (hw : 0 ≤ w_int) (hG : 0 ≤ G) (hA : 0 ≤ A_j) (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (j : LinkState) :
    0 ≤ exteriorLaplaceIntegrand s w_int G A_j α_j β j u := by
  rw [exteriorLaplaceIntegrand_def]
  have hx : 0 ≤ s * w_int * G * A_j * u ^ (-α_j) := by positivity
  have hP := linkStateProb_nonneg hβ hu j
  positivity

private theorem exteriorLaplaceIntegrand_lt_rad {s w_int G A_j α_j β u : ℝ}
    (hs : 0 ≤ s) (hw : 0 ≤ w_int) (hG : 0 ≤ G) (hA : 0 ≤ A_j) (hβ : 0 ≤ β) (hu : 0 < u)
    (j : LinkState) :
    exteriorLaplaceIntegrand s w_int G A_j α_j β j u < linkStateProb β j u * u ∨
      linkStateProb β j u = 0 := by
  by_cases hP : linkStateProb β j u = 0
  · exact Or.inr hP
  · left
    have hP_pos : 0 < linkStateProb β j u :=
      lt_of_le_of_ne (linkStateProb_nonneg hβ hu.le j) (Ne.symm hP)
    rw [exteriorLaplaceIntegrand_def]
    have hx : 0 ≤ s * w_int * G * A_j * u ^ (-α_j) := by positivity
    have hfrac : (s * w_int * G * A_j * u ^ (-α_j)) /
        (1 + s * w_int * G * A_j * u ^ (-α_j)) < 1 :=
      (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith [mul_pos hP_pos hu]

theorem measurable_exteriorLaplaceIntegrand (s w_int G A_j α_j β : ℝ) (j : LinkState) :
    Measurable (exteriorLaplaceIntegrand s w_int G A_j α_j β j) := by
  unfold exteriorLaplaceIntegrand
  have hx : Measurable fun u : ℝ ↦ s * w_int * G * A_j * u ^ (-α_j) :=
    measurable_const.mul (measurable_id.pow_const _)
  exact ((hx.div (measurable_const.add hx)).mul (measurable_linkStateProb β j)).mul measurable_id

private theorem integrableOn_linkState_rpow_Ioi
    {α_j β R : ℝ} (hβ : 0 ≤ β) (hR : 0 < R) (j : LinkState)
    (hExp : match j with | .los => 0 < β ∨ 2 < α_j | .nlos => 2 < α_j) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-α_j) * linkStateProb β j u * u) (Ioi R) := by
  have hm : AEStronglyMeasurable (fun u : ℝ ↦ u ^ (-α_j) * linkStateProb β j u * u)
      (volume.restrict (Ioi R)) :=
    ((measurable_id.pow_const _).mul (measurable_linkStateProb β j) |>.mul
      measurable_id).aestronglyMeasurable
  cases j with
  | los =>
    rcases hExp with hβp | hα
    · refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 2 - α_j) hβp hR).mono' hm
        ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : R < u) ↦ ?_)
      have hu0 : 0 < u := hR.trans hu
      rw [linkStateProb_los, Real.norm_of_nonneg (by positivity)]
      have hexp : (-α_j) + 1 = 2 - α_j - 1 := by ring
      refine le_of_eq ?_
      calc u ^ (-α_j) * Real.exp (-β * u) * u
          = (u ^ (-α_j) * u ^ (1 : ℝ)) * Real.exp (-(β * u)) := by
            rw [Real.rpow_one, neg_mul]; ring
        _ = u ^ (2 - α_j - 1) * Real.exp (-(β * u)) := by rw [← Real.rpow_add hu0, hexp]
    · refine (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - α_j < -1) hR).mono' hm
        ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : R < u) ↦ ?_)
      have hu0 : 0 < u := hR.trans hu
      rw [linkStateProb_los, Real.norm_of_nonneg (by positivity)]
      have hpow : u ^ (-α_j) * Real.exp (-β * u) * u = u ^ (1 - α_j) * Real.exp (-β * u) := by
        calc u ^ (-α_j) * Real.exp (-β * u) * u
            = (u ^ (-α_j) * u ^ (1 : ℝ)) * Real.exp (-β * u) := by rw [Real.rpow_one]; ring
          _ = u ^ (1 - α_j) * Real.exp (-β * u) := by rw [← Real.rpow_add hu0]; ring_nf
      rw [hpow]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _)
        (Real.exp_le_one_iff.mpr (by nlinarith))
  | nlos =>
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - α_j < -1) hR).mono' hm
      ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : R < u) ↦ ?_)
    have hu0 : 0 < u := hR.trans hu
    have hP0 := linkStateProb_nonneg hβ hu0.le .nlos
    have hP1 := linkStateProb_le_one hβ hu0.le .nlos
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : u ^ (-α_j) * linkStateProb β .nlos u * u =
        u ^ (1 - α_j) * linkStateProb β .nlos u := by
      calc u ^ (-α_j) * linkStateProb β .nlos u * u
          = (u ^ (-α_j) * u ^ (1 : ℝ)) * linkStateProb β .nlos u := by rw [Real.rpow_one]; ring
        _ = u ^ (1 - α_j) * linkStateProb β .nlos u := by rw [← Real.rpow_add hu0]; ring_nf
    rw [hpow]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _) hP1

theorem integrableOn_exteriorLaplaceIntegrand
    {s w_int G A_j α_j β R : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w_int) (hG : 0 ≤ G)
    (hA : 0 ≤ A_j) (hβ : 0 ≤ β) (hR : 0 < R) (j : LinkState)
    (hExp : match j with | .los => 0 < β ∨ 2 < α_j | .nlos => 2 < α_j) :
    IntegrableOn (exteriorLaplaceIntegrand s w_int G A_j α_j β j) (Ioi R) := by
  have hbase := (integrableOn_linkState_rpow_Ioi hβ hR j hExp).const_mul (s * w_int * G * A_j)
  refine hbase.mono' (measurable_exteriorLaplaceIntegrand _ _ _ _ _ _ _).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : R < u) ↦ ?_)
  have hu0 : 0 < u := hR.trans hu
  rw [Real.norm_of_nonneg (exteriorLaplaceIntegrand_nonneg hs hw hG hA hβ hu0.le j),
    exteriorLaplaceIntegrand_def]
  have hx : 0 ≤ s * w_int * G * A_j * u ^ (-α_j) := by positivity
  have hdiv : (s * w_int * G * A_j * u ^ (-α_j)) /
      (1 + s * w_int * G * A_j * u ^ (-α_j)) ≤ s * w_int * G * A_j * u ^ (-α_j) :=
    div_le_self hx (by linarith)
  have hPu : 0 ≤ linkStateProb β j u * u := mul_nonneg (linkStateProb_nonneg hβ hu0.le j) hu0.le
  calc (s * w_int * G * A_j * u ^ (-α_j)) / (1 + s * w_int * G * A_j * u ^ (-α_j)) *
        linkStateProb β j u * u
      = ((s * w_int * G * A_j * u ^ (-α_j)) / (1 + s * w_int * G * A_j * u ^ (-α_j))) *
        (linkStateProb β j u * u) := by ring
    _ ≤ (s * w_int * G * A_j * u ^ (-α_j)) * (linkStateProb β j u * u) :=
        mul_le_mul_of_nonneg_right hdiv hPu
    _ = (s * w_int * G * A_j) * (u ^ (-α_j) * linkStateProb β j u * u) := by ring

/-- Single-tier exterior shot-noise Laplace transform factor
`∏_g exp(-2π lam_int p_g (∫_{R_L}^∞ ... + ∫_{R_NL}^∞ ...))`. -/
noncomputable def tierExteriorShotNoiseLaplace
    (lam_int β θ M m A_L α_L A_NL α_NL w_int R_L R_NL s : ℝ) : ℝ :=
  ∏ g : BeamGainPair,
    Real.exp (-2 * π * lam_int * beamGainProb θ g *
      ((∫ u in Ioi R_L,
          exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_L α_L β .los u) +
       ∫ u in Ioi R_NL,
          exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_NL α_NL β .nlos u))

theorem tierExteriorShotNoiseLaplace_def
    (lam_int β θ M m A_L α_L A_NL α_NL w_int R_L R_NL s : ℝ) :
    tierExteriorShotNoiseLaplace lam_int β θ M m A_L α_L A_NL α_NL w_int R_L R_NL s =
      ∏ g : BeamGainPair,
        Real.exp (-2 * π * lam_int * beamGainProb θ g *
          ((∫ u in Ioi R_L,
              exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_L α_L β .los u) +
           ∫ u in Ioi R_NL,
              exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_NL α_NL β .nlos u)) := by
  rfl

@[simp]
theorem tierExteriorShotNoiseLaplace_zero_lam
    (β θ M m A_L α_L A_NL α_NL w_int R_L R_NL s : ℝ) :
    tierExteriorShotNoiseLaplace 0 β θ M m A_L α_L A_NL α_NL w_int R_L R_NL s = 1 := by
  simp [tierExteriorShotNoiseLaplace_def]

@[simp]
theorem tierExteriorShotNoiseLaplace_zero_weight
    (lam_int β θ M m A_L α_L A_NL α_NL R_L R_NL s : ℝ) :
    tierExteriorShotNoiseLaplace lam_int β θ M m A_L α_L A_NL α_NL 0 R_L R_NL s = 1 := by
  simp [tierExteriorShotNoiseLaplace_def, exteriorLaplaceIntegrand_def]

theorem tierExteriorShotNoiseLaplace_pos
    (lam_int β θ M m A_L α_L A_NL α_NL w_int R_L R_NL s : ℝ) :
    0 < tierExteriorShotNoiseLaplace lam_int β θ M m A_L α_L A_NL α_NL w_int R_L R_NL s :=
  Finset.prod_pos fun _ _ ↦ Real.exp_pos _

theorem tierExteriorShotNoiseLaplace_le_one
    {lam_int β θ M m A_L α_L A_NL α_NL w_int R_L R_NL s : ℝ}
    (hlam : 0 ≤ lam_int) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 ≤ A_L) (hANL : 0 ≤ A_NL)
    (hRL : 0 ≤ R_L) (hRNL : 0 ≤ R_NL) (hw : 0 ≤ w_int) (hs : 0 ≤ s) :
    tierExteriorShotNoiseLaplace lam_int β θ M m A_L α_L A_NL α_NL w_int R_L R_NL s ≤ 1 := by
  rw [tierExteriorShotNoiseLaplace_def]
  refine Finset.prod_le_one₀ (fun _ _ ↦ (Real.exp_pos _).le) fun g _ ↦ Real.exp_le_one_iff.mpr ?_
  have hG : 0 ≤ beamGainValue M m g := by
    cases g <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
      beamGainValue_sideSide] <;> positivity
  have hp : 0 ≤ beamGainProb θ g := beamGainProb_nonneg hθ0 hθ2π g
  have hI1 : 0 ≤ ∫ u in Ioi R_L,
      exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_L α_L β .los u :=
    setIntegral_nonneg measurableSet_Ioi fun u (hu : R_L < u) ↦
      exteriorLaplaceIntegrand_nonneg hs hw hG hAL hβ (hRL.trans_lt hu).le .los
  have hI2 : 0 ≤ ∫ u in Ioi R_NL,
      exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_NL α_NL β .nlos u :=
    setIntegral_nonneg measurableSet_Ioi fun u (hu : R_NL < u) ↦
      exteriorLaplaceIntegrand_nonneg hs hw hG hANL hβ (hRNL.trans_lt hu).le .nlos
  have hnn : 0 ≤ 2 * π * lam_int * beamGainProb θ g *
      ((∫ u in Ioi R_L, exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_L α_L β .los u) +
       ∫ u in Ioi R_NL,
         exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_NL α_NL β .nlos u) := by
    positivity
  linarith

/-- Exterior exclusion set `{p | (p.2.1 = .los → R_L ≤ ‖p.1‖) ∧ (p.2.1 = .nlos → R_NL ≤ ‖p.1‖)}`,
the complement of the union of state-dependent open exclusion cylinders. -/
noncomputable def exteriorExclusionSet (R_L R_NL : ℝ) : Set MarkedBsPoint :=
  (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_L ×ˢ ({LinkState.los} ×ˢ univ) ∪
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_NL ×ˢ ({LinkState.nlos} ×ˢ univ))ᶜ

theorem measurableSet_exteriorExclusionSet (R_L R_NL : ℝ) :
    MeasurableSet (exteriorExclusionSet R_L R_NL) :=
  ((Metric.isOpen_ball.measurableSet.prod
      ((measurableSet_singleton _).prod MeasurableSet.univ)).union
    (Metric.isOpen_ball.measurableSet.prod
      ((measurableSet_singleton _).prod MeasurableSet.univ))).compl

theorem mem_exteriorExclusionSet_iff (R_L R_NL : ℝ) (p : MarkedBsPoint) :
    p ∈ exteriorExclusionSet R_L R_NL ↔
      (p.2.1 = .los → R_L ≤ ‖p.1‖) ∧ (p.2.1 = .nlos → R_NL ≤ ‖p.1‖) := by
  cases hp : p.2.1 <;> simp [exteriorExclusionSet, hp, Metric.mem_ball, dist_zero_right]

private theorem lintegral_ofReal_expMeasure_one :
    (∫⁻ h : ℝ, ENNReal.ofReal h ∂expMeasure 1) = 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hint : Integrable (fun h : ℝ ↦ h) (expMeasure 1) :=
    (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  have h1 : (∫⁻ h : ℝ, ENNReal.ofReal h ∂expMeasure 1) =
      ENNReal.ofReal (∫ h : ℝ, h ∂expMeasure 1) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ h ↦ h.le)).symm
  rw [h1, TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one, ENNReal.ofReal_one]

private theorem lintegral_one_sub_expNeg_expMeasure_one {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ h : ℝ, 1 - (ENNReal.expNeg (ENNReal.ofReal (c * h)) : ℝ≥0∞) ∂expMeasure 1) =
      ENNReal.ofReal (c / (1 + c)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hae : ∀ᵐ h : ℝ ∂expMeasure 1,
      1 - (ENNReal.expNeg (ENNReal.ofReal (c * h)) : ℝ≥0∞) =
        ENNReal.ofReal (1 - Real.exp (-c * h)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with h hh
    have hch : 0 ≤ c * h := mul_nonneg hc hh.le
    rw [← ENNReal.ofReal_toReal (ENNReal.coe_ne_top :
        (ENNReal.expNeg (ENNReal.ofReal (c * h)) : ℝ≥0∞) ≠ ⊤),
      toReal_expNeg_ofReal hch, neg_mul, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
  have hint_exp : Integrable (fun h : ℝ ↦ Real.exp (-c * h)) (expMeasure 1) := by
    rw [show (fun h : ℝ ↦ Real.exp (-c * h)) = fun h ↦ Real.exp ((-c) * h) by rfl]
    exact (TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one).mpr (by linarith)
  have hint_sub : Integrable (fun h : ℝ ↦ 1 - Real.exp (-c * h)) (expMeasure 1) :=
    (integrable_const 1).sub hint_exp
  have hmgf : (∫ h : ℝ, Real.exp (-c * h) ∂expMeasure 1) = 1 / (1 + c) := by
    have h := TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -c) zero_lt_one (by linarith)
    simpa [mgf, id] using h
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint_sub
      ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun h hh ↦
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))),
    integral_sub (integrable_const 1) hint_exp, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, mul_one, hmgf]
  congr 1; field_simp [(by linarith : 1 + c ≠ 0)]; ring

private theorem setLIntegral_radial_compl_ball_eq
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ, g ‖x‖) =
      ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi R, ENNReal.ofReal r * g r := by
  let Sdiff := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.ball 0 R
  have hdiff0 : (volume : Measure (EuclideanSpace ℝ (Fin 2))) Sdiff = 0 := by
    rw [measure_sdiff Metric.ball_subset_closedBall Metric.isOpen_ball.nullMeasurableSet (by
      rw [EuclideanSpace.volume_ball_fin_two]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top),
      EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_ball_fin_two, tsub_self]
  have hae : ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ : Set _) =ᵐ[volume]
      (Metric.ball 0 R)ᶜ := by
    have hsub : ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ : Set _) \
        (Metric.closedBall 0 R)ᶜ = Sdiff := by
      ext x; simp only [Sdiff, Set.mem_sdiff, mem_compl_iff, Metric.mem_ball, Metric.mem_closedBall,
        dist_zero_right, not_lt, not_not, and_comm]
    refine ae_eq_set.2 ⟨?_, by rw [hsub]; exact hdiff0⟩
    rw [Set.sdiff_eq_empty.mpr
      (compl_subset_compl.mpr Metric.ball_subset_closedBall), measure_empty]
  rw [← Measure.restrict_congr_set hae]
  exact setLIntegral_radial_compl_closedBall_euclideanFinTwo hg hR

private def linkVal (vL vNL : ℝ) : LinkState → ℝ
  | .los => vL
  | .nlos => vNL

private theorem linkVal_los (vL vNL : ℝ) : linkVal vL vNL .los = vL := rfl

private theorem linkVal_nlos (vL vNL : ℝ) : linkVal vL vNL .nlos = vNL := rfl

private theorem pathLossGain_eq_linkVal (A_L α_L A_NL α_NL : ℝ) (k : LinkState) (r : ℝ) :
    pathLossGain A_L α_L A_NL α_NL k r =
      linkVal A_L A_NL k * r ^ (-(linkVal α_L α_NL k)) := by
  cases k <;> simp only [pathLossGain_los, pathLossGain_nlos, linkVal_los, linkVal_nlos]

/-- `IntegrableOn` of `interferingSignalPower` on `exteriorExclusionSet R_L R_NL` under
`tierMarkedIntensity`, ensuring `tierShotNoiseInterference` is a.s. finite and non-totalized. -/
theorem integrableOn_exterior_interferingSignalPower
    (lam_int : ℝ) {β θ M m A_L α_L A_NL α_NL w_int R_L R_NL : ℝ}
    (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 ≤ A_L) (hANL : 0 ≤ A_NL) (hw : 0 ≤ w_int)
    (hRL : 0 < R_L) (hRNL : 0 < R_NL) (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL : 2 < α_NL) :
    IntegrableOn (interferingSignalPower w_int 1 M m A_L α_L A_NL α_NL)
      (exteriorExclusionSet R_L R_NL) (tierMarkedIntensity lam_int β θ) := by
  let Ext := exteriorExclusionSet R_L R_NL
  let f := interferingSignalPower w_int 1 M m A_L α_L A_NL α_NL
  have hExt : MeasurableSet Ext := measurableSet_exteriorExclusionSet R_L R_NL
  have hf_meas : Measurable f := measurable_interferingSignalPower _ _ _ _ _ _ _ _
  have : IsProbabilityMeasure (beamGainMeasure θ) := isProbabilityMeasure_beamGainMeasure hθ0 hθ2π
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hfin : (∫⁻ p in Ext, ‖f p‖ₑ ∂tierMarkedIntensity lam_int β θ) < ∞ := by
    have hnorm : (fun p : MarkedBsPoint ↦ Ext.indicator (fun q ↦ ‖f q‖ₑ) p) =
        fun p ↦ Ext.indicator (fun q ↦ ENNReal.ofReal (|f q|)) p := by
      ext p; by_cases hp : p ∈ Ext <;> simp [hp, Real.eNorm_eq_ofReal_abs]
    have hm_ind : Measurable fun p : MarkedBsPoint ↦
        Ext.indicator (fun q ↦ ENNReal.ofReal |f q|) p :=
      ((continuous_abs.measurable.comp hf_meas :
        Measurable fun q ↦ |f q|).ennreal_ofReal).indicator hExt
    rw [← lintegral_indicator hExt, hnorm, tierMarkedIntensity_def,
      Measure.lintegral_compProd hm_ind]
    have hEval (x : EuclideanSpace ℝ (Fin 2)) :
        (∫⁻ mark, Ext.indicator (fun q ↦ ENNReal.ofReal (|f q|)) (x, mark)
            ∂tierMarkKernel β θ x) =
          ∑ k : LinkState, ENNReal.ofReal (linkStateProb β k ‖x‖) *
            ∑ g : BeamGainPair, ENNReal.ofReal (beamGainProb θ g) *
              if linkVal R_L R_NL k ≤ ‖x‖ then
                ENNReal.ofReal (w_int * beamGainValue M m g * linkVal A_L A_NL k *
                  ‖x‖ ^ (-linkVal α_L α_NL k))
              else 0 := by
      have hm_mark : Measurable fun mark : LinkState × BeamGainPair × ℝ ↦
          Ext.indicator (fun q ↦ ENNReal.ofReal (|f q|)) (x, mark) :=
        ((continuous_abs.measurable.comp hf_meas :
          Measurable fun q ↦ |f q|).ennreal_ofReal.indicator hExt).comp measurable_prodMk_left
      rw [lintegral_tierMarkKernel β θ x hm_mark]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      clear hk
      refine congrArg _ (Finset.sum_congr rfl fun g hg ↦ ?_)
      clear hg
      congr 1
      by_cases hmem : linkVal R_L R_NL k ≤ ‖x‖
      · have hxExt (h : ℝ) : (x, k, g, h) ∈ Ext := by
          rw [mem_exteriorExclusionSet_iff]
          cases k with
          | los =>
            simp only [linkVal_los] at hmem
            simp only [reduceCtorEq, IsEmpty.forall_iff, and_true]
            exact fun _ ↦ hmem
          | nlos =>
            simp only [linkVal_nlos] at hmem
            simp only [reduceCtorEq, IsEmpty.forall_iff, true_and]
            exact fun _ ↦ hmem
        have hG : 0 ≤ beamGainValue M m g := by
          cases g <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
            beamGainValue_sideSide] <;> positivity
        have hA : 0 ≤ linkVal A_L A_NL k := by
          cases k <;> simp only [linkVal_los, linkVal_nlos] <;> assumption
        have h_ae : (fun h : ℝ ↦ Ext.indicator (fun q ↦ ENNReal.ofReal (|f q|)) (x, k, g, h)) =ᵐ[
            expMeasure 1] fun h ↦
              ENNReal.ofReal (w_int * beamGainValue M m g * linkVal A_L A_NL k *
                ‖x‖ ^ (-linkVal α_L α_NL k)) * ENNReal.ofReal h := by
          filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with h hh
          rw [indicator_of_mem (hxExt h)]
          simp only [f, interferingSignalPower_def, mul_one, pathLossGain_eq_linkVal]
          have hnn : 0 ≤ w_int * beamGainValue M m g * h *
              (linkVal A_L A_NL k * ‖x‖ ^ (-linkVal α_L α_NL k)) := by positivity
          rw [abs_of_nonneg hnn, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        have hm_exp : Measurable fun h : ℝ ↦ ENNReal.ofReal h := measurable_id.ennreal_ofReal
        simp only [hmem, ↓reduceIte]
        rw [lintegral_congr_ae h_ae, lintegral_const_mul _ hm_exp,
          lintegral_ofReal_expMeasure_one, mul_one]
      · have hxNExt (h : ℝ) : (x, k, g, h) ∉ Ext := by
          intro hm
          rw [mem_exteriorExclusionSet_iff] at hm
          cases k with
          | los => simp only [linkVal_los] at hmem; exact hmem (hm.1 rfl)
          | nlos => simp only [linkVal_nlos] at hmem; exact hmem (hm.2 rfl)
        simp only [hmem, ↓reduceIte, indicator_of_notMem (hxNExt _), lintegral_zero]
    simp_rw [hEval]
    have htermMeas (k : LinkState) (g : BeamGainPair) :
        Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (linkStateProb β k ‖x‖) *
            (ENNReal.ofReal (beamGainProb θ g) *
              if linkVal R_L R_NL k ≤ ‖x‖ then
                ENNReal.ofReal (w_int * beamGainValue M m g * linkVal A_L A_NL k *
                  ‖x‖ ^ (-linkVal α_L α_NL k))
              else 0) :=
      ((measurable_linkStateProb β k).comp measurable_norm).ennreal_ofReal.mul
        (measurable_const.mul (Measurable.ite (measurableSet_le measurable_const measurable_norm)
          ((measurable_const.mul (measurable_norm.pow_const _)).ennreal_ofReal) measurable_const))
    have hsum_top : (∫⁻ x : EuclideanSpace ℝ (Fin 2), ∑ k : LinkState,
          ENNReal.ofReal (linkStateProb β k ‖x‖) * ∑ g : BeamGainPair,
            ENNReal.ofReal (beamGainProb θ g) *
              if linkVal R_L R_NL k ≤ ‖x‖ then
                ENNReal.ofReal (w_int * beamGainValue M m g * linkVal A_L A_NL k *
                  ‖x‖ ^ (-linkVal α_L α_NL k))
              else 0 ∂planarPppIntensity lam_int) < ∞ := by
      simp_rw [Finset.mul_sum]
      rw [planarPppIntensity_def, lintegral_smul_measure, smul_eq_mul,
        lintegral_finsetSum _ fun k _ ↦ Finset.measurable_sum _ fun g _ ↦ htermMeas k g]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun k hk ↦ ?_)
      clear hk
      rw [lintegral_finsetSum _ fun g _ ↦ htermMeas k g]
      refine ENNReal.sum_lt_top.mpr fun g hg ↦ ?_
      clear hg
      let R_k := linkVal R_L R_NL k
      let A_k := linkVal A_L A_NL k
      let α_k := linkVal α_L α_NL k
      have hRk : 0 < R_k := by
        cases k <;> simp only [R_k, linkVal_los, linkVal_nlos] <;> assumption
      have hAk : 0 ≤ A_k := by
        cases k <;> simp only [A_k, linkVal_los, linkVal_nlos] <;> assumption
      have hG : 0 ≤ beamGainValue M m g := by
        cases g <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
          beamGainValue_sideSide] <;> positivity
      let radPow : ℝ → ℝ≥0∞ := fun r ↦
        ENNReal.ofReal (beamGainProb θ g * (w_int * beamGainValue M m g * A_k)) *
          ENNReal.ofReal (r ^ (-α_k) * linkStateProb β k r)
      have hradPow_m : Measurable radPow := measurable_const.mul
        ((measurable_id.pow_const _).mul (measurable_linkStateProb β k)).ennreal_ofReal
      have heq_ind : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (linkStateProb β k ‖x‖) *
            (ENNReal.ofReal (beamGainProb θ g) *
              if R_k ≤ ‖x‖ then ENNReal.ofReal (w_int * beamGainValue M m g * A_k * ‖x‖ ^ (-α_k))
              else 0)) =
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_k)ᶜ.indicator (fun x ↦ radPow ‖x‖) := by
        ext x; by_cases hx : x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_k)ᶜ
        · have hxR : R_k ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
          have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
          have hP0 := linkStateProb_nonneg hβ hx0 k
          have hp0 := beamGainProb_nonneg hθ0 hθ2π g
          rw [indicator_of_mem hx]
          simp only [hxR, ↓reduceIte, radPow]
          rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul hP0,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        · have hxR : ¬ R_k ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
          rw [indicator_of_notMem hx]
          simp only [hxR, ↓reduceIte, mul_zero]
      rw [heq_ind, lintegral_indicator Metric.isOpen_ball.measurableSet.compl,
        setLIntegral_radial_compl_ball_eq hradPow_m hRk.le]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      dsimp only [radPow]
      have hm_rad_fin : Measurable fun r : ℝ ↦
          ENNReal.ofReal (r ^ (-α_k) * linkStateProb β k r * r) :=
        (((measurable_id.pow_const _).mul (measurable_linkStateProb β k)).mul
          measurable_id).ennreal_ofReal
      have hconst : (∫⁻ r in Ioi R_k, ENNReal.ofReal r *
          (ENNReal.ofReal (beamGainProb θ g * (w_int * beamGainValue M m g * A_k)) *
            ENNReal.ofReal (r ^ (-α_k) * linkStateProb β k r))) =
          ENNReal.ofReal (beamGainProb θ g * (w_int * beamGainValue M m g * A_k)) *
            ∫⁻ r in Ioi R_k, ENNReal.ofReal (r ^ (-α_k) * linkStateProb β k r * r) := by
        rw [← lintegral_const_mul _ hm_rad_fin]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : R_k < r) ↦ ?_
        have hr0 : 0 < r := hRk.trans hr
        have hP0 := linkStateProb_nonneg hβ hr0.le k
        rw [mul_left_comm, ← ENNReal.ofReal_mul hr0.le]
        congr 2; ring
      rw [hconst]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have hint_rad : IntegrableOn (fun r : ℝ ↦ r ^ (-α_k) * linkStateProb β k r * r) (Ioi R_k) :=
        integrableOn_linkState_rpow_Ioi hβ hRk k (by cases k <;> assumption)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_rad
        ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : R_k < r) ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (hRk.trans hr).le _)
            (linkStateProb_nonneg hβ (hRk.trans hr).le k)) (hRk.trans hr).le)]
      exact ENNReal.ofReal_lt_top
    exact hsum_top
  exact ⟨hf_meas.aestronglyMeasurable.restrict, hfin⟩

/-- Measurable realization of restricted tier shot noise across countable spanning sets `S`,
agreeing with `tierShotNoiseInterference` whenever the measure is finite on each `S n` and assigns
zero mass to nonpositive Rayleigh fadings. -/
noncomputable def measurableShotNoise (P_tr B M m A_L α_L A_NL α_NL : ℝ)
    (S : ℕ → Set MarkedBsPoint) (E : Set MarkedBsPoint) (μ : Measure MarkedBsPoint) : ℝ :=
  (⨆ n : ℕ, {ν : Measure MarkedBsPoint | ν (S n) < ∞}.indicator
    (fun ν ↦ ∫⁻ p in S n, E.indicator (fun q ↦
      ENNReal.ofReal (interferingSignalPower P_tr B M m A_L α_L A_NL α_NL q)) p ∂ν) μ).toReal

theorem measurable_measurableShotNoise (P_tr B M m A_L α_L A_NL α_NL : ℝ)
    (S : ℕ → Set MarkedBsPoint) (hS : ∀ n, MeasurableSet (S n))
    {E : Set MarkedBsPoint} (hE : MeasurableSet E) :
    Measurable (measurableShotNoise P_tr B M m A_L α_L A_NL α_NL S E) := by
  have hg : Measurable fun q : Unit × MarkedBsPoint × Measure MarkedBsPoint ↦
      E.indicator (fun x ↦ ENNReal.ofReal (interferingSignalPower P_tr B M m A_L α_L A_NL α_NL x))
        q.2.1 :=
    (((measurable_interferingSignalPower _ _ _ _ _ _ _ _).ennreal_ofReal.indicator hE).comp
      (measurable_fst.comp measurable_snd))
  refine Measurable.ennreal_toReal (Measurable.iSup fun n ↦ ?_)
  exact (Measure.measurable_indicator_lt_top_setLIntegral_param (hS n) hg).comp
    ((measurable_const (a := ())).prodMk measurable_id)

theorem measurableShotNoise_eq_shotNoise_restrict
    {P_tr B M m A_L α_L A_NL α_NL : ℝ} (hPtr : 0 ≤ P_tr) (hB : 0 ≤ B) (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hAL : 0 ≤ A_L) (hANL : 0 ≤ A_NL)
    {S : ℕ → Set MarkedBsPoint} (hS : ∀ n, MeasurableSet (S n))
    (hScover : ⋃ n, S n = univ) (hSmono : Monotone S)
    {E : Set MarkedBsPoint} (hE : MeasurableSet E) {μ : Measure MarkedBsPoint}
    (hfin : ∀ n, μ (S n) < ∞) (hpos : μ {q : MarkedBsPoint | q.2.2.2 ≤ 0} = 0) :
    measurableShotNoise P_tr B M m A_L α_L A_NL α_NL S E μ =
      tierShotNoiseInterference (fun _ : Unit ↦ μ.restrict E)
        P_tr B M m A_L α_L A_NL α_NL () := by
  let f := interferingSignalPower P_tr B M m A_L α_L A_NL α_NL
  have hf_meas : Measurable f := measurable_interferingSignalPower _ _ _ _ _ _ _ _
  have h1 (n : ℕ) : {ν : Measure MarkedBsPoint | ν (S n) < ∞}.indicator
      (fun ν ↦ ∫⁻ p in S n, E.indicator (fun q ↦ ENNReal.ofReal (f q)) p ∂ν) μ =
      ∫⁻ p, (S n).indicator (E.indicator fun q ↦ ENNReal.ofReal (f q)) p ∂μ := by
    rw [indicator_of_mem (hfin n), lintegral_indicator (hS n)]
  have hm (n : ℕ) : Measurable ((S n).indicator (E.indicator fun q ↦ ENNReal.ofReal (f q))) :=
    ((hf_meas.ennreal_ofReal.indicator hE).indicator (hS n))
  have hmono : Monotone fun n p ↦
      (S n).indicator (E.indicator fun q ↦ ENNReal.ofReal (f q)) p := fun a b hab p ↦ by
    dsimp only
    by_cases hp : p ∈ S a
    · rw [indicator_of_mem hp, indicator_of_mem (hSmono hab hp)]
    · rw [indicator_of_notMem hp]; exact bot_le
  have hsup : (⨆ n : ℕ, {ν : Measure MarkedBsPoint | ν (S n) < ∞}.indicator
        (fun ν ↦ ∫⁻ p in S n, E.indicator (fun q ↦ ENNReal.ofReal (f q)) p ∂ν) μ) =
      ∫⁻ p in E, ENNReal.ofReal (f p) ∂μ := by
    simp_rw [h1]
    rw [← lintegral_iSup hm hmono, ← lintegral_indicator hE]
    refine lintegral_congr fun p ↦ ?_
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (by rw [hScover]; trivial : p ∈ _)
    exact le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ p)
      (le_iSup_of_le n₀ (by rw [indicator_of_mem hn₀]))
  rw [measurableShotNoise, hsup, tierShotNoiseInterference_def, ProbabilityTheory.shotNoise_def]
  have hae_nn : 0 ≤ᵐ[μ.restrict E] f := by
    rw [EventuallyLE, ae_iff]
    refine measure_mono_null (t := {q : MarkedBsPoint | q.2.2.2 ≤ 0}) ?_ ?_
    · intro q hq
      change ¬ (0 ≤ f q) at hq
      rcases le_or_gt q.2.2.2 0 with hq0 | hq0
      · exact hq0
      · exfalso
        have hG : 0 ≤ beamGainValue M m q.2.2.1 := by
          cases q.2.2.1 <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
            beamGainValue_sideSide] <;> positivity
        have hpl : 0 ≤ pathLossGain A_L α_L A_NL α_NL q.2.1 ‖q.1‖ := by
          cases q.2.1 <;> simp only [pathLossGain_los, pathLossGain_nlos] <;> positivity
        exact hq (by simp only [f, interferingSignalPower_def]; positivity)
    · exact le_antisymm ((Measure.restrict_apply_le _ _).trans hpos.le) bot_le
  by_cases hInt : Integrable f (μ.restrict E)
  · exact (ofReal_integral_eq_lintegral_ofReal hInt hae_nn).symm ▸ by rw [ENNReal.toReal_ofReal
      (integral_nonneg_of_ae hae_nn)]
  · rw [integral_undef hInt]
    have htop : (∫⁻ p in E, ENNReal.ofReal (f p) ∂μ) = ⊤ := by
      by_contra hne
      have hfin_int : (∫⁻ p in E, ‖f p‖ₑ ∂μ) < ∞ := by
        have hcongr : (fun p : MarkedBsPoint ↦ ‖f p‖ₑ) =ᵐ[μ.restrict E]
            fun p ↦ ENNReal.ofReal (f p) :=
          hae_nn.mono fun p hp ↦ by
            dsimp only at hp ⊢
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hp]
        rw [lintegral_congr_ae hcongr]; exact lt_top_iff_ne_top.mpr hne
      exact hInt ⟨hf_meas.aestronglyMeasurable.restrict, hfin_int⟩
    rw [htop, ENNReal.toReal_top]

theorem tierMarkedIntensity_fading_nonpos_null (lam β θ : ℝ) :
    tierMarkedIntensity lam β θ {q : MarkedBsPoint | q.2.2.2 ≤ 0} = 0 := by
  let Z : Set MarkedBsPoint := {q : MarkedBsPoint | q.2.2.2 ≤ 0}
  have hZ : MeasurableSet Z := measurableSet_le
    (measurable_snd.comp (measurable_snd.comp measurable_snd)) measurable_const
  rw [tierMarkedIntensity_def, Measure.compProd_apply hZ]
  have hmark (x : EuclideanSpace ℝ (Fin 2)) :
      tierMarkKernel β θ x (Prod.mk x ⁻¹' Z) = 0 := by
    have hm : Measurable (fun m : LinkState × BeamGainPair × ℝ ↦
        (Prod.mk x ⁻¹' Z).indicator (1 : (LinkState × BeamGainPair × ℝ) → ℝ≥0∞) m) :=
      measurable_one.indicator (measurable_prodMk_left hZ)
    rw [← lintegral_indicator_one (measurable_prodMk_left hZ), lintegral_tierMarkKernel β θ x hm]
    refine Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g _ ↦
      mul_eq_zero_of_right _ ?_)
    have h0 : (∫⁻ h : ℝ, (Prod.mk x ⁻¹' Z).indicator
        (1 : (LinkState × BeamGainPair × ℝ) → ℝ≥0∞) (k, g, h) ∂expMeasure 1) =
        expMeasure 1 (Iic (0 : ℝ)) := by
      rw [← lintegral_indicator_one measurableSet_Iic]
      refine lintegral_congr fun h ↦ ?_
      by_cases hh : h ≤ 0 <;> simp [Z, hh]
    have hIic : Iic (0 : ℝ) = {a : ℝ | ¬ 0 < a} := by ext a; simp [not_lt]
    rw [h0, hIic, ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1)]
  simp_rw [hmark, lintegral_zero]

/-- Exact PGFL derivation of `tierExteriorShotNoiseLaplace` for a marked tier Poisson point
process restricted to `exteriorExclusionSet R_L R_NL`. -/
theorem markedPpp_tierExteriorShotNoise_laplace_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M_int : Ω → Measure MarkedBsPoint}
    {lam_int β θ M m A_L α_L A_NL α_NL w_int R_L R_NL s : ℝ}
    (hMint : TauCeti.Probability.IsPoissonRandomMeasure P M_int
      (tierMarkedIntensity lam_int β θ))
    (hlam : 0 ≤ lam_int) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 ≤ A_L) (hANL : 0 ≤ A_NL) (hw : 0 ≤ w_int)
    (hRL : 0 < R_L) (hRNL : 0 < R_NL) (hs : 0 ≤ s)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL : 2 < α_NL) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-s *
        tierShotNoiseInterference (fun ω' ↦ (M_int ω').restrict (exteriorExclusionSet R_L R_NL))
          w_int 1 M m A_L α_L A_NL α_NL ω)) ∂P) =
      ENNReal.ofReal
        (tierExteriorShotNoiseLaplace lam_int β θ M m A_L α_L A_NL α_NL w_int R_L R_NL s) := by
  let Ext := exteriorExclusionSet R_L R_NL
  have hExt : MeasurableSet Ext := measurableSet_exteriorExclusionSet R_L R_NL
  let f := interferingSignalPower w_int 1 M m A_L α_L A_NL α_NL
  have hf_meas : Measurable f := measurable_interferingSignalPower _ _ _ _ _ _ _ _
  have hMext := hMint.restrict hExt
  have hint := integrableOn_exterior_interferingSignalPower lam_int hβ hθ0 hθ2π hM hm hAL hANL hw
    hRL hRNL hαL_exp hαNL (α_L := α_L) (α_NL := α_NL)
  have hae_int : ∀ᵐ ω ∂P, Integrable f ((M_int ω).restrict Ext) :=
    hMext.ae_integrable hf_meas hint
  let Z : Set MarkedBsPoint := {q : MarkedBsPoint | q.2.2.2 ≤ 0}
  have hZ : MeasurableSet Z := measurableSet_le
    (measurable_snd.comp (measurable_snd.comp measurable_snd)) measurable_const
  have hae_pos : ∀ᵐ ω ∂P, M_int ω Z = 0 := by
    have h0 : (∫⁻ ω, M_int ω Z ∂P) = 0 := by
      rw [← lintegral_congr fun ω ↦ lintegral_indicator_one hZ,
        hMint.lintegral_lintegral_eq (measurable_one.indicator hZ),
        lintegral_indicator_one hZ, tierMarkedIntensity_fading_nonpos_null]
    exact lintegral_eq_zero_iff ((Measure.measurable_coe hZ).comp hMint.measurable) |>.mp h0
  have hae_lhs : (fun ω ↦ ENNReal.ofReal (Real.exp (-s *
        tierShotNoiseInterference (fun ω' ↦ (M_int ω').restrict Ext)
          w_int 1 M m A_L α_L A_NL α_NL ω))) =ᵐ[P] fun ω ↦
      (ENNReal.expNeg (ENNReal.ofReal s * ProbabilityTheory.ennrealShotNoise
        (fun ω' ↦ (M_int ω').restrict Ext)
        (fun p (_ : Unit) ↦ ENNReal.ofReal (f p)) ω ()) : ℝ≥0∞) := by
    filter_upwards [hae_int, hae_pos] with ω hIω hZω
    have hnn : 0 ≤ᵐ[(M_int ω).restrict Ext] f := by
      rw [EventuallyLE, ae_iff]
      refine measure_mono_null (t := Z) (fun q hq ↦ ?_) ?_
      · change ¬ (0 ≤ f q) at hq
        rcases le_or_gt q.2.2.2 0 with hq0 | hq0
        · exact hq0
        · exfalso
          have hG : 0 ≤ beamGainValue M m q.2.2.1 := by
            cases q.2.2.1 <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
              beamGainValue_sideSide] <;> positivity
          have hpl : 0 ≤ pathLossGain A_L α_L A_NL α_NL q.2.1 ‖q.1‖ := by
            cases q.2.1 <;> simp only [pathLossGain_los, pathLossGain_nlos] <;> positivity
          exact hq (by simp only [f, interferingSignalPower_def]; positivity)
      · exact le_antisymm ((Measure.restrict_apply_le _ _).trans hZω.le) bot_le
    have hshot : ENNReal.ofReal (tierShotNoiseInterference
        (fun ω' ↦ (M_int ω').restrict Ext) w_int 1 M m A_L α_L A_NL α_NL ω) =
        ProbabilityTheory.ennrealShotNoise (fun ω' ↦ (M_int ω').restrict Ext)
          (fun p (_ : Unit) ↦ ENNReal.ofReal (f p)) ω () := by
      rw [tierShotNoiseInterference_def, ProbabilityTheory.shotNoise_def,
        ProbabilityTheory.ennrealShotNoise_def,
        ofReal_integral_eq_lintegral_ofReal hIω hnn]
    have hI_nn : 0 ≤ tierShotNoiseInterference (fun ω' ↦ (M_int ω').restrict Ext)
        w_int 1 M m A_L α_L A_NL α_NL ω := by
      rw [tierShotNoiseInterference_def, ProbabilityTheory.shotNoise_def]
      exact integral_nonneg_of_ae hnn
    rw [← hshot, ← ENNReal.ofReal_mul hs,
      ← ENNReal.ofReal_toReal (ENNReal.coe_ne_top :
        (ENNReal.expNeg (ENNReal.ofReal (s * _)) : ℝ≥0∞) ≠ ⊤),
      toReal_expNeg_ofReal (mul_nonneg hs hI_nn), neg_mul]
  rw [lintegral_congr_ae hae_lhs,
    hMext.lintegral_expNeg_ennrealShotNoise (hh := hf_meas.ennreal_ofReal) (t := ENNReal.ofReal s)]
  have hterm_nn (g : BeamGainPair) :
      0 ≤ 2 * π * lam_int * beamGainProb θ g *
        ((∫ u in Ioi R_L,
            exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_L α_L β .los u) +
         ∫ u in Ioi R_NL,
            exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_NL α_NL β .nlos u) := by
    have hG : 0 ≤ beamGainValue M m g := by
      cases g <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
        beamGainValue_sideSide] <;> positivity
    have hp0 : 0 ≤ beamGainProb θ g := beamGainProb_nonneg hθ0 hθ2π g
    have hI1 : 0 ≤ ∫ u in Ioi R_L,
        exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_L α_L β .los u :=
      setIntegral_nonneg measurableSet_Ioi fun u (hu : R_L < u) ↦
        exteriorLaplaceIntegrand_nonneg hs hw hG hAL hβ (hRL.trans hu).le .los
    have hI2 : 0 ≤ ∫ u in Ioi R_NL,
        exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_NL α_NL β .nlos u :=
      setIntegral_nonneg measurableSet_Ioi fun u (hu : R_NL < u) ↦
        exteriorLaplaceIntegrand_nonneg hs hw hG hANL hβ (hRNL.trans hu).le .nlos
    positivity
  have hIntEq : (∫⁻ p, 1 - (ENNReal.expNeg (ENNReal.ofReal s * ENNReal.ofReal (f p)) : ℝ≥0∞)
        ∂((tierMarkedIntensity lam_int β θ).restrict Ext)) =
      ENNReal.ofReal (∑ g : BeamGainPair, 2 * π * lam_int * beamGainProb θ g *
        ((∫ u in Ioi R_L,
            exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_L α_L β .los u) +
         ∫ u in Ioi R_NL,
            exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_NL α_NL β .nlos u)) := by
    have hm_lap : Measurable fun p : MarkedBsPoint ↦
        Ext.indicator (fun q ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal s *
          ENNReal.ofReal (f q)) : ℝ≥0∞)) p :=
      ((measurable_const.sub (measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp (measurable_const.mul
          hf_meas.ennreal_ofReal)))).indicator hExt)
    rw [← lintegral_indicator hExt, tierMarkedIntensity_def, Measure.lintegral_compProd hm_lap]
    have : IsProbabilityMeasure (beamGainMeasure θ) := isProbabilityMeasure_beamGainMeasure hθ0 hθ2π
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    have hMark (x : EuclideanSpace ℝ (Fin 2)) :
        (∫⁻ mark, Ext.indicator (fun q ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal s *
            ENNReal.ofReal (f q)) : ℝ≥0∞)) (x, mark) ∂tierMarkKernel β θ x) =
          ∑ k : LinkState, ENNReal.ofReal (linkStateProb β k ‖x‖) *
            ∑ g : BeamGainPair, ENNReal.ofReal (beamGainProb θ g) *
              if linkVal R_L R_NL k ≤ ‖x‖ then
                let c := s * w_int * beamGainValue M m g * linkVal A_L A_NL k *
                  ‖x‖ ^ (-linkVal α_L α_NL k)
                ENNReal.ofReal (c / (1 + c))
              else 0 := by
      have hm_mark : Measurable fun mark : LinkState × BeamGainPair × ℝ ↦
          Ext.indicator (fun q ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal s *
            ENNReal.ofReal (f q)) : ℝ≥0∞)) (x, mark) :=
        hm_lap.comp measurable_prodMk_left
      rw [lintegral_tierMarkKernel β θ x hm_mark]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      clear hk
      refine congrArg _ (Finset.sum_congr rfl fun g hg ↦ ?_)
      clear hg
      congr 1
      by_cases hmem : linkVal R_L R_NL k ≤ ‖x‖
      · have hxExt (h : ℝ) : (x, k, g, h) ∈ Ext := by
          rw [mem_exteriorExclusionSet_iff]
          cases k with
          | los =>
            simp only [linkVal_los] at hmem
            simp only [reduceCtorEq, IsEmpty.forall_iff, and_true]
            exact fun _ ↦ hmem
          | nlos =>
            simp only [linkVal_nlos] at hmem
            simp only [reduceCtorEq, IsEmpty.forall_iff, true_and]
            exact fun _ ↦ hmem
        have hG : 0 ≤ beamGainValue M m g := by
          cases g <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
            beamGainValue_sideSide] <;> positivity
        have hA : 0 ≤ linkVal A_L A_NL k := by
          cases k <;> simp only [linkVal_los, linkVal_nlos] <;> assumption
        let c := s * w_int * beamGainValue M m g * linkVal A_L A_NL k *
          ‖x‖ ^ (-linkVal α_L α_NL k)
        have hc : 0 ≤ c := by positivity
        have hcongr : (fun h : ℝ ↦ Ext.indicator (fun q ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal s *
            ENNReal.ofReal (f q)) : ℝ≥0∞)) (x, k, g, h)) =ᵐ[expMeasure 1]
            fun h ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal (c * h)) : ℝ≥0∞) := by
          filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with h hh
          rw [indicator_of_mem (hxExt h)]
          have hpl : 0 ≤ pathLossGain A_L α_L A_NL α_NL k ‖x‖ := by
            cases k <;> simp only [pathLossGain_los, pathLossGain_nlos] <;> positivity
          have hfpos : 0 ≤ f (x, k, g, h) := by
            simp only [f, interferingSignalPower_def]; positivity
          rw [← ENNReal.ofReal_mul hs]
          congr 4
          simp only [f, interferingSignalPower_def, mul_one, pathLossGain_eq_linkVal, c]
          ring
        simp only [hmem, ↓reduceIte]
        rw [lintegral_congr_ae hcongr, lintegral_one_sub_expNeg_expMeasure_one hc]
      · have hxNExt (h : ℝ) : (x, k, g, h) ∉ Ext := by
          intro hm
          rw [mem_exteriorExclusionSet_iff] at hm
          cases k with
          | los => simp only [linkVal_los] at hmem; exact hmem (hm.1 rfl)
          | nlos => simp only [linkVal_nlos] at hmem; exact hmem (hm.2 rfl)
        simp only [hmem, ↓reduceIte, indicator_of_notMem (hxNExt _), lintegral_zero]
    simp_rw [hMark, Finset.mul_sum]
    rw [planarPppIntensity_def, lintegral_smul_measure, smul_eq_mul]
    have htermX (k : LinkState) (g : BeamGainPair) :
        Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (linkStateProb β k ‖x‖) * (ENNReal.ofReal (beamGainProb θ g) *
            if linkVal R_L R_NL k ≤ ‖x‖ then
              let c := s * w_int * beamGainValue M m g * linkVal A_L A_NL k *
                ‖x‖ ^ (-linkVal α_L α_NL k)
              ENNReal.ofReal (c / (1 + c))
            else 0) := by
      have hc : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
          s * w_int * beamGainValue M m g * linkVal A_L A_NL k *
            ‖x‖ ^ (-linkVal α_L α_NL k) :=
        measurable_const.mul (measurable_norm.pow_const _)
      exact ((measurable_linkStateProb β k).comp measurable_norm).ennreal_ofReal.mul
        (measurable_const.mul (Measurable.ite (measurableSet_le measurable_const measurable_norm)
          (hc.div (measurable_const.add hc)).ennreal_ofReal measurable_const))
    have hsum_k (k : LinkState) :
        (∫⁻ x : EuclideanSpace ℝ (Fin 2), ∑ g : BeamGainPair,
            ENNReal.ofReal (linkStateProb β k ‖x‖) * (ENNReal.ofReal (beamGainProb θ g) *
              if linkVal R_L R_NL k ≤ ‖x‖ then
                let c := s * w_int * beamGainValue M m g * linkVal A_L A_NL k *
                  ‖x‖ ^ (-linkVal α_L α_NL k)
                ENNReal.ofReal (c / (1 + c))
              else 0)) =
          ∑ g : BeamGainPair, ENNReal.ofReal (2 * π * beamGainProb θ g *
            ∫ u in Ioi (linkVal R_L R_NL k),
              exteriorLaplaceIntegrand s w_int (beamGainValue M m g)
                (linkVal A_L A_NL k) (linkVal α_L α_NL k) β k u) := by
      let R_k := linkVal R_L R_NL k
      let A_k := linkVal A_L A_NL k
      let α_k := linkVal α_L α_NL k
      have hRk : 0 < R_k := by
        cases k <;> simp only [R_k, linkVal_los, linkVal_nlos] <;> assumption
      have hAk : 0 ≤ A_k := by
        cases k <;> simp only [A_k, linkVal_los, linkVal_nlos] <;> assumption
      rw [lintegral_finsetSum _ fun g _ ↦ htermX k g]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hG : 0 ≤ beamGainValue M m g := by
        cases g <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
          beamGainValue_sideSide] <;> positivity
      have hp0 : 0 ≤ beamGainProb θ g := beamGainProb_nonneg hθ0 hθ2π g
      let radLap : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (beamGainProb θ g) *
        ENNReal.ofReal (linkStateProb β k r *
          ((s * w_int * beamGainValue M m g * A_k * r ^ (-α_k)) /
            (1 + s * w_int * beamGainValue M m g * A_k * r ^ (-α_k))))
      have hradLap_m : Measurable radLap := by
        have hc : Measurable fun r : ℝ ↦
            s * w_int * beamGainValue M m g * A_k * r ^ (-α_k) :=
          measurable_const.mul (measurable_id.pow_const _)
        exact measurable_const.mul ((measurable_linkStateProb β k).mul
          (hc.div (measurable_const.add hc))).ennreal_ofReal
      have hm_r : Measurable fun r : ℝ ↦ ENNReal.ofReal r * radLap r :=
        measurable_id.ennreal_ofReal.mul hradLap_m
      have heq_ind : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (linkStateProb β k ‖x‖) * (ENNReal.ofReal (beamGainProb θ g) *
            if R_k ≤ ‖x‖ then
              let c := s * w_int * beamGainValue M m g * A_k * ‖x‖ ^ (-α_k)
              ENNReal.ofReal (c / (1 + c))
            else 0)) =
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_k)ᶜ.indicator (fun x ↦ radLap ‖x‖) := by
        ext x; by_cases hx : x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_k)ᶜ
        · have hxR : R_k ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
          have hP0 := linkStateProb_nonneg hβ (norm_nonneg x) k
          have hxc : 0 ≤ s * w_int * beamGainValue M m g * A_k * ‖x‖ ^ (-α_k) := by positivity
          rw [indicator_of_mem hx]
          simp only [hxR, ↓reduceIte, radLap]
          rw [mul_left_comm, ← ENNReal.ofReal_mul hP0]
        · have hxR : ¬ R_k ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
          rw [indicator_of_notMem hx]
          simp only [hxR, ↓reduceIte, mul_zero]
      rw [heq_ind, lintegral_indicator Metric.isOpen_ball.measurableSet.compl,
        setLIntegral_radial_compl_ball_eq hradLap_m hRk.le, ← lintegral_const_mul _ hm_r]
      dsimp only [radLap]
      have hpull : (∫⁻ r in Ioi R_k, ENNReal.ofReal (2 * π) * (ENNReal.ofReal r *
          (ENNReal.ofReal (beamGainProb θ g) * ENNReal.ofReal (linkStateProb β k r *
            ((s * w_int * beamGainValue M m g * A_k * r ^ (-α_k)) /
              (1 + s * w_int * beamGainValue M m g * A_k * r ^ (-α_k))))))) =
          ENNReal.ofReal (2 * π * beamGainProb θ g) * ∫⁻ r in Ioi R_k,
            ENNReal.ofReal
              (exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_k α_k β k r) := by
        rw [← lintegral_const_mul _
          (measurable_exteriorLaplaceIntegrand _ _ _ _ _ _ _).ennreal_ofReal]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : R_k < r) ↦ ?_
        have hr0 : 0 < r := hRk.trans hr
        have hP0 := linkStateProb_nonneg hβ hr0.le k
        have hxc : 0 ≤ s * w_int * beamGainValue M m g * A_k * r ^ (-α_k) := by positivity
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [exteriorLaplaceIntegrand_def]; ring
      have hint_k : IntegrableOn
          (exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_k α_k β k) (Ioi R_k) :=
        integrableOn_exteriorLaplaceIntegrand hs hw hG hAk hβ hRk k
          (by cases k <;> assumption)
      rw [hpull, ← ofReal_integral_eq_lintegral_ofReal hint_k
        ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : R_k < r) ↦
          exteriorLaplaceIntegrand_nonneg hs hw hG hAk hβ (hRk.trans hr).le k),
        ← ENNReal.ofReal_mul (by positivity)]
    have hsumL : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
    have hsum_fin : (∫⁻ x : EuclideanSpace ℝ (Fin 2), ∑ k : LinkState, ∑ g : BeamGainPair,
        ENNReal.ofReal (linkStateProb β k ‖x‖) * (ENNReal.ofReal (beamGainProb θ g) *
          if linkVal R_L R_NL k ≤ ‖x‖ then
            let c := s * w_int * beamGainValue M m g * linkVal A_L A_NL k *
              ‖x‖ ^ (-linkVal α_L α_NL k)
            ENNReal.ofReal (c / (1 + c))
          else 0)) =
        ∑ k : LinkState, ∑ g : BeamGainPair, ENNReal.ofReal (2 * π * beamGainProb θ g *
          ∫ u in Ioi (linkVal R_L R_NL k),
            exteriorLaplaceIntegrand s w_int (beamGainValue M m g)
              (linkVal A_L A_NL k) (linkVal α_L α_NL k) β k u) := by
      rw [lintegral_finsetSum _ fun k _ ↦ Finset.measurable_sum _ fun g _ ↦ htermX k g]
      exact Finset.sum_congr rfl fun k _ ↦ hsum_k k
    rw [hsum_fin, hsumL, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [linkVal_los, linkVal_nlos]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    have hterm_eq (g : BeamGainPair) :
        ENNReal.ofReal lam_int *
          (ENNReal.ofReal (2 * π * beamGainProb θ g *
            ∫ u in Ioi R_L,
              exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_L α_L β .los u) +
           ENNReal.ofReal (2 * π * beamGainProb θ g *
            ∫ u in Ioi R_NL,
              exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_NL α_NL β .nlos u)) =
        ENNReal.ofReal (2 * π * lam_int * beamGainProb θ g *
          ((∫ u in Ioi R_L,
              exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_L α_L β .los u) +
           ∫ u in Ioi R_NL,
              exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_NL α_NL β .nlos u)) := by
      have hG : 0 ≤ beamGainValue M m g := by
        cases g <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
          beamGainValue_sideSide] <;> positivity
      have hp0 : 0 ≤ beamGainProb θ g := beamGainProb_nonneg hθ0 hθ2π g
      have hI1 : 0 ≤ ∫ u in Ioi R_L,
          exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_L α_L β .los u :=
        setIntegral_nonneg measurableSet_Ioi fun u (hu : R_L < u) ↦
          exteriorLaplaceIntegrand_nonneg hs hw hG hAL hβ (hRL.trans hu).le .los
      have hI2 : 0 ≤ ∫ u in Ioi R_NL,
          exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_NL α_NL β .nlos u :=
        setIntegral_nonneg measurableSet_Ioi fun u (hu : R_NL < u) ↦
          exteriorLaplaceIntegrand_nonneg hs hw hG hANL hβ (hRNL.trans hu).le .nlos
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hlam]
      congr 1; ring
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ ↦ hterm_nn g)]
  rw [hIntEq,
    ← ENNReal.ofReal_toReal (ENNReal.coe_ne_top : (ENNReal.expNeg (ENNReal.ofReal _) : ℝ≥0∞) ≠ ⊤),
    toReal_expNeg_ofReal (Finset.sum_nonneg fun g _ ↦ hterm_nn g)]
  congr 1
  rw [tierExteriorShotNoiseLaplace_def, ← Real.exp_sum, ← Finset.sum_neg_distrib]
  exact congrArg Real.exp (Finset.sum_congr rfl fun g _ ↦ by ring)

/-- Monotonicity of `exteriorLaplaceIntegrand` wrt Laplace variable `s ≥ 0`. -/
theorem exteriorLaplaceIntegrand_monoOn_s
    {w_int G A_j α_j β u : ℝ}
    (hw : 0 ≤ w_int) (hG : 0 ≤ G) (hA : 0 ≤ A_j) (hβ : 0 ≤ β) (hu : 0 ≤ u) (j : LinkState) :
    MonotoneOn (fun s ↦ exteriorLaplaceIntegrand s w_int G A_j α_j β j u) (Ici 0) := by
  intro s₁ hs₁ s₂ _ hle
  dsimp only
  simp only [exteriorLaplaceIntegrand_def]
  have hs1 : 0 ≤ s₁ := hs₁
  have hs2 : 0 ≤ s₂ := hs1.trans hle
  have hK : 0 ≤ w_int * G * A_j * u ^ (-α_j) :=
    mul_nonneg (mul_nonneg (mul_nonneg hw hG) hA) (Real.rpow_nonneg hu _)
  have hx1 : 0 ≤ s₁ * w_int * G * A_j * u ^ (-α_j) := by positivity
  have hx2 : 0 ≤ s₂ * w_int * G * A_j * u ^ (-α_j) := by positivity
  have hle_x : s₁ * w_int * G * A_j * u ^ (-α_j) ≤ s₂ * w_int * G * A_j * u ^ (-α_j) := by
    nlinarith
  have hfrac : (s₁ * w_int * G * A_j * u ^ (-α_j)) /
        (1 + s₁ * w_int * G * A_j * u ^ (-α_j)) ≤
      (s₂ * w_int * G * A_j * u ^ (-α_j)) /
        (1 + s₂ * w_int * G * A_j * u ^ (-α_j)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfrac (linkStateProb_nonneg hβ hu j)) hu

/-- Strict monotonicity of `exteriorLaplaceIntegrand` wrt Laplace variable `s ≥ 0` on `u > 0`
(always for LOS, and for NLOS when `0 < β`). -/
theorem exteriorLaplaceIntegrand_strictMonoOn_s
    {w_int G A_j α_j β u : ℝ}
    (hw : 0 < w_int) (hG : 0 < G) (hA : 0 < A_j) (hu : 0 < u) (j : LinkState)
    (hj : j = .los ∨ 0 < β) :
    StrictMonoOn (fun s ↦ exteriorLaplaceIntegrand s w_int G A_j α_j β j u) (Ici 0) := by
  intro s₁ hs₁ s₂ _ hlt
  dsimp only
  simp only [exteriorLaplaceIntegrand_def]
  have hs1 : 0 ≤ s₁ := hs₁
  have hs2 : 0 ≤ s₂ := hs1.trans hlt.le
  have hK : 0 < w_int * G * A_j * u ^ (-α_j) :=
    mul_pos (mul_pos (mul_pos hw hG) hA) (Real.rpow_pos_of_pos hu _)
  have hx1 : 0 ≤ s₁ * w_int * G * A_j * u ^ (-α_j) := by positivity
  have hx2 : 0 ≤ s₂ * w_int * G * A_j * u ^ (-α_j) := by positivity
  have hlt_x : s₁ * w_int * G * A_j * u ^ (-α_j) < s₂ * w_int * G * A_j * u ^ (-α_j) := by
    nlinarith
  have hfrac : (s₁ * w_int * G * A_j * u ^ (-α_j)) /
        (1 + s₁ * w_int * G * A_j * u ^ (-α_j)) <
      (s₂ * w_int * G * A_j * u ^ (-α_j)) /
        (1 + s₂ * w_int * G * A_j * u ^ (-α_j)) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hP : 0 < linkStateProb β j u := by
    cases j with
    | los => simp only [linkStateProb_los]; exact Real.exp_pos _
    | nlos =>
      rcases hj with h | hβp
      · cases h
      · simp only [linkStateProb_nlos, sub_pos, Real.exp_lt_one_iff]; nlinarith
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hfrac hP) hu

/-- Strict antitonicity of `tierExteriorShotNoiseLaplace` wrt Laplace argument `s ≥ 0`. -/
theorem tierExteriorShotNoiseLaplace_strictAntiOn_s
    {lam_int β θ M m A_L α_L A_NL α_NL w_int R_L R_NL : ℝ}
    (hlam : 0 < lam_int) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 < M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hANL : 0 ≤ A_NL) (hw : 0 < w_int)
    (hRL : 0 < R_L) (hRNL : 0 < R_NL) (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL : 2 < α_NL)
    (hmθ : 0 < m ∨ 0 < θ) :
    StrictAntiOn (tierExteriorShotNoiseLaplace lam_int β θ M m A_L α_L A_NL α_NL w_int R_L R_NL)
      (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hs1 : 0 ≤ s₁ := hs₁
  have hs2 : 0 ≤ s₂ := hs₂
  obtain ⟨g₀, hp_g₀, hG_g₀⟩ :
      ∃ g₀ : BeamGainPair, 0 < beamGainProb θ g₀ ∧ 0 < beamGainValue M m g₀ := by
    rcases hmθ with hm_pos | hθ_pos
    · have hex : ∃ g₀ : BeamGainPair, 0 < beamGainProb θ g₀ := by
        by_contra hall
        push Not at hall
        have hsum0 : (∑ g : BeamGainPair, beamGainProb θ g) ≤ 0 :=
          Finset.sum_nonpos fun g _ ↦ hall g
        linarith [sum_beamGainProb θ]
      rcases hex with ⟨g₀, hg₀⟩
      exact ⟨g₀, hg₀, beamGainValue_pos hM hm_pos g₀⟩
    · refine ⟨.mainMain, ?_, ?_⟩
      · simp only [beamGainProb_mainMain]; positivity
      · simp only [beamGainValue_mainMain]; exact mul_pos hM hM
  let term (s : ℝ) (g : BeamGainPair) : ℝ :=
    Real.exp (-2 * π * lam_int * beamGainProb θ g *
      ((∫ u in Ioi R_L,
          exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_L α_L β .los u) +
       ∫ u in Ioi R_NL,
          exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_NL α_NL β .nlos u))
  have hle_term (g : BeamGainPair) : term s₂ g ≤ term s₁ g := by
    have hG : 0 ≤ beamGainValue M m g := by
      cases g <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
        beamGainValue_sideSide] <;> positivity
    have hp : 0 ≤ beamGainProb θ g := beamGainProb_nonneg hθ0 hθ2π g
    have hI1 :
        (∫ u in Ioi R_L,
          exteriorLaplaceIntegrand s₁ w_int (beamGainValue M m g) A_L α_L β .los u) ≤
        ∫ u in Ioi R_L,
          exteriorLaplaceIntegrand s₂ w_int (beamGainValue M m g) A_L α_L β .los u :=
      setIntegral_mono_on
        (integrableOn_exteriorLaplaceIntegrand hs1 hw.le hG hAL.le hβ hRL .los hαL_exp)
        (integrableOn_exteriorLaplaceIntegrand hs2 hw.le hG hAL.le hβ hRL .los hαL_exp)
        measurableSet_Ioi fun u hu ↦
          exteriorLaplaceIntegrand_monoOn_s hw.le hG hAL.le hβ (hRL.trans hu.out).le .los
            hs₁ hs₂ hlt.le
    have hI2 :
        (∫ u in Ioi R_NL,
          exteriorLaplaceIntegrand s₁ w_int (beamGainValue M m g) A_NL α_NL β .nlos u) ≤
        ∫ u in Ioi R_NL,
          exteriorLaplaceIntegrand s₂ w_int (beamGainValue M m g) A_NL α_NL β .nlos u :=
      setIntegral_mono_on
        (integrableOn_exteriorLaplaceIntegrand hs1 hw.le hG hANL hβ hRNL .nlos hαNL)
        (integrableOn_exteriorLaplaceIntegrand hs2 hw.le hG hANL hβ hRNL .nlos hαNL)
        measurableSet_Ioi fun u hu ↦
          exteriorLaplaceIntegrand_monoOn_s hw.le hG hANL hβ (hRNL.trans hu.out).le .nlos
            hs₁ hs₂ hlt.le
    refine Real.exp_le_exp.mpr ?_
    nlinarith [show 0 ≤ 2 * π * lam_int * beamGainProb θ g by positivity]
  have hlt_g₀ : term s₂ g₀ < term s₁ g₀ := by
    have hG := hG_g₀
    have hInt1 := integrableOn_exteriorLaplaceIntegrand hs1 hw.le hG.le hAL.le hβ hRL .los hαL_exp
    have hInt2 := integrableOn_exteriorLaplaceIntegrand hs2 hw.le hG.le hAL.le hβ hRL .los hαL_exp
    have hI1_lt :
        (∫ u in Ioi R_L,
          exteriorLaplaceIntegrand s₁ w_int (beamGainValue M m g₀) A_L α_L β .los u) <
        ∫ u in Ioi R_L,
          exteriorLaplaceIntegrand s₂ w_int (beamGainValue M m g₀) A_L α_L β .los u := by
      have hpos_diff : 0 < ∫ u in Ioi R_L,
          (exteriorLaplaceIntegrand s₂ w_int (beamGainValue M m g₀) A_L α_L β .los u -
           exteriorLaplaceIntegrand s₁ w_int (beamGainValue M m g₀) A_L α_L β .los u) := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : R_L < u) ↦ sub_nonneg.mpr
            (exteriorLaplaceIntegrand_monoOn_s hw.le hG.le hAL.le hβ (hRL.trans hu).le .los
              hs₁ hs₂ hlt.le))
          (hInt2.sub hInt1)]
        rw [inter_eq_right.mpr fun u (hu : u ∈ Ioi R_L) ↦ Function.mem_support.mpr (ne_of_gt
          (sub_pos.mpr (exteriorLaplaceIntegrand_strictMonoOn_s (α_j := α_L) hw hG hAL
            (hRL.trans hu.out) .los (Or.inl rfl) hs₁ hs₂ hlt))), Real.volume_Ioi]
        exact ENNReal.zero_lt_top
      rw [integral_sub hInt2 hInt1] at hpos_diff
      linarith
    have hI2 :
        (∫ u in Ioi R_NL,
          exteriorLaplaceIntegrand s₁ w_int (beamGainValue M m g₀) A_NL α_NL β .nlos u) ≤
        ∫ u in Ioi R_NL,
          exteriorLaplaceIntegrand s₂ w_int (beamGainValue M m g₀) A_NL α_NL β .nlos u :=
      setIntegral_mono_on
        (integrableOn_exteriorLaplaceIntegrand hs1 hw.le hG.le hANL hβ hRNL .nlos hαNL)
        (integrableOn_exteriorLaplaceIntegrand hs2 hw.le hG.le hANL hβ hRNL .nlos hαNL)
        measurableSet_Ioi fun u hu ↦
          exteriorLaplaceIntegrand_monoOn_s hw.le hG.le hANL hβ (hRNL.trans hu.out).le .nlos
            hs₁ hs₂ hlt.le
    refine Real.exp_lt_exp.mpr ?_
    nlinarith [show 0 < 2 * π * lam_int * beamGainProb θ g₀ by positivity]
  rw [tierExteriorShotNoiseLaplace_def, tierExteriorShotNoiseLaplace_def]
  change ∏ g : BeamGainPair, term s₂ g < ∏ g : BeamGainPair, term s₁ g
  exact Finset.prod_lt_prod₀ (fun _ _ ↦ Real.exp_pos _) (fun g _ ↦ hle_term g)
    ⟨g₀, Finset.mem_univ g₀, hlt_g₀⟩

end Papers.arxiv_2201_01037
