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

public import Papers.arxiv_2201_01037.SinrCoverage
import PaperLib.Probability.PointProcess.SpecificEntropy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.Sub
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Master Two-Tier Marked-PPP SINR Coverage Derivation

Formalizes the core Campbell–Slivnyak–Mecke and independent-restriction PGFL identity for
two-tier marked Poisson point processes (`markedPpp_twoTier_sinrCoverage_sub_eq`), which unifies
the SBS access, MBS access, and wireless backhaul SINR coverage proofs of Proposition 1 and
Appendix C of Chenwu Zhang, Hancheng Lu, and Zhuojia Gu, *Analysis and Optimization of
Cache-Enabled mmWave HetNets with Integrated Access and Backhaul* (`arXiv:2201.01037v1`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.01037».markedPpp_twoTier_sinrCoverage_sub_eq`: exact marked-PPP Campbell–
  Slivnyak–Mecke evaluation of conditional downlink SINR coverage for a two-tier independent pair of
  base-station Poisson point processes.

## Source correspondence

* Section III-C, Proposition 1 & Appendix C (`Alter_APT1211revise.tex:662-742, 1388-1443`):
  Campbell–Slivnyak–Mecke derivation of conditional SINR coverage integrals.
-/

public section

namespace Papers.arxiv_2201_01037

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

private noncomputable abbrev cylState (R : ℝ) (k : LinkState) : Set MarkedBsPoint :=
  Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ ({k} ×ˢ (univ : Set (BeamGainPair × ℝ)))

private theorem measurableSet_cylState (R : ℝ) (k : LinkState) :
    MeasurableSet (cylState R k) :=
  Metric.isOpen_ball.measurableSet.prod ((measurableSet_singleton k).prod MeasurableSet.univ)

private theorem measurableSet_cylState_prod_zero (R : LinkState → ℝ → ℝ)
    (hRm : ∀ k', Measurable (R k')) :
    MeasurableSet {q : MarkedBsPoint × Measure MarkedBsPoint |
      ∀ k' : LinkState, q.2 (cylState (R k' ‖q.1.1‖) k') = 0} := by
  have hball (k' : LinkState) :
      MeasurableSet {q : ℝ × Measure MarkedBsPoint | q.2 (cylState q.1 k') = 0} := by
    have heq : {q : ℝ × Measure MarkedBsPoint | q.2 (cylState q.1 k') = 0} =
        ⋂ a : ℚ, ({q | ¬ ((a : ℝ) < q.1)} ∪ {q | q.2 (cylState (a : ℝ) k') = 0}) := by
      ext ⟨r, ν⟩
      simp only [Set.mem_ofPred_eq, mem_iInter, mem_union, not_lt]
      refine ⟨fun h a ↦ (le_or_gt r (a : ℝ)).imp id fun hlt ↦ measure_mono_null
        (prod_mono_left (Metric.ball_subset_ball hlt.le)) h, fun h ↦ ?_⟩
      refine measure_mono_null (show cylState r k' ⊆
          ⋃ a : ℚ, if (a : ℝ) < r then cylState (a : ℝ) k' else ∅ from fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
        obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (by simpa [Metric.mem_ball] using hx : ‖x‖ < r)
        exact mem_iUnion.mpr ⟨a, by simp [ha₂, ha₁, hy]⟩) (measure_iUnion_null fun a ↦ ?_)
      split_ifs with ha
      · exact (h a).resolve_left (not_le_of_gt ha)
      · simp
    rw [heq]
    exact MeasurableSet.iInter fun a : ℚ ↦
      (measurableSet_lt measurable_const measurable_fst).compl.union
        (measurableSet_eq_fun ((Measure.measurable_coe (measurableSet_cylState (a : ℝ) k')).comp
          measurable_snd) measurable_const)
  rw [show {q : MarkedBsPoint × Measure MarkedBsPoint |
      ∀ k', q.2 (cylState (R k' ‖q.1.1‖) k') = 0} =
    ⋂ k', {q | q.2 (cylState (R k' ‖q.1.1‖) k') = 0} from by ext q; simp]
  exact MeasurableSet.iInter fun k' ↦ (hball k').preimage
    (((hRm k').comp (measurable_norm.comp (measurable_fst.comp measurable_fst))).prodMk
      measurable_snd)

private theorem voidProb_exterior_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure MarkedBsPoint} {lam β θ R_L R_NL : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (tierMarkedIntensity lam β θ))
    (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hRL : 0 ≤ R_L) (hRNL : 0 ≤ R_NL) :
    P {ω | M ω (exteriorExclusionSet R_L R_NL)ᶜ = 0} =
      ENNReal.ofReal
        (thinnedStateVoidProb lam β .los R_L * thinnedStateVoidProb lam β .nlos R_NL) := by
  let Ext := exteriorExclusionSet R_L R_NL
  have heq : Extᶜ = cylState R_L .los ∪ cylState R_NL .nlos := by
    ext ⟨x, k, g, h⟩
    cases k <;> simp [Ext, cylState, mem_compl_iff, mem_exteriorExclusionSet_iff]
  have hdisj : Disjoint (cylState R_L .los) (cylState R_NL .nlos) :=
    Set.disjoint_left.mpr fun ⟨_, _, _⟩ h₁ h₂ ↦ absurd (h₁.2.1.symm.trans h₂.2.1) (by decide)
  have hbmL : MeasurableSet (cylState R_L .los) := measurableSet_cylState R_L .los
  have hbmNL : MeasurableSet (cylState R_NL .nlos) := measurableSet_cylState R_NL .nlos
  have hV_L := markedPpp_stateVoidProb_ball hM hlam hβ hθ0 hθ2π hRL .los
  have hV_NL := markedPpp_stateVoidProb_ball hM hlam hβ hθ0 hθ2π hRNL .nlos
  have hvoid : P {ω | M ω Extᶜ = 0} = P.voidProb M Extᶜ := by rw [Measure.voidProb_def]
  have hneL : P.voidProb M (cylState R_L .los) ≠ ⊤ := by
    rw [hM.voidProb_eq hbmL]; exact ENNReal.coe_ne_top
  have hneNL : P.voidProb M (cylState R_NL .nlos) ≠ ⊤ := by
    rw [hM.voidProb_eq hbmNL]; exact ENNReal.coe_ne_top
  rw [hvoid, hM.voidProb_eq (measurableSet_exteriorExclusionSet R_L R_NL).compl, heq,
    measure_union hdisj hbmNL, ENNReal.expNeg_add, ENNReal.coe_mul,
    ← hM.voidProb_eq hbmL, ← hM.voidProb_eq hbmNL,
    ← ENNReal.ofReal_toReal hneL, ← ENNReal.ofReal_toReal hneNL,
    hV_L, hV_NL, ENNReal.ofReal_mul (thinnedStateVoidProb_pos _ _ _ _).le]

private noncomputable def radialExteriorShotNoise (w M m A_L α_L A_NL α_NL : ℝ)
    (S : ℕ → Set MarkedBsPoint) (R_L R_NL : ℝ → ℝ) (r : ℝ)
    (μ : Measure MarkedBsPoint) : ℝ :=
  (⨆ n : ℕ, {ν : Measure MarkedBsPoint | ν (S n) < ∞}.indicator
    (fun ν ↦ ∫⁻ x in S n,
      (if (x.2.1 = .los → R_L r ≤ ‖x.1‖) ∧ (x.2.1 = .nlos → R_NL r ≤ ‖x.1‖) then
        ENNReal.ofReal (interferingSignalPower w 1 M m A_L α_L A_NL α_NL x)
      else 0) ∂ν) μ).toReal

private theorem measurable_radialExteriorShotNoise (w M m A_L α_L A_NL α_NL : ℝ)
    (S : ℕ → Set MarkedBsPoint) (hS : ∀ n, MeasurableSet (S n))
    {R_L R_NL : ℝ → ℝ} (hRLm : Measurable R_L) (hRNLm : Measurable R_NL) :
    Measurable fun q : ℝ × Measure MarkedBsPoint ↦
      radialExteriorShotNoise w M m A_L α_L A_NL α_NL S R_L R_NL q.1 q.2 := by
  have hg : Measurable fun q : ℝ × MarkedBsPoint × Measure MarkedBsPoint ↦
      if (q.2.1.2.1 = .los → R_L q.1 ≤ ‖q.2.1.1‖) ∧
          (q.2.1.2.1 = .nlos → R_NL q.1 ≤ ‖q.2.1.1‖) then
        ENNReal.ofReal (interferingSignalPower w 1 M m A_L α_L A_NL α_NL q.2.1)
      else 0 := by
    have hcond : MeasurableSet {q : ℝ × MarkedBsPoint × Measure MarkedBsPoint |
        (q.2.1.2.1 = .los → R_L q.1 ≤ ‖q.2.1.1‖) ∧
          (q.2.1.2.1 = .nlos → R_NL q.1 ≤ ‖q.2.1.1‖)} := by
      let A1 : Set (ℝ × MarkedBsPoint × Measure MarkedBsPoint) :=
        {q | q.2.1.2.1 = .los}ᶜ ∪ {q | R_L q.1 ≤ ‖q.2.1.1‖}
      let A2 : Set (ℝ × MarkedBsPoint × Measure MarkedBsPoint) :=
        {q | q.2.1.2.1 = .nlos}ᶜ ∪ {q | R_NL q.1 ≤ ‖q.2.1.1‖}
      have heq : {q : ℝ × MarkedBsPoint × Measure MarkedBsPoint |
          (q.2.1.2.1 = .los → R_L q.1 ≤ ‖q.2.1.1‖) ∧
            (q.2.1.2.1 = .nlos → R_NL q.1 ≤ ‖q.2.1.1‖)} = A1 ∩ A2 := by
        ext q; simp [A1, A2, imp_iff_not_or]
      rw [heq]
      refine MeasurableSet.inter ?_ ?_
      · exact (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp
          measurable_snd))) measurable_const).compl.union
          (measurableSet_le (hRLm.comp measurable_fst)
            (measurable_norm.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))))
      · exact (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp
          measurable_snd))) measurable_const).compl.union
          (measurableSet_le (hRNLm.comp measurable_fst)
            (measurable_norm.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))))
    exact Measurable.ite hcond ((measurable_interferingSignalPower w 1 M m A_L α_L A_NL α_NL).comp
      (measurable_fst.comp measurable_snd)).ennreal_ofReal measurable_const
  refine Measurable.ennreal_toReal (Measurable.iSup fun n ↦ ?_)
  exact Measure.measurable_indicator_lt_top_setLIntegral_param (hS n) hg

private theorem radialExteriorShotNoise_eq_shotNoise_restrict
    {w M m A_L : ℝ} (α_L : ℝ) {A_NL : ℝ} (α_NL : ℝ)
    (hw : 0 ≤ w) (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 ≤ A_L) (hANL : 0 ≤ A_NL)
    {S : ℕ → Set MarkedBsPoint} (hS : ∀ n, MeasurableSet (S n))
    (hScover : ⋃ n, S n = univ) (hSmono : Monotone S)
    (R_L R_NL : ℝ → ℝ) (r : ℝ) {μ : Measure MarkedBsPoint}
    (hfin : ∀ n, μ (S n) < ∞) (hpos : μ {q : MarkedBsPoint | q.2.2.2 ≤ 0} = 0) :
    radialExteriorShotNoise w M m A_L α_L A_NL α_NL S R_L R_NL r μ =
      tierShotNoiseInterference
        (fun _ : Unit ↦ μ.restrict (exteriorExclusionSet (R_L r) (R_NL r)))
        w 1 M m A_L α_L A_NL α_NL () := by
  let E := exteriorExclusionSet (R_L r) (R_NL r)
  have hE : MeasurableSet E := measurableSet_exteriorExclusionSet (R_L r) (R_NL r)
  let f := interferingSignalPower w 1 M m A_L α_L A_NL α_NL
  have hf_meas : Measurable f := measurable_interferingSignalPower _ _ _ _ _ _ _ _
  have hcond_eq (p : MarkedBsPoint) :
      (if (p.2.1 = .los → R_L r ≤ ‖p.1‖) ∧ (p.2.1 = .nlos → R_NL r ≤ ‖p.1‖) then
        ENNReal.ofReal (f p) else 0) = E.indicator (fun q ↦ ENNReal.ofReal (f q)) p := by
    by_cases hp : p ∈ E
    · rw [indicator_of_mem hp, ite_eq_left ((mem_exteriorExclusionSet_iff _ _ _).mp hp)]
    · rw [indicator_of_notMem hp, ite_eq_right (mt (mem_exteriorExclusionSet_iff _ _ _).mpr hp)]
  have h1 (n : ℕ) : {ν : Measure MarkedBsPoint | ν (S n) < ∞}.indicator
      (fun ν ↦ ∫⁻ x in S n, (if (x.2.1 = .los → R_L r ≤ ‖x.1‖) ∧
          (x.2.1 = .nlos → R_NL r ≤ ‖x.1‖) then ENNReal.ofReal (f x) else 0) ∂ν) μ =
      ∫⁻ p, (S n).indicator (E.indicator fun q ↦ ENNReal.ofReal (f q)) p ∂μ := by
    rw [indicator_of_mem (hfin n), lintegral_indicator (hS n)]
    exact setLIntegral_congr_fun (hS n) fun x _ ↦ hcond_eq x
  have hm_ind (n : ℕ) :
      Measurable ((S n).indicator (E.indicator fun q ↦ ENNReal.ofReal (f q))) :=
    ((hf_meas.ennreal_ofReal.indicator hE).indicator (hS n))
  have hmono : Monotone fun n p ↦
      (S n).indicator (E.indicator fun q ↦ ENNReal.ofReal (f q)) p := fun a b hab p ↦ by
    dsimp only
    by_cases hp : p ∈ S a
    · rw [indicator_of_mem hp, indicator_of_mem (hSmono hab hp)]
    · rw [indicator_of_notMem hp]; exact bot_le
  have hsup : (⨆ n : ℕ, {ν : Measure MarkedBsPoint | ν (S n) < ∞}.indicator
        (fun ν ↦ ∫⁻ x in S n, (if (x.2.1 = .los → R_L r ≤ ‖x.1‖) ∧
            (x.2.1 = .nlos → R_NL r ≤ ‖x.1‖) then ENNReal.ofReal (f x) else 0) ∂ν) μ) =
      ∫⁻ p in E, ENNReal.ofReal (f p) ∂μ := by
    simp_rw [h1]
    rw [← lintegral_iSup hm_ind hmono, ← lintegral_indicator hE]
    refine lintegral_congr fun p ↦ ?_
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (by rw [hScover]; trivial : p ∈ _)
    exact le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ p)
      (le_iSup_of_le n₀ (by rw [indicator_of_mem hn₀]))
  rw [radialExteriorShotNoise, hsup, tierShotNoiseInterference_def, ProbabilityTheory.shotNoise_def]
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
  · exact (ofReal_integral_eq_lintegral_ofReal hInt hae_nn).symm ▸ by
      rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hae_nn)]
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

private theorem radialExteriorShotNoise_nonneg {w M m A_L α_L A_NL α_NL : ℝ}
    (S : ℕ → Set MarkedBsPoint) (R_L R_NL : ℝ → ℝ) (r : ℝ) (μ : Measure MarkedBsPoint) :
    0 ≤ radialExteriorShotNoise w M m A_L α_L A_NL α_NL S R_L R_NL r μ :=
  ENNReal.toReal_nonneg

private theorem tierShotNoiseInterference_const_unit {Ω : Type*}
    (N : Ω → Measure MarkedBsPoint) (P_tr B M m A_L α_L A_NL α_NL : ℝ) (ω : Ω) :
    tierShotNoiseInterference (fun _ : Unit ↦ N ω) P_tr B M m A_L α_L A_NL α_NL () =
      tierShotNoiseInterference N P_tr B M m A_L α_L A_NL α_NL ω := by
  simp only [tierShotNoiseInterference_def, ProbabilityTheory.shotNoise_def]

private theorem lintegral_void_mul_exp_shotNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M_p : Ω → Measure MarkedBsPoint} {lam β θ M m A_L α_L A_NL α_NL w s₀ r : ℝ}
    (hMp : TauCeti.Probability.IsPoissonRandomMeasure P M_p (tierMarkedIntensity lam β θ))
    (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 ≤ A_L) (hANL : 0 ≤ A_NL) (hw : 0 ≤ w)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL : 2 < α_NL) (hs₀ : 0 ≤ s₀)
    {R : LinkState → ℝ → ℝ} (hRL : 0 < R .los r) (hRNL : 0 < R .nlos r) :
    (∫⁻ ω, {ω' | ∀ k' : LinkState, M_p ω' (cylState (R k' r) k') = 0}.indicator 1 ω *
        ENNReal.ofReal (Real.exp (-s₀ * radialExteriorShotNoise w M m A_L α_L A_NL α_NL
          (spanningSets (tierMarkedIntensity lam β θ)) (R .los) (R .nlos) r (M_p ω))) ∂P) =
      ENNReal.ofReal ((∏ k' : LinkState, thinnedStateVoidProb lam β k' (R k' r)) *
        tierExteriorShotNoiseLaplace lam β θ M m A_L α_L A_NL α_NL w
          (R .los r) (R .nlos r) s₀) := by
  let Λ := tierMarkedIntensity lam β θ
  let S := spanningSets Λ
  let Ext := exteriorExclusionSet (R .los r) (R .nlos r)
  have hExt : MeasurableSet Ext := measurableSet_exteriorExclusionSet (R .los r) (R .nlos r)
  have hExt_compl : Extᶜ = cylState (R .los r) .los ∪ cylState (R .nlos r) .nlos := by
    ext ⟨x, k', g, h⟩
    cases k' <;> simp [Ext, cylState, mem_compl_iff, mem_exteriorExclusionSet_iff]
  let g₁ : Measure MarkedBsPoint → ℝ≥0∞ := ({ν : Measure MarkedBsPoint | ν univ = 0}).indicator 1
  let g₂ : Measure MarkedBsPoint → ℝ≥0∞ := fun ν ↦ ENNReal.ofReal (Real.exp
    (-s₀ * measurableShotNoise w 1 M m A_L α_L A_NL α_NL S Ext ν))
  have hg₁ : Measurable g₁ :=
    measurable_const.indicator (measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ)
      measurable_const)
  have hg₂ : Measurable g₂ := Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_measurableShotNoise w 1 M m A_L α_L A_NL α_NL S
      (fun n ↦ measurableSet_spanningSets Λ n) hExt)) |>.ennreal_ofReal
  have hindep : IndepFun (fun ω ↦ g₁ ((M_p ω).restrict Extᶜ))
      (fun ω ↦ g₂ ((M_p ω).restrict Ext)) P :=
    (hMp.indepFun_restrict hExt.compl hExt disjoint_compl_left).comp hg₁ hg₂
  have hvoid_eq : (fun ω ↦ {ω' | ∀ k' : LinkState, M_p ω' (cylState (R k' r) k') = 0}.indicator
      1 ω) = fun ω ↦ g₁ ((M_p ω).restrict Extᶜ) := by
    ext ω
    have heqv : (∀ k' : LinkState, M_p ω (cylState (R k' r) k') = 0) ↔
        (M_p ω).restrict Extᶜ univ = 0 := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hExt_compl,
        measure_union_null_iff]
      exact ⟨fun h ↦ ⟨h .los, h .nlos⟩, fun h k' ↦ by cases k'; exacts [h.1, h.2]⟩
    simp only [g₁, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, heqv]
  have hSfin : ∀ᵐ ω ∂P, ∀ n, M_p ω (S n) < ∞ := ae_all_iff.mpr fun n ↦
    hMp.ae_lt_top (measurableSet_spanningSets Λ n) (measure_spanningSets_lt_top Λ n)
  let Z : Set MarkedBsPoint := {q : MarkedBsPoint | q.2.2.2 ≤ 0}
  have hZ : MeasurableSet Z := measurableSet_le
    (measurable_snd.comp (measurable_snd.comp measurable_snd)) measurable_const
  have hae_Z : ∀ᵐ ω ∂P, M_p ω Z = 0 := by
    have h0 : (∫⁻ ω, M_p ω Z ∂P) = 0 := by
      rw [← lintegral_congr fun ω ↦ lintegral_indicator_one hZ,
        hMp.lintegral_lintegral_eq (measurable_one.indicator hZ),
        lintegral_indicator_one hZ, tierMarkedIntensity_fading_nonpos_null]
    exact lintegral_eq_zero_iff ((Measure.measurable_coe hZ).comp hMp.measurable) |>.mp h0
  have hae_shot : (fun ω ↦ ENNReal.ofReal (Real.exp (-s₀ * radialExteriorShotNoise w M m A_L α_L
      A_NL α_NL S (R .los) (R .nlos) r (M_p ω)))) =ᵐ[P] fun ω ↦ g₂ ((M_p ω).restrict Ext) := by
    filter_upwards [hSfin, hae_Z] with ω hfin hZω
    have h1 := radialExteriorShotNoise_eq_shotNoise_restrict α_L α_NL hw hM hm hAL hANL
      (fun n ↦ measurableSet_spanningSets Λ n) (iUnion_spanningSets Λ) (monotone_spanningSets Λ)
      (R .los) (R .nlos) r hfin hZω
    have hfin_r : ∀ n, ((M_p ω).restrict Ext) (S n) < ∞ := fun n ↦
      ((Measure.restrict_apply_le _ _).trans_lt (hfin n))
    have hZ_r : ((M_p ω).restrict Ext) Z = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans hZω.le) bot_le
    have h2 := measurableShotNoise_eq_shotNoise_restrict (α_L := α_L) (α_NL := α_NL)
      hw zero_le_one hM hm hAL hANL (fun n ↦ measurableSet_spanningSets Λ n) (iUnion_spanningSets Λ)
      (monotone_spanningSets Λ) hExt hfin_r hZ_r
    rw [Measure.restrict_restrict hExt, inter_self] at h2
    dsimp only [g₂]
    rw [h1, h2]
  have hae_lhs : (fun ω ↦ {ω' | ∀ k' : LinkState, M_p ω' (cylState (R k' r) k') = 0}.indicator
      1 ω * ENNReal.ofReal (Real.exp (-s₀ * radialExteriorShotNoise w M m A_L α_L A_NL α_NL
        S (R .los) (R .nlos) r (M_p ω)))) =ᵐ[P]
      fun ω ↦ g₁ ((M_p ω).restrict Extᶜ) * g₂ ((M_p ω).restrict Ext) := by
    filter_upwards [hae_shot] with ω hω
    rw [congrFun hvoid_eq ω, hω]
  have hm_g1 : Measurable fun ω ↦ g₁ ((M_p ω).restrict Extᶜ) :=
    hg₁.comp ((Measure.measurable_restrict hExt.compl).comp hMp.measurable)
  have hm_g2 : Measurable fun ω ↦ g₂ ((M_p ω).restrict Ext) :=
    hg₂.comp ((Measure.measurable_restrict hExt).comp hMp.measurable)
  rw [lintegral_congr_ae hae_lhs]
  change (∫⁻ ω, ((fun ω' ↦ g₁ ((M_p ω').restrict Extᶜ)) *
      (fun ω' ↦ g₂ ((M_p ω').restrict Ext))) ω ∂P) = _
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hm_g1 hm_g2 hindep]
  have hI1 : (∫⁻ ω, g₁ ((M_p ω).restrict Extᶜ) ∂P) =
      ENNReal.ofReal (∏ k' : LinkState, thinnedStateVoidProb lam β k' (R k' r)) := by
    have heqv : (fun ω ↦ g₁ ((M_p ω).restrict Extᶜ)) =
        {ω | M_p ω Extᶜ = 0}.indicator 1 := by
      ext ω
      simp only [g₁, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
        Measure.restrict_apply MeasurableSet.univ, univ_inter]
    have hm_ext : MeasurableSet {ω : Ω | M_p ω Extᶜ = 0} :=
      measurableSet_eq_fun ((Measure.measurable_coe hExt.compl).comp hMp.measurable)
        measurable_const
    rw [heqv, lintegral_indicator_one hm_ext,
      voidProb_exterior_compl hMp hlam hβ hθ0 hθ2π hRL.le hRNL.le]
    have hL : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
    rw [hL, Finset.prod_insert (by decide), Finset.prod_singleton]
  have hae_I2 : (fun ω ↦ g₂ ((M_p ω).restrict Ext)) =ᵐ[P] fun ω ↦
      ENNReal.ofReal (Real.exp (-s₀ * tierShotNoiseInterference (fun ω' ↦ (M_p ω').restrict Ext)
        w 1 M m A_L α_L A_NL α_NL ω)) := by
    filter_upwards [hSfin, hae_Z] with ω hfin hZω
    have hfin_r : ∀ n, ((M_p ω).restrict Ext) (S n) < ∞ := fun n ↦
      ((Measure.restrict_apply_le _ _).trans_lt (hfin n))
    have hZ_r : ((M_p ω).restrict Ext) Z = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans hZω.le) bot_le
    have h2 := measurableShotNoise_eq_shotNoise_restrict (α_L := α_L) (α_NL := α_NL)
      hw zero_le_one hM hm hAL hANL (fun n ↦ measurableSet_spanningSets Λ n) (iUnion_spanningSets Λ)
      (monotone_spanningSets Λ) hExt hfin_r hZ_r
    rw [Measure.restrict_restrict hExt, inter_self] at h2
    dsimp only [g₂]
    rw [h2]
    exact congrArg (fun t ↦ ENNReal.ofReal (Real.exp (-s₀ * t)))
      (tierShotNoiseInterference_const_unit (fun ω' ↦ (M_p ω').restrict Ext) w 1 M m A_L α_L A_NL
        α_NL ω)
  have hI2 : (∫⁻ ω, g₂ ((M_p ω).restrict Ext) ∂P) =
      ENNReal.ofReal (tierExteriorShotNoiseLaplace lam β θ M m A_L α_L A_NL α_NL w
        (R .los r) (R .nlos r) s₀) := by
    rw [lintegral_congr_ae hae_I2]
    exact markedPpp_tierExteriorShotNoise_laplace_eq hMp hlam hβ hθ0 hθ2π hM hm hAL hANL hw
      hRL hRNL hs₀ hαL_exp hαNL
  rw [hI1, hI2, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦
    (thinnedStateVoidProb_pos _ _ _ _).le)]

private theorem measurable_setIntegral_exteriorLaplaceIntegrand
    (γ w₁ G_serv A_k α_k w' M m A_j α_j β : ℝ) (g : BeamGainPair) (j : LinkState)
    {R : ℝ → ℝ} (hRm : Measurable R) :
    Measurable fun r : ℝ ↦
      ∫ u in Ioi (R r), exteriorLaplaceIntegrand
        (sinrLaplaceArg γ w₁ 1 G_serv A_k α_k r) w' (beamGainValue M m g) A_j α_j β j u := by
  have hs₀m : Measurable fun r : ℝ ↦ sinrLaplaceArg γ w₁ 1 G_serv A_k α_k r := by
    simp_rw [sinrLaplaceArg_def]
    exact (measurable_const.mul (measurable_id.pow_const _)).div_const _
  let F : ℝ × ℝ → ℝ := fun z ↦
    if R z.1 < z.2 then
      exteriorLaplaceIntegrand (sinrLaplaceArg γ w₁ 1 G_serv A_k α_k z.1)
        w' (beamGainValue M m g) A_j α_j β j z.2
    else 0
  have hFm : Measurable F := by
    have hex : Measurable fun z : ℝ × ℝ ↦ exteriorLaplaceIntegrand
        (sinrLaplaceArg γ w₁ 1 G_serv A_k α_k z.1) w' (beamGainValue M m g) A_j α_j β j z.2 := by
      simp_rw [exteriorLaplaceIntegrand_def]
      have hx : Measurable fun z : ℝ × ℝ ↦
          sinrLaplaceArg γ w₁ 1 G_serv A_k α_k z.1 * w' *
            beamGainValue M m g * A_j * z.2 ^ (-α_j) :=
        ((((hs₀m.comp measurable_fst).mul_const _).mul_const _).mul_const _).mul
          (measurable_snd.pow_const _)
      exact ((hx.div (measurable_const.add hx)).mul
        ((measurable_linkStateProb β j).comp measurable_snd)).mul measurable_snd
    exact Measurable.ite (measurableSet_lt (hRm.comp measurable_fst) measurable_snd)
      hex measurable_const
  have hEq (r : ℝ) : (∫ u in Ioi (R r), exteriorLaplaceIntegrand
      (sinrLaplaceArg γ w₁ 1 G_serv A_k α_k r) w' (beamGainValue M m g) A_j α_j β j u) =
      ∫ u, F (r, u) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : R r < u <;> simp [F, hu]
  simp_rw [hEq]
  exact hFm.stronglyMeasurable.integral_prod_right'.measurable

private noncomputable def twoTierCoveragePhi
    (lam₁ lam₂ β θ₁ θ₂ M m A_L α_L A_NL α_NL w₁ w₂ G_serv N₀ γ : ℝ)
    (k : LinkState) (r : ℝ) : ℝ :=
  let pp := tierPathParams A_L α_L A_NL α_NL
  let R₁ (k' : LinkState) (u : ℝ) :=
    associationExclusionRadius w₁ (pp k).1 (pp k).2 w₁ (pp k').1 (pp k').2 u
  let R₂ (k' : LinkState) (u : ℝ) :=
    associationExclusionRadius w₁ (pp k).1 (pp k).2 w₂ (pp k').1 (pp k').2 u
  let s₀ := sinrLaplaceArg γ w₁ 1 G_serv (pp k).1 (pp k).2 r
  Real.exp (-s₀ * N₀) *
    (tierExteriorShotNoiseLaplace lam₁ β θ₁ M m A_L α_L A_NL α_NL w₁ (R₁ .los r) (R₁ .nlos r) s₀ *
     tierExteriorShotNoiseLaplace lam₂ β θ₂ M m A_L α_L A_NL α_NL w₂ (R₂ .los r) (R₂ .nlos r) s₀) *
    (∏ k' : LinkState, thinnedStateVoidProb lam₁ β k' (R₁ k' r)) *
    (∏ k' : LinkState, thinnedStateVoidProb lam₂ β k' (R₂ k' r))

private theorem twoTierCoveragePhi_nonneg
    (lam₁ lam₂ β θ₁ θ₂ M m A_L α_L A_NL α_NL w₁ w₂ G_serv N₀ γ : ℝ)
    (k : LinkState) (r : ℝ) :
    0 ≤ twoTierCoveragePhi lam₁ lam₂ β θ₁ θ₂ M m A_L α_L A_NL α_NL w₁ w₂ G_serv N₀ γ k r := by
  dsimp only [twoTierCoveragePhi]
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (tierExteriorShotNoiseLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _).le
      (tierExteriorShotNoiseLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _).le))
    (Finset.prod_nonneg fun _ _ ↦ (thinnedStateVoidProb_pos _ _ _ _).le))
    (Finset.prod_nonneg fun _ _ ↦ (thinnedStateVoidProb_pos _ _ _ _).le)

private theorem measurable_twoTierCoveragePhi
    (lam₁ lam₂ β θ₁ θ₂ M m A_L α_L A_NL α_NL w₁ w₂ G_serv N₀ γ : ℝ) (k : LinkState) :
    Measurable (twoTierCoveragePhi lam₁ lam₂ β θ₁ θ₂ M m A_L α_L A_NL α_NL
      w₁ w₂ G_serv N₀ γ k) := by
  let pp := tierPathParams A_L α_L A_NL α_NL
  let R₁ (k' : LinkState) (r : ℝ) :=
    associationExclusionRadius w₁ (pp k).1 (pp k).2 w₁ (pp k').1 (pp k').2 r
  let R₂ (k' : LinkState) (r : ℝ) :=
    associationExclusionRadius w₁ (pp k).1 (pp k).2 w₂ (pp k').1 (pp k').2 r
  have hRm (w' : ℝ) (k' : LinkState) : Measurable (fun r ↦
      associationExclusionRadius w₁ (pp k).1 (pp k).2 w' (pp k').1 (pp k').2 r) := by
    simp_rw [associationExclusionRadius_def]
    exact measurable_const.mul (measurable_id.pow_const _)
  have hs₀m : Measurable fun r : ℝ ↦ sinrLaplaceArg γ w₁ 1 G_serv (pp k).1 (pp k).2 r := by
    simp_rw [sinrLaplaceArg_def]
    exact (measurable_const.mul (measurable_id.pow_const _)).div_const _
  have hexp_m : Measurable fun r : ℝ ↦
      Real.exp (-sinrLaplaceArg γ w₁ 1 G_serv (pp k).1 (pp k).2 r * N₀) :=
    Real.continuous_exp.measurable.comp (hs₀m.neg.mul_const N₀)
  have hL_m (lam θ' w' : ℝ) (R' : LinkState → ℝ → ℝ) (hR : ∀ k', Measurable (R' k')) :
      Measurable fun r : ℝ ↦ tierExteriorShotNoiseLaplace lam β θ' M m A_L α_L A_NL α_NL w'
        (R' .los r) (R' .nlos r) (sinrLaplaceArg γ w₁ 1 G_serv (pp k).1 (pp k).2 r) := by
    simp_rw [tierExteriorShotNoiseLaplace_def]
    refine Finset.measurable_prod _ fun g _ ↦ Real.continuous_exp.measurable.comp
      (measurable_const.mul (Measurable.add
        (measurable_setIntegral_exteriorLaplaceIntegrand γ w₁ G_serv (pp k).1 (pp k).2
          w' M m A_L α_L β g .los (hR .los))
        (measurable_setIntegral_exteriorLaplaceIntegrand γ w₁ G_serv (pp k).1 (pp k).2
          w' M m A_NL α_NL β g .nlos (hR .nlos))))
  have hV_m (lam : ℝ) (R' : LinkState → ℝ → ℝ) (hR : ∀ k', Measurable (R' k')) :
      Measurable fun r : ℝ ↦ ∏ k' : LinkState, thinnedStateVoidProb lam β k' (R' k' r) := by
    refine Finset.measurable_prod _ fun k' _ ↦ ?_
    simp_rw [thinnedStateVoidProb_def, thinnedStateVoidIntegral_def]
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    have hcont : Continuous fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, u * linkStateProb β k' u :=
      intervalIntegral.continuous_primitive (fun a b ↦
        (continuous_id.mul (by
          cases k' with
          | los =>
            rw [show linkStateProb β .los = fun u : ℝ ↦ Real.exp (-β * u) from
              funext (linkStateProb_los β)]
            fun_prop
          | nlos =>
            rw [show linkStateProb β .nlos = fun u : ℝ ↦ 1 - Real.exp (-β * u) from
              funext (linkStateProb_nlos β)]
            fun_prop)).intervalIntegrable a b) 0
    exact hcont.measurable.comp (hR k')
  change Measurable fun r ↦ twoTierCoveragePhi lam₁ lam₂ β θ₁ θ₂ M m A_L α_L A_NL α_NL
    w₁ w₂ G_serv N₀ γ k r
  unfold twoTierCoveragePhi
  exact ((hexp_m.mul ((hL_m lam₁ θ₁ w₁ R₁ (hRm w₁)).mul (hL_m lam₂ θ₂ w₂ R₂ (hRm w₂)))).mul
    (hV_m lam₁ R₁ (hRm w₁))).mul (hV_m lam₂ R₂ (hRm w₂))

private def twoTierCondPred
    (R₁ R₂ : LinkState → ℝ → ℝ) (I₁_fn I₂_fn : ℝ → Measure MarkedBsPoint → ℝ)
    (pl : ℝ → ℝ) (w₁ G_serv N₀ γ : ℝ) (k : LinkState)
    (q : MarkedBsPoint × Measure MarkedBsPoint × Measure MarkedBsPoint) : Prop :=
  q.1.2.1 = k ∧ 0 < ‖q.1.1‖ ∧
    (∀ k' : LinkState, q.2.1 (cylState (R₁ k' ‖q.1.1‖) k') = 0) ∧
    (∀ k' : LinkState, q.2.2 (cylState (R₂ k' ‖q.1.1‖) k') = 0) ∧
    γ < (w₁ * G_serv * q.1.2.2.2 * pl ‖q.1.1‖) /
          (I₁_fn ‖q.1.1‖ q.2.1 + I₂_fn ‖q.1.1‖ q.2.2 + N₀)

private theorem measurableSet_twoTierCondPred
    {R₁ R₂ : LinkState → ℝ → ℝ} (hR₁m : ∀ k', Measurable (R₁ k'))
    (hR₂m : ∀ k', Measurable (R₂ k'))
    {I₁_fn I₂_fn : ℝ → Measure MarkedBsPoint → ℝ}
    (hI₁m : Measurable fun z : ℝ × Measure MarkedBsPoint ↦ I₁_fn z.1 z.2)
    (hI₂m : Measurable fun z : ℝ × Measure MarkedBsPoint ↦ I₂_fn z.1 z.2)
    {pl : ℝ → ℝ} (hpl_m : Measurable pl) (w₁ G_serv N₀ γ : ℝ) (k : LinkState) :
    MeasurableSet {q | twoTierCondPred R₁ R₂ I₁_fn I₂_fn pl w₁ G_serv N₀ γ k q} := by
  have hm1 : MeasurableSet {q : MarkedBsPoint × Measure MarkedBsPoint × Measure MarkedBsPoint |
      q.1.2.1 = k} :=
    measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_fst)) measurable_const
  have hm2 : MeasurableSet {q : MarkedBsPoint × Measure MarkedBsPoint × Measure MarkedBsPoint |
      0 < ‖q.1.1‖} :=
    measurableSet_lt measurable_const (measurable_norm.comp (measurable_fst.comp measurable_fst))
  have hm3 : MeasurableSet {q : MarkedBsPoint × Measure MarkedBsPoint × Measure MarkedBsPoint |
      ∀ k', q.2.1 (cylState (R₁ k' ‖q.1.1‖) k') = 0} :=
    (measurableSet_cylState_prod_zero R₁ hR₁m).preimage
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm4 : MeasurableSet {q : MarkedBsPoint × Measure MarkedBsPoint × Measure MarkedBsPoint |
      ∀ k', q.2.2 (cylState (R₂ k' ‖q.1.1‖) k') = 0} :=
    (measurableSet_cylState_prod_zero R₂ hR₂m).preimage
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hnum_m : Measurable fun q : MarkedBsPoint × Measure MarkedBsPoint × Measure MarkedBsPoint ↦
      w₁ * G_serv * q.1.2.2.2 * pl ‖q.1.1‖ :=
    ((measurable_const.mul (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      measurable_fst)))).mul (hpl_m.comp (measurable_norm.comp
        (measurable_fst.comp measurable_fst))))
  have hden_m : Measurable fun q : MarkedBsPoint × Measure MarkedBsPoint × Measure MarkedBsPoint ↦
      I₁_fn ‖q.1.1‖ q.2.1 + I₂_fn ‖q.1.1‖ q.2.2 + N₀ :=
    ((hI₁m.comp ((measurable_norm.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_fst.comp measurable_snd))).add
      (hI₂m.comp ((measurable_norm.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd)))).add measurable_const
  have hm5 : MeasurableSet {q : MarkedBsPoint × Measure MarkedBsPoint × Measure MarkedBsPoint |
      γ < (w₁ * G_serv * q.1.2.2.2 * pl ‖q.1.1‖) /
            (I₁_fn ‖q.1.1‖ q.2.1 + I₂_fn ‖q.1.1‖ q.2.2 + N₀)} :=
    measurableSet_lt measurable_const (hnum_m.div hden_m)
  exact hm1.inter (hm2.inter (hm3.inter (hm4.inter hm5)))

private theorem lintegral_expMeasure_twoTierCondPred
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₁ M₂ : Ω → Measure MarkedBsPoint}
    {lam₁ lam₂ β θ₁ θ₂ M m A_L α_L A_NL α_NL w₁ w₂ G_serv N₀ γ : ℝ}
    (hM₁ : TauCeti.Probability.IsPoissonRandomMeasure P M₁ (tierMarkedIntensity lam₁ β θ₁))
    (hM₂ : TauCeti.Probability.IsPoissonRandomMeasure P M₂ (tierMarkedIntensity lam₂ β θ₂))
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hβ : 0 ≤ β)
    (hθ₁0 : 0 ≤ θ₁) (hθ₁2π : θ₁ ≤ 2 * π) (hθ₂0 : 0 ≤ θ₂) (hθ₂2π : θ₂ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hANL : 0 < A_NL)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hG : 0 < G_serv) (hN0 : 0 < N₀) (hγ : 0 ≤ γ)
    (k : LinkState) {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < ‖x‖) (g : BeamGainPair) :
    let pp := tierPathParams A_L α_L A_NL α_NL
    let R₁ (k' : LinkState) (r : ℝ) :=
      associationExclusionRadius w₁ (pp k).1 (pp k).2 w₁ (pp k').1 (pp k').2 r
    let R₂ (k' : LinkState) (r : ℝ) :=
      associationExclusionRadius w₁ (pp k).1 (pp k).2 w₂ (pp k').1 (pp k').2 r
    let I₁_fn := radialExteriorShotNoise w₁ M m A_L α_L A_NL α_NL
      (spanningSets (tierMarkedIntensity lam₁ β θ₁)) (R₁ .los) (R₁ .nlos)
    let I₂_fn := radialExteriorShotNoise w₂ M m A_L α_L A_NL α_NL
      (spanningSets (tierMarkedIntensity lam₂ β θ₂)) (R₂ .los) (R₂ .nlos)
    let H : MarkedBsPoint × Measure MarkedBsPoint × Measure MarkedBsPoint → ℝ≥0∞ :=
      ({q | twoTierCondPred R₁ R₂ I₁_fn I₂_fn (pathLossGain A_L α_L A_NL α_NL k)
        w₁ G_serv N₀ γ k q}).indicator 1
    (∫⁻ h, (∫⁻ ω₂, (∫⁻ ω₁, H ((x, k, g, h), M₁ ω₁, M₂ ω₂) ∂P) ∂P) ∂expMeasure 1) =
      ENNReal.ofReal (twoTierCoveragePhi lam₁ lam₂ β θ₁ θ₂ M m A_L α_L A_NL α_NL
        w₁ w₂ G_serv N₀ γ k ‖x‖) := by
  intro pp R₁ R₂ I₁_fn I₂_fn H
  have : IsProbabilityMeasure P := hM₁.isProbabilityMeasure
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hR_m (w' : ℝ) (k' : LinkState) : Measurable (fun r : ℝ ↦
      associationExclusionRadius w₁ (pp k).1 (pp k).2 w' (pp k').1 (pp k').2 r) := by
    simp_rw [associationExclusionRadius_def]
    exact measurable_const.mul (measurable_id.pow_const _)
  have hI₁m : Measurable fun z : ℝ × Measure MarkedBsPoint ↦ I₁_fn z.1 z.2 :=
    measurable_radialExteriorShotNoise w₁ M m A_L α_L A_NL α_NL
      (spanningSets (tierMarkedIntensity lam₁ β θ₁))
      (fun n ↦ measurableSet_spanningSets _ n) (hR_m w₁ .los) (hR_m w₁ .nlos)
  have hI₂m : Measurable fun z : ℝ × Measure MarkedBsPoint ↦ I₂_fn z.1 z.2 :=
    measurable_radialExteriorShotNoise w₂ M m A_L α_L A_NL α_NL
      (spanningSets (tierMarkedIntensity lam₂ β θ₂))
      (fun n ↦ measurableSet_spanningSets _ n) (hR_m w₂ .los) (hR_m w₂ .nlos)
  have hpl_m : Measurable (pathLossGain A_L α_L A_NL α_NL k) := by
    cases k with
    | los =>
      rw [show pathLossGain A_L α_L A_NL α_NL .los = fun r ↦ A_L * r ^ (-α_L) from
        funext (pathLossGain_los A_L α_L A_NL α_NL)]
      exact measurable_const.mul (measurable_id.pow_const _)
    | nlos =>
      rw [show pathLossGain A_L α_L A_NL α_NL .nlos = fun r ↦ A_NL * r ^ (-α_NL) from
        funext (pathLossGain_nlos A_L α_L A_NL α_NL)]
      exact measurable_const.mul (measurable_id.pow_const _)
  have hcond_m := measurableSet_twoTierCondPred (hR_m w₁) (hR_m w₂) hI₁m hI₂m hpl_m
    w₁ G_serv N₀ γ k
  have hHm : Measurable H := measurable_const.indicator hcond_m
  have hm_1 : Measurable fun z : ℝ × Ω × Ω ↦ H ((x, k, g, z.1), M₁ z.2.1, M₂ z.2.2) :=
    hHm.comp (((measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_fst))).prodMk
      ((hM₁.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
        (hM₂.measurable.comp (measurable_snd.comp measurable_snd)))))
  have hm_int1 : Measurable fun z : ℝ × Ω ↦
      ∫⁻ ω₁, H ((x, k, g, z.1), M₁ ω₁, M₂ z.2) ∂P :=
    Measurable.lintegral_prod_right' (hm_1.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  rw [lintegral_lintegral_swap hm_int1.aemeasurable]
  have hswap_inner (ω₂ : Ω) :
      (∫⁻ h, (∫⁻ ω₁, H ((x, k, g, h), M₁ ω₁, M₂ ω₂) ∂P) ∂expMeasure 1) =
        ∫⁻ ω₁, (∫⁻ h, H ((x, k, g, h), M₁ ω₁, M₂ ω₂) ∂expMeasure 1) ∂P := by
    have hm_ω : Measurable fun z : ℝ × Ω ↦ H ((x, k, g, z.1), M₁ z.2, M₂ ω₂) :=
      hm_1.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    exact lintegral_lintegral_swap hm_ω.aemeasurable
  simp_rw [hswap_inner]
  let s₀ := sinrLaplaceArg γ w₁ 1 G_serv (pp k).1 (pp k).2 ‖x‖
  have hAk : 0 < (pp k).1 := by cases k <;> simp [pp, hAL, hANL]
  have hs₀ : 0 ≤ s₀ := sinrLaplaceArg_nonneg hγ hw₁ one_pos hG hAk (norm_nonneg x)
  have hEval (ω₂ ω₁ : Ω) :
      (∫⁻ h, H ((x, k, g, h), M₁ ω₁, M₂ ω₂) ∂expMeasure 1) =
        {ω' | ∀ k', M₁ ω' (cylState (R₁ k' ‖x‖) k') = 0}.indicator 1 ω₁ *
        ENNReal.ofReal (Real.exp (-s₀ * I₁_fn ‖x‖ (M₁ ω₁))) *
        ({ω' | ∀ k', M₂ ω' (cylState (R₂ k' ‖x‖) k') = 0}.indicator 1 ω₂ *
        ENNReal.ofReal (Real.exp (-s₀ * I₂_fn ‖x‖ (M₂ ω₂)))) *
        ENNReal.ofReal (Real.exp (-s₀ * N₀)) := by
    let i₁ := I₁_fn ‖x‖ (M₁ ω₁)
    let i₂ := I₂_fn ‖x‖ (M₂ ω₂)
    have hi1 : 0 ≤ i₁ := radialExteriorShotNoise_nonneg _ _ _ _ _
    have hi2 : 0 ≤ i₂ := radialExteriorShotNoise_nonneg _ _ _ _ _
    have hden_pos : 0 < i₁ + i₂ + N₀ := by linarith
    by_cases h1 : ∀ k', M₁ ω₁ (cylState (R₁ k' ‖x‖) k') = 0
    · by_cases h2 : ∀ k', M₂ ω₂ (cylState (R₂ k' ‖x‖) k') = 0
      · have heq_set (h : ℝ) :
            twoTierCondPred R₁ R₂ I₁_fn I₂_fn (pathLossGain A_L α_L A_NL α_NL k)
              w₁ G_serv N₀ γ k ((x, k, g, h), M₁ ω₁, M₂ ω₂) ↔
              h ∈ Ioi (s₀ * (i₁ + i₂ + N₀)) := by
          dsimp only [twoTierCondPred]
          rw [eq_true rfl, eq_true hx, eq_true h1, eq_true h2]
          simp only [true_and, mem_Ioi]
          rw [lt_div_iff₀ hden_pos]
          have hpl_eq : pathLossGain A_L α_L A_NL α_NL k ‖x‖ = (pp k).1 * ‖x‖ ^ (-(pp k).2) := by
            cases k <;> simp [pp, pathLossGain_los, pathLossGain_nlos]
          simp only [s₀, sinrLaplaceArg_def, mul_one, hpl_eq, Real.rpow_neg (norm_nonneg x),
            div_mul_eq_mul_div, div_lt_iff₀ (mul_pos (mul_pos hw₁ hG) hAk)]
          have hpow_ne : ‖x‖ ^ (pp k).2 ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
          constructor <;> intro hh
          · have := mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos hx (pp k).2)
            calc γ * ‖x‖ ^ (pp k).2 * (i₁ + i₂ + N₀)
                = (γ * (i₁ + i₂ + N₀)) * ‖x‖ ^ (pp k).2 := by ring
              _ < (w₁ * G_serv * h * ((pp k).1 * (‖x‖ ^ (pp k).2)⁻¹)) * ‖x‖ ^ (pp k).2 := this
              _ = h * (w₁ * G_serv * (pp k).1) := by field_simp [hpow_ne]
          · have := mul_lt_mul_of_pos_right hh (inv_pos.mpr (Real.rpow_pos_of_pos hx (pp k).2))
            calc γ * (i₁ + i₂ + N₀)
                = (γ * ‖x‖ ^ (pp k).2 * (i₁ + i₂ + N₀)) * (‖x‖ ^ (pp k).2)⁻¹ := by
                    field_simp [hpow_ne]
              _ < (h * (w₁ * G_serv * (pp k).1)) * (‖x‖ ^ (pp k).2)⁻¹ := this
              _ = w₁ * G_serv * h * ((pp k).1 * (‖x‖ ^ (pp k).2)⁻¹) := by ring
        have hind_eq : (fun h : ℝ ↦ H ((x, k, g, h), M₁ ω₁, M₂ ω₂)) =
            (Ioi (s₀ * (i₁ + i₂ + N₀))).indicator 1 := by
          ext h; dsimp only [H]
          by_cases hh : h ∈ Ioi (s₀ * (i₁ + i₂ + N₀))
          · rw [indicator_of_mem hh, indicator_of_mem (show _ ∈ _ from (heq_set h).mpr hh)]; rfl
          · rw [indicator_of_notMem hh, indicator_of_notMem (mt (heq_set h).mp hh)]
        rw [hind_eq, lintegral_indicator_one measurableSet_Ioi,
          TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one,
          ite_eq_left (mul_nonneg hs₀ hden_pos.le), one_mul]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, eq_true h1, eq_true h2,
          ↓reduceIte, one_mul]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
        congr 1; rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [i₁, i₂]; ring
      · have h0 : ∀ h : ℝ, H ((x, k, g, h), M₁ ω₁, M₂ ω₂) = 0 := fun h ↦ by
          simp [H, twoTierCondPred, h2]
        simp [h0, h2]
    · have h0 : ∀ h : ℝ, H ((x, k, g, h), M₁ ω₁, M₂ ω₂) = 0 := fun h ↦ by
        simp [H, twoTierCondPred, h1]
      simp [h0, h1]
  simp_rw [hEval]
  have hm_cyl (M' : Ω → Measure MarkedBsPoint) (hM'm : Measurable M') (R' : LinkState → ℝ → ℝ) :
      MeasurableSet {ω' | ∀ k', M' ω' (cylState (R' k' ‖x‖) k') = 0} := by
    have : {ω' | ∀ k', M' ω' (cylState (R' k' ‖x‖) k') = 0} =
        ⋂ k', {ω' | M' ω' (cylState (R' k' ‖x‖) k') = 0} := by ext ω'; simp
    rw [this]
    exact MeasurableSet.iInter fun k' ↦ measurableSet_eq_fun
      ((Measure.measurable_coe (measurableSet_cylState (R' k' ‖x‖) k')).comp hM'm) measurable_const
  have hinner_fact (ω₂ : Ω) :
      (∫⁻ ω₁, {ω' | ∀ k', M₁ ω' (cylState (R₁ k' ‖x‖) k') = 0}.indicator 1 ω₁ *
          ENNReal.ofReal (Real.exp (-s₀ * I₁_fn ‖x‖ (M₁ ω₁))) *
          ({ω' | ∀ k', M₂ ω' (cylState (R₂ k' ‖x‖) k') = 0}.indicator 1 ω₂ *
            ENNReal.ofReal (Real.exp (-s₀ * I₂_fn ‖x‖ (M₂ ω₂)))) *
          ENNReal.ofReal (Real.exp (-s₀ * N₀)) ∂P) =
        (ENNReal.ofReal (Real.exp (-s₀ * N₀)) *
          ({ω' | ∀ k', M₂ ω' (cylState (R₂ k' ‖x‖) k') = 0}.indicator 1 ω₂ *
            ENNReal.ofReal (Real.exp (-s₀ * I₂_fn ‖x‖ (M₂ ω₂))))) *
          (∫⁻ ω₁, {ω' | ∀ k', M₁ ω' (cylState (R₁ k' ‖x‖) k') = 0}.indicator 1 ω₁ *
            ENNReal.ofReal (Real.exp (-s₀ * I₁_fn ‖x‖ (M₁ ω₁))) ∂P) := by
    have hrew : (fun ω₁ : Ω ↦
        {ω' | ∀ k', M₁ ω' (cylState (R₁ k' ‖x‖) k') = 0}.indicator 1 ω₁ *
          ENNReal.ofReal (Real.exp (-s₀ * I₁_fn ‖x‖ (M₁ ω₁))) *
          ({ω' | ∀ k', M₂ ω' (cylState (R₂ k' ‖x‖) k') = 0}.indicator 1 ω₂ *
            ENNReal.ofReal (Real.exp (-s₀ * I₂_fn ‖x‖ (M₂ ω₂)))) *
          ENNReal.ofReal (Real.exp (-s₀ * N₀))) =
        fun ω₁ ↦
          (ENNReal.ofReal (Real.exp (-s₀ * N₀)) *
            ({ω' | ∀ k', M₂ ω' (cylState (R₂ k' ‖x‖) k') = 0}.indicator 1 ω₂ *
              ENNReal.ofReal (Real.exp (-s₀ * I₂_fn ‖x‖ (M₂ ω₂))))) *
            ({ω' | ∀ k', M₁ ω' (cylState (R₁ k' ‖x‖) k') = 0}.indicator 1 ω₁ *
              ENNReal.ofReal (Real.exp (-s₀ * I₁_fn ‖x‖ (M₁ ω₁)))) := by
      ext ω₁; ring
    have hm_f1 : Measurable fun ω₁ : Ω ↦
        {ω' | ∀ k', M₁ ω' (cylState (R₁ k' ‖x‖) k') = 0}.indicator 1 ω₁ *
          ENNReal.ofReal (Real.exp (-s₀ * I₁_fn ‖x‖ (M₁ ω₁))) :=
      (measurable_const.indicator (hm_cyl M₁ hM₁.measurable R₁)).mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul
            (hI₁m.comp (measurable_const.prodMk hM₁.measurable)))).ennreal_ofReal
    rw [hrew, lintegral_const_mul _ hm_f1]
  simp_rw [hinner_fact]
  have hm_f2' : Measurable fun ω₂ : Ω ↦
      {ω' | ∀ k', M₂ ω' (cylState (R₂ k' ‖x‖) k') = 0}.indicator 1 ω₂ *
        ENNReal.ofReal (Real.exp (-s₀ * I₂_fn ‖x‖ (M₂ ω₂))) :=
    (measurable_const.indicator (hm_cyl M₂ hM₂.measurable R₂)).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hI₂m.comp (measurable_const.prodMk hM₂.measurable)))).ennreal_ofReal
  rw [lintegral_mul_const _ (hm_f2'.const_mul _), lintegral_const_mul _ hm_f2']
  have hAL' : 0 < (pp .los).1 := by simp [pp, hAL]
  have hANL' : 0 < (pp .nlos).1 := by simp [pp, hANL]
  have hR1_los : 0 < R₁ .los ‖x‖ := associationExclusionRadius_pos hw₁ hAk hw₁ hAL' hx
  have hR1_nlos : 0 < R₁ .nlos ‖x‖ := associationExclusionRadius_pos hw₁ hAk hw₁ hANL' hx
  have hR2_los : 0 < R₂ .los ‖x‖ := associationExclusionRadius_pos hw₁ hAk hw₂ hAL' hx
  have hR2_nlos : 0 < R₂ .nlos ‖x‖ := associationExclusionRadius_pos hw₁ hAk hw₂ hANL' hx
  have hprod2 : 0 ≤ (∏ k' : LinkState, thinnedStateVoidProb lam₂ β k' (R₂ k' ‖x‖)) *
      tierExteriorShotNoiseLaplace lam₂ β θ₂ M m A_L α_L A_NL α_NL w₂
        (R₂ .los ‖x‖) (R₂ .nlos ‖x‖) s₀ :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (thinnedStateVoidProb_pos _ _ _ _).le)
      (tierExteriorShotNoiseLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _).le
  rw [lintegral_void_mul_exp_shotNoise hM₁ hlam₁ hβ hθ₁0 hθ₁2π hM hm hAL.le hANL.le hw₁.le
      hαL_exp hαNL_exp hs₀ hR1_los hR1_nlos,
    lintegral_void_mul_exp_shotNoise hM₂ hlam₂ hβ hθ₂0 hθ₂2π hM hm hAL.le hANL.le hw₂.le
      hαL_exp hαNL_exp hs₀ hR2_los hR2_nlos,
    mul_assoc, ← ENNReal.ofReal_mul hprod2, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1; dsimp only [twoTierCoveragePhi, s₀]; ring

/-- Master Campbell–Slivnyak–Mecke and independent-restriction PGFL evaluation for two-tier
marked base-station Poisson point processes (`M₁` serving tier, `M₂` other tier) in link state
`k`. -/
theorem markedPpp_twoTier_sinrCoverage_sub_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₁ M₂ : Ω → Measure MarkedBsPoint}
    {lam₁ lam₂ β θ₁ θ₂ M m A_L α_L A_NL α_NL w₁ w₂ G_serv N₀ γ : ℝ}
    (hM₁ : TauCeti.Probability.IsPoissonRandomMeasure P M₁ (tierMarkedIntensity lam₁ β θ₁))
    (hM₂ : TauCeti.Probability.IsPoissonRandomMeasure P M₂ (tierMarkedIntensity lam₂ β θ₂))
    (hIndep : IndepFun M₁ M₂ P)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hβ : 0 ≤ β)
    (hθ₁0 : 0 ≤ θ₁) (hθ₁2π : θ₁ ≤ 2 * π) (hθ₂0 : 0 ≤ θ₂) (hθ₂2π : θ₂ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (_hαL : 0 < α_L) (hANL : 0 < A_NL)
    (_hαNL : 0 < α_NL) (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hG : 0 < G_serv) (hN0 : 0 < N₀) (hγ : 0 ≤ γ)
    (k : LinkState) :
    let pp := tierPathParams A_L α_L A_NL α_NL
    let R₁ (k' : LinkState) (r : ℝ) :=
      associationExclusionRadius w₁ (pp k).1 (pp k).2 w₁ (pp k').1 (pp k').2 r
    let R₂ (k' : LinkState) (r : ℝ) :=
      associationExclusionRadius w₁ (pp k).1 (pp k).2 w₂ (pp k').1 (pp k').2 r
    (∫⁻ ω, (M₁ ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
        (∀ k' : LinkState, (M₁ ω - Measure.dirac p)
          (Metric.ball 0 (R₁ k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        (∀ k' : LinkState, M₂ ω (Metric.ball 0 (R₂ k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        γ < (w₁ * G_serv * p.2.2.2 * pathLossGain A_L α_L A_NL α_NL k ‖p.1‖) /
              (tierShotNoiseInterference (fun ω' ↦ M₁ ω' - Measure.dirac p) w₁ 1
                  M m A_L α_L A_NL α_NL ω +
               tierShotNoiseInterference M₂ w₂ 1 M m A_L α_L A_NL α_NL ω + N₀)} ∂P) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (
        Real.exp (-sinrLaplaceArg γ w₁ 1 G_serv (pp k).1 (pp k).2 r * N₀) *
        (tierExteriorShotNoiseLaplace lam₁ β θ₁ M m A_L α_L A_NL α_NL w₁
          (R₁ .los r) (R₁ .nlos r) (sinrLaplaceArg γ w₁ 1 G_serv (pp k).1 (pp k).2 r) *
         tierExteriorShotNoiseLaplace lam₂ β θ₂ M m A_L α_L A_NL α_NL w₂
          (R₂ .los r) (R₂ .nlos r) (sinrLaplaceArg γ w₁ 1 G_serv (pp k).1 (pp k).2 r)) *
        (2 * π * lam₁ * r * linkStateProb β k r *
          (∏ k' : LinkState, thinnedStateVoidProb lam₁ β k' (R₁ k' r)) *
          (∏ k' : LinkState, thinnedStateVoidProb lam₂ β k' (R₂ k' r)))) := by
  intro pp R₁ R₂
  classical
  have : IsProbabilityMeasure P := hM₁.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map M₁) :=
    (Measure.isProbabilityMeasure_map_iff hM₁.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map M₂) :=
    (Measure.isProbabilityMeasure_map_iff hM₂.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (beamGainMeasure θ₁) :=
    isProbabilityMeasure_beamGainMeasure hθ₁0 hθ₁2π
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hRm (w' : ℝ) (k' : LinkState) : Measurable (fun r : ℝ ↦
      associationExclusionRadius w₁ (pp k).1 (pp k).2 w' (pp k').1 (pp k').2 r) := by
    simp_rw [associationExclusionRadius_def]
    exact measurable_const.mul (measurable_id.pow_const _)
  let Λ₁ := tierMarkedIntensity lam₁ β θ₁
  let Λ₂ := tierMarkedIntensity lam₂ β θ₂
  let S₁ := spanningSets Λ₁
  let S₂ := spanningSets Λ₂
  let I₁_fn := radialExteriorShotNoise w₁ M m A_L α_L A_NL α_NL S₁ (R₁ .los) (R₁ .nlos)
  let I₂_fn := radialExteriorShotNoise w₂ M m A_L α_L A_NL α_NL S₂ (R₂ .los) (R₂ .nlos)
  have hI₁m : Measurable (fun q : ℝ × Measure MarkedBsPoint ↦ I₁_fn q.1 q.2) :=
    measurable_radialExteriorShotNoise w₁ M m A_L α_L A_NL α_NL S₁
      (fun n ↦ measurableSet_spanningSets Λ₁ n) (hRm w₁ .los) (hRm w₁ .nlos)
  have hI₂m : Measurable (fun q : ℝ × Measure MarkedBsPoint ↦ I₂_fn q.1 q.2) :=
    measurable_radialExteriorShotNoise w₂ M m A_L α_L A_NL α_NL S₂
      (fun n ↦ measurableSet_spanningSets Λ₂ n) (hRm w₂ .los) (hRm w₂ .nlos)
  let pl : ℝ → ℝ := fun r ↦ pathLossGain A_L α_L A_NL α_NL k r
  have hpl_m : Measurable pl := by
    cases k <;> simp only [pl, pathLossGain_los, pathLossGain_nlos] <;>
      exact measurable_const.mul (measurable_id.pow_const _)
  have hcond_m := measurableSet_twoTierCondPred (hRm w₁) (hRm w₂) hI₁m hI₂m hpl_m w₁ G_serv N₀ γ k
  let H : MarkedBsPoint × Measure MarkedBsPoint × Measure MarkedBsPoint → ℝ≥0∞ :=
    ({q | twoTierCondPred R₁ R₂ I₁_fn I₂_fn pl w₁ G_serv N₀ γ k q}).indicator 1
  have hHm : Measurable H := measurable_const.indicator hcond_m
  let Ψ : MarkedBsPoint × Measure MarkedBsPoint → Measure MarkedBsPoint :=
    {q : MarkedBsPoint × Measure MarkedBsPoint | ∀ n, q.2 (S₁ n) < ∞}.indicator
      (fun q ↦ q.2 - Measure.dirac q.1)
  have hΨ : Measurable Ψ := Measure.measurable_indicator_forall_lt_top_sub_dirac
    (fun n ↦ measurableSet_spanningSets Λ₁ n) (iUnion_spanningSets Λ₁)
  let K : MarkedBsPoint × Measure MarkedBsPoint × Measure MarkedBsPoint → ℝ≥0∞ :=
    fun q ↦ H (q.1, Ψ (q.1, q.2.1), q.2.2)
  have hKm : Measurable K := hHm.comp (measurable_fst.prodMk
    ((hΨ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)))
  let Gₙ (n : ℕ) (μ : Measure MarkedBsPoint × Measure MarkedBsPoint) : ℝ≥0∞ :=
    {p : Measure MarkedBsPoint × Measure MarkedBsPoint | p.2 (S₁ n) < ∞}.indicator
      (fun p ↦ ∫⁻ x in S₁ n, K (x, p.2, p.1) ∂p.2) (μ.2, μ.1)
  have hG_iSup (μ₁ μ₂ : Measure MarkedBsPoint) (hfin : ∀ n, μ₁ (S₁ n) < ∞) :
      (⨆ n, Gₙ n (μ₁, μ₂)) = ∫⁻ p, K (p, μ₁, μ₂) ∂μ₁ := by
    simp_rw [show ∀ n, Gₙ n (μ₁, μ₂) = ∫⁻ p, (S₁ n).indicator
        (fun x ↦ K (x, μ₁, μ₂)) p ∂μ₁ from fun n ↦ by
      dsimp only [Gₙ]
      rw [indicator_of_mem (hfin n), lintegral_indicator (measurableSet_spanningSets Λ₁ n)]]
    have hm (n : ℕ) : Measurable ((S₁ n).indicator fun x ↦ K (x, μ₁, μ₂)) :=
      (hKm.comp (measurable_id.prodMk measurable_const)).indicator (measurableSet_spanningSets Λ₁ n)
    have hmono : Monotone fun n x ↦ (S₁ n).indicator (fun x ↦ K (x, μ₁, μ₂)) x :=
      fun a b hab x ↦ by
        by_cases hxa : x ∈ S₁ a
        · dsimp only; rw [indicator_of_mem hxa, indicator_of_mem (monotone_spanningSets Λ₁ hab hxa)]
        · dsimp only; rw [indicator_of_notMem hxa]; exact bot_le
    rw [← lintegral_iSup hm hmono]; refine lintegral_congr fun x ↦ ?_
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets Λ₁]; trivial : x ∈ _)
    exact le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ x)
      (le_iSup_of_le n₀ (by rw [indicator_of_mem hn₀]))
  let G (μ : Measure MarkedBsPoint × Measure MarkedBsPoint) : ℝ≥0∞ := ⨆ n, Gₙ n μ
  have hG_meas : Measurable G := Measurable.iSup fun n ↦
    (Measure.measurable_indicator_lt_top_setLIntegral_param (measurableSet_spanningSets Λ₁ n)
      (hKm.comp ((measurable_fst.comp measurable_snd).prodMk ((measurable_snd.comp
        measurable_snd).prodMk measurable_fst)))).comp measurable_swap
  have hS₁fin : ∀ᵐ ω ∂P, ∀ n, M₁ ω (S₁ n) < ∞ := ae_all_iff.mpr fun n ↦
    hM₁.ae_lt_top (measurableSet_spanningSets Λ₁ n) (measure_spanningSets_lt_top Λ₁ n)
  have hS₂fin : ∀ᵐ ω ∂P, ∀ n, M₂ ω (S₂ n) < ∞ := ae_all_iff.mpr fun n ↦
    hM₂.ae_lt_top (measurableSet_spanningSets Λ₂ n) (measure_spanningSets_lt_top Λ₂ n)
  let Z : Set MarkedBsPoint := {q : MarkedBsPoint | q.2.2.2 ≤ 0}
  have hZ : MeasurableSet Z := measurableSet_le
    (measurable_snd.comp (measurable_snd.comp measurable_snd)) measurable_const
  have hae_Z {lam' θ' : ℝ} {M' : Ω → Measure MarkedBsPoint}
      (hM' : TauCeti.Probability.IsPoissonRandomMeasure P M' (tierMarkedIntensity lam' β θ')) :
      ∀ᵐ ω ∂P, M' ω Z = 0 := by
    have h0 : (∫⁻ ω, M' ω Z ∂P) = 0 := by
      rw [← lintegral_congr fun ω ↦ lintegral_indicator_one hZ,
        hM'.lintegral_lintegral_eq (measurable_one.indicator hZ),
        lintegral_indicator_one hZ, tierMarkedIntensity_fading_nonpos_null]
    exact lintegral_eq_zero_iff ((Measure.measurable_coe hZ).comp hM'.measurable) |>.mp h0
  have hLhsEq : (∫⁻ ω, (M₁ ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
        (∀ k' : LinkState, (M₁ ω - Measure.dirac p)
          (Metric.ball 0 (R₁ k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        (∀ k' : LinkState, M₂ ω (Metric.ball 0 (R₂ k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        γ < (w₁ * G_serv * p.2.2.2 * pathLossGain A_L α_L A_NL α_NL k ‖p.1‖) /
              (tierShotNoiseInterference (fun ω' ↦ M₁ ω' - Measure.dirac p) w₁ 1
                  M m A_L α_L A_NL α_NL ω +
               tierShotNoiseInterference M₂ w₂ 1 M m A_L α_L A_NL α_NL ω + N₀)} ∂P) =
      ∫⁻ ω, G (M₁ ω, M₂ ω) ∂P := by
    refine lintegral_congr_ae
        (hS₁fin.and (hS₂fin.and ((hae_Z hM₁).and (hae_Z hM₂))) |>.mono fun ω hω ↦ ?_)
    rcases hω with ⟨hfin1, hfin2, hz1, hz2⟩
    dsimp only [G]
    rw [hG_iSup _ _ hfin1]
    have hsetm : MeasurableSet {p : MarkedBsPoint | K (p, M₁ ω, M₂ ω) = 1} :=
      measurableSet_eq_fun (hKm.comp (measurable_id.prodMk measurable_const)) measurable_const
    have hKeq : (fun p : MarkedBsPoint ↦ K (p, M₁ ω, M₂ ω)) =
        ({p : MarkedBsPoint | K (p, M₁ ω, M₂ ω) = 1}).indicator 1 := by
      ext p; simp only [K, H, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      split_ifs <;> simp_all
    rw [hKeq, lintegral_indicator_one hsetm]
    refine congrArg (M₁ ω) (Set.ext fun p ↦ ?_)
    have hΨp : Ψ (p, M₁ ω) = M₁ ω - Measure.dirac p := by
      dsimp only [Ψ]
      exact indicator_of_mem (show (p, M₁ ω) ∈ {q : MarkedBsPoint × Measure MarkedBsPoint |
        ∀ n, q.2 (S₁ n) < ∞} from hfin1) _
    simp only [K, H, hΨp, Set.mem_ofPred_eq, Set.indicator_apply, Pi.one_apply, ite_eq_left_iff,
      zero_ne_one, imp_false, not_not, twoTierCondPred]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hex1 ↦
      and_congr_right fun hex2 ↦ ?_
    have hI1_eq : I₁_fn ‖p.1‖ (M₁ ω - Measure.dirac p) =
        tierShotNoiseInterference (fun ω' ↦ M₁ ω' - Measure.dirac p) w₁ 1
          M m A_L α_L A_NL α_NL ω := by
      let Ext₁ := exteriorExclusionSet (R₁ .los ‖p.1‖) (R₁ .nlos ‖p.1‖)
      have hfin_sub : ∀ n, (M₁ ω - Measure.dirac p) (S₁ n) < ∞ := fun n ↦
        (Measure.sub_le (S₁ n)).trans_lt (hfin1 n)
      have hz_sub : (M₁ ω - Measure.dirac p) Z = 0 :=
        le_antisymm ((Measure.sub_le Z).trans hz1.le) bot_le
      have hres_eq : (M₁ ω - Measure.dirac p).restrict Ext₁ = M₁ ω - Measure.dirac p := by
        refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
        have hcomp : Ext₁ᶜ = cylState (R₁ .los ‖p.1‖) .los ∪ cylState (R₁ .nlos ‖p.1‖) .nlos := by
          ext ⟨x, k', g, h⟩
          cases k' <;> simp [Ext₁, cylState, mem_compl_iff, mem_exteriorExclusionSet_iff]
        change (M₁ ω - Measure.dirac p) Ext₁ᶜ = 0
        rw [hcomp, measure_union_null_iff]
        exact ⟨hex1 .los, hex1 .nlos⟩
      dsimp only [I₁_fn]
      rw [radialExteriorShotNoise_eq_shotNoise_restrict α_L α_NL hw₁.le hM hm hAL.le hANL.le
          (fun n ↦ measurableSet_spanningSets Λ₁ n) (iUnion_spanningSets Λ₁)
          (monotone_spanningSets Λ₁) (R₁ .los) (R₁ .nlos) ‖p.1‖ hfin_sub hz_sub,
        hres_eq]
      exact tierShotNoiseInterference_const_unit (fun ω' ↦ M₁ ω' - Measure.dirac p)
        w₁ 1 M m A_L α_L A_NL α_NL ω
    have hI2_eq : I₂_fn ‖p.1‖ (M₂ ω) =
        tierShotNoiseInterference M₂ w₂ 1 M m A_L α_L A_NL α_NL ω := by
      let Ext₂ := exteriorExclusionSet (R₂ .los ‖p.1‖) (R₂ .nlos ‖p.1‖)
      have hres_eq : (M₂ ω).restrict Ext₂ = M₂ ω := by
        refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
        have hcomp : Ext₂ᶜ = cylState (R₂ .los ‖p.1‖) .los ∪ cylState (R₂ .nlos ‖p.1‖) .nlos := by
          ext ⟨x, k', g, h⟩
          cases k' <;> simp [Ext₂, cylState, mem_compl_iff, mem_exteriorExclusionSet_iff]
        change (M₂ ω) Ext₂ᶜ = 0
        rw [hcomp, measure_union_null_iff]
        exact ⟨hex2 .los, hex2 .nlos⟩
      dsimp only [I₂_fn]
      rw [radialExteriorShotNoise_eq_shotNoise_restrict α_L α_NL hw₂.le hM hm hAL.le hANL.le
          (fun n ↦ measurableSet_spanningSets Λ₂ n) (iUnion_spanningSets Λ₂)
          (monotone_spanningSets Λ₂) (R₂ .los) (R₂ .nlos) ‖p.1‖ hfin2 hz2,
        hres_eq]
      exact tierShotNoiseInterference_const_unit M₂ w₂ 1 M m A_L α_L A_NL α_NL ω
    rw [hI1_eq, hI2_eq]
  have hSwap : (∫⁻ ω, G (M₁ ω, M₂ ω) ∂P) =
      ∫⁻ μ₂, (∫⁻ ω, ∫⁻ p, H (p, M₁ ω - Measure.dirac p, μ₂) ∂(M₁ ω) ∂P) ∂(P.map M₂) := by
    rw [← lintegral_map hG_meas (hM₁.measurable.prodMk hM₂.measurable),
      (indepFun_iff_map_prod_eq_prod_map_map hM₁.measurable.aemeasurable
        hM₂.measurable.aemeasurable).mp hIndep, lintegral_prod_symm' G hG_meas]
    refine lintegral_congr fun μ₂ ↦ ?_
    rw [lintegral_map (f := fun y ↦ G (y, μ₂))
      (hG_meas.comp (measurable_id.prodMk measurable_const)) hM₁.measurable]
    refine lintegral_congr_ae (hS₁fin.mono fun ω hfin1 ↦ ?_)
    dsimp only [G]; rw [hG_iSup _ _ hfin1]; refine lintegral_congr fun p ↦ ?_
    dsimp only [K, Ψ]
    rw [indicator_of_mem (show (p, M₁ ω) ∈ {q : MarkedBsPoint × Measure MarkedBsPoint |
      ∀ n, q.2 (S₁ n) < ∞} from hfin1)]
  have hMecke (μ₂ : Measure MarkedBsPoint) :
      (∫⁻ ω, ∫⁻ p, H (p, M₁ ω - Measure.dirac p, μ₂) ∂(M₁ ω) ∂P) =
        ∫⁻ p, (∫⁻ ω, H (p, M₁ ω, μ₂) ∂P) ∂Λ₁ := by
    let g : MarkedBsPoint × Measure MarkedBsPoint → ℝ≥0∞ := fun q ↦ H (q.1, q.2, μ₂)
    have hg : Measurable g :=
      hHm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    exact hM₁.lintegral_reduced_mecke hg
  have hSwap2 : (∫⁻ μ₂, (∫⁻ p, (∫⁻ ω, H (p, M₁ ω, μ₂) ∂P) ∂Λ₁) ∂(P.map M₂)) =
      ∫⁻ p, (∫⁻ ω₂, (∫⁻ ω₁, H (p, M₁ ω₁, M₂ ω₂) ∂P) ∂P) ∂Λ₁ := by
    have hm_inner : Measurable fun q : Measure MarkedBsPoint × MarkedBsPoint ↦
        ∫⁻ ω₁, H (q.2, M₁ ω₁, q.1) ∂P :=
      Measurable.lintegral_prod_right' (hHm.comp ((measurable_snd.comp measurable_fst).prodMk
        ((hM₁.measurable.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))))
    rw [lintegral_lintegral_swap hm_inner.aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    have hm_p : Measurable fun μ₂ : Measure MarkedBsPoint ↦ ∫⁻ ω₁, H (p, M₁ ω₁, μ₂) ∂P :=
      Measurable.lintegral_prod_right' (hHm.comp (measurable_const.prodMk
        ((hM₁.measurable.comp measurable_snd).prodMk measurable_fst)))
    exact lintegral_map hm_p hM₂.measurable
  let Φ := twoTierCoveragePhi lam₁ lam₂ β θ₁ θ₂ M m A_L α_L A_NL α_NL w₁ w₂ G_serv N₀ γ k
  have hΦm : Measurable Φ :=
    measurable_twoTierCoveragePhi lam₁ lam₂ β θ₁ θ₂ M m A_L α_L A_NL α_NL w₁ w₂ G_serv N₀ γ k
  rw [hLhsEq, hSwap, lintegral_congr hMecke, hSwap2]
  have hm_outer : Measurable fun p : MarkedBsPoint ↦
      ∫⁻ ω₂, (∫⁻ ω₁, H (p, M₁ ω₁, M₂ ω₂) ∂P) ∂P :=
    Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right'
      (hHm.comp ((measurable_fst.comp measurable_fst).prodMk
        ((hM₁.measurable.comp measurable_snd).prodMk (hM₂.measurable.comp
          (measurable_snd.comp measurable_fst))))))
  rw [show Λ₁ = planarPppIntensity lam₁ ⊗ₘ tierMarkKernel β θ₁ from
    tierMarkedIntensity_def lam₁ β θ₁]
  rw [Measure.lintegral_compProd hm_outer]
  have hMarkEval (x : EuclideanSpace ℝ (Fin 2)) :
      (∫⁻ mark, (∫⁻ ω₂, (∫⁻ ω₁, H ((x, mark), M₁ ω₁, M₂ ω₂) ∂P) ∂P)
          ∂tierMarkKernel β θ₁ x) =
        if 0 < ‖x‖ then ENNReal.ofReal (linkStateProb β k ‖x‖ * Φ ‖x‖) else 0 := by
    have hm_mark : Measurable fun mark : LinkState × (BeamGainPair × ℝ) ↦
        ∫⁻ ω₂, (∫⁻ ω₁, H ((x, mark), M₁ ω₁, M₂ ω₂) ∂P) ∂P :=
      hm_outer.comp measurable_prodMk_left
    rw [lintegral_tierMarkKernel β θ₁ x hm_mark]
    by_cases hx : 0 < ‖x‖
    · simp only [hx, ↓reduceIte]
      rw [Finset.sum_eq_single k (fun k' _ hne ↦ by
        simp [H, twoTierCondPred, hne]) (by simp)]
      have hg_eq (g : BeamGainPair) :
          (∫⁻ h, (∫⁻ ω₂, (∫⁻ ω₁, H ((x, k, g, h), M₁ ω₁, M₂ ω₂) ∂P) ∂P) ∂expMeasure 1) =
            ENNReal.ofReal (Φ ‖x‖) :=
        lintegral_expMeasure_twoTierCondPred hM₁ hM₂ hlam₁ hlam₂ hβ hθ₁0 hθ₁2π hθ₂0 hθ₂2π
          hM hm hAL hANL hαL_exp hαNL_exp hw₁ hw₂ hG hN0 hγ k hx g
      simp_rw [hg_eq, ← Finset.sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg (fun g _ ↦ beamGainProb_nonneg hθ₁0 hθ₁2π g),
        sum_beamGainProb, ENNReal.ofReal_one, one_mul,
        ← ENNReal.ofReal_mul (linkStateProb_nonneg hβ hx.le k)]
    · have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hx) (norm_nonneg x))
      simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun k' _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g _ ↦
        mul_eq_zero_of_right _ (lintegral_eq_zero_iff' (by fun_prop) |>.mpr (ae_of_all _ fun h ↦
          by simp [H, twoTierCondPred, hx0])))
  simp_rw [hMarkEval]
  have hm_rad : Measurable fun r : ℝ ↦
      if 0 < r then ENNReal.ofReal (linkStateProb β k r * Φ r) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (((measurable_linkStateProb β k).mul hΦm).ennreal_ofReal) measurable_const
  rw [planarPppIntensity_def, lintegral_smul_measure, smul_eq_mul,
    show (fun x : EuclideanSpace ℝ (Fin 2) ↦
        if 0 < ‖x‖ then ENNReal.ofReal (linkStateProb β k ‖x‖ * Φ ‖x‖) else 0) =
      fun x ↦ (fun r : ℝ ↦ if 0 < r then ENNReal.ofReal (linkStateProb β k r * Φ r) else 0)
        ‖x‖ from rfl,
    lintegral_radial_euclideanFinTwo hm_rad]
  have hpull : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
        if 0 < r then ENNReal.ofReal (linkStateProb β k r * Φ r) else 0) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * linkStateProb β k r * Φ r) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    simp only [hr, ↓reduceIte, ← ENNReal.ofReal_mul hr.le, mul_assoc]
  have hm_base : Measurable fun r : ℝ ↦
      ENNReal.ofReal (r * linkStateProb β k r * Φ r) :=
    ((measurable_id.mul (measurable_linkStateProb β k)).mul hΦm).ennreal_ofReal
  rw [hpull, ← lintegral_const_mul _ hm_base, ← lintegral_const_mul _ (hm_base.const_mul _)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hlam₁]
  congr 1; dsimp only [Φ, twoTierCoveragePhi]; ring

end Papers.arxiv_2201_01037
