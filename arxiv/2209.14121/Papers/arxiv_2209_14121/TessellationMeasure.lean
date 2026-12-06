module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Heerten, Julia Krecklenberg, Christoph
   Thäle, "The proportion of triangles in a class of anisotropic Poisson line tessellations",
   arXiv:2209.14121v1, https://arxiv.org/abs/2209.14121v1, DOI: https://doi.org/10.1017/jpr.2023.45.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14121.TessellationTriBijections

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import PaperLib.Probability.PointProcess.PoissonConfigMeasure

/-!
# Palm Typical-Cell Measure Evaluation and Mecke Formulas

This module connects the deterministic cell-pair and triangle-triple bijections in
`TessellationBijections` and `TessellationTriBijections` to stationary Poisson line processes
`X(γ, G)`:

1. `ae_goodLineConfig`: every stationary Poisson line process `X(γ, G)` with `[IsFiniteMeasure G]`
   almost surely satisfies `GoodLineConfig (X ω)`.
2. `lintegral_lineInter_unitSquare`: area change-of-variables identity for `lineInter` over
   `[0, 1]²`.
3. `palmCellDenominator_eq`: evaluates `palmCellDenominator P X = (γ ^ 2 / 2) * λ` via
   Campbell–Mecke second-order factorial moments.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2209_14121

/-! ### Local finiteness, atomlessness, and `ae_goodLineConfig` -/

instance instIsLocallyFiniteMeasureLineIntensityMeasure (γ : ℝ) (G : Measure ℝ)
    [IsFiniteMeasure G] :
    IsLocallyFiniteMeasure (lineIntensityMeasure γ G) where
  finiteAtNhds q := by
    refine ⟨(univ : Set ℝ) ×ˢ Ioo (q.2 - 1) (q.2 + 1),
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, ⟨by linarith, by linarith⟩⟩, ?_⟩
    rw [lineIntensityMeasure_def, smul_apply, smul_eq_mul, Measure.prod_prod]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (measure_lt_top _ _) (by simp [Real.volume_Ioo]))

instance instNullSingletonClassLineIntensityMeasure (γ : ℝ) (G : Measure ℝ) :
    NullSingletonClass (lineIntensityMeasure γ G) where
  measure_singleton q := by
    rw [lineIntensityMeasure_def, smul_apply, smul_eq_mul,
      show ({q} : Set (ℝ × ℝ)) = ({q.1} : Set ℝ) ×ˢ ({q.2} : Set ℝ) by
        ext p; simp [Prod.ext_iff],
      Measure.prod_prod, Real.volume_singleton, mul_zero, mul_zero]

private lemma ae_of_ae_poissonLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Measure (ℝ × ℝ)} {γ : ℝ} {G : Measure ℝ} [IsFiniteMeasure G]
    (hX : IsStationaryPoissonLineProcess P X γ G)
    {Q : Measure (ℝ × ℝ) → Prop} (hQ : ∀ᵐ μ ∂(lineIntensityMeasure γ G).poissonLaw, Q μ) :
    ∀ᵐ ω ∂P, Q (X ω) := by
  rw [ae_iff] at hQ ⊢
  have hmap : P.map X = (lineIntensityMeasure γ G).poissonLaw := hX.map_eq_poissonLaw
  refine le_antisymm ?_ bot_le
  calc
    P {ω | ¬ Q (X ω)} = P (X ⁻¹' {μ | ¬ Q μ}) := rfl
    _ ≤ (P.map X) {μ | ¬ Q μ} := Measure.le_map_apply hX.measurable.aemeasurable _
    _ = 0 := by rw [hmap, hQ]

private lemma real_inner_normalVec_measure (v : Plane2) (θ : ℝ) :
    ⟪v, normalVec θ⟫_ℝ = -(v 0) * Real.sin θ + (v 1) * Real.cos θ := by
  rw [normalVec_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

private def concurrentTripleFn (q : Fin 3 → ℝ × ℝ) : ℝ≥0∞ :=
  if (q 0).1 ∈ Ico 0 Real.pi ∧ (q 1).1 ∈ Ico 0 Real.pi ∧ (q 2).1 ∈ Ico 0 Real.pi ∧
      (q 0).1 ≠ (q 1).1 ∧ ⟪lineInter (q 0) (q 1), normalVec (q 2).1⟫_ℝ = (q 2).2
  then 1 else 0

private lemma measurable_concurrentTripleFn : Measurable concurrentTripleFn := by
  unfold concurrentTripleFn
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [Set.ofPred_and]
  have h0 : Measurable fun q : Fin 3 → ℝ × ℝ ↦ q 0 := measurable_pi_apply 0
  have h1 : Measurable fun q : Fin 3 → ℝ × ℝ ↦ q 1 := measurable_pi_apply 1
  have h2 : Measurable fun q : Fin 3 → ℝ × ℝ ↦ q 2 := measurable_pi_apply 2
  have hli : Measurable fun q : Fin 3 → ℝ × ℝ ↦ lineInter (q 0) (q 1) :=
    measurable_lineInter_of h0 h1
  have hinn : Measurable fun q : Fin 3 → ℝ × ℝ ↦
      ⟪lineInter (q 0) (q 1), normalVec (q 2).1⟫_ℝ := by
    simp_rw [real_inner_normalVec_measure]
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp hli).neg.mul
      (Real.measurable_sin.comp (measurable_fst.comp h2))).add
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp hli).mul
      (Real.measurable_cos.comp (measurable_fst.comp h2)))
  exact (measurableSet_Ico.preimage (measurable_fst.comp h0)).inter
    ((measurableSet_Ico.preimage (measurable_fst.comp h1)).inter
    ((measurableSet_Ico.preimage (measurable_fst.comp h2)).inter
    ((measurableSet_eq_fun (measurable_fst.comp h0) (measurable_fst.comp h1)).compl.inter
      (measurableSet_eq_fun hinn (measurable_snd.comp h2)))))

private lemma lintegral_concurrentTripleFn_eq_zero (γ : ℝ) (G : Measure ℝ) [IsFiniteMeasure G] :
    (∫⁻ y, concurrentTripleFn y ∂(Measure.pi fun _ : Fin 3 ↦ lineIntensityMeasure γ G)) = 0 := by
  let Λ := lineIntensityMeasure γ G
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ × ℝ) 2
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 3 ↦ Λ)
      (Λ.prod (Measure.pi fun _ : Fin 2 ↦ Λ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ Λ) 2
  rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
  rw [lintegral_prod_symm (fun a ↦ concurrentTripleFn (e.symm a))
    (measurable_concurrentTripleFn.comp e.symm.measurable).aemeasurable]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y' ↦ ?_)
  dsimp only [Pi.zero_apply]
  have he_val : ∀ q₂ : ℝ × ℝ,
      e.symm (q₂, y') 0 = y' 0 ∧ e.symm (q₂, y') 1 = y' 1 ∧ e.symm (q₂, y') 2 = q₂ := by
    intro q₂
    dsimp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth]
    exact ⟨rfl, rfl, rfl⟩
  let v := lineInter (y' 0) (y' 1)
  have hle : (∫⁻ q₂ : ℝ × ℝ, concurrentTripleFn (e.symm (q₂, y')) ∂Λ) ≤
      ∫⁻ q₂ : ℝ × ℝ, {q : ℝ × ℝ | ⟪v, normalVec q.1⟫_ℝ = q.2}.indicator 1 q₂ ∂Λ := by
    refine lintegral_mono fun q₂ ↦ ?_
    obtain ⟨h0, h1, h2⟩ := he_val q₂
    dsimp only [concurrentTripleFn, v]
    rw [h0, h1, h2]
    split_ifs with hcond
    · rw [indicator_of_mem hcond.2.2.2.2]; exact le_rfl
    · exact zero_le
  refine le_antisymm (hle.trans_eq ?_) zero_le
  dsimp only [Λ]
  rw [lineIntensityMeasure_def, lintegral_smul_measure, lintegral_prod]
  · simp_rw [show ∀ θ₂ : ℝ,
        (∫⁻ d₂ : ℝ, {q : ℝ × ℝ | ⟪v, normalVec q.1⟫_ℝ = q.2}.indicator (1 : ℝ × ℝ → ℝ≥0∞)
          (θ₂, d₂) ∂volume) = 0 from fun θ₂ ↦ by
        rw [show (fun d₂ : ℝ ↦ {q : ℝ × ℝ | ⟪v, normalVec q.1⟫_ℝ = q.2}.indicator
            (1 : ℝ × ℝ → ℝ≥0∞) (θ₂, d₂)) =
            ({⟪v, normalVec θ₂⟫_ℝ} : Set ℝ).indicator 1 by
          ext d₂
          simp only [indicator_apply, mem_ofPred_eq, mem_singleton_iff, Pi.one_apply, eq_comm],
          lintegral_indicator_one (measurableSet_singleton _), Real.volume_singleton]]
    simp
  · refine (Measurable.indicator measurable_const ?_).aemeasurable
    refine measurableSet_eq_fun ?_ measurable_snd
    simp_rw [real_inner_normalVec_measure]
    exact ((Real.measurable_sin.comp measurable_fst).const_mul _).add
      ((Real.measurable_cos.comp measurable_fst).const_mul _)

private lemma singleton_le_setLIntegral_of_one_le {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {μ : Measure α} {B : Set α} {x : α} (hxB : x ∈ B) (hx : 1 ≤ μ {x}) (g : α → ℝ≥0∞) :
    g x ≤ ∫⁻ y in B, g y ∂μ := by
  calc
    g x = g x * 1 := (mul_one _).symm
    _ ≤ g x * μ {x} := mul_le_mul_of_nonneg_left hx zero_le
    _ = ∫⁻ y in ({x} : Set α), g y ∂μ := by
      rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
        smul_eq_mul, mul_comm]
    _ ≤ ∫⁻ y in B, g y ∂μ :=
      lintegral_mono' (Measure.restrict_mono (singleton_subset_iff.mpr hxB) le_rfl) le_rfl

/-- Every stationary Poisson line process `X(γ, G)` with `[IsFiniteMeasure G]` almost surely
satisfies `GoodLineConfig (X ω)`. -/
theorem ae_goodLineConfig {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Measure (ℝ × ℝ)} {γ : ℝ} {G : Measure ℝ} [IsFiniteMeasure G]
    (hX : IsStationaryPoissonLineProcess P X γ G) :
    ∀ᵐ ω ∂P, GoodLineConfig (X ω) := by
  have hreg := ae_of_ae_poissonLaw hX
    (ae_isSimpleLocallyFiniteIntegerValued_poissonLaw (lineIntensityMeasure γ G))
  have hC_meas : MeasurableSet ((Ico 0 Real.pi ×ˢ (univ : Set ℝ))ᶜ) :=
    (measurableSet_Ico.prod MeasurableSet.univ).compl
  have hsupp_int : (∫⁻ ω, X ω ((Ico 0 Real.pi ×ˢ (univ : Set ℝ))ᶜ) ∂P) = 0 := by
    have hcamp := hX.lintegral_lintegral_eq
      (measurable_const.indicator hC_meas :
        Measurable ((Ico 0 Real.pi ×ˢ (univ : Set ℝ))ᶜ.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞))))
    simp_rw [lintegral_indicator hC_meas, setLIntegral_const, one_mul] at hcamp
    rw [hcamp, lineIntensityMeasure_def, smul_apply, smul_eq_mul,
      show (Ico 0 Real.pi ×ˢ (univ : Set ℝ))ᶜ = (Ico 0 Real.pi)ᶜ ×ˢ (univ : Set ℝ) by
        ext p; simp,
      Measure.prod_prod, Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self,
      measure_empty, zero_mul, mul_zero]
  have hsupp : ∀ᵐ ω ∂P, X ω ((Ico 0 Real.pi ×ˢ (univ : Set ℝ))ᶜ) = 0 :=
    (lintegral_eq_zero_iff ((Measure.measurable_coe hC_meas).comp hX.measurable)).mp hsupp_int
  let B : ℕ → Set (ℝ × ℝ) := fun n ↦ Metric.closedBall (0 : ℝ × ℝ) n
  let F_tr : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun p ↦
    if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
    then concurrentTripleFn ![p.1, p.2.1, p.2.2] else 0
  have hF_tr : Measurable F_tr := by
    refine Measurable.ite ?_ ?_ measurable_const
    · simp only [Set.ofPred_and]
      exact (measurableSet_eq_fun measurable_fst measurable_snd.fst).compl.inter
        ((measurableSet_eq_fun measurable_fst measurable_snd.snd).compl.inter
          (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd).compl)
    · refine measurable_concurrentTripleFn.comp ?_
      rw [measurable_pi_iff]
      intro i
      fin_cases i
      · exact measurable_fst
      · exact measurable_snd.fst
      · exact measurable_snd.snd
  let T1 : ℕ → ((ℝ × ℝ) × (ℝ × ℝ)) × Measure (ℝ × ℝ) → ℝ≥0∞ := fun n p ↦
    {q : ((ℝ × ℝ) × (ℝ × ℝ)) × Measure (ℝ × ℝ) | q.2 (B n) < ∞}.indicator
      (fun q ↦ ∫⁻ q₂ in B n, F_tr (q.1.1, q.1.2, q₂) ∂q.2) p
  let T2 : ℕ → (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ≥0∞ := fun n p ↦
    {q : (ℝ × ℝ) × Measure (ℝ × ℝ) | q.2 (B n) < ∞}.indicator
      (fun q ↦ ∫⁻ q₁ in B n, T1 n ((q.1, q₁), q.2) ∂q.2) p
  let T3 : ℕ → Measure (ℝ × ℝ) → ℝ≥0∞ := fun n μ ↦
    {ν : Measure (ℝ × ℝ) | ν (B n) < ∞}.indicator
      (fun ν ↦ ∫⁻ q₀ in B n, T2 n (q₀, ν) ∂ν) μ
  have hT1 : ∀ n, Measurable (T1 n) := fun n ↦
    Measure.measurable_indicator_lt_top_setLIntegral_param measurableSet_closedBall
      (hF_tr.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.fst)))
  have hT2 : ∀ n, Measurable (T2 n) := fun n ↦
    Measure.measurable_indicator_lt_top_setLIntegral_param measurableSet_closedBall
      ((hT1 n).comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))
  have hT3 : ∀ n, Measurable (T3 n) := fun n ↦
    Measure.measurable_indicator_lt_top_setLIntegral measurableSet_closedBall
      ((hT2 n).comp (measurable_fst.prodMk measurable_snd))
  have hno3_n : ∀ n : ℕ, ∀ᵐ ω ∂P, T3 n (X ω) = 0 := fun n ↦ by
    refine (lintegral_eq_zero_iff ((hT3 n).comp hX.measurable)).mp
      (le_antisymm ?_ zero_le)
    calc
      ∫⁻ ω, T3 n (X ω) ∂P ≤ ∫⁻ ω, factorialLIntegral 3 (X ω) concurrentTripleFn ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases hfin : X ω (B n) < ∞
        · have hT3_eq : T3 n (X ω) = ∫⁻ q₀ in B n, T2 n (q₀, X ω) ∂(X ω) := by
            dsimp only [T3]
            rw [indicator_of_mem (show X ω ∈ {ν : Measure (ℝ × ℝ) | ν (B n) < ∞} from hfin)]
          rw [hT3_eq, factorialLIntegral_succ]
          refine (setLIntegral_le_lintegral (B n) _).trans (lintegral_mono fun q₀ ↦ ?_)
          have hT2_eq : T2 n (q₀, X ω) = ∫⁻ q₁ in B n, T1 n ((q₀, q₁), X ω) ∂(X ω) := by
            dsimp only [T2]
            rw [indicator_of_mem
              (show (q₀, X ω) ∈ {q : (ℝ × ℝ) × Measure (ℝ × ℝ) | q.2 (B n) < ∞} from hfin)]
          rw [hT2_eq, factorialLIntegral_succ]
          have hT1_rew : ∀ q₁, T1 n ((q₀, q₁), X ω) = ∫⁻ q₂ in B n, F_tr (q₀, q₁, q₂) ∂(X ω) :=
            fun q₁ ↦ by
              dsimp only [T1]
              rw [indicator_of_mem
                (show ((q₀, q₁), X ω) ∈
                    {q : ((ℝ × ℝ) × (ℝ × ℝ)) × Measure (ℝ × ℝ) | q.2 (B n) < ∞} from hfin)]
          simp_rw [hT1_rew]
          calc
            (∫⁻ q₁ in B n, ∫⁻ q₂ in B n, F_tr (q₀, q₁, q₂) ∂(X ω) ∂(X ω))
              = ∫⁻ q₁ in B n, ({q₀} : Set (ℝ × ℝ))ᶜ.indicator
                  (fun q₁ ↦ ∫⁻ q₂ in B n, F_tr (q₀, q₁, q₂) ∂(X ω)) q₁ ∂(X ω) := by
                refine setLIntegral_congr_fun measurableSet_closedBall fun q₁ _ ↦ ?_
                by_cases h01 : q₀ = q₁
                · subst h01; simp [F_tr]
                · rw [indicator_of_mem (mem_compl_singleton_iff.mpr (Ne.symm h01))]
            _ ≤ ∫⁻ q₁ in ({q₀} : Set (ℝ × ℝ))ᶜ,
                  ∫⁻ q₂ in B n, F_tr (q₀, q₁, q₂) ∂(X ω) ∂(X ω) := by
                rw [← lintegral_indicator (measurableSet_singleton q₀).compl]
                exact setLIntegral_le_lintegral (B n) _
            _ ≤ ∫⁻ q₁ in ({q₀} : Set (ℝ × ℝ))ᶜ,
                  factorialLIntegral 1 ((X ω).restrict {q₀}ᶜ |>.restrict {q₁}ᶜ)
                    (fun y ↦ concurrentTripleFn (Fin.cons q₀ (Fin.cons q₁ y))) ∂(X ω) := by
                refine setLIntegral_mono' (measurableSet_singleton q₀).compl fun q₁ hq₁ ↦ ?_
                rw [factorialLIntegral_one]
                have heq : (fun q₂ ↦ F_tr (q₀, q₁, q₂)) =
                    ({q₀}ᶜ ∩ {q₁}ᶜ : Set (ℝ × ℝ)).indicator
                      (fun q₂ ↦ concurrentTripleFn (Fin.cons q₀ (Fin.cons q₁ (fun _ ↦ q₂)))) := by
                  ext q₂
                  by_cases h01 : q₀ = q₁
                  · exact absurd h01.symm (mem_compl_singleton_iff.mp hq₁)
                  · by_cases h02 : q₀ = q₂ <;> by_cases h12 : q₁ = q₂
                    · simp [F_tr, h02, h12]
                    · simp [F_tr, h02, h12]
                    · simp [F_tr, h02, h12]
                    · have hmem : q₂ ∈ ({q₀}ᶜ ∩ {q₁}ᶜ : Set (ℝ × ℝ)) :=
                        ⟨mem_compl_singleton_iff.mpr (Ne.symm h02),
                          mem_compl_singleton_iff.mpr (Ne.symm h12)⟩
                      rw [indicator_of_mem hmem]
                      simp only [F_tr, h01, h02, h12, ne_eq, not_false_eq_true, and_self,
                        ↓reduceIte]
                      congr 1; funext i; fin_cases i <;> rfl
                rw [heq]
                refine (setLIntegral_le_lintegral (B n) _).trans ?_
                rw [lintegral_indicator ((measurableSet_singleton q₀).compl.inter
                    (measurableSet_singleton q₁).compl),
                  inter_comm,
                  ← Measure.restrict_restrict (measurableSet_singleton q₁).compl]
        · dsimp only [T3]
          rw [indicator_of_notMem (show X ω ∉ {ν : Measure (ℝ × ℝ) | ν (B n) < ∞} from hfin)]
          exact zero_le
      _ = ∫⁻ y, concurrentTripleFn y ∂(Measure.pi fun _ : Fin 3 ↦ lineIntensityMeasure γ G) :=
        hX.lintegral_factorialLIntegral 3 measurable_concurrentTripleFn
      _ = 0 := lintegral_concurrentTripleFn_eq_zero γ G
  filter_upwards [hreg, hsupp, ae_all_iff.mpr hno3_n] with ω ⟨hlf, hint, hsimp⟩ hω_supp hω_no3
  refine ⟨hint, hlf, hsimp, hω_supp, ?_⟩
  intro L₀ hL₀ L₁ hL₁ L₂ hL₂ h01 h02 h12
  by_contra hne_empty
  obtain ⟨v, ⟨hv0, hv1⟩, hv2⟩ := nonempty_iff_ne_empty.mpr hne_empty
  have hangle01 : L₀.angle ≠ L₁.angle := by
    intro heq
    have hd : L₀.dist = L₁.dist := by
      rw [mem_lineSet_iff] at hv0 hv1
      rw [← hv0, ← hv1, heq]
    exact h01 (PlanarLine.ext heq hd)
  have hv_inter : v = lineInter (L₀.angle, L₀.dist) (L₁.angle, L₁.dist) :=
    lineInter_eq_of_mem hangle01 hv0 hv1
  let q₀ := (L₀.angle, L₀.dist)
  let q₁ := (L₁.angle, L₁.dist)
  let q₂ := (L₂.angle, L₂.dist)
  have hq₀₁ : q₀ ≠ q₁ := fun h ↦
    h01 (PlanarLine.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hq₀₂ : q₀ ≠ q₂ := fun h ↦
    h02 (PlanarLine.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hq₁₂ : q₁ ≠ q₂ := fun h ↦
    h12 (PlanarLine.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hfn : F_tr (q₀, q₁, q₂) = 1 := by
    dsimp only [F_tr, concurrentTripleFn, q₀, q₁, q₂]
    split_ifs with h1 h2
    · rfl
    · exfalso; apply h2
      refine ⟨⟨L₀.angle_nonneg, L₀.angle_lt_pi⟩, ⟨L₁.angle_nonneg, L₁.angle_lt_pi⟩, ?_,
        hangle01, ?_⟩
      · simpa using ⟨L₂.angle_nonneg, L₂.angle_lt_pi⟩
      · simpa [← hv_inter] using (mem_lineSet_iff L₂ v).mp hv2
    · exact absurd ⟨hq₀₁, hq₀₂, hq₁₂⟩ h1
  obtain ⟨n, hn⟩ := exists_nat_ge (max (dist q₀ 0) (max (dist q₁ 0) (dist q₂ 0)))
  have hq₀B : q₀ ∈ B n := Metric.mem_closedBall.mpr (le_trans (le_max_left _ _) hn)
  have hq₁B : q₁ ∈ B n :=
    Metric.mem_closedBall.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hq₂B : q₂ ∈ B n :=
    Metric.mem_closedBall.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hfin : X ω (B n) < ∞ := isCompact_closedBall (0 : ℝ × ℝ) n |>.measure_lt_top
  have hone_le : ∀ L ∈ linesOf (X ω), 1 ≤ X ω {(L.angle, L.dist)} := by
    intro L hL
    obtain ⟨m, hm⟩ := hint.exists_eq_natCast (measurableSet_singleton _)
      ((hsimp (L.angle, L.dist)).trans_lt ENNReal.one_lt_top)
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at hm
      exact hL hm
    rw [hm]
    exact_mod_cast Nat.pos_of_ne_zero hm0
  have hge1 : 1 ≤ T3 n (X ω) := by
    have hT3_eq : T3 n (X ω) = ∫⁻ q₀ in B n, T2 n (q₀, X ω) ∂(X ω) := by
      dsimp only [T3]
      rw [indicator_of_mem (show X ω ∈ {ν : Measure (ℝ × ℝ) | ν (B n) < ∞} from hfin)]
    rw [hT3_eq]
    have hT2_rew : ∀ q₀, T2 n (q₀, X ω) = ∫⁻ q₁ in B n, T1 n ((q₀, q₁), X ω) ∂(X ω) :=
      fun q₀ ↦ by
        dsimp only [T2]
        rw [indicator_of_mem
          (show (q₀, X ω) ∈ {q : (ℝ × ℝ) × Measure (ℝ × ℝ) | q.2 (B n) < ∞} from hfin)]
    have hT1_rew : ∀ q₀ q₁, T1 n ((q₀, q₁), X ω) = ∫⁻ q₂ in B n, F_tr (q₀, q₁, q₂) ∂(X ω) :=
      fun q₀ q₁ ↦ by
        dsimp only [T1]
        rw [indicator_of_mem
          (show ((q₀, q₁), X ω) ∈
              {q : ((ℝ × ℝ) × (ℝ × ℝ)) × Measure (ℝ × ℝ) | q.2 (B n) < ∞} from hfin)]
    simp_rw [hT2_rew, hT1_rew]
    refine le_trans ?_ (singleton_le_setLIntegral_of_one_le hq₀B (hone_le L₀ hL₀) _)
    refine le_trans ?_ (singleton_le_setLIntegral_of_one_le hq₁B (hone_le L₁ hL₁) _)
    refine le_trans hfn.symm.le
      (singleton_le_setLIntegral_of_one_le hq₂B (hone_le L₂ hL₂) (fun q₂ ↦ F_tr (q₀, q₁, q₂)))
  rw [hω_no3 n] at hge1
  exact not_le_of_gt zero_lt_one hge1

/-! ### Change-of-variables helpers and `palmCellDenominator_eq` -/

private lemma map_affine_volume {a b : ℝ} (ha : a ≠ 0) :
    Measure.map (fun t : ℝ ↦ a * t + b) volume = ENNReal.ofReal |a|⁻¹ • volume := by
  ext s hs
  have hm : Measurable (fun t : ℝ ↦ a * t + b) :=
    (measurable_const.mul measurable_id).add measurable_const
  rw [Measure.map_apply hm hs, smul_apply, smul_eq_mul,
    show (fun t : ℝ ↦ a * t + b) ⁻¹' s = (· * a) ⁻¹' ((· + b) ⁻¹' s) by
      ext t; simp [mul_comm],
    Real.volume_preimage_mul_right ha, measure_preimage_add_right, abs_inv]

lemma lintegral_comp_affine_volume {a b : ℝ} (ha : a ≠ 0) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ t : ℝ, f (a * t + b) ∂volume) = ENNReal.ofReal |a|⁻¹ * ∫⁻ u : ℝ, f u ∂volume := by
  have hm : Measurable (fun t : ℝ ↦ a * t + b) :=
    (measurable_const.mul measurable_id).add measurable_const
  rw [← lintegral_map hf hm, map_affine_volume ha, lintegral_smul_measure, smul_eq_mul]

private lemma lineInter_coord_zero (θ₀ d₀ θ₁ d₁ : ℝ) :
    (lineInter (θ₀, d₀) (θ₁, d₁)) 0 =
      (d₀ * Real.cos θ₁ - d₁ * Real.cos θ₀) / Real.sin (θ₁ - θ₀) := by
  simp [lineInter_def, dirVec_def]
  ring

private lemma lineInter_coord_one (θ₀ d₀ θ₁ d₁ : ℝ) :
    (lineInter (θ₀, d₀) (θ₁, d₁)) 1 =
      (d₀ * Real.sin θ₁ - d₁ * Real.sin θ₀) / Real.sin (θ₁ - θ₀) := by
  simp [lineInter_def, dirVec_def]
  ring

/-- Area change-of-variables identity for `lineInter (θ₀, d₀) (θ₁, d₁) ∈ [0, 1]²`. -/
lemma lintegral_lineInter_unitSquare {θ₀ θ₁ : ℝ} (hsin : Real.sin (θ₁ - θ₀) ≠ 0) :
    (∫⁻ d₀ : ℝ, ∫⁻ d₁ : ℝ,
        unitSquare.indicator (1 : Plane2 → ℝ≥0∞) (lineInter (θ₀, d₀) (θ₁, d₁)) ∂volume ∂volume) =
      ENNReal.ofReal |Real.sin (θ₁ - θ₀)| := by
  classical
  have heq_ite : ∀ p : Plane2,
      unitSquare.indicator (1 : Plane2 → ℝ≥0∞) p =
        (Icc (0 : ℝ) 1).indicator 1 (p 0) * (Icc (0 : ℝ) 1).indicator 1 (p 1) := by
    intro p
    rw [indicator_apply, Pi.one_apply]
    split_ifs with hp
    · rw [mem_unitSquare_iff] at hp
      simp [hp.1, hp.2]
    · rw [mem_unitSquare_iff, not_and_or] at hp
      rcases hp with h0 | h1
      · simp [h0]
      · simp [h1]
  have hmIcc : Measurable (fun u : ℝ ↦ (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) u) :=
    measurable_const.indicator measurableSet_Icc
  have hIcc_vol : (∫⁻ u : ℝ, (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) u ∂volume) = 1 := by
    rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  by_cases hc : Real.cos θ₀ ≠ 0
  · let a₁ : ℝ := -(Real.cos θ₀) / Real.sin (θ₁ - θ₀)
    have ha₁ : a₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hsin
    have ha₁_inv : |a₁|⁻¹ = |Real.sin (θ₁ - θ₀)| / |Real.cos θ₀| := by
      dsimp [a₁]
      rw [abs_div, abs_neg, inv_div]
    have hinner : ∀ d₀ : ℝ,
        (∫⁻ d₁ : ℝ,
          unitSquare.indicator (1 : Plane2 → ℝ≥0∞) (lineInter (θ₀, d₀) (θ₁, d₁)) ∂volume) =
        ENNReal.ofReal (|Real.sin (θ₁ - θ₀)| / |Real.cos θ₀|) *
          ∫⁻ x : ℝ, (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) x *
            (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)
              ((d₀ + x * Real.sin θ₀) / Real.cos θ₀) ∂volume := by
      intro d₀
      let b₁ : ℝ := d₀ * Real.cos θ₁ / Real.sin (θ₁ - θ₀)
      have heq_f : ∀ d₁ : ℝ,
          unitSquare.indicator (1 : Plane2 → ℝ≥0∞) (lineInter (θ₀, d₀) (θ₁, d₁)) =
          (fun x : ℝ ↦ (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) x *
            (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) ((d₀ + x * Real.sin θ₀) / Real.cos θ₀))
            (a₁ * d₁ + b₁) := by
        intro d₁
        rw [heq_ite, lineInter_coord_zero, lineInter_coord_one]
        have hx_eq : (d₀ * Real.cos θ₁ - d₁ * Real.cos θ₀) / Real.sin (θ₁ - θ₀) =
            a₁ * d₁ + b₁ := by
          dsimp [a₁, b₁]; ring
        have hy_eq : (d₀ * Real.sin θ₁ - d₁ * Real.sin θ₀) / Real.sin (θ₁ - θ₀) =
            (d₀ + (a₁ * d₁ + b₁) * Real.sin θ₀) / Real.cos θ₀ := by
          dsimp [a₁, b₁]
          field_simp [hc, hsin]
          rw [Real.sin_sub]
          ring
        rw [hx_eq, hy_eq]
      simp_rw [heq_f]
      have hm_in : Measurable fun x : ℝ ↦
          (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) x *
            (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) ((d₀ + x * Real.sin θ₀) / Real.cos θ₀) :=
        hmIcc.mul
          (hmIcc.comp ((measurable_const.add (measurable_id.mul measurable_const)).div_const _))
      rw [lintegral_comp_affine_volume ha₁ hm_in, ha₁_inv]
    simp_rw [hinner]
    have hm_prod1 : Measurable fun p : ℝ × ℝ ↦
        (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) p.1 *
          (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) ((p.2 + p.1 * Real.sin θ₀) / Real.cos θ₀) :=
      (hmIcc.comp measurable_fst).mul
        (hmIcc.comp ((measurable_snd.add (measurable_fst.mul measurable_const)).div_const _))
    have hm_swap1 : Measurable (Function.uncurry fun d₀ x : ℝ ↦
        (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) x *
          (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) ((d₀ + x * Real.sin θ₀) / Real.cos θ₀)) :=
      hm_prod1.comp measurable_swap
    rw [lintegral_const_mul _ (Measurable.lintegral_prod_left' hm_prod1)]
    rw [lintegral_lintegral_swap hm_swap1.aemeasurable]
    have hswap : ∀ x : ℝ,
        (∫⁻ d₀ : ℝ,
          (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) x *
            (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)
              ((d₀ + x * Real.sin θ₀) / Real.cos θ₀) ∂volume) =
        (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) x * ENNReal.ofReal |Real.cos θ₀| := by
      intro x
      have hm_slice : Measurable fun d₀ : ℝ ↦
          (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) ((d₀ + x * Real.sin θ₀) / Real.cos θ₀) :=
        hmIcc.comp ((measurable_id.add measurable_const).div_const _)
      rw [lintegral_const_mul _ hm_slice]
      have haff : (fun d₀ : ℝ ↦ (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)
            ((d₀ + x * Real.sin θ₀) / Real.cos θ₀)) =
          fun d₀ : ℝ ↦ (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)
            ((Real.cos θ₀)⁻¹ * d₀ + x * Real.sin θ₀ / Real.cos θ₀) := by
        ext d₀; congr 1; field_simp [hc]
      rw [haff, lintegral_comp_affine_volume (inv_ne_zero hc) hmIcc, abs_inv, inv_inv, hIcc_vol,
        mul_one]
    simp_rw [hswap]
    rw [lintegral_mul_const _ hmIcc, hIcc_vol, one_mul, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ (abs_ne_zero.mpr hc)]
  · push Not at hc
    have hs : Real.sin θ₀ ≠ 0 := by
      intro hs0
      have h1 := Real.sin_sq_add_cos_sq θ₀
      rw [hs0, hc] at h1
      norm_num at h1
    let a₁ : ℝ := -(Real.sin θ₀) / Real.sin (θ₁ - θ₀)
    have ha₁ : a₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hs) hsin
    have ha₁_inv : |a₁|⁻¹ = |Real.sin (θ₁ - θ₀)| / |Real.sin θ₀| := by
      dsimp [a₁]
      rw [abs_div, abs_neg, inv_div]
    have hinner : ∀ d₀ : ℝ,
        (∫⁻ d₁ : ℝ,
          unitSquare.indicator (1 : Plane2 → ℝ≥0∞) (lineInter (θ₀, d₀) (θ₁, d₁)) ∂volume) =
        ENNReal.ofReal (|Real.sin (θ₁ - θ₀)| / |Real.sin θ₀|) *
          ∫⁻ y : ℝ, (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)
              ((y * Real.cos θ₀ - d₀) / Real.sin θ₀) *
            (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) y ∂volume := by
      intro d₀
      let b₁ : ℝ := d₀ * Real.sin θ₁ / Real.sin (θ₁ - θ₀)
      have heq_f : ∀ d₁ : ℝ,
          unitSquare.indicator (1 : Plane2 → ℝ≥0∞) (lineInter (θ₀, d₀) (θ₁, d₁)) =
          (fun y : ℝ ↦ (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)
              ((y * Real.cos θ₀ - d₀) / Real.sin θ₀) *
            (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) y) (a₁ * d₁ + b₁) := by
        intro d₁
        rw [heq_ite, lineInter_coord_zero, lineInter_coord_one]
        have hy_eq : (d₀ * Real.sin θ₁ - d₁ * Real.sin θ₀) / Real.sin (θ₁ - θ₀) =
            a₁ * d₁ + b₁ := by
          dsimp [a₁, b₁]; ring
        have hx_eq : (d₀ * Real.cos θ₁ - d₁ * Real.cos θ₀) / Real.sin (θ₁ - θ₀) =
            ((a₁ * d₁ + b₁) * Real.cos θ₀ - d₀) / Real.sin θ₀ := by
          dsimp [a₁, b₁]
          field_simp [hs, hsin]
          rw [Real.sin_sub]
          ring
        rw [hx_eq, hy_eq]
      simp_rw [heq_f]
      have hm_in : Measurable fun y : ℝ ↦
          (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) ((y * Real.cos θ₀ - d₀) / Real.sin θ₀) *
            (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) y :=
        (hmIcc.comp (((measurable_id.mul measurable_const).sub measurable_const).div_const _)).mul
          hmIcc
      rw [lintegral_comp_affine_volume ha₁ hm_in, ha₁_inv]
    simp_rw [hinner]
    have hm_prod2 : Measurable fun p : ℝ × ℝ ↦
        (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) ((p.1 * Real.cos θ₀ - p.2) / Real.sin θ₀) *
          (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) p.1 :=
      (hmIcc.comp (((measurable_fst.mul measurable_const).sub measurable_snd).div_const _)).mul
        (hmIcc.comp measurable_fst)
    have hm_swap2 : Measurable (Function.uncurry fun d₀ y : ℝ ↦
        (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) ((y * Real.cos θ₀ - d₀) / Real.sin θ₀) *
          (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) y) :=
      hm_prod2.comp measurable_swap
    rw [lintegral_const_mul _ (Measurable.lintegral_prod_left' hm_prod2)]
    rw [lintegral_lintegral_swap hm_swap2.aemeasurable]
    have hswap : ∀ y : ℝ,
        (∫⁻ d₀ : ℝ,
          (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) ((y * Real.cos θ₀ - d₀) / Real.sin θ₀) *
            (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) y ∂volume) =
        ENNReal.ofReal |Real.sin θ₀| * (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) y := by
      intro y
      have hm_slice : Measurable fun d₀ : ℝ ↦
          (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) ((y * Real.cos θ₀ - d₀) / Real.sin θ₀) :=
        hmIcc.comp ((measurable_const.sub measurable_id).div_const _)
      rw [lintegral_mul_const _ hm_slice]
      have haff : (fun d₀ : ℝ ↦ (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)
            ((y * Real.cos θ₀ - d₀) / Real.sin θ₀)) =
          fun d₀ : ℝ ↦ (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)
            (-(Real.sin θ₀)⁻¹ * d₀ + y * Real.cos θ₀ / Real.sin θ₀) := by
        ext d₀; congr 1; field_simp [hs]; ring
      rw [haff, lintegral_comp_affine_volume (neg_ne_zero.mpr (inv_ne_zero hs)) hmIcc,
        abs_neg, abs_inv, inv_inv, hIcc_vol, mul_one]
    simp_rw [hswap]
    rw [lintegral_const_mul _ hmIcc, hIcc_vol, mul_one, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ (abs_ne_zero.mpr hs)]

private lemma measurePreserving_piFinTwo_prod (Λ : Measure (ℝ × ℝ)) [SigmaFinite Λ] :
    MeasurePreserving (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ × ℝ)
      (Measure.pi fun _ : Fin 2 ↦ Λ) (Λ.prod Λ) := by
  let e := MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ × ℝ
  refine ⟨e.measurable, ?_⟩
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply e.measurable (hs.prod ht)]
  have hpre : e ⁻¹' (s ×ˢ t) = Set.pi univ ![s, t] := by
    ext x
    simp [e, Fin.forall_fin_two]
  rw [hpre, Measure.pi_pi, Fin.prod_univ_two]
  rfl

private lemma measurable_lineInter_pair_unitSquare :
    MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) |
      p.1.1 ∈ Ico 0 Real.pi ∧ p.2.1 ∈ Ico 0 Real.pi ∧ p.1.1 < p.2.1 ∧
        lineInter p.1 p.2 ∈ unitSquare} := by
  simp only [Set.ofPred_and]
  exact (measurableSet_Ico.preimage measurable_fst.fst).inter
    ((measurableSet_Ico.preimage measurable_snd.fst).inter
    ((measurableSet_lt measurable_fst.fst measurable_snd.fst).inter
    ((measurable_lineInter_of measurable_fst measurable_snd) measurableSet_unitSquare)))

lemma continuous_directionalIntensity (G : Measure ℝ) [IsFiniteMeasure G] :
    Continuous (directionalIntensity G) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  refine continuousAt_of_dominated
    (bound := fun _ ↦ (1 : ℝ))
    (hF_meas := Filter.Eventually.of_forall fun θ ↦
      (Real.continuous_sin.comp
        (continuous_const.sub continuous_id)).abs.measurable.aestronglyMeasurable)
    (bound_integrable := integrableOn_const (hs := (measure_lt_top _ _).ne)) ?_ ?_
  · exact Filter.Eventually.of_forall fun θ ↦ Filter.Eventually.of_forall fun θ' ↦ by
      simpa using Real.abs_sin_le_one (θ - θ')
  · exact Filter.Eventually.of_forall fun θ' ↦
      (Real.continuous_sin.comp (continuous_id.sub continuous_const)).abs.continuousAt

private lemma integrableOn_directionalIntensity (G : Measure ℝ) [IsFiniteMeasure G] :
    IntegrableOn (directionalIntensity G) (Ico 0 Real.pi) G := by
  refine Integrable.mono' (g := fun _ ↦ G (Ico 0 Real.pi) |>.toReal)
    (integrableOn_const (hs := (measure_lt_top _ _).ne))
    (continuous_directionalIntensity G).measurable.aestronglyMeasurable ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ico fun θ _ ↦ ?_
    rw [Real.norm_of_nonneg (directionalIntensity_nonneg G θ), directionalIntensity_def]
    calc
      ∫ θ' in Ico 0 Real.pi, |Real.sin (θ - θ')| ∂G
        ≤ ∫ _ in Ico 0 Real.pi, (1 : ℝ) ∂G := by
          refine setIntegral_mono_on (integrableOn_abs_sin_sub G θ)
            (integrableOn_const (hs := (measure_lt_top _ _).ne)) measurableSet_Ico fun θ' _ ↦
            Real.abs_sin_le_one _
      _ = (G (Ico 0 Real.pi)).toReal := by simp [Measure.real]

/-- Evaluates the Palm typical-cell denominator `𝔼 ∑_{c : m(c) ∈ [0, 1]²} 1 = (γ² / 2) λ`. -/
theorem palmCellDenominator_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Measure (ℝ × ℝ)}
    {γ : ℝ} (hγ : 0 ≤ γ) {G : Measure ℝ} [IsFiniteMeasure G]
    (hX : IsStationaryPoissonLineProcess P X γ G) :
    palmCellDenominator P X = (γ ^ 2 / 2) * jointIntersectionIntensity G := by
  classical
  let Λ := lineIntensityMeasure γ G
  let f : (Fin 2 → ℝ × ℝ) → ℝ≥0∞ :=
    {q : Fin 2 → ℝ × ℝ | (q 0).1 ∈ Ico 0 Real.pi ∧ (q 1).1 ∈ Ico 0 Real.pi ∧
      (q 0).1 < (q 1).1 ∧ lineInter (q 0) (q 1) ∈ unitSquare}.indicator
      (1 : (Fin 2 → ℝ × ℝ) → ℝ≥0∞)
  have hf : Measurable f := by
    refine Measurable.indicator measurable_const ?_
    simp only [Set.ofPred_and]
    have h0 : Measurable fun q : Fin 2 → ℝ × ℝ ↦ q 0 := measurable_pi_apply 0
    have h1 : Measurable fun q : Fin 2 → ℝ × ℝ ↦ q 1 := measurable_pi_apply 1
    exact (measurableSet_Ico.preimage (measurable_fst.comp h0)).inter
      ((measurableSet_Ico.preimage (measurable_fst.comp h1)).inter
      ((measurableSet_lt (measurable_fst.comp h0) (measurable_fst.comp h1)).inter
      ((measurable_lineInter_of h0 h1) measurableSet_unitSquare)))
  have hcongr :
      (∫⁻ ω, ({c ∈ tessellationCells (X ω) | ∃ v, IsLexMin c v ∧ v ∈ unitSquare}.encard :
          ℝ≥0∞) ∂P) =
        ∫⁻ ω, factorialLIntegral 2 (X ω) f ∂P :=
    lintegral_congr_ae ((ae_goodLineConfig hX).mono fun ω hω ↦ hω.encard_cells_with_lexMin_eq)
  rw [palmCellDenominator_def, hcongr, hX.lintegral_factorialLIntegral 2 hf]
  let e := MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ × ℝ
  have hmp := measurePreserving_piFinTwo_prod Λ
  rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
  have hm_pair : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      if p.1.1 ∈ Ico 0 Real.pi ∧ p.2.1 ∈ Ico 0 Real.pi ∧ p.1.1 < p.2.1 ∧
          lineInter p.1 p.2 ∈ unitSquare then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite measurable_lineInter_pair_unitSquare measurable_const measurable_const
  have h_e : (fun a : (ℝ × ℝ) × (ℝ × ℝ) ↦
        f ((MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ × ℝ).symm a)) =
      fun a : (ℝ × ℝ) × (ℝ × ℝ) ↦
        if a.1.1 ∈ Ico 0 Real.pi ∧ a.2.1 ∈ Ico 0 Real.pi ∧ a.1.1 < a.2.1 ∧
            lineInter a.1 a.2 ∈ unitSquare then (1 : ℝ≥0∞) else 0 := by
    ext a
    simp [f, indicator_apply]
  rw [h_e, lintegral_prod _ hm_pair.aemeasurable]
  dsimp only
  simp_rw [Λ, lineIntensityMeasure_def, lintegral_smul_measure, smul_eq_mul]
  have hsmul : ∀ q₀ : ℝ × ℝ,
      (ENNReal.ofReal γ * ∫⁻ q₁, (if q₀.1 ∈ Ico 0 Real.pi ∧ q₁.1 ∈ Ico 0 Real.pi ∧
          q₀.1 < q₁.1 ∧ lineInter q₀ q₁ ∈ unitSquare then (1 : ℝ≥0∞) else 0)
          ∂((G.restrict (Ico 0 Real.pi)).prod volume)) =
        ENNReal.ofReal γ * ∫⁻ θ₁ in Ico 0 Real.pi, ∫⁻ d₁ : ℝ,
          (if q₀.1 ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ q₀.1 < θ₁ ∧
              lineInter q₀ (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0) ∂volume ∂G := by
    intro q₀
    congr 1
    have hm_q1 : Measurable fun q₁ : ℝ × ℝ ↦
        if q₀.1 ∈ Ico 0 Real.pi ∧ q₁.1 ∈ Ico 0 Real.pi ∧ q₀.1 < q₁.1 ∧
            lineInter q₀ q₁ ∈ unitSquare then (1 : ℝ≥0∞) else 0 :=
      hm_pair.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hm_q1.aemeasurable]
  simp_rw [hsmul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne, lintegral_prod]
  · dsimp only
    have hswap_d0 : ∀ θ₀ : ℝ,
        (∫⁻ d₀ : ℝ, ∫⁻ θ₁ in Ico 0 Real.pi, ∫⁻ d₁ : ℝ,
          (if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧
              lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0) ∂volume ∂G
          ∂volume) =
        ∫⁻ θ₁ in Ico 0 Real.pi, ∫⁻ d₀ : ℝ, ∫⁻ d₁ : ℝ,
          (if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧
              lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0) ∂volume ∂volume
          ∂G := by
      intro θ₀
      have hm_d0 : Measurable (Function.uncurry fun d₀ θ₁ : ℝ ↦ ∫⁻ d₁ : ℝ,
          (if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧
              lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0) ∂volume) :=
        Measurable.lintegral_prod_right'
          (hm_pair.comp ((measurable_const.prodMk measurable_fst.fst).prodMk
            (measurable_fst.snd.prodMk measurable_snd)))
      exact lintegral_lintegral_swap hm_d0.aemeasurable
    simp_rw [hswap_d0]
    have hinner : ∀ θ₀ ∈ Ico (0 : ℝ) Real.pi, ∀ θ₁ ∈ Ico (0 : ℝ) Real.pi,
        (∫⁻ d₀ : ℝ, ∫⁻ d₁ : ℝ,
          (if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧
              lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0)
            ∂volume ∂volume) =
          if θ₀ < θ₁ then ENNReal.ofReal |Real.sin (θ₁ - θ₀)| else 0 := by
      intro θ₀ hθ₀ θ₁ hθ₁
      by_cases hlt : θ₀ < θ₁
      · simp only [hθ₀, hθ₁, hlt, true_and, ↓reduceIte]
        rw [← lintegral_lineInter_unitSquare (sin_sub_ne_zero_of_Ico hθ₀ hθ₁ hlt.ne)]
        refine lintegral_congr fun d₀ ↦ lintegral_congr fun d₁ ↦ ?_
        simp [indicator_apply]
      · simp [hlt]
    have hrew :
        (∫⁻ θ₀ in Ico 0 Real.pi, ∫⁻ θ₁ in Ico 0 Real.pi,
          ∫⁻ d₀ : ℝ, ∫⁻ d₁ : ℝ,
            (if θ₀ ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ θ₀ < θ₁ ∧
                lineInter (θ₀, d₀) (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0)
              ∂volume ∂volume ∂G ∂G) =
          ∫⁻ θ₀ in Ico 0 Real.pi, ∫⁻ θ₁ in Ico 0 Real.pi,
            (if θ₀ < θ₁ then ENNReal.ofReal |Real.sin (θ₁ - θ₀)| else 0) ∂G ∂G :=
      setLIntegral_congr_fun measurableSet_Ico fun θ₀ hθ₀ ↦
        setLIntegral_congr_fun measurableSet_Ico fun θ₁ hθ₁ ↦ hinner θ₀ hθ₀ θ₁ hθ₁
    rw [hrew]
    set J := ∫⁻ θ₀ in Ico 0 Real.pi, ∫⁻ θ₁ in Ico 0 Real.pi,
      (if θ₀ < θ₁ then ENNReal.ofReal |Real.sin (θ₁ - θ₀)| else 0) ∂G ∂G
    have hm_lt : Measurable fun p : ℝ × ℝ ↦
        if p.1 < p.2 then ENNReal.ofReal |Real.sin (p.2 - p.1)| else 0 :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        (Real.continuous_sin.comp (continuous_snd.sub continuous_fst)).abs.measurable.ennreal_ofReal
        measurable_const
    have hm_gt : Measurable fun p : ℝ × ℝ ↦
        if p.2 < p.1 then ENNReal.ofReal |Real.sin (p.2 - p.1)| else 0 :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        (Real.continuous_sin.comp (continuous_snd.sub continuous_fst)).abs.measurable.ennreal_ofReal
        measurable_const
    have J_swap :
        (∫⁻ θ₀ in Ico 0 Real.pi, ∫⁻ θ₁ in Ico 0 Real.pi,
          (if θ₁ < θ₀ then ENNReal.ofReal |Real.sin (θ₁ - θ₀)| else 0) ∂G ∂G) = J := by
      rw [lintegral_lintegral_swap hm_gt.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ico fun θ₁ _ ↦
        setLIntegral_congr_fun measurableSet_Ico fun θ₀ _ ↦ ?_
      simp [show |Real.sin (θ₁ - θ₀)| = |Real.sin (θ₀ - θ₁)| by
        rw [show θ₁ - θ₀ = -(θ₀ - θ₁) by ring, Real.sin_neg, abs_neg]]
    have J_sum : J + J = ENNReal.ofReal (jointIntersectionIntensity G) := by
      calc
        J + J = (∫⁻ θ₀ in Ico 0 Real.pi, ∫⁻ θ₁ in Ico 0 Real.pi,
              (if θ₀ < θ₁ then ENNReal.ofReal |Real.sin (θ₁ - θ₀)| else 0) ∂G ∂G) +
            (∫⁻ θ₀ in Ico 0 Real.pi, ∫⁻ θ₁ in Ico 0 Real.pi,
              (if θ₁ < θ₀ then ENNReal.ofReal |Real.sin (θ₁ - θ₀)| else 0) ∂G ∂G) := by
            nth_rw 2 [← J_swap]
        _ = ∫⁻ θ₀ in Ico 0 Real.pi,
              ((∫⁻ θ₁ in Ico 0 Real.pi,
                (if θ₀ < θ₁ then ENNReal.ofReal |Real.sin (θ₁ - θ₀)| else 0) ∂G) +
              (∫⁻ θ₁ in Ico 0 Real.pi,
                (if θ₁ < θ₀ then ENNReal.ofReal |Real.sin (θ₁ - θ₀)| else 0) ∂G)) ∂G := by
            rw [← lintegral_add_left (Measurable.lintegral_prod_right' hm_lt)]
        _ = ∫⁻ θ₀ in Ico 0 Real.pi, ∫⁻ θ₁ in Ico 0 Real.pi,
              ENNReal.ofReal |Real.sin (θ₀ - θ₁)| ∂G ∂G := by
            refine setLIntegral_congr_fun measurableSet_Ico fun θ₀ _ ↦ ?_
            have hm_θ0 : Measurable fun θ₁ : ℝ ↦
                if θ₀ < θ₁ then ENNReal.ofReal |Real.sin (θ₁ - θ₀)| else 0 :=
              Measurable.ite (measurableSet_lt measurable_const measurable_id)
                (Real.continuous_sin.comp
                  (continuous_id.sub continuous_const)).abs.measurable.ennreal_ofReal
                measurable_const
            rw [← lintegral_add_left hm_θ0]
            refine setLIntegral_congr_fun measurableSet_Ico fun θ₁ _ ↦ ?_
            rcases lt_trichotomy θ₀ θ₁ with hlt | rfl | hgt
            · simp [hlt, not_lt_of_gt hlt, show |Real.sin (θ₁ - θ₀)| = |Real.sin (θ₀ - θ₁)| by
                rw [show θ₁ - θ₀ = -(θ₀ - θ₁) by ring, Real.sin_neg, abs_neg]]
            · simp
            · simp [hgt, not_lt_of_gt hgt, show |Real.sin (θ₁ - θ₀)| = |Real.sin (θ₀ - θ₁)| by
                rw [show θ₁ - θ₀ = -(θ₀ - θ₁) by ring, Real.sin_neg, abs_neg]]
        _ = ∫⁻ θ₀ in Ico 0 Real.pi, ENNReal.ofReal (directionalIntensity G θ₀) ∂G := by
            refine setLIntegral_congr_fun measurableSet_Ico fun θ₀ _ ↦ ?_
            rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_abs_sin_sub G θ₀)
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _), directionalIntensity_def]
        _ = ENNReal.ofReal (jointIntersectionIntensity G) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_directionalIntensity G)
              (Filter.Eventually.of_forall fun θ₀ ↦ directionalIntensity_nonneg G θ₀),
              jointIntersectionIntensity_def]
    have hJ_lt : J < ∞ := by
      have hle : J ≤ J + J := le_self_add
      exact hle.trans_lt (J_sum ▸ ENNReal.ofReal_lt_top)
    have hJ_real : J.toReal = jointIntersectionIntensity G / 2 := by
      have h2 := congrArg ENNReal.toReal J_sum
      rw [ENNReal.toReal_add hJ_lt.ne hJ_lt.ne,
        ENNReal.toReal_ofReal (jointIntersectionIntensity_nonneg G)] at h2
      linarith
    rw [← mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ, hJ_real]
    ring
  · have hm_d1 : Measurable (Function.uncurry fun p : (ℝ × ℝ) × ℝ ↦ fun d₁ : ℝ ↦
        if p.1.1 ∈ Ico 0 Real.pi ∧ p.2 ∈ Ico 0 Real.pi ∧ p.1.1 < p.2 ∧
            lineInter p.1 (p.2, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0) :=
      hm_pair.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have hm_t1 : Measurable (Function.uncurry fun a : ℝ × ℝ ↦ fun θ₁ : ℝ ↦ ∫⁻ d₁ : ℝ,
        if a.1 ∈ Ico 0 Real.pi ∧ θ₁ ∈ Ico 0 Real.pi ∧ a.1 < θ₁ ∧
            lineInter a (θ₁, d₁) ∈ unitSquare then (1 : ℝ≥0∞) else 0 ∂volume) :=
      Measurable.lintegral_prod_right' hm_d1
    exact (Measurable.lintegral_prod_right' hm_t1).aemeasurable

end Papers.arxiv_2209_14121
