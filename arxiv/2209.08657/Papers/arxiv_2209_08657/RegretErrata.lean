module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v1), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_08657.StageLagrangian

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Regret Analysis Source-Statement Counterexamples

Explicit `Uniform(0, 2)` regenerative OLP witnesses refuting the verbatim un-integrated form of
Proposition `\ref{R1}` and the arbitrary-policy claim in Theorem `\ref{R2}` / `\ref{6.4}` for
Owen Shen, *Online Regenerative Learning* (`arXiv:2209.08657v1`), under standard Lean axioms.

## Source correspondence
- `main.tex` (`arXiv:2209.08657v1`):
  - Proposition `\ref{R1}` (L650, L654) omits `\mathbb{E}[\cdot]` around
    `g_i(\boldsymbol{p}^*) - g_i(\boldsymbol{p}) \leq \mu \bar{a}^2 \|\boldsymbol{p}^* -
    \boldsymbol{p}\|_2^2`; refuted in `not_prop_R1_verbatim`.
  - Theorem `\ref{R2}` / `\ref{6.4}` (L660–674, L1517–1553) omits an epoch-boundary error term
    for policies adapting within a regenerative cycle; refuted in `not_thm_R2_general_policy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti.Probability (iIndepFun_eval_infinitePi)
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

private lemma inner_eq_sum_re {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, v⟫_ℝ = ∑ i, u i * v i := by
  rw [PiLp.inner_apply]; exact sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-! ### 3. Shared `Uniform(0, 2)` Regenerative Witness for Source-Statement Counterexamples -/

section UniformWitness

private abbrev unif2Prob : Measure ℝ := TauCeti.Probability.uniformMeasure 0 2

private instance instIsProbUnif2 : IsProbabilityMeasure unif2Prob :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 2)

private abbrev unif2Meas : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ unif2Prob

private def unitVec1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)

private def unif2Regen :
    DiscreteRegenerativeProcess (ℕ → ℝ) unif2Meas (EuclideanSpace ℝ (Fin 1) × ℝ) 2 where
  cycleLen _ _ := 2
  cycleVal k ω _ := (unitVec1, ω k)
  cycleLen_pos _ _ := by norm_num
  cycleLen_le _ _ := le_rfl
  measurable_cycleLen _ := measurable_const
  measurable_cycleVal k := measurable_pi_iff.mpr fun _ ↦
    measurable_const.prodMk (measurable_pi_apply k)
  iIndepFun_cycle := (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ unif2Prob)).comp
    (fun _ x ↦ ((2 : ℕ), fun _ ↦ (unitVec1, x))) fun _ ↦ measurable_const.prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_const.prodMk measurable_id)
  identDistrib_cycle k := (unif2Prob.identDistrib_eval_infinitePi k 0).comp
    (measurable_const.prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_const.prodMk measurable_id))

private lemma unif2Regen_value_fst (t : ℕ) (ω : ℕ → ℝ) :
    (unif2Regen.value t ω).1 = unitVec1 := by rw [unif2Regen.value_def]; rfl

private lemma unif2Regen_arrivalTime (k : ℕ) (ω : ℕ → ℝ) : unif2Regen.arrivalTime k ω = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih => rw [unif2Regen.arrivalTime_succ, ih]; change 2 * k + 2 = 2 * (k + 1); omega

private lemma unif2Regen_value_snd_eq (t : ℕ) (ω : ℕ → ℝ) :
    (unif2Regen.value t ω).2 = ω (t / 2) := by
  have hrc : unif2Regen.renewalCount t ω = t / 2 := unif2Regen.renewalCount_eq_iff.mpr
    ⟨by rw [unif2Regen_arrivalTime]; omega, by rw [unif2Regen_arrivalTime]; omega⟩
  rw [unif2Regen.value_def, hrc]; rfl

private lemma unif2Regen_map_snd (t : ℕ) :
    unif2Meas.map (fun ω ↦ (unif2Regen.value t ω).2) = unif2Prob := by
  rw [show (fun ω : ℕ → ℝ ↦ (unif2Regen.value t ω).2) = fun ω ↦ ω (t / 2) from
    funext (unif2Regen_value_snd_eq t)]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unif2Prob) (t / 2)).map_eq

private lemma unif2_eval0_mem : ∀ᵐ ω ∂unif2Meas, ω 0 ∈ Set.Ioc (0 : ℝ) 2 := by
  have h0 : ∀ᵐ x ∂unif2Prob, x ∈ Set.Ioc (0 : ℝ) 2 :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  rw [← unif2Regen_map_snd 0] at h0
  exact ((ae_map_iff (measurable_snd.comp (unif2Regen.measurable_value 0)).aemeasurable
    measurableSet_Ioc).mp h0).mono fun ω hω ↦ by simpa [unif2Regen_value_snd_eq] using hω

private lemma unif2Prob_Ioi (v : ℝ) (hv0 : 0 ≤ v) (hv2 : v ≤ 2) :
    (unif2Prob (Set.Ioi v)).toReal = 1 - v / 2 := by
  rw [unif2Prob, TauCeti.Probability.uniformMeasure_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]
  have hinter : Set.Ioi v ∩ Set.Ioc (0 : ℝ) 2 = Set.Ioc v 2 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hv0.trans_lt h1, h2⟩⟩
  rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hv2)]; ring

private lemma unif2Regen_condDistrib_eq (t : ℕ) :
    condDistrib (fun ω ↦ (unif2Regen.value t ω).2) (fun ω ↦ (unif2Regen.value t ω).1) unif2Meas =ᵐ[
      unif2Meas.map (fun ω ↦ (unif2Regen.value t ω).1)]
      Kernel.const _ unif2Prob := by
  refine condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_fst.comp (unif2Regen.measurable_value t)).aemeasurable
    (measurable_snd.comp (unif2Regen.measurable_value t)).aemeasurable ?_
  have hmap_a : unif2Meas.map (fun ω ↦ (unif2Regen.value t ω).1) = Measure.dirac unitVec1 := by
    rw [show (fun ω ↦ (unif2Regen.value t ω).1) = fun _ ↦ unitVec1 from
      funext (unif2Regen_value_fst t), Measure.map_const, measure_univ, one_smul]
  have hm_mk : Measurable (Prod.mk unitVec1 : ℝ → EuclideanSpace ℝ (Fin 1) × ℝ) :=
    measurable_const.prodMk measurable_id
  have hm_snd : Measurable (fun ω ↦ (unif2Regen.value t ω).2) :=
    measurable_snd.comp (unif2Regen.measurable_value t)
  have hmap_ar : unif2Meas.map (fun ω ↦ ((unif2Regen.value t ω).1, (unif2Regen.value t ω).2)) =
      (Measure.dirac unitVec1).prod unif2Prob := by
    rw [show (fun ω ↦ ((unif2Regen.value t ω).1, (unif2Regen.value t ω).2)) =
        Prod.mk unitVec1 ∘ fun ω ↦ (unif2Regen.value t ω).2 by
        ext ω <;> simp [unif2Regen_value_fst],
      ← Measure.map_map hm_mk hm_snd, unif2Regen_map_snd t]
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.map_apply hm_mk (hA.prod hB), Measure.prod_prod, Measure.dirac_apply' _ hA]
    by_cases hu : unitVec1 ∈ A
    · have hpre : Prod.mk unitVec1 ⁻¹' (A ×ˢ B) = B := by ext y; simp [hu]
      simp [hu, hpre]
    · have hpre : Prod.mk unitVec1 ⁻¹' (A ×ˢ B) = ∅ := by ext y; simp [hu]
      simp [hu, hpre]
  change Measure.map (fun ω ↦ ((unif2Regen.value t ω).1, (unif2Regen.value t ω).2)) unif2Meas =
    Measure.map (fun ω ↦ (unif2Regen.value t ω).1) unif2Meas ⊗ₘ Kernel.const _ unif2Prob
  rw [hmap_ar, hmap_a, Measure.compProd_const]

private lemma unif2_integrable_max (c : ℝ) :
    Integrable (fun ω : ℕ → ℝ ↦ max (ω 0 - c) 0) unif2Meas :=
  Integrable.of_bound (((measurable_pi_apply 0).sub_const c).max
    (measurable_const : Measurable (fun _ : ℕ → ℝ ↦ (0 : ℝ)))).aestronglyMeasurable
    (2 + |c|) (unif2_eval0_mem.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), max_le_iff]
      exact ⟨by linarith [hω.2, neg_abs_le c], by positivity⟩)

private lemma unif2Regen_assumptions :
    let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 / 2 : ℝ)
    let pStar : EuclideanSpace ℝ (Fin 1) := 0
    iIndepFun (fun t : ℕ ↦ fun ω ↦ (unif2Regen.value t ω).1) unif2Meas ∧
    (∀ t : ℕ, IdentDistrib (fun ω ↦ (unif2Regen.value t ω).1)
      (fun ω ↦ (unif2Regen.cycleVal 0 ω 0).1) unif2Meas unif2Meas) ∧
    (∀ k s, IndepFun (unif2Regen.cycleLen k) (fun ω ↦ (unif2Regen.cycleVal k ω s).1) unif2Meas) ∧
    (∀ t : ℕ, ∀ᵐ ω ∂unif2Meas, ‖(unif2Regen.value t ω).1‖ ≤ (1 : ℝ) ∧
      |(unif2Regen.value t ω).2| ≤ (2 : ℝ)) ∧
    (∀ t : ℕ, (1 : ℝ) ≤ (∫ ω, outerProd (unif2Regen.value t ω).1 ∂unif2Meas).lambdaMin) ∧
    (∀ t : ℕ, ∀ q ∈ omegaP (1 : ℝ) 2,
      ∀ᵐ x ∂(unif2Meas.map (fun ω ↦ (unif2Regen.value t ω).1)),
        (1 / 2 : ℝ) * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| ≤
          |((condDistrib (fun ω ↦ (unif2Regen.value t ω).2)
              (fun ω ↦ (unif2Regen.value t ω).1) unif2Meas x) (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
            ((condDistrib (fun ω ↦ (unif2Regen.value t ω).2)
              (fun ω ↦ (unif2Regen.value t ω).1) unif2Meas x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ∧
        |((condDistrib (fun ω ↦ (unif2Regen.value t ω).2)
            (fun ω ↦ (unif2Regen.value t ω).1) unif2Meas x) (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib (fun ω ↦ (unif2Regen.value t ω).2)
            (fun ω ↦ (unif2Regen.value t ω).1) unif2Meas x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
          (1 / 2 : ℝ) * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ|) ∧
    (∀ q, (∀ i, 0 ≤ q i) →
      cycleDualObj d (fun i ω ↦ (unif2Regen.cycleVal 0 ω i).1)
        (fun i ω ↦ (unif2Regen.cycleVal 0 ω i).2) (unif2Regen.cycleLen 0) unif2Meas pStar ≤
      cycleDualObj d (fun i ω ↦ (unif2Regen.cycleVal 0 ω i).1)
        (fun i ω ↦ (unif2Regen.cycleVal 0 ω i).2) (unif2Regen.cycleLen 0) unif2Meas q) ∧
    (∀ i, pStar i = 0 ↔
      0 < cycleDualSubgrad d (fun i ω ↦ (unif2Regen.cycleVal 0 ω i).1)
        (fun i ω ↦ (unif2Regen.cycleVal 0 ω i).2) (unif2Regen.cycleLen 0) unif2Meas pStar i) := by
  have hiIndep_const : iIndepFun (fun (_ : ℕ) (_ : ℕ → ℝ) ↦ unitVec1) unif2Meas := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S B _
    by_cases h : ∀ s ∈ S, unitVec1 ∈ B s
    · rw [show (⋂ s ∈ S, (fun _ : ℕ → ℝ ↦ unitVec1) ⁻¹' B s) = Set.univ by
          ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
          exact fun s hs ↦ h s hs,
        measure_univ, Finset.prod_eq_one fun s hs ↦ by simp [Set.preimage, h s hs]]
    · push Not at h; obtain ⟨s₀, hs₀, hnot⟩ := h
      rw [show (⋂ s ∈ S, (fun _ : ℕ → ℝ ↦ unitVec1) ⁻¹' B s) = ∅ by
          ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          exact fun hf ↦ hnot (hf s₀ hs₀),
        measure_empty, Finset.prod_eq_zero hs₀ (by simp [Set.preimage, hnot])]
  have hiid := unif2Regen.fst_iid_and_indep_cycleLen hiIndep_const
    (fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable) (indepFun_const_left _ _)
  have hunit_norm : ‖unitVec1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]; simp [unitVec1]
  have hunit_inner (v : EuclideanSpace ℝ (Fin 1)) : ⟪unitVec1, v⟫_ℝ = v 0 := by
    rw [inner_eq_sum_re]; simp [unitVec1]
  have hae_r (t : ℕ) : ∀ᵐ ω ∂unif2Meas, (unif2Regen.value t ω).2 ∈ Set.Ioc (0 : ℝ) 2 := by
    have h0 : ∀ᵐ x ∂unif2Prob, x ∈ Set.Ioc (0 : ℝ) 2 :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    rw [← unif2Regen_map_snd t] at h0
    exact (ae_map_iff (measurable_snd.comp (unif2Regen.measurable_value t)).aemeasurable
      measurableSet_Ioc).mp h0
  refine ⟨hiid.1, hiid.2.1, hiid.2.2, fun t ↦ (hae_r t).mono fun ω hω ↦ ?_, fun t ↦ ?_,
    fun t q hq ↦ ?_, fun q hq ↦ ?_, fun i ↦ ?_⟩
  · rw [unif2Regen_value_fst, hunit_norm]; exact ⟨le_rfl, abs_le.mpr ⟨by linarith [hω.1], hω.2⟩⟩
  · have hM : (∫ ω, outerProd (unif2Regen.value t ω).1 ∂unif2Meas) = 1 := by
      simp_rw [unif2Regen_value_fst]; rw [integral_const, probReal_univ, one_smul]
      ext i j; fin_cases i; fin_cases j; simp [outerProd_apply, unitVec1]
    rw [hM, Matrix.lambdaMin_one]
  · filter_upwards [unif2Regen_condDistrib_eq t,
      (ae_map_iff (measurable_fst.comp (unif2Regen.measurable_value t)).aemeasurable
        (measurableSet_singleton unitVec1)).mpr (Eventually.of_forall fun ω ↦
        by simp [unif2Regen_value_fst])] with x hx_cd hx_eq
    subst hx_eq; rw [hx_cd]; simp only [Kernel.const_apply, hunit_inner, PiLp.zero_apply]
    rw [mem_omegaP_iff] at hq
    have hq0 : 0 ≤ q 0 := hq.1 0
    have hq2 : q 0 ≤ 2 := by simpa using hq.2
    rw [unif2Prob_Ioi (q 0) hq0 hq2, unif2Prob_Ioi 0 le_rfl (by norm_num)]
    simp only [zero_div, sub_zero, show 1 - q 0 / 2 - 1 = -(q 0 / 2) by ring, abs_neg,
      abs_of_nonneg (div_nonneg hq0 (by norm_num : (0 : ℝ) ≤ 2)), abs_of_nonneg hq0]
    exact ⟨by linarith, by linarith⟩
  · rw [cycleDualObj_def, cycleDualObj_def, show (∫ ω, (unif2Regen.cycleLen 0 ω : ℝ) ∂unif2Meas) =
      2 by simp [unif2Regen]]
    simp only [unif2Regen, show Finset.Icc 1 2 = {1, 2} from rfl,
      Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2), olpH_def, inner_zero_right, sub_zero,
      inner_eq_sum_re, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, unitVec1]
    have hval (p : EuclideanSpace ℝ (Fin 1)) :
        ∫ ω, (3 / 2 * p 0 + max (ω 0 - p 0) 0 + (3 / 2 * p 0 + max (ω 0 - p 0) 0)) ∂unif2Meas =
        3 * p 0 + 2 * ∫ ω : ℕ → ℝ, max (ω 0 - p 0) 0 ∂unif2Meas := by
      rw [show (fun ω : ℕ → ℝ ↦
            3 / 2 * p 0 + max (ω 0 - p 0) 0 + (3 / 2 * p 0 + max (ω 0 - p 0) 0)) =
          fun ω ↦ 3 * p 0 + 2 * max (ω 0 - p 0) 0 from funext fun _ ↦ by ring,
        integral_add (integrable_const _) ((unif2_integrable_max (p 0)).const_mul 2),
        integral_const_mul (2 : ℝ) _, integral_const, probReal_univ, one_smul]
    have hdiff : ∫ ω : ℕ → ℝ, max (ω 0 - 0) 0 ∂unif2Meas -
        ∫ ω : ℕ → ℝ, max (ω 0 - q 0) 0 ∂unif2Meas ≤ q 0 := by
      rw [← integral_sub (unif2_integrable_max 0) (unif2_integrable_max (q 0))]
      refine (integral_mono ((unif2_integrable_max 0).sub (unif2_integrable_max (q 0)))
        (integrable_const (q 0)) fun ω ↦ ?_).trans_eq (by simp [Measure.real])
      simp only [Pi.sub_apply, sub_zero]
      rcases le_total (ω 0) 0 with hω0 | hω0 <;> rcases le_total (ω 0 - q 0) 0 with hqω | hqω
      · simp [max_eq_right hω0, max_eq_right hqω, hq 0]
      · simp only [max_eq_right hω0, max_eq_left hqω]; linarith [hq 0]
      · simp [max_eq_left hω0, max_eq_right hqω]; linarith
      · simp [max_eq_left hω0, max_eq_left hqω]
    have hval0 : ∫ ω, (max (ω 0) 0 + max (ω 0) 0) ∂unif2Meas =
        2 * ∫ ω : ℕ → ℝ, max (ω 0 - 0) 0 ∂unif2Meas := by
      rw [show (fun ω : ℕ → ℝ ↦ max (ω 0) 0 + max (ω 0) 0) =
          fun ω ↦ 2 * max (ω 0 - 0) 0 from funext fun _ ↦ by simp only [sub_zero]; ring,
        integral_const_mul]
    simp only [zero_add, one_mul]; rw [hval0, hval q]
    exact mul_le_mul_of_nonneg_left (by linarith [hq 0]) (by norm_num)
  · fin_cases i
    rw [cycleDualSubgrad_def, show (∫ ω, (unif2Regen.cycleLen 0 ω : ℝ) ∂unif2Meas) = 2 by
        simp [unif2Regen], PiLp.smul_apply, smul_eq_mul]
    simp only [unif2Regen, show Finset.Icc 1 2 = {1, 2} from rfl,
      Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    have hsg2 : (fun ω : ℕ → ℝ ↦
        olpSubgrad (WithLp.toLp 2 fun _ ↦ (3 / 2 : ℝ)) 0 unitVec1 (ω 0) +
          olpSubgrad (WithLp.toLp 2 fun _ ↦ (3 / 2 : ℝ)) 0 unitVec1 (ω 0)) =ᵐ[unif2Meas]
        fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ) :=
      unif2_eval0_mem.mono fun ω hω ↦ by
        ext j; fin_cases j; simp [olpSubgrad_apply, hω.1, unitVec1]; norm_num
    rw [integral_congr_ae hsg2, integral_const, probReal_univ, one_smul]; simp

/-- **Source-statement counterexample for Proposition R1 (L650 / L654)**: omitting
`\mathbb{E}[\cdot]` around `g_t(p*) - g_t(p) ≤ C ‖p* - p‖^2` fails on an explicit Assumption 1*–3*
`Uniform(0, 2)` process for every constant `C`. -/
theorem not_prop_R1_verbatim :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin 1) × ℝ) 2)
      (d pStar : EuclideanSpace ℝ (Fin 1)),
      pStar ∈ omegaP (1 : ℝ) 2 ∧ (∀ i, (1 : ℝ) < d i) ∧
      iIndepFun (fun t : ℕ ↦ fun ω ↦ (P.value t ω).1) μ ∧
      (∀ t : ℕ, IdentDistrib (fun ω ↦ (P.value t ω).1)
        (fun ω ↦ (P.cycleVal 0 ω 0).1) μ μ) ∧
      (∀ k s, IndepFun (P.cycleLen k) (fun ω ↦ (P.cycleVal k ω s).1) μ) ∧
      (∀ t : ℕ, ∀ᵐ ω ∂μ, ‖(P.value t ω).1‖ ≤ 1 ∧ |(P.value t ω).2| ≤ 2) ∧
      (∀ t : ℕ, (1 : ℝ) ≤ (∫ ω, outerProd (P.value t ω).1 ∂μ).lambdaMin) ∧
      (∀ t : ℕ, ∀ q ∈ omegaP (1 : ℝ) 2,
        ∀ᵐ x ∂(μ.map (fun ω ↦ (P.value t ω).1)),
          (1 / 2 : ℝ) * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| ≤
            |((condDistrib (fun ω ↦ (P.value t ω).2) (fun ω ↦ (P.value t ω).1) μ x)
                (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
              ((condDistrib (fun ω ↦ (P.value t ω).2) (fun ω ↦ (P.value t ω).1) μ x)
                (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ∧
          |((condDistrib (fun ω ↦ (P.value t ω).2) (fun ω ↦ (P.value t ω).1) μ x)
              (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
            ((condDistrib (fun ω ↦ (P.value t ω).2) (fun ω ↦ (P.value t ω).1) μ x)
              (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
            (1 / 2 : ℝ) * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ|) ∧
      (∀ q, (∀ i, 0 ≤ q i) →
        cycleDualObj d (fun i ω ↦ (P.cycleVal 0 ω i).1)
          (fun i ω ↦ (P.cycleVal 0 ω i).2) (P.cycleLen 0) μ pStar ≤
        cycleDualObj d (fun i ω ↦ (P.cycleVal 0 ω i).1)
          (fun i ω ↦ (P.cycleVal 0 ω i).2) (P.cycleLen 0) μ q) ∧
      (∀ i, pStar i = 0 ↔
        0 < cycleDualSubgrad d (fun i ω ↦ (P.cycleVal 0 ω i).1)
          (fun i ω ↦ (P.cycleVal 0 ω i).2) (P.cycleLen 0) μ pStar i) ∧
      ∀ C : ℝ, ∃ p ∈ omegaP (1 : ℝ) 2,
        0 < μ.real {ω | C * ‖pStar - p‖ ^ 2 <
          stageLagrangian d pStar (P.value 0 ω).1 (P.value 0 ω).2 pStar -
            stageLagrangian d pStar (P.value 0 ω).1 (P.value 0 ω).2 p} := by
  let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 / 2 : ℝ)
  let pStar : EuclideanSpace ℝ (Fin 1) := 0
  have ha := unif2Regen_assumptions
  refine ⟨ℕ → ℝ, inferInstance, unif2Meas, inferInstance, unif2Regen, d, pStar,
    mem_omegaP_iff.mpr ⟨fun _ ↦ le_rfl, by simp [pStar]⟩, fun i ↦ by fin_cases i; norm_num [d],
    ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2, fun C ↦ ?_⟩
  let ε : ℝ := min 1 (1 / (4 * max C 1))
  have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hεC : C * ε ^ 2 < ε / 2 := by
    have hm : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have h1 : C * ε ≤ max C 1 * (1 / (4 * max C 1)) :=
      mul_le_mul (le_max_left C 1) (min_le_right _ _) hε_pos.le (by positivity)
    have h2 : max C 1 * (1 / (4 * max C 1)) = 1 / 4 := by field_simp [hm.ne']
    nlinarith
  let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ ε
  have hp_norm : ‖pStar - p‖ = ε := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hε_pos.le, EuclideanSpace.real_norm_sq_eq]; simp [pStar, p]
  refine ⟨p, mem_omegaP_iff.mpr ⟨fun _ ↦ hε_pos.le, by simp [p]; linarith⟩, ?_⟩
  have hsub : {ω : ℕ → ℝ | ω 0 ∈ Set.Ioo (ε / 2) ε} ⊆
      {ω : ℕ → ℝ | C * ‖pStar - p‖ ^ 2 <
        stageLagrangian d pStar (unif2Regen.value 0 ω).1 (unif2Regen.value 0 ω).2 pStar -
          stageLagrangian d pStar (unif2Regen.value 0 ω).1 (unif2Regen.value 0 ω).2 p} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_Ioo] at hω ⊢
    rw [stageLagrangian_self_sub, unif2Regen_value_fst, unif2Regen_value_snd_eq 0 ω, hp_norm]
    have h2 : ¬ ⟪unitVec1, p⟫_ℝ < ω 0 := by
      rw [inner_eq_sum_re, Fin.sum_univ_one]
      change ¬ (1 : ℝ) * ε < ω 0
      linarith [hω.2]
    simp only [h2, ↓reduceIte, sub_zero, pStar, inner_zero_right,
      show 0 < ω 0 by linarith [hω.1], mul_one]
    linarith [hω.1]
  have hmeas_evt : unif2Meas.real {ω : ℕ → ℝ | ω 0 ∈ Set.Ioo (ε / 2) ε} = ε / 4 := by
    change (unif2Meas ((fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Ioo (ε / 2) ε)).toReal = ε / 4
    rw [← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioo,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unif2Prob) 0).map_eq, unif2Prob,
      TauCeti.Probability.uniformMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by norm_num), show Set.Ioo (ε / 2) ε ∩ Set.Ioc (0 : ℝ) 2 =
        Set.Ioo (ε / 2) ε from Set.inter_eq_left.mpr fun x ⟨h1, h2⟩ ↦
        ⟨by linarith, h2.le.trans (by linarith)⟩,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  exact lt_of_lt_of_le (by linarith : (0 : ℝ) < ε / 4) (hmeas_evt ▸ measureReal_mono hsub)

end UniformWitness
/-- **Source-statement counterexample for Theorem R2 / 6.4 (L660–674)**: an arbitrary
history-dependent dual policy `π` can inspect `r_0` inside the first cycle (`T = 2, τ_0 = 2`) and
choose `p_1` accordingly, violating
`Δ_2(π) ≤ K * E[∑_{t < τ_ā} ‖p_t - p*‖^2 + (2 - τ_ā) + ∑_{i ∈ I_B} b_{i2}]` for every `K : ℝ`
while all Assumptions 1*–3* hold. -/
theorem not_thm_R2_general_policy :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin 1) × ℝ) 2)
      (d pStar : EuclideanSpace ℝ (Fin 1)),
      pStar ∈ omegaP (1 : ℝ) 2 ∧ (∀ i, (1 : ℝ) < d i) ∧
      iIndepFun (fun t : ℕ ↦ fun ω ↦ (P.value t ω).1) μ ∧
      (∀ t : ℕ, IdentDistrib (fun ω ↦ (P.value t ω).1)
        (fun ω ↦ (P.cycleVal 0 ω 0).1) μ μ) ∧
      (∀ k s, IndepFun (P.cycleLen k) (fun ω ↦ (P.cycleVal k ω s).1) μ) ∧
      (∀ t : ℕ, ∀ᵐ ω ∂μ, ‖(P.value t ω).1‖ ≤ 1 ∧ |(P.value t ω).2| ≤ 2) ∧
      (∀ t : ℕ, (1 : ℝ) ≤ (∫ ω, outerProd (P.value t ω).1 ∂μ).lambdaMin) ∧
      (∀ t : ℕ, ∀ q ∈ omegaP (1 : ℝ) 2,
        ∀ᵐ x ∂(μ.map (fun ω ↦ (P.value t ω).1)),
          (1 / 2 : ℝ) * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| ≤
            |((condDistrib (fun ω ↦ (P.value t ω).2) (fun ω ↦ (P.value t ω).1) μ x)
                (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
              ((condDistrib (fun ω ↦ (P.value t ω).2) (fun ω ↦ (P.value t ω).1) μ x)
                (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ∧
          |((condDistrib (fun ω ↦ (P.value t ω).2) (fun ω ↦ (P.value t ω).1) μ x)
              (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
            ((condDistrib (fun ω ↦ (P.value t ω).2) (fun ω ↦ (P.value t ω).1) μ x)
              (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
            (1 / 2 : ℝ) * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ|) ∧
      (∀ q, (∀ i, 0 ≤ q i) →
        cycleDualObj d (fun i ω ↦ (P.cycleVal 0 ω i).1)
          (fun i ω ↦ (P.cycleVal 0 ω i).2) (P.cycleLen 0) μ pStar ≤
        cycleDualObj d (fun i ω ↦ (P.cycleVal 0 ω i).1)
          (fun i ω ↦ (P.cycleVal 0 ω i).2) (P.cycleLen 0) μ q) ∧
      (∀ i, pStar i = 0 ↔
        0 < cycleDualSubgrad d (fun i ω ↦ (P.cycleVal 0 ω i).1)
          (fun i ω ↦ (P.cycleVal 0 ω i).2) (P.cycleLen 0) μ pStar i) ∧
      ∀ K : ℝ, ∃ π : DualBasedPolicy 1,
        K * ∫ ω, ((∑ t ∈ Finset.univ.filter (fun t : Fin 2 ↦
            t.1 < depletionTime (fun j : Fin 2 ↦ (P.value j.1 ω).1)
              (fun j : Fin 2 ↦ (P.value j.1 ω).2) d π 1),
            ‖dualPolicyPrice (fun j : Fin 2 ↦ (P.value j.1 ω).1)
              (fun j : Fin 2 ↦ (P.value j.1 ω).2) d π t - pStar‖ ^ 2) +
          (((2 - depletionTime (fun j : Fin 2 ↦ (P.value j.1 ω).1)
            (fun j : Fin 2 ↦ (P.value j.1 ω).2) d π 1 : ℕ) : ℝ)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin 1 ↦ 0 < pStar i),
            dualPolicyLeftover (fun j : Fin 2 ↦ (P.value j.1 ω).1)
              (fun j : Fin 2 ↦ (P.value j.1 ω).2) d π 2 i) ∂μ <
          regret P d π 2 := by
  let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 / 2 : ℝ)
  let pStar : EuclideanSpace ℝ (Fin 1) := 0
  have ha := unif2Regen_assumptions
  refine ⟨ℕ → ℝ, inferInstance, unif2Meas, inferInstance, unif2Regen, d, pStar,
    mem_omegaP_iff.mpr ⟨fun _ ↦ le_rfl, by simp [pStar]⟩, fun i ↦ by fin_cases i; norm_num [d],
    ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2, fun K ↦ ?_⟩
  let ε : ℝ := min (1 / 2) (1 / (4 * max K 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  have hK_eps : K * (ε ^ 3 / 2) < ε ^ 2 / 4 := by
    have hm_pos : (0 : ℝ) < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
    have h1 : K * ε ≤ max K 1 * (1 / (4 * max K 1)) :=
      mul_le_mul (le_max_left K 1) (min_le_right _ _) hε_pos.le (by positivity)
    have h2 : max K 1 * (1 / (4 * max K 1)) = 1 / 4 := by field_simp [hm_pos.ne']
    nlinarith [sq_pos_of_pos hε_pos]
  let π : DualBasedPolicy 1 :=
    { priceRule := fun t hist ↦ if h : t = 1 then
        WithLp.toLp 2 fun _ : Fin 1 ↦ if (hist ⟨0, by omega⟩).1.2 < ε then ε else 0 else 0
      measurable_priceRule := fun t ↦ by
        by_cases ht : t = 1
        · subst ht; simp only [↓reduceDIte]
          exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.measurable.comp
            (measurable_pi_iff.mpr fun _ ↦ Measurable.ite (measurableSet_lt (measurable_snd.comp
              (measurable_fst.comp (measurable_pi_apply _))) measurable_const)
              measurable_const measurable_const)
        · simp only [ht, ↓reduceDIte]; exact measurable_const }
  refine ⟨π, ?_⟩
  let aF : (ℕ → ℝ) → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun ω j ↦ (unif2Regen.value j.1 ω).1
  let rF : (ℕ → ℝ) → Fin 2 → ℝ := fun ω j ↦ (unif2Regen.value j.1 ω).2
  have hunit_inner (v : EuclideanSpace ℝ (Fin 1)) : ⟪unitVec1, v⟫_ℝ = v 0 := by
    rw [inner_eq_sum_re]; simp [unitVec1]
  have htraj : ∀ᵐ ω ∂unif2Meas,
      offlineOptRev (aF ω) (rF ω) d - dualPolicyRev (aF ω) (rF ω) d π =
        (if ω 0 < ε then ω 0 else 0) ∧ depletionTime (aF ω) (rF ω) d π 1 = 2 ∧
      dualPolicyPrice (aF ω) (rF ω) d π 0 = 0 ∧ dualPolicyPrice (aF ω) (rF ω) d π 1 =
        (WithLp.toLp 2 fun _ : Fin 1 ↦ if ω 0 < ε then ε else 0) := by
    filter_upwards [unif2_eval0_mem] with ω hω
    have hr0 : rF ω 0 = ω 0 := unif2Regen_value_snd_eq 0 ω
    have hr1 : rF ω 1 = ω 0 := unif2Regen_value_snd_eq 1 ω
    have ha0 : aF ω 0 = unitVec1 := unif2Regen_value_fst 0 ω
    have ha1 : aF ω 1 = unitVec1 := unif2Regen_value_fst 1 ω
    have hp0 : dualPolicyPrice (aF ω) (rF ω) d π 0 = 0 := by simp [dualPolicyPrice_def, π]
    have hp1 : dualPolicyPrice (aF ω) (rF ω) d π 1 =
        (WithLp.toLp 2 fun _ : Fin 1 ↦ if ω 0 < ε then ε else 0) := by
      rw [dualPolicyPrice_def]; simp only [π]; ext i; simp [rF, hr0]
    have hx0 : dualPolicyAction (aF ω) (rF ω) d π 0 = 1 := by
      rw [dualPolicyAction_eq_ite_leftover, Fin.val_zero, dualPolicyLeftover_zero, hp0, ha0, hr0]
      simp only [inner_zero_right, hω.1, ↓reduceIte, mul_one, ite_eq_left_iff]
      intro hnot; exfalso; apply hnot; intro i; fin_cases i
      change unitVec1 0 ≤ (2 : ℝ) * d 0
      have hu0 : unitVec1 0 = 1 := rfl
      have hd0 : d 0 = 3 / 2 := rfl
      rw [hu0, hd0]; norm_num
    have hb1 : dualPolicyLeftover (aF ω) (rF ω) d π 1 0 = 2 := by
      rw [dualPolicyLeftover_succ (aF ω) (rF ω) d π (t := 0) (by norm_num), dualPolicyLeftover_zero]
      change 2 * (3 / 2 : ℝ) - dualPolicyAction (aF ω) (rF ω) d π 0 * (aF ω 0) 0 = 2
      rw [hx0, ha0]; simp [unitVec1]; norm_num
    have hx1 : dualPolicyAction (aF ω) (rF ω) d π 1 = if ω 0 < ε then 0 else 1 := by
      rw [dualPolicyAction_eq_ite_leftover, hp1, ha1, hr1, hunit_inner]
      have hpi_eq : (WithLp.toLp 2 fun _ : Fin 1 ↦ if ω 0 < ε then ε else 0) 0 =
          if ω 0 < ε then ε else 0 := rfl
      rw [hpi_eq]
      by_cases hlt : ω 0 < ε
      · simp only [hlt, ↓reduceIte, not_lt.mpr hlt.le]; split_ifs <;> rfl
      · simp only [hlt, ↓reduceIte, hω.1]
        refine ite_eq_left_iff.mpr fun hnot ↦ absurd (Fin.forall_fin_one.mpr ?_) hnot
        rw [Fin.val_one, hb1]; change unitVec1 0 * 1 ≤ 2
        have hu0 : unitVec1 0 = 1 := rfl
        rw [hu0]; norm_num
    have hoff : offlineOptRev (aF ω) (rF ω) d = 2 * ω 0 := by
      rw [offlineOptRev_def]
      refine IsGreatest.csSup_eq ⟨⟨fun _ ↦ 1, ?_, by simp [olpPrimalObj_def, hr0, hr1]; ring⟩, ?_⟩
      · change olpPrimalFeasible (aF ω) ((2 : ℝ) • d) (fun _ ↦ 1)
        rw [olpPrimalFeasible_iff]
        exact ⟨Fin.forall_fin_one.mpr (by simp [ha0, ha1, unitVec1, d]; norm_num),
          fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
      · rintro _ ⟨x, hx, rfl⟩
        change olpPrimalFeasible (aF ω) ((2 : ℝ) • d) x at hx; rw [olpPrimalFeasible_iff] at hx
        simp only [olpPrimalObj_def, Fin.sum_univ_two, hr0, hr1]
        nlinarith [(hx.2 0).2, (hx.2 1).2, hω.1]
    have hrev : dualPolicyRev (aF ω) (rF ω) d π = if ω 0 < ε then ω 0 else 2 * ω 0 := by
      rw [dualPolicyRev_def, Fin.sum_univ_two, hr0, hr1, hx0, hx1]; split_ifs <;> ring
    have hdep : depletionTime (aF ω) (rF ω) d π 1 = 2 := by
      rw [depletionTime_def]
      set S := insert 2 ((Finset.range 2).filter fun t ↦
        ∃ i : Fin 1, dualPolicyLeftover (aF ω) (rF ω) d π t i < 1)
      rcases mem_insert.mp (Finset.min'_mem S (insert_nonempty 2 _)) with heq | hfilt
      · exact heq
      · obtain ⟨ht2, i, hi⟩ := mem_filter.mp hfilt; fin_cases i
        change (dualPolicyLeftover (aF ω) (rF ω) d π (S.min' _)).ofLp 0 < 1 at hi
        rcases (by omega : S.min' _ < 2 → S.min' _ = 0 ∨ S.min' _ = 1) (Finset.mem_range.mp ht2)
          with h0 | h1
        · rw [h0, dualPolicyLeftover_zero] at hi; simp [d] at hi; linarith
        · rw [h1] at hi; linarith [hb1]
    exact ⟨by rw [hoff, hrev]; split_ifs <;> ring, hdep, hp0, hp1⟩
  have heval_map : unif2Meas.map (fun ω : ℕ → ℝ ↦ ω 0) = unif2Prob :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unif2Prob) 0).map_eq
  have hLHS : ∫ ω, ((∑ t ∈ Finset.univ.filter (fun t : Fin 2 ↦
        t.1 < depletionTime (aF ω) (rF ω) d π 1),
        ‖dualPolicyPrice (aF ω) (rF ω) d π t - pStar‖ ^ 2) +
      (((2 - depletionTime (aF ω) (rF ω) d π 1 : ℕ) : ℝ)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin 1 ↦ 0 < pStar i),
        dualPolicyLeftover (aF ω) (rF ω) d π 2 i) ∂unif2Meas = ε ^ 3 / 2 := by
    have hfilt0 : Finset.univ.filter (fun i : Fin 1 ↦ 0 < pStar i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ by simp [pStar]
    have hae_val : (fun ω : ℕ → ℝ ↦
        (∑ t ∈ Finset.univ.filter (fun t : Fin 2 ↦ t.1 < depletionTime (aF ω) (rF ω) d π 1),
            ‖dualPolicyPrice (aF ω) (rF ω) d π t - pStar‖ ^ 2) +
          (((2 - depletionTime (aF ω) (rF ω) d π 1 : ℕ) : ℝ)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin 1 ↦ 0 < pStar i),
            dualPolicyLeftover (aF ω) (rF ω) d π 2 i) =ᵐ[unif2Meas]
        fun ω ↦ (Set.Iio ε).indicator (fun _ ↦ ε ^ 2) (ω 0) := by
      filter_upwards [htraj] with ω ⟨_, hdep, hp0, hp1⟩
      rw [hdep, hfilt0, sum_empty, Nat.sub_self, Nat.cast_zero, add_zero, add_zero,
        show (Finset.univ.filter fun t : Fin 2 ↦ t.1 < 2) = Finset.univ by decide,
        Fin.sum_univ_two, hp0, hp1]
      simp only [pStar, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add]
      by_cases hlt : ω 0 < ε <;> simp [hlt, EuclideanSpace.real_norm_sq_eq]
    rw [integral_congr_ae hae_val, ← integral_map (measurable_pi_apply 0).aemeasurable
      (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable, heval_map,
      integral_indicator_const _ measurableSet_Iio, smul_eq_mul, Measure.real, unif2Prob,
      TauCeti.Probability.uniformMeasure_Iio (by norm_num : (0 : ℝ) < 2) (by linarith),
      ENNReal.toReal_ofReal (by linarith)]; ring
  have hRHS : regret unif2Regen d π 2 = ε ^ 2 / 4 := by
    have hmap_r0 : ∫ ω : ℕ → ℝ, (if ω 0 < ε then ω 0 else 0) ∂unif2Meas =
        ∫ x : ℝ, (if x < ε then x else 0) ∂unif2Prob := by
      rw [← heval_map]; symm; exact integral_map (measurable_pi_apply 0).aemeasurable
        (Measurable.ite measurableSet_Iio measurable_id measurable_const).aestronglyMeasurable
    rw [regret_def, integral_congr_ae (htraj.mono fun ω h ↦ h.1), hmap_r0, unif2Prob,
      TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul]
    have hI1 : IntervalIntegrable (fun x : ℝ ↦ if x < ε then x else 0) volume 0 ε :=
      (intervalIntegrable_congr_ae (by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [Measure.ae_ne volume ε] with x hne hx
        rw [Set.uIoc_of_le hε_pos.le, Set.mem_Ioc] at hx; simp [lt_of_le_of_ne hx.2 hne])).mp
        continuousOn_id.intervalIntegrable
    have hI2 : IntervalIntegrable (fun x : ℝ ↦ if x < ε then x else 0) volume ε 2 :=
      (intervalIntegrable_congr fun x hx ↦ by
        rw [Set.uIoc_of_le (by linarith : ε ≤ 2), Set.mem_Ioc] at hx
        simp [not_lt.mpr hx.1.le]).mp (intervalIntegrable_const (c := (0 : ℝ)))
    have h1 : ∫ x in (0 : ℝ)..ε, (if x < ε then x else 0) = ε ^ 2 / 2 := by
      have heq : ∫ x in (0 : ℝ)..ε, (if x < ε then x else 0) = ∫ x in (0 : ℝ)..ε, x := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume ε] with x hne hx
        rw [Set.uIoc_of_le hε_pos.le, Set.mem_Ioc] at hx; simp [lt_of_le_of_ne hx.2 hne]
      rw [heq, integral_id]; ring
    have h2 : ∫ x in ε..2, (if x < ε then x else 0) = 0 := by
      have heq : ∫ x in ε..2, (if x < ε then x else 0) = ∫ _ in ε..2, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by linarith : ε ≤ 2), Set.mem_Icc] at hx; simp [not_lt.mpr hx.1]
      rw [heq, intervalIntegral.integral_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, h1, h2, add_zero]; ring
  rw [hLHS, hRHS]; exact hK_eps

end Papers.arxiv_2209_08657

end
end

