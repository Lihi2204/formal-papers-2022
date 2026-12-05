module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenting Liu, Jinlong Lei, Peng Yi, Yiguang
   Hong, "No-regret learning for repeated non-cooperative games with lossy bandits",
   arXiv:2205.06968 (v1), https://arxiv.org/abs/2205.06968. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06968.Defs
public import Papers.arxiv_2205_06968.EmpiricalStepSize
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Independence.CondExp

/-!
# OGD-lb Trajectory Adaptedness and SPSA Gradient Bias-Variance Analysis

Feasibility, `ℱ_k`-adaptedness, and `L²`/Bochner integrability of `OGD-lb` iterates and one-point
SPSA estimators, martingale noise `spsaNoise`, systematic bias `spsaBias`, `δ`-smoothed utility
`smoothedGameUtility`, Stokes smoothed-gradient identity, Lipschitz bias bounds, and noise
second-moment bounds under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2205_06968
open Filter MeasureTheory GameTheory Optimization
open ProbabilityTheory (HasLaw Indep indep_of_indep_of_le_right)
open TauCeti.Probability (uniformSphereMeasure uniformBallMeasure ae_mem_ball_uniformBallMeasure
  integral_coe_uniformSphereMeasure)
open scoped Topology InnerProductSpace

/-! ### 1. Trajectory Feasibility, Channel Adaptedness, and SPSA Integrability -/

section TrajectoryAndAdaptedness
variable {Ω : Type*} {N : ℕ} {d : Fin N → ℕ}

/-- A step-size sequence `γ_seq` is channel-adapted if at each round `k ≥ 1`, `γ_seq i k` is
strongly measurable with respect to `ℱ_k ⊔ σ(I_i^k)` and square-integrable under `ℙ`. -/
def IsChannelAdaptedStep [MeasurableSpace Ω] (a₁ : Ω → ProfileSpace d)
    (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i) (I_seq : Fin N → ℕ → Ω → ℝ)
    (ℙ : Measure Ω) (γ_seq : Fin N → ℕ → Ω → ℝ) : Prop :=
  ∀ i k, 1 ≤ k → StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq k ⊔
    MeasurableSpace.comap (I_seq i k) inferInstance] (γ_seq i k) ∧
    Integrable (fun ω ↦ (γ_seq i k ω) ^ 2) ℙ ∧ Integrable (γ_seq i k) ℙ
theorem isChannelAdaptedStep_def [MeasurableSpace Ω] (a₁ : Ω → ProfileSpace d)
    (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i) (I_seq : Fin N → ℕ → Ω → ℝ) (ℙ : Measure Ω)
    (γ_seq : Fin N → ℕ → Ω → ℝ) :
    IsChannelAdaptedStep a₁ lam_seq I_seq ℙ γ_seq = (∀ i k, 1 ≤ k →
      StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq k ⊔
        MeasurableSpace.comap (I_seq i k) inferInstance] (γ_seq i k) ∧
      Integrable (fun ω ↦ (γ_seq i k ω) ^ 2) ℙ ∧ Integrable (γ_seq i k) ℙ) := by rfl
@[simp, grind =] theorem isChannelAdaptedStep_iff [MeasurableSpace Ω] {a₁ : Ω → ProfileSpace d}
    {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i} {I_seq : Fin N → ℕ → Ω → ℝ} {ℙ : Measure Ω}
    {γ_seq : Fin N → ℕ → Ω → ℝ} :
    IsChannelAdaptedStep a₁ lam_seq I_seq ℙ γ_seq ↔ ∀ i k, 1 ≤ k →
      StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq k ⊔
        MeasurableSpace.comap (I_seq i k) inferInstance] (γ_seq i k) ∧
      Integrable (fun ω ↦ (γ_seq i k ω) ^ 2) ℙ ∧ Integrable (γ_seq i k) ℙ := by rfl

/-- Any deterministic step-size schedule `γ_det` is channel-adapted on a finite measure space. -/
theorem isChannelAdaptedStep_of_deterministic [MeasurableSpace Ω] (a₁ : Ω → ProfileSpace d)
    (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i) (I_seq : Fin N → ℕ → Ω → ℝ)
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ] (γ_det : Fin N → ℕ → ℝ) :
    IsChannelAdaptedStep a₁ lam_seq I_seq ℙ (fun i k _ ↦ γ_det i k) :=
  fun _ _ _ ↦ ⟨stronglyMeasurable_const, integrable_const _, integrable_const _⟩

/-- The empirical step size `empiricalStepSize I_seq q` is channel-adapted for every `q : ℝ`. -/
theorem isChannelAdaptedStep_of_empirical [MeasurableSpace Ω] {ℙ : Measure Ω} {A : ActionSets d}
    {p : Fin N → ℝ} {a₁ : Ω → ProfileSpace d} {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i}
    {I_seq : Fin N → ℕ → Ω → ℝ} (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) (q : ℝ) :
    IsChannelAdaptedStep a₁ lam_seq I_seq ℙ (empiricalStepSize I_seq q) := by
  have := hnoise.isProbabilityMeasure; intro i k hk
  have hemp_m : Measurable[ogdLbFiltration a₁ lam_seq I_seq k ⊔
      MeasurableSpace.comap (I_seq i k) inferInstance] (empiricalStepSize I_seq q i k) := by
    rw [empiricalStepSize_def]; refine measurable_const.div (Measurable.pow_const ?_ q)
    rw [updateCount_def]; refine Finset.measurable_sum (Finset.Icc 1 k) fun t ht ↦ ?_
    rcases lt_or_eq_of_le (Finset.mem_Icc.mp ht).2 with hlt | rfl
    · exact (measurable_I_seq_ogdLbFiltration a₁ lam_seq (hnoise.measurable_I i
        (Finset.mem_Icc.mp ht).1) (Finset.mem_Icc.mp ht).1 hlt).mono le_sup_left le_rfl
    · exact (comap_measurable (f := I_seq i t)).mono le_sup_right le_rfl
  let B : ℝ := max 1 ((k : ℝ) ^ (-q)); have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hbd : ∀ ω, ‖empiricalStepSize I_seq q i k ω‖ ≤ B := fun ω ↦ by
    rw [Real.norm_eq_abs, empiricalStepSize_apply, updateCount_apply]
    have h01 : ∀ t ∈ Finset.Icc 1 k, I_seq i t ω = 0 ∨ I_seq i t ω = 1 :=
      fun t ht ↦ hnoise.I_eq_zero_or_one i (Finset.mem_Icc.mp ht).1 ω
    have hnn : ∀ t ∈ Finset.Icc 1 k, 0 ≤ I_seq i t ω :=
      fun t ht ↦ by rcases h01 t ht with h | h <;> linarith
    by_cases hz : ∀ t ∈ Finset.Icc 1 k, I_seq i t ω = 0
    · rw [Finset.sum_eq_zero hz]; by_cases hq0 : q = 0 <;> simp [hq0, Real.zero_rpow, hB, B]
    · push Not at hz; obtain ⟨t₀, ht₀, hne⟩ := hz
      have h1 : 1 ≤ ∑ t ∈ Finset.Icc 1 k, I_seq i t ω :=
        (h01 t₀ ht₀).resolve_left hne ▸ Finset.single_le_sum hnn ht₀
      have hpos : 0 < ∑ t ∈ Finset.Icc 1 k, I_seq i t ω := zero_lt_one.trans_le h1
      rw [one_div, ← Real.rpow_neg hpos.le, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
      by_cases hq : 0 ≤ q
      · rw [Real.rpow_neg hpos.le]
        exact (inv_le_one_of_one_le₀ (Real.one_le_rpow h1 hq)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow hpos.le ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun t ht ↦
          by rcases h01 t ht with h | h <;> linarith).trans_eq (by simp [Nat.card_Icc]))
          (by linarith)).trans (le_max_right _ _)
  have hL2 := MemLp.of_bound (p := 2) (μ := ℙ) (hemp_m.mono (sup_le
    ((ogdLbFiltration a₁ lam_seq I_seq).le k) (hnoise.measurable_I i hk).comap_le)
    le_rfl).aestronglyMeasurable B (.of_forall hbd)
  exact ⟨hemp_m.stronglyMeasurable, hL2.integrable_sq, hL2.integrable one_le_two⟩

private lemma measurable_pi_of_eval {Ω' ι : Type*} {β : ι → Type*} [∀ j, MeasurableSpace (β j)]
    (m : MeasurableSpace Ω') {g : Ω' → ∀ j, β j} (hg : ∀ j, Measurable[m] (fun ω ↦ g ω j)) :
    Measurable[m] g := by let _ : MeasurableSpace Ω' := m; exact Measurable.of_eval hg

section FeasibilityAndBounds
variable {A : ActionSets d} {c : ∀ i, ActionSpace d i} {r L : Fin N → ℝ} {u : UtilityFn d}
  (hgame : IsConcaveLipschitzGame A c r L u)
include hgame

/-- Every stage `k` of the `OGD-lb` trajectory stays inside `piLpStrategySet A`. -/
theorem ogdLbTrajectory_mem_piLpStrategySet (γ_seq : Fin N → ℕ → Ω → ℝ) (δ_seq : ℕ → ℝ)
    {a₁ : Ω → ProfileSpace d} (ha₁ : ∀ ω, a₁ ω ∈ piLpStrategySet A)
    (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i) (I_seq : Fin N → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω ∈ piLpStrategySet A := by
  induction k with
  | zero => simpa only [ogdLbTrajectory_zero] using ha₁ ω
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa only [Nat.zero_add, ogdLbTrajectory_one] using ha₁ ω
    · rw [ogdLbTrajectory_succ_of_pos A c r u γ_seq δ_seq a₁ lam_seq I_seq
        (Nat.pos_of_ne_zero hk0), mem_piLpStrategySet_iff]; intro i; rw [ogdLbStep_apply]
      split_ifs
      · rw [projActionSet_eq_hilbertProjection (hgame.nonempty i) (hgame.isComplete i)
          (hgame.convex i)]; exact hilbertProjection_mem _ _ _ _ _
      · exact (mem_piLpStrategySet_iff.mp ih) i

/-- Every stage `k` of `ogdLbApplied` stays in `piLpStrategySet A` when `0 < δ_seq k < r i`. -/
theorem ogdLbApplied_mem_piLpStrategySet (γ_seq : Fin N → ℕ → Ω → ℝ) (δ_seq : ℕ → ℝ)
    {a₁ : Ω → ProfileSpace d} (ha₁ : ∀ ω, a₁ ω ∈ piLpStrategySet A)
    (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i) (I_seq : Fin N → ℕ → Ω → ℝ)
    {k : ℕ} (hδ0 : 0 < δ_seq k) (hδr : ∀ i, δ_seq k < r i) (ω : Ω) :
    ogdLbApplied A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω ∈ piLpStrategySet A :=
  ogdLbApplied_apply .. ▸ hgame.appliedAction_mem_piLpStrategySet
    (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq ha₁ lam_seq I_seq k ω) hδ0 hδr _

private lemma measurable_spsaGradEst_comp {m : MeasurableSpace Ω} {δ : ℝ} (hδ0 : 0 < δ)
    (hδr : ∀ j, δ < r j) {a : Ω → ProfileSpace d} (ha : Measurable[m] a)
    (ha_mem : ∀ ω, a ω ∈ piLpStrategySet A) {lam : ∀ j, Ω → UnitSphere d j}
    (hlam : ∀ j, Measurable[m] (lam j)) (i : Fin N) :
    Measurable[m] (fun ω ↦ spsaGradEst c r u δ (a ω) (fun j ↦ lam j ω) i) := by
  have ha_c (j) := (PiLp.continuous_apply 2 (ActionSpace d) j).measurable.comp ha
  have happ_c : ∀ j, Measurable[m] (fun ω ↦ appliedAction c r δ (a ω) (fun j' ↦ lam j' ω) j) :=
    fun j ↦ by
      simp only [appliedAction_apply, perturbDir_apply]; exact (ha_c j).add
        (((measurable_subtype_coe.comp (hlam j)).sub (((ha_c j).sub measurable_const).const_smul
          (r j)⁻¹)).const_smul δ)
  have hu_m := (hgame.continuousOn i).domRestrict.measurable.comp ((measurable_pi_of_eval m
    happ_c).subtype_mk (h := fun ω j _ ↦ (mem_piLpStrategySet_iff.mp
      (hgame.appliedAction_mem_piLpStrategySet (ha_mem ω) hδ0 hδr _)) j))
  simp only [spsaGradEst_def]; exact (hu_m.const_mul ((d i : ℝ) / δ)).smul
    (measurable_subtype_coe.comp (hlam i))

/-- Each `OGD-lb` iterate `a_k` is strongly measurable with respect to `ogdLbFiltration`. -/
theorem stronglyMeasurable_ogdLbTrajectory [MeasurableSpace Ω] {ℙ : Measure Ω} {p : Fin N → ℝ}
    {γ_seq : Fin N → ℕ → Ω → ℝ} {δ_seq : ℕ → ℝ} {a₁ : Ω → ProfileSpace d}
    {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i} {I_seq : Fin N → ℕ → Ω → ℝ}
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
    (hadapt : IsChannelAdaptedStep a₁ lam_seq I_seq ℙ γ_seq) {k : ℕ}
    (hδ0 : ∀ s, 1 ≤ s → s < k → 0 < δ_seq s) (hδr : ∀ s, 1 ≤ s → s < k → ∀ i, δ_seq s < r i) :
    StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq k]
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k) := by
  induction k with
  | zero => rw [ogdLbTrajectory_def]; exact (measurable_a₁_ogdLbFiltration lam_seq I_seq
      hnoise.measurable_a₁ 0).stronglyMeasurable
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [Nat.zero_add, show ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq 1 = a₁ from
        funext (ogdLbTrajectory_one A c r u γ_seq δ_seq a₁ lam_seq I_seq)]
      exact (measurable_a₁_ogdLbFiltration _ _ hnoise.measurable_a₁ 1).stronglyMeasurable
    · have hk := Nat.pos_of_ne_zero hk0
      have ha_k := (ih (fun s hs h ↦ hδ0 s hs (Nat.lt_succ_of_lt h)) (fun s hs h ↦ hδr s hs
        (Nat.lt_succ_of_lt h))).measurable.mono ((ogdLbFiltration a₁ lam_seq I_seq).mono
        (Nat.le_succ k)) le_rfl
      have hI_k := fun j ↦ measurable_I_seq_ogdLbFiltration a₁ lam_seq
        (hnoise.measurable_I j hk) hk (Nat.lt_succ_self k)
      have ha_c := fun j ↦ (PiLp.continuous_apply 2 (ActionSpace d) j).measurable.comp ha_k
      rw [show ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (k + 1) = fun ω ↦ ogdLbStep A
        c r u (γ_seq · k ω) (δ_seq k) (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)
        (lam_seq · k ω) (I_seq · k ω) from
        funext (ogdLbTrajectory_succ_of_pos A c r u γ_seq δ_seq a₁ lam_seq I_seq hk)]
      refine ((PiLp.continuous_toLp 2 (ActionSpace d)).measurable.comp (measurable_pi_of_eval
        (ogdLbFiltration a₁ lam_seq I_seq (k + 1)) fun i ↦ ?_)).stronglyMeasurable
      simp only [ogdLbStep_apply]; exact Measurable.ite ((hI_k i) (measurableSet_singleton 1))
        ((continuous_projActionSet (A i)).measurable.comp ((ha_c i).add
          (((hadapt i k hk).1.measurable.mono (sup_le ((ogdLbFiltration a₁ lam_seq I_seq).mono
            (Nat.le_succ k)) (hI_k i).comap_le) le_rfl).smul (measurable_spsaGradEst_comp hgame
            (hδ0 k hk (Nat.lt_succ_self k)) (hδr k hk (Nat.lt_succ_self k)) ha_k
            (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k)
            (fun j ↦ measurable_lam_seq_ogdLbFiltration a₁ I_seq (hnoise.measurable_lam j hk) hk
              (Nat.lt_succ_self k)) i)))) (ha_c i)

/-- Pointwise norm bound on the one-point SPSA gradient estimator `spsaGradEst`. -/
theorem norm_spsaGradEst_le {δ : ℝ} (hδ0 : 0 < δ) (hδr : ∀ j, δ < r j)
    {a : ProfileSpace d} (ha : a ∈ piLpStrategySet A) (lam : ∀ j, UnitSphere d j) (i : Fin N) :
    ‖spsaGradEst c r u δ a lam i‖ ≤ utilityBound A u i / δ := by
  rw [spsaGradEst_apply, norm_smul, norm_eq_of_mem_sphere (lam i), mul_one, Real.norm_eq_abs,
    div_mul_eq_mul_div, abs_div, abs_of_pos hδ0]
  exact div_le_div_of_nonneg_right (hgame.abs_dim_mul_utility_le_utilityBound i fun j _ ↦
    (mem_piLpStrategySet_iff.mp (hgame.appliedAction_mem_piLpStrategySet ha hδ0 hδr lam)) j) hδ0.le

/-- Pointwise squared-norm bound on the one-point SPSA gradient estimator `spsaGradEst`. -/
theorem norm_spsaGradEst_sq_le {δ : ℝ} (hδ0 : 0 < δ) (hδr : ∀ j, δ < r j)
    {a : ProfileSpace d} (ha : a ∈ piLpStrategySet A) (lam : ∀ j, UnitSphere d j) (i : Fin N) :
    ‖spsaGradEst c r u δ a lam i‖ ^ 2 ≤ (utilityBound A u i) ^ 2 / δ ^ 2 := by
  rw [← div_pow, sq_le_sq, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (div_nonneg (utilityBound_nonneg A u i) hδ0.le)]
  exact norm_spsaGradEst_le hgame hδ0 hδr ha lam i

section StageMeasurability
variable [MeasurableSpace Ω] {ℙ : Measure Ω} {p : Fin N → ℝ} {γ_seq : Fin N → ℕ → Ω → ℝ}
  {δ_seq : ℕ → ℝ} {a₁ : Ω → ProfileSpace d} {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i}
  {I_seq : Fin N → ℕ → Ω → ℝ} (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
  (hadapt : IsChannelAdaptedStep a₁ lam_seq I_seq ℙ γ_seq) {k : ℕ} (hk : 1 ≤ k)
  (hδ0 : ∀ s, 1 ≤ s → s ≤ k → 0 < δ_seq s) (hδr : ∀ s, 1 ≤ s → s ≤ k → ∀ j, δ_seq s < r j)
include hnoise hadapt hk hδ0 hδr

/-- Ambient strong measurability of the stage-`k` SPSA gradient estimator. -/
theorem stronglyMeasurable_spsaGradEst (i : Fin N) :
    StronglyMeasurable (fun ω ↦ spsaGradEst c r u (δ_seq k)
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω) i) :=
  (measurable_spsaGradEst_comp hgame (hδ0 k hk le_rfl) (hδr k hk le_rfl)
    ((stronglyMeasurable_ogdLbTrajectory hgame hnoise hadapt (fun s hs h ↦ hδ0 s hs h.le)
      (fun s hs h ↦ hδr s hs h.le)).measurable.mono ((ogdLbFiltration a₁ lam_seq I_seq).le k)
      le_rfl) (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq
      k) (fun j ↦ hnoise.measurable_lam j hk) i).stronglyMeasurable

/-- Square-integrability (`MemLp ... 2 ℙ`) of the stage-`k` SPSA gradient estimator. -/
theorem memLp_spsaGradEst (i : Fin N) :
    MemLp (fun ω ↦ spsaGradEst c r u (δ_seq k)
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω) i) 2 ℙ :=
  have := hnoise.isProbabilityMeasure; MemLp.of_bound (stronglyMeasurable_spsaGradEst hgame
    hnoise hadapt hk hδ0 hδr i).aestronglyMeasurable (utilityBound A u i / δ_seq k) (.of_forall
    fun ω ↦ norm_spsaGradEst_le hgame (hδ0 k hk le_rfl) (hδr k hk le_rfl)
      (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k ω) _ i)

/-- Bochner integrability of the stage-`k` SPSA gradient estimator. -/
theorem integrable_spsaGradEst (i : Fin N) :
    Integrable (fun ω ↦ spsaGradEst c r u (δ_seq k)
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω) i) ℙ :=
  have := hnoise.isProbabilityMeasure
  (memLp_spsaGradEst hgame hnoise hadapt hk hδ0 hδr i).integrable one_le_two
end StageMeasurability
end FeasibilityAndBounds
end TrajectoryAndAdaptedness

/-! ### 2. SPSA Martingale-Difference Noise, Bias, and Smoothed Game Utility -/

section NoiseBiasAndSmoothedUtility
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {d : Fin N → ℕ}
  (A : ActionSets d) (c : ∀ i, ActionSpace d i) (r : Fin N → ℝ) (u : UtilityFn d)
  (γ_seq : Fin N → ℕ → Ω → ℝ) (δ_seq : ℕ → ℝ) (a₁ : Ω → ProfileSpace d)
  (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i) (I_seq : Fin N → ℕ → Ω → ℝ) (ℙ : Measure Ω)

/-- SPSA martingale-difference estimation noise `ρ_{i, k+1} = ĝ_{i, k} - 𝔼[ĝ_{i, k} | ℱ_k]`. -/
noncomputable def spsaNoise (i : Fin N) (k : ℕ) (ω : Ω) : ActionSpace d i :=
  spsaGradEst c r u (δ_seq k) (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)
    (lam_seq · k ω) i - ℙ[fun ω' ↦ spsaGradEst c r u (δ_seq k) (ogdLbTrajectory A c r u γ_seq
      δ_seq a₁ lam_seq I_seq k ω') (lam_seq · k ω') i | ogdLbFiltration a₁ lam_seq I_seq k] ω
theorem spsaNoise_def (i : Fin N) (k : ℕ) :
    spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k = fun ω ↦ spsaGradEst c r u (δ_seq k)
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω) i -
      ℙ[fun ω' ↦ spsaGradEst c r u (δ_seq k) (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq
        k ω') (lam_seq · k ω') i | ogdLbFiltration a₁ lam_seq I_seq k] ω := by rfl
@[simp, grind =] theorem spsaNoise_apply (i : Fin N) (k : ℕ) (ω : Ω) :
    spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω = spsaGradEst c r u (δ_seq k)
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω) i -
      ℙ[fun ω' ↦ spsaGradEst c r u (δ_seq k) (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq
        k ω') (lam_seq · k ω') i | ogdLbFiltration a₁ lam_seq I_seq k] ω := by rfl

/-- Systematic bias `ζ_{i, k} = 𝔼[ĝ_{i, k} | ℱ_k] - g_i(a_k)` of the SPSA estimator. -/
noncomputable def spsaBias (i : Fin N) (k : ℕ) (ω : Ω) : ActionSpace d i :=
  ℙ[fun ω' ↦ spsaGradEst c r u (δ_seq k) (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq
      I_seq k ω') (lam_seq · k ω') i | ogdLbFiltration a₁ lam_seq I_seq k] ω -
    partialGrad u i (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)
theorem spsaBias_def (i : Fin N) (k : ℕ) :
    spsaBias A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k = fun ω ↦ ℙ[fun ω' ↦ spsaGradEst c r u
        (δ_seq k) (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω') (lam_seq · k ω') i |
        ogdLbFiltration a₁ lam_seq I_seq k] ω -
      partialGrad u i (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) := by rfl
@[simp, grind =] theorem spsaBias_apply (i : Fin N) (k : ℕ) (ω : Ω) :
    spsaBias A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω = ℙ[fun ω' ↦ spsaGradEst c r u
        (δ_seq k) (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω') (lam_seq · k ω') i |
        ogdLbFiltration a₁ lam_seq I_seq k] ω -
      partialGrad u i (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) := by rfl

/-- Exact decomposition `ĝ_{i, k} = g_i(a_k) + ρ_{i, k+1} + ζ_{i, k}`. -/
theorem spsaGradEst_eq_partialGrad_add_noise_add_bias (i : Fin N) (k : ℕ) (ω : Ω) :
    spsaGradEst c r u (δ_seq k) (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)
        (lam_seq · k ω) i = partialGrad u i (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq
        I_seq k ω) + spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω +
      spsaBias A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω := by
  rw [spsaNoise_apply, spsaBias_apply]; abel

/-- The SPSA noise term `spsaNoise` has zero conditional expectation given `ℱ_k`. -/
theorem condExp_spsaNoise_ae_eq_zero [IsFiniteMeasure ℙ] (i : Fin N) (k : ℕ) :
    ℙ[fun ω ↦ spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω |
      ogdLbFiltration a₁ lam_seq I_seq k] =ᵐ[ℙ] 0 := by
  let X : Ω → ActionSpace d i := fun ω ↦ spsaGradEst c r u (δ_seq k)
    (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω) i
  rw [show (fun ω ↦ spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω) =
      X - ℙ[X | ogdLbFiltration a₁ lam_seq I_seq k] from
    funext (spsaNoise_apply A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k)]
  by_cases hX : Integrable X ℙ
  · exact (condExp_sub hX integrable_condExp _).mono fun ω hω ↦ by
      change _ = (0 : ActionSpace d i)
      rw [hω, Pi.sub_apply, condExp_of_stronglyMeasurable ((ogdLbFiltration a₁ lam_seq
        I_seq).le k) stronglyMeasurable_condExp integrable_condExp, sub_self]
  · rw [condExp_of_not_integrable hX, sub_zero, condExp_of_not_integrable hX]

section NoiseIntegrability
variable {L p : Fin N → ℝ} (hgame : IsConcaveLipschitzGame A c r L u)
  (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
  (hadapt : IsChannelAdaptedStep a₁ lam_seq I_seq ℙ γ_seq) {k : ℕ} (hk : 1 ≤ k)
  (hδ0 : ∀ s, 1 ≤ s → s ≤ k → 0 < δ_seq s) (hδr : ∀ s, 1 ≤ s → s ≤ k → ∀ j, δ_seq s < r j)
include hgame hnoise hadapt hk hδ0 hδr

/-- Square-integrability (`MemLp ... 2 ℙ`) of `spsaNoise`. -/
theorem memLp_spsaNoise (i : Fin N) :
    MemLp (fun ω ↦ spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω) 2 ℙ :=
  have hX := memLp_spsaGradEst hgame hnoise hadapt hk hδ0 hδr i
  (show (fun ω ↦ spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω) = _ from
    funext (spsaNoise_apply A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k)) ▸
    hX.sub (hX.condExp (m := ogdLbFiltration a₁ lam_seq I_seq k) one_le_two)

/-- Bochner integrability of `spsaNoise`. -/
theorem integrable_spsaNoise (i : Fin N) :
    Integrable (fun ω ↦ spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω) ℙ :=
  have := hnoise.isProbabilityMeasure; (memLp_spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ
    hgame hnoise hadapt hk hδ0 hδr i).integrable one_le_two
end NoiseIntegrability

/-- `δ`-smoothed player-`i` game utility averaged over the unit ball in coordinate `i` and over
the product of unit spheres in all player coordinates. -/
noncomputable def smoothedGameUtility {N : ℕ} {d : Fin N → ℕ} (u : UtilityFn d) (δ : ℝ)
    (i : Fin N) (x : ProfileSpace d) : ℝ :=
  ∫ w : ActionSpace d i, ∫ lam : (∀ j, UnitSphere d j),
    u i (Function.update (fun j ↦ x j + δ • (lam j : ActionSpace d j)) i (x i + δ • w))
      ∂(Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace d j))
    ∂(uniformBallMeasure (0 : ActionSpace d i) 1)
theorem smoothedGameUtility_def {N : ℕ} {d : Fin N → ℕ} (u : UtilityFn d) (δ : ℝ) (i : Fin N) :
    smoothedGameUtility u δ i = fun x : ProfileSpace d ↦ ∫ w : ActionSpace d i,
      ∫ lam : (∀ j, UnitSphere d j), u i (Function.update (fun j ↦
        x j + δ • (lam j : ActionSpace d j)) i (x i + δ • w))
        ∂(Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace d j))
      ∂(uniformBallMeasure (0 : ActionSpace d i) 1) := by rfl
@[simp, grind =] theorem smoothedGameUtility_apply {N : ℕ} {d : Fin N → ℕ} (u : UtilityFn d)
    (δ : ℝ) (i : Fin N) (x : ProfileSpace d) :
    smoothedGameUtility u δ i x = ∫ w : ActionSpace d i, ∫ lam : (∀ j, UnitSphere d j),
      u i (Function.update (fun j ↦ x j + δ • (lam j : ActionSpace d j)) i (x i + δ • w))
        ∂(Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace d j))
      ∂(uniformBallMeasure (0 : ActionSpace d i) 1) := by rfl
end NoiseBiasAndSmoothedUtility

/-! ### 3. SPSA Conditional Expectation, Stokes Smoothed Gradient, Bias, and Variance -/

section SpsaBiasVariance
variable {Ω : Type*} {N : ℕ} {d : Fin N → ℕ}

private lemma shrunkAction_update_mem_pi {A : ActionSets d} {c : ∀ i, ActionSpace d i}
    {r L : Fin N → ℝ} {u : UtilityFn d} (hgame : IsConcaveLipschitzGame A c r L u)
    {a : ProfileSpace d} (ha : a ∈ piLpStrategySet A) {δ : ℝ} (hδ0 : 0 < δ)
    (hδr : ∀ j, δ < r j) (i : Fin N) (lam : ∀ j, UnitSphere d j) {y : ActionSpace d i}
    (hy : y ∈ Metric.closedBall (shrunkAction c r δ a i) δ) :
    Function.update (fun j ↦ shrunkAction c r δ a j + δ • (lam j : ActionSpace d j)) i y ∈
      Set.pi Set.univ A := fun j _ ↦
  hgame.closedBall_shrunkAction_subset ((mem_piLpStrategySet_iff.mp ha) j) hδ0 (hδr j) <| by
    rcases eq_or_ne j i with rfl | hne
    · simpa [Function.update_self] using hy
    · simp [Function.update_of_ne hne, Metric.mem_closedBall, dist_eq_norm, norm_smul,
        Real.norm_of_nonneg hδ0.le]

private lemma ae_mem_ball_prod_univ {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] : ∀ᵐ q ∂((uniformBallMeasure (0 : E) 1).prod ν),
      q ∈ Metric.ball (0 : E) 1 ×ˢ (Set.univ : Set α) := by
  rw [ae_iff, show {q : E × α | q ∉ Metric.ball (0 : E) 1 ×ˢ (Set.univ : Set α)} =
    (Metric.ball (0 : E) 1)ᶜ ×ˢ Set.univ by ext q; simp, Measure.prod_prod]
  exact mul_eq_zero_of_left
    (ae_iff.mp (ae_mem_ball_uniformBallMeasure (c := (0 : E)) zero_lt_one)) _

private lemma continuous_update_ball_sphere_at {i : Fin N} (x : ∀ j, ActionSpace d j)
    (z : ActionSpace d i) (δ : ℝ) : Continuous (fun q : ActionSpace d i × (∀ j, UnitSphere d j) ↦
      Function.update (fun j ↦ x j + δ • (q.2 j : ActionSpace d j)) i (z + δ • q.1)) :=
  (by fun_prop : Continuous fun q : ActionSpace d i × (∀ j, UnitSphere d j) ↦
    fun j ↦ x j + δ • (q.2 j : ActionSpace d j)).update i (by fun_prop)

private lemma continuous_spsaGradEst_of_mem {α : Type*} [TopologicalSpace α] {A : ActionSets d}
    {c : ∀ i, ActionSpace d i} {r L : Fin N → ℝ} {u : UtilityFn d}
    (hgame : IsConcaveLipschitzGame A c r L u) {δ : ℝ} (hδ0 : 0 < δ) (hδr : ∀ j, δ < r j)
    {a : α → ProfileSpace d} (ha : Continuous a) (ha_mem : ∀ x, a x ∈ piLpStrategySet A)
    {lam : α → ∀ j, UnitSphere d j} (hlam : Continuous lam) (i : Fin N) :
    Continuous (fun x ↦ spsaGradEst c r u δ (a x) (lam x) i) := by
  have hu := (hgame.continuousOn i).comp_continuous (continuous_pi fun j ↦ by
    simp only [appliedAction_apply, perturbDir_apply]; fun_prop) fun x j _ ↦
    (mem_piLpStrategySet_iff.mp (hgame.appliedAction_mem_piLpStrategySet (ha_mem x) hδ0 hδr
      (lam x))) j
  simp only [spsaGradEst_def]; exact (continuous_const.mul hu).smul (by fun_prop)

private lemma integrable_on_ball_prod {E α β : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    [NormedAddCommGroup β] [SecondCountableTopologyEither (E × α) β]
    {ν : Measure α} [IsProbabilityMeasure ν]
    {f : E × α → β} (hf : ContinuousOn f (Metric.ball 0 1 ×ˢ Set.univ))
    {C : ℝ} (hbd : ∀ q ∈ Metric.ball (0 : E) 1 ×ˢ (Set.univ : Set α), ‖f q‖ ≤ C) :
    Integrable f ((uniformBallMeasure (0 : E) 1).prod ν) := by
  have hae := ae_mem_ball_prod_univ (E := E) ν
  refine Integrable.of_bound ?_ (max C 0)
    (hae.mono fun q hq ↦ (hbd q hq).trans (le_max_left _ _))
  rw [← Measure.restrict_eq_self_of_ae_mem hae]
  exact hf.aestronglyMeasurable (measurableSet_ball.prod MeasurableSet.univ)

private lemma integrable_partialGrad_ball_prod {A : ActionSets d} {c : ∀ i, ActionSpace d i}
    {r L : Fin N → ℝ} {u : UtilityFn d} (hgame : IsConcaveLipschitzGame A c r L u)
    {δ : ℝ} (hδ0 : 0 < δ) {i : Fin N} {x : ProfileSpace d}
    (hx : ∀ j, Metric.closedBall (x j) δ ⊆ A j) :
    Integrable (fun q : ActionSpace d i × (∀ j, UnitSphere d j) ↦ partialGrad u i (WithLp.toLp 2
      (Function.update (fun j ↦ x j + δ • (q.2 j : ActionSpace d j)) i (x i + δ • q.1))))
      ((uniformBallMeasure (0 : ActionSpace d i) 1).prod
        (Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace d j))) := by
  have := hgame.isProbabilityMeasure_uniformSphere
  obtain ⟨M₀, hM₀⟩ := (isCompact_piLpStrategySet hgame.isCompact).exists_bound_of_continuousOn
    (hgame.continuousOn_partialGrad i)
  have hmem : ∀ q ∈ Metric.ball (0 : ActionSpace d i) 1 ×ˢ (Set.univ : Set (∀ j, UnitSphere d j)),
      WithLp.toLp 2 (Function.update (fun j ↦ x j + δ • (q.2 j : ActionSpace d j)) i
        (x i + δ • q.1)) ∈ piLpStrategySet A := fun q hq j ↦ hx j <| by
    rcases eq_or_ne j i with rfl | hne
    · simpa [Function.update_self, Metric.mem_closedBall, dist_eq_norm, norm_smul,
        Real.norm_of_nonneg hδ0.le] using mul_le_of_le_one_right hδ0.le
        (mem_ball_zero_iff.mp hq.1).le
    · simp [Function.update_of_ne hne, Metric.mem_closedBall, dist_eq_norm, norm_smul,
        Real.norm_of_nonneg hδ0.le]
  exact integrable_on_ball_prod ((hgame.continuousOn_partialGrad i).comp ((PiLp.continuous_toLp
    2 (ActionSpace d)).comp (continuous_update_ball_sphere_at (WithLp.ofLp x) (x i)
    δ)).continuousOn hmem) fun q hq ↦ hM₀ _ (hmem q hq)

/-- **Stokes / Fubini step for the SPSA expectation**: for any `a ∈ piLpStrategySet A` and
`0 < δ < min_j r_j`, the spherical expectation of `spsaGradEst c r u δ a · i` equals the
ball-sphere average of `partialGrad u i` around `shrunkAction c r δ a`. -/
theorem integral_spsaGradEst_eq_integral_partialGrad {A : ActionSets d}
    {c : ∀ i, ActionSpace d i} {r L : Fin N → ℝ} {u : UtilityFn d}
    (hgame : IsConcaveLipschitzGame A c r L u) {a : ProfileSpace d} (ha : a ∈ piLpStrategySet A)
    {δ : ℝ} (hδ0 : 0 < δ) (hδr : ∀ j, δ < r j) (i : Fin N) :
    ∫ lam : (∀ j, UnitSphere d j), spsaGradEst c r u δ a lam i
        ∂(Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace d j)) =
      ∫ w : ActionSpace d i, ∫ lam : (∀ j, UnitSphere d j),
        partialGrad u i (WithLp.toLp 2 (Function.update
          (fun j ↦ shrunkAction c r δ a j + δ • (lam j : ActionSpace d j)) i
          (shrunkAction c r δ a i + δ • w)))
        ∂(Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace d j))
      ∂(uniformBallMeasure (0 : ActionSpace d i) 1) := by
  have := hgame.isProbabilityMeasure_uniformSphere; have := hgame.nontrivial_actionSpace i
  let μ : ∀ j, Measure (UnitSphere d j) := fun j ↦ uniformSphereMeasure (ActionSpace d j)
  have hint_est : Integrable (fun lam ↦ spsaGradEst c r u δ a lam i) (Measure.pi μ) :=
    Integrable.of_bound (continuous_spsaGradEst_of_mem hgame hδ0 hδr continuous_const
      (fun _ ↦ ha) continuous_id i).aestronglyMeasurable (utilityBound A u i / δ)
      (.of_forall fun lam ↦ norm_spsaGradEst_le hgame hδ0 hδr ha lam i)
  rw [← TauCeti.integral_integral_update_pi μ i hint_est]
  obtain ⟨M, hM⟩ := (isCompact_piLpStrategySet hgame.isCompact).exists_bound_of_continuousOn
    (hgame.continuousOn_partialGrad i)
  have hstokes : ∀ lam : ∀ j, UnitSphere d j,
      (∫ u_i, spsaGradEst c r u δ a (Function.update lam i u_i) i ∂μ i) =
        ∫ w : ActionSpace d i, partialGrad u i (WithLp.toLp 2 (Function.update
          (fun j ↦ shrunkAction c r δ a j + δ • (lam j : ActionSpace d j)) i
          (shrunkAction c r δ a i + δ • w)))
          ∂(uniformBallMeasure (0 : ActionSpace d i) 1) := fun lam ↦ by
    let base := fun j ↦ shrunkAction c r δ a j + δ • (lam j : ActionSpace d j)
    let f : ActionSpace d i → ℝ := fun y ↦ u i (Function.update base i y)
    have heq : (fun u_i : UnitSphere d i ↦ spsaGradEst c r u δ a (Function.update lam i u_i) i) =
        sphericalGradEst (ActionSpace d i) δ f (shrunkAction c r δ a i) := funext fun u_i ↦ by
      rw [spsaGradEst_apply, sphericalGradEst_apply, Function.update_self,
        finrank_euclideanSpace_fin]
      congr 2; dsimp only [f]; congr 1; exact funext fun j ↦ by
        change appliedAction c r δ a (Function.update lam i u_i) j = _
        rw [appliedAction_eq_shrunkAction_add]
        rcases eq_or_ne j i with rfl | hne <;> simp [*, base]
    have hcb : ∀ y ∈ Metric.closedBall (shrunkAction c r δ a i) δ,
        Function.update base i y ∈ Set.pi Set.univ A :=
      fun _ hy ↦ shrunkAction_update_mem_pi hgame ha hδ0 hδr i lam hy
    have hball := fun y hy ↦ hcb y (Metric.ball_subset_closedBall hy)
    have hgrad : ∀ y, gradient f y = partialGrad u i (WithLp.toLp 2 (Function.update base i y)) :=
      fun y ↦ by rw [partialGrad_apply]; simp [f, Function.update_idem, Function.update_self]
    dsimp only [μ]; rw [heq, integral_sphericalGradEst_eq_integral_gradient (f := f) hδ0
      ((hgame.continuousOn i).comp (continuous_const.update i continuous_id).continuousOn hcb)
      (fun y hy ↦ by simpa [f, Function.update_idem, Function.update_self] using
        hgame.differentiableAt i (hball y hy)) (((hgame.continuousOn_partialGrad i).comp
        ((PiLp.continuous_toLp 2 (ActionSpace d)).comp (continuous_const.update i
          continuous_id)).continuousOn fun y hy j ↦ hball y hy j trivial).congr fun y _ ↦
        hgrad y) ⟨M, fun y hy ↦ (hgrad y).symm ▸ hM _ fun j ↦ hball y hy j trivial⟩]
    exact integral_congr_ae (.of_forall fun w ↦ hgrad _)
  simp_rw [hstokes]; exact (integral_integral_swap (integrable_partialGrad_ball_prod hgame
    hδ0 fun j ↦ hgame.closedBall_shrunkAction_subset ((mem_piLpStrategySet_iff.mp ha) j) hδ0
      (hδr j))).symm

/-- Gradient formula for `smoothedGameUtility` on an interior `closedBall (x i) (δ + ε) ⊆ A i`. -/
theorem gradient_smoothedGameUtility_eq {A : ActionSets d} {c : ∀ i, ActionSpace d i}
    {r L : Fin N → ℝ} {u : UtilityFn d} (hgame : IsConcaveLipschitzGame A c r L u)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {i : Fin N} {x : ProfileSpace d}
    (hx_i : Metric.closedBall (x i) (δ + ε) ⊆ A i)
    (hx_other : ∀ j ≠ i, Metric.closedBall (x j) δ ⊆ A j) :
    gradient (fun y ↦ smoothedGameUtility u δ i
        (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i y))) (x i) =
      ∫ w : ActionSpace d i, ∫ lam : (∀ j, UnitSphere d j),
        partialGrad u i (WithLp.toLp 2 (Function.update
          (fun j ↦ x j + δ • (lam j : ActionSpace d j)) i (x i + δ • w)))
        ∂(Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace d j))
      ∂(uniformBallMeasure (0 : ActionSpace d i) 1) := by
  have := hgame.isProbabilityMeasure_uniformSphere
  let μΛ := Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace d j)
  let ν := (uniformBallMeasure (0 : ActionSpace d i) 1).prod μΛ
  let S : Set (ActionSpace d i × (∀ j, UnitSphere d j)) := Metric.ball 0 1 ×ˢ Set.univ
  have hae_S : ∀ᵐ p ∂ν, p ∈ S := ae_mem_ball_prod_univ μΛ
  let toDual := (InnerProductSpace.toDual ℝ
    (ActionSpace d i)).toContinuousLinearEquiv.toContinuousLinearMap
  let upd (y : ActionSpace d i) (lam : ∀ j, UnitSphere d j) (w : ActionSpace d i) :=
    Function.update (fun j ↦ x j + δ • (lam j : ActionSpace d j)) i (y + δ • w)
  let g (y : ActionSpace d i) (p : ActionSpace d i × (∀ j, UnitSphere d j)) := u i (upd y p.2 p.1)
  let F' (y : ActionSpace d i) (p : ActionSpace d i × (∀ j, UnitSphere d j)) :=
    InnerProductSpace.toDual ℝ (ActionSpace d i) (partialGrad u i (WithLp.toLp 2 (upd y p.2 p.1)))
  have harg_mem : ∀ z ∈ Metric.ball (x i) ε, ∀ p ∈ S, upd z p.2 p.1 ∈ Set.pi Set.univ A :=
    fun z hz p hp j _ ↦ by
      dsimp only [upd]; rcases eq_or_ne j i with rfl | hne
      · rw [Function.update_self]; refine hx_i (Metric.ball_subset_closedBall ?_)
        rw [Metric.mem_ball, dist_eq_norm, show z + δ • p.1 - x j = (z - x j) + δ • p.1 by abel]
        refine (norm_add_le _ _).trans_lt ?_; rw [norm_smul, Real.norm_of_nonneg hδ.le]
        nlinarith [mem_ball_zero_iff.mp hp.1, mem_ball_iff_norm.mp hz]
      · rw [Function.update_of_ne hne]; exact hx_other j hne <| by
          simp [Metric.mem_closedBall, dist_eq_norm, norm_smul, Real.norm_of_nonneg hδ.le]
  obtain ⟨Cf, hCf⟩ := ((isCompact_univ_pi hgame.isCompact).image_of_continuousOn
    (continuous_abs.comp_continuousOn (hgame.continuousOn i))).bddAbove
  obtain ⟨M₀, hM₀⟩ := (isCompact_piLpStrategySet hgame.isCompact).exists_bound_of_continuousOn
    (hgame.continuousOn_partialGrad i)
  have hg_int : ∀ z ∈ Metric.ball (x i) ε, Integrable (g z) ν := fun z hz ↦
    integrable_on_ball_prod ((hgame.continuousOn i).comp (continuous_update_ball_sphere_at
      (WithLp.ofLp x) z δ).continuousOn (harg_mem z hz)) fun p hp ↦ hCf
      (Set.mem_image_of_mem _ (harg_mem z hz p hp))
  have hF'_int : Integrable (fun p ↦ partialGrad u i (WithLp.toLp 2 (upd (x i) p.2 p.1))) ν :=
    integrable_partialGrad_ball_prod hgame hδ fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      exacts [(Metric.closedBall_subset_closedBall (by linarith)).trans hx_i, hx_other j hne]
  have hU := Metric.ball_mem_nhds (x i) hε
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν) (F := g) (F' := F')
    (x₀ := x i) (s := Metric.ball (x i) ε) (bound := fun _ ↦ max M₀ 0) hU
    (eventually_of_mem hU fun z hz ↦ (hg_int z hz).aestronglyMeasurable)
    (hg_int (x i) (Metric.mem_ball_self hε)) (toDual.integrable_comp hF'_int).aestronglyMeasurable
    (by filter_upwards [hae_S] with p hp z hz; dsimp only [F']
        rw [LinearIsometryEquiv.norm_map]
        exact (hM₀ _ fun j ↦ harg_mem z hz p hp j trivial).trans (le_max_left _ _))
    (integrable_const (max M₀ 0)) (by
      filter_upwards [hae_S] with p hp z hz
      have hga : HasGradientAt (fun y ↦ u i (Function.update (fun j ↦
          x j + δ • (p.2 j : ActionSpace d j)) i y)) (partialGrad u i
          (WithLp.toLp 2 (upd z p.2 p.1))) (z + δ • p.1) := by
        rw [partialGrad_apply]; simpa [upd, Function.update_idem, Function.update_self] using
          (hgame.differentiableAt i (harg_mem z hz p hp)).hasGradientAt
      simpa [g, F', Function.comp_def] using
        hga.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const (δ • p.1)))
  have hcongr : (fun y ↦ ∫ p, g y p ∂ν) =ᶠ[𝓝 (x i)] fun y ↦ smoothedGameUtility u δ i
      (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i y)) :=
    eventually_of_mem hU fun y hy ↦ by
      dsimp only; rw [smoothedGameUtility_apply, integral_prod _ (hg_int y hy)]
      exact integral_congr_ae (.of_forall fun w ↦ integral_congr_ae (.of_forall fun lam ↦ by
        dsimp only [g, upd]; congr 1
        exact funext fun j ↦ by rcases eq_or_ne j i with rfl | hne <;> simp [*]))
  exact (hasGradientAt_iff_hasFDerivAt.mpr ((hmain.congr_of_eventuallyEq
    hcongr.symm).congr_fderiv ((toDual.integral_comp_comm hF'_int).trans
      (congrArg _ (integral_prod _ hF'_int))))).gradient

private lemma norm_integral_spsaGradEst_sub_of_coord {A : ActionSets d}
    {c : ∀ i, ActionSpace d i} {r L : Fin N → ℝ} {u : UtilityFn d}
    (hgame : IsConcaveLipschitzGame A c r L u) {a b : ProfileSpace d} (ha : a ∈ piLpStrategySet A)
    (hb : b ∈ piLpStrategySet A) {δ : ℝ} (hδ0 : 0 < δ) (hδr : ∀ j, δ < r j) (i : Fin N)
    {g : Fin N → ℝ} (hcoord : ∀ (w : ActionSpace d i) (_ : ‖w‖ < 1) (lam : ∀ j, UnitSphere d j)
      (j : Fin N), ‖(WithLp.toLp 2 (Function.update (fun j' ↦ shrunkAction c r δ a j' +
        δ • (lam j' : ActionSpace d j')) i (shrunkAction c r δ a i + δ • w)) - b) j‖ ≤ g j * δ) :
    ‖(∫ lam : (∀ j, UnitSphere d j), spsaGradEst c r u δ a lam i
        ∂(Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace d j))) -
      partialGrad u i b‖ ≤ L i * Real.sqrt (∑ j : Fin N, g j ^ 2) * δ := by
  have := hgame.isProbabilityMeasure_uniformSphere
  let R := Real.sqrt (∑ j : Fin N, g j ^ 2) * δ
  have hprod := integrable_partialGrad_ball_prod hgame hδ0 (i := i) fun j ↦
    hgame.closedBall_shrunkAction_subset ((mem_piLpStrategySet_iff.mp ha) j) hδ0 (hδr j)
  rw [integral_spsaGradEst_eq_integral_partialGrad hgame ha hδ0 hδr i, mul_assoc,
    show partialGrad u i b = ∫ _ : ActionSpace d i, (∫ _ : ∀ j, UnitSphere d j, partialGrad u i b
      ∂(Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace d j)))
      ∂(uniformBallMeasure (0 : ActionSpace d i) 1) by simp [integral_const, probReal_univ],
    ← integral_sub hprod.integral_prod_left (integrable_const _)]
  refine (norm_integral_le_of_norm_le (integrable_const (L i * R)) ?_).trans_eq (by simp [R])
  filter_upwards [ae_mem_ball_uniformBallMeasure (c := (0 : ActionSpace d i)) zero_lt_one,
    hprod.prod_right_ae] with w hw hinner
  rw [← integral_sub hinner (integrable_const _)]
  refine (norm_integral_le_of_norm_le (integrable_const (L i * R)) (.of_forall fun lam ↦
    (hgame.norm_partialGrad_sub_le i (fun j ↦ shrunkAction_update_mem_pi hgame ha hδ0 hδr i lam
      (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_smul, Real.norm_of_nonneg hδ0.le]
        using mul_le_of_le_one_right hδ0.le (mem_ball_zero_iff.mp hw).le) j trivial) hb).trans
      (mul_le_mul_of_nonneg_left ?_ (hgame.lipschitz_nonneg i)))).trans_eq (by simp [R])
  dsimp only [R]; rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq
    (mul_nonneg (Real.sqrt_nonneg _) hδ0.le)]; refine Real.sqrt_le_sqrt ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
    (hcoord w (mem_ball_zero_iff.mp hw) lam j) 2

section WithStageHypotheses
variable [MeasurableSpace Ω] {ℙ : Measure Ω} {A : ActionSets d} {c : ∀ i, ActionSpace d i}
  {r L p : Fin N → ℝ} {u : UtilityFn d} {γ_seq : Fin N → ℕ → Ω → ℝ} {δ_seq : ℕ → ℝ}
  {a₁ : Ω → ProfileSpace d} {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i} {I_seq : Fin N → ℕ → Ω → ℝ}
  (hgame : IsConcaveLipschitzGame A c r L u) (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
  (hadapt : IsChannelAdaptedStep a₁ lam_seq I_seq ℙ γ_seq) {k : ℕ} (hk : 1 ≤ k)
  (hδ0 : ∀ s, 1 ≤ s → s ≤ k → 0 < δ_seq s) (hδr : ∀ s, 1 ≤ s → s ≤ k → ∀ j, δ_seq s < r j)
include hgame hnoise hadapt hk hδ0 hδr

/-- By `ℱ_k`-measurability of `a_k` and independence of `λ_k` from `ℱ_k`, the conditional
expectation `𝔼[ĝ_{i,k} | ℱ_k]` equals the spherical integral of `spsaGradEst` over `λ`. -/
theorem condExp_spsaGradEst_ae_eq_integral (i : Fin N) :
    ℙ[fun ω ↦ spsaGradEst c r u (δ_seq k)
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω) i |
      ogdLbFiltration a₁ lam_seq I_seq k] =ᵐ[ℙ] fun ω ↦
      ∫ lam : (∀ j, UnitSphere d j), spsaGradEst c r u (δ_seq k)
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) lam i
        ∂(Measure.pi fun j ↦ uniformSphereMeasure (ActionSpace d j)) := by
  have := hnoise.isProbabilityMeasure
  let X : Ω → ↥(piLpStrategySet A) := fun ω ↦ ⟨ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq
    I_seq k ω, ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq
    k ω⟩
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    ((ogdLbFiltration a₁ lam_seq I_seq).le k) ((stronglyMeasurable_ogdLbTrajectory hgame hnoise
      hadapt (fun s hs h ↦ hδ0 s hs h.le) (fun s hs h ↦ hδr s hs h.le)).measurable.subtype_mk :
      Measurable[ogdLbFiltration a₁ lam_seq I_seq k] X) (measurable_pi_iff.mpr fun j ↦
      hnoise.measurable_lam j hk) (indep_of_indep_of_le_right
      (hnoise.indep_lam_filtration_sup_I hk) le_sup_left) (continuous_spsaGradEst_of_mem hgame
      (hδ0 k hk le_rfl) (hδr k hk le_rfl) (continuous_subtype_val.comp continuous_fst)
      (fun (q : ↥(piLpStrategySet A) × _) ↦ q.1.2) continuous_snd i).stronglyMeasurable
    (integrable_spsaGradEst hgame hnoise hadapt hk hδ0 hδr i)
  rwa [(hnoise.hasLaw_lam_stage hk).map_eq] at hce

/-- Almost-sure bias bound relative to the shrunk pivot `shrunkAction c r (δ_seq k) (a_k ω)`. -/
theorem norm_spsaBias_shrunk_le (i : Fin N) :
    ∀ᵐ ω ∂ℙ, ‖ℙ[fun ω' ↦ spsaGradEst c r u (δ_seq k)
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω') (lam_seq · k ω') i |
        ogdLbFiltration a₁ lam_seq I_seq k] ω -
      partialGrad u i (shrunkAction c r (δ_seq k)
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω))‖ ≤
      L i * Real.sqrt (N : ℝ) * δ_seq k := by
  filter_upwards [condExp_spsaGradEst_ae_eq_integral hgame hnoise hadapt hk hδ0 hδr i] with ω hω
  rw [hω]; have hδk := hδ0 k hk le_rfl; have hδrk := hδr k hk le_rfl
  have ha := ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k ω
  refine (norm_integral_spsaGradEst_sub_of_coord hgame ha (fun j ↦
    hgame.closedBall_shrunkAction_subset ((mem_piLpStrategySet_iff.mp ha) j) hδk (hδrk j)
      (Metric.mem_closedBall_self hδk.le)) hδk hδrk i (g := fun _ ↦ 1) fun w hw lam j ↦ by
    rcases eq_or_ne j i with rfl | hne
    · simpa [Function.update_self, norm_smul, Real.norm_of_nonneg hδk.le] using
        mul_le_of_le_one_right hδk.le hw.le
    · simp [Function.update_of_ne hne, norm_smul, Real.norm_of_nonneg hδk.le]).trans_eq (by simp)

/-- Almost-sure sharp bias bound `‖ζ_{i,k}‖ ≤ L_i * κ_{A, r} * δ_k` for `spsaBias`. -/
theorem norm_spsaBias_le (i : Fin N) :
    ∀ᵐ ω ∂ℙ, ‖spsaBias A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω‖ ≤
      L i * pivotLipFactor A r * δ_seq k := by
  filter_upwards [condExp_spsaGradEst_ae_eq_integral hgame hnoise hadapt hk hδ0 hδr i] with ω hω
  set a_k := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω; rw [spsaBias_apply, hω]
  have ha := ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k ω
  have hδk := hδ0 k hk le_rfl; have hδrk := hδr k hk le_rfl
  refine (norm_integral_spsaGradEst_sub_of_coord hgame ha ha hδk hδrk i (g := fun j ↦
    1 + actionDiam A j / r j) fun w hw lam j ↦ ?_).trans_eq (by rw [pivotLipFactor_apply])
  have hc : 0 ≤ (r j)⁻¹ * δ_seq k := mul_nonneg (inv_nonneg.mpr (hgame.radius_pos j).le) hδk.le
  have hterm : ∀ v : ActionSpace d j, ‖v‖ ≤ δ_seq k →
      ‖v - ((r j)⁻¹ * δ_seq k) • (a_k j - c j)‖ ≤ (1 + actionDiam A j / r j) * δ_seq k :=
    fun v hv ↦ (norm_sub_le _ _).trans <| by
      rw [norm_smul, Real.norm_of_nonneg hc, div_eq_inv_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hgame.norm_sub_le_actionDiam (ha j)
        (hgame.center_mem j)) hc]
  let z := WithLp.toLp 2 (Function.update (fun j' ↦ shrunkAction c r (δ_seq k) a_k j' +
    δ_seq k • (lam j' : ActionSpace d j')) i (shrunkAction c r (δ_seq k) a_k i + δ_seq k • w))
  rcases eq_or_ne j i with rfl | hne
  · rw [show (z - a_k) j = δ_seq k • w - ((r j)⁻¹ * δ_seq k) • (a_k j - c j) by
      simp [z, Function.update_self, shrunkAction_apply]; abel]
    exact hterm _ (by simpa [norm_smul, Real.norm_of_nonneg hδk.le] using
      mul_le_of_le_one_right hδk.le hw.le)
  · rw [show (z - a_k) j = δ_seq k • (lam j : ActionSpace d j) - ((r j)⁻¹ * δ_seq k) •
        (a_k j - c j) by simp [z, Function.update_of_ne hne, shrunkAction_apply]; abel]
    exact hterm _ (by simp [norm_smul, Real.norm_of_nonneg hδk.le])

/-- Conditional second-moment bound `𝔼[‖ρ_{i,k+1}‖² | ℱ_k] ≤ G_i² / δ_k²` almost surely. -/
theorem condExp_norm_spsaNoise_sq_le (i : Fin N) :
    ℙ[fun ω ↦ ‖spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω‖ ^ 2 |
        ogdLbFiltration a₁ lam_seq I_seq k] ≤ᵐ[ℙ]
      fun _ ↦ (utilityBound A u i) ^ 2 / (δ_seq k) ^ 2 := by
  have := hnoise.isProbabilityMeasure
  let X : Ω → ActionSpace d i := fun ω ↦ spsaGradEst c r u (δ_seq k)
    (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω) i
  let E : Ω → ActionSpace d i := ℙ[X | ogdLbFiltration a₁ lam_seq I_seq k]
  have hX_L2 := memLp_spsaGradEst hgame hnoise hadapt hk hδ0 hδr i
  have hE_L2 := hX_L2.condExp (m := ogdLbFiltration a₁ lam_seq I_seq k) one_le_two
  have hX_sq := hX_L2.integrable_norm_pow two_ne_zero
  have hE_sq := hE_L2.integrable_norm_pow two_ne_zero
  have h_in_int := hX_L2.integrable_inner (𝕜 := ℝ) hE_L2
  have h_cond_in : ℙ[fun ω ↦ ⟪X ω, E ω⟫_ℝ | ogdLbFiltration a₁ lam_seq I_seq k] =ᵐ[ℙ]
      fun ω ↦ ‖E ω‖ ^ 2 := (condExp_bilin_of_stronglyMeasurable_right (B := innerSL ℝ) (μ := ℙ)
    stronglyMeasurable_condExp h_in_int (integrable_spsaGradEst hgame hnoise hadapt hk hδ0
      hδr i)).mono fun ω hω ↦ hω.trans (real_inner_self_eq_norm_sq (E ω))
  rw [show (fun ω ↦ ‖spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω‖ ^ 2) =
      (fun ω ↦ ‖X ω‖ ^ 2) - (2 : ℝ) • (fun ω ↦ ⟪X ω, E ω⟫_ℝ) + (fun ω ↦ ‖E ω‖ ^ 2) from
    funext fun ω ↦ by rw [spsaNoise_apply, norm_sub_sq_real]; rfl]
  filter_upwards [condExp_add (hX_sq.sub (h_in_int.smul (2 : ℝ))) hE_sq
      (ogdLbFiltration a₁ lam_seq I_seq k), condExp_sub hX_sq (h_in_int.smul (2 : ℝ))
      (ogdLbFiltration a₁ lam_seq I_seq k), condExp_smul (2 : ℝ) (fun ω ↦ ⟪X ω, E ω⟫_ℝ)
      (ogdLbFiltration a₁ lam_seq I_seq k), h_cond_in, condExp_le_nonneg_const
      (m := ogdLbFiltration a₁ lam_seq I_seq k) (μ := ℙ) (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (.of_forall fun ω ↦ norm_spsaGradEst_sq_le hgame (hδ0 k hk le_rfl) (hδr k hk le_rfl)
        (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k ω)
        (lam_seq · k ω) i)] with ω ha hs hsm hi hbd
  rw [ha, Pi.add_apply, hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hi,
    condExp_of_stronglyMeasurable (f := fun ω ↦ ‖E ω‖ ^ 2) ((ogdLbFiltration a₁ lam_seq
      I_seq).le k) ((stronglyMeasurable_condExp (μ := ℙ) (f := X)).norm.pow 2) hE_sq]
  nlinarith [sq_nonneg ‖E ω‖]

/-- Unconditional second-moment bound `𝔼[‖ρ_{i,k+1}‖²] ≤ G_i² / δ_k²`. -/
theorem integral_norm_spsaNoise_sq_le (i : Fin N) :
    ∫ ω, ‖spsaNoise A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω‖ ^ 2 ∂ℙ ≤
      (utilityBound A u i) ^ 2 / (δ_seq k) ^ 2 := by
  have := hnoise.isProbabilityMeasure
  rw [← integral_condExp ((ogdLbFiltration a₁ lam_seq I_seq).le k)]
  exact (integral_mono_ae integrable_condExp (integrable_const _) (condExp_norm_spsaNoise_sq_le
    hgame hnoise hadapt hk hδ0 hδr i)).trans_eq (by simp [probReal_univ])

end WithStageHypotheses
end SpsaBiasVariance
end Papers.arxiv_2205_06968
